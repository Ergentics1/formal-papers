module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.CohomDimGluing
public import PaperLib.GroupTheory.FarrellCohomology.FarrellTate
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubeComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisQuotientCovering
public import
  PaperLib.RepresentationTheory.Homological.RelativeProjectivity.CohomologicalDimension
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import TauCeti.GroupTheory.Coxeter.Parabolic

/-!
# Abstract Cube Complex Structure on `D_Γ / Λ`

For a simple graph `Γ : SimpleGraph V` and a torsion-free normal subgroup `Λ ≤ W(Γ)` avoiding
nontrivial elements of small Coxeter length, this module packages the quotient Davis complex
`D_Γ / Λ` as an `AbstractCubeComplex` (`SimpleGraph.davisQuotientCubeComplex`), transfers local
and global `5`-largeness (`IsLocallyFiveLarge`, `IsFiveLarge`) and separation properties
(`NoIsolatedCorners`, `NoDisconnectingCubes`) from `Γ.cliqueComplex` and `Γ` to `D_Γ / Λ`,
bridges group cohomological dimension of `Λ` to `TopCat.HasCohomDimLE` on
`|(D_Γ / Λ).barycentricSubdivision|` and
`TauCeti.TateCohomology.HasVirtualCohomologicalDimensionLE` on `W(Γ)`, and exhibits a nontrivial
positive witness on `cycleGraph 5`.

## Main declarations

- **Cube complex packaging**: `SimpleGraph.davisQuotientCubeComplex`,
  `SimpleGraph.davisQuotientCubeComplex_def`, `SimpleGraph.mem_davisQuotientCubeComplex_iff`,
  `SimpleGraph.oneSkeleton_davisQuotientCubeComplex`, `SimpleGraph.finite_davisQuotientVertex`,
  `SimpleGraph.finite_cubes_davisQuotientCubeComplex`,
  `SimpleGraph.connected_oneSkeleton_davisQuotientCubeComplex`.
- **Vertex links and local `5`-largeness**: `SimpleGraph.davisQuotientCubeComplexVertexLinkEquiv`,
  `SimpleGraph.davisQuotientCubeComplex_isLocallyFiveLarge_iff`,
  `SimpleGraph.davisQuotientCubeComplex_isLocallyFiveLarge`.
- **Cubical `2`-balls and `5`-largeness**:
  `SimpleGraph.davisQuotientCubeComplexCubicalBallTwoOrderIso`,
  `SimpleGraph.contractibleSpace_realization_davisQuotientCubeComplex_cubicalBall_two`,
  `SimpleGraph.davisQuotientCubeComplex_isFiveLarge`.
- **Separation & cohomological dimension**:
  `SimpleGraph.davisQuotientCubeComplex_noIsolatedCorners`,
  `SimpleGraph.davisQuotientCubeComplex_noDisconnectingCubes`,
  `SimpleGraph.davisQuotientCubeComplexBarycentricSubdivisionHomeo`,
  `SimpleGraph.hasCohomDimLE_davisQuotientSpace_of_hasCohomologicalDimensionLE`,
  `SimpleGraph.hasCohomDimLE_davisQuotientCubeComplex_of_hasCohomologicalDimensionLE`,
  `SimpleGraph.hasVirtualCohomologicalDimensionLE_racg_of_hasCohomologicalDimensionLE`.
- **Witness**: `SimpleGraph.witness_davisQuotientCubeComplex_cycleGraph_five`.
-/

public section

noncomputable section

open CategoryTheory TauCeti AbstractCubeComplex AbstractSimplicialComplex
open TauCeti.AbstractSimplicialComplex

namespace SimpleGraph

/-! ### 1. `AbstractCubeComplex` Packaging of `D_Γ / Λ` -/

section DavisQuotientCubeComplex

variable {V : Type*} (Γ : SimpleGraph V)

private lemma image_proj_image_mul' {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    {g : Γ.RightAngledCoxeterGroup} (hg : g ∈ Λ) (σ : Finset Γ.RightAngledCoxeterGroup) :
    (by classical exact (σ.image (g * ·)).image (Γ.davisQuotientProj Λ)) =
      (by classical exact σ.image (Γ.davisQuotientProj Λ)) := by
  classical
  ext q; simp only [Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hq⟩ ↦ ⟨x, hx, by
      rwa [Γ.davisQuotientProj_mul_mem Λ hg] at hq⟩,
    fun ⟨x, hx, hq⟩ ↦ ⟨g * x, ⟨x, hx, rfl⟩, by
      rwa [Γ.davisQuotientProj_mul_mem Λ hg]⟩⟩

/-- The quotient Davis complex `D_Γ / Λ` packaged as an `AbstractCubeComplex` on
`Γ.DavisQuotientVertex Λ`, whenever `Λ` is normal, torsion-free, and avoids nontrivial elements
of Coxeter length `≤ 2 * Nat.card V`. -/
@[expose] def davisQuotientCubeComplex [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    AbstractCubeComplex (Γ.DavisQuotientVertex Λ) where
  cubes := Γ.davisQuotientCubes Λ
  nonempty_of_mem _ hτ := Γ.nonempty_of_mem_davisQuotientCubes hτ
  singleton_mem q := Γ.singleton_mem_davisQuotientCubes Λ q
  inter_mem := @fun _ _ _ hτ₁ hτ₂ hne ↦
    Γ.inter_mem_davisQuotientCubes hnorm hr hτ₁ hτ₂ hne
  hypercube_faces := by
    classical
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := hτ
    obtain ⟨d, eσ, heσ⟩ := Γ.davisCubeComplex.hypercube_faces hσ
    have hinj := Γ.injOn_davisQuotientProj_davisCube htf hσ
    let e_proj : σ ≃ σ.image (Γ.davisQuotientProj Λ) :=
      { toFun := fun x ↦ ⟨Γ.davisQuotientProj Λ x.1, Finset.mem_image_of_mem _ x.2⟩
        invFun := fun q ↦
          ⟨(Finset.mem_image.mp q.2).choose, (Finset.mem_image.mp q.2).choose_spec.1⟩
        left_inv := fun x ↦ Subtype.ext <| hinj
          (Finset.mem_image.mp (Finset.mem_image_of_mem
            (Γ.davisQuotientProj Λ) x.2)).choose_spec.1
          x.2
          (Finset.mem_image.mp (Finset.mem_image_of_mem
            (Γ.davisQuotientProj Λ) x.2)).choose_spec.2
        right_inv := fun q ↦ Subtype.ext (Finset.mem_image.mp q.2).choose_spec.2 }
    let eτ : ↥(σ.image (Γ.davisQuotientProj Λ)) ≃ (Fin d → Bool) := e_proj.symm.trans eσ
    refine ⟨d, eτ, fun τ' hτ' ↦ ?_⟩
    let σ' : Finset Γ.RightAngledCoxeterGroup :=
      σ.filter fun x ↦ Γ.davisQuotientProj Λ x ∈ τ'
    have hσ'σ : σ' ⊆ σ := Finset.filter_subset _ _
    have hτ'eq : σ'.image (Γ.davisQuotientProj Λ) = τ' := by
      ext q; simp only [σ', Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨x, ⟨_, hxq⟩, hqx⟩ ↦ hqx ▸ hxq, fun hq ↦
        let ⟨x, hx, hqx⟩ := Finset.mem_image.mp (hτ' hq)
        ⟨x, ⟨hx, hqx.symm ▸ hq⟩, hqx⟩⟩
    have hface_iff : τ' ∈ Γ.davisQuotientCubes Λ ↔ σ' ∈ Γ.davisCubes := by
      refine ⟨fun hτ'mem ↦ ?_, fun hσ'mem ↦ ⟨σ', hσ'mem, hτ'eq.symm⟩⟩
      obtain ⟨σ₀, hσ₀, rfl⟩ := hτ'mem
      obtain ⟨g, hg, hgsub⟩ := Γ.exists_smul_subset_of_image_subset hnorm hr hσ₀ hσ hτ'
      let σ'' := σ₀.image (fun x ↦ (g : Γ.RightAngledCoxeterGroup) * x)
      have hσ''_img :
          σ''.image (Γ.davisQuotientProj Λ) = σ₀.image (Γ.davisQuotientProj Λ) :=
        Γ.image_proj_image_mul' hg σ₀
      have hσ''eq : σ'' = σ' := by
        ext x; simp only [σ', Finset.mem_filter]
        refine ⟨fun hx ↦ ⟨hgsub hx, hσ''_img ▸ Finset.mem_image_of_mem _ hx⟩,
          fun ⟨hxσ, hxq⟩ ↦ ?_⟩
        obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (hσ''_img.symm ▸ hxq)
        rwa [← hinj (hgsub hy) hxσ hyx]
      exact hσ''eq ▸ Γ.image_mul_mem_davisCubes (g : Γ.RightAngledCoxeterGroup) hσ₀
    rw [hface_iff, ← Γ.davisCubeComplex_def, heσ σ' hσ'σ]
    refine exists_congr fun f ↦
      ⟨fun hset ↦ Set.ext fun q ↦ ?_, fun hset ↦ Set.ext fun x ↦ ?_⟩
    · refine ⟨fun hq ↦ ?_, fun ⟨hq', hfq⟩ ↦ ?_⟩
      · have hq' : q ∈ σ.image (Γ.davisQuotientProj Λ) := hτ' hq
        let x0 := e_proj.symm ⟨q, hq'⟩
        have hx0_proj : Γ.davisQuotientProj Λ x0.1 = q :=
          congrArg Subtype.val (e_proj.apply_symm_apply ⟨q, hq'⟩)
        have hx0_mem : x0.1 ∈ (σ' : Set Γ.RightAngledCoxeterGroup) :=
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨x0.2, hx0_proj.symm ▸ hq⟩)
        rw [hset] at hx0_mem
        exact ⟨hq', fun i b hb ↦ by simpa [eτ, x0] using hx0_mem.choose_spec i b hb⟩
      · let x0 := e_proj.symm ⟨q, hq'⟩
        have hx0_proj : Γ.davisQuotientProj Λ x0.1 = q :=
          congrArg Subtype.val (e_proj.apply_symm_apply ⟨q, hq'⟩)
        have hx0_mem : x0.1 ∈ (σ' : Set Γ.RightAngledCoxeterGroup) := by
          rw [hset]; exact ⟨x0.2, fun i b hb ↦ by simpa [eτ, x0] using hfq i b hb⟩
        exact hx0_proj ▸ (Finset.mem_filter.mp (Finset.mem_coe.mp hx0_mem)).2
    · refine ⟨fun hx ↦ ?_, fun ⟨hxσ, hfx⟩ ↦ ?_⟩
      · have hxσ : x ∈ σ := hσ'σ hx
        have hq : Γ.davisQuotientProj Λ x ∈ (τ' : Set (Γ.DavisQuotientVertex Λ)) :=
          Finset.mem_coe.mpr (hτ'eq ▸ Finset.mem_image_of_mem _ hx)
        rw [hset] at hq
        have heq : e_proj.symm ⟨Γ.davisQuotientProj Λ x, hq.choose⟩ = ⟨x, hxσ⟩ :=
          e_proj.symm_apply_eq.mpr (Subtype.ext rfl)
        exact ⟨hxσ, fun i b hb ↦ by simpa [eτ, heq] using hq.choose_spec i b hb⟩
      · have hq_mem : Γ.davisQuotientProj Λ x ∈ σ.image (Γ.davisQuotientProj Λ) :=
          Finset.mem_image_of_mem _ hxσ
        have hq : Γ.davisQuotientProj Λ x ∈ (τ' : Set (Γ.DavisQuotientVertex Λ)) := by
          rw [hset]
          have heq : e_proj.symm ⟨Γ.davisQuotientProj Λ x, hq_mem⟩ = ⟨x, hxσ⟩ :=
            e_proj.symm_apply_eq.mpr (Subtype.ext rfl)
          exact ⟨hq_mem, fun i b hb ↦ by simpa [eτ, heq] using hfx i b hb⟩
        exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hxσ, hq⟩)

/-- Definitional unfolding of `Γ.davisQuotientCubeComplex`. -/
theorem davisQuotientCubeComplex_def [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).cubes = Γ.davisQuotientCubes Λ :=
  rfl

/-- Membership in `Γ.davisQuotientCubeComplex` coincides with membership in
`Γ.davisQuotientCubes Λ`. -/
@[simp, grind =]
theorem mem_davisQuotientCubeComplex_iff [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {τ : Finset (Γ.DavisQuotientVertex Λ)} :
    τ ∈ Γ.davisQuotientCubeComplex hnorm htf hr ↔ τ ∈ Γ.davisQuotientCubes Λ :=
  Iff.rfl

/-- The `1`-skeleton of `Γ.davisQuotientCubeComplex` equals `Γ.davisQuotientOneSkeleton Λ`. -/
@[simp]
theorem oneSkeleton_davisQuotientCubeComplex [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton = Γ.davisQuotientOneSkeleton Λ := by
  classical
  ext q₁ q₂
  rw [AbstractCubeComplex.oneSkeleton_adj, mem_davisQuotientCubeComplex_iff,
    Γ.davisQuotientOneSkeleton_adj_iff]

/-- Finiteness of `Γ.DavisQuotientVertex Λ` when `Λ` has finite index in `W(Γ)`. -/
theorem finite_davisQuotientVertex (Λ : Subgroup Γ.RightAngledCoxeterGroup) [Λ.FiniteIndex] :
    Finite (Γ.DavisQuotientVertex Λ) := by
  have : Finite (Γ.davisQuotientCubes Λ) := (Γ.finite_davisQuotientCubes Λ).to_subtype
  exact Finite.of_injective
    (fun q ↦ (⟨{q}, Γ.singleton_mem_davisQuotientCubes Λ q⟩ : Γ.davisQuotientCubes Λ))
    fun q₁ q₂ h ↦ Finset.singleton_injective (congrArg Subtype.val h)

/-- Finiteness of the cube set of `Γ.davisQuotientCubeComplex` when `Λ` has finite index. -/
theorem finite_cubes_davisQuotientCubeComplex [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex]
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).cubes.Finite :=
  Γ.finite_davisQuotientCubes Λ

/-- Connectedness of the `1`-skeleton of `Γ.davisQuotientCubeComplex`. -/
theorem connected_oneSkeleton_davisQuotientCubeComplex [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton.Connected := by
  classical
  have : Nonempty (Γ.DavisQuotientVertex Λ) := ⟨Γ.davisQuotientProj Λ 1⟩
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨w₁, rfl⟩ := Γ.davisQuotientProj_surjective Λ q₁
  obtain ⟨w₂, rfl⟩ := Γ.davisQuotientProj_surjective Λ q₂
  obtain ⟨γ⟩ := Γ.connected_davisOneSkeleton w₁ w₂
  exact ⟨γ.map
    { toFun := Γ.davisQuotientProj Λ
      map_rel' := fun {a b} hab ↦ by
        rw [← Γ.oneSkeleton_davisCubeComplex, AbstractCubeComplex.oneSkeleton_adj] at hab
        rw [AbstractCubeComplex.oneSkeleton_adj, mem_davisQuotientCubeComplex_iff]
        refine ⟨fun heq ↦ hab.1 (Γ.injOn_davisQuotientProj_davisCube htf hab.2
          (by simp) (by simp) heq), ⟨{a, b}, hab.2, by simp⟩⟩ }⟩

private lemma connected_cubicalAdjGraph_davisQuotientCubeComplex [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).cubicalAdjGraph.Connected := by
  classical
  have : Nonempty (Γ.DavisQuotientVertex Λ) := ⟨Γ.davisQuotientProj Λ 1⟩
  refine ⟨fun q₁ q₂ ↦ ?_⟩
  obtain ⟨γ⟩ :=
    (Γ.connected_oneSkeleton_davisQuotientCubeComplex hnorm htf hr).preconnected q₁ q₂
  exact ⟨γ.map
    { toFun := id
      map_rel' := fun {a b} hab ↦ by
        rw [AbstractCubeComplex.oneSkeleton_adj] at hab
        exact AbstractCubeComplex.cubicalAdjGraph_adj.mpr
          ⟨hab.1, ⟨{a, b}, hab.2, by simp, by simp⟩⟩ }⟩

end DavisQuotientCubeComplex

/-! ### 2. Vertex Links and Local `5`-Largeness -/

section VertexLinks

variable {V : Type*} (Γ : SimpleGraph V)

private lemma exists_davisCube_lift_at_vertex [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {w : Γ.RightAngledCoxeterGroup} {ρ₀ : Finset Γ.RightAngledCoxeterGroup}
    (hρ₀ : ρ₀ ∈ Γ.davisCubes)
    (hw : Γ.davisQuotientProj Λ w ∈ by classical exact ρ₀.image (Γ.davisQuotientProj Λ)) :
    ∃ T : Finset V, ∃ hT : Γ.IsClique (T : Set V),
      (by classical exact (Γ.davisCube w T hT).image (Γ.davisQuotientProj Λ)) =
        (by classical exact ρ₀.image (Γ.davisQuotientProj Λ)) := by
  classical
  have hsub : ({w} : Finset _).image (Γ.davisQuotientProj Λ) ⊆
      ρ₀.image (Γ.davisQuotientProj Λ) := by
    rw [Finset.image_singleton]; exact Finset.singleton_subset_iff.mpr hw
  obtain ⟨g, hg, hgsub⟩ :=
    Γ.exists_smul_subset_of_image_subset hnorm hr (Γ.singleton_mem_davisCubes w) hρ₀ hsub
  let ρ := ρ₀.image (g⁻¹ * ·)
  have hρ : ρ ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g⁻¹ hρ₀
  have hwρ : w ∈ ρ := Finset.mem_image.mpr
    ⟨g * w, hgsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self w)), by group⟩
  obtain ⟨T, hT, hρeq⟩ := Γ.exists_davisCube_eq hρ hwρ
  exact ⟨T, hT, hρeq ▸ Γ.image_proj_image_mul' (Subgroup.inv_mem _ hg) ρ₀⟩

private lemma racgSimple_mem_clique_of_proj_mem [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {w : Γ.RightAngledCoxeterGroup} {T : Finset V} (hT : Γ.IsClique (T : Set V)) {s : V}
    (hmem : Γ.davisQuotientProj Λ (w * Γ.racgSimple s) ∈
      by classical exact (Γ.davisCube w T hT).image (Γ.davisQuotientProj Λ)) :
    s ∈ T := by
  classical
  obtain ⟨x, hx, hqx⟩ := Finset.mem_image.mp hmem
  obtain ⟨g, hg, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hqx
  let h : Γ.RightAngledCoxeterGroup := w⁻¹ * g * w
  have hhΛ : h ∈ Λ := hnorm.conj_mem' g hg w
  have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ 2 * Nat.card V := by
    have heq : h = Γ.racgSimple s * (w⁻¹ * x)⁻¹ := by
      calc h = w⁻¹ * (g * x) * (w⁻¹ * x)⁻¹ := by simp only [h]; group
        _ = Γ.racgSimple s * (w⁻¹ * x)⁻¹ := by rw [hgx]; group
    have h1 : Γ.rightAngledCoxeterSystem.length (Γ.racgSimple s) = 1 := by
      rw [Γ.racgSimple_def, CoxeterSystem.length_simple]
    have h2 : Γ.rightAngledCoxeterSystem.length ((w⁻¹ * x)⁻¹) ≤ Nat.card V := by
      rw [CoxeterSystem.length_inv]
      obtain ⟨U, _, hU, hUeq⟩ :=
        exists_finset_prod_of_mem_parabolic Γ hT ((Γ.mem_davisCube_iff hT).mp hx)
      rw [hUeq, Γ.length_racgProd]
      let : Fintype V := Fintype.ofFinite V
      exact (Finset.card_le_univ U).trans_eq Nat.card_eq_fintype_card.symm
    have hcard : 1 ≤ Nat.card V := Nat.card_pos_iff.mpr ⟨⟨s⟩, inferInstance⟩
    exact heq ▸ (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
  have hh1 : h = 1 := by by_contra hne; have := hr h hhΛ hne; omega
  have hg1 : g = 1 := by calc g = w * h * w⁻¹ := by simp only [h]; group
    _ = 1 := by rw [hh1]; group
  rw [hg1, one_mul] at hgx
  have hpar := (Γ.mem_davisCube_iff hT).mp (hgx ▸ hx)
  rw [inv_mul_cancel_left] at hpar
  obtain ⟨U, hUT, hU, hUeq⟩ := exists_finset_prod_of_mem_parabolic Γ hT hpar
  rw [← Γ.racgProd_singleton s] at hUeq
  exact hUT (by simp [← Γ.racgProd_inj (by simp) hU hUeq])

/-- Canonical simplicial equivalence between the vertex link of `q` in
`Γ.davisQuotientCubeComplex` and `Γ.cliqueComplex`. -/
def davisQuotientCubeComplexVertexLinkEquiv [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (q : Γ.DavisQuotientVertex Λ) :
    PreAbstractSimplicialComplex.SimplicialEquiv
      ((Γ.davisQuotientCubeComplex hnorm htf hr).vertexLink q).toPreAbstractSimplicialComplex
      Γ.cliqueComplex.toPreAbstractSimplicialComplex := by
  classical
  let w : Γ.RightAngledCoxeterGroup := (Γ.davisQuotientProj_surjective Λ q).choose
  have hwq : Γ.davisQuotientProj Λ w = q := (Γ.davisQuotientProj_surjective Λ q).choose_spec
  have hadj_s : ∀ s : V, (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton.Adj q
      (Γ.davisQuotientProj Λ (w * Γ.racgSimple s)) := fun s ↦ by
    rw [oneSkeleton_davisQuotientCubeComplex, ← hwq, Γ.davisQuotientOneSkeleton_adj_iff]
    have hpair : ({w, w * Γ.racgSimple s} : Finset Γ.RightAngledCoxeterGroup) ∈ Γ.davisCubes :=
      ((Γ.davisOneSkeleton_adj_iff_mem_davisCubes w _).mp
        ((Γ.davisOneSkeleton_adj_def w _).mpr ⟨s, rfl⟩)).1
    exact ⟨fun heq ↦ (Γ.davisCube_adj_racgSimple s).ne
      (Γ.injOn_davisQuotientProj_davisCube htf hpair (by simp) (by simp) heq),
      ⟨{w, w * Γ.racgSimple s}, hpair, by simp⟩⟩
  have hinj_s : Function.Injective (fun s : V ↦
      (⟨Γ.davisQuotientProj Λ (w * Γ.racgSimple s), hadj_s s⟩ :
        { q' : Γ.DavisQuotientVertex Λ //
          (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton.Adj q q' })) := by
    intro s₁ s₂ heq
    have hval : Γ.davisQuotientProj Λ (w * Γ.racgSimple s₁) =
        Γ.davisQuotientProj Λ (w * Γ.racgSimple s₂) := congrArg Subtype.val heq
    have hs1 : Γ.davisQuotientProj Λ (w * Γ.racgSimple s₁) ∈
        (Γ.davisCube w {s₂} (by simp)).image (Γ.davisQuotientProj Λ) := by
      rw [hval]
      refine Finset.mem_image_of_mem _ ?_
      rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
      exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic (Finset.mem_singleton_self s₂)
    exact Finset.mem_singleton.mp (Γ.racgSimple_mem_clique_of_proj_mem hnorm hr (by simp) hs1)
  have hsurj_s : Function.Surjective (fun s : V ↦
      (⟨Γ.davisQuotientProj Λ (w * Γ.racgSimple s), hadj_s s⟩ :
        { q' : Γ.DavisQuotientVertex Λ //
          (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton.Adj q q' })) := by
    rintro ⟨q', hq'⟩
    rw [AbstractCubeComplex.oneSkeleton_adj, mem_davisQuotientCubeComplex_iff] at hq'
    obtain ⟨hqne, ⟨ρ₀, hρ₀, himg⟩⟩ := hq'
    obtain ⟨T, hT, hTimg⟩ := Γ.exists_davisCube_lift_at_vertex hnorm hr hρ₀
      (hwq.symm ▸ himg ▸ Finset.mem_insert_self q _)
    have hq'_mem : q' ∈ (Γ.davisCube w T hT).image (Γ.davisQuotientProj Λ) := by
      rw [hTimg, ← himg]; simp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq'_mem
    have hcard : (Γ.davisCube w T hT).card = 2 := by
      rw [← Finset.card_image_of_injOn (Γ.injOn_davisQuotientProj_davisCube htf
          (Γ.davisCube_mem_davisCubes w T hT)), hTimg, ← himg, Finset.card_pair hqne]
    rw [Γ.card_davisCube] at hcard
    have hTcard : T.card = 1 :=
      Nat.pow_right_injective (by decide : 1 < 2) (hcard.trans (pow_one 2).symm)
    obtain ⟨s, hs⟩ := Finset.card_eq_one.mp hTcard
    have hx_ne : w ≠ x := fun heq ↦ hqne (by rw [← hwq, heq])
    obtain ⟨U, hUT, hU, hUeq⟩ := exists_finset_prod_of_mem_parabolic Γ hT
      ((Γ.mem_davisCube_iff hT).mp hx)
    have hU_ne : U ≠ ∅ := fun he ↦ hx_ne (by
      subst he; rw [Γ.racgProd_empty] at hUeq; exact inv_mul_eq_one.mp hUeq)
    have hUT_fin : U ⊆ {s} := by rw [← hs]; exact Finset.coe_subset.mp hUT
    have hUT' : U = {s} := (Finset.subset_singleton_iff.mp hUT_fin).resolve_left hU_ne
    have hxeq : x = w * Γ.racgSimple s := by
      subst hUT'; rw [Γ.racgProd_singleton] at hUeq; rw [← hUeq, mul_inv_cancel_left]
    exact ⟨s, Subtype.ext (congrArg (Γ.davisQuotientProj Λ) hxeq.symm)⟩
  let eqv : V ≃ { q' : Γ.DavisQuotientVertex Λ //
      (Γ.davisQuotientCubeComplex hnorm htf hr).oneSkeleton.Adj q q' } :=
    Equiv.ofBijective _ ⟨hinj_s, hsurj_s⟩
  refine (
    { toEquiv := eqv
      map_mem_iff' := fun S ↦ ?_ } :
    PreAbstractSimplicialComplex.SimplicialEquiv
      Γ.cliqueComplex.toPreAbstractSimplicialComplex
      ((Γ.davisQuotientCubeComplex hnorm htf hr).vertexLink q).toPreAbstractSimplicialComplex).symm
  rw [AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
    Finset.map_eq_image, mem_vertexLink_iff, SimpleGraph.mem_cliqueComplex_iff,
    Finset.image_nonempty]
  refine and_congr_right fun _ ↦ ⟨?_, fun hS ↦ ?_⟩
  · rintro ⟨τ, hτ, hsub⟩
    rw [mem_davisQuotientCubeComplex_iff] at hτ
    obtain ⟨ρ₀, hρ₀, rfl⟩ := hτ
    obtain ⟨T, hT, hTimg⟩ := Γ.exists_davisCube_lift_at_vertex hnorm hr hρ₀
      (hwq.symm ▸ hsub (Finset.mem_insert_self q _))
    refine Γ.isClique_subset hT fun s hs ↦
      Γ.racgSimple_mem_clique_of_proj_mem hnorm hr (w := w) hT ?_
    rw [hTimg]
    exact hsub (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hs)))
  · refine ⟨(Γ.davisCube w S hS).image (Γ.davisQuotientProj Λ),
      ⟨Γ.davisCube w S hS, Γ.davisCube_mem_davisCubes w S hS, rfl⟩,
      Finset.insert_subset_iff.mpr
        ⟨hwq ▸ Finset.mem_image_of_mem _ (Γ.self_mem_davisCube w S hS), fun q' hq' ↦ ?_⟩⟩
    obtain ⟨u', hu', rfl⟩ := Finset.mem_image.mp hq'
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hu'
    refine Finset.mem_image_of_mem _ ?_
    rw [Γ.mem_davisCube_iff hS, inv_mul_cancel_left, Γ.racgSimple_def]
    exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs

/-- `Γ.davisQuotientCubeComplex` is locally `5`-large if and only if `Γ.cliqueComplex` is
flag-no-square. -/
theorem davisQuotientCubeComplex_isLocallyFiveLarge_iff [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).IsLocallyFiveLarge ↔
      Γ.cliqueComplex.IsFlagNoSquare := by
  rw [isLocallyFiveLarge_iff]
  exact ⟨fun h ↦ (isFlagNoSquare_iff_of_simplicialEquiv
      (Γ.davisQuotientCubeComplexVertexLinkEquiv hnorm htf hr (Γ.davisQuotientProj Λ 1))).mp
      (h (Γ.davisQuotientProj Λ 1)),
    fun h q ↦ (isFlagNoSquare_iff_of_simplicialEquiv
      (Γ.davisQuotientCubeComplexVertexLinkEquiv hnorm htf hr q)).mpr h⟩

/-- If `Γ.cliqueComplex` is flag-no-square, then `Γ.davisQuotientCubeComplex` is locally
`5`-large. -/
theorem davisQuotientCubeComplex_isLocallyFiveLarge [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (h : Γ.cliqueComplex.IsFlagNoSquare) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).IsLocallyFiveLarge :=
  (Γ.davisQuotientCubeComplex_isLocallyFiveLarge_iff hnorm htf hr).mpr h

end VertexLinks

/-! ### 3. Cubical `2`-Balls and Global `5`-Largeness -/

section CubicalTwoBallsAndFiveLarge

variable {V : Type*} (Γ : SimpleGraph V)

private lemma cubicalDist_le_two_of_adj {α : Type*} {Y : AbstractCubeComplex α}
    {a b c : α} (hab : Y.cubicalAdj a b) (hbc : Y.cubicalAdj b c) :
    Y.cubicalDist a c ≤ 2 := by
  rw [AbstractCubeComplex.cubicalDist_def]
  by_cases h1 : a = b
  · subst h1; by_cases h2 : a = c
    · subst h2; simp
    · exact (SimpleGraph.dist_le (.cons (cubicalAdjGraph_adj.mpr ⟨h2, hbc⟩) .nil)).trans
        (by simp)
  · by_cases h2 : b = c
    · subst h2
      exact (SimpleGraph.dist_le (.cons (cubicalAdjGraph_adj.mpr ⟨h1, hab⟩) .nil)).trans
        (by simp)
    · exact SimpleGraph.dist_le
        (.cons (cubicalAdjGraph_adj.mpr ⟨h1, hab⟩)
          (.cons (cubicalAdjGraph_adj.mpr ⟨h2, hbc⟩) .nil))

private lemma cubicalStep_lift_davisQuotient [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {a : Γ.RightAngledCoxeterGroup} {b' : Γ.DavisQuotientVertex Λ}
    (hadj : (Γ.davisQuotientCubeComplex hnorm htf hr).cubicalAdj (Γ.davisQuotientProj Λ a) b') :
    ∃ b : Γ.RightAngledCoxeterGroup,
      Γ.davisCubeComplex.cubicalAdj a b ∧ Γ.davisQuotientProj Λ b = b' := by
  classical
  obtain ⟨_, ⟨σ₀, hσ₀, rfl⟩, haρ, hbρ⟩ := hadj
  have hsub : ({a} : Finset _).image (Γ.davisQuotientProj Λ) ⊆
      σ₀.image (Γ.davisQuotientProj Λ) := by
    rw [Finset.image_singleton]; exact Finset.singleton_subset_iff.mpr haρ
  obtain ⟨g, hg, hgsub⟩ :=
    Γ.exists_smul_subset_of_image_subset hnorm hr (Γ.singleton_mem_davisCubes a) hσ₀ hsub
  have haσ : a ∈ σ₀.image (g⁻¹ * ·) := Finset.mem_image.mpr
    ⟨g * a, hgsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self a)), by group⟩
  obtain ⟨b₀, hb₀, hqb⟩ := Finset.mem_image.mp hbρ
  refine ⟨g⁻¹ * b₀, ⟨σ₀.image (g⁻¹ * ·), Γ.image_mul_mem_davisCubes g⁻¹ hσ₀,
    haσ, Finset.mem_image_of_mem _ hb₀⟩, ?_⟩
  rwa [Γ.davisQuotientProj_mul_mem Λ (Subgroup.inv_mem _ hg)]

/-- Under `Λ` normal, torsion-free, and avoiding nontrivial elements of length
`≤ 5 * Nat.card V`, `Γ.davisQuotientProj Λ` induces an order isomorphism between the cubical
`2`-balls in `Γ.davisCubeComplex` and `Γ.davisQuotientCubeComplex`. -/
def davisQuotientCubeComplexCubicalBallTwoOrderIso [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (hr5 : ∀ g ∈ Λ, g ≠ 1 → 5 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (w₀ : Γ.RightAngledCoxeterGroup) :
    { σ : Finset
        { u : Γ.RightAngledCoxeterGroup //
          Γ.davisCubeComplex.cubicalAdjGraph.Reachable w₀ u ∧
            Γ.davisCubeComplex.cubicalDist w₀ u ≤ 2 } //
        σ ∈ Γ.davisCubeComplex.cubicalBall 2 w₀ } ≃o
      { τ : Finset { q : Γ.DavisQuotientVertex Λ //
            (Γ.davisQuotientCubeComplex hnorm htf hr).cubicalAdjGraph.Reachable
              (Γ.davisQuotientProj Λ w₀) q ∧
            (Γ.davisQuotientCubeComplex hnorm htf hr).cubicalDist
              (Γ.davisQuotientProj Λ w₀) q ≤ 2 } //
          τ ∈ (Γ.davisQuotientCubeComplex hnorm htf hr).cubicalBall 2
            (Γ.davisQuotientProj Λ w₀) } := by
  classical
  let X := Γ.davisCubeComplex
  let Q := Γ.davisQuotientCubeComplex hnorm htf hr
  let q₀ := Γ.davisQuotientProj Λ w₀
  have hproj_dist : ∀ {u : Γ.RightAngledCoxeterGroup},
      X.cubicalDist w₀ u ≤ 2 → Q.cubicalDist q₀ (Γ.davisQuotientProj Λ u) ≤ 2 :=
    fun {u} hu ↦ by
      have hpa : ∀ {a b : Γ.RightAngledCoxeterGroup}, X.cubicalAdj a b →
          Q.cubicalAdj (Γ.davisQuotientProj Λ a) (Γ.davisQuotientProj Λ b) :=
        fun ⟨σ, hσ, ha, hb⟩ ↦ ⟨σ.image (Γ.davisQuotientProj Λ), ⟨σ, hσ, rfl⟩,
          Finset.mem_image_of_mem _ ha, Finset.mem_image_of_mem _ hb⟩
      obtain ⟨p, hp⟩ :=
        Γ.connected_cubicalAdjGraph_davisCubeComplex.exists_walk_length_eq_dist w₀ u
      rw [AbstractCubeComplex.cubicalDist_def, ← hp] at hu
      cases p with
      | nil => simp [q₀, AbstractCubeComplex.cubicalDist_def]
      | cons h0v p1 =>
        have h0v' := hpa (cubicalAdjGraph_adj.mp h0v).2
        cases p1 with
        | nil =>
          exact cubicalDist_le_two_of_adj h0v'
            ⟨{Γ.davisQuotientProj Λ u}, Q.singleton_mem _, by simp, by simp⟩
        | cons hvw p2 =>
          cases p2 with
          | nil => exact cubicalDist_le_two_of_adj h0v' (hpa (cubicalAdjGraph_adj.mp hvw).2)
          | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hu; omega
  have hball_lift : ∀ {q : Γ.DavisQuotientVertex Λ}, Q.cubicalDist q₀ q ≤ 2 →
      ∃ u : Γ.RightAngledCoxeterGroup,
        X.cubicalDist w₀ u ≤ 2 ∧ Γ.davisQuotientProj Λ u = q := by
    intro q hq
    obtain ⟨p, hp⟩ := (Γ.connected_cubicalAdjGraph_davisQuotientCubeComplex
      hnorm htf hr).exists_walk_length_eq_dist q₀ q
    rw [AbstractCubeComplex.cubicalDist_def, ← hp] at hq
    cases p with
    | nil => exact ⟨w₀, by simp [AbstractCubeComplex.cubicalDist_def], rfl⟩
    | cons h01 p1 =>
      obtain ⟨u₁, h0u₁, hu₁⟩ :=
        Γ.cubicalStep_lift_davisQuotient hnorm htf hr (cubicalAdjGraph_adj.mp h01).2
      cases p1 with
      | nil =>
        exact ⟨u₁, cubicalDist_le_two_of_adj h0u₁
          ⟨{u₁}, X.singleton_mem _, by simp, by simp⟩, hu₁⟩
      | cons h12 p2 =>
        cases p2 with
        | nil =>
          have h12' : Q.cubicalAdj (Γ.davisQuotientProj Λ u₁) q :=
            hu₁.symm ▸ (cubicalAdjGraph_adj.mp h12).2
          obtain ⟨u₂, hu₁₂, hu₂⟩ := Γ.cubicalStep_lift_davisQuotient hnorm htf hr h12'
          exact ⟨u₂, cubicalDist_le_two_of_adj h0u₁ hu₁₂, hu₂⟩
        | cons _ _ => simp only [SimpleGraph.Walk.length_cons] at hq; omega
  have hsep : ∀ {x y : Γ.RightAngledCoxeterGroup},
      Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) ≤ 3 * Nat.card V →
      X.cubicalDist w₀ y ≤ 2 →
      Γ.davisQuotientProj Λ x = Γ.davisQuotientProj Λ y → x = y := by
    intro x y hxlen hydist hproj
    obtain ⟨g, hg, hgx⟩ := (Γ.davisQuotientProj_eq_iff Λ).mp hproj
    let h : Γ.RightAngledCoxeterGroup := w₀⁻¹ * g * w₀
    have hhΛ : h ∈ Λ := hnorm.conj_mem' g hg w₀
    have hlen_h : Γ.rightAngledCoxeterSystem.length h ≤ 5 * Nat.card V := by
      have heq : h = (w₀⁻¹ * y) * (w₀⁻¹ * x)⁻¹ := by simp only [h, ← hgx]; group
      have h2 := Γ.length_inv_mul_le_two_card_of_cubicalDist_le_two hydist
      rw [heq]
      exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by
        rw [Γ.rightAngledCoxeterSystem.length_inv]; omega)
    have hh1 : h = 1 := by by_contra hne; have := hr5 h hhΛ hne; omega
    have hg1 : g = 1 := by calc g = w₀ * h * w₀⁻¹ := by simp only [h]; group
      _ = 1 := by rw [hh1]; group
    rw [hg1, one_mul] at hgx; exact hgx
  let eqvVert :
      { u : Γ.RightAngledCoxeterGroup //
        X.cubicalAdjGraph.Reachable w₀ u ∧ X.cubicalDist w₀ u ≤ 2 } ≃
      { q : Γ.DavisQuotientVertex Λ //
        Q.cubicalAdjGraph.Reachable q₀ q ∧ Q.cubicalDist q₀ q ≤ 2 } :=
    Equiv.ofBijective
      (fun u ↦ ⟨Γ.davisQuotientProj Λ u.1,
        Γ.connected_cubicalAdjGraph_davisQuotientCubeComplex hnorm htf hr q₀ _,
        hproj_dist u.2.2⟩)
      ⟨fun u₁ u₂ heq ↦ Subtype.ext (hsep
          ((Γ.length_inv_mul_le_two_card_of_cubicalDist_le_two u₁.2.2).trans (by omega))
          u₂.2.2 (congrArg Subtype.val heq)),
        fun ⟨q, hq⟩ ↦
          let ⟨u, hu, huq⟩ := hball_lift hq.2
          ⟨⟨u, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ u, hu⟩, Subtype.ext huq⟩⟩
  have heqv_lift : ∀ τ : Finset { q : Γ.DavisQuotientVertex Λ //
        Q.cubicalAdjGraph.Reachable q₀ q ∧ Q.cubicalDist q₀ q ≤ 2 },
      τ ∈ Q.cubicalBall 2 q₀ →
        (τ.map eqvVert.symm.toEmbedding) ∈ X.cubicalBall 2 w₀ := by
    intro τ hτ
    rw [AbstractCubeComplex.mem_cubicalBall_iff, mem_davisQuotientCubeComplex_iff] at hτ
    obtain ⟨ρ₀, hρ₀, himg_ρ₀⟩ := hτ
    obtain ⟨q_a, hq_a⟩ := Γ.nonempty_of_mem_davisQuotientCubes ⟨ρ₀, hρ₀, rfl⟩
    obtain ⟨q_pt, -, hq_pt_val⟩ := Finset.mem_image.mp (himg_ρ₀ ▸ hq_a)
    obtain ⟨w_a, hw_a_dist, hw_a_proj⟩ := hball_lift q_pt.2.2
    have hw_a_sub : ({w_a} : Finset _).image (Γ.davisQuotientProj Λ) ⊆
        ρ₀.image (Γ.davisQuotientProj Λ) := by
      rw [Finset.image_singleton, hw_a_proj, hq_pt_val]; exact Finset.singleton_subset_iff.mpr hq_a
    obtain ⟨g₀, hg₀, hgsub⟩ := Γ.exists_smul_subset_of_image_subset
      hnorm hr (Γ.singleton_mem_davisCubes w_a) hρ₀ hw_a_sub
    let ρ := ρ₀.image (g₀⁻¹ * ·)
    have hρ : ρ ∈ Γ.davisCubes := Γ.image_mul_mem_davisCubes g₀⁻¹ hρ₀
    have hw_a_ρ : w_a ∈ ρ := Finset.mem_image.mpr
      ⟨g₀ * w_a, hgsub (Finset.mem_image_of_mem _ (Finset.mem_singleton_self w_a)), by group⟩
    have hρ_img : ρ.image (Γ.davisQuotientProj Λ) = τ.image Subtype.val :=
      (Γ.image_proj_image_mul' (Subgroup.inv_mem _ hg₀) ρ₀).trans himg_ρ₀.symm
    have hρ_dist : ∀ x ∈ ρ, X.cubicalDist w₀ x ≤ 2 := fun x hx ↦ by
      obtain ⟨qx, -, hqx_val⟩ := Finset.mem_image.mp (hρ_img ▸ Finset.mem_image_of_mem _ hx)
      obtain ⟨x', hx'_dist, hx'_proj⟩ := hball_lift qx.2.2
      have h1 := Γ.length_inv_mul_le_two_card_of_cubicalDist_le_two hw_a_dist
      have h2 := Γ.length_inv_mul_le_card_of_mem_davisCube hρ hw_a_ρ hx
      have hlen_x : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) ≤ 3 * Nat.card V := by
        rw [show w₀⁻¹ * x = (w₀⁻¹ * w_a) * (w_a⁻¹ * x) by group]
        exact (Γ.rightAngledCoxeterSystem.length_mul_le _ _).trans (by omega)
      exact (hsep hlen_x hx'_dist (hqx_val.symm.trans hx'_proj.symm)) ▸ hx'_dist
    have hmap_eq : (τ.map eqvVert.symm.toEmbedding).image Subtype.val = ρ := by
      ext x; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
      refine ⟨?_, fun hxρ ↦ ?_⟩
      · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
        obtain ⟨y, hyρ, hyq⟩ := Finset.mem_image.mp (hρ_img ▸ Finset.mem_image_of_mem _ hq)
        have : eqvVert.symm q =
            ⟨y, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ y, hρ_dist y hyρ⟩ :=
          eqvVert.symm_apply_eq.mpr (Subtype.ext hyq.symm)
        rwa [this]
      · obtain ⟨q, hqτ, hqx⟩ :=
          Finset.mem_image.mp (hρ_img ▸ Finset.mem_image_of_mem _ hxρ)
        have : eqvVert.symm q =
            ⟨x, Γ.connected_cubicalAdjGraph_davisCubeComplex w₀ x, hρ_dist x hxρ⟩ :=
          eqvVert.symm_apply_eq.mpr (Subtype.ext hqx)
        exact ⟨eqvVert.symm q, ⟨q, hqτ, rfl⟩, congrArg Subtype.val this⟩
    rw [AbstractCubeComplex.mem_cubicalBall_iff, mem_davisCubeComplex_iff, hmap_eq]; exact hρ
  exact
    { toFun := fun σ ↦ ⟨σ.1.map eqvVert.toEmbedding, by
        have hσ := (AbstractCubeComplex.mem_cubicalBall_iff.mp σ.2)
        rw [AbstractCubeComplex.mem_cubicalBall_iff, mem_davisQuotientCubeComplex_iff]
        have heq : (σ.1.map eqvVert.toEmbedding).image Subtype.val =
            (σ.1.image Subtype.val).image (Γ.davisQuotientProj Λ) := by
          ext q; simp only [Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding]
          exact ⟨fun ⟨_, ⟨u, hu, rfl⟩, hqu⟩ ↦ ⟨u.1, ⟨u, hu, rfl⟩, hqu⟩,
            fun ⟨_, ⟨u, hu, rfl⟩, hqu⟩ ↦ ⟨eqvVert u, ⟨u, hu, rfl⟩, hqu⟩⟩
        rw [heq]; exact ⟨σ.1.image Subtype.val, hσ, rfl⟩⟩
      invFun := fun τ ↦ ⟨τ.1.map eqvVert.symm.toEmbedding, heqv_lift τ.1 τ.2⟩
      left_inv := fun σ ↦ Subtype.ext (by ext u; simp)
      right_inv := fun τ ↦ Subtype.ext (by ext q; simp)
      map_rel_iff' := fun {σ₁ σ₂} ↦ by
        change σ₁.1.map eqvVert.toEmbedding ⊆
          σ₂.1.map eqvVert.toEmbedding ↔ σ₁.1 ⊆ σ₂.1
        exact Finset.map_subset_map }

/-- For finite `V`, if `Λ` is normal, torsion-free, and avoids nontrivial elements of length
`≤ 5 * Nat.card V`, then the geometric realization of the cubical `2`-ball around any vertex
in `Γ.davisQuotientCubeComplex` is contractible. -/
theorem contractibleSpace_realization_davisQuotientCubeComplex_cubicalBall_two [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (hr5 : ∀ g ∈ Λ, g ≠ 1 → 5 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (q₀ : Γ.DavisQuotientVertex Λ) :
    ContractibleSpace
      ((Γ.davisQuotientCubeComplex hnorm htf hr).cubicalBall
        2 q₀).barycentricSubdivision.Realization := by
  obtain ⟨w₀, rfl⟩ := Γ.davisQuotientProj_surjective Λ q₀
  have he : (Γ.davisCubeComplex.cubicalBall 2 w₀).barycentricSubdivision.Realization ≃ₜ
      ((Γ.davisQuotientCubeComplex hnorm htf hr).cubicalBall 2
        (Γ.davisQuotientProj Λ w₀)).barycentricSubdivision.Realization :=
    realizationHomeomorphOfSimplicialEquiv (orderComplexSimplicialEquiv
      (Γ.davisQuotientCubeComplexCubicalBallTwoOrderIso hnorm htf hr hr5 w₀))
  exact he.contractibleSpace_iff.mp
    (Γ.contractibleSpace_realization_davisCubeComplex_cubicalBall_two w₀)

/-- For finite `V`, if `Γ.cliqueComplex` is flag-no-square and `Λ` is normal, torsion-free,
and avoids nontrivial elements of length `≤ 5 * Nat.card V`, then `Γ.davisQuotientCubeComplex`
is `5`-large. -/
theorem davisQuotientCubeComplex_isFiveLarge [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (hr5 : ∀ g ∈ Λ, g ≠ 1 → 5 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (h : Γ.cliqueComplex.IsFlagNoSquare) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).IsFiveLarge :=
  isFiveLarge_iff.mpr ⟨Γ.davisQuotientCubeComplex_isLocallyFiveLarge hnorm htf hr h,
    fun q₀ ↦ Γ.contractibleSpace_realization_davisQuotientCubeComplex_cubicalBall_two
      hnorm htf hr hr5 q₀⟩

end CubicalTwoBallsAndFiveLarge

/-! ### 4. Separation Properties (`NoIsolatedCorners`, `NoDisconnectingCubes`) -/

section SeparationProperties

variable {V : Type*} (Γ : SimpleGraph V)

/-- For finite `V`, if `Γ` is not a complete graph and `Λ` is normal, torsion-free, and avoids
nontrivial elements of length `≤ 2 * Nat.card V`, then `Γ.davisQuotientCubeComplex` has no
isolated corners. -/
theorem davisQuotientCubeComplex_noIsolatedCorners [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (hnc : ¬ Γ.IsClique (Set.univ : Set V)) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).NoIsolatedCorners := by
  have h2 : 2 ≤ Nat.card V := by
    by_contra hlt
    refine hnc fun x _ y _ hxy ↦ ?_
    let : Fintype V := Fintype.ofFinite V
    have hcard : 1 < Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨x, y, hxy⟩
    rw [← Nat.card_eq_fintype_card] at hcard
    omega
  have hr1 : ∀ g ∈ Λ, g ≠ 1 → Nat.card V + 1 < Γ.rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt (by omega) (hr g hg hg1)
  exact noIsolatedCorners_iff.mpr fun τ hτ q hq ↦ by
    rw [oneSkeleton_davisQuotientCubeComplex]
    exact Γ.no_isolated_corners_davisQuotientCubes hnorm htf hr1 hnc
      ((mem_davisQuotientCubeComplex_iff Γ hnorm htf hr).mp hτ) hq

/-- For finite `V`, if every clique complement `Γ \ S` is connected and `Λ` is normal,
torsion-free, and avoids nontrivial elements of length `≤ 4 * Nat.card V + 4`, then
`Γ.davisQuotientCubeComplex` has no disconnecting cubes. -/
theorem davisQuotientCubeComplex_noDisconnectingCubes [Finite V]
    {Λ : Subgroup Γ.RightAngledCoxeterGroup} (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    (hr4 : ∀ g ∈ Λ, g ≠ 1 → 4 * Nat.card V + 4 < Γ.rightAngledCoxeterSystem.length g)
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).NoDisconnectingCubes := by
  classical
  have hnc : ¬ Γ.IsClique (Set.univ : Set V) := fun hcl ↦ by
    let : Fintype V := Fintype.ofFinite V
    obtain ⟨c, hc⟩ := (hconn Finset.univ (by simpa using hcl)).nonempty
    simp at hc
  exact noDisconnectingCubes_iff.mpr fun τ hτ ↦ by
    have hτ' : τ ∈ Γ.davisQuotientCubes Λ :=
      (mem_davisQuotientCubeComplex_iff Γ hnorm htf hr).mp hτ
    obtain ⟨q₀, hq₀⟩ := Γ.nonempty_of_mem_davisQuotientCubes hτ'
    obtain ⟨q₁, _, hq₁⟩ := (noIsolatedCorners_iff.mp
      (Γ.davisQuotientCubeComplex_noIsolatedCorners hnorm htf hr hnc)) τ hτ q₀ hq₀
    have : Nonempty { q : Γ.DavisQuotientVertex Λ | q ∉ τ } := ⟨⟨q₁, hq₁⟩⟩
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨γ, hγ⟩ :=
      Γ.no_disconnecting_cubes_davisQuotientCubes hnorm htf hr4 hconn hτ' a.2 b.2
    rw [oneSkeleton_davisQuotientCubeComplex]
    exact exists_walk_induce_of_support γ a.2 b.2 hγ

end SeparationProperties

/-! ### 5. Cohomological Dimension and Virtual Cohomological Dimension Bridge -/

section CohomologicalDimensionBridge

/-- Homeomorphism between the geometric realization of
`(Γ.davisQuotientCubeComplex ...).barycentricSubdivision` and `Γ.DavisQuotientSpace Λ`. -/
def davisQuotientCubeComplexBarycentricSubdivisionHomeo
    {V : Type*} (Γ : SimpleGraph V) [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g) :
    (Γ.davisQuotientCubeComplex hnorm htf hr).barycentricSubdivision.Realization ≃ₜ
      Γ.DavisQuotientSpace Λ :=
  realizationHomeomorphOfSimplicialEquiv (orderComplexSimplicialEquiv (OrderIso.refl _))

/-- If `Λ` has integral cohomological dimension at most `m`, then `Γ.DavisQuotientSpace Λ` has
singular cohomological dimension at most `m`. -/
theorem hasCohomDimLE_davisQuotientSpace_of_hasCohomologicalDimensionLE {V : Type}
    (Γ : SimpleGraph V) [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {m : ℕ} (hΛ : Rep.HasCohomologicalDimensionLE ℤ Λ m) :
    (TopCat.of (Γ.DavisQuotientSpace Λ)).HasCohomDimLE m := by
  rw [TopCat.hasCohomDimLE_iff_isZero]
  intro k hk
  let eL : ULift.{0} ℤ ≃ₗ[ℤ] ℤ :=
    { toFun := ULift.down, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let isoCoeff := (TopCat.of (Γ.DavisQuotientSpace Λ)).singularCohomologyChainCoefficientIso ℤ
    (ModuleCat.of ℤ (ULift.{0} ℤ)) eL.symm.toModuleIso k
  let isoGrp := Γ.singularCohomologyQuotientIsoGroupCohomology hnorm htf hr (ULift.{0} ℤ) k
  have hzero : Limits.IsZero (groupCohomology (Rep.trivial ℤ Λ (ULift.{0} ℤ)) k) :=
    Rep.hasCohomologicalDimensionLE_iff.mp hΛ (Rep.trivial ℤ Λ (ULift.{0} ℤ)) k hk
  exact (hzero.of_iso isoGrp).of_iso isoCoeff

/-- If `Λ` has integral cohomological dimension at most `m`, then the realization of
`(Γ.davisQuotientCubeComplex ...).barycentricSubdivision` has singular cohomological dimension
at most `m`. -/
theorem hasCohomDimLE_davisQuotientCubeComplex_of_hasCohomologicalDimensionLE {V : Type}
    (Γ : SimpleGraph V) [Finite V] {Λ : Subgroup Γ.RightAngledCoxeterGroup}
    (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
    (hr : ∀ g ∈ Λ, g ≠ 1 → 2 * Nat.card V < Γ.rightAngledCoxeterSystem.length g)
    {m : ℕ} (hΛ : Rep.HasCohomologicalDimensionLE ℤ Λ m) :
    (TopCat.of (Γ.davisQuotientCubeComplex hnorm htf
      hr).barycentricSubdivision.Realization).HasCohomDimLE m :=
  (Γ.hasCohomDimLE_davisQuotientSpace_of_hasCohomologicalDimensionLE
    hnorm htf hr hΛ).of_homeomorph
    (Γ.davisQuotientCubeComplexBarycentricSubdivisionHomeo hnorm htf hr)

/-- If a finite-index subgroup `Λ ≤ W(Γ)` has integral cohomological dimension at most `m`, then
`W(Γ)` has virtual integral cohomological dimension at most `m`. -/
theorem hasVirtualCohomologicalDimensionLE_racg_of_hasCohomologicalDimensionLE {V : Type}
    (Γ : SimpleGraph V) {Λ : Subgroup Γ.RightAngledCoxeterGroup} [Λ.FiniteIndex]
    {m : ℕ} (hΛ : Rep.HasCohomologicalDimensionLE ℤ Λ m) :
    TauCeti.TateCohomology.HasVirtualCohomologicalDimensionLE ℤ Γ.RightAngledCoxeterGroup m :=
  ⟨Λ, inferInstance, Rep.hasCohomologicalDimensionLE_iff.mp hΛ⟩

end CohomologicalDimensionBridge

/-! ### 6. Nontrivial Positive Witness -/

section Witness

private lemma sub_eq_one_or_four_of_adj_cycleGraph_five :
    ∀ a b : Fin 5, (cycleGraph 5).Adj a b → b - a = 1 ∨ b - a = 4 := by
  decide

private lemma hasChordalFourCycles_cycleGraph_five :
    (cycleGraph 5).HasChordalFourCycles := by
  intro v₀ v₁ v₂ v₃ _ h02 _ _ h13 _ a01 a12 a23 a30
  have hne2 : v₂ - v₀ ≠ 0 := fun h ↦ h02 (sub_eq_zero.mp h).symm
  have hne3 : v₃ - v₁ ≠ 0 := fun h ↦ h13 (sub_eq_zero.mp h).symm
  have hadd2 : (v₁ - v₀) + (v₂ - v₁) = v₂ - v₀ := by abel
  have hadd3 : (v₂ - v₁) + (v₃ - v₂) = v₃ - v₁ := by abel
  have hsum : (v₁ - v₀) + (v₂ - v₁) + (v₃ - v₂) + (v₀ - v₃) = 0 := by abel
  rcases sub_eq_one_or_four_of_adj_cycleGraph_five v₀ v₁ a01 with h1 | h1 <;>
    rcases sub_eq_one_or_four_of_adj_cycleGraph_five v₁ v₂ a12 with h2 | h2 <;>
    rcases sub_eq_one_or_four_of_adj_cycleGraph_five v₂ v₃ a23 with h3 | h3 <;>
    rcases sub_eq_one_or_four_of_adj_cycleGraph_five v₃ v₀ a30 with h4 | h4 <;>
    rw [h1, h2, h3, h4] at hsum <;>
    first
    | exact absurd hsum (by decide)
    | (rw [h1, h2] at hadd2; exact absurd hadd2.symm hne2)
    | (rw [h2, h3] at hadd3; exact absurd hadd3.symm hne3)

private lemma adj_cycleGraph_five_succ (x : Fin 5) : (cycleGraph 5).Adj x (x + 1) := by
  revert x; decide

private lemma adj_cycleGraph_five_pred (x : Fin 5) : (cycleGraph 5).Adj x (x + 4) := by
  revert x; decide

private lemma subset_pair_of_isClique_cycleGraph_five (S : Finset (Fin 5))
    (hS : (cycleGraph 5).IsClique (S : Set (Fin 5))) : ∃ x : Fin 5, S ⊆ {x, x + 1} := by
  revert S hS; decide

private lemma connected_induce_compl_cycleGraph_five (S : Finset (Fin 5))
    (hS : (cycleGraph 5).IsClique (S : Set (Fin 5))) :
    ((cycleGraph 5).induce (S : Set (Fin 5))ᶜ).Connected := by
  obtain ⟨x, hxS⟩ := subset_pair_of_isClique_cycleGraph_five S hS
  have hnot : ∀ c : Fin 5, c ≠ 0 → c ≠ 1 → x + c ∉ S := fun c hc0 hc1 h ↦ by
    rcases Finset.mem_insert.mp (hxS h) with h0 | h1
    · have : c = 0 := by rw [← add_sub_cancel_left x c, h0, sub_self]
      exact hc0 this
    · have : c = 1 := by
        rw [← add_sub_cancel_left x c, Finset.mem_singleton.mp h1, add_sub_cancel_left]
      exact hc1 this
  let V' := ↥(S : Set (Fin 5))ᶜ
  let G := (cycleGraph 5).induce (S : Set (Fin 5))ᶜ
  let c2 : V' := ⟨x + 2, hnot 2 (by decide) (by decide)⟩
  let c3 : V' := ⟨x + 3, hnot 3 (by decide) (by decide)⟩
  let c4 : V' := ⟨x + 4, hnot 4 (by decide) (by decide)⟩
  have r32 : G.Reachable c3 c2 :=
    SimpleGraph.Adj.reachable (by
      simpa [G, show x + 2 + 1 = x + 3 by abel] using (adj_cycleGraph_five_succ (x + 2)).symm)
  have r43 : G.Reachable c4 c3 :=
    SimpleGraph.Adj.reachable (by
      simpa [G, show x + 3 + 1 = x + 4 by abel] using (adj_cycleGraph_five_succ (x + 3)).symm)
  have hfin5 : ∀ y : Fin 5, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 := by decide
  have hto : ∀ u : V', G.Reachable u c2 := fun ⟨u, hu⟩ ↦ by
    rcases hfin5 (u - x) with h | h | h | h | h
    · have hux : u = x := eq_add_of_sub_eq' h |>.trans (add_zero x)
      subst hux
      exact (SimpleGraph.Adj.reachable (show G.Adj ⟨u, hu⟩ c4 from
        by simpa [G] using adj_cycleGraph_five_pred u)).trans (r43.trans r32)
    · have hux : u = x + 1 := eq_add_of_sub_eq' h
      subst hux
      exact SimpleGraph.Adj.reachable (by
        simpa [G, add_assoc] using adj_cycleGraph_five_succ (x + 1))
    · have hux : u = x + 2 := eq_add_of_sub_eq' h
      subst hux; exact SimpleGraph.Reachable.refl _
    · have hux : u = x + 3 := eq_add_of_sub_eq' h
      subst hux; exact r32
    · have hux : u = x + 4 := eq_add_of_sub_eq' h
      subst hux; exact r43.trans r32
  have : Nonempty V' := ⟨c2⟩
  exact ⟨fun u v ↦ (hto u).trans (hto v).symm⟩

/-- Positive `[Nontrivial]` witness: `cycleGraph 5` admits a torsion-free finite-index normal
subgroup `Λ ≤ W(C₅)` with `Nontrivial (DavisQuotientVertex Λ)` and
`Finite (DavisQuotientVertex Λ)` such that both `D_{C₅}` and `D_{C₅} / Λ` satisfy
`IsFiveLarge`, `NoIsolatedCorners`, and `NoDisconnectingCubes`. -/
theorem witness_davisQuotientCubeComplex_cycleGraph_five :
    ∃ (Λ : Subgroup (cycleGraph 5).RightAngledCoxeterGroup)
      (hnorm : Λ.Normal) (htf : IsMulTorsionFree Λ)
      (hr : ∀ g ∈ Λ, g ≠ 1 →
        2 * Nat.card (Fin 5) < (cycleGraph 5).rightAngledCoxeterSystem.length g),
      Λ.FiniteIndex ∧
      Nontrivial ((cycleGraph 5).DavisQuotientVertex Λ) ∧
      Finite ((cycleGraph 5).DavisQuotientVertex Λ) ∧
      (cycleGraph 5).davisCubeComplex.IsFiveLarge ∧
      (cycleGraph 5).davisCubeComplex.NoIsolatedCorners ∧
      (cycleGraph 5).davisCubeComplex.NoDisconnectingCubes ∧
      ((cycleGraph 5).davisQuotientCubeComplex hnorm htf hr).IsFiveLarge ∧
      ((cycleGraph 5).davisQuotientCubeComplex hnorm htf hr).NoIsolatedCorners ∧
      ((cycleGraph 5).davisQuotientCubeComplex hnorm htf hr).NoDisconnectingCubes := by
  obtain ⟨Λ, hnorm, hfin, htf, hr_big⟩ :=
    (cycleGraph 5).exists_torsionFree_quotient_subgroup_length_gt (5 * Nat.card (Fin 5) + 4)
  have hr : ∀ g ∈ Λ, g ≠ 1 →
      2 * Nat.card (Fin 5) < (cycleGraph 5).rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt (by omega) (hr_big g hg hg1)
  have hr4 : ∀ g ∈ Λ, g ≠ 1 →
      4 * Nat.card (Fin 5) + 4 < (cycleGraph 5).rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt (by omega) (hr_big g hg hg1)
  have hr5 : ∀ g ∈ Λ, g ≠ 1 →
      5 * Nat.card (Fin 5) < (cycleGraph 5).rightAngledCoxeterSystem.length g :=
    fun g hg hg1 ↦ lt_of_le_of_lt (by omega) (hr_big g hg hg1)
  have hflag : (cycleGraph 5).cliqueComplex.IsFlagNoSquare := by
    rw [AbstractSimplicialComplex.isFlagNoSquare_cliqueComplex_iff]
    exact hasChordalFourCycles_cycleGraph_five
  have hnc : ¬ (cycleGraph 5).IsClique (Set.univ : Set (Fin 5)) := fun h ↦ by
    have := h (Set.mem_univ (0 : Fin 5)) (Set.mem_univ 2) (by decide)
    revert this; decide
  have hconn : ∀ S : Finset (Fin 5), (cycleGraph 5).IsClique (S : Set (Fin 5)) →
      ((cycleGraph 5).induce (S : Set (Fin 5))ᶜ).Connected :=
    connected_induce_compl_cycleGraph_five
  have hnt : Nontrivial ((cycleGraph 5).DavisQuotientVertex Λ) := by
    refine ⟨⟨(cycleGraph 5).davisQuotientProj Λ 1,
      (cycleGraph 5).davisQuotientProj Λ ((cycleGraph 5).racgSimple 0), fun heq ↦ ?_⟩⟩
    obtain ⟨g, hg, hgx⟩ := ((cycleGraph 5).davisQuotientProj_eq_iff Λ).mp heq
    rw [mul_one] at hgx
    subst hgx
    have h1 : (cycleGraph 5).racgSimple (0 : Fin 5) ≠ 1 := by
      intro h0
      have := (cycleGraph 5).rightAngledCoxeterSystem.length_simple (0 : Fin 5)
      rw [← (cycleGraph 5).racgSimple_def, h0,
        (cycleGraph 5).rightAngledCoxeterSystem.length_one] at this
      omega
    have hlen := hr_big _ hg h1
    rw [(cycleGraph 5).racgSimple_def,
      (cycleGraph 5).rightAngledCoxeterSystem.length_simple] at hlen
    omega
  exact ⟨Λ, hnorm, htf, hr, hfin, hnt, (cycleGraph 5).finite_davisQuotientVertex Λ,
    (cycleGraph 5).davisCubeComplex_isFiveLarge hflag,
    (cycleGraph 5).davisCubeComplex_noIsolatedCorners hnc,
    (cycleGraph 5).davisCubeComplex_noDisconnectingCubes hconn,
    (cycleGraph 5).davisQuotientCubeComplex_isFiveLarge hnorm htf hr hr5 hflag,
    (cycleGraph 5).davisQuotientCubeComplex_noIsolatedCorners hnorm htf hr hnc,
    (cycleGraph 5).davisQuotientCubeComplex_noDisconnectingCubes hnorm htf hr hr4 hconn⟩

end Witness

end SimpleGraph
