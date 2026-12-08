/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Asplund.BanachFactor

import PaperLib.Analysis.SequenceSpace.UnilateralShift.Basic
import PaperLib.Topology.Baire.SigmaProduct

/-!
# Eyland–Sharp Open-Map Factor Theorem and Arbitrary Banach Products

This module establishes the Eyland–Sharp open-surjection factor theorem for weak Asplund and
Asplund locally convex spaces, Fréchet product factor projections, finite and arbitrary Cartesian
products of Asplund Banach spaces, concrete Asplund Banach space classes (finite-dimensional,
separable strong dual, Hilbert), and separation of weak Asplund from Asplund spaces on
$\ell^1(\mathbb{N})$.

## Main declarations

- `IsWeakAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective`,
  `IsAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective_isBoundCovering`,
  `IsWeakAsplundTVS.of_frechet_isOpenMap_surjective`,
  `IsAsplundTVS.of_frechet_isOpenMap_surjective_isBoundCovering`,
  `IsWeakAsplundTVS.of_banach_surjective`, `IsAsplundTVS.of_banach_surjective`,
  `IsWeakAsplundTVS.of_frechet_prod_left`, `IsWeakAsplundTVS.of_frechet_prod_right`,
  `IsAsplundTVS.of_frechet_prod_left`, `IsAsplundTVS.of_frechet_prod_right`.
- `VariationalAnalysis.IsAsplundSpace.prod`, `IsAsplundTVS.prod_of_banach`,
  `IsAsplundTVS.pi_of_finite_banach`, `IsAsplundTVS.pi_of_banach`.
- `IsAsplundTVS.of_finiteDimensional`, `IsAsplundTVS.of_separableSpace_strongDual`,
  `IsAsplundTVS.of_hilbert`, `not_isAsplundTVS_l1`, `not_isFrechetDiffTVS_l1`,
  `isWeakAsplundTVS_l1`, `isWeakAsplundTVS_and_not_isAsplundTVS_l1`.
-/

@[expose] public section

open Filter Set Metric ContinuousLinearMap Topology
open scoped Pointwise NNReal ENNReal

section EylandSharpFactor

private lemma HasTVSGateauxDerivAt.comp_add_left {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul 𝕜 F] {f : E → F} {f' : E →L[𝕜] F} {x₀ : E} (a : E)
    (hf : HasTVSGateauxDerivAt f f' (a + x₀)) :
    HasTVSGateauxDerivAt (fun x ↦ f (a + x)) f' x₀ := fun v ↦
  hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mpr <|
    (hasTVSDirDerivAt_iff_tendsto_inv_smul_sub.mp (hf v)).congr fun _ ↦ by simp [add_assoc]

private lemma eqOn_add_of_inseparable {Y : Type*} [AddCommGroup Y] [TopologicalSpace Y]
    [IsTopologicalAddGroup Y] {D : Set Y} (hDo : IsOpen D) {f : Y → ℝ}
    (hf_cont : ContinuousOn f D) {y₁ y₂ : Y} (hy₁ : y₁ ∈ D) (hinsep : Inseparable y₁ y₂) :
    IsOpen {z : Y | y₁ + z ∈ D} ∧ (0 : Y) ∈ {z : Y | y₁ + z ∈ D} ∧
      EqOn (fun z ↦ f (y₁ + z)) (fun z ↦ f (y₂ + z)) {z : Y | y₁ + z ∈ D} := by
  refine ⟨hDo.preimage (continuous_const_add y₁), by simpa using hy₁, fun z hz ↦ ?_⟩
  have ha : y₁ + z ∈ D := hz
  have hinsep_z : Inseparable (y₁ + z) (y₂ + z) :=
    hinsep.map (show Continuous fun y : Y ↦ y + z by fun_prop)
  have hnhds_eq : 𝓝 (y₁ + z) = 𝓝 (y₂ + z) := hinsep_z.nhds_eq
  have hb : y₂ + z ∈ D := mem_of_mem_nhds (hnhds_eq ▸ hDo.mem_nhds ha)
  exact tendsto_nhds_unique (hf_cont.continuousAt (hDo.mem_nhds ha))
    (hnhds_eq ▸ hf_cont.continuousAt (hDo.mem_nhds hb))

private lemma inseparable_tvsGateauxDifferentiableAt_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y] {D : Set Y}
    (hDo : IsOpen D) {f : Y → ℝ} (hf_cont : ContinuousOn f D) {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D) (hinsep : Inseparable y₁ y₂) :
    TVSGateauxDifferentiableAt ℝ f y₁ ↔ TVSGateauxDifferentiableAt ℝ f y₂ := by
  have haux : ∀ {a b : Y}, a ∈ D → Inseparable a b →
      TVSGateauxDifferentiableAt ℝ f a → TVSGateauxDifferentiableAt ℝ f b := by
    intro a b ha hab ⟨L, hL⟩
    obtain ⟨hUo, h0U, heq⟩ := eqOn_add_of_inseparable hDo hf_cont ha hab
    have h0a : HasTVSGateauxDerivAt (fun z ↦ f (a + z)) L 0 :=
      HasTVSGateauxDerivAt.comp_add_left (x₀ := 0) a (by simpa using hL)
    have h0b : HasTVSGateauxDerivAt (fun z ↦ f (b + z)) L 0 := h0a.congr_of_isOpen heq hUo h0U
    have hb : HasTVSGateauxDerivAt (fun w ↦ f (b + (-b + w))) L b :=
      HasTVSGateauxDerivAt.comp_add_left (x₀ := b) (-b) (by simpa using h0b)
    exact ⟨L, (funext fun w ↦ by simp : (fun w ↦ f (b + (-b + w))) = f) ▸ hb⟩
  exact ⟨haux hy₁ hinsep, haux hy₂ hinsep.symm⟩

private lemma inseparable_bornDifferentiableAt_iff {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    [TopologicalSpace Y] [IsTopologicalAddGroup Y] {D : Set Y}
    (hDo : IsOpen D) {f : Y → ℝ} (hf_cont : ContinuousOn f D) {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ D) (hy₂ : y₂ ∈ D) (hinsep : Inseparable y₁ y₂) :
    BornDifferentiableAt ℝ f y₁ ↔ BornDifferentiableAt ℝ f y₂ := by
  have haux : ∀ {a b : Y}, a ∈ D → Inseparable a b →
      BornDifferentiableAt ℝ f a → BornDifferentiableAt ℝ f b := by
    intro a b ha hab ⟨L, hL⟩
    obtain ⟨hUo, h0U, heq⟩ := eqOn_add_of_inseparable hDo hf_cont ha hab
    have h0a : HasBornFDerivAt (fun z ↦ f (a + z)) L 0 :=
      HasBornFDerivAt.comp_add_left (x₀ := 0) a (by simpa using hL)
    have h0b : HasBornFDerivAt (fun z ↦ f (b + z)) L 0 := h0a.congr_of_isOpen heq hUo h0U
    have hb : HasBornFDerivAt (fun w ↦ f (b + (-b + w))) L b :=
      HasBornFDerivAt.comp_add_left (x₀ := b) (-b) (by simpa using h0b)
    exact ⟨L, (funext fun w ↦ by simp : (fun w ↦ f (b + (-b + w))) = f) ▸ hb⟩
  exact ⟨haux hy₁ hinsep, haux hy₂ hinsep.symm⟩

/-- **Eyland–Sharp open-map factor theorem (weak Asplund case)**: if `X` is a completely
pseudometrizable weak Asplund real TVS, `Y` is a real TVS, and `T : X →L[ℝ] Y` is an open
surjective continuous linear map, then `Y` is a weak Asplund TVS. -/
theorem IsWeakAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] (T : X →L[ℝ] Y) (hopen : IsOpenMap T) (hsurj : Function.Surjective T)
    [IsWeakAsplundTVS X] : IsWeakAsplundTVS Y where
  exists_dense_isGδ_tvsGateauxDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩; rcases hsurj y₀ with ⟨x₀, rfl⟩
    obtain ⟨G', hG'δ, hG'd, hG'⟩ :=
      IsWeakAsplundTVS.exists_dense_isGδ_tvsGateauxDifferentiableAt
        (T.continuous.isOpen_preimage D hDo) ⟨x₀, hy₀⟩ (hDc.linear_preimage T.toLinearMap)
        (hf_cont.comp T.continuous.continuousOn (mapsTo_preimage T D))
        (hf_conv.comp_linearMap T.toLinearMap)
    let Ω : Set Y := {y : Y | TVSGateauxDifferentiableAt ℝ f y}
    exact hopen.exists_isGδ_dense_subset_of_preimage (Ω := Ω) T.continuous hsurj hDo
      (fun _ h₁ _ h₂ h ↦ inseparable_tvsGateauxDifferentiableAt_iff hDo hf_cont h₁ h₂ h)
      ⟨G', hG'δ, hG'd, fun x hx ↦
        (tvsGateauxDifferentiableAt_comp_iff_of_isOpenMap hopen hsurj).mp (hG' x hx)⟩

/-- **Eyland–Sharp open-map factor theorem (Asplund case)**: if `X` is a completely
pseudometrizable Asplund real TVS, `Y` is a real TVS, and `T : X →L[ℝ] Y` is an open, surjective,
bound-covering continuous linear map, then `Y` is an Asplund TVS. -/
theorem IsAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective_isBoundCovering
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [ContinuousSMul ℝ X]
    [TopologicalSpace.IsCompletelyPseudoMetrizableSpace X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (T : X →L[ℝ] Y) (hopen : IsOpenMap T) (hsurj : Function.Surjective T)
    (hcov : T.IsBoundCovering) [IsAsplundTVS X] : IsAsplundTVS Y where
  exists_dense_isGδ_bornDifferentiableAt D hDo hDne hDc f hf_cont hf_conv := by
    rcases hDne with ⟨y₀, hy₀⟩; rcases hsurj y₀ with ⟨x₀, rfl⟩
    obtain ⟨G', hG'δ, hG'd, hG'⟩ :=
      IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt
        (T.continuous.isOpen_preimage D hDo) ⟨x₀, hy₀⟩ (hDc.linear_preimage T.toLinearMap)
        (hf_cont.comp T.continuous.continuousOn (mapsTo_preimage T D))
        (hf_conv.comp_linearMap T.toLinearMap)
    let Ω : Set Y := {y : Y | BornDifferentiableAt ℝ f y}
    exact hopen.exists_isGδ_dense_subset_of_preimage (Ω := Ω) T.continuous hsurj hDo
      (fun _ h₁ _ h₂ h ↦ inseparable_bornDifferentiableAt_iff hDo hf_cont h₁ h₂ h)
      ⟨G', hG'δ, hG'd, fun x hx ↦
        (bornDifferentiableAt_comp_iff_of_isBoundCovering hopen hsurj hcov).mp (hG' x hx)⟩

/-- **Eyland–Sharp open-map factor theorem for Fréchet spaces (weak Asplund case)**: every open
continuous linear quotient of a weak Asplund real Fréchet space is a weak Asplund TVS. -/
theorem IsWeakAsplundTVS.of_frechet_isOpenMap_surjective
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    [ContinuousSMul ℝ Y] (T : X →L[ℝ] Y) (hopen : IsOpenMap T) (hsurj : Function.Surjective T)
    [IsWeakAsplundTVS X] : IsWeakAsplundTVS Y := by
  have := hX.isCompletelyMetrizableSpace
  exact IsWeakAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective T hopen hsurj

/-- **Eyland–Sharp open-map factor theorem for Fréchet spaces (Asplund case)**: every open,
bound-covering continuous linear quotient of an Asplund real Fréchet space is an Asplund TVS. -/
theorem IsAsplundTVS.of_frechet_isOpenMap_surjective_isBoundCovering
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
    (T : X →L[ℝ] Y) (hopen : IsOpenMap T) (hsurj : Function.Surjective T)
    (hcov : T.IsBoundCovering) [IsAsplundTVS X] : IsAsplundTVS Y := by
  have := hX.isCompletelyMetrizableSpace
  exact IsAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective_isBoundCovering
    T hopen hsurj hcov

/-- Every continuous linear surjective image of a weak Asplund real Banach space onto a real Banach
space is a weak Asplund TVS (by the Banach open mapping theorem). -/
theorem IsWeakAsplundTVS.of_banach_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hsurj : Function.Surjective T) [IsWeakAsplundTVS X] : IsWeakAsplundTVS Y :=
  IsWeakAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective T (T.isOpenMap hsurj) hsurj

/-- Every continuous linear surjective image of an Asplund real Banach space onto a real Banach
space is an Asplund TVS (by the Banach open mapping theorem and seminormed bound-covering). -/
theorem IsAsplundTVS.of_banach_surjective
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (T : X →L[ℝ] Y) (hsurj : Function.Surjective T) [IsAsplundTVS X] : IsAsplundTVS Y :=
  IsAsplundTVS.of_isCompletelyPseudoMetrizable_isOpenMap_surjective_isBoundCovering T
    (T.isOpenMap hsurj) hsurj (ContinuousLinearMap.isBoundCovering_of_isOpenMap_seminormed
      (T.isOpenMap hsurj))

/-- Left factor permanence of `IsWeakAsplundTVS` for a product of real Fréchet spaces. -/
theorem IsWeakAsplundTVS.of_frechet_prod_left
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [hY : IsFrechetSpace ℝ Y] [Nonempty Y]
    [IsWeakAsplundTVS (X × Y)] : IsWeakAsplundTVS X := by
  have : IsFrechetSpace ℝ (X × Y) := IsFrechetSpace.prod
  have := hX.isUniformAddGroup; obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact IsWeakAsplundTVS.of_frechet_isOpenMap_surjective (ContinuousLinearMap.fst ℝ X Y)
    isOpenMap_fst fun x ↦ ⟨(x, y₀), rfl⟩

/-- Right factor permanence of `IsWeakAsplundTVS` for a product of real Fréchet spaces. -/
theorem IsWeakAsplundTVS.of_frechet_prod_right
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [hY : IsFrechetSpace ℝ Y] [Nonempty X]
    [IsWeakAsplundTVS (X × Y)] : IsWeakAsplundTVS Y := by
  have : IsFrechetSpace ℝ (X × Y) := IsFrechetSpace.prod
  have := hY.isUniformAddGroup; obtain ⟨x₀⟩ := ‹Nonempty X›
  exact IsWeakAsplundTVS.of_frechet_isOpenMap_surjective (ContinuousLinearMap.snd ℝ X Y)
    isOpenMap_snd fun y ↦ ⟨(x₀, y), rfl⟩

/-- Left factor permanence of `IsAsplundTVS` for a product of real Fréchet spaces. -/
theorem IsAsplundTVS.of_frechet_prod_left
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [hY : IsFrechetSpace ℝ Y] [Nonempty Y]
    [IsAsplundTVS (X × Y)] : IsAsplundTVS X := by
  have : IsFrechetSpace ℝ (X × Y) := IsFrechetSpace.prod
  have := hX.isUniformAddGroup; obtain ⟨y₀⟩ := ‹Nonempty Y›
  exact IsAsplundTVS.of_frechet_isOpenMap_surjective_isBoundCovering
    (ContinuousLinearMap.fst ℝ X Y) isOpenMap_fst (fun x ↦ ⟨(x, y₀), rfl⟩)
    (ContinuousLinearMap.isBoundCovering_fst ℝ X Y)

/-- Right factor permanence of `IsAsplundTVS` for a product of real Fréchet spaces. -/
theorem IsAsplundTVS.of_frechet_prod_right
    {X Y : Type*} [AddCommGroup X] [Module ℝ X] [UniformSpace X] [hX : IsFrechetSpace ℝ X]
    [AddCommGroup Y] [Module ℝ Y] [UniformSpace Y] [hY : IsFrechetSpace ℝ Y] [Nonempty X]
    [IsAsplundTVS (X × Y)] : IsAsplundTVS Y := by
  have : IsFrechetSpace ℝ (X × Y) := IsFrechetSpace.prod
  have := hY.isUniformAddGroup; obtain ⟨x₀⟩ := ‹Nonempty X›
  exact IsAsplundTVS.of_frechet_isOpenMap_surjective_isBoundCovering
    (ContinuousLinearMap.snd ℝ X Y) isOpenMap_snd (fun y ↦ ⟨(x₀, y), rfl⟩)
    (ContinuousLinearMap.isBoundCovering_snd ℝ X Y)

private lemma separableSpace_strongDual_of_surjective_precomp'
    {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (T : Z →L[ℝ] E) (hsurj : Function.Surjective (fun G : StrongDual ℝ E ↦ G.comp T))
    [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    TopologicalSpace.SeparableSpace (StrongDual ℝ Z) := by
  let pre : StrongDual ℝ E →L[ℝ] StrongDual ℝ Z :=
    LinearMap.mkContinuous
      { toFun := fun G ↦ G.comp T
        map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
        map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl }
      ‖T‖ fun G ↦ (G.opNorm_comp_le T).trans_eq (mul_comm _ _)
  exact hsurj.denseRange.separableSpace pre.continuous

/-- Binary product permanence for `VariationalAnalysis.IsAsplundSpace`. -/
theorem VariationalAnalysis.IsAsplundSpace.prod {E₁ : Type*} {E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (h₁ : VariationalAnalysis.IsAsplundSpace E₁) (h₂ : VariationalAnalysis.IsAsplundSpace E₂) :
    VariationalAnalysis.IsAsplundSpace (E₁ × E₂) := fun Z _ ↦ by
  let Y₁ : Submodule ℝ E₁ := Z.map (LinearMap.fst ℝ E₁ E₂)
  let Y₂ : Submodule ℝ E₂ := Z.map (LinearMap.snd ℝ E₁ E₂)
  have hY₁_sep : TopologicalSpace.SeparableSpace Y₁ :=
    (show Function.Surjective (fun z : Z ↦ (⟨z.1.1, z.1, z.2, rfl⟩ : Y₁)) from
      fun ⟨_, z, hz, hEq⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hEq⟩).denseRange.separableSpace
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
  have hY₂_sep : TopologicalSpace.SeparableSpace Y₂ :=
    (show Function.Surjective (fun z : Z ↦ (⟨z.1.2, z.1, z.2, rfl⟩ : Y₂)) from
      fun ⟨_, z, hz, hEq⟩ ↦ ⟨⟨z, hz⟩, Subtype.ext hEq⟩).denseRange.separableSpace
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y₁) := h₁ Y₁ hY₁_sep
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ Y₂) := h₂ Y₂ hY₂_sep
  let sumL : (StrongDual ℝ Y₁ × StrongDual ℝ Y₂) →L[ℝ] StrongDual ℝ (Y₁ × Y₂) :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ φ.1.comp (ContinuousLinearMap.fst ℝ Y₁ Y₂) +
          φ.2.comp (ContinuousLinearMap.snd ℝ Y₁ Y₂)
        map_add' := fun φ ψ ↦ ContinuousLinearMap.ext fun u ↦ by
          change (φ.1 + ψ.1) u.1 + (φ.2 + ψ.2) u.2 =
            (φ.1 u.1 + φ.2 u.2) + (ψ.1 u.1 + ψ.2 u.2)
          rw [add_apply, add_apply]; ring
        map_smul' := fun c φ ↦ ContinuousLinearMap.ext fun u ↦ by
          change (c • φ.1) u.1 + (c • φ.2) u.2 = c • (φ.1 u.1 + φ.2 u.2)
          rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul]; ring } 2
      fun φ ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
        have h1 : ‖φ.1 u.1 + φ.2 u.2‖ ≤ ‖φ.1 u.1‖ + ‖φ.2 u.2‖ := norm_add_le _ _
        have h2 : ‖φ.1 u.1‖ ≤ ‖φ‖ * ‖u‖ :=
          (φ.1.le_opNorm u.1).trans (mul_le_mul (norm_fst_le φ) (norm_fst_le u)
            (norm_nonneg _) (norm_nonneg _))
        have h3 : ‖φ.2 u.2‖ ≤ ‖φ‖ * ‖u‖ :=
          (φ.2.le_opNorm u.2).trans (mul_le_mul (norm_snd_le φ) (norm_snd_le u)
            (norm_nonneg _) (norm_nonneg _))
        change ‖φ.1 u.1 + φ.2 u.2‖ ≤ 2 * ‖φ‖ * ‖u‖; linarith
  have hsum_surj : Function.Surjective sumL := fun G ↦ by
    refine ⟨(G.comp (ContinuousLinearMap.inl ℝ Y₁ Y₂),
      G.comp (ContinuousLinearMap.inr ℝ Y₁ Y₂)), ?_⟩
    refine ContinuousLinearMap.ext fun u ↦ ?_
    change G (u.1, 0) + G (0, u.2) = G u
    rw [← G.map_add, Prod.mk_add_mk, add_zero, zero_add]
  have : TopologicalSpace.SeparableSpace (StrongDual ℝ (Y₁ × Y₂)) :=
    hsum_surj.denseRange.separableSpace sumL.continuous
  let emb : Z →ₗᵢ[ℝ] Y₁ × Y₂ :=
    { toLinearMap :=
        { toFun := fun z ↦ (⟨z.1.1, z.1, z.2, rfl⟩, ⟨z.1.2, z.1, z.2, rfl⟩)
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
      norm_map' := fun _ ↦ rfl }
  refine separableSpace_strongDual_of_surjective_precomp' emb.toContinuousLinearMap fun g ↦ ?_
  let M : Submodule ℝ (Y₁ × Y₂) := LinearMap.range emb.toLinearMap
  let eqv := LinearEquiv.ofInjective emb.toLinearMap emb.injective
  let gM : StrongDual ℝ M := LinearMap.mkContinuous (g.toLinearMap.comp eqv.symm.toLinearMap) ‖g‖
    fun m ↦ by
      have hm : emb (eqv.symm m) = m.1 := congrArg Subtype.val (eqv.apply_symm_apply m)
      have hnorm : ‖eqv.symm m‖ = ‖m‖ := (emb.norm_map _).symm.trans (congrArg norm hm)
      exact (g.le_opNorm (eqv.symm m)).trans_eq (by rw [hnorm])
  obtain ⟨G, hG, -⟩ := exists_extension_norm_eq M gM
  exact ⟨G, ContinuousLinearMap.ext fun z ↦
    (hG ⟨emb z, z, rfl⟩).trans (congrArg g (eqv.symm_apply_apply z))⟩

/-- Binary product of Asplund real Banach spaces is an Asplund TVS. -/
theorem IsAsplundTVS.prod_of_banach {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [CompleteSpace E₂]
    [IsAsplundTVS E₁] [IsAsplundTVS E₂] : IsAsplundTVS (E₁ × E₂) :=
  (isAsplundTVS_iff_isAsplundSpace (E₁ × E₂)).mpr <|
    ((isAsplundTVS_iff_isAsplundSpace E₁).mp ‹_›).prod
      ((isAsplundTVS_iff_isAsplundSpace E₂).mp ‹_›)

/-- Finite product of Asplund real Banach spaces is an Asplund TVS. -/
theorem IsAsplundTVS.pi_of_finite_banach {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, IsAsplundTVS (E i)] : IsAsplundTVS (∀ i, E i) := by
  have : Fintype ι := Fintype.ofFinite ι
  exact (isAsplundTVS_iff_isAsplundSpace (∀ i, E i)).mpr <|
    VariationalAnalysis.IsAsplundSpace.pi fun i ↦
      (isAsplundTVS_iff_isAsplundSpace (E i)).mp (by infer_instance)

/-- Arbitrary Cartesian product of Asplund real Banach spaces is an Asplund TVS: every continuous
convex function on an open subset of $\prod_{i \in \iota} E_i$ factors locally on open cylinders
through a finite Asplund Banach subproduct by Liouville constancy on bounded convex tails. -/
theorem IsAsplundTVS.pi_of_banach {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, CompleteSpace (E i)]
    [∀ i, IsAsplundTVS (E i)] : IsAsplundTVS (∀ i, E i) where
  exists_dense_isGδ_bornDifferentiableAt D hDo _ hDc f hf_cont hf_conv := by
    classical
    have : BaireSpace (∀ i, E i) := inferInstance
    have : BaireSpace D := hDo.baireSpace
    obtain ⟨G₀, hG₀δ, hG₀d, hG₀⟩ := exists_isGδ_dense_subset_of_forall_exists_open
      (Z := D) (Ω := {x : D | BornDifferentiableAt ℝ f x.1}) fun z₀ ↦ by
        have hf_at : ContinuousAt f z₀.1 := hf_cont.continuousAt (hDo.mem_nhds z₀.2)
        have hfb : {y : ℝ | |y - f z₀.1| < 1} ∈ 𝓝 (f z₀.1) := by
          simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (f z₀.1) zero_lt_one
        have hnhds : {x : ∀ i, E i | x ∈ D ∧ |f x - f z₀.1| < 1} ∈ 𝓝 z₀.1 :=
          Filter.inter_mem (hDo.mem_nhds z₀.2) (hf_at.preimage_mem_nhds hfb)
        obtain ⟨W, hW_sub, hW_open, hz₀W⟩ := mem_nhds_iff.mp hnhds
        obtain ⟨S, u, hu, hSu⟩ := isOpen_pi_iff.mp hW_open z₀.1 hz₀W
        have hball : ∀ i : ι, ∃ r > 0, (i ∈ S → Metric.ball (z₀.1 i) r ⊆ u i) := fun i ↦ by
          by_cases hi : i ∈ S
          · obtain ⟨r, hr, hru⟩ := Metric.isOpen_iff.mp (hu i hi).1 (z₀.1 i) (hu i hi).2
            exact ⟨r, hr, fun _ ↦ hru⟩
          · exact ⟨1, zero_lt_one, fun h ↦ (hi h).elim⟩
        choose r hr_pos hr_sub using hball
        let DS : Set (∀ i : S, E i.1) := {w | ∀ i : S, w i ∈ Metric.ball (z₀.1 i.1) (r i.1)}
        have hDS_open : IsOpen DS := by
          have heq : DS = Set.pi Set.univ fun i : S ↦ Metric.ball (z₀.1 i.1) (r i.1) := by
            ext w; simp [DS]
          exact heq ▸ isOpen_set_pi finite_univ fun i _ ↦ Metric.isOpen_ball
        have hDS_conv : Convex ℝ DS := fun w₁ hw₁ w₂ hw₂ a b ha hb hab i ↦
          (convex_ball (z₀.1 i.1) (r i.1)) (hw₁ i) (hw₂ i) ha hb hab
        let πS : (∀ i, E i) →L[ℝ] ∀ i : S, E i.1 :=
          { toFun := fun x i ↦ x i.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl
            cont := continuous_pi fun i ↦ continuous_apply i.1 }
        let σS : (∀ i : S, E i.1) →L[ℝ] ∀ i, E i :=
          { toFun := fun w i ↦ if hi : i ∈ S then w ⟨i, hi⟩ else 0
            map_add' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
            map_smul' := fun _ _ ↦ funext fun i ↦ by dsimp; split_ifs <;> simp
            cont := continuous_pi fun i ↦ by
              split_ifs with hi
              · exact continuous_apply (⟨i, hi⟩ : S)
              · exact continuous_const }
        let Tail := ∀ j : {j : ι // j ∉ S}, E j.1
        let τS : Tail → ∀ i, E i := fun t i ↦ if hi : i ∈ S then 0 else t ⟨i, hi⟩
        have hτS_cont : Continuous τS := continuous_pi fun i ↦ by
          dsimp [τS]; split_ifs with hi
          · exact continuous_const
          · exact continuous_apply (⟨i, hi⟩ : {j // j ∉ S})
        let Cyl : Set (∀ i, E i) := πS ⁻¹' DS
        have hCyl_open : IsOpen Cyl := hDS_open.preimage πS.continuous
        have hz₀_Cyl : z₀.1 ∈ Cyl := fun i ↦ Metric.mem_ball_self (hr_pos i.1)
        have hCyl_W : Cyl ⊆ W := fun x hx ↦
          hSu fun i hi ↦ hr_sub i (Finset.mem_coe.mp hi) (hx ⟨i, Finset.mem_coe.mp hi⟩)
        have hCyl_D : Cyl ⊆ D := fun x hx ↦ (hW_sub (hCyl_W hx)).1
        have hσ_mem : ∀ w ∈ DS, σS w ∈ Cyl := fun w hw i ↦ by simpa [πS, σS, i.2] using hw i
        have hfact : EqOn (fun x ↦ f (σS (πS x))) f Cyl := fun x hx ↦ by
          let merge : Tail → ∀ i, E i := fun t i ↦ if hi : i ∈ S then x i else t ⟨i, hi⟩
          have hm_Cyl : ∀ t, merge t ∈ Cyl := fun t i ↦ by simpa [πS, merge, i.2] using hx i
          have hg_conv : ConvexOn ℝ Set.univ (fun t : Tail ↦ f (merge t)) :=
            ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ by
              have hcomb : merge (a • t₁ + b • t₂) = a • merge t₁ + b • merge t₂ :=
                funext fun i ↦ by
                  dsimp [merge]; split_ifs with hi
                  · rw [← add_smul, hab, one_smul]
                  · rfl
              simpa only [smul_eq_mul, hcomb] using
                hf_conv.2 (hCyl_D (hm_Cyl t₁)) (hCyl_D (hm_Cyl t₂)) ha hb hab⟩
          have hg_bdd : BddAbove (Set.range fun t : Tail ↦ f (merge t)) :=
            ⟨f z₀.1 + 1, forall_mem_range.mpr fun t ↦
              by linarith [(abs_lt.mp (hW_sub (hCyl_W (hm_Cyl t))).2).2]⟩
          have hconst := hg_conv.eq_const_of_bddAbove hg_bdd 0 (fun j ↦ x j.1)
          have hm0 : merge 0 = σS (πS x) := funext fun _ ↦ rfl
          have hmx : merge (fun j ↦ x j.1) = x := funext fun _ ↦ by dsimp [merge]; split_ifs <;> rfl
          simpa only [hm0, hmx] using hconst
        have : IsAsplundTVS (∀ i : S, E i.1) := IsAsplundTVS.pi_of_finite_banach
        obtain ⟨GS, hGSδ, hGSd, hGS⟩ := IsAsplundTVS.exists_dense_isGδ_bornDifferentiableAt
          hDS_open ⟨πS z₀.1, hz₀_Cyl⟩ hDS_conv
          (hf_cont.comp σS.continuous.continuousOn fun w hw ↦ hCyl_D (hσ_mem w hw))
          ((hf_conv.comp_linearMap σS.toLinearMap).subset
            (fun w hw ↦ hCyl_D (hσ_mem w hw)) hDS_conv)
        let UD : Set D := {y : D | y.1 ∈ Cyl}
        have hUD_open : IsOpen UD := hCyl_open.preimage continuous_subtype_val
        let eUD : UD ≃ₜ DS × Tail :=
          { toFun := fun y ↦ (⟨πS y.1.1, y.2⟩, fun j ↦ y.1.1 j.1)
            invFun := fun p ↦
              ⟨⟨σS p.1.1 + τS p.2, hCyl_D fun i ↦ by simpa [πS, σS, τS, i.2] using p.1.2 i⟩,
                fun i ↦ by simpa [πS, σS, τS, i.2] using p.1.2 i⟩
            left_inv := fun y ↦ Subtype.ext <| Subtype.ext <| funext fun i ↦ by
              change σS (πS y.1.1) i + τS _ i = y.1.1 i
              dsimp [σS, τS, πS]; split_ifs <;> simp
            right_inv := fun ⟨w, t⟩ ↦ Prod.ext
              (Subtype.ext <| funext fun i ↦ by
                change (σS w.1 + τS t) i.1 = w.1 i; simp [σS, τS, i.2])
              (funext fun j ↦ by
                change (σS w.1 + τS t) j.1 = t j; simp [σS, τS, j.2])
            continuous_toFun :=
              ((πS.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk
                _).prodMk (continuous_pi fun j ↦
                  (continuous_apply j.1).comp (continuous_subtype_val.comp continuous_subtype_val))
            continuous_invFun := Continuous.subtype_mk (Continuous.subtype_mk
              ((σS.continuous.comp (continuous_subtype_val.comp continuous_fst)).add
                (hτS_cont.comp continuous_snd)) _) _ }
        let πUD : UD → DS := Prod.fst ∘ eUD
        refine ⟨UD, hUD_open, hz₀_Cyl, πUD ⁻¹' GS,
          hGSδ.preimage (continuous_fst.comp eUD.continuous),
          hGSd.preimage (isOpenMap_fst.comp eUD.isOpenMap), fun y hy ↦ ?_⟩
        exact ((hGS (πUD y) hy).comp_continuousLinearMap πS).congr_of_isOpen
          hfact hCyl_open y.2
    exact ⟨G₀, hG₀δ, hG₀d, fun x hx ↦ hG₀ hx⟩

/-- Every finite-dimensional real normed space is an Asplund TVS. -/
theorem IsAsplundTVS.of_finiteDimensional (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : IsAsplundTVS E := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact IsAsplundTVS.of_isAsplundSpace VariationalAnalysis.isAsplundSpace_of_finiteDimensional

/-- Every real Banach space with separable strong dual is an Asplund TVS. -/
theorem IsAsplundTVS.of_separableSpace_strongDual (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace (StrongDual ℝ E)] :
    IsAsplundTVS E :=
  IsAsplundTVS.of_isAsplundSpace VariationalAnalysis.isAsplundSpace_of_separableSpace_strongDual

/-- Every real Hilbert space is an Asplund TVS. -/
theorem IsAsplundTVS.of_hilbert (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : IsAsplundTVS H :=
  IsAsplundTVS.of_isAsplundSpace VariationalAnalysis.isAsplundSpace_of_hilbert

/-- The sequence space $\ell^1(\mathbb{N})$ is not an Asplund TVS. -/
theorem not_isAsplundTVS_l1 : ¬ IsAsplundTVS (lp (fun _ : ℕ ↦ ℝ) 1) :=
  mt (isAsplundTVS_iff_isAsplundSpace (lp (fun _ : ℕ ↦ ℝ) 1)).mp
    VariationalAnalysis.not_isAsplundSpace_l1

/-- The sequence space $\ell^1(\mathbb{N})$ is not a Fréchet differentiability space. -/
theorem not_isFrechetDiffTVS_l1 : ¬ IsFrechetDiffTVS (lp (fun _ : ℕ ↦ ℝ) 1) :=
  mt (isAsplundTVS_iff_isFrechetDiffTVS (lp (fun _ : ℕ ↦ ℝ) 1)).mpr not_isAsplundTVS_l1

/-- The separable Banach space $\ell^1(\mathbb{N})$ is a weak Asplund TVS by Sharp's theorem. -/
theorem isWeakAsplundTVS_l1 : IsWeakAsplundTVS (lp (fun _ : ℕ ↦ ℝ) 1) := by
  have : TopologicalSpace.SeparableSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
    SequenceSpace.separableSpace_lp_nat ℝ 1 ENNReal.one_ne_top
  exact IsWeakAsplundTVS.of_separableSpace_baireSpace (lp (fun _ : ℕ ↦ ℝ) 1)

/-- Concrete Banach separation of $\mathrm{WASP}$ from $\mathrm{ASP}$ and $\mathrm{FDS}$:
$\ell^1(\mathbb{N})$ is a weak Asplund space that fails to be an Asplund space. -/
theorem isWeakAsplundTVS_and_not_isAsplundTVS_l1 :
    IsWeakAsplundTVS (lp (fun _ : ℕ ↦ ℝ) 1) ∧ ¬ IsAsplundTVS (lp (fun _ : ℕ ↦ ℝ) 1) :=
  ⟨isWeakAsplundTVS_l1, not_isAsplundTVS_l1⟩

end EylandSharpFactor
