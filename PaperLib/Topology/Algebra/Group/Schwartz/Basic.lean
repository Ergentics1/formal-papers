/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Nuclear
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.Instances.ZMod

import Mathlib.Analysis.LocallyConvex.AbsConvexOpen
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.OperatorIdeal.Nuclear.Comparison

/-!
# Schwartz Topological Abelian Groups and Banaszczyk Nuclear Abelian Groups

This module formalizes **Schwartz topological abelian groups**
(Außenhofer–Chasco–Domínguez–Tarieladze 2007) and **Banaszczyk nuclear abelian groups**
(Banaszczyk 1991, Definition 7.1), together with their permanence properties and bridges to
Schwartz and nuclear locally convex spaces.

## Main declarations

- `AddCommGroup.nsmulShrink`: the multiples shrinking set
  `U_{(n)} = {x : G | ∀ k : ℕ, 1 ≤ k → k ≤ n → k • x ∈ U}`, with basic API
  (`nsmulShrink_def`, `mem_nsmulShrink_iff`, `nsmulShrink_zero`, `nsmulShrink_one`,
  `zero_mem_nsmulShrink`, `nsmulShrink_mono`, `nsmulShrink_anti`, `nsmulShrink_inter`,
  `nsmulShrink_prod`, `nsmulShrink_pi`, `AddMonoidHom.preimage_nsmulShrink`).
- `IsSchwartzGroup`: Schwartz topological abelian groups, together with `isSchwartzGroup_iff_pos`,
  permanence under discreteness (`of_discreteTopology`), continuous additive equivalences
  (`of_continuousAddEquiv`, `ContinuousAddEquiv.isSchwartzGroup_iff`), topological group embeddings
  and subgroups (`of_isInducing`, `addSubgroup`), binary and arbitrary products (`prod`, `pi`),
  and the bridge from real Schwartz locally convex spaces (`of_isSchwartzSpace`).
- `Submodule.KolmogorovDiamLe`: Kolmogorov diameter bound
  `d_k(X, Y) ≤ r` via `< k`-dimensional subspaces of a real vector space.
- `IsNuclearGroup`: Banaszczyk nuclear abelian groups, together with permanence under embeddings and
  subgroups (`of_isInducing`, `addSubgroup`), continuous additive equivalences
  (`of_continuousAddEquiv`, `ContinuousAddEquiv.isNuclearGroup_iff`), discreteness
  (`of_discreteTopology`), the implication `IsNuclearGroup.toIsSchwartzGroup`, and the bridge from
  real nuclear locally convex spaces (`IsNuclearSpace.toIsNuclearGroup`).
- Concrete positive and negative witnesses on `ℝ`, `ZMod 2`, and `lp (fun _ : ℕ ↦ ℝ) 2`:
  `isSchwartzGroup_real`, `isSchwartzGroup_zmod_two`, `not_isSchwartzGroup_lp_two`,
  `isNuclearGroup_real`, `isNuclearGroup_zmod_two`, `not_isNuclearGroup_lp_two`.
-/

@[expose] public section

universe u v

open Filter Set Topology
open scoped Pointwise ENNReal NNReal

/-! ### Multiples shrinking sets `U_{(n)}` -/

namespace AddCommGroup

section NsmulShrink

variable {G : Type*} [AddCommGroup G]

/-- The **`n`-th multiples shrinking set** `U_{(n)} = {x : G | ∀ k : ℕ, 1 ≤ k → k ≤ n → k • x ∈ U}`
of a subset `U` in an additive commutative group `G`. -/
def nsmulShrink (U : Set G) (n : ℕ) : Set G :=
  {x : G | ∀ k : ℕ, 1 ≤ k → k ≤ n → k • x ∈ U}

/-- Definitional expansion of `AddCommGroup.nsmulShrink`. -/
theorem nsmulShrink_def (U : Set G) (n : ℕ) :
    nsmulShrink U n = {x : G | ∀ k : ℕ, 1 ≤ k → k ≤ n → k • x ∈ U} := rfl

@[simp, grind =]
theorem mem_nsmulShrink_iff {U : Set G} {n : ℕ} {x : G} :
    x ∈ nsmulShrink U n ↔ ∀ k : ℕ, 1 ≤ k → k ≤ n → k • x ∈ U := Iff.rfl

@[simp]
theorem nsmulShrink_zero (U : Set G) : nsmulShrink U 0 = Set.univ := by
  ext x
  simp only [mem_nsmulShrink_iff, Set.mem_univ, iff_true]
  intro k hk1 hk0
  omega

@[simp]
theorem nsmulShrink_one (U : Set G) : nsmulShrink U 1 = U := by
  ext x
  simp only [mem_nsmulShrink_iff]
  refine ⟨fun h ↦ by simpa using h 1 le_rfl le_rfl, fun hx k hk1 hkl ↦ ?_⟩
  have hk : k = 1 := le_antisymm hkl hk1
  subst hk
  simpa using hx

/-- If `0 ∈ U`, then `0 ∈ nsmulShrink U n` for every `n : ℕ`. -/
theorem zero_mem_nsmulShrink {U : Set G} (h0 : (0 : G) ∈ U) (n : ℕ) :
    (0 : G) ∈ nsmulShrink U n := fun k _ _ ↦ by
  simpa using h0

/-- Monotonicity of `nsmulShrink` with respect to the base set. -/
@[gcongr]
theorem nsmulShrink_mono {U V : Set G} (hUV : U ⊆ V) (n : ℕ) :
    nsmulShrink U n ⊆ nsmulShrink V n := fun _ hx k hk1 hkn ↦ hUV (hx k hk1 hkn)

/-- Antitonicity of `nsmulShrink` with respect to the multiplicity parameter `n`. -/
theorem nsmulShrink_anti (U : Set G) {m n : ℕ} (hmn : m ≤ n) :
    nsmulShrink U n ⊆ nsmulShrink U m := fun _ hx k hk1 hkm ↦ hx k hk1 (hkm.trans hmn)

/-- `nsmulShrink` commutes with binary intersections. -/
theorem nsmulShrink_inter (U V : Set G) (n : ℕ) :
    nsmulShrink (U ∩ V) n = nsmulShrink U n ∩ nsmulShrink V n := by
  ext x
  simp only [Set.mem_inter_iff, mem_nsmulShrink_iff]
  exact ⟨fun h ↦ ⟨fun k hk1 hkn ↦ (h k hk1 hkn).1, fun k hk1 hkn ↦ (h k hk1 hkn).2⟩,
    fun ⟨hU, hV⟩ k hk1 hkn ↦ ⟨hU k hk1 hkn, hV k hk1 hkn⟩⟩

/-- If `U₂ - U₂ ⊆ U₁`, then `nsmulShrink U₂ n - nsmulShrink U₂ n ⊆ nsmulShrink U₁ n`. -/
theorem nsmulShrink_sub_subset {U₁ U₂ : Set G} (h : U₂ - U₂ ⊆ U₁) (n : ℕ) :
    nsmulShrink U₂ n - nsmulShrink U₂ n ⊆ nsmulShrink U₁ n := by
  rintro _ ⟨x, hx, y, hy, rfl⟩ k hk1 hkn
  rw [smul_sub]
  exact h (Set.sub_mem_sub (hx k hk1 hkn) (hy k hk1 hkn))

end NsmulShrink

/-- `nsmulShrink` commutes with binary Cartesian products. -/
theorem nsmulShrink_prod {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (U : Set G) (V : Set H) (n : ℕ) :
    nsmulShrink (U ×ˢ V) n = nsmulShrink U n ×ˢ nsmulShrink V n := by
  ext ⟨x, y⟩
  simp only [Set.mem_prod, mem_nsmulShrink_iff, Prod.smul_mk]
  exact ⟨fun h ↦ ⟨fun k hk1 hkn ↦ (h k hk1 hkn).1, fun k hk1 hkn ↦ (h k hk1 hkn).2⟩,
    fun ⟨hU, hV⟩ k hk1 hkn ↦ ⟨hU k hk1 hkn, hV k hk1 hkn⟩⟩

/-- `nsmulShrink` commutes with indexed Cartesian products `Set.pi`. -/
theorem nsmulShrink_pi {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (s : Set ι) (U : ∀ i, Set (G i)) (n : ℕ) :
    nsmulShrink (s.pi U) n = s.pi fun i ↦ nsmulShrink (U i) n := by
  ext x
  simp only [Set.mem_pi, mem_nsmulShrink_iff, Pi.smul_apply]
  exact ⟨fun h i hi k hk1 hkn ↦ h k hk1 hkn i hi, fun h k hk1 hkn i hi ↦ h i hi k hk1 hkn⟩

/-- Scaling a balanced set in a real vector space by `n⁻¹` lies inside its `n`-th multiples
shrinking set. -/
theorem inv_natCast_smul_subset_nsmulShrink {E : Type*} [AddCommGroup E] [Module ℝ E]
    {Y : Set E} (hY : Balanced ℝ Y) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ)⁻¹ • Y) ⊆ nsmulShrink Y n := by
  rintro _ ⟨y, hy, rfl⟩ k hk1 hkn
  have hn_pos : (0 : ℝ) < n := by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ k, smul_smul]
  refine hY.smul_mem ?_ hy
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← div_eq_mul_inv, div_le_one hn_pos]
  exact_mod_cast hkn

end AddCommGroup

namespace AddMonoidHom

/-- Preimage under an additive group homomorphism commutes with `AddCommGroup.nsmulShrink`. -/
theorem preimage_nsmulShrink {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (U : Set H) (n : ℕ) :
    f ⁻¹' AddCommGroup.nsmulShrink U n = AddCommGroup.nsmulShrink (f ⁻¹' U) n := by
  ext x
  simp [map_nsmul]

end AddMonoidHom

/-! ### Schwartz topological abelian groups -/

/-- A topological abelian group `G` is a **Schwartz topological group** (`IsSchwartzGroup G`) if
for every neighborhood `U` of `0`, there exists a neighborhood `V` of `0` such that for every
`n : ℕ`, `V` is covered by finitely many translates of the multiples shrinking set
`AddCommGroup.nsmulShrink U n`. -/
@[mk_iff]
class IsSchwartzGroup (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Prop where
  /-- Every neighborhood `U` of `0` admits a neighborhood `V` of `0` covered for every `n : ℕ` by
  finitely many translates of `AddCommGroup.nsmulShrink U n`. -/
  exists_nhds_subset_finset_add_nsmulShrink :
    ∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), ∀ n : ℕ,
      ∃ F : Finset G, V ⊆ (F : Set G) + AddCommGroup.nsmulShrink U n

/-- Characterization of `IsSchwartzGroup` quantifying only over positive multiplicities `1 ≤ n`. -/
theorem isSchwartzGroup_iff_pos {G : Type*} [AddCommGroup G] [TopologicalSpace G] :
    IsSchwartzGroup G ↔
      ∀ U ∈ 𝓝 (0 : G), ∃ V ∈ 𝓝 (0 : G), ∀ n : ℕ, 1 ≤ n →
        ∃ F : Finset G, V ⊆ (F : Set G) + AddCommGroup.nsmulShrink U n := by
  rw [isSchwartzGroup_iff]
  refine ⟨fun h U hU ↦ let ⟨V, hV, hcov⟩ := h U hU; ⟨V, hV, fun n _ ↦ hcov n⟩, fun h U hU ↦ ?_⟩
  obtain ⟨V, hV, hcov⟩ := h U hU
  refine ⟨V, hV, fun n ↦ ?_⟩
  rcases n with _ | n
  · refine ⟨{0}, fun v _ ↦ ⟨0, by simp, v, by simp, zero_add v⟩⟩
  · exact hcov (n + 1) (Nat.succ_pos n)

namespace IsSchwartzGroup

/-- Every discrete abelian group is a Schwartz topological group. -/
theorem of_discreteTopology {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : IsSchwartzGroup G := by
  refine ⟨fun U hU ↦ ⟨{(0 : G)}, isOpen_discrete _ |>.mem_nhds rfl, fun n ↦ ⟨{0}, ?_⟩⟩⟩
  rintro x (rfl : x = 0)
  exact ⟨0, by simp, 0, AddCommGroup.zero_mem_nsmulShrink (mem_of_mem_nhds hU) n, add_zero 0⟩

/-- `IsSchwartzGroup` transfers backwards along a continuous additive equivalence. -/
theorem of_continuousAddEquiv {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] [hH : IsSchwartzGroup H] (e : G ≃ₜ+ H) :
    IsSchwartzGroup G := by
  classical
  refine ⟨fun U hU ↦ ?_⟩
  have hU_H : e.symm ⁻¹' U ∈ 𝓝 (0 : H) :=
    (e.symm : H →ₜ+ G).continuous.continuousAt (by change U ∈ 𝓝 (e.symm 0); rwa [map_zero])
  obtain ⟨W, hW, hcov⟩ := hH.exists_nhds_subset_finset_add_nsmulShrink (e.symm ⁻¹' U) hU_H
  refine ⟨e ⁻¹' W, (e : G →ₜ+ H).continuous.continuousAt
    (by change W ∈ 𝓝 (e 0); rwa [map_zero]), fun n ↦ ?_⟩
  obtain ⟨F, hF⟩ := hcov n
  refine ⟨F.image e.symm, fun x hx ↦ ?_⟩
  obtain ⟨y, hyF, z, hz, hyz⟩ := hF hx
  refine ⟨e.symm y, Finset.mem_coe.mpr (Finset.mem_image_of_mem e.symm hyF), e.symm z, ?_, ?_⟩
  · have hpre := AddMonoidHom.preimage_nsmulShrink (e.symm : H →+ G) U n
    exact (Set.ext_iff.mp hpre z).mpr hz
  · change e.symm y + e.symm z = x
    rw [← map_add]
    exact (congrArg e.symm hyz).trans (e.symm_apply_apply x)

end IsSchwartzGroup

/-- A continuous additive equivalence preserves `IsSchwartzGroup`. -/
theorem ContinuousAddEquiv.isSchwartzGroup_iff {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] (e : G ≃ₜ+ H) :
    IsSchwartzGroup G ↔ IsSchwartzGroup H :=
  ⟨fun _ ↦ IsSchwartzGroup.of_continuousAddEquiv e.symm,
    fun _ ↦ IsSchwartzGroup.of_continuousAddEquiv e⟩

namespace IsSchwartzGroup

/-- A topological abelian group embedding into a Schwartz topological group (in particular, every
subgroup of a Schwartz topological group) is a Schwartz topological group. -/
theorem of_isInducing {G H : Type*} [AddCommGroup G] [TopologicalSpace G]
    [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H] [hH : IsSchwartzGroup H]
    (f : G →ₜ+ H) (hf : IsInducing f) : IsSchwartzGroup G := by
  classical
  refine ⟨fun U hU ↦ ?_⟩
  have hU_comap : U ∈ Filter.comap f (𝓝 (0 : H)) := by
    rw [← map_zero f, ← hf.nhds_eq_comap]
    exact hU
  obtain ⟨U₁, hU₁, hU₁_sub⟩ := Filter.mem_comap.mp hU_comap
  obtain ⟨W, hW, hW_add⟩ := exists_nhds_zero_half hU₁
  let U₂ : Set H := W ∩ (-W)
  have hU₂ : U₂ ∈ 𝓝 (0 : H) := Filter.inter_mem hW (neg_mem_nhds_zero H hW)
  have hU₂_sub : U₂ - U₂ ⊆ U₁ := by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    change a - b ∈ U₁
    rw [sub_eq_add_neg]
    exact hW_add a ha.1 (-b) hb.2
  obtain ⟨VH, hVH, hcov⟩ := hH.exists_nhds_subset_finset_add_nsmulShrink U₂ hU₂
  refine ⟨f ⁻¹' VH, f.continuous.continuousAt (by change VH ∈ 𝓝 (f 0); rwa [map_zero]), fun n ↦ ?_⟩
  obtain ⟨FH, hFH⟩ := hcov n
  let P : Set H :=
    {h ∈ (FH : Set H) | ((h +ᵥ AddCommGroup.nsmulShrink U₂ n) ∩ Set.range f).Nonempty}
  have hP_fin : P.Finite := (FH.finite_toSet.subset fun _ hh ↦ hh.1)
  have hchoose : ∀ h : P, ∃ g : G, f g ∈ (h.1 +ᵥ AddCommGroup.nsmulShrink U₂ n) := by
    rintro ⟨h, _, ⟨y, hy1, g, rfl⟩⟩
    exact ⟨g, hy1⟩
  choose g hg using hchoose
  let FG : Finset G := hP_fin.toFinset.attach.image fun h ↦ g ⟨h.1, hP_fin.mem_toFinset.mp h.2⟩
  refine ⟨FG, fun x hx ↦ ?_⟩
  obtain ⟨h, hhFH, w, hw, hfx⟩ := hFH hx
  have hhP : h ∈ P := by
    refine ⟨hhFH, f x, ?_, x, rfl⟩
    refine ⟨w, hw, ?_⟩
    change h + w = f x
    exact hfx
  let g₀ : G := g ⟨h, hhP⟩
  have hg₀_mem : g₀ ∈ FG := by
    refine Finset.mem_image.mpr ⟨⟨h, hP_fin.mem_toFinset.mpr hhP⟩, Finset.mem_attach _ _, rfl⟩
  obtain ⟨w', hw', hfg₀⟩ := hg ⟨h, hhP⟩
  change h + w' = f g₀ at hfg₀
  refine ⟨g₀, Finset.mem_coe.mpr hg₀_mem, x - g₀, ?_, ?_⟩
  · have hpre := AddMonoidHom.preimage_nsmulShrink f.toAddMonoidHom U₁ n
    refine AddCommGroup.nsmulShrink_mono hU₁_sub n ((Set.ext_iff.mp hpre (x - g₀)).mp ?_)
    change f (x - g₀) ∈ AddCommGroup.nsmulShrink U₁ n
    rw [map_sub, ← hfx, ← hfg₀, add_sub_add_left_eq_sub]
    exact AddCommGroup.nsmulShrink_sub_subset hU₂_sub n (Set.sub_mem_sub hw hw')
  · change g₀ + (x - g₀) = x
    exact add_sub_cancel g₀ x

/-- Every additive subgroup of a Schwartz topological group is a Schwartz topological group. -/
theorem addSubgroup {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    [IsSchwartzGroup H] (S : AddSubgroup H) : IsSchwartzGroup S :=
  of_isInducing ⟨S.subtype, continuous_subtype_val⟩ Topology.IsInducing.subtypeVal

/-- The binary product of two Schwartz topological groups is a Schwartz topological group. -/
theorem prod {G H : Type*} [AddCommGroup G] [TopologicalSpace G] [AddCommGroup H]
    [TopologicalSpace H] [hG : IsSchwartzGroup G] [hH : IsSchwartzGroup H] :
    IsSchwartzGroup (G × H) := by
  refine ⟨fun U hU ↦ ?_⟩
  rw [nhds_prod_eq] at hU
  obtain ⟨U₁, hU₁, U₂, hU₂, hU_sub⟩ := Filter.mem_prod_iff.mp hU
  obtain ⟨V₁, hV₁, hcov₁⟩ := hG.exists_nhds_subset_finset_add_nsmulShrink U₁ hU₁
  obtain ⟨V₂, hV₂, hcov₂⟩ := hH.exists_nhds_subset_finset_add_nsmulShrink U₂ hU₂
  refine ⟨V₁ ×ˢ V₂, ?_, fun n ↦ ?_⟩
  · rw [nhds_prod_eq]
    exact Filter.prod_mem_prod hV₁ hV₂
  · obtain ⟨F₁, hF₁⟩ := hcov₁ n
    obtain ⟨F₂, hF₂⟩ := hcov₂ n
    refine ⟨F₁ ×ˢ F₂, fun ⟨x, y⟩ ⟨hx, hy⟩ ↦ ?_⟩
    obtain ⟨a, ha, u₁, hu₁, rfl⟩ := hF₁ hx
    obtain ⟨b, hb, u₂, hu₂, rfl⟩ := hF₂ hy
    refine ⟨(a, b), ?_, (u₁, u₂), AddCommGroup.nsmulShrink_mono hU_sub n ?_, rfl⟩
    · exact Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨ha, hb⟩)
    · rw [AddCommGroup.nsmulShrink_prod]
      exact ⟨hu₁, hu₂⟩

/-- An arbitrary product of Schwartz topological groups is a Schwartz topological group. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, TopologicalSpace (G i)]
    [hG : ∀ i, IsSchwartzGroup (G i)] : IsSchwartzGroup (∀ i, G i) := by
  classical
  refine ⟨fun U hU ↦ ?_⟩
  rw [nhds_pi] at hU
  obtain ⟨I, t, ht, hU_sub⟩ := Filter.mem_pi'.mp hU
  choose V hV hcov using fun i ↦ (hG i).exists_nhds_subset_finset_add_nsmulShrink (t i) (ht i)
  refine ⟨(I : Set ι).pi V, ?_, fun n ↦ ?_⟩
  · rw [nhds_pi]
    exact Filter.mem_pi'.mpr ⟨I, V, hV, Subset.rfl⟩
  · choose F hF using fun i ↦ hcov i n
    let extend : (∀ i : I, G i) → (∀ i, G i) := fun f i ↦ if hi : i ∈ I then f ⟨i, hi⟩ else 0
    let Fpi : Finset (∀ i, G i) := (Fintype.piFinset fun i : I ↦ F i).image extend
    refine ⟨Fpi, fun x hx ↦ ?_⟩
    have hpick : ∀ i : I, ∃ f₀ ∈ F i.1, ∃ u₀ ∈ AddCommGroup.nsmulShrink (t i.1) n,
        f₀ + u₀ = x i.1 := fun i ↦ hF i.1 (hx i.1 i.2)
    choose f₀ hf₀ u₀ hu₀ hsum₀ using hpick
    let f : ∀ i, G i := extend f₀
    let u : ∀ i, G i := fun i ↦ if hi : i ∈ I then u₀ ⟨i, hi⟩ else x i
    refine ⟨f, ?_, u, AddCommGroup.nsmulShrink_mono hU_sub n ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f₀, Fintype.mem_piFinset.mpr hf₀, rfl⟩)
    · rw [AddCommGroup.nsmulShrink_pi]
      intro i hi
      dsimp only [u]
      split_ifs with hi'
      · exact hu₀ ⟨i, hi'⟩
      · exact absurd hi hi'
    · ext i
      dsimp only [Pi.add_apply, f, extend, u]
      split_ifs with his
      · exact hsum₀ ⟨i, his⟩
      · exact zero_add (x i)

/-- Every real Schwartz locally convex space is a Schwartz topological group. -/
theorem of_isSchwartzSpace {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [h : IsSchwartzSpace ℝ E] : IsSchwartzGroup E := by
  classical
  have := LocallyConvexSpace.toPolynormableSpace (𝕜 := ℝ) (E := E)
  refine ⟨fun U hU ↦ ?_⟩
  obtain ⟨p, hp_cont, hpU⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hU
  obtain ⟨q, hq_cont, hpq, hcomp⟩ := h.exists_le_isCompactOperator p hp_cont
  refine ⟨q.ball 0 1, q.ball_mem_nhds hq_cont one_pos, fun n ↦ ?_⟩
  have htot : TotallyBounded (p.toLocalCompletion '' (q.ball 0 1)) := by
    obtain ⟨K, hK, hK_sub⟩ := IsCompactOperator.image_closedBall_subset_compact hcomp 1
    refine hK.totallyBounded.subset (Set.Subset.trans ?_ hK_sub)
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨q.toLocalCompletion x, ?_, Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x⟩
    rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalCompletion]
    rw [Seminorm.mem_ball_zero] at hx
    exact hx.le
  let r : ℝ := 1 / (n + 1 : ℝ)
  have hr : 0 < r := by positivity
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded htot r hr
  choose g hgV hg_eq using fun z : t ↦ ht_sub z.2
  let F : Finset E := ht_fin.toFinset.attach.image fun z ↦ g ⟨z.1, ht_fin.mem_toFinset.mp z.2⟩
  refine ⟨F, fun x hx ↦ ?_⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (hcover ⟨x, hx, rfl⟩)
  let y : E := g ⟨z, hzt⟩
  have hyF : y ∈ F := Finset.mem_image.mpr
    ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨y, Finset.mem_coe.mpr hyF, x - y, ?_, add_sub_cancel y x⟩
  intro k hk1 hkn
  refine hpU ?_
  rw [Seminorm.mem_ball_zero, ← Nat.cast_smul_eq_nsmul ℝ k, map_smul_eq_mul,
    Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg k)]
  have hpxy : p (x - y) < r := by
    have hnorm : p (x - y) = dist (p.toLocalCompletion x) z := by
      rw [← Seminorm.norm_toLocalCompletion p, map_sub, hg_eq ⟨z, hzt⟩, dist_eq_norm]
    rwa [hnorm]
  calc (k : ℝ) * p (x - y) < (k : ℝ) * r :=
        mul_lt_mul_of_pos_left hpxy (by positivity)
    _ ≤ (n + 1 : ℝ) * (1 / (n + 1 : ℝ)) := by
        gcongr
        exact_mod_cast hkn.trans (Nat.le_succ n)
    _ = 1 := mul_one_div_cancel (by positivity)

end IsSchwartzGroup

/-! ### Kolmogorov diameters and Banaszczyk nuclear abelian groups -/

namespace Submodule

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Kolmogorov diameter bound**: `KolmogorovDiamLe X Y k r` asserts that for every `ε > 0`,
`X` is contained in `L + (r + ε) • Y` for some finite-dimensional real subspace `L ≤ E` with
`Module.finrank ℝ L < k`. -/
def KolmogorovDiamLe (X Y : Set E) (k : ℕ) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L < k ∧
      X ⊆ (L : Set E) + (r + ε) • Y

/-- Definitional expansion of `Submodule.KolmogorovDiamLe`. -/
theorem kolmogorovDiamLe_def (X Y : Set E) (k : ℕ) (r : ℝ) :
    KolmogorovDiamLe X Y k r =
      (∀ ε : ℝ, 0 < ε →
        ∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L < k ∧
          X ⊆ (L : Set E) + (r + ε) • Y) := rfl

/-- Equivalence characterization of `Submodule.KolmogorovDiamLe`. -/
theorem kolmogorovDiamLe_iff {X Y : Set E} {k : ℕ} {r : ℝ} :
    KolmogorovDiamLe X Y k r ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L < k ∧
          X ⊆ (L : Set E) + (r + ε) • Y := Iff.rfl

/-- For `k = 1`, `KolmogorovDiamLe X Y 1 r` holds if and only if `X ⊆ (r + ε) • Y` for every
`ε > 0`. -/
theorem kolmogorovDiamLe_one_iff {X Y : Set E} {r : ℝ} :
    KolmogorovDiamLe X Y 1 r ↔ ∀ ε : ℝ, 0 < ε → X ⊆ (r + ε) • Y := by
  constructor
  · intro h ε hε
    obtain ⟨L, hLfin, hLrk, hsub⟩ := h ε hε
    have hLbot : L = ⊥ := finrank_eq_zero.mp (Nat.lt_one_iff.mp hLrk)
    subst hLbot
    simpa only [bot_coe, Set.singleton_zero, zero_add] using hsub
  · intro h ε hε
    refine ⟨⊥, inferInstance, by simp, ?_⟩
    simpa only [bot_coe, Set.singleton_zero, zero_add] using h ε hε

/-- Monotonicity of `KolmogorovDiamLe` in `X`, `Y`, `k`, and `r` when `Y'` is balanced and
`0 ≤ r`. -/
theorem KolmogorovDiamLe.mono {X X' Y Y' : Set E} {k k' : ℕ} {r r' : ℝ}
    (h : KolmogorovDiamLe X Y k r) (hX : X' ⊆ X) (hY : Y ⊆ Y') (hY' : Balanced ℝ Y')
    (hk : k ≤ k') (hr0 : 0 ≤ r) (hr : r ≤ r') : KolmogorovDiamLe X' Y' k' r' := by
  intro ε hε
  obtain ⟨L, hLfin, hLrk, hsub⟩ := h ε hε
  refine ⟨L, hLfin, hLrk.trans_le hk, hX.trans (hsub.trans (Set.add_subset_add Subset.rfl ?_))⟩
  refine (Set.smul_set_mono hY).trans (hY'.smul_mono ?_)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by linarith)]
  gcongr

end Submodule

/-- A topological abelian group `G` is a **Banaszczyk nuclear abelian group** (`IsNuclearGroup G`)
if for every neighborhood `U` of `0`, every `c > 0`, and every integer `m ≥ 1`, there exist a real
vector space `E`, convex balanced subsets `X, Y ⊆ E`, an additive subgroup `K ≤ E`, and an additive
homomorphism `φ : K →+ G` such that `φ(K ∩ X) ∈ 𝓝 0`, `φ(K ∩ Y) ⊆ U`, and the `k`-th Kolmogorov
diameter of `X` relative to `Y` is at most `c / k ^ m` for every `k ≥ 1`. -/
@[mk_iff]
class IsNuclearGroup (G : Type u) [AddCommGroup G] [TopologicalSpace G] : Prop where
  /-- Every neighborhood `U` of `0`, `c > 0`, and `m ≥ 1` admit a real vector space witness
  `(E, X, Y, K, φ)` with `KolmogorovDiamLe X Y k (c / k ^ m)` for all `k ≥ 1`,
  `φ(K ∩ X) ∈ 𝓝 0`, and `φ(K ∩ Y) ⊆ U`. -/
  exists_kolmogorov_witness :
    ∀ U ∈ 𝓝 (0 : G), ∀ c : ℝ, 0 < c → ∀ m : ℕ, 1 ≤ m →
      ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module ℝ E)
        (X Y : Set E) (K : AddSubgroup E) (φ : K →+ G),
        Convex ℝ X ∧ Balanced ℝ X ∧ Convex ℝ Y ∧ Balanced ℝ Y ∧
        (∀ k : ℕ, 1 ≤ k → Submodule.KolmogorovDiamLe X Y k (c / (k : ℝ) ^ m)) ∧
        (φ '' {x : K | (x : E) ∈ X}) ∈ 𝓝 (0 : G) ∧
        (φ '' {x : K | (x : E) ∈ Y}) ⊆ U

namespace IsNuclearGroup

/-- A topological abelian group embedding into a Banaszczyk nuclear group (in particular, every
subgroup of a nuclear group, even across universes) is a Banaszczyk nuclear group. -/
theorem of_isInducing {H : Type u} {G : Type v} [AddCommGroup H] [TopologicalSpace H]
    [AddCommGroup G] [TopologicalSpace G] [hG : IsNuclearGroup G] (f : H →ₜ+ G)
    (hf : IsInducing f) : IsNuclearGroup H := by
  classical
  refine ⟨fun U hU c hc m hm ↦ ?_⟩
  have hU_comap : U ∈ Filter.comap f (𝓝 (0 : G)) := by
    rw [← map_zero f, ← hf.nhds_eq_comap]
    exact hU
  obtain ⟨UG, hUG, hUG_sub⟩ := Filter.mem_comap.mp hU_comap
  obtain ⟨E, _, _, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal, hkol, hX_nhds, hY_sub⟩ :=
    hG.exists_kolmogorov_witness UG hUG c hc m hm
  have h0X : (0 : E) ∈ X := by
    obtain ⟨k0, hk0, -⟩ := (Set.mem_image _ _ _).mp (mem_of_mem_nhds hX_nhds)
    exact hX_bal.zero_mem ⟨(k0 : E), hk0⟩
  let W0 : Set H := f ⁻¹' (φ '' {x : K | (x : E) ∈ X})
  have hW0_nhds : W0 ∈ 𝓝 (0 : H) :=
    f.continuous.continuousAt (by change (φ '' {x : K | (x : E) ∈ X}) ∈ 𝓝 (f 0); rwa [map_zero])
  have he_ex : ∀ h : H, ∃ e : K, (e : E) ∈ X ∧ (h ∈ W0 → φ e = f h) := by
    intro h
    by_cases hh : h ∈ W0
    · obtain ⟨k, hkX, hfk⟩ := hh
      exact ⟨k, hkX, fun _ ↦ hfk⟩
    · exact ⟨0, h0X, fun h' ↦ absurd h' hh⟩
  choose e heX he_eq using he_ex
  have hL_ex : ∀ (k : {k : ℕ // 1 ≤ k}) (n : {n : ℕ // 1 ≤ n}),
      ∃ L : Submodule ℝ E, FiniteDimensional ℝ L ∧ Module.finrank ℝ L < k.1 ∧
        X ⊆ (L : Set E) + (c / (k.1 : ℝ) ^ m + (1 / (n.1 : ℝ))) • Y :=
    fun k n ↦ hkol k.1 k.2 (1 / (n.1 : ℝ)) (by have := n.2; positivity)
  choose L hLfin hLrk hLX using hL_ex
  let b : ∀ k n, Module.Basis (Fin (Module.finrank ℝ (L k n))) ℝ (L k n) := fun k n ↦
    have := hLfin k n
    Module.finBasis ℝ (L k n)
  have hdec : ∀ (k : {k : ℕ // 1 ≤ k}) (n : {n : ℕ // 1 ≤ n}) (h : H),
      ∃ l ∈ (L k n : Set E), ∃ y ∈ Y,
        (e h : E) = l + (c / (k.1 : ℝ) ^ m + 1 / (n.1 : ℝ)) • y := fun k n h ↦ by
    obtain ⟨l, hl, z, hz, hlz⟩ := hLX k n (heX h)
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hz
    exact ⟨l, hl, y, hy, hlz.symm⟩
  choose l hlL y hyY hdecomp using hdec
  let I0 : Type u := H ⊕
    (Σ (k : {k : ℕ // 1 ≤ k}) (n : {n : ℕ // 1 ≤ n}),
      Fin (Module.finrank ℝ (L k n)) ⊕ H)
  let gen : I0 → E := fun i ↦ match i with
    | Sum.inl h => (e h : E)
    | Sum.inr ⟨k, n, Sum.inl j⟩ => ((b k n j : L k n) : E)
    | Sum.inr ⟨k, n, Sum.inr h⟩ => y k n h
  let π : (I0 →₀ ℝ) →ₗ[ℝ] E := Finsupp.linearCombination ℝ gen
  let E1 : Type u := (I0 →₀ ℝ) ⧸ LinearMap.ker π
  let ι1 : E1 →ₗ[ℝ] E := (LinearMap.range π).subtype.comp π.quotKerEquivRange.toLinearMap
  have hι1_inj : Function.Injective ι1 :=
    Subtype.val_injective.comp π.quotKerEquivRange.injective
  have hgen_mem : ∀ i : I0, ∃ z : E1, ι1 z = gen i := fun i ↦ by
    refine ⟨Submodule.Quotient.mk (Finsupp.single i (1 : ℝ)), ?_⟩
    change (π.quotKerEquivRange (Submodule.Quotient.mk (Finsupp.single i (1 : ℝ))) : E) = gen i
    rw [LinearMap.quotKerEquivRange_apply_mk]
    simp [π]
  let v : H → E1 := fun h ↦ (hgen_mem (Sum.inl h)).choose
  have hv_eq : ∀ h : H, ι1 (v h) = (e h : E) := fun h ↦ (hgen_mem (Sum.inl h)).choose_spec
  let X1 : Set E1 := absConvexHull ℝ (Set.range v)
  let Y1 : Set E1 := ι1 ⁻¹' Y
  let E' : Type u := (H →₀ ℝ) × E1
  let X' : Set E' := Set.univ ×ˢ X1
  let Y' : Set E' := Set.univ ×ˢ Y1
  let j : (H →₀ ℤ) →+ (H →₀ ℝ) := Finsupp.mapRange.addMonoidHom (Int.castAddHom ℝ)
  have hj_inj : Function.Injective j :=
    Finsupp.mapRange_injective _ (map_zero _) Int.cast_injective
  let evalZ : (H →₀ ℤ) →+ H :=
    { toFun := fun g0 ↦ g0.sum fun h z ↦ z • h
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ zero_zsmul _)
        (fun _ _ _ ↦ add_zsmul _ _ _) }
  let K' : AddSubgroup E' :=
    { carrier := {p : E' | ∃ (g0 : H →₀ ℤ) (k0 : K),
        p.1 = j g0 ∧ ι1 p.2 = (k0 : E) ∧ f (evalZ g0) = φ k0}
      zero_mem' := ⟨0, 0, by simp, by simp, by simp⟩
      add_mem' := by
        rintro ⟨g1, z1⟩ ⟨g2, z2⟩ ⟨g01, k01, hg1, hk1, hf1⟩ ⟨g02, k02, hg2, hk2, hf2⟩
        refine ⟨g01 + g02, k01 + k02, ?_, ?_, ?_⟩
        · change g1 + g2 = j (g01 + g02)
          rw [map_add]
          exact congrArg₂ (· + ·) hg1 hg2
        · change ι1 (z1 + z2) = ((k01 + k02 : K) : E)
          rw [map_add, AddSubgroup.coe_add, hk1, hk2]
        · rw [map_add, map_add, hf1, hf2, ← map_add]
      neg_mem' := by
        rintro ⟨g1, z1⟩ ⟨g0, k0, hg, hk, hf⟩
        refine ⟨-g0, -k0, ?_, ?_, ?_⟩
        · change -g1 = j (-g0)
          rw [map_neg]
          exact congrArg Neg.neg hg
        · change ι1 (-z1) = ((-k0 : K) : E)
          rw [map_neg, AddSubgroup.coe_neg, hk]
        · rw [map_neg, map_neg, hf, ← map_neg] }
  let ψ : K' →+ H :=
    { toFun := fun p ↦ evalZ p.2.choose
      map_zero' := by
        have hj0 : j (0 : K').2.choose = j 0 := by
          rw [← (0 : K').2.choose_spec.choose_spec.1, map_zero]
          rfl
        rw [hj_inj hj0, map_zero]
      map_add' := fun p q ↦ by
        obtain ⟨k1, hp1, -, hfp1⟩ := p.2.choose_spec
        obtain ⟨k2, hq1, -, hfq2⟩ := q.2.choose_spec
        obtain ⟨k12, hpq1, -, -⟩ := (p + q).2.choose_spec
        have hsum : (p + q).2.choose = p.2.choose + q.2.choose := by
          apply hj_inj
          rw [← hpq1, map_add, ← hp1, ← hq1]
          rfl
        rw [hsum, map_add] }
  refine ⟨E', inferInstance, inferInstance, X', Y', K', ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact convex_univ.prod convex_absConvexHull
  · refine balanced_iff_smul_mem.mpr fun a ha ⟨g, z⟩ ⟨_, hz⟩ ↦
      ⟨trivial, balanced_absConvexHull.smul_mem ha hz⟩
  · exact convex_univ.prod (hY_conv.linear_preimage ι1)
  · refine balanced_iff_smul_mem.mpr fun a ha ⟨g, z⟩ ⟨_, hz⟩ ↦ ⟨trivial, ?_⟩
    change ι1 (a • z) ∈ Y
    rw [map_smul]
    exact hY_bal.smul_mem ha hz
  · intro k hk1 ε hε
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt hε
    let n : {n : ℕ // 1 ≤ n} := ⟨n0 + 1, Nat.succ_pos n0⟩
    have hn_le : (1 / (n.1 : ℝ)) ≤ ε := by
      simpa only [n, Nat.cast_succ, one_div] using hn0.le
    let kk : {k : ℕ // 1 ≤ k} := ⟨k, hk1⟩
    let L1 : Submodule ℝ E1 := (L kk n).comap ι1
    have hL_le : L kk n ≤ LinearMap.range ι1 := by
      intro x hx
      have hrepr := congrArg Subtype.val ((b kk n).sum_repr ⟨x, hx⟩)
      rw [Submodule.coe_sum] at hrepr
      change (⟨x, hx⟩ : L kk n).1 ∈ LinearMap.range ι1
      rw [← hrepr]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      change (((b kk n).repr ⟨x, hx⟩ i • b kk n i : L kk n) : E) ∈ LinearMap.range ι1
      rw [Submodule.coe_smul]
      refine Submodule.smul_mem _ _ ?_
      obtain ⟨z, hz⟩ := hgen_mem (Sum.inr ⟨kk, n, Sum.inl i⟩)
      exact ⟨z, hz⟩
    let eL : L1 ≃ₗ[ℝ] L kk n :=
      { toFun := fun x ↦ ⟨ι1 x.1, x.2⟩
        invFun := fun y ↦
          let hy : (y : E) ∈ LinearMap.range ι1 := hL_le y.2
          ⟨hy.choose, by simpa only [L1, Submodule.mem_comap, hy.choose_spec] using y.2⟩
        left_inv := fun x ↦ Subtype.ext (hι1_inj (hL_le x.2).choose_spec)
        right_inv := fun y ↦ Subtype.ext (hL_le y.2).choose_spec
        map_add' := fun _ _ ↦ Subtype.ext (map_add ι1 _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul ι1 _ _) }
    have hL1_fin : FiniteDimensional ℝ L1 := Module.Finite.equiv eL.symm
    have hL1_rk : Module.finrank ℝ L1 < k := by
      rw [eL.finrank_eq]
      exact hLrk kk n
    let L' : Submodule ℝ E' := L1.map (LinearMap.inr ℝ (H →₀ ℝ) E1)
    have hL'_fin : FiniteDimensional ℝ L' := Module.Finite.map L1 _
    have hL'_rk : Module.finrank ℝ L' < k := by
      have hinj : Function.Injective (LinearMap.inr ℝ (H →₀ ℝ) E1) := fun _ _ h ↦
        (Prod.ext_iff.mp h).2
      rw [(Submodule.equivMapOfInjective (LinearMap.inr ℝ (H →₀ ℝ) E1) hinj L1).symm.finrank_eq]
      exact hL1_rk
    refine ⟨L', hL'_fin, hL'_rk, ?_⟩
    have hY1_bal : Balanced ℝ Y1 := balanced_iff_smul_mem.mpr fun a ha z hz ↦ by
      change ι1 (a • z) ∈ Y
      rw [map_smul]
      exact hY_bal.smul_mem ha hz
    let target : Set E1 := (L1 : Set E1) + (c / (k : ℝ) ^ m + ε) • Y1
    have htarget_abs : AbsConvex ℝ target :=
      ⟨(balanced_iff_smul_mem.mpr fun a _ x hx ↦ L1.smul_mem a hx).add (hY1_bal.smul _),
        L1.convex.add ((hY_conv.linear_preimage ι1).smul _)⟩
    have hrange_sub : Set.range v ⊆ target := by
      rintro _ ⟨h, rfl⟩
      have hl_mem : l kk n h ∈ LinearMap.range ι1 := hL_le (hlL kk n h)
      obtain ⟨w, hw⟩ := hgen_mem (Sum.inr ⟨kk, n, Sum.inr h⟩)
      have hv_decomp : v h = hl_mem.choose + (c / (k : ℝ) ^ m + 1 / (n.1 : ℝ)) • w := by
        apply hι1_inj
        rw [map_add, map_smul, hv_eq, hl_mem.choose_spec, hw]
        exact hdecomp kk n h
      refine ⟨hl_mem.choose, ?_, (c / (k : ℝ) ^ m + 1 / (n.1 : ℝ)) • w, ?_, hv_decomp.symm⟩
      · change ι1 hl_mem.choose ∈ L kk n
        rw [hl_mem.choose_spec]
        exact hlL kk n h
      · refine hY1_bal.smul_mono ?_ (Set.smul_mem_smul_set ?_)
        · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
          gcongr
        · change ι1 w ∈ Y
          rw [hw]
          exact hyY kk n h
    have hX1_sub : X1 ⊆ target := absConvexHull_min hrange_sub htarget_abs
    rintro ⟨g, z⟩ ⟨_, hz⟩
    obtain ⟨l0, hl0, _, ⟨y0, hy0, rfl⟩, rfl⟩ := hX1_sub hz
    have hne0 : c / (k : ℝ) ^ m + ε ≠ 0 := by positivity
    refine ⟨(0, l0), ⟨l0, hl0, rfl⟩, (c / (k : ℝ) ^ m + ε) • ((c / (k : ℝ) ^ m + ε)⁻¹ • g, y0),
      Set.smul_mem_smul_set ⟨trivial, hy0⟩, ?_⟩
    refine Prod.ext ?_ rfl
    change 0 + (c / (k : ℝ) ^ m + ε) • ((c / (k : ℝ) ^ m + ε)⁻¹ • g) = g
    rw [zero_add, smul_inv_smul₀ hne0]
  · refine Filter.mem_of_superset hW0_nhds fun h hhW0 ↦ ?_
    let g0 : H →₀ ℤ := Finsupp.single h (1 : ℤ)
    have heval : evalZ g0 = h := by
      simp [evalZ, g0]
    have hmemK' : (j g0, v h) ∈ K' := by
      refine ⟨g0, e h, rfl, hv_eq h, ?_⟩
      rw [heval]
      exact (he_eq h hhW0).symm
    refine ⟨⟨(j g0, v h), hmemK'⟩, ⟨trivial, subset_absConvexHull ⟨h, rfl⟩⟩, ?_⟩
    dsimp only [ψ]
    obtain ⟨k0, hg_eq, -, -⟩ := hmemK'.choose_spec
    have hg0_eq : hmemK'.choose = g0 := hj_inj hg_eq.symm
    change evalZ hmemK'.choose = h
    rw [hg0_eq, heval]
  · rintro _ ⟨p, hpY, rfl⟩
    refine hUG_sub ?_
    obtain ⟨k0, hg_eq, hk_eq, hf_eq⟩ := p.2.choose_spec
    change f (evalZ p.2.choose) ∈ UG
    rw [hf_eq]
    refine hY_sub ⟨k0, ?_, rfl⟩
    change (k0 : E) ∈ Y
    rw [← hk_eq]
    exact hpY.2

/-- Every additive subgroup of a Banaszczyk nuclear group is a Banaszczyk nuclear group. -/
theorem addSubgroup {G : Type u} [AddCommGroup G] [TopologicalSpace G] [IsNuclearGroup G]
    (S : AddSubgroup G) : IsNuclearGroup S :=
  of_isInducing ⟨S.subtype, continuous_subtype_val⟩ Topology.IsInducing.subtypeVal

/-- `IsNuclearGroup` transfers backwards along a continuous additive equivalence. -/
theorem of_continuousAddEquiv {H : Type u} {G : Type v} [AddCommGroup H] [TopologicalSpace H]
    [AddCommGroup G] [TopologicalSpace G] [IsNuclearGroup G] (e : H ≃ₜ+ G) :
    IsNuclearGroup H :=
  of_isInducing (e : H →ₜ+ G) e.isHomeomorph.isInducing

end IsNuclearGroup

/-- A continuous additive equivalence preserves `IsNuclearGroup`. -/
theorem ContinuousAddEquiv.isNuclearGroup_iff {H : Type u} {G : Type v}
    [AddCommGroup H] [TopologicalSpace H] [AddCommGroup G] [TopologicalSpace G]
    (e : H ≃ₜ+ G) : IsNuclearGroup H ↔ IsNuclearGroup G :=
  ⟨fun _ ↦ IsNuclearGroup.of_continuousAddEquiv e.symm,
    fun _ ↦ IsNuclearGroup.of_continuousAddEquiv e⟩

namespace IsNuclearGroup

/-- Every discrete abelian group is a Banaszczyk nuclear abelian group. -/
theorem of_discreteTopology {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : IsNuclearGroup G := by
  refine ⟨fun U hU c hc _ _ ↦ ?_⟩
  refine ⟨ULift.{u} ℝ, inferInstance, inferInstance, {0}, {0}, ⊥, 0,
    convex_singleton 0, balanced_zero, convex_singleton 0, balanced_zero, ?_, ?_, ?_⟩
  · intro k hk1 ε hε
    refine ⟨⊥, inferInstance, ?_, ?_⟩
    · simp [Nat.succ_le_iff.mp hk1]
    · rintro x (rfl : x = 0)
      refine ⟨0, by simp, 0, ⟨0, rfl, smul_zero _⟩, by simp⟩
  · have himg : (0 : (⊥ : AddSubgroup (ULift.{u} ℝ)) →+ G) ''
        {x : (⊥ : AddSubgroup (ULift.{u} ℝ)) | (x : ULift.{u} ℝ) ∈ ({0} : Set (ULift.{u} ℝ))} =
        {0} := by
      ext y
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_singleton_iff, AddMonoidHom.zero_apply]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun hy ↦ ⟨0, rfl, hy.symm⟩⟩
    rw [himg]
    exact (isOpen_discrete _).mem_nhds rfl
  · rintro _ ⟨_, _, rfl⟩
    exact mem_of_mem_nhds hU

/-- Helper: in a subspace `M` spanned by `L ∩ Y`, the preimage of a convex balanced set `Y`
containing `0` is absorbent. -/
private theorem absorbent_preimage_span {E : Type*} [AddCommGroup E] [Module ℝ E]
    {L : Submodule ℝ E} {Y : Set E} (hY_conv : Convex ℝ Y) (hY_bal : Balanced ℝ Y)
    (h0Y : (0 : E) ∈ Y) :
    let M : Submodule ℝ E := Submodule.span ℝ ((L : Set E) ∩ Y)
    Absorbent ℝ (M.subtype ⁻¹' Y) := by
  intro M
  let YM : Set M := M.subtype ⁻¹' Y
  have hYM_conv : Convex ℝ YM := hY_conv.linear_preimage M.subtype
  have hYM_bal : Balanced ℝ YM := balanced_iff_smul_mem.mpr fun a ha m hm ↦ by
    exact hY_bal.smul_mem ha hm
  let S : Submodule ℝ M :=
    { carrier := {m : M | ∃ r : ℝ, 0 < r ∧ m ∈ r • YM}
      zero_mem' := ⟨1, one_pos, 0, h0Y, smul_zero _⟩
      add_mem' := by
        rintro m₁ m₂ ⟨r₁, hr₁, y₁, hy₁, rfl⟩ ⟨r₂, hr₂, y₂, hy₂, rfl⟩
        refine ⟨r₁ + r₂, by positivity, ?_⟩
        rw [hYM_conv.add_smul hr₁.le hr₂.le]
        exact Set.add_mem_add (Set.smul_mem_smul_set hy₁) (Set.smul_mem_smul_set hy₂)
      smul_mem' := by
        rintro a m ⟨r, hr, y, hy, rfl⟩
        have hpos : 0 < |a| + 1 := by positivity
        refine ⟨(|a| + 1) * r, by positivity, (a / (|a| + 1)) • y, ?_, ?_⟩
        · refine hYM_bal.smul_mem ?_ hy
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact div_le_one_of_le₀ (by linarith [abs_nonneg a]) hpos.le
        · change ((|a| + 1) * r) • ((a / (|a| + 1)) • y) = a • (r • y)
          rw [smul_smul, smul_smul]
          have hne : |a| + 1 ≠ 0 := hpos.ne'
          field_simp [hne] }
  have hS_top : S = ⊤ := by
    rw [eq_top_iff]
    intro m _
    have hmM : (m : E) ∈ Submodule.span ℝ ((L : Set E) ∩ Y) := m.2
    have hsub : Submodule.span ℝ ((L : Set E) ∩ Y) ≤ S.map M.subtype := by
      refine Submodule.span_le.mpr fun e ⟨heL, heY⟩ ↦ ?_
      have heM : e ∈ M := Submodule.subset_span ⟨heL, heY⟩
      refine ⟨⟨e, heM⟩, ⟨1, one_pos, ⟨e, heM⟩, heY, one_smul _ _⟩, rfl⟩
    obtain ⟨m', hm'S, hmm'⟩ := hsub hmM
    rwa [← Subtype.ext hmm']
  rw [absorbent_iff_forall_absorbs_singleton]
  intro m
  have hmS : m ∈ S := hS_top ▸ trivial
  obtain ⟨r, hr, y, hy, rfl⟩ := hmS
  refine Absorbs.of_norm ⟨r, fun c hc ↦ ?_⟩
  have hc_pos : 0 < |c| := hr.trans_le hc
  refine Set.singleton_subset_iff.mpr ⟨(c⁻¹ * r) • y, hYM_bal.smul_mem ?_ hy, ?_⟩
  · rw [Real.norm_eq_abs, abs_mul, abs_inv, ← div_eq_inv_mul]
    exact div_le_one_of_le₀ (by rwa [abs_of_pos hr]) hc_pos.le
  · change c • ((c⁻¹ * r) • y) = r • y
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mp hc_pos), one_mul]

/-- Every Banaszczyk nuclear abelian group is a Schwartz topological group. -/
theorem toIsSchwartzGroup {G : Type u} [AddCommGroup G] [TopologicalSpace G]
    [h : IsNuclearGroup G] : IsSchwartzGroup G := by
  classical
  rw [isSchwartzGroup_iff_pos]
  intro U hU
  obtain ⟨E, _, _, X, Y, K, φ, hX_conv, hX_bal, hY_conv, hY_bal, hkol, hX_nhds, hY_sub⟩ :=
    h.exists_kolmogorov_witness U hU (1 / 2) (by norm_num) 1 le_rfl
  have hXY : X ⊆ Y := by
    have h1 := (Submodule.kolmogorovDiamLe_one_iff.mp (hkol 1 le_rfl)) (1 / 2) (by norm_num)
    simpa only [pow_one, Nat.cast_one, div_one, add_halves, one_smul] using h1
  have h0Y : (0 : E) ∈ Y := by
    obtain ⟨k0, hk0, -⟩ := (Set.mem_image _ _ _).mp (mem_of_mem_nhds hX_nhds)
    exact hY_bal.zero_mem ⟨(k0 : E), hXY hk0⟩
  refine ⟨φ '' {x : K | (x : E) ∈ X}, hX_nhds, fun n hn ↦ ?_⟩
  have hk_pos : 1 ≤ 3 * n := by omega
  obtain ⟨L, hLfin, -, hXL⟩ := hkol (3 * n) hk_pos (1 / (6 * n : ℝ)) (by positivity)
  have hr_eq : (1 / 2 : ℝ) / ((3 * n : ℕ) : ℝ) ^ 1 + 1 / (6 * n : ℝ) = 1 / (3 * n : ℝ) := by
    push_cast
    ring
  rw [hr_eq] at hXL
  let M : Submodule ℝ E := Submodule.span ℝ ((L : Set E) ∩ Y)
  have hM_le : M ≤ L := Submodule.span_le.mpr Set.inter_subset_left
  have hM_fin : FiniteDimensional ℝ M := Module.Finite.of_injective (Submodule.inclusion hM_le)
    (Submodule.inclusion_injective hM_le)
  let YM : Set M := M.subtype ⁻¹' Y
  have hYM_conv : Convex ℝ YM := hY_conv.linear_preimage M.subtype
  have hYM_bal : Balanced ℝ YM := balanced_iff_smul_mem.mpr fun a ha m hm ↦
    hY_bal.smul_mem ha hm
  have hYM_abs : Absorbent ℝ YM := absorbent_preimage_span hY_conv hY_bal h0Y
  let p : Seminorm ℝ M := gaugeSeminorm hYM_bal hYM_conv hYM_abs
  have hdec : ∀ x : {x : K // (x : E) ∈ X},
      ∃ l : M, ∃ y ∈ Y, (x.1 : E) = (l : E) + (1 / (3 * n : ℝ)) • y ∧ p l ≤ 2 := by
    intro ⟨x, hx⟩
    obtain ⟨l, hlL, _, ⟨y, hyY, rfl⟩, hlx⟩ := hXL hx
    have hl2Y : (1 / 2 : ℝ) • l ∈ Y := by
      have hl_eq : l = (x : E) - (1 / (3 * n : ℝ)) • y := eq_sub_of_add_eq hlx
      have hnegY : -y ∈ Y := hY_bal.neg_mem_iff.mpr hyY
      have hsmulY : (1 / (3 * n : ℝ)) • (-y) ∈ Y := by
        refine hY_bal.smul_mem ?_ hnegY
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        have hn1 : (1 : ℝ) ≤ 3 * n := by exact_mod_cast hk_pos
        exact div_le_one_of_le₀ hn1 (by positivity)
      have hcomb : (1 / 2 : ℝ) • l =
          (1 / 2 : ℝ) • (x : E) + (1 / 2 : ℝ) • ((1 / (3 * n : ℝ)) • (-y)) := by
        rw [hl_eq]
        simp only [sub_eq_add_neg, smul_add, smul_neg]
      rw [hcomb]
      exact hY_conv (hXY hx) hsmulY (by norm_num) (by norm_num) (by norm_num)
    have hlM : l ∈ M := by
      have hl2 : (1 / 2 : ℝ) • l ∈ (L : Set E) ∩ Y := ⟨L.smul_mem (1 / 2) hlL, hl2Y⟩
      have h2l : (2 : ℝ) • ((1 / 2 : ℝ) • l) = l := by rw [smul_smul]; norm_num
      exact h2l ▸ M.smul_mem 2 (Submodule.subset_span hl2)
    refine ⟨⟨l, hlM⟩, y, hyY, hlx.symm, ?_⟩
    have hp_half : p ((1 / 2 : ℝ) • ⟨l, hlM⟩) ≤ 1 := gauge_le_one_of_mem hl2Y
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hp_half
    linarith
  choose l y hyY hdecomp hp_le using hdec
  have hQ_fin : FiniteDimensional ℝ p.LocalQuotient :=
    Module.Finite.of_surjective p.toLocalQuotient p.surjective_toLocalQuotient
  let A : Set p.LocalQuotient := Set.range fun x ↦ p.toLocalQuotient (l x)
  have hA_tot : TotallyBounded A := by
    refine (isCompact_closedBall (0 : p.LocalQuotient) 2).totallyBounded.subset ?_
    rintro _ ⟨x, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Seminorm.norm_toLocalQuotient]
    exact hp_le x
  let r : ℝ := 1 / (3 * n : ℝ)
  have hr_pos : 0 < r := by positivity
  obtain ⟨t, ht_sub, ht_fin, hcover⟩ := Metric.finite_approx_of_totallyBounded hA_tot r hr_pos
  choose g hg_eq using fun z : t ↦ ht_sub z.2
  let F : Finset G := ht_fin.toFinset.attach.image fun z ↦
    φ (g ⟨z.1, ht_fin.mem_toFinset.mp z.2⟩).1
  refine ⟨F, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  let x' : {x : K // (x : E) ∈ X} := ⟨x, hx⟩
  obtain ⟨z, hzt, hxz⟩ := Set.mem_iUnion₂.mp (hcover ⟨x', rfl⟩)
  let x_z : {x : K // (x : E) ∈ X} := g ⟨z, hzt⟩
  have hxz_mem : φ x_z.1 ∈ F := Finset.mem_image.mpr
    ⟨⟨z, ht_fin.mem_toFinset.mpr hzt⟩, Finset.mem_attach _ _, rfl⟩
  refine ⟨φ x_z.1, Finset.mem_coe.mpr hxz_mem, φ (x - x_z.1), ?_, ?_⟩
  · have hp_diff : p (l x' - l x_z) < r := by
      have hgz : p.toLocalQuotient (l x_z) = z := hg_eq ⟨z, hzt⟩
      rw [← Seminorm.norm_toLocalQuotient p, map_sub, hgz, ← dist_eq_norm]
      exact Metric.mem_ball.mp hxz
    obtain ⟨b, hb_pos, hbr, m', hm', hlm⟩ := exists_lt_of_gauge_lt hYM_abs hp_diff
    have hdiff_l : ((l x' - l x_z : M) : E) ∈ r • Y := by
      rw [← hlm, Submodule.coe_smul]
      exact hY_bal.smul_mono
        (by rw [Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg hr_pos.le]; exact hbr.le)
        (Set.smul_mem_smul_set hm')
    obtain ⟨u1, hu1Y, hu1_eq⟩ := Set.mem_smul_set.mp hdiff_l
    have hdiff_E : (x - x_z.1 : E) ∈ (1 / (n : ℝ)) • Y := by
      have hu_eq : (x - x_z.1 : E) =
          r • u1 + r • y x' + r • (-y x_z) := by
        have h1 := hdecomp x'
        have h2 := hdecomp x_z
        rw [smul_neg, ← sub_eq_add_neg, hu1_eq]
        change (x : E) - (x_z.1 : E) = ((l x' : E) - (l x_z : E)) + r • y x' - r • y x_z
        rw [h1, h2]
        abel
      rw [hu_eq]
      have hn_pos : (0 : ℝ) < n := by positivity
      have hconv3 : (1 / 3 : ℝ) • u1 + (1 / 3 : ℝ) • y x' + (1 / 3 : ℝ) • (-y x_z) ∈ Y := by
        have h12 : (1 / 2 : ℝ) • u1 + (1 / 2 : ℝ) • y x' ∈ Y :=
          hY_conv hu1Y (hyY x') (by norm_num) (by norm_num) (by norm_num)
        have h123 : (2 / 3 : ℝ) • ((1 / 2 : ℝ) • u1 + (1 / 2 : ℝ) • y x') +
            (1 / 3 : ℝ) • (-y x_z) ∈ Y :=
          hY_conv h12 (hY_bal.neg_mem_iff.mpr (hyY x_z)) (by norm_num) (by norm_num) (by norm_num)
        convert h123 using 1
        simp only [smul_add, smul_smul]
        norm_num
      refine ⟨(1 / 3 : ℝ) • u1 + (1 / 3 : ℝ) • y x' + (1 / 3 : ℝ) • (-y x_z), hconv3, ?_⟩
      simp only [smul_add, smul_smul, r]
      have h13 : (1 / (n : ℝ)) * (1 / 3 : ℝ) = 1 / (3 * n : ℝ) := by ring
      rw [h13]
    intro k hk1 hkn
    rw [← map_nsmul]
    refine hY_sub ⟨k • (x - x_z.1), ?_, rfl⟩
    have hsmul_inv : ((n : ℝ)⁻¹ • Y) ⊆ AddCommGroup.nsmulShrink Y n :=
      AddCommGroup.inv_natCast_smul_subset_nsmulShrink hY_bal hn
    have hmem_inv : (x - x_z.1 : E) ∈ (n : ℝ)⁻¹ • Y := by
      simpa only [one_div] using hdiff_E
    exact hsmul_inv hmem_inv k hk1 hkn
  · change φ x_z.1 + φ (x - x_z.1) = φ x
    rw [map_sub, add_sub_cancel]

end IsNuclearGroup

/-- Iterated nuclear linking in a real nuclear locally convex space: for every continuous Hilbert
seminorm `p` and every `m ≥ 1`, there exist a continuous Hilbert seminorm `q ≥ p` and `S ≥ 0`
such that the local linking map `J : q.LocalCompletion →L[ℝ] p.LocalCompletion` satisfies
`(n + 1) ^ m * aₙ(J) ≤ S` for all `n : ℕ`. -/
private theorem IsNuclearSpace.exists_hilbert_singularValue_pow_le {E : Type u} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [h : IsNuclearSpace ℝ E]
    {p : Seminorm ℝ E} (hp_cont : Continuous p) (hp_hilb : p.IsHilbert) :
    ∀ m : ℕ, 1 ≤ m →
      ∃ (q : Seminorm ℝ E) (_ : Continuous q) (_ : q.IsHilbert) (hpq : p ≤ q) (S : ℝ),
        0 ≤ S ∧
          ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ m *
            ((Seminorm.localLinkingOfLe hpq).singularValue n : ℝ) ≤ S := by
  have hstep : ∀ {p₁ : Seminorm ℝ E}, Continuous p₁ → p₁.IsHilbert →
      ∃ (q : Seminorm ℝ E) (_ : Continuous q) (_ : q.IsHilbert) (hpq : p₁ ≤ q) (S : ℝ),
        0 ≤ S ∧
          ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) *
            ((Seminorm.localLinkingOfLe hpq).singularValue n : ℝ) ≤ S := by
    intro p₁ hp₁_cont hp₁_hilb
    obtain ⟨r, hr_cont, hpr, hnuc_r⟩ := h.exists_le_mem_nuclearOperators p₁ hp₁_cont
    obtain ⟨q, hq_cont, hq_hilb, hrq⟩ := h.exists_isHilbert_between hr_cont
    have hpq : p₁ ≤ q := hpr.trans hrq
    let : InnerProductSpace ℝ p₁.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hp₁_hilb
    let : InnerProductSpace ℝ q.LocalCompletion :=
      Seminorm.LocalCompletion.innerProductSpace hq_hilb
    let J : q.LocalCompletion →L[ℝ] p₁.LocalCompletion := Seminorm.localLinkingOfLe hpq
    have hnuc : J ∈ TauCeti.nuclearOperators ℝ q.LocalCompletion p₁.LocalCompletion := by
      have hfac : J = (Seminorm.localLinkingOfLe hpr).comp (Seminorm.localLinkingOfLe hrq) :=
        (Seminorm.localLinkingOfLe_comp hpr hrq).symm
      rw [hfac]
      exact TauCeti.comp_right_mem_nuclearOperators hnuc_r _
    have hfin_enorm : J.nuclearENorm ≠ ∞ :=
      ((J.nuclearENorm_le_nuclearGauge).trans_lt (TauCeti.nuclearGauge_lt_top_iff.mpr hnuc)).ne
    refine ⟨q, hq_cont, hq_hilb, hpq, J.nuclearENorm.toReal, ENNReal.toReal_nonneg, fun n ↦ ?_⟩
    have h1 : (((n : ℝ≥0) + 1) * J.singularValue n : ℝ≥0) ≤ J.kyFanGauge (n + 1) :=
      J.mul_singularValue_le_kyFanGauge_succ n
    have h2 : (J.kyFanGauge (n + 1) : ℝ≥0∞) ≤ J.nuclearENorm :=
      J.kyFanGauge_le_nuclearENorm (n + 1)
    have h3 : (J.kyFanGauge (n + 1) : ℝ) ≤ J.nuclearENorm.toReal := by
      simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono hfin_enorm h2
    have h1' : ((n + 1 : ℕ) : ℝ) * (J.singularValue n : ℝ) ≤ (J.kyFanGauge (n + 1) : ℝ) := by
      have h1r : ((n : ℝ) + 1) * (J.singularValue n : ℝ) ≤ (J.kyFanGauge (n + 1) : ℝ) := by
        exact_mod_cast h1
      simpa only [Nat.cast_succ] using h1r
    exact h1'.trans h3
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    obtain ⟨q, hq_cont, hq_hilb, hpq, S, hS, hbd⟩ := hstep hp_cont hp_hilb
    exact ⟨q, hq_cont, hq_hilb, hpq, S, hS, fun n ↦ by simpa only [pow_one] using hbd n⟩
  | succ m hm ih =>
    obtain ⟨p₁, hp₁_cont, hp₁_hilb, hpp₁, S₁, hS₁, hbd₁⟩ := ih
    obtain ⟨q, hq_cont, hq_hilb, hp₁q, S₂, hS₂, hbd₂⟩ := hstep hp₁_cont hp₁_hilb
    have hpq : p ≤ q := hpp₁.trans hp₁q
    refine ⟨q, hq_cont, hq_hilb, hpq, (2 : ℝ) ^ (m + 1) * S₁ * S₂, by positivity, fun n ↦ ?_⟩
    let a : ℕ := n / 2
    let b : ℕ := n - a
    have hab : a + b = n := by omega
    have hna : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((a + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * (a + 1))
    have hnb : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((b + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : n + 1 ≤ 2 * (b + 1))
    have hfac : Seminorm.localLinkingOfLe hpq =
        (Seminorm.localLinkingOfLe hpp₁).comp (Seminorm.localLinkingOfLe hp₁q) :=
      (Seminorm.localLinkingOfLe_comp hpp₁ hp₁q).symm
    have hsv : ((Seminorm.localLinkingOfLe hpq).singularValue n : ℝ) ≤
        ((Seminorm.localLinkingOfLe hpp₁).singularValue a : ℝ) *
          ((Seminorm.localLinkingOfLe hp₁q).singularValue b : ℝ) := by
      rw [hfac, ← hab]
      exact_mod_cast ContinuousLinearMap.singularValue_comp_add_le_mul
        (Seminorm.localLinkingOfLe hpp₁) (Seminorm.localLinkingOfLe hp₁q) a b
    have hpow_a : ((n + 1 : ℕ) : ℝ) ^ m ≤ (2 : ℝ) ^ m * ((a + 1 : ℕ) : ℝ) ^ m := by
      calc ((n + 1 : ℕ) : ℝ) ^ m ≤ (2 * ((a + 1 : ℕ) : ℝ)) ^ m := by gcongr
        _ = (2 : ℝ) ^ m * ((a + 1 : ℕ) : ℝ) ^ m := mul_pow _ _ _
    calc ((n + 1 : ℕ) : ℝ) ^ (m + 1) * ((Seminorm.localLinkingOfLe hpq).singularValue n : ℝ)
        = ((n + 1 : ℕ) : ℝ) ^ m * ((n + 1 : ℕ) : ℝ) *
            ((Seminorm.localLinkingOfLe hpq).singularValue n : ℝ) := by rw [pow_succ]
      _ ≤ ((2 : ℝ) ^ m * ((a + 1 : ℕ) : ℝ) ^ m) * (2 * ((b + 1 : ℕ) : ℝ)) *
            (((Seminorm.localLinkingOfLe hpp₁).singularValue a : ℝ) *
              ((Seminorm.localLinkingOfLe hp₁q).singularValue b : ℝ)) := by gcongr
      _ = (2 : ℝ) ^ (m + 1) *
            (((a + 1 : ℕ) : ℝ) ^ m * ((Seminorm.localLinkingOfLe hpp₁).singularValue a : ℝ)) *
            (((b + 1 : ℕ) : ℝ) * ((Seminorm.localLinkingOfLe hp₁q).singularValue b : ℝ)) := by
          rw [pow_succ]
          ring
      _ ≤ (2 : ℝ) ^ (m + 1) * S₁ * S₂ := by
          gcongr
          · exact hbd₁ a
          · exact hbd₂ b

/-- Every real nuclear locally convex space is a Banaszczyk nuclear abelian group. -/
theorem IsNuclearSpace.toIsNuclearGroup {E : Type u} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [h : IsNuclearSpace ℝ E] : IsNuclearGroup E := by
  classical
  have := LocallyConvexSpace.toPolynormableSpace (𝕜 := ℝ) (E := E)
  refine ⟨fun U hU c hc m hm ↦ ?_⟩
  obtain ⟨p0, hp0_cont, hp0U⟩ := (PolynormableSpace.hasBasis_zero_ball ℝ E).mem_iff.mp hU
  obtain ⟨p, hp_cont, hp_hilb, hp0_le⟩ := h.exists_isHilbert_between hp0_cont
  obtain ⟨q, hq_cont, _, hpq, S, hS_nonneg, hS_bd⟩ :=
    IsNuclearSpace.exists_hilbert_singularValue_pow_le hp_cont hp_hilb m hm
  let J : q.LocalCompletion →L[ℝ] p.LocalCompletion := Seminorm.localLinkingOfLe hpq
  let δ : ℝ := c / (S + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδS_le : δ * S ≤ c := by
    dsimp only [δ]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  let X : Set E := q.ball 0 δ
  let Y : Set E := p.ball 0 1
  refine ⟨E, inferInstance, inferInstance, X, Y, ⊤, (⊤ : AddSubgroup E).subtype,
    q.convex_ball 0 δ, q.balanced_ball_zero δ, p.convex_ball 0 1, p.balanced_ball_zero 1,
    ?_, ?_, ?_⟩
  · intro k hk1 ε hε
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hk_sv : (k : ℝ) ^ m * (J.singularValue (k - 1) : ℝ) ≤ S := by
      have hk_eq : k - 1 + 1 = k := Nat.sub_add_cancel hk1
      simpa only [hk_eq] using hS_bd (k - 1)
    let gap : ℝ := ε / (4 * δ)
    have hgap_pos : 0 < gap := by positivity
    have hsv_lt : J.singularValue (k - 1) < J.singularValue (k - 1) + gap.toNNReal :=
      lt_add_of_pos_right _ (Real.toNNReal_pos.mpr hgap_pos)
    obtain ⟨R, hR_rank, hR_norm⟩ := J.exists_rank_le_nnnorm_sub_lt hsv_lt
    let W : Submodule ℝ p.LocalCompletion :=
      LinearMap.range (R : q.LocalCompletion →ₗ[ℝ] p.LocalCompletion)
    have hW_rank : Module.rank ℝ W ≤ (k - 1 : ℕ) := hR_rank
    have hW_fin : FiniteDimensional ℝ W :=
      Module.rank_lt_aleph0_iff.mp (hW_rank.trans_lt Cardinal.natCast_lt_aleph0)
    have hW_finrank : Module.finrank ℝ W < k := by
      have h1 : Module.finrank ℝ W ≤ k - 1 := by
        rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank]
        exact hW_rank
      omega
    let d : ℕ := Module.finrank ℝ W
    let b : Module.Basis (Fin d) ℝ W := Module.finBasis ℝ W
    let Mb : ℝ := ‖b.equivFunL.toContinuousLinearMap‖ + 1
    have hMb_pos : 0 < Mb := by positivity
    let η : ℝ := (ε / 4) / ((d + 1 : ℝ) * (Mb * (‖R‖ + 1) * δ))
    have hη_pos : 0 < η := by positivity
    have hpert : ∀ i : Fin d, ∃ e : E, ‖p.toLocalCompletion e - (b i : p.LocalCompletion)‖ < η :=
      fun i ↦ by
        obtain ⟨e₀, he₀⟩ := p.denseRange_toLocalCompletion.exists_dist_lt
          (b i : p.LocalCompletion) hη_pos
        rw [dist_comm, dist_eq_norm] at he₀
        exact ⟨e₀, he₀⟩
    choose e he_norm using hpert
    let L : Submodule ℝ E := Submodule.span ℝ (Set.range e)
    have hL_fin : FiniteDimensional ℝ L := FiniteDimensional.span_of_finite ℝ (Set.finite_range e)
    have hL_rk : Module.finrank ℝ L < k := by
      have hle : Module.finrank ℝ L ≤ Fintype.card (Fin d) :=
        (finrank_span_le_card (Set.range e)).trans
          (by convert Fintype.card_range_le e; rw [Set.toFinset_card])
      rw [Fintype.card_fin] at hle
      exact hle.trans_lt hW_finrank
    refine ⟨L, hL_fin, hL_rk, fun x hx ↦ ?_⟩
    have hqx : ‖q.toLocalCompletion x‖ < δ := by
      rw [Seminorm.norm_toLocalCompletion]
      rwa [Seminorm.mem_ball_zero] at hx
    let w : W := ⟨R (q.toLocalCompletion x), LinearMap.mem_range_self _ _⟩
    let coeff : Fin d → ℝ := fun i ↦ b.coord i w
    let l : E := ∑ i : Fin d, coeff i • e i
    have hlL : l ∈ L := Submodule.sum_mem L fun i _ ↦
      Submodule.smul_mem L _ (Submodule.subset_span ⟨i, rfl⟩)
    have hpxl : p (x - l) < c / (k : ℝ) ^ m + ε := by
      have hw_sum : (w : p.LocalCompletion) =
          ∑ i : Fin d, coeff i • (b i : p.LocalCompletion) := by
        have hrepr := congrArg Subtype.val (b.sum_repr w)
        rw [Submodule.coe_sum] at hrepr
        simpa only [Submodule.coe_smul, coeff, Module.Basis.coord_apply] using hrepr.symm
      have hdecomp_p : p.toLocalCompletion x - p.toLocalCompletion l =
          (J - R) (q.toLocalCompletion x) +
            ∑ i : Fin d, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i)) := by
        have hJx : J (q.toLocalCompletion x) = p.toLocalCompletion x :=
          Seminorm.localLinkingOfLe_apply_toLocalCompletion hpq x
        have hl_map : p.toLocalCompletion l = ∑ i : Fin d, coeff i • p.toLocalCompletion (e i) := by
          simp only [l, map_sum, LinearMap.map_smul]
        rw [hl_map, sub_apply, hJx]
        change p.toLocalCompletion x - ∑ i, coeff i • p.toLocalCompletion (e i) =
          (p.toLocalCompletion x - (w : p.LocalCompletion)) +
            ∑ i, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))
        rw [hw_sum]
        simp_rw [smul_sub, Finset.sum_sub_distrib]
        abel
      have h1 : ‖(J - R) (q.toLocalCompletion x)‖ ≤ c / (k : ℝ) ^ m + ε / 4 := by
        have hJR : ‖J - R‖ < (J.singularValue (k - 1) : ℝ) + gap := by
          have h' : (‖J - R‖₊ : ℝ) <
              ((J.singularValue (k - 1) + gap.toNNReal : ℝ≥0) : ℝ) := by
            exact_mod_cast hR_norm
          simpa only [coe_nnNorm, NNReal.coe_add, Real.coe_toNNReal gap hgap_pos.le] using h'
        calc ‖(J - R) (q.toLocalCompletion x)‖
            ≤ ‖J - R‖ * ‖q.toLocalCompletion x‖ := (J - R).le_opNorm _
          _ ≤ ((J.singularValue (k - 1) : ℝ) + gap) * δ :=
              mul_le_mul hJR.le hqx.le (norm_nonneg _) (by positivity)
          _ = δ * (J.singularValue (k - 1) : ℝ) + δ * gap := by ring
          _ ≤ δ * (S / (k : ℝ) ^ m) + ε / 4 := by
              gcongr
              · exact (le_div_iff₀' (by positivity)).mpr hk_sv
              · simp only [gap]; field_simp; rfl
          _ = (δ * S) / (k : ℝ) ^ m + ε / 4 := by ring
          _ ≤ c / (k : ℝ) ^ m + ε / 4 := by gcongr
      have h2 : ‖∑ i : Fin d, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))‖ ≤
          ε / 4 := by
        have hcoeff_bd : ∀ i : Fin d, |coeff i| ≤ Mb * (‖R‖ + 1) * δ := fun i ↦ by
          have h1c : |coeff i| ≤ ‖b.equivFunL.toContinuousLinearMap‖ * ‖w‖ := by
            have hnorm_ev := b.equivFunL.toContinuousLinearMap.le_opNorm w
            have hi_le : ‖b.equivFun w i‖ ≤ ‖b.equivFun w‖ := norm_le_pi_norm (b.equivFun w) i
            exact hi_le.trans hnorm_ev
          have hw_le : ‖w‖ ≤ (‖R‖ + 1) * δ := by
            change ‖R (q.toLocalCompletion x)‖ ≤ (‖R‖ + 1) * δ
            exact (R.le_opNorm _).trans
              (mul_le_mul (by linarith) hqx.le (norm_nonneg _) (by positivity))
          calc |coeff i| ≤ Mb * ‖w‖ :=
                h1c.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
            _ ≤ Mb * ((‖R‖ + 1) * δ) :=
                mul_le_mul_of_nonneg_left hw_le hMb_pos.le
            _ = Mb * (‖R‖ + 1) * δ := by ring
        calc ‖∑ i : Fin d, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))‖
            ≤ ∑ i : Fin d, ‖coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))‖ :=
              norm_sum_le _ _
          _ = ∑ i : Fin d, |coeff i| * ‖p.toLocalCompletion (e i) - (b i : p.LocalCompletion)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_eq_abs, norm_sub_rev]
          _ ≤ ∑ _i : Fin d, (Mb * (‖R‖ + 1) * δ) * η := by
              refine Finset.sum_le_sum fun i _ ↦ mul_le_mul (hcoeff_bd i) (he_norm i).le
                (norm_nonneg _) (by positivity)
          _ = (d : ℝ) * ((Mb * (‖R‖ + 1) * δ) * η) := by simp
          _ ≤ (d + 1 : ℝ) * ((Mb * (‖R‖ + 1) * δ) * η) := by
              gcongr; linarith
          _ = ε / 4 := by
              dsimp only [η]; field_simp
      calc p (x - l)
          = ‖(J - R) (q.toLocalCompletion x) +
              ∑ i : Fin d, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))‖ := by
            rw [← Seminorm.norm_toLocalCompletion p, map_sub, hdecomp_p]
        _ ≤ ‖(J - R) (q.toLocalCompletion x)‖ +
              ‖∑ i : Fin d, coeff i • ((b i : p.LocalCompletion) - p.toLocalCompletion (e i))‖ :=
            norm_add_le _ _
        _ ≤ (c / (k : ℝ) ^ m + ε / 4) + ε / 4 := add_le_add h1 h2
        _ < c / (k : ℝ) ^ m + ε := by linarith
    let r' : ℝ := c / (k : ℝ) ^ m + ε
    have hr'_pos : 0 < r' := by positivity
    refine ⟨l, hlL, r' • (r'⁻¹ • (x - l)), Set.smul_mem_smul_set ?_, ?_⟩
    · rw [Seminorm.mem_ball_zero, map_smul_eq_mul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hr'_pos), inv_mul_lt_iff₀ hr'_pos, mul_one]
      exact hpxl
    · change l + r' • (r'⁻¹ • (x - l)) = x
      rw [smul_inv_smul₀ hr'_pos.ne', add_sub_cancel]
  · have himg : (⊤ : AddSubgroup E).subtype '' {x : (⊤ : AddSubgroup E) | (x : E) ∈ X} = X := by
      ext y
      simp
    rw [himg]
    exact q.ball_mem_nhds hq_cont hδ_pos
  · have himg : (⊤ : AddSubgroup E).subtype '' {x : (⊤ : AddSubgroup E) | (x : E) ∈ Y} = Y := by
      ext y
      simp
    rw [himg]
    intro y hy
    rw [Seminorm.mem_ball_zero] at hy
    exact hp0U (by rw [Seminorm.mem_ball_zero]; exact (hp0_le y).trans_lt hy)

/-! ### Concrete positive and negative witnesses -/

/-- Positive witness: `ℝ` is a Banaszczyk nuclear abelian group. -/
theorem isNuclearGroup_real : IsNuclearGroup ℝ :=
  let _ : IsNuclearSpace ℝ ℝ := IsNuclearSpace.of_finiteDimensional
  IsNuclearSpace.toIsNuclearGroup

/-- Positive witness: `ℝ` is a Schwartz topological group. -/
theorem isSchwartzGroup_real : IsSchwartzGroup ℝ :=
  let _ : IsNuclearSpace ℝ ℝ := IsNuclearSpace.of_finiteDimensional
  let _ : IsSchwartzSpace ℝ ℝ := IsNuclearSpace.toIsSchwartzSpace
  IsSchwartzGroup.of_isSchwartzSpace

/-- Positive witness: the discrete finite group `ZMod 2` is a Banaszczyk nuclear abelian group. -/
theorem isNuclearGroup_zmod_two : IsNuclearGroup (ZMod 2) :=
  IsNuclearGroup.of_discreteTopology

/-- Positive witness: the discrete finite group `ZMod 2` is a Schwartz topological group. -/
theorem isSchwartzGroup_zmod_two : IsSchwartzGroup (ZMod 2) :=
  IsSchwartzGroup.of_discreteTopology

/-- Negative witness: the Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is not a Schwartz
topological group. -/
theorem not_isSchwartzGroup_lp_two : ¬ IsSchwartzGroup (lp (fun _ : ℕ ↦ ℝ) 2) := by
  intro h
  obtain ⟨V, hV, hcov⟩ := h.exists_nhds_subset_finset_add_nsmulShrink
    (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / δ)
  have hn_pos : 1 ≤ n := by
    have hgt : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 4 / δ).trans hn
    exact_mod_cast (by exact_mod_cast hgt : (0 : ℕ) < n)
  obtain ⟨F, hF⟩ := hcov n
  let x : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun m ↦ (δ / 2) • lp.single (E := fun _ : ℕ ↦ ℝ) 2 m 1
  have hx_mem : ∀ m : ℕ, x m ∈ V := fun m ↦ by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
      norm_one, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hδ_pos)]
    exact half_lt_self hδ_pos
  have hpick : ∀ m : ℕ, ∃ y ∈ F, x m - y ∈ AddCommGroup.nsmulShrink
      (Metric.ball (0 : lp (fun _ : ℕ ↦ ℝ) 2) 1) n := fun m ↦ by
    obtain ⟨y, hyF, u, hu, hyu⟩ := hF (hx_mem m)
    refine ⟨y, hyF, ?_⟩
    rwa [← hyu, add_sub_cancel_left]
  choose y hyF hy_shrink using hpick
  obtain ⟨m₁, m₂, hne, hy_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun m : ℕ ↦ (⟨y m, hyF m⟩ : F))
  have hy_eq' : y m₁ = y m₂ := congrArg Subtype.val hy_eq
  have hnorm_sub : ∀ m : ℕ, ‖x m - y m‖ < δ / 4 := fun m ↦ by
    have hn_mem := hy_shrink m n hn_pos le_rfl
    rw [Metric.mem_ball, dist_zero_right, ← Nat.cast_smul_eq_nsmul ℝ n, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at hn_mem
    have h4 : 4 / δ < (n : ℝ) := hn
    have hn_pos_r : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 4 / δ).trans h4
    calc ‖x m - y m‖ < 1 / (n : ℝ) := (lt_div_iff₀' hn_pos_r).mpr hn_mem
      _ < δ / 4 := by
          rw [div_lt_div_iff₀ hn_pos_r (by norm_num), one_mul, mul_comm]
          exact (div_lt_iff₀ hδ_pos).mp h4
  have hsmall : ‖x m₁ - x m₂‖ < δ / 2 := by
    calc ‖x m₁ - x m₂‖ = ‖(x m₁ - y m₁) - (x m₂ - y m₂)‖ := by rw [hy_eq']; abel_nf
      _ ≤ ‖x m₁ - y m₁‖ + ‖x m₂ - y m₂‖ := norm_sub_le _ _
      _ < δ / 4 + δ / 4 := add_lt_add (hnorm_sub m₁) (hnorm_sub m₂)
      _ = δ / 2 := by ring
  have hbig : δ / 2 ≤ ‖x m₁ - x m₂‖ := by
    have hcoord : |(x m₁ - x m₂) m₁| ≤ ‖x m₁ - x m₂‖ :=
      lp.norm_apply_le_norm (by norm_num) (x m₁ - x m₂) m₁
    have hval : (x m₁ - x m₂) m₁ = δ / 2 := by
      dsimp only [x]
      rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply,
        lp.single_apply_self, lp.single_apply_ne (E := fun _ : ℕ ↦ ℝ) 2 m₂ 1 hne,
        smul_eq_mul, smul_eq_mul, mul_one, mul_zero, sub_zero]
    rwa [hval, abs_of_pos (half_pos hδ_pos)] at hcoord
  linarith

/-- Negative witness: the Hilbert sequence space `lp (fun _ : ℕ ↦ ℝ) 2` is not a Banaszczyk
nuclear abelian group. -/
theorem not_isNuclearGroup_lp_two : ¬ IsNuclearGroup (lp (fun _ : ℕ ↦ ℝ) 2) := fun h ↦
  not_isSchwartzGroup_lp_two (let _ := h; IsNuclearGroup.toIsSchwartzGroup)
