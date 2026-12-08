module

public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import PaperLib.AlgebraicTopology.ToricTopology.StanleyReisner
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link

import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Link

/-!
# Combinatorial Spheres, Face-Link Permanence, Suspension, and Ridge-Facet Matrices

Bistellar (Pachner) equivalence and facet-generated complexes, Hudson's face-link permanence
theorem (Lemma 1.17), closed weak pseudomanifold structure, simplicial suspensions and minimal
non-faces of joins, and the $\mathbb{Z}_2$ ridge-facet incidence matrix with exact kernel dimension
$\binom{|V|-1}{n}$.

## Main declarations

- `PreAbstractSimplicialComplex.stellarEquivalent_of_stellarSubdivision_eq`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.of_stellarSubdivision_eq`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.of_map_some_stellarSubdivision_eq`,
  `PreAbstractSimplicialComplex.ofFacetFinset`,
  `PreAbstractSimplicialComplex.ofFacetFinset_isCombinatorialSphere_iff_of_flip`:
  bistellar (Pachner) equivalence transfer and facet-generated complexes.
- `PreAbstractSimplicialComplex.link_stellarSubdivision_insert_erase`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.link_isCombinatorialSphere`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.zero_iff`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.isClosedWeakPseudomanifold`,
  `PreAbstractSimplicialComplex.IsClosedWeakPseudomanifold.exists_other_facet`:
  Hudson's face-link permanence theorem and closed weak pseudomanifold structure.
- `PreAbstractSimplicialComplex.suspension`, `PreAbstractSimplicialComplex.link_suspension_inl`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.suspension`,
  `PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_suspension`,
  `PreAbstractSimplicialComplex.isMinimalNonFace_join_iff`,
  `PreAbstractSimplicialComplex.isMinimalNonFace_suspension_iff`:
  simplicial suspension and minimal non-face characterizations for joins and suspensions.
- `PreAbstractSimplicialComplex.ridgeSet`,
  `PreAbstractSimplicialComplex.ridgeFacetMatrix`,
  `PreAbstractSimplicialComplex.facetCharVec`,
  `PreAbstractSimplicialComplex.isClosedWeakPseudomanifold_iff_ridgeFacetMatrix_mulVec`,
  `PreAbstractSimplicialComplex.facetCharVec_mem_ker_zmod2`,
  `PreAbstractSimplicialComplex.finrank_ker_ridgeFacetMatrix_powersetCard`:
  the ridge-facet incidence matrix, $\mathbb{Z}_2$ kernel characterization, and exact kernel
  dimension $\binom{|V|-1}{n}$.
- `PreAbstractSimplicialComplex.simplexBoundary_fin_three_witness`,
  `PreAbstractSimplicialComplex.not_isCombinatorialSphere_simplex_fin_two`,
  `PreAbstractSimplicialComplex.suspension_fin_two_witness`,
  `PreAbstractSimplicialComplex.not_isClosedWeakPseudomanifold_suspension_simplex_singleton`,
  `PreAbstractSimplicialComplex.ridgeFacetMatrix_fin_three_witness`,
  `PreAbstractSimplicialComplex.ridgeFacetMatrix_fin_three_nonPseudomanifold_witness`:
  positive and negative witnesses.
-/

public section

open Finset
open scoped Matrix

namespace PreAbstractSimplicialComplex

/-! ### Bistellar (Pachner) equivalence and facet-generated complexes -/

section Bistellar

variable {ι : Type*} {K L : PreAbstractSimplicialComplex ι} {σ τ : Finset ι} {v : ι} {n : ℕ}

/-- Two precomplexes with a common stellar subdivision at a fresh vertex are stellar equivalent. -/
theorem stellarEquivalent_of_stellarSubdivision_eq [DecidableEq ι]
    (hσ : σ ∈ K) (hτ : τ ∈ L) (hvK : ({v} : Finset ι) ∉ K) (hvL : ({v} : Finset ι) ∉ L)
    (heq : stellarSubdivision K σ v = stellarSubdivision L τ v) : StellarEquivalent K L :=
  (stellarEquivalent_stellarSubdivision hσ hvK).trans
    (heq ▸ (stellarEquivalent_stellarSubdivision hτ hvL).symm)

/-- Being a combinatorial $n$-sphere transfers across a common stellar subdivision. -/
theorem IsCombinatorialSphere.of_stellarSubdivision_eq [DecidableEq ι]
    (hK : IsCombinatorialSphere K n) (hσ : σ ∈ K) (hτ : τ ∈ L)
    (hvK : ({v} : Finset ι) ∉ K) (hvL : ({v} : Finset ι) ∉ L)
    (heq : PreAbstractSimplicialComplex.stellarSubdivision K σ v =
      PreAbstractSimplicialComplex.stellarSubdivision L τ v) : IsCombinatorialSphere L n :=
  hK.of_stellarEquivalentUpToRelabeling
    (stellarEquivalent_of_stellarSubdivision_eq hσ hτ hvK hvL
      heq).symm.stellarEquivalentUpToRelabeling

/-- Automatic fresh-vertex bistellar transfer via `none : Option ι`. -/
theorem IsCombinatorialSphere.of_map_some_stellarSubdivision_eq [DecidableEq ι]
    (hK : IsCombinatorialSphere K n) (hσ : σ ∈ K) (hτ : τ ∈ L)
    (heq : PreAbstractSimplicialComplex.stellarSubdivision (K.map Option.some)
        (σ.image Option.some) none =
      PreAbstractSimplicialComplex.stellarSubdivision (L.map Option.some)
        (τ.image Option.some) none) : IsCombinatorialSphere L n := by
  have hnone : ∀ M : PreAbstractSimplicialComplex ι,
      ({none} : Finset (Option ι)) ∉ M.map Option.some := fun _ h ↦ by
    obtain ⟨_, -, hρ⟩ := mem_map_iff.mp h
    obtain ⟨x, -, hx⟩ := mem_image.mp (hρ.symm ▸ mem_singleton_self none)
    exact Option.some_ne_none x hx
  let e : Option ι → ι ⊕ ℕ := Option.elim' (Sum.inr 0) Sum.inl
  have he_inj : Function.Injective e := fun a b h ↦ by cases a <;> cases b <;> simp_all [e]
  have hse' : StellarEquivalent (K.map (Sum.inl : ι → ι ⊕ ℕ)) (L.map (Sum.inl : ι → ι ⊕ ℕ)) := by
    simpa only [map_map, show e ∘ Option.some = (Sum.inl : ι → ι ⊕ ℕ) from rfl] using
      (stellarEquivalent_of_stellarSubdivision_eq (mem_map_iff.mpr ⟨σ, hσ, rfl⟩)
        (mem_map_iff.mpr ⟨τ, hτ, rfl⟩) (hnone K) (hnone L) heq).map e he_inj
  exact hK.of_stellarEquivalentUpToRelabeling
    (StellarEquivalentUpToRelabeling.of_common_relabeling
      ⟨Sum.inl, Sum.inl_injective⟩ ⟨Sum.inl, Sum.inl_injective⟩ hse'.symm)

/-- The simplicial precomplex generated by a finite family `F` of candidate facets. -/
def ofFacetFinset (F : Finset (Finset ι)) : PreAbstractSimplicialComplex ι where
  faces := {ρ : Finset ι | ρ.Nonempty ∧ ∃ φ ∈ F, ρ ⊆ φ}
  isRelLowerSet_faces := fun {_} ⟨hne, φ, hφF, hρ⟩ ↦
    ⟨hne, fun _ hω hωne ↦ ⟨hωne, φ, hφF, hω.trans hρ⟩⟩

/-- Definitional equation for `PreAbstractSimplicialComplex.ofFacetFinset`. -/
theorem ofFacetFinset_def (F : Finset (Finset ι)) :
    (ofFacetFinset F).faces = {ρ : Finset ι | ρ.Nonempty ∧ ∃ φ ∈ F, ρ ⊆ φ} := by rfl

/-- Membership in `ofFacetFinset F`. -/
@[simp, grind =]
theorem mem_ofFacetFinset_iff {F : Finset (Finset ι)} {ρ : Finset ι} :
    ρ ∈ ofFacetFinset F ↔ ρ.Nonempty ∧ ∃ φ ∈ F, ρ ⊆ φ := by rfl

/-- Every face-generating family `F` produces a precomplex with finitely many faces. -/
theorem finite_faces_ofFacetFinset (F : Finset (Finset ι)) : (ofFacetFinset F).faces.Finite := by
  classical
  exact (F.biUnion powerset).finite_toSet.subset fun _ hρ ↦
    let ⟨_, φ, hφ, h⟩ := mem_ofFacetFinset_iff.mp hρ
    mem_coe.mpr (mem_biUnion.mpr ⟨φ, hφ, mem_powerset.mpr h⟩)

/-- If every member of `F` has cardinality `n + 1`, then `ofFacetFinset F` is pure of
dimension `n`. -/
theorem isPure_ofFacetFinset {F : Finset (Finset ι)} (hF : ∀ φ ∈ F, φ.card = n + 1) :
    (ofFacetFinset F).IsPure n :=
  isPure_iff.mpr fun _ hρ ↦ by
    obtain ⟨-, φ, hφF, hρφ⟩ := mem_ofFacetFinset_iff.mp hρ; have hc := hF φ hφF
    exact ⟨φ, mem_ofFacetFinset_iff.mpr ⟨card_pos.mp (by omega), φ, hφF, Subset.rfl⟩, hρφ, hc⟩

private lemma bistellar_flip_stellar_le [DecidableEq ι] {F₁ F₂ : Finset (Finset ι)}
    {σ τ : Finset ι} (hτ : τ.Nonempty) (hdisj : Disjoint σ τ) (hnotτ : ∀ φ ∈ F₁, ¬ τ ⊆ φ)
    (hBsub : ∀ y ∈ σ, τ ∪ σ.erase y ∈ F₂) (hrest : ∀ φ ∈ F₁, ¬ σ ⊆ φ → φ ∈ F₂)
    (hstar : ∀ φ ∈ F₁, σ ⊆ φ → ∃ x ∈ τ, φ = σ ∪ τ.erase x) :
    stellarSubdivision ((ofFacetFinset F₁).map Option.some) (σ.image Option.some) none ≤
      stellarSubdivision ((ofFacetFinset F₂).map Option.some) (τ.image Option.some) none := by
  have hnotx : ∀ {ρ : Finset ι} {x : ι}, x ∈ τ → ρ ⊆ σ ∪ τ.erase x → ¬ τ ⊆ ρ := fun hx hρ hτρ ↦
    (mem_union.mp (hρ (hτρ hx))).elim (fun h ↦ disjoint_left.mp hdisj h hx)
      (fun h ↦ (mem_erase.mp h).1 rfl)
  have hswap : ∀ {ρ : Finset ι} {x y : ι}, ρ ⊆ σ ∪ τ.erase x → y ∉ ρ → ρ ⊆ τ ∪ σ.erase y :=
    fun hρ hyρ _ hz ↦ (mem_union.mp (hρ hz)).elim
      (fun h ↦ mem_union_right _ (mem_erase.mpr ⟨fun e ↦ hyρ (e ▸ hz), h⟩))
      (fun h ↦ mem_union_left _ (mem_of_mem_erase h))
  have himg : ∀ (η : Finset (Option ι)), none ∉ η → ∃ ρ : Finset ι, ρ.image Option.some = η :=
    fun η hη ↦ ⟨η.preimage Option.some (Option.some_injective ι).injOn,
      by ext (_ | a) <;> simp [hη]⟩
  have hmap : ∀ (M : PreAbstractSimplicialComplex ι) (ρ : Finset ι),
      ρ.image Option.some ∈ M.map Option.some ↔ ρ ∈ M := fun _ ρ ↦
    ⟨fun h ↦ let ⟨_, h', e⟩ := mem_map_iff.mp h; (image_inj (Option.some_injective ι)).mp e ▸ h',
      fun h ↦ mem_map_iff.mpr ⟨ρ, h, rfl⟩⟩
  refine IsConcreteLE.le_iff.mpr fun ω hω ↦ ?_
  by_cases hnone : none ∈ ω
  · obtain ⟨ρ, hρ⟩ := himg (ω.erase none) (notMem_erase none ω)
    rw [show ω = insert none (ρ.image Option.some) by rw [hρ, insert_erase hnone],
      insert_mem_stellarSubdivision_iff (by simp), ← image_union,
      image_subset_image_iff (Option.some_injective ι), hmap] at hω ⊢
    obtain ⟨hσρ, -, φ, hφF, hρσφ⟩ := hω
    obtain ⟨x, hxτ, rfl⟩ := hstar φ hφF (subset_union_right.trans hρσφ)
    obtain ⟨y, hyσ, hyρ⟩ := not_subset.mp hσρ
    exact ⟨hnotx hxτ (subset_union_left.trans hρσφ),
      mem_ofFacetFinset_iff.mpr ⟨hτ.mono subset_union_right, τ ∪ σ.erase y, hBsub y hyσ,
        union_subset (hswap (subset_union_left.trans hρσφ) hyρ) subset_union_left⟩⟩
  · obtain ⟨ρ, rfl⟩ := himg ω hnone
    rw [mem_stellarSubdivision_iff_of_notMem hnone,
      image_subset_image_iff (Option.some_injective ι), hmap] at hω ⊢
    obtain ⟨⟨hρne, φ, hφF, hρφ⟩, hσρ⟩ := hω
    by_cases hσφ : σ ⊆ φ
    · obtain ⟨x, hxτ, rfl⟩ := hstar φ hφF hσφ; obtain ⟨y, hyσ, hyρ⟩ := not_subset.mp hσρ
      exact ⟨mem_ofFacetFinset_iff.mpr ⟨hρne, τ ∪ σ.erase y, hBsub y hyσ, hswap hρφ hyρ⟩,
        hnotx hxτ hρφ⟩
    · exact ⟨mem_ofFacetFinset_iff.mpr ⟨hρne, φ, hrest φ hφF hσφ, hρφ⟩,
        fun hτρ ↦ hnotτ φ hφF (hτρ.trans hρφ)⟩

/-- Decidable-friendly bistellar (Pachner) flip criterion on facet-generated complexes. -/
theorem ofFacetFinset_isCombinatorialSphere_iff_of_flip [DecidableEq ι]
    {F : Finset (Finset ι)} (hσ : σ.Nonempty) (hτ : τ.Nonempty) (hdisj : Disjoint σ τ)
    (hτnot : τ ∉ ofFacetFinset F) (hAsub : ∀ x ∈ τ, σ ∪ τ.erase x ∈ F)
    (hstar : ∀ φ ∈ F, σ ⊆ φ → ∃ x ∈ τ, φ = σ ∪ τ.erase x) :
    IsCombinatorialSphere (ofFacetFinset F) n ↔
      IsCombinatorialSphere
        (ofFacetFinset ((F \ τ.image fun x ↦ σ ∪ τ.erase x) ∪
          σ.image fun y ↦ τ ∪ σ.erase y)) n := by
  let F' := (F \ τ.image fun x ↦ σ ∪ τ.erase x) ∪ σ.image fun y ↦ τ ∪ σ.erase y
  have hnotτF : ∀ φ ∈ F, ¬ τ ⊆ φ := fun φ hφ h ↦ hτnot (mem_ofFacetFinset_iff.mpr ⟨hτ, φ, hφ, h⟩)
  have hσK : σ ∈ ofFacetFinset F :=
    let ⟨x, hx⟩ := hτ; mem_ofFacetFinset_iff.mpr ⟨hσ, σ ∪ τ.erase x, hAsub x hx, subset_union_left⟩
  have hτL : τ ∈ ofFacetFinset F' := let ⟨y, hy⟩ := hσ
    mem_ofFacetFinset_iff.mpr ⟨hτ, τ ∪ σ.erase y, mem_union_right _ (mem_image_of_mem _ hy),
      subset_union_left⟩
  have hEq : stellarSubdivision ((ofFacetFinset F).map Option.some) (σ.image Option.some) none =
      stellarSubdivision ((ofFacetFinset F').map Option.some) (τ.image Option.some) none :=
    le_antisymm
      (bistellar_flip_stellar_le hτ hdisj hnotτF
        (fun _ hy ↦ mem_union_right _ (mem_image_of_mem _ hy))
        (fun φ hφ hnot ↦ mem_union_left _ (mem_sdiff.mpr ⟨hφ, fun hA ↦
          let ⟨_, _, e⟩ := mem_image.mp hA; hnot (e ▸ subset_union_left)⟩)) hstar)
      (bistellar_flip_stellar_le hσ hdisj.symm
        (fun φ hφ hσφ ↦ (mem_union.mp hφ).elim
          (fun h ↦ let ⟨x, hx, e⟩ := hstar φ (mem_sdiff.mp h).1 hσφ
            (mem_sdiff.mp h).2 (e ▸ mem_image_of_mem _ hx))
          (fun h ↦ let ⟨y, hy, e⟩ := mem_image.mp h
            (mem_union.mp ((e ▸ hσφ) hy)).elim (disjoint_left.mp hdisj hy)
              fun h' ↦ (mem_erase.mp h').1 rfl)) hAsub
        (fun φ hφ hnot ↦ (mem_union.mp hφ).elim (fun h ↦ (mem_sdiff.mp h).1)
          (fun h ↦ let ⟨_, _, e⟩ := mem_image.mp h; absurd (e ▸ subset_union_left) hnot))
        (fun φ hφ hτφ ↦ (mem_union.mp hφ).elim
          (fun h ↦ absurd hτφ (hnotτF φ (mem_sdiff.mp h).1))
          (fun h ↦ let ⟨y, hy, e⟩ := mem_image.mp h; ⟨y, hy, e.symm⟩)))
  exact ⟨fun hK ↦ hK.of_map_some_stellarSubdivision_eq hσK hτL hEq,
    fun hL ↦ hL.of_map_some_stellarSubdivision_eq hτL hσK hEq.symm⟩

end Bistellar

/-! ### Face-link permanence (Hudson Lemma 1.17) and closed weak pseudomanifold structure -/

section FaceLinkPermanence

variable {ι : Type*} [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
  {σ τ : Finset ι} {v a : ι} {n : ℕ}

private lemma isClosedWeakPseudomanifold_of_encard_eq_two {α : Type*}
    {M : PreAbstractSimplicialComplex α} {d : ℕ} (hpure : M.IsPure d)
    (h2 : ∀ ⦃ρ : Finset α⦄, M.IsRidge d ρ → (M.incidentFacets d ρ).encard = 2) :
    M.IsClosedWeakPseudomanifold d :=
  isClosedWeakPseudomanifold_iff.mpr
    ⟨isWeakPseudomanifold_iff.mpr ⟨hpure, fun _ hρ ↦ (h2 hρ).le⟩,
      pseudomanifoldBoundary_eq_bot_iff.mpr fun _ hρ ↦ by
        obtain ⟨hρr, hρ1⟩ := isBoundaryRidge_iff.mp hρ
        exact absurd (hρ1.symm.trans (h2 hρr)) (by decide)⟩

/-- In a closed weak `d`-pseudomanifold (`1 ≤ d`), replacing a vertex `v` of a facet `σ` yields
a unique other facet `insert x (σ.erase v)` with `x ∉ σ`. -/
theorem IsClosedWeakPseudomanifold.exists_other_facet
    {K : PreAbstractSimplicialComplex ι} {d : ℕ} (hd : 1 ≤ d)
    (hK : K.IsClosedWeakPseudomanifold d) {σ : Finset ι} (hσ : σ ∈ K) (hσc : σ.card = d + 1)
    {v : ι} (hv : v ∈ σ) : ∃ x : ι, x ∉ σ ∧ insert x (σ.erase v) ∈ K := by
  obtain ⟨hKw, hbot⟩ := isClosedWeakPseudomanifold_iff.mp hK
  have hrid : K.IsRidge d (σ.erase v) := isRidge_iff.mpr
    ⟨(K.isRelLowerSet_faces hσ).2 (erase_subset v σ)
      (card_pos.mp (by rw [card_erase_of_mem hv, hσc]; omega)),
      by rw [card_erase_of_mem hv, hσc, Nat.add_sub_cancel]⟩
  obtain ⟨-, σ₁, σ₂, hne, hset⟩ := isInteriorRidge_iff_exists_pair.mp
    ((hKw.isBoundaryRidge_or_isInteriorRidge hrid).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hbot (σ.erase v)))
  have hσinc : σ ∈ K.incidentFacets d (σ.erase v) :=
    mem_incidentFacets_iff.mpr ⟨hσ, erase_subset v σ, hσc⟩
  obtain ⟨τ, hτinc, hτσ⟩ : ∃ τ ∈ K.incidentFacets d (σ.erase v), τ ≠ σ := by
    rw [hset] at hσinc ⊢
    rcases hσinc with rfl | rfl; exacts [⟨σ₂, Or.inr rfl, hne.symm⟩, ⟨σ₁, Or.inl rfl, hne⟩]
  obtain ⟨hτK, hρτ, hτc⟩ := mem_incidentFacets_iff.mp hτinc
  obtain ⟨x, hx⟩ := card_eq_one.mp (by
    rw [card_sdiff_of_subset hρτ, hτc, card_erase_of_mem hv, hσc]; omega : (τ \ σ.erase v).card = 1)
  have hτeq : τ = insert x (σ.erase v) := by rw [← sdiff_union_of_subset hρτ, hx, singleton_union]
  refine ⟨x, fun hxσ ↦ ?_, hτeq ▸ hτK⟩
  by_cases hxv : x = v
  · exact hτσ (by rw [hτeq, hxv, insert_erase hv])
  · exact (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2 (mem_erase.mpr ⟨hxv, hxσ⟩)

private lemma join_bot_left {α β : Type*} [DecidableEq α] [DecidableEq β]
    (L : PreAbstractSimplicialComplex β) :
    join (⊥ : PreAbstractSimplicialComplex α) L = L.map Sum.inr :=
  SetLike.ext fun τ ↦ by
    rw [mem_join_iff, mem_map_iff]
    refine ⟨fun ⟨hτne, hl, hr⟩ ↦ ?_, fun ⟨_, hsL, h⟩ ↦ h ▸
      ⟨(L.isRelLowerSet_faces hsL).1.image Sum.inr, Or.inl (by ext; simp),
        Or.inr (by convert hsL; ext; simp)⟩⟩
    have hl0 : τ.toLeft = ∅ := hl.resolve_right (Set.notMem_empty _)
    have hrL : τ.toRight ∈ L := hr.resolve_left fun h0 ↦ hτne.ne_empty (by
      have := τ.toLeft_disjSum_toRight
      rw [hl0, h0, empty_disjSum, map_empty] at this; exact this.symm)
    exact ⟨τ.toRight, hrL, by
      have := τ.toLeft_disjSum_toRight; rwa [hl0, empty_disjSum, map_eq_image] at this⟩

private lemma join_bot_right {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : PreAbstractSimplicialComplex α) :
    join K (⊥ : PreAbstractSimplicialComplex β) = K.map Sum.inl := by
  simpa only [map_join_swap, map_map,
    show Sum.swap ∘ Sum.inr = (Sum.inl : α → α ⊕ β) from rfl] using
    congrArg (fun C ↦ C.map Sum.swap) (join_bot_left (α := β) K)

/-- Inverse-stellar link identity: replacing `a ∈ σ` by fresh `v` in `τ ⊇ σ` preserves the link. -/
theorem link_stellarSubdivision_insert_erase (hv : ({v} : Finset ι) ∉ K) (hτ : τ ∈ K)
    (hστ : σ ⊆ τ) (ha : a ∈ σ) :
    link (stellarSubdivision K σ v) (insert v (τ.erase a)) = link K τ := by
  have hunion : τ.erase a ∪ σ = τ := (erase_union_of_mem ha τ).trans (union_eq_left.mpr hστ)
  rw [link_stellarSubdivision_insert hv fun h ↦
    notMem_of_singleton_notMem hv hτ (mem_of_mem_erase h)]
  refine SetLike.ext fun ω ↦ ?_
  simp only [mem_link_nonempty, mem_inf, mem_closedStar_nonempty, mem_deletion]
  refine ⟨fun ⟨hωne, hdis, ⟨_, hK⟩, _, hnotσ⟩ ↦ ⟨hωne,
    by rw [← insert_erase (hστ ha), disjoint_insert_right]
       exact ⟨fun haω ↦ hnotσ fun x hxσ ↦ if hxa : x = a then mem_union_left _ (hxa ▸ haω)
         else mem_union_right _ (mem_erase.mpr ⟨hxa, hστ hxσ⟩), hdis⟩,
    by rwa [union_assoc, hunion] at hK⟩, fun ⟨hωne, hdisτ, hωτK⟩ ↦
    ⟨hωne, hdisτ.mono_right (erase_subset a τ),
      ⟨hωne.mono subset_union_left, by rwa [union_assoc, hunion]⟩,
      (K.isRelLowerSet_faces hωτK).2 (union_subset_union Subset.rfl (erase_subset a τ))
        (hωne.mono subset_union_left),
      fun hsub ↦ (by simp [disjoint_right.mp hdisτ (hστ ha)] : a ∉ ω ∪ τ.erase a) (hsub ha)⟩⟩

private def AllLinksSphere {α : Type*} [DecidableEq α]
    (M : PreAbstractSimplicialComplex α) (n : ℕ) : Prop :=
  M.IsPure n ∧ ∀ ⦃τ : Finset α⦄, τ ∈ M → τ.card ≤ n → IsCombinatorialSphere (link M τ) (n - τ.card)

private lemma allLinksSphere_map_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {M : PreAbstractSimplicialComplex α} {n : ℕ} {f : α → β} (hf : Function.Injective f) :
    AllLinksSphere (M.map f) n ↔ AllLinksSphere M n :=
  and_congr (isPure_map_iff f hf) ⟨fun h τ hτ hcard ↦ by
    have hc := card_image_of_injective τ hf
    have hs := h (mem_map_iff.mpr ⟨τ, hτ, rfl⟩) (hc.symm ▸ hcard)
    rw [← map_link f hf, hc] at hs; exact hs.of_map hf, fun h _ hω hcard ↦ by
    obtain ⟨τ, hτ, rfl⟩ := mem_map_iff.mp hω; have hc := card_image_of_injective τ hf
    rw [← map_link f hf, hc]; exact (h hτ (hc ▸ hcard)).map f hf⟩

private lemma allLinksSphere_stellarSubdivision_iff {α : Type*} [DecidableEq α]
    {M : PreAbstractSimplicialComplex α} {σ : Finset α} {v : α} {n : ℕ}
    (hσ : σ ∈ M) (hv : ({v} : Finset α) ∉ M) :
    AllLinksSphere (stellarSubdivision M σ v) n ↔ AllLinksSphere M n := by
  refine ⟨fun ⟨hpure', hlinks'⟩ ↦ ⟨(isPure_stellarSubdivision_iff hσ hv).mp hpure',
    fun τ hτ hcard ↦ ?_⟩, fun ⟨hpure, hlinks⟩ ↦ ⟨hpure.stellarSubdivision hv, fun τ hτ hcard ↦ ?_⟩⟩
  · have hvτ : v ∉ τ := notMem_of_singleton_notMem hv hτ
    by_cases hστ : σ ⊆ τ
    · obtain ⟨a, ha⟩ := (M.isRelLowerSet_faces hσ).1
      have hc : (insert v (τ.erase a)).card = τ.card := by
        rw [card_insert_of_notMem (fun h ↦ hvτ (mem_of_mem_erase h)), card_erase_of_mem (hστ ha)]
        have := card_pos.mpr ⟨a, hστ ha⟩; omega
      have hs := hlinks' (insert_erase_mem_stellarSubdivision hτ hvτ hστ ha) (hc.symm ▸ hcard)
      rwa [link_stellarSubdivision_insert_erase hv hτ hστ ha, hc] at hs
    · exact (hlinks' ((mem_stellarSubdivision_iff_of_notMem hvτ).mpr ⟨hτ, hστ⟩) hcard
        ).of_stellarEquivalentUpToRelabeling (stellarEquivalent_link_stellarSubdivision_of_notMem
          (fun h ↦ hv (link_le h)) hvτ (sdiff_nonempty.mpr hστ)).stellarEquivalentUpToRelabeling
  · by_cases hvτ : v ∈ τ
    · let ρ := τ.erase v; have hvρ : v ∉ ρ := notMem_erase v τ
      have hτ_eq : τ = insert v ρ := (insert_erase hvτ).symm
      have hτc : τ.card = ρ.card + 1 := by rw [hτ_eq, card_insert_of_notMem hvρ]
      obtain ⟨hnotσ, hρσM⟩ := (insert_mem_stellarSubdivision_iff hvρ).mp (hτ_eq ▸ hτ)
      let p : α ↪ α ⊕ α := TauCeti.partitionEmbedding (· ∈ σ)
      have hmap_link : (link (stellarSubdivision M σ v) τ).map p =
          join (simplexBoundary (σ \ ρ)) (link M (ρ ∪ σ)) := by
        rw [hτ_eq, link_stellarSubdivision_insert hv hvρ, map_link p p.injective,
          map_closedStar_inf_deletion_eq_join hσ, image_partitionEmbedding,
          filter_mem_eq_inter, filter_notMem_eq_sdiff]
        have hl : ρ ∩ σ = ∅ ∨ ρ ∩ σ ∈ simplexBoundary σ :=
          (ρ ∩ σ).eq_empty_or_nonempty.imp id fun hne ↦ mem_simplexBoundary.mpr ⟨hne,
            Finset.ssubset_iff_subset_ne.mpr
              ⟨inter_subset_right, fun e ↦ hnotσ (e ▸ inter_subset_left)⟩⟩
        have hr : ρ \ σ = ∅ ∨ ρ \ σ ∈ link M σ :=
          (ρ \ σ).eq_empty_or_nonempty.imp id fun hne ↦ mem_link_nonempty.mpr ⟨hne,
            sdiff_disjoint, by rwa [sdiff_union_self_eq_union]⟩
        rw [link_join hl hr, link_simplexBoundary inter_subset_right, link_link sdiff_disjoint.symm,
          show σ \ (ρ ∩ σ) = σ \ ρ by ext x; simp,
          show σ ∪ (ρ \ σ) = ρ ∪ σ by ext x; simp; tauto]
      have hspos : 1 ≤ (σ \ ρ).card := card_pos.mpr (sdiff_nonempty.mpr hnotσ)
      have huc : (ρ ∪ σ).card = ρ.card + (σ \ ρ).card := by
        rw [show ρ ∪ σ = ρ ∪ (σ \ ρ) by ext x; simp, card_union_of_disjoint disjoint_sdiff]
      have hule : (ρ ∪ σ).card ≤ n + 1 := hpure.card_le hρσM
      refine IsCombinatorialSphere.of_map p.injective ?_; rw [hmap_link]
      by_cases hs1 : (σ \ ρ).card = 1
      · obtain ⟨b, hb⟩ := card_eq_one.mp hs1; rw [hb, simplexBoundary_singleton, join_bot_left]
        have hs := hlinks hρσM (by omega); rw [show (ρ ∪ σ).card = τ.card by omega] at hs
        exact hs.map Sum.inr Sum.inr_injective
      · by_cases htop : (ρ ∪ σ).card = n + 1
        · rw [(hpure.link_eq_bot_iff hρσM).mpr htop, join_bot_right]
          exact (isCombinatorialSphere_simplexBoundary (n := n - τ.card) (by omega)).map
            Sum.inl Sum.inl_injective
        · simpa only [show (σ \ ρ).card - 2 + (n - (ρ ∪ σ).card) + 1 = n - τ.card by omega] using
            (isCombinatorialSphere_simplexBoundary (V := σ \ ρ) (n := (σ \ ρ).card - 2)
              (by omega)).join (hlinks hρσM (by omega))
    · obtain ⟨hτM, hnotσ⟩ := (mem_stellarSubdivision_iff_of_notMem hvτ).mp hτ
      exact (hlinks hτM hcard).of_stellarEquivalentUpToRelabeling
        (stellarEquivalent_link_stellarSubdivision_of_notMem (fun h ↦ hv (link_le h)) hvτ
          (sdiff_nonempty.mpr hnotσ)).symm.stellarEquivalentUpToRelabeling

/-- **Face-link permanence**: in a combinatorial $n$-sphere, the link of every
face `τ ∈ K` with `τ.card ≤ n` is a combinatorial `(n - τ.card)`-sphere. -/
theorem IsCombinatorialSphere.link_isCombinatorialSphere
    (hK : IsCombinatorialSphere K n) (hτ : τ ∈ K) (hcard : τ.card ≤ n) :
    IsCombinatorialSphere (link K τ) (n - τ.card) := by
  have hse : ∀ {A B : PreAbstractSimplicialComplex (ι ⊕ ℕ)},
      StellarEquivalent A B → (AllLinksSphere A n ↔ AllLinksSphere B n) := fun h ↦
    h.induction_on (P := fun A B ↦ AllLinksSphere A n ↔ AllLinksSphere B n)
      (fun _ _ hM ↦ let ⟨_, _, hσ, hv, e⟩ := isStellarMove_iff.mp hM
        e ▸ (allLinksSphere_stellarSubdivision_iff hσ hv).symm)
      (fun _ ↦ Iff.rfl) (fun _ _ ih ↦ ih.symm) (fun _ _ _ h1 h2 ↦ h1.trans h2)
  have hrel : ∀ {A B : PreAbstractSimplicialComplex ι},
      StellarEquivalentUpToRelabeling A B → (AllLinksSphere A n ↔ AllLinksSphere B n) := fun h ↦
    h.induction_on (P := fun A B ↦ AllLinksSphere A n ↔ AllLinksSphere B n)
      (fun _ _ f g he ↦ (allLinksSphere_map_iff f.injective).symm.trans
        ((hse he).trans (allLinksSphere_map_iff g.injective)))
      (fun _ ↦ Iff.rfl) (fun _ _ ih ↦ ih.symm) (fun _ _ _ h1 h2 ↦ h1.trans h2)
  obtain ⟨V, hV, he⟩ := isCombinatorialSphere_iff.mp hK
  exact ((hrel he).mpr ⟨isPure_simplexBoundary hV, fun _ hρ hρc ↦
    isCombinatorialSphere_link_simplexBoundary hV (mem_simplexBoundary.mp hρ).2.subset hρc⟩).2
      hτ hcard

/-- A precomplex is a combinatorial $0$-sphere iff it is `simplexBoundary V` for `V.card = 2`. -/
theorem IsCombinatorialSphere.zero_iff :
    IsCombinatorialSphere K 0 ↔ ∃ V : Finset ι, V.card = 2 ∧ K = simplexBoundary V := by
  rw [isCombinatorialSphere_zero_iff]
  exact ⟨fun ⟨v, w, hvw, h⟩ ↦ ⟨{v, w}, card_pair hvw, h⟩, fun ⟨V, hV, h⟩ ↦
    let ⟨v, w, hvw, e⟩ := card_eq_two.mp hV; ⟨v, w, hvw, e ▸ h⟩⟩

/-- Every combinatorial $n$-sphere is a closed weak $n$-pseudomanifold. -/
theorem IsCombinatorialSphere.isClosedWeakPseudomanifold (hK : IsCombinatorialSphere K n) :
    K.IsClosedWeakPseudomanifold n := by
  refine isClosedWeakPseudomanifold_of_encard_eq_two hK.isPure fun ρ hρ ↦ ?_
  obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ
  obtain ⟨u, w, huw, hlink⟩ := isCombinatorialSphere_zero_iff.mp
    (by simpa [hρc] using hK.link_isCombinatorialSphere hρK hρc.le)
  have hmem : ∀ x ∈ ({u, w} : Finset ι), x ∉ ρ ∧ insert x ρ ∈ K := fun x hx ↦ by
    obtain ⟨-, hdis, hface⟩ := mem_link.mp (hlink.symm ▸ singleton_mem_simplexBoundary.mpr
      ⟨hx, fun e ↦ huw (by have h1 := congrArg card e; simp [card_pair huw] at h1)⟩)
    exact ⟨disjoint_singleton_left.mp hdis, by rwa [singleton_union] at hface⟩
  obtain ⟨huρ, huK⟩ := hmem u (mem_insert_self u {w})
  obtain ⟨hwρ, hwK⟩ := hmem w (mem_insert_of_mem (mem_singleton_self w))
  have hne : insert u ρ ≠ insert w ρ := fun h ↦
    huw ((mem_insert.mp (h ▸ mem_insert_self u ρ)).resolve_right huρ)
  suffices hset : K.incidentFacets n ρ = {insert u ρ, insert w ρ} by rw [hset, Set.encard_pair hne]
  ext η; simp only [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hηK, hρη, hηc⟩ ↦ ?_, fun h ↦ h.elim
    (fun e ↦ e ▸ ⟨huK, subset_insert u ρ, by rw [card_insert_of_notMem huρ, hρc]⟩)
    (fun e ↦ e ▸ ⟨hwK, subset_insert w ρ, by rw [card_insert_of_notMem hwρ, hρc]⟩)⟩
  obtain ⟨x, hx⟩ := card_eq_one.mp
    (by rw [card_sdiff_of_subset hρη, hηc, hρc]; omega : (η \ ρ).card = 1)
  have hη_eq : η = insert x ρ := by rw [← sdiff_union_of_subset hρη, hx, singleton_union]
  have hxl : ({x} : Finset ι) ∈ simplexBoundary ({u, w} : Finset ι) :=
    hlink ▸ mem_link_nonempty.mpr ⟨singleton_nonempty x,
      disjoint_singleton_left.mpr (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2,
      by rwa [singleton_union, ← hη_eq]⟩
  rcases mem_insert.mp (singleton_mem_simplexBoundary.mp hxl).1 with rfl | hxw
  · exact Or.inl hη_eq
  · exact Or.inr (mem_singleton.mp hxw ▸ hη_eq)

end FaceLinkPermanence

/-! ### Simplicial suspension and minimal non-faces of joins -/

section SuspensionAndJoinMNF

variable {α β ι : Type*}

/-- The simplicial suspension `ΣK`, defined as the join with `simplexBoundary {false, true}`. -/
def suspension (K : PreAbstractSimplicialComplex ι) : PreAbstractSimplicialComplex (Bool ⊕ ι) :=
  join (simplexBoundary ({false, true} : Finset Bool)) K

/-- Definitional equation for `PreAbstractSimplicialComplex.suspension`. -/
theorem suspension_def (K : PreAbstractSimplicialComplex ι) :
    K.suspension = join (simplexBoundary ({false, true} : Finset Bool)) K := by rfl

/-- Membership in `K.suspension`. -/
@[simp, grind =]
theorem mem_suspension_iff {K : PreAbstractSimplicialComplex ι} {σ : Finset (Bool ⊕ ι)} :
    σ ∈ K.suspension ↔
      σ.Nonempty ∧ σ.toLeft ≠ {false, true} ∧ (σ.toRight = ∅ ∨ σ.toRight ∈ K) := by
  rw [suspension_def, mem_join_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
  have hsub : σ.toLeft ⊆ ({false, true} : Finset Bool) := fun b _ ↦ by cases b <;> simp
  rcases σ.toLeft.eq_empty_or_nonempty with h0 | hne
  · simp only [h0, true_or, true_iff]; decide
  · simp [hne, hne.ne_empty, hsub]

/-- The link of either suspension pole `Sum.inl b` in `K.suspension` is `K.map Sum.inr`. -/
@[simp] theorem link_suspension_inl [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (b : Bool) : K.suspension.link {Sum.inl (β := ι) b} = K.map Sum.inr := SetLike.ext fun ρ ↦ by
  rw [mem_link_nonempty, mem_map_iff, disjoint_singleton_right, union_singleton,
    mem_suspension_iff]
  refine ⟨fun ⟨hρne, hb, _, hleft, hright⟩ ↦ ?_, fun ⟨σ, hσK, hEq⟩ ↦ ?_⟩
  · have hnb : Sum.inl (β := ι) (!b) ∉ ρ := fun h' ↦ hleft (ext fun c ↦ by
      cases b <;> cases c <;> simp_all [mem_toLeft])
    have hL0 : ρ.toLeft = ∅ := eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
      by_cases hcb : c = b
      · subst hcb; exact hb (mem_toLeft.mp hc)
      · have hceq : c = !b := by cases b <;> cases c <;> simp_all
        exact hnb (hceq ▸ mem_toLeft.mp hc)
    have hRne : ρ.toRight.Nonempty := by_contra fun h0 ↦ by
      rw [not_nonempty_iff_eq_empty] at h0; have := ρ.toLeft_disjSum_toRight
      rw [hL0, h0, empty_disjSum, map_empty] at this; exact hρne.ne_empty this.symm
    have hReq : (insert (Sum.inl (β := ι) b) ρ).toRight = ρ.toRight := by
      ext x; simp [mem_toRight]
    refine ⟨ρ.toRight, (hReq ▸ hright).resolve_left hRne.ne_empty, ?_⟩
    have := ρ.toLeft_disjSum_toRight; rwa [hL0, empty_disjSum, map_eq_image] at this
  · subst hEq
    refine ⟨(K.isRelLowerSet_faces hσK).1.image Sum.inr, by simp, insert_nonempty _ _,
      fun hEq ↦ ?_, Or.inr (by
        have hR : (insert (Sum.inl (β := ι) b)
            (σ.image (Sum.inr : ι → Bool ⊕ ι))).toRight = σ := by ext x; simp [mem_toRight]
        rwa [hR])⟩
    have ht : (!b) ∈ (insert (Sum.inl (β := ι) b)
        (σ.image (Sum.inr : ι → Bool ⊕ ι))).toLeft := by rw [hEq]; cases b <;> simp
    have ht' := mem_toLeft.mp ht
    cases b <;> simp at ht'

/-- The suspension of a combinatorial $n$-sphere is a combinatorial $(n + 1)$-sphere. -/
theorem IsCombinatorialSphere.suspension [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {n : ℕ} (hK : IsCombinatorialSphere K n) : IsCombinatorialSphere K.suspension (n + 1) := by
  rw [suspension_def]
  simpa only [Nat.zero_add] using
    (isCombinatorialSphere_simplexBoundary (V := ({false, true} : Finset Bool)) (n := 0)
      (by decide)).join hK

/-- For $1 \le n$ and a nonvoid closed weak $n$-pseudomanifold $K$, `K.suspension` is a closed
weak $(n + 1)$-pseudomanifold. -/
theorem isClosedWeakPseudomanifold_suspension {K : PreAbstractSimplicialComplex ι} {n : ℕ}
    (hn : 1 ≤ n) (hKne : K ≠ ⊥) (hK : K.IsClosedWeakPseudomanifold n) :
    K.suspension.IsClosedWeakPseudomanifold (n + 1) := by
  classical
  obtain ⟨hKw, hKbot⟩ := isClosedWeakPseudomanifold_iff.mp hK; have hKpure := hKw.isPure
  have hK2 : ∀ ⦃ρ : Finset ι⦄, K.IsRidge n ρ → (K.incidentFacets n ρ).encard = 2 := fun ρ hρ ↦
    (isInteriorRidge_iff.mp ((hKw.isBoundaryRidge_or_isInteriorRidge hρ).resolve_left
      (pseudomanifoldBoundary_eq_bot_iff.mp hKbot ρ))).2
  have hble : ∀ s : Finset Bool, s ≠ {false, true} → s.card ≤ 1 := fun s hs ↦ by
    simpa using Nat.lt_succ_iff.mp (card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨fun c _ ↦ by cases c <;> simp, hs⟩))
  have hsub : ∀ {s₁ s₂ : Finset Bool} {t₁ t₂ : Finset ι},
      s₁ ⊆ s₂ → t₁ ⊆ t₂ → s₁.disjSum t₁ ⊆ s₂.disjSum t₂ := fun hs ht x hx ↦ by
    cases x with
    | inl _ => exact inl_mem_disjSum.mpr (hs (inl_mem_disjSum.mp hx))
    | inr _ => exact inr_mem_disjSum.mpr (ht (inr_mem_disjSum.mp hx))
  have hmemS : ∀ (b : Bool) (t : Finset ι), t ∈ K → ({b} : Finset Bool).disjSum t ∈ K.suspension :=
    fun b t ht ↦ mem_suspension_iff.mpr (by
      rw [toLeft_disjSum, toRight_disjSum]
      exact ⟨⟨Sum.inl b, inl_mem_disjSum.mpr (mem_singleton_self b)⟩,
        by cases b <;> decide, Or.inr ht⟩)
  have hRmem : ∀ {s : Finset (Bool ⊕ ι)}, (s.toRight = ∅ ∨ s.toRight ∈ K) →
      1 ≤ s.toRight.card → s.toRight ∈ K := fun h hc ↦
    h.resolve_left fun h0 ↦ by rw [h0, card_empty] at hc; omega
  have hpure : K.suspension.IsPure (n + 1) := isPure_iff.mpr fun σ hσ ↦ by
    obtain ⟨-, hleft, hright⟩ := mem_suspension_iff.mp hσ; have hlc := hble _ hleft
    obtain ⟨b, hb⟩ : ∃ b : Bool, σ.toLeft ⊆ {b} :=
      (by omega : σ.toLeft.card = 0 ∨ σ.toLeft.card = 1).elim
        (fun h0 ↦ ⟨false, card_eq_zero.mp h0 ▸ empty_subset _⟩)
        (fun h1 ↦ let ⟨b, hb⟩ := card_eq_one.mp h1; ⟨b, hb.subset⟩)
    obtain ⟨τ, hτK, hστ, hτc⟩ : ∃ τ ∈ K, σ.toRight ⊆ τ ∧ τ.card = n + 1 := hright.elim
      (fun h0 ↦ let ⟨η, hη, _⟩ := IsConcreteLE.exists_of_lt (bot_lt_iff_ne_bot.mpr hKne)
        let ⟨τ, hτK, _, hτc⟩ := hKpure.exists_coface hη; ⟨τ, hτK, h0 ▸ empty_subset τ, hτc⟩)
      hKpure.exists_coface
    exact ⟨({b} : Finset Bool).disjSum τ, hmemS b τ hτK,
      by rw [← σ.toLeft_disjSum_toRight]; exact hsub hb hστ,
      by rw [card_disjSum, card_singleton, hτc]; omega⟩
  refine isClosedWeakPseudomanifold_of_encard_eq_two hpure fun ρ hρ ↦ ?_
  obtain ⟨hρS, hρc⟩ := isRidge_iff.mp hρ; obtain ⟨-, hleft, hright⟩ := mem_suspension_iff.mp hρS
  have hcsum : ρ.toLeft.card + ρ.toRight.card = n + 1 := by
    rw [← card_disjSum, toLeft_disjSum_toRight]; exact hρc
  have := hble _ hleft
  rcases (by omega : ρ.toLeft.card = 0 ∨ ρ.toLeft.card = 1) with hl0 | hl1
  · have hl_eq : ρ.toLeft = ∅ := card_eq_zero.mp hl0
    have hrc : ρ.toRight.card = n + 1 := by omega
    have hrK : ρ.toRight ∈ K := hRmem hright (by omega)
    have hne_ft : ({false} : Finset Bool).disjSum ρ.toRight ≠
        ({true} : Finset Bool).disjSum ρ.toRight := fun h ↦ by
      have := congrArg toLeft h; simp only [toLeft_disjSum] at this; exact absurd this (by decide)
    suffices hset : K.suspension.incidentFacets (n + 1) ρ =
        {({false} : Finset Bool).disjSum ρ.toRight, ({true} : Finset Bool).disjSum ρ.toRight} by
      rw [hset, Set.encard_pair hne_ft]
    ext η; simp only [mem_incidentFacets_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hηS, hρη, hηc⟩ ↦ ?_, fun h ↦ by
      rcases h with rfl | rfl <;> exact ⟨hmemS _ _ hrK,
        by conv_lhs => rw [← ρ.toLeft_disjSum_toRight, hl_eq]
           exact hsub (empty_subset _) Subset.rfl,
        by rw [card_disjSum, card_singleton, hrc]; omega⟩⟩
    have hsubR := toRight_subset_toRight hρη
    have hηrK : η.toRight ∈ K :=
      hRmem (mem_suspension_iff.mp hηS).2.2 (by have := card_le_card hsubR; omega)
    have hηr_eq : η.toRight = ρ.toRight :=
      (eq_of_subset_of_card_le hsubR (by rw [hrc]; exact hKpure.card_le hηrK)).symm
    obtain ⟨b, hb⟩ := card_eq_one.mp (by
      have := card_disjSum η.toLeft η.toRight
      rw [toLeft_disjSum_toRight, hηc, hηr_eq, hrc] at this; omega : η.toLeft.card = 1)
    have hη_eq : η = ({b} : Finset Bool).disjSum ρ.toRight := by
      rw [← η.toLeft_disjSum_toRight, hb, hηr_eq]
    cases b <;> [exact Or.inl hη_eq; exact Or.inr hη_eq]
  · obtain ⟨b, hb⟩ := card_eq_one.mp hl1
    have hρeq : ρ = ({b} : Finset Bool).disjSum ρ.toRight := by rw [← hb, ρ.toLeft_disjSum_toRight]
    have hrc : ρ.toRight.card = n := by omega
    have hinj : Function.Injective (fun τ : Finset ι ↦ ({b} : Finset Bool).disjSum τ) :=
      fun _ _ h ↦ by simpa only [toRight_disjSum] using congrArg toRight h
    have himg : K.suspension.incidentFacets (n + 1) ρ =
        (fun τ : Finset ι ↦ ({b} : Finset Bool).disjSum τ) '' K.incidentFacets n ρ.toRight := by
      ext η; simp only [mem_incidentFacets_iff, Set.mem_image]
      refine ⟨fun ⟨hηS, hρη, hηc⟩ ↦ ?_, fun ⟨τ, ⟨hτK, hρτ, hτc⟩, h⟩ ↦ h ▸ ⟨hmemS b τ hτK,
        hρeq ▸ hsub Subset.rfl hρτ, by rw [card_disjSum, card_singleton, hτc]; omega⟩⟩
      obtain ⟨-, hηl, hηr⟩ := mem_suspension_iff.mp hηS
      have hηl_eq : η.toLeft = {b} := (eq_of_subset_of_card_le
        (hb ▸ toLeft_subset_toLeft hρη) (by simpa using hble _ hηl)).symm
      have hηrc : η.toRight.card = n + 1 := by
        have := card_disjSum η.toLeft η.toRight
        rw [toLeft_disjSum_toRight, hηc, hηl_eq, card_singleton] at this; omega
      exact ⟨η.toRight, ⟨hRmem hηr (by omega), toRight_subset_toRight hρη, hηrc⟩,
        by rw [← hηl_eq, η.toLeft_disjSum_toRight]⟩
    rw [himg, hinj.encard_image, hK2 (isRidge_iff.mpr ⟨hRmem hright (by omega), hrc⟩)]

/-- Minimal non-faces of a simplicial join `join K L`. -/
theorem isMinimalNonFace_join_iff {K : PreAbstractSimplicialComplex α}
    {L : PreAbstractSimplicialComplex β} {S : Finset (α ⊕ β)} :
    (join K L).IsMinimalNonFace S ↔
      (∃ T : Finset α, K.IsMinimalNonFace T ∧ S = T.map Function.Embedding.inl) ∨
        (∃ U : Finset β, L.IsMinimalNonFace U ∧ S = U.map Function.Embedding.inr) := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨hSne, hSnot, hmin⟩ := isMinimalNonFace_iff.mp hS
    rcases not_and_or.mp (fun h ↦ hSnot (mem_join_iff.mpr ⟨hSne, h⟩)) with hLbad | hRbad
    · push Not at hLbad; obtain ⟨hLne, hLnot⟩ := hLbad
      have hSeq : S = S.toLeft.map Function.Embedding.inl := by_contra fun hne ↦ by
        have hl := (mem_join_iff.mp (hmin hLne.map (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ hx ↦ let ⟨_, ha, e⟩ := mem_map.mp hx; e ▸ mem_toLeft.mp ha, Ne.symm hne⟩))).2.1
        rw [← disjSum_empty, toLeft_disjSum] at hl; exact hl.elim hLne.ne_empty hLnot
      refine Or.inl ⟨S.toLeft, isMinimalNonFace_iff.mpr ⟨hLne, hLnot, fun T hTne hTS ↦ ?_⟩, hSeq⟩
      have hl := (mem_join_iff.mp (hmin hTne.map (by rw [hSeq]; exact map_ssubset_map.mpr hTS))).2.1
      rw [← disjSum_empty, toLeft_disjSum] at hl; exact hl.resolve_left hTne.ne_empty
    · push Not at hRbad; obtain ⟨hRne, hRnot⟩ := hRbad
      have hSeq : S = S.toRight.map Function.Embedding.inr := by_contra fun hne ↦ by
        have hr := (mem_join_iff.mp (hmin hRne.map (Finset.ssubset_iff_subset_ne.mpr
          ⟨fun _ hx ↦ let ⟨_, hb, e⟩ := mem_map.mp hx; e ▸ mem_toRight.mp hb, Ne.symm hne⟩))).2.2
        rw [← empty_disjSum, toRight_disjSum] at hr; exact hr.elim hRne.ne_empty hRnot
      refine Or.inr ⟨S.toRight, isMinimalNonFace_iff.mpr ⟨hRne, hRnot, fun U hUne hUS ↦ ?_⟩, hSeq⟩
      have hr := (mem_join_iff.mp (hmin hUne.map (by rw [hSeq]; exact map_ssubset_map.mpr hUS))).2.2
      rw [← empty_disjSum, toRight_disjSum] at hr; exact hr.resolve_left hUne.ne_empty
  · rintro (⟨T, hT, rfl⟩ | ⟨U, hU, rfl⟩)
    · obtain ⟨hTne, hTnot, hTmin⟩ := isMinimalNonFace_iff.mp hT
      refine isMinimalNonFace_iff.mpr ⟨hTne.map, fun hm ↦ by
        have hl := (mem_join_iff.mp hm).2.1; rw [← disjSum_empty, toLeft_disjSum] at hl
        exact hl.elim hTne.ne_empty hTnot, fun W hWne hWT ↦ ?_⟩
      have hWR : W.toRight = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hy ↦
        let ⟨_, _, h⟩ := mem_map.mp (hWT.subset (mem_toRight.mp hy)); Sum.inl_ne_inr h
      have hWL : W = W.toLeft.map Function.Embedding.inl := by
        rw [← disjSum_empty, ← hWR, toLeft_disjSum_toRight]
      exact mem_join_iff.mpr ⟨hWne, Or.inr (hTmin (map_nonempty.mp (hWL ▸ hWne))
        (map_ssubset_map.mp (hWL ▸ hWT))), Or.inl hWR⟩
    · obtain ⟨hUne, hUnot, hUmin⟩ := isMinimalNonFace_iff.mp hU
      refine isMinimalNonFace_iff.mpr ⟨hUne.map, fun hm ↦ by
        have hr := (mem_join_iff.mp hm).2.2; rw [← empty_disjSum, toRight_disjSum] at hr
        exact hr.elim hUne.ne_empty hUnot, fun W hWne hWU ↦ ?_⟩
      have hWL : W.toLeft = ∅ := eq_empty_iff_forall_notMem.mpr fun _ hx ↦
        let ⟨_, _, h⟩ := mem_map.mp (hWU.subset (mem_toLeft.mp hx)); Sum.inr_ne_inl h
      have hWR : W = W.toRight.map Function.Embedding.inr := by
        rw [← empty_disjSum, ← hWL, toLeft_disjSum_toRight]
      exact mem_join_iff.mpr ⟨hWne, Or.inl hWL, Or.inr (hUmin (map_nonempty.mp (hWR ▸ hWne))
        (map_ssubset_map.mp (hWR ▸ hWU)))⟩

/-- Minimal non-faces of a simplicial suspension `K.suspension`. -/
theorem isMinimalNonFace_suspension_iff [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {S : Finset (Bool ⊕ ι)} :
    K.suspension.IsMinimalNonFace S ↔
      S = ({Sum.inl (β := ι) false, Sum.inl true} : Finset (Bool ⊕ ι)) ∨
        ∃ U : Finset ι, K.IsMinimalNonFace U ∧ S = U.map Function.Embedding.inr := by
  rw [suspension_def, isMinimalNonFace_join_iff]
  have hS0 : ∀ T : Finset Bool,
      (simplexBoundary ({false, true} : Finset Bool)).IsMinimalNonFace T ↔ T = {false, true} :=
    fun T ↦ ⟨fun h ↦ by_contra fun hne ↦ (isMinimalNonFace_iff.mp h).2.1 (mem_simplexBoundary.mpr
      ⟨(isMinimalNonFace_iff.mp h).1, Finset.ssubset_iff_subset_ne.mpr
        ⟨fun b _ ↦ by cases b <;> simp, hne⟩⟩),
      fun hT ↦ by
        subst hT
        exact isMinimalNonFace_iff.mpr
          ⟨by decide, by simp, fun _ hWne hW ↦ mem_simplexBoundary.mpr ⟨hWne, hW⟩⟩⟩
  have hpair : ({false, true} : Finset Bool).map Function.Embedding.inl =
      ({Sum.inl (β := ι) false, Sum.inl true} : Finset (Bool ⊕ ι)) := by
    ext x; cases x with | inl b => cases b <;> simp | inr _ => simp
  exact or_congr_left ⟨fun ⟨T, hT, hS⟩ ↦ by rw [hS, (hS0 T).mp hT, hpair],
    fun hS ↦ ⟨{false, true}, (hS0 _).mpr rfl, hS.trans hpair.symm⟩⟩

end SuspensionAndJoinMNF

/-! ### Ridge-facet incidence matrix and $\mathbb{Z}_2$-kernel dimension -/

section RidgeFacetMatrix

variable {ι : Type*}

/-- The finite set of codimension-one (`σ.card - 1`) subsets of candidate facets in `F`. -/
def ridgeSet [DecidableEq ι] (F : Finset (Finset ι)) : Finset (Finset ι) :=
  F.biUnion fun σ ↦ σ.powersetCard (σ.card - 1)

/-- Definitional equation for `PreAbstractSimplicialComplex.ridgeSet`. -/
theorem ridgeSet_def [DecidableEq ι] (F : Finset (Finset ι)) :
    ridgeSet F = F.biUnion fun σ ↦ σ.powersetCard (σ.card - 1) := by rfl

/-- Membership in `ridgeSet F`. -/
@[simp, grind =]
theorem mem_ridgeSet_iff [DecidableEq ι] {F : Finset (Finset ι)} {ρ : Finset ι} :
    ρ ∈ ridgeSet F ↔ ∃ σ ∈ F, ρ ⊆ σ ∧ ρ.card = σ.card - 1 := by
  simp only [ridgeSet_def, mem_biUnion, mem_powersetCard]

/-- On `V.powersetCard n` ($1 \le n \le |V|$), the ridge set is `V.powersetCard (n - 1)`. -/
@[simp]
theorem ridgeSet_powersetCard [DecidableEq ι] {V : Finset ι} {n : ℕ}
    (hn : 1 ≤ n) (hnV : n ≤ V.card) : ridgeSet (V.powersetCard n) = V.powersetCard (n - 1) := by
  ext ρ; simp only [mem_ridgeSet_iff, mem_powersetCard]
  refine ⟨fun ⟨_, ⟨hσV, hσc⟩, hρσ, hρc⟩ ↦ ⟨hρσ.trans hσV, hσc ▸ hρc⟩, fun ⟨hρV, hρc⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := card_pos.mp (by rw [card_sdiff_of_subset hρV]; omega : 0 < (V \ ρ).card)
  obtain ⟨hxV, hxρ⟩ := mem_sdiff.mp hx
  exact ⟨insert x ρ, ⟨insert_subset hxV hρV, by rw [card_insert_of_notMem hxρ, hρc]; omega⟩,
    subset_insert x ρ, by rw [card_insert_of_notMem hxρ, hρc]; omega⟩

/-- The ridge-facet incidence matrix over a semiring `R` (`1` if `r ⊆ σ`, `0` otherwise). -/
def ridgeFacetMatrix (R : Type*) [Semiring R] [DecidableEq ι] (F : Finset (Finset ι)) :
    Matrix (ridgeSet F) F R := Matrix.of fun r σ ↦ if r.1 ⊆ σ.1 then 1 else 0

/-- Definitional equation for `PreAbstractSimplicialComplex.ridgeFacetMatrix`. -/
theorem ridgeFacetMatrix_def (R : Type*) [Semiring R] [DecidableEq ι] (F : Finset (Finset ι)) :
    ridgeFacetMatrix R F = Matrix.of fun r σ ↦ if r.1 ⊆ σ.1 then 1 else 0 := by rfl

/-- Entry evaluation of `PreAbstractSimplicialComplex.ridgeFacetMatrix`. -/
@[simp, grind =]
theorem ridgeFacetMatrix_apply (R : Type*) [Semiring R] [DecidableEq ι] (F : Finset (Finset ι))
    (r : ridgeSet F) (σ : F) :
    ridgeFacetMatrix R F r σ = if r.1 ⊆ σ.1 then 1 else 0 := by rfl

/-- Facet indicator vector of `K` on a candidate facet family `F` over a semiring `R`. -/
noncomputable def facetCharVec (R : Type*) [Semiring R]
    (K : PreAbstractSimplicialComplex ι) (F : Finset (Finset ι)) : F → R :=
  fun σ ↦ Set.indicator K.faces (fun _ ↦ (1 : R)) σ.1

/-- Definitional equation for `PreAbstractSimplicialComplex.facetCharVec`. -/
theorem facetCharVec_def (R : Type*) [Semiring R]
    (K : PreAbstractSimplicialComplex ι) (F : Finset (Finset ι)) :
    facetCharVec R K F = fun σ ↦ Set.indicator K.faces (fun _ ↦ (1 : R)) σ.1 := by rfl

/-- Evaluation of `PreAbstractSimplicialComplex.facetCharVec` at a facet in `K`. -/
@[simp, grind =]
theorem facetCharVec_apply_of_mem {R : Type*} [Semiring R]
    {K : PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)} {σ : F} (hσ : σ.1 ∈ K) :
    facetCharVec R K F σ = 1 := Set.indicator_of_mem hσ _

/-- Evaluation of `PreAbstractSimplicialComplex.facetCharVec` at a facet not in `K`. -/
@[simp, grind =]
theorem facetCharVec_apply_of_notMem {R : Type*} [Semiring R]
    {K : PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)} {σ : F} (hσ : σ.1 ∉ K) :
    facetCharVec R K F σ = 0 := Set.indicator_of_notMem hσ _

private lemma ridgeFacetMatrix_mulVec_nat [DecidableEq ι] {K : PreAbstractSimplicialComplex ι}
    {F : Finset (Finset ι)} {n : ℕ} (hn : 2 ≤ n) (hFcard : ∀ σ ∈ F, σ.card = n)
    (hKF : ∀ σ ∈ K, σ.card = n → σ ∈ F) (r : ridgeSet F) :
    (ridgeFacetMatrix ℕ F *ᵥ facetCharVec ℕ K F) r = (K.incidentFacets (n - 1) r.1).ncard := by
  classical
  have hsum : (ridgeFacetMatrix ℕ F *ᵥ facetCharVec ℕ K F) r =
      (F.filter fun σ ↦ r.1 ⊆ σ ∧ σ ∈ K).card := by
    rw [Matrix.mulVec, dotProduct, card_filter,
      ← sum_coe_sort F (fun σ ↦ if r.1 ⊆ σ ∧ σ ∈ K then 1 else 0)]
    refine sum_congr rfl fun σ _ ↦ ?_
    by_cases hsub : r.1 ⊆ σ.1 <;> by_cases hmem : σ.1 ∈ K <;> simp [hsub, hmem]
  have hset : K.incidentFacets (n - 1) r.1 = ↑(F.filter fun σ ↦ r.1 ⊆ σ ∧ σ ∈ K) := by
    ext σ; simp only [mem_incidentFacets_iff, mem_coe, mem_filter]
    exact ⟨fun ⟨hσK, hrσ, hσc⟩ ↦ ⟨hKF σ hσK (by omega), hrσ, hσK⟩,
      fun ⟨hσF, hrσ, hσK⟩ ↦ ⟨hσK, hrσ, by have := hFcard σ hσF; omega⟩⟩
  rw [hsum, hset, Set.ncard_coe_finset]

private lemma ridgeFacetMatrix_mulVec_zmod2 [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (F : Finset (Finset ι)) (r : ridgeSet F) :
    (ridgeFacetMatrix (ZMod 2) F *ᵥ facetCharVec (ZMod 2) K F) r =
      ((ridgeFacetMatrix ℕ F *ᵥ facetCharVec ℕ K F) r : ZMod 2) := by
  simp only [Matrix.mulVec, dotProduct, Nat.cast_sum, Nat.cast_mul]
  refine sum_congr rfl fun σ _ ↦ ?_
  by_cases h1 : r.1 ⊆ σ.1 <;> by_cases h2 : σ.1 ∈ K <;> simp [h1, h2]

/-- Matrix characterization of closed weak pseudomanifolds (`2 ≤ n`). -/
theorem isClosedWeakPseudomanifold_iff_ridgeFacetMatrix_mulVec [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)} {n : ℕ}
    (hn : 2 ≤ n) (hKpure : K.IsPure (n - 1)) (hFcard : ∀ σ ∈ F, σ.card = n)
    (hKF : ∀ σ ∈ K, σ.card = n → σ ∈ F) :
    K.IsClosedWeakPseudomanifold (n - 1) ↔
      ∀ r : ridgeSet F,
        (ridgeFacetMatrix ℕ F *ᵥ facetCharVec ℕ K F) r = 0 ∨
          (ridgeFacetMatrix ℕ F *ᵥ facetCharVec ℕ K F) r = 2 := by
  have hfin : ∀ ρ : Finset ι, (K.incidentFacets (n - 1) ρ).Finite := fun ρ ↦
    F.finite_toSet.subset fun σ hσ ↦ by
      obtain ⟨hσK, -, hσc⟩ := mem_incidentFacets_iff.mp hσ; exact mem_coe.mpr (hKF σ hσK (by omega))
  refine ⟨fun hK r ↦ ?_, fun hmul ↦
    isClosedWeakPseudomanifold_of_encard_eq_two hKpure fun ρ hρ ↦ ?_⟩
  · obtain ⟨hKw, hKbot⟩ := isClosedWeakPseudomanifold_iff.mp hK
    rw [ridgeFacetMatrix_mulVec_nat hn hFcard hKF r]
    obtain ⟨σ₀, hσ₀F, -, hrc⟩ := mem_ridgeSet_iff.mp r.2
    by_cases hrK : r.1 ∈ K
    · right
      have hint := (isInteriorRidge_iff.mp ((hKw.isBoundaryRidge_or_isInteriorRidge
        (isRidge_iff.mpr ⟨hrK, hFcard σ₀ hσ₀F ▸ hrc⟩)).resolve_left
          (pseudomanifoldBoundary_eq_bot_iff.mp hKbot r.1))).2
      rw [← (hfin r.1).cast_ncard_eq] at hint; exact_mod_cast hint
    · left
      have hempty : K.incidentFacets (n - 1) r.1 = ∅ := Set.eq_empty_iff_forall_notMem.mpr
        fun _ hσ ↦ by obtain ⟨hσK, hrσ, -⟩ := mem_incidentFacets_iff.mp hσ
                      exact hrK ((K.isRelLowerSet_faces hσK).2 hrσ
                        (card_pos.mp (by rw [hrc, hFcard σ₀ hσ₀F]; omega)))
      simp [hempty]
  · obtain ⟨hρK, hρc⟩ := isRidge_iff.mp hρ; obtain ⟨σ, hσK, hρσ, hσc⟩ := hKpure.exists_coface hρK
    have hσF : σ ∈ F := hKF σ hσK (by omega)
    have hρR : ρ ∈ ridgeSet F := mem_ridgeSet_iff.mpr ⟨σ, hσF, hρσ, by rw [hFcard σ hσF, hρc]⟩
    have hpos : 0 < (K.incidentFacets (n - 1) ρ).ncard :=
      (Set.ncard_pos (hfin ρ)).mpr ⟨σ, mem_incidentFacets_iff.mpr ⟨hσK, hρσ, hσc⟩⟩
    have h02 := hmul ⟨ρ, hρR⟩; rw [ridgeFacetMatrix_mulVec_nat hn hFcard hKF ⟨ρ, hρR⟩] at h02
    rw [← (hfin ρ).cast_ncard_eq, h02.resolve_left hpos.ne']; rfl

/-- Closed weak `(n - 1)`-pseudomanifolds (`2 ≤ n`) lie in the $\mathbb{Z}_2$ ridge-facet kernel. -/
theorem facetCharVec_mem_ker_zmod2 [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {F : Finset (Finset ι)} {n : ℕ}
    (hn : 2 ≤ n) (hFcard : ∀ σ ∈ F, σ.card = n) (hKF : ∀ σ ∈ K, σ.card = n → σ ∈ F)
    (hK : K.IsClosedWeakPseudomanifold (n - 1)) :
    ridgeFacetMatrix (ZMod 2) F *ᵥ facetCharVec (ZMod 2) K F = 0 := by
  ext r; rw [ridgeFacetMatrix_mulVec_zmod2, Pi.zero_apply]
  rcases (isClosedWeakPseudomanifold_iff_ridgeFacetMatrix_mulVec hn
    (isClosedWeakPseudomanifold_iff.mp hK).1.isPure hFcard hKF).mp hK r with h0 | h2
  · simp [h0]
  · rw [h2]; rfl

/-- Exact $\mathbb{Z}_2$-kernel dimension on `V.powersetCard n` (`1 ≤ n ≤ V.card`):
`(V.card - 1).choose n`. -/
theorem finrank_ker_ridgeFacetMatrix_powersetCard [DecidableEq ι]
    {V : Finset ι} {n : ℕ} (hn : 1 ≤ n) (hnV : n ≤ V.card) :
    Module.finrank (ZMod 2)
      (LinearMap.ker (Matrix.mulVecLin (ridgeFacetMatrix (ZMod 2) (V.powersetCard n)))) =
      (V.card - 1).choose n := by
  obtain ⟨v₀, hv₀⟩ := card_pos.mp (by omega : 0 < V.card)
  let F := V.powersetCard n; let T := (V.erase v₀).powersetCard n
  let M := ridgeFacetMatrix (ZMod 2) F
  have hTF : ∀ {τ : Finset ι}, τ ∈ T → τ ∈ F := fun hτ ↦ mem_powersetCard.mpr
    ⟨(mem_powersetCard.mp hτ).1.trans (erase_subset v₀ V), (mem_powersetCard.mp hτ).2⟩
  let b : T → (F → ZMod 2) := fun τ σ ↦ if σ.1 ⊆ insert v₀ τ.1 then 1 else 0
  have hb_ker : ∀ τ : T, b τ ∈ LinearMap.ker M.mulVecLin := fun τ ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have hτsub := (mem_powersetCard.mp τ.2).1; have hτc := (mem_powersetCard.mp τ.2).2
    have hWc : (insert v₀ τ.1).card = n + 1 := by
      rw [card_insert_of_notMem (fun h ↦ notMem_erase v₀ V (hτsub h)), hτc]
    have hWsub : insert v₀ τ.1 ⊆ V := insert_subset hv₀ (hτsub.trans (erase_subset v₀ V))
    ext r; simp only [Pi.zero_apply, Matrix.mulVec, dotProduct]
    have hsum : (∑ σ : F, M r σ * b τ σ) =
        ((F.filter fun σ ↦ r.1 ⊆ σ ∧ σ ⊆ insert v₀ τ.1).card : ZMod 2) := by
      rw [card_filter, Nat.cast_sum,
        ← sum_coe_sort F (fun σ ↦ ((if r.1 ⊆ σ ∧ σ ⊆ insert v₀ τ.1 then 1 else 0 : ℕ) : ZMod 2))]
      refine sum_congr rfl fun σ _ ↦ ?_
      by_cases h1 : r.1 ⊆ σ.1 <;> by_cases h2 : σ.1 ⊆ insert v₀ τ.1 <;> simp [M, b, h1, h2]
    rw [hsum]
    by_cases hrW : r.1 ⊆ insert v₀ τ.1
    · obtain ⟨σ₀, hσ₀, -, hrc⟩ := mem_ridgeSet_iff.mp r.2
      have hrc' : r.1.card = n - 1 := (mem_powersetCard.mp hσ₀).2 ▸ hrc
      have hflt : (F.filter fun σ ↦ r.1 ⊆ σ ∧ σ ⊆ insert v₀ τ.1) =
          (insert v₀ τ.1 \ r.1).image (insert · r.1) := by
        ext σ; simp only [F, mem_filter, mem_powersetCard, mem_image, mem_sdiff]
        refine ⟨fun ⟨⟨_, hσc⟩, hrσ, hσW⟩ ↦ ?_, fun ⟨x, ⟨hxW, hxr⟩, h⟩ ↦ h ▸
          ⟨⟨(insert_subset hxW hrW).trans hWsub,
            by rw [card_insert_of_notMem hxr, hrc']; omega⟩,
            subset_insert x r.1, insert_subset hxW hrW⟩⟩
        obtain ⟨x, hx⟩ := card_eq_one.mp
          (by rw [card_sdiff_of_subset hrσ, hσc, hrc']; omega : (σ \ r.1).card = 1)
        have hxs := mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)
        exact ⟨x, ⟨hσW hxs.1, hxs.2⟩, by rw [← singleton_union, ← hx, sdiff_union_of_subset hrσ]⟩
      have hinj : Set.InjOn (insert · r.1) ↑(insert v₀ τ.1 \ r.1) := fun x hx _ _ hxy ↦
        (mem_insert.mp (show x ∈ insert _ r.1 by
          dsimp only at hxy; rw [← hxy]; exact mem_insert_self x r.1)
          ).resolve_right (mem_sdiff.mp (mem_coe.mp hx)).2
      rw [hflt, card_image_of_injOn hinj, card_sdiff_of_subset hrW, hWc, hrc',
        show n + 1 - (n - 1) = 2 by omega]; rfl
    · rw [filter_eq_empty_iff.mpr fun _ _ (h : r.1 ⊆ _ ∧ _ ⊆ insert v₀ τ.1) ↦
        hrW (h.1.trans h.2), card_empty, Nat.cast_zero]
  have hb_diag : ∀ τ σ : T, b τ ⟨σ.1, hTF σ.2⟩ = if σ = τ then 1 else 0 := fun τ σ ↦ by
    have hiff : σ.1 ⊆ insert v₀ τ.1 ↔ σ = τ := by
      rw [subset_insert_iff_of_notMem (fun h ↦ notMem_erase v₀ V ((mem_powersetCard.mp σ.2).1 h)),
        Subtype.ext_iff]
      exact ⟨fun h ↦ eq_of_subset_of_card_le h
        (by rw [(mem_powersetCard.mp σ.2).2, (mem_powersetCard.mp τ.2).2]), fun h ↦ h ▸ Subset.rfl⟩
    simp only [b]; by_cases h : σ = τ <;> simp [hiff, h]
  let Φ : (T → ZMod 2) →ₗ[ZMod 2] LinearMap.ker M.mulVecLin :=
    { toFun := fun c ↦ ⟨∑ τ : T, c τ • b τ,
        Submodule.sum_mem _ fun τ _ ↦ Submodule.smul_mem _ _ (hb_ker τ)⟩
      map_add' := fun _ _ ↦ Subtype.ext (by simp [add_smul, sum_add_distrib])
      map_smul' := fun _ _ ↦ Subtype.ext (by simp [smul_sum, mul_smul]) }
  let Ψ : LinearMap.ker M.mulVecLin →ₗ[ZMod 2] (T → ZMod 2) :=
    { toFun := fun x τ ↦ x.1 ⟨τ.1, hTF τ.2⟩, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hleft : ∀ c : T → ZMod 2, Ψ (Φ c) = c := fun c ↦ by ext σ; simp [Ψ, Φ, hb_diag]
  have hright : ∀ x : LinearMap.ker M.mulVecLin, Φ (Ψ x) = x := fun x ↦ by
    let y : F → ZMod 2 := x.1 - (Φ (Ψ x)).1
    have hy_ker : M *ᵥ y = 0 := by
      have hx0 := LinearMap.mem_ker.mp x.2; have hφ0 := LinearMap.mem_ker.mp (Φ (Ψ x)).2
      simp only [Matrix.mulVecLin_apply] at hx0 hφ0
      rw [show y = x.1 - (Φ (Ψ x)).1 from rfl, Matrix.mulVec_sub, hx0, hφ0, sub_self]
    have hy_T : ∀ σ : F, v₀ ∉ σ.1 → y σ = 0 := fun σ hσv ↦ sub_eq_zero.mpr (congrFun (hleft (Ψ x))
      ⟨σ.1, mem_powersetCard.mpr ⟨subset_erase.mpr ⟨(mem_powersetCard.mp σ.2).1, hσv⟩,
        (mem_powersetCard.mp σ.2).2⟩⟩).symm
    have hy0 : y = 0 := by
      ext σ; by_cases hv₀σ : v₀ ∈ σ.1
      · have hr : σ.1.erase v₀ ∈ ridgeSet F := mem_ridgeSet_iff.mpr
          ⟨σ.1, σ.2, erase_subset v₀ σ.1, card_erase_of_mem hv₀σ⟩
        have hrow := congrFun hy_ker ⟨σ.1.erase v₀, hr⟩
        simp only [Pi.zero_apply, Matrix.mulVec, dotProduct] at hrow
        rw [sum_eq_single σ] at hrow
        · simpa [M, erase_subset] using hrow
        · intro ω _ hωσ
          by_cases hsub : σ.1.erase v₀ ⊆ ω.1
          · by_cases hv₀ω : v₀ ∈ ω.1
            · exact absurd (Subtype.ext (eq_of_subset_of_card_le
                (insert_erase hv₀σ ▸ insert_subset hv₀ω hsub)
                (by rw [(mem_powersetCard.mp ω.2).2, (mem_powersetCard.mp σ.2).2])).symm) hωσ
            · rw [hy_T ω hv₀ω, mul_zero]
          · simp [M, hsub]
        · exact fun h ↦ absurd (mem_univ σ) h
      · exact hy_T σ hv₀σ
    exact Subtype.ext (sub_eq_zero.mp hy0).symm
  let e : (T → ZMod 2) ≃ₗ[ZMod 2] LinearMap.ker M.mulVecLin :=
    LinearEquiv.ofLinearMap Φ Ψ (LinearMap.ext hright) (LinearMap.ext hleft)
  rw [← e.finrank_eq, Module.finrank_pi, Fintype.card_coe, card_powersetCard, card_erase_of_mem hv₀]

end RidgeFacetMatrix

/-! ### Nontrivial witnesses -/

section Witnesses

/-- Positive witness: `simplexBoundary univ` on `Fin 3` is a combinatorial $1$-sphere,
combinatorial $1$-manifold, and closed weak $1$-pseudomanifold. -/
theorem simplexBoundary_fin_three_witness :
    IsCombinatorialSphere (simplexBoundary (univ : Finset (Fin 3))) 1 ∧
      IsCombinatorialManifold (simplexBoundary (univ : Finset (Fin 3))) 1 ∧
      (simplexBoundary (univ : Finset (Fin 3))).IsClosedWeakPseudomanifold 1 := by
  have hS : IsCombinatorialSphere (simplexBoundary (univ : Finset (Fin 3))) 1 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  exact ⟨hS, hS.isCombinatorialManifold, hS.isClosedWeakPseudomanifold⟩

/-- Negative witness: the $1$-simplex on `Fin 2` is not a combinatorial $1$-sphere. -/
theorem not_isCombinatorialSphere_simplex_fin_two :
    ¬ IsCombinatorialSphere (simplex (univ : Finset (Fin 2))) 1 := fun h ↦
  h.not_isCombinatorialBall (isCombinatorialBall_simplex (n := 1) (by decide))

/-- Positive suspension witness on `Fin 2`. -/
theorem suspension_fin_two_witness :
    IsCombinatorialSphere (simplexBoundary ({0, 1} : Finset (Fin 2))).suspension 1 ∧
      (simplexBoundary ({0, 1} : Finset (Fin 2))).suspension.IsClosedWeakPseudomanifold 1 ∧
      (simplexBoundary ({0, 1} : Finset (Fin 2))).suspension.IsMinimalNonFace
        ({Sum.inl (β := Fin 2) false, Sum.inl true} : Finset (Bool ⊕ Fin 2)) := by
  have hS0 : IsCombinatorialSphere (simplexBoundary ({0, 1} : Finset (Fin 2))) 0 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  exact ⟨hS0.suspension, hS0.suspension.isClosedWeakPseudomanifold,
    isMinimalNonFace_suspension_iff.mpr (Or.inl rfl)⟩

/-- Negative suspension witness: suspending `{0}` on `Fin 2` is not a closed weak
$1$-pseudomanifold (confirming sharpness of `1 ≤ n`). -/
theorem not_isClosedWeakPseudomanifold_suspension_simplex_singleton :
    ¬ (simplex ({0} : Finset (Fin 2))).suspension.IsClosedWeakPseudomanifold 1 := fun h ↦ by
  have hrid : (simplex ({0} : Finset (Fin 2))).suspension.IsRidge 1
      ({Sum.inl (β := Fin 2) false} : Finset (Bool ⊕ Fin 2)) :=
    isRidge_iff.mpr ⟨mem_suspension_iff.mpr
      ⟨singleton_nonempty _, by decide, Or.inl (by decide)⟩, card_singleton _⟩
  have hset : (simplex ({0} : Finset (Fin 2))).suspension.incidentFacets 1
      ({Sum.inl (β := Fin 2) false} : Finset (Bool ⊕ Fin 2)) =
      {({Sum.inl (β := Fin 2) false, Sum.inr 0} : Finset (Bool ⊕ Fin 2))} := by
    ext σ
    simp only [mem_incidentFacets_iff, mem_suspension_iff, mem_simplex, Set.mem_singleton_iff]
    revert σ; decide
  exact pseudomanifoldBoundary_eq_bot_iff.mp (isClosedWeakPseudomanifold_iff.mp h).2
    {Sum.inl false} (isBoundaryRidge_iff.mpr ⟨hrid, by rw [hset, Set.encard_singleton]⟩)

/-- Positive `ridgeFacetMatrix` witness on `Fin 3`. -/
theorem ridgeFacetMatrix_fin_three_witness :
    ridgeFacetMatrix (ZMod 2) ((univ : Finset (Fin 3)).powersetCard 2) *ᵥ
        facetCharVec (ZMod 2) (simplexBoundary (univ : Finset (Fin 3)))
          ((univ : Finset (Fin 3)).powersetCard 2) = 0 ∧
      Module.finrank (ZMod 2)
        (LinearMap.ker (Matrix.mulVecLin
          (ridgeFacetMatrix (ZMod 2) ((univ : Finset (Fin 3)).powersetCard 2)))) = 1 := by
  refine ⟨facetCharVec_mem_ker_zmod2 (n := 2) le_rfl (fun _ h ↦ (mem_powersetCard.mp h).2)
    (fun σ _ hc ↦ mem_powersetCard.mpr ⟨subset_univ σ, hc⟩)
    (isClosedWeakPseudomanifold_simplexBoundary (W := (univ : Finset (Fin 3))) (by decide)), ?_⟩
  simpa using finrank_ker_ridgeFacetMatrix_powersetCard
    (V := (univ : Finset (Fin 3))) (n := 2) (by decide) (by decide)

/-- Negative `ridgeFacetMatrix` witness on `Fin 3`: the two-edge path is not a closed weak
$1$-pseudomanifold and its indicator vector is outside the $\mathbb{Z}_2$-kernel. -/
theorem ridgeFacetMatrix_fin_three_nonPseudomanifold_witness :
    let F := (univ : Finset (Fin 3)).powersetCard 2
    let P := ofFacetFinset ({({0, 1} : Finset (Fin 3)), {1, 2}} : Finset (Finset (Fin 3)))
    ¬ P.IsClosedWeakPseudomanifold 1 ∧
      ridgeFacetMatrix (ZMod 2) F *ᵥ facetCharVec (ZMod 2) P F ≠ 0 := by
  intro F P
  have hneq : ridgeFacetMatrix (ZMod 2) F *ᵥ facetCharVec (ZMod 2) P F ≠ 0 := fun h0 ↦ by
    have hr : ({0} : Finset (Fin 3)) ∈ ridgeSet F := by
      rw [ridgeSet_powersetCard (by decide) (by decide)]; decide
    have hval := congrFun h0 ⟨{0}, hr⟩
    have hset : P.incidentFacets 1 ({0} : Finset (Fin 3)) = {({0, 1} : Finset (Fin 3))} := by
      ext σ; simp only [mem_incidentFacets_iff, P, mem_ofFacetFinset_iff, Set.mem_singleton_iff]
      revert σ; decide
    rw [ridgeFacetMatrix_mulVec_zmod2, Pi.zero_apply,
      ridgeFacetMatrix_mulVec_nat (n := 2) le_rfl (fun _ h ↦ (mem_powersetCard.mp h).2)
        (fun σ _ hc ↦ mem_powersetCard.mpr ⟨subset_univ σ, hc⟩), hset, Set.ncard_singleton] at hval
    exact absurd hval (by decide)
  exact ⟨fun hP ↦ hneq (facetCharVec_mem_ker_zmod2 (n := 2) le_rfl
    (fun _ h ↦ (mem_powersetCard.mp h).2)
    (fun σ _ hc ↦ mem_powersetCard.mpr ⟨subset_univ σ, hc⟩) hP), hneq⟩

end Witnesses

end PreAbstractSimplicialComplex
