module

public import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarShelling

import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.ShellableSphere
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.ZeroDimensional
import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Combinatorial
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Link
import TauCeti.AlgebraicTopology.SimplicialComplex.Subdivision.Stellar.Manifold

/-!
# Disjoint-Join Spheres, Boundary Ridges, and Manifold Simplex Shelling

Foundational stellar-subdivision algebra, internal disjoint-join ball/sphere permanence,
combinatorial-manifold stellar invariance, weak-pseudomanifold boundary ridge gluing, intrinsic
standard-sphere realization over infinite vertex types, and combinatorial-manifold single-simplex
shelling.

## Main declarations

- `PreAbstractSimplicialComplex.stellarSubdivision_inf`,
  `PreAbstractSimplicialComplex.stellarSubdivision_singleton_eq_map_swap`,
  `PreAbstractSimplicialComplex.stellarSubdivision_simplex_of_subset`,
  `PreAbstractSimplicialComplex.closedStar_eq_disjJoin_simplex_link`:
  infimum distributivity of stellar subdivision, singleton stellar relabeling via `Equiv.swap`,
  subset stellar subdivision of a simplex, and internal-join decomposition of closed stars.
- `PreAbstractSimplicialComplex.IsCombinatorialSphere.disjJoin_of_inf_eq_bot`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.disjJoin_ball_of_inf_eq_bot`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.disjJoin_point`,
  `PreAbstractSimplicialComplex.IsCombinatorialBall.disjJoin_of_inf_eq_bot`,
  `PreAbstractSimplicialComplex.IsCombinatorialBall.disjJoin_point`,
  `PreAbstractSimplicialComplex.StellarEquivalent.isCombinatorialManifold_iff`:
  combinatorial sphere/ball permanence for vertex-disjoint `disjJoin` and stellar-equivalence
  invariance of `IsCombinatorialManifold`.
- `PreAbstractSimplicialComplex.IsPure.eq_of_facets_iff`,
  `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq`,
  `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_sup_of_card_eq`,
  `PreAbstractSimplicialComplex.pseudomanifoldBoundary_disjJoin_simplex_sphere`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.pseudomanifoldBoundary_disjJoin_point`,
  `PreAbstractSimplicialComplex.IsCombinatorialBall.pseudomanifoldBoundary_disjJoin_point`,
  `PreAbstractSimplicialComplex.IsCombinatorialSphere.exists_simplexBoundary_stellarEquivalent`:
  facet extensionality for pure precomplexes, boundary-ridge gluing law, sphere-join boundary
  formulas, and intrinsic standard-sphere realization over infinite vertex types.
- `PreAbstractSimplicialComplex.IsCombinatorialManifold.stellarEquivalent_sup_simplex`,
  `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_sup_simplex_iff`,
  `PreAbstractSimplicialComplex.disjJoin_biSup_left`,
  `PreAbstractSimplicialComplex.stellarSubdivision_biSup`,
  `PreAbstractSimplicialComplex.simplexBoundary_eq_biSup_erase`,
  `PreAbstractSimplicialComplex.subset_of_mem_disjJoin_simplex`,
  `PreAbstractSimplicialComplex.mem_pseudomanifoldBoundary_sup_disjJoin_sphere_iff`,
  `PreAbstractSimplicialComplex.manifoldSimplex_fin_four_witness`:
  combinatorial-manifold single-simplex shelling, ridge boundary updates for simplex and spherical
  pillow attachments, indexed supremum distributivity, and a concrete `Fin 4` cone-ball boundary
  witness.
-/

@[expose] public section

open Finset
open PaperLib.PreAbstractSimplicialComplex
  (isCombinatorialBall_map_iff link_pseudomanifoldBoundary_eq
    pseudomanifoldBoundary_stellarSubdivision pseudomanifoldBoundary_stellarSubdivision_of_notMem)
open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall
  (isCombinatorialSphere_pseudomanifoldBoundary)
open PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold
  (link_isCombinatorialSphere_or_isCombinatorialBall
    mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link)

namespace PreAbstractSimplicialComplex

/-! ### 1. Stellar algebra, disjoint-join spheres/balls, and manifold stellar invariance -/

section DisjJoinAndManifold

private lemma mem_iSup_ms {ι : Type*} {α : Sort*} (P : α → PreAbstractSimplicialComplex ι)
    {σ : Finset ι} :
    σ ∈ ⨆ i, P i ↔ ∃ i, σ ∈ P i := by
  change σ ∈ ⋃ K ∈ Set.range P, K.faces ↔ ∃ i, σ ∈ P i
  rw [Set.mem_iUnion₂]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩, fun ⟨i, hi⟩ ↦ ⟨P i, ⟨i, rfl⟩, hi⟩⟩

private lemma mem_biSup_ms {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ ⨆ x ∈ S, P x ↔ ∃ x ∈ S, σ ∈ P x := by
  simp only [mem_iSup_ms, exists_prop]

private lemma mem_biSup_faces_ms {ι α : Type*} (S : Finset α)
    (P : α → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ (⨆ x ∈ S, P x).faces ↔ ∃ x ∈ S, σ ∈ P x :=
  mem_biSup_ms S P

private lemma map_eq_of_eqOn_ms {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {f g : α → β}
    (h : ∀ v : α, ({v} : Finset α) ∈ K → f v = g v) : K.map f = K.map g :=
  SetLike.ext fun _ ↦ by
    rw [mem_map_iff, mem_map_iff]
    exact exists_congr fun _ ↦ and_congr_right fun hσ ↦ by
      rw [image_congr fun x hx ↦ h x (singleton_mem_of_mem hσ hx)]

private lemma finite_faces_sup_ms {κ : Type*} {X Y : PreAbstractSimplicialComplex κ}
    (hX : X.faces.Finite) (hY : Y.faces.Finite) : (X ⊔ Y).faces.Finite :=
  (hX.union hY).subset fun _ h ↦ mem_sup.mp h

/-- Stellar subdivision distributes over binary infima of simplicial precomplexes. -/
@[simp]
theorem stellarSubdivision_inf {ι : Type*} [DecidableEq ι]
    (K L : PreAbstractSimplicialComplex ι) (σ : Finset ι) (v : ι) :
    stellarSubdivision (K ⊓ L) σ v = stellarSubdivision K σ v ⊓ stellarSubdivision L σ v := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_inf, mem_stellarSubdivision_iff]
  tauto

/-- Starring a singleton vertex `{x} ∈ K` at a fresh vertex `u` (`{u} ∉ K`) coincides with
relabeling via `Equiv.swap x u`. -/
theorem stellarSubdivision_singleton_eq_map_swap {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {x u : κ}
    (_hx : ({x} : Finset κ) ∈ K) (hu : ({u} : Finset κ) ∉ K) :
    stellarSubdivision K {x} u = K.map (Equiv.swap x u) := by
  have himg_fix : ∀ τ : Finset κ, x ∉ τ → u ∉ τ → τ.image (Equiv.swap x u) = τ :=
    fun τ hxτ huτ ↦ (image_congr (g := id) fun y hy ↦ Equiv.swap_apply_of_ne_of_ne
      (fun e : y = x ↦ hxτ (e ▸ hy)) (fun e : y = u ↦ huτ (e ▸ hy))).trans image_id
  have himg_inv : ∀ σ : Finset κ, (σ.image (Equiv.swap x u)).image (Equiv.swap x u) = σ :=
    fun σ ↦ by
      rw [image_image]
      exact (image_congr (g := id) fun y _ ↦ Equiv.swap_apply_self x u y).trans image_id
  refine SetLike.ext fun ω ↦ ?_
  by_cases hxω : x ∈ ω
  · refine iff_of_false ?_ ?_
    · intro hmem
      rcases mem_stellarSubdivision_iff.mp hmem with ⟨_, _, hnot⟩ | ⟨_, hnot, hK⟩
      · exact hnot (singleton_subset_iff.mpr hxω)
      · have hxu : x ≠ u := fun e ↦ hu (e ▸ singleton_mem_of_mem hK
          (mem_union_right _ (mem_singleton_self x)))
        exact hnot (singleton_subset_iff.mpr (mem_erase.mpr ⟨hxu, hxω⟩))
    · rintro ⟨σ, hσK, hEq⟩
      obtain ⟨y, hyσ, hyx⟩ := mem_image.mp (hEq.symm ▸ hxω)
      have hyu : y = u := by
        simpa [Equiv.swap_apply_right] using congrArg (Equiv.swap x u) hyx
      exact hu (hyu ▸ singleton_mem_of_mem hσK hyσ)
  · by_cases huω : u ∈ ω
    · obtain ⟨ρ, rfl, huρ⟩ : ∃ ρ : Finset κ, ω = insert u ρ ∧ u ∉ ρ :=
        ⟨ω.erase u, (insert_erase huω).symm, notMem_erase u ω⟩
      have hxρ : x ∉ ρ := fun h ↦ hxω (mem_insert_of_mem h)
      rw [insert_mem_stellarSubdivision_iff huρ, singleton_subset_iff, and_iff_right hxρ,
        union_singleton, mem_map_iff]
      constructor
      · intro hins
        refine ⟨insert x ρ, hins, ?_⟩
        rw [image_insert, Equiv.swap_apply_left, himg_fix ρ hxρ huρ]
      · rintro ⟨σ, hσK, hEq⟩
        have hσ_eq : σ = insert x ρ := by
          have h1 := congrArg (fun s : Finset κ ↦ s.image (Equiv.swap x u)) hEq
          rw [himg_inv, image_insert, Equiv.swap_apply_right, himg_fix ρ hxρ huρ] at h1
          exact h1
        exact hσ_eq ▸ hσK
    · rw [mem_stellarSubdivision_iff_of_notMem huω, singleton_subset_iff, and_iff_left hxω,
        mem_map_iff]
      constructor
      · exact fun hωK ↦ ⟨ω, hωK, himg_fix ω hxω huω⟩
      · rintro ⟨σ, hσK, hEq⟩
        have hσ_eq : σ = ω := by
          have h1 := congrArg (fun s : Finset κ ↦ s.image (Equiv.swap x u)) hEq
          rw [himg_inv, himg_fix ω hxω huω] at h1
          exact h1
        exact hσ_eq ▸ hσK

/-- Starring `simplex V` at any nonempty subset `A ⊆ V` and vertex `w` equals
`⨆ z ∈ A, simplex (insert w (V.erase z))`. -/
theorem stellarSubdivision_simplex_of_subset {κ : Type*} [DecidableEq κ]
    {V A : Finset κ} {w : κ} (hAne : A.Nonempty) (hAV : A ⊆ V) :
    stellarSubdivision (simplex V) A w = ⨆ z ∈ A, simplex (insert w (V.erase z)) := by
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_biSup_ms]
  by_cases hwω : w ∈ ω
  · obtain ⟨ρ, rfl, hwρ⟩ : ∃ ρ : Finset κ, ω = insert w ρ ∧ w ∉ ρ :=
      ⟨ω.erase w, (insert_erase hwω).symm, notMem_erase w ω⟩
    rw [insert_mem_stellarSubdivision_iff hwρ, mem_simplex]
    constructor
    · rintro ⟨hnotA, -, hρAV⟩
      obtain ⟨z, hzA, hzρ⟩ := not_subset.mp hnotA
      exact ⟨z, hzA, mem_simplex.mpr ⟨insert_nonempty w ρ,
        insert_subset_insert w (subset_erase.mpr ⟨subset_union_left.trans hρAV, hzρ⟩)⟩⟩
    · rintro ⟨z, hzA, hmem⟩
      have hρ_er : ρ ⊆ V.erase z :=
        (subset_insert_iff_of_notMem hwρ).mp ((subset_insert w ρ).trans (mem_simplex.mp hmem).2)
      exact ⟨fun hsub ↦ notMem_erase z V (hρ_er (hsub hzA)),
        hAne.mono subset_union_right, union_subset (hρ_er.trans (erase_subset z V)) hAV⟩
  · rw [mem_stellarSubdivision_iff_of_notMem hwω, mem_simplex]
    constructor
    · rintro ⟨⟨hne, hωV⟩, hnotA⟩
      obtain ⟨z, hzA, hzω⟩ := not_subset.mp hnotA
      exact ⟨z, hzA, mem_simplex.mpr
        ⟨hne, (subset_erase.mpr ⟨hωV, hzω⟩).trans (subset_insert w (V.erase z))⟩⟩
    · rintro ⟨z, hzA, hmem⟩
      obtain ⟨hne, hsub⟩ := mem_simplex.mp hmem
      have hω_er : ω ⊆ V.erase z := (subset_insert_iff_of_notMem hwω).mp hsub
      exact ⟨⟨hne, hω_er.trans (erase_subset z V)⟩,
        fun hAω ↦ notMem_erase z V (hω_er (hAω hzA))⟩

/-- For any face `σ ∈ K`, the closed star `closedStar K σ` equals the internal join
`disjJoin (simplex σ) (link K σ)`. -/
theorem closedStar_eq_disjJoin_simplex_link {κ : Type*} [DecidableEq κ]
    {K : PreAbstractSimplicialComplex κ} {σ : Finset κ} (hσ : σ ∈ K) :
    closedStar K σ = disjJoin (simplex σ) (link K σ) := by
  refine SetLike.ext fun ρ ↦ ?_
  rw [mem_closedStar_nonempty, mem_disjJoin_iff]
  constructor
  · rintro ⟨hne, hρσK⟩
    by_cases hsub : ρ ⊆ σ
    · exact Or.inl (mem_simplex.mpr ⟨hne, hsub⟩)
    · obtain ⟨x, hxρ, hxσ⟩ := not_subset.mp hsub
      have hβne : (ρ \ σ).Nonempty := ⟨x, mem_sdiff.mpr ⟨hxρ, hxσ⟩⟩
      have hβ_lk : ρ \ σ ∈ link K σ := mem_link_nonempty.mpr
        ⟨hβne, sdiff_disjoint, by rwa [sdiff_union_self_eq_union]⟩
      rcases (ρ ∩ σ).eq_empty_or_nonempty with hα0 | hαne
      · have hρ_eq : ρ \ σ = ρ := sdiff_eq_self_iff_disjoint.mpr
          (disjoint_iff_inter_eq_empty.mpr hα0)
        exact Or.inr (Or.inl (hρ_eq ▸ hβ_lk))
      · refine Or.inr (Or.inr ⟨ρ ∩ σ, mem_simplex.mpr ⟨hαne, inter_subset_right⟩,
          ρ \ σ, hβ_lk, ?_⟩)
        ext y
        simp only [mem_union, mem_inter, mem_sdiff]
        tauto
  · rintro (hα | hβ | ⟨α, hα, β, hβ, rfl⟩)
    · obtain ⟨hne, hsub⟩ := mem_simplex.mp hα
      exact ⟨hne, (union_eq_right.mpr hsub).symm ▸ hσ⟩
    · obtain ⟨hne, _, hK⟩ := mem_link_nonempty.mp hβ
      exact ⟨hne, hK⟩
    · obtain ⟨hαne, hασ⟩ := mem_simplex.mp hα
      obtain ⟨_, _, hβσK⟩ := mem_link_nonempty.mp hβ
      have hunion : (α ∪ β) ∪ σ = β ∪ σ := by
        rw [union_right_comm, union_eq_right.mpr hασ, union_comm σ β]
      exact ⟨hαne.mono subset_union_left, hunion ▸ hβσK⟩

private lemma exists_injective_map_disjJoin_eq_join {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} (hXY : X ⊓ Y = ⊥) :
    ∃ f : κ → κ ⊕ κ, Function.Injective f ∧ (disjJoin X Y).map f = join X Y := by
  classical
  let f : κ → κ ⊕ κ := fun v ↦ if ({v} : Finset κ) ∈ X then Sum.inl v else Sum.inr v
  have hf : Function.Injective f := fun a b hab ↦ by
    dsimp only [f] at hab
    by_cases ha : ({a} : Finset κ) ∈ X
    · by_cases hb : ({b} : Finset κ) ∈ X
      · simp only [ha, hb, ↓reduceIte] at hab
        exact Sum.inl.inj hab
      · simp only [ha, hb, ↓reduceIte] at hab
        exact absurd hab Sum.inl_ne_inr
    · by_cases hb : ({b} : Finset κ) ∈ X
      · simp only [ha, hb, ↓reduceIte] at hab
        exact absurd hab Sum.inr_ne_inl
      · simp only [ha, hb, ↓reduceIte] at hab
        exact Sum.inr.inj hab
  have hX_map : X.map f = X.map Sum.inl :=
    map_eq_of_eqOn_ms fun v hv ↦ by simp [f, hv]
  have hY_map : Y.map f = Y.map Sum.inr :=
    map_eq_of_eqOn_ms fun v hv ↦ by
      have hvX : ({v} : Finset κ) ∉ X :=
        fun h ↦ inf_eq_bot_iff_forall_singleton.mp hXY v h hv
      simp [f, hvX]
  have htoL_inl : ∀ α : Finset κ, (α.image (Sum.inl : κ → κ ⊕ κ)).toLeft = α := fun α ↦ by
    ext x
    simp
  have htoR_inl : ∀ α : Finset κ, (α.image (Sum.inl : κ → κ ⊕ κ)).toRight = ∅ := fun α ↦ by
    ext y
    simp
  have htoL_inr : ∀ β : Finset κ, (β.image (Sum.inr : κ → κ ⊕ κ)).toLeft = ∅ := fun β ↦ by
    ext x
    simp
  have htoR_inr : ∀ β : Finset κ, (β.image (Sum.inr : κ → κ ⊕ κ)).toRight = β := fun β ↦ by
    ext y
    simp
  refine ⟨f, hf, ?_⟩
  rw [map_disjJoin, hX_map, hY_map]
  refine SetLike.ext fun ω ↦ ?_
  rw [mem_disjJoin_iff, mem_join_iff]
  constructor
  · rintro (⟨α, hα, rfl⟩ | ⟨β, hβ, rfl⟩ | ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩)
    · exact ⟨(X.isRelLowerSet_faces hα).1.image Sum.inl,
        Or.inr ((htoL_inl α).symm ▸ hα), Or.inl (htoR_inl α)⟩
    · exact ⟨(Y.isRelLowerSet_faces hβ).1.image Sum.inr,
        Or.inl (htoL_inr β), Or.inr ((htoR_inr β).symm ▸ hβ)⟩
    · have hL : (α.image (Sum.inl : κ → κ ⊕ κ) ∪ β.image Sum.inr).toLeft = α := by
        ext x
        simp
      have hR : (α.image (Sum.inl : κ → κ ⊕ κ) ∪ β.image Sum.inr).toRight = β := by
        ext y
        simp
      exact ⟨((X.isRelLowerSet_faces hα).1.image Sum.inl).mono subset_union_left,
        Or.inr (hL.symm ▸ hα), Or.inr (hR.symm ▸ hβ)⟩
  · rintro ⟨hωne, hl, hr⟩
    have hsplit := ω.toLeft_disjSum_toRight
    rcases hl with hl0 | hlX
    · rcases hr with hr0 | hrY
      · rw [hl0, hr0, empty_disjSum, Finset.map_empty] at hsplit
        exact absurd hsplit.symm hωne.ne_empty
      · refine Or.inr (Or.inl ⟨ω.toRight, hrY, ?_⟩)
        rwa [hl0, empty_disjSum, map_eq_image] at hsplit
    · rcases hr with hr0 | hrY
      · refine Or.inl ⟨ω.toLeft, hlX, ?_⟩
        rwa [hr0, disjSum_empty, map_eq_image] at hsplit
      · refine Or.inr (Or.inr ⟨ω.toLeft.image Sum.inl, ⟨ω.toLeft, hlX, rfl⟩,
          ω.toRight.image Sum.inr, ⟨ω.toRight, hrY, rfl⟩, ?_⟩)
        ext z
        conv_rhs => rw [← hsplit]
        rw [mem_union, mem_image, mem_image, mem_disjSum]

/-- The internal join of vertex-disjoint combinatorial `m`- and `n`-spheres is a combinatorial
`(m + n + 1)`-sphere. -/
theorem IsCombinatorialSphere.disjJoin_of_inf_eq_bot {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {m n : ℕ}
    (hXY : X ⊓ Y = ⊥) (hX : IsCombinatorialSphere X m) (hY : IsCombinatorialSphere Y n) :
    IsCombinatorialSphere (disjJoin X Y) (m + n + 1) := by
  obtain ⟨f, hf, hEq⟩ := exists_injective_map_disjJoin_eq_join hXY
  refine (isCombinatorialSphere_map_iff hf).mp ?_
  rw [hEq]
  exact hX.join hY

/-- The internal join of a combinatorial `m`-sphere and a vertex-disjoint combinatorial `n`-ball is
a combinatorial `(m + n + 1)`-ball. -/
theorem IsCombinatorialSphere.disjJoin_ball_of_inf_eq_bot {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {m n : ℕ}
    (hXY : X ⊓ Y = ⊥) (hX : IsCombinatorialSphere X m) (hY : IsCombinatorialBall Y n) :
    IsCombinatorialBall (disjJoin X Y) (m + n + 1) := by
  obtain ⟨f, hf, hEq⟩ := exists_injective_map_disjJoin_eq_join hXY
  refine (isCombinatorialBall_map_iff hf).mp ?_
  rw [hEq]
  exact hX.join_ball hY

/-- Coning a combinatorial `m`-sphere `S` at a fresh vertex `{v} ∉ S` via `disjJoin` yields a
combinatorial `(m + 1)`-ball. -/
theorem IsCombinatorialSphere.disjJoin_point {κ : Type*} [DecidableEq κ]
    {S : PreAbstractSimplicialComplex κ} {v : κ} {m : ℕ}
    (hv : ({v} : Finset κ) ∉ S) (hS : IsCombinatorialSphere S m) :
    IsCombinatorialBall (disjJoin (point v) S) (m + 1) := by
  rw [disjJoin_comm, ← simplex_singleton v]
  have hdis : S ⊓ simplex ({v} : Finset κ) = ⊥ := by
    rw [inf_comm, simplex_singleton, point_inf_eq_bot_iff]
    exact hv
  have hball0 : IsCombinatorialBall (simplex ({v} : Finset κ)) 0 :=
    isCombinatorialBall_simplex (card_singleton v)
  simpa only [Nat.add_zero] using hS.disjJoin_ball_of_inf_eq_bot hdis hball0

/-- The internal join of vertex-disjoint combinatorial `m`- and `n`-balls is a combinatorial
`(m + n + 1)`-ball. -/
theorem IsCombinatorialBall.disjJoin_of_inf_eq_bot {κ : Type*} [DecidableEq κ]
    {X Y : PreAbstractSimplicialComplex κ} {m n : ℕ}
    (hXY : X ⊓ Y = ⊥) (hX : IsCombinatorialBall X m) (hY : IsCombinatorialBall Y n) :
    IsCombinatorialBall (disjJoin X Y) (m + n + 1) := by
  obtain ⟨f, hf, hEq⟩ := exists_injective_map_disjJoin_eq_join hXY
  refine (isCombinatorialBall_map_iff hf).mp ?_
  rw [hEq]
  exact hX.join hY

/-- Coning a combinatorial `m`-ball `D` at a fresh vertex `{v} ∉ D` via `disjJoin` yields a
combinatorial `(m + 1)`-ball. -/
theorem IsCombinatorialBall.disjJoin_point {κ : Type*} [DecidableEq κ]
    {D : PreAbstractSimplicialComplex κ} {v : κ} {m : ℕ}
    (hv : ({v} : Finset κ) ∉ D) (hD : IsCombinatorialBall D m) :
    IsCombinatorialBall (disjJoin (point v) D) (m + 1) := by
  rw [disjJoin_comm, ← simplex_singleton v]
  have hdis : D ⊓ simplex ({v} : Finset κ) = ⊥ := by
    rw [inf_comm, simplex_singleton, point_inf_eq_bot_iff]
    exact hv
  have hball0 : IsCombinatorialBall (simplex ({v} : Finset κ)) 0 :=
    isCombinatorialBall_simplex (card_singleton v)
  simpa only [Nat.add_zero] using hD.disjJoin_of_inf_eq_bot hdis hball0

/-- Intrinsic stellar equivalence preserves and reflects `IsCombinatorialManifold`. -/
theorem StellarEquivalent.isCombinatorialManifold_iff {κ : Type*} [DecidableEq κ]
    {K L : PreAbstractSimplicialComplex κ} {d : ℕ} (h : StellarEquivalent K L) :
    IsCombinatorialManifold K d ↔ IsCombinatorialManifold L d :=
  h.induction_on (P := fun A B ↦ IsCombinatorialManifold A d ↔ IsCombinatorialManifold B d)
    (fun A _ hM ↦ by
      obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
      exact (isCombinatorialManifold_stellarSubdivision_iff (A.isRelLowerSet_faces hσ).1 hv).symm)
    (fun _ ↦ Iff.rfl)
    (fun _ _ ih ↦ ih.symm)
    (fun _ _ _ h1 h2 ↦ h1.trans h2)

end DisjJoinAndManifold

/-! ### 2. Boundary-ridge gluing, sphere-join boundaries, and manifold simplex shelling -/

section BoundaryAndSimplexShelling

/-- Two `m`-pure simplicial precomplexes coincide if and only if they have the same `(m + 1)`-vertex
facets. -/
theorem IsPure.eq_of_facets_iff {κ : Type*}
    {X Y : PreAbstractSimplicialComplex κ} {m : ℕ} (hX : X.IsPure m) (hY : Y.IsPure m)
    (hiff : ∀ F : Finset κ, F.card = m + 1 → (F ∈ X ↔ F ∈ Y)) : X = Y := by
  refine SetLike.ext fun σ ↦ ⟨fun hσ ↦ ?_, fun hσ ↦ ?_⟩
  · obtain ⟨F, hFX, hsub, hFc⟩ := hX.exists_coface hσ
    exact (Y.isRelLowerSet_faces ((hiff F hFc).mp hFX)).2 hsub (X.isRelLowerSet_faces hσ).1
  · obtain ⟨F, hFY, hsub, hFc⟩ := hY.exists_coface hσ
    exact (X.isRelLowerSet_faces ((hiff F hFc).mpr hFY)).2 hsub (Y.isRelLowerSet_faces hσ).1

/-- A `k`-element finset `ρ` belongs to `K.pseudomanifoldBoundary k` if and only if it is a
`k`-dimensional boundary ridge of `K`. -/
theorem mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq {κ : Type*}
    {K : PreAbstractSimplicialComplex κ} {k : ℕ} {ρ : Finset κ} (hρc : ρ.card = k) :
    ρ ∈ K.pseudomanifoldBoundary k ↔ K.IsBoundaryRidge k ρ := by
  rw [mem_pseudomanifoldBoundary_iff]
  refine ⟨fun ⟨_, ρ', hρ', hsub⟩ ↦ ?_, fun hb ↦
    ⟨(K.isRelLowerSet_faces (isRidge_iff.mp (isBoundaryRidge_iff.mp hb).1).1).1,
      ρ, hb, Subset.rfl⟩⟩
  have hρ'c : ρ'.card = k := (isRidge_iff.mp (isBoundaryRidge_iff.mp hρ').1).2
  exact eq_of_subset_of_card_le hsub (by rw [hρc, hρ'c]) ▸ hρ'

private lemma incidentFacets_sup_eq_union {κ : Type*}
    (K L : PreAbstractSimplicialComplex κ) (k : ℕ) (ρ : Finset κ) :
    (K ⊔ L).incidentFacets k ρ = K.incidentFacets k ρ ∪ L.incidentFacets k ρ := by
  ext η
  simp only [mem_incidentFacets_iff, mem_sup, Set.mem_union]
  tauto

private lemma disjoint_incidentFacets_of_inf_le_pseudomanifoldBoundary {κ : Type*}
    {K L : PreAbstractSimplicialComplex κ} {k : ℕ} (hk : 1 ≤ k)
    (hsub : K ⊓ L ≤ K.pseudomanifoldBoundary k) (ρ : Finset κ) :
    Disjoint (K.incidentFacets k ρ) (L.incidentFacets k ρ) := by
  refine Set.disjoint_left.mpr fun η hηK hηL ↦ ?_
  obtain ⟨hK, _, hηc⟩ := mem_incidentFacets_iff.mp hηK
  have hmem : η ∈ K ⊓ L := mem_inf.mpr ⟨hK, (mem_incidentFacets_iff.mp hηL).1⟩
  have hle : η.card ≤ k - 1 + 1 := (isPure_pseudomanifoldBoundary K hk).card_le (hsub hmem)
  omega

/-- Exact ridge-level boundary formula for `K ⊔ L` when two weak `k`-pseudomanifolds (`1 ≤ k`) meet
inside both of their `k`-dimensional pseudomanifold boundaries. -/
theorem mem_pseudomanifoldBoundary_sup_of_card_eq {κ : Type*}
    {K L : PreAbstractSimplicialComplex κ} {k : ℕ} {ρ : Finset κ} (hk : 1 ≤ k)
    (_hK : K.IsWeakPseudomanifold k) (_hL : L.IsWeakPseudomanifold k)
    (hsubK : K ⊓ L ≤ K.pseudomanifoldBoundary k)
    (hsubL : K ⊓ L ≤ L.pseudomanifoldBoundary k) (hρc : ρ.card = k) :
    ρ ∈ (K ⊔ L).pseudomanifoldBoundary k ↔
      (ρ ∈ K.pseudomanifoldBoundary k ∧ ρ ∉ L) ∨ (ρ ∈ L.pseudomanifoldBoundary k ∧ ρ ∉ K) := by
  rw [mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc,
    mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc,
    mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc,
    isBoundaryRidge_iff, isBoundaryRidge_iff, isBoundaryRidge_iff,
    isRidge_iff, isRidge_iff, isRidge_iff, incidentFacets_sup_eq_union,
    Set.encard_union_eq (disjoint_incidentFacets_of_inf_le_pseudomanifoldBoundary hk hsubK ρ)]
  by_cases hρK : ρ ∈ K
  · by_cases hρL : ρ ∈ L
    · have hbK : (K.incidentFacets k ρ).encard = 1 :=
        (isBoundaryRidge_iff.mp ((mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc).mp
          (hsubK (mem_inf.mpr ⟨hρK, hρL⟩)))).2
      have hbL : (L.incidentFacets k ρ).encard = 1 :=
        (isBoundaryRidge_iff.mp ((mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc).mp
          (hsubL (mem_inf.mpr ⟨hρK, hρL⟩)))).2
      rw [hbK, hbL]
      refine iff_of_false ?_ ?_
      · rintro ⟨_, h12⟩
        exact absurd h12 (by decide)
      · rintro (⟨_, hnL⟩ | ⟨_, hnK⟩)
        · exact hnL hρL
        · exact hnK hρK
    · have hemp : L.incidentFacets k ρ = ∅ := Set.eq_empty_of_forall_notMem fun η hη ↦
        hρL ((L.isRelLowerSet_faces (mem_incidentFacets_iff.mp hη).1).2
          (mem_incidentFacets_iff.mp hη).2.1 (K.isRelLowerSet_faces hρK).1)
      rw [hemp, Set.encard_empty, add_zero, mem_sup]
      tauto
  · by_cases hρL : ρ ∈ L
    · have hemp : K.incidentFacets k ρ = ∅ := Set.eq_empty_of_forall_notMem fun η hη ↦
        hρK ((K.isRelLowerSet_faces (mem_incidentFacets_iff.mp hη).1).2
          (mem_incidentFacets_iff.mp hη).2.1 (L.isRelLowerSet_faces hρL).1)
      rw [hemp, Set.encard_empty, zero_add, mem_sup]
      tauto
    · rw [mem_sup]
      tauto

/-- For `1 ≤ W₀.card`, a combinatorial `m'`-sphere `S` vertex-disjoint from `simplex W₀`, and
`W₀.card + m' = k`, the `k`-dimensional pseudomanifold boundary of `disjJoin (simplex W₀) S` is
`disjJoin (simplexBoundary W₀) S`. -/
theorem pseudomanifoldBoundary_disjJoin_simplex_sphere {κ : Type*} [DecidableEq κ]
    {W₀ : Finset κ} {S : PreAbstractSimplicialComplex κ} {m' k : ℕ}
    (hW1 : 1 ≤ W₀.card) (hS : IsCombinatorialSphere S m') (hdis : simplex W₀ ⊓ S = ⊥)
    (hk : W₀.card + m' = k) :
    (disjJoin (simplex W₀) S).pseudomanifoldBoundary k = disjJoin (simplexBoundary W₀) S := by
  have hk1 : 1 ≤ k := by omega
  have hdis_WS : ∀ β ∈ S, Disjoint W₀ β := fun β hβ ↦
    disjoint_left.mpr fun x hxW hxβ ↦ inf_eq_bot_iff_forall_singleton.mp hdis x
      (singleton_mem_simplex.mpr hxW) (singleton_mem_of_mem hβ hxβ)
  have hpure_rhs : (disjJoin (simplexBoundary W₀) S).IsPure (k - 1) := by
    rcases eq_or_lt_of_le hW1 with hc1 | hc2
    · obtain ⟨v, rfl⟩ := card_eq_one.mp hc1.symm
      rw [simplexBoundary_singleton, disjJoin_bot_left]
      have hk_eq : k - 1 = m' := by
        rw [card_singleton] at hk
        omega
      exact hk_eq ▸ hS.isPure
    · have hsb_sph : IsCombinatorialSphere (simplexBoundary W₀) (W₀.card - 2) :=
        isCombinatorialSphere_simplexBoundary (by omega)
      have hdis_sb : simplexBoundary W₀ ⊓ S = ⊥ :=
        eq_bot_iff.mpr ((inf_le_inf_right S simplexBoundary_le_simplex).trans hdis.le)
      have hdim : (W₀.card - 2) + m' + 1 = k - 1 := by omega
      exact (hdim ▸ hsb_sph.disjJoin_of_inf_eq_bot hdis_sb hS).isPure
  refine (isPure_pseudomanifoldBoundary _ hk1).eq_of_facets_iff hpure_rhs fun ρ hρc_sub ↦ ?_
  have hρc : ρ.card = k := by omega
  rw [mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc, isBoundaryRidge_iff,
    isRidge_iff]
  simp only [hρc, and_true]
  by_cases hWρ : W₀ ⊆ ρ
  · have hnot_rhs : ρ ∉ disjJoin (simplexBoundary W₀) S := fun hmem ↦ by
      rcases mem_disjJoin_iff.mp hmem with h1 | h2 | ⟨α, hα, β, hβ, hEq⟩
      · exact (mem_simplexBoundary.mp h1).2.not_ge hWρ
      · obtain ⟨x, hx⟩ := card_pos.mp hW1
        exact disjoint_left.mp (hdis_WS ρ h2) hx (hWρ hx)
      · refine (mem_simplexBoundary.mp hα).2.not_ge fun x hxW ↦ ?_
        exact (mem_union.mp (hEq ▸ hWρ hxW)).resolve_right
          (disjoint_left.mp (hdis_WS β hβ) hxW)
    refine iff_of_false ?_ hnot_rhs
    rintro ⟨hρ_mem, henc⟩
    let β₀ := ρ \ W₀
    have hdis_Wβ₀ : Disjoint W₀ β₀ := disjoint_sdiff_self_right
    have hρ_split : W₀ ∪ β₀ = ρ := union_sdiff_of_subset hWρ
    have hβ₀c : β₀.card = m' := by
      rw [← hρ_split, card_union_of_disjoint hdis_Wβ₀] at hρc
      omega
    rcases Nat.eq_zero_or_pos m' with rfl | hm'1
    · obtain ⟨u, w, huw, rfl⟩ := isCombinatorialSphere_zero_iff.mp hS
      have hu_mem : ({u} : Finset κ) ∈ simplexBoundary {u, w} :=
        singleton_mem_simplexBoundary.mpr ⟨mem_insert_self u {w}, fun h ↦ by
          have hc := congrArg card h
          simp [card_pair huw] at hc⟩
      have hw_mem : ({w} : Finset κ) ∈ simplexBoundary {u, w} :=
        singleton_mem_simplexBoundary.mpr ⟨mem_insert_of_mem (mem_singleton_self w), fun h ↦ by
          have hc := congrArg card h
          simp [card_pair huw] at hc⟩
      have hW_eq_ρ : W₀ = ρ := eq_of_subset_of_card_le hWρ (by omega)
      subst hW_eq_ρ
      have huW : u ∉ W₀ := fun h ↦ disjoint_left.mp (hdis_WS {u} hu_mem) h (mem_singleton_self u)
      have hwW : w ∉ W₀ := fun h ↦ disjoint_left.mp (hdis_WS {w} hw_mem) h (mem_singleton_self w)
      let J := disjJoin (simplex W₀) (simplexBoundary {u, w})
      have h1 : W₀ ∪ {u} ∈ J.incidentFacets k W₀ := by
        refine mem_incidentFacets_iff.mpr ⟨mem_disjJoin_iff.mpr (Or.inr (Or.inr
          ⟨W₀, self_mem_simplex.mpr (card_pos.mp hW1), {u}, hu_mem, rfl⟩)), subset_union_left, ?_⟩
        rw [card_union_of_disjoint (disjoint_singleton_right.mpr huW), card_singleton]
        omega
      have h2 : W₀ ∪ {w} ∈ J.incidentFacets k W₀ := by
        refine mem_incidentFacets_iff.mpr ⟨mem_disjJoin_iff.mpr (Or.inr (Or.inr
          ⟨W₀, self_mem_simplex.mpr (card_pos.mp hW1), {w}, hw_mem, rfl⟩)), subset_union_left, ?_⟩
        rw [card_union_of_disjoint (disjoint_singleton_right.mpr hwW), card_singleton]
        omega
      have hne_uw : W₀ ∪ {u} ≠ W₀ ∪ {w} := fun hEq ↦ huw <| by
        have hmem_u : u ∈ W₀ ∪ {w} := hEq ▸ mem_union_right W₀ (mem_singleton_self u)
        exact mem_singleton.mp ((mem_union.mp hmem_u).resolve_left huW)
      have hle2 : (2 : ℕ∞) ≤ (J.incidentFacets k W₀).encard := by
        rw [← Set.encard_pair hne_uw]
        exact Set.encard_le_encard (Set.pair_subset h1 h2)
      rw [henc] at hle2
      exact absurd hle2 (by decide)
    · have hβ₀_S : β₀ ∈ S := by
        rcases mem_disjJoin_iff.mp hρ_mem with h1 | h2 | ⟨α, hα, β, hβ, hEq⟩
        · have hc := card_le_card (mem_simplex.mp h1).2
          omega
        · obtain ⟨x, hx⟩ := card_pos.mp hW1
          exact absurd (hWρ hx) (disjoint_left.mp (hdis_WS ρ h2) hx)
        · have hβ_eq : β₀ = β := by
            ext z
            simp only [β₀, mem_sdiff]
            refine ⟨fun ⟨hzρ, hzW⟩ ↦ (mem_union.mp (hEq ▸ hzρ)).resolve_left
              (fun hzα ↦ hzW ((mem_simplex.mp hα).2 hzα)),
              fun hzβ ↦ ⟨hEq ▸ mem_union_right α hzβ,
                fun hzW ↦ disjoint_left.mp (hdis_WS β hβ) hzW hzβ⟩⟩
          exact hβ_eq ▸ hβ
      have hclosed := hS.isClosedWeakPseudomanifold
      have hnb : ¬ S.IsBoundaryRidge m' β₀ := fun hb ↦ by
        have hmem_b : β₀ ∈ S.pseudomanifoldBoundary m' :=
          (mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hβ₀c).mpr hb
        rw [(isClosedWeakPseudomanifold_iff.mp hclosed).2] at hmem_b
        exact hmem_b
      have hint : S.IsInteriorRidge m' β₀ :=
        (isClosedWeakPseudomanifold_iff.mp hclosed).1.isInteriorRidge_iff_not_isBoundaryRidge.mpr
          ⟨isRidge_iff.mpr ⟨hβ₀_S, hβ₀c⟩, hnb⟩
      obtain ⟨_, γ₁, γ₂, hγ_ne, hpair_eq⟩ := isInteriorRidge_iff_exists_pair.mp hint
      have hγ₁ : γ₁ ∈ S.incidentFacets m' β₀ := hpair_eq ▸ Set.mem_insert γ₁ {γ₂}
      have hγ₂ : γ₂ ∈ S.incidentFacets m' β₀ :=
        hpair_eq ▸ Set.mem_insert_of_mem γ₁ (Set.mem_singleton γ₂)
      obtain ⟨hγ₁S, hβγ₁, hγ₁c⟩ := mem_incidentFacets_iff.mp hγ₁
      obtain ⟨hγ₂S, hβγ₂, hγ₂c⟩ := mem_incidentFacets_iff.mp hγ₂
      have hinc1 : W₀ ∪ γ₁ ∈ (disjJoin (simplex W₀) S).incidentFacets k ρ := by
        refine mem_incidentFacets_iff.mpr ⟨mem_disjJoin_iff.mpr (Or.inr (Or.inr
          ⟨W₀, self_mem_simplex.mpr (card_pos.mp hW1), γ₁, hγ₁S, rfl⟩)),
          hρ_split ▸ union_subset_union Subset.rfl hβγ₁, ?_⟩
        rw [card_union_of_disjoint (hdis_WS γ₁ hγ₁S), hγ₁c]
        omega
      have hinc2 : W₀ ∪ γ₂ ∈ (disjJoin (simplex W₀) S).incidentFacets k ρ := by
        refine mem_incidentFacets_iff.mpr ⟨mem_disjJoin_iff.mpr (Or.inr (Or.inr
          ⟨W₀, self_mem_simplex.mpr (card_pos.mp hW1), γ₂, hγ₂S, rfl⟩)),
          hρ_split ▸ union_subset_union Subset.rfl hβγ₂, ?_⟩
        rw [card_union_of_disjoint (hdis_WS γ₂ hγ₂S), hγ₂c]
        omega
      have hne12 : W₀ ∪ γ₁ ≠ W₀ ∪ γ₂ := fun hEq ↦ hγ_ne <| by
        rw [← union_sdiff_cancel_left (hdis_WS γ₁ hγ₁S), hEq,
          union_sdiff_cancel_left (hdis_WS γ₂ hγ₂S)]
      have hle2 : (2 : ℕ∞) ≤ ((disjJoin (simplex W₀) S).incidentFacets k ρ).encard := by
        rw [← Set.encard_pair hne12]
        exact Set.encard_le_encard (Set.pair_subset hinc1 hinc2)
      rw [henc] at hle2
      exact absurd hle2 (by decide)
  · constructor
    · rintro ⟨hρ_mem, _⟩
      rcases mem_disjJoin_iff.mp hρ_mem with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
      · exact left_le_disjJoin _ S (mem_simplexBoundary.mpr ⟨(mem_simplex.mp h1).1,
          Finset.ssubset_iff_subset_ne.mpr ⟨(mem_simplex.mp h1).2, fun e ↦ hWρ (e ▸ Subset.rfl)⟩⟩)
      · exact right_le_disjJoin _ S h2
      · exact mem_disjJoin_iff.mpr (Or.inr (Or.inr ⟨α, mem_simplexBoundary.mpr
          ⟨(mem_simplex.mp hα).1, Finset.ssubset_iff_subset_ne.mpr ⟨(mem_simplex.mp hα).2,
            fun e ↦ hWρ (e ▸ subset_union_left)⟩⟩, β, hβ, rfl⟩))
    · intro hρ_rhs
      have hρ_mem : ρ ∈ disjJoin (simplex W₀) S :=
        disjJoin_mono simplexBoundary_le_simplex le_rfl hρ_rhs
      refine ⟨hρ_mem, ?_⟩
      obtain ⟨β, hβS, hβ_sub, hβc, hρ_sub_Wβ⟩ :
          ∃ β ∈ S, β ⊆ ρ ∧ β.card = m' + 1 ∧ ρ ⊆ W₀ ∪ β := by
        rcases mem_disjJoin_iff.mp hρ_rhs with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
        · have hc := card_lt_card (mem_simplexBoundary.mp h1).2
          omega
        · exact ⟨ρ, h2, Subset.rfl, by
            have hle := hS.isPure.card_le h2
            omega, subset_union_right⟩
        · have hαc := card_lt_card (mem_simplexBoundary.mp hα).2
          have hβle := hS.isPure.card_le hβ
          have hsum := card_union_le α β
          exact ⟨β, hβ, subset_union_right, by omega,
            union_subset_union (mem_simplexBoundary.mp hα).2.subset Subset.rfl⟩
      suffices hset : (disjJoin (simplex W₀) S).incidentFacets k ρ = {W₀ ∪ β} by
        rw [hset, Set.encard_singleton]
      ext η
      simp only [mem_incidentFacets_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hη, hρη, hηc⟩
        rcases mem_disjJoin_iff.mp hη with h1 | h2 | ⟨α', hα', β', hβ', rfl⟩
        · have hc := card_le_card (mem_simplex.mp h1).2
          omega
        · have hc := hS.isPure.card_le h2
          omega
        · have hα'sub := (mem_simplex.mp hα').2
          have hα'c := card_le_card hα'sub
          have hβ'c := hS.isPure.card_le hβ'
          have hsum := card_union_le α' β'
          have hα'_eq : α' = W₀ := eq_of_subset_of_card_le hα'sub (by omega)
          have hβ_sub_β' : β ⊆ β' := fun z hzβ ↦
            (mem_union.mp (hρη (hβ_sub hzβ))).resolve_left
              (fun hzα' ↦ disjoint_left.mp (hdis_WS β hβS) (hα'sub hzα') hzβ)
          have hβ_eq_β' : β = β' := eq_of_subset_of_card_le hβ_sub_β' (by omega)
          rw [hα'_eq, ← hβ_eq_β']
      · rintro rfl
        refine ⟨mem_disjJoin_iff.mpr (Or.inr (Or.inr
          ⟨W₀, self_mem_simplex.mpr (card_pos.mp hW1), β, hβS, rfl⟩)), hρ_sub_Wβ, ?_⟩
        rw [card_union_of_disjoint (hdis_WS β hβS), hβc]
        omega

/-- For any combinatorial `m`-sphere `S` (`m : ℕ`) and fresh vertex `{v} ∉ S`, the
`(m + 1)`-dimensional pseudomanifold boundary of `disjJoin (point v) S` equals `S`. -/
theorem IsCombinatorialSphere.pseudomanifoldBoundary_disjJoin_point {κ : Type*} [DecidableEq κ]
    {S : PreAbstractSimplicialComplex κ} {v : κ} {m : ℕ}
    (hS : IsCombinatorialSphere S m) (hv : ({v} : Finset κ) ∉ S) :
    (disjJoin (point v) S).pseudomanifoldBoundary (m + 1) = S := by
  have hdis : simplex ({v} : Finset κ) ⊓ S = ⊥ := by
    rw [simplex_singleton, point_inf_eq_bot_iff]
    exact hv
  have hc1 : 1 ≤ ({v} : Finset κ).card := by rw [card_singleton]
  have hsum : ({v} : Finset κ).card + m = m + 1 := by
    rw [card_singleton]
    omega
  have hEq := pseudomanifoldBoundary_disjJoin_simplex_sphere hc1 hS hdis hsum
  simpa only [simplex_singleton, simplexBoundary_singleton, disjJoin_bot_left] using hEq

/-- For any combinatorial `m`-ball `D` (`1 ≤ m`) and fresh vertex `{v} ∉ D`, the
`(m + 1)`-dimensional pseudomanifold boundary of `disjJoin (point v) D` equals
`D ⊔ disjJoin (point v) (D.pseudomanifoldBoundary m)`. -/
theorem IsCombinatorialBall.pseudomanifoldBoundary_disjJoin_point {κ : Type*} [DecidableEq κ]
    {D : PreAbstractSimplicialComplex κ} {v : κ} {m : ℕ}
    (hD : IsCombinatorialBall D m) (hm : 1 ≤ m) (hv : ({v} : Finset κ) ∉ D) :
    (disjJoin (point v) D).pseudomanifoldBoundary (m + 1) =
      D ⊔ disjJoin (point v) (D.pseudomanifoldBoundary m) := by
  have hv_bdry : ({v} : Finset κ) ∉ D.pseudomanifoldBoundary m :=
    fun h ↦ hv (pseudomanifoldBoundary_le D m h)
  have hcone_bdry : IsCombinatorialBall (disjJoin (point v) (D.pseudomanifoldBoundary m)) m := by
    have hs := (isCombinatorialSphere_pseudomanifoldBoundary hD hm).disjJoin_point hv_bdry
    rwa [show m - 1 + 1 = m by omega] at hs
  have hpure_rhs : (D ⊔ disjJoin (point v) (D.pseudomanifoldBoundary m)).IsPure m :=
    isPure_iff.mpr fun σ hσ ↦ (mem_sup.mp hσ).elim
      (fun h1 ↦
        let ⟨F, hF, hs, hc⟩ := hD.isPure.exists_coface h1
        ⟨F, Or.inl hF, hs, hc⟩)
      (fun h2 ↦
        let ⟨F, hF, hs, hc⟩ := hcone_bdry.isPure.exists_coface h2
        ⟨F, Or.inr hF, hs, hc⟩)
  refine (isPure_pseudomanifoldBoundary _ (by omega)).eq_of_facets_iff hpure_rhs
    fun ρ hρc_sub ↦ ?_
  have hρc : ρ.card = m + 1 := by omega
  rw [mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc, isBoundaryRidge_iff,
    isRidge_iff, and_iff_left hρc, mem_sup]
  by_cases hvρ : v ∈ ρ
  · have hρ_not_D : ρ ∉ D := fun h ↦ hv (singleton_mem_of_mem h hvρ)
    let τ := ρ.erase v
    have hvτ : v ∉ τ := notMem_erase v ρ
    have hτc : τ.card = m := by
      rw [card_erase_of_mem hvρ, hρc]
      omega
    have hρ_eq : {v} ∪ τ = ρ := by rw [singleton_union, insert_erase hvρ]
    have hmem_cone_iff : ∀ (X : PreAbstractSimplicialComplex κ),
        ({v} : Finset κ) ∉ X → (ρ ∈ disjJoin (point v) X ↔ τ ∈ X) := fun X hvX ↦ by
      simp only [mem_disjJoin_iff, mem_point]
      refine ⟨fun h ↦ ?_, fun hτX ↦ Or.inr (Or.inr ⟨{v}, rfl, τ, hτX, hρ_eq⟩)⟩
      rcases h with rfl | hX | ⟨_, rfl, β, hβX, hEq⟩
      · rw [card_singleton] at hρc
        omega
      · exact absurd hvρ (notMem_of_singleton_notMem hvX hX)
      · have hβ_eq : β = τ := by
          have h1 := congrArg (fun s : Finset κ ↦ s.erase v) hEq
          rwa [singleton_union, erase_insert (notMem_of_singleton_notMem hvX hβX)] at h1
        exact hβ_eq ▸ hβX
    rw [or_iff_right hρ_not_D, hmem_cone_iff D hv,
      hmem_cone_iff (D.pseudomanifoldBoundary m) hv_bdry,
      mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hτc, isBoundaryRidge_iff,
      isRidge_iff, and_iff_left hτc]
    refine and_congr_right fun _ ↦ ?_
    have himg : (disjJoin (point v) D).incidentFacets (m + 1) ρ =
        (fun F : Finset κ ↦ insert v F) '' (D.incidentFacets m τ) := by
      ext η
      simp only [mem_incidentFacets_iff, Set.mem_image]
      constructor
      · rintro ⟨hη, hρη, hηc⟩
        rcases mem_disjJoin_iff.mp hη with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
        · rw [mem_point.mp h1, card_singleton] at hηc
          omega
        · have hc := hD.isPure.card_le h2
          omega
        · rw [mem_point.mp hα, singleton_union] at hηc hρη ⊢
          have hvβ : v ∉ β := notMem_of_singleton_notMem hv hβ
          have hβc : β.card = m + 1 := by
            rw [card_insert_of_notMem hvβ] at hηc
            omega
          have hτβ : τ ⊆ β :=
            (subset_insert_iff_of_notMem hvτ).mp ((erase_subset v ρ).trans hρη)
          exact ⟨β, ⟨hβ, hτβ, hβc⟩, rfl⟩
      · rintro ⟨F, ⟨hFD, hτF, hFc⟩, rfl⟩
        have hvF : v ∉ F := notMem_of_singleton_notMem hv hFD
        refine ⟨mem_disjJoin_iff.mpr
            (Or.inr (Or.inr ⟨{v}, mem_point.mpr rfl, F, hFD, singleton_union v F⟩)),
          ?_, by rw [card_insert_of_notMem hvF, hFc]⟩
        rw [← insert_erase hvρ]
        exact insert_subset_insert v hτF
    have hinj_on : Set.InjOn (fun F : Finset κ ↦ insert v F) (D.incidentFacets m τ) :=
      fun F₁ h1 F₂ h2 hEq ↦ by
        have hv1 : v ∉ F₁ := notMem_of_singleton_notMem hv (mem_incidentFacets_iff.mp h1).1
        have hv2 : v ∉ F₂ := notMem_of_singleton_notMem hv (mem_incidentFacets_iff.mp h2).1
        have her := congrArg (fun s : Finset κ ↦ s.erase v) hEq
        rwa [erase_insert hv1, erase_insert hv2] at her
    rw [himg, hinj_on.encard_image]
  · have hρ_not_cone : ρ ∉ disjJoin (point v) (D.pseudomanifoldBoundary m) := fun hmem ↦ by
      rcases mem_disjJoin_iff.mp hmem with h1 | h2 | ⟨α, hα, _, _, rfl⟩
      · exact hvρ (mem_point.mp h1 ▸ mem_singleton_self v)
      · have hc := (isPure_pseudomanifoldBoundary D hm).card_le h2
        omega
      · exact hvρ (mem_union_left _ (mem_point.mp hα ▸ mem_singleton_self v))
    have hρ_cone_iff : ρ ∈ disjJoin (point v) D ↔ ρ ∈ D := by
      simp only [mem_disjJoin_iff, mem_point]
      refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl h)⟩
      rcases h with rfl | hD' | ⟨_, rfl, _, _, rfl⟩
      · exact absurd (mem_singleton_self v) hvρ
      · exact hD'
      · exact absurd (mem_union_left _ (mem_singleton_self v)) hvρ
    rw [or_iff_left hρ_not_cone, hρ_cone_iff]
    refine and_iff_left_of_imp fun hρD ↦ ?_
    suffices hset : (disjJoin (point v) D).incidentFacets (m + 1) ρ = {insert v ρ} by
      rw [hset, Set.encard_singleton]
    ext η
    simp only [mem_incidentFacets_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hη, hρη, hηc⟩
      rcases mem_disjJoin_iff.mp hη with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
      · rw [mem_point.mp h1, card_singleton] at hηc
        omega
      · have hc := hD.isPure.card_le h2
        omega
      · rw [mem_point.mp hα, singleton_union] at hηc hρη ⊢
        have hvβ : v ∉ β := notMem_of_singleton_notMem hv hβ
        have hβc : β.card = m + 1 := by
          rw [card_insert_of_notMem hvβ] at hηc
          omega
        have hρ_eq_β : ρ = β :=
          eq_of_subset_of_card_le ((subset_insert_iff_of_notMem hvρ).mp hρη) (by omega)
        rw [hρ_eq_β]
    · rintro rfl
      refine ⟨mem_disjJoin_iff.mpr
          (Or.inr (Or.inr ⟨{v}, mem_point.mpr rfl, ρ, hρD, singleton_union v ρ⟩)),
        subset_insert v ρ, ?_⟩
      rw [card_insert_of_notMem hvρ, hρc]

private lemma stellarEquivalent_pseudomanifoldBoundary_ms {κ : Type*} [DecidableEq κ]
    {A B : PreAbstractSimplicialComplex κ} {m : ℕ} (hm : 1 ≤ m)
    (h : StellarEquivalent A B) (hA : A.IsPure m) :
    StellarEquivalent (A.pseudomanifoldBoundary m) (B.pseudomanifoldBoundary m) := by
  refine (h.induction_on
    (P := fun X Y ↦ (X.IsPure m ↔ Y.IsPure m) ∧
      (X.IsPure m → StellarEquivalent (X.pseudomanifoldBoundary m) (Y.pseudomanifoldBoundary m)))
    (fun X Y hM ↦ ⟨hM.stellarEquivalent.isPure_iff, fun hXp ↦ ?_⟩)
    (fun _ ↦ ⟨Iff.rfl, fun _ ↦ .refl _⟩)
    (fun _ _ ih ↦ ⟨ih.1.symm, fun hYp ↦ (ih.2 (ih.1.mpr hYp)).symm⟩)
    (fun _ _ _ h1 h2 ↦ ⟨h1.1.trans h2.1, fun hXp ↦ (h1.2 hXp).trans (h2.2 (h1.1.mp hXp))⟩)).2 hA
  obtain ⟨σ, v, hσ, hv, rfl⟩ := isStellarMove_iff.mp hM
  by_cases hσb : σ ∈ X.pseudomanifoldBoundary m
  · rw [pseudomanifoldBoundary_stellarSubdivision hm hXp hv]
    exact stellarEquivalent_stellarSubdivision hσb (fun h ↦ hv (pseudomanifoldBoundary_le X m h))
  · rw [pseudomanifoldBoundary_stellarSubdivision_of_notMem hm hXp hσ hv hσb]

/-- Over an infinite ambient vertex type `κ`, every combinatorial `m`-sphere `S` is stellar
equivalent inside `κ` itself to a standard simplex boundary `simplexBoundary V₁`
(`V₁.card = m + 2`). -/
theorem IsCombinatorialSphere.exists_simplexBoundary_stellarEquivalent
    {κ : Type*} [DecidableEq κ] [Infinite κ] {S : PreAbstractSimplicialComplex κ} {m : ℕ}
    (hS : IsCombinatorialSphere S m) :
    ∃ V₁ : Finset κ, V₁.card = m + 2 ∧ StellarEquivalent S (simplexBoundary V₁) := by
  obtain ⟨v₀, -, hv₀⟩ := exists_fresh_vertex hS.finite_faces ∅
  have hcone_ball : IsCombinatorialBall (disjJoin (point v₀) S) (m + 1) := hS.disjJoin_point hv₀
  obtain ⟨V₁, hV₁, hse_cone⟩ := hcone_ball.exists_simplex_stellarEquivalent
  have hse_bdry := stellarEquivalent_pseudomanifoldBoundary_ms (by omega : 1 ≤ m + 1)
    hse_cone hcone_ball.isPure
  rw [hS.pseudomanifoldBoundary_disjJoin_point hv₀,
    pseudomanifoldBoundary_simplex (by omega) hV₁] at hse_bdry
  exact ⟨V₁, hV₁, hse_bdry⟩

/-- **Manifold Simplex Shelling Step**: over an infinite ambient vertex type `κ`, gluing a
`k`-simplex `simplex W` (`1 ≤ k`, `W.card = k + 1`) onto a finite-face combinatorial `k`-manifold
`M` along a nonempty proper facet union `⨆ x ∈ R, simplex (W.erase x) ≤ M.pseudomanifoldBoundary k`
(`R ⊆ W`, `1 ≤ R.card ≤ k`) yields a complex intrinsically stellar equivalent to `M`. -/
theorem IsCombinatorialManifold.stellarEquivalent_sup_simplex
    {κ : Type*} [DecidableEq κ] [Infinite κ]
    {M : PreAbstractSimplicialComplex κ} {W R : Finset κ} {k : ℕ}
    (hM : IsCombinatorialManifold M k) (hfin : M.faces.Finite) (hk : 1 ≤ k)
    (hW : W.card = k + 1) (hRW : R ⊆ W) (hR1 : 1 ≤ R.card) (hRk : R.card ≤ k)
    (hinter : M ⊓ simplex W = ⨆ x ∈ R, simplex (W.erase x))
    (hbdry : M ⊓ simplex W ≤ M.pseudomanifoldBoundary k) :
    StellarEquivalent M (M ⊔ simplex W) := by
  have hM_sup_fin : (M ⊔ simplex W).faces.Finite :=
    finite_faces_sup_ms hfin (finite_faces_simplex W)
  have hR_not_M : R ∉ M := by
    intro hRM
    have hRW_mem : R ∈ M ⊓ simplex W :=
      mem_inf.mpr ⟨hRM, mem_simplex.mpr ⟨card_pos.mp (by omega), hRW⟩⟩
    rw [hinter, mem_biSup_ms] at hRW_mem
    obtain ⟨x, hxR, hx_er⟩ := hRW_mem
    exact notMem_erase x W ((mem_simplex.mp hx_er).2 hxR)
  rcases eq_or_lt_of_le hR1 with hR_one | hR_two
  · obtain ⟨r, rfl⟩ := card_eq_one.mp hR_one.symm
    have hrW : r ∈ W := hRW (mem_singleton_self r)
    have hr_not_M : ({r} : Finset κ) ∉ M := hR_not_M
    let ρ := W.erase r
    have hρc : ρ.card = k := by
      rw [card_erase_of_mem hrW, hW]
      omega
    have hρne : ρ.Nonempty := card_pos.mp (by omega)
    have hrρ : r ∉ ρ := notMem_erase r W
    have hW_eq : insert r ρ = W := insert_erase hrW
    have hρ_inter : ρ ∈ M ⊓ simplex W := by
      rw [hinter, mem_biSup_ms]
      exact ⟨r, mem_singleton_self r, self_mem_simplex.mpr hρne⟩
    have hρ_M : ρ ∈ M := (mem_inf.mp hρ_inter).1
    have hρ_br : M.IsBoundaryRidge k ρ :=
      (mem_pseudomanifoldBoundary_iff_isBoundaryRidge_of_card_eq hρc).mp (hbdry hρ_inter)
    obtain ⟨-, φ, hφ_inc, hφ_uniq⟩ := isBoundaryRidge_iff_existsUnique.mp hρ_br
    obtain ⟨hφM, hρφ, hφc⟩ := mem_incidentFacets_iff.mp hφ_inc
    have hφρ_card : (φ \ ρ).card = 1 := by
      rw [card_sdiff_of_subset hρφ, hφc, hρc]
      omega
    obtain ⟨z, hz_sdiff⟩ := card_eq_one.mp hφρ_card
    have hz_mem : z ∈ φ \ ρ := hz_sdiff ▸ mem_singleton_self z
    have hzρ : z ∉ ρ := (mem_sdiff.mp hz_mem).2
    have hφ_eq : φ = insert z ρ := by
      rw [← sdiff_union_of_subset hρφ, hz_sdiff, singleton_union]
    have hzr : z ≠ r := fun e ↦ hr_not_M (e ▸ singleton_mem_of_mem hφM (mem_sdiff.mp hz_mem).1)
    have hlink_ρ : link M ρ = point z := by
      refine SetLike.ext fun ω ↦ ?_
      rw [mem_link_nonempty, mem_point]
      constructor
      · rintro ⟨hωne, hdis, hωρM⟩
        obtain ⟨η, hηM, hsub, hηc⟩ := hM.isPure.exists_coface hωρM
        have hηφ : η = φ :=
          hφ_uniq η (mem_incidentFacets_iff.mpr ⟨hηM, subset_union_right.trans hsub, hηc⟩)
        have hω_sub_z : ω ⊆ {z} := fun x hx ↦ by
          have hx_in : x ∈ insert z ρ := hφ_eq ▸ hηφ ▸ hsub (mem_union_left ρ hx)
          exact mem_singleton.mpr ((mem_insert.mp hx_in).resolve_right (disjoint_left.mp hdis hx))
        exact hωne.subset_singleton_iff.mp hω_sub_z
      · rintro rfl
        exact ⟨singleton_nonempty z, disjoint_singleton_left.mpr hzρ,
          by rwa [singleton_union, ← hφ_eq]⟩
    obtain ⟨w, hw_avoid, hw_not⟩ := exists_fresh_vertex hM_sup_fin {r, z}
    have hwr : w ≠ r := fun e ↦ hw_avoid (by simp [e])
    have hwz : w ≠ z := fun e ↦ hw_avoid (by simp [e])
    have hwM : ({w} : Finset κ) ∉ M := fun h ↦ hw_not (Or.inl h)
    have hwMW : ({w} : Finset κ) ∉ M ⊔ simplex W := hw_not
    have hw_not_ρ : w ∉ ρ := fun h ↦ hwM (singleton_mem_of_mem hρ_M h)
    have hrz_mem : ({r, z} : Finset κ) ∈ PreAbstractSimplicialComplex.stellarSubdivision M ρ r := by
      rw [insert_mem_stellarSubdivision_iff (by simpa [eq_comm] using hzr)]
      refine ⟨fun hs ↦ ?_, by rwa [singleton_union, ← hφ_eq]⟩
      obtain ⟨x, hx⟩ := hρne
      exact hzρ (mem_singleton.mp (hs hx) ▸ hx)
    have hw_not_sdMr :
        ({w} : Finset κ) ∉ PreAbstractSimplicialComplex.stellarSubdivision M ρ r := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hwr.symm)]
      exact fun h ↦ hwM h.1
    have hrz_not_del : ({r, z} : Finset κ) ∉ deletion M ρ :=
      fun h ↦ hr_not_M (singleton_mem_of_mem (deletion_le h) (mem_insert_self r {z}))
    have hw_not_del : ({w} : Finset κ) ∉ deletion M ρ := fun h ↦ hwM (deletion_le h)
    have hsb_rz : simplexBoundary ρ ⊓ simplex ({r, z} : Finset κ) = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxsb hxrz ↦ by
        have hxρ : x ∈ ρ := (mem_simplexBoundary.mp hxsb).2.subset (mem_singleton_self x)
        exact (mem_insert.mp (singleton_mem_simplex.mp hxrz)).elim
          (fun e ↦ hrρ (e ▸ hxρ)) (fun e ↦ hzρ (mem_singleton.mp e ▸ hxρ))
    have hrz_sb : simplex ({r, z} : Finset κ) ⊓ simplexBoundary ρ = ⊥ :=
      (inf_comm _ _).trans hsb_rz
    have hw_not_sb : ({w} : Finset κ) ∉ simplexBoundary ρ :=
      fun h ↦ hw_not_ρ ((mem_simplexBoundary.mp h).2.subset (mem_singleton_self w))
    have hρ_pr : simplex ρ ⊓ point r = ⊥ :=
      (inf_comm _ _).trans (point_inf_eq_bot_iff.mpr fun h ↦ hrρ (singleton_mem_simplex.mp h))
    have hEq_r1 : PreAbstractSimplicialComplex.stellarSubdivision
          (PreAbstractSimplicialComplex.stellarSubdivision M ρ r) {r, z} w =
        PreAbstractSimplicialComplex.stellarSubdivision (M ⊔ simplex W) ρ w := by
      have hW_join : simplex W = disjJoin (simplex ρ) (point r) := by
        rw [disjJoin_comm, disjJoin_point_simplex, hW_eq]
      rw [stellarSubdivision_eq_deletion_sup_disjJoin hρ_M hr_not_M,
        closedStar_inf_deletion_eq_disjJoin hρ_M, hlink_ρ,
        disjJoin_comm (simplexBoundary ρ) (point z),
        ← disjJoin_assoc (point r) (point z), disjJoin_point_point r z,
        disjJoin_comm (simplex {r, z}) (simplexBoundary ρ),
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hw_not_del (insert_nonempty r {z}) hrz_not_del,
        stellarSubdivision_disjJoin_right hsb_rz (insert_nonempty r {z}) hrz_sb hw_not_sb,
        stellarSubdivision_simplex_self (insert_nonempty r {z}) (by simp [hwr, hwz]),
        simplexBoundary_pair_eq_sup_point hzr.symm,
        stellarSubdivision_sup, hW_join,
        stellarSubdivision_eq_deletion_sup_disjJoin hρ_M hwM,
        closedStar_inf_deletion_eq_disjJoin hρ_M, hlink_ρ,
        stellarSubdivision_disjJoin_left hρ_pr hρne hρ_pr
          (fun h ↦ hwr (singleton_inj.mp (mem_point.mp h))),
        stellarSubdivision_simplex_self hρne hw_not_ρ]
      simp only [disjJoin_sup_left, disjJoin_sup_right, disjJoin_assoc, disjJoin_comm (point w)]
      ac_rfl
    exact (stellarEquivalent_stellarSubdivision hρ_M hr_not_M).trans
      ((stellarEquivalent_stellarSubdivision hrz_mem hw_not_sdMr).trans
        (hEq_r1 ▸ (stellarEquivalent_stellarSubdivision (Or.inl hρ_M) hwMW).symm))
  · let σ := W \ R
    have hσ_sub_W : σ ⊆ W := sdiff_subset
    have hdis_σR : Disjoint σ R := sdiff_disjoint
    have hW_union : σ ∪ R = W := sdiff_union_of_subset hRW
    have hσc : σ.card = k + 1 - R.card := by
      rw [card_sdiff_of_subset hRW, hW]
    have hσne : σ.Nonempty := card_pos.mp (by omega)
    obtain ⟨x₀, hx₀R⟩ := card_pos.mp (by omega : 0 < R.card)
    have hσ_sub_er : σ ⊆ W.erase x₀ :=
      subset_erase.mpr ⟨hσ_sub_W, fun h ↦ disjoint_left.mp hdis_σR h hx₀R⟩
    have hσ_inter : σ ∈ M ⊓ simplex W := by
      rw [hinter, mem_biSup_ms]
      exact ⟨x₀, hx₀R, mem_simplex.mpr ⟨hσne, hσ_sub_er⟩⟩
    have hσ_M : σ ∈ M := (mem_inf.mp hσ_inter).1
    have hσ_bdry : σ ∈ M.pseudomanifoldBoundary k := hbdry hσ_inter
    let m := R.card - 1
    have hm1 : 1 ≤ m := by omega
    have hdim_eq : k - σ.card = m := by omega
    let D := link M σ
    have hD_ball : IsCombinatorialBall D m := by
      rw [← hdim_eq]
      exact (mem_pseudomanifoldBoundary_iff_isCombinatorialBall_link
        hM hk hσ_M (by omega)).mp hσ_bdry
    have hsbR_le : simplexBoundary R ≤ D.pseudomanifoldBoundary m := by
      rw [show m = k - σ.card by omega, ← link_pseudomanifoldBoundary_eq M (by omega)]
      intro α hα
      obtain ⟨hαne, hαR⟩ := mem_simplexBoundary.mp hα
      obtain ⟨y, hyR⟩ := sdiff_nonempty.mpr (fun hsub ↦ hαR.ne (Subset.antisymm hαR.subset hsub))
      have hy_in_R : y ∈ R := (mem_sdiff.mp hyR).1
      have hy_not_α : y ∉ α := (mem_sdiff.mp hyR).2
      have hα_er : α ∪ σ ⊆ W.erase y := subset_erase.mpr
        ⟨union_subset (hαR.subset.trans hRW) hσ_sub_W,
          fun h ↦ (mem_union.mp h).elim hy_not_α
            (fun hσ ↦ disjoint_left.mp hdis_σR hσ hy_in_R)⟩
      have hασ_inter : α ∪ σ ∈ M ⊓ simplex W := by
        rw [hinter, mem_biSup_ms]
        exact ⟨y, hy_in_R, mem_simplex.mpr ⟨hαne.mono subset_union_left, hα_er⟩⟩
      exact mem_link_nonempty.mpr ⟨hαne, hdis_σR.symm.mono_left hαR.subset, hbdry hασ_inter⟩
    have hbdryD_eq : ballBoundary D m = simplexBoundary R := by
      rw [ballBoundary_of_ne_zero D (by omega)]
      exact (eq_of_le_of_isCombinatorialSphere hsbR_le
        (isCombinatorialSphere_simplexBoundary (n := m - 1) (by omega))
        (isCombinatorialSphere_pseudomanifoldBoundary hD_ball hm1)).symm
    obtain ⟨v, _, hv_not⟩ := exists_fresh_vertex hM_sup_fin ∅
    obtain ⟨u, huv_s, hu_not⟩ := exists_fresh_vertex hM_sup_fin {v}
    have hvu : v ≠ u := fun e ↦ huv_s (mem_singleton.mpr e.symm)
    have hvM : ({v} : Finset κ) ∉ M := fun h ↦ hv_not (Or.inl h)
    have huM : ({u} : Finset κ) ∉ M := fun h ↦ hu_not (Or.inl h)
    have hvW : v ∉ W := fun h ↦ hv_not (Or.inr (singleton_mem_simplex.mpr h))
    have huW : u ∉ W := fun h ↦ hu_not (Or.inr (singleton_mem_simplex.mpr h))
    have hvσ : v ∉ σ := fun h ↦ hvW (hσ_sub_W h)
    have huσ : u ∉ σ := fun h ↦ huW (hσ_sub_W h)
    have hvR : v ∉ R := fun h ↦ hvW (hRW h)
    have huR : u ∉ R := fun h ↦ huW (hRW h)
    have hsbσ_D : simplexBoundary σ ⊓ D = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxsb hxD ↦
        disjoint_left.mp (mem_link.mp hxD).2.1 (mem_singleton_self x)
          ((mem_simplexBoundary.mp hxsb).2.subset (mem_singleton_self x))
    have hsub_collar : disjJoin (simplexBoundary σ) D ⊔ disjJoin ⊥ (ballBoundary D m) ≤
        deletion M σ := by
      rw [← closedStar_inf_deletion_eq_disjJoin hσ_M, disjJoin_bot_left]
      exact sup_le inf_le_right ((ballBoundary_le D m).trans (link_le_deletion_of_nonempty hσne))
    have hv_collar : ({v} : Finset κ) ∉ deletion M σ ⊔ simplexBoundary σ ⊔ ⊥ := by
      rintro ((hdel | hsb) | h0)
      · exact hvM (deletion_le hdel)
      · exact hvσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self v))
      · exact h0
    have hu_collar : ({u} : Finset κ) ∉ deletion M σ ⊔ simplexBoundary σ ⊔ ⊥ := by
      rintro ((hdel | hsb) | h0)
      · exact huM (deletion_le hdel)
      · exact huσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self u))
      · exact h0
    have hse_collar := genCollar_stellarEquivalent hD_ball
      (hfin.subset deletion_le) (finite_faces_simplexBoundary σ) Set.finite_empty
      hsub_collar hsbσ_D (bot_inf_eq D) hv_collar hu_collar hvu
    have hLHS_eq : deletion M σ ⊔ disjJoin (simplexBoundary σ) (disjJoin (point v) D) ⊔
          disjJoin ⊥ (disjJoin (point v) (ballBoundary D m)) =
        PreAbstractSimplicialComplex.stellarSubdivision M σ v := by
      rw [disjJoin_bot_left, stellarSubdivision_eq_deletion_sup_disjJoin hσ_M hvM,
        closedStar_inf_deletion_eq_disjJoin hσ_M,
        disjJoin_comm (point v) (disjJoin (simplexBoundary σ) D),
        disjJoin_assoc (simplexBoundary σ) D (point v), disjJoin_comm D (point v),
        sup_assoc, sup_eq_left.mpr ((disjJoin_mono le_rfl (ballBoundary_le D m)).trans
          (right_le_disjJoin (simplexBoundary σ) _))]
    have hRne : R.Nonempty := card_pos.mp (by omega)
    have hR_not_sdMu : R ∉ PreAbstractSimplicialComplex.stellarSubdivision M σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem huR]
      exact fun h ↦ hR_not_M h.1
    have hv_not_sdMu :
        ({v} : Finset κ) ∉ PreAbstractSimplicialComplex.stellarSubdivision M σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hvu.symm)]
      exact fun h ↦ hvM h.1
    have hσ_R_dis : simplex σ ⊓ simplex R = ⊥ :=
      inf_eq_bot_iff_forall_singleton.mpr fun x hxσ hxR ↦
        disjoint_left.mp hdis_σR (singleton_mem_simplex.mp hxσ) (singleton_mem_simplex.mp hxR)
    have hR_sbσu : simplex R ⊓ disjJoin (simplexBoundary σ) (point u) = ⊥ := by
      rw [inf_comm, disjJoin_inf_eq_bot_iff]
      exact ⟨eq_bot_iff.mpr ((inf_le_inf_right _ simplexBoundary_le_simplex).trans hσ_R_dis.le),
        point_inf_eq_bot_iff.mpr fun h ↦ huR (singleton_mem_simplex.mp h)⟩
    have hRHS_eq : deletion M σ ⊔
          disjJoin (simplexBoundary σ)
            (disjJoin (point u) D ⊔ disjJoin (simplex {u, v}) (ballBoundary D m)) ⊔
          disjJoin ⊥ (disjJoin (point v) (ballBoundary D m)) =
        PreAbstractSimplicialComplex.stellarSubdivision
          (PreAbstractSimplicialComplex.stellarSubdivision (M ⊔ simplex W) σ u) R v := by
      have habsorb : disjJoin (point v) (simplexBoundary R) ≤
          disjJoin (simplexBoundary σ)
            (disjJoin (point u) D ⊔ disjJoin (simplex {u, v}) (simplexBoundary R)) :=
        ((disjJoin_mono (simplex_singleton v ▸ simplex_mono (by simp)) le_rfl).trans
          le_sup_right).trans (right_le_disjJoin (simplexBoundary σ) _)
      have hW_join : simplex W = disjJoin (simplex σ) (simplex R) := by
        rw [disjJoin_simplex, hW_union]
      rw [disjJoin_bot_left, hbdryD_eq, sup_assoc, sup_eq_left.mpr habsorb,
        stellarSubdivision_sup, hW_join,
        stellarSubdivision_disjJoin_left hσ_R_dis hσne hσ_R_dis
          (fun h ↦ huR (singleton_mem_simplex.mp h)),
        stellarSubdivision_simplex_self hσne huσ,
        stellarSubdivision_sup,
        stellarSubdivision_eq_self_of_notMem hv_not_sdMu hRne hR_not_sdMu,
        stellarSubdivision_eq_deletion_sup_disjJoin hσ_M huM,
        closedStar_inf_deletion_eq_disjJoin hσ_M,
        ← disjJoin_assoc (point u) (simplexBoundary σ) D,
        disjJoin_comm (point u) (simplexBoundary σ),
        disjJoin_assoc (simplexBoundary σ) (point u) D,
        stellarSubdivision_disjJoin_right ((inf_comm _ _).trans hR_sbσu) hRne hR_sbσu
          (by rw [singleton_mem_disjJoin_iff, mem_point, singleton_inj]
              exact fun h ↦ h.elim
                (fun hsb ↦ hvσ ((mem_simplexBoundary.mp hsb).2.subset (mem_singleton_self v))) hvu),
        stellarSubdivision_simplex_self hRne hvR]
      simp only [disjJoin_sup_right, disjJoin_assoc,
        disjJoin_comm (simplexBoundary R) (point v),
        ← disjJoin_assoc (point u) (point v), disjJoin_point_point u v]
      ac_rfl
    have hR_mem_sdMWu :
        R ∈ PreAbstractSimplicialComplex.stellarSubdivision (M ⊔ simplex W) σ u := by
      refine (mem_stellarSubdivision_iff_of_notMem huR).mpr
        ⟨Or.inr (mem_simplex.mpr ⟨hRne, hRW⟩), fun hsub ↦ ?_⟩
      obtain ⟨x, hx⟩ := hσne
      exact disjoint_left.mp hdis_σR hx (hsub hx)
    have hv_not_sdMWu :
        ({v} : Finset κ) ∉ PreAbstractSimplicialComplex.stellarSubdivision (M ⊔ simplex W) σ u := by
      rw [mem_stellarSubdivision_iff_of_notMem (by simpa using hvu.symm)]
      exact fun h ↦ hv_not h.1
    exact (stellarEquivalent_stellarSubdivision hσ_M hvM).trans
      ((hLHS_eq ▸ hRHS_eq ▸ hse_collar).trans
        ((stellarEquivalent_stellarSubdivision hR_mem_sdMWu hv_not_sdMWu).symm.trans
          (stellarEquivalent_stellarSubdivision (Or.inl hσ_M) hu_not).symm))

/-- Ridge-level boundary update when shelling a `k`-simplex `simplex W` onto a combinatorial
`k`-manifold `M` along `⨆ x ∈ R, simplex (W.erase x)`. -/
theorem mem_pseudomanifoldBoundary_sup_simplex_iff {κ : Type*} [DecidableEq κ]
    {M : PreAbstractSimplicialComplex κ} {W R : Finset κ} {k : ℕ} {ρ : Finset κ}
    (hM : IsCombinatorialManifold M k) (hk : 1 ≤ k) (hW : W.card = k + 1)
    (hRW : R ⊆ W) (hR1 : 1 ≤ R.card) (_hRk : R.card ≤ k)
    (hinter : M ⊓ simplex W = ⨆ x ∈ R, simplex (W.erase x))
    (hbdry : M ⊓ simplex W ≤ M.pseudomanifoldBoundary k) (hρc : ρ.card = k) :
    ρ ∈ (M ⊔ simplex W).pseudomanifoldBoundary k ↔
      (ρ ∈ M.pseudomanifoldBoundary k ∧ ¬ ρ ⊆ W) ∨ (∃ u ∈ W \ R, ρ = W.erase u) := by
  have hR_not_M : R ∉ M := by
    intro hRM
    have hRW_mem : R ∈ M ⊓ simplex W :=
      mem_inf.mpr ⟨hRM, mem_simplex.mpr ⟨card_pos.mp hR1, hRW⟩⟩
    rw [hinter, mem_biSup_ms] at hRW_mem
    obtain ⟨x, hxR, hx_er⟩ := hRW_mem
    exact notMem_erase x W ((mem_simplex.mp hx_er).2 hxR)
  have hsubW : M ⊓ simplex W ≤ (simplex W).pseudomanifoldBoundary k := by
    rw [hinter, pseudomanifoldBoundary_simplex hk hW]
    intro σ hσ
    obtain ⟨x, hxR, hx_er⟩ := (mem_biSup_faces_ms R _).mp hσ
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hx_er
    refine mem_simplexBoundary.mpr ⟨hne, Finset.ssubset_iff_subset_ne.mpr
      ⟨hsub.trans (erase_subset x W), fun hEq ↦ ?_⟩⟩
    have hxσ : x ∈ σ := hEq.symm ▸ hRW hxR
    exact notMem_erase x W (hsub hxσ)
  rw [mem_pseudomanifoldBoundary_sup_of_card_eq hk
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.isWeakPseudomanifold hM)
      (isPseudomanifold_simplex hW).isWeakPseudomanifold hbdry hsubW hρc,
    pseudomanifoldBoundary_simplex hk hW]
  have hρne : ρ.Nonempty := card_pos.mp (by omega)
  rw [mem_simplex, and_iff_right hρne]
  refine or_congr_right ⟨fun ⟨hρsb, hρnM⟩ ↦ ?_, fun ⟨u, hu, hρ_eq⟩ ↦ ?_⟩
  · have hρW : ρ ⊆ W := (mem_simplexBoundary.mp hρsb).2.subset
    have hsdiff_c : (W \ ρ).card = 1 := by
      rw [card_sdiff_of_subset hρW, hW, hρc]
      omega
    obtain ⟨u, hu_sdiff⟩ := card_eq_one.mp hsdiff_c
    have hu_mem : u ∈ W \ ρ := hu_sdiff ▸ mem_singleton_self u
    have hρ_eq : ρ = W.erase u := by
      ext y
      simp only [mem_erase]
      refine ⟨fun hy ↦ ⟨fun e ↦ (mem_sdiff.mp hu_mem).2 (e ▸ hy), hρW hy⟩, fun ⟨hyu, hyW⟩ ↦ ?_⟩
      by_contra hny
      have hy_in : y ∈ ({u} : Finset κ) := hu_sdiff ▸ mem_sdiff.mpr ⟨hyW, hny⟩
      exact hyu (mem_singleton.mp hy_in)
    have hu_not_R : u ∉ R := fun huR ↦ hρnM ((mem_inf.mp (by
      rw [hinter, mem_biSup_ms]
      exact ⟨u, huR, hρ_eq ▸ self_mem_simplex.mpr hρne⟩ : ρ ∈ M ⊓ simplex W)).1)
    exact ⟨u, mem_sdiff.mpr ⟨(mem_sdiff.mp hu_mem).1, hu_not_R⟩, hρ_eq⟩
  · subst hρ_eq
    have huW : u ∈ W := (mem_sdiff.mp hu).1
    have huR : u ∉ R := (mem_sdiff.mp hu).2
    refine ⟨mem_simplexBoundary.mpr ⟨hρne, erase_ssubset huW⟩, fun hM_er ↦ hR_not_M ?_⟩
    exact (M.isRelLowerSet_faces hM_er).2 (subset_erase.mpr ⟨hRW, huR⟩) (card_pos.mp hR1)

/-- Internal disjoint join distributes on the left over nonempty finite suprema. -/
theorem disjJoin_biSup_left {κ α : Type*} [DecidableEq κ]
    (S : Finset α) (P : α → PreAbstractSimplicialComplex κ)
    (L : PreAbstractSimplicialComplex κ) (hne : S.Nonempty) :
    disjJoin (⨆ x ∈ S, P x) L = ⨆ x ∈ S, disjJoin (P x) L := by
  refine SetLike.ext fun ω ↦ ?_
  simp only [mem_disjJoin_iff, mem_biSup_ms]
  constructor
  · rintro (⟨x, hx, hP⟩ | hL | ⟨α₁, ⟨x, hx, hα⟩, β₁, hβ, rfl⟩)
    · exact ⟨x, hx, Or.inl hP⟩
    · obtain ⟨x₀, hx₀⟩ := hne
      exact ⟨x₀, hx₀, Or.inr (Or.inl hL)⟩
    · exact ⟨x, hx, Or.inr (Or.inr ⟨α₁, hα, β₁, hβ, rfl⟩)⟩
  · rintro ⟨x, hx, hP | hL | ⟨α₁, hα, β₁, hβ, rfl⟩⟩
    · exact Or.inl ⟨x, hx, hP⟩
    · exact Or.inr (Or.inl hL)
    · exact Or.inr (Or.inr ⟨α₁, ⟨x, hx, hα⟩, β₁, hβ, rfl⟩)

/-- Stellar subdivision distributes over finite indexed suprema. -/
theorem stellarSubdivision_biSup {κ α : Type*} [DecidableEq κ]
    (S : Finset α) (P : α → PreAbstractSimplicialComplex κ) (σ : Finset κ) (v : κ) :
    stellarSubdivision (⨆ x ∈ S, P x) σ v = ⨆ x ∈ S, stellarSubdivision (P x) σ v := by
  refine SetLike.ext fun τ ↦ ?_
  simp only [mem_biSup_ms, mem_stellarSubdivision_iff]
  exact ⟨fun h ↦ h.elim (fun ⟨hv, ⟨x, hx, hP⟩, hs⟩ ↦ ⟨x, hx, Or.inl ⟨hv, hP, hs⟩⟩)
      (fun ⟨hv, hs, ⟨x, hx, hP⟩⟩ ↦ ⟨x, hx, Or.inr ⟨hv, hs, hP⟩⟩),
    fun ⟨x, hx, h⟩ ↦ h.elim (fun ⟨hv, hP, hs⟩ ↦ Or.inl ⟨hv, ⟨x, hx, hP⟩, hs⟩)
      (fun ⟨hv, hs, hP⟩ ↦ Or.inr ⟨hv, hs, ⟨x, hx, hP⟩⟩)⟩

/-- For `2 ≤ W.card`, `simplexBoundary W` is the supremum of all codimension-`1` facets
`simplex (W.erase u)` (`u ∈ W`). -/
theorem simplexBoundary_eq_biSup_erase {κ : Type*} [DecidableEq κ]
    {W : Finset κ} (hW : 2 ≤ W.card) :
    simplexBoundary W = ⨆ u ∈ W, simplex (W.erase u) := by
  have _ := hW
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_simplexBoundary, mem_biSup_ms]
  constructor
  · rintro ⟨hne, hss⟩
    obtain ⟨u, hu⟩ := sdiff_nonempty.mpr (fun hsub ↦ hss.ne (Subset.antisymm hss.subset hsub))
    exact ⟨u, (mem_sdiff.mp hu).1,
      mem_simplex.mpr ⟨hne, subset_erase.mpr ⟨hss.subset, (mem_sdiff.mp hu).2⟩⟩⟩
  · rintro ⟨u, huW, hσ⟩
    obtain ⟨hne, hsub⟩ := mem_simplex.mp hσ
    refine ⟨hne, Finset.ssubset_iff_subset_ne.mpr ⟨hsub.trans (erase_subset u W), ?_⟩⟩
    intro hEq
    exact notMem_erase u W (hsub (hEq ▸ huW))

/-- Any top-cardinality face `ρ` (`ρ.card = A.card + d`) of `disjJoin (simplex A) L` (where all
faces of `L` have cardinality `≤ d`) contains `A`. -/
theorem subset_of_mem_disjJoin_simplex {κ : Type*} [DecidableEq κ]
    {A ρ : Finset κ} {L : PreAbstractSimplicialComplex κ} {d : ℕ}
    (hmem : ρ ∈ disjJoin (simplex A) L) (hρc : ρ.card = A.card + d)
    (hL : ∀ β ∈ L, β.card ≤ d) : A ⊆ ρ := by
  rcases mem_disjJoin_iff.mp hmem with h1 | h2 | ⟨α, hα, β, hβ, rfl⟩
  · have hsub := (mem_simplex.mp h1).2
    have hle := card_le_card hsub
    exact eq_of_subset_of_card_le hsub (by omega) ▸ Subset.rfl
  · have hle := hL ρ h2
    have hA0 : A.card = 0 := by omega
    rw [card_eq_zero.mp hA0]
    exact empty_subset ρ
  · have hα_sub := (mem_simplex.mp hα).2
    have hαc := card_le_card hα_sub
    have hβc := hL β hβ
    have hsum := card_union_le α β
    have hα_eq : α = A := eq_of_subset_of_card_le hα_sub (by omega)
    exact hα_eq ▸ subset_union_left

/-- Ridge-level boundary update when attaching a spherical pillow `disjJoin (simplex W₀) S` onto a
combinatorial `k`-manifold `M` along `disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S`. -/
theorem mem_pseudomanifoldBoundary_sup_disjJoin_sphere_iff {κ : Type*} [DecidableEq κ]
    {M S : PreAbstractSimplicialComplex κ} {W₀ R₀ : Finset κ} {m' k : ℕ} {ρ : Finset κ}
    (hS : IsCombinatorialSphere S m') (hM : M.IsCombinatorialManifold k)
    (hRW : R₀ ⊆ W₀) (hR1 : 1 ≤ R₀.card) (hRW_lt : R₀.card + 1 ≤ W₀.card)
    (hk : W₀.card + m' = k) (hdis : simplex W₀ ⊓ S = ⊥) (hR_not : R₀ ∉ M)
    (hinter : M ⊓ disjJoin (simplex W₀) S = disjJoin (⨆ v ∈ R₀, simplex (W₀.erase v)) S)
    (hbdry : M ⊓ disjJoin (simplex W₀) S ≤ M.pseudomanifoldBoundary k) (hρc : ρ.card = k) :
    ρ ∈ (M ⊔ disjJoin (simplex W₀) S).pseudomanifoldBoundary k ↔
      (ρ ∈ M.pseudomanifoldBoundary k ∧ ρ ∉ disjJoin (simplex W₀) S) ∨
      (∃ u ∈ W₀ \ R₀, ρ ∈ disjJoin (simplex (W₀.erase u)) S) := by
  have hW2 : 2 ≤ W₀.card := by omega
  have hk1 : 1 ≤ k := by omega
  have hP_ball : IsCombinatorialBall (disjJoin (simplex W₀) S) k := by
    rw [disjJoin_comm]
    have hdim : m' + (W₀.card - 1) + 1 = k := by omega
    exact hdim ▸ hS.disjJoin_ball_of_inf_eq_bot ((inf_comm _ _).trans hdis)
      (isCombinatorialBall_simplex (by omega))
  have hP_bdry : (disjJoin (simplex W₀) S).pseudomanifoldBoundary k =
      disjJoin (simplexBoundary W₀) S :=
    pseudomanifoldBoundary_disjJoin_simplex_sphere (by omega) hS hdis hk
  have hsubP : M ⊓ disjJoin (simplex W₀) S ≤
      (disjJoin (simplex W₀) S).pseudomanifoldBoundary k := by
    rw [hinter, hP_bdry, simplexBoundary_eq_biSup_erase hW2]
    refine disjJoin_mono (fun σ hσ ↦ ?_) le_rfl
    obtain ⟨v, hvR, hv_er⟩ := (mem_biSup_faces_ms R₀ _).mp hσ
    exact (mem_biSup_ms W₀ _).mpr ⟨v, hRW hvR, hv_er⟩
  rw [mem_pseudomanifoldBoundary_sup_of_card_eq hk1
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialManifold.isWeakPseudomanifold hM)
      (PaperLib.PreAbstractSimplicialComplex.IsCombinatorialBall.isWeakPseudomanifold hP_ball)
      hbdry hsubP hρc, hP_bdry,
    simplexBoundary_eq_biSup_erase hW2,
    disjJoin_biSup_left W₀ (fun u ↦ simplex (W₀.erase u)) S (card_pos.mp (by omega))]
  refine or_congr_right ⟨fun ⟨hmem, hnM⟩ ↦ ?_, fun ⟨u, hu, hρu⟩ ↦ ?_⟩
  · obtain ⟨u, huW, hρu⟩ := (mem_biSup_ms W₀ _).mp hmem
    have huR : u ∉ R₀ := fun hu_in ↦ hnM ((mem_inf.mp (by
      rw [hinter, disjJoin_biSup_left R₀ _ S (card_pos.mp hR1), mem_biSup_ms]
      exact ⟨u, hu_in, hρu⟩ : ρ ∈ M ⊓ disjJoin (simplex W₀) S)).1)
    exact ⟨u, mem_sdiff.mpr ⟨huW, huR⟩, hρu⟩
  · have huW : u ∈ W₀ := (mem_sdiff.mp hu).1
    have huR : u ∉ R₀ := (mem_sdiff.mp hu).2
    refine ⟨(mem_biSup_ms W₀ _).mpr ⟨u, huW, hρu⟩, fun hρM ↦ hR_not ?_⟩
    have hρ_cont : W₀.erase u ⊆ ρ := subset_of_mem_disjJoin_simplex hρu (by
      rw [hρc, card_erase_of_mem huW]
      omega) (fun _ hβ ↦ hS.isPure.card_le hβ)
    exact (M.isRelLowerSet_faces hρM).2 ((subset_erase.mpr ⟨hRW, huR⟩).trans hρ_cont)
      (card_pos.mp hR1)

/-- Concrete `[Nontrivial]` witness on `Fin 4`: coning the `1`-sphere `simplexBoundary {0, 1, 2}` at
`3 : Fin 4` yields a combinatorial `2`-ball whose `2`-dimensional pseudomanifold boundary is
`simplexBoundary {0, 1, 2}`. -/
theorem manifoldSimplex_fin_four_witness :
    IsCombinatorialBall
        (disjJoin (point (3 : Fin 4)) (simplexBoundary {0, 1, 2})) 2 ∧
      (disjJoin (point (3 : Fin 4)) (simplexBoundary {0, 1, 2})).pseudomanifoldBoundary 2 =
        simplexBoundary {0, 1, 2} := by
  have hS : IsCombinatorialSphere (simplexBoundary ({0, 1, 2} : Finset (Fin 4))) 1 :=
    isCombinatorialSphere_simplexBoundary (by decide)
  have hv : ({3} : Finset (Fin 4)) ∉ simplexBoundary ({0, 1, 2} : Finset (Fin 4)) := by
    intro h
    have hsub := (mem_simplexBoundary.mp h).2.subset (mem_singleton_self (3 : Fin 4))
    exact absurd hsub (by decide)
  exact ⟨hS.disjJoin_point hv, hS.pseudomanifoldBoundary_disjJoin_point hv⟩

end BoundaryAndSimplexShelling

end PreAbstractSimplicialComplex
