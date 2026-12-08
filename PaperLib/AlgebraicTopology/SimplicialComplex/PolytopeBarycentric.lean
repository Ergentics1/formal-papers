module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import PaperLib.AlgebraicTopology.SimplicialComplex.PolytopeFaceGeometry
public import PaperLib.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Basic

import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Normed.Module.Convex
import PaperLib.AlgebraicTopology.SimplicialComplex.CombinatorialSphere
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.ManifoldSimplex
import PaperLib.AlgebraicTopology.SimplicialComplex.FewVertexSphere.StellarGluing
import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Pure
import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
import TauCeti.Analysis.Convex.Polyhedron.Face

/-!
# Bruggesser--Mani Combinatorial Ball and Sphere Theorem for Polytopes

This module proves that the face order complex (barycentric subdivision) of any nonempty compact
convex polyhedron `P` of affine dimension `k` in a finite-dimensional real normed space `E` is a
combinatorial `k`-ball, and when `1 ≤ k` its proper face order complex is a combinatorial
`(k - 1)`-sphere equal to the `k`-dimensional pseudomanifold boundary.

The proof follows the Bruggesser--Mani line-shelling induction on dimension `k`, formulated
uniformly over arbitrary finite-dimensional real normed spaces via subspace-translate transport
and irredundant half-space presentations from `PolytopeFaceGeometry`.

## Main Results

- `PaperLib.isCombinatorialBall_faceOrderComplex_polytopeFaces`
- `PaperLib.isCombinatorialSphere_faceOrderComplex_polytopeProperFaces`
- `PaperLib.pseudomanifoldBoundary_faceOrderComplex_polytopeFaces`

## References

- H. Bruggesser and P. Mani, *Shellable decompositions of cells and spheres*, Math. Scand. 29
  (1971), 197--205.
- C. P. Rourke and B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Springer, 1972.
-/

open Finset Set Topology TauCeti PreAbstractSimplicialComplex
open PaperLib.PreAbstractSimplicialComplex

namespace PaperLib

section Helpers

/-- Visible subcomplex of `P` from `q`: the face order complex of the union of all facets `F_i`
with `0 < π.g i q`. -/
private def visibleComplex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} (π : IrredundantPresentation P) (q : E) :
    PreAbstractSimplicialComplex (Set E) :=
  faceOrderComplex (⋃ i ∈ {i : π.ι | 0 < π.g i q}, polytopeFaces (π.facet i))

/-- Boundary-ridge characterization for any union of facets `B_S` of a full-dimensional polytope
`P` of dimension `k ≥ 2`, given that each facet's face order complex is a combinatorial
`(k - 1)`-ball with boundary `faceOrderComplex (polytopeProperFaces (π.facet i))`. -/
private lemma isBoundaryRidge_facetUnion_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (π : IrredundantPresentation P) (hk : 2 ≤ Module.finrank ℝ E)
    (hfacet_bdry : ∀ i : π.ι,
      (faceOrderComplex (polytopeFaces (π.facet i))).pseudomanifoldBoundary
        (Module.finrank ℝ E - 1) = faceOrderComplex (polytopeProperFaces (π.facet i)))
    (S : Set π.ι) {ρ : Finset (Set E)} :
    (faceOrderComplex (⋃ i ∈ S, polytopeFaces (π.facet i))).IsBoundaryRidge
        (Module.finrank ℝ E - 1) ρ ↔
      ρ ∈ faceOrderComplex (polytopeProperFaces P) ∧
      ρ.card = Module.finrank ℝ E - 1 ∧
      ∃ R ∈ ρ, (∀ A ∈ ρ, A ⊆ R) ∧
        Module.finrank ℝ (affineSpan ℝ R).direction + 2 = Module.finrank ℝ E ∧
        ∃! i : π.ι, i ∈ S ∧ R ⊆ π.facet i := by
  classical
  set d : ℕ := Module.finrank ℝ E - 1
  set B : PreAbstractSimplicialComplex (Set E) :=
    faceOrderComplex (⋃ i ∈ S, polytopeFaces (π.facet i))
  have hfacet_dim : ∀ i : π.ι, Module.finrank ℝ (affineSpan ℝ (π.facet i)).direction = d :=
    fun i ↦ by have := π.finrank_direction_facet i; omega
  rw [isBoundaryRidge_iff_existsUnique, isRidge_iff]
  constructor
  · rintro ⟨⟨hρB, hρcard⟩, σ₀, hσ₀inc, hσ₀uniq⟩
    obtain ⟨M, hMρ, hMmax⟩ := exists_max_of_mem_faceOrderComplex hρB
    obtain ⟨i₀, hi₀S, hρFi₀⟩ := (mem_faceOrderComplex_biUnion_facets_iff π S).mp hρB
    have hMnotfacet : ∀ i : π.ι, M ≠ π.facet i := by
      intro i hMi
      have hiS : i ∈ S := by
        have hMsub : π.facet i ⊆ π.facet i₀ := hMi ▸ (hρFi₀.2.1 hMρ).1.subset
        have hEq : π.facet i = π.facet i₀ := by
          by_contra hne
          have hlt := finrank_direction_lt_of_isExposed_ssubset (π.facet_isConvexPolyhedron i₀)
            (isExposed_of_subset_of_isExposed (π.facet_mem_polytopeProperFaces i).1 hMsub
              (π.facet_mem_polytopeProperFaces i₀).1.subset)
            (π.facet_mem_polytopeProperFaces i).2.1 hne
          rw [hfacet_dim i, hfacet_dim i₀] at hlt
          exact lt_irrefl _ hlt
        exact (π.facet_injective hEq) ▸ hi₀S
      have hρFi : ρ ∈ faceOrderComplex (polytopeFaces (π.facet i)) := by
        refine ⟨hρB.1, fun A hA ↦ ?_, hρB.2.2⟩
        have hAP : A ∈ polytopeFaces P :=
          ((mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
            ⟨(π.facet_mem_polytopeProperFaces i₀).1,
              (π.facet_mem_polytopeProperFaces i₀).2.1⟩).mp (hρFi₀.2.1 hA)).1
        exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
          ⟨(π.facet_mem_polytopeProperFaces i).1,
            (π.facet_mem_polytopeProperFaces i).2.1⟩).mpr ⟨hAP, hMi ▸ hMmax A hA⟩
      have hinc_eq : (faceOrderComplex (polytopeFaces (π.facet i))).incidentFacets d ρ =
          B.incidentFacets d ρ := by
        ext τ
        simp only [mem_incidentFacets_iff]
        refine and_congr_left fun ⟨hρτ, _⟩ ↦ ⟨fun hτ ↦
          faceOrderComplex_mono (Set.subset_biUnion_of_mem hiS) hτ, fun hτB ↦ ?_⟩
        obtain ⟨j, -, hτFj⟩ := (mem_faceOrderComplex_biUnion_facets_iff π S).mp hτB
        have hMsub : π.facet i ⊆ π.facet j := hMi ▸ (hτFj.2.1 (hρτ hMρ)).1.subset
        have hEq : π.facet i = π.facet j := by
          by_contra hne
          have hlt := finrank_direction_lt_of_isExposed_ssubset (π.facet_isConvexPolyhedron j)
            (isExposed_of_subset_of_isExposed (π.facet_mem_polytopeProperFaces i).1 hMsub
              (π.facet_mem_polytopeProperFaces j).1.subset)
            (π.facet_mem_polytopeProperFaces i).2.1 hne
          rw [hfacet_dim i, hfacet_dim j] at hlt
          exact lt_irrefl _ hlt
        rwa [hEq]
      have hbr_Fi : (faceOrderComplex (polytopeFaces (π.facet i))).IsBoundaryRidge d ρ := by
        rw [isBoundaryRidge_iff_existsUnique, isRidge_iff]
        exact ⟨⟨hρFi, hρcard⟩, σ₀, hinc_eq.symm ▸ hσ₀inc, fun τ hτ ↦ hσ₀uniq τ (hinc_eq ▸ hτ)⟩
      have hρ_bdry : ρ ∈ (faceOrderComplex (polytopeFaces (π.facet i))).pseudomanifoldBoundary d :=
        mem_pseudomanifoldBoundary_iff.mpr ⟨hρB.1, ρ, hbr_Fi, Finset.Subset.rfl⟩
      rw [hfacet_bdry i] at hρ_bdry
      exact (hρ_bdry.2.1 hMρ).2.2 hMi
    have hMproper : M ∈ polytopeProperFaces (π.facet i₀) :=
      ⟨(hρFi₀.2.1 hMρ).1, (hρFi₀.2.1 hMρ).2, hMnotfacet i₀⟩
    have hMlt : Module.finrank ℝ (affineSpan ℝ M).direction < d := by
      rw [← hfacet_dim i₀]
      exact finrank_direction_lt_of_isExposed_ssubset (π.facet_isConvexPolyhedron i₀)
        hMproper.1 hMproper.2.1 hMproper.2.2
    have hMpoly : IsConvexPolyhedron M :=
      hMproper.1.isExtreme.isConvexPolyhedron (π.facet_isConvexPolyhedron i₀)
        (hMproper.1.convex (π.facet_isConvexPolyhedron i₀).convex)
    have hρM : ρ ∈ faceOrderComplex (polytopeFaces M) := by
      refine ⟨hρB.1, fun A hA ↦ ?_, hρB.2.2⟩
      exact (mem_polytopeFaces_of_mem_polytopeFaces_iff (π.facet_isConvexPolyhedron i₀)
        ⟨hMproper.1, hMproper.2.1⟩).mpr ⟨hρFi₀.2.1 hA, hMmax A hA⟩
    have hMge := chain_card_le_finrank_add_one hMpoly hρM
    have hMdim : Module.finrank ℝ (affineSpan ℝ M).direction + 2 = Module.finrank ℝ E := by omega
    have hρproper : ρ ∈ faceOrderComplex (polytopeProperFaces P) := by
      rw [← biUnion_polytopeFaces_facets_eq_proper π]
      exact faceOrderComplex_mono (fun F hF ↦ by
        obtain ⟨i, -, hi⟩ := Set.mem_iUnion₂.mp hF
        exact Set.mem_iUnion.mpr ⟨i, hi⟩) hρB
    refine ⟨hρproper, hρcard, M, hMρ, hMmax, hMdim, i₀, ⟨hi₀S, hMproper.1.subset⟩, ?_⟩
    intro i ⟨hiS, hMsubi⟩
    have hmk_inc : ∀ j ∈ S, M ⊆ π.facet j →
        insert (π.facet j) ρ ∈ B.incidentFacets d ρ := fun j hjS hMsubj ↦ by
      rw [mem_incidentFacets_iff]
      have hnotmem : π.facet j ∉ ρ := fun hmem ↦ by
        have hle := hMmax (π.facet j) hmem
        exact hMnotfacet j (Subset.antisymm hMsubj hle)
      have hcard_ins : (insert (π.facet j) ρ).card = d + 1 := by
        rw [Finset.card_insert_of_notMem hnotmem, hρcard]
      refine ⟨?_, Finset.subset_insert _ _, hcard_ins⟩
      refine (mem_faceOrderComplex_biUnion_facets_iff π S).mpr ⟨j, hjS, ?_⟩
      refine ⟨Finset.insert_nonempty _ _, fun A hA ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hAρ
        · exact polytopeFaces_self_mem (π.facet_mem_polytopeProperFaces j).2.1
        · have hAP : A ∈ polytopeFaces P :=
            ⟨(hρproper.2.1 hAρ).1, (hρproper.2.1 hAρ).2.1⟩
          exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
            ⟨(π.facet_mem_polytopeProperFaces j).1,
              (π.facet_mem_polytopeProperFaces j).2.1⟩).mpr ⟨hAP, (hMmax A hAρ).trans hMsubj⟩
      · intro A hA B' hB' hne
        rcases Finset.mem_insert.mp hA with rfl | hAρ
        · rcases Finset.mem_insert.mp hB' with rfl | hB'ρ
          · exact (hne rfl).elim
          · exact Or.inr ((hMmax B' hB'ρ).trans hMsubj)
        · rcases Finset.mem_insert.mp hB' with rfl | hB'ρ
          · exact Or.inl ((hMmax A hAρ).trans hMsubj)
          · exact hρB.2.2 hAρ hB'ρ hne
    have h1 := hσ₀uniq (insert (π.facet i) ρ) (hmk_inc i hiS hMsubi)
    have h2 := hσ₀uniq (insert (π.facet i₀) ρ) (hmk_inc i₀ hi₀S hMproper.1.subset)
    have heq_ins : insert (π.facet i) ρ = insert (π.facet i₀) ρ := h1.trans h2.symm
    have hmem_i : π.facet i ∈ insert (π.facet i₀) ρ := heq_ins ▸ Finset.mem_insert_self _ _
    rcases Finset.mem_insert.mp hmem_i with hFeq | hFρ
    · exact π.facet_injective hFeq
    · exact (hMnotfacet i (Subset.antisymm hMsubi (hMmax _ hFρ))).elim
  · rintro ⟨hρproper, hρcard, R, hRρ, hRmax, hRdim, i₀, ⟨hi₀S, hRi₀⟩, hi₀uniq⟩
    have hRnot_facet : ∀ j : π.ι, R ≠ π.facet j := fun j hEq ↦ by
      have := hfacet_dim j
      rw [hEq] at hRdim
      omega
    have hρFi₀ : ρ ∈ faceOrderComplex (polytopeFaces (π.facet i₀)) := by
      refine ⟨hρproper.1, fun A hA ↦ ?_, hρproper.2.2⟩
      exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
        ⟨(π.facet_mem_polytopeProperFaces i₀).1,
          (π.facet_mem_polytopeProperFaces i₀).2.1⟩).mpr
        ⟨⟨(hρproper.2.1 hA).1, (hρproper.2.1 hA).2.1⟩, (hRmax A hA).trans hRi₀⟩
    have hρB : ρ ∈ B := (mem_faceOrderComplex_biUnion_facets_iff π S).mpr ⟨i₀, hi₀S, hρFi₀⟩
    have hnotmem : π.facet i₀ ∉ ρ := fun hmem ↦
      hRnot_facet i₀ (Subset.antisymm hRi₀ (hRmax _ hmem))
    refine ⟨⟨hρB, hρcard⟩, insert (π.facet i₀) ρ, ?_, ?_⟩
    · dsimp only
      rw [mem_incidentFacets_iff]
      refine ⟨(mem_faceOrderComplex_biUnion_facets_iff π S).mpr ⟨i₀, hi₀S, ?_⟩,
        Finset.subset_insert _ _, by rw [Finset.card_insert_of_notMem hnotmem, hρcard]⟩
      refine ⟨Finset.insert_nonempty _ _, fun A hA ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.mp hA with rfl | hAρ
        · exact polytopeFaces_self_mem (π.facet_mem_polytopeProperFaces i₀).2.1
        · exact hρFi₀.2.1 hAρ
      · intro A hA B' hB' hne
        rcases Finset.mem_insert.mp hA with rfl | hAρ
        · rcases Finset.mem_insert.mp hB' with rfl | hB'ρ
          · exact (hne rfl).elim
          · exact Or.inr ((hRmax B' hB'ρ).trans hRi₀)
        · rcases Finset.mem_insert.mp hB' with rfl | hB'ρ
          · exact Or.inl ((hRmax A hAρ).trans hRi₀)
          · exact hρB.2.2 hAρ hB'ρ hne
    · intro τ hτinc
      obtain ⟨hτB, hρτ, hτcard⟩ := mem_incidentFacets_iff.mp hτinc
      obtain ⟨j, hjS, hτFj⟩ := (mem_faceOrderComplex_biUnion_facets_iff π S).mp hτB
      have hFj_in : π.facet j ∈ τ :=
        max_eq_of_chain_card_eq (π.facet_isConvexPolyhedron j) hτFj
          (by rw [hfacet_dim j]; exact hτcard)
      have hRsubj : R ⊆ π.facet j := (hτFj.2.1 (hρτ hRρ)).1.subset
      have hjeq : j = i₀ := hi₀uniq j ⟨hjS, hRsubj⟩
      rw [hjeq] at hFj_in
      have hsub : insert (π.facet i₀) ρ ⊆ τ := Finset.insert_subset_iff.mpr ⟨hFj_in, hρτ⟩
      exact (Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_insert_of_notMem hnotmem, hρcard, hτcard])).symm

/-- For `finrank E = 1`, any compact full-dimensional polytope `P ⊆ E` has exact count 2 facets,
whose linear functionals are negative scalar multiples of one another. -/
private lemma card_facets_eq_two_of_finrank_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {P : Set E} (π : IrredundantPresentation P)
    (hPcpt : IsCompact P) (hdim : Module.finrank ℝ E = 1) :
    ∃ i₁ i₂ : π.ι, i₁ ≠ i₂ ∧ (∀ i : π.ι, i = i₁ ∨ i = i₂) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : E, π.g i₁ x + c * π.g i₂ x =
        π.g i₁ π.interiorPt + c * π.g i₂ π.interiorPt := by
  obtain ⟨v₀, hv₀⟩ := exists_nonzero_of_finrank_pos (by omega : 0 < Module.finrank ℝ E)
  have hspan_v₀ : ∀ x : E, ∃ r : ℝ, x = r • v₀ := fun x ↦ by
    have hsp : Submodule.span ℝ {v₀} = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_singleton hv₀, hdim]
    have hx : x ∈ Submodule.span ℝ {v₀} := hsp.symm ▸ Submodule.mem_top
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hx
    exact ⟨r, hr.symm⟩
  have hlin_ne : ∀ i : π.ι, (π.g i).linear v₀ ≠ 0 := fun i h0 ↦ by
    obtain ⟨z, hz, -⟩ := π.exists_strict_facet_pt i
    obtain ⟨r, hr⟩ := hspan_v₀ (π.interiorPt - z)
    have h1 := (π.g i).toAffineMap.linear_apply_vsub π.interiorPt z
    rw [vsub_eq_sub, vsub_eq_sub, hr, map_smul, h0, smul_zero] at h1
    change (0 : ℝ) = π.g i π.interiorPt - π.g i z at h1
    rw [hz.2, sub_zero] at h1
    linarith [π.interior_strict i]
  have hno_same_sign : ∀ i j : π.ι, i ≠ j →
      (π.g i).linear v₀ * (π.g j).linear v₀ < 0 := by
    intro i j hij
    refine lt_of_le_of_ne (not_lt.mp fun hpos ↦ ?_) (mul_ne_zero (hlin_ne i) (hlin_ne j))
    let c : ℝ := (π.g i).linear v₀ / (π.g j).linear v₀
    have hcpos : 0 < c := by
      rcases lt_or_gt_of_ne (hlin_ne j) with hj | hj
      · have hi : (π.g i).linear v₀ < 0 := by nlinarith
        exact div_pos_of_neg_of_neg hi hj
      · have hi : 0 < (π.g i).linear v₀ := by nlinarith
        exact div_pos hi hj
    have hconst : ∀ x : E, π.g i x - c * π.g j x =
        π.g i π.interiorPt - c * π.g j π.interiorPt := fun x ↦ by
      obtain ⟨r, hr⟩ := hspan_v₀ (x - π.interiorPt)
      have hi1 := (π.g i).toAffineMap.linear_apply_vsub x π.interiorPt
      have hj1 := (π.g j).toAffineMap.linear_apply_vsub x π.interiorPt
      rw [vsub_eq_sub, vsub_eq_sub, hr, map_smul, smul_eq_mul] at hi1 hj1
      change r * (π.g i).linear v₀ = π.g i x - π.g i π.interiorPt at hi1
      change r * (π.g j).linear v₀ = π.g j x - π.g j π.interiorPt at hj1
      have hmul : c * (π.g j).linear v₀ = (π.g i).linear v₀ :=
        div_mul_cancel₀ _ (hlin_ne j)
      have hzero : r * (π.g i).linear v₀ - c * (r * (π.g j).linear v₀) = 0 := by
        calc
          r * (π.g i).linear v₀ - c * (r * (π.g j).linear v₀)
              = r * ((π.g i).linear v₀ - c * (π.g j).linear v₀) := by ring
          _ = 0 := by rw [hmul, sub_self, mul_zero]
      rw [hi1, hj1] at hzero
      linarith
    set K : ℝ := π.g i π.interiorPt - c * π.g j π.interiorPt
    rcases le_or_gt K 0 with hK | hK
    · obtain ⟨y, hy_le, hy_pos⟩ := π.irredundant i
      have hyj : π.g j y ≤ 0 := hy_le j hij.symm
      have heq := hconst y
      have : c * π.g j y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcpos.le hyj
      linarith
    · obtain ⟨y, hy_le, hy_pos⟩ := π.irredundant j
      have hyi : π.g i y ≤ 0 := hy_le i hij
      have heq := hconst y
      have : 0 < c * π.g j y := mul_pos hcpos hy_pos
      linarith
  obtain ⟨R, hR⟩ := hPcpt.isBounded.subset_closedBall π.interiorPt
  have hex_pos : ∃ i : π.ι, 0 < (π.g i).linear v₀ := by
    by_contra h
    push Not at h
    let t : ℝ := (R + 1) / ‖v₀‖
    have htpos : 0 < t := div_pos (by
      have h0 : 0 ≤ R := by
        have hpP : π.interiorPt ∈ P := π.mem_P_iff.mpr fun i ↦ (π.interior_strict i).le
        have := Metric.mem_closedBall.mp (hR hpP)
        simpa using this
      linarith) (norm_pos_iff.mpr hv₀)
    have hmem : π.interiorPt + t • v₀ ∈ P := π.mem_P_iff.mpr fun i ↦ by
      have h1 := (π.g i).toAffineMap.linear_apply_vsub (π.interiorPt + t • v₀) π.interiorPt
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at h1
      change t * (π.g i).linear v₀ = π.g i (π.interiorPt + t • v₀) - π.g i π.interiorPt at h1
      have hle : t * (π.g i).linear v₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos htpos.le (h i)
      linarith [π.interior_strict i]
    have hdist := Metric.mem_closedBall.mp (hR hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le,
      div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)] at hdist
    linarith
  have hex_neg : ∃ i : π.ι, (π.g i).linear v₀ < 0 := by
    by_contra h
    push Not at h
    let t : ℝ := (R + 1) / ‖v₀‖
    have htpos : 0 < t := div_pos (by
      have h0 : 0 ≤ R := by
        have hpP : π.interiorPt ∈ P := π.mem_P_iff.mpr fun i ↦ (π.interior_strict i).le
        have := Metric.mem_closedBall.mp (hR hpP)
        simpa using this
      linarith) (norm_pos_iff.mpr hv₀)
    have hmem : π.interiorPt + (-t) • v₀ ∈ P := π.mem_P_iff.mpr fun i ↦ by
      have h1 := (π.g i).toAffineMap.linear_apply_vsub (π.interiorPt + (-t) • v₀) π.interiorPt
      rw [vsub_eq_sub, vsub_eq_sub, add_sub_cancel_left, map_smul, smul_eq_mul] at h1
      change (-t) * (π.g i).linear v₀ =
        π.g i (π.interiorPt + (-t) • v₀) - π.g i π.interiorPt at h1
      have hle : (-t) * (π.g i).linear v₀ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (h i)
      linarith [π.interior_strict i]
    have hdist := Metric.mem_closedBall.mp (hR hmem)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos htpos, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv₀)] at hdist
    linarith
  obtain ⟨i₁, hi₁⟩ := hex_pos
  obtain ⟨i₂, hi₂⟩ := hex_neg
  have h12 : i₁ ≠ i₂ := fun hEq ↦ by rw [hEq] at hi₁; linarith
  refine ⟨i₁, i₂, h12, fun i ↦ ?_, -((π.g i₁).linear v₀ / (π.g i₂).linear v₀), ?_, fun x ↦ ?_⟩
  · rcases lt_or_gt_of_ne (hlin_ne i) with hi | hi
    · right
      by_contra hne
      have := hno_same_sign i i₂ hne
      nlinarith
    · left
      by_contra hne
      have := hno_same_sign i i₁ hne
      nlinarith
  · exact neg_pos.mpr (div_neg_of_pos_of_neg hi₁ hi₂)
  · obtain ⟨r, hr⟩ := hspan_v₀ (x - π.interiorPt)
    have h1 := (π.g i₁).toAffineMap.linear_apply_vsub x π.interiorPt
    have h2 := (π.g i₂).toAffineMap.linear_apply_vsub x π.interiorPt
    rw [vsub_eq_sub, vsub_eq_sub, hr, map_smul, smul_eq_mul] at h1 h2
    change r * (π.g i₁).linear v₀ = π.g i₁ x - π.g i₁ π.interiorPt at h1
    change r * (π.g i₂).linear v₀ = π.g i₂ x - π.g i₂ π.interiorPt at h2
    have hmul : -((π.g i₁).linear v₀ / (π.g i₂).linear v₀) * (π.g i₂).linear v₀ =
        -(π.g i₁).linear v₀ := by
      rw [neg_mul, div_mul_cancel₀ _ (hlin_ne i₂)]
    have hzero : r * (π.g i₁).linear v₀ +
        (-((π.g i₁).linear v₀ / (π.g i₂).linear v₀)) * (r * (π.g i₂).linear v₀) = 0 := by
      calc
        r * (π.g i₁).linear v₀ +
            (-((π.g i₁).linear v₀ / (π.g i₂).linear v₀)) * (r * (π.g i₂).linear v₀)
            = r * ((π.g i₁).linear v₀ +
                (-((π.g i₁).linear v₀ / (π.g i₂).linear v₀)) * (π.g i₂).linear v₀) := by ring
        _ = 0 := by rw [hmul, add_neg_cancel, mul_zero]
    rw [h1, h2] at hzero
    linarith

/-- Strong induction statement for full-dimensional compact convex polyhedra in any
finite-dimensional real normed space `E : Type u` of dimension `k`. -/
private def FullDimBruggesserMani.{u} (k : ℕ) : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E),
    Module.finrank ℝ E = k →
    IsConvexPolyhedron P → IsCompact P → (interior P).Nonempty →
    IsCombinatorialBall (faceOrderComplex (polytopeFaces P)) k ∧
    (1 ≤ k →
      IsCombinatorialSphere (faceOrderComplex (polytopeProperFaces P)) (k - 1) ∧
      (faceOrderComplex (polytopeFaces P)).pseudomanifoldBoundary k =
        faceOrderComplex (polytopeProperFaces P) ∧
      ∀ (π : IrredundantPresentation P) (q : E),
        (∀ i, π.g i q ≠ 0) → q ∉ P →
        IsCombinatorialBall (visibleComplex π q) (k - 1))

/-- Transporting `FullDimBruggesserMani m` to any `m`-dimensional compact convex polyhedron `Q`
embedded inside an arbitrary ambient space `E : Type u`. -/
private lemma bruggesserMani_of_subspace.{u} {m : ℕ} (hIH : FullDimBruggesserMani.{u} m)
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Set E} (hQpoly : IsConvexPolyhedron Q) (hQcpt : IsCompact Q) (hQne : Q.Nonempty)
    (hQdim : Module.finrank ℝ (affineSpan ℝ Q).direction = m) :
    IsCombinatorialBall (faceOrderComplex (polytopeFaces Q)) m ∧
    (1 ≤ m →
      IsCombinatorialSphere (faceOrderComplex (polytopeProperFaces Q)) (m - 1) ∧
      (faceOrderComplex (polytopeFaces Q)).pseudomanifoldBoundary m =
        faceOrderComplex (polytopeProperFaces Q)) := by
  classical
  obtain ⟨W, x₀, Q', hWdim, hQ'poly, hQ'cpt, hQ'int, hι_img, hfaces, hproper, hsurj⟩ :=
    exists_subspace_translate_fullDim hQpoly hQcpt hQne
  have hres := hIH W Q' (hWdim.trans hQdim) hQ'poly hQ'cpt hQ'int
  let ι : W → E := fun w ↦ (w : E) + x₀
  have hι_inj : Function.Injective ι := fun a b h ↦ Subtype.ext (add_right_cancel h)
  let φ : Set W → Set E := Set.image ι
  have hφ_inj : Function.Injective φ := hι_inj.image_injective
  have hφ_sub : ∀ A B : Set W, A ⊆ B ↔ φ A ⊆ φ B := fun A B ↦
    (Set.image_subset_image_iff hι_inj).symm
  have himg_faces : φ '' polytopeFaces Q' = polytopeFaces Q := by
    ext G
    constructor
    · rintro ⟨G', hG', rfl⟩
      exact (hfaces G').mpr hG'
    · intro hG
      obtain ⟨G', hG', rfl⟩ := hsurj G hG
      exact ⟨G', hG', rfl⟩
  have himg_proper : φ '' polytopeProperFaces Q' = polytopeProperFaces Q := by
    ext G
    constructor
    · rintro ⟨G', hG', rfl⟩
      exact (hproper G').mpr hG'
    · intro hG
      obtain ⟨G', hG', hEq⟩ := hsurj G ⟨hG.1, hG.2.1⟩
      refine ⟨G', ?_, hEq⟩
      exact (hproper G').mp (hEq.symm ▸ hG)
  have hmap_faces : faceOrderComplex (polytopeFaces Q) =
      (faceOrderComplex (polytopeFaces Q')).map φ := by
    rw [← himg_faces, faceOrderComplex_image_eq_map hφ_inj hφ_sub]
  have hmap_proper : faceOrderComplex (polytopeProperFaces Q) =
      (faceOrderComplex (polytopeProperFaces Q')).map φ := by
    rw [← himg_proper, faceOrderComplex_image_eq_map hφ_inj hφ_sub]
  refine ⟨?_, fun hm ↦ ?_⟩
  · rw [hmap_faces]
    exact hres.1.map φ hφ_inj
  · obtain ⟨hS', hB', -⟩ := hres.2 hm
    refine ⟨?_, ?_⟩
    · rw [hmap_proper]
      exact (isCombinatorialSphere_map_iff hφ_inj).mpr hS'
    · rw [hmap_faces, hmap_proper, ← map_pseudomanifoldBoundary _ m hφ_inj, hB']

/-- Main Bruggesser--Mani strong induction on `k`. -/
private theorem fullDimBruggesserMani.{u} : ∀ k : ℕ, FullDimBruggesserMani.{u} k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro E _ _ _ P hEdim hPpoly hPcpt hPint
    classical
    have hPne : P.Nonempty := hPint.mono interior_subset
    rcases k with _ | k'
    · -- Base case `k = 0`: `E` is a subsingleton, `P` is a singleton, `sd(P) = simplex {P}`.
      have hsub : Subsingleton E := Module.finrank_zero_iff.mp hEdim
      have hfaces_eq : polytopeFaces P = {P} := by
        ext F
        simp only [mem_polytopeFaces_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨hFexp, hFne⟩
          refine Subset.antisymm hFexp.subset fun x _ ↦ ?_
          obtain ⟨y, hyF⟩ := hFne
          rwa [hsub.elim x y]
        · rintro rfl
          exact polytopeFaces_self_mem hPne
      have hsd_eq : faceOrderComplex (polytopeFaces P) = simplex ({P} : Finset (Set E)) := by
        rw [hfaces_eq]
        refine SetLike.ext fun σ ↦ ?_
        rw [mem_faceOrderComplex_iff, mem_simplex]
        constructor
        · rintro ⟨hσne, hσsub, -⟩
          refine ⟨hσne, fun A hA ↦ ?_⟩
          have : A = P := Set.mem_singleton_iff.mp (hσsub hA)
          simp [this]
        · rintro ⟨hσne, hσsub⟩
          refine ⟨hσne, fun A hA ↦ ?_, ?_⟩
          · have : A = P := Finset.mem_singleton.mp (hσsub hA)
            simp [this]
          · intro A hA B hB hne
            have hAP : A = P := Finset.mem_singleton.mp (hσsub hA)
            have hBP : B = P := Finset.mem_singleton.mp (hσsub hB)
            exact (hne (hAP.trans hBP.symm)).elim
      refine ⟨?_, fun h ↦ by omega⟩
      rw [hsd_eq]
      exact isCombinatorialBall_simplex (Finset.card_singleton P)
    · -- Inductive case `k = k' + 1 ≥ 1`.
      rcases k' with _ | k''
      · -- Case `k = 1`: 1-dimensional compact interval with 2 endpoint facets.
        have hvis_and_sph :
            IsCombinatorialSphere (faceOrderComplex (polytopeProperFaces P)) 0 ∧
            ∀ (π : IrredundantPresentation P) (q : E),
              (∀ i, π.g i q ≠ 0) → q ∉ P →
              IsCombinatorialBall (visibleComplex π q) 0 := by
          obtain ⟨π₀⟩ := exists_irredundantPresentation hPpoly hPint
          have hpair : ∀ (π : IrredundantPresentation P),
              ∃ i₁ i₂ : π.ι, i₁ ≠ i₂ ∧ (∀ i : π.ι, i = i₁ ∨ i = i₂) ∧
                (∀ i : π.ι, polytopeFaces (π.facet i) = {π.facet i}) ∧
                (∀ q : E, (∀ i, π.g i q ≠ 0) → q ∉ P →
                  ∃ i : π.ι, {j : π.ι | 0 < π.g j q} = {i}) := by
            intro π
            obtain ⟨i₁, i₂, h12, hcov, c, hcpos, hconst⟩ :=
              card_facets_eq_two_of_finrank_one π hPcpt hEdim
            have hsingle : ∀ i : π.ι, polytopeFaces (π.facet i) = {π.facet i} := fun i ↦ by
              have hfdim : Module.finrank ℝ (affineSpan ℝ (π.facet i)).direction = 0 := by
                have := π.finrank_direction_facet i; omega
              ext F
              simp only [mem_polytopeFaces_iff, Set.mem_singleton_iff]
              constructor
              · rintro ⟨hFexp, hFne⟩
                by_contra hne
                have hlt := finrank_direction_lt_of_isExposed_ssubset
                  (π.facet_isConvexPolyhedron i) hFexp hFne hne
                omega
              · rintro rfl
                exact polytopeFaces_self_mem (π.facet_mem_polytopeProperFaces i).2.1
            refine ⟨i₁, i₂, h12, hcov, hsingle, fun q hqne hqnotP ↦ ?_⟩
            have hnotboth : ¬ (0 < π.g i₁ q ∧ 0 < π.g i₂ q) := by
              rintro ⟨h1, h2⟩
              have heq := hconst q
              have hneg : π.g i₁ π.interiorPt + c * π.g i₂ π.interiorPt < 0 := by
                have := mul_neg_of_pos_of_neg hcpos (π.interior_strict i₂)
                linarith [π.interior_strict i₁]
              have hpos : 0 < π.g i₁ q + c * π.g i₂ q := by
                have := mul_pos hcpos h2
                linarith
              linarith
            have hex : ∃ i : π.ι, 0 < π.g i q := by
              by_contra h
              push Not at h
              exact hqnotP (π.mem_P_iff.mpr h)
            obtain ⟨i, hi⟩ := hex
            refine ⟨i, ?_⟩
            ext j
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
            rcases hcov i with rfl | rfl <;> rcases hcov j with rfl | rfl
            · exact ⟨fun _ ↦ rfl, fun _ ↦ hi⟩
            · exact ⟨fun h ↦ (hnotboth ⟨hi, h⟩).elim, fun h ↦ (h12 h.symm).elim⟩
            · exact ⟨fun h ↦ (hnotboth ⟨h, hi⟩).elim, fun h ↦ (h12 h).elim⟩
            · exact ⟨fun _ ↦ rfl, fun _ ↦ hi⟩
          refine ⟨?_, fun π q hqne hqnotP ↦ ?_⟩
          · obtain ⟨i₁, i₂, h12, hcov, hsingle, -⟩ := hpair π₀
            have hprop_eq : polytopeProperFaces P = {π₀.facet i₁, π₀.facet i₂} := by
              rw [← biUnion_polytopeFaces_facets_eq_proper π₀]
              ext F
              simp only [Set.mem_iUnion, hsingle, Set.mem_singleton_iff, Set.mem_insert_iff]
              constructor
              · rintro ⟨i, rfl⟩
                rcases hcov i with rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨i₁, rfl⟩
                · exact ⟨i₂, rfl⟩
            have hF12 : π₀.facet i₁ ≠ π₀.facet i₂ := fun h ↦ h12 (π₀.facet_injective h)
            have hnot_sub : ¬ (π₀.facet i₁ ⊆ π₀.facet i₂) ∧ ¬ (π₀.facet i₂ ⊆ π₀.facet i₁) := by
              constructor
              · intro hsub
                obtain ⟨z, hz, hzs⟩ := π₀.exists_strict_facet_pt i₁
                exact (hzs i₂ h12.symm).ne (hsub hz).2
              · intro hsub
                obtain ⟨z, hz, hzs⟩ := π₀.exists_strict_facet_pt i₂
                exact (hzs i₁ h12).ne (hsub hz).2
            have hsd_eq : faceOrderComplex (polytopeProperFaces P) =
                simplexBoundary ({π₀.facet i₁, π₀.facet i₂} : Finset (Set E)) := by
              rw [hprop_eq]
              refine SetLike.ext fun σ ↦ ?_
              rw [mem_faceOrderComplex_iff, mem_simplexBoundary, Finset.ssubset_iff_subset_ne]
              constructor
              · rintro ⟨hσne, hσsub, hσch⟩
                refine ⟨hσne, fun A hA ↦ ?_, fun hEq ↦ ?_⟩
                · rcases Set.mem_insert_iff.mp (hσsub hA) with h | h
                  · simp [h]
                  · simp [Set.mem_singleton_iff.mp h]
                · rw [hEq] at hσch
                  rcases hσch (by simp) (by simp) hF12 with h | h
                  · exact hnot_sub.1 h
                  · exact hnot_sub.2 h
              · rintro ⟨hσne, hσsub, hσneV⟩
                have hcard1 : σ.card = 1 := by
                  have hlt : σ.card < ({π₀.facet i₁, π₀.facet i₂} : Finset (Set E)).card :=
                    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hσsub, hσneV⟩)
                  rw [Finset.card_pair hF12] at hlt
                  have hpos : 0 < σ.card := Finset.Nonempty.card_pos hσne
                  omega
                obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard1
                refine ⟨Finset.singleton_nonempty A, fun B hB ↦ ?_, by simp⟩
                have hBA : B = A := Finset.mem_singleton.mp hB
                subst hBA
                have := hσsub (Finset.mem_singleton_self B)
                rcases Finset.mem_insert.mp this with h | h
                · exact Or.inl h
                · exact Or.inr (Finset.mem_singleton.mp h)
            rw [hsd_eq]
            exact isCombinatorialSphere_simplexBoundary (Finset.card_pair hF12)
          · obtain ⟨-, -, -, -, hsingle, huniq⟩ := hpair π
            obtain ⟨i, hvis_eq⟩ := huniq q hqne hqnotP
            have hfam_eq : (⋃ j ∈ {j : π.ι | 0 < π.g j q}, polytopeFaces (π.facet j)) =
                {π.facet i} := by
              rw [hvis_eq]
              simp [hsingle i]
            have hsd_eq : visibleComplex π q = simplex ({π.facet i} : Finset (Set E)) := by
              unfold visibleComplex
              rw [hfam_eq]
              refine SetLike.ext fun σ ↦ ?_
              rw [mem_faceOrderComplex_iff, mem_simplex]
              constructor
              · rintro ⟨hσne, hσsub, -⟩
                refine ⟨hσne, fun A hA ↦ ?_⟩
                have : A = π.facet i := Set.mem_singleton_iff.mp (hσsub hA)
                simp [this]
              · rintro ⟨hσne, hσsub⟩
                refine ⟨hσne, fun A hA ↦ ?_, ?_⟩
                · have : A = π.facet i := Finset.mem_singleton.mp (hσsub hA)
                  simp [this]
                · intro A hA B hB hne
                  have h1 := Finset.mem_singleton.mp (hσsub hA)
                  have h2 := Finset.mem_singleton.mp (hσsub hB)
                  exact (hne (h1.trans h2.symm)).elim
            rw [hsd_eq]
            exact isCombinatorialBall_simplex (Finset.card_singleton _)
        have hPnot : ({P} : Finset (Set E)) ∉ faceOrderComplex (polytopeProperFaces P) := by
          intro hmem
          exact (hmem.2.1 (Finset.mem_singleton_self P)).2.2 rfl
        have hcone := faceOrderComplex_polytopeFaces_eq_disjJoin_point hPne
        refine ⟨?_, fun _ ↦ ⟨hvis_and_sph.1, ?_, hvis_and_sph.2⟩⟩
        · rw [hcone]
          exact hvis_and_sph.1.disjJoin_point hPnot
        · rw [hcone]
          exact hvis_and_sph.1.pseudomanifoldBoundary_disjJoin_point hPnot
      · -- Inductive case `k = k'' + 2 ≥ 2`.
        set d : ℕ := k'' + 1
        have hd_pos : 1 ≤ d := Nat.succ_pos k''
        have hEdim_eq : Module.finrank ℝ E = d + 1 := hEdim
        have hIH_d : FullDimBruggesserMani.{u} d := ih d (by omega)
        have hIH_prev : FullDimBruggesserMani.{u} k'' := ih k'' (by omega)
        -- Helper: every facet `π.facet i` is a `d`-ball with boundary `sd(∂(π.facet i))`.
        have hfacet_props : ∀ (π : IrredundantPresentation P) (i : π.ι),
            IsCombinatorialBall (faceOrderComplex (polytopeFaces (π.facet i))) d ∧
            (faceOrderComplex (polytopeFaces (π.facet i))).pseudomanifoldBoundary d =
              faceOrderComplex (polytopeProperFaces (π.facet i)) := fun π i ↦ by
          have hfdim : Module.finrank ℝ (affineSpan ℝ (π.facet i)).direction = d := by
            have := π.finrank_direction_facet i; omega
          have hres := bruggesserMani_of_subspace hIH_d (π.facet_isConvexPolyhedron i)
            (π.facet_isCompact hPcpt i) (π.facet_mem_polytopeProperFaces i).2.1 hfdim
          exact ⟨hres.1, (hres.2 hd_pos).2⟩
        -- Step A: For any irredundant `π` and generic exterior `q`, `visibleComplex π q` is a
        -- combinatorial `d`-ball (Bruggesser--Mani line shelling).
        have hvis_ball : ∀ (π : IrredundantPresentation P) (q : E),
            (∀ i, π.g i q ≠ 0) → q ∉ P →
            IsCombinatorialBall (visibleComplex π q) d := by
          intro π q hqne hqnotP
          -- Choose a generic interior point `p ∈ interior P` so crossing times `t_i` are distinct.
          let pairs : Finset (π.ι × π.ι) :=
            Finset.univ.filter fun ij ↦ ij.1 ≠ ij.2 ∧ 0 < π.g ij.1 q ∧ 0 < π.g ij.2 q
          let hpair : π.ι × π.ι → (E →ᴬ[ℝ] ℝ) := fun ij ↦
            π.g ij.2 q • π.g ij.1 - π.g ij.1 q • π.g ij.2
          have hpair_ne : ∀ ij ∈ pairs, ∃ y : E, hpair ij y ≠ 0 := fun ij hij ↦ by
            obtain ⟨hne, h1, _⟩ := (Finset.mem_filter.mp hij).2
            obtain ⟨z, hz, hzs⟩ := π.exists_strict_facet_pt ij.1
            refine ⟨z, ?_⟩
            have hval : hpair ij z = -π.g ij.1 q * π.g ij.2 z := by
              change π.g ij.2 q * π.g ij.1 z - π.g ij.1 q * π.g ij.2 z = _
              rw [hz.2]
              ring
            rw [hval]
            have hneg : π.g ij.2 z < 0 := hzs ij.2 hne.symm
            exact ne_of_gt (by nlinarith)
          obtain ⟨p, hpint, hpgen⟩ := exists_mem_open_avoiding_affine (interior P) isOpen_interior
            hPint pairs hpair hpair_ne
          have hp_strict : ∀ i : π.ι, π.g i p < 0 := fun i ↦ by
            have hpP : p ∈ P := interior_subset hpint
            refine lt_of_le_of_ne (π.mem_P_iff.mp hpP i) fun h0 ↦ ?_
            obtain ⟨y, -, hgy⟩ := π.irredundant i
            have hU : P ∈ 𝓝 p := mem_interior_iff_mem_nhds.mp hpint
            have hcont : Continuous (fun t : ℝ ↦ t • (y - p) + p) := by fun_prop
            have hpre : (fun t : ℝ ↦ t • (y - p) + p) ⁻¹' P ∈ 𝓝 (0 : ℝ) :=
              hcont.continuousAt.preimage_mem_nhds (by simpa using hU)
            obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
            have hmem : (ε / 2) • (y - p) + p ∈ P := hεsub (by
              rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hεpos)]
              exact half_lt_self hεpos)
            have hle := π.mem_P_iff.mp hmem i
            have h1 := (π.g i).map_vadd p ((ε / 2) • (y - p))
            rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h1
            have h2 := (π.g i).contLinear_apply_vsub y p
            rw [vsub_eq_sub, vsub_eq_sub, h0, sub_zero] at h2
            rw [h1, h2, h0, add_zero] at hle
            have : 0 < (ε / 2) * π.g i y := mul_pos (half_pos hεpos) hgy
            linarith
          let visFin : Finset π.ι := Finset.univ.filter fun i ↦ 0 < π.g i q
          have hvis_ne : visFin.Nonempty := by
            by_contra hempty
            rw [Finset.not_nonempty_iff_eq_empty] at hempty
            apply hqnotP
            refine π.mem_P_iff.mpr fun i ↦ not_lt.mp fun hpos ↦ ?_
            have : i ∈ visFin := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
            rw [hempty] at this
            exact Finset.notMem_empty i this
          let hitTime : π.ι → ℝ := fun i ↦ -π.g i p / (π.g i q - π.g i p)
          have hhit_inj : Set.InjOn hitTime (↑visFin : Set π.ι) := by
            intro i hi j hj hEq
            have hi' : 0 < π.g i q := (Finset.mem_filter.mp hi).2
            have hj' : 0 < π.g j q := (Finset.mem_filter.mp hj).2
            by_contra hne
            have hdi : 0 < π.g i q - π.g i p := by linarith [hp_strict i]
            have hdj : 0 < π.g j q - π.g j p := by linarith [hp_strict j]
            have hcross : (-π.g i p) * (π.g j q - π.g j p) =
                (-π.g j p) * (π.g i q - π.g i p) := by
              have := (div_eq_div_iff hdi.ne' hdj.ne').mp hEq
              exact this
            have hzero : hpair (i, j) p = 0 := by
              change π.g j q * π.g i p - π.g i q * π.g j p = 0
              linarith
            exact hpgen (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hi', hj'⟩) hzero
          -- Order `visFin` by strictly increasing `hitTime`.
          have hord : ∀ n : ℕ, ∀ T : Finset π.ι, T.Nonempty → T.card = n →
              (∀ i ∈ T, 0 < π.g i q) →
              (∀ i ∈ T, ∀ j ∈ visFin, hitTime j < hitTime i → j ∈ T) →
              IsCombinatorialBall
                (faceOrderComplex (⋃ i ∈ (↑T : Set π.ι), polytopeFaces (π.facet i))) d := by
            intro n
            induction n with
            | zero =>
              intro T hTne hTcard
              exact (Finset.Nonempty.ne_empty hTne (Finset.card_eq_zero.mp hTcard)).elim
            | succ n' ih_n =>
              intro T hTne hTcard hTvis hTdown
              obtain ⟨r, hrT, hrmax⟩ := Finset.exists_max_image T hitTime hTne
              let T' : Finset π.ι := T.erase r
              by_cases hT'empty : T' = ∅
              · have hTeq : T = {r} := by
                  rw [← Finset.insert_erase hrT, show T.erase r = ∅ from hT'empty]
                  rfl
                have hfam : (⋃ i ∈ (↑T : Set π.ι), polytopeFaces (π.facet i)) =
                    polytopeFaces (π.facet r) := by
                  rw [hTeq]; simp
                rw [hfam]
                exact (hfacet_props π r).1
              · have hT'ne : T'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hT'empty
                have hT'card : T'.card = n' := by
                  change (T.erase r).card = n'
                  have := Finset.card_erase_of_mem hrT
                  omega
                have hT'vis : ∀ i ∈ T', 0 < π.g i q := fun i hi ↦
                  hTvis i (Finset.mem_of_mem_erase hi)
                have hT'down : ∀ i ∈ T', ∀ j ∈ visFin, hitTime j < hitTime i → j ∈ T' := by
                  intro i hi j hj hlt
                  have hiT : i ∈ T := Finset.mem_of_mem_erase hi
                  have hjT : j ∈ T := hTdown i hiT j hj hlt
                  refine Finset.mem_erase.mpr ⟨?_, hjT⟩
                  rintro rfl
                  exact not_lt.mpr (hrmax i hiT) hlt
                have hB1 : IsCombinatorialBall
                    (faceOrderComplex (⋃ i ∈ (↑T' : Set π.ι), polytopeFaces (π.facet i))) d :=
                  ih_n T' hT'ne hT'card hT'vis hT'down
                have hB2 : IsCombinatorialBall (faceOrderComplex (polytopeFaces (π.facet r))) d :=
                  (hfacet_props π r).1
                set B₁ : PreAbstractSimplicialComplex (Set E) :=
                  faceOrderComplex (⋃ i ∈ (↑T' : Set π.ι), polytopeFaces (π.facet i))
                set B₂ : PreAbstractSimplicialComplex (Set E) :=
                  faceOrderComplex (polytopeFaces (π.facet r))
                have hsup_eq : faceOrderComplex (⋃ i ∈ (↑T : Set π.ι), polytopeFaces (π.facet i)) =
                    B₁ ⊔ B₂ := by
                  refine SetLike.ext fun σ ↦ ?_
                  rw [PreAbstractSimplicialComplex.mem_sup,
                    mem_faceOrderComplex_biUnion_facets_iff,
                    mem_faceOrderComplex_biUnion_facets_iff]
                  constructor
                  · rintro ⟨i, hiT, hσi⟩
                    by_cases hir : i = r
                    · subst hir; exact Or.inr hσi
                    · exact Or.inl ⟨i, Finset.mem_erase.mpr ⟨hir, hiT⟩, hσi⟩
                  · rintro (⟨i, hiT', hσi⟩ | hσr)
                    · exact ⟨i, Finset.mem_of_mem_erase hiT', hσi⟩
                    · exact ⟨r, hrT, hσr⟩
                -- Crossing point `q_r = lineMap p q (hitTime r) ∈ affineSpan (facet r)`.
                have hr_pos : 0 < π.g r q := hTvis r hrT
                have hden_r : 0 < π.g r q - π.g r p := by linarith [hp_strict r]
                let tr : ℝ := hitTime r
                let qr : E := AffineMap.lineMap p q tr
                have hqr_eval : ∀ j : π.ι,
                    (π.g r q - π.g r p) * π.g j qr =
                      π.g r q * π.g j p - π.g r p * π.g j q := fun j ↦ by
                  have h1 : π.g j qr = (1 - tr) * π.g j p + tr * π.g j q := by
                    have h0 := (π.g j).toAffineMap.apply_lineMap p q tr
                    rw [show AffineMap.lineMap ((π.g j).toAffineMap p)
                        ((π.g j).toAffineMap q) tr =
                        (1 - tr) * π.g j p + tr * π.g j q by
                      simp [AffineMap.lineMap_apply_module]] at h0
                    exact h0
                  rw [h1]
                  have hmul : (π.g r q - π.g r p) * tr = -π.g r p :=
                    mul_div_cancel₀ _ hden_r.ne'
                  calc
                    (π.g r q - π.g r p) * ((1 - tr) * π.g j p + tr * π.g j q)
                        = ((π.g r q - π.g r p) - (π.g r q - π.g r p) * tr) * π.g j p +
                            ((π.g r q - π.g r p) * tr) * π.g j q := by ring
                    _ = π.g r q * π.g j p - π.g r p * π.g j q := by rw [hmul]; ring
                have hqr_r : π.g r qr = 0 := by
                  have := hqr_eval r
                  nlinarith
                have hqr_pos_iff : ∀ j : π.ι, j ≠ r → (0 < π.g j qr ↔ j ∈ T') := fun j hjr ↦ by
                  have hev := hqr_eval j
                  constructor
                  · intro hjpos
                    have hjq_pos : 0 < π.g j q := by
                      by_contra hle
                      push Not at hle
                      have h1 : π.g r q * π.g j p < 0 := mul_neg_of_pos_of_neg hr_pos (hp_strict j)
                      have h2 : -π.g r p * π.g j q ≤ 0 :=
                        mul_nonpos_of_nonneg_of_nonpos (by linarith [hp_strict r]) hle
                      nlinarith
                    have hjvis : j ∈ visFin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjq_pos⟩
                    have hden_j : 0 < π.g j q - π.g j p := by linarith [hp_strict j]
                    have hlt : hitTime j < hitTime r := by
                      change -π.g j p / (π.g j q - π.g j p) < -π.g r p / (π.g r q - π.g r p)
                      rw [div_lt_div_iff₀ hden_j hden_r]
                      nlinarith
                    exact Finset.mem_erase.mpr ⟨hjr, hTdown r hrT j hjvis hlt⟩
                  · intro hjT'
                    have hjT : j ∈ T := Finset.mem_of_mem_erase hjT'
                    have hjq_pos : 0 < π.g j q := hTvis j hjT
                    have hjvis : j ∈ visFin := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjq_pos⟩
                    have hrvis : r ∈ visFin := Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr_pos⟩
                    have hle : hitTime j ≤ hitTime r := hrmax j hjT
                    have hne_t : hitTime j ≠ hitTime r := fun hEq ↦ hjr (hhit_inj hjvis hrvis hEq)
                    have hlt : hitTime j < hitTime r := lt_of_le_of_ne hle hne_t
                    have hden_j : 0 < π.g j q - π.g j p := by linarith [hp_strict j]
                    change -π.g j p / (π.g j q - π.g j p) < -π.g r p / (π.g r q - π.g r p) at hlt
                    rw [div_lt_div_iff₀ hden_j hden_r] at hlt
                    nlinarith
                have hqr_ne : ∀ j : π.ι, j ≠ r → π.g j qr ≠ 0 := fun j hjr h0 ↦ by
                  have hev := hqr_eval j
                  rw [h0, mul_zero] at hev
                  rcases lt_or_gt_of_ne (hqne j) with hjneg | hjpos
                  · have h1 : π.g r q * π.g j p < 0 := mul_neg_of_pos_of_neg hr_pos (hp_strict j)
                    have h2 : -π.g r p * π.g j q < 0 :=
                      mul_neg_of_pos_of_neg (by linarith [hp_strict r]) hjneg
                    linarith
                  · exact hpgen (j, r)
                      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjr, hjpos, hr_pos⟩)
                      (by change π.g r q * π.g j p - π.g j q * π.g r p = 0; linarith)
                -- Pull `facet r` back to its direction subspace `W_r` and apply `hIH_d` to get
                -- `B₁ ⊓ B₂` is a combinatorial `(d - 1)`-ball (`k''`-ball)!
                obtain ⟨zr, hzr, hzr_strict⟩ := π.exists_strict_facet_pt r
                let Wr : Submodule ℝ E := (affineSpan ℝ (π.facet r)).direction
                have hWr_dim : Module.finrank ℝ Wr = d := by
                  change Module.finrank ℝ (affineSpan ℝ (π.facet r)).direction = d
                  have := π.finrank_direction_facet r; omega
                let ιr : Wr → E := fun w ↦ (w : E) + zr
                have hιr_inj : Function.Injective ιr := fun a b h ↦ Subtype.ext (add_right_cancel h)
                let Fr' : Set Wr := ιr ⁻¹' π.facet r
                let affιr : Wr →ᴬ[ℝ] E :=
                  (Wr.subtypeL.toContinuousAffineMap) + ContinuousAffineMap.const ℝ Wr zr
                let g' : {j : π.ι // j ≠ r} → (Wr →ᴬ[ℝ] ℝ) := fun j ↦ (π.g j.1).comp affιr
                have hFr'_eq : Fr' = {w : Wr | ∀ j ∈ (Finset.univ : Finset {j : π.ι // j ≠ r}),
                    g' j w ≤ 0} := by
                  ext w
                  have hspan_w : ιr w ∈ (affineSpan ℝ (π.facet r) : Set E) := by
                    have := AffineSubspace.vadd_mem_of_mem_direction w.2
                      (subset_affineSpan ℝ _ hzr)
                    rwa [vadd_eq_add] at this
                  have hgr_w : π.g r (ιr w) = 0 := by
                    rwa [π.affineSpan_facet_eq_zeroLocus r] at hspan_w
                  change ιr w ∈ π.facet r ↔ ∀ j : {j : π.ι // j ≠ r}, _ → π.g j.1 (ιr w) ≤ 0
                  simp only [IrredundantPresentation.mem_facet, π.mem_P_iff,
                    Finset.mem_univ, forall_true_left, hgr_w, and_true]
                  constructor
                  · exact fun h j ↦ h j.1
                  · intro h j
                    by_cases hjr : j = r
                    · subst hjr; exact hgr_w.le
                    · exact h ⟨j, hjr⟩
                have hFr'_int : (interior Fr').Nonempty := by
                  let U0 : Set Wr := ⋂ j : {j : π.ι // j ≠ r}, {w : Wr | g' j w < 0}
                  have hU0_open : IsOpen U0 :=
                    isOpen_iInter_of_finite fun j ↦ isOpen_lt (g' j).continuous continuous_const
                  have h0_U0 : (0 : Wr) ∈ U0 := Set.mem_iInter.mpr fun j ↦ by
                    change π.g j.1 ((0 : E) + zr) < 0
                    simpa using hzr_strict j.1 j.2
                  have hU0_sub : U0 ⊆ Fr' := fun w hw ↦ by
                    rw [hFr'_eq]
                    exact fun j _ ↦ (Set.mem_iInter.mp hw j).le
                  exact ⟨0, mem_interior.mpr ⟨U0, hU0_sub, hU0_open, h0_U0⟩⟩
                obtain ⟨J, -, hFr'_J, ⟨p0', -, hp0'_strict⟩, hJ_irred⟩ :=
                  exists_irredundant_subset g' Finset.univ hFr'_eq hFr'_int
                let πr : IrredundantPresentation Fr' := {
                  ι := {j : {j : π.ι // j ≠ r} // j ∈ J}
                  fintype := inferInstance
                  decEq := inferInstance
                  g := fun j ↦ g' j.1
                  eq_poly := by rw [hFr'_J]; ext w; simp
                  interiorPt := p0'
                  interior_strict := fun j ↦ hp0'_strict j.1 j.2
                  irredundant := fun j ↦ by
                    obtain ⟨y, hy1, hy2⟩ := hJ_irred j.1 j.2
                    exact ⟨y, fun m hm ↦ hy1 m.1 m.2 (fun h ↦ hm (Subtype.ext h)), hy2⟩
                }
                have hqr_span : qr ∈ affineSpan ℝ (π.facet r) := by
                  change qr ∈ (affineSpan ℝ (π.facet r) : Set E)
                  rw [π.affineSpan_facet_eq_zeroLocus r]
                  exact hqr_r
                let qr' : Wr := ⟨qr - zr, by
                  have := AffineSubspace.vsub_mem_direction hqr_span (subset_affineSpan ℝ _ hzr)
                  rwa [vsub_eq_sub] at this⟩
                have hιr_qr' : ιr qr' = qr := by change (qr - zr) + zr = qr; simp
                have hqr'_ne : ∀ j : πr.ι, πr.g j qr' ≠ 0 := fun j ↦ by
                  change π.g j.1.1 (ιr qr') ≠ 0
                  rw [hιr_qr']
                  exact hqr_ne j.1.1 j.1.2
                have hqr'_not : qr' ∉ Fr' := by
                  intro hmem
                  obtain ⟨s0, hs0T'⟩ := hT'ne
                  have hs0r : s0 ≠ r := (Finset.mem_erase.mp hs0T').1
                  have hpos := (hqr_pos_iff s0 hs0r).mpr hs0T'
                  have hmem' : qr ∈ π.facet r := by simpa [Fr', hιr_qr'] using hmem
                  have hle : π.g s0 qr ≤ 0 := (π.mem_P_iff.mp hmem'.1) s0
                  linarith
                have hFr'_cpt : IsCompact Fr' := by
                  have h1 : Topology.IsClosedEmbedding (fun x : E ↦ x + zr) :=
                    (Homeomorph.addRight zr).isClosedEmbedding
                  have h2 : Topology.IsClosedEmbedding (Wr.subtype : Wr → E) :=
                    Wr.isClosed_of_finiteDimensional.isClosedEmbedding_subtypeVal
                  exact (h1.comp h2).isCompact_preimage (π.facet_isCompact hPcpt r)
                have hvis_Fr' : IsCombinatorialBall (visibleComplex πr qr') k'' := by
                  have hres := (hIH_d Wr Fr' hWr_dim πr.isConvexPolyhedron hFr'_cpt hFr'_int).2
                    hd_pos
                  exact hres.2.2 πr qr' hqr'_ne hqr'_not
                -- Show `B₁ ⊓ B₂ = (visibleComplex πr qr').map (Set.image ιr)`.
                have hιr_img : ιr '' Fr' = π.facet r := by
                  refine Subset.antisymm (Set.image_preimage_subset ιr _) fun x hx ↦ ?_
                  have hmem : x - zr ∈ Wr := by
                    have := AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hx)
                      (subset_affineSpan ℝ _ hzr)
                    rwa [vsub_eq_sub] at this
                  exact ⟨⟨x - zr, hmem⟩, by change (x - zr) + zr ∈ π.facet r; simpa using hx,
                    by change (x - zr) + zr = x; simp⟩
                let φr : Set Wr → Set E := Set.image ιr
                have hφr_inj : Function.Injective φr := hιr_inj.image_injective
                have hφr_sub : ∀ A B : Set Wr, A ⊆ B ↔ φr A ⊆ φr B := fun A B ↦
                  (Set.image_subset_image_iff hιr_inj).symm
                have hinf_eq_map : B₁ ⊓ B₂ = (visibleComplex πr qr').map φr := by
                  unfold visibleComplex
                  rw [← faceOrderComplex_image_eq_map hφr_inj hφr_sub, ← faceOrderComplex_inter]
                  congr 1
                  ext G
                  constructor
                  · rintro ⟨hG1, hG2⟩
                    obtain ⟨s, hsT', hGs⟩ := Set.mem_iUnion₂.mp hG1
                    have hsr : s ≠ r := (Finset.mem_erase.mp hsT').1
                    have hgs_pos : 0 < π.g s qr := (hqr_pos_iff s hsr).mpr hsT'
                    have hGP : G ∈ polytopeFaces P :=
                      ((mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
                        ⟨(π.facet_mem_polytopeProperFaces r).1,
                          (π.facet_mem_polytopeProperFaces r).2.1⟩).mp hG2).1
                    have hGconv : Convex ℝ G := hGP.1.convex π.isConvexPolyhedron.convex
                    obtain ⟨x, hx⟩ := (_root_.intrinsicInterior_nonempty hGconv).mpr hGP.2
                    have hxG : x ∈ G := intrinsicInterior_subset hx
                    have hx_r : π.g r x = 0 := (hG2.1.subset hxG).2
                    have hx_s : π.g s x = 0 := (hGs.1.subset hxG).2
                    have hex_j : ∃ j : πr.ι, 0 < πr.g j qr' ∧ π.g j.1.1 x = 0 := by
                      by_contra hno
                      push Not at hno
                      have hJ_le : ∀ j : πr.ι, π.g j.1.1 x = 0 → π.g j.1.1 qr ≤ 0 := fun j hjx ↦ by
                        have := hno j
                        have hle : πr.g j qr' ≤ 0 := not_lt.mp fun hpos ↦ this hpos hjx
                        change π.g j.1.1 (ιr qr') ≤ 0 at hle
                        rwa [hιr_qr'] at hle
                      let Jneg : Finset πr.ι := Finset.univ.filter fun j ↦ π.g j.1.1 x < 0
                      let Uneg : Set E := ⋂ j : {j : πr.ι // j ∈ Jneg}, {y : E | π.g j.1.1.1 y < 0}
                      have hUneg_open : IsOpen Uneg :=
                        isOpen_iInter_of_finite fun j ↦
                          isOpen_lt (π.g j.1.1.1).continuous continuous_const
                      have hx_Uneg : x ∈ Uneg := Set.mem_iInter.mpr fun j ↦
                        (Finset.mem_filter.mp j.2).2
                      have hcont : Continuous (fun t : ℝ ↦ AffineMap.lineMap x qr t) := by
                        simp only [AffineMap.lineMap_apply_module]
                        fun_prop
                      have hpre : (fun t : ℝ ↦ AffineMap.lineMap x qr t) ⁻¹' Uneg ∈ 𝓝 (0 : ℝ) :=
                        hcont.continuousAt.preimage_mem_nhds
                          (by simpa using hUneg_open.mem_nhds hx_Uneg)
                      obtain ⟨ε, hεpos, hεsub⟩ := Metric.mem_nhds_iff.mp hpre
                      let t : ℝ := min (ε / 2) 1
                      have htpos : 0 < t := lt_min (half_pos hεpos) zero_lt_one
                      have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
                        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos htpos]
                        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεpos)
                      let yt : E := AffineMap.lineMap x qr t
                      have hyt_Uneg : yt ∈ Uneg := hεsub ht_ball
                      have hyt_r : π.g r yt = 0 := by
                        have h1 : π.g r yt = (1 - t) * π.g r x + t * π.g r qr := by
                          have h0 := (π.g r).toAffineMap.apply_lineMap x qr t
                          rw [show AffineMap.lineMap ((π.g r).toAffineMap x)
                              ((π.g r).toAffineMap qr) t =
                              (1 - t) * π.g r x + t * π.g r qr by
                            simp [AffineMap.lineMap_apply_module]] at h0
                          exact h0
                        rw [h1, hx_r, hqr_r]; ring
                      have hyt_span : yt ∈ affineSpan ℝ (π.facet r) := by
                        change yt ∈ (affineSpan ℝ (π.facet r) : Set E)
                        rw [π.affineSpan_facet_eq_zeroLocus r]
                        exact hyt_r
                      let yt' : Wr := ⟨yt - zr, by
                        have := AffineSubspace.vsub_mem_direction hyt_span
                          (subset_affineSpan ℝ _ hzr)
                        rwa [vsub_eq_sub] at this⟩
                      have hιr_yt' : ιr yt' = yt := by change (yt - zr) + zr = yt; simp
                      have hyt'_Fr' : yt' ∈ Fr' := πr.mem_P_iff.mpr fun j ↦ by
                        change π.g j.1.1 (ιr yt') ≤ 0
                        rw [hιr_yt']
                        have hle_x : π.g j.1.1 x ≤ 0 := (π.mem_P_iff.mp (hGP.1.subset hxG)) j.1.1
                        rcases lt_or_eq_of_le hle_x with hlt | heq0
                        · have hjmem : j ∈ Jneg := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩
                          exact (Set.mem_iInter.mp hyt_Uneg ⟨j, hjmem⟩).le
                        · have h1 : π.g j.1.1 yt =
                              (1 - t) * π.g j.1.1 x + t * π.g j.1.1 qr := by
                            have h0 := (π.g j.1.1).toAffineMap.apply_lineMap x qr t
                            rw [show AffineMap.lineMap ((π.g j.1.1).toAffineMap x)
                                ((π.g j.1.1).toAffineMap qr) t =
                                (1 - t) * π.g j.1.1 x + t * π.g j.1.1 qr by
                              simp [AffineMap.lineMap_apply_module]] at h0
                            exact h0
                          rw [h1, heq0, mul_zero, zero_add]
                          exact mul_nonpos_of_nonneg_of_nonpos htpos.le (hJ_le j heq0)
                      have hyt_F : yt ∈ π.facet r := by simpa [Fr', hιr_yt'] using hyt'_Fr'
                      have hyt_P : yt ∈ P := hyt_F.1
                      have hyt_s : π.g s yt ≤ 0 := π.mem_P_iff.mp hyt_P s
                      have h1 : π.g s yt = (1 - t) * π.g s x + t * π.g s qr := by
                        have h0 := (π.g s).toAffineMap.apply_lineMap x qr t
                        rw [show AffineMap.lineMap ((π.g s).toAffineMap x)
                            ((π.g s).toAffineMap qr) t =
                            (1 - t) * π.g s x + t * π.g s qr by
                          simp [AffineMap.lineMap_apply_module]] at h0
                        exact h0
                      rw [h1, hx_s, mul_zero, zero_add] at hyt_s
                      have : 0 < t * π.g s qr := mul_pos htpos hgs_pos
                      linarith
                    obtain ⟨j, hj_pos, hj_x0⟩ := hex_j
                    have hG_sub_j : G ⊆ π.facet j.1.1 :=
                      (π.mem_activeFacets_iff).mp
                        ((π.active_eq_of_mem_intrinsicInterior hGP hx j.1.1).mp hj_x0)
                    let G' : Set Wr := ιr ⁻¹' G
                    have hG'_img : φr G' = G := by
                      refine Subset.antisymm (Set.image_preimage_subset ιr G) fun y hyG ↦ ?_
                      obtain ⟨w, -, rfl⟩ := hιr_img.symm ▸ hG2.1.subset hyG
                      exact ⟨w, hyG, rfl⟩
                    refine ⟨G', Set.mem_iUnion₂.mpr ⟨j, hj_pos, ?_⟩, hG'_img⟩
                    have hG'_Fr' : G' ∈ polytopeFaces Fr' := by
                      have hmem : φr G' ∈ polytopeFaces (π.facet r) := hG'_img.symm ▸ hG2
                      simp only [mem_polytopeFaces_iff, φr, ← hιr_img, Set.image_nonempty] at hmem ⊢
                      dsimp only [ιr] at hmem
                      rwa [isExposed_image_subspace_translate] at hmem
                    have hG'_sub_fj : G' ⊆ πr.facet j := fun w hwG' ↦ by
                      refine ⟨hG'_Fr'.1.subset hwG', ?_⟩
                      change π.g j.1.1 (ιr w) = 0
                      exact (hG_sub_j hwG').2
                    exact (mem_polytopeFaces_of_mem_polytopeFaces_iff πr.isConvexPolyhedron
                      ⟨(πr.facet_mem_polytopeProperFaces j).1,
                        (πr.facet_mem_polytopeProperFaces j).2.1⟩).mpr ⟨hG'_Fr', hG'_sub_fj⟩
                  · rintro ⟨G', hG', rfl⟩
                    obtain ⟨j, hj_pos, hG'j⟩ := Set.mem_iUnion₂.mp hG'
                    have hj_qr : 0 < π.g j.1.1 qr := by
                      change 0 < π.g j.1.1 (ιr qr') at hj_pos
                      rwa [hιr_qr'] at hj_pos
                    have hjT' : j.1.1 ∈ T' := (hqr_pos_iff j.1.1 j.1.2).mp hj_qr
                    have hG'_Fr' : G' ∈ polytopeFaces Fr' :=
                      ((mem_polytopeFaces_of_mem_polytopeFaces_iff πr.isConvexPolyhedron
                        ⟨(πr.facet_mem_polytopeProperFaces j).1,
                          (πr.facet_mem_polytopeProperFaces j).2.1⟩).mp hG'j).1
                    have hG_Fr : φr G' ∈ polytopeFaces (π.facet r) := by
                      simp only [mem_polytopeFaces_iff, φr, ← hιr_img, Set.image_nonempty]
                      dsimp only [ιr]
                      rwa [isExposed_image_subspace_translate]
                    have hGP : φr G' ∈ polytopeFaces P :=
                      ((mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
                        ⟨(π.facet_mem_polytopeProperFaces r).1,
                          (π.facet_mem_polytopeProperFaces r).2.1⟩).mp hG_Fr).1
                    have hG_sub_j : φr G' ⊆ π.facet j.1.1 := by
                      rintro _ ⟨w, hwG', rfl⟩
                      have hwj := hG'j.1.subset hwG'
                      refine ⟨(hG_Fr.1.subset ⟨w, hwG', rfl⟩).1, ?_⟩
                      exact hwj.2
                    have hG_Fj : φr G' ∈ polytopeFaces (π.facet j.1.1) :=
                      (mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
                        ⟨(π.facet_mem_polytopeProperFaces j.1.1).1,
                          (π.facet_mem_polytopeProperFaces j.1.1).2.1⟩).mpr ⟨hGP, hG_sub_j⟩
                    exact ⟨Set.mem_iUnion₂.mpr ⟨j.1.1, hjT', hG_Fj⟩, hG_Fr⟩
                have hB12 : IsCombinatorialBall (B₁ ⊓ B₂) k'' := by
                  rw [hinf_eq_map]
                  exact hvis_Fr'.map φr hφr_inj
                -- Verify `B₁ ⊓ B₂ ≤ ∂B₁` and `B₁ ⊓ B₂ ≤ ∂B₂`.
                have hle2 : B₁ ⊓ B₂ ≤ B₂.pseudomanifoldBoundary d := by
                  rw [(hfacet_props π r).2]
                  intro τ hτ
                  have hτ1 : τ ∈ B₁ := hτ.1
                  have hτ2 : τ ∈ B₂ := hτ.2
                  refine ⟨hτ2.1, fun A hA ↦ ?_, hτ2.2.2⟩
                  refine ⟨(hτ2.2.1 hA).1, (hτ2.2.1 hA).2, fun hEq ↦ ?_⟩
                  obtain ⟨s, hsT', hAs⟩ := Set.mem_iUnion₂.mp (hτ1.2.1 hA)
                  have hsr : s ≠ r := (Finset.mem_erase.mp hsT').1
                  obtain ⟨z, hz, hzs⟩ := π.exists_strict_facet_pt r
                  rw [← hEq] at hz
                  exact (hzs s hsr).ne (hAs.1.subset hz).2
                have hle1 : B₁ ⊓ B₂ ≤ B₁.pseudomanifoldBoundary d := by
                  intro τ hτ
                  obtain ⟨ρ, hρ12, hτρ, hρcard⟩ := isPure_iff.mp hB12.isPure τ hτ
                  refine mem_pseudomanifoldBoundary_iff.mpr ⟨hτ.1.1, ρ, ?_, hτρ⟩
                  have hρ1 : ρ ∈ B₁ := hρ12.1
                  have hρ2 : ρ ∈ B₂ := hρ12.2
                  have hρ_bdry2 : ρ ∈ faceOrderComplex (polytopeProperFaces (π.facet r)) := by
                    rw [← (hfacet_props π r).2]
                    exact hle2 hρ12
                  obtain ⟨R, hRρ, hRmax⟩ := exists_max_of_mem_faceOrderComplex hρ12.1
                  have hRproper_r : R ∈ polytopeProperFaces (π.facet r) := hρ_bdry2.2.1 hRρ
                  have hRlt : Module.finrank ℝ (affineSpan ℝ R).direction < d := by
                    have := π.finrank_direction_facet r
                    have hlt := finrank_direction_lt_of_isExposed_ssubset
                      (π.facet_isConvexPolyhedron r) hRproper_r.1 hRproper_r.2.1 hRproper_r.2.2
                    omega
                  have hRpoly : IsConvexPolyhedron R :=
                    hRproper_r.1.isExtreme.isConvexPolyhedron (π.facet_isConvexPolyhedron r)
                      (hRproper_r.1.convex (π.facet_isConvexPolyhedron r).convex)
                  have hρR : ρ ∈ faceOrderComplex (polytopeFaces R) := by
                    refine ⟨hρ2.1, fun A hA ↦ ?_, hρ2.2.2⟩
                    exact (mem_polytopeFaces_of_mem_polytopeFaces_iff
                      (π.facet_isConvexPolyhedron r) ⟨hRproper_r.1, hRproper_r.2.1⟩).mpr
                      ⟨hρ2.2.1 hA, hRmax A hA⟩
                  have hRge := chain_card_le_finrank_add_one hRpoly hρR
                  have hRdim : Module.finrank ℝ (affineSpan ℝ R).direction + 2 =
                      Module.finrank ℝ E := by omega
                  have hRP : R ∈ polytopeFaces P :=
                    ((mem_polytopeFaces_of_mem_polytopeFaces_iff π.isConvexPolyhedron
                      ⟨(π.facet_mem_polytopeProperFaces r).1,
                        (π.facet_mem_polytopeProperFaces r).2.1⟩).mp (hρ2.2.1 hRρ)).1
                  have hcard2 : (π.activeFacets R).card = 2 := π.card_activeFacets_ridge hRP hRdim
                  obtain ⟨s, hsT', hRs⟩ := Set.mem_iUnion₂.mp (hρ1.2.1 hRρ)
                  have hsr : s ≠ r := (Finset.mem_erase.mp hsT').1
                  have hrA : r ∈ π.activeFacets R :=
                    (π.mem_activeFacets_iff).mpr hRproper_r.1.subset
                  have hsA : s ∈ π.activeFacets R := (π.mem_activeFacets_iff).mpr hRs.1.subset
                  have hAeq : π.activeFacets R = {r, s} := by
                    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                    · intro j hj
                      rcases Finset.mem_insert.mp hj with rfl | hj'
                      · exact hrA
                      · exact (Finset.mem_singleton.mp hj') ▸ hsA
                    · rw [hcard2, Finset.card_pair hsr.symm]
                  have hρproperP : ρ ∈ faceOrderComplex (polytopeProperFaces P) := by
                    rw [← biUnion_polytopeFaces_facets_eq_proper π]
                    exact faceOrderComplex_mono (fun F hF ↦ Set.mem_iUnion.mpr ⟨r, hF⟩) hρ2
                  have hbr_iff := isBoundaryRidge_facetUnion_iff π (by omega)
                    (fun i ↦ by simpa [hEdim_eq] using (hfacet_props π i).2)
                    (↑T' : Set π.ι) (ρ := ρ)
                  have hbr : B₁.IsBoundaryRidge (Module.finrank ℝ E - 1) ρ := by
                    rw [hbr_iff]
                    refine ⟨hρproperP, by omega, R, hRρ, hRmax, hRdim, s,
                      ⟨hsT', hRs.1.subset⟩, fun j ⟨hjT', hRj⟩ ↦ ?_⟩
                    have hjA : j ∈ π.activeFacets R := (π.mem_activeFacets_iff).mpr hRj
                    rw [hAeq] at hjA
                    rcases Finset.mem_insert.mp hjA with rfl | hjs
                    · exact ((Finset.mem_erase.mp hjT').1 rfl).elim
                    · exact Finset.mem_singleton.mp hjs
                  simpa [hEdim_eq] using hbr
                rw [hsup_eq]
                exact hB1.sup_of_inf_isCombinatorialBall hB2 hB12 hle1 hle2
          have hvis_eq : visibleComplex π q =
              faceOrderComplex (⋃ i ∈ (↑visFin : Set π.ι), polytopeFaces (π.facet i)) := by
            unfold visibleComplex
            congr 1
            ext F
            simp [visFin]
          rw [hvis_eq]
          exact hord visFin.card visFin hvis_ne rfl (fun i hi ↦ (Finset.mem_filter.mp hi).2)
            (fun _ _ j hj _ ↦ hj)
        -- Step B: Glue two opposite visible balls `Vis(P, q_+)` and `Vis(P, q_-)` to prove
        -- `sd(∂P)` is a combinatorial `d`-sphere!
        obtain ⟨π₀⟩ := exists_irredundantPresentation hPpoly hPint
        have hlin_nz : ∀ i ∈ (Finset.univ : Finset π₀.ι),
            ∃ v : E, (π₀.g i).contLinear.toContinuousAffineMap v ≠ 0 := fun i _ ↦ by
          obtain ⟨z, hz, -⟩ := π₀.exists_strict_facet_pt i
          refine ⟨π₀.interiorPt - z, ?_⟩
          have h1 := (π₀.g i).toAffineMap.linear_apply_vsub π₀.interiorPt z
          rw [vsub_eq_sub, vsub_eq_sub] at h1
          change (π₀.g i).contLinear (π₀.interiorPt - z) =
            π₀.g i π₀.interiorPt - π₀.g i z at h1
          rw [hz.2, sub_zero] at h1
          exact ne_of_lt (by simpa [h1] using π₀.interior_strict i)
        obtain ⟨v, -, hv_ne⟩ := exists_mem_open_avoiding_affine (Set.univ : Set E) isOpen_univ
          ⟨0, trivial⟩ Finset.univ (fun i ↦ (π₀.g i).contLinear.toContinuousAffineMap) hlin_nz
        -- Choose `R > 0` large enough that `g_i(p ± R v)` has the sign of `± g_i.linear v`.
        let p0 : E := π₀.interiorPt
        have hne_i : ∀ i : π₀.ι, (π₀.g i).linear v ≠ 0 := fun i ↦ hv_ne i (Finset.mem_univ i)
        have hne_ι : Nonempty π₀.ι := nonempty_index_of_isCompact π₀ hPcpt (by omega)
        have hv0 : v ≠ 0 := by
          intro hv0
          obtain ⟨i⟩ := hne_ι
          have := hne_i i
          rw [hv0, map_zero] at this
          exact this rfl
        let ratios : Finset ℝ :=
          Finset.univ.image fun i : π₀.ι ↦ |π₀.g i p0| / |(π₀.g i).linear v|
        let R : ℝ := ratios.sup' ((Finset.univ_nonempty_iff.mpr hne_ι).image _) id + 1
        have hR_gt : ∀ i : π₀.ι, |π₀.g i p0| / |(π₀.g i).linear v| < R := fun i ↦ by
          have hmem_r : |π₀.g i p0| / |(π₀.g i).linear v| ∈ ratios :=
            Finset.mem_image_of_mem (fun j : π₀.ι ↦ |π₀.g j p0| / |(π₀.g j).linear v|)
              (Finset.mem_univ i)
          have hle : |π₀.g i p0| / |(π₀.g i).linear v| ≤
              ratios.sup' ((Finset.univ_nonempty_iff.mpr hne_ι).image _) id :=
            Finset.le_sup' (f := id) hmem_r
          linarith
        have hR_pos : 0 < R := by
          obtain ⟨i⟩ := hne_ι
          have hnn : 0 ≤ |π₀.g i p0| / |(π₀.g i).linear v| := by positivity
          linarith [hR_gt i]
        let qpos : E := R • v + p0
        let qneg : E := (-R) • v + p0
        have hqpos_eval : ∀ i : π₀.ι, π₀.g i qpos = R * (π₀.g i).linear v + π₀.g i p0 := fun i ↦ by
          have h1 := (π₀.g i).map_vadd p0 (R • v)
          simpa [qpos, vadd_eq_add, map_smul, smul_eq_mul] using h1
        have hqneg_eval : ∀ i : π₀.ι, π₀.g i qneg = -R * (π₀.g i).linear v + π₀.g i p0 := fun i ↦ by
          have h1 := (π₀.g i).map_vadd p0 ((-R) • v)
          simpa [qneg, vadd_eq_add, map_smul, smul_eq_mul, neg_mul] using h1
        have hqpos_sign : ∀ i : π₀.ι, 0 < π₀.g i qpos ↔ 0 < (π₀.g i).linear v := fun i ↦ by
          rw [hqpos_eval i]
          have habs : |π₀.g i p0| < R * |(π₀.g i).linear v| :=
            (div_lt_iff₀ (abs_pos.mpr (hne_i i))).mp (hR_gt i)
          rcases lt_or_gt_of_ne (hne_i i) with hlt | hgt
          · rw [abs_of_neg hlt] at habs
            have := neg_abs_le (π₀.g i p0)
            have := le_abs_self (π₀.g i p0)
            constructor <;> intro h <;> linarith
          · rw [abs_of_pos hgt] at habs
            have := neg_abs_le (π₀.g i p0)
            constructor <;> intro h <;> linarith
        have hqneg_sign : ∀ i : π₀.ι, 0 < π₀.g i qneg ↔ (π₀.g i).linear v < 0 := fun i ↦ by
          rw [hqneg_eval i]
          have habs : |π₀.g i p0| < R * |(π₀.g i).linear v| :=
            (div_lt_iff₀ (abs_pos.mpr (hne_i i))).mp (hR_gt i)
          rcases lt_or_gt_of_ne (hne_i i) with hlt | hgt
          · rw [abs_of_neg hlt] at habs
            have := neg_abs_le (π₀.g i p0)
            constructor <;> intro h <;> linarith
          · rw [abs_of_pos hgt] at habs
            have := le_abs_self (π₀.g i p0)
            constructor <;> intro h <;> linarith
        have hqpos_ne : ∀ i : π₀.ι, π₀.g i qpos ≠ 0 := fun i h0 ↦ by
          rw [hqpos_eval i] at h0
          have habs : |π₀.g i p0| < R * |(π₀.g i).linear v| :=
            (div_lt_iff₀ (abs_pos.mpr (hne_i i))).mp (hR_gt i)
          have h1 : |π₀.g i p0| = |R * (π₀.g i).linear v| := by
            have : π₀.g i p0 = -(R * (π₀.g i).linear v) := by linarith
            rw [this, abs_neg]
          rw [h1, abs_mul, abs_of_pos hR_pos] at habs
          exact lt_irrefl _ habs
        have hqneg_ne : ∀ i : π₀.ι, π₀.g i qneg ≠ 0 := fun i h0 ↦ by
          rw [hqneg_eval i] at h0
          have habs : |π₀.g i p0| < R * |(π₀.g i).linear v| :=
            (div_lt_iff₀ (abs_pos.mpr (hne_i i))).mp (hR_gt i)
          have h1 : |π₀.g i p0| = |R * (π₀.g i).linear v| := by
            have : π₀.g i p0 = R * (π₀.g i).linear v := by linarith
            rw [this]
          rw [h1, abs_mul, abs_of_pos hR_pos] at habs
          exact lt_irrefl _ habs
        have hray_contrad : ∀ (u : E), u ≠ 0 → (∀ i : π₀.ι, (π₀.g i).linear u < 0) → False :=
          fun u hu hneg ↦ by
            obtain ⟨M, hM⟩ := hPcpt.isBounded.subset_closedBall p0
            let t : ℝ := (|M| + 1) / ‖u‖
            have htpos : 0 < t := div_pos (by positivity) (norm_pos_iff.mpr hu)
            have hray : t • u + p0 ∈ P := π₀.mem_P_iff.mpr fun i ↦ by
              have h1 := (π₀.g i).map_vadd p0 (t • u)
              rw [vadd_eq_add, vadd_eq_add, map_smul, smul_eq_mul] at h1
              have h2 : t * (π₀.g i).contLinear u < 0 := mul_neg_of_pos_of_neg htpos (hneg i)
              linarith [π₀.interior_strict i]
            have hdist := Metric.mem_closedBall.mp (hM hray)
            rw [dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg htpos.le,
              div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)] at hdist
            linarith [le_abs_self M]
        have hqpos_notP : qpos ∉ P := fun hmem ↦
          hray_contrad v hv0 fun i ↦
            lt_of_le_of_ne (not_lt.mp (mt (hqpos_sign i).mpr (not_lt.mpr (π₀.mem_P_iff.mp hmem i))))
              (hne_i i)
        have hqneg_notP : qneg ∉ P := fun hmem ↦
          hray_contrad (-v) (neg_ne_zero.mpr hv0) fun i ↦ by
            rw [map_neg]
            have hpos := lt_of_le_of_ne
              (not_lt.mp (mt (hqneg_sign i).mpr (not_lt.mpr (π₀.mem_P_iff.mp hmem i))))
              (hne_i i).symm
            linarith
        let Ipos : Set π₀.ι := {i : π₀.ι | 0 < π₀.g i qpos}
        let Ineg : Set π₀.ι := {i : π₀.ι | 0 < π₀.g i qneg}
        have hcov_pn : ∀ i : π₀.ι, i ∈ Ipos ∨ i ∈ Ineg := fun i ↦ by
          rcases lt_or_gt_of_ne (hne_i i) with hlt | hgt
          · exact Or.inr ((hqneg_sign i).mpr hlt)
          · exact Or.inl ((hqpos_sign i).mpr hgt)
        have hdisj_pn : ∀ i : π₀.ι, ¬ (i ∈ Ipos ∧ i ∈ Ineg) := fun i ⟨hp, hn⟩ ↦ by
          have h1 := (hqpos_sign i).mp hp
          have h2 := (hqneg_sign i).mp hn
          linarith
        have hBpos : IsCombinatorialBall (visibleComplex π₀ qpos) d :=
          hvis_ball π₀ qpos hqpos_ne hqpos_notP
        have hBneg : IsCombinatorialBall (visibleComplex π₀ qneg) d :=
          hvis_ball π₀ qneg hqneg_ne hqneg_notP
        have hsup_proper : visibleComplex π₀ qpos ⊔ visibleComplex π₀ qneg =
            faceOrderComplex (polytopeProperFaces P) := by
          rw [← biUnion_polytopeFaces_facets_eq_proper π₀]
          refine SetLike.ext fun σ ↦ ?_
          rw [PreAbstractSimplicialComplex.mem_sup, visibleComplex, visibleComplex,
            mem_faceOrderComplex_biUnion_facets_iff, mem_faceOrderComplex_biUnion_facets_iff]
          constructor
          · rintro (⟨i, -, hσi⟩ | ⟨i, -, hσi⟩)
            · exact faceOrderComplex_mono (fun F hF ↦ Set.mem_iUnion.mpr ⟨i, hF⟩) hσi
            · exact faceOrderComplex_mono (fun F hF ↦ Set.mem_iUnion.mpr ⟨i, hF⟩) hσi
          · intro hσ
            have hσ' : σ ∈ faceOrderComplex
                (⋃ i ∈ (Set.univ : Set π₀.ι), polytopeFaces (π₀.facet i)) := by
              simpa using hσ
            obtain ⟨i, -, hσi⟩ := (mem_faceOrderComplex_biUnion_facets_iff π₀ Set.univ).mp hσ'
            rcases hcov_pn i with hp | hn
            · exact Or.inl ⟨i, hp, hσi⟩
            · exact Or.inr ⟨i, hn, hσi⟩
        -- Prove `Vis(P, q_+) ⊓ Vis(P, q_-) = ∂Vis(P, q_+)` and `= ∂Vis(P, q_-)` symmetrically.
        have hinf_eq_bdry : ∀ (S₁ S₂ : Set π₀.ι),
            (∀ i, i ∈ S₁ ∨ i ∈ S₂) → (∀ i, ¬ (i ∈ S₁ ∧ i ∈ S₂)) →
            faceOrderComplex (⋃ i ∈ S₁, polytopeFaces (π₀.facet i)) ⊓
              faceOrderComplex (⋃ i ∈ S₂, polytopeFaces (π₀.facet i)) =
              (faceOrderComplex (⋃ i ∈ S₁, polytopeFaces (π₀.facet i))).pseudomanifoldBoundary d :=
          fun S₁ S₂ hcovS hdisjS ↦ by
            set B₁ := faceOrderComplex (⋃ i ∈ S₁, polytopeFaces (π₀.facet i))
            set B₂ := faceOrderComplex (⋃ i ∈ S₂, polytopeFaces (π₀.facet i))
            refine SetLike.ext fun τ ↦ ?_
            rw [PreAbstractSimplicialComplex.mem_inf, mem_pseudomanifoldBoundary_iff]
            constructor
            · rintro ⟨hτ1, hτ2⟩
              obtain ⟨i, hi1, hτFi⟩ := (mem_faceOrderComplex_biUnion_facets_iff π₀ S₁).mp hτ1
              obtain ⟨j, hj2, hτFj⟩ := (mem_faceOrderComplex_biUnion_facets_iff π₀ S₂).mp hτ2
              obtain ⟨G, hGτ, hGmax⟩ := exists_max_of_mem_faceOrderComplex hτ1
              have hGP : G ∈ polytopeFaces P :=
                ((mem_polytopeFaces_of_mem_polytopeFaces_iff π₀.isConvexPolyhedron
                  ⟨(π₀.facet_mem_polytopeProperFaces i).1,
                    (π₀.facet_mem_polytopeProperFaces i).2.1⟩).mp (hτFi.2.1 hGτ)).1
              obtain ⟨R, hRprop, hGR, hRdim, ⟨i', hi'1, hRi'⟩, ⟨j', hj'2, hRj'⟩⟩ :=
                π₀.exists_mixed_ridge_superset hcovS hdisjS hGP
                  ⟨i, hi1, (hτFi.2.1 hGτ).1.subset⟩ ⟨j, hj2, (hτFj.2.1 hGτ).1.subset⟩
              have hRpoly : IsConvexPolyhedron R :=
                hRprop.1.isExtreme.isConvexPolyhedron π₀.isConvexPolyhedron
                  (hRprop.1.convex π₀.isConvexPolyhedron.convex)
              have hRcpt : IsCompact R :=
                hPcpt.of_isClosed_subset hRpoly.isClosed hRprop.1.subset
              have hRk'' : Module.finrank ℝ (affineSpan ℝ R).direction = k'' := by omega
              have hRball := (bruggesserMani_of_subspace hIH_prev hRpoly hRcpt hRprop.2.1 hRk'').1
              have hτR : τ ∈ faceOrderComplex (polytopeFaces R) := by
                refine ⟨hτ1.1, fun A hA ↦ ?_, hτ1.2.2⟩
                have hAP : A ∈ polytopeFaces P :=
                  ((mem_polytopeFaces_of_mem_polytopeFaces_iff π₀.isConvexPolyhedron
                    ⟨(π₀.facet_mem_polytopeProperFaces i).1,
                      (π₀.facet_mem_polytopeProperFaces i).2.1⟩).mp (hτFi.2.1 hA)).1
                exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π₀.isConvexPolyhedron
                  ⟨hRprop.1, hRprop.2.1⟩).mpr ⟨hAP, (hGmax A hA).trans hGR⟩
              obtain ⟨ρ, hρR, hτρ, hρcard⟩ := isPure_iff.mp hRball.isPure τ hτR
              have hR_in_ρ : R ∈ ρ :=
                max_eq_of_chain_card_eq hRpoly hρR (by rw [hRk'']; exact hρcard)
              have hRmax : ∀ A ∈ ρ, A ⊆ R := fun A hA ↦ (hρR.2.1 hA).1.subset
              have hcard2 : (π₀.activeFacets R).card = 2 :=
                π₀.card_activeFacets_ridge ⟨hRprop.1, hRprop.2.1⟩ hRdim
              have hi'j' : i' ≠ j' := fun hEq ↦ hdisjS i' ⟨hi'1, hEq ▸ hj'2⟩
              have hAeq : π₀.activeFacets R = {i', j'} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro m hm
                  rcases Finset.mem_insert.mp hm with rfl | hm'
                  · exact (π₀.mem_activeFacets_iff).mpr hRi'
                  · exact (Finset.mem_singleton.mp hm') ▸ (π₀.mem_activeFacets_iff).mpr hRj'
                · rw [hcard2, Finset.card_pair hi'j']
              have hρproperP : ρ ∈ faceOrderComplex (polytopeProperFaces P) := by
                refine ⟨hρR.1, fun A hA ↦ ?_, hρR.2.2⟩
                have hAP := ((mem_polytopeFaces_of_mem_polytopeFaces_iff π₀.isConvexPolyhedron
                  ⟨hRprop.1, hRprop.2.1⟩).mp (hρR.2.1 hA)).1
                refine ⟨hAP.1, hAP.2, fun hEq ↦ hRprop.2.2 ?_⟩
                exact Subset.antisymm hRprop.1.subset (hEq ▸ hRmax A hA)
              have hbr_iff := isBoundaryRidge_facetUnion_iff π₀ (by omega)
                (fun m ↦ by simpa [hEdim_eq] using (hfacet_props π₀ m).2) S₁ (ρ := ρ)
              have hbr : B₁.IsBoundaryRidge (Module.finrank ℝ E - 1) ρ := by
                rw [hbr_iff]
                refine ⟨hρproperP, by omega, R, hR_in_ρ, hRmax, hRdim, i',
                  ⟨hi'1, hRi'⟩, fun m ⟨hm1, hRm⟩ ↦ ?_⟩
                have hmA : m ∈ π₀.activeFacets R := (π₀.mem_activeFacets_iff).mpr hRm
                rw [hAeq] at hmA
                rcases Finset.mem_insert.mp hmA with rfl | hmj
                · rfl
                · exact (hdisjS j' ⟨(Finset.mem_singleton.mp hmj) ▸ hm1, hj'2⟩).elim
              exact ⟨hτ1.1, ρ, by simpa [hEdim_eq] using hbr, hτρ⟩
            · rintro ⟨hτne, ρ, hbr, hτρ⟩
              have hbr_iff := isBoundaryRidge_facetUnion_iff π₀ (by omega)
                (fun m ↦ by simpa [hEdim_eq] using (hfacet_props π₀ m).2) S₁ (ρ := ρ)
              obtain ⟨hρproper, -, R, hRρ, hRmax, hRdim, i', ⟨hi'1, hRi'⟩, hi'uniq⟩ :=
                hbr_iff.mp (by simpa [hEdim_eq] using hbr)
              have hRP : R ∈ polytopeFaces P :=
                ⟨(hρproper.2.1 hRρ).1, (hρproper.2.1 hRρ).2.1⟩
              have hcard2 : (π₀.activeFacets R).card = 2 := π₀.card_activeFacets_ridge hRP hRdim
              obtain ⟨j', hj'A, hj'ne⟩ : ∃ j' ∈ π₀.activeFacets R, j' ≠ i' := by
                have hgt : 1 < (π₀.activeFacets R).card := by omega
                obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
                by_cases hai : a = i'
                · exact ⟨b, hb, fun hbi ↦ hab (hai.trans hbi.symm)⟩
                · exact ⟨a, ha, hai⟩
              have hRj' : R ⊆ π₀.facet j' := (π₀.mem_activeFacets_iff).mp hj'A
              have hj'2 : j' ∈ S₂ := by
                rcases hcovS j' with hj'1 | hj'2
                · exact (hj'ne (hi'uniq j' ⟨hj'1, hRj'⟩)).elim
                · exact hj'2
              have hρ_in : ∀ m : π₀.ι, m ∈ S₁ ∨ m ∈ S₂ → R ⊆ π₀.facet m →
                  ρ ∈ faceOrderComplex (polytopeFaces (π₀.facet m)) := fun m _ hRm ↦ by
                refine ⟨hρproper.1, fun A hA ↦ ?_, hρproper.2.2⟩
                exact (mem_polytopeFaces_of_mem_polytopeFaces_iff π₀.isConvexPolyhedron
                  ⟨(π₀.facet_mem_polytopeProperFaces m).1,
                    (π₀.facet_mem_polytopeProperFaces m).2.1⟩).mpr
                  ⟨⟨(hρproper.2.1 hA).1, (hρproper.2.1 hA).2.1⟩, (hRmax A hA).trans hRm⟩
              have hρ1 : ρ ∈ B₁ :=
                (mem_faceOrderComplex_biUnion_facets_iff π₀ S₁).mpr
                  ⟨i', hi'1, hρ_in i' (Or.inl hi'1) hRi'⟩
              have hρ2 : ρ ∈ B₂ :=
                (mem_faceOrderComplex_biUnion_facets_iff π₀ S₂).mpr
                  ⟨j', hj'2, hρ_in j' (Or.inr hj'2) hRj'⟩
              exact ⟨(B₁.isRelLowerSet_faces hρ1).2 hτρ hτne,
                (B₂.isRelLowerSet_faces hρ2).2 hτρ hτne⟩
        have hbdry_pos : visibleComplex π₀ qpos ⊓ visibleComplex π₀ qneg =
            (visibleComplex π₀ qpos).pseudomanifoldBoundary d :=
          hinf_eq_bdry Ipos Ineg hcov_pn hdisj_pn
        have hbdry_neg : visibleComplex π₀ qpos ⊓ visibleComplex π₀ qneg =
            (visibleComplex π₀ qneg).pseudomanifoldBoundary d := by
          rw [inf_comm]
          exact hinf_eq_bdry Ineg Ipos (fun i ↦ (hcov_pn i).symm)
            (fun i ⟨h1, h2⟩ ↦ hdisj_pn i ⟨h2, h1⟩)
        have hsph : IsCombinatorialSphere (faceOrderComplex (polytopeProperFaces P)) d := by
          rw [← hsup_proper]
          exact IsCombinatorialSphere.of_sup_isCombinatorialBall hd_pos hBpos hBneg
            hbdry_pos hbdry_neg
        have hPnot : ({P} : Finset (Set E)) ∉ faceOrderComplex (polytopeProperFaces P) := by
          intro hmem
          exact (hmem.2.1 (Finset.mem_singleton_self P)).2.2 rfl
        have hcone := faceOrderComplex_polytopeFaces_eq_disjJoin_point hPne
        refine ⟨?_, fun _ ↦ ⟨hsph, ?_, hvis_ball⟩⟩
        · rw [hcone]
          exact hsph.disjJoin_point hPnot
        · rw [hcone]
          exact hsph.pseudomanifoldBoundary_disjJoin_point hPnot

end Helpers

/-! ### Public Main Theorems -/

public section

/-- **Bruggesser--Mani Combinatorial Ball Theorem for Polytopes**: for any nonempty compact convex
polyhedron `P` in a finite-dimensional real normed space `E`, the face order complex
`faceOrderComplex (polytopeFaces P)` is a combinatorial `k`-ball, where
`k = Module.finrank ℝ (affineSpan ℝ P).direction`. -/
theorem isCombinatorialBall_faceOrderComplex_polytopeFaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hPpoly : IsConvexPolyhedron P) (hPcpt : IsCompact P) (hPne : P.Nonempty) :
    IsCombinatorialBall (faceOrderComplex (polytopeFaces P))
      (Module.finrank ℝ (affineSpan ℝ P).direction) :=
  (bruggesserMani_of_subspace (fullDimBruggesserMani _) hPpoly hPcpt hPne rfl).1

/-- **Bruggesser--Mani Combinatorial Sphere Theorem for Polytopes**: for any nonempty compact
convex polyhedron `P` with `1 ≤ Module.finrank ℝ (affineSpan ℝ P).direction`, the proper face order
complex `faceOrderComplex (polytopeProperFaces P)` is a combinatorial `(k - 1)`-sphere. -/
theorem isCombinatorialSphere_faceOrderComplex_polytopeProperFaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hPpoly : IsConvexPolyhedron P) (hPcpt : IsCompact P) (hPne : P.Nonempty)
    (hdim : 1 ≤ Module.finrank ℝ (affineSpan ℝ P).direction) :
    IsCombinatorialSphere (faceOrderComplex (polytopeProperFaces P))
      (Module.finrank ℝ (affineSpan ℝ P).direction - 1) :=
  ((bruggesserMani_of_subspace (fullDimBruggesserMani _) hPpoly hPcpt hPne rfl).2 hdim).1

/-- The `k`-dimensional pseudomanifold boundary of `faceOrderComplex (polytopeFaces P)` equals
`faceOrderComplex (polytopeProperFaces P)` whenever `1 ≤ k`. -/
theorem pseudomanifoldBoundary_faceOrderComplex_polytopeFaces {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P : Set E} (hPpoly : IsConvexPolyhedron P) (hPcpt : IsCompact P) (hPne : P.Nonempty)
    (hdim : 1 ≤ Module.finrank ℝ (affineSpan ℝ P).direction) :
    (faceOrderComplex (polytopeFaces P)).pseudomanifoldBoundary
        (Module.finrank ℝ (affineSpan ℝ P).direction) =
      faceOrderComplex (polytopeProperFaces P) :=
  ((bruggesserMani_of_subspace (fullDimBruggesserMani _) hPpoly hPcpt hPne rfl).2 hdim).2

end

end PaperLib
