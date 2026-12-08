module

public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope

import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Crosspolytope Facets, Barycentres, Facet Projection, and Canonical $2d$-Coverings

Codimension-$1$ extreme-face characterization `Convex.IsCrossPolytopeFacet`, facet
barycentres $c_\sigma$ and exact $\ell_1$-distances, facet intersections, parallel and
single-vertex-intersecting facets, the facet-projection inclusion
$F_\sigma \cap (\lambda K^d + u) \subseteq (1 - \lambda) v_k + \lambda F_\sigma$, the radial
star-covering reduction, the canonical $2d$-cover of $K^d$ at ratio $(d - 1) / d$, and Joós's
open conjectures on $\gamma_{2d + 3}(K^d)$ and $\gamma_{2d + 4}(K^d)$.

## Main declarations

- **Codimension-$1$ extreme faces & facet centres**: `Convex.IsCrossPolytopeFacet`,
  `Convex.isCrossPolytopeFacet_crossFacet`, `Convex.isCrossPolytopeFacet_iff_exists_crossFacet`,
  `Convex.crossFacetCenter`, `Convex.crossFacetCenter_mem_crossFacet`,
  `Convex.crossFacetCenter_eq_centerMass`, `Convex.crossFacetCenter_injective`,
  `Convex.l1Norm_crossFacetCenter_sub_crossVertex_same`,
  `Convex.l1Norm_crossFacetCenter_sub_crossVertex_opp`,
  `Convex.l1Norm_crossFacetCenter_sub_crossVertex_ge`, `Convex.l1Norm_crossFacetCenter_sub_eq`.
- **Facet intersections, parallel & vertex-adjacent facets**:
  `Convex.crossFacet_inter_eq_convexHull`, `Convex.AreParallelCrossFacets`,
  `Convex.areParallelCrossFacets_crossFacet_iff`, `Convex.crossFacet_inter_eq_singleton_iff`.
- **Facet projection, star covering & canonical $2d$-cover**:
  `Convex.l1Norm_sub_smul_crossVertex_of_mem_crossFacet`,
  `Convex.two_mul_one_sub_signVal_mul_le_add_l1Norm`,
  `Convex.one_sub_le_signVal_mul_of_crossVertex_mem`,
  `Convex.crossFacet_inter_homotheticCrossPolytope_subset`,
  `Convex.crossFacetCenter_not_mem_of_crossVertex_mem`,
  `Convex.unitCrossPolytope_subset_biUnion_of_zero_mem_of_crossFacet_subset`,
  `Convex.vertexShiftCenters`, `Convex.isHomotheticCover_unitCrossPolytope_two_mul`.
- **Open crosspolytope covering conjectures**:
  `Convex.CrossPolytopeCoveringConjectureTwoMulAddThree`,
  `Convex.coveringFunctional_unitCrossPolytope_two_mul_add_three_le`,
  `Convex.CrossPolytopeCoveringConjectureTwoMulAddFour`.
-/

public section

open Metric Set
open EuclideanSpace (l1Norm l1Norm_def l1Norm_neg l1Norm_smul l1Norm_nonneg)
open scoped Affine Pointwise Topology

namespace Convex

/-! ### 1. Geometric facet characterization -/

section GeometricFacets

/-- Geometric **facet** predicate for `unitCrossPolytope d`: nonempty convex extreme face of
affine dimension `d - 1` (`finrank (vectorSpan ℝ F) + 1 = d`). -/
@[expose]
def IsCrossPolytopeFacet {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsExtreme ℝ (unitCrossPolytope d) F ∧ Convex ℝ F ∧ F.Nonempty ∧
    Module.finrank ℝ (vectorSpan ℝ F) + 1 = d

theorem isCrossPolytopeFacet_def {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) :
    IsCrossPolytopeFacet F = (IsExtreme ℝ (unitCrossPolytope d) F ∧ Convex ℝ F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = d) := rfl

theorem isCrossPolytopeFacet_iff {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} :
    IsCrossPolytopeFacet F ↔ IsExtreme ℝ (unitCrossPolytope d) F ∧ Convex ℝ F ∧ F.Nonempty ∧
      Module.finrank ℝ (vectorSpan ℝ F) + 1 = d := Iff.rfl

/-- The empty set is never a facet of `unitCrossPolytope d`. -/
theorem not_isCrossPolytopeFacet_empty (d : ℕ) :
    ¬ IsCrossPolytopeFacet (∅ : Set (EuclideanSpace ℝ (Fin d))) := fun h ↦ by simpa using h.2.2.1

/-- `unitCrossPolytope d` is never a codimension-`1` facet of itself. -/
theorem not_isCrossPolytopeFacet_unitCrossPolytope (d : ℕ) :
    ¬ IsCrossPolytopeFacet (unitCrossPolytope d) := by
  rintro ⟨_, _, _, hdim⟩
  have htop : vectorSpan ℝ (unitCrossPolytope d) = ⊤ := eq_top_iff.mpr fun v _ ↦ by
    rw [show v = ∑ i : Fin d, v i • crossVertex i true by
      ext j; simp [Finset.sum_apply, crossVertex_apply]]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    simpa using vsub_mem_vectorSpan ℝ (crossVertex_mem_unitCrossPolytope i true)
      (zero_mem_unitCrossPolytope d)
  rw [htop, finrank_top, finrank_euclideanSpace, Fintype.card_fin] at hdim; omega

/-- For `1 ≤ d`, every octant simplex `crossFacet σ` satisfies `Convex.IsCrossPolytopeFacet`. -/
theorem isCrossPolytopeFacet_crossFacet {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    IsCrossPolytopeFacet (crossFacet σ) := by
  refine ⟨⟨crossFacet_subset_unitCrossPolytope σ,
    fun y hy z hz x hx ⟨c₁, c₂, hc₁, hc₂, hcsum, hcomb⟩ ↦ ?_⟩, convex_crossFacet σ,
    ⟨crossVertex ⟨0, hd⟩ (σ ⟨0, hd⟩), crossVertex_mem_crossFacet σ ⟨0, hd⟩⟩, ?_⟩
  · have hsum_x : ∑ i : Fin d, signVal (σ i) * x i = 1 := (mem_crossFacet_iff.mp hx).2
    have hlin : ∑ i : Fin d, signVal (σ i) * x i =
        c₁ * ∑ i : Fin d, signVal (σ i) * y i + c₂ * ∑ i : Fin d, signVal (σ i) * z i := by
      rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hy_le := (sum_signVal_mul_le_l1Norm σ y).trans (mem_unitCrossPolytope_iff.mp hy)
    have hz_le := (sum_signVal_mul_le_l1Norm σ z).trans (mem_unitCrossPolytope_iff.mp hz)
    exact mem_crossFacet_of_mem_unitCrossPolytope hy (by nlinarith)
  · have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    rw [crossFacet_eq_convexHull_vertices σ, ← direction_affineSpan, affineSpan_convexHull,
      direction_affineSpan]
    simpa using (affineIndependent_crossFacet_vertices σ).finrank_vectorSpan_add_one

private lemma mem_of_isExtreme_of_centerMass_mem {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {A F : Set E} (hA : Convex ℝ A) (hExt : IsExtreme ℝ A F) {t : Finset ι} {w : ι → ℝ}
    {z : ι → E} (hw_pos : ∀ a ∈ t, 0 < w a) (hw_sum : ∑ a ∈ t, w a = 1)
    (hzA : ∀ a ∈ t, z a ∈ A) (hcm : t.centerMass w z ∈ F) :
    ∀ a ∈ t, z a ∈ F := fun a hat ↦ by
  classical
  rcases (t.erase a).eq_empty_or_nonempty with hemp | hne
  · have ht_eq : t = {a} := by
      ext c; simp only [Finset.mem_singleton]
      exact ⟨fun hct ↦ by_contra fun hca ↦ Finset.notMem_empty c
        (hemp ▸ Finset.mem_erase.mpr ⟨hca, hct⟩), fun hca ↦ hca ▸ hat⟩
    rw [ht_eq, Finset.centerMass_singleton a z (hw_pos a hat).ne'] at hcm; exact hcm
  · let b : ℝ := ∑ c ∈ t.erase a, w c
    have hb_pos : 0 < b := Finset.sum_pos (fun c hc ↦ hw_pos c (Finset.erase_subset a t hc)) hne
    have hab : w a + b = 1 := by simpa [b, hw_sum] using Finset.add_sum_erase t w hat
    let y : E := (t.erase a).centerMass w z
    have hyA : y ∈ A := hA.centerMass_mem (fun c hc ↦ (hw_pos c (Finset.erase_subset a t hc)).le)
      hb_pos (fun c hc ↦ hzA c (Finset.erase_subset a t hc))
    refine hExt.left_mem_of_mem_openSegment (hzA a hat) hyA hcm ⟨w a, b, hw_pos a hat, hb_pos,
      hab, ?_⟩
    simp only [y, Finset.centerMass, hw_sum, inv_one, one_smul]
    rw [smul_smul, mul_inv_cancel₀ hb_pos.ne', one_smul, ← Finset.add_sum_erase _ _ hat]

private lemma finrank_vectorSpan_finset_image_add_one_le {α E : Type*} [AddCommGroup E]
    [Module ℝ E] (f : α → E) {S : Finset α} (hS : S.Nonempty) :
    Module.finrank ℝ (vectorSpan ℝ (f '' (S : Set α))) + 1 ≤ S.card := by
  classical
  have hpos : 1 ≤ S.card := Finset.one_le_card.mpr hS
  have hle := finrank_vectorSpan_image_finset_le ℝ f S (Nat.sub_add_cancel hpos).symm
  rw [Finset.coe_image] at hle; omega

/-- For `1 ≤ d`, `IsCrossPolytopeFacet F` holds iff `F = crossFacet σ` for some `σ`. -/
theorem isCrossPolytopeFacet_iff_exists_crossFacet {d : ℕ} (hd : 1 ≤ d)
    {F : Set (EuclideanSpace ℝ (Fin d))} :
    IsCrossPolytopeFacet F ↔ ∃ σ : Fin d → Bool, F = crossFacet σ := by
  classical
  refine ⟨fun ⟨hExt, hConv, hNe, hDim⟩ ↦ ?_,
    fun ⟨σ, hF⟩ ↦ hF ▸ isCrossPolytopeFacet_crossFacet hd σ⟩
  let V := Set.range fun p : Fin d × Bool ↦ crossVertex p.1 p.2
  have hFV_hull : F = convexHull ℝ (F ∩ V) := by
    refine Subset.antisymm (fun x hxF ↦ ?_) (convexHull_min inter_subset_left hConv)
    obtain ⟨ι, _, w, z, hw_nonneg, hw_sum, hzV, rfl⟩ := mem_convexHull_iff_exists_fintype.mp
      (unitCrossPolytope_eq_convexHull_crossVertices hd ▸ hExt.subset hxF)
    let t' : Finset ι := Finset.univ.filter fun a ↦ 0 < w a
    have hzero : ∀ a ∈ (Finset.univ : Finset ι), a ∉ t' → w a = 0 := fun a _ hat' ↦
      le_antisymm (not_lt.mp fun hpos ↦ hat' (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hpos⟩))
        (hw_nonneg a)
    have hw'_sum : ∑ a ∈ t', w a = 1 := hw_sum ▸ Finset.sum_subset (Finset.filter_subset _ _) hzero
    have hcm_eq : t'.centerMass w z = ∑ a : ι, w a • z a := by
      rw [Finset.centerMass_eq_of_sum_1 _ _ hw'_sum]
      exact Finset.sum_subset (Finset.filter_subset _ _) fun a ha hat' ↦ by
        rw [hzero a ha hat', zero_smul]
    have hzF := mem_of_isExtreme_of_centerMass_mem (convex_unitCrossPolytope d) hExt
      (fun a ha ↦ (Finset.mem_filter.mp ha).2) hw'_sum
      (fun a _ ↦ let ⟨p, hp⟩ := hzV a; hp ▸ crossVertex_mem_unitCrossPolytope p.1 p.2)
      (hcm_eq.symm ▸ hxF)
    exact hcm_eq ▸ Finset.centerMass_mem_convexHull t' (fun a ha ↦ (Finset.mem_filter.mp ha).2.le)
      (by rw [hw'_sum]; exact zero_lt_one) fun a ha ↦ ⟨hzF a ha, hzV a⟩
  have h0_notMem : (0 : EuclideanSpace ℝ (Fin d)) ∉ F := fun h0F ↦ by
    have hall : V ⊆ F := fun _ ⟨⟨i, b⟩, hEq⟩ ↦ hEq ▸
      hExt.left_mem_of_mem_openSegment (crossVertex_mem_unitCrossPolytope i b)
        (crossVertex_mem_unitCrossPolytope i (!b)) h0F
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
          by ext j; by_cases hji : j = i <;> simp [hji]⟩
    have hFK : F = unitCrossPolytope d := Subset.antisymm hExt.subset
      (unitCrossPolytope_eq_convexHull_crossVertices hd ▸ convexHull_min hall hConv)
    exact not_isCrossPolytopeFacet_unitCrossPolytope d (hFK ▸ ⟨hExt, hConv, hNe, hDim⟩)
  have hpair : ∀ i : Fin d, ¬ (crossVertex i true ∈ F ∧ crossVertex i false ∈ F) :=
    fun i ⟨ht, hf⟩ ↦ h0_notMem <| by
      rw [show (0 : EuclideanSpace ℝ (Fin d)) =
        (1 / 2 : ℝ) • crossVertex i true + (1 / 2 : ℝ) • crossVertex i false by
          ext j; by_cases hji : j = i <;> simp [hji]]
      exact hConv ht hf (by norm_num) (by norm_num) (by norm_num)
  set S : Finset (Fin d × Bool) := Finset.univ.filter fun p ↦ crossVertex p.1 p.2 ∈ F with hS_def
  have hS_img : (fun p : Fin d × Bool ↦ crossVertex p.1 p.2) '' (S : Set (Fin d × Bool)) =
      F ∩ V := by
    ext x; simp only [mem_image, Finset.mem_coe, hS_def, Finset.mem_filter, Finset.mem_univ,
      true_and, mem_inter_iff, V, mem_range]
    exact ⟨fun ⟨p, hpF, hpx⟩ ↦ ⟨hpx ▸ hpF, p, hpx⟩, fun ⟨hxF, p, hpx⟩ ↦ ⟨p, hpx.symm ▸ hxF, hpx⟩⟩
  have hS_ne : S.Nonempty := by
    by_contra hS_emp; rw [Finset.not_nonempty_iff_eq_empty] at hS_emp
    rw [hFV_hull, ← hS_img, hS_emp] at hNe; simp at hNe
  have hfst_inj : Set.InjOn Prod.fst (S : Set (Fin d × Bool)) := by
    rintro ⟨i, b₁⟩ hb₁ ⟨j, b₂⟩ hb₂ hij; dsimp only at hij; subst hij
    simp only [Finset.mem_coe, hS_def, Finset.mem_filter, Finset.mem_univ, true_and] at hb₁ hb₂
    cases b₁ <;> cases b₂
    · rfl
    · exact False.elim (hpair i ⟨hb₂, hb₁⟩)
    · exact False.elim (hpair i ⟨hb₁, hb₂⟩)
    · rfl
  have hS_le : S.card ≤ d := calc
    S.card = (S.image Prod.fst).card := (Finset.card_image_of_injOn hfst_inj).symm
    _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_le_univ _
    _ = d := Fintype.card_fin d
  have hspan_le : Module.finrank ℝ (vectorSpan ℝ F) + 1 ≤ S.card := by
    rw [hFV_hull, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan, ← hS_img]
    exact finrank_vectorSpan_finset_image_add_one_le _ hS_ne
  have hfst_univ : S.image Prod.fst = Finset.univ := Finset.eq_univ_of_card _
    (by rw [Finset.card_image_of_injOn hfst_inj, show S.card = d by omega, Fintype.card_fin])
  let σ : Fin d → Bool := fun i ↦ decide (crossVertex i true ∈ F)
  have hσ_mem : ∀ i : Fin d, (i, σ i) ∈ S := fun i ↦ by
    obtain ⟨⟨j, b⟩, hjb, hij⟩ := Finset.mem_image.mp (hfst_univ ▸ Finset.mem_univ i)
    dsimp only at hij; subst hij
    have hjb' : (j, b) ∈ Finset.univ.filter (fun p : Fin d × Bool ↦ crossVertex p.1 p.2 ∈ F) :=
      hS_def ▸ hjb
    have hjbF : crossVertex j b ∈ F := (Finset.mem_filter.mp hjb').2
    rw [hS_def]; cases b
    · have hnot : crossVertex j true ∉ F := fun ht ↦ hpair j ⟨ht, hjbF⟩; simp [σ, hnot, hjbF]
    · simp [σ, hjbF]
  refine ⟨σ, ?_⟩; rw [hFV_hull, crossFacet_eq_convexHull_vertices σ, ← hS_img]
  congr 1; ext x; simp only [mem_image, Finset.mem_coe, mem_range]
  exact ⟨fun ⟨p, hpS, hpx⟩ ↦ ⟨p.1, hpx ▸ congr_arg (fun q : Fin d × Bool ↦ crossVertex q.1 q.2)
    (hfst_inj (hσ_mem p.1) hpS rfl)⟩, fun ⟨i, hix⟩ ↦ ⟨(i, σ i), hσ_mem i, hix⟩⟩
end GeometricFacets

/-! ### 2. Facet centres, intersections, parallel and vertex-adjacent facets -/

section FacetCentresAndRelations
/-- Barycentre $c_\sigma = \frac{1}{d} \sum_{i=1}^d \sigma_i e_i$ of `crossFacet σ`. -/
@[expose]
noncomputable def crossFacetCenter {d : ℕ} (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ signVal (σ i) / (d : ℝ))

theorem crossFacetCenter_def {d : ℕ} (σ : Fin d → Bool) :
    crossFacetCenter σ = WithLp.toLp 2 (fun i ↦ signVal (σ i) / (d : ℝ)) := rfl

@[simp, grind =] theorem crossFacetCenter_apply {d : ℕ} (σ : Fin d → Bool) (i : Fin d) :
    crossFacetCenter σ i = signVal (σ i) / (d : ℝ) := rfl

/-- For `1 ≤ d`, `crossFacetCenter σ` belongs to `crossFacet σ`. -/
theorem crossFacetCenter_mem_crossFacet {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    crossFacetCenter σ ∈ crossFacet σ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine mem_crossFacet_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [crossFacetCenter_apply, mul_div_assoc', signVal_mul_self]
    exact div_nonneg zero_le_one hd_pos.le
  · simp_rw [crossFacetCenter_apply, mul_div_assoc', signVal_mul_self]; simp [hd_pos.ne']

/-- For `1 ≤ d`, `crossFacetCenter σ` is the uniform `Finset.centerMass` of `crossFacet σ`. -/
theorem crossFacetCenter_eq_centerMass {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    crossFacetCenter σ = (Finset.univ : Finset (Fin d)).centerMass (fun _ ↦ (1 : ℝ))
      (fun k ↦ crossVertex k (σ k)) := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  rw [← Finset.centerMass_smul_left Finset.univ (fun k ↦ crossVertex k (σ k)) (inv_ne_zero hd_ne),
    Finset.centerMass_eq_of_sum_1 Finset.univ _ (by simp [hd_ne])]
  ext i; simp [Finset.sum_apply, crossVertex_apply, div_eq_inv_mul]

/-- For `1 ≤ d`, `σ ↦ crossFacetCenter σ` is injective. -/
theorem crossFacetCenter_injective {d : ℕ} (hd : 1 ≤ d) :
    Function.Injective (crossFacetCenter (d := d)) := by
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  intro σ₁ σ₂ h; funext i
  have hi := congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) h
  simp only [crossFacetCenter_apply, div_left_inj₀ hd_ne] at hi; exact signVal_injective hi

private lemma sum_erase_abs_crossFacetCenter_sub_crossVertex {d : ℕ} (hd : 1 ≤ d)
    (σ : Fin d → Bool) (k : Fin d) (b : Bool) :
    ∑ i ∈ Finset.univ.erase k, |(crossFacetCenter σ - crossVertex k b) i| = ((d : ℝ) - 1) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hcongr : ∀ i ∈ Finset.univ.erase k,
      |(crossFacetCenter σ - crossVertex k b) i| = 1 / (d : ℝ) := fun i hi ↦ by
    simp only [PiLp.sub_apply, crossFacetCenter_apply, crossVertex_apply,
      (Finset.mem_erase.mp hi).1, ↓reduceIte, sub_zero, abs_div, abs_signVal, abs_of_pos hd_pos]
  rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hd, Nat.cast_one]; ring

/-- For `1 ≤ d`, `l1Norm (crossFacetCenter σ - crossVertex k (σ k)) = 2 * (d - 1) / d`. -/
theorem l1Norm_crossFacetCenter_sub_crossVertex_same {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool)
    (k : Fin d) : l1Norm (crossFacetCenter σ - crossVertex k (σ k)) = 2 * ((d : ℝ) - 1) / d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    sum_erase_abs_crossFacetCenter_sub_crossVertex hd]
  simp only [PiLp.sub_apply, crossFacetCenter_apply, crossVertex_apply, ↓reduceIte]
  rw [show signVal (σ k) / (d : ℝ) - signVal (σ k) = signVal (σ k) * (-(((d : ℝ) - 1) / d)) by
      field_simp [hd_pos.ne']; ring,
    abs_mul, abs_signVal, one_mul, abs_neg, abs_of_nonneg (div_nonneg (by linarith) hd_pos.le)]
  ring

/-- For `1 ≤ d`, `l1Norm (crossFacetCenter σ - crossVertex k (!σ k)) = 2`. -/
theorem l1Norm_crossFacetCenter_sub_crossVertex_opp {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool)
    (k : Fin d) : l1Norm (crossFacetCenter σ - crossVertex k (!σ k)) = 2 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k),
    sum_erase_abs_crossFacetCenter_sub_crossVertex hd]
  simp only [PiLp.sub_apply, crossFacetCenter_apply, crossVertex_apply, ↓reduceIte, signVal_not]
  rw [show signVal (σ k) / (d : ℝ) - -signVal (σ k) = signVal (σ k) * (((d : ℝ) + 1) / d) by
      field_simp [hd_pos.ne']; ring,
    abs_mul, abs_signVal, one_mul, abs_of_pos (by positivity)]; field_simp [hd_pos.ne']; ring

/-- For `1 ≤ d`, `2 * (d - 1) / d ≤ l1Norm (crossFacetCenter σ - crossVertex i b)`. -/
theorem l1Norm_crossFacetCenter_sub_crossVertex_ge {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool)
    (i : Fin d) (b : Bool) :
    2 * ((d : ℝ) - 1) / d ≤ l1Norm (crossFacetCenter σ - crossVertex i b) := by
  by_cases hb : b = σ i
  · subst hb; rw [l1Norm_crossFacetCenter_sub_crossVertex_same hd]
  · have hb' : b = !σ i := by cases b <;> cases hσ : σ i <;> simp_all
    rw [hb', l1Norm_crossFacetCenter_sub_crossVertex_opp hd, div_le_iff₀ (Nat.cast_pos.mpr hd)]
    linarith

/-- Exact $\ell_1$-distance between two facet centres (`1 ≤ d`) via sign-vector Hamming distance. -/
theorem l1Norm_crossFacetCenter_sub_eq {d : ℕ} (hd : 1 ≤ d) (σ₁ σ₂ : Fin d → Bool) :
    l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) =
      (2 / (d : ℝ)) * (Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i)).card := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [l1Norm_def]
  have hterm : ∀ i : Fin d, |(crossFacetCenter σ₁ - crossFacetCenter σ₂) i| =
      if σ₁ i ≠ σ₂ i then 2 / (d : ℝ) else 0 := fun i ↦ by
    simp only [PiLp.sub_apply, crossFacetCenter_apply, ← sub_div, abs_div, abs_of_pos hd_pos]
    cases σ₁ i <;> cases σ₂ i <;> norm_num
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- `crossFacet σ₁ ∩ crossFacet σ₂` is the convex hull of shared vertices `{σ₁ i = σ₂ i}`. -/
theorem crossFacet_inter_eq_convexHull {d : ℕ} (σ₁ σ₂ : Fin d → Bool) :
    crossFacet σ₁ ∩ crossFacet σ₂ =
      convexHull ℝ ((fun i ↦ crossVertex i (σ₁ i)) '' {i : Fin d | σ₁ i = σ₂ i}) := by
  refine Subset.antisymm (fun x ⟨hx₁, hx₂⟩ ↦ ?_)
    (convexHull_min ?_ ((convex_crossFacet σ₁).inter (convex_crossFacet σ₂)))
  · rw [mem_crossFacet_iff] at hx₁ hx₂
    let S : Finset (Fin d) := Finset.univ.filter fun i ↦ σ₁ i = σ₂ i
    let w : Fin d → ℝ := fun i ↦ signVal (σ₁ i) * x i
    have hzero : ∀ i : Fin d, i ∉ S → x i = 0 := fun i hiS ↦ by
      have hne : σ₁ i ≠ σ₂ i := fun heq ↦ hiS (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
      have h2 : σ₂ i = !σ₁ i := by cases h1 : σ₁ i <;> cases h2' : σ₂ i <;> simp_all
      have hn1 := hx₁.1 i; have hn2 := hx₂.1 i; rw [h2, signVal_not, neg_mul] at hn2
      exact (mul_eq_zero.mp (le_antisymm (by linarith) hn1)).resolve_left (signVal_ne_zero (σ₁ i))
    have hw_sum : ∑ i ∈ S, w i = 1 :=
      hx₁.2 ▸ Finset.sum_subset (Finset.filter_subset _ _) fun i _ hiS ↦ by simp [w, hzero i hiS]
    have hcm : S.centerMass w (fun i ↦ crossVertex i (σ₁ i)) = x := by
      rw [Finset.centerMass_eq_of_sum_1 S _ hw_sum]; ext j
      simp only [WithLp.ofLp_sum, Finset.sum_apply]
      by_cases hjS : j ∈ S
      · rw [Finset.sum_eq_single j
          (fun i _ hij ↦ by simp [crossVertex_apply, hij.symm]) (fun hj ↦ absurd hjS hj)]
        simp [w, crossVertex_apply, mul_comm (signVal (σ₁ j) * x j) (signVal (σ₁ j)), ← mul_assoc]
      · rw [Finset.sum_eq_zero fun i hiS ↦ by
          have hji : j ≠ i := fun hji ↦ hjS (hji ▸ hiS)
          simp [crossVertex_apply, hji], hzero j hjS]
    exact hcm ▸ Finset.centerMass_mem_convexHull S (fun i _ ↦ hx₁.1 i)
      (by rw [hw_sum]; exact zero_lt_one) fun i hiS ↦ ⟨i, (Finset.mem_filter.mp hiS).2, rfl⟩
  · rintro _ ⟨i, hi, rfl⟩; rw [mem_ofPred_eq] at hi
    refine ⟨crossVertex_mem_crossFacet σ₁ i, ?_⟩; dsimp only; rw [hi]
    exact crossVertex_mem_crossFacet σ₂ i

/-- Distinct subsets `F₁, F₂` with parallel affine spans (`affineSpan ℝ F₁ ∥ affineSpan ℝ F₂`);
note this predicate does not itself require `IsCrossPolytopeFacet`. -/
@[expose]
def AreParallelCrossFacets {d : ℕ} (F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  F₁ ≠ F₂ ∧ affineSpan ℝ F₁ ∥ affineSpan ℝ F₂

theorem areParallelCrossFacets_def {d : ℕ} (F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))) :
    AreParallelCrossFacets F₁ F₂ = (F₁ ≠ F₂ ∧ affineSpan ℝ F₁ ∥ affineSpan ℝ F₂) := rfl

theorem areParallelCrossFacets_iff {d : ℕ} {F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))} :
    AreParallelCrossFacets F₁ F₂ ↔ F₁ ≠ F₂ ∧ affineSpan ℝ F₁ ∥ affineSpan ℝ F₂ := Iff.rfl

/-- No set `F` is parallel to itself under `Convex.AreParallelCrossFacets`. -/
theorem not_areParallelCrossFacets_self {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) :
    ¬ AreParallelCrossFacets F F := fun h ↦ h.1 rfl

private def signFunctional {d : ℕ} (σ : Fin d → Bool) : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ where
  toFun v := ∑ i : Fin d, signVal (σ i) * v i
  map_add' u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.add_apply]; ring
  map_smul' c v := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul]; ring

private lemma signFunctional_crossVertex {d : ℕ} (σ : Fin d → Bool) (k : Fin d) (b : Bool) :
    signFunctional σ (crossVertex k b) = signVal (σ k) * signVal b := by
  change ∑ i : Fin d, signVal (σ i) * crossVertex k b i = signVal (σ k) * signVal b
  rw [Finset.sum_eq_single k (fun i _ hik ↦ by simp [hik]) (by simp)]; simp

private lemma vectorSpan_crossFacet_eq_ker {d : ℕ} (hd : 1 ≤ d) (σ : Fin d → Bool) :
    vectorSpan ℝ (crossFacet σ) = LinearMap.ker (signFunctional σ) := by
  refine le_antisymm ?_ fun v hv ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]; rintro _ ⟨x, hx, y, hy, rfl⟩
    dsimp only; rw [SetLike.mem_coe, LinearMap.mem_ker, vsub_eq_sub, map_sub]
    change (∑ i : Fin d, signVal (σ i) * x i) - ∑ i : Fin d, signVal (σ i) * y i = 0
    rw [(mem_crossFacet_iff.mp hx).2, (mem_crossFacet_iff.mp hy).2, sub_self]
  · rw [LinearMap.mem_ker] at hv; change ∑ i : Fin d, signVal (σ i) * v i = 0 at hv
    let i₀ : Fin d := ⟨0, hd⟩
    rw [show v = ∑ j : Fin d, (signVal (σ j) * v j) •
        (crossVertex j (σ j) -ᵥ crossVertex i₀ (σ i₀)) by
      simp_rw [vsub_eq_sub, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hv, zero_smul,
        sub_zero, sum_signVal_mul_smul_crossVertex]]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (vsub_mem_vectorSpan ℝ (crossVertex_mem_crossFacet σ j) (crossVertex_mem_crossFacet σ i₀))

/-- For `1 ≤ d`, `crossFacet σ₁` and `crossFacet σ₂` are parallel iff `∀ i, σ₁ i ≠ σ₂ i`. -/
theorem areParallelCrossFacets_crossFacet_iff {d : ℕ} (hd : 1 ≤ d) {σ₁ σ₂ : Fin d → Bool} :
    AreParallelCrossFacets (crossFacet σ₁) (crossFacet σ₂) ↔ ∀ i : Fin d, σ₁ i ≠ σ₂ i := by
  rw [areParallelCrossFacets_iff]
  refine ⟨fun ⟨hne, hpar⟩ j hj ↦ ?_, fun hall ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (fun h ↦ hne (congr_arg crossFacet h))
    have hdir := hpar.direction_eq
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_crossFacet_eq_ker hd σ₁,
      vectorSpan_crossFacet_eq_ker hd σ₂] at hdir
    have hv_mem : crossVertex j (σ₁ j) -ᵥ crossVertex i₀ (σ₁ i₀) ∈
        LinearMap.ker (signFunctional σ₂) := by
      rw [← hdir, ← vectorSpan_crossFacet_eq_ker hd σ₁]
      exact vsub_mem_vectorSpan ℝ (crossVertex_mem_crossFacet σ₁ j)
        (crossVertex_mem_crossFacet σ₁ i₀)
    have h2_i0 : σ₂ i₀ = !σ₁ i₀ := by cases h1 : σ₁ i₀ <;> cases h2 : σ₂ i₀ <;> simp_all
    rw [LinearMap.mem_ker, vsub_eq_sub, map_sub, signFunctional_crossVertex,
      signFunctional_crossVertex, hj, h2_i0] at hv_mem
    simp at hv_mem
  · exact fun heq ↦ hall ⟨0, hd⟩ (congr_fun (crossFacet_injective heq) ⟨0, hd⟩)
  · rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
    have hne1 : (crossFacet σ₁).Nonempty :=
      ⟨crossVertex ⟨0, hd⟩ (σ₁ ⟨0, hd⟩), crossVertex_mem_crossFacet σ₁ ⟨0, hd⟩⟩
    have hne2 : (crossFacet σ₂).Nonempty :=
      ⟨crossVertex ⟨0, hd⟩ (σ₂ ⟨0, hd⟩), crossVertex_mem_crossFacet σ₂ ⟨0, hd⟩⟩
    refine ⟨?_, by simp [affineSpan_eq_bot, hne1.ne_empty, hne2.ne_empty]⟩
    rw [direction_affineSpan, direction_affineSpan, vectorSpan_crossFacet_eq_ker hd σ₁,
      vectorSpan_crossFacet_eq_ker hd σ₂]
    have hneg : signFunctional σ₂ = -signFunctional σ₁ := by
      ext v; simp only [signFunctional, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne_i := hall i
      have h2 : σ₂ i = !σ₁ i := by cases h1 : σ₁ i <;> cases h2' : σ₂ i <;> simp_all
      simp [h2]
    rw [hneg, LinearMap.ker_neg]

/-- `crossFacet σ₁ ∩ crossFacet σ₂` is a singleton iff `σ₁` and `σ₂` agree on `1` coordinate. -/
theorem crossFacet_inter_eq_singleton_iff {d : ℕ} {σ₁ σ₂ : Fin d → Bool} :
    (∃ v, crossFacet σ₁ ∩ crossFacet σ₂ = {v}) ↔
      (Finset.univ.filter (fun i : Fin d ↦ σ₁ i = σ₂ i)).card = 1 := by
  set S : Finset (Fin d) := Finset.univ.filter fun i ↦ σ₁ i = σ₂ i with hS_def
  have hcoe : {i : Fin d | σ₁ i = σ₂ i} = (S : Set (Fin d)) := by ext i; simp [hS_def]
  rw [crossFacet_inter_eq_convexHull σ₁ σ₂, hcoe]
  refine ⟨fun ⟨v, hv⟩ ↦ ?_, fun hcard ↦ ?_⟩
  · by_contra hne
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [Finset.card_eq_zero.mp h0] at hv; simp at hv
    · obtain ⟨i, hiS, j, hjS, hij⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      have hvi : crossVertex i (σ₁ i) ∈ ({v} : Set (EuclideanSpace ℝ (Fin d))) :=
        hv ▸ subset_convexHull ℝ _ ⟨i, hiS, rfl⟩
      have hvj : crossVertex j (σ₁ j) ∈ ({v} : Set (EuclideanSpace ℝ (Fin d))) :=
        hv ▸ subset_convexHull ℝ _ ⟨j, hjS, rfl⟩
      have heq : crossVertex i (σ₁ i) = crossVertex j (σ₁ j) :=
        (mem_singleton_iff.mp hvi).trans (mem_singleton_iff.mp hvj).symm
      exact hij (congr_arg Prod.fst (@crossVertex_injective d (i, σ₁ i) (j, σ₁ j) heq))
  · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp hcard
    exact ⟨crossVertex k (σ₁ k), by rw [hk, Finset.coe_singleton, image_singleton,
      convexHull_singleton]⟩
end FacetCentresAndRelations

/-! ### 3. Facet-projection inclusion, radial star-covering, and canonical $2d$-cover -/

section FacetProjectionAndStarCover
/-- Exact $\ell_1$-distance from `x ∈ crossFacet σ` to `c • crossVertex k (σ k)`. -/
theorem l1Norm_sub_smul_crossVertex_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) (k : Fin d) (c : ℝ) :
    l1Norm (x - c • crossVertex k (σ k)) =
      |signVal (σ k) * x k - c| + (1 - signVal (σ k) * x k) := by
  rw [mem_crossFacet_iff] at hx
  rw [l1Norm_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hk_term : |(x - c • crossVertex k (σ k)) k| = |signVal (σ k) * x k - c| := by
    simp only [PiLp.sub_apply, PiLp.smul_apply, crossVertex_apply, ↓reduceIte, smul_eq_mul]
    rw [abs_eq_abs_signVal_mul (σ k), mul_sub, mul_left_comm (signVal (σ k)) c (signVal (σ k)),
      signVal_mul_self, mul_one]
  have hrest : ∑ i ∈ Finset.univ.erase k, |(x - c • crossVertex k (σ k)) i| =
      1 - signVal (σ k) * x k := by
    have hcongr : ∀ i ∈ Finset.univ.erase k,
        |(x - c • crossVertex k (σ k)) i| = signVal (σ i) * x i := fun i hi ↦ by
      simp only [PiLp.sub_apply, PiLp.smul_apply, crossVertex_apply, (Finset.mem_erase.mp hi).1,
        ↓reduceIte, smul_eq_mul, mul_zero, sub_zero]
      exact abs_eq_signVal_mul_of_nonneg (hx.1 i)
    rw [Finset.sum_congr rfl hcongr]
    have hsplit := Finset.add_sum_erase Finset.univ (fun i : Fin d ↦ signVal (σ i) * x i)
      (Finset.mem_univ k)
    linarith [hx.2]
  rw [hk_term, hrest]

private lemma l1Norm_sub_crossVertex_of_mem_crossFacet {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) (k : Fin d) :
    l1Norm (x - crossVertex k (σ k)) = 2 * (1 - signVal (σ k) * x k) := by
  have hxk_le : signVal (σ k) * x k ≤ 1 := (mem_crossFacet_iff.mp hx).2 ▸
    Finset.single_le_sum (fun i _ ↦ (mem_crossFacet_iff.mp hx).1 i) (Finset.mem_univ k)
  have h1 := l1Norm_sub_smul_crossVertex_of_mem_crossFacet hx k 1
  rw [one_smul, ← abs_neg, neg_sub, abs_of_nonneg (sub_nonneg.mpr hxk_le)] at h1; linarith

/-- For `x ∈ crossFacet σ`, `2 * (1 - signVal (σ k) * x k) ≤ l1Norm (x - u) + l1Norm (v_k - u)`. -/
theorem two_mul_one_sub_signVal_mul_le_add_l1Norm {d : ℕ} {σ : Fin d → Bool}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ crossFacet σ) (k : Fin d)
    (u : EuclideanSpace ℝ (Fin d)) :
    2 * (1 - signVal (σ k) * x k) ≤ l1Norm (x - u) + l1Norm (crossVertex k (σ k) - u) := by
  calc 2 * (1 - signVal (σ k) * x k)
      = l1Norm (x - crossVertex k (σ k)) := (l1Norm_sub_crossVertex_of_mem_crossFacet hx k).symm
    _ ≤ l1Norm (x - u) + l1Norm (u - crossVertex k (σ k)) := l1Norm_triangle _ _ _
    _ = l1Norm (x - u) + l1Norm (crossVertex k (σ k) - u) := by rw [l1Norm_sub_comm u]

/-- If `x ∈ crossFacet σ` and `crossVertex k (σ k)` lie in `homotheticCrossPolytope lam u`,
then `1 - lam ≤ signVal (σ k) * x k`. -/
theorem one_sub_le_signVal_mul_of_crossVertex_mem {d : ℕ} {σ : Fin d → Bool}
    {x u : EuclideanSpace ℝ (Fin d)} {lam : ℝ} {k : Fin d} (hx : x ∈ crossFacet σ)
    (hxu : x ∈ homotheticCrossPolytope lam u)
    (hvu : crossVertex k (σ k) ∈ homotheticCrossPolytope lam u) :
    1 - lam ≤ signVal (σ k) * x k := by
  rw [mem_homotheticCrossPolytope_iff] at hxu hvu
  linarith [two_mul_one_sub_signVal_mul_le_add_l1Norm hx k u]

/-- **Facet-projection inclusion** on `crossFacet σ ∩ homotheticCrossPolytope lam u` (`0 < lam`). -/
theorem crossFacet_inter_homotheticCrossPolytope_subset {d : ℕ} {σ : Fin d → Bool} {lam : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} {k : Fin d} (hlam : 0 < lam)
    (hvu : crossVertex k (σ k) ∈ homotheticCrossPolytope lam u) :
    crossFacet σ ∩ homotheticCrossPolytope lam u ⊆
      homotheticTranslate (crossFacet σ) lam ((1 - lam) • crossVertex k (σ k)) := by
  rintro x ⟨hx, hxu⟩
  have hxk : 1 - lam ≤ signVal (σ k) * x k := one_sub_le_signVal_mul_of_crossVertex_mem hx hxu hvu
  rw [mem_crossFacet_iff] at hx
  let y := lam⁻¹ • (x - (1 - lam) • crossVertex k (σ k))
  have hterm : ∀ i : Fin d, signVal (σ i) * y i =
      lam⁻¹ * (signVal (σ i) * x i - if i = k then 1 - lam else 0) := fun i ↦ by
    simp only [y, PiLp.smul_apply, PiLp.sub_apply, crossVertex_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      rw [show signVal (σ i) * (lam⁻¹ * (x i - (1 - lam) * signVal (σ i))) =
          lam⁻¹ * (signVal (σ i) * x i - (1 - lam) * (signVal (σ i) * signVal (σ i))) by ring,
        signVal_mul_self, mul_one]
    · simp only [hik, ↓reduceIte, mul_zero, sub_zero]; ring
  refine mem_homotheticTranslate_iff.mpr ⟨y, mem_crossFacet_iff.mpr ⟨fun i ↦ ?_, ?_⟩, ?_⟩
  · rw [hterm i]; refine mul_nonneg (inv_nonneg.mpr hlam.le) ?_
    by_cases hik : i = k <;> simp [hik, sub_nonneg, hxk, hx.1 i]
  · simp_rw [hterm]; rw [← Finset.mul_sum, Finset.sum_sub_distrib, hx.2]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; field_simp [hlam.ne']; ring
  · dsimp only [y]; rw [smul_inv_smul₀ hlam.ne', add_sub_cancel]

/-- For `1 ≤ d` and `lam < (d - 1) / d`, a translate containing `crossVertex i b` contains no
`crossFacetCenter σ`. -/
theorem crossFacetCenter_not_mem_of_crossVertex_mem {d : ℕ} (hd : 1 ≤ d) {lam : ℝ}
    (hlam : lam < ((d : ℝ) - 1) / d) {u : EuclideanSpace ℝ (Fin d)} {i : Fin d} {b : Bool}
    (hvu : crossVertex i b ∈ homotheticCrossPolytope lam u) {σ : Fin d → Bool} :
    crossFacetCenter σ ∉ homotheticCrossPolytope lam u := fun hcu ↦ by
  rw [mem_homotheticCrossPolytope_iff] at hvu hcu
  have hge : 2 * ((d : ℝ) - 1) / d ≤ 2 * lam := calc
    2 * ((d : ℝ) - 1) / d ≤ l1Norm (crossFacetCenter σ - crossVertex i b) :=
      l1Norm_crossFacetCenter_sub_crossVertex_ge hd σ i b
    _ ≤ l1Norm (crossFacetCenter σ - u) + l1Norm (u - crossVertex i b) := l1Norm_triangle _ _ _
    _ = l1Norm (crossFacetCenter σ - u) + l1Norm (crossVertex i b - u) := by rw [l1Norm_sub_comm u]
    _ ≤ lam + lam := add_le_add hcu hvu
    _ = 2 * lam := by ring
  rw [mul_div_assoc] at hge; linarith

/-- **Radial star-covering reduction** (`1 ≤ d`) from `0` and all facets `crossFacet σ` to
`unitCrossPolytope d`. -/
theorem unitCrossPolytope_subset_biUnion_of_zero_mem_of_crossFacet_subset {d : ℕ} (hd : 1 ≤ d)
    {lam : ℝ} {X : Set (EuclideanSpace ℝ (Fin d))}
    (h0 : ∀ u ∈ X, (0 : EuclideanSpace ℝ (Fin d)) ∈ homotheticCrossPolytope lam u)
    (hF : ∀ σ : Fin d → Bool, crossFacet σ ⊆ ⋃ u ∈ X, homotheticCrossPolytope lam u) :
    unitCrossPolytope d ⊆ ⋃ u ∈ X, homotheticCrossPolytope lam u := by
  obtain ⟨u₀, hu₀, -⟩ := mem_iUnion₂.mp
    (hF (fun _ ↦ true) (crossVertex_mem_crossFacet (fun _ ↦ true) ⟨0, hd⟩))
  intro x hx; by_cases hx0 : x = 0
  · subst hx0; exact mem_iUnion₂.mpr ⟨u₀, hu₀, h0 u₀ hu₀⟩
  · rw [mem_unitCrossPolytope_iff] at hx
    have hl1_pos : 0 < l1Norm x :=
      lt_of_le_of_ne (l1Norm_nonneg x) (Ne.symm (l1Norm_eq_zero_iff.not.mpr hx0))
    let y := (l1Norm x)⁻¹ • x
    have hy_fr : y ∈ frontier (unitCrossPolytope d) := by
      rw [frontier_unitCrossPolytope_eq hd, mem_ofPred_eq, l1Norm_smul,
        abs_of_pos (inv_pos.mpr hl1_pos), inv_mul_cancel₀ hl1_pos.ne']
    rw [frontier_unitCrossPolytope_eq_iUnion_crossFacet hd] at hy_fr
    obtain ⟨σ, hyσ⟩ := mem_iUnion.mp hy_fr
    obtain ⟨u, huX, hyu⟩ := mem_iUnion₂.mp (hF σ hyσ)
    refine mem_iUnion₂.mpr ⟨u, huX, ?_⟩
    rw [← show (1 - l1Norm x) • (0 : EuclideanSpace ℝ (Fin d)) + l1Norm x • y = x by
      simp only [y, smul_zero, zero_add]; exact smul_inv_smul₀ hl1_pos.ne' x]
    exact (convex_homotheticCrossPolytope lam u) (h0 u huX) hyu (sub_nonneg.mpr hx) hl1_pos.le
      (sub_add_cancel 1 (l1Norm x))

/-- Finite set of `2d` vertex-shifted centres `{c • crossVertex i b | i : Fin d, b : Bool}`. -/
@[expose]
noncomputable def vertexShiftCenters (d : ℕ) (c : ℝ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  @Finset.image _ _ (Classical.decEq _) (fun p : Fin d × Bool ↦ c • crossVertex p.1 p.2)
    Finset.univ

theorem vertexShiftCenters_def (d : ℕ) (c : ℝ) :
    vertexShiftCenters d c =
      @Finset.image _ _ (Classical.decEq _) (fun p : Fin d × Bool ↦ c • crossVertex p.1 p.2)
        Finset.univ := rfl

@[simp, grind =] theorem mem_vertexShiftCenters_iff {d : ℕ} {c : ℝ}
    {u : EuclideanSpace ℝ (Fin d)} :
    u ∈ vertexShiftCenters d c ↔ ∃ i : Fin d, ∃ b : Bool, c • crossVertex i b = u := by
  simp [vertexShiftCenters_def, @Finset.mem_image _ _ (Classical.decEq _)]

/-- `(vertexShiftCenters d c).card ≤ 2 * d` for all `d : ℕ` and `c : ℝ`. -/
theorem card_vertexShiftCenters_le (d : ℕ) (c : ℝ) :
    (vertexShiftCenters d c).card ≤ 2 * d := by
  rw [vertexShiftCenters_def]
  exact (@Finset.card_image_le _ _ _ _ (Classical.decEq _)).trans (by simp [Nat.mul_comm])

/-- **Canonical $2d$-cover** (`2 ≤ d`): `vertexShiftCenters d (1 / d)` covers `unitCrossPolytope d`
at ratio `(d - 1) / d`. -/
theorem isHomotheticCover_unitCrossPolytope_two_mul {d : ℕ} (hd : 2 ≤ d) :
    IsHomotheticCover (unitCrossPolytope d) (2 * d) (((d : ℝ) - 1) / d)
      (vertexShiftCenters d (1 / (d : ℝ))) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlam : 0 < ((d : ℝ) - 1) / d := div_pos (by linarith) hd_pos
  refine (isHomotheticCover_unitCrossPolytope_iff hlam).mpr ⟨card_vertexShiftCenters_le d _, ?_⟩
  refine unitCrossPolytope_subset_biUnion_of_zero_mem_of_crossFacet_subset hd1 (fun u hu ↦ ?_)
    fun σ x hx ↦ ?_
  · obtain ⟨i, b, rfl⟩ := mem_vertexShiftCenters_iff.mp hu
    rw [mem_homotheticCrossPolytope_iff, zero_sub, l1Norm_neg, l1Norm_smul, l1Norm_crossVertex,
      mul_one, abs_of_pos (div_pos zero_lt_one hd_pos), div_le_div_iff_of_pos_right hd_pos]
    linarith
  · have hex_k : ∃ k : Fin d, 1 / (d : ℝ) ≤ signVal (σ k) * x k := by
      by_contra hall; push Not at hall
      have hlt := Finset.sum_lt_sum_of_nonempty ⟨⟨0, hd1⟩, Finset.mem_univ _⟩ fun i _ ↦ hall i
      simp only [(mem_crossFacet_iff.mp hx).2, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hlt
      rw [mul_one_div_cancel hd_pos.ne'] at hlt; exact lt_irrefl (1 : ℝ) hlt
    obtain ⟨k, hk⟩ := hex_k
    refine mem_iUnion₂.mpr ⟨(1 / (d : ℝ)) • crossVertex k (σ k),
      mem_vertexShiftCenters_iff.mpr ⟨k, σ k, rfl⟩, ?_⟩
    rw [mem_homotheticCrossPolytope_iff, l1Norm_sub_smul_crossVertex_of_mem_crossFacet hx k,
      abs_of_nonneg (sub_nonneg.mpr hk)]
    exact (show signVal (σ k) * x k - 1 / (d : ℝ) + (1 - signVal (σ k) * x k) =
      ((d : ℝ) - 1) / d by field_simp [hd_pos.ne']; ring).le
end FacetProjectionAndStarCover

/-! ### 4. Open crosspolytope covering conjectures -/

section OpenConjectures
/-- **Joós's `(2d + 3)` Crosspolytope Covering Conjecture** (Joós 2023): for all `6 ≤ d`,
`coveringFunctional (unitCrossPolytope d) (2 * d + 3) = (d - 1) / d`. -/
@[expose]
def CrossPolytopeCoveringConjectureTwoMulAddThree : Prop :=
  ∀ d : ℕ, 6 ≤ d → coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d

theorem crossPolytopeCoveringConjectureTwoMulAddThree_def :
    CrossPolytopeCoveringConjectureTwoMulAddThree =
      (∀ d : ℕ, 6 ≤ d →
        coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d) := rfl

theorem crossPolytopeCoveringConjectureTwoMulAddThree_iff :
    CrossPolytopeCoveringConjectureTwoMulAddThree ↔
      ∀ d : ℕ, 6 ≤ d →
        coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d := Iff.rfl

/-- Unconditional upper bound `coveringFunctional (unitCrossPolytope d) (2 * d + 3) ≤ (d - 1) / d`
for `2 ≤ d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_three_le {d : ℕ} (hd : 2 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 3) ≤ ((d : ℝ) - 1) / d :=
  (coveringFunctional_anti (unitCrossPolytope d) (by omega : 1 ≤ 2 * d) (by omega)).trans
    (coveringFunctional_le_of_isHomotheticCover (isHomotheticCover_unitCrossPolytope_two_mul hd))

/-- Conditional lower bound on `(2 * d + 3)`-covers under
`Convex.CrossPolytopeCoveringConjectureTwoMulAddThree` (`6 ≤ d`). -/
theorem CrossPolytopeCoveringConjectureTwoMulAddThree.le_of_isHomotheticCover
    (h : CrossPolytopeCoveringConjectureTwoMulAddThree) {d : ℕ} (hd : 6 ≤ d) {lam : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : IsHomotheticCover (unitCrossPolytope d) (2 * d + 3) lam X) :
    ((d : ℝ) - 1) / d ≤ lam :=
  (h d hd) ▸ coveringFunctional_le_of_isHomotheticCover hcov

/-- **Joós's `(2d + 4)` Crosspolytope Covering Conjecture** (Joós 2023): for all `5 ≤ d`,
`coveringFunctional (unitCrossPolytope d) (2 * d + 4) = (2 * d - 3) / (2 * d - 1)`. -/
@[expose]
def CrossPolytopeCoveringConjectureTwoMulAddFour : Prop :=
  ∀ d : ℕ, 5 ≤ d →
    coveringFunctional (unitCrossPolytope d) (2 * d + 4) = (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1)

theorem crossPolytopeCoveringConjectureTwoMulAddFour_def :
    CrossPolytopeCoveringConjectureTwoMulAddFour =
      (∀ d : ℕ, 5 ≤ d → coveringFunctional (unitCrossPolytope d) (2 * d + 4) =
        (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1)) := rfl

theorem crossPolytopeCoveringConjectureTwoMulAddFour_iff :
    CrossPolytopeCoveringConjectureTwoMulAddFour ↔
      ∀ d : ℕ, 5 ≤ d → coveringFunctional (unitCrossPolytope d) (2 * d + 4) =
        (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := Iff.rfl

/-- Conditional lower bound on `(2 * d + 4)`-covers under
`Convex.CrossPolytopeCoveringConjectureTwoMulAddFour` (`5 ≤ d`). -/
theorem CrossPolytopeCoveringConjectureTwoMulAddFour.le_of_isHomotheticCover
    (h : CrossPolytopeCoveringConjectureTwoMulAddFour) {d : ℕ} (hd : 5 ≤ d) {lam : ℝ}
    {X : Finset (EuclideanSpace ℝ (Fin d))}
    (hcov : IsHomotheticCover (unitCrossPolytope d) (2 * d + 4) lam X) :
    (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) ≤ lam :=
  (h d hd) ▸ coveringFunctional_le_of_isHomotheticCover hcov
end OpenConjectures

end Convex
