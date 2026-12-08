module

public import PaperLib.AlgebraicTopology.SimplicialComplex.BiasedDerived
public import PaperLib.AlgebraicTopology.SimplicialComplex.TriangulatedManifold.CombinatorialBoundary
public import TauCeti.AlgebraicTopology.SimplicialComplex.CombinatorialManifold.Link
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.PL

import Mathlib.Analysis.Convex.SimplicialComplex.AffineIndependentUnion
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Coordinates
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Finite
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Relabel.PL
import TauCeti.Analysis.Convex.OpenSimplex
import TauCeti.Analysis.Convex.Polyhedron.Pi.Neighborhood
import TauCeti.Analysis.Convex.SimplicialComplex.Arrangement
import TauCeti.Analysis.Convex.SimplicialComplex.Carrier
import TauCeti.Topology.PL.Compact
import TauCeti.Topology.PL.Inverse

/-!
# Combinatorial Manifold Stellar/Barycentric Invariance and Coordinate Subdivision

This module establishes purely constructive / results (under standard Lean axioms) on subdivisions
of finite simplicial complexes and combinatorial manifolds:

1. **Combinatorial manifold invariance** (`IsCombinatorialManifold.of_stellarMoveReachable`,
   `IsCombinatorialManifold.biasedDerivedSubdivision`, and
   `IsCombinatorialManifold.barycentricSubdivision`): building on `TauCeti`'s relabeling and
   stellar-subdivision invariance theorems, all forward stellar move chains, biased derived
   subdivisions, and barycentric subdivisions preserve `IsCombinatorialManifold d`.
2. **Simplexwise-affine geometric subdivision** (`exists_simplexwise_affine_subdivision`): given
   any finite precomplex `X` and an open cover of its realization by local piecewise-linear maps
   `f x` on `U x ∩ realizedCoords X`, there exists a finite precomplex `X'` PL-homeomorphic to `X`
   such that every simplex of `X'` maps into a single chart domain `U x` where `f x` restricts to
   a single continuous affine map.

## Main declarations

- `PreAbstractSimplicialComplex.IsCombinatorialManifold.of_stellarMoveReachable`
- `PreAbstractSimplicialComplex.IsCombinatorialManifold.biasedDerivedSubdivision`
- `PreAbstractSimplicialComplex.IsCombinatorialManifold.barycentricSubdivision`
- `PreAbstractSimplicialComplex.exists_simplexwise_affine_subdivision`
-/

public section

open Finset Set Topology TauCeti AbstractSimplicialComplex

namespace PreAbstractSimplicialComplex

/-! ### 1. Combinatorial Manifold Invariance Under Relabeling, Stellar, and Derived Moves -/

section CombinatorialManifoldInvariance

/-- Forward stellar moves (`Relation.ReflTransGen IsStellarMove`) preserve
`IsCombinatorialManifold`. -/
theorem IsCombinatorialManifold.of_stellarMoveReachable {ι : Type*} [DecidableEq ι]
    {K L : PreAbstractSimplicialComplex ι} {d : ℕ} (hK : IsCombinatorialManifold K d)
    (hreach : Relation.ReflTransGen IsStellarMove K L) :
    IsCombinatorialManifold L d := by
  induction hreach with
  | refl => exact hK
  | tail _ hstep ih =>
    obtain ⟨σ, v, _, hv, rfl⟩ := isStellarMove_iff.mp hstep
    exact ih.stellarSubdivision hv

/-- For any finite combinatorial `d`-manifold `Δ` and subcomplex `Γ ≤ Δ`, the biased derived
subdivision `biasedDerivedSubdivision Γ Δ` is a combinatorial `d`-manifold. -/
theorem IsCombinatorialManifold.biasedDerivedSubdivision {ι : Type*} [DecidableEq ι]
    {Γ Δ : PreAbstractSimplicialComplex ι} {d : ℕ} (hΓΔ : Γ ≤ Δ) (hΔfin : Δ.faces.Finite)
    (hΔ : IsCombinatorialManifold Δ d) :
    IsCombinatorialManifold (PreAbstractSimplicialComplex.biasedDerivedSubdivision Γ Δ) d :=
  (hΔ.map Sum.inl Sum.inl_injective).of_stellarMoveReachable
    (stellarMoveReachable_biasedDerivedSubdivision hΓΔ hΔfin)

/-- For any finite combinatorial `d`-manifold `Δ`, its barycentric subdivision
`barycentricSubdivision Δ` is a combinatorial `d`-manifold. -/
theorem IsCombinatorialManifold.barycentricSubdivision {ι : Type*} [DecidableEq ι]
    {Δ : PreAbstractSimplicialComplex ι} {d : ℕ} (hΔfin : Δ.faces.Finite)
    (hΔ : IsCombinatorialManifold Δ d) :
    (TauCeti.PreAbstractSimplicialComplex.barycentricSubdivision
      Δ).toPreAbstractSimplicialComplex.IsCombinatorialManifold d := by
  have hbiased : IsCombinatorialManifold
      (PreAbstractSimplicialComplex.biasedDerivedSubdivision (⊥ : PreAbstractSimplicialComplex ι)
        Δ) d :=
    hΔ.biasedDerivedSubdivision bot_le hΔfin
  rw [← map_barycentricSubdivision_eq_biasedDerivedSubdivision_bot Δ] at hbiased
  exact hbiased.of_map fun a b h ↦ Subtype.ext (Sum.inr.inj h)

end CombinatorialManifoldInvariance

/-! ### 2. Simplexwise-Affine Geometric Subdivision From a Local PL Open Cover -/

section AffineSubdivision

universe u

private theorem isEmpty_realization_of_eq_bot {ι : Type*}
    {X : PreAbstractSimplicialComplex ι} (hX : X = ⊥) :
    IsEmpty {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} :=
  ⟨fun ⟨_, hx⟩ ↦ by rw [hX] at hx; exact hx⟩

private lemma mem_convexHull_piSingle_iff {κ : Type*} [Fintype κ] [DecidableEq κ]
    {σ : Finset κ} {z : κ → ℝ}
    (hz : z ∈ convexHull ℝ ((Pi.single · (1 : ℝ)) '' (σ : Set κ))) :
    (∀ k, 0 ≤ z k) ∧ ∑ k, z k = 1 ∧ (Finsupp.equivFunOnFinite.symm z).support ⊆ σ := by
  have hz' : z ∈ convexHull ℝ
      ((@Pi.single κ (fun _ ↦ ℝ) _ (Classical.decEq κ) · (1 : ℝ)) '' (σ : Set κ)) := by
    convert hz using 4
  have hz_fs := Finsupp.mem_convexHull_single_equivFunOnFinite hz'
  rw [mem_standardSimplex_iff] at hz_fs
  refine ⟨hz_fs.1, ?_, hz_fs.2.2⟩
  change ∑ k, (Finsupp.equivFunOnFinite.symm z) k = 1
  rw [← Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm z) (fun _ r ↦ r) (fun _ ↦ rfl)]
  exact hz_fs.2.1

private lemma exists_simplexwise_affine_subdivision_of_complex
    {α κ E : Type*} [Finite α] [Finite κ] [DecidableEq (α → ℝ)]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : PreAbstractSimplicialComplex α} (hXfin : X.faces.Finite)
    {U : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} → Set (α → ℝ)}
    {f : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} → (α → ℝ) → E}
    {K₀ K' : Geometry.SimplicialComplex ℝ (α → ℝ)}
    (hK₀_space : K₀.space = realizedCoords X)
    (hK'sub : K'.IsSubdivision K₀)
    (vertVal : κ → α → ℝ) (hvert_inj : Function.Injective vertVal)
    (X' : PreAbstractSimplicialComplex κ) (hX'fin : X'.faces.Finite)
    (hX'_mem : ∀ σ : Finset κ, σ ∈ X' ↔ σ.image vertVal ∈ K'.faces)
    (hK'_img : ∀ s ∈ K'.faces, ∃ σ ∈ X', σ.image vertVal = s)
    (hcov : ∀ s ∈ K'.faces,
      ∃ (x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X})
        (A : (α → ℝ) →ᴬ[ℝ] E),
        (∀ p ∈ convexHull ℝ (s : Set (α → ℝ)), p ∈ U x) ∧
        EqOn (f x) A (K₀.space ∩ convexHull ℝ (s : Set (α → ℝ)))) :
    ∃ (e : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ≃ₜ
        {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X})
      (gFwd : (κ → ℝ) → (α → ℝ)) (gInv : (α → ℝ) → (κ → ℝ)),
      IsPLOn gFwd (realizedCoords X') ∧
      IsPLOn gInv (realizedCoords X) ∧
      (∀ y, gFwd (y.1.1 : κ → ℝ) = ((e y).1.1 : α → ℝ)) ∧
      (∀ x, gInv (x.1.1 : α → ℝ) = ((e.symm x).1.1 : κ → ℝ)) ∧
      ∀ σ ∈ X',
        ∃ x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X},
        ∃ A : (κ → ℝ) →ᴬ[ℝ] E,
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'},
            y.1.1.support ⊆ σ →
              ((e y).1.1 : α → ℝ) ∈ U x ∧
              f x ((e y).1.1 : α → ℝ) = A (y.1.1 : κ → ℝ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype κ := Fintype.ofFinite κ
  let L : (κ → ℝ) →L[ℝ] (α → ℝ) :=
    ∑ k : κ, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ ↦ ℝ) k).smulRight (vertVal k)
  have hL_apply : ∀ z : κ → ℝ, L z = ∑ k : κ, z k • vertVal k := fun z ↦ by simp [L]
  have hL_single : ∀ k : κ, L (Pi.single k (1 : ℝ)) = vertVal k := fun k ↦ by
    rw [hL_apply]
    simp [Pi.single_apply]
  have hL_mem_convexHull : ∀ {σ : Finset κ} {z : κ → ℝ},
      (∀ k, 0 ≤ z k) → ∑ k, z k = 1 → (∀ k ∉ σ, z k = 0) →
      L z ∈ convexHull ℝ ((σ.image vertVal : Finset (α → ℝ)) : Set (α → ℝ)) := by
    intro σ z hnn hsum hsupp
    rw [hL_apply]
    have hsub_sum : ∑ k ∈ σ, z k = 1 := by
      rw [← hsum]
      exact Finset.sum_subset (Finset.subset_univ σ) fun k _ hk ↦ hsupp k hk
    have hL_sub : ∑ k : κ, z k • vertVal k = ∑ k ∈ σ, z k • vertVal k :=
      (Finset.sum_subset (Finset.subset_univ σ) (fun k _ hk ↦ by
        rw [hsupp k hk, zero_smul])).symm
    rw [hL_sub]
    have hc : ∑ k ∈ σ, z k • vertVal k = σ.centerMass z vertVal :=
      (Finset.centerMass_eq_of_sum_1 _ _ hsub_sum).symm
    rw [hc]
    exact σ.centerMass_mem_convexHull (fun k _ ↦ hnn k) (by linarith)
      (fun k hk ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hk))
  have hL_maps : ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'},
      L (y.1.1 : κ → ℝ) ∈ K₀.space := by
    intro y
    rw [← hK'sub.space_eq, Geometry.SimplicialComplex.mem_space_iff]
    refine ⟨y.1.1.support.image vertVal, (hX'_mem _).mp y.2,
      hL_mem_convexHull (Realization.nonneg _ y.1) ?_
        (fun k hk ↦ Finsupp.notMem_support_iff.mp hk)⟩
    have hsum := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) y.1
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsum
  have hL_injOn : InjOn L (realizedCoords X') := by
    rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩ hxy
    have heq_supp_le : ∀ {a₁ a₂ : {y : Realization (⊤ : AbstractSimplicialComplex κ) //
        y.1.support ∈ X'}},
        L (a₁.1.1 : κ → ℝ) = L (a₂.1.1 : κ → ℝ) →
        a₁.1.1.support ⊆ a₂.1.1.support := by
      intro a₁ a₂ ha₁₂ k hk
      let ta₁ := a₁.1.1.support.image vertVal
      let ta₂ := a₂.1.1.support.image vertVal
      have hta₁ : ta₁ ∈ K'.faces := (hX'_mem _).mp a₁.2
      have hta₂ : ta₂ ∈ K'.faces := (hX'_mem _).mp a₂.2
      have hsa₁ : ∑ i : κ, a₁.1.1 i = 1 := by
        have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) a₁.1
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
      have hsa₂ : ∑ i : κ, a₂.1.1 i = 1 := by
        have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) a₂.1
        rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
      have ha_p₁ := hL_mem_convexHull (Realization.nonneg _ a₁.1) hsa₁
        (fun i hi ↦ Finsupp.notMem_support_iff.mp hi)
      have ha_p₂ := hL_mem_convexHull (Realization.nonneg _ a₂.1) hsa₂
        (fun i hi ↦ Finsupp.notMem_support_iff.mp hi)
      have h_inter := K'.inter_subset_convexHull hta₁ hta₂ ⟨ha_p₁, ha₁₂ ▸ ha_p₂⟩
      rw [← Finset.coe_inter, Finset.mem_convexHull'] at h_inter
      obtain ⟨wa, _, hwa_sum, hwa_eq⟩ := h_inter
      let emb₁ : a₁.1.1.support ↪ ta₁ :=
        ⟨fun i ↦ ⟨vertVal i.1, Finset.mem_image_of_mem _ i.2⟩,
          fun a b hab ↦ Subtype.ext (hvert_inj (Subtype.ext_iff.mp hab))⟩
      have hind₁ : AffineIndependent ℝ (fun i : a₁.1.1.support ↦ vertVal i.1) :=
        (K'.indep hta₁).comp_embedding emb₁
      let wκ : κ → ℝ := fun i ↦ if vertVal i ∈ ta₁ ∩ ta₂ then wa (vertVal i) else 0
      have hwκ_sum : ∑ i : a₁.1.1.support, wκ i.1 = 1 := by
        rw [Finset.sum_coe_sort a₁.1.1.support wκ]
        have himg_sum : (∑ i ∈ a₁.1.1.support, wκ i) =
            ∑ q ∈ ta₁, if q ∈ ta₁ ∩ ta₂ then wa q else 0 :=
          (Finset.sum_image (f := fun q ↦ if q ∈ ta₁ ∩ ta₂ then wa q else 0)
            (g := vertVal) (fun x _ y _ hxy ↦ hvert_inj hxy)).symm
        rw [himg_sum, ← Finset.sum_filter]
        have hfilt : ta₁.filter (· ∈ ta₁ ∩ ta₂) = ta₁ ∩ ta₂ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
        rw [hfilt]
        exact hwa_sum
      have ha₁_sum : ∑ i : a₁.1.1.support, a₁.1.1 i.1 = 1 := by
        rw [Finset.sum_coe_sort a₁.1.1.support (fun i ↦ a₁.1.1 i), ← hsa₁]
        exact Finset.sum_subset (Finset.subset_univ _)
          fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
      have hwκ_aff : Finset.univ.affineCombination ℝ
          (fun i : a₁.1.1.support ↦ vertVal i.1) (fun i ↦ wκ i.1) = L (a₁.1.1 : κ → ℝ) := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ hwκ_sum,
          Finset.sum_coe_sort a₁.1.1.support (fun i ↦ wκ i • vertVal i)]
        have himg_sum : (∑ i ∈ a₁.1.1.support, wκ i • vertVal i) =
            ∑ q ∈ ta₁, (if q ∈ ta₁ ∩ ta₂ then wa q else 0) • q :=
          (Finset.sum_image (f := fun q ↦ (if q ∈ ta₁ ∩ ta₂ then wa q else 0) • q)
            (g := vertVal) (fun x _ y _ hxy ↦ hvert_inj hxy)).symm
        rw [himg_sum]
        simp only [ite_smul, zero_smul]
        rw [← Finset.sum_filter]
        have hfilt : ta₁.filter (· ∈ ta₁ ∩ ta₂) = ta₁ ∩ ta₂ := by
          ext q; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
        rw [hfilt]
        exact hwa_eq
      have ha₁_aff : Finset.univ.affineCombination ℝ
          (fun i : a₁.1.1.support ↦ vertVal i.1) (fun i ↦ a₁.1.1 i.1) = L (a₁.1.1 : κ → ℝ) := by
        rw [Finset.affineCombination_eq_linear_combination _ _ _ ha₁_sum,
          Finset.sum_coe_sort a₁.1.1.support (fun i ↦ a₁.1.1 i • vertVal i), hL_apply]
        exact Finset.sum_subset (Finset.subset_univ _)
          fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
      have hcoord_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp hind₁
        (fun i ↦ a₁.1.1 i.1) (fun i ↦ wκ i.1) ha₁_sum hwκ_sum (ha₁_aff.trans hwκ_aff.symm)
      have hpk := congrFun hcoord_eq ⟨k, hk⟩
      have hpos : 0 < a₁.1.1 k := Realization.pos_of_mem_support _ a₁.1 hk
      have hw_ne : wκ k ≠ 0 := by rw [← hpk]; exact hpos.ne'
      have hk_inter : vertVal k ∈ ta₁ ∩ ta₂ := by
        by_contra hnot
        simp only [wκ, hnot, ↓reduceIte] at hw_ne
        exact hw_ne rfl
      obtain ⟨k', hk', hkk'⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hk_inter).2
      exact (hvert_inj hkk') ▸ hk'
    have hsupp_eq : y₁.1.1.support = y₂.1.1.support :=
      Subset.antisymm (heq_supp_le hxy) (heq_supp_le hxy.symm)
    let s₁ := y₁.1.1.support.image vertVal
    have hs₁ : s₁ ∈ K'.faces := (hX'_mem _).mp y₁.2
    let emb₁ : y₁.1.1.support ↪ s₁ :=
      ⟨fun i ↦ ⟨vertVal i.1, Finset.mem_image_of_mem _ i.2⟩,
        fun a b hab ↦ Subtype.ext (hvert_inj (Subtype.ext_iff.mp hab))⟩
    have hind₁ : AffineIndependent ℝ (fun i : y₁.1.1.support ↦ vertVal i.1) :=
      (K'.indep hs₁).comp_embedding emb₁
    have hsum1 : ∑ i : κ, y₁.1.1 i = 1 := by
      have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) y₁.1
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
    have hsum2 : ∑ i : κ, y₂.1.1 i = 1 := by
      have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) y₂.1
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
    have hu₁_sum : ∑ i : y₁.1.1.support, y₁.1.1 i.1 = 1 := by
      rw [Finset.sum_coe_sort y₁.1.1.support (fun i ↦ y₁.1.1 i), ← hsum1]
      exact Finset.sum_subset (Finset.subset_univ _)
        fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
    have hu₂_sum : ∑ i : y₁.1.1.support, y₂.1.1 i.1 = 1 := by
      rw [Finset.sum_coe_sort y₁.1.1.support (fun i ↦ y₂.1.1 i), hsupp_eq, ← hsum2]
      exact Finset.sum_subset (Finset.subset_univ _)
        fun i _ hi ↦ Finsupp.notMem_support_iff.mp hi
    have hu₁_aff : Finset.univ.affineCombination ℝ
        (fun i : y₁.1.1.support ↦ vertVal i.1) (fun i ↦ y₁.1.1 i.1) = L (y₁.1.1 : κ → ℝ) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu₁_sum,
        Finset.sum_coe_sort y₁.1.1.support (fun i ↦ y₁.1.1 i • vertVal i), hL_apply]
      exact Finset.sum_subset (Finset.subset_univ _)
        fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have hu₂_aff : Finset.univ.affineCombination ℝ
        (fun i : y₁.1.1.support ↦ vertVal i.1) (fun i ↦ y₂.1.1 i.1) = L (y₂.1.1 : κ → ℝ) := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hu₂_sum,
        Finset.sum_coe_sort y₁.1.1.support (fun i ↦ y₂.1.1 i • vertVal i), hsupp_eq, hL_apply]
      exact Finset.sum_subset (Finset.subset_univ _)
        fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    have hu_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ _).mp hind₁
      (fun i ↦ y₁.1.1 i.1) (fun i ↦ y₂.1.1 i.1) hu₁_sum hu₂_sum
      (hu₁_aff.trans (hxy.trans hu₂_aff.symm))
    ext k
    change y₁.1.1 k = y₂.1.1 k
    by_cases hk : k ∈ y₁.1.1.support
    · exact congrFun hu_eq ⟨k, hk⟩
    · have hk2 : k ∉ y₂.1.1.support := hsupp_eq ▸ hk
      rw [Finsupp.notMem_support_iff.mp hk, Finsupp.notMem_support_iff.mp hk2]
  have hL_surj : K₀.space ⊆ L '' realizedCoords X' := by
    intro p hp
    rw [← hK'sub.space_eq, Geometry.SimplicialComplex.mem_space_iff] at hp
    obtain ⟨s, hsK', hp_hull⟩ := hp
    rw [Finset.mem_convexHull'] at hp_hull
    obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := hp_hull
    obtain ⟨σs, hσs_X', hσs_img⟩ := hK'_img s hsK'
    let z : κ → ℝ := fun k ↦ if k ∈ σs then w (vertVal k) else 0
    have hz_nn : ∀ k, 0 ≤ z k := fun k ↦ by
      by_cases hk : k ∈ σs
      · have hvk : vertVal k ∈ s := hσs_img ▸ Finset.mem_image_of_mem vertVal hk
        simp [z, hk, hw_nn _ hvk]
      · simp [z, hk]
    have hsum_img : ∑ k ∈ σs, w (vertVal k) = ∑ q ∈ s, w q := by
      rw [← hσs_img]
      exact (Finset.sum_image (f := w) (g := vertVal) (fun a _ b _ hab ↦ hvert_inj hab)).symm
    have hz_sum : ∑ k : κ, z k = 1 := by
      rw [← Finset.sum_subset (Finset.subset_univ σs) (fun k _ hk ↦ by simp [z, hk])]
      calc
        ∑ k ∈ σs, z k = ∑ k ∈ σs, w (vertVal k) :=
          Finset.sum_congr rfl fun k hk ↦ by simp [z, hk]
        _ = ∑ q ∈ s, w q := hsum_img
        _ = 1 := hw_sum
    have hzf_supp : (Finsupp.equivFunOnFinite.symm z).support ⊆ σs := fun k hk ↦ by
      rw [Finsupp.mem_support_iff] at hk
      change z k ≠ 0 at hk
      by_contra hnot
      exact hk (by simp [z, hnot])
    have hzf_supp_ne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := by
      apply Finsupp.support_nonempty_iff.mpr
      intro h0
      have hz0 : z = 0 := by
        ext k
        have := congrFun (congrArg DFunLike.coe h0) k
        simpa using this
      simp [hz0] at hz_sum
    have hzf_X' : (Finsupp.equivFunOnFinite.symm z).support ∈ X' :=
      (X'.isRelLowerSet_faces hσs_X').2 hzf_supp hzf_supp_ne
    have hz_real : z ∈ range (fun y : Realization (⊤ : AbstractSimplicialComplex κ) ↦
        (y.1 : κ → ℝ)) :=
      mem_range_realization_coe_iff.mpr
        ⟨hz_nn, hz_sum, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hzf_supp_ne⟩
    obtain ⟨y₀, hy₀⟩ := hz_real
    have hy₀_X' : y₀.1.support ∈ X' := by
      have hyfs : y₀.1 = Finsupp.equivFunOnFinite.symm z := by
        ext k; exact congrFun hy₀ k
      rwa [hyfs]
    refine ⟨z, ⟨⟨y₀, hy₀_X'⟩, hy₀⟩, ?_⟩
    rw [hL_apply]
    have hsub_s : ∑ k : κ, z k • vertVal k = ∑ k ∈ σs, z k • vertVal k :=
      (Finset.sum_subset (Finset.subset_univ σs) (fun k _ hk ↦ by simp [z, hk])).symm
    rw [hsub_s]
    have hsum_vec : ∑ k ∈ σs, w (vertVal k) • vertVal k = ∑ q ∈ s, w q • q := by
      rw [← hσs_img]
      exact (Finset.sum_image (f := fun q ↦ w q • q) (g := vertVal)
        (fun a _ b _ hab ↦ hvert_inj hab)).symm
    calc
      ∑ k ∈ σs, z k • vertVal k = ∑ k ∈ σs, w (vertVal k) • vertVal k :=
        Finset.sum_congr rfl fun k hk ↦ by simp [z, hk]
      _ = ∑ q ∈ s, w q • q := hsum_vec
      _ = p := hw_eq
  have he_img_eq : L '' realizedCoords X' = realizedCoords X := by
    rw [← hK₀_space]
    refine Subset.antisymm ?_ hL_surj
    rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩
    exact hL_maps y
  let toFun : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} →
      {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} := fun y ↦
    ((hK₀_space ▸ hL_maps y : L (y.1.1 : κ → ℝ) ∈ realizedCoords X)).choose
  have htoFun_coe : ∀ y, ((toFun y).1.1 : α → ℝ) = L (y.1.1 : κ → ℝ) := fun y ↦
    ((hK₀_space ▸ hL_maps y : L (y.1.1 : κ → ℝ) ∈ realizedCoords X)).choose_spec
  have htoFun_bij : Function.Bijective toFun := by
    constructor
    · intro y₁ y₂ heq
      have hL_eq : L (y₁.1.1 : κ → ℝ) = L (y₂.1.1 : κ → ℝ) := by
        rw [← htoFun_coe y₁, ← htoFun_coe y₂, heq]
      have hcoe_eq := hL_injOn ⟨y₁, rfl⟩ ⟨y₂, rfl⟩ hL_eq
      apply Subtype.ext; apply Subtype.ext; ext k
      exact congrFun hcoe_eq k
    · intro x
      have hx_mem : (x.1.1 : α → ℝ) ∈ L '' realizedCoords X' :=
        he_img_eq.symm ▸ ⟨x, rfl⟩
      obtain ⟨_, ⟨y, rfl⟩, hy⟩ := hx_mem
      refine ⟨y, ?_⟩
      apply Subtype.ext; apply Subtype.ext; ext a
      exact congrFun (htoFun_coe y |>.trans hy) a
  have htoFun_cont : Continuous toFun := by
    have hX_cpt : IsCompact {x : Realization (⊤ : AbstractSimplicialComplex α) |
        x.1.support ∈ X} :=
      (⊤ : AbstractSimplicialComplex α).isCompact_setOf_support_mem
        (PreAbstractSimplicialComplex.le_top X) hXfin
    have hclosed_X : Topology.IsClosedEmbedding
        (fun x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} ↦
          (x.1.1 : α → ℝ)) :=
      isClosedEmbedding_realization_coe_restrict (⊤ : AbstractSimplicialComplex α) hX_cpt
    refine hclosed_X.isEmbedding.continuous_iff.mpr ?_
    have hcomp : (fun y ↦ ((toFun y).1.1 : α → ℝ)) =
        L ∘ (fun y : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ↦
          (y.1.1 : κ → ℝ)) := by
      funext y
      exact htoFun_coe y
    change Continuous (fun y ↦ ((toFun y).1.1 : α → ℝ))
    rw [hcomp]
    exact L.continuous.comp ((continuous_realization_coe _).comp continuous_subtype_val)
  have : CompactSpace
      {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} :=
    isCompact_iff_compactSpace.mp
      ((⊤ : AbstractSimplicialComplex κ).isCompact_setOf_support_mem
        (PreAbstractSimplicialComplex.le_top X') hX'fin)
  let e : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ≃ₜ
      {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective toFun htoFun_bij) htoFun_cont
  let gFwd : (κ → ℝ) → (α → ℝ) := L
  let gInv : (α → ℝ) → (κ → ℝ) := Function.invFunOn L (realizedCoords X')
  have hgFwd_PL : IsPLOn gFwd (realizedCoords X') :=
    isPLOn_continuousAffineMap L.toContinuousAffineMap (realizedCoords X')
  have hgInv_PL : IsPLOn gInv (realizedCoords X) := by
    let sFam : X'.faces → Set (κ → ℝ) := fun σ ↦ (Pi.single · (1 : ℝ)) '' (σ.1 : Set κ)
    have : Finite X'.faces := hX'fin.to_subtype
    have hunion : (⋃ σ : X'.faces, convexHull ℝ (sFam σ)) = realizedCoords X' := by
      ext z
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨σ, hz⟩
        obtain ⟨hnn, hsum, hsupp⟩ := mem_convexHull_piSingle_iff hz
        have hsupp_ne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := by
          apply Finsupp.support_nonempty_iff.mpr
          intro hz0
          have hz0' : z = 0 := by
            ext k
            have := congrFun (congrArg DFunLike.coe hz0) k
            simpa using this
          simp [hz0'] at hsum
        have hsupp_X' : (Finsupp.equivFunOnFinite.symm z).support ∈ X' :=
          (X'.isRelLowerSet_faces σ.2).2 hsupp hsupp_ne
        have hz_real : z ∈ range (fun y : Realization (⊤ : AbstractSimplicialComplex κ) ↦
            (y.1 : κ → ℝ)) :=
          mem_range_realization_coe_iff.mpr
            ⟨hnn, hsum, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hsupp_ne⟩
        obtain ⟨y, hy⟩ := hz_real
        refine ⟨⟨y, ?_⟩, hy⟩
        have hyfs : y.1 = Finsupp.equivFunOnFinite.symm z := by
          ext k; exact congrFun hy k
        rwa [hyfs]
      · rintro ⟨y, rfl⟩
        refine ⟨⟨y.1.1.support, y.2⟩, ?_⟩
        have hmem : y.1.1 ∈ convexHull ℝ
            ((fun k ↦ Finsupp.single k (1 : ℝ)) '' (y.1.1.support : Set κ)) := by
          convert mem_convexHull_carrier (⊤ : AbstractSimplicialComplex κ) y.1 using 2
          ext w
          simp [carrier_val]
        let eFk : (κ →₀ ℝ) ≃ₗ[ℝ] (κ → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ κ
        have heFk_single : ∀ k : κ, eFk.toLinearMap (Finsupp.single k (1 : ℝ)) =
            Pi.single k (1 : ℝ) := fun k ↦
          Finsupp.linearEquivFunOnFinite_single ℝ ℝ κ k 1
        have hlin := eFk.toLinearMap.image_convexHull
          ((fun k ↦ Finsupp.single k (1 : ℝ)) '' (y.1.1.support : Set κ))
        have himg : eFk.toLinearMap ''
            ((fun k ↦ Finsupp.single k (1 : ℝ)) '' (y.1.1.support : Set κ)) =
            sFam ⟨y.1.1.support, y.2⟩ := by
          rw [← Set.image_comp]
          change (fun k ↦ eFk.toLinearMap (Finsupp.single k (1 : ℝ))) '' _ = _
          simp only [heFk_single, sFam]
        have hres : eFk.toLinearMap y.1.1 ∈ convexHull ℝ (sFam ⟨y.1.1.support, y.2⟩) := by
          rw [← himg, ← hlin]
          exact ⟨y.1.1, hmem, rfl⟩
        exact hres
    have hind : ∀ σ : X'.faces, AffineIndependent ℝ
        ((↑) : ((L.toContinuousAffineMap '' sFam σ) : Set (α → ℝ)) → (α → ℝ)) := by
      intro σ
      have himg_eq : (L.toContinuousAffineMap '' sFam σ) =
          ((σ.1.image vertVal : Finset (α → ℝ)) : Set (α → ℝ)) := by
        ext w
        simp only [Set.mem_image, sFam, Finset.mem_coe, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
          exact ⟨k, hk, (hL_single k).symm⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨Pi.single k 1, ⟨k, hk, rfl⟩, hL_single k⟩
      rw [himg_eq]
      exact K'.indep ((hX'_mem _).mp σ.2)
    have hgf : ∀ z ∈ ⋃ σ : X'.faces, convexHull ℝ (sFam σ), gInv (L z) = z := by
      intro z hz
      rw [hunion] at hz
      exact hL_injOn.leftInvOn_invFunOn hz
    have hpa := isPiecewiseAffineOn_inverse_of_finite_simplex_cover (f := L) (g := gInv)
      sFam (fun _ ↦ L.toContinuousAffineMap) (fun _ _ _ ↦ rfl) hind hgf
    rw [hunion, he_img_eq] at hpa
    exact hpa.isPLOn
  have he_fwd : ∀ y, gFwd (y.1.1 : κ → ℝ) = ((e y).1.1 : α → ℝ) := fun y ↦
    (htoFun_coe y).symm
  have he_inv : ∀ x, gInv (x.1.1 : α → ℝ) = ((e.symm x).1.1 : κ → ℝ) := fun x ↦ by
    have hx_e : e (e.symm x) = x := e.apply_symm_apply x
    have hL_eq : L ((e.symm x).1.1 : κ → ℝ) = (x.1.1 : α → ℝ) := by
      rw [← htoFun_coe (e.symm x)]
      exact congrArg (fun z ↦ (z.1.1 : α → ℝ)) hx_e
    rw [← hL_eq]
    exact hL_injOn.leftInvOn_invFunOn ⟨e.symm x, rfl⟩
  refine ⟨e, gFwd, gInv, hgFwd_PL, hgInv_PL, he_fwd, he_inv, ?_⟩
  intro σ hσX'
  obtain ⟨x, A, hAU, hAeq⟩ := hcov (σ.image vertVal) ((hX'_mem _).mp hσX')
  refine ⟨x, A.comp L.toContinuousAffineMap, fun y hyσ ↦ ?_⟩
  have hy_hull : L (y.1.1 : κ → ℝ) ∈
      convexHull ℝ ((σ.image vertVal : Finset (α → ℝ)) : Set (α → ℝ)) := by
    have hsum : ∑ k : κ, y.1.1 k = 1 := by
      have hs := Realization.sum_eq_one (⊤ : AbstractSimplicialComplex κ) y.1
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hs
    exact hL_mem_convexHull (Realization.nonneg _ y.1) hsum
      (fun k hk ↦ Finsupp.notMem_support_iff.mp fun hk' ↦ hk (hyσ hk'))
  have hey_eq : ((e y).1.1 : α → ℝ) = L (y.1.1 : κ → ℝ) := (he_fwd y).symm
  refine ⟨?_, ?_⟩
  · rw [hey_eq]
    exact hAU _ hy_hull
  · rw [hey_eq]
    exact hAeq ⟨hL_maps y, hy_hull⟩

private lemma exists_simplexwise_affine_subdivision_aux
    {α : Type u} [Finite α] {X : PreAbstractSimplicialComplex α}
    (hXfin : X.faces.Finite)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} → Set (α → ℝ)}
    {f : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X} → (α → ℝ) → E}
    (hUopen : ∀ x, IsOpen (U x))
    (hxU : ∀ x, (x.1.1 : α → ℝ) ∈ U x)
    (hfPL : ∀ x, IsPLOn (f x) (U x ∩ realizedCoords X)) :
    ∃ (κ : Type u) (_ : DecidableEq κ) (X' : PreAbstractSimplicialComplex κ)
      (e : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ≃ₜ
        {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X})
      (gFwd : (κ → ℝ) → (α → ℝ)) (gInv : (α → ℝ) → (κ → ℝ)),
      X'.faces.Finite ∧
      IsPLOn gFwd (realizedCoords X') ∧
      IsPLOn gInv (realizedCoords X) ∧
      (∀ y, gFwd (y.1.1 : κ → ℝ) = ((e y).1.1 : α → ℝ)) ∧
      (∀ x, gInv (x.1.1 : α → ℝ) = ((e.symm x).1.1 : κ → ℝ)) ∧
      ∀ σ ∈ X',
        ∃ x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X},
        ∃ A : (κ → ℝ) →ᴬ[ℝ] E,
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'},
            y.1.1.support ⊆ σ →
              ((e y).1.1 : α → ℝ) ∈ U x ∧
              f x ((e y).1.1 : α → ℝ) = A (y.1.1 : κ → ℝ) := by
  classical
  have : Fintype α := Fintype.ofFinite α
  -- Step 1: Embed `X` geometrically in `α → ℝ` via the standard basis `Pi.single a 1`.
  let emb₀ : α → (α → ℝ) := fun a ↦ Pi.single a (1 : ℝ)
  have hemb₀_inj : Function.Injective emb₀ := by
    intro a b hab
    by_contra hne
    have h := congrFun hab a
    simp [emb₀, Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
  let eF : (α →₀ ℝ) ≃ₗ[ℝ] (α → ℝ) := Finsupp.linearEquivFunOnFinite ℝ ℝ α
  have heF_single : ∀ a : α, eF.toLinearMap (Finsupp.single a (1 : ℝ)) = emb₀ a := fun a ↦
    Finsupp.linearEquivFunOnFinite_single ℝ ℝ α a 1
  have hindep_full : AffineIndependent ℝ emb₀ := by
    have heq : emb₀ = fun a ↦ eF (Finsupp.single a (1 : ℝ)) :=
      funext fun a ↦ (heF_single a).symm
    rw [heq]
    exact (Finsupp.linearIndependent_single_one ℝ α).affineIndependent.map'
      eF.toAffineMap eF.injective
  have hindep_K₀ : AffineIndependent ℝ
      (Subtype.val : (⋃ s ∈ (X.map emb₀).faces, (s : Set (α → ℝ))) → (α → ℝ)) := by
    refine hindep_full.range.mono fun p hp ↦ ?_
    simp only [Set.mem_iUnion, Finset.mem_coe] at hp
    obtain ⟨_, ⟨σ, _, rfl⟩, hpσ⟩ := hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hpσ
    exact Set.mem_range_self a
  let K₀ : Geometry.SimplicialComplex ℝ (α → ℝ) :=
    Geometry.SimplicialComplex.ofAffineIndependent (X.map emb₀) hindep_K₀
  have hK₀fin : K₀.faces.Finite := by
    have hsub : K₀.faces ⊆ (fun σ : Finset α ↦ σ.image emb₀) '' X.faces := by
      intro s hs
      obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hs
      exact ⟨σ, hσ, rfl⟩
    exact (hXfin.image _).subset hsub
  have hK₀_space : K₀.space = realizedCoords X := by
    ext z
    rw [Geometry.SimplicialComplex.mem_space_iff]
    constructor
    · rintro ⟨s, hs, hzs⟩
      obtain ⟨σ, hσ, rfl⟩ := mem_map_iff.mp hs
      rw [Finset.coe_image] at hzs
      have hzs' : z ∈ convexHull ℝ ((Pi.single · (1 : ℝ)) '' (σ : Set α)) := hzs
      have hz_fs := Finsupp.mem_convexHull_single_equivFunOnFinite hzs'
      rw [mem_standardSimplex_iff] at hz_fs
      obtain ⟨hnn, hsum, hsupp⟩ := hz_fs
      have hsupp_ne : (Finsupp.equivFunOnFinite.symm z).support.Nonempty := by
        apply Finsupp.support_nonempty_iff.mpr
        intro hz0
        simp [hz0] at hsum
      have hsuppX : (Finsupp.equivFunOnFinite.symm z).support ∈ X :=
        (X.isRelLowerSet_faces hσ).2 hsupp hsupp_ne
      have hz_real : z ∈ range (fun x : Realization (⊤ : AbstractSimplicialComplex α) ↦
          (x.1 : α → ℝ)) := by
        refine mem_range_realization_coe_iff.mpr ⟨hnn, ?_,
          TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr hsupp_ne⟩
        change ∑ i, (Finsupp.equivFunOnFinite.symm z) i = 1
        rw [← Finsupp.sum_fintype (Finsupp.equivFunOnFinite.symm z) (fun _ r ↦ r) (fun _ ↦ rfl)]
        exact hsum
      obtain ⟨x, hx⟩ := hz_real
      refine ⟨⟨x, ?_⟩, hx⟩
      have hxfs : x.1 = Finsupp.equivFunOnFinite.symm z := by
        ext a
        exact congrFun hx a
      rwa [hxfs]
    · rintro ⟨x, rfl⟩
      refine ⟨x.1.1.support.image emb₀, mem_map_iff.mpr ⟨x.1.1.support, x.2, rfl⟩, ?_⟩
      have hmem := mem_convexHull_carrier (⊤ : AbstractSimplicialComplex α) x
      rw [carrier_val, Finset.coe_image] at hmem
      have hlin := eF.toLinearMap.image_convexHull
        ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (x.1.1.support : Set α))
      have himg : eF.toLinearMap ''
          ((fun v ↦ Finsupp.single v (1 : ℝ)) '' (x.1.1.support : Set α)) =
          ((x.1.1.support.image emb₀ : Finset (α → ℝ)) : Set (α → ℝ)) := by
        rw [Finset.coe_image, ← Set.image_comp]
        change (fun v ↦ eF.toLinearMap (Finsupp.single v (1 : ℝ))) '' _ = _
        simp only [heF_single]
      have hres : eF.toLinearMap x.1.1 ∈
          convexHull ℝ ((x.1.1.support.image emb₀ : Finset (α → ℝ)) : Set (α → ℝ)) := by
        rw [← himg, ← hlin]
        exact ⟨x.1.1, hmem, rfl⟩
      exact hres
  have hK₀_cpt : IsCompact K₀.space := by
    rw [hK₀_space]
    have hcomp_set : IsCompact {x : Realization (⊤ : AbstractSimplicialComplex α) |
        x.1.support ∈ X} :=
      (⊤ : AbstractSimplicialComplex α).isCompact_setOf_support_mem
        (PreAbstractSimplicialComplex.le_top X) hXfin
    have hrange : realizedCoords X =
        (fun x : Realization (⊤ : AbstractSimplicialComplex α) ↦ (x.1 : α → ℝ)) ''
          {x : Realization (⊤ : AbstractSimplicialComplex α) | x.1.support ∈ X} := by
      ext z
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, x.2, hx⟩, fun ⟨x, hx, hz⟩ ↦ ⟨⟨x, hx⟩, hz⟩⟩
    rw [hrange]
    exact hcomp_set.image (continuous_realization_coe _)
  -- Step 2: Construct polyhedral neighborhoods and compact PA pieces at each point of `K₀.space`.
  have hlocal (z : K₀.space) :
      ∃ x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X},
      ∃ P : Set (α → ℝ),
        P ∈ 𝓝 z.1 ∧ IsConvexPolyhedron P ∧ P ⊆ U x ∧
        ∃ (n : ℕ) (C : Fin n → Set (α → ℝ)) (A : Fin n → ((α → ℝ) →ᴬ[ℝ] E)),
          (∀ j, IsConvexPolyhedron (C j)) ∧
          K₀.space ∩ P ⊆ ⋃ j, C j ∧
          ∀ j, EqOn (f x) (A j) ((K₀.space ∩ P) ∩ C j) := by
    have hz_real : z.1 ∈ realizedCoords X := hK₀_space ▸ z.2
    obtain ⟨x, hx⟩ := hz_real
    have hzx : (x.1.1 : α → ℝ) = z.1 := hx
    obtain ⟨P, hPnhds, hPpoly, hPU⟩ := exists_isConvexPolyhedron_mem_nhds_pi (x := z.1)
      (U := U x) (hzx ▸ (hUopen x).mem_nhds (hxU x))
    have hfP : IsPLOn (f x) (K₀.space ∩ P) := by
      refine (hfPL x).mono ?_
      intro w ⟨hwK, hwP⟩
      exact ⟨hPU hwP, hK₀_space ▸ hwK⟩
    have hcpt_P : IsCompact (K₀.space ∩ P) := hK₀_cpt.inter_right hPpoly.isClosed
    obtain ⟨n, C, A, hC, hcov, heq⟩ :=
      isPiecewiseAffineOn_iff.mp (hfP.isPiecewiseAffineOn_of_isCompact hcpt_P)
    exact ⟨x, P, hPnhds, hPpoly, hPU, n, C, A, hC, hcov, heq⟩
  choose xPt P hPnhds hPpoly hPU nPt CPt APt hCPoly hCcov hAeq using hlocal
  -- Step 3: Extract a finite subcover of `K₀.space` by `interior (P z)`.
  have hcov_int : K₀.space ⊆ ⋃ z : K₀.space, interior (P z) := fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, mem_interior_iff_mem_nhds.mpr (hPnhds ⟨w, hw⟩)⟩
  obtain ⟨t, ht⟩ := hK₀_cpt.elim_finite_subcover (fun z : K₀.space ↦ interior (P z))
    (fun _ ↦ isOpen_interior) hcov_int
  -- Step 4: Subdivide `K₀` along all polyhedral pieces `P z ∩ CPt z j` (`z ∈ t`).
  let J := Σ z : t, Fin (nPt z.1)
  have : Finite J := Finite.instSigma
  let Q : J → Set (α → ℝ) := fun q ↦ P q.1.1 ∩ CPt q.1.1 q.2
  have hQpoly : ∀ q, IsConvexPolyhedron (Q q) := fun q ↦ (hPpoly q.1.1).inter (hCPoly q.1.1 q.2)
  obtain ⟨K', hK'sub, hK'fin, hK'inter⟩ :=
    Geometry.SimplicialComplex.exists_isSubdivision_convexHull_subset_of_inter_nonempty
      hK₀fin hQpoly
  -- Step 5: Build the abstract pullback `X'` on `κ := {p : α → ℝ // p ∈ K'.vertices}`.
  let κ : Type u := {p : α → ℝ // p ∈ K'.vertices}
  let vertVal : κ → (α → ℝ) := Subtype.val
  let X' : PreAbstractSimplicialComplex κ :=
    { faces := {σ : Finset κ | σ.image vertVal ∈ K'.faces}
      isRelLowerSet_faces := by
        intro σ hσ
        have hs : σ.image vertVal ∈ K'.faces := hσ
        refine ⟨Finset.Nonempty.of_image (K'.nonempty_of_mem_faces hs), fun τ hτσ hτne ↦ ?_⟩
        exact K'.down_closed hs (Finset.image_subset_image hτσ) (hτne.image vertVal) }
  have hK'vfin : K'.vertices.Finite := by
    rw [K'.vertices_eq]
    exact hK'fin.biUnion fun s _ ↦ s.finite_toSet
  have : Finite κ := hK'vfin.to_subtype
  have : Fintype κ := Fintype.ofFinite κ
  have hX'fin : X'.faces.Finite := Set.toFinite _
  have hK'_img : ∀ s ∈ K'.faces, ∃ σ ∈ X', σ.image vertVal = s := by
    intro s hs
    have hs_verts : ∀ q ∈ s, q ∈ K'.vertices := fun q hqs ↦
      K'.down_closed hs (Finset.singleton_subset_iff.mpr hqs) (Finset.singleton_nonempty _)
    let σ : Finset κ := Finset.univ.filter fun k : κ ↦ k.1 ∈ s
    have himg : σ.image vertVal = s := by
      ext q
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, σ]
      exact ⟨fun ⟨k, hks, hkq⟩ ↦ hkq ▸ hks, fun hqs ↦ ⟨⟨q, hs_verts q hqs⟩, hqs, rfl⟩⟩
    exact ⟨σ, by change σ.image vertVal ∈ K'.faces; rwa [himg], himg⟩
  have hcov_K' : ∀ s ∈ K'.faces,
      ∃ (x : {x : Realization (⊤ : AbstractSimplicialComplex α) // x.1.support ∈ X})
        (A : (α → ℝ) →ᴬ[ℝ] E),
        (∀ p ∈ convexHull ℝ (s : Set (α → ℝ)), p ∈ U x) ∧
        EqOn (f x) A (K₀.space ∩ convexHull ℝ (s : Set (α → ℝ))) := by
    intro s hsK'
    obtain ⟨p, hp⟩ := ((Finset.coe_nonempty.2 (K'.nonempty_of_mem_faces hsK')).convexHull
      (𝕜 := ℝ)).intrinsicInterior (convex_convexHull ℝ _)
    have hpK₀ : p ∈ K₀.space := by
      rw [← hK'sub.space_eq]
      exact Geometry.SimplicialComplex.convexHull_subset_space hsK' (intrinsicInterior_subset hp)
    obtain ⟨z, hzt, hp_int⟩ := Set.mem_iUnion₂.mp (ht hpK₀)
    have hp_P : p ∈ P z := interior_subset hp_int
    obtain ⟨j, hp_C⟩ := Set.mem_iUnion.mp (hCcov z ⟨hpK₀, hp_P⟩)
    have hs_sub : convexHull ℝ (s : Set (α → ℝ)) ⊆ Q ⟨⟨z, hzt⟩, j⟩ :=
      hK'inter s hsK' ⟨⟨z, hzt⟩, j⟩ ⟨p, hp, hp_P, hp_C⟩
    refine ⟨xPt z, APt z j, fun q hq ↦ hPU z (hs_sub hq).1, fun q ⟨hqK₀, hq_hull⟩ ↦ ?_⟩
    have hq_Q := hs_sub hq_hull
    exact hAeq z j ⟨⟨hqK₀, hq_Q.1⟩, hq_Q.2⟩
  obtain ⟨e, gFwd, gInv, hgFwd_PL, hgInv_PL, he_fwd, he_inv, hsim⟩ :=
    exists_simplexwise_affine_subdivision_of_complex hXfin hK₀_space hK'sub vertVal
      Subtype.val_injective X' hX'fin (fun _ ↦ Iff.rfl) hK'_img hcov_K'
  exact ⟨κ, inferInstance, X', e, gFwd, gInv, hX'fin, hgFwd_PL, hgInv_PL, he_fwd, he_inv, hsim⟩

/-- **Simplexwise-affine geometric subdivision**: given any finite simplicial precomplex `X` and an
open cover of `realizedCoords X` by locally piecewise-linear maps `f x : (ι → ℝ) → E` on
`U x ∩ realizedCoords X`, there exists a finite simplicial precomplex `X'` PL-homeomorphic to `X`
(via an explicit coordinate pair `(gFwd, gInv)`) such that every closed simplex of `X'` maps into
some single neighborhood `U x` on which `f x` coincides with a continuous affine map. -/
theorem exists_simplexwise_affine_subdivision
    {ι : Type u} {X : PreAbstractSimplicialComplex ι} (hXfin : X.faces.Finite)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → Set (ι → ℝ)}
    {f : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} → (ι → ℝ) → E}
    (hUopen : ∀ x, IsOpen (U x))
    (hxU : ∀ x, (x.1.1 : ι → ℝ) ∈ U x)
    (hfPL : ∀ x, IsPLOn (f x) (U x ∩ realizedCoords X)) :
    ∃ (κ : Type u) (_ : DecidableEq κ) (X' : PreAbstractSimplicialComplex κ)
      (e : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ≃ₜ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X})
      (gFwd : (κ → ℝ) → (ι → ℝ)) (gInv : (ι → ℝ) → (κ → ℝ)),
      X'.faces.Finite ∧
      IsPLOn gFwd (realizedCoords X') ∧
      IsPLOn gInv (realizedCoords X) ∧
      (∀ y, gFwd (y.1.1 : κ → ℝ) = ((e y).1.1 : ι → ℝ)) ∧
      (∀ x, gInv (x.1.1 : ι → ℝ) = ((e.symm x).1.1 : κ → ℝ)) ∧
      ∀ σ ∈ X',
        ∃ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X},
        ∃ A : (κ → ℝ) →ᴬ[ℝ] E,
          ∀ y : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'},
            y.1.1.support ⊆ σ →
              ((e y).1.1 : ι → ℝ) ∈ U x ∧
              f x ((e y).1.1 : ι → ℝ) = A (y.1.1 : κ → ℝ) := by
  classical
  by_cases hne : Nonempty {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X}
  · -- Reduce to the finite vertex support `V` of `X`.
    let V : Finset ι := hXfin.toFinset.biUnion id
    let α : Type u := {i : ι // i ∈ V}
    have : Fintype α := Fintype.ofFinset V fun _ ↦ Iff.rfl
    let iV : α ↪ ι := ⟨Subtype.val, Subtype.val_injective⟩
    let X_V : PreAbstractSimplicialComplex α :=
      { faces := {τ : Finset α | τ.image iV ∈ X}
        isRelLowerSet_faces := fun {τ} hτ ↦
          ⟨Finset.Nonempty.of_image (X.isRelLowerSet_faces hτ).1, fun ρ hρτ hρne ↦
            (X.isRelLowerSet_faces hτ).2 (Finset.image_subset_image hρτ) (hρne.image iV)⟩ }
    have hXV_fin : X_V.faces.Finite := Set.toFinite _
    have hXV_map : X_V.map iV = X := by
      refine SetLike.ext fun σ ↦ ?_
      rw [mem_map_iff]
      constructor
      · rintro ⟨τ, hτ, rfl⟩; exact hτ
      · intro hσ
        have hσV : σ ⊆ V := Finset.subset_biUnion_of_mem id (hXfin.mem_toFinset.mpr hσ)
        have hpre_eq : (σ.preimage iV Subtype.val_injective.injOn).image iV = σ := by
          rw [Finset.image_preimage]
          ext a
          simp only [Finset.mem_filter, Set.mem_range]
          exact ⟨fun h ↦ h.1, fun ha ↦ ⟨ha, ⟨⟨a, hσV ha⟩, rfl⟩⟩⟩
        refine ⟨σ.preimage iV Subtype.val_injective.injOn, ?_, hpre_eq⟩
        change (σ.preimage iV Subtype.val_injective.injOn).image iV ∈ X
        rwa [hpre_eq]
    let rV : {z : Realization (⊤ : AbstractSimplicialComplex α) // z.1.support ∈ X_V} ≃ₜ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} :=
      (X_V.relabelingHomeomorph iV (PreAbstractSimplicialComplex.le_top X_V)
        (PreAbstractSimplicialComplex.le_top (X_V.map iV))).trans
        (Homeomorph.setCongr
          (s := {x : Realization (⊤ : AbstractSimplicialComplex ι) |
            x.1.support ∈ X_V.map iV})
          (t := {x : Realization (⊤ : AbstractSimplicialComplex ι) | x.1.support ∈ X})
          (by rw [hXV_map]))
    let extV : (α → ℝ) →L[ℝ] (ι → ℝ) := Function.ExtendByZero.continuousLinearMap ℝ ℝ iV
    let resV : (ι → ℝ) →L[ℝ] (α → ℝ) := Pi.compRightL ℝ (fun _ : ι ↦ ℝ) iV
    have hrV_fwd : ∀ z : {z : Realization (⊤ : AbstractSimplicialComplex α) // z.1.support ∈ X_V},
        extV (z.1.1 : α → ℝ) = ((rV z).1.1 : ι → ℝ) := fun z ↦ by
      simp only [rV, extV, Homeomorph.trans_apply]
      exact (relabelingHomeomorph_coe_eq_extendByZero X_V iV
        (PreAbstractSimplicialComplex.le_top X_V)
        (PreAbstractSimplicialComplex.le_top (X_V.map iV)) z).symm
    have hrV_inv : ∀ x : {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X},
        resV (x.1.1 : ι → ℝ) = ((rV.symm x).1.1 : α → ℝ) := fun x ↦ by
      have hx' : x.1.1.support ∈ X_V.map iV := by rw [hXV_map]; exact x.2
      simp only [rV, resV, Homeomorph.symm_trans_apply]
      exact (relabelingHomeomorph_symm_coe_eq_compRightL X_V iV
        (PreAbstractSimplicialComplex.le_top X_V)
        (PreAbstractSimplicialComplex.le_top (X_V.map iV)) ⟨x.1, hx'⟩).symm
    let U_V : {z : Realization (⊤ : AbstractSimplicialComplex α) // z.1.support ∈ X_V} →
        Set (α → ℝ) := fun z ↦ extV ⁻¹' U (rV z)
    let f_V : {z : Realization (⊤ : AbstractSimplicialComplex α) // z.1.support ∈ X_V} →
        (α → ℝ) → E := fun z ↦ f (rV z) ∘ extV
    have hU_V_open : ∀ z, IsOpen (U_V z) := fun z ↦ (hUopen (rV z)).preimage extV.continuous
    have hz_U_V : ∀ z, (z.1.1 : α → ℝ) ∈ U_V z := fun z ↦ by
      change extV (z.1.1 : α → ℝ) ∈ U (rV z)
      rw [hrV_fwd z]
      exact hxU (rV z)
    have hf_V_PL : ∀ z, IsPLOn (f_V z) (U_V z ∩ realizedCoords X_V) := fun z ↦ by
      have hmaps : MapsTo extV (U_V z ∩ realizedCoords X_V) (U (rV z) ∩ realizedCoords X) := by
        rintro _ ⟨hwU, ⟨w, rfl⟩⟩
        exact ⟨hwU, ⟨rV w, (hrV_fwd w).symm⟩⟩
      exact (hfPL (rV z)).comp (isPLOn_continuousAffineMap extV.toContinuousAffineMap _) hmaps
    obtain ⟨κ, _, X', e', gFwd', gInv', hX'fin, hgFwd'PL, hgInv'PL, heFwd', heInv', hsim⟩ :=
      exists_simplexwise_affine_subdivision_aux hXV_fin hU_V_open hz_U_V hf_V_PL
    let e := e'.trans rV
    let gFwd := extV ∘ gFwd'
    let gInv := gInv' ∘ resV
    have hgFwd_PL : IsPLOn gFwd (realizedCoords X') :=
      (isPLOn_continuousAffineMap extV.toContinuousAffineMap Set.univ).comp hgFwd'PL
        (fun _ _ ↦ mem_univ _)
    have hgInv_PL : IsPLOn gInv (realizedCoords X) := by
      have hmaps : MapsTo resV (realizedCoords X) (realizedCoords X_V) := by
        rintro _ ⟨x, rfl⟩
        exact ⟨rV.symm x, (hrV_inv x).symm⟩
      exact hgInv'PL.comp (isPLOn_continuousAffineMap resV.toContinuousAffineMap _) hmaps
    refine ⟨κ, inferInstance, X', e, gFwd, gInv, hX'fin, hgFwd_PL, hgInv_PL, ?_, ?_, ?_⟩
    · intro y
      simp only [gFwd, Function.comp_apply, heFwd' y, hrV_fwd (e' y), Homeomorph.trans_apply, e]
    · intro x
      simp only [gInv, Function.comp_apply, hrV_inv x, heInv' (rV.symm x),
        Homeomorph.symm_trans_apply, e]
    · intro σ hσ
      obtain ⟨z₀, A, hA⟩ := hsim σ hσ
      refine ⟨rV z₀, A, fun y hy ↦ ?_⟩
      obtain ⟨hyU, hyEq⟩ := hA y hy
      refine ⟨?_, ?_⟩
      · simpa only [U_V, Set.mem_preimage, hrV_fwd (e' y), Homeomorph.trans_apply, e] using hyU
      · simpa only [f_V, Function.comp_apply, hrV_fwd (e' y), Homeomorph.trans_apply, e] using hyEq
  · have : IsEmpty {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} :=
      not_nonempty_iff.mp hne
    let κ : Type u := PEmpty.{u + 1}
    let X' : PreAbstractSimplicialComplex κ := ⊥
    have : IsEmpty {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} :=
      isEmpty_realization_of_eq_bot rfl
    let e : {y : Realization (⊤ : AbstractSimplicialComplex κ) // y.1.support ∈ X'} ≃ₜ
        {x : Realization (⊤ : AbstractSimplicialComplex ι) // x.1.support ∈ X} :=
      { toEquiv := Equiv.equivOfIsEmpty _ _
        continuous_toFun := continuous_iff_continuousAt.mpr fun y ↦ IsEmpty.elim inferInstance y
        continuous_invFun := continuous_iff_continuousAt.mpr fun x ↦ IsEmpty.elim inferInstance x }
    refine ⟨κ, inferInstance, X', e, fun _ ↦ 0, fun _ ↦ 0, Set.finite_empty,
      isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (κ → ℝ) (0 : ι → ℝ)) _,
      isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ (ι → ℝ) (0 : κ → ℝ)) _,
      fun y ↦ IsEmpty.elim inferInstance y,
      fun x ↦ IsEmpty.elim inferInstance x,
      fun σ hσ ↦ hσ.elim⟩

end AffineSubdivision

end PreAbstractSimplicialComplex
