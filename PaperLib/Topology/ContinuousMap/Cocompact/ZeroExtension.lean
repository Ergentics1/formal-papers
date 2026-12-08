module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Isometric Open Zero-Extension on $C_0$

This module constructs and characterizes extension by zero from an open subset $U \subseteq X$ of
an $R_1$ (preregular) topological space $X$:

* Extending any $f \in C_0(U, E)$ by $0$ outside $U$ yields a continuous map vanishing at infinity
  $j_!(f) \in C_0(X, E)$ (`PaperLib.ZeroAtInftyContinuousMap.extendZero`).
* The map $j_!$ is injective with range precisely $\{g \in C_0(X, E) : \forall x \notin U,\,
  g(x) = 0\}$ (`PaperLib.ZeroAtInftyContinuousMap.range_extendZero`), which is closed whenever $E$
  is a normed additive commutative group
  (`PaperLib.ZeroAtInftyContinuousMap.isClosed_range_extendZero`).
* Algebraically and metrically, $j_!$ upgrades to a $\mathbb{K}$-linear isometry
  (`PaperLib.ZeroAtInftyContinuousMap.extendZeroLinearIsometry`) and a non-unital $^*$-algebra
  homomorphism (`PaperLib.ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom`).

## Main declarations

- `PaperLib.ZeroAtInftyContinuousMap.extendZero`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZero_coe`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_mem`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZero_apply_of_notMem`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZero_injective`,
  `PaperLib.ZeroAtInftyContinuousMap.range_extendZero`
- `PaperLib.ZeroAtInftyContinuousMap.norm_extendZero`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZeroLinearIsometry`,
  `PaperLib.ZeroAtInftyContinuousMap.isClosed_range_extendZero`,
  `PaperLib.ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom`
-/

@[expose] public section

open Filter Set ZeroAtInftyContinuousMap
open scoped Topology ZeroAtInfty

namespace PaperLib.ZeroAtInftyContinuousMap

/-! ### Isometric open zero-extension -/

section OpenZeroExtension

section Aux

variable {X E : Type*} [TopologicalSpace X] {U : Set X} [TopologicalSpace E] [Zero E]

private lemma extendZeroAux_eq_zero_of_notMem (f : C₀(U, E)) {x : X} (hx : x ∉ U) :
    Function.extend Subtype.val (⇑f) (0 : X → E) x = 0 :=
  Function.extend_apply' (⇑f) (0 : X → E) x (by rintro ⟨⟨y, hy⟩, rfl⟩; exact hx hy)

private lemma extendZeroAux_mem_of_notMem_image (f : C₀(U, E)) {W : Set E} (hW : W ∈ 𝓝 (0 : E))
    {K : Set U} (hKW : Kᶜ ⊆ f ⁻¹' W) {z : X} (hzK : z ∉ Subtype.val '' K) :
    Function.extend Subtype.val (⇑f) (0 : X → E) z ∈ W := by
  by_cases hz : z ∈ U
  · have hmem : (⟨z, hz⟩ : U) ∉ K := fun h ↦ hzK ⟨⟨z, hz⟩, h, rfl⟩
    have hval : Function.extend Subtype.val (⇑f) (0 : X → E) z = f ⟨z, hz⟩ :=
      Subtype.coe_injective.extend_apply (⇑f) (0 : X → E) ⟨z, hz⟩
    rw [hval]
    exact hKW hmem
  · rw [extendZeroAux_eq_zero_of_notMem f hz]
    exact mem_of_mem_nhds hW

private lemma tendsto_cocompact_extendZeroAux (f : C₀(U, E)) :
    Tendsto (Function.extend Subtype.val (⇑f) (0 : X → E)) (cocompact X) (𝓝 0) := by
  intro W hW
  obtain ⟨K, hK, hKW⟩ := mem_cocompact.mp (zero_at_infty f hW)
  refine mem_cocompact.mpr ⟨Subtype.val '' K, hK.image continuous_subtype_val, fun z hz ↦ ?_⟩
  exact extendZeroAux_mem_of_notMem_image f hW hKW hz

private lemma continuous_extendZeroAux [R1Space X] (hU : IsOpen U) (f : C₀(U, E)) :
    Continuous (Function.extend Subtype.val (⇑f) (0 : X → E)) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  by_cases hx : x ∈ U
  · have h_on : ContinuousOn (Function.extend Subtype.val (⇑f) (0 : X → E)) U := by
      rw [continuousOn_iff_continuous_domRestrict]
      have h_eq : U.domRestrict (Function.extend Subtype.val (⇑f) (0 : X → E)) = ⇑f := by
        ext u
        exact Subtype.coe_injective.extend_apply (⇑f) (0 : X → E) u
      rw [h_eq]
      exact map_continuous f
    exact h_on.continuousAt (hU.mem_nhds hx)
  · rw [ContinuousAt, extendZeroAux_eq_zero_of_notMem f hx, tendsto_def]
    intro W hW
    obtain ⟨K, hK, hKW⟩ := mem_cocompact.mp (zero_at_infty f hW)
    have hK' : IsCompact (Subtype.val '' K) := hK.image continuous_subtype_val
    have hcl : closure (Subtype.val '' K) ⊆ U :=
      hK'.closure_subset_of_isOpen hU (Subtype.coe_image_subset U K)
    have hx_compl : x ∈ (closure (Subtype.val '' K))ᶜ := fun hmem ↦ hx (hcl hmem)
    refine Filter.mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds hx_compl) fun z hz ↦ ?_
    exact extendZeroAux_mem_of_notMem_image f hW hKW (fun hzK ↦ hz (subset_closure hzK))

end Aux

variable {X : Type*} [TopologicalSpace X] [R1Space X] {U : Set X}

section TopologicalZero

variable {E : Type*} [TopologicalSpace E] [Zero E]

/-- Extension by zero `j_!(f) : C₀(X, E)` of `f : C₀(U, E)` from an open subset `U` of an `R₁`
topological space `X`. -/
noncomputable def extendZero (hU : IsOpen U) (f : C₀(U, E)) : C₀(X, E) where
  toFun := Function.extend Subtype.val (⇑f) (0 : X → E)
  continuous_toFun := by exact continuous_extendZeroAux hU f
  zero_at_infty' := by exact tendsto_cocompact_extendZeroAux f

/-- Definitional unfolding of `PaperLib.ZeroAtInftyContinuousMap.extendZero`. -/
lemma extendZero_def (hU : IsOpen U) (f : C₀(U, E)) :
    (extendZero hU f : X → E) = Function.extend Subtype.val (⇑f) (0 : X → E) :=
  rfl

/-- On `U`, `extendZero hU f` evaluates to `f`. -/
@[grind =]
theorem extendZero_coe (hU : IsOpen U) (f : C₀(U, E)) (u : U) :
    extendZero hU f u = f u :=
  Subtype.coe_injective.extend_apply (⇑f) (0 : X → E) u

/-- At a point `x ∈ U`, `extendZero hU f x` equals `f ⟨x, hx⟩`. -/
@[simp, grind =]
theorem extendZero_apply_of_mem (hU : IsOpen U) (f : C₀(U, E)) {x : X} (hx : x ∈ U) :
    extendZero hU f x = f ⟨x, hx⟩ :=
  extendZero_coe hU f ⟨x, hx⟩

/-- Outside `U`, `extendZero hU f` vanishes. -/
@[simp, grind =]
theorem extendZero_apply_of_notMem (hU : IsOpen U) (f : C₀(U, E)) {x : X} (hx : x ∉ U) :
    extendZero hU f x = 0 :=
  extendZeroAux_eq_zero_of_notMem f hx

/-- Extension by zero from an open subset `U ⊆ X` is injective on `C₀(U, E)`. -/
theorem extendZero_injective (hU : IsOpen U) :
    Function.Injective (extendZero (E := E) hU) := by
  intro f₁ f₂ h
  ext u
  simpa only [extendZero_coe] using congr($h u)

/-- The image of `extendZero hU : C₀(U, E) → C₀(X, E)` consists precisely of those functions in
`C₀(X, E)` that vanish outside `U`. -/
theorem range_extendZero (hU : IsOpen U) :
    Set.range (extendZero (E := E) hU) = {g : C₀(X, E) | ∀ x ∉ U, g x = 0} := by
  ext g
  refine ⟨?_, fun hg ↦ ?_⟩
  · rintro ⟨f, rfl⟩ x hx
    exact extendZero_apply_of_notMem hU f hx
  · have hf_zero : Tendsto (fun u : U ↦ g u) (cocompact U) (𝓝 0) := by
      intro W hW
      obtain ⟨W₀, hW₀W, hW₀_open, h0W₀⟩ := mem_nhds_iff.mp hW
      obtain ⟨L, hL, hLW₀⟩ := mem_cocompact.mp (zero_at_infty g (hW₀_open.mem_nhds h0W₀))
      let F : Set X := (g ⁻¹' W₀)ᶜ
      have hF_closed : IsClosed F := (hW₀_open.preimage (map_continuous g)).isClosed_compl
      have hFL : F ⊆ L := compl_subset_comm.mp hLW₀
      have hF_comp : IsCompact F := hL.of_isClosed_subset hF_closed hFL
      have hFU : F ⊆ U := by
        intro x hxF
        by_contra hxU
        exact hxF (by simpa only [mem_preimage, hg x hxU] using h0W₀)
      have hKU_comp : IsCompact (Subtype.val ⁻¹' F : Set U) := by
        rw [Topology.IsInducing.subtypeVal.isCompact_iff]
        rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hFU]
      refine mem_cocompact.mpr ⟨Subtype.val ⁻¹' F, hKU_comp, fun u hu ↦ ?_⟩
      have huW₀ : g u ∈ W₀ := not_not.mp hu
      exact hW₀W huW₀
    let f : C₀(U, E) := ⟨⟨fun u ↦ g u, (map_continuous g).comp continuous_subtype_val⟩, hf_zero⟩
    refine ⟨f, ext fun x ↦ ?_⟩
    by_cases hx : x ∈ U
    · exact extendZero_apply_of_mem hU f hx
    · rw [extendZero_apply_of_notMem hU f hx, hg x hx]

/-- Extension by zero preserves `0`. -/
@[simp, grind =]
theorem extendZero_zero (hU : IsOpen U) : extendZero hU (0 : C₀(U, E)) = 0 := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

end TopologicalZero

section Algebraic

/-- Extension by zero preserves addition. -/
@[simp, grind =]
theorem extendZero_add {E : Type*} [TopologicalSpace E] [AddZeroClass E] [ContinuousAdd E]
    (hU : IsOpen U) (f₁ f₂ : C₀(U, E)) :
    extendZero hU (f₁ + f₂) = extendZero hU f₁ + extendZero hU f₂ := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

/-- Extension by zero preserves scalar multiplication. -/
@[simp, grind =]
theorem extendZero_smul {S E : Type*} [TopologicalSpace E] [Zero E] [SMulZeroClass S E]
    [ContinuousConstSMul S E] (hU : IsOpen U) (c : S) (f : C₀(U, E)) :
    extendZero hU (c • f) = c • extendZero hU f := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

/-- Extension by zero preserves multiplication. -/
@[simp, grind =]
theorem extendZero_mul {E : Type*} [TopologicalSpace E] [MulZeroClass E] [ContinuousMul E]
    (hU : IsOpen U) (f₁ f₂ : C₀(U, E)) :
    extendZero hU (f₁ * f₂) = extendZero hU f₁ * extendZero hU f₂ := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx]

/-- Extension by zero preserves `star`. -/
@[simp, grind =]
theorem extendZero_star {E : Type*} [TopologicalSpace E] [AddMonoid E] [StarAddMonoid E]
    [ContinuousStar E] (hU : IsOpen U) (f : C₀(U, E)) :
    extendZero hU (star f) = star (extendZero hU f) := by
  ext x
  by_cases hx : x ∈ U <;> simp [hx, star_apply]

end Algebraic

section Normed

/-- Extension by zero from an open subset `U ⊆ X` preserves the supremum norm. -/
@[simp, grind =]
theorem norm_extendZero {E : Type*} [SeminormedAddCommGroup E] (hU : IsOpen U) (f : C₀(U, E)) :
    ‖extendZero hU f‖ = ‖f‖ := by
  refine le_antisymm ((norm_le (norm_nonneg f)).mpr fun x ↦ ?_)
    ((norm_le (norm_nonneg (extendZero hU f))).mpr fun u ↦ ?_)
  · by_cases hx : x ∈ U
    · rw [extendZero_apply_of_mem hU f hx]
      exact norm_coe_le_norm f ⟨x, hx⟩
    · rw [extendZero_apply_of_notMem hU f hx, norm_zero]
      exact norm_nonneg f
  · rw [← extendZero_coe hU f u]
    exact norm_coe_le_norm (extendZero hU f) u

/-- Extension by zero from an open subset `U ⊆ X` as a `𝕜`-linear isometry
`C₀(U, E) →ₗᵢ[𝕜] C₀(X, E)`. -/
noncomputable def extendZeroLinearIsometry (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hU : IsOpen U) :
    C₀(U, E) →ₗᵢ[𝕜] C₀(X, E) where
  toFun := extendZero hU
  map_add' := extendZero_add hU
  map_smul' := extendZero_smul hU
  norm_map' := norm_extendZero hU

/-- Definitional unfolding of `PaperLib.ZeroAtInftyContinuousMap.extendZeroLinearIsometry`. -/
lemma extendZeroLinearIsometry_def (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hU : IsOpen U) :
    extendZeroLinearIsometry 𝕜 E hU =
      { toFun := extendZero hU
        map_add' := extendZero_add hU
        map_smul' := extendZero_smul hU
        norm_map' := norm_extendZero hU } :=
  rfl

/-- Application of `extendZeroLinearIsometry 𝕜 E hU` agrees with `extendZero hU`. -/
@[simp, grind =]
theorem extendZeroLinearIsometry_apply (𝕜 E : Type*) [NormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] (hU : IsOpen U) (f : C₀(U, E)) :
    extendZeroLinearIsometry 𝕜 E hU f = extendZero hU f :=
  rfl

/-- For a normed additive commutative group `E`, the range of `extendZero hU : C₀(U, E) → C₀(X, E)`
is closed in `C₀(X, E)`. -/
theorem isClosed_range_extendZero {E : Type*} [NormedAddCommGroup E] (hU : IsOpen U) :
    IsClosed (Set.range (extendZero (E := E) hU)) := by
  rw [range_extendZero hU]
  have h_eq :
      {g : C₀(X, E) | ∀ x ∉ U, g x = 0} =
        ⋂ (u : (Uᶜ : Set X)), {g : C₀(X, E) | g u.1 = 0} := by
    ext g
    simp
  rw [h_eq]
  refine isClosed_iInter fun u ↦ ?_
  have hcont : Continuous (fun g : C₀(X, E) ↦ g u.1) := by
    simpa only [funext (evalCLM_apply (α := X) (β := E) ℕ u.1)] using
      (evalCLM (α := X) (β := E) ℕ u.1).continuous
  exact isClosed_eq hcont continuous_const

end Normed

section StarAlgHom

variable (S R : Type*) [Semiring S] [TopologicalSpace R] [NonUnitalNonAssocSemiring R]
  [IsTopologicalSemiring R] [Module S R] [ContinuousConstSMul S R]
  [StarAddMonoid R] [ContinuousStar R]

/-- Extension by zero from an open subset `U ⊆ X` as a non-unital `⋆`-algebra homomorphism
`C₀(U, R) →⋆ₙₐ[S] C₀(X, R)`. -/
noncomputable def extendZeroNonUnitalStarAlgHom (hU : IsOpen U) :
    C₀(U, R) →⋆ₙₐ[S] C₀(X, R) where
  toFun := extendZero hU
  map_smul' := extendZero_smul hU
  map_zero' := extendZero_zero hU
  map_add' := extendZero_add hU
  map_mul' := extendZero_mul hU
  map_star' := extendZero_star hU

/-- Definitional unfolding of `PaperLib.ZeroAtInftyContinuousMap.extendZeroNonUnitalStarAlgHom`. -/
lemma extendZeroNonUnitalStarAlgHom_def (hU : IsOpen U) :
    extendZeroNonUnitalStarAlgHom S R hU =
      { toFun := extendZero hU
        map_smul' := extendZero_smul hU
        map_zero' := extendZero_zero hU
        map_add' := extendZero_add hU
        map_mul' := extendZero_mul hU
        map_star' := extendZero_star hU } :=
  rfl

/-- Application of `extendZeroNonUnitalStarAlgHom S R hU` agrees with `extendZero hU`. -/
@[simp, grind =]
theorem extendZeroNonUnitalStarAlgHom_apply (hU : IsOpen U) (f : C₀(U, R)) :
    extendZeroNonUnitalStarAlgHom S R hU f = extendZero hU f :=
  rfl

end StarAlgHom

end OpenZeroExtension

end PaperLib.ZeroAtInftyContinuousMap
