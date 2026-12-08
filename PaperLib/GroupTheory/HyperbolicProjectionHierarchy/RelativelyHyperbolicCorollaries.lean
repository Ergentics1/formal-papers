module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph

/-!
# Relative Hyperbolicity Invariance, Mackay–Sisto Hierarchy API, and Bowditch–Buyalo Corollaries

This module develops structural invariance, equivalence characterizations, and metric-tree-product
corollaries for Farb–Bowditch relative hyperbolicity and Mackay–Sisto blowup hierarchies on top of
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph`.

under standard Lean axioms, we establish functorial graph isomorphisms of
`Group.conedOffCayleyGraph` under group
isomorphisms and peripheral reindexings, invariance of `Group.IsRelativelyHyperbolic` under both,
its equivalence with Gromov hyperbolicity of the coned-off metric, local finiteness and fineness of
finite-generator Cayley graphs, the empty-peripheral reduction of relative hyperbolicity to
ordinary Rips/Gromov hyperbolicity, the contrapositive of Bowditch almost-malnormality, metric
transfer and uniform peripheral-piece tree-product stabilization for
`Group.AdmitsMackaySistoHierarchy`, and `MulEquiv` invariance of Mackay–Sisto hierarchies.

Building on Bowditch's coned-off tight-geodesic theorem, we derive (under standard Lean axioms)
tight-geodesic
existence for hyperbolic Cayley graphs; combining this with the Bell–Fujiwara–Buyalo tree-product
embedding and Mackay–Sisto blowup `megatheorem`s, we then derive `@[megatheorem_corollary]`
results for empty-peripheral relatively hyperbolic groups, quantitative and `dist`-transferred
coned-off tree-product embeddings, quantitative peripheral undistortion and its contrapositive,
`dist`-transferred Mackay–Sisto blowups, and simultaneous uniform metric-tree-product embeddings
of peripheral subgroups, blowup pieces, and the coned-off graph.

## Main declarations

- `Group.conedOffCayleyGraphMulEquivIso`, `Group.conedOffCayleyGraphEquivIndexIso`,
  `MulEquiv.isRelativelyHyperbolic_iff`, `Equiv.isRelativelyHyperbolic_iff`,
  `Group.isRelativelyHyperbolic_iff_exists_conedOff_isGromovHyperbolic`,
  `Group.mulCayleyLocallyFiniteOfFinite`, `Group.isFine_mulCayley_of_finite`,
  `Group.isRelativelyHyperbolic_iff_of_isEmpty`,
  `Group.isRelativelyHyperbolic_iff_exists_mulCayley_isGromovHyperbolic_of_isEmpty`,
  `Group.not_isRelativelyHyperbolic_of_infinite_inter_conj`
- `Group.AdmitsMackaySistoHierarchy.exists_embedding_of_dist_eq`,
  `Group.AdmitsMackaySistoHierarchy.exists_conedOff_vertex_embedding`,
  `Group.AdmitsMackaySistoHierarchy.exists_uniform_piece_treeProduct`,
  `MulEquiv.admitsMackaySistoHierarchy_iff`
- `Group.hasTightGeodesics_mulCayley_of_isRipsHyperbolic`,
  `Group.hasTightGeodesics_mulCayley_of_isGromovHyperbolic`,
  `Group.exists_admitsTreeProductEmbedding_of_isRipsHyperbolic_mulCayley`,
  `Group.exists_admitsTreeProductEmbedding_of_isGromovHyperbolic_mulCayley`,
  `Group.IsRelativelyHyperbolic.exists_admitsTreeProductEmbedding_of_isEmpty`,
  `Group.IsRelativelyHyperbolic.exists_conedOff_treeProductWith_of_finite_gen`,
  `Group.IsRelativelyHyperbolic.exists_conedOff_treeProduct_of_dist_eq`,
  `Group.IsRelativelyHyperbolic.isUndistortedWRT_peripheral`,
  `Group.not_isRelativelyHyperbolic_of_not_isUndistorted`,
  `Group.IsRelativelyHyperbolic.exists_mackaySistoHierarchy_of_dist_eq`,
  `Group.IsRelativelyHyperbolic.exists_mackaySistoHierarchy_conedOff_of_dist_eq`,
  `Group.IsRelativelyHyperbolic.exists_simultaneous_piece_and_conedOff_treeProduct`
-/

@[expose] public section

open scoped Pointwise

namespace Group

/-! ### 1. standard Lean axioms Invariance, Equivalences, and Contrapositives for Relative
Hyperbolicity -/

section RelativeHyperbolicityInvariance

private def quotientMapOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {H₁ : Subgroup G₁} {H₂ : Subgroup G₂} (hH : ∀ x : G₁, x ∈ H₁ ↔ e x ∈ H₂) :
    (G₁ ⧸ H₁) ≃ (G₂ ⧸ H₂) where
  toFun c := Quotient.liftOn' c (fun g ↦ (e g : G₂ ⧸ H₂)) fun g₁ g₂ hrel ↦ by
    apply QuotientGroup.eq.mpr
    rw [← map_inv, ← map_mul]
    exact (hH _).mp (QuotientGroup.leftRel_apply.mp hrel)
  invFun c := Quotient.liftOn' c (fun g ↦ (e.symm g : G₁ ⧸ H₁)) fun g₁ g₂ hrel ↦ by
    apply QuotientGroup.eq.mpr
    rw [hH, map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply]
    exact QuotientGroup.leftRel_apply.mp hrel
  left_inv c := Quotient.inductionOn' c fun g ↦ by
    change (e.symm (e g) : G₁ ⧸ H₁) = (g : G₁ ⧸ H₁); rw [e.symm_apply_apply]
  right_inv c := Quotient.inductionOn' c fun g ↦ by
    change (e (e.symm g) : G₂ ⧸ H₂) = (g : G₂ ⧸ H₂); rw [e.apply_symm_apply]

private def conedOffCayleyGraphIsoOfMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {S₁ : Set G₁} {S₂ : Set G₂} (hS : e '' S₁ = S₂)
    {κ : Type*} {H₁ : κ → Subgroup G₁} {H₂ : κ → Subgroup G₂}
    (hH : ∀ (k : κ) (x : G₁), x ∈ H₁ k ↔ e x ∈ H₂ k) :
    conedOffCayleyGraph S₁ H₁ ≃g conedOffCayleyGraph S₂ H₂ where
  toFun
    | .inl g => .inl (e g)
    | .inr ⟨k, c⟩ => .inr ⟨k, quotientMapOfMulEquiv e (hH k) c⟩
  invFun
    | .inl g => .inl (e.symm g)
    | .inr ⟨k, c⟩ => .inr ⟨k, (quotientMapOfMulEquiv e (hH k)).symm c⟩
  left_inv u := by cases u with | inl _ => simp | inr p => rcases p with ⟨_, _⟩; simp
  right_inv u := by cases u with | inl _ => simp | inr p => rcases p with ⟨_, _⟩; simp
  map_rel_iff' {u v} := by
    cases u with
    | inl g₁ => cases v with
      | inl g₂ =>
        simp only [Equiv.coe_fn_mk, conedOffCayleyGraph_adj_inl_inl, ne_eq,
          EmbeddingLike.apply_eq_iff_eq]
        refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
          rw [← map_inv, ← map_mul, ← hS, e.injective.mem_set_image]
      | inr p =>
        rcases p with ⟨k, c⟩
        exact (quotientMapOfMulEquiv e (hH k)).injective.eq_iff (a := (g₁ : G₁ ⧸ H₁ k)) (b := c)
    | inr p => cases v with
      | inl g₂ =>
        rcases p with ⟨k, c⟩
        exact (quotientMapOfMulEquiv e (hH k)).injective.eq_iff (a := (g₂ : G₁ ⧸ H₁ k)) (b := c)
      | inr _ => simp

/-- Graph isomorphism on coned-off Cayley graphs induced by a group isomorphism `e : G₁ ≃* G₂`,
carrying `conedOffCayleyGraph S H` onto `conedOffCayleyGraph (e '' S) (Subgroup.map e ∘ H)`. -/
def conedOffCayleyGraphMulEquivIso {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (S : Set G₁) {κ : Type*} (H : κ → Subgroup G₁) :
    conedOffCayleyGraph S H ≃g
      conedOffCayleyGraph (e '' S) (fun k ↦ Subgroup.map (e : G₁ →* G₂) (H k)) where
  toFun
    | .inl g => .inl (e g)
    | .inr ⟨k, c⟩ => .inr ⟨k, Quotient.liftOn' c
        (fun g ↦ (e g : G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H k))) fun g₁ g₂ hrel ↦ by
          apply QuotientGroup.eq.mpr
          rw [← map_inv, ← map_mul]
          exact ⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.mp hrel, rfl⟩⟩
  invFun
    | .inl g => .inl (e.symm g)
    | .inr ⟨k, c⟩ => .inr ⟨k, Quotient.liftOn' c
        (fun g ↦ (e.symm g : G₁ ⧸ H k)) fun g₁ g₂ hrel ↦ by
          apply QuotientGroup.eq.mpr
          obtain ⟨x, hx, hxe⟩ := QuotientGroup.leftRel_apply.mp hrel
          have hmul : (e.symm g₁)⁻¹ * e.symm g₂ = x := by
            apply e.injective
            rw [map_mul, map_inv, e.apply_symm_apply, e.apply_symm_apply, ← hxe]; rfl
          rw [hmul]; exact hx⟩
  left_inv u := by
    cases u with
    | inl _ => simp
    | inr p =>
      rcases p with ⟨k, c⟩
      refine Quotient.inductionOn' c fun g ↦ congrArg Sum.inr ?_
      change (⟨k, (e.symm (e g) : G₁ ⧸ H k)⟩ : Σ i : κ, G₁ ⧸ H i) = _; rw [e.symm_apply_apply]
  right_inv u := by
    cases u with
    | inl _ => simp
    | inr p =>
      rcases p with ⟨k, c⟩
      refine Quotient.inductionOn' c fun g ↦ congrArg Sum.inr ?_
      change (⟨k, (e (e.symm g) : G₂ ⧸ _)⟩ : Σ i : κ, G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H i)) = _
      rw [e.apply_symm_apply]
  map_rel_iff' {u v} := by
    have hquot (k : κ) (a b : G₁) :
        ((e a : G₂) : G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H k)) =
          ((e b : G₂) : G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H k)) ↔
        (a : G₁ ⧸ H k) = (b : G₁ ⧸ H k) := by
      rw [QuotientGroup.eq, QuotientGroup.eq, ← map_inv, ← map_mul, Subgroup.mem_map]
      simp only [MonoidHom.coe_ofClass, EmbeddingLike.apply_eq_iff_eq, exists_eq_right]
    cases u with
    | inl g₁ => cases v with
      | inl g₂ =>
        simp only [Equiv.coe_fn_mk, conedOffCayleyGraph_adj_inl_inl, ne_eq,
          EmbeddingLike.apply_eq_iff_eq]
        refine and_congr_right fun _ ↦ or_congr ?_ ?_ <;>
          rw [← map_inv, ← map_mul, e.injective.mem_set_image]
      | inr p =>
        rcases p with ⟨k, c⟩
        exact Quotient.inductionOn' c fun g₂ ↦ hquot k g₁ g₂
    | inr p => cases v with
      | inl g₂ =>
        rcases p with ⟨k, c⟩
        exact Quotient.inductionOn' c fun g₁ ↦ hquot k g₂ g₁
      | inr q => rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩; exact Iff.rfl

@[simp, grind =] theorem conedOffCayleyGraphMulEquivIso_apply_inl {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (S : Set G₁) {κ : Type*} (H : κ → Subgroup G₁) (g : G₁) :
    conedOffCayleyGraphMulEquivIso e S H (.inl g) = .inl (e g) := rfl

@[simp, grind =] theorem conedOffCayleyGraphMulEquivIso_apply_inr_mk {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (S : Set G₁) {κ : Type*} (H : κ → Subgroup G₁)
    (k : κ) (g : G₁) :
    conedOffCayleyGraphMulEquivIso e S H (.inr ⟨k, (g : G₁ ⧸ H k)⟩) =
      .inr ⟨k, (e g : G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H k))⟩ := rfl

@[simp, grind =] theorem conedOffCayleyGraphMulEquivIso_symm_apply_inl {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (S : Set G₁) {κ : Type*} (H : κ → Subgroup G₁) (g : G₂) :
    (conedOffCayleyGraphMulEquivIso e S H).symm (.inl g) = .inl (e.symm g) := rfl

@[simp, grind =] theorem conedOffCayleyGraphMulEquivIso_symm_apply_inr_mk {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] (e : G₁ ≃* G₂) (S : Set G₁) {κ : Type*} (H : κ → Subgroup G₁)
    (k : κ) (g : G₂) :
    (conedOffCayleyGraphMulEquivIso e S H).symm
        (.inr ⟨k, (g : G₂ ⧸ Subgroup.map (e : G₁ →* G₂) (H k))⟩) =
      .inr ⟨k, (e.symm g : G₁ ⧸ H k)⟩ := rfl

/-- Graph isomorphism on coned-off Cayley graphs induced by reindexing the peripheral family along
an equivalence `e : κ₁ ≃ κ₂`. -/
def conedOffCayleyGraphEquivIndexIso {G : Type*} [Group G] (S : Set G)
    {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G) :
    conedOffCayleyGraph S (H ∘ e) ≃g conedOffCayleyGraph S H where
  toFun
    | .inl g => .inl g
    | .inr ⟨k, c⟩ => .inr ⟨e k, c⟩
  invFun
    | .inl g => .inl g
    | .inr ⟨k, c⟩ =>
      .inr ⟨e.symm k, cast (congrArg (fun j ↦ G ⧸ H j) (e.apply_symm_apply k).symm) c⟩
  left_inv u := by
    cases u with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨k, _⟩; exact congrArg Sum.inr (Sigma.ext (e.symm_apply_apply k) (cast_heq _ _))
  right_inv u := by
    cases u with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨k, _⟩; exact congrArg Sum.inr (Sigma.ext (e.apply_symm_apply k) (cast_heq _ _))
  map_rel_iff' {u v} := by
    cases u with
    | inl _ => cases v with
      | inl _ => exact Iff.rfl
      | inr p => rcases p with ⟨_, _⟩; exact Iff.rfl
    | inr p => cases v with
      | inl _ => rcases p with ⟨_, _⟩; exact Iff.rfl
      | inr q => rcases p with ⟨_, _⟩; rcases q with ⟨_, _⟩; exact Iff.rfl

/-- Definitional unfolding of the underlying map of `Group.conedOffCayleyGraphEquivIndexIso`. -/
theorem conedOffCayleyGraphEquivIndexIso_def {G : Type*} [Group G] (S : Set G)
    {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G) :
    (conedOffCayleyGraphEquivIndexIso S e H :
        (G ⊕ Σ k : κ₁, G ⧸ (H ∘ e) k) → G ⊕ Σ k : κ₂, G ⧸ H k) =
      fun | .inl g => .inl g | .inr ⟨k, c⟩ => .inr ⟨e k, c⟩ := rfl

@[simp, grind =] theorem conedOffCayleyGraphEquivIndexIso_apply_inl {G : Type*} [Group G]
    (S : Set G) {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G) (g : G) :
    conedOffCayleyGraphEquivIndexIso S e H (.inl g) = .inl g := rfl

@[simp, grind =] theorem conedOffCayleyGraphEquivIndexIso_apply_inr {G : Type*} [Group G]
    (S : Set G) {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G)
    (k : κ₁) (c : G ⧸ H (e k)) :
    conedOffCayleyGraphEquivIndexIso S e H (.inr ⟨k, c⟩) = .inr ⟨e k, c⟩ := rfl

@[simp, grind =] theorem conedOffCayleyGraphEquivIndexIso_symm_apply_inl {G : Type*} [Group G]
    (S : Set G) {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G) (g : G) :
    (conedOffCayleyGraphEquivIndexIso S e H).symm (.inl g) = .inl g := rfl

@[simp, grind =] theorem conedOffCayleyGraphEquivIndexIso_symm_apply_inr {G : Type*} [Group G]
    (S : Set G) {κ₁ κ₂ : Type*} (e : κ₁ ≃ κ₂) (H : κ₂ → Subgroup G)
    (k : κ₁) (c : G ⧸ H (e k)) :
    (conedOffCayleyGraphEquivIndexIso S e H).symm (.inr ⟨e k, c⟩) = .inr ⟨k, c⟩ :=
  (conedOffCayleyGraphEquivIndexIso S e H).symm_apply_apply (.inr ⟨k, c⟩)

private lemma isRelativelyHyperbolic_map_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {κ : Type*} {H : κ → Subgroup G₁} (hRH : IsRelativelyHyperbolic G₁ H) :
    IsRelativelyHyperbolic G₂ (fun k ↦ Subgroup.map e.toMonoidHom (H k)) := by
  obtain ⟨hfin, hfg, S, hS_fin, hS, hrips, hfine⟩ := isRelativelyHyperbolic_iff.mp hRH
  have hSe : Subgroup.closure (e '' S) = ⊤ := by
    change Subgroup.closure (e.toMonoidHom '' S) = ⊤
    rw [← MonoidHom.map_closure, hS, Subgroup.map_top_of_surjective _ e.surjective]
  have hfg' : ∀ k : κ, Group.FG (Subgroup.map e.toMonoidHom (H k)) := fun k ↦ by
    have _ : Group.FG (H k) := hfg k
    exact Group.fg_of_surjective (f := (e.subgroupMap (H k)).toMonoidHom)
      (e.subgroupMap (H k)).surjective
  exact isRelativelyHyperbolic_iff.mpr ⟨hfin, hfg', e '' S, hS_fin.image e, hSe,
    (conedOffCayleyGraphMulEquivIso e S H).isRipsHyperbolic_iff.mp hrips,
    (conedOffCayleyGraphMulEquivIso e S H).isFine_iff.mp hfine⟩

/-- Group isomorphisms preserve `Group.IsRelativelyHyperbolic` along imaged peripheral subgroup
families. -/
theorem _root_.MulEquiv.isRelativelyHyperbolic_iff {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {κ : Type*} {H : κ → Subgroup G₁} :
    IsRelativelyHyperbolic G₁ H ↔
      IsRelativelyHyperbolic G₂ (fun k ↦ Subgroup.map e.toMonoidHom (H k)) := by
  refine ⟨isRelativelyHyperbolic_map_of_mulEquiv e, fun hRH₂ ↦ ?_⟩
  have hback := isRelativelyHyperbolic_map_of_mulEquiv e.symm hRH₂
  have hH_eq :
      (fun k ↦ Subgroup.map e.symm.toMonoidHom (Subgroup.map e.toMonoidHom (H k))) = H := by
    funext k; rw [Subgroup.map_map]; ext x; simp
  rwa [hH_eq] at hback

/-- Reindexing the peripheral family along an equivalence `e : κ₁ ≃ κ₂` preserves
`Group.IsRelativelyHyperbolic`. -/
theorem _root_.Equiv.isRelativelyHyperbolic_iff {G : Type*} [Group G] {κ₁ κ₂ : Type*}
    (e : κ₁ ≃ κ₂) {H : κ₂ → Subgroup G} :
    IsRelativelyHyperbolic G (H ∘ e) ↔ IsRelativelyHyperbolic G H := by
  simp only [Group.isRelativelyHyperbolic_iff]
  refine and_congr e.finite_iff (and_congr
    ⟨fun h k ↦ (e.apply_symm_apply k) ▸ h (e.symm k), fun h k ↦ h (e k)⟩ ?_)
  refine exists_congr fun S ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact and_congr (conedOffCayleyGraphEquivIndexIso S e H).isRipsHyperbolic_iff
    (conedOffCayleyGraphEquivIndexIso S e H).isFine_iff

/-- Characterization of Bowditch relative hyperbolicity using Gromov hyperbolicity of the
shortest-walk coned-off vertex metric in place of combinatorial Rips hyperbolicity. -/
theorem isRelativelyHyperbolic_iff_exists_conedOff_isGromovHyperbolic
    {G : Type*} [Group G] {κ : Type*} {H : κ → Subgroup G} :
    IsRelativelyHyperbolic G H ↔
      Finite κ ∧ (∀ k : κ, Group.FG (H k)) ∧
        ∃ (S : Set G) (hS : Subgroup.closure S = ⊤), S.Finite ∧
          @Metric.IsGromovHyperbolic (G ⊕ Σ k : κ, G ⧸ H k)
            (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace ∧
          (conedOffCayleyGraph S H).IsFine := by
  rw [isRelativelyHyperbolic_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, hS_fin, hS, hrips, hfine⟩
    exact ⟨S, hS, hS_fin,
      (connected_conedOffCayleyGraph hS H).isRipsHyperbolic_iff_isGromovHyperbolic.mp hrips, hfine⟩
  · rintro ⟨S, hS, hS_fin, hGrom, hfine⟩
    exact ⟨S, hS_fin, hS,
      (connected_conedOffCayleyGraph hS H).isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGrom, hfine⟩

/-- For any finite subset `S ⊆ G`, the multiplicative Cayley graph `SimpleGraph.mulCayley S` is
locally finite. -/
@[instance_reducible]
noncomputable def mulCayleyLocallyFiniteOfFinite {G : Type*} [Group G] {S : Set G}
    (hS_fin : S.Finite) : (SimpleGraph.mulCayley S).LocallyFinite := fun g ↦ by
  classical
  have hfin_set : ((SimpleGraph.mulCayley S).neighborSet g).Finite :=
    ((hS_fin.union hS_fin.inv).image fun s ↦ g * s).subset fun h hh ↦ by
      rw [SimpleGraph.mem_neighborSet, SimpleGraph.mulCayley_adj] at hh
      refine ⟨g⁻¹ * h, ?_, mul_inv_cancel_left g h⟩
      rcases hh.2 with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (Set.mem_inv.mpr (by simpa [mul_inv_rev] using h2))
  exact hfin_set.fintype

/-- Every multiplicative Cayley graph `SimpleGraph.mulCayley S` over a finite subset `S ⊆ G` is
fine in the sense of Bowditch. -/
theorem isFine_mulCayley_of_finite {G : Type*} [Group G] {S : Set G} (hS_fin : S.Finite) :
    (SimpleGraph.mulCayley S).IsFine := by
  let _ : (SimpleGraph.mulCayley S).LocallyFinite := mulCayleyLocallyFiniteOfFinite hS_fin
  exact SimpleGraph.isFine_of_locallyFinite (SimpleGraph.mulCayley S)

/-- Empty-peripheral reduction of relative hyperbolicity: relative to an empty index type `κ`, a
group `G` is relatively hyperbolic if and only if it admits a finite generating subset whose
Cayley graph is Rips hyperbolic. -/
theorem isRelativelyHyperbolic_iff_of_isEmpty {G : Type*} [Group G] {κ : Type*} [IsEmpty κ]
    {H : κ → Subgroup G} :
    IsRelativelyHyperbolic G H ↔
      ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
        (SimpleGraph.mulCayley S).IsRipsHyperbolic := by
  rw [isRelativelyHyperbolic_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, _, S, hS_fin, hS, hrips, _⟩
    exact ⟨S, hS_fin, hS, (conedOffCayleyGraphEmptyIso S H).isRipsHyperbolic_iff.mp hrips⟩
  · rintro ⟨S, hS_fin, hS, hrips⟩
    exact ⟨inferInstance, fun k ↦ isEmptyElim k, S, hS_fin, hS,
      (conedOffCayleyGraphEmptyIso S H).isRipsHyperbolic_iff.mpr hrips,
      (conedOffCayleyGraphEmptyIso S H).isFine_iff.mpr (isFine_mulCayley_of_finite hS_fin)⟩

/-- Empty-peripheral reduction of relative hyperbolicity in Gromov-hyperbolic form: relative to an
empty index type `κ`, `G` is relatively hyperbolic if and only if it admits a finite generating
subset whose Cayley metric is Gromov hyperbolic. -/
theorem isRelativelyHyperbolic_iff_exists_mulCayley_isGromovHyperbolic_of_isEmpty
    {G : Type*} [Group G] {κ : Type*} [IsEmpty κ] {H : κ → Subgroup G} :
    IsRelativelyHyperbolic G H ↔
      ∃ (S : Set G) (hS : Subgroup.closure S = ⊤), S.Finite ∧
        @Metric.IsGromovHyperbolic G (connected_mulCayley hS).metricSpace.toPseudoMetricSpace := by
  rw [isRelativelyHyperbolic_iff_of_isEmpty]
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS_fin, hS, hrips⟩
    exact ⟨S, hS, hS_fin, (connected_mulCayley hS).isRipsHyperbolic_iff_isGromovHyperbolic.mp hrips⟩
  · rintro ⟨S, hS, hS_fin, hGrom⟩
    exact ⟨S, hS_fin, hS,
      (connected_mulCayley hS).isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGrom⟩

/-- Contrapositive of Bowditch almost-malnormality: if `H k ∩ g H m g⁻¹` is infinite for some
`k ≠ m` or `(k = m ∧ g ∉ H k)`, then `(G, H)` is not relatively hyperbolic. -/
theorem not_isRelativelyHyperbolic_of_infinite_inter_conj {G : Type*} [Group G]
    {κ : Type*} {H : κ → Subgroup G} {k m : κ} {g : G}
    (hkm : k ≠ m ∨ (k = m ∧ g ∉ H k))
    (hinf : ((H k : Set G) ∩ (Subgroup.map (MulAut.conj g).toMonoidHom (H m) : Set G)).Infinite) :
    ¬ IsRelativelyHyperbolic G H :=
  fun hRH ↦ hinf (hRH.finite_inter_conj hkm)

end RelativeHyperbolicityInvariance

/-! ### 2. standard Lean axioms Mackay–Sisto Hierarchy API -/

section MackaySistoAPI

/-- Transfers the global blowup embedding of a Mackay–Sisto hierarchy from `wordMetricSpace hS` to
any `PseudoMetricSpace G` whose distance function agrees with `signedWordDist S`. -/
theorem AdmitsMackaySistoHierarchy.exists_embedding_of_dist_eq.{u}
    {G : Type u} [Group G] [PseudoMetricSpace G] {S : Set G}
    {hS : Subgroup.closure S = ⊤} {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤}
    (hadm : AdmitsMackaySistoHierarchy.{u} hS hSH)
    (hdist : ∀ g₁ g₂ : G, dist g₁ g₂ = (signedWordDist S g₁ g₂ : ℝ)) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k)),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        inferInstance
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ := by
  rcases hadm with ⟨_, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ⟩
  let instProd := @Prod.pseudoMetricSpaceMax _ _
    (@pseudoMetricSpacePi A _ instFinA fun a ↦
      (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
        (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
    (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  refine ⟨A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, ?_⟩
  rw [@Metric.isQuasiIsometricEmbedding_iff G _ (wordMetricSpace hS).toPseudoMetricSpace instProd]
    at hΦ
  rw [@Metric.isQuasiIsometricEmbedding_iff G _ inferInstance instProd]
  refine ⟨hΦ.1, hΦ.2.1, fun x y ↦ ?_⟩
  simpa only [hdist, wordMetricSpace_dist_eq] using hΦ.2.2 x y

/-- Transfers the global blowup embedding of a Mackay–Sisto hierarchy to any `PseudoMetricSpace` on
`G ⊕ Σ k : κ, G ⧸ H k` whose distance agrees with `(conedOffCayleyGraph S H).dist`. -/
theorem AdmitsMackaySistoHierarchy.exists_conedOff_vertex_embedding.{u}
    {G : Type u} [Group G] {S : Set G} {hS : Subgroup.closure S = ⊤}
    {κ : Type u} {H : κ → Subgroup G}
    [instΓ : PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k)]
    {S_H : ∀ k, Set (H k)} {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤}
    (hadm : AdmitsMackaySistoHierarchy.{u} hS hSH)
    (hdist : ∀ u v : G ⊕ Σ k : κ, G ⧸ H k, dist u v = ((conedOffCayleyGraph S H).dist u v : ℝ)) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k)),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        (wordMetricSpace hS).toPseudoMetricSpace
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          instΓ) L_G C_G Φ := by
  rcases hadm with ⟨_, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ⟩
  let instPi := @pseudoMetricSpacePi A _ instFinA fun a ↦
    (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
      (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace
  let instProd₁ := @Prod.pseudoMetricSpaceMax _ _ instPi
    (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  let instProd₂ := @Prod.pseudoMetricSpaceMax _ _ instPi instΓ
  refine ⟨A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, ?_⟩
  rw [@Metric.isQuasiIsometricEmbedding_iff G _ (wordMetricSpace hS).toPseudoMetricSpace instProd₁]
    at hΦ
  rw [@Metric.isQuasiIsometricEmbedding_iff G _ (wordMetricSpace hS).toPseudoMetricSpace instProd₂]
  refine ⟨hΦ.1, hΦ.2.1, fun x y ↦ ?_⟩
  have heq : @dist _ instProd₂.toDist (Φ x) (Φ y) = @dist _ instProd₁.toDist (Φ x) (Φ y) := by
    change max (@dist _ instPi.toDist (Φ x).1 (Φ y).1) (@dist _ instΓ.toDist (Φ x).2 (Φ y).2) =
      max (@dist _ instPi.toDist (Φ x).1 (Φ y).1)
        (@dist _ (connected_conedOffCayleyGraph hS H).metricSpace.toDist (Φ x).2 (Φ y).2)
    rw [hdist, SimpleGraph.Connected.metricSpace_dist_eq]
  simpa only [heq] using hΦ.2.2 x y

/-- Uniform piece-space tree-product stabilization for a Mackay–Sisto blowup hierarchy: if `κ` is
finite and every peripheral subgroup `(H k, d_{S_H k})` admits a positive-rank metric-tree-product
embedding, then there exist a single positive rank `l` and uniform distortion constants `(L', C')`
(`1 ≤ L'`, `0 ≤ C'`) simultaneously embedding every peripheral subgroup `H k` and every piece space
`X a i` of the blowup hierarchy. -/
theorem AdmitsMackaySistoHierarchy.exists_uniform_piece_treeProduct.{u}
    {G : Type u} [Group G] {S : Set G} {hS : Subgroup.closure S = ⊤}
    {κ : Type u} [Finite κ] {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤}
    (hadm : AdmitsMackaySistoHierarchy.{u} hS hSH)
    (hH : ∀ k : κ, ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m (H k)
        (wordMetricSpace (hSH k)).toPseudoMetricSpace) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
      (l : ℕ) (L' C' : ℝ),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        (wordMetricSpace hS).toPseudoMetricSpace
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ ∧
      0 < l ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
      (∀ k : κ, @Metric.AdmitsTreeProductEmbeddingWith.{u} l L' C' (H k)
        (wordMetricSpace (hSH k)).toPseudoMetricSpace) ∧
      (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} l L' C' (X a i)
        (instX a i).toPseudoMetricSpace) := by
  rcases hadm with ⟨_, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ⟩
  let _ : ∀ k : κ, PseudoMetricSpace (H k) := fun k ↦ (wordMetricSpace (hSH k)).toPseudoMetricSpace
  let _ : ∀ p : Σ a : A, I a, PseudoMetricSpace (X p.1 p.2) :=
    fun p ↦ (instX p.1 p.2).toPseudoMetricSpace
  obtain ⟨l, L₁, C₁, hl, hL₁, hC₁, hH_emb, hP_emb⟩ :=
    Metric.exists_uniform_piece_treeProduct_of_finite (ι := κ) (Y := Σ a : A, I a)
      (X := fun k ↦ H k) (P := fun p ↦ X p.1 p.2) (μ := fun p ↦ μ p.1 p.2)
      (L₀ := L₀) (C₀ := C₀) (g := fun p ↦ pieceEmb p.1 p.2) hH fun p ↦ hpiece p.1 p.2
  have hL₁_le : L₁ ≤ L₁ * L₀ := le_mul_of_one_le_right (by linarith) hL₀
  have hC₁_le : C₁ ≤ L₁ * C₀ + C₁ := le_add_of_nonneg_left (mul_nonneg (by linarith) hC₀)
  refine ⟨A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, l, L₁ * L₀, L₁ * C₀ + C₁,
    hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ, hl, hL₁.trans hL₁_le, hC₁.trans hC₁_le,
    fun k ↦ (hH_emb k).mono_params hL₁_le hC₁_le, fun a i ↦ hP_emb ⟨a, i⟩⟩

private lemma mulEquiv_signedWordLength_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P : Set G₁} (hP : Subgroup.closure P = ⊤)
    {Q : Set G₂} (hPQ : e '' P = Q) (hQ : Subgroup.closure Q = ⊤) (x : G₁) :
    signedWordLength Q (e x) = signedWordLength P x := by
  refine le_antisymm ?_ ?_
  · simpa only [Nat.one_mul, MulEquiv.coe_toMonoidHom] using
      e.toMonoidHom.signedWordLength_apply_le hP hQ
        (fun p hp ↦ signedWordLength_le_one_of_mem (hPQ ▸ ⟨p, hp, rfl⟩)) x
  · have hle := e.symm.toMonoidHom.signedWordLength_apply_le hQ hP (M := 1)
      (fun q hq ↦ by
        rw [← hPQ] at hq
        obtain ⟨p, hp, rfl⟩ := hq
        simpa [e.symm_apply_apply] using signedWordLength_le_one_of_mem hp) (e x)
    rwa [Nat.one_mul, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at hle

private lemma mulEquiv_signedWordDist_image {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) {P : Set G₁} (hP : Subgroup.closure P = ⊤)
    {Q : Set G₂} (hPQ : e '' P = Q) (hQ : Subgroup.closure Q = ⊤) (x y : G₁) :
    signedWordDist Q (e x) (e y) = signedWordDist P x y := by
  rw [signedWordDist_def, signedWordDist_def, ← map_inv, ← map_mul,
    mulEquiv_signedWordLength_image e hP hPQ hQ]

private lemma push_admitsMackaySistoHierarchy.{u}
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {S₁ : Set G₁} (hS₁ : Subgroup.closure S₁ = ⊤)
    {S₂ : Set G₂} (hS_img : e '' S₁ = S₂) (hS₂ : Subgroup.closure S₂ = ⊤)
    {κ : Type u} {H₁ : κ → Subgroup G₁} {H₂ : κ → Subgroup G₂}
    (eH : ∀ k : κ, H₁ k ≃* H₂ k) (heH_coe : ∀ (k : κ) (x : H₁ k), ((eH k x : H₂ k) : G₂) = e x)
    {S_H₁ : ∀ k, Set (H₁ k)} (hSH₁ : ∀ k, Subgroup.closure (S_H₁ k) = ⊤)
    {S_H₂ : ∀ k, Set (H₂ k)} (hSH_img : ∀ k, (eH k) '' S_H₁ k = S_H₂ k)
    (hSH₂ : ∀ k, Subgroup.closure (S_H₂ k) = ⊤)
    (hadm : AdmitsMackaySistoHierarchy.{u} hS₁ hSH₁) :
    AdmitsMackaySistoHierarchy.{u} hS₂ hSH₂ := by
  have hH_mem : ∀ (k : κ) (x : G₁), x ∈ H₁ k ↔ e x ∈ H₂ k := fun k x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [← heH_coe k ⟨x, hx⟩]; exact (eH k ⟨x, hx⟩).2
    · have hcoe : e ((eH k).symm ⟨e x, hx⟩ : G₁) = e x := by
        simpa [MulEquiv.apply_symm_apply] using (heH_coe k ((eH k).symm ⟨e x, hx⟩)).symm
      rw [← e.injective hcoe]; exact ((eH k).symm ⟨e x, hx⟩).2
  have he_dist : ∀ x y : G₂,
      signedWordDist S₁ (e.symm x) (e.symm y) = signedWordDist S₂ x y := fun x y ↦ by
    have h := mulEquiv_signedWordDist_image e hS₁ hS_img hS₂ (e.symm x) (e.symm y)
    rw [e.apply_symm_apply, e.apply_symm_apply] at h; exact h.symm
  have heH_dist : ∀ (k : κ) (x y : H₁ k),
      signedWordDist (S_H₂ k) (eH k x) (eH k y) = signedWordDist (S_H₁ k) x y := fun k x y ↦
    mulEquiv_signedWordDist_image (eH k) (hSH₁ k) (hSH_img k) (hSH₂ k) x y
  rcases hadm with ⟨hundist, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ⟩
  have hundist₂ : ∀ k : κ, (H₂ k).IsUndistortedWRT (hSH₂ k) hS₂ := fun k ↦ by
    obtain ⟨Lu, Cu, hq⟩ := hundist k
    rw [@Metric.isQuasiIsometricEmbedding_iff (H₁ k) G₁
      (wordMetricSpace (hSH₁ k)).toPseudoMetricSpace
      (wordMetricSpace hS₁).toPseudoMetricSpace] at hq
    refine ⟨Lu, Cu, ?_⟩
    rw [@Metric.isQuasiIsometricEmbedding_iff (H₂ k) G₂
      (wordMetricSpace (hSH₂ k)).toPseudoMetricSpace
      (wordMetricSpace hS₂).toPseudoMetricSpace]
    refine ⟨hq.1, hq.2.1, fun x y ↦ ?_⟩
    have hxy := hq.2.2 ((eH k).symm x) ((eH k).symm y)
    have hsub : ∀ z : H₂ k, e (((eH k).symm z : H₁ k) : G₁) = (z : G₂) := fun z ↦ by
      rw [← heH_coe k ((eH k).symm z), MulEquiv.apply_symm_apply]
    have h1 : signedWordDist (S_H₁ k) ((eH k).symm x) ((eH k).symm y) =
        signedWordDist (S_H₂ k) x y := by
      have := heH_dist k ((eH k).symm x) ((eH k).symm y)
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at this; exact this.symm
    have h2 : signedWordDist S₁ (((eH k).symm x : H₁ k) : G₁) (((eH k).symm y : H₁ k) : G₁) =
        signedWordDist S₂ (x : G₂) (y : G₂) := by
      rw [← mulEquiv_signedWordDist_image e hS₁ hS_img hS₂, hsub x, hsub y]
    simpa only [wordMetricSpace_dist_eq, Subgroup.coe_subtype, h1, h2] using hxy
  let isoCone : conedOffCayleyGraph S₁ H₁ ≃g conedOffCayleyGraph S₂ H₂ :=
    conedOffCayleyGraphIsoOfMulEquiv e hS_img hH_mem
  let instPi := @pseudoMetricSpacePi A _ instFinA fun a ↦
    (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
      (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace
  let instCone₁ := (connected_conedOffCayleyGraph hS₁ H₁).metricSpace.toPseudoMetricSpace
  let instCone₂ := (connected_conedOffCayleyGraph hS₂ H₂).metricSpace.toPseudoMetricSpace
  let instProd₁ := @Prod.pseudoMetricSpaceMax _ _ instPi instCone₁
  let instProd₂ := @Prod.pseudoMetricSpaceMax _ _ instPi instCone₂
  refine ⟨hundist₂, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, fun a i ↦ (eH (μ a i)) ∘ pieceEmb a i, L_G, C_G,
    fun g₂ ↦ ((Φ (e.symm g₂)).1, isoCone (Φ (e.symm g₂)).2),
    hKL, hQT, hgeod, hL₀, hC₀, fun a i ↦ ?_, ?_⟩
  · have hp := hpiece a i
    rw [@Metric.isQuasiIsometricEmbedding_iff (X a i) (H₁ (μ a i))
      (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH₁ (μ a i))).toPseudoMetricSpace] at hp
    rw [@Metric.isQuasiIsometricEmbedding_iff (X a i) (H₂ (μ a i))
      (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH₂ (μ a i))).toPseudoMetricSpace]
    refine ⟨hp.1, hp.2.1, fun x y ↦ ?_⟩
    simpa only [Function.comp_apply, wordMetricSpace_dist_eq, heH_dist] using hp.2.2 x y
  · rw [@Metric.isQuasiIsometricEmbedding_iff G₁ _ (wordMetricSpace hS₁).toPseudoMetricSpace
      instProd₁] at hΦ
    rw [@Metric.isQuasiIsometricEmbedding_iff G₂ _ (wordMetricSpace hS₂).toPseudoMetricSpace
      instProd₂]
    refine ⟨hΦ.1, hΦ.2.1, fun x y ↦ ?_⟩
    have hdist_cone : @Dist.dist _ instCone₂.toDist (isoCone (Φ (e.symm x)).2)
        (isoCone (Φ (e.symm y)).2) =
        @Dist.dist _ instCone₁.toDist (Φ (e.symm x)).2 (Φ (e.symm y)).2 := by
      rw [(connected_conedOffCayleyGraph hS₂ H₂).metricSpace_dist_eq,
        (connected_conedOffCayleyGraph hS₁ H₁).metricSpace_dist_eq, isoCone.dist_eq]
    have hdist_prod : @Dist.dist _ instProd₂.toDist
        ((Φ (e.symm x)).1, isoCone (Φ (e.symm x)).2)
        ((Φ (e.symm y)).1, isoCone (Φ (e.symm y)).2) =
        @Dist.dist _ instProd₁.toDist (Φ (e.symm x)) (Φ (e.symm y)) := by
      change max (@Dist.dist _ instPi.toDist (Φ (e.symm x)).1 (Φ (e.symm y)).1)
          (@Dist.dist _ instCone₂.toDist (isoCone (Φ (e.symm x)).2) (isoCone (Φ (e.symm y)).2)) =
        max (@Dist.dist _ instPi.toDist (Φ (e.symm x)).1 (Φ (e.symm y)).1)
          (@Dist.dist _ instCone₁.toDist (Φ (e.symm x)).2 (Φ (e.symm y)).2)
      rw [hdist_cone]
    have hdist_G : @Dist.dist G₂ (wordMetricSpace hS₂).toDist x y =
        @Dist.dist G₁ (wordMetricSpace hS₁).toDist (e.symm x) (e.symm y) := by
      rw [wordMetricSpace_dist_eq, wordMetricSpace_dist_eq, he_dist]
    rw [hdist_prod, hdist_G]
    exact hΦ.2.2 (e.symm x) (e.symm y)

/-- Group isomorphisms in `Type u` preserve `Group.AdmitsMackaySistoHierarchy` along imaged
generating sets and peripheral subgroup families. -/
theorem _root_.MulEquiv.admitsMackaySistoHierarchy_iff.{u}
    {G₁ G₂ : Type u} [Group G₁] [Group G₂] (e : G₁ ≃* G₂)
    {S : Set G₁} (hS : Subgroup.closure S = ⊤)
    {κ : Type u} {H : κ → Subgroup G₁}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    AdmitsMackaySistoHierarchy.{u} hS hSH ↔
      AdmitsMackaySistoHierarchy.{u}
        (H := fun k ↦ Subgroup.map e.toMonoidHom (H k))
        (S := e '' S)
        ((MonoidHom.map_closure e.toMonoidHom S).symm.trans
          (hS ▸ Subgroup.map_top_of_surjective _ e.surjective))
        (S_H := fun k ↦ (e.subgroupMap (H k)) '' S_H k)
        (fun k ↦ (MonoidHom.map_closure (e.subgroupMap (H k)).toMonoidHom (S_H k)).symm.trans
          (hSH k ▸ Subgroup.map_top_of_surjective _ (e.subgroupMap (H k)).surjective)) := by
  have hSe : Subgroup.closure (e '' S) = ⊤ :=
    (MonoidHom.map_closure e.toMonoidHom S).symm.trans
      (hS ▸ Subgroup.map_top_of_surjective _ e.surjective)
  have hSHe : ∀ k, Subgroup.closure ((e.subgroupMap (H k)) '' S_H k) = ⊤ := fun k ↦
    (MonoidHom.map_closure (e.subgroupMap (H k)).toMonoidHom (S_H k)).symm.trans
      (hSH k ▸ Subgroup.map_top_of_surjective _ (e.subgroupMap (H k)).surjective)
  refine ⟨fun h ↦ push_admitsMackaySistoHierarchy e hS rfl hSe (fun k ↦ e.subgroupMap (H k))
      (fun _ _ ↦ rfl) hSH (fun _ ↦ rfl) hSHe h, fun h ↦ ?_⟩
  refine push_admitsMackaySistoHierarchy e.symm hSe
    (e.toEquiv.symm_image_image S) hS (fun k ↦ (e.subgroupMap (H k)).symm)
    (fun k x ↦ by
      have hx : e (((e.subgroupMap (H k)).symm x : H k) : G₁) = (x : G₂) := by
        simp
      exact (e.symm_apply_eq.mpr hx.symm).symm)
    hSHe (fun k ↦ (e.subgroupMap (H k)).toEquiv.symm_image_image (S_H k)) hSH h

end MackaySistoAPI

/-! ### 3. Bowditch, Buyalo & Mackay–Sisto `@[megatheorem_corollary]`s -/

section BowditchBuyaloMackaySistoCorollaries

/-- Every Rips-hyperbolic Cayley graph `SimpleGraph.mulCayley S` over a finite generating subset
`S ⊆ G` admits a Bowditch tight-geodesic family. -/
theorem hasTightGeodesics_mulCayley_of_isRipsHyperbolic.{u} {G : Type u} [Group G] {S : Set G}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hrips : (SimpleGraph.mulCayley S).IsRipsHyperbolic) :
    (SimpleGraph.mulCayley S).HasTightGeodesics := by
  let H : Fin 0 → Subgroup G := Fin.elim0
  let e := conedOffCayleyGraphEmptyIso S H
  have _ : ∀ k : Fin 0, Group.FG (H k) := fun k ↦ k.elim0
  exact e.hasTightGeodesics_iff.mp
    (hasTightGeodesics_conedOffCayleyGraph.{u, 0} (H := H) hS_fin hS
      (e.isRipsHyperbolic_iff.mpr hrips) (e.isFine_iff.mpr (isFine_mulCayley_of_finite hS_fin)))

/-- Every Gromov-hyperbolic Cayley graph `SimpleGraph.mulCayley S` over a finite generating subset
`S ⊆ G` admits a Bowditch tight-geodesic family. -/
theorem hasTightGeodesics_mulCayley_of_isGromovHyperbolic.{u} {G : Type u} [Group G] {S : Set G}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hGrom : @Metric.IsGromovHyperbolic G
      (connected_mulCayley hS).metricSpace.toPseudoMetricSpace) :
    (SimpleGraph.mulCayley S).HasTightGeodesics :=
  hasTightGeodesics_mulCayley_of_isRipsHyperbolic hS_fin hS
    ((connected_mulCayley hS).isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGrom)

/-- Every finitely generated group `G` whose Cayley graph `SimpleGraph.mulCayley S` is Rips
hyperbolic quasi-isometrically embeds into a positive-rank finite product of metric trees with
respect to `wordMetricSpace hS`. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_of_isRipsHyperbolic_mulCayley.{u}
    {G : Type u} [Group G] {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hrips : (SimpleGraph.mulCayley S).IsRipsHyperbolic) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m G (wordMetricSpace hS).toPseudoMetricSpace := by
  have _ : Group.FG G := Group.fg_iff.mpr ⟨S, hS, hS_fin⟩
  have _ : Countable G := countable_of_fg
  have htight := hasTightGeodesics_mulCayley_of_isRipsHyperbolic hS_fin hS hrips
  obtain ⟨m, hm, hemb⟩ := htight.exists_admitsTreeProductEmbedding
  rw [mulCayley_metricSpace_eq_wordMetricSpace hS] at hemb
  exact ⟨m, hm, hemb⟩

/-- Every finitely generated group `G` whose Cayley graph `SimpleGraph.mulCayley S` is Gromov
hyperbolic quasi-isometrically embeds into a positive-rank finite product of metric trees with
respect to `wordMetricSpace hS`. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_of_isGromovHyperbolic_mulCayley.{u}
    {G : Type u} [Group G] {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hGrom : @Metric.IsGromovHyperbolic G
      (connected_mulCayley hS).metricSpace.toPseudoMetricSpace) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m G (wordMetricSpace hS).toPseudoMetricSpace :=
  exists_admitsTreeProductEmbedding_of_isRipsHyperbolic_mulCayley hS_fin hS
    ((connected_mulCayley hS).isRipsHyperbolic_iff_isGromovHyperbolic.mpr hGrom)

/-- Every group `G` that is relatively hyperbolic relative to an empty peripheral family
quasi-isometrically embeds into a positive-rank finite product of metric trees with respect to any
finite generating set `S`. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_admitsTreeProductEmbedding_of_isEmpty.{u, v}
    {G : Type u} [Group G] {κ : Type v} [IsEmpty κ] {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G}
    (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m G (wordMetricSpace hS).toPseudoMetricSpace := by
  obtain ⟨S₀, hS₀_fin, hS₀, hrips⟩ := isRelativelyHyperbolic_iff_of_isEmpty.mp hRH
  obtain ⟨m, hm, hemb⟩ := exists_admitsTreeProductEmbedding_of_isRipsHyperbolic_mulCayley
    hS₀_fin hS₀ hrips
  obtain ⟨L, _, hqi⟩ := exists_isQuasiIsometricEmbedding_id_wordMetricSpace hS_fin hS hS₀_fin hS₀
  exact ⟨m, hm,
    @Metric.AdmitsTreeProductEmbedding.comp_isQuasiIsometricEmbedding.{u} m L 0 G G
      (wordMetricSpace hS).toPseudoMetricSpace (wordMetricSpace hS₀).toPseudoMetricSpace
      hemb id hqi⟩

/-- Quantitative coned-off metric-tree-product embedding for any finite generating subset `S'` of a
relatively hyperbolic pair `(G, H)`, witnessing `0 < m`, `1 ≤ L`, and `0 ≤ C`. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_conedOff_treeProductWith_of_finite_gen.{u, v}
    {G : Type u} [Group G] {κ : Type v} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S' : Set G}
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤) :
    ∃ (m : ℕ) (L C : ℝ), 0 < m ∧ 1 ≤ L ∧ 0 ≤ C ∧
      @Metric.AdmitsTreeProductEmbeddingWith.{max u v} m L C (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k) :=
    (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace
  obtain ⟨m, hm, L, C, h⟩ := hRH.exists_conedOff_treeProduct_of_finite_gen hS'_fin hS'
  exact ⟨m, L, C, hm, h.one_le, h.nonneg, h⟩

/-- Coned-off metric-tree-product embedding transferred to any `PseudoMetricSpace` on
`G ⊕ Σ k : κ, G ⧸ H k` whose distance function agrees with `(conedOffCayleyGraph S H).dist`. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_conedOff_treeProduct_of_dist_eq.{u, v}
    {G : Type u} [Group G] {κ : Type v} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤) [PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k)]
    (hdist : ∀ u v : G ⊕ Σ k : κ, G ⧸ H k,
      dist u v = ((conedOffCayleyGraph S H).dist u v : ℝ)) :
    ∃ m : ℕ, 0 < m ∧
      Metric.AdmitsTreeProductEmbedding.{max u v} m (G ⊕ Σ k : κ, G ⧸ H k) := by
  obtain ⟨m, hm, hemb⟩ := hRH.exists_conedOff_treeProduct_of_finite_gen hS_fin hS
  have hiso : @Isometry (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k)
      inferInstance (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoEMetricSpace id :=
    @Isometry.of_dist_eq (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k)
      inferInstance (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace id
      fun u v ↦ (hdist u v).symm
  exact ⟨m, hm,
    @Metric.AdmitsTreeProductEmbedding.comp_isQuasiIsometricEmbedding.{max u v} m 1 0
      (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k) inferInstance
      (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace hemb id
      (@Isometry.isQuasiIsometricEmbedding (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k)
        inferInstance (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
        id hiso)⟩

/-- Every peripheral subgroup `H k` of a relatively hyperbolic pair `(G, H)` in `Type u` is
undistorted with respect to any finite generating subsets `S_H ⊆ H k` and `S ⊆ G`. -/
theorem IsRelativelyHyperbolic.isUndistortedWRT_peripheral.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) (k : κ)
    {S_H : Set (H k)} (hSH_fin : S_H.Finite) (hSH : Subgroup.closure S_H = ⊤)
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤) :
    (H k).IsUndistortedWRT hSH hS :=
  (hRH.isUndistorted_peripheral k).isUndistortedWRT hSH_fin hSH hS_fin hS

/-- Contrapositive of peripheral undistortion: if some subgroup `H k` in a family
`H : κ → Subgroup G` in `Type u` fails to be undistorted in `G`, then `(G, H)` is not relatively
hyperbolic. -/
theorem not_isRelativelyHyperbolic_of_not_isUndistorted.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G} {k : κ}
    (hnot : ¬ (H k).IsUndistorted) : ¬ IsRelativelyHyperbolic G H :=
  fun hRH ↦ hnot (hRH.isUndistorted_peripheral k)

/-- Mackay–Sisto blowup embedding for a relatively hyperbolic pair `(G, H)` in `Type u`, transferred
to any `PseudoMetricSpace G` whose distance function agrees with `signedWordDist S`. -/
theorem IsRelativelyHyperbolic.exists_mackaySistoHierarchy_of_dist_eq.{u}
    {G : Type u} [Group G] [PseudoMetricSpace G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤)
    (hdist : ∀ g₁ g₂ : G, dist g₁ g₂ = (signedWordDist S g₁ g₂ : ℝ))
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k)),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        inferInstance
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ :=
  (hRH.admitsMackaySistoHierarchy_of_finite_gen hS_fin hS hSH_fin hSH).exists_embedding_of_dist_eq
    hdist

/-- Mackay–Sisto blowup embedding for a relatively hyperbolic pair `(G, H)` in `Type u`,
transferred to any `PseudoMetricSpace` on `G ⊕ Σ k : κ, G ⧸ H k` whose distance agrees with
`(conedOffCayleyGraph S H).dist`. -/
theorem IsRelativelyHyperbolic.exists_mackaySistoHierarchy_conedOff_of_dist_eq.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤)
    [instΓ : PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k)]
    (hdist : ∀ u v : G ⊕ Σ k : κ, G ⧸ H k, dist u v = ((conedOffCayleyGraph S H).dist u v : ℝ))
    {S_H : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k)),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        (wordMetricSpace hS).toPseudoMetricSpace
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          instΓ) L_G C_G Φ := by
  have hadm := hRH.admitsMackaySistoHierarchy_of_finite_gen hS_fin hS hSH_fin hSH
  exact hadm.exists_conedOff_vertex_embedding hdist

/-- Simultaneous uniform metric-tree-product embedding for a relatively hyperbolic pair `(G, H)` in
`Type u` whose peripheral subgroups each embed into a positive-rank product of metric trees: there
exist a Mackay–Sisto blowup hierarchy, a single positive rank `l`, and uniform constants `(L', C')`
(`1 ≤ L'`, `0 ≤ C'`) simultaneously embedding every peripheral subgroup `(H k, d_{S_H k})`, every
blowup piece space `X a i`, and the coned-off Cayley graph `conedOffCayleyGraph S H`. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_simultaneous_piece_and_conedOff_treeProduct.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤) {S_H : ∀ k, Set (H k)}
    (hSH_fin : ∀ k, (S_H k).Finite) (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤)
    (hH : ∀ k : κ, ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{u} m (H k)
        (wordMetricSpace (hSH k)).toPseudoMetricSpace) :
    ∃ (A : Type u) (instFinA : Fintype A) (I : A → Type u) (X : ∀ a : A, I a → Type u)
      (instX : ∀ (a : A) (i : I a), MetricSpace (X a i))
      (π : ∀ (a : A) (i : I a), I a → Set (X a i)) (θ K L : A → ℝ)
      (hBBF : ∀ a : A, @Metric.IsBBFProjection (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (θ a) (π a))
      (hL : ∀ a : A, 0 < L a)
      (hconn : ∀ a : A, (@Metric.projectionGraph (I a) (X a)
        (fun i ↦ (instX a i).toPseudoMetricSpace) (π a) (K a)).Connected)
      (L₀ C₀ : ℝ) (μ : ∀ a : A, I a → κ) (pieceEmb : ∀ (a : A) (i : I a), X a i → H (μ a i))
      (L_G C_G : ℝ)
      (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
      (l : ℕ) (L' C' : ℝ),
      (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
      (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
        @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
          instT.toPseudoMetricSpace) ∧
      (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
        ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
          (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
      1 ≤ L₀ ∧ 0 ≤ C₀ ∧
      (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
        (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
        L₀ C₀ (pieceEmb a i)) ∧
      @Metric.IsQuasiIsometricEmbedding G
        ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
        (wordMetricSpace hS).toPseudoMetricSpace
        (@Prod.pseudoMetricSpaceMax _ _
          (@pseudoMetricSpacePi A _ instFinA fun a ↦
            (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
              (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
          (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ ∧
      0 < l ∧ 1 ≤ L' ∧ 0 ≤ C' ∧
      (∀ k : κ, @Metric.AdmitsTreeProductEmbeddingWith.{u} l L' C' (H k)
        (wordMetricSpace (hSH k)).toPseudoMetricSpace) ∧
      (∀ (a : A) (i : I a), @Metric.AdmitsTreeProductEmbeddingWith.{u} l L' C' (X a i)
        (instX a i).toPseudoMetricSpace) ∧
      @Metric.AdmitsTreeProductEmbeddingWith.{u} l L' C' (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace := by
  have _ : Finite κ := hRH.finite_index
  have hadm := hRH.admitsMackaySistoHierarchy_of_finite_gen hS_fin hS hSH_fin hSH
  obtain ⟨A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, l₁, L₁, C₁, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ,
    hl₁, hL₁, hC₁, hH_emb, hX_emb⟩ := hadm.exists_uniform_piece_treeProduct hH
  obtain ⟨l₂, L₂, C₂, _, _, _, hCone_emb⟩ :=
    hRH.exists_conedOff_treeProductWith_of_finite_gen hS_fin hS
  let _ : ∀ k : κ, PseudoMetricSpace (H k) := fun k ↦ (wordMetricSpace (hSH k)).toPseudoMetricSpace
  let _ : PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k) :=
    (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  refine ⟨A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, max l₁ l₂, max L₁ L₂, max C₁ C₂,
    hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ, lt_of_lt_of_le hl₁ (le_max_left l₁ l₂),
    hL₁.trans (le_max_left L₁ L₂), hC₁.trans (le_max_left C₁ C₂),
    fun k ↦ ((hH_emb k).mono (le_max_left l₁ l₂)).mono_params
      (le_max_left L₁ L₂) (le_max_left C₁ C₂),
    fun a i ↦ ((hX_emb a i).mono (le_max_left l₁ l₂)).mono_params
      (le_max_left L₁ L₂) (le_max_left C₁ C₂),
    (hCone_emb.mono (le_max_right l₁ l₂)).mono_params
      (le_max_right L₁ L₂) (le_max_right C₁ C₂)⟩

end BowditchBuyaloMackaySistoCorollaries

end Group
