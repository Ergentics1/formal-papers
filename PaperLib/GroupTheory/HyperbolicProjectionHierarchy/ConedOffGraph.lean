module

public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs
import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.TightGeodesic
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MetricTree
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ProjectionComplex.QuasiTree

import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.MackaySistoProof

/-!
# Coned-Off Tight Geodesics and the Mackay–Sisto Blowup Hierarchy

Re-exporting the coned-off Cayley graph and Bowditch relative hyperbolicity API (in Lean with
standard axioms) from `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs`,
this module develops Bowditch's coned-off tight-geodesic theorem and its metric-tree-product
corollaries, together with the Mackay–Sisto blowup hierarchy (`Group.AdmitsMackaySistoHierarchy`,
generator-change invariance, and the Mackay–Sisto blowup theorem) and unconditional base-case
witnesses and hypothesis-sharpness counterexamples under standard Lean axioms.

## Main declarations

- Re-exported from `PaperLib.GroupTheory.HyperbolicProjectionHierarchy.ConedOffGraph.Defs`:
  `Group.conedOffCayleyGraph`, `Group.conedOffLeftMulIso`, `Group.conedOffCayleyGraphEmptyIso`,
  `Group.IsRelativelyHyperbolic`, `Group.connected_conedOffCayleyGraph`,
  `Group.exists_isQuasiIsometry_id_conedOffCayleyGraph`,
  `Group.IsRelativelyHyperbolic.finite_inter_conj`
- `Group.hasTightGeodesics_conedOffCayleyGraph`,
  `Group.exists_admitsTreeProductEmbedding_conedOffCayleyGraph`,
  `Group.IsRelativelyHyperbolic.exists_conedOff_hasTightGeodesics`,
  `Group.IsRelativelyHyperbolic.exists_conedOff_treeProduct`,
  `Group.IsRelativelyHyperbolic.exists_conedOff_treeProduct_of_finite_gen`
- `Group.hasTightGeodesics_conedOffCayleyGraph_multiplicative_int_empty`,
  `Group.admitsTreeProductEmbeddingWith_conedOffCayleyGraph_multiplicative_int_empty`,
  `Group.conedOffCayleyGraph_dist_le_three_of_univ`,
  `Group.admitsTreeProductEmbeddingWith_conedOffCayleyGraph_univ`,
  `Group.hasTightGeodesics_conedOffCayleyGraph_of_finite`,
  `Group.hasTightGeodesics_conedOffCayleyGraph_perm_fin_three_swap`,
  `Group.not_hasTightGeodesics_conedOffCayleyGraph_prod_int_empty`,
  `Group.isRipsHyperbolic_and_not_isFine_conedOffCayleyGraph_prod_int_axes`
- `Group.AdmitsMackaySistoHierarchy`, `Group.AdmitsMackaySistoHierarchy.isUndistortedWRT`,
  `Group.AdmitsMackaySistoHierarchy.congr_gen`,
  `Group.IsRelativelyHyperbolic.exists_mackaySistoHierarchy`,
  `Group.IsRelativelyHyperbolic.isUndistorted_peripheral`,
  `Group.IsRelativelyHyperbolic.admitsMackaySistoHierarchy_of_finite_gen`
- `Group.admitsMackaySistoHierarchy_of_isEmpty`, `Group.admitsMackaySistoHierarchy_of_finite`,
  `Group.not_admitsMackaySistoHierarchy_dyadicShearInAffine`,
  `Group.not_isRelativelyHyperbolic_dyadicAffineGroup_dyadicShear`
-/

@[expose] public section

namespace Group

/-! ### 1. Coned-Off Tight Geodesics and the Mackay–Sisto Blowup Hierarchy -/
section MackaySistoHierarchy

/-- **Bowditch's coned-off tight-geodesic theorem**: for any group `G : Type u`, finite index type
`κ : Type v`, indexed family `H : κ → Subgroup G` of finitely generated subgroups, and finite
generating subset `S ⊆ G` such that the coned-off Cayley graph `conedOffCayleyGraph S H` is both
fine and Rips hyperbolic, the graph has a tight-geodesic family.
The proof pairs orbit-uniform single-edge simple-path bounds with the distance-induction
shortcut-splicing argument. -/
@[nolint unusedArguments]
theorem hasTightGeodesics_conedOffCayleyGraph.{u, v}
    {G : Type u} [Group G] {κ : Type v} [Finite κ] {H : κ → Subgroup G} [∀ k, Group.FG (H k)]
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolic)
    (hfine : (conedOffCayleyGraph S H).IsFine) :
    (conedOffCayleyGraph S H).HasTightGeodesics := by
  have _ := connected_conedOffCayleyGraph hS H
  obtain ⟨M, hM⟩ := exists_uniform_edge_path_bound_conedOffCayleyGraph (H := H) hS_fin hfine
  exact SimpleGraph.hasTightGeodesics_of_isRipsHyperbolic_of_uniformFine hrips hM

/-- Combining Bowditch's coned-off tight-geodesic theorem with the Bell–Fujiwara–Buyalo
tree-product embedding theorem: every Rips-hyperbolic fine coned-off Cayley graph over a finite
generating set and a finite family of finitely generated peripheral subgroups quasi-isometrically
embeds into a positive-rank product of metric trees. -/
@[megatheorem_corollary]
theorem exists_admitsTreeProductEmbedding_conedOffCayleyGraph.{u, v}
    {G : Type u} [Group G] {κ : Type v} [Finite κ] {H : κ → Subgroup G} [∀ k, Group.FG (H k)]
    {S : Set G} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    (hrips : (conedOffCayleyGraph S H).IsRipsHyperbolic)
    (hfine : (conedOffCayleyGraph S H).IsFine) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{max u v} m (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace := by
  have : Group.FG G := Group.fg_iff.mpr ⟨S, hS, hS_fin⟩
  have : Countable G := countable_of_fg
  have : Countable κ := Finite.to_countable
  have : ∀ k : κ, Countable (G ⧸ H k) :=
    fun k ↦ (QuotientGroup.mk_surjective (s := H k)).countable
  exact
    (hasTightGeodesics_conedOffCayleyGraph hS_fin hS hrips hfine).exists_admitsTreeProductEmbedding

/-- Every relatively hyperbolic pair `(G, H)` admits a finite generating subset `S ⊆ G` whose
coned-off Cayley graph is Rips hyperbolic, fine, and admits a Bowditch tight-geodesic family. -/
theorem IsRelativelyHyperbolic.exists_conedOff_hasTightGeodesics.{u, v}
    {G : Type u} [Group G] {κ : Type v} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) :
    ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ (conedOffCayleyGraph S H).IsFine ∧
      (conedOffCayleyGraph S H).HasTightGeodesics := by
  obtain ⟨hfin_κ, hfg_H, S, hS_fin, hS, hrips, hfine⟩ := isRelativelyHyperbolic_iff.mp hRH
  let _ : Finite κ := hfin_κ; let _ : ∀ k, Group.FG (H k) := hfg_H
  exact ⟨S, hS_fin, hS, hrips, hfine, hasTightGeodesics_conedOffCayleyGraph hS_fin hS hrips hfine⟩

/-- Every relatively hyperbolic pair `(G, H)` admits a finite generating subset `S ⊆ G` whose
coned-off Cayley graph is Rips hyperbolic and fine and whose vertex metric quasi-isometrically
embeds into a positive-rank product of metric trees. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_conedOff_treeProduct.{u, v}
    {G : Type u} [Group G] {κ : Type v} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) :
    ∃ (S : Set G) (hS : Subgroup.closure S = ⊤) (m : ℕ),
      S.Finite ∧ (conedOffCayleyGraph S H).IsRipsHyperbolic ∧
      (conedOffCayleyGraph S H).IsFine ∧ 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{max u v} m (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace := by
  obtain ⟨hfin_κ, hfg_H, S, hS_fin, hS, hrips, hfine⟩ := isRelativelyHyperbolic_iff.mp hRH
  let _ : Finite κ := hfin_κ; let _ : ∀ k, Group.FG (H k) := hfg_H
  obtain ⟨m, hm, hemb⟩ :=
    exists_admitsTreeProductEmbedding_conedOffCayleyGraph hS_fin hS hrips hfine
  exact ⟨S, hS, m, hS_fin, hrips, hfine, hm, hemb⟩

/-- For every relatively hyperbolic pair `(G, H)` and every finite generating subset `S' ⊆ G`, the
coned-off vertex metric associated to `S'` quasi-isometrically embeds into a positive-rank product
of metric trees. -/
@[megatheorem_corollary]
theorem IsRelativelyHyperbolic.exists_conedOff_treeProduct_of_finite_gen.{u, v}
    {G : Type u} [Group G] {κ : Type v} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S' : Set G}
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤) :
    ∃ m : ℕ, 0 < m ∧
      @Metric.AdmitsTreeProductEmbedding.{max u v} m (G ⊕ Σ k : κ, G ⧸ H k)
        (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace := by
  obtain ⟨S, hS, m, hS_fin, _, _, hm, hemb⟩ := hRH.exists_conedOff_treeProduct
  obtain ⟨L, _, hqi⟩ := exists_isQuasiIsometry_id_conedOffCayleyGraph hS'_fin hS' hS_fin hS H
  exact ⟨m, hm,
    @Metric.AdmitsTreeProductEmbedding.comp_isQuasiIsometricEmbedding.{max u v} m L 0
      (G ⊕ Σ k : κ, G ⧸ H k) (G ⊕ Σ k : κ, G ⧸ H k)
      (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace
      (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
      hemb id hqi.1⟩

private def mulCayleyMultiplicativeIntIso :
    SimpleGraph.mulCayley ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ)) ≃g
      SimpleGraph.addCayley {(1 : ℤ)} where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    rw [SimpleGraph.addCayley_adj, SimpleGraph.mulCayley_adj]
    simp only [Equiv.coe_fn_mk, ne_eq, EmbeddingLike.apply_eq_iff_eq, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    · rw [← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]

/-- Unconditional infinite base-case witness for Bowditch's coned-off tight-geodesic theorem:
`conedOffCayleyGraph {Multiplicative.ofAdd 1} Fin.elim0` on `Multiplicative ℤ` admits a Bowditch
tight-geodesic family. -/
theorem hasTightGeodesics_conedOffCayleyGraph_multiplicative_int_empty :
    (conedOffCayleyGraph ({Multiplicative.ofAdd (1 : ℤ)} : Set (Multiplicative ℤ))
      (Fin.elim0 : Fin 0 → Subgroup (Multiplicative ℤ))).HasTightGeodesics := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let e : conedOffCayleyGraph S Fin.elim0 ≃g SimpleGraph.addCayley {(1 : ℤ)} :=
    (conedOffCayleyGraphEmptyIso S Fin.elim0).trans mulCayleyMultiplicativeIntIso
  exact e.hasTightGeodesics_iff.mpr SimpleGraph.hasTightGeodesics_addCayley_int_singleton_one

/-- Unconditional rank-$1$ $(1, 0)$-isometric metric-tree embedding of
`conedOffCayleyGraph {Multiplicative.ofAdd 1} Fin.elim0` on `Multiplicative ℤ` into `ℝ`. -/
theorem admitsTreeProductEmbeddingWith_conedOffCayleyGraph_multiplicative_int_empty :
    @Metric.AdmitsTreeProductEmbeddingWith.{0} 1 1 0
      (Multiplicative ℤ ⊕ Σ k : Fin 0, Multiplicative ℤ ⧸ (Fin.elim0 k))
      (connected_conedOffCayleyGraph closure_multiplicative_int_singleton_one
        (Fin.elim0 : Fin 0 → Subgroup (Multiplicative ℤ))).metricSpace.toPseudoMetricSpace := by
  let S : Set (Multiplicative ℤ) := {Multiplicative.ofAdd (1 : ℤ)}
  let e : conedOffCayleyGraph S Fin.elim0 ≃g SimpleGraph.addCayley {(1 : ℤ)} :=
    (conedOffCayleyGraphEmptyIso S Fin.elim0).trans mulCayleyMultiplicativeIntIso
  let hconn := connected_conedOffCayleyGraph closure_multiplicative_int_singleton_one
    (Fin.elim0 : Fin 0 → Subgroup (Multiplicative ℤ))
  exact (@IsometryEquiv.admitsTreeProductEmbeddingWith_iff.{0} 1 1 0 _ _
    hconn.metricSpace.toPseudoMetricSpace
    SimpleGraph.isTree_addCayley_int_singleton_one.connected.metricSpace.toPseudoMetricSpace
    (e.isometryEquiv hconn SimpleGraph.isTree_addCayley_int_singleton_one.connected)).mpr
    SimpleGraph.admitsTreeProductEmbeddingWith_addCayley_int_singleton_one

/-- For any group `G` and any subgroup family `H : κ → Subgroup G`, every pair of vertices in
`conedOffCayleyGraph Set.univ H` sits at graph distance at most `3`. -/
theorem conedOffCayleyGraph_dist_le_three_of_univ {G : Type*} [Group G] {κ : Type*}
    (H : κ → Subgroup G) (u v : G ⊕ Σ k : κ, G ⧸ H k) :
    (conedOffCayleyGraph (Set.univ : Set G) H).dist u v ≤ 3 := by
  have hconn := connected_conedOffCayleyGraph (G := G) Subgroup.closure_univ H
  have hgg : ∀ g₁ g₂ : G,
      (conedOffCayleyGraph (Set.univ : Set G) H).dist (.inl g₁) (.inl g₂) ≤ 1 := by
    intro g₁ g₂
    rcases eq_or_ne g₁ g₂ with rfl | hne
    · simp
    · have hadj : (conedOffCayleyGraph (Set.univ : Set G) H).Adj (.inl g₁) (.inl g₂) :=
        (conedOffCayleyGraph_adj_inl_inl _ _ _ _).mpr ⟨hne, Or.inl trivial⟩
      exact SimpleGraph.dist_le hadj.toWalk
  have hgc : ∀ (g : G) (p : Σ k : κ, G ⧸ H k),
      (conedOffCayleyGraph (Set.univ : Set G) H).dist (.inl g) (.inr p) ≤ 2 := by
    rintro g ⟨k, c⟩
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective c
    have hadj : (conedOffCayleyGraph (Set.univ : Set G) H).Adj (.inl x)
        (.inr ⟨k, (x : G ⧸ H k)⟩) := (conedOffCayleyGraph_adj_inl_inr _ _ _ _).mpr rfl
    have htri := hconn.dist_triangle
      (u := .inl g) (v := .inl x) (w := .inr ⟨k, (x : G ⧸ H k)⟩)
    have h1 := hgg g x
    have h2 : (conedOffCayleyGraph (Set.univ : Set G) H).dist (.inl x)
        (.inr ⟨k, (x : G ⧸ H k)⟩) ≤ 1 := SimpleGraph.dist_le hadj.toWalk
    omega
  cases u with
  | inl g₁ => cases v with
    | inl g₂ => exact (hgg g₁ g₂).trans (by decide)
    | inr p₂ => exact (hgc g₁ p₂).trans (by decide)
  | inr p₁ => cases v with
    | inl g₂ => rw [SimpleGraph.dist_comm]; exact (hgc g₂ p₁).trans (by decide)
    | inr p₂ =>
      rcases p₁ with ⟨k₁, c₁⟩
      obtain ⟨x₁, rfl⟩ := QuotientGroup.mk_surjective c₁
      have hadj : (conedOffCayleyGraph (Set.univ : Set G) H).Adj
          (.inr ⟨k₁, (x₁ : G ⧸ H k₁)⟩) (.inl x₁) :=
        (conedOffCayleyGraph_adj_inr_inl _ _ _ _).mpr rfl
      have htri := hconn.dist_triangle
        (u := .inr ⟨k₁, (x₁ : G ⧸ H k₁)⟩) (v := .inl x₁) (w := .inr p₂)
      have h1 : (conedOffCayleyGraph (Set.univ : Set G) H).dist
          (.inr ⟨k₁, (x₁ : G ⧸ H k₁)⟩) (.inl x₁) ≤ 1 :=
        SimpleGraph.dist_le hadj.toWalk
      have h2 := hgc x₁ p₂
      omega

/-- Unconditional rank-$1$ $(1, 3)$-quasi-isometric metric-tree embedding of
`conedOffCayleyGraph Set.univ H` into `ULift ℝ` (applicable in particular to every finite group
`G` with any finite peripheral family `H`). -/
theorem admitsTreeProductEmbeddingWith_conedOffCayleyGraph_univ.{u, v}
    {G : Type u} [Group G] {κ : Type v} (H : κ → Subgroup G) :
    @Metric.AdmitsTreeProductEmbeddingWith.{max u v} 1 1 3 (G ⊕ Σ k : κ, G ⧸ H k)
      (connected_conedOffCayleyGraph Subgroup.closure_univ H).metricSpace.toPseudoMetricSpace := by
  let _ : PseudoMetricSpace (G ⊕ Σ k : κ, G ⧸ H k) :=
    (connected_conedOffCayleyGraph Subgroup.closure_univ H).metricSpace.toPseudoMetricSpace
  refine Metric.AdmitsTreeProductEmbeddingWith.of_isQuasiIsometricEmbedding
    (T := fun _ : Fin 1 ↦ ULift.{max u v} ℝ) (f := fun _ _ ↦ ULift.up (0 : ℝ)) ?_
  rw [Metric.isQuasiIsometricEmbedding_iff]
  refine ⟨le_rfl, by norm_num, fun u v ↦ ?_⟩
  have hle : ((conedOffCayleyGraph (Set.univ : Set G) H).dist u v : ℝ) ≤ 3 := by
    exact_mod_cast conedOffCayleyGraph_dist_le_three_of_univ H u v
  have hnn : (0 : ℝ) ≤ (conedOffCayleyGraph (Set.univ : Set G) H).dist u v := Nat.cast_nonneg _
  rw [dist_self, (connected_conedOffCayleyGraph Subgroup.closure_univ H).metricSpace_dist_eq]
  simp only [inv_one, one_mul]
  constructor <;> linarith

/-- Unconditional finite base-case witness for Bowditch's coned-off tight-geodesic theorem: for any
finite group `G` and finite peripheral family `H : κ → Subgroup G`, `conedOffCayleyGraph Set.univ H`
admits a Bowditch tight-geodesic family (consisting of all geodesic walks). -/
theorem hasTightGeodesics_conedOffCayleyGraph_of_finite {G : Type*} [Group G] [Finite G]
    {κ : Type*} [Finite κ] (H : κ → Subgroup G) :
    (conedOffCayleyGraph (Set.univ : Set G) H).HasTightGeodesics := by
  classical
  let V := G ⊕ Σ k : κ, G ⧸ H k
  cases nonempty_fintype V
  let Γ := conedOffCayleyGraph (Set.univ : Set G) H
  have hconn : Γ.Connected := connected_conedOffCayleyGraph (G := G) Subgroup.closure_univ H
  refine ⟨fun x y ↦ {p : Γ.Walk x y | p.IsGeodesic}, Fintype.card V, 0, fun _ ↦ Fintype.card V,
    hconn, fun x y ↦ ⟨hconn.geodesicWalk x y, hconn.isGeodesic_geodesicWalk x y⟩,
    fun _ _ _ hp ↦ hp, fun _ _ _ hp ↦ hp.reverse, fun _ _ _ _ _ _ hp hq ↦ hp.subwalk hq,
    fun x _ _ _ p₂ _ _ _ _ w _ ↦ ⟨x, Or.inl (SimpleGraph.Walk.start_mem_support p₂), ?_⟩,
    fun x y z r d _ _ ↦ ⟨{v : V | Γ.dist z v ≤ d ∧ ∃ x' y' : V, Γ.dist x x' ≤ r ∧ Γ.dist y y' ≤ r ∧
      ∃ p : Γ.Walk x' y', p.IsGeodesic ∧ v ∈ p.support}.toFinset,
      Set.coe_toFinset _, Finset.card_le_univ _⟩⟩
  have hlen : (hconn.geodesicWalk w x).support.length ≤ Fintype.card V :=
    (hconn.isGeodesic_geodesicWalk w x).isPath.support_nodup.length_le_card
  rw [SimpleGraph.Walk.length_support, hconn.geodesicWalk_length] at hlen
  change Γ.dist w x ≤ Fintype.card V; omega

/-- Concrete `[Nontrivial]` finite base-case witness for Bowditch's coned-off tight-geodesic
theorem on $S_3$ (`Equiv.Perm (Fin 3)`) relative to $\{\langle (0\;1) \rangle\}$. -/
theorem hasTightGeodesics_conedOffCayleyGraph_perm_fin_three_swap :
    (conedOffCayleyGraph (Set.univ : Set (Equiv.Perm (Fin 3)))
      (fun _ : Unit ↦ Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1))).HasTightGeodesics :=
  hasTightGeodesics_conedOffCayleyGraph_of_finite _

private def mulCayleyProdIntIso :
    SimpleGraph.mulCayley
      ({(Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)),
        ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ))} :
          Set (Multiplicative ℤ × Multiplicative ℤ)) ≃g
      SimpleGraph.addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ)) where
  toFun p := (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)
  invFun p := (Multiplicative.ofAdd p.1, Multiplicative.ofAdd p.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' {u v} := by
    have hinj : Function.Injective (fun p : Multiplicative ℤ × Multiplicative ℤ ↦
        (Multiplicative.toAdd p.1, Multiplicative.toAdd p.2)) :=
      fun _ _ h ↦ Prod.ext (Multiplicative.toAdd.injective (congrArg Prod.fst h))
        (Multiplicative.toAdd.injective (congrArg Prod.snd h))
    have hdiff : ∀ a b : Multiplicative ℤ × Multiplicative ℤ,
        (Multiplicative.toAdd (a⁻¹ * b).1, Multiplicative.toAdd (a⁻¹ * b).2) =
          -(Multiplicative.toAdd a.1, Multiplicative.toAdd a.2) +
            (Multiplicative.toAdd b.1, Multiplicative.toAdd b.2) := fun a b ↦ by
      ext <;> simp
    rw [SimpleGraph.addCayley_adj, SimpleGraph.mulCayley_adj]
    simp only [Equiv.coe_fn_mk, ne_eq, hinj.eq_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · rw [← hinj.eq_iff, ← hinj.eq_iff, hdiff]; simp
    · rw [← hinj.eq_iff, ← hinj.eq_iff, hdiff]; simp

private lemma closure_prod_int_std_gens :
    Subgroup.closure
      ({(Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)),
        ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ))} :
          Set (Multiplicative ℤ × Multiplicative ℤ)) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨a, b⟩ _
  set S : Set (Multiplicative ℤ × Multiplicative ℤ) :=
    {(Multiplicative.ofAdd (1 : ℤ), 1), (1, Multiplicative.ofAdd (1 : ℤ))}
  have h1 : (Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have h2 : ((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ∈ Subgroup.closure S :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have heq :
      ((Multiplicative.ofAdd (1 : ℤ), (1 : Multiplicative ℤ)) ^ Multiplicative.toAdd a) *
        (((1 : Multiplicative ℤ), Multiplicative.ofAdd (1 : ℤ)) ^ Multiplicative.toAdd b) =
      (a, b) := by
    ext
    · apply Multiplicative.toAdd.injective; simp
    · apply Multiplicative.toAdd.injective; simp
  exact heq ▸ mul_mem (zpow_mem h1 _) (zpow_mem h2 _)

/-- Sharpness of `IsRipsHyperbolic` in Bowditch's coned-off tight-geodesic theorem: on
`Multiplicative ℤ × Multiplicative ℤ` with standard generators and empty peripheral family, the
coned-off Cayley graph is fine yet fails `HasTightGeodesics`. -/
theorem not_hasTightGeodesics_conedOffCayleyGraph_prod_int_empty :
    let S : Set (Multiplicative ℤ × Multiplicative ℤ) :=
      {(Multiplicative.ofAdd (1 : ℤ), 1), (1, Multiplicative.ofAdd (1 : ℤ))}
    let H : Fin 0 → Subgroup (Multiplicative ℤ × Multiplicative ℤ) := Fin.elim0
    S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (conedOffCayleyGraph S H).IsFine ∧ ¬ (conedOffCayleyGraph S H).HasTightGeodesics := by
  intro S H
  let e : conedOffCayleyGraph S H ≃g SimpleGraph.addCayley ({(1, 0), (0, 1)} : Set (ℤ × ℤ)) :=
    (conedOffCayleyGraphEmptyIso S H).trans mulCayleyProdIntIso
  exact ⟨(Set.finite_singleton _).insert _, closure_prod_int_std_gens,
    e.isFine_iff.mpr SimpleGraph.isFine_addCayley_int_prod,
    mt e.hasTightGeodesics_iff.mp SimpleGraph.not_hasTightGeodesics_addCayley_int_prod⟩

/-- Independence of `IsFine` from `IsRipsHyperbolic` in Bowditch's coned-off tight-geodesic
theorem: on `Multiplicative ℤ × Multiplicative ℤ` with standard generators and coordinate-axis
peripherals, the coned-off Cayley graph has diameter at most `8` (hence is Rips hyperbolic) yet
fails fineness. -/
theorem isRipsHyperbolic_and_not_isFine_conedOffCayleyGraph_prod_int_axes :
    let S : Set (Multiplicative ℤ × Multiplicative ℤ) :=
      {(Multiplicative.ofAdd (1 : ℤ), 1), (1, Multiplicative.ofAdd (1 : ℤ))}
    let H : Bool → Subgroup (Multiplicative ℤ × Multiplicative ℤ) := fun b ↦
      if b then (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range
      else (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).range
    S.Finite ∧ Subgroup.closure S = ⊤ ∧
      (conedOffCayleyGraph S H).IsRipsHyperbolic ∧ ¬ (conedOffCayleyGraph S H).IsFine := by
  intro S H
  have hS_fin : S.Finite := (Set.finite_singleton _).insert _
  have hS : Subgroup.closure S = ⊤ := closure_prod_int_std_gens
  have hconn := connected_conedOffCayleyGraph hS H
  let c₀ : (Multiplicative ℤ × Multiplicative ℤ) ⊕
      Σ b : Bool, (Multiplicative ℤ × Multiplicative ℤ) ⧸ H b :=
    .inr ⟨false, ((1 : Multiplicative ℤ × Multiplicative ℤ) :
      (Multiplicative ℤ × Multiplicative ℤ) ⧸ H false)⟩
  have hdist_inl : ∀ g : Multiplicative ℤ × Multiplicative ℤ,
      (conedOffCayleyGraph S H).dist (.inl g) c₀ ≤ 3 := by
    rintro ⟨a, b⟩
    have ha₁ : (conedOffCayleyGraph S H).Adj (.inl (a, b))
        (.inr ⟨true, (((a, b) : Multiplicative ℤ × Multiplicative ℤ) :
          (Multiplicative ℤ × Multiplicative ℤ) ⧸ H true)⟩) :=
      (conedOffCayleyGraph_adj_inl_inr _ _ _ _).mpr rfl
    have ha₂ : (conedOffCayleyGraph S H).Adj
        (.inr ⟨true, (((a, b) : Multiplicative ℤ × Multiplicative ℤ) :
          (Multiplicative ℤ × Multiplicative ℤ) ⧸ H true)⟩)
        (.inl ((1 : Multiplicative ℤ), b)) := by
      rw [conedOffCayleyGraph_adj_inr_inl, QuotientGroup.eq]
      exact ⟨a, by ext <;> simp⟩
    have ha₃ : (conedOffCayleyGraph S H).Adj (.inl ((1 : Multiplicative ℤ), b)) c₀ := by
      rw [conedOffCayleyGraph_adj_inl_inr, QuotientGroup.eq]
      exact ⟨b⁻¹, by ext <;> simp⟩
    exact (SimpleGraph.dist_le (.cons ha₁ (.cons ha₂ (.cons ha₃ .nil)))).trans_eq rfl
  have hdist_c₀ : ∀ u, (conedOffCayleyGraph S H).dist u c₀ ≤ 4 := by
    intro u; cases u with
    | inl g => exact (hdist_inl g).trans (by omega)
    | inr p =>
      rcases p with ⟨b, q⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      have hadj : (conedOffCayleyGraph S H).Adj (.inr ⟨b, (g : _ ⧸ H b)⟩) (.inl g) :=
        (conedOffCayleyGraph_adj_inr_inl _ _ _ _).mpr rfl
      have htri := hconn.dist_triangle (u := .inr ⟨b, (g : _ ⧸ H b)⟩) (v := .inl g) (w := c₀)
      have h1 : (conedOffCayleyGraph S H).dist (.inr ⟨b, (g : _ ⧸ H b)⟩) (.inl g) ≤ 1 :=
        SimpleGraph.dist_le hadj.toWalk
      have h2 := hdist_inl g
      omega
  have hrips : (conedOffCayleyGraph S H).IsRipsHyperbolic := by
    refine ⟨8, SimpleGraph.isRipsHyperbolicWith_iff.mpr ⟨hconn,
      fun x _ _ _ p₂ _ _ _ _ w _ ↦ ⟨x, Or.inl (SimpleGraph.Walk.start_mem_support p₂), ?_⟩⟩⟩
    have htri := hconn.dist_triangle (u := w) (v := c₀) (w := x)
    rw [SimpleGraph.dist_comm (u := c₀) (v := x)] at htri
    have hw := hdist_c₀ w; have hx := hdist_c₀ x; omega
  have hnot_fine : ¬ (conedOffCayleyGraph S H).IsFine := fun hfine ↦ by
    have hfgZ : Group.FG (Multiplicative ℤ) :=
      Group.fg_iff.mpr ⟨{Multiplicative.ofAdd (1 : ℤ)}, closure_multiplicative_int_singleton_one,
        Set.finite_singleton _⟩
    have hfg_H : ∀ b : Bool, Group.FG (H b) := fun b ↦ by
      cases b
      · exact Group.fg_of_surjective
          (MonoidHom.inr (Multiplicative ℤ) (Multiplicative ℤ)).rangeRestrict_surjective
      · exact Group.fg_of_surjective
          (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).rangeRestrict_surjective
    exact not_isRelativelyHyperbolic_prod_int_axes
      (isRelativelyHyperbolic_iff.mpr ⟨inferInstance, hfg_H, S, hS_fin, hS, hrips, hfine⟩)
  exact ⟨hS_fin, hS, hrips, hnot_fine⟩

/-- A Mackay–Sisto blowup hierarchy for `(G, S, {H_k, S_k}_{k ∈ κ})` in `Type u` consists of:
(a) undistortion of `(H k, d_{S_k}) ↪ (G, d_S)` for every `k : κ`; and
(b) a finite factor type `A`, BBF projection systems `((X a i)_{i : I a}, π a, θ a)` with constants
`L a > 0` satisfying the Bestvina–Bromberg–Fujiwara threshold `5 * θ a ≤ K a ≤ L a` such that each
`projectionGraph (π a) (K a)` is connected and quasi-isometric to a metric tree
(`Metric.IsRealTree`) and each `QuasiTreeOfSpaces (π a) (K a) (L a)` is a geodesic metric space,
uniform constants `L₀ ≥ 1`, `C₀ ≥ 0`, peripheral assignments `μ a : I a → κ`,
`(L₀, C₀)`-quasi-isometric embeddings `X a i → (H (μ a i), d_{S_{μ a i}})`, and a quasi-isometric
embedding of `(G, d_S)` into the $\ell^\infty$ product
`(∀ a : A, QuasiTreeOfSpaces (π a) (K a) (L a)) × V(\widehat{\Gamma})`. -/
def AdmitsMackaySistoHierarchy.{u} {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) : Prop :=
  (∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS) ∧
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
          (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace) L_G C_G Φ

/-- Definitional unfolding of `Group.AdmitsMackaySistoHierarchy`. -/
theorem admitsMackaySistoHierarchy_def.{u} {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    AdmitsMackaySistoHierarchy.{u} hS hSH =
      ((∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS) ∧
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
          (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) ×
            (G ⊕ Σ k : κ, G ⧸ H k)),
          (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
          (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
            @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
              instT.toPseudoMetricSpace) ∧
          (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
            ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a)
              (π a) (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
          1 ≤ L₀ ∧ 0 ≤ C₀ ∧
          (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
            (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
            L₀ C₀ (pieceEmb a i)) ∧
          @Metric.IsQuasiIsometricEmbedding G
            ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
            (wordMetricSpace hS).toPseudoMetricSpace
            (@Prod.pseudoMetricSpaceMax _ _
              (@pseudoMetricSpacePi A _ instFinA fun a ↦
                (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a)
                  (π a) (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
              (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace)
            L_G C_G Φ) := rfl

/-- Equivalence unfolding of `Group.AdmitsMackaySistoHierarchy`. -/
@[grind =] theorem admitsMackaySistoHierarchy_iff.{u} {G : Type u} [Group G] {S : Set G}
    {hS : Subgroup.closure S = ⊤} {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤} :
    AdmitsMackaySistoHierarchy.{u} hS hSH ↔
      (∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS) ∧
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
          (Φ : G → (∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) ×
            (G ⊕ Σ k : κ, G ⧸ H k)),
          (∀ a : A, 5 * θ a ≤ K a ∧ K a ≤ L a) ∧
          (∀ a : A, ∃ (T : Type u) (instT : MetricSpace T), @Metric.IsRealTree T instT ∧
            @Metric.IsQuasiIsometric (I a) T (hconn a).metricSpace.toPseudoMetricSpace
              instT.toPseudoMetricSpace) ∧
          (∀ a : A, @TauCeti.IsGeodesicSpace (Metric.QuasiTreeOfSpaces (π a) (K a) (L a))
            ((@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a)
              (π a) (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)) ∧
          1 ≤ L₀ ∧ 0 ≤ C₀ ∧
          (∀ (a : A) (i : I a), @Metric.IsQuasiIsometricEmbedding (X a i) (H (μ a i))
            (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
            L₀ C₀ (pieceEmb a i)) ∧
          @Metric.IsQuasiIsometricEmbedding G
            ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
            (wordMetricSpace hS).toPseudoMetricSpace
            (@Prod.pseudoMetricSpaceMax _ _
              (@pseudoMetricSpacePi A _ instFinA fun a ↦
                (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a)
                  (π a) (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace)
              (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace)
            L_G C_G Φ := Iff.rfl

/-- Extracts peripheral undistortion `(H k).IsUndistortedWRT (hSH k) hS` from
`Group.AdmitsMackaySistoHierarchy`. -/
theorem AdmitsMackaySistoHierarchy.isUndistortedWRT.{u} {G : Type u} [Group G] {S : Set G}
    {hS : Subgroup.closure S = ⊤} {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤}
    (hadm : AdmitsMackaySistoHierarchy.{u} hS hSH) (k : κ) :
    (H k).IsUndistortedWRT (hSH k) hS := hadm.1 k

/-- Generator-change invariance of `Group.AdmitsMackaySistoHierarchy`: when the peripheral index
type `κ` is finite, admitting a Mackay–Sisto blowup hierarchy for one choice of finite generating
sets `(S, S_H)` implies admitting one for every other choice of finite generating sets `(S', S_H')`
with the same projection systems and piece spaces. -/
theorem AdmitsMackaySistoHierarchy.congr_gen.{u}
    {G : Type u} [Group G] {κ : Type u} [Finite κ] {H : κ → Subgroup G}
    {S S' : Set G} (hS_fin : S.Finite) {hS : Subgroup.closure S = ⊤}
    (hS'_fin : S'.Finite) (hS' : Subgroup.closure S' = ⊤)
    {S_H S_H' : ∀ k, Set (H k)} (hSH_fin : ∀ k, (S_H k).Finite)
    {hSH : ∀ k, Subgroup.closure (S_H k) = ⊤}
    (hSH'_fin : ∀ k, (S_H' k).Finite) (hSH' : ∀ k, Subgroup.closure (S_H' k) = ⊤)
    (hadm : AdmitsMackaySistoHierarchy.{u} hS hSH) :
    AdmitsMackaySistoHierarchy.{u} hS' hSH' := by
  rcases hadm with ⟨hundist, A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀, C₀, μ, pieceEmb, L_G, C_G, Φ, hKL, hQT, hgeod, hL₀, hC₀, hpiece, hΦ⟩
  have hundist' : ∀ k : κ, (H k).IsUndistortedWRT (hSH' k) hS' := fun k ↦
    (Subgroup.isUndistortedWRT_congr (hSH_fin k) (hSH k) (hSH'_fin k) (hSH' k)
      hS_fin hS hS'_fin hS').mp (hundist k)
  have hqiH_ex : ∀ k : κ, ∃ Lk : ℝ, 1 ≤ Lk ∧
      @Metric.IsQuasiIsometry (H k) (H k) (wordMetricSpace (hSH k)).toPseudoMetricSpace
        (wordMetricSpace (hSH' k)).toPseudoMetricSpace Lk 0 id := fun k ↦
    exists_isQuasiIsometry_id_wordMetricSpace (hSH_fin k) (hSH k) (hSH'_fin k) (hSH' k)
  let Lk : κ → ℝ := fun k ↦ (hqiH_ex k).choose
  let B_K : Set ℝ := insert (1 : ℝ) (Set.range Lk)
  have hBK_bdd : BddAbove B_K := ((Set.finite_range Lk).insert 1).bddAbove
  let L_K : ℝ := sSup B_K
  have hLK1 : 1 ≤ L_K := le_csSup hBK_bdd (Set.mem_insert 1 _)
  have hLk_le : ∀ k : κ, Lk k ≤ L_K :=
    fun k ↦ le_csSup hBK_bdd (Set.mem_insert_of_mem 1 ⟨k, rfl⟩)
  have hqieH : ∀ k : κ,
      @Metric.IsQuasiIsometricEmbedding (H k) (H k) (wordMetricSpace (hSH k)).toPseudoMetricSpace
        (wordMetricSpace (hSH' k)).toPseudoMetricSpace L_K 0 id := fun k ↦
    @Metric.IsQuasiIsometricEmbedding.mono (H k) (H k)
      (wordMetricSpace (hSH k)).toPseudoMetricSpace (wordMetricSpace (hSH' k)).toPseudoMetricSpace
      (Lk k) L_K 0 0 id ((hqiH_ex k).choose_spec.2.1) (hLk_le k) le_rfl
  obtain ⟨L₁, hL₁, hqiG⟩ := exists_isQuasiIsometry_id_wordMetricSpace hS'_fin hS' hS_fin hS
  obtain ⟨L₂, hL₂, hqiCone⟩ := exists_isQuasiIsometry_id_conedOffCayleyGraph hS_fin hS hS'_fin hS' H
  let instPi := @pseudoMetricSpacePi A _ instFinA fun a ↦
    (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I a) (X a) (instX a) (θ a) (π a)
      (hBBF a) (K a) (hconn a) (L a) (hL a)).toPseudoMetricSpace
  let instConeS := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  let instConeS' := (connected_conedOffCayleyGraph hS' H).metricSpace.toPseudoMetricSpace
  let instProdS := @Prod.pseudoMetricSpaceMax _ _ instPi instConeS
  let instProdS' := @Prod.pseudoMetricSpaceMax _ _ instPi instConeS'
  have hqieProd : @Metric.IsQuasiIsometricEmbedding
      ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
      ((∀ a : A, Metric.QuasiTreeOfSpaces (π a) (K a) (L a)) × (G ⊕ Σ k : κ, G ⧸ H k))
      instProdS instProdS' L₂ 0 id := by
    have hqCone := hqiCone.1
    rw [@Metric.isQuasiIsometricEmbedding_iff _ _ instConeS instConeS'] at hqCone
    rw [@Metric.isQuasiIsometricEmbedding_iff _ _ instProdS instProdS']
    refine ⟨hL₂, le_rfl, fun p q ↦ ?_⟩
    have hL₂_pos : 0 < L₂ := zero_lt_one.trans_le hL₂
    have hL₂_inv_le : L₂⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL₂
    have hdP_nn : 0 ≤ @Dist.dist _ instPi.toDist p.1 q.1 := @dist_nonneg _ instPi _ _
    have hdS_nn : 0 ≤ @Dist.dist _ instConeS.toDist p.2 q.2 := @dist_nonneg _ instConeS _ _
    have hcone := hqCone.2.2 p.2 q.2
    simp only [id_eq, sub_zero, add_zero] at hcone ⊢
    change L₂⁻¹ * max (@Dist.dist _ instPi.toDist p.1 q.1)
        (@Dist.dist _ instConeS.toDist p.2 q.2) ≤
      max (@Dist.dist _ instPi.toDist p.1 q.1) (@Dist.dist _ instConeS'.toDist p.2 q.2) ∧
      max (@Dist.dist _ instPi.toDist p.1 q.1) (@Dist.dist _ instConeS'.toDist p.2 q.2) ≤
      L₂ * max (@Dist.dist _ instPi.toDist p.1 q.1) (@Dist.dist _ instConeS.toDist p.2 q.2)
    constructor
    · rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hL₂_pos.le)]
      exact max_le
        ((mul_le_of_le_one_left hdP_nn hL₂_inv_le).trans (le_max_left _ _))
        (hcone.1.trans (le_max_right _ _))
    · rw [mul_max_of_nonneg _ _ hL₂_pos.le]
      exact max_le
        ((le_mul_of_one_le_left hdP_nn hL₂).trans (le_max_left _ _))
        (hcone.2.trans (le_max_right _ _))
  have hΦ₁ := @Metric.IsQuasiIsometricEmbedding.comp G G _
    (wordMetricSpace hS').toPseudoMetricSpace (wordMetricSpace hS).toPseudoMetricSpace instProdS
    L₁ 0 L_G C_G Φ id hΦ hqiG.1
  have hΦ₂ := @Metric.IsQuasiIsometricEmbedding.comp G _ _
    (wordMetricSpace hS').toPseudoMetricSpace instProdS instProdS'
    (L₁ * L_G) (L_G * 0 + C_G) L₂ 0 id (Φ ∘ id) hqieProd hΦ₁
  refine ⟨hundist', A, instFinA, I, X, instX, π, θ, K, L, hBBF, hL, hconn,
    L₀ * L_K, L_K * C₀ + 0, μ, pieceEmb, L₁ * L_G * L₂, L₂ * (L_G * 0 + C_G) + 0, Φ,
    hKL, hQT, hgeod, one_le_mul_of_one_le_of_one_le hL₀ hLK1, by positivity, fun a i ↦ ?_, hΦ₂⟩
  exact @Metric.IsQuasiIsometricEmbedding.comp (X a i) (H (μ a i)) (H (μ a i))
    (instX a i).toPseudoMetricSpace (wordMetricSpace (hSH (μ a i))).toPseudoMetricSpace
    (wordMetricSpace (hSH' (μ a i))).toPseudoMetricSpace L₀ C₀ L_K 0 id (pieceEmb a i)
    (hqieH (μ a i)) (hpiece a i)

private lemma admitsMackaySistoHierarchy_of_emptyFactor.{u} {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤)
    (hundist : ∀ k : κ, (H k).IsUndistortedWRT (hSH k) hS) {L_G C_G : ℝ}
    (hqie : @Metric.IsQuasiIsometricEmbedding G (G ⊕ Σ k : κ, G ⧸ H k)
      (wordMetricSpace hS).toPseudoMetricSpace
      (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace L_G C_G Sum.inl) :
    AdmitsMackaySistoHierarchy.{u} hS hSH := by
  let I_emp : PEmpty.{u + 1} → Type u := fun a ↦ a.elim
  let X_emp : ∀ a : PEmpty.{u + 1}, I_emp a → Type u := fun a ↦ a.elim
  let instX_emp : ∀ a i, MetricSpace (X_emp a i) := fun a ↦ a.elim
  let π_emp : ∀ a i, I_emp a → Set (X_emp a i) := fun a ↦ a.elim
  let hBBF_emp : ∀ a, @Metric.IsBBFProjection (I_emp a) (X_emp a)
      (fun i ↦ (instX_emp a i).toPseudoMetricSpace) a.elim (π_emp a) := fun a ↦ a.elim
  let hL_emp : ∀ a : PEmpty.{u + 1}, 0 < (a.elim : ℝ) := fun a ↦ a.elim
  let hconn_emp : ∀ a, (@Metric.projectionGraph (I_emp a) (X_emp a)
      (fun i ↦ (instX_emp a i).toPseudoMetricSpace) (π_emp a) a.elim).Connected := fun a ↦ a.elim
  let z_emp : ∀ a : PEmpty.{u + 1},
      Metric.QuasiTreeOfSpaces (π_emp a) a.elim a.elim := fun a ↦ a.elim
  let instPi := @pseudoMetricSpacePi PEmpty.{u + 1} _ inferInstance fun a ↦
    (@Metric.IsBBFProjection.metricSpaceQuasiTreeOfSpaces (I_emp a) (X_emp a) (instX_emp a)
      a.elim (π_emp a) (hBBF_emp a) a.elim (hconn_emp a) a.elim (hL_emp a)).toPseudoMetricSpace
  let instCone := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  let instProd := @Prod.pseudoMetricSpaceMax _ _ instPi instCone
  refine ⟨hundist, PEmpty.{u + 1}, inferInstance, I_emp, X_emp, instX_emp, π_emp,
    fun a ↦ a.elim, fun a ↦ a.elim, fun a ↦ a.elim, hBBF_emp, hL_emp, hconn_emp,
    1, 0, fun a ↦ a.elim, fun a ↦ a.elim, L_G, C_G, fun g ↦ (z_emp, .inl g),
    fun a ↦ a.elim, fun a ↦ a.elim, fun a ↦ a.elim, le_rfl, le_rfl, fun a ↦ a.elim, ?_⟩
  rw [@Metric.isQuasiIsometricEmbedding_iff _ _ (wordMetricSpace hS).toPseudoMetricSpace instCone]
    at hqie
  rw [@Metric.isQuasiIsometricEmbedding_iff _ _ (wordMetricSpace hS).toPseudoMetricSpace instProd]
  refine ⟨hqie.1, hqie.2.1, fun g₁ g₂ ↦ ?_⟩
  have hpi0 : @Dist.dist _ instPi.toDist z_emp z_emp = 0 := @dist_self _ instPi z_emp
  have hprod : @Dist.dist _ instProd.toDist (z_emp, Sum.inl g₁) (z_emp, Sum.inl g₂) =
      @Dist.dist _ instCone.toDist (Sum.inl g₁) (Sum.inl g₂) := by
    change max (@Dist.dist _ instPi.toDist z_emp z_emp)
      (@Dist.dist _ instCone.toDist (Sum.inl g₁) (Sum.inl g₂)) = _
    rw [hpi0, max_eq_right (@dist_nonneg _ instCone _ _)]
  rw [hprod]; exact hqie.2.2 g₁ g₂

/-- Every group $G = \langle S \rangle$ relative to an empty peripheral family (`[IsEmpty κ]`)
unconditionally admits a Mackay–Sisto blowup hierarchy. -/
theorem admitsMackaySistoHierarchy_of_isEmpty.{u} {G : Type u} [Group G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type u} [IsEmpty κ] {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    AdmitsMackaySistoHierarchy.{u} hS hSH := by
  refine admitsMackaySistoHierarchy_of_emptyFactor hS hSH (fun k ↦ isEmptyElim k)
    (L_G := 1) (C_G := 0) ?_
  let instCone := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  rw [@Metric.isQuasiIsometricEmbedding_iff _ _ (wordMetricSpace hS).toPseudoMetricSpace instCone]
  refine ⟨le_rfl, le_rfl, fun g₁ g₂ ↦ ?_⟩
  have hd : (conedOffCayleyGraph S H).dist (.inl g₁) (.inl g₂) = signedWordDist S g₁ g₂ := by
    have he := (conedOffCayleyGraphEmptyIso S H).dist_eq (.inl g₁) (.inl g₂)
    rw [conedOffCayleyGraphEmptyIso_apply_inl, conedOffCayleyGraphEmptyIso_apply_inl,
      mulCayley_dist_eq_signedWordDist hS] at he
    exact he.symm
  rw [(connected_conedOffCayleyGraph hS H).metricSpace_dist_eq, wordMetricSpace_dist_eq, hd]
  constructor <;> linarith

/-- **Mackay–Sisto relatively hyperbolic blowup theorem**: every relatively hyperbolic pair
`(G, H)` in `Type u` admits finite generating subsets `S ⊆ G` and `S_H k ⊆ H k` (`k : κ`)
satisfying `Group.AdmitsMackaySistoHierarchy`. -/
theorem IsRelativelyHyperbolic.exists_mackaySistoHierarchy.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) :
    ∃ (S : Set G) (hS : Subgroup.closure S = ⊤)
      (S_H : ∀ k, Set (H k)) (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤),
      S.Finite ∧ (∀ k, (S_H k).Finite) ∧ AdmitsMackaySistoHierarchy.{u} hS hSH := by
  obtain ⟨hfinκ, hfgH, S, hS_fin, hS, ⟨δ, hrips⟩, hfine⟩ := hRH
  choose S_H hSH hSH_fin using fun k ↦ Group.fg_iff.mp (hfgH k)
  refine ⟨S, hS, S_H, hSH, hS_fin, hSH_fin, ?_⟩
  by_cases hne : Nonempty κ
  · exact @exists_mackaySistoHierarchy_nonempty.{u} G _ κ hfinκ hne S hS H S_H
      hSH_fin hSH δ hrips hfine
  · have : IsEmpty κ := not_nonempty_iff.mp hne
    exact admitsMackaySistoHierarchy_of_isEmpty hS hSH

/-- Every peripheral subgroup `H k` of a relatively hyperbolic pair `(G, H)` in `Type u` is
undistorted in `G`. -/
theorem IsRelativelyHyperbolic.isUndistorted_peripheral.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) (k : κ) : (H k).IsUndistorted := by
  obtain ⟨S, hS, S_H, hSH, hS_fin, hSH_fin, hadm⟩ := hRH.exists_mackaySistoHierarchy
  exact ⟨S, S_H k, hS, hSH k, hS_fin, hSH_fin k, hadm.isUndistortedWRT k⟩

/-- Every relatively hyperbolic pair `(G, H)` in `Type u` satisfies
`Group.AdmitsMackaySistoHierarchy` with respect to every choice of finite generating subsets
`S ⊆ G` and `S_H k ⊆ H k`. -/
theorem IsRelativelyHyperbolic.admitsMackaySistoHierarchy_of_finite_gen.{u}
    {G : Type u} [Group G] {κ : Type u} {H : κ → Subgroup G}
    (hRH : IsRelativelyHyperbolic G H) {S : Set G} (hS_fin : S.Finite)
    (hS : Subgroup.closure S = ⊤) {S_H : ∀ k, Set (H k)}
    (hSH_fin : ∀ k, (S_H k).Finite) (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    AdmitsMackaySistoHierarchy.{u} hS hSH := by
  have : Finite κ := hRH.finite_index
  obtain ⟨S₀, hS₀, S_H₀, hSH₀, hS₀_fin, hSH₀_fin, hadm⟩ := hRH.exists_mackaySistoHierarchy
  exact hadm.congr_gen hS₀_fin hS_fin hS hSH₀_fin hSH_fin hSH

/-- Every finite group $G = \langle S \rangle$ relative to any family of subgroups
$H_k = \langle S_k \rangle$ unconditionally admits a Mackay–Sisto blowup hierarchy. -/
theorem admitsMackaySistoHierarchy_of_finite.{u} {G : Type u} [Group G] [Finite G] {S : Set G}
    (hS : Subgroup.closure S = ⊤) {κ : Type u} {H : κ → Subgroup G}
    {S_H : ∀ k, Set (H k)} (hSH : ∀ k, Subgroup.closure (S_H k) = ⊤) :
    AdmitsMackaySistoHierarchy.{u} hS hSH := by
  let B : Set ℕ := insert 0 (Set.range fun p : G × G ↦ signedWordDist S p.1 p.2)
  have hB_bdd : BddAbove B := ((Set.finite_range _).insert 0).bddAbove
  let M : ℕ := sSup B
  refine admitsMackaySistoHierarchy_of_emptyFactor hS hSH
    (fun k ↦ (H k).isUndistortedWRT_of_finite (hSH k) hS) (L_G := 1) (C_G := (M : ℝ)) ?_
  let instCone := (connected_conedOffCayleyGraph hS H).metricSpace.toPseudoMetricSpace
  rw [@Metric.isQuasiIsometricEmbedding_iff _ _ (wordMetricSpace hS).toPseudoMetricSpace instCone]
  refine ⟨le_rfl, Nat.cast_nonneg M, fun g₁ g₂ ↦ ?_⟩
  rw [(connected_conedOffCayleyGraph hS H).metricSpace_dist_eq, wordMetricSpace_dist_eq]
  have hd_le_M : (signedWordDist S g₁ g₂ : ℝ) ≤ M := by
    exact_mod_cast le_csSup hB_bdd (Set.mem_insert_of_mem 0 ⟨(g₁, g₂), rfl⟩)
  have hcone_le :
      ((conedOffCayleyGraph S H).dist (.inl g₁) (.inl g₂) : ℝ) ≤ signedWordDist S g₁ g₂ := by
    exact_mod_cast conedOffCayleyGraph_dist_inl_le_signedWordDist hS H g₁ g₂
  have hcone_nn : (0 : ℝ) ≤ (conedOffCayleyGraph S H).dist (.inl g₁) (.inl g₂) :=
    Nat.cast_nonneg _
  constructor <;> linarith

/-- For the affine dyadic pair $G = \langle A, T \rangle \le \mathrm{GL}_2(\mathbb{Q})$ and
$H = \langle A \rangle$, `(G, {H})` admits no Mackay–Sisto blowup hierarchy for any choice of
finite generating sets `S` of `G` and `S_H` of `H`. -/
theorem not_admitsMackaySistoHierarchy_dyadicShearInAffine
    {S : Set dyadicAffineGroup} (hS_fin : S.Finite) (hS : Subgroup.closure S = ⊤)
    {S_H : Unit → Set dyadicShearInAffine} (hSH_fin : ∀ u, (S_H u).Finite)
    (hSH : ∀ u, Subgroup.closure (S_H u) = ⊤) :
    ¬ AdmitsMackaySistoHierarchy.{0} (H := fun _ : Unit ↦ dyadicShearInAffine) hS hSH :=
  fun hadm ↦ not_isUndistortedWRT_dyadicShearInAffine (hSH_fin ()) (hSH ()) hS_fin hS
    (hadm.isUndistortedWRT ())

/-- Sharpness of `Group.IsRelativelyHyperbolic` in the Mackay–Sisto blowup theorem: the affine
dyadic pair $G = \langle A, T \rangle \le \mathrm{GL}_2(\mathbb{Q})$ relative to
$\{\langle A \rangle\}$ fails Bowditch almost-malnormality ($T A^n T^{-1} = A^{2n} \in H$ while
$T^{-1} \notin H$) and is therefore not relatively hyperbolic. -/
theorem not_isRelativelyHyperbolic_dyadicAffineGroup_dyadicShear :
    ¬ IsRelativelyHyperbolic dyadicAffineGroup (fun _ : Unit ↦ dyadicShearInAffine) := by
  intro hRH
  have hmat : ∀ x ∈ dyadicShearInAffine,
      (((x : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1) ∧
      (((x : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0) ∧
      (((x : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1) := by
    intro x hx
    rw [dyadicShearInAffine_def] at hx
    refine Subgroup.closure_induction (p := fun (u : dyadicAffineGroup) _ ↦
        (((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1) ∧
        (((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0) ∧
        (((u : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = 1))
      ?_ ?_ ?_ ?_ hx
    · rintro y hy
      rw [Set.mem_singleton_iff.mp hy]
      simp [dyadicShearA_apply]
    · simp
    · rintro u v _ _ ⟨hu00, hu10, hu11⟩ ⟨hv00, hv10, hv11⟩
      simp [Matrix.mul_apply, Fin.sum_univ_two, hu00, hu10, hu11, hv00, hv10, hv11]
    · rintro u _ ⟨hu00, hu10, hu11⟩
      let U : Matrix (Fin 2) (Fin 2) ℚ := (u : GL (Fin 2) ℚ)
      let V : Matrix (Fin 2) (Fin 2) ℚ := ((u⁻¹ : dyadicAffineGroup) : GL (Fin 2) ℚ)
      have hmul : U * V = 1 := by simp [U, V]
      have h10 : V 1 0 = 0 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 0) hmul
        rw [Matrix.mul_apply, Fin.sum_univ_two] at this
        have hu10' : U 1 0 = 0 := hu10
        have hu11' : U 1 1 = 1 := hu11
        simpa [hu10', hu11'] using this
      have h00 : V 0 0 = 1 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 0 0) hmul
        rw [Matrix.mul_apply, Fin.sum_univ_two] at this
        have hu00' : U 0 0 = 1 := hu00
        simpa [hu00', h10] using this
      have h11 : V 1 1 = 1 := by
        have := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℚ ↦ M 1 1) hmul
        rw [Matrix.mul_apply, Fin.sum_univ_two] at this
        have hu10' : U 1 0 = 0 := hu10
        have hu11' : U 1 1 = 1 := hu11
        simpa [hu10', hu11'] using this
      exact ⟨h00, h10, h11⟩
  have hTinv_notMem : dyadicAffineT⁻¹ ∉ dyadicShearInAffine := fun h ↦ by
    have hT : dyadicAffineT ∈ dyadicShearInAffine := by simpa using dyadicShearInAffine.inv_mem h
    have h00 := (hmat dyadicAffineT hT).1
    simp [dyadicScaleT_apply] at h00
  have hfin := hRH.finite_setOf_mem_and_conj_mem (k := ()) (m := ()) (g := dyadicAffineT⁻¹)
    (Or.inr ⟨rfl, hTinv_notMem⟩)
  have hA_mem : dyadicAffineA ∈ dyadicShearInAffine := Subgroup.subset_closure (Set.mem_singleton _)
  have hconj1 : dyadicAffineT * dyadicAffineA * dyadicAffineT⁻¹ = dyadicAffineA ^ 2 := by
    simpa using dyadicAffineT_pow_conj_dyadicAffineA 1
  let emb : ℕ → dyadicAffineGroup := fun n ↦ dyadicAffineA ^ n
  have hemb_mem : ∀ n : ℕ, emb n ∈ {x : dyadicAffineGroup |
      x ∈ dyadicShearInAffine ∧
        (dyadicAffineT⁻¹)⁻¹ * x * dyadicAffineT⁻¹ ∈ dyadicShearInAffine} := by
    intro n
    have hconj : (dyadicAffineT⁻¹)⁻¹ * (dyadicAffineA ^ n) * dyadicAffineT⁻¹ =
        dyadicAffineA ^ (2 * n) := by
      rw [inv_inv]
      have : dyadicAffineT * dyadicAffineA ^ n * dyadicAffineT⁻¹ =
          (dyadicAffineT * dyadicAffineA * dyadicAffineT⁻¹) ^ n := by
        induction n with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, pow_succ, ← ih]; group
      rw [this, hconj1, ← pow_mul]
    rw [Set.mem_ofPred_eq]; dsimp only [emb]
    exact ⟨pow_mem hA_mem n, hconj ▸ pow_mem hA_mem (2 * n)⟩
  have hinj : Function.Injective emb := fun n m heq ↦ by
    have hval : (dyadicShearA : GL (Fin 2) ℚ) ^ (n : ℤ) = dyadicShearA ^ (m : ℤ) := by
      simpa only [emb, zpow_natCast, Subgroup.coe_pow, coe_dyadicAffineA] using
        congrArg (fun g : dyadicAffineGroup ↦ (g : GL (Fin 2) ℚ)) heq
    have hlen := congrArg (signedWordLength {dyadicShearA}) hval
    rw [signedWordLength_dyadicShearA_zpow, signedWordLength_dyadicShearA_zpow] at hlen
    exact_mod_cast hlen
  exact Set.infinite_range_of_injective hinj (hfin.subset (Set.range_subset_iff.mpr hemb_mem))

end MackaySistoHierarchy

end Group
