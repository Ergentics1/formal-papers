module

public import PaperLib.Combinatorics.Digraph.QuasiTransitive.Defs

/-!
# Condensation and Non-Adjacency Quotient Decompositions of Quasi-Transitive Digraphs

This module develops the Bang–Jensen–Huang structural decompositions of quasi-transitive digraphs
via condensation and the non-adjacency complement quotient:

1. **Condensation decomposition (`IsQuasiTransitive.condensationSubstIso`)**:
   for every quasi-transitive digraph `D` on an arbitrary vertex type, `D.condensation` is
   transitive oriented, every strongly connected component carrier `C.carrier` is a strong
   quasi-transitive module, and `D ≅ D.condensation.subst (fun C ↦ D.induce C.carrier)`.
2. **Non-adjacency complement quotient (`Digraph.nonAdjQuotient`)**:
   for every quasi-transitive digraph `D`, each connected component `K` of
   `D.toSimpleGraphInclusiveᶜ` is a module of `D`, yielding a loopless semicomplete quotient
   `D.nonAdjQuotient` and canonical isomorphism `IsQuasiTransitive.nonAdjQuotientSubstIso`. On
   every finite nontrivial strong quasi-transitive digraph, `D.toSimpleGraphInclusiveᶜ` is
   disconnected and `D` decomposes over `D.nonAdjQuotient` with single-vertex fibers at symmetric
   arcs.

## Main declarations

- `Digraph.IsQuasiTransitive.adj_of_condensation_adj`, `Digraph.IsQuasiTransitive.isModule_scc`,
  `Digraph.IsQuasiTransitive.isTransitiveOriented_condensation`,
  `Digraph.IsQuasiTransitive.condensationSubstIso`,
  `Digraph.IsQuasiTransitive.condensation_decomposition`,
  `Digraph.IsQuasiTransitive.exists_subst_of_not_isStronglyConnected`
- `Digraph.nonAdjQuotient`, `Digraph.isLoopless_nonAdjQuotient`,
  `Digraph.isSemicomplete_nonAdjQuotient`,
  `Digraph.IsQuasiTransitive.areSyncNeighbors_of_compl_adj`,
  `Digraph.IsQuasiTransitive.isModule_compl_connectedComponent`,
  `Digraph.IsQuasiTransitive.nonAdjQuotient_adj_iff_forall`,
  `Digraph.IsQuasiTransitive.nonAdjQuotientSubstIso`,
  `Digraph.IsQuasiTransitive.subsingleton_supp_of_nonAdjQuotient_symm`,
  `Digraph.IsQuasiTransitive.not_connected_compl_of_isStronglyConnected`,
  `Digraph.IsQuasiTransitive.nonAdjQuotient_decomposition_of_isStronglyConnected`,
  `Digraph.IsQuasiTransitive.exists_subst_of_isStronglyConnected`
-/

public section

open Finset Function Relation
open scoped Digraph

namespace Digraph

/-! ### 1. Condensation Decomposition of Quasi-Transitive Digraphs -/

section CondensationDecomposition
variable {V : Type*}

private theorem IsQuasiTransitive.adj_of_toSCC_lt_left {D : Digraph V} (hD : D.IsQuasiTransitive)
    {x u w : V} (hlt : D.toSCC x < D.toSCC w) (hxu : ReflTransGen D.Adj x u)
    (hux : D.toSCC u = D.toSCC x) (huw : D.Adj u w) : D.Adj x w := by
  suffices h : ∀ a, ReflTransGen D.reverse.Adj u a → D.toSCC a = D.toSCC x → D.Adj a w from
    h x (reflTransGen_reverse_iff.mpr hxu) rfl
  intro a hrev; induction hrev with
  | refl => intro _; exact huw
  | @tail c a huc hca ih =>
    intro ha; have hca' : D.Adj a c := reverse_adj.mp hca
    have hc_scc : D.toSCC c = D.toSCC x :=
      le_antisymm (hux ▸ toSCC_le_iff.mpr (reflTransGen_reverse_iff.mp huc))
        (ha ▸ toSCC_le_of_adj hca')
    rcases hD hca' (ih hc_scc) (fun heq ↦ hlt.ne (ha.symm.trans (heq ▸ rfl))) with haw | hwa
    exacts [haw, absurd (le_trans (toSCC_le_of_adj hwa) (ha ▸ le_rfl)) (not_le_of_gt hlt)]

private theorem IsQuasiTransitive.adj_of_toSCC_lt_right {D : Digraph V} (hD : D.IsQuasiTransitive)
    {x v y : V} (hlt : D.toSCC x < D.toSCC y) (hvy : ReflTransGen D.Adj v y)
    (hvy_scc : D.toSCC v = D.toSCC y) (hxv : D.Adj x v) : D.Adj x y := by
  suffices h : ∀ b, ReflTransGen D.Adj v b → D.toSCC b = D.toSCC y → D.Adj x b from
    h y hvy rfl
  intro b hvb; induction hvb with
  | refl => intro _; exact hxv
  | @tail a b hva hab ih =>
    intro hb
    have ha_scc : D.toSCC a = D.toSCC y :=
      le_antisymm (hb ▸ toSCC_le_of_adj hab) (hvy_scc ▸ toSCC_le_iff.mpr hva)
    rcases hD (ih ha_scc) hab (fun heq ↦ hlt.ne (heq ▸ hb)) with hxb | hbx
    exacts [hxb, absurd (le_trans (hb ▸ le_rfl) (toSCC_le_of_adj hbx)) (not_le_of_gt hlt)]

/-- If `D` is quasi-transitive and `D.condensation.Adj C₁ C₂`, then every vertex in `C₁.carrier`
has an arc to every vertex in `C₂.carrier`. -/
theorem IsQuasiTransitive.adj_of_condensation_adj {D : Digraph V} (hD : D.IsQuasiTransitive)
    {C₁ C₂ : D.SCC} (hadj : D.condensation.Adj C₁ C₂) {x y : V}
    (hx : x ∈ C₁.carrier) (hy : y ∈ C₂.carrier) : D.Adj x y := by
  obtain ⟨hne, u, v, hu, hv, huv⟩ := (condensation_adj D C₁ C₂).mp hadj
  have hlt_uv : D.toSCC u < D.toSCC v :=
    lt_of_le_of_ne (toSCC_le_of_adj huv) fun heq ↦ hne (hu.symm.trans (heq.trans hv))
  have hxv : D.Adj x v := hD.adj_of_toSCC_lt_left ((hx.trans hu.symm) ▸ hlt_uv)
    (SCC.reflTransGen_of_mem_carrier hx hu) (hu.trans hx.symm) huv
  exact hD.adj_of_toSCC_lt_right ((hx.trans hu.symm) ▸ (hy.trans hv.symm) ▸ hlt_uv)
    (SCC.reflTransGen_of_mem_carrier hv hy) (hv.trans hy.symm) hxv

/-- Every strongly connected component carrier of a quasi-transitive digraph `D` is a module of
`D`. -/
theorem IsQuasiTransitive.isModule_scc {D : Digraph V} (hD : D.IsQuasiTransitive) (C : D.SCC) :
    D.IsModule C.carrier := by
  refine (isModule_iff_syncNeighbors (SCC.carrier_nonempty C)).mpr fun x hx ↦ ?_
  have hxne : D.toSCC x ≠ C := hx
  by_cases hadj : D.condensation.Adj (D.toSCC x) C ∨ D.condensation.Adj C (D.toSCC x)
  · refine .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
    rw [areSyncNeighbors_iff_adj]
    rcases hadj with hxc | hcx
    · have h1 := hD.adj_of_condensation_adj hxc rfl hy₁
      have h2 := hD.adj_of_condensation_adj hxc rfl hy₂
      have hn : ∀ y ∈ C.carrier, ¬ D.Adj y x := fun y hy h ↦ hxne
        (hy.symm.trans (le_antisymm (toSCC_le_of_adj h)
          (toSCC_le_of_adj (hD.adj_of_condensation_adj hxc rfl hy)))).symm
      exact ⟨.inr h1, iff_of_false (hn y₁ hy₁) (hn y₂ hy₂), iff_of_true h1 h2⟩
    · have h1 := hD.adj_of_condensation_adj hcx hy₁ rfl
      have h2 := hD.adj_of_condensation_adj hcx hy₂ rfl
      have hn : ∀ y ∈ C.carrier, ¬ D.Adj x y := fun y hy h ↦ hxne
        (hy.symm.trans (le_antisymm (toSCC_le_of_adj (hD.adj_of_condensation_adj hcx hy rfl))
          (toSCC_le_of_adj h))).symm
      exact ⟨.inl h1, iff_of_true h1 h2, iff_of_false (hn y₁ hy₁) (hn y₂ hy₂)⟩
  · refine .inl fun y hy hsg ↦ hadj ?_
    rcases (Digraph.toSimpleGraphInclusive_adj D x y).mp hsg |>.2 with hxy | hyx
    exacts [.inl ((condensation_adj D (D.toSCC x) C).mpr ⟨hxne, x, y, rfl, hy, hxy⟩),
      .inr ((condensation_adj D C (D.toSCC x)).mpr ⟨hxne.symm, y, x, hy, rfl, hyx⟩)]

/-- The condensation digraph of any quasi-transitive digraph is transitive oriented. -/
theorem IsQuasiTransitive.isTransitiveOriented_condensation {D : Digraph V}
    (hD : D.IsQuasiTransitive) : D.condensation.IsTransitiveOriented := by
  refine ⟨D.isAcyclic_condensation.isOriented, ⟨?_⟩⟩
  intro C₁ C₂ C₃ h₁₂ h₂₃
  obtain ⟨x, hx⟩ := SCC.carrier_nonempty C₁; obtain ⟨y, hy⟩ := SCC.carrier_nonempty C₂
  obtain ⟨z, hz⟩ := SCC.carrier_nonempty C₃
  have hne₁₃ : C₁ ≠ C₃ := fun heq ↦
    D.isAcyclic_condensation C₁ ((TransGen.single h₁₂).tail (heq ▸ h₂₃))
  rcases hD (hD.adj_of_condensation_adj h₁₂ hx hy) (hD.adj_of_condensation_adj h₂₃ hy hz)
    (fun heq ↦ hne₁₃ (hx.symm.trans (heq ▸ hz))) with hxz | hzx
  exacts [(condensation_adj D C₁ C₃).mpr ⟨hne₁₃, x, z, hx, hz, hxz⟩,
    absurd ((TransGen.single h₁₂).tail h₂₃ |>.tail
      ((condensation_adj D C₃ C₁).mpr ⟨hne₁₃.symm, z, x, hz, hx, hzx⟩))
      (D.isAcyclic_condensation C₁)]

/-- Canonical isomorphism between a quasi-transitive digraph `D` and the generalized substitution
of its strongly connected component subdigraphs `D.induce C.carrier` into `D.condensation`. -/
@[expose] noncomputable def IsQuasiTransitive.condensationSubstIso {D : Digraph V}
    (hD : D.IsQuasiTransitive) :
    D.Iso (D.condensation.subst (fun C : D.SCC ↦ D.induce C.carrier)) where
  toFun v := ⟨D.toSCC v, ⟨v, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨C, ⟨v, hv⟩⟩; have hv' : _ = C := hv; subst hv'; rfl
  map_rel_iff' := by
    intro u v
    by_cases hcc : D.toSCC u = D.toSCC v
    · have h : ∀ {C₁ C₂ : D.SCC} (heq : C₁ = C₂) (a : C₁.carrier) (b : C₂.carrier),
          (D.condensation.subst fun C : D.SCC ↦ D.induce C.carrier).Adj
            ⟨C₁, a⟩ ⟨C₂, b⟩ ↔ D.Adj a.1 b.1 := by
        rintro C₁ _ rfl a b; simp
      exact h hcc ⟨u, rfl⟩ ⟨v, rfl⟩
    · change (D.condensation.subst fun C : D.SCC ↦ D.induce C.carrier).Adj
        ⟨D.toSCC u, ⟨u, rfl⟩⟩ ⟨D.toSCC v, ⟨v, rfl⟩⟩ ↔ D.Adj u v
      rw [subst_adj_of_ne D.condensation _ hcc]
      exact ⟨fun hadj ↦ hD.adj_of_condensation_adj hadj rfl rfl,
        fun huv ↦ (condensation_adj D _ _).mpr ⟨hcc, u, v, rfl, rfl, huv⟩⟩

@[simp] theorem IsQuasiTransitive.condensationSubstIso_apply {D : Digraph V}
    (hD : D.IsQuasiTransitive) (v : V) :
    hD.condensationSubstIso v = ⟨D.toSCC v, ⟨v, rfl⟩⟩ := rfl

@[simp] theorem IsQuasiTransitive.condensationSubstIso_symm_apply {D : Digraph V}
    (hD : D.IsQuasiTransitive) (p : Σ C : D.SCC, C.carrier) :
    hD.condensationSubstIso.symm p = p.2.1 := rfl

/-- Every non-strong quasi-transitive digraph decomposes canonically as a nontrivial substitution
of strongly connected quasi-transitive digraphs into its transitive oriented condensation. -/
theorem IsQuasiTransitive.condensation_decomposition {D : Digraph V} (hD : D.IsQuasiTransitive)
    (hns : ¬ D.IsStronglyConnected) :
    Nontrivial D.SCC ∧ D.condensation.IsTransitiveOriented ∧
      (∀ C : D.SCC, Nonempty C.carrier ∧ (D.induce C.carrier).IsStronglyConnected ∧
        (D.induce C.carrier).IsQuasiTransitive) ∧
      Nonempty (D.Iso (D.condensation.subst (fun C : D.SCC ↦ D.induce C.carrier))) := by
  have hnt : Nontrivial D.SCC := by
    by_contra hss; rw [not_nontrivial_iff_subsingleton] at hss
    exact hns fun u v ↦ (toSCC_eq_iff.mp (Subsingleton.elim (D.toSCC u) (D.toSCC v))).1
  exact ⟨hnt, hD.isTransitiveOriented_condensation,
    fun C ↦ ⟨(SCC.carrier_nonempty C).to_subtype, isStronglyConnected_induce_scc C,
      hD.induce C.carrier⟩,
    ⟨hD.condensationSubstIso⟩⟩

private def induceIsoOfEq {V : Type*} (D : Digraph V) {S T : Set V} (h : S = T) :
    (D.induce S).Iso (D.induce T) where
  toFun x := ⟨x.1, h ▸ x.2⟩
  invFun x := ⟨x.1, h.symm ▸ x.2⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by subst h; intro _ _; rfl

private theorem card_subtype_lt {α : Type*} [Fintype α] {p : α → Prop} [Fintype {x // p x}]
    {w : α} (hw : ¬ p w) : Fintype.card {x // p x} < Fintype.card α :=
  Fintype.card_lt_of_injective_of_notMem (b := w) Subtype.val Subtype.val_injective
    fun ⟨⟨_, hx⟩, heq⟩ ↦ hw (heq ▸ hx)

/-- Finite `Fin n`-indexed Bang–Jensen–Huang decomposition for non-strong quasi-transitive
digraphs: `D ≅ T[H₀, ..., H_{n-1}]` with `2 ≤ n`, `T` transitive oriented, and each `H i` strong,
nonempty, quasi-transitive, and strictly smaller than `V`. -/
theorem IsQuasiTransitive.exists_subst_of_not_isStronglyConnected.{u} {V : Type u} [Fintype V]
    {D : Digraph V} (hD : D.IsQuasiTransitive) (hns : ¬ D.IsStronglyConnected) :
    ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (T : Digraph (Fin n))
      (H : ∀ i, Digraph (W i)),
      2 ≤ n ∧ T.IsTransitiveOriented ∧
      (∀ i, Nonempty (W i) ∧ (H i).IsStronglyConnected ∧ (H i).IsQuasiTransitive ∧
        Fintype.card (W i) < Fintype.card V) ∧
      Nonempty (D.Iso (T.subst H)) := by
  classical
  obtain ⟨hnt, hT, hC, ⟨φ⟩⟩ := hD.condensation_decomposition hns
  have : Finite D.SCC := Finite.of_surjective D.toSCC (toSCC_surjective D)
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  let n := Fintype.card D.SCC; let e : D.SCC ≃ Fin n := Fintype.equivFin D.SCC
  let T : Digraph (Fin n) := D.condensation.mapEquiv e
  let W : Fin n → Type u := fun i ↦ ↥(e.symm i).carrier
  let H : ∀ i, Digraph (W i) := fun i ↦ D.induce (e.symm i).carrier
  have hsub_iso : (D.condensation.subst (fun C : D.SCC ↦ D.induce C.carrier)).Iso (T.subst H) :=
    (isoMapEquiv D.condensation e).subst fun C ↦ induceIsoOfEq D (congrArg SCC.carrier
      ((Equiv.symm_apply_apply e C).symm.trans
        (congrArg e.symm (isoMapEquiv_apply D.condensation e C).symm)))
  refine ⟨n, W, fun i ↦ inferInstance, T, H, Fintype.one_lt_card_iff_nontrivial.mpr hnt,
    (isoMapEquiv D.condensation e).isTransitiveOriented_iff.mp hT, fun i ↦ ?_, ⟨φ.trans hsub_iso⟩⟩
  obtain ⟨hne, hsc, hqt⟩ := hC (e.symm i)
  obtain ⟨C', hneC'⟩ := exists_ne (e.symm i)
  obtain ⟨w, hw⟩ := SCC.carrier_nonempty C'
  exact ⟨hne, hsc, hqt, card_subtype_lt fun hw' ↦ hneC' (hw.symm.trans hw')⟩

end CondensationDecomposition

/-! ### 2. Non-Adjacency Complement Quotient and Strong Decomposition -/

section NonAdjQuotient
variable {V : Type*}

/-- In a quasi-transitive digraph `D`, any two non-adjacent distinct vertices `y, z` are
synchronous neighbors of every vertex `x` adjacent in `D` to both `y` and `z`. -/
theorem IsQuasiTransitive.areSyncNeighbors_of_compl_adj {D : Digraph V} (hD : D.IsQuasiTransitive)
    {x y z : V} (hyz : D.toSimpleGraphInclusiveᶜ.Adj y z)
    (hxy : D.toSimpleGraphInclusive.Adj x y) (hxz : D.toSimpleGraphInclusive.Adj x z) :
    D.AreSyncNeighbors x y z := by
  have hyz_ne : y ≠ z := hyz.ne
  have hyz_not : ¬ D.toSimpleGraphInclusive.Adj y z := (SimpleGraph.compl_adj ..).mp hyz |>.2
  have hyz1 : ¬ D.Adj y z :=
    fun h ↦ hyz_not ((Digraph.toSimpleGraphInclusive_adj D y z).mpr ⟨hyz_ne, .inl h⟩)
  have hyz2 : ¬ D.Adj z y :=
    fun h ↦ hyz_not ((Digraph.toSimpleGraphInclusive_adj D y z).mpr ⟨hyz_ne, .inr h⟩)
  obtain ⟨_, hxy_arc⟩ := (Digraph.toSimpleGraphInclusive_adj D x y).mp hxy
  obtain ⟨_, hxz_arc⟩ := (Digraph.toSimpleGraphInclusive_adj D x z).mp hxz
  rw [areSyncNeighbors_iff_adj]
  refine ⟨hxy_arc.symm, ⟨fun h ↦ ?_, fun h ↦ ?_⟩, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · by_contra hnot; rcases hD h (hxz_arc.resolve_right hnot) hyz_ne with h' | h'
    exacts [hyz1 h', hyz2 h']
  · by_contra hnot; rcases hD h (hxy_arc.resolve_right hnot) hyz_ne.symm with h' | h'
    exacts [hyz2 h', hyz1 h']
  · by_contra hnot; rcases hD (hxz_arc.resolve_left hnot) h hyz_ne.symm with h' | h'
    exacts [hyz2 h', hyz1 h']
  · by_contra hnot; rcases hD (hxy_arc.resolve_left hnot) h hyz_ne with h' | h'
    exacts [hyz1 h', hyz2 h']

/-- Every connected component of the non-adjacency graph `D.toSimpleGraphInclusiveᶜ` is a
module of a quasi-transitive digraph `D`. -/
theorem IsQuasiTransitive.isModule_compl_connectedComponent {D : Digraph V}
    (hD : D.IsQuasiTransitive) (K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent) :
    D.IsModule K.supp := by
  refine (isModule_iff_syncNeighbors K.nonempty_supp).mpr fun x hx ↦ .inr fun y₁ y₂ hy₁ hy₂ ↦ ?_
  have hadj_x : ∀ y ∈ K.supp, D.toSimpleGraphInclusive.Adj x y := fun y hy ↦ by
    have hne : x ≠ y := fun heq ↦ hx (heq ▸ hy)
    refine (Digraph.toSimpleGraphInclusive_adj D x y).mpr ⟨hne, ?_⟩
    by_contra hno
    exact hx ((SimpleGraph.ConnectedComponent.sound
      ((SimpleGraph.compl_adj ..).mpr ⟨hne, fun h ↦
        hno ((Digraph.toSimpleGraphInclusive_adj D x y).mp h).2⟩).reachable).trans hy)
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp (hy₁.trans hy₂.symm)
  suffices h : ∀ {a b : V} (p : D.toSimpleGraphInclusiveᶜ.Walk a b),
      a ∈ K.supp → D.AreSyncNeighbors x a b from h w hy₁
  intro a b p; induction p with
  | nil =>
    intro ha
    exact (areSyncNeighbors_iff_adj (v := x) (u := _) (w := _)).mpr
      ⟨((Digraph.toSimpleGraphInclusive_adj D x _).mp (hadj_x _ ha)).2.symm, .rfl, .rfl⟩
  | @cons a c b hac p ih =>
    intro ha
    have hc : c ∈ K.supp := (SimpleGraph.ConnectedComponent.sound hac.reachable).symm.trans ha
    exact (hD.areSyncNeighbors_of_compl_adj hac (hadj_x a ha) (hadj_x c hc)).trans (ih hc)

/-- Quotient digraph on the connected components of the non-adjacency simple graph
`D.toSimpleGraphInclusiveᶜ`, with an arc from `K₁` to `K₂` when `K₁ ≠ K₂` and some arc of `D`
runs from `K₁.supp` to `K₂.supp`. -/
@[expose] def nonAdjQuotient (D : Digraph V) :
    Digraph D.toSimpleGraphInclusiveᶜ.ConnectedComponent where
  Adj K₁ K₂ := K₁ ≠ K₂ ∧ ∃ u ∈ K₁.supp, ∃ v ∈ K₂.supp, D.Adj u v

/-- Definitional unfolding of `Digraph.nonAdjQuotient`. -/
lemma nonAdjQuotient_def (D : Digraph V) :
    D.nonAdjQuotient =
      ⟨fun K₁ K₂ ↦ K₁ ≠ K₂ ∧ ∃ u ∈ K₁.supp, ∃ v ∈ K₂.supp, D.Adj u v⟩ := rfl

/-- Adjacency characterization for `Digraph.nonAdjQuotient`. -/
@[grind =] theorem nonAdjQuotient_adj (D : Digraph V)
    (K₁ K₂ : D.toSimpleGraphInclusiveᶜ.ConnectedComponent) :
    D.nonAdjQuotient.Adj K₁ K₂ ↔ K₁ ≠ K₂ ∧ ∃ u ∈ K₁.supp, ∃ v ∈ K₂.supp, D.Adj u v := .rfl

/-- `D.nonAdjQuotient` is always loopless. -/
theorem isLoopless_nonAdjQuotient (D : Digraph V) : D.nonAdjQuotient.IsLoopless :=
  fun _ h ↦ h.1 rfl

/-- `D.nonAdjQuotient` is always semicomplete. -/
theorem isSemicomplete_nonAdjQuotient (D : Digraph V) : D.nonAdjQuotient.IsSemicomplete := by
  refine ⟨isLoopless_nonAdjQuotient D, fun K₁ K₂ hne ↦ ?_⟩
  obtain ⟨u, hu⟩ := K₁.nonempty_supp; obtain ⟨v, hv⟩ := K₂.nonempty_supp
  have huv_ne : u ≠ v := fun heq ↦ hne (hu.symm.trans (heq ▸ hv))
  have hno : ¬ D.toSimpleGraphInclusiveᶜ.Adj u v := fun hadj ↦
    hne (hu.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj.reachable).trans hv))
  rw [SimpleGraph.compl_adj, not_and, not_not] at hno
  rcases ((Digraph.toSimpleGraphInclusive_adj D u v).mp (hno huv_ne)).2 with huv | hvu
  exacts [.inl ⟨hne, u, hu, v, hv, huv⟩, .inr ⟨hne.symm, v, hv, u, hu, hvu⟩]

/-- In a quasi-transitive digraph `D`, adjacency between distinct components `K₁ ≠ K₂` in
`D.nonAdjQuotient` holds if and only if every vertex in `K₁.supp` has an arc to every vertex in
`K₂.supp`. -/
theorem IsQuasiTransitive.nonAdjQuotient_adj_iff_forall {D : Digraph V} (hD : D.IsQuasiTransitive)
    {K₁ K₂ : D.toSimpleGraphInclusiveᶜ.ConnectedComponent} (hne : K₁ ≠ K₂) :
    D.nonAdjQuotient.Adj K₁ K₂ ↔ ∀ u ∈ K₁.supp, ∀ v ∈ K₂.supp, D.Adj u v := by
  refine ⟨fun ⟨_, u₀, hu₀, v₀, hv₀, h0⟩ u hu v hv ↦ ?_, fun h ↦ ?_⟩
  · have hv₀_not : v₀ ∉ K₁.supp := fun hmem ↦ hne.symm (hv₀.symm.trans hmem)
    have hsync₁ : D.AreSyncNeighbors v₀ u₀ u :=
      ((hD.isModule_compl_connectedComponent K₁).syncNeighbors_or_not_adj hv₀_not).resolve_left
        (fun hno ↦ hno hu₀ ((Digraph.toSimpleGraphInclusive_adj D v₀ u₀).mpr
          ⟨fun h ↦ hv₀_not (h ▸ hu₀), .inr h0⟩)) hu₀ hu
    have huv₀ : D.Adj u v₀ :=
      ((areSyncNeighbors_iff_adj (v := v₀) (u := u₀) (w := u)).mp hsync₁).2.1.mp h0
    have hu_not : u ∉ K₂.supp := fun hmem ↦ hne (hu.symm.trans hmem)
    have hsync₂ : D.AreSyncNeighbors u v₀ v :=
      ((hD.isModule_compl_connectedComponent K₂).syncNeighbors_or_not_adj hu_not).resolve_left
        (fun hno ↦ hno hv₀ ((Digraph.toSimpleGraphInclusive_adj D u v₀).mpr
          ⟨fun h ↦ hu_not (h ▸ hv₀), .inl huv₀⟩)) hv₀ hv
    exact ((areSyncNeighbors_iff_adj (v := u) (u := v₀) (w := v)).mp hsync₂).2.2.mp huv₀
  · obtain ⟨u, hu⟩ := K₁.nonempty_supp; obtain ⟨v, hv⟩ := K₂.nonempty_supp
    exact ⟨hne, u, hu, v, hv, h u hu v hv⟩

/-- Canonical isomorphism between a quasi-transitive digraph `D` and the generalized substitution
of the component subdigraphs `D.induce K.supp` into `D.nonAdjQuotient`. -/
@[expose] noncomputable def IsQuasiTransitive.nonAdjQuotientSubstIso {D : Digraph V}
    (hD : D.IsQuasiTransitive) :
    D.Iso (D.nonAdjQuotient.subst
      (fun K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ↦ D.induce K.supp)) where
  toFun v := ⟨D.toSimpleGraphInclusiveᶜ.connectedComponentMk v, ⟨v, rfl⟩⟩
  invFun p := p.2.1
  left_inv _ := rfl
  right_inv := by rintro ⟨K, ⟨v, hv⟩⟩; have hv' : _ = K := hv; subst hv'; rfl
  map_rel_iff' := by
    intro u v
    by_cases hkk : D.toSimpleGraphInclusiveᶜ.connectedComponentMk u =
        D.toSimpleGraphInclusiveᶜ.connectedComponentMk v
    · have h : ∀ {K₁ K₂ : D.toSimpleGraphInclusiveᶜ.ConnectedComponent} (heq : K₁ = K₂)
          (a : K₁.supp) (b : K₂.supp),
          (D.nonAdjQuotient.subst
            (fun K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ↦ D.induce K.supp)).Adj
              ⟨K₁, a⟩ ⟨K₂, b⟩ ↔ D.Adj a.1 b.1 := by
        rintro K₁ _ rfl a b; simp
      exact h hkk ⟨u, rfl⟩ ⟨v, rfl⟩
    · change (D.nonAdjQuotient.subst
          (fun K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ↦ D.induce K.supp)).Adj
        ⟨D.toSimpleGraphInclusiveᶜ.connectedComponentMk u, ⟨u, rfl⟩⟩
        ⟨D.toSimpleGraphInclusiveᶜ.connectedComponentMk v, ⟨v, rfl⟩⟩ ↔ D.Adj u v
      rw [subst_adj_of_ne D.nonAdjQuotient _ hkk, hD.nonAdjQuotient_adj_iff_forall hkk]
      exact ⟨fun h ↦ h u rfl v rfl, fun huv u' hu' v' hv' ↦
        (hD.nonAdjQuotient_adj_iff_forall hkk).mp ⟨hkk, u, rfl, v, rfl, huv⟩ u' hu' v' hv'⟩

@[simp] theorem IsQuasiTransitive.nonAdjQuotientSubstIso_apply {D : Digraph V}
    (hD : D.IsQuasiTransitive) (v : V) :
    hD.nonAdjQuotientSubstIso v =
      ⟨D.toSimpleGraphInclusiveᶜ.connectedComponentMk v, ⟨v, rfl⟩⟩ := rfl

@[simp] theorem IsQuasiTransitive.nonAdjQuotientSubstIso_symm_apply {D : Digraph V}
    (hD : D.IsQuasiTransitive)
    (p : Σ K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent, K.supp) :
    hD.nonAdjQuotientSubstIso.symm p = p.2.1 := rfl

/-- In a quasi-transitive digraph `D`, if `K₁ ≠ K₂` are joined by a symmetric arc in
`D.nonAdjQuotient`, then `K₁.supp` has at most one vertex. -/
theorem IsQuasiTransitive.subsingleton_supp_of_nonAdjQuotient_symm {D : Digraph V}
    (hD : D.IsQuasiTransitive) {K₁ K₂ : D.toSimpleGraphInclusiveᶜ.ConnectedComponent}
    (hne : K₁ ≠ K₂) (h12 : D.nonAdjQuotient.Adj K₁ K₂) (h21 : D.nonAdjQuotient.Adj K₂ K₁) :
    Subsingleton K₁.supp := by
  refine ⟨fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩; by_contra huv_ne
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hu.trans hv.symm)
  cases p with
  | nil => exact huv_ne rfl
  | @cons _ u' _ huu' _ =>
    have hu' : u' ∈ K₁.supp := (SimpleGraph.ConnectedComponent.sound huu'.reachable).symm.trans hu
    obtain ⟨w, hw⟩ := K₂.nonempty_supp
    have huw : D.Adj u w := (hD.nonAdjQuotient_adj_iff_forall hne).mp h12 u hu w hw
    have hwu' : D.Adj w u' := (hD.nonAdjQuotient_adj_iff_forall hne.symm).mp h21 w hw u' hu'
    rw [SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive_adj] at huu'
    rcases hD huw hwu' huu'.1 with huu'' | huu''
    exacts [huu'.2 ⟨huu'.1, .inl huu''⟩, huu'.2 ⟨huu'.1, .inr huu''⟩]

private theorem compl_induce_set {V : Type*} (D : Digraph V) (S : Set V) :
    (D.induce S).toSimpleGraphInclusiveᶜ = D.toSimpleGraphInclusiveᶜ.induce S := by
  ext a b
  simp only [SimpleGraph.compl_adj, SimpleGraph.induce_adj, Digraph.toSimpleGraphInclusive_adj,
    induce_adj, ne_eq, Subtype.ext_iff]

private theorem connected_induce_compl_of_max_dist {W : Type*} [Finite W] [Nontrivial W]
    (G : SimpleGraph W) (hGconn : G.Connected) (r : W) :
    ∃ v : W, v ≠ r ∧ (G.induce ({v}ᶜ : Set W)).Connected := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ (G.dist r) Finset.univ_nonempty
  have hv_ne_r : v ≠ r := by
    obtain ⟨w, hwr⟩ := exists_ne r; intro heq
    have hpos : 0 < G.dist r w :=
      pos_iff_ne_zero.mpr ((hGconn.dist_eq_zero_iff).not.mpr hwr.symm)
    have hle := hv_max w (Finset.mem_univ w)
    rw [heq, SimpleGraph.dist_self] at hle; omega
  refine ⟨v, hv_ne_r, { preconnected := ?_, nonempty := ⟨⟨r, hv_ne_r.symm⟩⟩ }⟩
  have hr_reach :
      ∀ u : ({v}ᶜ : Set W), (G.induce ({v}ᶜ : Set W)).Reachable ⟨r, hv_ne_r.symm⟩ u := by
    intro u; obtain ⟨p, _⟩ := hGconn.exists_walk_length_eq_dist r u.1
    have hv_not : v ∉ p.support := fun hv_mem ↦ by
      have hlt := p.length_takeUntil_lt_length hv_mem (Ne.symm u.2)
      have hdist := G.dist_le (p.takeUntil v hv_mem)
      have hle := hv_max u.1 (Finset.mem_univ u.1); omega
    exact ⟨p.induce ({v}ᶜ : Set W) fun x hx heq ↦ hv_not (heq ▸ hx)⟩
  exact fun a b ↦ (hr_reach a).symm.trans (hr_reach b)

private theorem exists_adj_of_isSource_condensation_induce {W : Type*} {E : Digraph W}
    (hESC : E.IsStronglyConnected) (v : W) {S₀ : (E.induce ({v}ᶜ : Set W)).SCC}
    (hS₀ : (E.induce ({v}ᶜ : Set W)).condensation.IsSource S₀) :
    ∃ s₀ : ({v}ᶜ : Set W), s₀ ∈ SCC.carrier S₀ ∧ E.Adj v s₀.1 := by
  obtain ⟨w, hw⟩ := SCC.carrier_nonempty S₀
  obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hESC v w.1)
  suffices hwalk : ∀ b, TauCeti.ArrowWalk E.AdjHom v b → ∀ (hb : b ∈ ({v}ᶜ : Set W)),
      ⟨b, hb⟩ ∈ SCC.carrier S₀ → ∃ s₀ : ({v}ᶜ : Set W), s₀ ∈ SCC.carrier S₀ ∧ E.Adj v s₀.1 from
    hwalk w.1 p w.2 hw
  intro b p; induction p with
  | nil => intro hb _; exact (hb rfl).elim
  | @cons y b q e ih_p =>
    intro hb hb_car; by_cases hyv : y = v
    · exact ⟨⟨b, hb⟩, hb_car, hyv ▸ e.down⟩
    · by_cases hy_car : ⟨y, (hyv : y ∈ ({v}ᶜ : Set W))⟩ ∈ SCC.carrier S₀
      exacts [ih_p hyv hy_car, absurd ⟨fun heq ↦ hy_car heq, ⟨y, hyv⟩, ⟨b, hb⟩, rfl, hb_car,
        induce_adj.mpr e.down⟩ (hS₀ ((E.induce ({v}ᶜ : Set W)).toSCC ⟨y, hyv⟩))]

private theorem exists_adj_of_isSink_condensation_induce {W : Type*} {E : Digraph W}
    (hESC : E.IsStronglyConnected) (v : W) {S₁ : (E.induce ({v}ᶜ : Set W)).SCC}
    (hS₁ : (E.induce ({v}ᶜ : Set W)).condensation.IsSink S₁) :
    ∃ s₁ : ({v}ᶜ : Set W), s₁ ∈ SCC.carrier S₁ ∧ E.Adj s₁.1 v := by
  obtain ⟨w, hw⟩ := SCC.carrier_nonempty S₁
  obtain ⟨p⟩ :=
    nonempty_arrowWalk_iff_reflTransGen.mpr (reflTransGen_reverse_iff.mpr (hESC w.1 v))
  suffices hwalk : ∀ b, TauCeti.ArrowWalk E.reverse.AdjHom v b → ∀ (hb : b ∈ ({v}ᶜ : Set W)),
      ⟨b, hb⟩ ∈ SCC.carrier S₁ → ∃ s₁ : ({v}ᶜ : Set W), s₁ ∈ SCC.carrier S₁ ∧ E.Adj s₁.1 v from
    hwalk w.1 p w.2 hw
  intro b p; induction p with
  | nil => intro hb _; exact (hb rfl).elim
  | @cons y b q e ih_p =>
    intro hb hb_car; by_cases hyv : y = v
    · exact ⟨⟨b, hb⟩, hb_car, hyv ▸ e.down⟩
    · by_cases hy_car : ⟨y, (hyv : y ∈ ({v}ᶜ : Set W))⟩ ∈ SCC.carrier S₁
      exacts [ih_p hyv hy_car, absurd ⟨fun heq ↦ hy_car heq.symm, ⟨b, hb⟩, ⟨y, hyv⟩, hb_car, rfl,
        induce_adj.mpr e.down⟩ (hS₁ ((E.induce ({v}ᶜ : Set W)).toSCC ⟨y, hyv⟩))]

private theorem le_of_condensation_adj {W : Type*} {E : Digraph W} {C₁ C₂ : E.SCC}
    (h : E.condensation.Adj C₁ C₂) : C₁ ≤ C₂ := by
  obtain ⟨_, u, v, hu, hv, huv⟩ := (condensation_adj E C₁ C₂).mp h
  exact hu ▸ hv ▸ toSCC_le_of_adj huv

private theorem IsTrans.adj_of_transGen {W : Type*} {E : Digraph W} (htr : IsTrans W E.Adj)
    {a b : W} (h : TransGen E.Adj a b) : E.Adj a b := by
  induction h with
  | single h => exact h
  | tail _ h ih => exact htr.trans _ _ _ ih h

private theorem exists_isSink_ge_condensation {W : Type*} [Finite W] (E : Digraph W) (Y : E.SCC) :
    ∃ S₁ : E.SCC, Y ≤ S₁ ∧ E.condensation.IsSink S₁ := by
  let _ : Finite E.SCC := Finite.of_surjective E.toSCC (toSCC_surjective E)
  let U : Set E.SCC := {Z | Y ≤ Z}
  have : Nonempty U := ⟨⟨Y, (le_rfl : Y ≤ Y)⟩⟩
  obtain ⟨⟨S₁, hS₁_mem⟩, hS₁_sink⟩ := (E.isAcyclic_condensation.induce U).exists_isSink
  exact ⟨S₁, hS₁_mem, fun Z hSZ ↦
    hS₁_sink ⟨Z, hS₁_mem.trans (le_of_condensation_adj hSZ)⟩ (induce_adj.mpr hSZ)⟩

private theorem exists_isSource_le_condensation {W : Type*} [Finite W] (E : Digraph W) (X : E.SCC) :
    ∃ S₀ : E.SCC, S₀ ≤ X ∧ E.condensation.IsSource S₀ := by
  let _ : Finite E.SCC := Finite.of_surjective E.toSCC (toSCC_surjective E)
  let L : Set E.SCC := {Z | Z ≤ X}
  have : Nonempty L := ⟨⟨X, (le_rfl : X ≤ X)⟩⟩
  obtain ⟨⟨S₀, hS₀_mem⟩, hS₀_src⟩ := (E.isAcyclic_condensation.induce L).exists_isSource
  exact ⟨S₀, hS₀_mem, fun Z hZS ↦
    hS₀_src ⟨Z, (le_of_condensation_adj hZS).trans hS₀_mem⟩ (induce_adj.mpr hZS)⟩

private theorem not_isSource_and_isSink_condensation_induce {W : Type*} [Finite W]
    {E : Digraph W} (hE : E.IsQuasiTransitive) (hESC : E.IsStronglyConnected) (v : W)
    (hnt : Nontrivial (E.induce ({v}ᶜ : Set W)).SCC) (C : (E.induce ({v}ᶜ : Set W)).SCC) :
    ¬ ((E.induce ({v}ᶜ : Set W)).condensation.IsSource C ∧
      (E.induce ({v}ᶜ : Set W)).condensation.IsSink C) := by
  rintro ⟨hCs, hCk⟩
  let E' := E.induce ({v}ᶜ : Set W)
  obtain ⟨C', hneC'⟩ := exists_ne C
  obtain ⟨S₁, hS₁_mem, hS₁⟩ := exists_isSink_ge_condensation E' C'
  have hne_S₁C : S₁ ≠ C := by
    rintro rfl
    obtain ⟨Z, _, hZS⟩ := TransGen.tail'_iff.mp
      (transGen_condensation_iff_lt.mpr (lt_of_le_of_ne hS₁_mem hneC'))
    exact hCs Z hZS
  obtain ⟨s₀, hs₀, hvs₀⟩ := exists_adj_of_isSource_condensation_induce hESC v hCs
  obtain ⟨s₁, hs₁, hs₁v⟩ := exists_adj_of_isSink_condensation_induce hESC v hS₁
  have hs_ne : s₁.1 ≠ s₀.1 := fun heq ↦ hne_S₁C (hs₁.symm.trans (Subtype.ext heq ▸ hs₀))
  rcases hE hs₁v hvs₀ hs_ne with h10 | h01
  · exact hCs S₁ ((condensation_adj E' S₁ C).mpr ⟨hne_S₁C, s₁, s₀, hs₁, hs₀, induce_adj.mpr h10⟩)
  · exact hCk S₁
      ((condensation_adj E' C S₁).mpr ⟨hne_S₁C.symm, s₀, s₁, hs₀, hs₁, induce_adj.mpr h01⟩)

private theorem adj_toSimpleGraphInclusive_compl_singleton_of_non_strong {W : Type*} [Finite W]
    {E : Digraph W} (hE : E.IsQuasiTransitive) (hESC : E.IsStronglyConnected) (v : W)
    (hns : ¬ (E.induce ({v}ᶜ : Set W)).IsStronglyConnected) (y : ({v}ᶜ : Set W)) :
    E.toSimpleGraphInclusive.Adj v y.1 := by
  let E' := E.induce ({v}ᶜ : Set W); let T' := E'.condensation
  obtain ⟨hnt_scc, hT', _, _⟩ := (hE.induce ({v}ᶜ : Set W)).condensation_decomposition hns
  let C := E'.toSCC y
  have hy_ne : v ≠ y.1 := fun heq ↦ y.2 (heq ▸ Set.mem_singleton v)
  by_cases hCs : T'.IsSource C
  · have hnot_sink : ¬ T'.IsSink C :=
      fun hCk ↦ not_isSource_and_isSink_condensation_induce hE hESC v hnt_scc C ⟨hCs, hCk⟩
    rw [isSink_iff] at hnot_sink; push Not at hnot_sink
    obtain ⟨Y, hCY⟩ := hnot_sink
    obtain ⟨S₁, hS₁_mem, hS₁⟩ := exists_isSink_ge_condensation E' Y
    have hCS₁_tr : TransGen T'.Adj C S₁ := by
      rcases eq_or_lt_of_le hS₁_mem with rfl | hlt
      exacts [.single hCY, (TransGen.single hCY).trans (transGen_condensation_iff_lt.mpr hlt)]
    obtain ⟨s₁, hs₁, hs₁v⟩ := exists_adj_of_isSink_condensation_induce hESC v hS₁
    exact (hE.toSimpleGraphInclusive_adj_of_two_step
      (induce_adj.mp ((hE.induce ({v}ᶜ : Set W)).adj_of_condensation_adj
        (IsTrans.adj_of_transGen hT'.2 hCS₁_tr) rfl hs₁)) hs₁v hy_ne.symm).symm
  · rw [isSource_iff] at hCs; push Not at hCs
    obtain ⟨X, hXC⟩ := hCs
    obtain ⟨S₀, hS₀_mem, hS₀⟩ := exists_isSource_le_condensation E' X
    have hS₀C_tr : TransGen T'.Adj S₀ C := by
      rcases eq_or_lt_of_le hS₀_mem with rfl | hlt
      exacts [.single hXC, (transGen_condensation_iff_lt.mpr hlt).tail hXC]
    obtain ⟨s₀, hs₀, hvs₀⟩ := exists_adj_of_isSource_condensation_induce hESC v hS₀
    exact hE.toSimpleGraphInclusive_adj_of_two_step hvs₀
      (induce_adj.mp ((hE.induce ({v}ᶜ : Set W)).adj_of_condensation_adj
        (IsTrans.adj_of_transGen hT'.2 hS₀C_tr) hs₀ rfl)) hy_ne

/-- Every finite nontrivial strongly connected quasi-transitive digraph has a disconnected
non-adjacency complement graph `D.toSimpleGraphInclusiveᶜ`. -/
theorem IsQuasiTransitive.not_connected_compl_of_isStronglyConnected.{u} {V : Type u} [Finite V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsQuasiTransitive) (hSC : D.IsStronglyConnected) :
    ¬ D.toSimpleGraphInclusiveᶜ.Connected := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  suffices h : ∀ n : ℕ, ∀ {W : Type u} [Fintype W], Fintype.card W = n → Nontrivial W →
      ∀ E : Digraph W, E.IsQuasiTransitive → E.IsStronglyConnected →
        ¬ E.toSimpleGraphInclusiveᶜ.Connected from
    h (Fintype.card V) rfl ‹Nontrivial V› D hD hSC
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ hcard hnt E hE hESC hGconn
    have h2le : 2 ≤ n := hcard ▸ Fintype.one_lt_card_iff_nontrivial.mpr hnt
    by_cases hn2 : n = 2
    · obtain ⟨a, b, hab⟩ := exists_pair_ne W
      have hab_all : ∀ x : W, x = a ∨ x = b := fun x ↦ by
        by_contra hnot; push Not at hnot
        have hle := Finset.card_le_univ ({a, b, x} : Finset W)
        rw [Finset.card_insert_of_notMem (by simp [hab, hnot.1.symm]),
          Finset.card_insert_of_notMem (by simp [hnot.2.symm]),
          Finset.card_singleton, hcard, hn2] at hle; omega
      obtain ⟨p⟩ := hGconn.preconnected a b
      have hGadj : E.toSimpleGraphInclusiveᶜ.Adj a b := by
        cases p with
        | nil => exact (hab rfl).elim
        | @cons _ y _ hay _ =>
          rcases hab_all y with rfl | rfl
          exacts [(hay.ne rfl).elim, hay]
      rw [SimpleGraph.compl_adj, Digraph.toSimpleGraphInclusive_adj] at hGadj
      have hreach : ∀ x : W, ReflTransGen E.Adj a x → x = a := fun x hax ↦ by
        induction hax with
        | refl => rfl
        | @tail c d _ hcd ih_x =>
          subst ih_x; rcases hab_all d with rfl | rfl
          exacts [rfl, (hGadj.2 ⟨hab, .inl hcd⟩).elim]
      exact hab (hreach b (hESC a b)).symm
    obtain ⟨r⟩ := ‹Nontrivial W›.to_nonempty
    obtain ⟨v, _, hG'conn⟩ := connected_induce_compl_of_max_dist E.toSimpleGraphInclusiveᶜ hGconn r
    have hcard_S : Fintype.card ({v}ᶜ : Set W) = n - 1 := by
      change Fintype.card { x : W // ¬ x = v } = n - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
    have hnt_S : Nontrivial ({v}ᶜ : Set W) := by
      rw [← Fintype.one_lt_card_iff_nontrivial, hcard_S]; omega
    have hE'ns : ¬ (E.induce ({v}ᶜ : Set W)).IsStronglyConnected :=
      fun hsc' ↦ ih (n - 1) (by omega) hcard_S hnt_S (E.induce ({v}ᶜ : Set W))
        (hE.induce ({v}ᶜ : Set W)) hsc' ((compl_induce_set E ({v}ᶜ : Set W)).symm ▸ hG'conn)
    obtain ⟨w, hw_ne⟩ := exists_ne v
    obtain ⟨pw⟩ := hGconn.preconnected v w
    cases pw with
    | nil => exact (hw_ne rfl).elim
    | @cons _ y _ hvy _ =>
      have hbad := adj_toSimpleGraphInclusive_compl_singleton_of_non_strong hE hESC v hE'ns
        ⟨y, hvy.ne.symm⟩
      rw [SimpleGraph.compl_adj] at hvy; exact hvy.2 hbad

private theorem isStronglyConnected_of_iso {V W : Type*} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (hD : D.IsStronglyConnected) : E.IsStronglyConnected := by
  intro x y
  suffices h : ∀ z, ReflTransGen D.Adj (φ.symm x) z → ReflTransGen E.Adj x (φ z) by
    simpa only [RelIso.apply_symm_apply] using h (φ.symm y) (hD (φ.symm x) (φ.symm y))
  intro z hz; induction hz with
  | refl => rw [RelIso.apply_symm_apply]
  | tail _ h ih => exact ih.tail (φ.map_rel_iff.mpr h)

/-- Full Bang–Jensen–Huang decomposition for finite strongly connected quasi-transitive digraphs:
`D` decomposes canonically as `D.nonAdjQuotient.subst (fun K ↦ D.induce K.supp)` where
`D.nonAdjQuotient` is loopless, strongly connected, and semicomplete, each fiber is nonempty,
quasi-transitive, and either a single vertex or non-strong, symmetric quotient arcs force
single-vertex fibers, and when `Nontrivial V` the quotient has at least two components. -/
theorem IsQuasiTransitive.nonAdjQuotient_decomposition_of_isStronglyConnected [Finite V]
    {D : Digraph V} (hD : D.IsQuasiTransitive) (hSC : D.IsStronglyConnected) :
    D.nonAdjQuotient.IsLoopless ∧ D.nonAdjQuotient.IsStronglyConnected ∧
      D.nonAdjQuotient.IsSemicomplete ∧
      (∀ K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent, Nonempty K.supp ∧
        (D.induce K.supp).IsQuasiTransitive ∧
        (Subsingleton K.supp ∨ ¬ (D.induce K.supp).IsStronglyConnected)) ∧
      (∀ K₁ K₂ : D.toSimpleGraphInclusiveᶜ.ConnectedComponent, K₁ ≠ K₂ →
        D.nonAdjQuotient.Adj K₁ K₂ → D.nonAdjQuotient.Adj K₂ K₁ → Subsingleton K₁.supp) ∧
      Nonempty (D.Iso (D.nonAdjQuotient.subst
        (fun K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ↦ D.induce K.supp))) ∧
      (Nontrivial V → Nontrivial D.toSimpleGraphInclusiveᶜ.ConnectedComponent) := by
  have hQ_sc : D.nonAdjQuotient.IsStronglyConnected := by
    let _ : ∀ K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent, Nonempty K.supp :=
      fun K ↦ K.nonempty_supp.to_subtype
    exact IsStronglyConnected.of_subst (isStronglyConnected_of_iso hD.nonAdjQuotientSubstIso hSC)
  refine ⟨isLoopless_nonAdjQuotient D, hQ_sc, isSemicomplete_nonAdjQuotient D, fun K ↦ ?_,
    fun K₁ K₂ hne h12 h21 ↦ hD.subsingleton_supp_of_nonAdjQuotient_symm hne h12 h21,
    ⟨hD.nonAdjQuotientSubstIso⟩, fun hntV ↦ ?_⟩
  · refine ⟨K.nonempty_supp.to_subtype, hD.induce K.supp, ?_⟩
    by_cases hss : Subsingleton K.supp
    · exact .inl hss
    · refine .inr fun hKsc ↦ ?_
      have hntK : Nontrivial K.supp := not_subsingleton_iff_nontrivial.mp hss
      have hKconn : (D.induce K.supp).toSimpleGraphInclusiveᶜ.Connected := by
        rw [compl_induce_set]; exact K.connected_toSimpleGraph
      exact (hD.induce K.supp).not_connected_compl_of_isStronglyConnected hKsc hKconn
  · by_contra hss; rw [not_nontrivial_iff_subsingleton] at hss
    obtain ⟨v₀⟩ := hntV.to_nonempty
    exact hD.not_connected_compl_of_isStronglyConnected hSC
      { preconnected := fun a b ↦ SimpleGraph.ConnectedComponent.eq.mp (Subsingleton.elim _ _)
        nonempty := ⟨v₀⟩ }

/-- Finite `Fin n`-indexed Bang–Jensen–Huang decomposition for strongly connected quasi-transitive
digraphs: `D ≅ S[H₀, ..., H_{n-1}]` where `S` is strong semicomplete loopless, each `H i` is
nonempty, quasi-transitive, and either a single vertex or non-strong (and strictly smaller when
`Nontrivial V`), and any symmetric arc of `S` has single-vertex fibers. -/
theorem IsQuasiTransitive.exists_subst_of_isStronglyConnected.{u} {V : Type u} [Fintype V]
    [Nontrivial V] {D : Digraph V} (hD : D.IsQuasiTransitive) (hSC : D.IsStronglyConnected) :
    ∃ (n : ℕ) (W : Fin n → Type u) (_ : ∀ i, Fintype (W i)) (S : Digraph (Fin n))
      (H : ∀ i, Digraph (W i)),
      2 ≤ n ∧ S.IsLoopless ∧ S.IsStronglyConnected ∧ S.IsSemicomplete ∧
      (∀ i, Nonempty (W i) ∧ (H i).IsQuasiTransitive ∧
        (Subsingleton (W i) ∨ ¬ (H i).IsStronglyConnected) ∧ Fintype.card (W i) < Fintype.card V) ∧
      (∀ i j, i ≠ j → S.Adj i j → S.Adj j i → Subsingleton (W i)) ∧
      Nonempty (D.Iso (S.subst H)) := by
  classical
  obtain ⟨hSl, hSsc, hSsem, hK, hsymm, ⟨φ⟩, hnt_comp⟩ :=
    hD.nonAdjQuotient_decomposition_of_isStronglyConnected hSC
  have : Finite D.toSimpleGraphInclusiveᶜ.ConnectedComponent :=
    Finite.of_surjective _ Quot.mk_surjective
  let _ : Fintype D.toSimpleGraphInclusiveᶜ.ConnectedComponent := Fintype.ofFinite _
  let n := Fintype.card D.toSimpleGraphInclusiveᶜ.ConnectedComponent
  let e : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ≃ Fin n := Fintype.equivFin _
  let S := D.nonAdjQuotient.mapEquiv e; let hS_iso := isoMapEquiv D.nonAdjQuotient e
  let W : Fin n → Type u := fun i ↦ ↥(e.symm i).supp
  let H : ∀ i, Digraph (W i) := fun i ↦ D.induce (e.symm i).supp
  have hsub_iso : (D.nonAdjQuotient.subst
      (fun K : D.toSimpleGraphInclusiveᶜ.ConnectedComponent ↦ D.induce K.supp)).Iso (S.subst H) :=
    hS_iso.subst fun K ↦ induceIsoOfEq D (congrArg SimpleGraph.ConnectedComponent.supp
      ((Equiv.symm_apply_apply e K).symm.trans
        (congrArg e.symm (isoMapEquiv_apply D.nonAdjQuotient e K).symm)))
  have hnt_cc := hnt_comp inferInstance
  let _ : Nontrivial D.toSimpleGraphInclusiveᶜ.ConnectedComponent := hnt_cc
  refine ⟨n, W, fun i ↦ inferInstance, S, H,
    Fintype.one_lt_card_iff_nontrivial.mpr hnt_cc,
    hS_iso.isLoopless_iff.mp hSl, isStronglyConnected_mapEquiv_iff.mpr hSsc,
    hS_iso.isSemicomplete_iff.mp hSsem, fun i ↦ ?_, fun i j hij h1 h2' ↦ ?_, ⟨φ.trans hsub_iso⟩⟩
  · obtain ⟨hne, hqt, hss⟩ := hK (e.symm i); obtain ⟨K', hneK'⟩ := exists_ne (e.symm i)
    obtain ⟨w, hw⟩ := K'.nonempty_supp
    exact ⟨hne, hqt, hss, card_subtype_lt fun hw' ↦ hneK' (hw.symm.trans hw')⟩
  · exact hsymm (e.symm i) (e.symm j) (e.symm.injective.ne hij)
      ((mapEquiv_adj _ _ _ _).mp h1) ((mapEquiv_adj _ _ _ _).mp h2')

end NonAdjQuotient

end Digraph
