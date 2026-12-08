module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import TauCeti.AlgebraicTopology.SimplicialComplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.LinkStar
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Join.Basic

/-!
# Higher Independence Complexes of Graphs

This module develops the general theory of $r$-independence simplicial complexes
$\mathrm{Ind}_r(G)$ of simple graphs $G = (V, E(G))$ (also known as $r$-component
independence complexes), together with open and closed neighborhoods of vertex sets,
$t$-path-free complexes, simplicial-complex operation identities under graph operations, and
finite connected induced-subgraph extension.

For an integer $r \ge 0$, a subset $S \subseteq V$ is *$r$-independent* in $G$ if every
connected component of the induced subgraph $G[S]$ has cardinality at most $r$. The nonempty
finite $r$-independent subsets of $V$ form a pre-abstract simplicial complex
`SimpleGraph.rIndepComplex G r`, which upgrades to an `AbstractSimplicialComplex V`
(`SimpleGraph.rIndepAbstractComplex G hr`) whenever $r \ge 1$. For $r = 1$, this recovers the
classical independence complex of $G$, while for $r = 2$ it coincides with the $3$-path-free
complex (`SimpleGraph.pathFreeComplex G 3`).

## Main declarations

- `SimpleGraph.setOpenNeighborhood`, `SimpleGraph.setClosedNeighborhood`: open and closed
  neighborhoods of a vertex set $S \subseteq V$, with membership characterizations
  `SimpleGraph.mem_setOpenNeighborhood_iff`, `SimpleGraph.mem_setClosedNeighborhood_iff`, and
  `SimpleGraph.mem_setClosedNeighborhood_iff_eq_or_adj`.
- `SimpleGraph.IsRIndependent`, `SimpleGraph.rIndepComplex`,
  `SimpleGraph.rIndepAbstractComplex`: $r$-independent vertex sets and $r$-independence
  simplicial complexes, with monotonicity (`SimpleGraph.IsRIndependent.mono`,
  `SimpleGraph.rIndepComplex_mono`, `SimpleGraph.rIndepComplex_anti_graph`), base cases
  (`SimpleGraph.rIndepComplex_zero_eq_bot`, `SimpleGraph.rIndepComplex_one_eq_indepComplex`,
  `SimpleGraph.rIndepComplex_eq_simplex_univ_of_card_le`).
- `SimpleGraph.rIndepComplex_map_of_iso`, `SimpleGraph.rIndepComplex_sum`,
  `SimpleGraph.deletion_rIndepComplex_singleton`,
  `SimpleGraph.link_rIndepComplex_of_connected`: isomorphism equivariance, join decomposition for
  disjoint graph sums $G_1 \oplus G_2$, vertex deletion $\mathrm{del}_{\mathrm{Ind}_r(G)}(\{v\})
  \cong \mathrm{Ind}_r(G - v)$, and link decomposition
  $\mathrm{lk}_{\mathrm{Ind}_r(G)}(A) \cong \mathrm{Ind}_r(G - N_G[A])$ for a connected
  $r$-vertex face $A$.
- `SimpleGraph.Connected.exists_connected_finset_card_eq`: every vertex of a finite connected
  graph extends to a connected induced subgraph of any prescribed cardinality $1 \le k \le |V|$.
- `SimpleGraph.IsPathFree`, `SimpleGraph.pathFreeComplex`,
  `SimpleGraph.pathFreeComplex_three_eq_rIndepComplex_two`: $t$-path-free complexes and the
  identification $\mathrm{PF}_3(G) = \mathrm{Ind}_2(G)$.
- `SimpleGraph.rIndepComplex_pathGraph_three_three`,
  `SimpleGraph.rIndepComplex_pathGraph_three_two`,
  `SimpleGraph.rIndepComplex_pathGraph_three_two_ne_simplex_univ`,
  `SimpleGraph.rIndepComplex_pathGraph_three_one_ne_two`: concrete witnesses on the $3$-vertex
  path graph.
-/

@[expose] public section

namespace SimpleGraph

section Neighborhoods

variable {V : Type*}

/-- The open neighborhood `N_G(S)` of a vertex set `S`, consisting of all vertices outside `S`
that are adjacent in `G` to at least one vertex of `S`. -/
def setOpenNeighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  {v ∈ Sᶜ | ∃ u ∈ S, G.Adj u v}

/-- The closed neighborhood `N_G[S] = S ∪ N_G(S)` of a vertex set `S`. -/
def setClosedNeighborhood (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ G.setOpenNeighborhood S

theorem setOpenNeighborhood_def (G : SimpleGraph V) (S : Set V) :
    G.setOpenNeighborhood S = {v ∈ Sᶜ | ∃ u ∈ S, G.Adj u v} :=
  rfl

theorem setClosedNeighborhood_def (G : SimpleGraph V) (S : Set V) :
    G.setClosedNeighborhood S = S ∪ G.setOpenNeighborhood S :=
  rfl

@[simp, grind =]
theorem mem_setOpenNeighborhood_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.setOpenNeighborhood S ↔ v ∉ S ∧ ∃ u ∈ S, G.Adj u v :=
  Iff.rfl

@[simp, grind =]
theorem mem_setClosedNeighborhood_iff {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.setClosedNeighborhood S ↔ v ∈ S ∨ v ∈ G.setOpenNeighborhood S :=
  Iff.rfl

/-- Every vertex set is contained in its closed neighborhood. -/
theorem subset_setClosedNeighborhood (G : SimpleGraph V) (S : Set V) :
    S ⊆ G.setClosedNeighborhood S :=
  Set.subset_union_left

/-- A vertex lies in `G.setClosedNeighborhood S` if and only if it belongs to `S` or is adjacent
in `G` to some vertex of `S`. -/
theorem mem_setClosedNeighborhood_iff_eq_or_adj {G : SimpleGraph V} {S : Set V} {v : V} :
    v ∈ G.setClosedNeighborhood S ↔ v ∈ S ∨ ∃ u ∈ S, G.Adj u v := by
  simp only [mem_setClosedNeighborhood_iff, mem_setOpenNeighborhood_iff]
  by_cases hv : v ∈ S <;> simp [hv]

@[simp]
theorem setOpenNeighborhood_empty (G : SimpleGraph V) :
    G.setOpenNeighborhood ∅ = ∅ := by
  ext v
  simp

@[simp]
theorem setClosedNeighborhood_empty (G : SimpleGraph V) :
    G.setClosedNeighborhood ∅ = ∅ := by
  simp [setClosedNeighborhood_def]

@[simp]
theorem setOpenNeighborhood_singleton (G : SimpleGraph V) (v : V) :
    G.setOpenNeighborhood {v} = G.neighborSet v := by
  ext w
  simp only [mem_setOpenNeighborhood_iff, Set.mem_singleton_iff, exists_eq_left, mem_neighborSet]
  exact ⟨And.right, fun h => ⟨h.ne', h⟩⟩

theorem mem_setClosedNeighborhood_singleton_iff {G : SimpleGraph V} {v w : V} :
    w ∈ G.setClosedNeighborhood {v} ↔ w = v ∨ G.Adj v w := by
  simp

end Neighborhoods

section RIndependence

variable {V W : Type*}

/-- A vertex set `S` is `r`-independent in `G` if every connected component of the induced
subgraph `G[S]` has cardinality at most `r` (in particular, is finite). -/
def IsRIndependent (G : SimpleGraph V) (r : ℕ) (S : Set V) : Prop :=
  ∀ c : (G.induce S).ConnectedComponent, c.supp.encard ≤ r

theorem isRIndependent_def (G : SimpleGraph V) (r : ℕ) (S : Set V) :
    G.IsRIndependent r S ↔ ∀ c : (G.induce S).ConnectedComponent, c.supp.encard ≤ r :=
  Iff.rfl

theorem isRIndependent_iff {G : SimpleGraph V} {r : ℕ} {S : Set V} :
    G.IsRIndependent r S ↔
      ∀ v : S, ((G.induce S).connectedComponentMk v).supp.encard ≤ r :=
  ConnectedComponent.forall

/-- Passing to a subset preserves `r`-independence. -/
theorem IsRIndependent.mono {G : SimpleGraph V} {r : ℕ} {S' S : Set V}
    (hsub : S' ⊆ S) (h : G.IsRIndependent r S) : G.IsRIndependent r S' := by
  refine isRIndependent_iff.mpr fun v' => ?_
  let c' := (G.induce S').connectedComponentMk v'
  let v : S := ⟨v'.1, hsub v'.2⟩
  let c := (G.induce S).connectedComponentMk v
  have himg : Subtype.val '' c'.supp ⊆ Subtype.val '' c.supp := by
    rintro _ ⟨x', hx', rfl⟩
    refine ⟨⟨x'.1, hsub x'.2⟩, ?_, rfl⟩
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx' ⊢
    exact hx'.map (G.induceHomOfLE hsub).toHom
  calc
    c'.supp.encard = (Subtype.val '' c'.supp).encard :=
      (Subtype.val_injective.encard_image c'.supp).symm
    _ ≤ (Subtype.val '' c.supp).encard := Set.encard_le_encard himg
    _ = c.supp.encard := Subtype.val_injective.encard_image c.supp
    _ ≤ r := h c

/-- Monotonicity of `IsRIndependent` in the component-size bound `r`. -/
theorem IsRIndependent.mono_right {G : SimpleGraph V} {r₁ r₂ : ℕ} {S : Set V}
    (hr : r₁ ≤ r₂) (h : G.IsRIndependent r₁ S) : G.IsRIndependent r₂ S :=
  fun c => (h c).trans (Nat.cast_le.mpr hr)

/-- Antitonicity of `IsRIndependent` in the graph `G`. -/
theorem IsRIndependent.anti_graph {G₁ G₂ : SimpleGraph V} {r : ℕ} {S : Set V}
    (hle : G₁ ≤ G₂) (h : G₂.IsRIndependent r S) : G₁.IsRIndependent r S := by
  refine isRIndependent_iff.mpr fun v => ?_
  have hsub : ((G₁.induce S).connectedComponentMk v).supp ⊆
      ((G₂.induce S).connectedComponentMk v).supp := by
    intro x hx
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hx ⊢
    exact hx.mono fun a b hab => hle hab
  exact (Set.encard_le_encard hsub).trans (h _)

/-- The empty vertex set is `r`-independent for every `r : ℕ`. -/
theorem isRIndependent_empty (G : SimpleGraph V) (r : ℕ) : G.IsRIndependent r ∅ :=
  fun c => False.elim (IsEmpty.false c)

/-- Every singleton vertex set is `r`-independent whenever `1 ≤ r`. -/
theorem isRIndependent_singleton (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) (v : V) :
    G.IsRIndependent r {v} := by
  intro c
  have hle : c.supp.encard ≤ 1 := Set.encard_le_one_iff.mpr fun a b _ _ =>
    Subtype.ext ((Set.mem_singleton_iff.mp a.2).trans (Set.mem_singleton_iff.mp b.2).symm)
  exact hle.trans (by exact_mod_cast hr)

/-- Any finite vertex set of cardinality at most `r` is `r`-independent. -/
theorem isRIndependent_of_ncard_le {G : SimpleGraph V} {r : ℕ} {S : Set V}
    (hfin : S.Finite) (hcard : S.ncard ≤ r) : G.IsRIndependent r S := by
  intro c
  calc
    c.supp.encard = (Subtype.val '' c.supp).encard :=
      (Subtype.val_injective.encard_image c.supp).symm
    _ ≤ S.encard := Set.encard_le_encard (Set.image_subset_iff.mpr fun x _ => x.2)
    _ = S.ncard := hfin.cast_ncard_eq.symm
    _ ≤ r := Nat.cast_le.mpr hcard

/-- A vertex set is `0`-independent if and only if it is empty. -/
theorem isRIndependent_zero_iff {G : SimpleGraph V} {S : Set V} :
    G.IsRIndependent 0 S ↔ S = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h0 := h ((G.induce S).connectedComponentMk ⟨v, hv⟩)
    rw [Nat.cast_zero, nonpos_iff_eq_zero, Set.encard_eq_zero] at h0
    have hmem : (⟨v, hv⟩ : S) ∈ ((G.induce S).connectedComponentMk ⟨v, hv⟩).supp :=
      ConnectedComponent.connectedComponentMk_mem
    rw [h0] at hmem
    exact hmem
  · rintro rfl
    exact G.isRIndependent_empty 0

/-- `1`-independence coincides with the standard independent-set condition. -/
theorem isRIndependent_one_iff_isIndepSet {G : SimpleGraph V} {S : Set V} :
    G.IsRIndependent 1 S ↔ G.IsIndepSet S := by
  constructor
  · intro h u hu v hv huv hadj
    let u' : S := ⟨u, hu⟩
    let v' : S := ⟨v, hv⟩
    let c := (G.induce S).connectedComponentMk u'
    have hu'c : u' ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    have hv'c : v' ∈ c.supp := c.mem_supp_of_adj_mem_supp hu'c hadj
    have hne : u' ≠ v' := fun hEq => huv (congrArg Subtype.val hEq)
    have hsub : ({u', v'} : Set S) ⊆ c.supp := Set.pair_subset hu'c hv'c
    have hle : (2 : ℕ∞) ≤ 1 := calc
      (2 : ℕ∞) = ({u', v'} : Set S).encard := (Set.encard_pair hne).symm
      _ ≤ c.supp.encard := Set.encard_le_encard hsub
      _ ≤ (1 : ℕ) := h c
    exact (by decide : ¬ (2 : ℕ∞) ≤ 1) hle
  · intro hind
    refine isRIndependent_iff.mpr fun v => ?_
    refine Set.encard_le_one_iff.mpr fun a b ha hb => ?_
    have hadj_bot : ∀ x y : S, ¬ (G.induce S).Adj x y := fun x y hadj =>
      hind x.2 y.2 (fun hEq => (G.induce S).ne_of_adj hadj (Subtype.ext hEq)) hadj
    have ha_eq : a = v := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at ha
      obtain ⟨p⟩ := ha
      cases p with
      | nil => rfl
      | @cons _ w _ h _ => exact False.elim (hadj_bot a w h)
    have hb_eq : b = v := by
      rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] at hb
      obtain ⟨p⟩ := hb
      cases p with
      | nil => rfl
      | @cons _ w _ h _ => exact False.elim (hadj_bot b w h)
    exact ha_eq.trans hb_eq.symm

/-- The `r`-independence pre-abstract simplicial complex of `G`: its faces are the nonempty
finite subsets `σ` of `V` whose induced subgraph `G[σ]` has all connected components of
cardinality at most `r`. -/
def rIndepComplex (G : SimpleGraph V) (r : ℕ) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ G.IsRIndependent r (σ : Set V)}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hind⟩
    refine ⟨hne, fun {τ} hτσ hτ => ?_⟩
    exact ⟨hτ, hind.mono (Finset.coe_subset.mpr hτσ)⟩

theorem rIndepComplex_def (G : SimpleGraph V) (r : ℕ) :
    (G.rIndepComplex r).faces = {σ : Finset V | σ.Nonempty ∧ G.IsRIndependent r (σ : Set V)} :=
  rfl

@[simp, grind =]
theorem mem_rIndepComplex_iff {G : SimpleGraph V} {r : ℕ} {σ : Finset V} :
    σ ∈ G.rIndepComplex r ↔ σ.Nonempty ∧ G.IsRIndependent r (σ : Set V) :=
  Iff.rfl

/-- For `r ≥ 1`, every singleton is `r`-independent, so `G.rIndepComplex r` upgrades to an
`AbstractSimplicialComplex V`. -/
def rIndepAbstractComplex (G : SimpleGraph V) {r : ℕ} (hr : 1 ≤ r) :
    AbstractSimplicialComplex V :=
  (G.rIndepComplex r).toAbstractSimplicialComplex V fun v =>
    ⟨Finset.singleton_nonempty v, by simpa using G.isRIndependent_singleton hr v⟩

@[simp]
theorem toPreAbstractSimplicialComplex_rIndepAbstractComplex (G : SimpleGraph V) {r : ℕ}
    (hr : 1 ≤ r) :
    (G.rIndepAbstractComplex hr).toPreAbstractSimplicialComplex = G.rIndepComplex r :=
  rfl

@[simp, grind =]
theorem mem_rIndepAbstractComplex_iff {G : SimpleGraph V} {r : ℕ} (hr : 1 ≤ r)
    {σ : Finset V} :
    σ ∈ G.rIndepAbstractComplex hr ↔ σ.Nonempty ∧ G.IsRIndependent r (σ : Set V) :=
  Iff.rfl

/-- For `r = 0`, the `0`-independence precomplex has no faces. -/
@[simp]
theorem rIndepComplex_zero_eq_bot (G : SimpleGraph V) :
    G.rIndepComplex 0 = ⊥ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_rIndepComplex_iff, isRIndependent_zero_iff]
  constructor
  · rintro ⟨hne, hcoe⟩
    exact hne.ne_empty (Finset.coe_eq_empty.mp hcoe)
  · exact False.elim

/-- Enlarging `r` enlarges the `r`-independence complex. -/
theorem rIndepComplex_mono (G : SimpleGraph V) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    G.rIndepComplex r₁ ≤ G.rIndepComplex r₂ :=
  fun _ hσ => ⟨hσ.1, hσ.2.mono_right hr⟩

/-- Adding edges shrinks the `r`-independence complex. -/
theorem rIndepComplex_anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (r : ℕ) :
    G₂.rIndepComplex r ≤ G₁.rIndepComplex r :=
  fun _ hσ => ⟨hσ.1, hσ.2.anti_graph hle⟩

/-- When `|V| ≤ r`, every nonempty finite subset of `V` is `r`-independent, so
`G.rIndepComplex r` is the full simplex on `Finset.univ`. -/
theorem rIndepComplex_eq_simplex_univ_of_card_le [Fintype V] (G : SimpleGraph V) {r : ℕ}
    (hr : Fintype.card V ≤ r) :
    G.rIndepComplex r = PreAbstractSimplicialComplex.simplex Finset.univ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_rIndepComplex_iff, PreAbstractSimplicialComplex.mem_simplex]
  refine and_congr_right fun _ => ?_
  simp only [Finset.subset_univ, iff_true]
  refine isRIndependent_of_ncard_le σ.finite_toSet ?_
  rw [Set.ncard_coe_finset]
  exact (Finset.card_le_univ σ).trans hr

/-- For `r = 1`, `G.rIndepComplex 1` is the classical independence complex of `G`. -/
theorem rIndepComplex_one_eq_indepComplex {G : SimpleGraph V} {σ : Finset V} :
    σ ∈ G.rIndepComplex 1 ↔ σ.Nonempty ∧ G.IsIndepSet (σ : Set V) := by
  rw [mem_rIndepComplex_iff, isRIndependent_one_iff_isIndepSet]

end RIndependence

section GraphOperations

variable {V W V₁ V₂ : Type*}

private lemma iso_encard_supp_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : G.ConnectedComponent) :
    c.supp.encard = (e.connectedComponentEquiv c).supp.encard := by
  rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
  exact ENat.card_congr (ConnectedComponent.isoEquivSupp e c)

/-- Graph isomorphism between `(G.induce U).induce S` and `G.induce (Subtype.val '' S)`. -/
private noncomputable def induceInduceIso (G : SimpleGraph V) (U : Set V) (S : Set U) :
    (G.induce U).induce S ≃g G.induce (Subtype.val '' S) where
  toFun x := ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
  invFun y := ⟨y.2.choose, y.2.choose_spec.1⟩
  left_inv x := Subtype.ext (Subtype.ext (by
    exact (Exists.choose_spec (show (x.1.1 : V) ∈ Subtype.val '' S from ⟨x.1, x.2, rfl⟩)).2))
  right_inv y := Subtype.ext y.2.choose_spec.2
  map_rel_iff' := Iff.rfl

/-- Graph isomorphisms preserve `r`-independence. -/
theorem Iso.isRIndependent_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) (S : Set V) :
    G.IsRIndependent r S ↔ H.IsRIndependent r (e '' S) := by
  let eS : G.induce S ≃g H.induce (e '' S) :=
    { toFun := fun x => ⟨e x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨e.symm y.1, by
        rcases y.2 with ⟨v, hv, hEq⟩
        simpa [← hEq] using hv⟩
      left_inv := fun x => Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      map_rel_iff' := e.map_rel_iff }
  constructor
  · intro h c'
    let c := eS.symm.connectedComponentEquiv c'
    have hEq : eS.connectedComponentEquiv c = c' :=
      eS.connectedComponentEquiv.apply_symm_apply c'
    rw [← hEq, ← iso_encard_supp_eq eS c]
    exact h c
  · intro h c
    rw [iso_encard_supp_eq eS c]
    exact h (eS.connectedComponentEquiv c)

private lemma isRIndependent_induce_set_univ_iff {α : Type*} (K : SimpleGraph α) (r : ℕ)
    (T : Set α) :
    (K.induce T).IsRIndependent r Set.univ ↔ K.IsRIndependent r T := by
  let e := (K.induce T).induceUnivIso
  constructor
  · intro h c
    let c' := e.symm.connectedComponentEquiv c
    have hEq : e.connectedComponentEquiv c' = c := e.connectedComponentEquiv.apply_symm_apply c
    rw [← hEq, ← iso_encard_supp_eq e c']
    exact h c'
  · intro h c'
    rw [iso_encard_supp_eq e c']
    exact h (e.connectedComponentEquiv c')

/-- A subset `S` of an induced subgraph `G.induce U` is `r`-independent in `G.induce U` if and
only if its image `Subtype.val '' S` is `r`-independent in `G`. -/
theorem isRIndependent_induce_iff {G : SimpleGraph V} {r : ℕ} {U : Set V} {S : Set U} :
    (G.induce U).IsRIndependent r S ↔ G.IsRIndependent r (Subtype.val '' S) := by
  have h1 := (induceInduceIso G U S).isRIndependent_iff r Set.univ
  have himg : ((induceInduceIso G U S) '' (Set.univ : Set S)) = Set.univ :=
    Set.image_univ_of_surjective (induceInduceIso G U S).surjective
  rw [himg, isRIndependent_induce_set_univ_iff, isRIndependent_induce_set_univ_iff] at h1
  exact h1

/-- Graph isomorphisms induce isomorphisms of `r`-independence complexes. -/
theorem rIndepComplex_map_of_iso [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    (r : ℕ) (e : G ≃g H) :
    (G.rIndepComplex r).map e = H.rIndepComplex r := by
  refine SetLike.ext fun τ => ?_
  rw [PreAbstractSimplicialComplex.mem_map_iff, mem_rIndepComplex_iff]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    obtain ⟨hne, hind⟩ := mem_rIndepComplex_iff.mp hσ
    refine ⟨hne.image e, ?_⟩
    rw [Finset.coe_image]
    exact (e.isRIndependent_iff r (σ : Set V)).mp hind
  · rintro ⟨hne, hind⟩
    let σ : Finset V := τ.map e.symm.toEquiv.toEmbedding
    have himg : σ.image e = τ := by
      ext w
      simp only [σ, Finset.mem_image, Finset.mem_map, Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
        fun hw => ⟨e.symm w, ⟨w, hw, rfl⟩, e.apply_symm_apply w⟩⟩
    refine ⟨σ, mem_rIndepComplex_iff.mpr ⟨hne.map, ?_⟩, himg⟩
    apply (e.isRIndependent_iff r (σ : Set V)).mpr
    rw [← Finset.coe_image, himg]
    exact hind

/-- Canonical isomorphism `(G₁ ⊕g G₂).induce S ≃g (G₁.induce (Sum.inl ⁻¹' S)) ⊕g
(G₂.induce (Sum.inr ⁻¹' S))`. -/
private def induceSumIso (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (S : Set (V₁ ⊕ V₂)) :
    (G₁ ⊕g G₂).induce S ≃g
      (G₁.induce (Sum.inl ⁻¹' S)) ⊕g (G₂.induce (Sum.inr ⁻¹' S)) where
  toFun
    | ⟨Sum.inl v, hv⟩ => Sum.inl ⟨v, hv⟩
    | ⟨Sum.inr w, hw⟩ => Sum.inr ⟨w, hw⟩
  invFun
    | Sum.inl ⟨v, hv⟩ => ⟨Sum.inl v, hv⟩
    | Sum.inr ⟨w, hw⟩ => ⟨Sum.inr w, hw⟩
  left_inv := by rintro ⟨v | w, h⟩ <;> rfl
  right_inv := by rintro (⟨v, h⟩ | ⟨w, h⟩) <;> rfl
  map_rel_iff' := by rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩ <;> simp

private lemma supp_connectedComponentMk_sum_inl {A₁ A₂ : Type*}
    (H₁ : SimpleGraph A₁) (H₂ : SimpleGraph A₂) (x : A₁) :
    ((H₁ ⊕g H₂).connectedComponentMk (Sum.inl x)).supp =
      Sum.inl '' (H₁.connectedComponentMk x).supp := by
  ext (y | y)
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      Sum.inl.injEq, exists_eq_right]
    refine ⟨fun hr => ?_, fun hr => hr.map Embedding.sumInl.toHom⟩
    obtain ⟨p⟩ := hr
    have hmem : ∀ z ∈ p.support, z ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂) := by
      intro z hz
      have hreach : (H₁ ⊕g H₂).Reachable (Sum.inl y) z :=
        p.reachable_of_mem_support (p.start_mem_support) hz
      cases z with
      | inl a => exact ⟨a, rfl⟩
      | inr b => exact False.elim (not_reachable_sum_inl_inr y b hreach)
    let f : A₁ ⊕ A₂ → A₁ := Sum.elim id (fun _ => x)
    have hf : ∀ {u v : A₁ ⊕ A₂}, u ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂) →
        v ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂) →
        (H₁ ⊕g H₂).Adj u v → H₁.Adj (f u) (f v) := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hadj
      exact hadj
    suffices ∀ {u v : A₁ ⊕ A₂} (q : (H₁ ⊕g H₂).Walk u v),
        (∀ z ∈ q.support, z ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂)) →
        H₁.Reachable (f u) (f v) from this p hmem
    intro u v q hq
    induction q with
    | nil => exact Reachable.rfl
    | @cons u w z hadj q ih =>
      have hu : u ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂) := by
        apply hq
        simp
      have hw : w ∈ Set.range (Sum.inl : A₁ → A₁ ⊕ A₂) := by
        apply hq
        simp
      exact (hf hu hw hadj).reachable.trans (ih fun s hs => by
        apply hq
        simp [hs])
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      reduceCtorEq, and_false, exists_false, iff_false]
    exact fun hr => not_reachable_sum_inl_inr x y hr.symm

private lemma supp_connectedComponentMk_sum_inr {A₁ A₂ : Type*}
    (H₁ : SimpleGraph A₁) (H₂ : SimpleGraph A₂) (y : A₂) :
    ((H₁ ⊕g H₂).connectedComponentMk (Sum.inr y)).supp =
      Sum.inr '' (H₂.connectedComponentMk y).supp := by
  ext (x | x)
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      reduceCtorEq, and_false, exists_false, iff_false]
    exact fun hr => not_reachable_sum_inl_inr x y hr
  · simp only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_image,
      Sum.inr.injEq, exists_eq_right]
    refine ⟨fun hr => ?_, fun hr => hr.map Embedding.sumInr.toHom⟩
    obtain ⟨p⟩ := hr
    have hmem : ∀ z ∈ p.support, z ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂) := by
      intro z hz
      have hreach : (H₁ ⊕g H₂).Reachable (Sum.inr x) z :=
        p.reachable_of_mem_support (p.start_mem_support) hz
      cases z with
      | inl a => exact False.elim (not_reachable_sum_inl_inr a x hreach.symm)
      | inr b => exact ⟨b, rfl⟩
    let f : A₁ ⊕ A₂ → A₂ := Sum.elim (fun _ => y) id
    have hf : ∀ {u v : A₁ ⊕ A₂}, u ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂) →
        v ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂) →
        (H₁ ⊕g H₂).Adj u v → H₂.Adj (f u) (f v) := by
      rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hadj
      exact hadj
    suffices ∀ {u v : A₁ ⊕ A₂} (q : (H₁ ⊕g H₂).Walk u v),
        (∀ z ∈ q.support, z ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂)) →
        H₂.Reachable (f u) (f v) from this p hmem
    intro u v q hq
    induction q with
    | nil => exact Reachable.rfl
    | @cons u w z hadj q ih =>
      have hu : u ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂) := by
        apply hq
        simp
      have hw : w ∈ Set.range (Sum.inr : A₂ → A₁ ⊕ A₂) := by
        apply hq
        simp
      exact (hf hu hw hadj).reachable.trans (ih fun s hs => by
        apply hq
        simp [hs])

private lemma isRIndependent_sum_graph_iff {A₁ A₂ : Type*}
    (H₁ : SimpleGraph A₁) (H₂ : SimpleGraph A₂) (r : ℕ) :
    (∀ c : (H₁ ⊕g H₂).ConnectedComponent, c.supp.encard ≤ r) ↔
      (∀ c₁ : H₁.ConnectedComponent, c₁.supp.encard ≤ r) ∧
        (∀ c₂ : H₂.ConnectedComponent, c₂.supp.encard ≤ r) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · refine ConnectedComponent.forall.mpr fun x => ?_
      have h1 := h ((H₁ ⊕g H₂).connectedComponentMk (Sum.inl x))
      rwa [supp_connectedComponentMk_sum_inl, Sum.inl_injective.encard_image] at h1
    · refine ConnectedComponent.forall.mpr fun y => ?_
      have h2 := h ((H₁ ⊕g H₂).connectedComponentMk (Sum.inr y))
      rwa [supp_connectedComponentMk_sum_inr, Sum.inr_injective.encard_image] at h2
  · rintro ⟨h1, h2⟩
    refine ConnectedComponent.forall.mpr fun z => ?_
    cases z with
    | inl x =>
      rw [supp_connectedComponentMk_sum_inl, Sum.inl_injective.encard_image]
      exact h1 _
    | inr y =>
      rw [supp_connectedComponentMk_sum_inr, Sum.inr_injective.encard_image]
      exact h2 _

/-- A subset `S ⊆ V₁ ⊕ V₂` is `r`-independent in `G₁ ⊕g G₂` if and only if its left and right
projections are `r`-independent in `G₁` and `G₂` respectively. -/
theorem isRIndependent_sum_iff (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r : ℕ)
    (S : Set (V₁ ⊕ V₂)) :
    (G₁ ⊕g G₂).IsRIndependent r S ↔
      G₁.IsRIndependent r (Sum.inl ⁻¹' S) ∧ G₂.IsRIndependent r (Sum.inr ⁻¹' S) := by
  let e := induceSumIso G₁ G₂ S
  have hiso : (∀ c : ((G₁ ⊕g G₂).induce S).ConnectedComponent, c.supp.encard ≤ r) ↔
      (∀ c' : ((G₁.induce (Sum.inl ⁻¹' S)) ⊕g
        (G₂.induce (Sum.inr ⁻¹' S))).ConnectedComponent, c'.supp.encard ≤ r) := by
    constructor
    · intro h c'
      let c := e.symm.connectedComponentEquiv c'
      have hEq : e.connectedComponentEquiv c = c' := e.connectedComponentEquiv.apply_symm_apply c'
      rw [← hEq, ← iso_encard_supp_eq e c]
      exact h c
    · intro h c
      rw [iso_encard_supp_eq e c]
      exact h (e.connectedComponentEquiv c)
  exact hiso.trans (isRIndependent_sum_graph_iff _ _ r)

/-- The `r`-independence complex of a disjoint sum `G₁ ⊕g G₂` is the simplicial join of the
`r`-independence complexes of `G₁` and `G₂`. -/
theorem rIndepComplex_sum (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) (r : ℕ) :
    (G₁ ⊕g G₂).rIndepComplex r =
      PreAbstractSimplicialComplex.join (G₁.rIndepComplex r) (G₂.rIndepComplex r) := by
  refine SetLike.ext fun σ => ?_
  rw [mem_rIndepComplex_iff, PreAbstractSimplicialComplex.mem_join_iff, isRIndependent_sum_iff]
  have hleft : (Sum.inl ⁻¹' (σ : Set (V₁ ⊕ V₂))) = (σ.toLeft : Set V₁) := by
    ext v
    simp
  have hright : (Sum.inr ⁻¹' (σ : Set (V₁ ⊕ V₂))) = (σ.toRight : Set V₂) := by
    ext w
    simp
  rw [hleft, hright]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro h1
      rcases σ.toLeft.eq_empty_or_nonempty with hemp | hne
      · exact Or.inl hemp
      · exact Or.inr ⟨hne, h1⟩
    · rintro (hemp | ⟨_, h1⟩)
      · rw [hemp, Finset.coe_empty]
        exact G₁.isRIndependent_empty r
      · exact h1
  · constructor
    · intro h2
      rcases σ.toRight.eq_empty_or_nonempty with hemp | hne
      · exact Or.inl hemp
      · exact Or.inr ⟨hne, h2⟩
    · rintro (hemp | ⟨_, h2⟩)
      · rw [hemp, Finset.coe_empty]
        exact G₂.isRIndependent_empty r
      · exact h2

private lemma mem_map_subtype_val_rIndepComplex_iff [DecidableEq V] {G : SimpleGraph V} {r : ℕ}
    {U : Set V} {σ : Finset V} :
    σ ∈ ((G.induce U).rIndepComplex r).map Subtype.val ↔
      σ.Nonempty ∧ G.IsRIndependent r (σ : Set V) ∧ (σ : Set V) ⊆ U := by
  rw [PreAbstractSimplicialComplex.mem_map_iff]
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    obtain ⟨hne, hind⟩ := mem_rIndepComplex_iff.mp hτ
    rw [isRIndependent_induce_iff] at hind
    rw [Finset.coe_image]
    exact ⟨hne.image _, hind, Set.image_subset_iff.mpr fun x _ => x.2⟩
  · rintro ⟨hne, hind, hsub⟩
    let τ : Finset U := σ.preimage Subtype.val Subtype.val_injective.injOn
    have himg : τ.image Subtype.val = σ := by
      ext v
      simp only [τ, Finset.mem_image, Finset.mem_preimage, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, hv⟩ => hv, fun hv => ⟨hsub hv, hv⟩⟩
    refine ⟨τ, mem_rIndepComplex_iff.mpr
      ⟨Finset.image_nonempty.mp (himg.symm ▸ hne), ?_⟩, himg⟩
    rw [isRIndependent_induce_iff, ← Finset.coe_image, himg]
    exact hind

/-- Deleting a singleton `{v}` from `G.rIndepComplex r` yields the `r`-independence complex of
the vertex-deleted graph `G - v`, embedded along `Subtype.val`. -/
theorem deletion_rIndepComplex_singleton [DecidableEq V] (G : SimpleGraph V) (r : ℕ) (v : V) :
    PreAbstractSimplicialComplex.deletion (G.rIndepComplex r) {v} =
      ((G.induce ({v}ᶜ : Set V)).rIndepComplex r).map Subtype.val := by
  refine SetLike.ext fun σ => ?_
  rw [PreAbstractSimplicialComplex.mem_deletion, mem_rIndepComplex_iff,
    mem_map_subtype_val_rIndepComplex_iff]
  simp only [Finset.singleton_subset_iff, Set.subset_compl_singleton_iff, Finset.mem_coe]
  tauto

/-- For a connected `r`-vertex face `A`, the link of `A` in `G.rIndepComplex r` is the
`r`-independence complex of `G - N_G[A]`, embedded along `Subtype.val`. -/
theorem link_rIndepComplex_of_connected [DecidableEq V] (G : SimpleGraph V) (r : ℕ)
    {A : Finset V} (hcard : A.card = r) (hconn : (G.induce (A : Set V)).Connected) :
    PreAbstractSimplicialComplex.link (G.rIndepComplex r) A =
      ((G.induce (G.setClosedNeighborhood (A : Set V))ᶜ).rIndepComplex r).map Subtype.val := by
  refine SetLike.ext fun F => ?_
  rw [PreAbstractSimplicialComplex.mem_link_nonempty, mem_rIndepComplex_iff,
    mem_map_subtype_val_rIndepComplex_iff]
  constructor
  · rintro ⟨hFne, hdis, _, hFA⟩
    refine ⟨hFne, hFA.mono (Finset.coe_subset.mpr Finset.subset_union_left), ?_⟩
    intro w hwF hwN
    have hwA : w ∉ A := Finset.disjoint_left.mp hdis hwF
    obtain ⟨u, huA, hadj⟩ := (mem_setClosedNeighborhood_iff_eq_or_adj.mp hwN).resolve_left hwA
    let B : Finset V := insert w A
    have hBsub : (B : Set V) ⊆ ((F ∪ A : Finset V) : Set V) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hwF)
      · exact Finset.mem_coe.mpr (Finset.mem_union_right _ hxA)
    have hBconn : (G.induce (B : Set V)).Connected := by
      refine (G.induce (B : Set V)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨u, Finset.mem_insert_of_mem huA⟩, ?_⟩
      rintro ⟨x, hxB⟩
      rcases Finset.mem_insert.mp hxB with rfl | hxA
      · exact Adj.reachable hadj
      · exact (hconn ⟨u, huA⟩ ⟨x, hxA⟩).map
          (G.induceHomOfLE (Finset.coe_subset.mpr (Finset.subset_insert w A))).toHom
    have hB : G.IsRIndependent r (B : Set V) := hFA.mono hBsub
    let cB := (G.induce (B : Set V)).connectedComponentMk ⟨u, Finset.mem_insert_of_mem huA⟩
    have hcB_univ : cB.supp = Set.univ := by
      ext y
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact ConnectedComponent.eq.mpr (hBconn _ _)
    have hle := hB cB
    rw [hcB_univ, Set.encard_univ, ENat.card_coe_set_eq, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_insert_of_notMem hwA, hcard] at hle
    exact Nat.not_succ_le_self r (Nat.cast_le.mp hle)
  · rintro ⟨hFne, hF, hFcompl⟩
    have hdis : Disjoint F A := by
      refine Finset.disjoint_left.mpr fun w hwF hwA => hFcompl hwF ?_
      exact G.subset_setClosedNeighborhood (A : Set V) hwA
    have hno_adj : ∀ u ∈ A, ∀ w ∈ F, ¬ G.Adj u w := by
      intro u huA w hwF hadj
      exact hFcompl hwF (G.mem_setClosedNeighborhood_iff_eq_or_adj.mpr (Or.inr ⟨u, huA, hadj⟩))
    refine ⟨hFne, hdis, hFne.mono Finset.subset_union_left, ?_⟩
    let fFA : ((F ∪ A : Finset V) : Set V) ≃ (F : Set V) ⊕ (A : Set V) :=
      { toFun := fun x =>
          if hxF : x.1 ∈ F then Sum.inl ⟨x.1, hxF⟩
          else Sum.inr ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hxF⟩
        invFun := fun
          | Sum.inl x => ⟨x.1, Finset.mem_union_left _ x.2⟩
          | Sum.inr y => ⟨y.1, Finset.mem_union_right _ y.2⟩
        left_inv := fun x => by
          by_cases hxF : x.1 ∈ F <;> simp [hxF]
        right_inv := fun z => by
          cases z with
          | inl x => simp
          | inr y =>
            have hyF : y.1 ∉ F := Finset.disjoint_right.mp hdis y.2
            simp [hyF] }
    let eFA : G.induce ((F ∪ A : Finset V) : Set V) ≃g
        (G.induce (F : Set V)) ⊕g (G.induce (A : Set V)) :=
      { toEquiv := fFA
        map_rel_iff' := by
          intro x y
          by_cases hxF : x.1 ∈ F <;> by_cases hyF : y.1 ∈ F
          · simp [fFA, hxF, hyF]
          · have hyA : y.1 ∈ A := (Finset.mem_union.mp y.2).resolve_left hyF
            simp only [fFA, Equiv.coe_fn_mk, hxF, hyF, ↓reduceDIte, sum_adj, comap_adj,
              Function.Embedding.coe_subtype, false_iff]
            exact fun hadj => hno_adj y.1 hyA x.1 hxF hadj.symm
          · have hxA : x.1 ∈ A := (Finset.mem_union.mp x.2).resolve_left hxF
            simp only [fFA, Equiv.coe_fn_mk, hxF, hyF, ↓reduceDIte, sum_adj, comap_adj,
              Function.Embedding.coe_subtype, false_iff]
            exact fun hadj => hno_adj x.1 hxA y.1 hyF hadj
          · simp [fFA, hxF, hyF] }
    have hsum : ((G.induce (F : Set V)) ⊕g (G.induce (A : Set V))).IsRIndependent r Set.univ := by
      refine (isRIndependent_sum_iff (G.induce (F : Set V)) (G.induce (A : Set V)) r Set.univ).mpr
        ⟨?_, ?_⟩
      · rw [Set.preimage_univ, isRIndependent_induce_iff,
          show (Subtype.val '' (Set.univ : Set (F : Set V))) = (F : Set V) by ext; simp]
        exact hF
      · rw [Set.preimage_univ, isRIndependent_induce_iff,
          show (Subtype.val '' (Set.univ : Set (A : Set V))) = (A : Set V) by ext; simp]
        refine isRIndependent_of_ncard_le A.finite_toSet ?_
        rw [Set.ncard_coe_finset, hcard]
    have huniv : (eFA '' (Set.univ : Set ((F ∪ A : Finset V) : Set V))) = Set.univ :=
      Set.image_univ_of_surjective eFA.surjective
    have hind_univ : (G.induce ((F ∪ A : Finset V) : Set V)).IsRIndependent r Set.univ :=
      (eFA.isRIndependent_iff r Set.univ).mpr (huniv ▸ hsum)
    rw [isRIndependent_induce_iff,
      show (Subtype.val '' (Set.univ : Set ((F ∪ A : Finset V) : Set V))) =
        ((F ∪ A : Finset V) : Set V) by ext; simp] at hind_univ
    exact hind_univ

end GraphOperations

section ConnectedExtension

variable {V : Type*}

/-- In a finite connected graph `G`, every vertex `u` belongs to a connected induced subgraph
on `k` vertices for any `1 ≤ k ≤ Fintype.card V`. -/
theorem Connected.exists_connected_finset_card_eq [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (u : V) {k : ℕ} (hk1 : 1 ≤ k) (hkV : k ≤ Fintype.card V) :
    ∃ S : Finset V, u ∈ S ∧ S.card = k ∧ (G.induce (S : Set V)).Connected := by
  classical
  induction k, hk1 using Nat.le_induction with
  | base =>
    refine ⟨{u}, Finset.mem_singleton_self u, Finset.card_singleton u, ?_⟩
    have hne : Nonempty (({u} : Finset V) : Set V) := ⟨⟨u, Finset.mem_singleton_self u⟩⟩
    have hsub : Subsingleton (({u} : Finset V) : Set V) := ⟨by
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx hy
      subst hx hy
      rfl⟩
    exact Connected.of_subsingleton
  | succ m hm ih =>
    obtain ⟨S, huS, hcard, hconn⟩ := ih (Nat.le_of_succ_le hkV)
    have hne_univ : S ≠ Finset.univ := by
      rintro rfl
      rw [Finset.card_univ] at hcard
      omega
    obtain ⟨w, hwS⟩ : ∃ w : V, w ∉ S := by
      by_contra h
      push Not at h
      exact hne_univ (Finset.eq_univ_of_forall h)
    obtain ⟨p⟩ := hG u w
    obtain ⟨d, _, hd_fst, hd_snd⟩ := p.exists_boundary_dart (S : Set V) huS hwS
    let y := d.snd
    have hyS : y ∉ S := hd_snd
    refine ⟨insert y S, Finset.mem_insert_of_mem huS, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hyS, hcard]
    · refine (G.induce ((insert y S : Finset V) : Set V)).connected_iff_exists_forall_reachable.mpr
        ⟨⟨u, Finset.mem_insert_of_mem huS⟩, ?_⟩
      rintro ⟨z, hz⟩
      rcases Finset.mem_insert.mp hz with rfl | hzS
      · have hx_reach : (G.induce ((insert y S : Finset V) : Set V)).Reachable
            ⟨u, Finset.mem_insert_of_mem huS⟩ ⟨d.fst, Finset.mem_insert_of_mem hd_fst⟩ :=
          (hconn ⟨u, huS⟩ ⟨d.fst, hd_fst⟩).map
            (G.induceHomOfLE (Finset.coe_subset.mpr (Finset.subset_insert y S))).toHom
        exact hx_reach.trans (Adj.reachable d.adj)
      · exact (hconn ⟨u, huS⟩ ⟨z, hzS⟩).map
          (G.induceHomOfLE (Finset.coe_subset.mpr (Finset.subset_insert y S))).toHom

end ConnectedExtension

section PathFreeComplex

variable {V : Type*}

/-- A vertex set `S` is `t`-path-free in `G` if `G[S]` contains no simple path on `t` vertices
(`t - 1` edges). -/
def IsPathFree (G : SimpleGraph V) (t : ℕ) (S : Set V) : Prop :=
  ∀ (p : List V), p.Nodup → p.length = t → (∀ x ∈ p, x ∈ S) → ¬ p.IsChain G.Adj

theorem isPathFree_def (G : SimpleGraph V) (t : ℕ) (S : Set V) :
    G.IsPathFree t S ↔
      ∀ (p : List V), p.Nodup → p.length = t → (∀ x ∈ p, x ∈ S) → ¬ p.IsChain G.Adj :=
  Iff.rfl

/-- Passing to a subset preserves `t`-path-freeness. -/
theorem IsPathFree.mono {G : SimpleGraph V} {t : ℕ} {S' S : Set V}
    (hsub : S' ⊆ S) (h : G.IsPathFree t S) : G.IsPathFree t S' :=
  fun p hnodup hlen hpS => h p hnodup hlen fun x hx => hsub (hpS x hx)

/-- Enlarging `t` preserves `t`-path-freeness. -/
theorem IsPathFree.mono_right {G : SimpleGraph V} {t₁ t₂ : ℕ} {S : Set V}
    (ht : t₁ ≤ t₂) (h : G.IsPathFree t₁ S) : G.IsPathFree t₂ S := by
  intro p hnodup hlen hpS hchain
  have htake_len : (p.take t₁).length = t₁ := by
    rw [List.length_take]
    omega
  exact h (p.take t₁) (hnodup.sublist (List.take_sublist t₁ p)) htake_len
    (fun x hx => hpS x (List.mem_of_mem_take hx))
    (hchain.take t₁)

/-- Removing edges preserves `t`-path-freeness. -/
theorem IsPathFree.anti_graph {G₁ G₂ : SimpleGraph V} {t : ℕ} {S : Set V}
    (hle : G₁ ≤ G₂) (h : G₂.IsPathFree t S) : G₁.IsPathFree t S :=
  fun p hnodup hlen hpS hchain => h p hnodup hlen hpS (hchain.imp fun _ _ hadj => hle hadj)

/-- The `t`-path-free pre-abstract simplicial complex of `G`: its faces are the nonempty finite
subsets `σ` of `V` whose induced subgraph `G[σ]` contains no simple path on `t` vertices. -/
def pathFreeComplex (G : SimpleGraph V) (t : ℕ) : PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ G.IsPathFree t (σ : Set V)}
  isRelLowerSet_faces := by
    rintro σ ⟨hne, hpfree⟩
    refine ⟨hne, fun {τ} hτσ hτ => ?_⟩
    exact ⟨hτ, hpfree.mono (Finset.coe_subset.mpr hτσ)⟩

theorem pathFreeComplex_def (G : SimpleGraph V) (t : ℕ) :
    (G.pathFreeComplex t).faces = {σ : Finset V | σ.Nonempty ∧ G.IsPathFree t (σ : Set V)} :=
  rfl

@[simp, grind =]
theorem mem_pathFreeComplex_iff {G : SimpleGraph V} {t : ℕ} {σ : Finset V} :
    σ ∈ G.pathFreeComplex t ↔ σ.Nonempty ∧ G.IsPathFree t (σ : Set V) :=
  Iff.rfl

/-- Enlarging `t` enlarges the `t`-path-free complex. -/
theorem pathFreeComplex_mono (G : SimpleGraph V) {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    G.pathFreeComplex t₁ ≤ G.pathFreeComplex t₂ :=
  fun _ hσ => ⟨hσ.1, hσ.2.mono_right ht⟩

/-- Adding edges shrinks the `t`-path-free complex. -/
theorem pathFreeComplex_anti_graph {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (t : ℕ) :
    G₂.pathFreeComplex t ≤ G₁.pathFreeComplex t :=
  fun _ hσ => ⟨hσ.1, hσ.2.anti_graph hle⟩

/-- A vertex set `S` contains no `3`-vertex simple path in `G[S]` if and only if every connected
component of `G[S]` has cardinality at most `2`. -/
theorem isPathFree_three_iff_isRIndependent_two {G : SimpleGraph V} {S : Set V} :
    G.IsPathFree 3 S ↔ G.IsRIndependent 2 S := by
  classical
  constructor
  · intro hpfree c
    by_contra hgt
    obtain ⟨a, ha⟩ := c.nonempty_supp
    have hb_ex : ∃ b ∈ c.supp, b ≠ a := by
      by_contra hno
      push Not at hno
      have hle : c.supp.encard ≤ 2 := calc
        c.supp.encard ≤ ({a} : Set S).encard := Set.encard_le_encard fun x hx => hno x hx
        _ = 1 := Set.encard_singleton a
        _ ≤ 2 := by decide
      exact hgt hle
    obtain ⟨b, hb, hba⟩ := hb_ex
    have hd_ex : ∃ d ∈ c.supp, d ≠ a ∧ d ≠ b := by
      by_contra hno
      push Not at hno
      have hsub : c.supp ⊆ {a, b} := by
        intro x hx
        by_cases hxa : x = a
        · exact Or.inl hxa
        · exact Or.inr (hno x hx hxa)
      have hle : c.supp.encard ≤ 2 := calc
        c.supp.encard ≤ ({a, b} : Set S).encard := Set.encard_le_encard hsub
        _ = 2 := Set.encard_pair hba.symm
      exact hgt hle
    obtain ⟨d, hd, hda, hdb⟩ := hd_ex
    have adj_of_mem_supp : ∀ {x y : S}, x ∈ c.supp → y ∈ c.supp → x ≠ y → G.Adj x.1 y.1 := by
      intro x y hx hy hxy
      rw [ConnectedComponent.mem_supp_iff] at hx hy
      have hreach : (G.induce S).Reachable x y := ConnectedComponent.eq.mp (hx.trans hy.symm)
      obtain ⟨w⟩ := hreach
      obtain ⟨p, hp⟩ : ∃ p : (G.induce S).Walk x y, p.IsPath := ⟨w.toPath.1, w.toPath.2⟩
      cases p with
      | nil => exact False.elim (hxy rfl)
      | @cons _ m _ hadj₁ q =>
        cases q with
        | nil => exact hadj₁
        | @cons _ z _ hadj₂ q' =>
          have hnodup : (Walk.cons hadj₁ (Walk.cons hadj₂ q')).support.Nodup := hp.support_nodup
          rw [Walk.support_cons, Walk.support_cons] at hnodup
          simp only [List.nodup_cons, List.mem_cons, not_or] at hnodup
          have hz : z ∈ q'.support := q'.start_mem_support
          have hxm : x ≠ m := hnodup.1.1
          have hxz : x ≠ z := fun h => hnodup.1.2 (h ▸ hz)
          have hmz : m ≠ z := fun h => hnodup.2.1 (h ▸ hz)
          refine False.elim (hpfree [x.1, m.1, z.1] ?_ rfl ?_ ?_)
          · simp [Subtype.coe_ne_coe.mpr hxm, Subtype.coe_ne_coe.mpr hxz,
              Subtype.coe_ne_coe.mpr hmz]
          · intro v hv
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
            rcases hv with rfl | rfl | rfl
            · exact x.2
            · exact m.2
            · exact z.2
          · exact List.isChain_cons_cons.mpr
              ⟨hadj₁, List.isChain_cons_cons.mpr ⟨hadj₂, .singleton _⟩⟩
    have hadj_ab : G.Adj a.1 b.1 := adj_of_mem_supp ha hb hba.symm
    have hadj_ad : G.Adj a.1 d.1 := adj_of_mem_supp ha hd hda.symm
    refine hpfree [b.1, a.1, d.1] ?_ rfl ?_ ?_
    · simp [Subtype.coe_ne_coe.mpr hba, Subtype.coe_ne_coe.mpr hdb.symm,
        Subtype.coe_ne_coe.mpr hda.symm]
    · intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact b.2
      · exact a.2
      · exact d.2
    · exact List.isChain_cons_cons.mpr
        ⟨hadj_ab.symm, List.isChain_cons_cons.mpr ⟨hadj_ad, .singleton _⟩⟩
  · intro h2 p hnodup hlen hpS hchain
    rcases p with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hlen
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at hnodup
    obtain ⟨⟨huv, huw⟩, hvw⟩ := hnodup
    have huS : u ∈ S := hpS u (by simp)
    have hvS : v ∈ S := hpS v (by simp)
    have hwS : w ∈ S := hpS w (by simp)
    rw [List.isChain_cons_cons, List.isChain_cons_cons] at hchain
    obtain ⟨hadj₁, hadj₂, _⟩ := hchain
    let u' : S := ⟨u, huS⟩
    let v' : S := ⟨v, hvS⟩
    let w' : S := ⟨w, hwS⟩
    let c := (G.induce S).connectedComponentMk u'
    have hu'c : u' ∈ c.supp := ConnectedComponent.connectedComponentMk_mem
    have hv'c : v' ∈ c.supp := c.mem_supp_of_adj_mem_supp hu'c hadj₁
    have hw'c : w' ∈ c.supp := c.mem_supp_of_adj_mem_supp hv'c hadj₂
    have hsub : ({u', v', w'} : Set S) ⊆ c.supp := by
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact hu'c
      · exact hv'c
      · exact hw'c
    have hcard3 : ({u', v', w'} : Set S).encard = 3 := by
      have huv' : u' ≠ v' := fun hEq => huv (congrArg Subtype.val hEq)
      have huw' : u' ≠ w' := fun hEq => huw (congrArg Subtype.val hEq)
      have hvw' : v' ≠ w' := fun hEq => hvw (congrArg Subtype.val hEq)
      rw [Set.encard_insert_of_notMem (by simp [huv', huw']), Set.encard_pair hvw']
      rfl
    have hle : (3 : ℕ∞) ≤ 2 := calc
      (3 : ℕ∞) = ({u', v', w'} : Set S).encard := hcard3.symm
      _ ≤ c.supp.encard := Set.encard_le_encard hsub
      _ ≤ (2 : ℕ) := h2 c
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle

/-- The `3`-path-free complex of `G` coincides with the `2`-independence complex of `G`. -/
theorem pathFreeComplex_three_eq_rIndepComplex_two (G : SimpleGraph V) :
    G.pathFreeComplex 3 = G.rIndepComplex 2 := by
  refine SetLike.ext fun σ => ?_
  rw [mem_pathFreeComplex_iff, mem_rIndepComplex_iff, isPathFree_three_iff_isRIndependent_two]

end PathFreeComplex

section Witnesses

/-- On the `3`-vertex path graph `pathGraph 3`, `rIndepComplex (pathGraph 3) 3` is the full
simplex on `Finset.univ`. -/
theorem rIndepComplex_pathGraph_three_three :
    (pathGraph 3).rIndepComplex 3 = PreAbstractSimplicialComplex.simplex Finset.univ :=
  (pathGraph 3).rIndepComplex_eq_simplex_univ_of_card_le (by simp)

/-- On the `3`-vertex path graph `pathGraph 3`, `rIndepComplex (pathGraph 3) 2` is the boundary of
the `2`-simplex on `Finset.univ`: every proper nonempty subset has cardinality at most `2`, while
`Finset.univ` itself is connected of size `3`. -/
theorem rIndepComplex_pathGraph_three_two :
    (pathGraph 3).rIndepComplex 2 = PreAbstractSimplicialComplex.simplexBoundary Finset.univ := by
  refine SetLike.ext fun σ => ?_
  rw [mem_rIndepComplex_iff, PreAbstractSimplicialComplex.mem_simplexBoundary]
  refine and_congr_right fun _ => ?_
  constructor
  · intro hind
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ σ, ?_⟩
    rintro rfl
    rw [Finset.coe_univ] at hind
    have hconn : ((pathGraph 3).induce (Set.univ : Set (Fin 3))).Connected :=
      (pathGraph 3).induceUnivIso.symm.connected_iff.mp (connected_pathGraph_add_one 2)
    let c := ((pathGraph 3).induce (Set.univ : Set (Fin 3))).connectedComponentMk
      ⟨0, Set.mem_univ _⟩
    have hsupp : c.supp = Set.univ := by
      ext y
      simp only [ConnectedComponent.mem_supp_iff, Set.mem_univ, iff_true]
      exact ConnectedComponent.eq.mpr (hconn _ _)
    have hle := hind c
    rw [hsupp, Set.encard_univ, ENat.card_coe_set_eq, Set.encard_univ,
      ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
    exact (by decide : ¬ (3 : ℕ∞) ≤ 2) hle
  · intro hssub
    refine isRIndependent_of_ncard_le σ.finite_toSet ?_
    rw [Set.ncard_coe_finset]
    have hlt := Finset.card_lt_card hssub
    simp only [Finset.card_univ, Fintype.card_fin] at hlt
    omega

/-- `rIndepComplex (pathGraph 3) 2` is strictly smaller than `simplex Finset.univ` because
`pathGraph 3` is connected on `3` vertices. -/
theorem rIndepComplex_pathGraph_three_two_ne_simplex_univ :
    (pathGraph 3).rIndepComplex 2 ≠ PreAbstractSimplicialComplex.simplex Finset.univ := by
  rw [rIndepComplex_pathGraph_three_two]
  exact (PreAbstractSimplicialComplex.simplexBoundary_lt_simplex Finset.univ_nonempty).ne

/-- On `pathGraph 3`, `rIndepComplex (pathGraph 3) 1` differs from `rIndepComplex (pathGraph 3) 2`
because the edge `{0, 1}` is `2`-independent but not `1`-independent. -/
theorem rIndepComplex_pathGraph_three_one_ne_two :
    (pathGraph 3).rIndepComplex 1 ≠ (pathGraph 3).rIndepComplex 2 := by
  intro hEq
  have hmem2 : ({0, 1} : Finset (Fin 3)) ∈ (pathGraph 3).rIndepComplex 2 := by
    rw [rIndepComplex_pathGraph_three_two, PreAbstractSimplicialComplex.mem_simplexBoundary]
    refine ⟨by simp, Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩⟩
    intro h
    have hc := congrArg Finset.card h
    simp at hc
  have hmem1 : ({0, 1} : Finset (Fin 3)) ∈ (pathGraph 3).rIndepComplex 1 := hEq ▸ hmem2
  rw [rIndepComplex_one_eq_indepComplex] at hmem1
  have hadj : (pathGraph 3).Adj 0 1 := by simp [pathGraph_adj]
  exact hmem1.2 (by simp) (by simp) (by decide) hadj

end Witnesses

end SimpleGraph
