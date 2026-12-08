module

public import PaperLib.Combinatorics.GraphMinor.NearEmbedding

/-!
# Torso Isomorphisms, Linear Vortex Decompositions, and Torso Treewidth Gluing

Under standard Lean axioms, combinatorial infrastructure complementing `GraphMinor.NearEmbedding`
and
`GraphMinor.Treewidth` for Robertson and Seymour's Graph Minor Structure Theorem:

1. **Adhesion sets, torso isomorphisms, and the $t = 1$ GMST base case**:
   - Unordered-pair adhesion sets `SimpleGraph.adhesionSet`, torso adjacency and clique
     characterizations, graph-isomorphism functoriality `SimpleGraph.Iso.torsoIso`, tree-reindexing
     `SimpleGraph.torsoReindexIso`, and `SimpleGraph.treewidth_torso_le_ncard_sub_one`.
   - Per-decomposition near-embeddability `SimpleGraph.HasNearlyEmbeddableTorsos`, equivalence with
     `SimpleGraph.HasMinorStructure`, positive/negative witnesses on `pathGraph 3`, and the $t = 1$
     base case `SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin1`.
2. **Unbundled linear vortex decompositions**:
   - `SimpleGraph.IsVortexDecomposition` and `SimpleGraph.AdmitsVortexOfWidthLe` for `J` along
     `Ω : Fin m ↪ V`, monotonicity/antitonicity/finiteness/empty-boundary lemmas, bridges to
     `IsPathDecompositionOfWidthLe`, `HasPathwidthLe`, and `treewidth`.
   - Concrete witnesses on `pathGraph 3` and a genuine nonempty-vortex (`p = 1`, apex-free) witness
     `SimpleGraph.isNearlyEmbeddable_with_vortex_witness` for `SimpleGraph.IsNearlyEmbeddable`.
3. **Gluing trees and torso treewidth bounds**:
   - `SimpleGraph.gluedTree`, `SimpleGraph.gluedTreeRetract`, and `SimpleGraph.isTree_gluedTree`.
   - `SimpleGraph.gluedTorsoBag`, `SimpleGraph.isTreeDecomposition_gluedTorso`,
     `SimpleGraph.isTreeDecompositionOfWidthLe_gluedTorso`,
     `SimpleGraph.hasTreewidthLe_of_torso_hasTreewidthLe`, and
     `SimpleGraph.treewidth_le_of_torso_treewidth_le`.
   - Apex-addition bound `SimpleGraph.HasTreewidthLe.of_induce_compl`, surface-free
     near-embeddability `SimpleGraph.IsSurfaceFreeNearlyEmbeddable`, and sharp (Lean with standard
     axioms) treewidth
     bounds `SimpleGraph.treewidth_le_of_surfaceFree_nearlyEmbeddable` (`≤ 2 * k`),
     `SimpleGraph.treewidth_le_of_surfaceFree_nearlyEmbeddable_zero` (`≤ k - 1`),
     `SimpleGraph.treewidth_le_of_surfaceFree_torsos`, and
     `SimpleGraph.treewidth_le_of_surfaceFree_torsos_zero`.

## Main declarations

* `SimpleGraph.adhesionSet`, `SimpleGraph.Iso.torsoIso`, `SimpleGraph.torsoReindexIso`,
  `SimpleGraph.treewidth_torso_le_ncard_sub_one`, `SimpleGraph.HasNearlyEmbeddableTorsos`,
  `SimpleGraph.hasMinorStructure_iff_exists_hasNearlyEmbeddableTorsos`,
  `SimpleGraph.isMinor_completeGraph_fin1_iff_nonempty`,
  `SimpleGraph.hasMinorStructure_of_not_isMinor_completeGraph_fin1`.
* `SimpleGraph.IsVortexDecomposition`, `SimpleGraph.AdmitsVortexOfWidthLe`,
  `SimpleGraph.isVortexDecomposition_iff_isPathDecompositionOfWidthLe`,
  `SimpleGraph.AdmitsVortexOfWidthLe.hasPathwidthLe`,
  `SimpleGraph.AdmitsVortexOfWidthLe.treewidth_le`,
  `SimpleGraph.isVortexDecomposition_pathGraph_three`,
  `SimpleGraph.not_admitsVortexOfWidthLe_zero_pathGraph_three`,
  `SimpleGraph.isNearlyEmbeddable_with_vortex_witness`.
* `SimpleGraph.gluedTree`, `SimpleGraph.gluedTree_adj`, `SimpleGraph.connected_gluedTree`,
  `SimpleGraph.gluedTreeRetract`, `SimpleGraph.isTree_gluedTree`.
* `SimpleGraph.gluedTorsoBag`, `SimpleGraph.isTreeDecomposition_gluedTorso`,
  `SimpleGraph.isTreeDecompositionOfWidthLe_gluedTorso`,
  `SimpleGraph.hasTreewidthLe_of_torso_hasTreewidthLe`,
  `SimpleGraph.treewidth_le_of_torso_treewidth_le`.
* `SimpleGraph.HasTreewidthLe.of_induce_compl`, `SimpleGraph.IsSurfaceFreeNearlyEmbeddable`,
  `SimpleGraph.treewidth_le_of_surfaceFree_nearlyEmbeddable`,
  `SimpleGraph.treewidth_le_of_surfaceFree_nearlyEmbeddable_zero`,
  `SimpleGraph.treewidth_le_of_surfaceFree_torsos`,
  `SimpleGraph.treewidth_le_of_surfaceFree_torsos_zero`.
-/

@[expose] public section

namespace SimpleGraph

private lemma isPathDecompositionOfWidthLe_pathThreeBags :
    (pathGraph 3).IsPathDecompositionOfWidthLe
      (fun i : Fin 2 ↦ if i = 0 then ({0, 1} : Set (Fin 3)) else {1, 2}) 1 := by
  refine ⟨⟨by decide, ?_, ?_, ?_⟩, fun i ↦ ⟨Set.toFinite _, ?_⟩⟩
  · ext u; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases u
    exacts [⟨0, by simp⟩, ⟨0, by simp⟩, ⟨1, by simp⟩]
  · intro u v hadj; rw [pathGraph_adj] at hadj
    fin_cases u <;> fin_cases v <;> simp at hadj
    exacts [⟨0, by simp, by simp⟩, ⟨0, by simp, by simp⟩,
      ⟨1, by simp, by simp⟩, ⟨1, by simp, by simp⟩]
  · intro i j l hij hjl u ⟨hi, hl⟩
    fin_cases i <;> fin_cases j <;> fin_cases l <;> simp at hij hjl
    exacts [hi, hi, hl, hi]
  · fin_cases i
    · change ({0, 1} : Set (Fin 3)).ncard ≤ 2
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    · change ({1, 2} : Set (Fin 3)).ncard ≤ 2
      exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])

/-! ### Adhesion sets, torso functoriality, and the `t = 1` GMST base case -/

section AdhesionTorsoHelpers

variable {V W I J : Type*}

/-- The *adhesion set* `adhesionSet X e` of an unordered pair `e = s(s, t)` of bag indices is the
bag intersection `X s ∩ X t`. -/
def adhesionSet (X : I → Set V) (e : Sym2 I) : Set V :=
  Sym2.lift ⟨fun s t ↦ X s ∩ X t, fun s t ↦ Set.inter_comm (X s) (X t)⟩ e

/-- Definitional expansion of `SimpleGraph.adhesionSet`. -/
lemma adhesionSet_def (X : I → Set V) (e : Sym2 I) :
    adhesionSet X e =
      Sym2.lift ⟨fun s t ↦ X s ∩ X t, fun s t ↦ Set.inter_comm (X s) (X t)⟩ e := rfl

/-- Evaluation of `SimpleGraph.adhesionSet` on an unordered pair `s(s, t)`. -/
@[simp, grind =]
lemma adhesionSet_mk (X : I → Set V) (s t : I) : adhesionSet X s(s, t) = X s ∩ X t := rfl

/-- The adhesion set `adhesionSet X s(s, t)` is contained in `X s`. -/
lemma adhesionSet_subset_left (X : I → Set V) (s t : I) : adhesionSet X s(s, t) ⊆ X s :=
  Set.inter_subset_left

/-- The adhesion set `adhesionSet X s(s, t)` is contained in `X t`. -/
lemma adhesionSet_subset_right (X : I → Set V) (s t : I) : adhesionSet X s(s, t) ⊆ X t :=
  Set.inter_subset_right

/-- Torso adjacency expressed directly via `G.induce (X t)` and incident `adhesionSet`s. -/
theorem torso_adj_iff_adhesionSet {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V} {t : I}
    {u v : X t} :
    (G.torso T X t).Adj u v ↔
      (G.induce (X t)).Adj u v ∨
        (u ≠ v ∧ ∃ s : I, T.Adj t s ∧
          u.1 ∈ adhesionSet X s(t, s) ∧ v.1 ∈ adhesionSet X s(t, s)) := by
  simp only [torso_adj_iff, induce_adj, adhesionSet_mk, Set.mem_inter_iff, u.2, v.2, true_and]
  exact ⟨fun ⟨hne, h⟩ ↦ h.imp id fun hs ↦ ⟨hne, hs⟩,
    fun h ↦ h.elim (fun hadj ↦ ⟨Subtype.coe_ne_coe.mp hadj.ne, .inl hadj⟩)
      fun ⟨hne, hs⟩ ↦ ⟨hne, .inr hs⟩⟩

/-- For every neighbor `s` of `t` in `T`, `{u : X t | u.1 ∈ adhesionSet X s(t, s)}` is a clique in
`G.torso T X t`. -/
theorem isClique_torso_adhesionSet (G : SimpleGraph V) {T : SimpleGraph I} (X : I → Set V)
    {t s : I} (hadj : T.Adj t s) :
    (G.torso T X t).IsClique {u : X t | u.1 ∈ adhesionSet X s(t, s)} :=
  fun _ hu _ hv hne ↦ ⟨hne, .inr ⟨s, hadj, hu.2, hv.2⟩⟩

/-- Transporting a bag family along a graph isomorphism `e : G ≃g H` induces a canonical graph
isomorphism between torsos `G.torso T X t ≃g H.torso T (fun s ↦ e '' X s) t`. -/
def Iso.torsoIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : SimpleGraph I) (X : I → Set V) (t : I) :
    G.torso T X t ≃g H.torso T (fun s ↦ e '' X s) t where
  toEquiv :=
    { toFun := fun u ↦ ⟨e u.1, u.1, u.2, rfl⟩
      invFun := fun w ↦ ⟨e.symm w.1, by obtain ⟨v, hv, hve⟩ := w.2; simpa [← hve] using hv⟩
      left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
      right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.1) }
  map_rel_iff' {u v} := by
    change (H.torso T (fun s ↦ e '' X s) t).Adj ⟨e u.1, u.1, u.2, rfl⟩ ⟨e v.1, v.1, v.2, rfl⟩ ↔
      (G.torso T X t).Adj u v
    simp only [torso_adj_iff, ne_eq, Set.mem_image]
    refine and_congr ?_ (or_congr e.map_adj_iff (exists_congr fun s ↦
      and_congr Iff.rfl (and_congr ?_ ?_)))
    · exact ⟨fun h heq ↦ h (Subtype.ext (congrArg e (congrArg Subtype.val heq))),
        fun h heq ↦ h (Subtype.ext (e.injective (congrArg Subtype.val heq)))⟩
    · exact ⟨fun ⟨_, hx, hxe⟩ ↦ e.injective hxe ▸ hx, fun hu ↦ ⟨u.1, hu, rfl⟩⟩
    · exact ⟨fun ⟨_, hx, hxe⟩ ↦ e.injective hxe ▸ hx, fun hv ↦ ⟨v.1, hv, rfl⟩⟩

/-- Definitional evaluation of `SimpleGraph.Iso.torsoIso`. -/
lemma Iso.torsoIso_def {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : SimpleGraph I) (X : I → Set V) (t : I) (u : X t) :
    e.torsoIso T X t u = ⟨e u.1, u.1, u.2, rfl⟩ := rfl

/-- Underlying-vertex evaluation of `SimpleGraph.Iso.torsoIso`. -/
@[simp, grind =]
lemma Iso.coe_torsoIso_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : SimpleGraph I) (X : I → Set V) (t : I) (u : X t) :
    ((e.torsoIso T X t u : e '' X t) : W) = e u.1 := rfl

/-- Underlying-vertex evaluation of the inverse of `SimpleGraph.Iso.torsoIso`. -/
@[simp, grind =]
lemma Iso.coe_torsoIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (T : SimpleGraph I) (X : I → Set V) (t : I) (w : e '' X t) :
    (((e.torsoIso T X t).symm w : X t) : V) = e.symm w.1 := rfl

/-- Reindexing a bag family `(T, X)` along an index-graph isomorphism `e : T' ≃g T` induces a
canonical graph isomorphism `G.torso T' (fun s ↦ X (e s)) t' ≃g G.torso T X (e t')`. -/
def torsoReindexIso (G : SimpleGraph V) {T : SimpleGraph I} {T' : SimpleGraph J}
    (e : T' ≃g T) (X : I → Set V) (t' : J) :
    G.torso T' (fun s ↦ X (e s)) t' ≃g G.torso T X (e t') where
  toEquiv := Equiv.refl (X (e t'))
  map_rel_iff' {u v} := by
    simp only [Equiv.refl_apply, torso_adj_iff]
    refine and_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨s, hadj, hu, hv⟩
      exact ⟨e.symm s, by simpa using e.symm.map_rel_iff.mpr hadj,
        by simpa using hu, by simpa using hv⟩
    · rintro ⟨s', hadj, hu, hv⟩
      exact ⟨e s', e.map_rel_iff.mpr hadj, hu, hv⟩

/-- Forward evaluation of `SimpleGraph.torsoReindexIso`. -/
@[simp, grind =]
lemma torsoReindexIso_apply (G : SimpleGraph V) {T : SimpleGraph I} {T' : SimpleGraph J}
    (e : T' ≃g T) (X : I → Set V) (t' : J) (u : X (e t')) :
    G.torsoReindexIso e X t' u = u := rfl

/-- Inverse evaluation of `SimpleGraph.torsoReindexIso`. -/
@[simp, grind =]
lemma torsoReindexIso_symm_apply (G : SimpleGraph V) {T : SimpleGraph I} {T' : SimpleGraph J}
    (e : T' ≃g T) (X : I → Set V) (t' : J) (u : X (e t')) :
    (G.torsoReindexIso e X t').symm u = u := rfl

/-- On a finite vertex type `V`, every torso `G.torso T X t` has treewidth at most
`(X t).ncard - 1`. -/
theorem treewidth_torso_le_ncard_sub_one [Finite V] (G : SimpleGraph V) (T : SimpleGraph I)
    (X : I → Set V) (t : I) : (G.torso T X t).treewidth ≤ (X t).ncard - 1 := by
  simpa [Nat.card_coe_set_eq] using (G.torso T X t).treewidth_le_natCard_sub_one

/-- A bag family `(T, X)` of `G` has *`k`-nearly embeddable torsos* if `(T, X)` is a tree
decomposition of `G` of adhesion at most `k` whose every torso `G.torso T X t` is `k`-nearly
embeddable. -/
def HasNearlyEmbeddableTorsos (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) : Prop :=
  G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
    ∀ t : I, (G.torso T X t).IsNearlyEmbeddable k

/-- Definitional expansion of `SimpleGraph.HasNearlyEmbeddableTorsos`. -/
lemma hasNearlyEmbeddableTorsos_def (G : SimpleGraph V) (T : SimpleGraph I) (X : I → Set V)
    (k : ℕ) :
    G.HasNearlyEmbeddableTorsos T X k =
      (G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
        ∀ t : I, (G.torso T X t).IsNearlyEmbeddable k) := rfl

/-- Characterization of `SimpleGraph.HasNearlyEmbeddableTorsos` by tree decomposition, adhesion
bound `k`, and `k`-near-embeddability of every torso. -/
@[simp, grind =]
lemma hasNearlyEmbeddableTorsos_iff {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k : ℕ} :
    G.HasNearlyEmbeddableTorsos T X k ↔
      G.IsTreeDecomposition T X ∧ HasAdhesionLe T X k ∧
        ∀ t : I, (G.torso T X t).IsNearlyEmbeddable k := Iff.rfl

/-- Monotonicity of `SimpleGraph.HasNearlyEmbeddableTorsos` in the parameter `k`. -/
theorem HasNearlyEmbeddableTorsos.mono {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (h : G.HasNearlyEmbeddableTorsos T X k₁) :
    G.HasNearlyEmbeddableTorsos T X k₂ :=
  ⟨h.1, h.2.1.mono hle, fun t ↦ (h.2.2 t).mono hle⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.HasNearlyEmbeddableTorsos`. -/
theorem HasNearlyEmbeddableTorsos.anti {H G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    {k : ℕ} (hle : H ≤ G) (h : G.HasNearlyEmbeddableTorsos T X k) :
    H.HasNearlyEmbeddableTorsos T X k :=
  ⟨h.1.anti hle, h.2.1, fun t ↦ (h.2.2 t).anti (torso_mono hle T X t)⟩

/-- Any finite-index tree decomposition with `k`-nearly embeddable torsos witnesses
`G.HasMinorStructure k`. -/
theorem HasNearlyEmbeddableTorsos.hasMinorStructure [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} {k : ℕ} (h : G.HasNearlyEmbeddableTorsos T X k) :
    G.HasMinorStructure k := by
  let _ : Fintype I := Fintype.ofFinite I
  let e : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let iso : T.comap e ≃g T := { toEquiv := e, map_rel_iff' := Iff.rfl }
  refine hasMinorStructure_iff.mpr ⟨Fintype.card I, T.comap e, X ∘ e,
    h.1.comap_treeIso iso, fun _ _ hadj ↦ h.2.1 hadj, fun t ↦ ?_⟩
  exact (G.torsoReindexIso iso X t).isNearlyEmbeddable_iff.mpr (h.2.2 (e t))

/-- `G.HasMinorStructure k` holds iff `G` admits a finite-index bag family on `Fin n` satisfying
`HasNearlyEmbeddableTorsos`. -/
theorem hasMinorStructure_iff_exists_hasNearlyEmbeddableTorsos {G : SimpleGraph V} {k : ℕ} :
    G.HasMinorStructure k ↔
      ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (X : Fin n → Set V),
        G.HasNearlyEmbeddableTorsos T X k := Iff.rfl

/-- Every simple graph `G` contains $K_1$ (`completeGraph (Fin 1)`) as a minor if and only if its
vertex type `V` is nonempty. -/
theorem isMinor_completeGraph_fin1_iff_nonempty (G : SimpleGraph V) :
    IsMinor (completeGraph (Fin 1)) G ↔ Nonempty V := by
  refine ⟨fun h ↦ ?_, fun ⟨v₀⟩ ↦ ?_⟩
  · rcases (isMinor_iff _ _).mp h with ⟨B, hB⟩; obtain ⟨v, -⟩ := hB.nonempty 0; exact ⟨v⟩
  · exact IsMinor.of_injective_of_adj (f := fun _ : Fin 1 ↦ v₀)
      (fun i j _ ↦ Subsingleton.elim i j) (fun i j hadj ↦ (hadj (Subsingleton.elim i j)).elim)

/-- Base case (`t = 1`): every simple graph excluding $K_1$ (`completeGraph (Fin 1)`) as a minor
has an empty vertex set and hence admits a `0`-minor structure. -/
theorem hasMinorStructure_of_not_isMinor_completeGraph_fin1 {G : SimpleGraph V}
    (h : ¬ IsMinor (completeGraph (Fin 1)) G) : G.HasMinorStructure 0 := by
  have _ : IsEmpty V := not_nonempty_iff.mp fun hne ↦
    h ((isMinor_completeGraph_fin1_iff_nonempty G).mpr hne)
  exact (isSurfaceEmbeddable_of_card_le_three G (by simp)).isNearlyEmbeddable.hasMinorStructure

/-- Positive and negative witnesses for `HasNearlyEmbeddableTorsos` on `pathGraph 3`: the standard
two-bag decomposition has `1`-nearly embeddable torsos (adhesion `1`, two `2`-vertex bags) but
fails `0`-nearly embeddable torsos because its adhesion is `1 > 0`. -/
theorem exists_nontrivial_hasNearlyEmbeddableTorsos_and_not :
    let X : Fin 2 → Set (Fin 3) := fun i ↦ if i = 0 then {0, 1} else {1, 2}
    (pathGraph 3).HasNearlyEmbeddableTorsos (pathGraph 2) X 1 ∧
      ¬ (pathGraph 3).HasNearlyEmbeddableTorsos (pathGraph 2) X 0 := by
  intro X
  have hPDW := isPathDecompositionOfWidthLe_pathThreeBags
  have hTD : (pathGraph 3).IsTreeDecomposition (pathGraph 2) X :=
    isPathDecomposition_iff_isTreeDecomposition_pathGraph.mp hPDW.1
  have hinter : X 0 ∩ X 1 = ({1} : Set (Fin 3)) := by ext u; fin_cases u <;> simp [X]
  refine ⟨⟨hTD, fun s t hst ↦ ⟨Set.toFinite _, ?_⟩, fun t ↦ ?_⟩, fun h0 ↦ ?_⟩
  · have hne : s ≠ t := hst.ne
    fin_cases s <;> fin_cases t
    · exact (hne rfl).elim
    · change (X 0 ∩ X 1).ncard ≤ 1; rw [hinter, Set.ncard_singleton]
    · change (X 1 ∩ X 0).ncard ≤ 1; rw [Set.inter_comm, hinter, Set.ncard_singleton]
    · exact (hne rfl).elim
  · refine (isSurfaceEmbeddable_of_card_le_three _ ?_).isNearlyEmbeddable.mono (Nat.zero_le 1)
    rw [Nat.card_coe_set_eq]; exact (hPDW.2 t).2.trans (by omega)
  · have hle := (h0.2.1 (pathGraph_adj.mpr (.inl rfl) : (pathGraph 2).Adj 0 1)).2
    rw [hinter, Set.ncard_singleton] at hle; omega

end AdhesionTorsoHelpers

/-! ### Unbundled linear vortex decompositions -/

section LinearVortices

variable {V : Type*}

/-- A bag sequence `X : Fin m → Set V` is a *linear vortex decomposition of width at most `k`* of
`J` along an injective boundary sequence `Ω : Fin m ↪ V` if each bag `X i` is finite with
`(X i).ncard ≤ k + 1` and contains `Ω i`, the bags cover `V` (forcing `IsEmpty V` when `m = 0`) and
every edge of `J`, and `X` satisfies linear bag interpolation (`i ≤ j → j ≤ l → X i ∩ X l ⊆ X j`).
-/
def IsVortexDecomposition (J : SimpleGraph V) {m : ℕ} (Ω : Fin m ↪ V) (k : ℕ)
    (X : Fin m → Set V) : Prop :=
  (∀ i : Fin m, Ω i ∈ X i ∧ (X i).Finite ∧ (X i).ncard ≤ k + 1) ∧
    (⋃ i : Fin m, X i) = Set.univ ∧
    (∀ ⦃u v : V⦄, J.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
    (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j)

/-- Definitional expansion of `SimpleGraph.IsVortexDecomposition`. -/
lemma isVortexDecomposition_def (J : SimpleGraph V) {m : ℕ} (Ω : Fin m ↪ V) (k : ℕ)
    (X : Fin m → Set V) :
    J.IsVortexDecomposition Ω k X =
      ((∀ i : Fin m, Ω i ∈ X i ∧ (X i).Finite ∧ (X i).ncard ≤ k + 1) ∧
        (⋃ i : Fin m, X i) = Set.univ ∧
        (∀ ⦃u v : V⦄, J.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
        (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j)) := rfl

/-- Characterization of `SimpleGraph.IsVortexDecomposition` by boundary membership, bag size bound,
vertex cover, edge cover, and linear interpolation. -/
@[simp, grind =]
lemma isVortexDecomposition_iff {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} :
    J.IsVortexDecomposition Ω k X ↔
      (∀ i : Fin m, Ω i ∈ X i ∧ (X i).Finite ∧ (X i).ncard ≤ k + 1) ∧
        (⋃ i : Fin m, X i) = Set.univ ∧
        (∀ ⦃u v : V⦄, J.Adj u v → ∃ i : Fin m, u ∈ X i ∧ v ∈ X i) ∧
        (∀ ⦃i j l : Fin m⦄, i ≤ j → j ≤ l → X i ∩ X l ⊆ X j) := Iff.rfl

/-- Every boundary vertex `Ω i` lies in its corresponding vortex bag `X i`. -/
theorem IsVortexDecomposition.boundary_mem {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) (i : Fin m) : Ω i ∈ X i := (h.1 i).1

/-- Every bag `X i` of a linear vortex decomposition is finite. -/
theorem IsVortexDecomposition.finite_bag {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) (i : Fin m) : (X i).Finite :=
  (h.1 i).2.1

/-- Every bag `X i` of a width-`≤ k` linear vortex decomposition satisfies `(X i).ncard ≤ k + 1`. -/
theorem IsVortexDecomposition.ncard_bag_le {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) (i : Fin m) :
    (X i).ncard ≤ k + 1 := (h.1 i).2.2

/-- The bags of a linear vortex decomposition cover `Set.univ`. -/
theorem IsVortexDecomposition.iUnion_eq_univ {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) : (⋃ i : Fin m, X i) = Set.univ :=
  h.2.1

/-- Every vertex of `J` lies in at least one bag of a linear vortex decomposition. -/
theorem IsVortexDecomposition.exists_mem_of_vertex {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) (v : V) :
    ∃ i : Fin m, v ∈ X i := Set.mem_iUnion.mp (h.iUnion_eq_univ.symm ▸ Set.mem_univ v)

/-- Every edge of `J` has both endpoints in a common bag of a linear vortex decomposition. -/
theorem IsVortexDecomposition.exists_bag_of_adj {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) {u v : V} (hadj : J.Adj u v) :
    ∃ i : Fin m, u ∈ X i ∧ v ∈ X i := h.2.2.1 hadj

/-- Linear interpolation: for `i ≤ j ≤ l`, `X i ∩ X l ⊆ X j`. -/
theorem IsVortexDecomposition.inter_subset_of_le {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) {i j l : Fin m}
    (hij : i ≤ j) (hjl : j ≤ l) : X i ∩ X l ⊆ X j := h.2.2.2 hij hjl

/-- Width monotonicity of `SimpleGraph.IsVortexDecomposition`. -/
theorem IsVortexDecomposition.mono {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k₁ k₂ : ℕ}
    {X : Fin m → Set V} (hle : k₁ ≤ k₂) (h : J.IsVortexDecomposition Ω k₁ X) :
    J.IsVortexDecomposition Ω k₂ X :=
  ⟨fun i ↦ ⟨h.boundary_mem i, h.finite_bag i, (h.ncard_bag_le i).trans (by omega)⟩,
    h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj hadj,
    fun _ _ _ hij hjl ↦ h.inter_subset_of_le hij hjl⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsVortexDecomposition`. -/
theorem IsVortexDecomposition.anti {J₁ J₂ : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (hle : J₁ ≤ J₂) (h : J₂.IsVortexDecomposition Ω k X) :
    J₁.IsVortexDecomposition Ω k X :=
  ⟨h.1, h.iUnion_eq_univ, fun _ _ hadj ↦ h.exists_bag_of_adj (hle hadj),
    fun _ _ _ hij hjl ↦ h.inter_subset_of_le hij hjl⟩

/-- Any graph admitting a linear vortex decomposition has a finite vertex type. -/
theorem IsVortexDecomposition.finite {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) : Finite V :=
  Set.finite_univ_iff.mp (h.iUnion_eq_univ ▸ Set.finite_iUnion h.finite_bag)

/-- When the boundary sequence has length `m = 0`, any linear vortex decomposition forces `V` to be
empty. -/
theorem IsVortexDecomposition.isEmpty_of_eq_zero {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} {X : Fin m → Set V} (h : J.IsVortexDecomposition Ω k X) (hm : m = 0) : IsEmpty V :=
  ⟨fun v ↦ let ⟨i, _⟩ := h.exists_mem_of_vertex v; Fin.elim0 (hm ▸ i)⟩

/-- On an empty vertex type `V`, the empty bag family is a linear vortex decomposition of width at
most `k` for every `Ω : Fin m ↪ V` and every `k : ℕ`. -/
theorem isVortexDecomposition_of_isEmpty [IsEmpty V] (J : SimpleGraph V) {m : ℕ}
    (Ω : Fin m ↪ V) (k : ℕ) : J.IsVortexDecomposition Ω k (fun _ ↦ ∅) := by
  refine ⟨fun i ↦ isEmptyElim (Ω i), ?_, fun u ↦ isEmptyElim u, fun _ _ _ _ _ u ↦ isEmptyElim u⟩
  ext u; exact isEmptyElim u

/-- For positive boundary length `1 ≤ m`, `J.IsVortexDecomposition Ω k X` holds if and only if
`X` is a width-`≤ k` path decomposition of `J` containing `Ω i` in bag `X i` for every `i`. -/
theorem isVortexDecomposition_iff_isPathDecompositionOfWidthLe {J : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) {Ω : Fin m ↪ V} {k : ℕ} {X : Fin m → Set V} :
    J.IsVortexDecomposition Ω k X ↔
      J.IsPathDecompositionOfWidthLe X k ∧ ∀ i : Fin m, Ω i ∈ X i := by
  simp only [isVortexDecomposition_iff, isPathDecompositionOfWidthLe_iff, isPathDecomposition_iff]
  exact ⟨fun ⟨hb, hcov, hadj, hint⟩ ↦
      ⟨⟨⟨hm, hcov, hadj, hint⟩, fun i ↦ (hb i).2⟩, fun i ↦ (hb i).1⟩,
    fun ⟨⟨⟨_, hcov, hadj, hint⟩, hsz⟩, hmem⟩ ↦
      ⟨fun i ↦ ⟨hmem i, (hsz i).1, (hsz i).2⟩, hcov, hadj, hint⟩⟩

/-- Every linear vortex decomposition with positive boundary length `1 ≤ m` is a width-`≤ k` path
decomposition of `J`. -/
theorem IsVortexDecomposition.isPathDecompositionOfWidthLe {J : SimpleGraph V} {m : ℕ}
    {Ω : Fin m ↪ V} {k : ℕ} {X : Fin m → Set V} (hm : 1 ≤ m)
    (h : J.IsVortexDecomposition Ω k X) : J.IsPathDecompositionOfWidthLe X k :=
  ((isVortexDecomposition_iff_isPathDecompositionOfWidthLe hm).mp h).1

/-- A graph `J` with boundary sequence `Ω : Fin m ↪ V` *admits a vortex decomposition of width at
most `k`* if there exists `X : Fin m → Set V` satisfying `J.IsVortexDecomposition Ω k X`. -/
def AdmitsVortexOfWidthLe (J : SimpleGraph V) {m : ℕ} (Ω : Fin m ↪ V) (k : ℕ) : Prop :=
  ∃ X : Fin m → Set V, J.IsVortexDecomposition Ω k X

/-- Definitional expansion of `SimpleGraph.AdmitsVortexOfWidthLe`. -/
lemma admitsVortexOfWidthLe_def (J : SimpleGraph V) {m : ℕ} (Ω : Fin m ↪ V) (k : ℕ) :
    J.AdmitsVortexOfWidthLe Ω k = ∃ X : Fin m → Set V, J.IsVortexDecomposition Ω k X := rfl

/-- Characterization of `SimpleGraph.AdmitsVortexOfWidthLe` as existence of a width-`≤ k` linear
vortex decomposition along `Ω`. -/
@[simp, grind =]
lemma admitsVortexOfWidthLe_iff {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ} :
    J.AdmitsVortexOfWidthLe Ω k ↔ ∃ X : Fin m → Set V, J.IsVortexDecomposition Ω k X := Iff.rfl

/-- Width monotonicity of `SimpleGraph.AdmitsVortexOfWidthLe`. -/
theorem AdmitsVortexOfWidthLe.mono {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k₁ k₂ : ℕ}
    (hle : k₁ ≤ k₂) (h : J.AdmitsVortexOfWidthLe Ω k₁) : J.AdmitsVortexOfWidthLe Ω k₂ :=
  let ⟨X, hX⟩ := h; ⟨X, hX.mono hle⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.AdmitsVortexOfWidthLe`. -/
theorem AdmitsVortexOfWidthLe.anti {J₁ J₂ : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    (hle : J₁ ≤ J₂) (h : J₂.AdmitsVortexOfWidthLe Ω k) : J₁.AdmitsVortexOfWidthLe Ω k :=
  let ⟨X, hX⟩ := h; ⟨X, hX.anti hle⟩

/-- Any graph admitting a linear vortex decomposition of width at most `k` has a finite vertex
type. -/
theorem AdmitsVortexOfWidthLe.finite {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    (h : J.AdmitsVortexOfWidthLe Ω k) : Finite V := let ⟨_, hX⟩ := h; hX.finite

/-- Every graph admitting a linear vortex decomposition of width at most `k` (including the empty
boundary case `m = 0`) has pathwidth at most `k`. -/
theorem AdmitsVortexOfWidthLe.hasPathwidthLe {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    (h : J.AdmitsVortexOfWidthLe Ω k) : J.HasPathwidthLe k := by
  obtain ⟨X, hX⟩ := h
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · have _ : IsEmpty V := hX.isEmpty_of_eq_zero rfl
    refine hasPathwidthLe_iff.mpr ⟨1, fun _ ↦ ∅,
      ⟨⟨le_rfl, ?_, fun u ↦ isEmptyElim u, fun _ _ _ _ _ u ↦ isEmptyElim u⟩,
        fun _ ↦ ⟨Set.finite_empty, by simp⟩⟩⟩
    ext u; exact isEmptyElim u
  · exact hasPathwidthLe_iff.mpr ⟨m, X, hX.isPathDecompositionOfWidthLe hpos⟩

/-- Every graph admitting a linear vortex decomposition of width at most `k` has treewidth at most
`k`. -/
theorem AdmitsVortexOfWidthLe.hasTreewidthLe {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V} {k : ℕ}
    (h : J.AdmitsVortexOfWidthLe Ω k) : J.HasTreewidthLe k := h.hasPathwidthLe.hasTreewidthLe

/-- On a finite vertex type `V`, admitting a width-`≤ k` vortex decomposition implies
`J.pathwidth ≤ k`. -/
theorem AdmitsVortexOfWidthLe.pathwidth_le [Finite V] {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} (h : J.AdmitsVortexOfWidthLe Ω k) : J.pathwidth ≤ k :=
  pathwidth_le_iff.mpr h.hasPathwidthLe

/-- On a finite vertex type `V`, admitting a width-`≤ k` vortex decomposition implies
`J.treewidth ≤ k`. -/
theorem AdmitsVortexOfWidthLe.treewidth_le [Finite V] {J : SimpleGraph V} {m : ℕ} {Ω : Fin m ↪ V}
    {k : ℕ} (h : J.AdmitsVortexOfWidthLe Ω k) : J.treewidth ≤ k :=
  treewidth_le_iff_hasTreewidthLe.mpr h.hasTreewidthLe

/-- Endpoint boundary embedding `Ω = (0, 2) : Fin 2 ↪ Fin 3` for `pathGraph 3`. -/
def pathThreeEndBoundary : Fin 2 ↪ Fin 3 where
  toFun i := if i = 0 then 0 else 2
  inj' i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢

/-- Evaluation of `SimpleGraph.pathThreeEndBoundary`. -/
@[simp, grind =]
lemma pathThreeEndBoundary_apply (i : Fin 2) :
    pathThreeEndBoundary i = if i = 0 then 0 else 2 := rfl

/-- Positive witness: `pathGraph 3` with endpoint boundary `(0, 2)` admits a width-`1` linear
vortex decomposition `X 0 = {0, 1}`, `X 1 = {1, 2}`. -/
theorem isVortexDecomposition_pathGraph_three :
    (pathGraph 3).IsVortexDecomposition pathThreeEndBoundary 1
      (fun i ↦ if i = 0 then {0, 1} else {1, 2}) :=
  (isVortexDecomposition_iff_isPathDecompositionOfWidthLe (by decide)).mpr
    ⟨isPathDecompositionOfWidthLe_pathThreeBags, fun i ↦ by fin_cases i <;> simp⟩

/-- Negative witness on `IsVortexDecomposition`: the empty bag family fails on `pathGraph 3` with
boundary `(0, 2)` for every width `k`. -/
theorem not_isVortexDecomposition_empty_pathGraph_three (k : ℕ) :
    ¬ (pathGraph 3).IsVortexDecomposition pathThreeEndBoundary k (fun _ ↦ ∅) :=
  fun h ↦ h.boundary_mem 0

/-- Positive witness on `AdmitsVortexOfWidthLe`: `pathGraph 3` admits a width-`1` vortex
decomposition along `(0, 2)`. -/
theorem admitsVortexOfWidthLe_one_pathGraph_three :
    (pathGraph 3).AdmitsVortexOfWidthLe pathThreeEndBoundary 1 :=
  ⟨_, isVortexDecomposition_pathGraph_three⟩

/-- Negative witness on `AdmitsVortexOfWidthLe`: `pathGraph 3` does not admit a width-`0` vortex
decomposition along `(0, 2)` since `(pathGraph 3).treewidth = 1`. -/
theorem not_admitsVortexOfWidthLe_zero_pathGraph_three :
    ¬ (pathGraph 3).AdmitsVortexOfWidthLe pathThreeEndBoundary 0 := fun h ↦ by
  have htw := h.treewidth_le; rw [treewidth_pathGraph_three] at htw; omega

/-- Genuine nonempty-vortex (`p = 1`, apex-free) witness for `SimpleGraph.IsNearlyEmbeddable` on
`pathGraph 4` at `k = 1`: `V₀ = {0, 1, 2}` embeds into `triangleSphere`, and `W 0 = {1, 2, 3}`
attaches along face `true` with interior vertex `3 ∈ W 0 \ V₀`, boundary `W 0 ∩ V₀ = {1, 2}`, and
a synchronized width-`1` path decomposition of `pathGraph 4` induced on `W 0`. -/
theorem isNearlyEmbeddable_with_vortex_witness :
    (pathGraph 4).IsNearlyEmbeddable 1 ∧
      ∃ (V₀ : Set (Fin 4)) (W : Fin 1 → Set (Fin 4))
        (S : TauCeti.SurfaceModel.{0, 0, 0}) (ι : V₀ ↪ S.graph.V) (f : Fin 1 ↪ S.Face),
        (W 0).Nonempty ∧ (W 0 \ V₀).Nonempty ∧ (W 0 ∩ V₀).Nonempty ∧
        V₀ ∪ (⋃ i, W i) = Set.univ ∧
        S.IsClosed ∧ (2 : ℤ) - S.eulerChar ≤ 1 ∧ (∀ c : S.Face, 3 ≤ S.sides c) ∧
        Nat.card S.graph.V ≤ max 3 V₀.ncard ∧
        (∀ ⦃u v : Fin 4⦄, (pathGraph 4).Adj u v →
          (∃ (hu : u ∈ V₀) (hv : v ∈ V₀) (e : S.graph.E),
            S.graph.src e = ι ⟨u, hu⟩ ∧ S.graph.tgt e = ι ⟨v, hv⟩) ∨
          ∃ i : Fin 1, u ∈ W i ∧ v ∈ W i) ∧
        ∀ i : Fin 1, ∃ Y : Fin (S.sides (f i)) → Set (W i),
          ((pathGraph 4).induce (W i)).IsPathDecompositionOfWidthLe Y 1 ∧
          (∀ (u : Fin 4), u ∈ W i → ∀ (hu₀ : u ∈ V₀),
            ∃ j : Fin (S.sides (f i)), S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩) ∧
          (∀ (j : Fin (S.sides (f i))) (u : Fin 4) (hu : u ∈ W i) (hu₀ : u ∈ V₀),
            S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩ → ⟨u, hu⟩ ∈ Y j) := by
  let S := TauCeti.SurfaceModel.triangleSphere
  let V₀ : Set (Fin 4) := {x : Fin 4 | x.val < 3}
  let W : Fin 1 → Set (Fin 4) := fun _ ↦ {x : Fin 4 | 0 < x.val}
  let ι : V₀ ↪ S.graph.V :=
    ⟨fun x ↦ ⟨x.1.val, x.2⟩, fun _ _ h ↦ Subtype.ext (Fin.ext (congrArg (Fin.val : Fin 3 → ℕ) h))⟩
  let f : Fin 1 ↪ S.Face := ⟨fun _ ↦ true, fun _ _ _ ↦ Subsingleton.elim _ _⟩
  have hcov : V₀ ∪ (⋃ i, W i) = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true, V₀, W,
      Set.mem_ofPred_eq]
    by_cases hx : x.val < 3
    · exact .inl hx
    · exact .inr ⟨0, by omega⟩
  have hadj : ∀ ⦃u v : Fin 4⦄, (pathGraph 4).Adj u v →
      (∃ (hu : u ∈ V₀) (hv : v ∈ V₀) (e : S.graph.E),
        S.graph.src e = ι ⟨u, hu⟩ ∧ S.graph.tgt e = ι ⟨v, hv⟩) ∨
      ∃ i : Fin 1, u ∈ W i ∧ v ∈ W i := by
    intro u v huv; rw [pathGraph_adj] at huv
    by_cases hu : u.val < 3
    · by_cases hv : v.val < 3
      · have hne : ι ⟨u, hu⟩ ≠ ι ⟨v, hv⟩ := fun h ↦ by
          have : u.val = v.val := congrArg (Fin.val : Fin 3 → ℕ) h; omega
        obtain ⟨e, hsrc, htgt⟩ := TauCeti.SurfaceModel.exists_dart_triangleSphere hne
        exact .inl ⟨hu, hv, e, hsrc, htgt⟩
      · exact .inr ⟨0, by change 0 < u.val; omega, by change 0 < v.val; omega⟩
    · exact .inr ⟨0, by change 0 < u.val; omega, by change 0 < v.val; omega⟩
  have hcorner : ∀ j : Fin 3, S.cornerVertex ⟨true, j⟩ = j := fun j ↦ by
    rw [← TauCeti.PolygonalComplex.src_outgoing, TauCeti.PolygonalComplex.outgoing_def]
    fin_cases j <;> rfl
  have hvort : ∀ i : Fin 1, ∃ Y : Fin (S.sides (f i)) → Set (W i),
      ((pathGraph 4).induce (W i)).IsPathDecompositionOfWidthLe Y 1 ∧
      (∀ (u : Fin 4), u ∈ W i → ∀ (hu₀ : u ∈ V₀),
        ∃ j : Fin (S.sides (f i)), S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩) ∧
      (∀ (j : Fin (S.sides (f i))) (u : Fin 4) (hu : u ∈ W i) (hu₀ : u ∈ V₀),
        S.cornerVertex ⟨f i, j⟩ = ι ⟨u, hu₀⟩ → ⟨u, hu⟩ ∈ Y j) := by
    intro i; obtain rfl : i = 0 := Subsingleton.elim i 0
    let Y : Fin 3 → Set (W 0) := fun
      | 0 => {⟨1, by decide⟩}
      | 1 => {⟨1, by decide⟩, ⟨2, by decide⟩}
      | 2 => {⟨2, by decide⟩, ⟨3, by decide⟩}
    refine ⟨Y, ⟨⟨by decide, ?_, ?_, ?_⟩, fun j ↦ ⟨Set.toFinite _, ?_⟩⟩, ?_, ?_⟩
    · ext ⟨x, hx⟩; simp only [Set.mem_univ, iff_true]
      have hx' : 0 < x.val := hx
      fin_cases x
      · exact (Nat.lt_irrefl 0 hx').elim
      · exact Set.mem_iUnion.mpr ⟨(1 : Fin 3), by simp [Y]⟩
      · exact Set.mem_iUnion.mpr ⟨(1 : Fin 3), by simp [Y]⟩
      · exact Set.mem_iUnion.mpr ⟨(2 : Fin 3), by simp [Y]⟩
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
      change (pathGraph 4).Adj u v at huv; rw [pathGraph_adj] at huv
      have hu' : 0 < u.val := hu; have hv' : 0 < v.val := hv
      fin_cases u <;> fin_cases v <;> simp at hu' hv' huv
      exacts [⟨(1 : Fin 3), by simp [Y], by simp [Y]⟩, ⟨(1 : Fin 3), by simp [Y], by simp [Y]⟩,
        ⟨(2 : Fin 3), by simp [Y], by simp [Y]⟩, ⟨(2 : Fin 3), by simp [Y], by simp [Y]⟩]
    · intro a b c hab hbc x ⟨hxa, hxc⟩
      have hab' := Fin.le_def.mp hab; have hbc' := Fin.le_def.mp hbc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at hab' hbc'
      all_goals try exact hxa
      all_goals try exact hxc
      · simp only [Y, Set.mem_singleton_iff, Set.mem_insert_iff] at hxa hxc
        rcases hxc with h | h <;> rw [hxa] at h
        · exact absurd (congrArg Subtype.val h) (by decide)
        · exact absurd (congrArg Subtype.val h) (by decide)
    · fin_cases j
      · change ({(⟨1, by decide⟩ : W 0)} : Set (W 0)).ncard ≤ 2; rw [Set.ncard_singleton]; omega
      · change ({(⟨1, by decide⟩ : W 0), ⟨2, by decide⟩} : Set (W 0)).ncard ≤ 2
        exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
      · change ({(⟨2, by decide⟩ : W 0), ⟨3, by decide⟩} : Set (W 0)).ncard ≤ 2
        exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    · intro u _ hu₀; exact ⟨(⟨u.val, hu₀⟩ : Fin 3), hcorner ⟨u.val, hu₀⟩⟩
    · intro j u hu hu₀ hcor
      have hcor' : (j : Fin 3) = ⟨u.val, hu₀⟩ := (hcorner j).symm.trans hcor
      have hu1 : 0 < u.val := hu; have hu3 : u.val < 3 := hu₀
      fin_cases u <;> simp at hu1 hu3
      · change ⟨1, hu⟩ ∈ Y j; rw [hcor']; simp [Y]
      · change ⟨2, hu⟩ ∈ Y j; rw [hcor']; simp [Y]
  have hχ : (2 : ℤ) - S.eulerChar ≤ 1 := by simp [S]
  have hs : ∀ c : S.Face, 3 ≤ S.sides c := fun _ ↦ by simp [S]
  have hV : Nat.card S.graph.V ≤ max 3 V₀.ncard := by
    rw [TauCeti.SurfaceModel.natCard_vert_triangleSphere]; exact le_max_left 3 _
  have hNE : (pathGraph 4).IsNearlyEmbeddable 1 :=
    ⟨∅, V₀, 1, W, S, ι, f, Set.finite_empty, by simp, le_rfl, Set.empty_disjoint _,
      fun _ ↦ Set.empty_disjoint _, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
      by simpa using hcov, TauCeti.SurfaceModel.isClosed_triangleSphere, hχ, hs, hV,
      fun _ _ huv ↦ (hadj huv).elim (fun h ↦ .inr (.inr (.inl h))) (fun h ↦ .inr (.inr (.inr h))),
      hvort⟩
  exact ⟨hNE, V₀, W, S, ι, f, ⟨3, by decide⟩, ⟨3, by decide, by decide⟩, ⟨1, by decide, by decide⟩,
    hcov, TauCeti.SurfaceModel.isClosed_triangleSphere, hχ, hs, hV, hadj, hvort⟩

end LinearVortices

/-! ### Gluing trees and torso treewidth bounds -/

section TorsoTreewidthGluing

variable {V I : Type*}

/-- Disjoint union of a family of graphs `(F s)_{s ∈ I}` augmented with one cross-fiber edge
between `⟨s₁, attach s₁ s₂⟩` and `⟨s₂, attach s₂ s₁⟩` for every edge `T.Adj s₁ s₂`. -/
def gluedTree {J : I → Type*} (T : SimpleGraph I) (F : ∀ s : I, SimpleGraph (J s))
    (attach : ∀ s : I, I → J s) : SimpleGraph (Σ s : I, J s) where
  Adj
    | ⟨s₁, x₁⟩, ⟨s₂, x₂⟩ =>
      (∃ h : s₁ = s₂, (F s₁).Adj x₁ (h ▸ x₂)) ∨
        (T.Adj s₁ s₂ ∧ x₁ = attach s₁ s₂ ∧ x₂ = attach s₂ s₁)
  symm := ⟨by
    rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ (⟨rfl, hadj⟩ | ⟨hadj, hx₁, hx₂⟩)
    · exact .inl ⟨rfl, hadj.symm⟩
    · exact .inr ⟨hadj.symm, hx₂, hx₁⟩⟩
  loopless := ⟨by
    rintro ⟨s, x⟩ (⟨h, hadj⟩ | ⟨hadj, -, -⟩)
    · obtain rfl : h = rfl := Subsingleton.elim _ _
      exact (F s).loopless.irrefl x hadj
    · exact T.loopless.irrefl s hadj⟩

/-- Definitional expansion of `SimpleGraph.gluedTree`. -/
lemma gluedTree_def {J : I → Type*} (T : SimpleGraph I) (F : ∀ s : I, SimpleGraph (J s))
    (attach : ∀ s : I, I → J s) :
    gluedTree T F attach =
      { Adj := fun ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ↦
          (∃ h : s₁ = s₂, (F s₁).Adj x₁ (h ▸ x₂)) ∨
            (T.Adj s₁ s₂ ∧ x₁ = attach s₁ s₂ ∧ x₂ = attach s₂ s₁)
        symm := (gluedTree T F attach).symm
        loopless := (gluedTree T F attach).loopless } := rfl

/-- Adjacency characterization for `SimpleGraph.gluedTree`: two sigma vertices are adjacent either
within the same fiber `F s₁` or across an edge `T.Adj s₁ s₂` at their attachment points. -/
@[simp, grind =]
lemma gluedTree_adj {J : I → Type*} (T : SimpleGraph I) (F : ∀ s : I, SimpleGraph (J s))
    (attach : ∀ s : I, I → J s) (s₁ s₂ : I) (x₁ : J s₁) (x₂ : J s₂) :
    (gluedTree T F attach).Adj ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ↔
      (∃ h : s₁ = s₂, (F s₁).Adj x₁ (h ▸ x₂)) ∨
        (T.Adj s₁ s₂ ∧ x₁ = attach s₁ s₂ ∧ x₂ = attach s₂ s₁) := Iff.rfl

/-- Canonical graph homomorphism embedding the `s`-th fiber `F s` into `gluedTree T F attach`. -/
def gluedTreeFiberHom {J : I → Type*} (T : SimpleGraph I) (F : ∀ s : I, SimpleGraph (J s))
    (attach : ∀ s : I, I → J s) (s : I) : F s →g gluedTree T F attach where
  toFun x := ⟨s, x⟩
  map_rel' hadj := .inl ⟨rfl, hadj⟩

/-- Evaluation of `SimpleGraph.gluedTreeFiberHom`. -/
@[simp, grind =]
lemma gluedTreeFiberHom_apply {J : I → Type*} (T : SimpleGraph I)
    (F : ∀ s : I, SimpleGraph (J s)) (attach : ∀ s : I, I → J s) (s : I) (x : J s) :
    gluedTreeFiberHom T F attach s x = ⟨s, x⟩ := rfl

/-- `gluedTree T F attach` is connected whenever `T` and every fiber `F s` are connected. -/
theorem connected_gluedTree {J : I → Type*} {T : SimpleGraph I}
    {F : ∀ s : I, SimpleGraph (J s)} {attach : ∀ s : I, I → J s}
    (hT : T.Connected) (hF : ∀ s : I, (F s).Connected) :
    (gluedTree T F attach).Connected := by
  obtain ⟨s₀⟩ := hT.nonempty; obtain ⟨x₀⟩ := (hF s₀).nonempty
  have _ : Nonempty (Σ s : I, J s) := ⟨⟨s₀, x₀⟩⟩
  refine ⟨fun ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hT.preconnected s₁ s₂
  induction p with
  | nil => exact ((hF _).preconnected x₁ x₂).map (gluedTreeFiberHom T F attach _)
  | @cons a b _ hab _ ih =>
    have h1 : (gluedTree T F attach).Reachable ⟨a, x₁⟩ ⟨a, attach a b⟩ :=
      ((hF a).preconnected x₁ (attach a b)).map (gluedTreeFiberHom T F attach a)
    have h2 : (gluedTree T F attach).Reachable ⟨a, attach a b⟩ ⟨b, attach b a⟩ :=
      Adj.reachable (.inr ⟨hab, rfl, rfl⟩)
    exact (h1.trans h2).trans (ih (attach b a) x₂)

private lemma reachable_of_map_eq_or_adj {U W : Type*} {G : SimpleGraph U} {H : SimpleGraph W}
    (f : U → W) (hf : ∀ ⦃u v : U⦄, G.Adj u v → f u = f v ∨ H.Adj (f u) (f v))
    {u v : U} (hr : G.Reachable u v) : H.Reachable (f u) (f v) := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => exact Reachable.rfl
  | @cons _ _ _ hab _ ih =>
    rcases hf hab with heq | hadj
    · exact heq ▸ ih
    · exact hadj.reachable.trans ih

private lemma snd_concat_of_ne {T : SimpleGraph I} {s₀ t₁ t₂ : I}
    (p : T.Walk s₀ t₁) (hne : s₀ ≠ t₁) (hadj : T.Adj t₁ t₂) : (p.concat hadj).snd = p.snd := by
  cases p with
  | nil => exact (hne rfl).elim
  | cons _ _ => simp only [Walk.concat_cons, Walk.snd_cons]

/-- Retraction of `Σ s : I, J s` onto fiber `J s₀`, acting as the identity on `J s₀` and sending
`⟨s, y⟩` (`s ≠ s₀`) to the attachment vertex in `J s₀` of the first step from `s₀` toward `s` in
the tree `T`. -/
noncomputable def gluedTreeRetract {J : I → Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (attach : ∀ s : I, I → J s) (s₀ : I) : (Σ s : I, J s) → J s₀ :=
  fun ⟨s, y⟩ ↦ by
    classical
    exact if hs : s = s₀ then hs ▸ y
      else attach s₀ (Classical.choose (hT.connected s₀ s).exists_isPath).snd

/-- Definitional expansion of `SimpleGraph.gluedTreeRetract`. -/
lemma gluedTreeRetract_def {J : I → Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (attach : ∀ s : I, I → J s) (s₀ : I) (s : I) (y : J s) :
    gluedTreeRetract hT attach s₀ ⟨s, y⟩ =
      (by classical
        exact if hs : s = s₀ then hs ▸ y
          else attach s₀ (Classical.choose (hT.connected s₀ s).exists_isPath).snd) := rfl

/-- On its target fiber `s₀`, `SimpleGraph.gluedTreeRetract` acts as the identity. -/
@[simp, grind =]
lemma gluedTreeRetract_same {J : I → Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (attach : ∀ s : I, I → J s) (s₀ : I) (y : J s₀) :
    gluedTreeRetract hT attach s₀ ⟨s₀, y⟩ = y := by
  simp only [gluedTreeRetract, dite_true]

/-- On any fiber `s ≠ s₀`, `gluedTreeRetract` evaluates to the attachment vertex of the first step
along the unique path in `T` from `s₀` to `s`. -/
lemma gluedTreeRetract_of_ne {J : I → Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (attach : ∀ s : I, I → J s) {s₀ s : I} (hs : s ≠ s₀) (y : J s) :
    gluedTreeRetract hT attach s₀ ⟨s, y⟩ =
      attach s₀ (Classical.choose (hT.connected s₀ s).exists_isPath).snd := by
  simp only [gluedTreeRetract, hs, dite_false]

/-- On an adjacent fiber `T.Adj s₀ u`, `gluedTreeRetract` evaluates to `attach s₀ u`. -/
lemma gluedTreeRetract_of_adj {J : I → Type*} {T : SimpleGraph I} (hT : T.IsTree)
    (attach : ∀ s : I, I → J s) {s₀ u : I} (hadj : T.Adj s₀ u) (y : J u) :
    gluedTreeRetract hT attach s₀ ⟨u, y⟩ = attach s₀ u := by
  rw [gluedTreeRetract_of_ne hT attach (T.ne_of_adj hadj).symm y]
  have hp := Classical.choose_spec (hT.connected s₀ u).exists_isPath
  exact congrArg (attach s₀)
    (hT.isAcyclic.eq_snd_of_adj_start hp hadj (Walk.end_mem_support _)).symm

/-- Gluing a family of trees `(F s)_{s ∈ I}` across a host tree `T` via single cross-fiber edges
yields a tree. -/
theorem isTree_gluedTree {J : I → Type*} {T : SimpleGraph I}
    {F : ∀ s : I, SimpleGraph (J s)} {attach : ∀ s : I, I → J s}
    (hT : T.IsTree) (hF : ∀ s : I, (F s).IsTree) : (gluedTree T F attach).IsTree := by
  refine ⟨connected_gluedTree hT.connected (fun s ↦ (hF s).connected), ?_⟩
  rw [isAcyclic_iff_forall_adj_isBridge]
  rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ hadj; rw [isBridge_iff]
  rcases hadj with ⟨rfl, hadjF⟩ | ⟨hadjT, rfl, rfl⟩
  · intro hr; let ρ := gluedTreeRetract hT attach s₁
    have hstep : ∀ ⦃w₁ w₂ : Σ s : I, J s⦄,
        ((gluedTree T F attach).deleteEdges {s(⟨s₁, x₁⟩, ⟨s₁, x₂⟩)}).Adj w₁ w₂ →
        ρ w₁ = ρ w₂ ∨ ((F s₁).deleteEdges {s(x₁, x₂)}).Adj (ρ w₁) (ρ w₂) := by
      rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ hw; rw [deleteEdges_adj, Set.mem_singleton_iff] at hw
      rcases hw with ⟨⟨rfl, hF'⟩ | ⟨hT', rfl, rfl⟩, hne_edge⟩
      · by_cases ht : t₁ = s₁
        · subst ht; right
          simp only [ρ, gluedTreeRetract_same, deleteEdges_adj, Set.mem_singleton_iff]
          exact ⟨hF', fun heq ↦ hne_edge (by
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [rfl, Sym2.eq_swap])⟩
        · left; simp only [ρ, gluedTreeRetract_of_ne hT attach ht]
      · left
        by_cases ht₁ : t₁ = s₁
        · subst ht₁; simp only [ρ, gluedTreeRetract_same, gluedTreeRetract_of_adj hT attach hT']
        · by_cases ht₂ : t₂ = s₁
          · subst ht₂
            simp only [ρ, gluedTreeRetract_same, gluedTreeRetract_of_adj hT attach hT'.symm]
          · have hp₁ := Classical.choose_spec (hT.connected s₁ t₁).exists_isPath
            have hp₂ := Classical.choose_spec (hT.connected s₁ t₂).exists_isPath
            have hsnd : (Classical.choose (hT.connected s₁ t₁).exists_isPath).snd =
                (Classical.choose (hT.connected s₁ t₂).exists_isPath).snd := by
              by_cases hm : t₁ ∈ (Classical.choose (hT.connected s₁ t₂).exists_isPath).support
              · rw [hT.isAcyclic.path_concat hp₁ hp₂ hT' hm, snd_concat_of_ne _ (Ne.symm ht₁)]
              · have hm₂ := hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath
                  hp₁ hp₂ hT' hm
                rw [hT.isAcyclic.path_concat hp₂ hp₁ hT'.symm hm₂,
                  snd_concat_of_ne _ (Ne.symm ht₂)]
            simp only [ρ, gluedTreeRetract_of_ne hT attach ht₁,
              gluedTreeRetract_of_ne hT attach ht₂, hsnd]
    have hr' := reachable_of_map_eq_or_adj ρ hstep hr
    simp only [ρ, gluedTreeRetract_same] at hr'
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp (hF s₁).isAcyclic hadjF)) hr'
  · intro hr
    have hstep : ∀ ⦃w₁ w₂ : Σ s : I, J s⦄,
        ((gluedTree T F attach).deleteEdges
          {s(⟨s₁, attach s₁ s₂⟩, ⟨s₂, attach s₂ s₁⟩)}).Adj w₁ w₂ →
        w₁.1 = w₂.1 ∨ (T.deleteEdges {s(s₁, s₂)}).Adj w₁.1 w₂.1 := by
      rintro ⟨t₁, y₁⟩ ⟨t₂, y₂⟩ hw; rw [deleteEdges_adj, Set.mem_singleton_iff] at hw
      rcases hw with ⟨⟨rfl, -⟩ | ⟨hT', rfl, rfl⟩, hne_edge⟩
      · exact .inl rfl
      · right; rw [deleteEdges_adj, Set.mem_singleton_iff]
        exact ⟨hT', fun heq ↦ hne_edge (by
          rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [rfl, Sym2.eq_swap])⟩
    exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic hadjT))
      (reachable_of_map_eq_or_adj Sigma.fst hstep hr)

/-- The glued bag family on `Σ s : I, J s` lifting each torso bag `Y s x ⊆ X s` to `Set V`. -/
def gluedTorsoBag {X : I → Set V} {J : I → Type*} (Y : ∀ s : I, J s → Set (X s))
    (z : Σ s : I, J s) : Set V := Subtype.val '' Y z.1 z.2

/-- Definitional expansion of `SimpleGraph.gluedTorsoBag`. -/
lemma gluedTorsoBag_def {X : I → Set V} {J : I → Type*} (Y : ∀ s : I, J s → Set (X s))
    (z : Σ s : I, J s) : gluedTorsoBag Y z = Subtype.val '' Y z.1 z.2 := rfl

/-- Membership characterization for `SimpleGraph.gluedTorsoBag`: a vertex `v` lies in
`gluedTorsoBag Y z` if and only if `v ∈ X z.1` and `⟨v, hv⟩ ∈ Y z.1 z.2`. -/
@[simp, grind =]
lemma mem_gluedTorsoBag_iff {X : I → Set V} {J : I → Type*} {Y : ∀ s : I, J s → Set (X s)}
    {z : Σ s : I, J s} {v : V} :
    v ∈ gluedTorsoBag Y z ↔ ∃ hv : v ∈ X z.1, ⟨v, hv⟩ ∈ Y z.1 z.2 :=
  ⟨fun ⟨u, hu, hvu⟩ ↦ ⟨hvu ▸ u.2, by cases u; cases hvu; exact hu⟩,
    fun ⟨hv, hY⟩ ↦ ⟨⟨v, hv⟩, hY, rfl⟩⟩

/-- Gluing tree decompositions `(F s, Y s)` of every torso `G.torso T X s` along attachment maps
covering each incident adhesion produces a tree decomposition of `G`. -/
theorem isTreeDecomposition_gluedTorso {G : SimpleGraph V} {T : SimpleGraph I} {X : I → Set V}
    (hTD : G.IsTreeDecomposition T X) {J : I → Type*} {F : ∀ s : I, SimpleGraph (J s)}
    {Y : ∀ s : I, J s → Set (X s)}
    (hsub : ∀ s : I, (G.torso T X s).IsTreeDecomposition (F s) (Y s))
    (attach : ∀ s : I, I → J s)
    (hattach : ∀ ⦃s s' : I⦄, T.Adj s s' → {u : X s | u.1 ∈ X s'} ⊆ Y s (attach s s')) :
    G.IsTreeDecomposition (gluedTree T F attach) (gluedTorsoBag Y) := by
  classical
  refine isTreeDecomposition_iff.mpr
    ⟨isTree_gluedTree hTD.isTree (fun s ↦ (hsub s).isTree), ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_iUnion, mem_gluedTorsoBag_iff, Set.mem_univ, iff_true]
    obtain ⟨s, hs⟩ := hTD.exists_mem_of_vertex v
    obtain ⟨x, hx⟩ := (hsub s).exists_mem_of_vertex ⟨v, hs⟩
    exact ⟨⟨s, x⟩, hs, hx⟩
  · intro u v hadj
    obtain ⟨s, hu, hv⟩ := hTD.exists_bag_of_adj hadj
    have htorso : (G.torso T X s).Adj ⟨u, hu⟩ ⟨v, hv⟩ := induce_le_torso G T X s hadj
    obtain ⟨x, hux, hvx⟩ := (hsub s).exists_bag_of_adj htorso
    exact ⟨⟨s, x⟩, mem_gluedTorsoBag_iff.mpr ⟨hu, hux⟩, mem_gluedTorsoBag_iff.mpr ⟨hv, hvx⟩⟩
  · intro v
    let Tv := T.induce {s : I | v ∈ X s}
    let Fv : ∀ s : {s : I | v ∈ X s}, SimpleGraph {x : J s.1 | ⟨v, s.2⟩ ∈ Y s.1 x} :=
      fun s ↦ (F s.1).induce {x : J s.1 | ⟨v, s.2⟩ ∈ Y s.1 x}
    let av : ∀ s : {s : I | v ∈ X s}, {s : I | v ∈ X s} → {x : J s.1 | ⟨v, s.2⟩ ∈ Y s.1 x} :=
      fun s₁ s₂ ↦
        if h : T.Adj s₁.1 s₂.1 then ⟨attach s₁.1 s₂.1, hattach h s₂.2⟩
        else ⟨Classical.choose ((hsub s₁.1).exists_mem_of_vertex ⟨v, s₁.2⟩),
          Classical.choose_spec ((hsub s₁.1).exists_mem_of_vertex ⟨v, s₁.2⟩)⟩
    have hconn : (gluedTree Tv Fv av).Connected :=
      connected_gluedTree (hTD.connected_fiber v)
        (fun s ↦ (hsub s.1).connected_fiber ⟨v, s.2⟩)
    let φ : gluedTree Tv Fv av →g
        (gluedTree T F attach).induce {z : Σ s : I, J s | v ∈ gluedTorsoBag Y z} :=
      { toFun := fun ⟨s, x⟩ ↦ ⟨⟨s.1, x.1⟩, mem_gluedTorsoBag_iff.mpr ⟨s.2, x.2⟩⟩
        map_rel' := by
          rintro ⟨s₁, x₁⟩ ⟨s₂, x₂⟩ (⟨rfl, hadj⟩ | ⟨hadj, rfl, rfl⟩)
          · exact .inl ⟨rfl, hadj⟩
          · have h1 : T.Adj s₁.1 s₂.1 := hadj; have h2 : T.Adj s₂.1 s₁.1 := h1.symm
            exact .inr ⟨h1, by simp only [av, h1, dite_true], by simp only [av, h2, dite_true]⟩ }
    rintro ⟨⟨s₁, x₁⟩, h1⟩ ⟨⟨s₂, x₂⟩, h2⟩
    obtain ⟨hs₁, hx₁⟩ := mem_gluedTorsoBag_iff.mp h1
    obtain ⟨hs₂, hx₂⟩ := mem_gluedTorsoBag_iff.mp h2
    exact (hconn.preconnected ⟨⟨s₁, hs₁⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨s₂, hs₂⟩, ⟨x₂, hx₂⟩⟩).map φ

/-- If every torso tree decomposition `(F s, Y s)` has width at most `w`, then the glued torso
decomposition also has width at most `w`. -/
theorem isTreeDecompositionOfWidthLe_gluedTorso {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {J : I → Type*}
    {F : ∀ s : I, SimpleGraph (J s)} {Y : ∀ s : I, J s → Set (X s)} {w : ℕ}
    (hsub : ∀ s : I, (G.torso T X s).IsTreeDecompositionOfWidthLe (F s) (Y s) w)
    (attach : ∀ s : I, I → J s)
    (hattach : ∀ ⦃s s' : I⦄, T.Adj s s' → {u : X s | u.1 ∈ X s'} ⊆ Y s (attach s s')) :
    G.IsTreeDecompositionOfWidthLe (gluedTree T F attach) (gluedTorsoBag Y) w := by
  refine ⟨isTreeDecomposition_gluedTorso hTD (fun s ↦ (hsub s).1) attach hattach, ?_⟩
  rintro ⟨s, x⟩; obtain ⟨hfin, hcard⟩ := (hsub s).2 x
  refine ⟨hfin.image Subtype.val, ?_⟩
  simpa only [gluedTorsoBag_def, Set.ncard_image_of_injective _ Subtype.val_injective] using hcard

/-- If `(T, X)` is a finite-index tree decomposition of `G` and every nonempty torso `G.torso T X s`
has treewidth at most `w`, then `G` has treewidth at most `w`. -/
theorem hasTreewidthLe_of_torso_hasTreewidthLe [Finite I] {G : SimpleGraph V} {T : SimpleGraph I}
    {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {w : ℕ}
    (htw : ∀ s : I, (X s).Nonempty → (G.torso T X s).HasTreewidthLe w) : G.HasTreewidthLe w := by
  classical
  have hex : ∀ s : I, ∃ (m : ℕ) (Fs : SimpleGraph (Fin m)) (Ys : Fin m → Set (X s)),
      (G.torso T X s).IsTreeDecompositionOfWidthLe Fs Ys w := by
    intro s
    by_cases hne : (X s).Nonempty
    · exact htw s hne
    · have his : IsEmpty (X s) := ⟨fun u ↦ hne ⟨u.1, u.2⟩⟩
      refine ⟨1, ⊥, fun _ ↦ Set.univ, (G.torso T X s).isTreeDecomposition_trivial, fun _ ↦ ?_⟩
      rw [Set.univ_eq_empty_iff.mpr his]; exact ⟨Set.finite_empty, by simp⟩
  choose m F Y hsub using hex
  have hfinX : ∀ s : I, Finite (X s) := fun s ↦ by
    have huniv : (Set.univ : Set (X s)).Finite := by
      rw [← (hsub s).1.iUnion_eq_univ]; exact Set.finite_iUnion fun x ↦ ((hsub s).2 x).1
    exact Set.finite_univ_iff.mp huniv
  have hat_ex : ∀ (s s' : I), ∃ x : Fin (m s),
      T.Adj s s' → {u : X s | u.1 ∈ X s'} ⊆ Y s x := by
    intro s s'; have _ : Finite (X s) := hfinX s
    by_cases hadj : T.Adj s s'
    · obtain ⟨x, hx⟩ := (hsub s).1.exists_subset_bag_of_isClique
        (Set.toFinite _) (isClique_torso_of_adj G X hadj)
      exact ⟨x, fun _ ↦ hx⟩
    · obtain ⟨x⟩ := (hsub s).1.isTree.connected.nonempty
      exact ⟨x, fun h ↦ (hadj h).elim⟩
  choose attach hattach using hat_ex
  exact HasTreewidthLe.of_finite
    (isTreeDecompositionOfWidthLe_gluedTorso hTD hsub attach fun _ _ h ↦ hattach _ _ h)

/-- **Torso Treewidth Gluing**: if `(T, X)` is a finite tree decomposition of a finite simple graph
`G` and every nonempty torso `G.torso T X s` satisfies `treewidth ≤ w`, then `G.treewidth ≤ w`. -/
theorem treewidth_le_of_torso_treewidth_le [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {w : ℕ}
    (htw : ∀ s : I, (X s).Nonempty → (G.torso T X s).treewidth ≤ w) : G.treewidth ≤ w :=
  treewidth_le_iff_hasTreewidthLe.mpr (hasTreewidthLe_of_torso_hasTreewidthLe hTD fun s hne ↦
    treewidth_le_iff_hasTreewidthLe.mp (htw s hne))

/-- Deleting a finite vertex set `A` reduces treewidth by at most `A.ncard`: if `G.induce Aᶜ` has
treewidth at most `w`, then `G` has treewidth at most `A.ncard + w`. -/
theorem HasTreewidthLe.of_induce_compl {G : SimpleGraph V} {A : Set V} (hAfin : A.Finite) {w : ℕ}
    (h : (G.induce Aᶜ).HasTreewidthLe w) : G.HasTreewidthLe (A.ncard + w) := by
  obtain ⟨n, T, Z, hTD, hbags⟩ := h
  obtain ⟨t₀⟩ := hTD.isTree.connected.nonempty
  let Z' : Fin n → Set V := fun t ↦ A ∪ Subtype.val '' Z t
  refine hasTreewidthLe_iff.mpr ⟨n, T, Z', ⟨hTD.isTree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
  · ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Z', Set.mem_union, Set.mem_image]
    by_cases hv : v ∈ A
    · exact ⟨t₀, .inl hv⟩
    · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
      exact ⟨t, .inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
  · intro u v hadj
    by_cases hu : u ∈ A
    · by_cases hv : v ∈ A
      · exact ⟨t₀, .inl hu, .inl hv⟩
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨v, hv⟩
        exact ⟨t, .inl hu, .inr ⟨⟨v, hv⟩, ht, rfl⟩⟩
    · by_cases hv : v ∈ A
      · obtain ⟨t, ht⟩ := hTD.exists_mem_of_vertex ⟨u, hu⟩
        exact ⟨t, .inr ⟨⟨u, hu⟩, ht, rfl⟩, .inl hv⟩
      · obtain ⟨t, htu, htv⟩ := hTD.exists_bag_of_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) hadj
        exact ⟨t, .inr ⟨⟨u, hu⟩, htu, rfl⟩, .inr ⟨⟨v, hv⟩, htv, rfl⟩⟩
  · intro v
    by_cases hv : v ∈ A
    · have hset : {t : Fin n | v ∈ Z' t} = Set.univ := by ext t; simp [Z', hv]
      change (T.induce {t : Fin n | v ∈ Z' t}).Preconnected; rw [hset]
      let φ : T →g T.induce Set.univ := { toFun := fun x ↦ ⟨x, trivial⟩, map_rel' := id }
      rintro ⟨a, _⟩ ⟨b, _⟩; exact (hTD.isTree.connected.preconnected a b).map φ
    · have hset : {t : Fin n | v ∈ Z' t} = {t : Fin n | (⟨v, hv⟩ : (Aᶜ : Set V)) ∈ Z t} := by
        ext t; simp only [Set.mem_ofPred_eq, Z', Set.mem_union, hv, false_or, Set.mem_image]
        exact ⟨fun ⟨x, hx, hxv⟩ ↦ by
            have heq : x = ⟨v, hv⟩ := Subtype.ext hxv; exact heq ▸ hx,
          fun h ↦ ⟨⟨v, hv⟩, h, rfl⟩⟩
      change (T.induce {t : Fin n | v ∈ Z' t}).Preconnected
      rw [hset]; exact hTD.preconnected_fiber ⟨v, hv⟩
  · refine ⟨hAfin.union ((hbags t).1.image Subtype.val), ?_⟩
    refine (Set.ncard_union_le A (Subtype.val '' Z t)).trans ?_
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    have := (hbags t).2; omega

/-- A simple graph `G` is *surface-free `(p, k)`-nearly embeddable* if it admits a
`k`-near-embedding with empty surface core (`V₀ = ∅`) and at most `p` vortices: `V` is covered by a
finite apex set `A` (`A.ncard ≤ k`) and `q ≤ p` pairwise disjoint vortices `W i` (disjoint from
`A`) so that every edge of `G` hits `A` or lies inside some `W i`, and each `G.induce (W i)` has
pathwidth at most `k`. -/
def IsSurfaceFreeNearlyEmbeddable (G : SimpleGraph V) (p k : ℕ) : Prop :=
  ∃ (A : Set V) (q : ℕ) (W : Fin q → Set V),
    A.Finite ∧ A.ncard ≤ k ∧ q ≤ p ∧ (∀ i, Disjoint A (W i)) ∧
    Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ (⋃ i, W i) = Set.univ ∧
    (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨ ∃ i : Fin q, u ∈ W i ∧ v ∈ W i) ∧
    ∀ i : Fin q, (G.induce (W i)).HasPathwidthLe k

/-- Definitional expansion of `SimpleGraph.IsSurfaceFreeNearlyEmbeddable`. -/
lemma isSurfaceFreeNearlyEmbeddable_def (G : SimpleGraph V) (p k : ℕ) :
    G.IsSurfaceFreeNearlyEmbeddable p k =
      ∃ (A : Set V) (q : ℕ) (W : Fin q → Set V),
        A.Finite ∧ A.ncard ≤ k ∧ q ≤ p ∧ (∀ i, Disjoint A (W i)) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ (⋃ i, W i) = Set.univ ∧
        (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨ ∃ i : Fin q, u ∈ W i ∧ v ∈ W i) ∧
        ∀ i : Fin q, (G.induce (W i)).HasPathwidthLe k := rfl

/-- Characterization of `SimpleGraph.IsSurfaceFreeNearlyEmbeddable` via an apex set of size at most
`k` and at most `p` pairwise disjoint vortices of pathwidth at most `k`. -/
lemma isSurfaceFreeNearlyEmbeddable_iff {G : SimpleGraph V} {p k : ℕ} :
    G.IsSurfaceFreeNearlyEmbeddable p k ↔
      ∃ (A : Set V) (q : ℕ) (W : Fin q → Set V),
        A.Finite ∧ A.ncard ≤ k ∧ q ≤ p ∧ (∀ i, Disjoint A (W i)) ∧
        Pairwise (fun i j ↦ Disjoint (W i) (W j)) ∧ A ∪ (⋃ i, W i) = Set.univ ∧
        (∀ ⦃u v : V⦄, G.Adj u v → u ∈ A ∨ v ∈ A ∨ ∃ i : Fin q, u ∈ W i ∧ v ∈ W i) ∧
        ∀ i : Fin q, (G.induce (W i)).HasPathwidthLe k := Iff.rfl

/-- Monotonicity of `SimpleGraph.IsSurfaceFreeNearlyEmbeddable` in both `p` and `k`. -/
theorem IsSurfaceFreeNearlyEmbeddable.mono {G : SimpleGraph V} {p₁ p₂ k₁ k₂ : ℕ}
    (hp : p₁ ≤ p₂) (hk : k₁ ≤ k₂) (h : G.IsSurfaceFreeNearlyEmbeddable p₁ k₁) :
    G.IsSurfaceFreeNearlyEmbeddable p₂ k₂ :=
  let ⟨A, q, W, hAfin, hAc, hqp, hAW, hWW, hcov, hadj, hW⟩ := h
  ⟨A, q, W, hAfin, hAc.trans hk, hqp.trans hp, hAW, hWW, hcov, hadj, fun i ↦ (hW i).mono hk⟩

/-- Spanning-subgraph antitonicity of `SimpleGraph.IsSurfaceFreeNearlyEmbeddable`. -/
theorem IsSurfaceFreeNearlyEmbeddable.anti {H G : SimpleGraph V} {p k : ℕ} (hle : H ≤ G)
    (h : G.IsSurfaceFreeNearlyEmbeddable p k) : H.IsSurfaceFreeNearlyEmbeddable p k :=
  let ⟨A, q, W, hAfin, hAc, hqp, hAW, hWW, hcov, hadj, hW⟩ := h
  ⟨A, q, W, hAfin, hAc, hqp, hAW, hWW, hcov, fun _ _ huv ↦ hadj (hle huv),
    fun i ↦ (hW i).anti fun _ _ huv ↦ hle huv⟩

/-- Every surface-free `(p, k)`-nearly embeddable graph has a finite vertex type. -/
theorem IsSurfaceFreeNearlyEmbeddable.finite {G : SimpleGraph V} {p k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable p k) : Finite V := by
  obtain ⟨A, q, W, hAfin, -, -, -, -, hcov, -, hW⟩ := h
  have hWfin : ∀ i : Fin q, (W i).Finite := fun i ↦ by
    obtain ⟨m, Y, hPD, hbags⟩ := hW i
    have huniv : (Set.univ : Set (W i)).Finite := by
      rw [← hPD.iUnion_eq_univ]; exact Set.finite_iUnion fun j ↦ (hbags j).1
    exact Set.finite_coe_iff.mp (Set.finite_univ_iff.mp huniv)
  exact Set.finite_univ_iff.mp (hcov ▸ hAfin.union (Set.finite_iUnion hWfin))

/-- When `V₀ = ∅` and `p = 0`, all vertices lie in the apex set `A`, so `Nat.card V ≤ k`. -/
theorem IsSurfaceFreeNearlyEmbeddable.natCard_le_of_zero {G : SimpleGraph V} {k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable 0 k) : Nat.card V ≤ k := by
  obtain ⟨A, q, _, -, hAc, hqp, -, -, hcov, -, -⟩ := h
  obtain rfl : q = 0 := Nat.le_zero.mp hqp
  have hA : A = Set.univ := by simpa using hcov
  rwa [← Set.ncard_univ, ← hA]

/-- Every surface-free `(0, k)`-nearly embeddable graph is `k`-nearly embeddable. -/
theorem IsSurfaceFreeNearlyEmbeddable.isNearlyEmbeddable_of_zero {G : SimpleGraph V} {k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable 0 k) : G.IsNearlyEmbeddable k :=
  have _ : Finite V := h.finite; isNearlyEmbeddable_of_natCard_le G h.natCard_le_of_zero

/-- Every surface-free `(0, k)`-nearly embeddable graph has treewidth at most `k - 1`. -/
theorem IsSurfaceFreeNearlyEmbeddable.hasTreewidthLe_sub_one_of_zero {G : SimpleGraph V} {k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable 0 k) : G.HasTreewidthLe (k - 1) :=
  have _ : Finite V := h.finite
  G.hasTreewidthLe_natCard_sub_one.mono (Nat.sub_le_sub_right h.natCard_le_of_zero 1)

/-- Every surface-free `(p, k)`-nearly embeddable graph has treewidth at most `2 * k`. -/
theorem IsSurfaceFreeNearlyEmbeddable.hasTreewidthLe {G : SimpleGraph V} {p k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable p k) : G.HasTreewidthLe (2 * k) := by
  obtain ⟨A, q, W, hAfin, hAc, -, hAW, hWW, hcov, hadj, hW⟩ := h
  rcases Nat.eq_zero_or_pos q with rfl | hqpos
  · have hA : A = Set.univ := by simpa using hcov
    have _ : Finite V := Set.finite_univ_iff.mp (hA ▸ hAfin)
    have hcard : Nat.card V ≤ k := by rwa [← Set.ncard_univ, ← hA]
    exact G.hasTreewidthLe_natCard_sub_one.mono (by omega)
  · let W' : Fin q → Set (Aᶜ : Set V) := fun i ↦ {x : (Aᶜ : Set V) | x.1 ∈ W i}
    have hTD' : (G.induce Aᶜ).IsTreeDecomposition (pathGraph q) W' := by
      refine isTreeDecomposition_iff.mpr ⟨isTree_pathGraph.mpr (by omega), ?_, ?_, ?_⟩
      · ext x; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases (hcov.symm ▸ trivial : x.1 ∈ A ∪ ⋃ i, W i) with hxA | hxW
        · exact (x.2 hxA).elim
        · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxW; exact ⟨i, hi⟩
      · intro u v huv
        rcases hadj huv with huA | hvA | ⟨i, hui, hvi⟩
        · exact (u.2 huA).elim
        · exact (v.2 hvA).elim
        · exact ⟨i, hui, hvi⟩
      · intro x ⟨i, hi⟩ ⟨j, hj⟩
        have hij : i = j := by by_contra hne; exact Set.disjoint_left.mp (hWW hne) hi hj
        subst hij; exact .refl _
    have htw' : (G.induce Aᶜ).HasTreewidthLe k := by
      refine hasTreewidthLe_of_torso_hasTreewidthLe hTD' fun i _ ↦ ?_
      let iso : (G.induce Aᶜ).torso (pathGraph q) W' i ≃g G.induce (W i) :=
        { toFun := fun u ↦ ⟨u.1.1, u.2⟩
          invFun := fun v ↦ ⟨⟨v.1, Set.disjoint_right.mp (hAW i) v.2⟩, v.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := fun {u v} ↦ by
            simp only [torso_adj_iff, induce_adj]
            refine ⟨fun hG ↦ ⟨fun heq ↦ hG.ne (congrArg (fun z : W' i ↦ z.1.1) heq), .inl hG⟩,
              fun ⟨_, h⟩ ↦ h.elim id fun ⟨s, hst, hus, _⟩ ↦
                (Set.disjoint_left.mp (hWW hst.ne) u.2 hus).elim⟩ }
      exact iso.hasTreewidthLe_iff.mpr (hW i).hasTreewidthLe
    exact (htw'.of_induce_compl hAfin).mono (by omega)

/-- Surface-free near-embedding treewidth bound (`V₀ = ∅`, arbitrary `p`): every finite
surface-free `(p, k)`-nearly embeddable graph satisfies `G.treewidth ≤ 2 * k`. -/
theorem treewidth_le_of_surfaceFree_nearlyEmbeddable [Finite V] {G : SimpleGraph V} {p k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable p k) : G.treewidth ≤ 2 * k :=
  treewidth_le_iff_hasTreewidthLe.mpr h.hasTreewidthLe

/-- Sharp vortex-free surface-free bound (`V₀ = ∅` and `p = 0`): every finite surface-free
`(0, k)`-nearly embeddable graph satisfies `G.treewidth ≤ k - 1`. -/
theorem treewidth_le_of_surfaceFree_nearlyEmbeddable_zero [Finite V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsSurfaceFreeNearlyEmbeddable 0 k) : G.treewidth ≤ k - 1 :=
  treewidth_le_iff_hasTreewidthLe.mpr h.hasTreewidthLe_sub_one_of_zero

/-- Surface-free torso specialization (`V₀ = ∅`): if `(T, X)` is a finite tree decomposition of `G`
whose every nonempty torso is surface-free `(p, k)`-nearly embeddable, then `G.treewidth ≤ 2 * k`.
-/
theorem treewidth_le_of_surfaceFree_torsos [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {p k : ℕ}
    (htorsos : ∀ s : I, (X s).Nonempty → (G.torso T X s).IsSurfaceFreeNearlyEmbeddable p k) :
    G.treewidth ≤ 2 * k :=
  treewidth_le_of_torso_treewidth_le hTD fun s hne ↦
    treewidth_le_of_surfaceFree_nearlyEmbeddable (htorsos s hne)

/-- Sharp vortex-free surface-free torso specialization (`V₀ = ∅`, `p = 0`): if `(T, X)` is a finite
tree decomposition of `G` whose every nonempty torso is surface-free `(0, k)`-nearly embeddable,
then `G.treewidth ≤ k - 1`. -/
theorem treewidth_le_of_surfaceFree_torsos_zero [Finite V] [Finite I] {G : SimpleGraph V}
    {T : SimpleGraph I} {X : I → Set V} (hTD : G.IsTreeDecomposition T X) {k : ℕ}
    (htorsos : ∀ s : I, (X s).Nonempty → (G.torso T X s).IsSurfaceFreeNearlyEmbeddable 0 k) :
    G.treewidth ≤ k - 1 :=
  treewidth_le_of_torso_treewidth_le hTD fun s hne ↦
    treewidth_le_of_surfaceFree_nearlyEmbeddable_zero (htorsos s hne)

/-- Positive and negative sharpness witnesses for `IsSurfaceFreeNearlyEmbeddable`: $K_3$ is
surface-free `(1, 1)`-nearly embeddable (attaining `treewidth = 2 = 2 * 1`), whereas $K_4$ is
neither surface-free `(1, 1)`-nearly embeddable nor surface-free `(0, 3)`-nearly embeddable
(since `treewidth = 3 > 2`). -/
theorem exists_nontrivial_isSurfaceFreeNearlyEmbeddable_and_not :
    (completeGraph (Fin 3)).IsSurfaceFreeNearlyEmbeddable 1 1 ∧
      ¬ (completeGraph (Fin 4)).IsSurfaceFreeNearlyEmbeddable 1 1 ∧
      ¬ (completeGraph (Fin 4)).IsSurfaceFreeNearlyEmbeddable 0 3 := by
  refine ⟨⟨{0}, 1, fun _ ↦ {1, 2}, Set.finite_singleton 0, by simp, le_rfl,
      fun _ ↦ by simp, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim, ?_, ?_, fun _ ↦ ?_⟩,
    fun h ↦ ?_, fun h ↦ ?_⟩
  · ext u; fin_cases u <;> simp
  · intro u v _; fin_cases u <;> fin_cases v <;> simp
  · have hcard : Nat.card (({1, 2} : Set (Fin 3)) : Type) ≤ 2 := by
      rw [Nat.card_coe_set_eq]; exact (Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton])
    exact ((completeGraph (Fin 3)).induce ({1, 2} : Set (Fin 3))).hasPathwidthLe_natCard_sub_one
      |>.mono (by omega)
  · have htw := treewidth_le_of_surfaceFree_nearlyEmbeddable h
    rw [treewidth_completeGraph_fin] at htw; omega
  · have htw := treewidth_le_of_surfaceFree_nearlyEmbeddable_zero h
    rw [treewidth_completeGraph_fin] at htw; omega

end TorsoTreewidthGluing

end SimpleGraph
