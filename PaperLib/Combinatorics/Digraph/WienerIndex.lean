module

public import PaperLib.Combinatorics.Digraph.Metric
public import PaperLib.Combinatorics.Digraph.Unilateral
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import PaperLib.Combinatorics.SimpleGraph.WienerIndex
public import PaperLib.Combinatorics.StructuralDecomposition.TreeMedian
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

/-!
# Directed Wiener Index, Transitive Orientations, and Core Vertices of Trees

This module develops the directed Wiener index `Digraph.wienerIndex`, vertex transmission
`Digraph.transmission`, minimum Wiener index and transitivity characterizations, core vertices,
zig-zag tree orientations, and the Henning--Oellermann core-vertex theorem for orientations of
finite trees:

1. **Directed transmission and Wiener index (`Digraph.transmission`, `Digraph.wienerIndex`)**:
   vertex out-transmission `D.transmission u = ∑ v : V, D.dist u v` and total directed Wiener index
   `D.wienerIndex = ∑ u : V, ∑ v : V, D.dist u v` (unreachable pairs contributing `0`), with
   converse invariance `D.reverse.wienerIndex = D.wienerIndex`, isomorphism invariance, and closed
   forms on `⊥`, subsingletons, and `⊤`.
2. **Distance and reachability in loopless digraphs and tree orientations**:
   unit-distance characterization `D.dist u v = 1 ↔ D.Adj u v` and lower bounds `1 ≤ D.dist u v`
   and `2 ≤ D.dist u v` under `Digraph.IsLoopless`; acyclicity of orientations of acyclic graphs
   or trees; mutual exclusivity `D.dist u v = 0 ∨ D.dist v u = 0`; and geodesic agreement
   `D.dist u v = T.dist u v` when `ReflTransGen D.Adj u v` in a tree orientation.
3. **Minimum directed Wiener index and transitivity**:
   sharp arc-count lower bound `D.arcCount ≤ D.wienerIndex` for loopless digraphs; equality
   characterizations `D.wienerIndex = D.arcCount` on loopless digraphs and oriented digraphs
   (`D.IsTransitive`); and comparability characterization
   `(∃ D : Digraph V, D.IsOrientationOf G ∧ D.wienerIndex = #G.edgeFinset) ↔
   G.IsComparabilityGraph`.
4. **Core vertices, zig-zag tree orientations, and Henning--Oellermann (2004)**:
   core vertices `Digraph.HasCoreVertex`, walk direction changes `Digraph.dirChanges`, zig-zag
   tree orientations `Digraph.IsZigZag`, `D.HasCoreVertex ↔ ¬ D.IsZigZag T` for finite nonempty
   trees, reachable pair count `Digraph.reachPairCount`, and the Henning--Oellermann theorem
   showing that `reachPairCount`-maximizing tree orientations avoid zig-zags and have a core vertex.
5. **Concrete witnesses on `Fin 4` and `Fin 2`**:
   positive and negative witnesses on `pathGraph 4` (`Fin 4`) for `IsZigZag`, `HasCoreVertex`, and
   `wienerIndex = arcCount`, plus a symmetric `Fin 2` witness for sharpness of `D.IsOriented`.

## Main declarations

- `Digraph.transmission`, `Digraph.transmission_def`, `Digraph.wienerIndex`,
  `Digraph.wienerIndex_def`, `Digraph.wienerIndex_eq_sum_transmission`,
  `Digraph.wienerIndex_reverse`, `Digraph.Iso.wienerIndex_eq`, `Digraph.wienerIndex_bot`,
  `Digraph.wienerIndex_eq_zero_of_subsingleton`, `Digraph.wienerIndex_top`
- `Digraph.IsLoopless.dist_eq_one_iff`, `Digraph.one_le_dist_of_reflTransGen_of_ne`,
  `Digraph.IsLoopless.two_le_dist_of_reflTransGen_of_ne_of_not_adj`,
  `Digraph.dist_eq_zero_of_not_reflTransGen`, `Digraph.IsOrientationOf.isAcyclic_of_isTree`,
  `Digraph.IsOrientationOf.dist_eq_zero_or_dist_eq_zero_of_isTree`,
  `Digraph.IsOrientationOf.dist_eq_dist_of_reflTransGen`
- `Digraph.IsLoopless.arcCount_le_wienerIndex`,
  `Digraph.IsLoopless.wienerIndex_eq_arcCount_iff`,
  `Digraph.IsOriented.wienerIndex_eq_arcCount_iff_isTransitive`,
  `Digraph.IsOrientationOf.card_edgeFinset_le_wienerIndex`,
  `Digraph.IsOrientationOf.wienerIndex_eq_card_edgeFinset_iff`,
  `SimpleGraph.exists_orientation_wienerIndex_eq_card_edgeFinset_iff`
- `Digraph.HasCoreVertex`, `Digraph.hasCoreVertex_def`, `Digraph.hasCoreVertex_iff`,
  `Digraph.hasCoreVertex_reverse_iff`, `Digraph.Iso.hasCoreVertex_iff`, `Digraph.dirChanges`,
  `Digraph.IsZigZag`, `Digraph.isZigZag_reverse_iff`,
  `Digraph.IsOrientationOf.hasCoreVertex_iff_not_isZigZag`, `Digraph.reachPairCount`,
  `Digraph.reachPairCount_reverse`, `Digraph.Iso.reachPairCount_eq`,
  `Digraph.reachPairCount_eq_card_filter`,
  `Digraph.IsOrientationOf.not_isZigZag_of_max_reachPairCount`,
  `Digraph.IsOrientationOf.hasCoreVertex_of_max_reachPairCount`
- `Digraph.zigZagPathFinFour`, `Digraph.monotonePathFinFour`,
  `Digraph.pathGraph_four_orientation_witnesses`,
  `Digraph.exists_fin_two_isLoopless_wienerIndex_eq_arcCount_not_isTransitive`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### 1. Directed Transmission and Directed Wiener Index -/

section WienerIndex
variable {V W : Type*}

/-- The directed out-transmission of a vertex `u` in a finite digraph `D`: the sum of finite
directed distances `D.dist u v` over all `v : V` (with unreachable pairs contributing `0`). -/
noncomputable def transmission (D : Digraph V) [Fintype V] (u : V) : ℕ := ∑ v : V, D.dist u v

/-- Definitional unfolding of `Digraph.transmission`. -/
lemma transmission_def (D : Digraph V) [Fintype V] (u : V) :
    D.transmission u = ∑ v : V, D.dist u v := rfl

/-- In the empty digraph `⊥`, every vertex has out-transmission `0`. -/
@[simp, grind =] theorem transmission_bot [Fintype V] (u : V) :
    (⊥ : Digraph V).transmission u = 0 :=
  Finset.sum_eq_zero fun v _ ↦ by
    rcases eq_or_ne u v with rfl | huv; · simp
    · rw [dist_def, edist_eq_top_iff_not_reflTransGen.mpr fun h ↦ by
        induction h with | refl => exact huv rfl | tail _ hadj => exact hadj]; rfl

/-- On a subsingleton vertex type, every vertex has out-transmission `0`. -/
theorem transmission_eq_zero_of_subsingleton [Subsingleton V] [Fintype V] (D : Digraph V) (u : V) :
    D.transmission u = 0 := Finset.sum_eq_zero fun v _ ↦ by rw [Subsingleton.elim v u, D.dist_self]

/-- Digraph isomorphisms preserve vertex out-transmission. -/
theorem Iso.transmission_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (u : V) : E.transmission (φ u) = D.transmission u :=
  (Fintype.sum_equiv φ.toEquiv (fun v ↦ D.dist u v) (fun w ↦ E.dist (φ u) w)
    fun v ↦ (φ.dist_eq u v).symm).symm

/-- The directed Wiener index of a finite digraph `D`: sum of `D.dist u v` over `V × V`. -/
noncomputable def wienerIndex (D : Digraph V) [Fintype V] : ℕ := ∑ u : V, ∑ v : V, D.dist u v

/-- Definitional unfolding of `Digraph.wienerIndex`. -/
lemma wienerIndex_def (D : Digraph V) [Fintype V] :
    D.wienerIndex = ∑ u : V, ∑ v : V, D.dist u v := rfl

/-- `D.wienerIndex` equals the sum of vertex out-transmissions. -/
theorem wienerIndex_eq_sum_transmission (D : Digraph V) [Fintype V] :
    D.wienerIndex = ∑ u : V, D.transmission u := rfl

/-- Reversing all arcs preserves `Digraph.wienerIndex`. -/
@[simp] theorem wienerIndex_reverse (D : Digraph V) [Fintype V] :
    D.reverse.wienerIndex = D.wienerIndex :=
  by rw [wienerIndex_def, wienerIndex_def, Finset.sum_comm]; simp [dist_reverse]

/-- Digraph isomorphisms preserve `Digraph.wienerIndex`. -/
theorem Iso.wienerIndex_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.wienerIndex = E.wienerIndex :=
  Fintype.sum_equiv φ.toEquiv D.transmission E.transmission fun u ↦ (φ.transmission_eq u).symm

/-- The empty digraph `⊥` has directed Wiener index `0`. -/
@[simp, grind =] theorem wienerIndex_bot [Fintype V] : (⊥ : Digraph V).wienerIndex = 0 :=
  by simp [wienerIndex_eq_sum_transmission]

/-- Every finite digraph on a subsingleton vertex type has directed Wiener index `0`. -/
theorem wienerIndex_eq_zero_of_subsingleton [Subsingleton V] [Fintype V] (D : Digraph V) :
    D.wienerIndex = 0 :=
  by simp [wienerIndex_eq_sum_transmission, D.transmission_eq_zero_of_subsingleton]

/-- The complete digraph `⊤` on `V` has directed Wiener index `|V| * (|V| - 1)`. -/
theorem wienerIndex_top [Fintype V] :
    (⊤ : Digraph V).wienerIndex = Fintype.card V * (Fintype.card V - 1) := by
  classical
  have hrow : ∀ u : V, (∑ v : V, (⊤ : Digraph V).dist u v) = Fintype.card V - 1 := fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun v ↦ (⊤ : Digraph V).dist u v) (Finset.mem_univ u),
      dist_self, zero_add, Finset.sum_congr rfl (fun v hv ↦ by
        rw [dist_def, edist_eq_one_iff.mpr
          ⟨(trivial : (⊤ : Digraph V).Adj u v), (Finset.mem_erase.mp hv).1.symm⟩, ENat.toNat_one]),
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ,
      smul_eq_mul, mul_one]
  simp_rw [wienerIndex_def, hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]

end WienerIndex

/-! ### 2. Distance and Reachability in Loopless Digraphs and Tree Orientations -/

section DistanceAndTrees
variable {V : Type*}

/-- If `v` is not reachable from `u` in `D`, then `D.dist u v = 0`. -/
theorem dist_eq_zero_of_not_reflTransGen {D : Digraph V} {u v : V}
    (h : ¬ ReflTransGen D.Adj u v) : D.dist u v = 0 := by
  rw [dist_def, edist_eq_top_iff_not_reflTransGen.mpr h]; rfl

/-- Whenever `v` is reachable from `u` in `D`, `(D.dist u v : ℕ∞)` equals `D.edist u v`. -/
@[grind =] theorem natCast_dist_eq_edist_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : (D.dist u v : ℕ∞) = D.edist u v :=
  ENat.natCast_toNat (edist_ne_top_iff_reflTransGen.mpr h)

/-- Whenever `v` is reachable from `u` in `D`, `D.dist u v = 0` holds if and only if `u = v`. -/
theorem dist_eq_zero_iff_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : D.dist u v = 0 ↔ u = v := by
  rw [← Nat.cast_eq_zero (R := ℕ∞), natCast_dist_eq_edist_of_reflTransGen h, edist_eq_zero_iff]

/-- In any digraph `D`, an arc `(u, v)` gives `D.dist u v ≤ 1`. -/
theorem dist_le_of_adj {D : Digraph V} {u v : V} (h : D.Adj u v) : D.dist u v ≤ 1 := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_dist_eq_edist_of_reflTransGen (ReflTransGen.single h),
    Nat.cast_one]; exact edist_le_of_adj h

/-- In a loopless digraph `D`, `D.dist u v = 1` holds if and only if `D.Adj u v`. -/
theorem IsLoopless.dist_eq_one_iff {D : Digraph V} (hD : D.IsLoopless) {u v : V} :
    D.dist u v = 1 ↔ D.Adj u v :=
  ⟨fun h ↦ by
    have hne_top : D.edist u v ≠ ⊤ := fun htop ↦ by rw [dist_def, htop] at h; cases h
    exact (edist_eq_one_iff.mp
      (by rw [← ENat.natCast_toNat hne_top, ← dist_def, h, Nat.cast_one])).1,
   fun huv ↦ by
    rw [← Nat.cast_inj (R := ℕ∞), natCast_dist_eq_edist_of_reflTransGen (ReflTransGen.single huv),
      Nat.cast_one]
    exact edist_eq_one_of_adj_of_ne huv (hD.ne_of_adj huv)⟩

/-- If `v` is reachable from a distinct vertex `u` in `D`, then `1 ≤ D.dist u v`. -/
theorem one_le_dist_of_reflTransGen_of_ne {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) (hne : u ≠ v) : 1 ≤ D.dist u v :=
  Nat.pos_of_ne_zero ((dist_eq_zero_iff_of_reflTransGen h).not.mpr hne)

/-- In a loopless digraph, if `v` is reachable from a distinct non-adjacent vertex `u`, then
`2 ≤ D.dist u v`. -/
theorem IsLoopless.two_le_dist_of_reflTransGen_of_ne_of_not_adj {D : Digraph V}
    (hD : D.IsLoopless) {u v : V} (h : ReflTransGen D.Adj u v) (hne : u ≠ v)
    (hnadj : ¬ D.Adj u v) : 2 ≤ D.dist u v :=
  have h1 := one_le_dist_of_reflTransGen_of_ne h hne
  have hne1 : D.dist u v ≠ 1 := fun heq ↦ hnadj (hD.dist_eq_one_iff.mp heq)
  by omega

private def arrowWalkToWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ x y : V, D.Adj x y → G.Adj x y) {u : V} :
    ∀ {v : V}, TauCeti.ArrowWalk D.AdjHom u v → G.Walk u v
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e => (arrowWalkToWalk hDG p).concat (hDG _ _ e.down)

private theorem length_arrowWalkToWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ x y : V, D.Adj x y → G.Adj x y) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (arrowWalkToWalk hDG p).length = p.length := by
  induction p with
  | nil => rfl | @cons _ _ q _ ih => rw [arrowWalkToWalk, SimpleGraph.Walk.length_concat, ih]; rfl

private theorem support_arrowWalkToWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ x y : V, D.Adj x y → G.Adj x y) {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) : (arrowWalkToWalk hDG p).support = p.vertices := by
  induction p with
  | nil => rfl
  | @cons _ _ q _ ih => rw [arrowWalkToWalk, SimpleGraph.Walk.support_concat, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append]

private theorem isPath_arrowWalkToWalk {D : Digraph V} {G : SimpleGraph V}
    (hDG : ∀ x y : V, D.Adj x y → G.Adj x y) {u v : V}
    {p : TauCeti.ArrowWalk D.AdjHom u v} (hp : p.IsPath) : (arrowWalkToWalk hDG p).IsPath :=
  (SimpleGraph.Walk.isPath_def _).mpr
    (support_arrowWalkToWalk hDG p ▸ (TauCeti.ArrowWalk.isPath_def p).mp hp)

/-- Every orientation of an acyclic simple graph is an acyclic digraph. -/
theorem IsOrientationOf.isAcyclic_of_isAcyclic {D : Digraph V} {G : SimpleGraph V}
    (hDG : D.IsOrientationOf G) (hG : G.IsAcyclic) : D.IsAcyclic := by
  rw [isAcyclic_iff_not_exists_isCycle]; rintro ⟨v, c, hc⟩
  rcases eq_or_lt_of_le (hDG.isLoopless.two_le_length_of_isCycle hc) with hlen2 | hlen3
  · cases c with
    | nil => simp at hlen2
    | @cons x _ q e₁ => cases q with
      | nil => simp at hlen2
      | @cons y _ r e₂ => cases r with
        | nil => exact hDG.isOriented.not_adj_symm e₂.down e₁.down
        | @cons z _ s e₃ => change 2 = TauCeti.ArrowWalk.length s + 1 + 1 + 1 at hlen2; omega
  · obtain ⟨w, hw_eq⟩ :
        ∃ w : G.Walk v v, w = arrowWalkToWalk (fun _ _ h ↦ hDG.adj_of_adj h) c := ⟨_, rfl⟩
    have hw_len : 3 ≤ w.length := by rw [hw_eq, length_arrowWalkToWalk]; exact hlen3
    have hw_not_nil : ¬ w.Nil := by cases w with | nil => simp at hw_len | cons _ _ => simp
    have hw_tail : w.tail.IsPath := by
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil w hw_not_nil,
        hw_eq, support_arrowWalkToWalk]; exact (TauCeti.ArrowWalk.isCycle_def c).mp hc |>.2
    exact hG w (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hw_tail, hw_len⟩)

/-- Every orientation of a tree is an acyclic digraph. -/
theorem IsOrientationOf.isAcyclic_of_isTree {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) : D.IsAcyclic :=
  hDT.isAcyclic_of_isAcyclic hT.isAcyclic

/-- In an acyclic digraph, at least one of `D.dist u v` and `D.dist v u` is `0`. -/
theorem IsAcyclic.dist_eq_zero_or_dist_eq_zero {D : Digraph V} (hD : D.IsAcyclic) (u v : V) :
    D.dist u v = 0 ∨ D.dist v u = 0 := by
  by_cases huv : ReflTransGen D.Adj u v
  · by_cases hvu : ReflTransGen D.Adj v u
    · obtain rfl := hD.eq_of_reflTransGen huv hvu; exact .inl (D.dist_self u)
    · exact .inr (dist_eq_zero_of_not_reflTransGen hvu)
  · exact .inl (dist_eq_zero_of_not_reflTransGen huv)

/-- In an orientation of a tree, at least one of `D.dist u v` and `D.dist v u` is `0`. -/
theorem IsOrientationOf.dist_eq_zero_or_dist_eq_zero_of_isTree {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree) (u v : V) :
    D.dist u v = 0 ∨ D.dist v u = 0 :=
  (hDT.isAcyclic_of_isTree hT).dist_eq_zero_or_dist_eq_zero u v

/-- In an orientation `D` of a tree `T`, whenever `v` is reachable from `u` in `D`, the directed
distance `D.dist u v` coincides with the undirected tree distance `T.dist u v`. -/
theorem IsOrientationOf.dist_eq_dist_of_reflTransGen {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v : V} (huv : ReflTransGen D.Adj u v) :
    D.dist u v = T.dist u v := by
  obtain ⟨p, hp, hlen⟩ :=
    exists_isPath_length_eq_of_edist_eq_coe (natCast_dist_eq_edist_of_reflTransGen huv).symm
  rw [← hlen, ← length_arrowWalkToWalk (fun _ _ h ↦ hDT.adj_of_adj h) p,
    hT.uniquePath_eq_of_isPath (isPath_arrowWalkToWalk (fun _ _ h ↦ hDT.adj_of_adj h) hp),
    hT.uniquePath_length_eq_dist]

end DistanceAndTrees

/-! ### 3. Minimum Directed Wiener Index and Transitivity Characterization -/

section TransitivityCharacterization
variable {V : Type*}

/-- For every loopless finite digraph `D`, the directed Wiener index is at least `D.arcCount`. -/
theorem IsLoopless.arcCount_le_wienerIndex [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.arcCount ≤ D.wienerIndex := by
  classical
  rw [(by rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type] :
    D.arcCount = ∑ u : V, ∑ v : V, if D.Adj u v then 1 else 0), wienerIndex_def]
  refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
  split_ifs with huv <;> [rw [hD.dist_eq_one_iff.mpr huv]; exact Nat.zero_le _]

private lemma adj_of_nodup_isChain_transitive_ne {D : Digraph V}
    (htr : ∀ ⦃a b c : V⦄, a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c) :
    ∀ {L : List V}, L.Nodup → L.IsChain D.Adj →
      ∀ {x y : V}, x ≠ y → L.head? = some x → L.getLast? = some y → D.Adj x y
  | [] => fun _ _ _ _ _ hx _ ↦ by simp at hx
  | [_] => fun _ _ _ _ hxy hx hy ↦
    absurd ((Option.some.inj hx).symm.trans (Option.some.inj hy)) hxy
  | [_, _] => fun _ hch _ _ _ hx hy ↦ by
    obtain rfl := Option.some.inj hx; obtain rfl := Option.some.inj (by simpa using hy)
    exact (List.isChain_cons_cons.mp hch).1
  | a :: b :: c :: cs => fun hnd hch x y hxy hx hy ↦ by
    obtain rfl := Option.some.inj hx; have hch2 := (List.isChain_cons_cons.mp hch).2
    have hac : D.Adj a c := htr (fun heq ↦ (List.nodup_cons.mp hnd).1 (by simp [heq]))
      (List.isChain_cons_cons.mp hch).1 (List.isChain_cons_cons.mp hch2).1
    have hnd' : (a :: c :: cs).Nodup := by
      rw [List.nodup_cons] at hnd ⊢
      exact ⟨fun hm ↦ hnd.1 (List.mem_cons_of_mem b hm), (List.nodup_cons.mp hnd.2).2⟩
    exact adj_of_nodup_isChain_transitive_ne htr hnd'
      (List.isChain_cons_cons.mpr ⟨hac, (List.isChain_cons_cons.mp hch2).2⟩)
      hxy rfl (by simpa using hy)

/-- In a loopless finite digraph `D`, `D.wienerIndex = D.arcCount` holds if and only if `D` is
transitive on distinct endpoint triples (`a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c`). -/
theorem IsLoopless.wienerIndex_eq_arcCount_iff [Fintype V] {D : Digraph V} (hD : D.IsLoopless) :
    D.wienerIndex = D.arcCount ↔ ∀ ⦃a b c : V⦄, a ≠ c → D.Adj a b → D.Adj b c → D.Adj a c := by
  classical
  have hle : ∀ u ∈ (Finset.univ : Finset V),
      (∑ v : V, if D.Adj u v then 1 else 0) ≤ ∑ v : V, D.dist u v := fun u _ ↦
    Finset.sum_le_sum fun v _ ↦ by
      split_ifs with huv <;> [rw [hD.dist_eq_one_iff.mpr huv]; exact Nat.zero_le _]
  have hpoint : D.wienerIndex = D.arcCount ↔
      ∀ u v : V, D.dist u v = if D.Adj u v then 1 else 0 := by
    rw [eq_comm, (by rw [arcCount_eq_card_filter, Finset.card_filter, Fintype.sum_prod_type] :
      D.arcCount = ∑ u : V, ∑ v : V, if D.Adj u v then 1 else 0), wienerIndex_def,
      Finset.sum_eq_sum_iff_of_le hle]
    refine ⟨fun h u v ↦ ?_, fun h u _ ↦ Finset.sum_congr rfl fun v _ ↦ (h u v).symm⟩
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ ↦ by
      split_ifs with huw <;> [rw [hD.dist_eq_one_iff.mpr huw]; exact Nat.zero_le _]) |>.mp
      (h u (Finset.mem_univ u)) v (Finset.mem_univ v)).symm
  rw [hpoint]
  refine ⟨fun h a b c hac hab hbc ↦ by_contra fun hnadj ↦ ?_, fun htr u v ↦ ?_⟩
  · have hdist := hD.two_le_dist_of_reflTransGen_of_ne_of_not_adj
      ((ReflTransGen.single hab).tail hbc) hac hnadj
    have heq := h a c; simp [hnadj] at heq; omega
  · split_ifs with huv
    · exact hD.dist_eq_one_iff.mpr huv
    · rcases eq_or_ne u v with rfl | hne
      · simp
      · exact dist_eq_zero_of_not_reflTransGen fun hreach ↦ by
          obtain ⟨P, hP⟩ := reflTransGen_iff_exists_isDirectedPathFromTo.mp hreach
          exact huv (adj_of_nodup_isChain_transitive_ne htr hP.isDirectedPath.nodup
            hP.isDirectedPath.isChain hne hP.head?_eq hP.getLast?_eq)

/-- For an oriented finite digraph `D`, `D.wienerIndex = D.arcCount` holds if and only if
`D.IsTransitive`. -/
theorem IsOriented.wienerIndex_eq_arcCount_iff_isTransitive [Fintype V] {D : Digraph V}
    (hD : D.IsOriented) : D.wienerIndex = D.arcCount ↔ D.IsTransitive := by
  rw [hD.isLoopless.wienerIndex_eq_arcCount_iff]
  exact ⟨fun h a b c hab hbc ↦ h (fun heq ↦ hD.not_adj_symm hab (heq ▸ hbc)) hab hbc,
    fun h a b c _ hab hbc ↦ h hab hbc⟩

/-- For any transitive loopless finite digraph `D`, `D.wienerIndex = D.arcCount`. -/
theorem IsTransitive.wienerIndex_eq_arcCount_of_isLoopless [Fintype V] {D : Digraph V}
    (ht : D.IsTransitive) (hl : D.IsLoopless) : D.wienerIndex = D.arcCount :=
  (ht.isAcyclic_of_isLoopless hl).isOriented.wienerIndex_eq_arcCount_iff_isTransitive.mpr ht

/-- For any orientation `D` of a finite simple graph `G`, `#G.edgeFinset ≤ D.wienerIndex`. -/
theorem IsOrientationOf.card_edgeFinset_le_wienerIndex [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDG : D.IsOrientationOf G) :
    #G.edgeFinset ≤ D.wienerIndex :=
  hDG.arcCount_eq_card_edgeFinset ▸ hDG.isLoopless.arcCount_le_wienerIndex

/-- For an orientation `D` of a finite simple graph `G`, `D.wienerIndex = #G.edgeFinset` holds
if and only if `D.IsTransitiveOrientationOf G`. -/
theorem IsOrientationOf.wienerIndex_eq_card_edgeFinset_iff [Fintype V] {D : Digraph V}
    {G : SimpleGraph V} [DecidableRel G.Adj] (hDG : D.IsOrientationOf G) :
    D.wienerIndex = #G.edgeFinset ↔ D.IsTransitiveOrientationOf G := by
  rw [← hDG.arcCount_eq_card_edgeFinset, hDG.isOriented.wienerIndex_eq_arcCount_iff_isTransitive,
    isTransitiveOrientationOf_iff]
  exact ⟨fun h ↦ ⟨hDG, h⟩, fun h ↦ h.2⟩

end TransitivityCharacterization

end Digraph

namespace SimpleGraph

/-- A finite simple graph `G` admits an orientation of Wiener index `#G.edgeFinset` if and only
if `G` is a comparability graph. -/
theorem exists_orientation_wienerIndex_eq_card_edgeFinset_iff {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ D.wienerIndex = #G.edgeFinset) ↔
      G.IsComparabilityGraph := by
  rw [isComparabilityGraph_iff]
  exact ⟨fun ⟨D, hDG, hw⟩ ↦ ⟨D, hDG.wienerIndex_eq_card_edgeFinset_iff.mp hw⟩,
    fun ⟨D, hD⟩ ↦
      ⟨D, hD.isOrientationOf, hD.isOrientationOf.wienerIndex_eq_card_edgeFinset_iff.mpr hD⟩⟩

end SimpleGraph

namespace Digraph

/-! ### 4. Core Vertices, Zig-Zag Tree Orientations, and Henning--Oellermann (2004) -/

section CoreAndZigZag
variable {V W : Type*}

/-- A vertex `v` is a *core vertex* of `D` if every vertex `u : V` either reaches `v` or is
reachable from `v` along `Relation.ReflTransGen D.Adj`. `D.HasCoreVertex` asserts that `D`
possesses at least one core vertex. -/
def HasCoreVertex (D : Digraph V) : Prop :=
  ∃ v : V, ∀ u : V, ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u

/-- Definitional unfolding of `Digraph.HasCoreVertex`. -/
lemma hasCoreVertex_def (D : Digraph V) :
    D.HasCoreVertex = ∃ v : V, ∀ u : V, ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := rfl

/-- Equivalence unfolding `Digraph.HasCoreVertex`. -/
@[grind =] theorem hasCoreVertex_iff {D : Digraph V} :
    D.HasCoreVertex ↔ ∃ v : V, ∀ u : V, ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := .rfl

/-- Arc reversal preserves and reflects `Digraph.HasCoreVertex`. -/
@[simp] theorem hasCoreVertex_reverse_iff {D : Digraph V} :
    D.reverse.HasCoreVertex ↔ D.HasCoreVertex := by
  simp only [hasCoreVertex_iff, reflTransGen_reverse_iff, or_comm]

private theorem iso_reflTransGen_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have aux : ∀ {a b : W}, ReflTransGen E.Adj a b →
        ∀ u v : V, φ u = a → φ v = b → ReflTransGen D.Adj u v := fun hab ↦ by
      induction hab with
      | refl => intro u v hu hv; obtain rfl := φ.injective (hu.trans hv.symm); exact .refl
      | @tail b' _ _ hbc ih =>
        intro u v hu hv; obtain ⟨z, hzb⟩ := φ.surjective b'
        exact (ih u z hu hzb).tail (φ.map_rel_iff.mp (hzb ▸ hv ▸ hbc))
    exact aux h u v rfl rfl
  · induction h with
    | refl => exact .refl | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms preserve and reflect `Digraph.HasCoreVertex`. -/
theorem Iso.hasCoreVertex_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.HasCoreVertex ↔ E.HasCoreVertex :=
  ⟨fun ⟨v, hv⟩ ↦ ⟨φ v, fun w ↦ by
    obtain ⟨u, rfl⟩ := φ.surjective w; simpa only [iso_reflTransGen_iff φ] using hv u⟩,
   fun ⟨w, hw⟩ ↦ by
    obtain ⟨v, rfl⟩ := φ.surjective w
    exact ⟨v, fun u ↦ by simpa only [← iso_reflTransGen_iff φ] using hw (φ u)⟩⟩

/-- Every digraph on a subsingleton vertex type has a core vertex whenever `V` is nonempty. -/
theorem hasCoreVertex_of_subsingleton [Subsingleton V] [Nonempty V] (D : Digraph V) :
    D.HasCoreVertex :=
  ⟨Classical.arbitrary V, fun u ↦ .inl (Subsingleton.elim u _ ▸ .refl)⟩

/-- Every unilateral digraph on a nonempty vertex type has a core vertex. -/
theorem IsUnilateral.hasCoreVertex [Nonempty V] {D : Digraph V} (hD : D.IsUnilateral) :
    D.HasCoreVertex :=
  ⟨Classical.arbitrary V, fun u ↦ hD.reflTransGen_or_reflTransGen u _⟩

/-- A digraph with a core vertex has a nonempty vertex type. -/
theorem HasCoreVertex.nonempty {D : Digraph V} (hD : D.HasCoreVertex) : Nonempty V := ⟨hD.choose⟩

private theorem reflTransGen_toSimpleGraphInclusive {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => rfl
  | @tail b c _ hadj ih =>
    rcases eq_or_ne b c with rfl | hbc
    · exact ih
    · exact ih.trans ((SimpleGraph.fromRel_adj D.Adj b c).mpr ⟨hbc, .inl hadj⟩).reachable

/-- Every digraph with a core vertex is weakly preconnected. -/
theorem HasCoreVertex.preconnected {D : Digraph V} (hD : D.HasCoreVertex) :
    D.toSimpleGraphInclusive.Preconnected := by
  obtain ⟨v, hv⟩ := hD
  have hreach : ∀ u : V, D.toSimpleGraphInclusive.Reachable u v := fun u ↦
    (hv u).elim reflTransGen_toSimpleGraphInclusive fun hvu ↦
      (reflTransGen_toSimpleGraphInclusive hvu).symm
  exact fun x y ↦ (hreach x).trans (hreach y).symm

/-- Number of consecutive dart direction reversals along a simple-graph walk `p : T.Walk u v`
with respect to a digraph `D`: counts intermediate vertices `y` with consecutive neighbors `x, z`
along `p` where `(D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)`. -/
noncomputable def dirChanges (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v : V}, T.Walk u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ .nil => 0
  | x, _, .cons (v := y) _ (.cons (v := z) h₂ p) =>
    @ite ℕ ((D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)) (Classical.propDecidable _) 1 0 +
      D.dirChanges (.cons h₂ p)

@[simp] theorem dirChanges_nil (D : Digraph V) {T : SimpleGraph V} (u : V) :
    D.dirChanges (T := T) (.nil (u := u)) = 0 := rfl

@[simp] theorem dirChanges_cons_nil (D : Digraph V) {T : SimpleGraph V} {u v : V}
    (h : T.Adj u v) : D.dirChanges (.cons h .nil) = 0 := rfl

theorem dirChanges_cons_cons (D : Digraph V) {T : SimpleGraph V} {x y z w : V}
    (h₁ : T.Adj x y) (h₂ : T.Adj y z) (p : T.Walk z w) :
    D.dirChanges (.cons h₁ (.cons h₂ p)) =
      @ite ℕ ((D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)) (Classical.propDecidable _) 1 0 +
        D.dirChanges (.cons h₂ p) := rfl

/-- Reversing all arcs of `D` preserves `D.dirChanges p` on every walk `p`. -/
@[simp] theorem dirChanges_reverse_digraph (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v : V} (p : T.Walk u v), D.reverse.dirChanges p = D.dirChanges p
  | _, _, .nil => rfl
  | _, _, .cons _ .nil => rfl
  | x, _, .cons (v := y) h₁ (.cons (v := z) h₂ r) => by
    rw [dirChanges_cons_cons, dirChanges_cons_cons, dirChanges_reverse_digraph D (.cons h₂ r)]
    congr 1; split_ifs <;> tauto

private def lastAdjVertex? {T : SimpleGraph V} : ∀ {u v : V}, T.Walk u v → Option V
  | _, _, .nil => none
  | u, _, .cons _ .nil => some u
  | _, _, .cons _ (.cons h₂ q) => lastAdjVertex? (.cons h₂ q)

private theorem dirChanges_append_cons (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v w : V} (p : T.Walk u v) (h : T.Adj v w),
      D.dirChanges (p.append (.cons h .nil)) = D.dirChanges p + match lastAdjVertex? p with
        | none => 0
        | some z =>
          @ite ℕ ((D.Adj z v ∧ D.Adj w v) ∨ (D.Adj v z ∧ D.Adj v w))
            (Classical.propDecidable _) 1 0
  | _, _, _, .nil, _ => rfl
  | a, _, _, .cons h₁ .nil, h => by
    change D.dirChanges (.cons h₁ (.cons h .nil)) = 0 + _
    rw [dirChanges_cons_cons, dirChanges_cons_nil, Nat.add_comm]; rfl
  | a, _, _, .cons h₁ (.cons h₂ r), h => by
    have ih := dirChanges_append_cons D (.cons h₂ r) h
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, dirChanges_cons_cons,
      ← SimpleGraph.Walk.cons_append, ih, dirChanges_cons_cons, Nat.add_assoc]; rfl

private theorem lastAdjVertex?_append_cons {T : SimpleGraph V} :
    ∀ {u v w : V} (p : T.Walk u v) (h : T.Adj v w),
      lastAdjVertex? (p.append (.cons h .nil)) = some v
  | _, _, _, .nil, _ => rfl
  | _, _, _, .cons _ .nil, _ => rfl
  | _, _, _, .cons _ (.cons h₂ r), h => lastAdjVertex?_append_cons (.cons h₂ r) h

/-- Reversing a walk preserves `D.dirChanges`. -/
@[simp] theorem dirChanges_reverse_walk (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v : V} (p : T.Walk u v), D.dirChanges p.reverse = D.dirChanges p
  | _, _, .nil => rfl
  | _, _, .cons _ .nil => rfl
  | x, _, .cons (v := y) h₁ (.cons (v := z) h₂ r) => by
    rw [SimpleGraph.Walk.reverse_cons, dirChanges_append_cons,
      dirChanges_reverse_walk D (.cons h₂ r), SimpleGraph.Walk.reverse_cons,
      lastAdjVertex?_append_cons, dirChanges_cons_cons, Nat.add_comm]
    congr 1; dsimp only; split_ifs <;> tauto

/-- Concatenating two walks adds at most one direction reversal at the junction vertex. -/
theorem dirChanges_append_le (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v w : V} (p : T.Walk u v) (q : T.Walk v w),
      D.dirChanges (p.append q) ≤ D.dirChanges p + 1 + D.dirChanges q
  | _, _, _, .nil, _ => by simp
  | _, _, _, .cons _ .nil, .nil => by simp
  | _, _, _, .cons h₁ .nil, .cons h₂ s => by
    change D.dirChanges (.cons h₁ (.cons h₂ s)) ≤ 0 + 1 + D.dirChanges (.cons h₂ s)
    rw [dirChanges_cons_cons]; split_ifs <;> omega
  | _, _, _, .cons _ (.cons h₂ s), q => by
    have ih := dirChanges_append_le D (.cons h₂ s) q
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, dirChanges_cons_cons,
      ← SimpleGraph.Walk.cons_append]
    conv_rhs => rw [dirChanges_cons_cons]
    omega

/-- A digraph `D` is a *zig-zag* with respect to a simple graph `T` if there exists a simple path
`p` in `T` with at least `2` direction changes under `D`. -/
def IsZigZag (T : SimpleGraph V) (D : Digraph V) : Prop :=
  ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ 2 ≤ D.dirChanges p

/-- Definitional unfolding of `Digraph.IsZigZag`. -/
lemma isZigZag_def (T : SimpleGraph V) (D : Digraph V) :
    D.IsZigZag T = ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ 2 ≤ D.dirChanges p := rfl

/-- Equivalence unfolding `Digraph.IsZigZag`. -/
@[grind =] theorem isZigZag_iff {T : SimpleGraph V} {D : Digraph V} :
    D.IsZigZag T ↔ ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧ 2 ≤ D.dirChanges p := .rfl

/-- Arc reversal preserves and reflects `Digraph.IsZigZag`. -/
@[simp] theorem isZigZag_reverse_iff {T : SimpleGraph V} {D : Digraph V} :
    D.reverse.IsZigZag T ↔ D.IsZigZag T := by simp only [isZigZag_iff, dirChanges_reverse_digraph]

private def IsForwardWalk (D : Digraph V) {T : SimpleGraph V} :
    ∀ {u v : V}, T.Walk u v → Prop
  | _, _, .nil => True
  | x, _, .cons (v := y) _ q => D.Adj x y ∧ IsForwardWalk D q

@[simp] private theorem IsForwardWalk.cons {D : Digraph V} {T : SimpleGraph V}
    {x y z : V} (h : T.Adj x y) (q : T.Walk y z) :
    IsForwardWalk D (.cons h q) ↔ D.Adj x y ∧ IsForwardWalk D q := .rfl

private theorem IsForwardWalk.reflTransGen {D : Digraph V} {T : SimpleGraph V} {u v : V}
    {w : T.Walk u v} (hw : IsForwardWalk D w) : ReflTransGen D.Adj u v := by
  induction w with | nil => exact .refl | cons _ q ih => exact .head hw.1 (ih hw.2)

private theorem IsForwardWalk.append {D : Digraph V} {T : SimpleGraph V} {u v w : V}
    {p : T.Walk u v} {q : T.Walk v w} :
    IsForwardWalk D (p.append q) ↔ IsForwardWalk D p ∧ IsForwardWalk D q := by
  induction p with
  | nil => simp [IsForwardWalk] | cons _ r ih => simp [IsForwardWalk, ih, and_assoc]

@[simp] private theorem IsForwardWalk.append_cons {D : Digraph V} {T : SimpleGraph V}
    {u v w : V} (p : T.Walk u v) (h : T.Adj v w) :
    IsForwardWalk D (p.append (.cons h .nil)) ↔ IsForwardWalk D p ∧ D.Adj v w :=
  by rw [IsForwardWalk.append]; simp [IsForwardWalk]

private theorem IsForwardWalk.concat {D : Digraph V} {T : SimpleGraph V} {u v w : V}
    (p : T.Walk u v) (h : T.Adj v w) :
    IsForwardWalk D (p.concat h) ↔ IsForwardWalk D p ∧ D.Adj v w :=
  by rw [SimpleGraph.Walk.concat_eq_append, IsForwardWalk.append_cons]

private theorem isForwardWalk_reverse_digraph_iff {D : Digraph V} {T : SimpleGraph V} :
    ∀ {u v : V} (w : T.Walk u v), IsForwardWalk D.reverse w ↔ IsForwardWalk D w.reverse
  | _, _, .nil => by simp [IsForwardWalk]
  | _, _, .cons _ q => by
    rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons]
    simp [IsForwardWalk, isForwardWalk_reverse_digraph_iff q, and_comm]

private theorem IsForwardWalk.dirChanges_eq_zero {D : Digraph V} (hD : D.IsOriented)
    {T : SimpleGraph V} :
    ∀ {u v : V} {w : T.Walk u v}, IsForwardWalk D w → D.dirChanges w = 0
  | _, _, .nil, _ => rfl
  | _, _, .cons _ .nil, _ => rfl
  | x, _, .cons (v := y) _ (.cons (v := z) h₂ r), hw => by
    rw [dirChanges_cons_cons, IsForwardWalk.dirChanges_eq_zero hD hw.2]
    have h1 := hD.not_adj_symm hw.1; have h2 := hD.not_adj_symm hw.2.1; split_ifs <;> tauto

private theorem isForwardWalk_arrowWalkToWalk {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    IsForwardWalk D (arrowWalkToWalk (fun _ _ h ↦ hDT.adj_of_adj h) p) := by
  induction p with
  | nil => trivial
  | @cons x y q e ih =>
    change IsForwardWalk D ((arrowWalkToWalk (fun _ _ h ↦ hDT.adj_of_adj h) q).concat
      (hDT.adj_of_adj e.down))
    rw [IsForwardWalk.concat]; exact ⟨ih, e.down⟩

private theorem IsOrientationOf.isForwardWalk_uniquePath_iff {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v : V} :
    IsForwardWalk D (hT.uniquePath u v) ↔ ReflTransGen D.Adj u v := by
  refine ⟨IsForwardWalk.reflTransGen, fun huv ↦ ?_⟩
  obtain ⟨p, hp, -⟩ :=
    exists_isPath_length_eq_of_edist_eq_coe (natCast_dist_eq_edist_of_reflTransGen huv).symm
  rw [← hT.uniquePath_eq_of_isPath (isPath_arrowWalkToWalk (D := D) (G := T)
    (fun _ _ h ↦ hDT.adj_of_adj h) hp)]; exact isForwardWalk_arrowWalkToWalk hDT p

private theorem IsOrientationOf.isForwardWalk_reverse_uniquePath_iff {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v : V} :
    IsForwardWalk D (hT.uniquePath u v).reverse ↔ ReflTransGen D.Adj v u :=
  by rw [hT.uniquePath_reverse, hDT.isForwardWalk_uniquePath_iff hT]

private theorem dirChanges_eq_zero_iff_isForwardWalk {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) :
    ∀ {u v : V} (w : T.Walk u v),
      D.dirChanges w = 0 ↔ IsForwardWalk D w ∨ IsForwardWalk D w.reverse
  | _, _, .nil => by simp [IsForwardWalk]
  | _, _, .cons h₁ .nil => by
    simp only [dirChanges_cons_nil, SimpleGraph.Walk.reverse_cons, SimpleGraph.Walk.reverse_nil,
      SimpleGraph.Walk.nil_append, IsForwardWalk, and_true, true_iff]
    exact hDT.adj_or_adj_of_adj h₁
  | x, _, .cons (v := y) h₁ (.cons (v := z) h₂ r) => by
    refine ⟨fun h0 ↦ ?_, fun h ↦ h.elim (IsForwardWalk.dirChanges_eq_zero hDT.isOriented)
      fun hrev ↦ ?_⟩
    · rw [dirChanges_cons_cons] at h0
      have hd : ¬ ((D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)) :=
        fun h' ↦ by simp [h'] at h0
      rcases (dirChanges_eq_zero_iff_isForwardWalk hDT (.cons h₂ r)).mp (by simp [hd] at h0; omega)
        with hfwd | hbwd
      · rcases hDT.adj_or_adj_of_adj h₁ with hxy | hyx <;>
          [exact .inl ⟨hxy, hfwd⟩; exact absurd (.inr ⟨hyx, hfwd.1⟩) hd]
      · rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hbwd
        rcases hDT.adj_or_adj_of_adj h₁ with hxy | hyx
        · exact absurd (.inl ⟨hxy, hbwd.2⟩) hd
        · refine .inr ?_; rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons,
            SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons]; exact ⟨hbwd, hyx⟩
    · rw [← dirChanges_reverse_walk]; exact IsForwardWalk.dirChanges_eq_zero hDT.isOriented hrev

private lemma not_isForwardWalk_reverse_of_adj {D : Digraph V} (hacyc : D.IsAcyclic)
    {T : SimpleGraph V} {y z w : V} (h₂ : T.Adj y z) (hzy : D.Adj z y) (r : T.Walk z w)
    (hwy : w = y) : ¬ IsForwardWalk D (SimpleGraph.Walk.cons h₂ r).reverse := by
  subst hwy; intro hrev; rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hrev
  exact hacyc w (TransGen.tail' hrev.1.reflTransGen hzy)

private lemma not_isForwardWalk_of_adj {D : Digraph V} (hacyc : D.IsAcyclic)
    {T : SimpleGraph V} {y z w : V} (h₂ : T.Adj y z) (hyz : D.Adj y z) (r : T.Walk z w)
    (hwy : w = y) : ¬ IsForwardWalk D (SimpleGraph.Walk.cons h₂ r) := by
  subst hwy; intro hfwd; exact hacyc w (TransGen.head' hyz hfwd.2.reflTransGen)

private theorem exists_one_dirChange_split {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) :
    ∀ {u v : V} (p : T.Walk u v), p.IsPath → D.dirChanges p = 1 →
      ∃ c : V, u ≠ c ∧ v ≠ c ∧ c ∈ p.support ∧
        ((ReflTransGen D.Adj u c ∧ ReflTransGen D.Adj v c) ∨
          (ReflTransGen D.Adj c u ∧ ReflTransGen D.Adj c v))
  | _, _, .nil, _, h1 => by simp at h1
  | _, _, .cons _ .nil, _, h1 => by simp at h1
  | x, w, .cons (v := y) h₁ (.cons (v := z) h₂ r), hp, h1 => by
    classical
    have hacyc : D.IsAcyclic := hDT.isAcyclic_of_isTree hT
    rw [dirChanges_cons_cons] at h1
    by_cases hd : (D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)
    · have hq0 : D.dirChanges (.cons h₂ r) = 0 := by simp [hd] at h1; omega
      rcases hd with ⟨hxy, hzy⟩ | ⟨hyx, hyz⟩
      · have hq_rev :=
          (dirChanges_eq_zero_iff_isForwardWalk hDT (.cons h₂ r)).mp hq0 |>.resolve_left
            fun hfwd ↦ hDT.isOriented.not_adj_symm hzy hfwd.1
        exact ⟨y, h₁.ne, fun heq ↦ not_isForwardWalk_reverse_of_adj hacyc h₂ hzy r heq hq_rev,
          by simp, .inl ⟨ReflTransGen.single hxy, hq_rev.reflTransGen⟩⟩
      · have hq_fwd :=
          (dirChanges_eq_zero_iff_isForwardWalk hDT (.cons h₂ r)).mp hq0 |>.resolve_right
            fun hbwd ↦ by
              rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hbwd
              exact hDT.isOriented.not_adj_symm hyz hbwd.2
        exact ⟨y, h₁.ne, fun heq ↦ not_isForwardWalk_of_adj hacyc h₂ hyz r heq hq_fwd,
          by simp, .inr ⟨ReflTransGen.single hyx, hq_fwd.reflTransGen⟩⟩
    · have hq1 : D.dirChanges (.cons h₂ r) = 1 := by simp [hd] at h1; omega
      obtain ⟨c, hyc, hwc, hc_supp, hreach⟩ :=
        exists_one_dirChange_split hDT hT (.cons h₂ r) hp.of_cons hq1
      refine ⟨c, fun heq ↦ (List.nodup_cons.mp hp.support_nodup).1 (heq ▸ hc_supp), hwc,
        List.mem_cons_of_mem x hc_supp, ?_⟩
      have hc_r : c ∈ r.support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hc_supp
        exact hc_supp.resolve_left hyc.symm
      have hpath_yc : hT.uniquePath y c = (r.takeUntil c hc_r).cons h₂ := by
        rw [← SimpleGraph.Walk.takeUntil_cons hc_r hyc h₂]
        exact (hT.uniquePath_eq_of_isPath (hp.of_cons.takeUntil _)).symm
      rcases hreach with ⟨huc, hwc'⟩ | ⟨hcu, hcw'⟩
      · have hyz : D.Adj y z := by
          have hfwd := (hDT.isForwardWalk_uniquePath_iff hT).mpr huc
          rw [hpath_yc] at hfwd; exact hfwd.1
        exact .inl ⟨.head ((hDT.adj_or_adj_of_adj h₁).resolve_right
          fun hyx ↦ hd (.inr ⟨hyx, hyz⟩)) huc, hwc'⟩
      · have hzy : D.Adj z y := by
          have hbwd := (hDT.isForwardWalk_reverse_uniquePath_iff hT).mpr hcu
          rw [hpath_yc, SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hbwd
          exact hbwd.2
        exact .inr ⟨hcu.tail ((hDT.adj_or_adj_of_adj h₁).resolve_left
          fun hxy ↦ hd (.inl ⟨hxy, hzy⟩)), hcw'⟩

private theorem uniquePath_append_uniquePath_of_bridge {T : SimpleGraph V} (hT : T.IsTree)
    {u v x y : V} (huv : T.Adj u v)
    (hx : x ∈ T.bridgeReachSet u v) (hy : y ∈ T.bridgeReachSet v u) :
    (hT.uniquePath x u).append (SimpleGraph.Walk.cons huv (hT.uniquePath v y)) =
      hT.uniquePath x y := by
  let q : T.Walk x y := (hT.uniquePath x u).append (SimpleGraph.Walk.cons huv (hT.uniquePath v y))
  have hlen : q.length = T.dist x y := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_cons,
      hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist,
      (hT.isBridge_of_adj huv).dist_eq_add_one_add_of_adj huv hx hy]; omega
  exact hT.uniquePath_eq_of_isPath (q.isPath_of_length_eq_dist hlen)

private lemma dirChanges_uniquePath_eq_zero_of_comparable {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v₀ m : V}
    (hm : m ∈ (hT.uniquePath u v₀).support)
    (hcomp : ReflTransGen D.Adj u v₀ ∨ ReflTransGen D.Adj v₀ u) :
    D.dirChanges (hT.uniquePath u m) = 0 := by
  rw [dirChanges_eq_zero_iff_isForwardWalk hDT]
  rcases hcomp with huv₀ | hv₀u
  · have hfwd := (hDT.isForwardWalk_uniquePath_iff hT).mpr huv₀
    rw [← hT.uniquePath_append_of_mem_support hm, IsForwardWalk.append] at hfwd; exact .inl hfwd.1
  · have hfwd := (hDT.isForwardWalk_uniquePath_iff hT).mpr hv₀u
    have hm' : m ∈ (hT.uniquePath v₀ u).support := by
      rw [← hT.uniquePath_reverse u v₀, SimpleGraph.Walk.support_reverse, List.mem_reverse]
      exact hm
    rw [← hT.uniquePath_append_of_mem_support hm', IsForwardWalk.append] at hfwd
    rw [hT.uniquePath_reverse]; exact .inr hfwd.2

private theorem not_isZigZag_of_hasCoreVertex {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) (hcore : D.HasCoreVertex) :
    ¬ D.IsZigZag T := by
  rintro ⟨u, w, p, hp, h2⟩; obtain ⟨v₀, hv₀⟩ := hcore; let m := hT.median u w v₀
  have hum_dir := dirChanges_uniquePath_eq_zero_of_comparable hDT hT
    (hT.median_mem_uniquePath_right u w v₀) (hv₀ u)
  have hmw_dir : D.dirChanges (hT.uniquePath m w) = 0 := by
    rw [← dirChanges_reverse_walk, hT.uniquePath_reverse]
    exact dirChanges_uniquePath_eq_zero_of_comparable hDT hT
      (hT.median_mem_uniquePath_mid u w v₀) (hv₀ w)
  have hp_eq : p = (hT.uniquePath u m).append (hT.uniquePath m w) :=
    (hT.uniquePath_eq_of_isPath hp).trans
      (hT.uniquePath_append_of_mem_support (hT.median_mem_uniquePath_left u w v₀)).symm
  have hle := dirChanges_append_le D (hT.uniquePath u m) (hT.uniquePath m w)
  rw [← hp_eq, hum_dir, hmw_dir] at hle; omega

private theorem one_le_dirChanges_of_fwd_bwd {D : Digraph V} {T : SimpleGraph V} :
    ∀ {a b c : V}, a ≠ b → b ≠ c → (p₁ : T.Walk a b) → (p₂ : T.Walk b c) →
      p₁.IsPath → IsForwardWalk D p₁ → IsForwardWalk D p₂.reverse →
      1 ≤ D.dirChanges (p₁.append p₂)
  | _, _, _, hab, _, .nil, _, _, _, _ => absurd rfl hab
  | _, _, _, _, hbc, .cons _ .nil, .nil, _, _, _ => absurd rfl hbc
  | _, _, _, _, _, .cons h₁ .nil, .cons h₂ r, _, hp₁, hp₂ => by
    change 1 ≤ D.dirChanges (.cons h₁ (.cons h₂ r)); rw [dirChanges_cons_cons]
    rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hp₂
    split_ifs with hc <;> [omega; exact absurd (.inl ⟨hp₁.1, hp₂.2⟩) hc]
  | _, b, c, _, hbc, .cons (v := y) h₁ (.cons h₂ q), p₂, hp_path, hp₁, hp₂ => by
    have hyb : y ≠ b := fun heq ↦ (List.nodup_cons.mp hp_path.of_cons.support_nodup).1
      (heq ▸ q.end_mem_support)
    have ih := one_le_dirChanges_of_fwd_bwd hyb hbc (.cons h₂ q) p₂ hp_path.of_cons hp₁.2 hp₂
    rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, dirChanges_cons_cons,
      ← SimpleGraph.Walk.cons_append]; omega

private lemma dirChanges_append_add_one_le_nil {D : Digraph V} (hD : D.IsOriented)
    {T : SimpleGraph V} {b c d : V} (p₂ : T.Walk b c) (p₃ : T.Walk c d)
    (hbc : b ≠ c) (hcd : c ≠ d) (hp₂_path : p₂.IsPath)
    (hp₂ : IsForwardWalk D p₂.reverse) (hp₃ : IsForwardWalk D p₃) :
    D.dirChanges p₂ + 1 ≤ D.dirChanges (p₂.append p₃) := by
  have h0 : D.dirChanges p₂ = 0 :=
    (dirChanges_reverse_walk D p₂).symm.trans (hp₂.dirChanges_eq_zero hD)
  have h1 : 1 ≤ D.dirChanges (p₂.append p₃) := by
    rw [← dirChanges_reverse_digraph]
    exact one_le_dirChanges_of_fwd_bwd hbc hcd p₂ p₃ hp₂_path
      ((isForwardWalk_reverse_digraph_iff p₂).mpr hp₂)
      ((isForwardWalk_reverse_digraph_iff p₃.reverse).mpr (by simpa using hp₃))
  omega

private theorem dirChanges_append_add_one_le {D : Digraph V} (hD : D.IsOriented)
    {T : SimpleGraph V} {a b : V} (q : T.Walk a b) :
    ∀ (c d : V) (p₂ : T.Walk b c) (p₃ : T.Walk c d),
      b ≠ c → c ≠ d → p₂.IsPath → IsForwardWalk D p₂.reverse → IsForwardWalk D p₃ →
      D.dirChanges (q.append p₂) + 1 ≤ D.dirChanges (q.append (p₂.append p₃)) := by
  induction q with
  | nil => exact fun c d p₂ p₃ ↦ dirChanges_append_add_one_le_nil hD p₂ p₃
  | @cons x y e h₁ r ih =>
    intro c d p₂ p₃ hbc hcd hp₂_path hp₂ hp₃
    rcases r with _ | @⟨_, z, _, h₂, s⟩
    · rcases p₂ with _ | @⟨_, w, _, h₂, s⟩
      · exact absurd rfl hbc
      · rcases s with _ | @⟨_, t, _, h₃, u'⟩
        · rcases p₃ with _ | @⟨_, v', _, h₃, u'⟩
          · exact absurd rfl hcd
          · change D.dirChanges (.cons h₁ (.cons h₂ .nil)) + 1 ≤
              D.dirChanges (.cons h₁ (.cons h₂ (.cons h₃ u')))
            rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hp₂
            rw [dirChanges_cons_cons, dirChanges_cons_nil, dirChanges_cons_cons,
              dirChanges_cons_cons]
            have hmid : (D.Adj y c ∧ D.Adj v' c) ∨ (D.Adj c y ∧ D.Adj c v') :=
              .inr ⟨hp₂.2, hp₃.1⟩
            simp only [hmid, ↓reduceIte]; split_ifs <;> omega
        · change D.dirChanges (.cons h₁ (.cons h₂ (.cons h₃ u'))) + 1 ≤
            D.dirChanges
              (SimpleGraph.Walk.cons h₁ ((SimpleGraph.Walk.cons h₂ (.cons h₃ u')).append p₃))
          rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons] at hp₂
          rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, dirChanges_cons_cons,
            dirChanges_cons_cons, dirChanges_cons_cons, dirChanges_cons_cons,
            ← SimpleGraph.Walk.cons_append]
          have hwc : w ≠ c := fun heq ↦ (List.nodup_cons.mp hp₂_path.of_cons.support_nodup).1
            (heq ▸ u'.end_mem_support)
          have hnil := dirChanges_append_add_one_le_nil hD (.cons h₃ u') p₃
            hwc hcd hp₂_path.of_cons hp₂.1 hp₃; omega
    · have ih' := ih c d p₂ p₃ hbc hcd hp₂_path hp₂ hp₃
      rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append, dirChanges_cons_cons,
        ← SimpleGraph.Walk.cons_append]
      conv_rhs => rw [SimpleGraph.Walk.cons_append, SimpleGraph.Walk.cons_append,
        dirChanges_cons_cons, ← SimpleGraph.Walk.cons_append]
      omega

private theorem hasCoreVertex_of_not_isZigZag_sink_step {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) (hnozz : ¬ D.IsZigZag T)
    {u v₀ c w : V} (huc_ne : u ≠ c) (hc_supp : c ∈ (hT.uniquePath u v₀).support)
    (huc : ReflTransGen D.Adj u c) (hv₀c : ReflTransGen D.Adj v₀ c)
    (hw : ReflTransGen D.Adj v₀ w) :
    ReflTransGen D.Adj w c ∨ ReflTransGen D.Adj c w := by
  generalize hm : hT.median v₀ c w = m
  have hmv₀c : m ∈ (hT.uniquePath v₀ c).support := hm ▸ hT.median_mem_uniquePath_left v₀ c w
  have hmcw : m ∈ (hT.uniquePath c w).support := hm ▸ hT.median_mem_uniquePath_mid v₀ c w
  have hmv₀w : m ∈ (hT.uniquePath v₀ w).support := hm ▸ hT.median_mem_uniquePath_right v₀ c w
  have hfwd_v₀c := (hDT.isForwardWalk_uniquePath_iff hT).mpr hv₀c
  rw [← hT.uniquePath_append_of_mem_support hmv₀c, IsForwardWalk.append] at hfwd_v₀c
  have hfwd_v₀w := (hDT.isForwardWalk_uniquePath_iff hT).mpr hw
  rw [← hT.uniquePath_append_of_mem_support hmv₀w, IsForwardWalk.append] at hfwd_v₀w
  rcases eq_or_ne m c with rfl | hmc_ne; · exact .inr hfwd_v₀w.2.reflTransGen
  rcases eq_or_ne m w with rfl | hmw_ne; · exact .inl hfwd_v₀c.2.reflTransGen
  exfalso
  have hdist_u_v₀ := hT.dist_add_dist_eq_of_mem_uniquePath_support hc_supp
  have hdist_v₀_c := hT.dist_add_dist_eq_of_mem_uniquePath_support hmv₀c
  have hdist_c_w := hT.dist_add_dist_eq_of_mem_uniquePath_support hmcw
  have hum_dist : T.dist u c + T.dist c m = T.dist u m := by
    have h1 : T.dist u m ≤ T.dist u c + T.dist c m := hT.connected.dist_triangle
    have h2 : T.dist u v₀ ≤ T.dist u m + T.dist m v₀ := hT.connected.dist_triangle
    have hcv : T.dist c v₀ = T.dist v₀ c := T.dist_comm
    have hmc : T.dist m c = T.dist c m := T.dist_comm
    have hmv : T.dist m v₀ = T.dist v₀ m := T.dist_comm; omega
  have hum_eq : (hT.uniquePath u c).append (hT.uniquePath c m) = hT.uniquePath u m :=
    hT.uniquePath_append_of_mem_support ((hT.isAncestor_iff_dist_add_dist_eq).mpr hum_dist)
  have hdisj_supp : ∀ x : V,
      x ∈ (hT.uniquePath u m).support → x ∈ (hT.uniquePath m w).support → x = m := by
    intro x hx_um hx_mw
    have hdx_um := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_um
    have hdx_mw := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_mw
    have hmx : T.dist m x = T.dist x m := T.dist_comm
    have hcw_tri : T.dist c w ≤ T.dist c x + T.dist x w := hT.connected.dist_triangle
    have hcx : T.dist c x = T.dist x c := T.dist_comm
    rw [← hum_eq, SimpleGraph.Walk.mem_support_append_iff] at hx_um
    rcases hx_um with hx_uc | hx_cm
    · have hdx_uc := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_uc
      exact absurd (hT.connected.dist_eq_zero_iff.mp (by omega)).symm hmc_ne
    · have hdx_cm := hT.dist_add_dist_eq_of_mem_uniquePath_support hx_cm
      exact hT.connected.dist_eq_zero_iff.mp (by omega)
  have humw_path : ((hT.uniquePath u m).append (hT.uniquePath m w)).IsPath := by
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, List.nodup_append]
    refine ⟨(hT.uniquePath_isPath u m).support_nodup,
      (hT.uniquePath_isPath m w).support_nodup.tail, fun x hx1 y hy2 heq ↦ ?_⟩
    subst heq; obtain rfl := hdisj_supp x hx1 (List.mem_of_mem_tail hy2)
    have hnd := (hT.uniquePath_isPath x w).support_nodup
    cases hxw : hT.uniquePath x w with
    | nil => simp at hy2
    | cons _ q1 =>
      simp only [hxw, SimpleGraph.Walk.support_cons, List.tail_cons, List.nodup_cons] at hy2 hnd
      exact hnd.1 hy2
  have hpath_eq : (hT.uniquePath u c).append ((hT.uniquePath c m).append (hT.uniquePath m w)) =
      hT.uniquePath u w := by
    rw [SimpleGraph.Walk.append_assoc, hum_eq]; exact hT.uniquePath_eq_of_isPath humw_path
  have hbwd_cm : IsForwardWalk D (hT.uniquePath c m).reverse := by
    rw [hT.uniquePath_reverse]; exact hfwd_v₀c.2
  have h1 := one_le_dirChanges_of_fwd_bwd huc_ne hmc_ne.symm (hT.uniquePath u c)
    (hT.uniquePath c m) (hT.uniquePath_isPath u c)
    ((hDT.isForwardWalk_uniquePath_iff hT).mpr huc) hbwd_cm
  have h2 := dirChanges_append_add_one_le hDT.isOriented (hT.uniquePath u c) m w
    (hT.uniquePath c m) (hT.uniquePath m w) hmc_ne.symm hmw_ne (hT.uniquePath_isPath c m)
    hbwd_cm hfwd_v₀w.2
  rw [hpath_eq] at h2; exact hnozz ⟨u, w, hT.uniquePath u w, hT.uniquePath_isPath u w, by omega⟩

/-- For any orientation `D` of a finite nonempty tree `T`, `D` has a core vertex if and only if
`D` is not a zig-zag orientation of `T`. -/
theorem IsOrientationOf.hasCoreVertex_iff_not_isZigZag [Finite V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T) :
    D.HasCoreVertex ↔ ¬ D.IsZigZag T := by
  classical
  cases nonempty_fintype V
  refine ⟨not_isZigZag_of_hasCoreVertex hDT hT, fun hnozz ↦ ?_⟩
  let compSet : Digraph V → V → Finset V := fun E v ↦
    Finset.univ.filter fun u ↦ ReflTransGen E.Adj u v ∨ ReflTransGen E.Adj v u
  have hstep : ∀ (E : Digraph V) (hET : E.IsOrientationOf T) (hEzz : ¬ E.IsZigZag T)
      (v₀ u c : V), u ≠ c → c ∈ (hT.uniquePath u v₀).support →
      ReflTransGen E.Adj u c → ReflTransGen E.Adj v₀ c → compSet E v₀ ⊆ compSet E c := by
    intro E hET hEzz v₀ u c huc hc_supp huc_r hv₀c_r w hw
    simp only [compSet, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw.elim (fun hwv₀ ↦ .inl (hwv₀.trans hv₀c_r))
      (hasCoreVertex_of_not_isZigZag_sink_step hET hT hEzz huc hc_supp huc_r hv₀c_r)
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset V) (fun v ↦ #(compSet D v)) Finset.univ_nonempty
  by_contra hnocore; simp only [hasCoreVertex_iff, not_exists, not_forall] at hnocore
  obtain ⟨u, hu⟩ := hnocore v₀; have hu_not : u ∉ compSet D v₀ := by simpa [compSet] using hu
  let p := hT.uniquePath u v₀; have hp := hT.uniquePath_isPath u v₀
  have hp_le : D.dirChanges p ≤ 1 := by by_contra hgt; exact hnozz ⟨u, v₀, p, hp, by omega⟩
  have hp_ne0 : D.dirChanges p ≠ 0 := fun h0 ↦ by
    rcases (dirChanges_eq_zero_iff_isForwardWalk hDT p).mp h0 with hfwd | hbwd
    · exact hu (.inl hfwd.reflTransGen)
    · rw [hT.uniquePath_reverse] at hbwd; exact hu (.inr hbwd.reflTransGen)
  obtain ⟨c, huc_ne, _, hc_supp, hsplit⟩ := exists_one_dirChange_split hDT hT p hp (by omega)
  rcases hsplit with ⟨huc, hv₀c⟩ | ⟨hcu, hcv₀⟩
  · have hlt : #(compSet D v₀) < #(compSet D c) := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset (hstep D hDT hnozz v₀ u c huc_ne hc_supp huc hv₀c)
        |>.mpr ⟨u, by simp [compSet, huc], hu_not⟩)
    have hle := hv₀_max c (Finset.mem_univ c); omega
  · have hsub := hstep D.reverse ⟨fun _ _ h1 h2 ↦ hDT.1 h2 h1, by simpa using hDT.2⟩
      (isZigZag_reverse_iff.not.mpr hnozz) v₀ u c huc_ne hc_supp
      (reflTransGen_reverse_iff.mpr hcu) (reflTransGen_reverse_iff.mpr hcv₀)
    have hcomp_rev : ∀ v : V, compSet D.reverse v = compSet D v := fun v ↦ by
      ext w; simp [compSet, reflTransGen_reverse_iff, or_comm]
    rw [hcomp_rev, hcomp_rev] at hsub
    have hlt : #(compSet D v₀) < #(compSet D c) := Finset.card_lt_card
      (Finset.ssubset_iff_of_subset hsub |>.mpr ⟨u, by simp [compSet, hcu], hu_not⟩)
    have hle := hv₀_max c (Finset.mem_univ c); omega

/-- The number of ordered pairs `(u, v) ∈ V × V` such that `v` is reachable from `u` in `D`
along `Relation.ReflTransGen D.Adj`. -/
noncomputable def reachPairCount (D : Digraph V) [Fintype V] : ℕ :=
  let _ := Classical.decRel (ReflTransGen D.Adj)
  (Finset.univ.filter fun p : V × V ↦ ReflTransGen D.Adj p.1 p.2).card

/-- Definitional unfolding of `Digraph.reachPairCount`. -/
lemma reachPairCount_def (D : Digraph V) [Fintype V] : D.reachPairCount =
    (let _ := Classical.decRel (ReflTransGen D.Adj)
    (Finset.univ.filter fun p : V × V ↦ ReflTransGen D.Adj p.1 p.2).card) := rfl

/-- `D.reachPairCount` equals `#{p : V × V | ReflTransGen D.Adj p.1 p.2}`. -/
theorem reachPairCount_eq_card_filter (D : Digraph V) [Fintype V]
    [DecidableRel (ReflTransGen D.Adj)] :
    D.reachPairCount = #{p : V × V | ReflTransGen D.Adj p.1 p.2} := by
  rw [reachPairCount_def]; exact congrArg Finset.card (by ext ⟨u, v⟩; simp)

/-- Arc reversal preserves `Digraph.reachPairCount`. -/
@[simp] theorem reachPairCount_reverse (D : Digraph V) [Fintype V] :
    D.reverse.reachPairCount = D.reachPairCount := by
  classical
  rw [reachPairCount_eq_card_filter, reachPairCount_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨p, hp⟩ ↦ ⟨p.swap, reflTransGen_reverse_iff.mp hp⟩
      invFun := fun ⟨p, hp⟩ ↦ ⟨p.swap, reflTransGen_reverse_iff.mpr (by simpa using hp)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }

/-- Digraph isomorphisms preserve `Digraph.reachPairCount`. -/
theorem Iso.reachPairCount_eq [Fintype V] [Fintype W] {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.reachPairCount = E.reachPairCount := by
  classical
  rw [reachPairCount_eq_card_filter, reachPairCount_eq_card_filter,
    ← Fintype.card_subtype, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(φ x, φ y), (iso_reflTransGen_iff φ).mpr h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨(φ.symm x, φ.symm y), (iso_reflTransGen_iff φ.symm).mpr h⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp }

/-- The empty digraph `⊥` on `V` has `reachPairCount` equal to `Fintype.card V`. -/
@[simp] theorem reachPairCount_bot [Fintype V] :
    (⊥ : Digraph V).reachPairCount = Fintype.card V := by
  classical
  have hbot : ∀ x y : V, ReflTransGen (⊥ : Digraph V).Adj x y ↔ x = y := fun x y ↦
    ⟨fun h ↦ by induction h with | refl => rfl | tail _ hadj => exact False.elim hadj, (· ▸ .refl)⟩
  rw [reachPairCount_eq_card_filter, (by ext ⟨x, y⟩; simp [hbot] :
    (Finset.univ.filter fun p : V × V ↦ ReflTransGen (⊥ : Digraph V).Adj p.1 p.2) =
      Finset.univ.image fun v : V ↦ (v, v)),
    Finset.card_image_of_injective _ (fun x y h ↦ (Prod.mk.inj h).1), Finset.card_univ]

/-- The complete digraph `⊤` on `V` has `reachPairCount` equal to `Fintype.card V * Fintype.card V`.
-/
@[simp] theorem reachPairCount_top [Fintype V] :
    (⊤ : Digraph V).reachPairCount = Fintype.card V * Fintype.card V := by
  classical
  rw [reachPairCount_eq_card_filter, (by ext ⟨x, y⟩; simp [ReflTransGen.single] :
    (Finset.univ.filter fun p : V × V ↦ ReflTransGen (⊤ : Digraph V).Adj p.1 p.2) = Finset.univ),
    Finset.card_univ, Fintype.card_prod]

private def flipSubtree (D : Digraph V) (B : Set V) : Digraph V where
  Adj x y := by classical exact if x ∈ B ∧ y ∈ B then D.Adj y x else D.Adj x y

private theorem flipSubtree_adj {D : Digraph V} {B : Set V} {x y : V} :
    (flipSubtree D B).Adj x y ↔
      (x ∈ B ∧ y ∈ B ∧ D.Adj y x) ∨ (¬ (x ∈ B ∧ y ∈ B) ∧ D.Adj x y) := by
  classical
  change (if x ∈ B ∧ y ∈ B then D.Adj y x else D.Adj x y) ↔ _
  split_ifs with h
  · exact ⟨fun hadj ↦ .inl ⟨h.1, h.2, hadj⟩,
      fun h' ↦ h'.elim (fun ⟨_, _, hadj⟩ ↦ hadj) (fun ⟨hn, _⟩ ↦ (hn h).elim)⟩
  · exact ⟨fun hadj ↦ .inr ⟨h, hadj⟩,
      fun h' ↦ h'.elim (fun ⟨hx, hy, _⟩ ↦ (h ⟨hx, hy⟩).elim) (fun ⟨_, hadj⟩ ↦ hadj)⟩

private theorem isOrientationOf_flipSubtree {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (B : Set V) : (flipSubtree D B).IsOrientationOf T := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  have hsup := (isOrientationOf_iff_inf_reverse_and_sup_reverse.mp hDT).2
  refine ⟨?_, ?_⟩
  · ext x y; simp only [inf_adj, reverse_adj, flipSubtree_adj, bot_adj, iff_false]
    rintro ⟨h1, h2⟩
    rcases h1 with ⟨hx', hy', h1⟩ | ⟨hn, h1⟩ <;> rcases h2 with ⟨hy'', hx'', h2⟩ | ⟨hn', h2⟩ <;>
      first | exact hDT.isOriented.not_adj_symm h1 h2 | exact hn' ⟨hy', hx'⟩ | exact hn ⟨hx'', hy''⟩
  · ext x y; have hTxy : (D ⊔ D.reverse).Adj x y ↔ T.toDigraph.Adj x y := by rw [hsup]
    simp only [sup_adj, reverse_adj, SimpleGraph.toDigraph_adj] at hTxy ⊢
    rw [flipSubtree_adj, flipSubtree_adj, ← hTxy]
    by_cases h : x ∈ B ∧ y ∈ B
    · simp [h]; tauto
    · have h' : ¬ (y ∈ B ∧ x ∈ B) := fun ⟨hy, hx⟩ ↦ h ⟨hx, hy⟩; simp [h, h']; tauto

private theorem isForwardWalk_congr_support {D₁ D₂ : Digraph V} {T : SimpleGraph V} :
    ∀ {u v : V} (w : T.Walk u v),
      (∀ ⦃a b : V⦄, a ∈ w.support → b ∈ w.support → (D₁.Adj a b ↔ D₂.Adj a b)) →
      (IsForwardWalk D₁ w ↔ IsForwardWalk D₂ w)
  | _, _, .nil, _ => .rfl
  | x, _, .cons _ q, h =>
    and_congr (h (by simp) (by simp)) (isForwardWalk_congr_support q fun a b ha hb ↦
      h (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))

private theorem isForwardWalk_reverse_congr_support {D₁ D₂ : Digraph V} {T : SimpleGraph V} :
    ∀ {u v : V} (w : T.Walk u v),
      (∀ ⦃a b : V⦄, a ∈ w.support → b ∈ w.support → (D₁.Adj a b ↔ D₂.Adj b a)) →
      (IsForwardWalk D₁ w ↔ IsForwardWalk D₂ w.reverse)
  | _, _, .nil, _ => by simp [IsForwardWalk]
  | x, _, .cons _ q, h => by
    rw [SimpleGraph.Walk.reverse_cons, IsForwardWalk.append_cons]
    exact (and_congr (h (by simp) (by simp)) (isForwardWalk_reverse_congr_support q
      fun a b ha hb ↦ h (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem x hb))).trans and_comm

private lemma reachPairCount_split_bridge [Fintype V] (E : Digraph V) (A B : Set V)
    {P Q : V → Prop}
    (hiff : ∀ {x y : V}, x ∈ A → y ∈ B → (ReflTransGen E.Adj x y ↔ P x ∧ Q y)) :
    E.reachPairCount =
      Nat.card {p : V × V // ¬ (p.1 ∈ A ∧ p.2 ∈ B) ∧ ReflTransGen E.Adj p.1 p.2} +
        Nat.card {x : V // x ∈ A ∧ P x} * Nat.card {y : V // y ∈ B ∧ Q y} := by
  classical
  rw [reachPairCount_eq_card_filter, Nat.card_eq_fintype_card, Fintype.card_subtype]
  let s := Finset.univ.filter fun p : V × V ↦ ReflTransGen E.Adj p.1 p.2
  let pred : V × V → Prop := fun p ↦ p.1 ∈ A ∧ p.2 ∈ B
  have hcard := Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ hn hp ↦ hn hp :
    Disjoint (s.filter fun p ↦ ¬ pred p) (s.filter pred))
  rw [(by ext p; simp only [Finset.mem_union, Finset.mem_filter, s]; tauto :
    (s.filter fun p ↦ ¬ pred p) ∪ (s.filter pred) = s)] at hcard
  have h2 : Nat.card {p : V × V // pred p ∧ ReflTransGen E.Adj p.1 p.2} =
      Nat.card {x : V // x ∈ A ∧ P x} * Nat.card {y : V // y ∈ B ∧ Q y} := by
    rw [← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ ↦
          ⟨⟨x, hx, (hiff hx hy).mp hxy |>.1⟩, ⟨y, hy, (hiff hx hy).mp hxy |>.2⟩⟩
        invFun := fun ⟨⟨x, hx, px⟩, ⟨y, hy, qy⟩⟩ ↦ ⟨(x, y), ⟨hx, hy⟩, (hiff hx hy).mpr ⟨px, qy⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl }
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h2
  rw [← h2, (by ext p; simp [s, and_comm] :
    (Finset.univ.filter fun p : V × V ↦ ¬ pred p ∧ ReflTransGen E.Adj p.1 p.2) =
      s.filter fun p ↦ ¬ pred p), (by ext p; simp [s, and_comm] :
    (Finset.univ.filter fun p : V × V ↦ pred p ∧ ReflTransGen E.Adj p.1 p.2) =
      s.filter pred), ← hcard]

private theorem reachPairCount_flipSubtree_bridge [Fintype V] {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v : V}
    (huv : T.Adj u v) (hDuv : D.Adj u v) :
    let A := T.bridgeReachSet u v
    let B := T.bridgeReachSet v u
    let D' := flipSubtree D B
    D'.reachPairCount +
        Nat.card {x : V // x ∈ A ∧ ReflTransGen D.Adj x u} *
          Nat.card {y : V // y ∈ B ∧ ReflTransGen D.Adj v y} =
      D.reachPairCount +
        Nat.card {x : V // x ∈ A ∧ ReflTransGen D.Adj x u} *
          Nat.card {y : V // y ∈ B ∧ ReflTransGen D.Adj y v} := by
  classical
  intro A B D'
  have hDT' := isOrientationOf_flipSubtree hDT B
  have hbr := hT.isBridge_of_adj huv; have hbr' : T.IsBridge s(v, u) := by rwa [Sym2.eq_swap]
  have hdisj : Disjoint A B := hbr.disjoint_bridgeReachSet
  have hunion : A ∪ B = Set.univ := hT.connected.preconnected.bridgeReachSet_union_swap u v
  have huA : u ∈ A := T.self_mem_bridgeReachSet u v
  have hvB : v ∈ B := T.self_mem_bridgeReachSet v u
  have hD'uv : D'.Adj u v := by simp [D', flipSubtree_adj, Set.disjoint_left.mp hdisj huA, hDuv]
  have hAA : ∀ {x y : V}, x ∈ A → y ∈ A →
      (ReflTransGen D'.Adj x y ↔ ReflTransGen D.Adj x y) := fun hx hy ↦ by
    rw [← hDT'.isForwardWalk_uniquePath_iff hT, ← hDT.isForwardWalk_uniquePath_iff hT]
    exact isForwardWalk_congr_support (hT.uniquePath _ _) fun a _ ha _ ↦ by
      simp [flipSubtree_adj, Set.disjoint_left.mp hdisj
        (hbr.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath _ _) hx hy ha)]
  have hBB : ∀ {x y : V}, x ∈ B → y ∈ B →
      (ReflTransGen D'.Adj x y ↔ ReflTransGen D.Adj y x) := fun hx hy ↦ by
    rw [← hDT'.isForwardWalk_uniquePath_iff hT, ← hDT.isForwardWalk_reverse_uniquePath_iff hT]
    exact isForwardWalk_reverse_congr_support (hT.uniquePath _ _) fun a b ha hb ↦ by
      simp [B, flipSubtree_adj,
        hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath _ _) hx hy ha,
        hbr'.mem_bridgeReachSet_of_mem_support_of_isPath (hT.uniquePath_isPath _ _) hx hy hb]
  have hBA : ∀ {x y : V}, x ∈ B → y ∈ A →
      ¬ ReflTransGen D.Adj x y ∧ ¬ ReflTransGen D'.Adj x y := fun hx hy ↦
    ⟨fun h ↦ hDT.isOriented.not_adj_symm hDuv (by
      have hf := (hDT.isForwardWalk_uniquePath_iff hT).mpr h
      rw [← uniquePath_append_uniquePath_of_bridge hT huv.symm hx hy, IsForwardWalk.append] at hf
      exact hf.2.1),
     fun h ↦ hDT'.isOriented.not_adj_symm hD'uv (by
      have hf := (hDT'.isForwardWalk_uniquePath_iff hT).mpr h
      rw [← uniquePath_append_uniquePath_of_bridge hT huv.symm hx hy, IsForwardWalk.append] at hf
      exact hf.2.1)⟩
  have hAB_D : ∀ {x y : V}, x ∈ A → y ∈ B →
      (ReflTransGen D.Adj x y ↔ ReflTransGen D.Adj x u ∧ ReflTransGen D.Adj v y) := fun hx hy ↦ by
    rw [← hDT.isForwardWalk_uniquePath_iff hT,
      ← uniquePath_append_uniquePath_of_bridge hT huv hx hy, IsForwardWalk.append]
    simp only [IsForwardWalk.cons, hDuv, true_and, hDT.isForwardWalk_uniquePath_iff hT]
  have hAB_D' : ∀ {x y : V}, x ∈ A → y ∈ B →
      (ReflTransGen D'.Adj x y ↔ ReflTransGen D.Adj x u ∧ ReflTransGen D.Adj y v) :=
    fun {x y} hx hy ↦ by
      rw [← hDT'.isForwardWalk_uniquePath_iff hT,
        ← uniquePath_append_uniquePath_of_bridge hT huv hx hy, IsForwardWalk.append,
        IsForwardWalk.cons, hDT'.isForwardWalk_uniquePath_iff hT,
        hDT'.isForwardWalk_uniquePath_iff hT, hAA hx huA, hBB hvB hy]
      have hD'uv' : (D.flipSubtree B).Adj u v := hD'uv; simp only [hD'uv', true_and]
  have hsame_nonAB :
      Nat.card {p : V × V // ¬ (p.1 ∈ A ∧ p.2 ∈ B) ∧ ReflTransGen D'.Adj p.1 p.2} =
        Nat.card {p : V × V // ¬ (p.1 ∈ A ∧ p.2 ∈ B) ∧ ReflTransGen D.Adj p.1 p.2} := by
    let σ : V × V → V × V := fun p ↦ if p.1 ∈ B ∧ p.2 ∈ B then (p.2, p.1) else p
    have hσ_idem : ∀ p : V × V, σ (σ p) = p :=
      fun ⟨x, y⟩ ↦ by dsimp only [σ]; split_ifs <;> simp_all
    have hσ_notAB : ∀ p : V × V, ¬ ((σ p).1 ∈ A ∧ (σ p).2 ∈ B) ↔ ¬ (p.1 ∈ A ∧ p.2 ∈ B) :=
      fun ⟨x, y⟩ ↦ by dsimp only [σ]; split_ifs with h <;> simp_all [Set.disjoint_right.mp hdisj]
    have hσ_reach : ∀ p : V × V, ¬ (p.1 ∈ A ∧ p.2 ∈ B) →
        (ReflTransGen D'.Adj p.1 p.2 ↔ ReflTransGen D.Adj (σ p).1 (σ p).2) := by
      rintro ⟨x, y⟩ hnAB
      rcases (by rw [← Set.mem_union, hunion]; exact Set.mem_univ x : x ∈ A ∨ x ∈ B) with
        hxA | hxB <;>
        rcases (by rw [← Set.mem_union, hunion]; exact Set.mem_univ y : y ∈ A ∨ y ∈ B) with
          hyA | hyB
      · simp only [σ, Set.disjoint_left.mp hdisj hxA, false_and, ↓reduceIte]; exact hAA hxA hyA
      · exact (hnAB ⟨hxA, hyB⟩).elim
      · simp only [σ, Set.disjoint_left.mp hdisj hyA, and_false, ↓reduceIte]
        exact iff_of_false (hBA hxB hyA).2 (hBA hxB hyA).1
      · simp only [σ, hxB, hyB, and_self, ↓reduceIte]; exact hBB hxB hyB
    exact Nat.card_congr
      { toFun := fun ⟨p, hp1, hp2⟩ ↦ ⟨σ p, (hσ_notAB p).mpr hp1, (hσ_reach p hp1).mp hp2⟩
        invFun := fun ⟨q, hq1, hq2⟩ ↦ ⟨σ q, (hσ_notAB q).mpr hq1,
          (hσ_reach (σ q) ((hσ_notAB q).mpr hq1)).mpr (by simpa [hσ_idem q] using hq2)⟩
        left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (hσ_idem p)
        right_inv := fun ⟨q, _⟩ ↦ Subtype.ext (hσ_idem q) }
  rw [reachPairCount_split_bridge D' A B hAB_D', reachPairCount_split_bridge D A B hAB_D,
    hsame_nonAB]; omega

private theorem card_to_le_card_from_of_max_reachPairCount [Fintype V] {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount)
    {u v : V} (huv : T.Adj u v) (hDuv : D.Adj u v) :
    Nat.card {y : V // y ∈ T.bridgeReachSet v u ∧ ReflTransGen D.Adj y v} ≤
      Nat.card {y : V // y ∈ T.bridgeReachSet v u ∧ ReflTransGen D.Adj v y} := by
  have heq := reachPairCount_flipSubtree_bridge hDT hT huv hDuv; dsimp only at heq
  have hle := hmax _ (isOrientationOf_flipSubtree hDT (T.bridgeReachSet v u))
  exact Nat.le_of_mul_le_mul_left (by omega)
    (Nat.card_pos_iff.mpr ⟨⟨u, T.self_mem_bridgeReachSet u v, .refl⟩, Subtype.finite⟩ :
      0 < Nat.card {x : V // x ∈ T.bridgeReachSet u v ∧ ReflTransGen D.Adj x u})

private theorem card_from_le_card_to_of_max_reachPairCount [Fintype V] {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount)
    {c d : V} (hcd : T.Adj c d) (hDcd : D.Adj c d) :
    Nat.card {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj c y} ≤
      Nat.card {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj y c} := by
  simpa only [reflTransGen_reverse_iff] using card_to_le_card_from_of_max_reachPairCount
    (D := D.reverse) ⟨fun _ _ h1 h2 ↦ hDT.1 h2 h1, by simpa using hDT.2⟩ hT
    (fun E' hE' ↦ by rw [reachPairCount_reverse]; exact hmax E' hE')
    hcd.symm (reverse_adj.mpr hDcd)

private theorem exists_first_change_after_backward {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) :
    ∀ {y z w : V} (h₂ : T.Adj y z) (r : T.Walk z w),
      (SimpleGraph.Walk.cons h₂ r).IsPath → 1 ≤ D.dirChanges (.cons h₂ r) → D.Adj z y →
      ∃ c d : V, ∃ hcd : T.Adj c d, D.Adj c d ∧ c ≠ y ∧ ReflTransGen D.Adj c y ∧
        ∃ (p₁ : T.Walk y c) (p₂ : T.Walk d w),
          SimpleGraph.Walk.cons h₂ r = p₁.append (.cons hcd p₂)
  | _, _, _, _, .nil, _, h1, _ => by simp at h1
  | a, z, _, h₂, .cons (v := t) h₃ u', hq, h1, hzy => by
    rcases hDT.adj_or_adj_of_adj h₃ with hzt | htz
    · exact ⟨z, t, h₃, hzt, h₂.ne.symm, ReflTransGen.single hzy, .cons h₂ .nil, u', rfl⟩
    · have hno : ¬ ((D.Adj a z ∧ D.Adj t z) ∨ (D.Adj z a ∧ D.Adj z t)) := by
        rintro (⟨haz, _⟩ | ⟨_, hzt⟩) <;>
          [exact hDT.isOriented.not_adj_symm hzy haz; exact hDT.isOriented.not_adj_symm htz hzt]
      rw [dirChanges_cons_cons] at h1
      obtain ⟨c, d, hcd, hDcd, hcz, hcy, p₁, p₂, hp_eq⟩ :=
        exists_first_change_after_backward hDT h₃ u' hq.of_cons (by simp [hno] at h1; omega) htz
      exact ⟨c, d, hcd, hDcd, fun heq' ↦ (List.nodup_cons.mp hq.support_nodup).1
        (by rw [hp_eq, ← heq']; simp), hcy.tail hzy, .cons h₂ p₁, p₂, by rw [hp_eq]; rfl⟩

private lemma bridgeReachSet_of_cons_append_cons {T : SimpleGraph V} {x y c d w : V}
    (h₁ : T.Adj x y) (hcd : T.Adj c d) (p₁ : T.Walk y c) (p₂ : T.Walk d w)
    (hp : ((SimpleGraph.Walk.cons h₁ p₁).append (.cons hcd p₂)).IsPath) :
    c ∈ T.bridgeReachSet y x ∧ y ∈ T.bridgeReachSet c d := by
  have hsupp := hp.support_nodup; rw [SimpleGraph.Walk.support_append] at hsupp
  refine ⟨(T.reachable_deleteEdges_iff_exists_walk (v' := y) (w' := c)).mpr
    ⟨p₁, fun hmem ↦ (List.nodup_cons.mp hp.support_nodup).1
      ((SimpleGraph.Walk.mem_support_append_iff p₁ _).mpr
        (.inl (SimpleGraph.Walk.fst_mem_support_of_mem_edges p₁ (Sym2.eq_swap ▸ hmem))))⟩,
    (T.reachable_deleteEdges_iff_exists_walk (v' := c) (w' := y)).mpr ⟨p₁.reverse, fun hmem ↦
      List.disjoint_of_nodup_append hsupp (List.mem_cons_of_mem x (by
        simpa using SimpleGraph.Walk.snd_mem_support_of_mem_edges p₁.reverse hmem)) (by simp)⟩⟩

private lemma exists_zigZag_bridge_quad_aux {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) :
    ∀ {u w : V} (p : T.Walk u w), p.IsPath → 2 ≤ D.dirChanges p →
      (∃ a b c d : V, T.Adj a b ∧ T.Adj c d ∧
        c ∈ T.bridgeReachSet b a ∧ b ∈ T.bridgeReachSet c d ∧
        D.Adj a b ∧ b ≠ c ∧ ReflTransGen D.Adj c b ∧ D.Adj c d) ∨
      (∃ a b c d : V, T.Adj a b ∧ T.Adj c d ∧
        c ∈ T.bridgeReachSet b a ∧ b ∈ T.bridgeReachSet c d ∧
        D.reverse.Adj a b ∧ b ≠ c ∧ ReflTransGen D.reverse.Adj c b ∧ D.reverse.Adj c d)
  | _, _, .nil, _, h2 => by simp at h2
  | _, _, .cons _ .nil, _, h2 => by simp at h2
  | x, w, .cons (v := y) h₁ (.cons (v := z) h₂ r), hp, h2 => by
    have hstep : ∀ (E : Digraph V) (hET : E.IsOrientationOf T),
        1 ≤ E.dirChanges (.cons h₂ r) → E.Adj x y → E.Adj z y →
        ∃ a b c d : V, T.Adj a b ∧ T.Adj c d ∧ c ∈ T.bridgeReachSet b a ∧
          b ∈ T.bridgeReachSet c d ∧ E.Adj a b ∧ b ≠ c ∧ ReflTransGen E.Adj c b ∧ E.Adj c d := by
      intro E hET h1 hxy hzy
      obtain ⟨c, d, hcd, hEcd, hcy, hcy_reach, p₁, p₂, hp_eq⟩ :=
        exists_first_change_after_backward hET h₂ r hp.of_cons h1 hzy
      obtain ⟨hcB, hyA⟩ := bridgeReachSet_of_cons_append_cons h₁ hcd p₁ p₂
        ((show SimpleGraph.Walk.cons h₁ (.cons h₂ r) =
          (SimpleGraph.Walk.cons h₁ p₁).append (.cons hcd p₂) from by rw [hp_eq]; rfl) ▸ hp)
      exact ⟨x, y, c, d, h₁, hcd, hcB, hyA, hxy, hcy.symm, hcy_reach, hEcd⟩
    rw [dirChanges_cons_cons] at h2
    by_cases hd : (D.Adj x y ∧ D.Adj z y) ∨ (D.Adj y x ∧ D.Adj y z)
    · have h1 : 1 ≤ D.dirChanges (.cons h₂ r) := by simp [hd] at h2; omega
      rcases hd with ⟨hxy, hzy⟩ | ⟨hyx, hyz⟩ <;>
        [exact .inl (hstep D hDT h1 hxy hzy);
         exact .inr (hstep D.reverse ⟨fun _ _ h1' h2' ↦ hDT.1 h2' h1', by simpa using hDT.2⟩
           (by rwa [dirChanges_reverse_digraph]) (reverse_adj.mpr hyx)
           (reverse_adj.mpr hyz))]
    · exact exists_zigZag_bridge_quad_aux hDT (.cons h₂ r) hp.of_cons (by simp [hd] at h2; omega)

private lemma mem_bridgeReachSet_of_reflTransGen {D : Digraph V} {T : SimpleGraph V}
    (hDT : D.IsOrientationOf T) (hT : T.IsTree) {u v c y : V} (huv : T.Adj u v)
    (hcB : c ∈ T.bridgeReachSet v u) (hvc : v ≠ c) (hcv : ReflTransGen D.Adj c v)
    (hyc : ReflTransGen D.Adj y c) : y ∈ T.bridgeReachSet v u := by
  by_contra hy_notB
  have hyA := (hT.connected.preconnected.mem_bridgeReachSet_swap_iff_notMem
    (hT.isBridge_of_adj huv) y).not.mp hy_notB |> not_not.mp
  have hfwd := (hDT.isForwardWalk_uniquePath_iff hT).mpr hyc
  rw [← uniquePath_append_uniquePath_of_bridge hT huv hyA hcB, IsForwardWalk.append] at hfwd
  exact hvc ((hDT.isAcyclic_of_isTree hT).eq_of_reflTransGen hfwd.2.2.reflTransGen hcv)

private theorem not_isZigZag_of_max_reachPairCount_aux [Fintype V] {D : Digraph V}
    {T : SimpleGraph V} (hDT : D.IsOrientationOf T) (hT : T.IsTree)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount)
    {a b c d : V} (hab : T.Adj a b) (hcd : T.Adj c d)
    (hcB : c ∈ T.bridgeReachSet b a) (hbA : b ∈ T.bridgeReachSet c d)
    (hDab : D.Adj a b) (hbc : b ≠ c) (hcb : ReflTransGen D.Adj c b) (hDcd : D.Adj c d) :
    False := by
  have hacyc := hDT.isAcyclic_of_isTree hT
  have hle1 := card_to_le_card_from_of_max_reachPairCount hDT hT hmax hab hDab
  have hle2 := card_from_le_card_to_of_max_reachPairCount hDT hT hmax hcd hDcd
  have hcard1 := Nat.card_le_card_of_injective
    (fun ⟨y, _, hyc⟩ ↦ ⟨y, mem_bridgeReachSet_of_reflTransGen hDT hT hab hcB hbc hcb hyc,
      hyc.trans hcb⟩ :
      {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj y c} →
        {y : V // y ∈ T.bridgeReachSet b a ∧ ReflTransGen D.Adj y b})
    fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h)
  let hsub2 : {y : V // y ∈ T.bridgeReachSet b a ∧ ReflTransGen D.Adj b y} →
      {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj c y} := fun ⟨y, _, hby⟩ ↦
    ⟨y, mem_bridgeReachSet_of_reflTransGen (D := D.reverse)
      ⟨fun _ _ h1 h2 ↦ hDT.1 h2 h1, by simpa using hDT.2⟩ hT hcd.symm hbA hbc.symm
      (reflTransGen_reverse_iff.mpr hcb) (reflTransGen_reverse_iff.mpr hby), hcb.trans hby⟩
  let _ := Fintype.ofFinite {y : V // y ∈ T.bridgeReachSet b a ∧ ReflTransGen D.Adj b y}
  let _ := Fintype.ofFinite {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj c y}
  have hcard2 : Nat.card {y : V // y ∈ T.bridgeReachSet b a ∧ ReflTransGen D.Adj b y} <
      Nat.card {y : V // y ∈ T.bridgeReachSet c d ∧ ReflTransGen D.Adj c y} := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_lt_of_injective_of_notMem hsub2
      (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Subtype.ext (Subtype.mk.inj h))
      (b := ⟨c, T.self_mem_bridgeReachSet c d, .refl⟩)
      (by rintro ⟨⟨y, _, hby⟩, heq⟩; obtain rfl : y = c := congrArg Subtype.val heq
          exact hbc (hacyc.eq_of_reflTransGen hby hcb))
  omega

/-- **Henning--Oellermann (2004), zig-zag exclusion**: if an orientation `D` of a finite tree `T`
maximizes `reachPairCount` among all orientations of `T`, then `D` is not a zig-zag orientation of
`T`. -/
theorem IsOrientationOf.not_isZigZag_of_max_reachPairCount [Fintype V] {T : SimpleGraph V}
    (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount) :
    ¬ D.IsZigZag T := by
  rintro ⟨u, w, p, hp, h2⟩
  rcases exists_zigZag_bridge_quad_aux hDT p hp h2 with
    ⟨a, b, c, d, hab, hcd, hcB, hbA, hDab, hbc, hcb, hDcd⟩ |
    ⟨a, b, c, d, hab, hcd, hcB, hbA, hDab, hbc, hcb, hDcd⟩ <;>
    [exact not_isZigZag_of_max_reachPairCount_aux hDT hT hmax hab hcd hcB hbA hDab hbc hcb hDcd;
     exact not_isZigZag_of_max_reachPairCount_aux (D := D.reverse)
       ⟨fun _ _ h1 h2' ↦ hDT.1 h2' h1, by simpa using hDT.2⟩ hT
       (fun E' hE' ↦ by rw [reachPairCount_reverse]; exact hmax E' hE')
       hab hcd hcB hbA hDab hbc hcb hDcd]

/-- **Henning--Oellermann (2004), core-vertex theorem**: if an orientation `D` of a finite nonempty
tree `T` maximizes `reachPairCount` among all orientations of `T`, then `D` has a core vertex. -/
theorem IsOrientationOf.hasCoreVertex_of_max_reachPairCount [Fintype V] [Nonempty V]
    {T : SimpleGraph V} (hT : T.IsTree) {D : Digraph V} (hDT : D.IsOrientationOf T)
    (hmax : ∀ D' : Digraph V, D'.IsOrientationOf T → D'.reachPairCount ≤ D.reachPairCount) :
    D.HasCoreVertex :=
  (hDT.hasCoreVertex_iff_not_isZigZag hT).mpr (hDT.not_isZigZag_of_max_reachPairCount hT hmax)

end CoreAndZigZag

/-! ### 5. Concrete Witnesses on `Fin 4` and `Fin 2` -/

section Witnesses

/-- Zig-zag orientation `0 → 1 ← 2 → 3` of `SimpleGraph.pathGraph 4` on `Fin 4`: transitive,
with `wienerIndex = arcCount = 3`, `reachPairCount = 7`, `IsZigZag (pathGraph 4)`, and no core
vertex. -/
def zigZagPathFinFour : Digraph (Fin 4) :=
  ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3)⟩

instance instDecidableRelZigZagPathFinFourAdj : DecidableRel zigZagPathFinFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _ ∨ _))

/-- Monotone orientation `0 → 1 → 2 → 3` of `SimpleGraph.pathGraph 4` on `Fin 4`: has a core
vertex, avoids zig-zags, and satisfies `wienerIndex = 10 > 3 = arcCount` and
`reachPairCount = 10`. -/
def monotonePathFinFour : Digraph (Fin 4) := ⟨fun u v ↦ (u : ℕ) + 1 = (v : ℕ)⟩

instance instDecidableRelMonotonePathFinFourAdj : DecidableRel monotonePathFinFour.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ = _))

private lemma isOrientationOf_zigZagPathFinFour :
    zigZagPathFinFour.IsOrientationOf (SimpleGraph.pathGraph 4) :=
  isOrientationOf_iff_inf_reverse_and_sup_reverse.mpr
    ⟨(by ext u v; simp only [inf_adj, reverse_adj, zigZagPathFinFour, bot_adj, iff_false,
        not_and]; fin_cases u <;> fin_cases v <;> decide),
     (by ext u v; simp only [sup_adj, reverse_adj, zigZagPathFinFour, SimpleGraph.toDigraph_adj,
        SimpleGraph.pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide)⟩

private lemma isOrientationOf_monotonePathFinFour :
    monotonePathFinFour.IsOrientationOf (SimpleGraph.pathGraph 4) := by
  rw [isOrientationOf_iff_inf_reverse_and_sup_reverse]
  refine ⟨?_, ?_⟩
  · ext u v; simp only [inf_adj, reverse_adj, monotonePathFinFour, bot_adj, iff_false, not_and]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v; simp only [sup_adj, reverse_adj, monotonePathFinFour, SimpleGraph.toDigraph_adj,
      SimpleGraph.pathGraph_adj]

/-- Positive and negative witnesses on `SimpleGraph.pathGraph 4` (`Fin 4`):
`zigZagPathFinFour` (`0 → 1 ← 2 → 3`) is a zig-zag orientation without a core vertex that achieves
minimum Wiener index `wienerIndex = arcCount = 3`, whereas `monotonePathFinFour` (`0 → 1 → 2 → 3`)
has a core vertex, is not a zig-zag, and has `wienerIndex = 10 > 3 = arcCount`. -/
theorem pathGraph_four_orientation_witnesses :
    (zigZagPathFinFour.IsOrientationOf (SimpleGraph.pathGraph 4) ∧
      zigZagPathFinFour.IsZigZag (SimpleGraph.pathGraph 4) ∧ ¬ zigZagPathFinFour.HasCoreVertex ∧
      zigZagPathFinFour.wienerIndex = zigZagPathFinFour.arcCount ∧
      zigZagPathFinFour.arcCount = 3) ∧
    (monotonePathFinFour.IsOrientationOf (SimpleGraph.pathGraph 4) ∧
      ¬ monotonePathFinFour.IsZigZag (SimpleGraph.pathGraph 4) ∧
      monotonePathFinFour.HasCoreVertex ∧ monotonePathFinFour.wienerIndex = 10 ∧
      monotonePathFinFour.wienerIndex ≠ monotonePathFinFour.arcCount) := by
  have hT : (SimpleGraph.pathGraph 4).IsTree := SimpleGraph.isTree_pathGraph.mpr (by decide)
  have hO1 := isOrientationOf_zigZagPathFinFour; have hO2 := isOrientationOf_monotonePathFinFour
  have hzz1 : zigZagPathFinFour.IsZigZag (SimpleGraph.pathGraph 4) := by
    let p : (SimpleGraph.pathGraph 4).Walk (0 : Fin 4) 3 :=
      .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide) .nil))
    exact ⟨0, 3, p, SimpleGraph.Walk.IsPath.mk' (by decide), by
      dsimp only [p]; rw [dirChanges_cons_cons, dirChanges_cons_cons, dirChanges_cons_nil]
      split_ifs <;> simp_all [zigZagPathFinFour]⟩
  have hw1 : zigZagPathFinFour.wienerIndex = zigZagPathFinFour.arcCount :=
    hO1.isOriented.wienerIndex_eq_arcCount_iff_isTransitive.mpr fun a b c hab hbc ↦ by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [zigZagPathFinFour]
  have hreach : ∀ u v : Fin 4, ReflTransGen monotonePathFinFour.Adj u v ↔ u ≤ v := by
    have aux : ∀ d u : ℕ, (hu : u < 4) → (hud : u + d < 4) →
        ReflTransGen monotonePathFinFour.Adj ⟨u, hu⟩ ⟨u + d, hud⟩ := fun d ↦ by
      induction d with | zero => intro u hu _; exact .refl | succ d ih =>
        intro u hu hud; exact (ih u hu (by omega)).tail (by simp [monotonePathFinFour]; omega)
    exact fun u v ↦ ⟨fun h ↦ by induction h with | refl => exact le_rfl | tail _ hadj ih =>
      have hadj' : (_ : ℕ) + 1 = (_ : ℕ) := hadj; exact ih.trans (by omega),
      fun huv ↦ by obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le huv
                   exact (show v = ⟨u.1 + d, by omega⟩ from Fin.ext hd) ▸ aux d u.1 u.2 (by omega)⟩
  have hcore2 : monotonePathFinFour.HasCoreVertex :=
    ⟨0, fun u ↦ .inr ((hreach 0 u).mpr (Fin.zero_le u))⟩
  have hw2 : monotonePathFinFour.wienerIndex = 10 := by
    simp_rw [wienerIndex_def, (fun u v : Fin 4 ↦ by
      split_ifs with huv
      · rw [hO2.dist_eq_dist_of_reflTransGen hT ((hreach u v).mpr huv),
          SimpleGraph.dist_pathGraph_eq_natDist]; simp [Nat.dist]; omega
      · exact dist_eq_zero_of_not_reflTransGen (fun h ↦ huv ((hreach u v).mp h)) :
      ∀ u v : Fin 4, monotonePathFinFour.dist u v = if u ≤ v then (v : ℕ) - (u : ℕ) else 0)]; decide
  exact ⟨⟨hO1, hzz1, (hO1.hasCoreVertex_iff_not_isZigZag hT).not.mpr (not_not.mpr hzz1),
    hw1, by rw [arcCount_eq_card_filter]; decide⟩,
    ⟨hO2, (hO2.hasCoreVertex_iff_not_isZigZag hT).mp hcore2, hcore2, hw2, by
      have harc2 : monotonePathFinFour.arcCount = 3 := by rw [arcCount_eq_card_filter]; decide
      omega⟩⟩

/-- Sharpness counterexample on `Fin 2`: the symmetric complete digraph `(⊤ : SimpleGraph
(Fin 2)).toDigraph` is loopless and satisfies `wienerIndex = arcCount = 2`, yet is not
transitive (demonstrating why asymmetry `Digraph.IsOriented` is required for `D.IsTransitive`). -/
theorem exists_fin_two_isLoopless_wienerIndex_eq_arcCount_not_isTransitive :
    ∃ D : Digraph (Fin 2), D.IsLoopless ∧ D.wienerIndex = D.arcCount ∧ ¬ D.IsTransitive := by
  refine ⟨(⊤ : SimpleGraph (Fin 2)).toDigraph, SimpleGraph.isLoopless_toDigraph _, ?_,
    fun htr ↦ (by simp : ¬ (⊤ : SimpleGraph (Fin 2)).toDigraph.Adj 0 0)
      (htr (by simp : (⊤ : SimpleGraph (Fin 2)).toDigraph.Adj 0 1) (by simp))⟩
  let _ : DecidableRel (⊤ : SimpleGraph (Fin 2)).toDigraph.Adj :=
    fun u v ↦ inferInstanceAs (Decidable (u ≠ v))
  rw [(by simp_rw [wienerIndex_def, (fun u v : Fin 2 ↦ by
    split_ifs with huv
    · subst huv; simp
    · have hed : (⊤ : SimpleGraph (Fin 2)).toDigraph.edist u v = 1 :=
        edist_eq_one_of_adj_of_ne (by simpa using huv) huv
      simp [dist_def, hed] :
    ∀ u v : Fin 2, (⊤ : SimpleGraph (Fin 2)).toDigraph.dist u v = if u = v then 0 else 1)]; decide :
    (⊤ : SimpleGraph (Fin 2)).toDigraph.wienerIndex = 2),
    (by rw [arcCount_eq_card_filter]; decide : (⊤ : SimpleGraph (Fin 2)).toDigraph.arcCount = 2)]
end Witnesses
end Digraph
