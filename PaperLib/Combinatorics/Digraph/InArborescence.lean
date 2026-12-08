module

public import CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.OutForest
public import PaperLib.Combinatorics.Digraph.RootedForest

/-!
# Spanning In-Arborescences and Unique Directed Paths

This module develops spanning in-arborescences (oriented spanning trees directed toward a root `r`,
using upstream `Digraph.IsInArborescence` from
`CslibFrontier.Foundations.Combinatorics.Digraph.Arborescence`) and their counting and
path-uniqueness theory for directed graphs (`Digraph V`, permitting self-loops unless excluded
explicitly), building on `PaperLib.Combinatorics.Digraph.OutForest`,
`PaperLib.Combinatorics.Digraph.RootedForest`, and
`PaperLib.Combinatorics.Digraph.DirectedPathCycle`:

1. **In-arborescences and equivalent characterizations** (`Digraph.IsInArborescence`):
   unique directed walks to a root `r`, reachability, sink/acyclicity/orientation/looplessness and
   unique-out-neighbor consequences, inclusion-minimality (`IsInArborescence.eq_of_le`),
   isomorphism invariance, and equivalences with reversed out-forests, oriented trees reaching `r`,
   acyclic unique simple paths, deterministic out-degree-`1` reachability, and finite underlying
   trees with prescribed out-degrees.
2. **Spanning in-arborescence counts and unique simple paths**
   (`Digraph.spanningInArborescenceCount`):
   self-loop invariance `Digraph.spanningInArborescenceCount_loopless`, equivalence between
   universal count `1` and unique simple directed paths between all vertex pairs in `D.loopless`,
   and weak-connectivity and degree-balance consequences.
3. **Non-vacuity and separation benchmarks on `Fin 3`**:
   explicit in-arborescence and spanning-count witnesses on `Fin 3`, `directedCycle 3`, and `⊥`.

## Main declarations

- `Digraph.isInArborescence_def`, `Digraph.isInArborescence_iff`,
  `Digraph.IsInArborescence.reflTransGen`, `Digraph.IsInArborescence.isSink_root`,
  `Digraph.IsInArborescence.isAcyclic`, `Digraph.IsInArborescence.isOriented`,
  `Digraph.IsInArborescence.isLoopless`, `Digraph.IsInArborescence.existsUnique_adj_of_ne`,
  `Digraph.IsInArborescence.eq_of_le`, `Digraph.Iso.isInArborescence_iff`
- `Digraph.isInArborescence_iff_reverse_isOutForest`,
  `Digraph.isInArborescence_iff_isOrientedTree_and_reflTransGen`,
  `Digraph.isInArborescence_iff_isAcyclic_and_unique_path`,
  `Digraph.isInArborescence_iff_unique_out_and_reflTransGen`,
  `Digraph.isInArborescence_iff_isTree_and_outDegree`,
  `Digraph.IsInArborescence.outDegree_root`, `Digraph.IsInArborescence.outDegree_of_ne`
- `Digraph.spanningInArborescenceCount`, `Digraph.spanningInArborescenceCount_def`,
  `Digraph.spanningInArborescenceCount_eq_one_iff`,
  `Digraph.spanningInArborescenceCount_loopless`,
  `Digraph.forall_spanningInArborescenceCount_eq_one_iff_unique_path`,
  `Digraph.connected_of_forall_spanningInArborescenceCount_eq_one`,
  `Digraph.isBalanced_of_forall_spanningInArborescenceCount_eq_one`
- `Digraph.isInArborescence_starInFinThree`, `Digraph.not_isInArborescence_directedCycle_fin3`,
  `Digraph.spanningInArborescenceCount_directedCycle_fin3`,
  `Digraph.spanningInArborescenceCount_bot_fin3`
-/

public section

open Finset Function Relation

namespace Digraph

/-! ### 1. In-Arborescences and Equivalent Characterizations -/

section InArborescence
variable {V W : Type*}

/-- Every vertex reaches the root `r` along directed arcs of an in-arborescence `T`. -/
theorem IsInArborescence.reflTransGen {T : Digraph V} {r : V} (h : T.IsInArborescence r)
    (u : V) : ReflTransGen T.Adj u r :=
  h.reachable u

/-- The root `r` of an in-arborescence `T` is a sink of `T`. -/
theorem IsInArborescence.isSink_root {T : Digraph V} {r : V} (h : T.IsInArborescence r) :
    T.IsSink r :=
  isSink_iff.mpr h.not_adj_root

/-- Every non-root vertex `u ≠ r` of an in-arborescence `T` has a unique out-neighbor in `T`. -/
theorem IsInArborescence.existsUnique_adj_of_ne {T : Digraph V} {r : V}
    (h : T.IsInArborescence r) {u : V} (hur : u ≠ r) : ∃! w : V, T.Adj u w :=
  h.existsUnique_adj u hur

/-- `T` is an in-arborescence rooted at `r` if and only if `r` is a sink of `T`, every vertex
`u ≠ r` has a unique out-neighbor in `T`, and every vertex reaches `r` along directed arcs of `T`.
-/
theorem isInArborescence_iff_unique_out_and_reflTransGen {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔
      T.IsSink r ∧ (∀ u : V, u ≠ r → ∃! w : V, T.Adj u w) ∧ ∀ u : V, ReflTransGen T.Adj u r :=
  ⟨fun h ↦ ⟨h.isSink_root, h.existsUnique_adj, h.reachable⟩,
    fun ⟨hsink, hout, hreach⟩ ↦ ⟨isSink_iff.mp hsink, hout, hreach⟩⟩

/-- Every in-arborescence is directed-acyclic. -/
theorem IsInArborescence.isAcyclic {T : Digraph V} {r : V} (h : T.IsInArborescence r) :
    T.IsAcyclic := by
  have hout_eq : ∀ {u w₁ w₂ : V}, T.Adj u w₁ → T.Adj u w₂ → w₁ = w₂ := fun {u w₁ w₂} h₁ h₂ ↦ by
    by_cases hur : u = r
    · subst hur; exact (h.not_adj_root w₁ h₁).elim
    · exact (h.existsUnique_adj u hur).unique h₁ h₂
  rw [isAcyclic_iff]
  have hno_loop : ∀ {u : V}, ReflTransGen T.Adj u r → ¬ TransGen T.Adj u u := by
    intro u hur
    refine ReflTransGen.head_induction_on hur (fun hrr ↦ ?_) fun {a b} hab _ ih haa ↦ ?_
    · obtain ⟨w, hrw, -⟩ := TransGen.head'_iff.mp hrr
      exact h.not_adj_root w hrw
    · obtain ⟨w, haw, hwa⟩ := TransGen.head'_iff.mp haa
      rw [hout_eq haw hab] at hwa
      exact ih (TransGen.tail' hwa hab)
  exact fun u ↦ hno_loop (h.reachable u)

/-- Every in-arborescence is oriented (asymmetric). -/
theorem IsInArborescence.isOriented {T : Digraph V} {r : V} (h : T.IsInArborescence r) :
    T.IsOriented :=
  h.isAcyclic.isOriented

/-- Every in-arborescence is loopless. -/
theorem IsInArborescence.isLoopless {T : Digraph V} {r : V} (h : T.IsInArborescence r) :
    T.IsLoopless :=
  h.isAcyclic.isLoopless

private lemma arrowWalk_eq_nil_or_head {D : Digraph V} {u v : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) :
    (∃ h : u = v, p = h ▸ TauCeti.ArrowWalk.nil u) ∨
      ∃ (w : V) (hw : D.Adj u w) (q : TauCeti.ArrowWalk D.AdjHom w v),
        p = ((TauCeti.ArrowWalk.nil u).cons ⟨hw⟩).comp q := by
  induction p with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons _ z _ e ih =>
    rcases ih with ⟨rfl, rfl⟩ | ⟨w, hw, q, rfl⟩
    · exact .inr ⟨z, e.down, .nil z, rfl⟩
    · exact .inr ⟨w, hw, q.cons e, rfl⟩

/-- Two in-arborescences rooted at `r` satisfying `T₁ ≤ T₂` must coincide. -/
theorem IsInArborescence.eq_of_le {T₁ T₂ : Digraph V} {r : V}
    (hle : T₁ ≤ T₂) (h₁ : T₁.IsInArborescence r) (h₂ : T₂.IsInArborescence r) : T₁ = T₂ := by
  ext u w
  by_cases hur : u = r
  · subst hur
    exact iff_of_false (h₁.isSink_root.not_adj w) (h₂.isSink_root.not_adj w)
  · refine ⟨fun huw ↦ hle huw, fun huw ↦ ?_⟩
    obtain ⟨w₁, hw₁, -⟩ := h₁.existsUnique_adj_of_ne hur
    have heq : w = w₁ := (h₂.existsUnique_adj_of_ne hur).unique huw (hle hw₁)
    exact heq ▸ hw₁

private noncomputable def arrowWalkReverseEquiv (D : Digraph V) (u v : V) :
    TauCeti.ArrowWalk D.AdjHom u v ≃ TauCeti.ArrowWalk D.reverse.AdjHom v u :=
  let rev : {l : List V // l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v} ≃
      {l : List V // l.IsChain D.reverse.Adj ∧ l.head? = some v ∧ l.getLast? = some u} :=
    { toFun := fun l ↦ ⟨l.1.reverse, List.isChain_reverse.mpr l.2.1,
        by rw [List.head?_reverse, l.2.2.2], by rw [List.getLast?_reverse, l.2.2.1]⟩
      invFun := fun l ↦ ⟨l.1.reverse,
        List.isChain_reverse.mpr (l.2.1.imp fun _ _ h ↦ reverse_adj.mp h),
        by rw [List.head?_reverse, l.2.2.2], by rw [List.getLast?_reverse, l.2.2.1]⟩
      left_inv := fun l ↦ Subtype.ext l.1.reverse_reverse
      right_inv := fun l ↦ Subtype.ext l.1.reverse_reverse }
  (arrowWalkEquiv D u v).trans (rev.trans (arrowWalkEquiv D.reverse v u).symm)

/-- Characterization of `Digraph.IsInArborescence` via existence and uniqueness of directed walks
to `r`. -/
@[grind =] theorem isInArborescence_iff {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔ ∀ u : V, ∃! _ : TauCeti.ArrowWalk T.AdjHom u r, True := by
  constructor
  · intro h u
    have hOF : T.reverse.IsOutForest := by
      rw [isOutForest_iff, isAcyclic_reverse_iff]
      refine ⟨h.isAcyclic, fun w₁ w₂ v hw₁ hw₂ ↦ ?_⟩
      rw [reverse_adj] at hw₁ hw₂
      by_cases hvr : v = r
      · subst hvr; exact (h.not_adj_root w₁ hw₁).elim
      · exact (h.existsUnique_adj v hvr).unique hw₁ hw₂
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (h.reachable u)
    refine ⟨p, trivial, fun q _ ↦ (arrowWalkReverseEquiv T u r).injective ?_⟩
    exact (hOF.arrowWalk_subsingleton r u).elim _ _
  · intro h
    refine ⟨fun w hrw ↦ ?_, fun u hur ↦ ?_, fun u ↦ ?_⟩
    · obtain ⟨p, -, -⟩ := h w
      let q : TauCeti.ArrowWalk T.AdjHom r r := ((TauCeti.ArrowWalk.nil r).cons ⟨hrw⟩).comp p
      have heq : q = TauCeti.ArrowWalk.nil r := (h r).unique trivial trivial
      have hlen : q.length = (TauCeti.ArrowWalk.nil (Q := T.AdjHom) r).length :=
        congrArg TauCeti.ArrowWalk.length heq
      have hcomp : q.length = 1 + p.length :=
        @Quiver.Path.length_comp V ⟨T.AdjHom⟩ r w ((TauCeti.ArrowWalk.nil r).cons ⟨hrw⟩) r p
      change q.length = 0 at hlen
      omega
    · obtain ⟨p, -, -⟩ := h u
      rcases arrowWalk_eq_nil_or_head p with ⟨heq, -⟩ | ⟨w, hw, _, -⟩
      · exact (hur heq).elim
      refine ⟨w, hw, fun w' hw' ↦ ?_⟩
      obtain ⟨q, -, -⟩ := h w
      obtain ⟨q', -, -⟩ := h w'
      let p₁ : TauCeti.ArrowWalk T.AdjHom u r := ((TauCeti.ArrowWalk.nil u).cons ⟨hw⟩).comp q
      let p₂ : TauCeti.ArrowWalk T.AdjHom u r := ((TauCeti.ArrowWalk.nil u).cons ⟨hw'⟩).comp q'
      have hp : p₁ = p₂ := (h u).unique trivial trivial
      have hv : p₁.vertices.tail.head? = p₂.vertices.tail.head? :=
        congrArg (fun s : TauCeti.ArrowWalk T.AdjHom u r ↦ s.vertices.tail.head?) hp
      rw [TauCeti.ArrowWalk.vertices_nil_cons_comp, TauCeti.ArrowWalk.vertices_nil_cons_comp,
        List.tail_cons, List.tail_cons, @Quiver.Path.vertices_head? V ⟨T.AdjHom⟩ w r q,
        @Quiver.Path.vertices_head? V ⟨T.AdjHom⟩ w' r q'] at hv
      exact (Option.some.inj hv).symm
    · obtain ⟨p, -, -⟩ := h u
      exact nonempty_arrowWalk_iff_reflTransGen.mp ⟨p⟩

/-- Equational characterization of `Digraph.IsInArborescence` via unique directed walks to `r`. -/
lemma isInArborescence_def (T : Digraph V) (r : V) :
    T.IsInArborescence r = ∀ u : V, ∃! _ : TauCeti.ArrowWalk T.AdjHom u r, True :=
  propext isInArborescence_iff

/-- `T` is an in-arborescence rooted at `r` if and only if `T.reverse` is an out-forest, `r` is a
sink of `T` (equivalently a source of `T.reverse`), and every vertex reaches `r` in `T`. -/
theorem isInArborescence_iff_reverse_isOutForest {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔
      T.reverse.IsOutForest ∧ T.IsSink r ∧ ∀ u : V, ReflTransGen T.Adj u r := by
  refine ⟨fun h ↦ ⟨?_, h.isSink_root, h.reflTransGen⟩, fun ⟨hOF, _, hreach⟩ ↦ ?_⟩
  · rw [isOutForest_iff, isAcyclic_reverse_iff]
    refine ⟨h.isAcyclic, fun w₁ w₂ u hw₁ hw₂ ↦ ?_⟩
    rw [reverse_adj] at hw₁ hw₂
    by_cases hur : u = r
    · subst hur; exact (h.isSink_root.not_adj w₁ hw₁).elim
    · exact (h.existsUnique_adj_of_ne hur).unique hw₁ hw₂
  · rw [isInArborescence_iff]
    intro u
    obtain ⟨p⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hreach u)
    refine ⟨p, trivial, fun q _ ↦ (arrowWalkReverseEquiv T u r).injective ?_⟩
    exact (hOF.arrowWalk_subsingleton r u).elim _ _

/-- Digraph isomorphisms preserve and reflect in-arborescences. -/
theorem Iso.isInArborescence_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (r : V) :
    E.IsInArborescence (φ r) ↔ D.IsInArborescence r := by
  rw [isInArborescence_iff_reverse_isOutForest, isInArborescence_iff_reverse_isOutForest]
  have hrev : D.reverse.Iso E.reverse := ⟨φ.toEquiv, by intro a b; exact φ.map_rel_iff⟩
  have hfwd : ∀ {u v : V}, ReflTransGen D.Adj u v → ReflTransGen E.Adj (φ u) (φ v) := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (φ.map_rel_iff.mpr hbc)
  have hbwd : ∀ {x y : W}, ReflTransGen E.Adj x y →
      ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hbc ih =>
      exact ih.tail (φ.map_rel_iff.mp (by simpa only [RelIso.apply_symm_apply] using hbc))
  refine ⟨fun ⟨hOF, hsink, hreach⟩ ↦ ⟨(Digraph.Iso.isOutForest_iff hrev).mpr hOF, ?_, fun u ↦ ?_⟩,
      fun ⟨hOF, hsink, hreach⟩ ↦ ⟨(Digraph.Iso.isOutForest_iff hrev).mp hOF, ?_, fun y ↦ ?_⟩⟩
  · exact Digraph.isSink_iff.mpr fun w hrw ↦ hsink.not_adj (φ w) (φ.map_rel_iff.mpr hrw)
  · simpa only [RelIso.symm_apply_apply] using hbwd (hreach (φ u))
  · refine Digraph.isSink_iff.mpr fun w hrw ↦ ?_
    obtain ⟨u, rfl⟩ := φ.surjective w
    exact hsink.not_adj u (φ.map_rel_iff.mp hrw)
  · obtain ⟨u, rfl⟩ := φ.surjective y
    exact hfwd (hreach u)

private lemma toInclusive_adj {D : Digraph V} (hloop : D.IsLoopless) {u w : V} (hadj : D.Adj u w) :
    D.toSimpleGraphInclusive.Adj u w :=
  ⟨hloop.ne_of_adj hadj, .inl hadj⟩

private def arrowWalkToUndirected {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToUndirected hloop p).concat (toInclusive_adj hloop e.down)

private lemma arrowWalkToUndirected_support {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToUndirected hloop p).support = p.vertices := by
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    unfold arrowWalkToUndirected
    rw [SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma reflTransGen_of_mem_arrowWalk_vertices {D : Digraph V} {u v x : V}
    (p : TauCeti.ArrowWalk D.AdjHom u v) (hx : x ∈ p.vertices) : ReflTransGen D.Adj u x := by
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hx
    exact hx ▸ .refl
  | @cons w _ q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hx
    exact hx.elim ih fun hxz ↦ hxz ▸ (nonempty_arrowWalk_iff_reflTransGen.mp ⟨q⟩).tail e.down

/-- `T` is an in-arborescence rooted at `r` if and only if `T` is an oriented tree and every vertex
reaches `r` along directed arcs of `T`. -/
theorem isInArborescence_iff_isOrientedTree_and_reflTransGen {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔ T.IsOrientedTree ∧ ∀ u : V, ReflTransGen T.Adj u r := by
  constructor
  · intro h
    obtain ⟨hOF, -, hreach⟩ := isInArborescence_iff_reverse_isOutForest.mp h
    have hacyc_ug : T.toSimpleGraphInclusive.IsAcyclic := by
      simpa only [toSimpleGraphInclusive_reverse] using hOF.isAcyclic_toSimpleGraphInclusive
    have : Nonempty V := ⟨r⟩
    have hconn : T.toSimpleGraphInclusive.Connected :=
      ⟨fun u v ↦ (reflTransGen_imp_reachable (hreach u)).trans
        (reflTransGen_imp_reachable (hreach v)).symm⟩
    exact ⟨isOrientedTree_iff.mpr ⟨h.isOriented, ⟨hconn, hacyc_ug⟩⟩, hreach⟩
  · rintro ⟨hOT, hreach⟩
    have hacyc : T.IsAcyclic := hOT.isAcyclic
    have hloop : T.IsLoopless := hacyc.isLoopless
    have htree : T.toSimpleGraphInclusive.IsTree := (isOrientedTree_iff.mp hOT).2
    have hsink : T.IsSink r :=
      isSink_iff.mpr fun w hrw ↦ hacyc r (TransGen.head' hrw (hreach w))
    rw [isInArborescence_iff_reverse_isOutForest, isOutForest_iff, isAcyclic_reverse_iff]
    refine ⟨⟨hacyc, fun w₁ w₂ u hw₁ hw₂ ↦ ?_⟩, hsink, hreach⟩
    rw [reverse_adj] at hw₁ hw₂
    have hex : ∀ w : V, T.Adj u w →
        ∃ p : T.toSimpleGraphInclusive.Walk u r, p.IsPath ∧ p.snd = w := by
      intro w huw
      obtain ⟨q⟩ := nonempty_arrowWalk_iff_reflTransGen.mpr (hreach w)
      let wq := arrowWalkToUndirected hloop q
      have hwq_nd : wq.support.Nodup := by
        rw [arrowWalkToUndirected_support]
        exact (TauCeti.ArrowWalk.isPath_def q).mp (hacyc.isPath_arrowWalk q)
      have hu_not : u ∉ wq.support := by
        rw [arrowWalkToUndirected_support]
        exact fun huq ↦ hacyc u
          (TransGen.head' huw (reflTransGen_of_mem_arrowWalk_vertices q huq))
      have hadj_ug : T.toSimpleGraphInclusive.Adj u w := ⟨hloop.ne_of_adj huw, .inl huw⟩
      refine ⟨.cons hadj_ug wq, ?_, by simp⟩
      exact (SimpleGraph.Walk.cons_isPath_iff hadj_ug wq).mpr
        ⟨SimpleGraph.Walk.IsPath.mk' hwq_nd, hu_not⟩
    obtain ⟨p₁, hp₁_path, hp₁_snd⟩ := hex w₁ hw₁
    obtain ⟨p₂, hp₂_path, hp₂_snd⟩ := hex w₂ hw₂
    have heq : p₁ = p₂ := (htree.existsUnique_path u r).unique hp₁_path hp₂_path
    exact hp₁_snd.symm.trans ((congrArg SimpleGraph.Walk.snd heq).trans hp₂_snd)

/-- `T` is an in-arborescence rooted at `r` if and only if `T` is directed-acyclic and every vertex
`u` admits a unique simple directed path to `r` in `T`. -/
theorem isInArborescence_iff_isAcyclic_and_unique_path {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔
      T.IsAcyclic ∧ ∀ u : V, ∃! P : List V, T.IsDirectedPathFromTo P u r := by
  have hbij (hacyc : T.IsAcyclic) (u : V) :
      TauCeti.ArrowWalk T.AdjHom u r ≃ {P : List V // T.IsDirectedPathFromTo P u r} :=
    (arrowWalkEquiv T u r).trans
      { toFun := fun l ↦ ⟨l.1, by
          have hnd : ((arrowWalkEquiv T u r).symm l).vertices.Nodup :=
            (TauCeti.ArrowWalk.isPath_def ((arrowWalkEquiv T u r).symm l)).mp
              (hacyc.isPath_arrowWalk ((arrowWalkEquiv T u r).symm l))
          rw [vertices_arrowWalkEquiv_symm_apply] at hnd
          exact ⟨⟨fun h ↦ by have hl := l.2.2.1; simp [h] at hl, hnd, l.2.1⟩, l.2.2.1, l.2.2.2⟩⟩
        invFun := fun P ↦ ⟨P.1, P.2.1.isChain, P.2.2.1, P.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine ⟨fun h ↦ ⟨h.isAcyclic, fun u ↦ ?_⟩,
    fun ⟨hacyc, huniq⟩ ↦ isInArborescence_iff.mpr fun u ↦ ?_⟩
  · obtain ⟨p, -, hp⟩ := isInArborescence_iff.mp h u
    let e := hbij h.isAcyclic u
    exact ⟨(e p).1, (e p).2, fun P hP ↦
      congrArg Subtype.val
        ((e.apply_symm_apply ⟨P, hP⟩).symm.trans (congrArg e (hp (e.symm ⟨P, hP⟩) trivial)))⟩
  · obtain ⟨P, hP, hPu⟩ := huniq u
    let e := hbij hacyc u
    refine ⟨e.symm ⟨P, hP⟩, trivial, fun q _ ↦ e.injective (Subtype.ext ?_)⟩
    simpa only [Equiv.apply_symm_apply] using hPu (e q).1 (e q).2

/-- The root of a finite in-arborescence has outdegree `0`. -/
theorem IsInArborescence.outDegree_root [Fintype V] {T : Digraph V} {r : V}
    (h : T.IsInArborescence r) : T.outDegree r = 0 :=
  isSink_iff_outDegree_eq_zero.mp h.isSink_root

/-- Every non-root vertex of a finite in-arborescence has outdegree `1`. -/
theorem IsInArborescence.outDegree_of_ne [Fintype V] {T : Digraph V} {r : V}
    (h : T.IsInArborescence r) {u : V} (hur : u ≠ r) : T.outDegree u = 1 := by
  obtain ⟨w, hw, hwu⟩ := h.existsUnique_adj_of_ne hur
  have hset : T.outNeighborSet u = {w} :=
    Set.ext fun z ↦ ⟨fun hz ↦ Set.mem_singleton_iff.mpr (hwu z hz),
      fun hz ↦ (Set.mem_singleton_iff.mp hz) ▸ hw⟩
  rw [outDegree_eq_ncard, hset, Set.ncard_singleton]

/-- On a finite vertex type `V`, `T` is an in-arborescence rooted at `r` if and only if the
inclusive underlying simple graph of `T` is a tree, `T.outDegree r = 0`, and `T.outDegree u = 1`
for every `u ≠ r`. -/
theorem isInArborescence_iff_isTree_and_outDegree [Fintype V] {T : Digraph V} {r : V} :
    T.IsInArborescence r ↔
      T.toSimpleGraphInclusive.IsTree ∧ T.outDegree r = 0 ∧
        ∀ u : V, u ≠ r → T.outDegree u = 1 := by
  constructor
  · intro h
    have hOT := (isInArborescence_iff_isOrientedTree_and_reflTransGen.mp h).1
    exact ⟨(isOrientedTree_iff.mp hOT).2, h.outDegree_root, fun _ ↦ h.outDegree_of_ne⟩
  · rintro ⟨htree, hr0, hu1⟩
    classical
    let G := T.toSimpleGraphInclusive
    have harc_card : T.arcCount + 1 = Fintype.card V := by
      have hsum := T.sum_outDegree_eq_arcCount.symm
      rw [← Finset.add_sum_erase Finset.univ T.outDegree (Finset.mem_univ r), hr0, zero_add] at hsum
      have hones : ∑ u ∈ Finset.univ.erase r, T.outDegree u = (Finset.univ.erase r).card := by
        rw [Finset.sum_congr rfl fun u hu ↦ hu1 u (Finset.mem_erase.mp hu).1]
        simp
      have herase := Finset.card_erase_add_one (Finset.mem_univ r)
      rw [Finset.card_univ] at herase
      omega
    have hedge_card : #G.edgeFinset + 1 = Fintype.card V := htree.card_edgeFinset
    let A : Finset (V × V) := Finset.univ.filter fun p ↦ T.Adj p.1 p.2
    let A_ne : Finset (V × V) := Finset.univ.filter fun p ↦ p.1 ≠ p.2 ∧ T.Adj p.1 p.2
    have hsub : A_ne ⊆ A := fun _ hp ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.2⟩
    let π : V × V → Sym2 V := fun p ↦ s(p.1, p.2)
    have hmaps : A_ne.image π ⊆ G.edgeFinset := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨-, hne, hadj⟩ := Finset.mem_filter.mp hp
      exact SimpleGraph.mem_edgeFinset.mpr ((G.mem_edgeSet).mpr ⟨hne, .inl hadj⟩)
    have hsurj : G.edgeFinset ⊆ A_ne.image π := by
      intro e he
      induction e using Sym2.ind with | _ x y =>
      rcases (G.mem_edgeSet).mp (SimpleGraph.mem_edgeFinset.mp he) with ⟨hne, hxy | hyx⟩
      · exact Finset.mem_image.mpr
          ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, hxy⟩, rfl⟩
      · exact Finset.mem_image.mpr
          ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne.symm, hyx⟩, Sym2.eq_swap⟩
    have himg_eq : A_ne.image π = G.edgeFinset := Finset.Subset.antisymm hmaps hsurj
    have hle₁ : #G.edgeFinset ≤ #A_ne := himg_eq ▸ Finset.card_image_le
    have hle₂ : #A_ne ≤ #A := Finset.card_le_card hsub
    have hA_card : #A = T.arcCount := (T.arcCount_eq_card_filter).symm
    have hEqA : A_ne = A := Finset.eq_of_subset_of_card_le hsub (by omega)
    have himg_card : #(A_ne.image π) = #A_ne := by
      rw [himg_eq]; omega
    have hinj : Set.InjOn π A_ne := Finset.card_image_iff.mp himg_card
    have horient : T.IsOriented := isOriented_iff.mpr fun u v huv hvu ↦ by
      have huvA : (u, v) ∈ A_ne := by
        rw [hEqA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
      have hvuA : (v, u) ∈ A_ne := by
        rw [hEqA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvu⟩
      have hne : u ≠ v := (Finset.mem_filter.mp huvA).2.1
      exact hne (congrArg Prod.fst (hinj huvA hvuA Sym2.eq_swap))
    have hOT : T.IsOrientedTree := isOrientedTree_iff.mpr ⟨horient, htree⟩
    refine isInArborescence_iff_isOrientedTree_and_reflTransGen.mpr ⟨hOT, fun u ↦ ?_⟩
    obtain ⟨l, hl_sink, hul⟩ := hOT.isAcyclic.exists_isSink_reflTransGen u
    have hlr : l = r := by
      by_contra hne
      have h0 := isSink_iff_outDegree_eq_zero.mp hl_sink
      have h1 := hu1 l hne
      omega
    exact hlr ▸ hul

end InArborescence

/-! ### 2. Spanning In-Arborescence Counts and Unique Simple Paths -/

section SpanningInArborescenceCount
variable {V : Type*}

/-- The number `τ(D, r)` of spanning in-arborescences of a digraph `D` rooted at `r`. -/
noncomputable def spanningInArborescenceCount (D : Digraph V) (r : V) : ℕ :=
  Nat.card { T : Digraph V // T ≤ D ∧ T.IsInArborescence r }

/-- Definitional unfolding of `Digraph.spanningInArborescenceCount`. -/
lemma spanningInArborescenceCount_def (D : Digraph V) (r : V) :
    D.spanningInArborescenceCount r =
      Nat.card { T : Digraph V // T ≤ D ∧ T.IsInArborescence r } := (rfl)

/-- `D.spanningInArborescenceCount r = 1` if and only if `D` has a unique spanning in-arborescence
rooted at `r`. -/
theorem spanningInArborescenceCount_eq_one_iff {D : Digraph V} {r : V} :
    D.spanningInArborescenceCount r = 1 ↔ ∃! T : Digraph V, T ≤ D ∧ T.IsInArborescence r := by
  rw [spanningInArborescenceCount_def, Nat.card_eq_one_iff_exists]
  exact ⟨fun ⟨⟨T, hT⟩, hu⟩ ↦ ⟨T, hT, fun T' hT' ↦ congrArg Subtype.val (hu ⟨T', hT'⟩)⟩,
    fun ⟨T, hT, hu⟩ ↦ ⟨⟨T, hT⟩, fun ⟨T', hT'⟩ ↦ Subtype.ext (hu T' hT')⟩⟩

/-- Deleting all self-loops preserves the spanning in-arborescence count at every root `r`. -/
@[simp, grind =] theorem spanningInArborescenceCount_loopless (D : Digraph V) (r : V) :
    D.loopless.spanningInArborescenceCount r = D.spanningInArborescenceCount r := by
  rw [spanningInArborescenceCount_def, spanningInArborescenceCount_def]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun T ↦ ?_)
  exact ⟨fun ⟨hle, hT⟩ ↦ ⟨hle.trans D.loopless_le, hT⟩,
    fun ⟨hle, hT⟩ ↦ ⟨fun u w huw ↦ (D.loopless_adj u w).mpr ⟨hle huw, hT.isLoopless.ne_of_adj huw⟩,
      hT⟩⟩

private lemma exists_last_arc_not_adj_of_not_isChain {D' T : Digraph V} {P : List V} {v : V}
    (hnd : P.Nodup) (hch : P.IsChain D'.Adj) (hlast : P.getLast? = some v)
    (hnot : ¬ P.IsChain T.Adj) :
    ∃ (x y : V) (S : List V),
      D'.Adj x y ∧ ¬ T.Adj x y ∧ T.IsDirectedPathFromTo S y v ∧ x ≠ v ∧ x ∉ S := by
  induction P with
  | nil => exact (hnot List.isChain_nil).elim
  | cons a rest ih =>
    cases rest with
    | nil => exact (hnot (List.isChain_singleton a)).elim
    | cons b rest' =>
      obtain ⟨ha_not, hnd_tail⟩ := List.nodup_cons.mp hnd
      obtain ⟨hab_D', hch_tail⟩ := List.isChain_cons_cons.mp hch
      have hlast_tail : (b :: rest').getLast? = some v := by
        simpa only [List.getLast?_cons_cons] using hlast
      by_cases hT_tail : (b :: rest').IsChain T.Adj
      · have hnot_ab : ¬ T.Adj a b := fun hab ↦ hnot (List.isChain_cons_cons.mpr ⟨hab, hT_tail⟩)
        have hv_mem : v ∈ b :: rest' := List.mem_of_getLast? hlast_tail
        exact ⟨a, b, b :: rest', hab_D', hnot_ab,
          ⟨⟨List.cons_ne_nil _ _, hnd_tail, hT_tail⟩, rfl, hlast_tail⟩,
          fun heq ↦ ha_not (heq ▸ hv_mem), ha_not⟩
      · exact ih hnd_tail hch_tail hlast_tail hT_tail

private lemma reflTransGen_of_isChain_head_last {T : Digraph V} {S : List V} {y v : V}
    (hch : S.IsChain T.Adj) (hy : S.head? = some y) (hv : S.getLast? = some v) :
    ReflTransGen T.Adj y v := by
  induction S generalizing y with
  | nil => simp at hy
  | cons a rest ih =>
    have hay : a = y := Option.some.inj hy
    subst a
    cases rest with
    | nil =>
      have hyv : y = v := Option.some.inj hv
      rw [hyv]
    | cons b rest' =>
      obtain ⟨hyb, hch'⟩ := List.isChain_cons_cons.mp hch
      exact ReflTransGen.head hyb (ih hch' rfl (by simpa only [List.getLast?_cons_cons] using hv))

/-- Every vertex `v : V` satisfies `D.spanningInArborescenceCount v = 1` if and only if every
ordered pair `(u, v)` of vertices admits a unique simple directed path from `u` to `v` in
`D.loopless`. -/
theorem forall_spanningInArborescenceCount_eq_one_iff_unique_path (D : Digraph V) :
    (∀ v : V, D.spanningInArborescenceCount v = 1) ↔
      ∀ u v : V, ∃! P : List V, D.loopless.IsDirectedPathFromTo P u v := by
  set D' := D.loopless
  constructor
  · intro h u v
    have hv1 : D'.spanningInArborescenceCount v = 1 := by
      rw [spanningInArborescenceCount_loopless]; exact h v
    obtain ⟨T, ⟨hTD', hT⟩, hT_uniq⟩ := spanningInArborescenceCount_eq_one_iff.mp hv1
    obtain ⟨P, hPT, hPT_uniq⟩ := (isInArborescence_iff_isAcyclic_and_unique_path.mp hT).2 u
    refine ⟨P, hPT.mono hTD', fun P' hP' ↦ ?_⟩
    by_cases hchT : P'.IsChain T.Adj
    · exact hPT_uniq P' ⟨⟨hP'.1.ne_nil, hP'.1.nodup, hchT⟩, hP'.2.1, hP'.2.2⟩
    · obtain ⟨x, y, S, hxy_D', hxy_notT, hS, hxv, hx_notS⟩ :=
        exists_last_arc_not_adj_of_not_isChain hP'.1.nodup hP'.1.isChain hP'.2.2 hchT
      let T' : Digraph V := ⟨fun a b ↦ (a = x ∧ b = y) ∨ (a ≠ x ∧ T.Adj a b)⟩
      have hT'D' : T' ≤ D' := fun a b hab ↦
        hab.elim (fun ⟨ha, hb⟩ ↦ ha ▸ hb ▸ hxy_D') fun ⟨_, habT⟩ ↦ hTD' habT
      have hS_T' : S.IsChain T'.Adj := by
        rw [List.isChain_iff_getElem]
        intro i hi
        exact .inr ⟨fun hEq ↦ hx_notS (hEq ▸ List.getElem_mem (by omega)),
          List.isChain_iff_getElem.mp hS.1.isChain i hi⟩
      have hy_reach : ReflTransGen T'.Adj y v :=
        reflTransGen_of_isChain_head_last hS_T' hS.2.1 hS.2.2
      have hx_reach : ReflTransGen T'.Adj x v := ReflTransGen.head (.inl ⟨rfl, rfl⟩) hy_reach
      have hT'_arb : T'.IsInArborescence v := by
        rw [isInArborescence_iff_unique_out_and_reflTransGen]
        refine ⟨isSink_iff.mpr ?_, fun a hav ↦ ?_, fun a ↦ ?_⟩
        · rintro b (⟨hvx, -⟩ | ⟨-, hvb⟩)
          · exact hxv hvx.symm
          · exact hT.isSink_root.not_adj b hvb
        · by_cases hax : a = x
          · subst hax
            exact ⟨y, .inl ⟨rfl, rfl⟩, fun b hb ↦
              hb.elim (fun h ↦ h.2) fun h ↦ (h.1 rfl).elim⟩
          · obtain ⟨w, haw, hwu⟩ := hT.existsUnique_adj_of_ne hav
            exact ⟨w, .inr ⟨hax, haw⟩, fun b hb ↦
              hb.elim (fun h ↦ (hax h.1).elim) fun h ↦ hwu b h.2⟩
        · refine ReflTransGen.head_induction_on (hT.reflTransGen a) .refl fun {c d} hcd _ ih ↦ ?_
          by_cases hcx : c = x
          · exact hcx ▸ hx_reach
          · exact ReflTransGen.head (.inr ⟨hcx, hcd⟩) ih
      have hEq : T' = T := hT_uniq T' ⟨hT'D', hT'_arb⟩
      have hxyT : T.Adj x y := hEq ▸ (Or.inl ⟨rfl, rfl⟩ : T'.Adj x y)
      exact (hxy_notT hxyT).elim
  · intro huniq v
    rw [← spanningInArborescenceCount_loopless, spanningInArborescenceCount_eq_one_iff]
    let P : V → List V := fun u ↦ (huniq u v).choose
    have hP : ∀ u : V, D'.IsDirectedPathFromTo (P u) u v := fun u ↦ (huniq u v).choose_spec.1
    have hP_eq : ∀ (u : V) (Q : List V), D'.IsDirectedPathFromTo Q u v → Q = P u :=
      fun u Q hQ ↦ (huniq u v).choose_spec.2 Q hQ
    have hP_step : ∀ {u : V}, u ≠ v →
        ∃ w : V, (P u).tail.head? = some w ∧ D'.Adj u w ∧ (P u).tail = P w ∧
          (P w).length + 1 = (P u).length := fun {u} huv ↦ by
      rcases hPu_eq : P u with _ | ⟨a, rest⟩
      · exact absurd hPu_eq (hP u).1.ne_nil
      have hPu_head := (hP u).2.1
      rw [hPu_eq] at hPu_head
      have hau : a = u := Option.some.inj hPu_head
      subst a
      cases rest with
      | nil =>
        have hPu_last := (hP u).2.2
        rw [hPu_eq] at hPu_last
        have huv' : u = v := Option.some.inj hPu_last
        exact (huv huv').elim
      | cons w rest' =>
        have hPu_nd := (hP u).1.nodup
        have hPu_ch := (hP u).1.isChain
        have hPu_last := (hP u).2.2
        rw [hPu_eq] at hPu_nd hPu_ch hPu_last
        have hlast : (w :: rest').getLast? = some v := by
          simpa only [List.getLast?_cons_cons] using hPu_last
        obtain ⟨huw, hch_w⟩ := List.isChain_cons_cons.mp hPu_ch
        have htail_path : D'.IsDirectedPathFromTo (w :: rest') w v :=
          ⟨⟨List.cons_ne_nil _ _, (List.nodup_cons.mp hPu_nd).2, hch_w⟩, rfl, hlast⟩
        have hEq_w : w :: rest' = P w := hP_eq w (w :: rest') htail_path
        exact ⟨w, rfl, huw, hEq_w, by rw [← hEq_w]; rfl⟩
    let T : Digraph V := ⟨fun u w ↦ u ≠ v ∧ (P u).tail.head? = some w⟩
    have hTD' : T ≤ D' := fun u w ⟨huv, hhead⟩ ↦ by
      obtain ⟨w', hhead', huw', -, -⟩ := hP_step huv
      exact (Option.some.inj (hhead'.symm.trans hhead)) ▸ huw'
    have hT_arb : T.IsInArborescence v := by
      rw [isInArborescence_iff_unique_out_and_reflTransGen]
      refine ⟨isSink_iff.mpr fun _ ⟨hvv, _⟩ ↦ hvv rfl, fun u huv ↦ ?_, ?_⟩
      · obtain ⟨w, hw, -⟩ := hP_step huv
        exact ⟨w, ⟨huv, hw⟩, fun w' ⟨_, hw'⟩ ↦ Option.some.inj (hw'.symm.trans hw)⟩
      · suffices hrec : ∀ (n : ℕ) (u : V), (P u).length = n → ReflTransGen T.Adj u v from
          fun u ↦ hrec _ u rfl
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro u hlen
          by_cases huv : u = v
          · exact huv ▸ .refl
          · obtain ⟨w, hw, -, -, hlen_w⟩ := hP_step huv
            exact ReflTransGen.head ⟨huv, hw⟩ (ih (P w).length (by omega) w rfl)
    refine ⟨T, ⟨hTD', hT_arb⟩, fun T' ⟨hT'D', hT'_arb⟩ ↦ ?_⟩
    ext u w
    by_cases huv : u = v
    · subst huv
      exact iff_of_false (hT'_arb.isSink_root.not_adj w) (hT_arb.isSink_root.not_adj w)
    · obtain ⟨Q, hQT', _⟩ := (isInArborescence_iff_isAcyclic_and_unique_path.mp hT'_arb).2 u
      have hQP : Q = P u := hP_eq u Q (hQT'.mono hT'D')
      rcases hQ_eq : Q with _ | ⟨a, _ | ⟨w₀, rest⟩⟩
      · exact absurd hQ_eq hQT'.1.ne_nil
      · have hQ_head := hQT'.2.1
        have hQ_last := hQT'.2.2
        rw [hQ_eq] at hQ_head hQ_last
        have hau : a = u := Option.some.inj hQ_head
        have hav : a = v := Option.some.inj hQ_last
        exact (huv (hau.symm.trans hav)).elim
      · have hQ_head := hQT'.2.1
        have hQ_ch := hQT'.1.isChain
        rw [hQ_eq] at hQ_head hQ_ch
        have hau : a = u := Option.some.inj hQ_head
        subst a
        have huw₀ : T'.Adj u w₀ := (List.isChain_cons_cons.mp hQ_ch).1
        have htail_head : (P u).tail.head? = some w₀ := by rw [← hQP, hQ_eq]; rfl
        constructor
        · intro huw'
          have hww₀ : w = w₀ := (hT'_arb.existsUnique_adj_of_ne huv).unique huw' huw₀
          exact ⟨huv, hww₀ ▸ htail_head⟩
        · rintro ⟨-, hhead⟩
          exact (Option.some.inj (htail_head.symm.trans hhead)) ▸ huw₀

/-- If a nonempty digraph `D` satisfies `D.spanningInArborescenceCount v = 1` for every `v : V`,
then `D` is weakly connected (`D.toSimpleGraphInclusive.Connected`). -/
theorem connected_of_forall_spanningInArborescenceCount_eq_one [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, D.spanningInArborescenceCount v = 1) : D.toSimpleGraphInclusive.Connected := by
  obtain ⟨r⟩ := ‹Nonempty V›
  obtain ⟨T, ⟨hTD, hT⟩, -⟩ := spanningInArborescenceCount_eq_one_iff.mp (h r)
  have hOT := (isInArborescence_iff_isOrientedTree_and_reflTransGen.mp hT).1
  refine hOT.connected_toSimpleGraphInclusive.mono fun u w huw ↦ ?_
  exact ⟨huw.1, huw.2.imp (@hTD _ _) (@hTD _ _)⟩

/-- If a finite digraph `D` satisfies `D.spanningInArborescenceCount v = 1` for every `v : V`,
then `D` is balanced (`D.IsBalanced`). -/
theorem isBalanced_of_forall_spanningInArborescenceCount_eq_one [Fintype V] {D : Digraph V}
    (h : ∀ v : V, D.spanningInArborescenceCount v = 1) : D.IsBalanced := by
  set D' := D.loopless
  have hloop : D'.IsLoopless := isLoopless_loopless D
  have huniq := (forall_spanningInArborescenceCount_eq_one_iff_unique_path D).mp h
  let P : V → V → List V := fun a b ↦ (huniq a b).choose
  have hP : ∀ a b : V, D'.IsDirectedPathFromTo (P a b) a b := fun a b ↦ (huniq a b).choose_spec.1
  have hP_eq : ∀ (a b : V) (Q : List V), D'.IsDirectedPathFromTo Q a b → Q = P a b :=
    fun a b Q hQ ↦ (huniq a b).choose_spec.2 Q hQ
  have hD'_bal : D'.IsBalanced := by
    rw [isBalanced_iff]
    intro v
    have hfwd : ∀ x : D'.inNeighborSet v,
        ∃ y : D'.outNeighborSet v, (P v x.1).tail.head? = some y.1 ∧
          D'.IsDirectedPathFromTo ((P v x.1).tail ++ [v]) y.1 v ∧
          ((P v x.1).tail ++ [v]).dropLast.getLast? = some x.1 := by
      rintro ⟨x, hxv : D'.Adj x v⟩
      have hvx : v ≠ x := (hloop.ne_of_adj hxv).symm
      rcases hPvx : P v x with _ | ⟨a, rest⟩
      · exact absurd hPvx (hP v x).1.ne_nil
      have hhead := (hP v x).2.1
      rw [hPvx] at hhead
      have hav : a = v := Option.some.inj hhead
      subst a
      cases rest with
      | nil =>
        have hlast := (hP v x).2.2
        rw [hPvx] at hlast
        exact (hvx (Option.some.inj hlast)).elim
      | cons y rest' =>
        have hnd := (hP v x).1.nodup
        have hch := (hP v x).1.isChain
        have hlast := (hP v x).2.2
        rw [hPvx] at hnd hch hlast
        obtain ⟨hv_not, hnd_tail⟩ := List.nodup_cons.mp hnd
        obtain ⟨hvy, hch_tail⟩ := List.isChain_cons_cons.mp hch
        have hlast_tail : (y :: rest').getLast? = some x := by
          simpa only [List.getLast?_cons_cons] using hlast
        have hpath_yx : D'.IsDirectedPathFromTo (y :: rest') y x :=
          ⟨⟨List.cons_ne_nil _ _, hnd_tail, hch_tail⟩, rfl, hlast_tail⟩
        have hpath_xv : D'.IsDirectedPathFromTo [x, v] x v :=
          ⟨⟨List.cons_ne_nil _ _, by simp [hvx.symm],
            List.isChain_cons_cons.mpr ⟨hxv, List.isChain_singleton v⟩⟩, rfl, rfl⟩
        have hdisj : List.Disjoint (y :: rest') [v] := List.disjoint_singleton.mpr hv_not
        refine ⟨⟨y, hvy⟩, rfl, ?_, ?_⟩
        · simpa only [List.tail_cons] using hpath_yx.append_tail hpath_xv hdisj
        · rw [List.tail_cons, List.dropLast_concat, hlast_tail]
    have hbwd : ∀ y : D'.outNeighborSet v,
        ∃ x : D'.inNeighborSet v, (P y.1 v).dropLast.getLast? = some x.1 ∧
          D'.IsDirectedPathFromTo (v :: (P y.1 v).dropLast) v x.1 := by
      rintro ⟨y, hvy : D'.Adj v y⟩
      have hy_ne_v : y ≠ v := (hloop.ne_of_adj hvy).symm
      have hQ := hP y v
      have hQ_ne : P y v ≠ [] := hQ.1.ne_nil
      have hQ_last : (P y v).getLast hQ_ne = v :=
        Option.some.inj ((List.getLast?_eq_some_getLast hQ_ne).symm.trans hQ.2.2)
      have hsplit : (P y v).dropLast ++ [v] = P y v := by
        have hsp := List.dropLast_append_getLast hQ_ne
        rwa [hQ_last] at hsp
      have hdl_ne : (P y v).dropLast ≠ [] := by
        intro hnil
        rw [hnil, List.nil_append] at hsplit
        have hhead := hQ.2.1
        rw [← hsplit] at hhead
        exact hy_ne_v (Option.some.inj hhead.symm)
      let x := (P y v).dropLast.getLast hdl_ne
      have hnd_P : ((P y v).dropLast ++ [v]).Nodup := by rw [hsplit]; exact hQ.1.nodup
      have hch_P : ((P y v).dropLast ++ [v]).IsChain D'.Adj := by rw [hsplit]; exact hQ.1.isChain
      have hnd_split := List.nodup_append.mp hnd_P
      have hv_not_dl : v ∉ (P y v).dropLast := fun hm ↦
        hnd_split.2.2 v hm v (List.mem_singleton_self v) rfl
      have hch_split := List.isChain_append.mp hch_P
      have hx_last : (P y v).dropLast.getLast? = some x := List.getLast?_eq_some_getLast hdl_ne
      have hxv : D'.Adj x v := hch_split.2.2 x hx_last v rfl
      have hdl_head : (P y v).dropLast.head? = some y := by
        have h1 := hQ.2.1
        rw [← hsplit, List.head?_append_of_ne_nil _ hdl_ne] at h1
        exact h1
      have hch_v : (v :: (P y v).dropLast).IsChain D'.Adj := by
        rw [List.isChain_cons]
        exact ⟨fun z hz ↦ (Option.some.inj (hdl_head.symm.trans hz)) ▸ hvy, hch_split.1⟩
      exact ⟨⟨x, hxv⟩, hx_last, ⟨⟨List.cons_ne_nil _ _,
        List.nodup_cons.mpr ⟨hv_not_dl, hnd_split.1⟩, hch_v⟩, rfl,
        by simpa only [List.getLast?_cons_of_ne_nil hdl_ne] using hx_last⟩⟩
    let e : D'.inNeighborSet v ≃ D'.outNeighborSet v :=
      { toFun := fun x ↦ (hfwd x).choose
        invFun := fun y ↦ (hbwd y).choose
        left_inv := fun x ↦ Subtype.ext <| by
          obtain ⟨-, hpath, hdl⟩ := (hfwd x).choose_spec
          have hEq := hP_eq ((hfwd x).choose).1 v _ hpath
          have hEq_dl : ((P ((hfwd x).choose).1 v).dropLast.getLast?) =
              ((P v x.1).tail ++ [v]).dropLast.getLast? :=
            congrArg (fun L : List V ↦ L.dropLast.getLast?) hEq.symm
          have h1 := (hbwd (hfwd x).choose).choose_spec.1
          exact Option.some.inj (h1.symm.trans (hEq_dl.trans hdl))
        right_inv := fun y ↦ Subtype.ext <| by
          obtain ⟨-, hpath⟩ := (hbwd y).choose_spec
          have hEq := hP_eq v ((hbwd y).choose).1 _ hpath
          have hEq_tail : (P v ((hbwd y).choose).1).tail.head? =
              (v :: (P y.1 v).dropLast).tail.head? :=
            congrArg (fun L : List V ↦ L.tail.head?) hEq.symm
          have h1 := (hfwd (hbwd y).choose).choose_spec.1
          have hdl_head : (P y.1 v).dropLast.head? = some y.1 := by
            have hQ := hP y.1 v
            have hlast : (P y.1 v).getLast hQ.1.ne_nil = v :=
              Option.some.inj ((List.getLast?_eq_some_getLast hQ.1.ne_nil).symm.trans hQ.2.2)
            have hsp : (P y.1 v).dropLast ++ [v] = P y.1 v := by
              have hsp0 := List.dropLast_append_getLast hQ.1.ne_nil
              rwa [hlast] at hsp0
            have hdl_ne : (P y.1 v).dropLast ≠ [] := fun hnil ↦ by
              rw [hnil, List.nil_append] at hsp
              have hhead := hQ.2.1
              rw [← hsp] at hhead
              exact (hloop.ne_of_adj y.2).symm (Option.some.inj hhead.symm)
            have h2 := hQ.2.1
            rwa [← hsp, List.head?_append_of_ne_nil _ hdl_ne] at h2
          exact Option.some.inj
            (h1.symm.trans (hEq_tail.trans (by rw [List.tail_cons, hdl_head]))) }
    rw [inDegree_eq_ncard, outDegree_eq_ncard, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      Nat.card_congr e]
  have hL_symm : (D ⊓ diagDigraph V).IsSymmetric :=
    isSymmetric_iff.mpr fun u w ⟨huw, heq⟩ ↦ by
      have hEq : u = w := diagDigraph_adj.mp heq
      exact ⟨hEq ▸ huw, diagDigraph_adj.mpr hEq.symm⟩
  have hdisj : Disjoint D' (D ⊓ diagDigraph V) := by
    rw [disjoint_iff]
    ext u w
    simp only [D', inf_adj, loopless_adj, diagDigraph_adj, bot_adj, iff_false]
    rintro ⟨⟨-, hne⟩, ⟨-, hEq⟩⟩
    exact hne hEq
  have hsup : D' ⊔ (D ⊓ diagDigraph V) = D := by
    ext u w
    simp only [D', sup_adj, loopless_adj, inf_adj, diagDigraph_adj]
    by_cases heq : u = w <;> simp [heq]
  exact hsup ▸ hD'_bal.sup_of_disjoint hdisj hL_symm.isBalanced

end SpanningInArborescenceCount

/-! ### 3. Non-Vacuity and Separation Benchmarks on `Fin 3` -/

section Benchmarks

/-- Positive non-vacuity witness on `Fin 3`: the inward star `{(0, 2), (1, 2)}` is a spanning
in-arborescence rooted at `2`. -/
theorem isInArborescence_starInFinThree :
    ({ Adj := fun u w : Fin 3 ↦ (u = 0 ∨ u = 1) ∧ w = 2 } : Digraph (Fin 3)).IsInArborescence
      2 := by
  let T : Digraph (Fin 3) := { Adj := fun u w ↦ (u = 0 ∨ u = 1) ∧ w = 2 }
  change T.IsInArborescence 2
  rw [isInArborescence_iff_unique_out_and_reflTransGen]
  refine ⟨isSink_iff.mpr fun w h ↦ by cases h.1 <;> contradiction, fun u hu ↦ ?_, fun u ↦ ?_⟩
  · fin_cases u
    · refine ⟨2, ⟨.inl rfl, rfl⟩, fun w hw ↦ hw.2⟩
    · refine ⟨2, ⟨.inr rfl, rfl⟩, fun w hw ↦ hw.2⟩
    · exact (hu rfl).elim
  · fin_cases u
    · exact ReflTransGen.single ⟨.inl rfl, rfl⟩
    · exact ReflTransGen.single ⟨.inr rfl, rfl⟩
    · exact .refl

/-- Negative non-tautology witness on `Fin 3`: `directedCycle 3` is not itself an in-arborescence
rooted at `0` since `0` is not a sink. -/
theorem not_isInArborescence_directedCycle_fin3 :
    ¬ (directedCycle 3).IsInArborescence 0 := fun h ↦
  h.isSink_root.not_adj 1 ((directedCycle_adj 0 1).mpr rfl)

/-- Positive spanning count benchmark on `Fin 3`: `directedCycle 3` has `1` spanning
in-arborescence rooted at `0`. -/
theorem spanningInArborescenceCount_directedCycle_fin3 :
    (directedCycle 3).spanningInArborescenceCount 0 = 1 := by
  rw [spanningInArborescenceCount_eq_one_iff]
  let T₀ : Digraph (Fin 3) := ⟨fun u w ↦ u ≠ 0 ∧ (directedCycle 3).Adj u w⟩
  have hT₀_le : T₀ ≤ directedCycle 3 := fun _ _ h ↦ h.2
  have hT₀_arb : T₀.IsInArborescence 0 := by
    rw [isInArborescence_iff_unique_out_and_reflTransGen]
    refine ⟨isSink_iff.mpr fun _ h ↦ h.1 rfl, fun u hu ↦ ?_, fun u ↦ ?_⟩
    · fin_cases u
      · exact (hu rfl).elim
      · refine ⟨2, ⟨by decide, (directedCycle_adj 1 2).mpr rfl⟩, fun w hw ↦ ?_⟩
        fin_cases w <;> simp_all [T₀, directedCycle_adj]
      · refine ⟨0, ⟨by decide, (directedCycle_adj 2 0).mpr rfl⟩, fun w hw ↦ ?_⟩
        fin_cases w <;> simp_all [T₀, directedCycle_adj]
    · fin_cases u
      · exact .refl
      · exact ReflTransGen.head ⟨by decide, (directedCycle_adj 1 2).mpr rfl⟩
          (ReflTransGen.single ⟨by decide, (directedCycle_adj 2 0).mpr rfl⟩)
      · exact ReflTransGen.single ⟨by decide, (directedCycle_adj 2 0).mpr rfl⟩
  refine ⟨T₀, ⟨hT₀_le, hT₀_arb⟩, fun T' ⟨hT'le, hT'_arb⟩ ↦ ?_⟩
  refine hT'_arb.eq_of_le (fun u w huw ↦ ?_) hT₀_arb
  exact ⟨fun hu0 ↦ hT'_arb.isSink_root.not_adj w (hu0 ▸ huw), hT'le huw⟩

/-- Negative spanning count benchmark on `Fin 3`: the empty digraph `⊥` has `0` spanning
in-arborescences rooted at `0`. -/
theorem spanningInArborescenceCount_bot_fin3 :
    (⊥ : Digraph (Fin 3)).spanningInArborescenceCount 0 = 0 := by
  rw [spanningInArborescenceCount_def]
  have : IsEmpty { T : Digraph (Fin 3) // T ≤ ⊥ ∧ T.IsInArborescence 0 } :=
    ⟨fun ⟨T, hle, hT⟩ ↦ by
      obtain ⟨w, hw, -⟩ := hT.existsUnique_adj_of_ne (u := 1) (by decide)
      exact hle hw⟩
  exact Nat.card_eq_zero.mpr (.inl ‹_›)

end Benchmarks

end Digraph

end
