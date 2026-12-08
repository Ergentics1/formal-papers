module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.Tournament

/-!
# Unilateral Connectivity, Directed Walk Counting, and Adjacency-Matrix Criteria

This module develops unilateral connectivity (`Digraph.IsUnilateral`), simple directed-path
characterizations, finite root existence, acyclic Hamilton-path duality, fixed-length directed walk
enumeration, and adjacency-matrix power criteria for directed graphs (`Digraph V`, permitting
self-loops unless excluded explicitly):

1. **Unilateral connectivity, simple directed paths, and connectivity hierarchy**:
   `Digraph.IsUnilateral` (pairwise one-way reachability along `Relation.ReflTransGen D.Adj`),
   loop-elimination equivalence `Digraph.reflTransGen_iff_exists_isDirectedPathFromTo` and
   `Digraph.isUnilateral_iff_exists_isDirectedPathFromTo`, closure under spanning superdigraphs,
   converse (`Digraph.isUnilateral_reverse_iff`), and digraph isomorphisms
   (`Digraph.Iso.isUnilateral_iff`, `Digraph.isUnilateral_mapEquiv_iff`), implications from strong
   connectivity, tournaments, and directed Hamilton paths, implications to
   `toSimpleGraphInclusive.Preconnected` / `Connected` and finite nonempty quasi-strong
   connectivity (`Digraph.IsUnilateral.isQuasiStronglyConnected`), and the finite nonempty acyclic
   equivalence `Digraph.IsAcyclic.isUnilateral_iff_hasDirectedHamiltonPath`.
2. **Fixed-length walk lists, adjacency-matrix powers, and finite unilaterality criteria**:
   the classical `Finset` of `t`-step vertex walk lists `Digraph.finsetWalkLists` and its canonical
   equivalence `Digraph.arrowWalkLengthEquiv` with length-`t` `TauCeti.ArrowWalk`s; the semiring
   walk-counting power identity `Digraph.adjMatrix_pow_apply_eq_card_walkLists` and positivity
   criterion `Digraph.adjMatrix_pow_nat_pos_iff`; the truncated power-sum characterizations
   `Digraph.reflTransGen_iff_sum_adjMatrix_pow_pos_of_ne`,
   `Digraph.isUnilateral_iff_sum_adjMatrix_pow_pos`, and
   `Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos`; and the strict upper-triangular
   specializations `Digraph.adjMatrix_pow_apply_eq_zero_of_le`,
   `Digraph.isUnilateral_iff_sum_adjMatrix_pow_pos_of_lt`, and
   `Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos_of_lt`.
3. **Three-vertex separation witnesses**:
   `Digraph.directedPathFinThree` (`0 → 1 → 2`, acyclic with a directed Hamilton path and
   unilateral, yet not strongly connected), `Digraph.outStarFinThree` (quasi-strongly connected and
   weakly connected, yet not unilateral), and `Digraph.outStarFinThree.reverse` (weakly connected,
   yet not quasi-strongly connected), establishing strictness of the four-level finite connectivity
   hierarchy (`Digraph.strict_connectivity_hierarchy_finThree`).

## Main declarations

- `Digraph.IsUnilateral`, `Digraph.isUnilateral_iff`, `Digraph.isUnilateral_iff_forall_reflTransGen`
- `Digraph.reflTransGen_iff_exists_isDirectedPathFromTo`,
  `Digraph.isUnilateral_iff_exists_isDirectedPathFromTo`
- `Digraph.IsStronglyConnected.isUnilateral`, `Digraph.IsUnilateral.mono`,
  `Digraph.isUnilateral_reverse_iff`, `Digraph.Iso.isUnilateral_iff`,
  `Digraph.isUnilateral_mapEquiv_iff`, `Digraph.IsUnilateral.preconnected`,
  `Digraph.IsUnilateral.connected`, `Digraph.IsTournament.isUnilateral`,
  `Digraph.HasDirectedHamiltonPath.isUnilateral`,
  `Digraph.IsUnilateral.isQuasiStronglyConnected`,
  `Digraph.IsAcyclic.isUnilateral_iff_hasDirectedHamiltonPath`
- `Digraph.finsetWalkLists`, `Digraph.mem_finsetWalkLists_iff`, `Digraph.arrowWalkLengthEquiv`,
  `Digraph.adjMatrix_pow_apply_eq_card_walkLists`, `Digraph.adjMatrix_pow_nat_pos_iff`,
  `Digraph.reflTransGen_iff_sum_adjMatrix_pow_pos_of_ne`,
  `Digraph.isUnilateral_iff_sum_adjMatrix_pow_pos`,
  `Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos`,
  `Digraph.adjMatrix_pow_apply_eq_zero_of_le`,
  `Digraph.isUnilateral_iff_sum_adjMatrix_pow_pos_of_lt`,
  `Digraph.isUnilateral_fin_iff_sum_adjMatrix_pow_pos_of_lt`
- `Digraph.directedPathFinThree`, `Digraph.isUnilateral_directedPathFinThree`,
  `Digraph.not_isStronglyConnected_directedPathFinThree`,
  `Digraph.not_isUnilateral_outStarFinThree`,
  `Digraph.strict_connectivity_hierarchy_finThree`
-/

@[expose] public section

open Finset Function Relation
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### 1. Unilateral Connectivity, Simple Directed Paths, and Connectivity Hierarchy -/

section UnilateralConnectivity
variable {V W : Type*}

/-- A digraph `D` on `V` is unilaterally connected (or unilateral) if every pair of distinct
vertices `u ≠ v` is connected by a directed walk in at least one direction
(`Relation.ReflTransGen D.Adj u v ∨ Relation.ReflTransGen D.Adj v u`). -/
def IsUnilateral (D : Digraph V) : Prop :=
  ∀ u v : V, u ≠ v → ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u

/-- Definitional unfolding of `Digraph.IsUnilateral`. -/
lemma isUnilateral_def (D : Digraph V) :
    D.IsUnilateral = ∀ u v : V, u ≠ v → ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := rfl

/-- Characterization of `Digraph.IsUnilateral` over pairs of distinct vertices. -/
@[grind =] theorem isUnilateral_iff {D : Digraph V} :
    D.IsUnilateral ↔ ∀ u v : V, u ≠ v → ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := .rfl

/-- In a unilateral digraph, every pair of vertices (not necessarily distinct) is comparable under
reflexive-transitive reachability `Relation.ReflTransGen D.Adj`. -/
theorem IsUnilateral.reflTransGen_or_reflTransGen {D : Digraph V} (h : D.IsUnilateral)
    (u v : V) : ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u := by
  by_cases hne : u = v
  exacts [.inl (hne ▸ .refl), h u v hne]

/-- Characterization of `Digraph.IsUnilateral` over all ordered pairs of vertices. -/
theorem isUnilateral_iff_forall_reflTransGen {D : Digraph V} :
    D.IsUnilateral ↔ ∀ u v : V, ReflTransGen D.Adj u v ∨ ReflTransGen D.Adj v u :=
  ⟨fun h ↦ h.reflTransGen_or_reflTransGen, fun h u v _ ↦ h u v⟩

/-- **Loop elimination for directed reachability**: on an arbitrary vertex type `V`, `u` reaches
`v` along `Relation.ReflTransGen D.Adj` if and only if there exists a simple directed path `P` from
`u` to `v` in `D`. -/
theorem reflTransGen_iff_exists_isDirectedPathFromTo {D : Digraph V} {u v : V} :
    ReflTransGen D.Adj u v ↔ ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  constructor
  · intro huv
    induction huv with
    | refl => exact ⟨[u], isDirectedPath_singleton D u, rfl, rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨P, hP⟩ := ih
      by_cases hy : y ∈ P
      · obtain ⟨P₁, P₂, rfl⟩ := List.append_of_mem hy
        have htake : (P₁ ++ y :: P₂).take (P₁.length + 1) = P₁ ++ [y] := by
          rw [List.take_append, List.take_of_length_le (Nat.le_succ _)]
          simp
        have hpath : D.IsDirectedPath (P₁ ++ [y]) :=
          htake ▸ hP.isDirectedPath.take (Nat.succ_pos P₁.length)
        have hhead : (P₁ ++ [y]).head? = some u := by
          cases P₁ with
          | nil => simpa using hP.head?_eq
          | cons a as => simpa using hP.head?_eq
        exact ⟨P₁ ++ [y], hpath, hhead, List.getLast?_concat⟩
      · have hne : P ++ [y] ≠ [] := List.append_ne_nil_of_right_ne_nil P (List.cons_ne_nil y [])
        have hnd : (P ++ [y]).Nodup :=
          List.nodup_append.mpr ⟨hP.isDirectedPath.nodup, List.nodup_singleton y,
            fun z hz w hw heq ↦ hy ((heq.trans (List.mem_singleton.mp hw)) ▸ hz)⟩
        have hchain : (P ++ [y]).IsChain D.Adj := by
          rw [List.isChain_append]
          refine ⟨hP.isDirectedPath.isChain, List.isChain_singleton y, fun a ha b hb ↦ ?_⟩
          have ha' : x = a := by simpa [hP.getLast?_eq] using ha
          have hb' : y = b := by simpa using hb
          exact ha' ▸ hb' ▸ hxy
        exact ⟨P ++ [y], ⟨hne, hnd, hchain⟩,
          by rw [List.head?_append_of_ne_nil _ hP.isDirectedPath.ne_nil, hP.head?_eq],
          List.getLast?_concat⟩
  · rintro ⟨P, hP⟩
    exact D.nonempty_arrowWalk_iff_reflTransGen.mp
      ⟨(D.arrowWalkEquiv u v).symm ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩⟩

/-- Any simple directed path between distinct vertices `u ≠ v` visits at least `2` vertices. -/
theorem IsDirectedPathFromTo.two_le_length_of_ne {D : Digraph V} {P : List V} {u v : V}
    (hP : D.IsDirectedPathFromTo P u v) (hne : u ≠ v) : 2 ≤ P.length := by
  rcases P with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · exact absurd rfl hP.isDirectedPath.ne_nil
  · have hu : x = u := Option.some.inj hP.head?_eq
    have hv : x = v := Option.some.inj hP.getLast?_eq
    exact absurd (hu.symm.trans hv) hne
  · simp

/-- On a finite vertex type `V`, any simple directed path visits at most `Fintype.card V` vertices.
-/
theorem IsDirectedPath.length_le_card [Fintype V] {D : Digraph V} {P : List V}
    (hP : D.IsDirectedPath P) : P.length ≤ Fintype.card V :=
  hP.nodup.length_le_card

/-- **Simple directed-path characterization of unilaterality**: a digraph `D` on an arbitrary vertex
type `V` is unilateral if and only if every pair of distinct vertices is joined in at least one
direction by a simple directed path. -/
theorem isUnilateral_iff_exists_isDirectedPathFromTo {D : Digraph V} :
    D.IsUnilateral ↔
      ∀ u v : V, u ≠ v →
        (∃ P : List V, D.IsDirectedPathFromTo P u v) ∨
          (∃ P : List V, D.IsDirectedPathFromTo P v u) := by
  simp only [isUnilateral_iff, reflTransGen_iff_exists_isDirectedPathFromTo]

/-- Every strongly connected digraph is unilaterally connected. -/
theorem IsStronglyConnected.isUnilateral {D : Digraph V} (h : D.IsStronglyConnected) :
    D.IsUnilateral :=
  fun u v _ ↦ .inl (h.reflTransGen u v)

/-- Unilateral connectivity is upward closed under spanning subdigraph inclusion. -/
theorem IsUnilateral.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (h : D₁.IsUnilateral) :
    D₂.IsUnilateral :=
  fun u v hne ↦ (h u v hne).imp (ReflTransGen.mono hle _ _) (ReflTransGen.mono hle _ _)

/-- The complete digraph `⊤` is unilaterally connected. -/
@[simp] theorem isUnilateral_top : (⊤ : Digraph V).IsUnilateral :=
  isStronglyConnected_top.isUnilateral

/-- Every digraph on a subsingleton vertex type is unilaterally connected. -/
theorem isUnilateral_of_subsingleton [Subsingleton V] (D : Digraph V) : D.IsUnilateral :=
  (isStronglyConnected_of_subsingleton D).isUnilateral

/-- On a vertex type with at least two vertices, the empty digraph `⊥` is not unilateral. -/
theorem not_isUnilateral_bot_of_nontrivial [Nontrivial V] : ¬ (⊥ : Digraph V).IsUnilateral := by
  intro h
  obtain ⟨u, v, hne⟩ := exists_pair_ne V
  rcases h u v hne with huv | hvu
  · cases huv with
    | refl => exact hne rfl
    | tail _ hadj => exact hadj
  · cases hvu with
    | refl => exact hne rfl
    | tail _ hadj => exact hadj

/-- Arc reversal preserves and reflects unilateral connectivity. -/
@[simp] theorem isUnilateral_reverse_iff {D : Digraph V} :
    D.reverse.IsUnilateral ↔ D.IsUnilateral := by
  simp only [isUnilateral_iff, reflTransGen_reverse_iff]
  exact forall₂_congr fun _ _ ↦ imp_congr_right fun _ ↦ or_comm

/-- The converse `D.reverse` of a unilateral digraph `D` is unilateral. -/
theorem IsUnilateral.reverse {D : Digraph V} (h : D.IsUnilateral) : D.reverse.IsUnilateral :=
  isUnilateral_reverse_iff.mpr h

private lemma iso_reflTransGen_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) {u v : V} :
    ReflTransGen E.Adj (φ u) (φ v) ↔ ReflTransGen D.Adj u v := by
  constructor
  · intro h
    have hpull : ∀ {x y : W}, ReflTransGen E.Adj x y →
        ReflTransGen D.Adj (φ.symm x) (φ.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact .refl
      | tail _ hadj ih => exact ih.tail (φ.symm.map_rel_iff.mpr hadj)
    simpa only [RelIso.symm_apply_apply] using hpull h
  · intro h
    induction h with
    | refl => exact .refl
    | tail _ hadj ih => exact ih.tail (φ.map_rel_iff.mpr hadj)

/-- Digraph isomorphisms preserve and reflect unilateral connectivity. -/
theorem Iso.isUnilateral_iff {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.IsUnilateral ↔ E.IsUnilateral := by
  refine ⟨fun h x y hne ↦ ?_, fun h u v hne ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := φ.surjective x
    obtain ⟨v, rfl⟩ := φ.surjective y
    rw [iso_reflTransGen_iff φ, iso_reflTransGen_iff φ]
    exact h u v fun huv ↦ hne (congrArg φ huv)
  · rw [← iso_reflTransGen_iff φ, ← iso_reflTransGen_iff φ]
    exact h (φ u) (φ v) (φ.injective.ne hne)

/-- Transporting a digraph along a vertex bijection preserves and reflects unilaterality. -/
@[simp] theorem isUnilateral_mapEquiv_iff {D : Digraph V} {e : V ≃ W} :
    (D.mapEquiv e).IsUnilateral ↔ D.IsUnilateral :=
  (D.isoMapEquiv e).isUnilateral_iff.symm

private lemma reachable_toSimpleGraphInclusive_of_reflTransGen {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : D.toSimpleGraphInclusive.Reachable u v := by
  induction h with
  | refl => exact .refl _
  | @tail x y _ hxy ih =>
    by_cases hne : x = y
    exacts [hne ▸ ih, ih.trans (SimpleGraph.Adj.reachable ⟨hne, .inl hxy⟩)]

/-- Unilateral connectivity implies preconnectivity of the inclusive underlying simple graph. -/
theorem IsUnilateral.preconnected {D : Digraph V} (h : D.IsUnilateral) :
    D.toSimpleGraphInclusive.Preconnected := by
  intro u v
  rcases h.reflTransGen_or_reflTransGen u v with huv | hvu
  · exact reachable_toSimpleGraphInclusive_of_reflTransGen huv
  · exact (reachable_toSimpleGraphInclusive_of_reflTransGen hvu).symm

/-- On a nonempty vertex type, unilateral connectivity implies connectivity of the inclusive
underlying simple graph. -/
theorem IsUnilateral.connected [Nonempty V] {D : Digraph V} (h : D.IsUnilateral) :
    D.toSimpleGraphInclusive.Connected :=
  ⟨h.preconnected⟩

/-- Every tournament on an arbitrary vertex type is unilaterally connected. -/
theorem IsTournament.isUnilateral {D : Digraph V} (h : D.IsTournament) : D.IsUnilateral :=
  fun _ _ hne ↦ (h.adj_or_adj hne).imp .single .single

/-- Every finite digraph admitting a directed Hamilton path is unilaterally connected. -/
theorem HasDirectedHamiltonPath.isUnilateral [Fintype V] {D : Digraph V}
    (h : D.HasDirectedHamiltonPath) : D.IsUnilateral := by
  obtain ⟨_, ψ, hψ⟩ := hasDirectedHamiltonPath_iff.mp h
  have hwalk : ∀ {i d : ℕ} (hi : i + d < Fintype.card V),
      ReflTransGen D.Adj (ψ ⟨i, Nat.lt_of_add_right_lt hi⟩) (ψ ⟨i + d, hi⟩) := by
    intro i d
    induction d with
    | zero => intro _; exact .refl
    | succ d ih =>
      intro hi
      have hprev : i + d < Fintype.card V := Nat.lt_of_succ_lt hi
      exact (ih hprev).tail (hψ (i + d) hi)
  refine isUnilateral_iff_forall_reflTransGen.mpr fun u v ↦ ?_
  let a := ψ.symm u
  let b := ψ.symm v
  rcases le_total a.val b.val with hab | hba
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab
    have hb_lt : a.val + d < Fintype.card V := hd ▸ b.isLt
    have hr := hwalk hb_lt
    have ha_eq : (⟨a.val, Nat.lt_of_add_right_lt hb_lt⟩ : Fin (Fintype.card V)) = a := rfl
    have hb_eq : (⟨a.val + d, hb_lt⟩ : Fin (Fintype.card V)) = b := Fin.ext hd.symm
    rw [ha_eq, hb_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hr
    exact .inl hr
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hba
    have ha_lt : b.val + d < Fintype.card V := hd ▸ a.isLt
    have hr := hwalk ha_lt
    have hb_eq : (⟨b.val, Nat.lt_of_add_right_lt ha_lt⟩ : Fin (Fintype.card V)) = b := rfl
    have ha_eq : (⟨b.val + d, ha_lt⟩ : Fin (Fintype.card V)) = a := Fin.ext hd.symm
    rw [hb_eq, ha_eq, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hr
    exact .inr hr

/-- In a unilateral digraph `D`, every finite nonempty vertex subset `S : Finset V` contains a
vertex `r ∈ S` reaching every vertex of `S` along `Relation.ReflTransGen D.Adj`. -/
theorem IsUnilateral.exists_mem_forall_reflTransGen {D : Digraph V} (h : D.IsUnilateral)
    {S : Finset V} (hne : S.Nonempty) : ∃ r ∈ S, ∀ v ∈ S, ReflTransGen D.Adj r v := by
  classical
  induction S using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨a, mem_singleton_self a, fun v hv ↦ (mem_singleton.mp hv) ▸ .refl⟩
    · obtain ⟨r₀, hr₀_mem, hr₀⟩ := ih hs
      rcases h.reflTransGen_or_reflTransGen a r₀ with har₀ | hr₀a
      · refine ⟨a, mem_insert_self a s, fun v hv ↦ ?_⟩
        rcases mem_insert.mp hv with rfl | hvs
        exacts [.refl, har₀.trans (hr₀ v hvs)]
      · refine ⟨r₀, mem_insert_of_mem hr₀_mem, fun v hv ↦ ?_⟩
        rcases mem_insert.mp hv with rfl | hvs
        exacts [hr₀a, hr₀ v hvs]

/-- Every finite nonempty unilateral digraph is quasi-strongly connected (possesses a root reaching
all vertices). -/
theorem IsUnilateral.isQuasiStronglyConnected [Finite V] [Nonempty V] {D : Digraph V}
    (h : D.IsUnilateral) : D.IsQuasiStronglyConnected := by
  cases nonempty_fintype V
  obtain ⟨r, -, hr⟩ := h.exists_mem_forall_reflTransGen (S := Finset.univ) Finset.univ_nonempty
  exact isQuasiStronglyConnected_iff.mpr ⟨r, fun v ↦ hr v (Finset.mem_univ v)⟩

/-- **Hamilton-path characterization of finite acyclic unilateral digraphs**: an acyclic digraph `D`
on a finite nonempty vertex type `V` is unilaterally connected if and only if `D` admits a directed
Hamilton path. -/
theorem IsAcyclic.isUnilateral_iff_hasDirectedHamiltonPath [Fintype V] [Nonempty V] {D : Digraph V}
    (hacyc : D.IsAcyclic) : D.IsUnilateral ↔ D.HasDirectedHamiltonPath := by
  refine ⟨fun huni ↦ ?_, HasDirectedHamiltonPath.isUnilateral⟩
  let l : LinearOrder V :=
    { le := ReflTransGen D.Adj
      le_refl := fun _ ↦ ReflTransGen.refl
      le_trans := fun _ _ _ ↦ ReflTransGen.trans
      le_antisymm := fun _ _ huv hvu ↦ hacyc.eq_of_reflTransGen huv hvu
      le_total := huni.reflTransGen_or_reflTransGen
      toDecidableLE := Classical.decRel _ }
  let ψ := @Fintype.orderIsoFinOfCardEq V l _ (Fintype.card V) rfl
  refine hasDirectedHamiltonPath_iff.mpr ⟨‹Nonempty V›, ψ.toEquiv, fun i hi ↦ ?_⟩
  let a : Fin (Fintype.card V) := ⟨i, Nat.lt_of_succ_lt hi⟩
  let b : Fin (Fintype.card V) := ⟨i + 1, hi⟩
  have hab_lt : a < b := Nat.lt_succ_self i
  have hab_le : ReflTransGen D.Adj (ψ a) (ψ b) := ψ.map_rel_iff.mpr hab_lt.le
  have hab_ne : ψ a ≠ ψ b := ψ.injective.ne hab_lt.ne
  have hab_tr : TransGen D.Adj (ψ a) (ψ b) :=
    (reflTransGen_iff_eq_or_transGen.mp hab_le).resolve_left hab_ne.symm
  obtain ⟨w, haw, hwb⟩ := TransGen.head'_iff.mp hab_tr
  have haw_ne : ψ a ≠ w := hacyc.isLoopless.ne_of_adj haw
  let c : Fin (Fintype.card V) := ψ.symm w
  have hψc : ψ c = w := ψ.apply_symm_apply w
  have ha_le_c : a ≤ c := ψ.map_rel_iff.mp (hψc.symm ▸ ReflTransGen.single haw)
  have ha_lt_c : a < c := lt_of_le_of_ne ha_le_c fun heq ↦ haw_ne (by rw [← hψc, ← heq])
  have hc_le_b : c ≤ b := ψ.map_rel_iff.mp (hψc.symm ▸ hwb)
  have hval_eq : c.val = i + 1 := by
    have h1 : i < c.val := ha_lt_c
    have h2 : c.val ≤ i + 1 := hc_le_b
    omega
  have hw_eq : w = ψ b := hψc.symm.trans (congrArg ψ (Fin.ext hval_eq))
  exact hw_eq ▸ haw

end UnilateralConnectivity

/-! ### 2. Adjacency-Matrix Powers, Walk Counting, and Finite Unilaterality Criteria -/

section WalkListsAndMatrixPowers
variable {V : Type*}

/-- On a finite vertex type `V`, the set of `t`-step vertex walk lists `(x₀, ..., xₜ)` from `u` to
`v` in `D` is finite. -/
theorem finite_walkLists [Finite V] (D : Digraph V) (t : ℕ) (u v : V) :
    {l : List V |
      l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.length = t + 1}.Finite := by
  refine (Set.finite_range (List.ofFn : (Fin (t + 1) → V) → List V)).subset ?_
  rintro l ⟨-, -, -, hlen⟩
  refine ⟨fun i ↦ l[i.val]'(by omega), ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro i _ _
  rw [List.getElem_ofFn]

/-- The finite set of `t`-step vertex walk lists `(x₀, x₁, ..., xₜ)` of length `t + 1` from `u` to
`v` in a digraph `D` on a finite vertex type `V`, defined classically without decidability binders
to match `PaperLib.Digraph.adjMatrix`. -/
noncomputable def finsetWalkLists [Fintype V] (D : Digraph V) (t : ℕ) (u v : V) :
    Finset (List V) :=
  (D.finite_walkLists t u v).toFinset

/-- Definitional unfolding of `Digraph.finsetWalkLists`. -/
lemma finsetWalkLists_def [Fintype V] (D : Digraph V) (t : ℕ) (u v : V) :
    D.finsetWalkLists t u v = (D.finite_walkLists t u v).toFinset := rfl

/-- Membership characterization for `Digraph.finsetWalkLists`. -/
@[simp, grind =] theorem mem_finsetWalkLists_iff [Fintype V] {D : Digraph V} {t : ℕ} {u v : V}
    {l : List V} :
    l ∈ D.finsetWalkLists t u v ↔
      l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.length = t + 1 :=
  Set.Finite.mem_toFinset _

/-- Canonical bijection between directed walks `p : TauCeti.ArrowWalk D.AdjHom u v` of arc-length
`t` and `t`-step vertex walk lists `D.finsetWalkLists t u v`. -/
noncomputable def arrowWalkLengthEquiv [Fintype V] (D : Digraph V) (t : ℕ) (u v : V) :
    {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = t} ≃ D.finsetWalkLists t u v where
  toFun p :=
    ⟨p.1.vertices, mem_finsetWalkLists_iff.mpr ⟨isChain_vertices p.1,
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ u v p.1, p.1.vertices_getLast?,
      (@Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p.1).trans (congrArg (· + 1) p.2)⟩⟩
  invFun l :=
    let hl := mem_finsetWalkLists_iff.mp l.2
    let p := (D.arrowWalkEquiv u v).symm ⟨l.1, hl.1, hl.2.1, hl.2.2.1⟩
    ⟨p, by
      have hv : p.vertices = l.1 := vertices_arrowWalkEquiv_symm_apply _
      have hv_eq : p.vertices.length = l.1.length := congrArg List.length hv
      have hvlen : p.vertices.length = p.length + 1 :=
        @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ u v p
      have hllen : l.1.length = t + 1 := hl.2.2.2
      omega⟩
  left_inv p :=
    Subtype.ext (TauCeti.ArrowWalk.vertices_injective (vertices_arrowWalkEquiv_symm_apply _))
  right_inv l := by
    apply Subtype.ext
    exact vertices_arrowWalkEquiv_symm_apply _

/-- Forward evaluation of `arrowWalkLengthEquiv` returns `p.1.vertices`. -/
@[simp] theorem arrowWalkLengthEquiv_apply_coe [Fintype V] (D : Digraph V) (t : ℕ) (u v : V)
    (p : {p : TauCeti.ArrowWalk D.AdjHom u v // p.length = t}) :
    (D.arrowWalkLengthEquiv t u v p : List V) = p.1.vertices := rfl

/-- Inverse evaluation of `arrowWalkLengthEquiv` recovers the underlying vertex list. -/
@[simp] theorem vertices_arrowWalkLengthEquiv_symm_apply [Fintype V] (D : Digraph V) (t : ℕ)
    (u v : V) (l : D.finsetWalkLists t u v) :
    ((D.arrowWalkLengthEquiv t u v).symm l).1.vertices = l.1 :=
  vertices_arrowWalkEquiv_symm_apply _

/-- At `t = 0`, the only `0`-step walk list from `u` to `u` is the singleton `[u]`. -/
@[simp] theorem finsetWalkLists_zero_self [Fintype V] (D : Digraph V) (u : V) :
    D.finsetWalkLists 0 u u = {[u]} := by
  ext l
  simp only [mem_finsetWalkLists_iff, mem_singleton]
  refine ⟨?_, fun h ↦ h ▸ ⟨List.isChain_singleton u, rfl, rfl, rfl⟩⟩
  rintro ⟨-, hhead, -, hlen⟩
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · exact congrArg (· :: []) (Option.some.inj hhead)
  · simp at hlen

/-- At `t = 0`, there are no `0`-step walk lists between distinct vertices `u ≠ v`. -/
theorem finsetWalkLists_zero_of_ne [Fintype V] (D : Digraph V) {u v : V} (hne : u ≠ v) :
    D.finsetWalkLists 0 u v = ∅ := by
  ext l
  simp only [mem_finsetWalkLists_iff, notMem_empty, iff_false, not_and]
  intro _ hhead hlast hlen
  rcases l with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · exact hne ((Option.some.inj hhead).symm.trans (Option.some.inj hlast))
  · simp at hlen

/-- Step recurrence for walk-list counts: `#(D.finsetWalkLists (t + 1) u v)` decomposes over the
penultimate vertex `w : V` weighted by `adjMatrix D ℕ w v`. -/
theorem card_finsetWalkLists_succ [Fintype V] (D : Digraph V) (t : ℕ) (u v : V) :
    #(D.finsetWalkLists (t + 1) u v) =
      ∑ w : V, #(D.finsetWalkLists t u w) * adjMatrix D ℕ w v := by
  classical
  have hinj : Function.Injective (fun l : List V ↦ l ++ [v]) :=
    fun _ _ h ↦ List.append_cancel_right h
  let emb : List V ↪ List V := ⟨fun l ↦ l ++ [v], hinj⟩
  let S : Finset V := Finset.univ.filter fun w : V ↦ D.Adj w v
  have hpart : D.finsetWalkLists (t + 1) u v =
      S.biUnion fun w ↦ (D.finsetWalkLists t u w).map emb := by
    ext L
    simp only [mem_finsetWalkLists_iff, mem_biUnion, mem_filter, mem_univ, true_and, mem_map, S,
      emb]
    constructor
    · rintro ⟨hchain, hhead, hlast, hlen⟩
      have hLne : L ≠ [] := List.ne_nil_of_length_pos (by omega)
      let l : List V := L.dropLast
      have hlast_eq : L.getLast hLne = v :=
        Option.some.inj ((List.getLast?_eq_some_getLast hLne).symm.trans hlast)
      have hLsplit : l ++ [v] = L := by
        simpa only [l, hlast_eq] using List.dropLast_append_getLast hLne
      have hl_len : l.length = t + 1 := by
        simp only [l, List.length_dropLast, hlen]
        omega
      have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      let w : V := l.getLast hl_ne
      have hl_last : l.getLast? = some w := List.getLast?_eq_some_getLast hl_ne
      have hl_head : l.head? = some u := by
        rw [← hLsplit, List.head?_append_of_ne_nil _ hl_ne] at hhead
        exact hhead
      rw [← hLsplit, List.isChain_append] at hchain
      exact ⟨w, hchain.2.2 w hl_last v rfl, l, ⟨hchain.1, hl_head, hl_last, hl_len⟩, hLsplit⟩
    · rintro ⟨w, hwv, l, ⟨hchain, hhead, hlast, hlen⟩, rfl⟩
      change (l ++ [v]).IsChain D.Adj ∧ (l ++ [v]).head? = some u ∧
        (l ++ [v]).getLast? = some v ∧ (l ++ [v]).length = t + 1 + 1
      have hl_ne : l ≠ [] := List.ne_nil_of_length_pos (by omega)
      refine ⟨List.isChain_append.mpr ⟨hchain, List.isChain_singleton v, fun x hx y hy ↦ ?_⟩,
        by rw [List.head?_append_of_ne_nil _ hl_ne, hhead], List.getLast?_concat,
        by simp [hlen]⟩
      have hx' : w = x := Option.some.inj (hlast.symm.trans hx)
      have hy' : v = y := Option.some.inj hy
      exact hx' ▸ hy' ▸ hwv
  have hdisj : (S : Set V).PairwiseDisjoint fun w ↦ (D.finsetWalkLists t u w).map emb := by
    intro w₁ _ w₂ _ hne
    refine Finset.disjoint_left.mpr fun L h₁ h₂ ↦ hne ?_
    obtain ⟨l₁, hl₁, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨l₂, hl₂, heq⟩ := Finset.mem_map.mp h₂
    have hl_eq : l₁ = l₂ := emb.injective heq.symm
    have hlast₁ := (mem_finsetWalkLists_iff.mp hl₁).2.2.1
    have hlast₂ := (mem_finsetWalkLists_iff.mp hl₂).2.2.1
    exact Option.some.inj (hlast₁.symm.trans (hl_eq ▸ hlast₂))
  rw [hpart, Finset.card_biUnion hdisj]
  simp only [Finset.card_map, S, Finset.sum_filter]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  by_cases hwv : D.Adj w v <;> simp [hwv]

/-- **Directed walk-counting matrix power theorem**: over any semiring `R`, the `(u, v)`-entry of
`adjMatrix D R ^ t` equals the natural-number cast of `#(D.finsetWalkLists t u v)`. -/
theorem adjMatrix_pow_apply_eq_card_walkLists [Fintype V] [DecidableEq V] (D : Digraph V)
    (R : Type*) [Semiring R] (t : ℕ) (u v : V) :
    (adjMatrix D R ^ t) u v = (#(D.finsetWalkLists t u v) : R) := by
  induction t generalizing u v with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp
    · simp [huv, finsetWalkLists_zero_of_ne D huv]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply, card_finsetWalkLists_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [ih u w, Nat.cast_mul, natCast_adjMatrix_apply]

/-- Over `ℕ`, `(D.adjMatrix ℕ ^ t) u v` equals the exact number of `t`-step walk lists from `u` to
`v` in `D`. -/
theorem adjMatrix_pow_nat_apply_eq_card_walkLists [Fintype V] [DecidableEq V] (D : Digraph V)
    (t : ℕ) (u v : V) :
    (adjMatrix D ℕ ^ t) u v = #(D.finsetWalkLists t u v) := by
  simpa using adjMatrix_pow_apply_eq_card_walkLists D ℕ t u v

/-- Entry `(u, v)` of `D.adjMatrix ℕ ^ t` is strictly positive if and only if there exists a
`t`-step directed walk list `(x₀, ..., xₜ)` from `u` to `v` in `D`. -/
theorem adjMatrix_pow_nat_pos_iff [Fintype V] [DecidableEq V] {D : Digraph V} {t : ℕ} {u v : V} :
    0 < (adjMatrix D ℕ ^ t) u v ↔
      ∃ l : List V,
        l.IsChain D.Adj ∧ l.head? = some u ∧ l.getLast? = some v ∧ l.length = t + 1 := by
  rw [adjMatrix_pow_nat_apply_eq_card_walkLists, Finset.card_pos]
  simp only [Finset.Nonempty, mem_finsetWalkLists_iff]

/-- Between distinct vertices `u ≠ v` of a finite digraph `D`, directed reachability
`Relation.ReflTransGen D.Adj u v` holds if and only if the `(u, v)`-entry of the truncated power sum
`∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t` is strictly positive. -/
theorem reflTransGen_iff_sum_adjMatrix_pow_pos_of_ne [Fintype V] [DecidableEq V] {D : Digraph V}
    {u v : V} (hne : u ≠ v) :
    ReflTransGen D.Adj u v ↔
      0 < (∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t) u v := by
  rw [Matrix.sum_apply, Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  constructor
  · intro huv
    obtain ⟨P, hP⟩ := reflTransGen_iff_exists_isDirectedPathFromTo.mp huv
    have hge : 2 ≤ P.length := hP.two_le_length_of_ne hne
    have hle : P.length ≤ Fintype.card V := hP.isDirectedPath.length_le_card
    refine ⟨P.length - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.pos_iff_ne_zero.mp ?_⟩
    exact adjMatrix_pow_nat_pos_iff.mpr
      ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq, by omega⟩
  · rintro ⟨t, -, ht⟩
    obtain ⟨l, hchain, hhead, hlast, -⟩ :=
      adjMatrix_pow_nat_pos_iff.mp (Nat.pos_of_ne_zero ht)
    exact D.nonempty_arrowWalk_iff_reflTransGen.mp ⟨(D.arrowWalkEquiv u v).symm ⟨l, hchain, hhead,
      hlast⟩⟩

/-- **Finite adjacency-matrix characterization of unilateral connectivity**: a finite digraph `D` on
`V` is unilaterally connected if and only if for all distinct `u ≠ v`, either the `(u, v)`-entry or
the `(v, u)`-entry of `∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t` is positive. -/
theorem isUnilateral_iff_sum_adjMatrix_pow_pos [Fintype V] [DecidableEq V] {D : Digraph V} :
    D.IsUnilateral ↔
      ∀ u v : V, u ≠ v →
        0 < (∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t) u v ∨
          0 < (∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t) v u := by
  refine forall₂_congr fun u v ↦ imp_congr_right fun hne ↦ ?_
  rw [reflTransGen_iff_sum_adjMatrix_pow_pos_of_ne hne,
    reflTransGen_iff_sum_adjMatrix_pow_pos_of_ne hne.symm]

/-- Specialization of `isUnilateral_iff_sum_adjMatrix_pow_pos` to digraphs on `Fin n`. -/
theorem isUnilateral_fin_iff_sum_adjMatrix_pow_pos {n : ℕ} {D : Digraph (Fin n)} :
    D.IsUnilateral ↔
      ∀ u v : Fin n, u ≠ v →
        0 < (∑ t ∈ Finset.Icc 1 (n - 1), adjMatrix D ℕ ^ t) u v ∨
          0 < (∑ t ∈ Finset.Icc 1 (n - 1), adjMatrix D ℕ ^ t) v u := by
  simpa [Fintype.card_fin] using isUnilateral_iff_sum_adjMatrix_pow_pos (D := D)

private lemma lt_of_isChain_of_adj_lt [LinearOrder V] {D : Digraph V}
    (hord : ∀ ⦃u v : V⦄, D.Adj u v → u < v) :
    ∀ {l : List V} {x y : V},
      l.IsChain D.Adj → l.head? = some x → l.getLast? = some y → 2 ≤ l.length → x < y
  | [], _, _, _, _, _, hlen => by simp at hlen
  | [_], _, _, _, _, _, hlen => by simp at hlen
  | a :: b :: [], x, y, hchain, hhead, hlast, _ => by
    have hx : a = x := Option.some.inj hhead
    have hy : b = y := Option.some.inj hlast
    exact hx ▸ hy ▸ hord (List.isChain_cons_cons.mp hchain).1
  | a :: b :: c :: cs, x, y, hchain, hhead, hlast, _ => by
    have hx : a = x := Option.some.inj hhead
    obtain ⟨hab, hrest⟩ := List.isChain_cons_cons.mp hchain
    have hby : b < y := lt_of_isChain_of_adj_lt hord hrest rfl
      (by simpa [List.getLast?_cons_cons] using hlast) (by simp)
    exact (hx ▸ hord hab).trans hby

/-- **Strict upper-triangular vanishing of positive matrix powers**: if every arc of `D` strictly
increases along a `LinearOrder` on a finite type `V`, then `(adjMatrix D ℕ ^ t) v u = 0` for all
`1 ≤ t` and `u ≤ v`. -/
theorem adjMatrix_pow_apply_eq_zero_of_le [LinearOrder V] [Fintype V] [DecidableEq V]
    {D : Digraph V} (hord : ∀ ⦃u v : V⦄, D.Adj u v → u < v) {t : ℕ} (ht : 1 ≤ t) {u v : V}
    (huv : u ≤ v) : (adjMatrix D ℕ ^ t) v u = 0 := by
  by_contra hne
  obtain ⟨l, hchain, hhead, hlast, hlen⟩ :=
    adjMatrix_pow_nat_pos_iff.mp (Nat.pos_of_ne_zero hne)
  exact not_lt_of_ge huv (lt_of_isChain_of_adj_lt hord hchain hhead hlast (by omega))

/-- **Strict upper-triangular unilaterality criterion**: if every arc of a finite digraph `D`
strictly increases along a `LinearOrder` on `V`, then `D` is unilateral if and only if every pair
`u < v` has a positive `(u, v)`-entry in
`∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t`. -/
theorem isUnilateral_iff_sum_adjMatrix_pow_pos_of_lt [LinearOrder V] [Fintype V] [DecidableEq V]
    {D : Digraph V} (hord : ∀ ⦃u v : V⦄, D.Adj u v → u < v) :
    D.IsUnilateral ↔
      ∀ u v : V, u < v →
        0 < (∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t) u v := by
  have hzero_of_lt : ∀ {a b : V}, a < b →
      (∑ t ∈ Finset.Icc 1 (Fintype.card V - 1), adjMatrix D ℕ ^ t) b a = 0 := by
    intro a b hab
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun t ht ↦
      adjMatrix_pow_apply_eq_zero_of_le hord (Finset.mem_Icc.mp ht).1 hab.le
  rw [isUnilateral_iff_sum_adjMatrix_pow_pos]
  refine ⟨fun h u v huv ↦ (h u v huv.ne).resolve_right (by rw [hzero_of_lt huv]; exact lt_irrefl 0),
    fun h u v hne ↦ ?_⟩
  rcases lt_or_gt_of_ne hne with huv | hvu
  exacts [.inl (h u v huv), .inr (h v u hvu)]

/-- Specialization of `isUnilateral_iff_sum_adjMatrix_pow_pos_of_lt` to digraphs on `Fin n` whose
arcs strictly increase in the standard order on `Fin n`. -/
theorem isUnilateral_fin_iff_sum_adjMatrix_pow_pos_of_lt {n : ℕ} {D : Digraph (Fin n)}
    (hord : ∀ ⦃u v : Fin n⦄, D.Adj u v → u < v) :
    D.IsUnilateral ↔
      ∀ u v : Fin n, u < v →
        0 < (∑ t ∈ Finset.Icc 1 (n - 1), adjMatrix D ℕ ^ t) u v := by
  simpa [Fintype.card_fin] using isUnilateral_iff_sum_adjMatrix_pow_pos_of_lt (D := D) hord

end WalkListsAndMatrixPowers

/-! ### 3. Concrete Separation Witnesses on `Fin 3` -/

section Witnesses

/-- The directed `2`-arc path `0 → 1 → 2` on `Fin 3`. -/
def directedPathFinThree : Digraph (Fin 3) := ofArcSet {(0, 1), (1, 2)}

/-- Definitional unfolding of `Digraph.directedPathFinThree`. -/
lemma directedPathFinThree_def : directedPathFinThree = ofArcSet {(0, 1), (1, 2)} := rfl

/-- Adjacency characterization for `Digraph.directedPathFinThree`. -/
@[simp, grind =] theorem directedPathFinThree_adj (u v : Fin 3) :
    directedPathFinThree.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  simp [directedPathFinThree_def, ofArcSet_adj, Prod.mk.injEq]

/-- The directed path `0 → 1 → 2` on `Fin 3` is acyclic. -/
theorem isAcyclic_directedPathFinThree : directedPathFinThree.IsAcyclic := by
  refine isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun u v huv ↦ ?_⟩
  rcases (directedPathFinThree_adj u v).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- The directed path `0 → 1 → 2` on `Fin 3` admits a directed Hamilton path. -/
theorem hasDirectedHamiltonPath_directedPathFinThree :
    directedPathFinThree.HasDirectedHamiltonPath := by
  refine hasDirectedHamiltonPath_iff.mpr
    ⟨inferInstance, finCongr (Fintype.card_fin 3), fun i hi ↦ ?_⟩
  have hi3 : i + 1 < 3 := by simpa [Fintype.card_fin] using hi
  simp only [finCongr_apply, Fin.cast_mk, directedPathFinThree_adj]
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr ⟨rfl, rfl⟩

/-- The directed path `0 → 1 → 2` on `Fin 3` is unilaterally connected. -/
theorem isUnilateral_directedPathFinThree : directedPathFinThree.IsUnilateral :=
  hasDirectedHamiltonPath_directedPathFinThree.isUnilateral

/-- The directed path `0 → 1 → 2` on `Fin 3` is not strongly connected (`2` cannot reach `0`). -/
theorem not_isStronglyConnected_directedPathFinThree :
    ¬ directedPathFinThree.IsStronglyConnected := by
  intro h
  have hsink : directedPathFinThree.IsSink 2 := by
    intro w hw
    rcases (directedPathFinThree_adj 2 w).mp hw with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp at h0
  have heq : (0 : Fin 3) = 2 := hsink.eq_of_reflTransGen (h.reflTransGen 2 0)
  exact absurd heq (by decide)

/-- The inclusive underlying simple graph of `outStarFinThree` (`0 → 1`, `0 → 2`) is connected. -/
theorem connected_outStarFinThree : outStarFinThree.toSimpleGraphInclusive.Connected :=
  ⟨preconnected_outStarFinThree⟩

/-- The directed out-star `outStarFinThree` (`0 → 1`, `0 → 2`) on `Fin 3` is not unilateral
(neither sink `1` nor sink `2` reaches the other). -/
theorem not_isUnilateral_outStarFinThree : ¬ outStarFinThree.IsUnilateral := by
  intro h
  have hsink₁ : outStarFinThree.IsSink 1 := by
    intro w hw
    rcases (outStarFinThree_adj 1 w).mp hw with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp at h0
  have hsink₂ : outStarFinThree.IsSink 2 := by
    intro w hw
    rcases (outStarFinThree_adj 2 w).mp hw with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp at h0
  rcases h 1 2 (by decide) with h12 | h21
  · exact absurd (hsink₁.eq_of_reflTransGen h12) (by decide)
  · exact absurd (hsink₂.eq_of_reflTransGen h21) (by decide)

/-- The directed in-star `outStarFinThree.reverse` (`1 → 0`, `2 → 0`) on `Fin 3` has connected
inclusive underlying simple graph yet is not quasi-strongly connected. -/
theorem not_isQuasiStronglyConnected_reverse_outStarFinThree :
    outStarFinThree.reverse.toSimpleGraphInclusive.Connected ∧
      ¬ outStarFinThree.reverse.IsQuasiStronglyConnected := by
  refine ⟨by rw [toSimpleGraphInclusive_reverse]; exact connected_outStarFinThree, ?_⟩
  intro hq
  obtain ⟨r, hr⟩ := isQuasiStronglyConnected_iff.mp hq
  have hsrc₁ : outStarFinThree.reverse.IsSource 1 := by
    intro u hu
    rcases (outStarFinThree_adj 1 u).mp hu with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp at h0
  have hsrc₂ : outStarFinThree.reverse.IsSource 2 := by
    intro u hu
    rcases (outStarFinThree_adj 2 u).mp hu with ⟨h0, -⟩ | ⟨h0, -⟩ <;> simp at h0
  have hr1 : r = 1 := hsrc₁.eq_of_reflTransGen (hr 1)
  have hr2 : r = 2 := hsrc₂.eq_of_reflTransGen (hr 2)
  exact absurd (hr1.symm.trans hr2) (by decide)

/-- **Strict four-level directed connectivity hierarchy on `Fin 3`**:
- `directedPathFinThree` is unilateral (and acyclic with a directed Hamilton path) yet not strongly
  connected;
- `outStarFinThree` is quasi-strongly connected (and weakly connected) yet not unilateral;
- `outStarFinThree.reverse` is weakly connected yet not quasi-strongly connected. -/
theorem strict_connectivity_hierarchy_finThree :
    (directedPathFinThree.IsAcyclic ∧
      directedPathFinThree.HasDirectedHamiltonPath ∧
      directedPathFinThree.IsUnilateral ∧
      ¬ directedPathFinThree.IsStronglyConnected) ∧
    (outStarFinThree.IsQuasiStronglyConnected ∧
      outStarFinThree.toSimpleGraphInclusive.Connected ∧
      ¬ outStarFinThree.IsUnilateral) ∧
    (outStarFinThree.reverse.toSimpleGraphInclusive.Connected ∧
      ¬ outStarFinThree.reverse.IsQuasiStronglyConnected) :=
  ⟨⟨isAcyclic_directedPathFinThree, hasDirectedHamiltonPath_directedPathFinThree,
    isUnilateral_directedPathFinThree, not_isStronglyConnected_directedPathFinThree⟩,
    ⟨isQuasiStronglyConnected_outStarFinThree, connected_outStarFinThree,
      not_isUnilateral_outStarFinThree⟩,
    not_isQuasiStronglyConnected_reverse_outStarFinThree⟩

end Witnesses

end Digraph
