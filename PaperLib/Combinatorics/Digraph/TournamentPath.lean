module

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.Extremal
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.Digraph.OrientedPathCycle

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Tournament Degree Extrema, Strong-Component Linear Order, and Path-Reversal Symmetry

Structural and enumerative theory of oriented paths in finite tournaments (`Digraph.IsTournament`),
building on `PaperLib.Combinatorics.Digraph.{Tournament, Components, Isoperimetry, Extremal,
Eulerian, OrientedPathCycle, DirectedPathCycle}`:

1. **Tournament degree extrema and strong-component linear order**:
   attainment of `minInDegree` and `minOutDegree` (complementing `exists_outDegree_eq_maxOutDegree`
   and `exists_inDegree_eq_maxInDegree` from `Extremal`); extremal complementarity identities
   `δ⁻(D) + Δ⁺(D) = |V| - 1` and `δ⁺(D) + Δ⁻(D) = |V| - 1` together with `δ⁻(D) ≤ Δ⁺(D)` and
   `δ⁺(D) ≤ Δ⁻(D)`; totality of the condensation reachability order on `D.SCC` and forward
   completeness `C₁ < C₂ → D.Adj u v`; and directed paths spanning any initial segment
   `{v | D.toSCC v ≤ C}` and ending at any prescribed vertex `x ∈ C.carrier` (both in
   `IsDirectedPath` and `Copy` form).
2. **El Sahili–Ghazo Hanna path-reversal symmetry**:
   for any finite tournament `D` and oriented path `orientedPath k dirs`, exact equality of copy
   counts `Nat.card ((orientedPath k dirs).Copy D) = Nat.card ((orientedPath k dirs).Copy
   D.reverse)`, proved via the `{-1, +1}`-sign polynomial expansion and odd-interval reversal
   involution, yielding `(orientedPath k dirs).ContainsCopy D.reverse ↔ ...` and the general
   `IsOrientedPath` converse invariance `P.ContainsCopy D.reverse ↔ P.ContainsCopy D`.

## Main declarations

- `Digraph.exists_inDegree_eq_minInDegree`, `Digraph.exists_outDegree_eq_minOutDegree`,
  `Digraph.IsTournament.minInDegree_add_maxOutDegree`,
  `Digraph.IsTournament.minOutDegree_add_maxInDegree`,
  `Digraph.IsTournament.minInDegree_le_maxOutDegree`,
  `Digraph.IsTournament.minOutDegree_le_maxInDegree`
- `Digraph.IsTournament.adj_of_toSCC_lt`, `Digraph.IsTournament.scc_le_total`,
  `Digraph.IsTournament.exists_hamiltonian_directedPath_getLast_of_isStronglyConnected`,
  `Digraph.IsTournament.exists_directedPath_initial_sccs`,
  `Digraph.IsTournament.exists_copy_directedPath_initial_sccs`
- `Digraph.IsTournament.natCard_copy_orientedPath_eq_reverse`,
  `Digraph.IsTournament.containsCopy_orientedPath_reverse_iff`,
  `Digraph.IsTournament.containsCopy_isOrientedPath_reverse_iff`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

/-! ### Section 1: Tournament Degree Extrema and Strong-Component Linear Order -/

section DegreeExtrema
variable {V : Type*} [Fintype V] [Nonempty V]

/-- Every finite nonempty digraph possesses a vertex attaining `D.minInDegree`. -/
theorem exists_inDegree_eq_minInDegree (D : Digraph V) :
    ∃ v : V, D.inDegree v = D.minInDegree := by
  obtain ⟨v, hv⟩ := Nat.sInf_mem (Set.range_nonempty D.inDegree)
  exact ⟨v, by rw [minInDegree_def, hv]⟩

/-- Every finite nonempty digraph possesses a vertex attaining `D.minOutDegree`. -/
theorem exists_outDegree_eq_minOutDegree (D : Digraph V) :
    ∃ v : V, D.outDegree v = D.minOutDegree := by
  simpa only [inDegree_reverse, minInDegree_reverse] using
    exists_inDegree_eq_minInDegree D.reverse

/-- In a finite nonempty tournament `D`, `D.minInDegree + D.maxOutDegree = Fintype.card V - 1`. -/
theorem IsTournament.minInDegree_add_maxOutDegree {D : Digraph V} (hD : D.IsTournament) :
    D.minInDegree + D.maxOutDegree = Fintype.card V - 1 := by
  obtain ⟨u, hu⟩ := exists_inDegree_eq_minInDegree D
  obtain ⟨v, hv⟩ := exists_outDegree_eq_maxOutDegree D
  have h1 := hD.outDegree_add_inDegree u
  have h2 := hD.outDegree_add_inDegree v
  have hle1 : D.outDegree u ≤ D.maxOutDegree := D.outDegree_le_maxOutDegree u
  have hle2 : D.minInDegree ≤ D.inDegree v := D.minInDegree_le v
  omega

/-- In a finite nonempty tournament `D`, `D.minOutDegree + D.maxInDegree = Fintype.card V - 1`. -/
theorem IsTournament.minOutDegree_add_maxInDegree {D : Digraph V} (hD : D.IsTournament) :
    D.minOutDegree + D.maxInDegree = Fintype.card V - 1 := by
  simpa only [minInDegree_reverse, maxOutDegree_reverse] using
    (isTournament_reverse_iff.mpr hD).minInDegree_add_maxOutDegree

/-- In a finite nonempty tournament `D`, `D.minInDegree ≤ D.maxOutDegree`. -/
theorem IsTournament.minInDegree_le_maxOutDegree {D : Digraph V} (_hD : D.IsTournament) :
    D.minInDegree ≤ D.maxOutDegree := by
  have hsum : Fintype.card V * D.minInDegree ≤ Fintype.card V * D.maxOutDegree := by
    calc
      Fintype.card V * D.minInDegree = ∑ _v : V, D.minInDegree := by simp
      _ ≤ ∑ v : V, D.inDegree v := Finset.sum_le_sum fun v _ ↦ D.minInDegree_le v
      _ = ∑ v : V, D.outDegree v := D.sum_outDegree_eq_sum_inDegree.symm
      _ ≤ ∑ _v : V, D.maxOutDegree := Finset.sum_le_sum fun v _ ↦ D.outDegree_le_maxOutDegree v
      _ = Fintype.card V * D.maxOutDegree := by simp
  exact Nat.le_of_mul_le_mul_left hsum Fintype.card_pos

/-- In a finite nonempty tournament `D`, `D.minOutDegree ≤ D.maxInDegree`. -/
theorem IsTournament.minOutDegree_le_maxInDegree {D : Digraph V} (hD : D.IsTournament) :
    D.minOutDegree ≤ D.maxInDegree := by
  simpa only [minInDegree_reverse, maxOutDegree_reverse] using
    (isTournament_reverse_iff.mpr hD).minInDegree_le_maxOutDegree

end DegreeExtrema

section StrongComponentOrder
variable {V : Type*}

/-- In a tournament, every vertex of a strictly lower strongly connected component beats every
vertex of a strictly higher strongly connected component. -/
theorem IsTournament.adj_of_toSCC_lt {D : Digraph V} (hD : D.IsTournament) {C₁ C₂ : D.SCC}
    (hlt : C₁ < C₂) {u v : V} (hu : u ∈ C₁.carrier) (hv : v ∈ C₂.carrier) : D.Adj u v := by
  have hne : u ≠ v := fun heq ↦ hlt.ne (hu.symm.trans (heq ▸ hv))
  refine (hD.adj_or_adj hne).resolve_right fun hvu ↦ hlt.not_ge ?_
  calc
    C₂ = D.toSCC v := hv.symm
    _ ≤ D.toSCC u := toSCC_le_of_adj hvu
    _ = C₁ := hu

/-- In a tournament, the reachability partial order on strongly connected components is total. -/
theorem IsTournament.scc_le_total {D : Digraph V} (hD : D.IsTournament) (C₁ C₂ : D.SCC) :
    C₁ ≤ C₂ ∨ C₂ ≤ C₁ := by
  obtain ⟨u, hu⟩ := C₁.carrier_nonempty
  obtain ⟨v, hv⟩ := C₂.carrier_nonempty
  by_cases huv : u = v
  · exact .inl (le_of_eq (hu.symm.trans (huv ▸ hv)))
  · rcases hD.adj_or_adj huv with hadj | hadj
    · exact .inl (hu ▸ hv ▸ toSCC_le_of_adj hadj)
    · exact .inr (hu ▸ hv ▸ toSCC_le_of_adj hadj)

/-- Helper converting a nonempty directed path `L` into a `Copy` of
`orientedPath (L.length - 1) (fun _ ↦ true)`. -/
private def directedPathToCopy {D : Digraph V} {L : List V} (hL : D.IsDirectedPath L) :
    (orientedPath (L.length - 1) (fun _ ↦ true)).Copy D := by
  have hpos : 0 < L.length := hL.length_pos
  refine ⟨⟨fun i ↦ L[i.val]'(by omega), fun {i j} hij ↦ ?_⟩, fun {i j} hij ↦ ?_⟩
  · rw [orientedPath_adj] at hij
    rcases hij with ⟨hi, hj, -⟩ | ⟨_, _, hd⟩
    · have hget := (List.isChain_iff_getElem.mp hL.isChain) i.val (by omega)
      simpa [hj] using hget
    · simp at hd
  · have hidx : (⟨i.val, by omega⟩ : Fin L.length) = ⟨j.val, by omega⟩ :=
      (List.nodup_iff_injective_getElem.mp hL.nodup) hij
    exact Fin.ext (Fin.mk.inj hidx)

private lemma exists_max_of_le_total {α : Type*} [PartialOrder α]
    (htot : ∀ x y : α, x ≤ y ∨ y ≤ x) (s : Finset α) (hs : s.Nonempty) :
    ∃ m ∈ s, ∀ x ∈ s, x ≤ m := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t ha ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨m, hm_mem, hm_max⟩ := ih ht
      rcases htot a m with ham | hma
      · refine ⟨m, Finset.mem_insert_of_mem hm_mem, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        exacts [ham, hm_max x hxt]
      · refine ⟨a, Finset.mem_insert_self a t, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxt
        exacts [le_rfl, (hm_max x hxt).trans hma]
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      exact ⟨a, Finset.mem_singleton_self a, fun x hx ↦
        (Finset.mem_singleton.mp hx) ▸ le_rfl⟩

/-- A strongly connected finite tournament admits a spanning directed path ending at any
prescribed vertex `x`. -/
theorem IsTournament.exists_hamiltonian_directedPath_getLast_of_isStronglyConnected [Finite V]
    {D : Digraph V} (hD : D.IsTournament) (hsc : D.IsStronglyConnected) (x : V) :
    ∃ L : List V, D.IsDirectedPath L ∧ L.getLast? = some x ∧ ∀ v : V, v ∈ L := by
  cases nonempty_fintype V
  classical
  have hcard_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  rcases Nat.lt_trichotomy (Fintype.card V) 2 with hlt2 | heq2 | hgt2
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact ⟨[x], D.isDirectedPath_singleton x, rfl, fun v ↦
      Subsingleton.elim v x ▸ List.mem_singleton_self x⟩
  · exfalso
    have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨y, hyx⟩ := exists_ne x
    have hall : ∀ z : V, z = x ∨ z = y := fun z ↦ by
      have hcard_pair : ({x, y} : Finset V).card = Fintype.card V := by
        rw [Finset.card_pair hyx.symm, heq2]
      have hmem := Finset.eq_univ_of_card ({x, y} : Finset V) hcard_pair ▸ Finset.mem_univ z
      simpa using hmem
    have hstep : ∀ {a b : V}, ReflTransGen D.Adj a b → a ≠ b → D.Adj a b := fun {a b} hab hne ↦ by
      rcases (ReflTransGen.cases_head hab) with hEq | ⟨z, haz, _⟩
      · exact (hne hEq).elim
      · have hza : z ≠ a := (hD.isLoopless.ne_of_adj haz).symm
        rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl <;>
          rcases hall z with rfl | rfl <;> simp_all
    exact hD.isOriented (hstep (hsc x y) hyx.symm) (hstep (hsc y x) hyx)
  · obtain ⟨v, c, hc, hclen⟩ :=
      (hD.isStronglyConnected_iff_exists_hamiltonian_cycle (by omega)).mp
        (isStronglyConnected_iff_quiver.mp hsc)
    have hvlen : c.vertices.length = c.length + 1 :=
      @Quiver.Path.vertices_length V ⟨D.AdjHom⟩ v v c
    have hchain_all : c.vertices.IsChain D.Adj := D.isChain_vertices c
    have hhead_all : c.vertices.head? = some v :=
      @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ v v c
    have hlast_all : c.vertices.getLast? = some v := c.vertices_getLast?
    have htail_nodup : c.vertices.tail.Nodup := ((TauCeti.ArrowWalk.isCycle_def c).mp hc).2
    have hC : D.IsDirectedCycle c.vertices.tail := by
      rcases hvs : c.vertices with _ | ⟨a, _ | ⟨b, rest'⟩⟩
      · rw [hvs] at hvlen; simp at hvlen
      · rw [hvs] at hvlen; simp only [List.length_singleton] at hvlen; omega
      · rw [hvs] at hchain_all hhead_all hlast_all htail_nodup
        simp only [List.tail_cons] at htail_nodup ⊢
        have ha : a = v := by simpa using hhead_all
        subst a
        obtain ⟨hvb, hchain_tail⟩ := List.isChain_cons_cons.mp hchain_all
        have hlast_tail : (b :: rest').getLast (List.cons_ne_nil b rest') = v := by
          simpa [List.getLast?_eq_some_getLast (List.cons_ne_nil b rest')] using hlast_all
        refine ⟨List.cons_ne_nil b rest', htail_nodup, hchain_tail, ?_⟩
        rw [hlast_tail]; exact hvb
    have hlenC : c.vertices.tail.length = Fintype.card V := by
      rw [List.length_tail, hvlen, hclen]; omega
    have hxC : x ∈ c.vertices.tail := by
      have hcard_fs : c.vertices.tail.toFinset.card = Fintype.card V :=
        (List.toFinset_card_of_nodup hC.nodup).trans hlenC
      exact List.mem_toFinset.mp (Finset.eq_univ_of_card _ hcard_fs ▸ Finset.mem_univ x)
    obtain ⟨A, B, hCeq⟩ := List.append_of_mem hxC
    have hrot : c.vertices.tail ~r (B ++ A) ++ [x] := by
      have h1 : c.vertices.tail = (A ++ [x]) ++ B := by simpa [List.append_assoc] using hCeq
      rw [h1]
      simpa [List.append_assoc] using (List.isRotated_append : (A ++ [x]) ++ B ~r B ++ (A ++ [x]))
    have hLcyc : D.IsDirectedCycle ((B ++ A) ++ [x]) := hC.of_isRotated hrot
    exact ⟨(B ++ A) ++ [x], hLcyc.isDirectedPath, List.getLast?_concat,
      fun w ↦ hrot.mem_iff.mp (List.mem_toFinset.mp (Finset.eq_univ_of_card _
        ((List.toFinset_card_of_nodup hC.nodup).trans hlenC) ▸ Finset.mem_univ w))⟩

/-- In a finite tournament `D`, every strongly connected component `C` and vertex `x ∈ C.carrier`
admit a directed path ending at `x` whose vertex set is precisely `{v : V | D.toSCC v ≤ C}`. -/
theorem IsTournament.exists_directedPath_initial_sccs [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (C : D.SCC) {x : V} (hx : x ∈ C.carrier) :
    ∃ L : List V, D.IsDirectedPath L ∧ L.getLast? = some x ∧ ∀ v : V, v ∈ L ↔ D.toSCC v ≤ C := by
  cases nonempty_fintype V
  classical
  have hfinSCC : Finite D.SCC := Finite.of_surjective _ D.toSCC_surjective
  let _ : Fintype D.SCC := Fintype.ofFinite D.SCC
  suffices hmain : ∀ (n : ℕ) (C' : D.SCC) (x' : V), x' ∈ C'.carrier →
      {v : V | D.toSCC v ≤ C'}.ncard ≤ n →
      ∃ L : List V, D.IsDirectedPath L ∧ L.getLast? = some x' ∧
        ∀ v : V, v ∈ L ↔ D.toSCC v ≤ C' by
    exact hmain (Fintype.card V) C x hx
      ((Set.ncard_le_ncard (Set.subset_univ _) Set.finite_univ).trans_eq
        (by rw [Set.ncard_univ, Nat.card_eq_fintype_card]))
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro C' x' hx' hcard
    have hT_strong : (D.induce C'.carrier).IsStronglyConnected :=
      isStronglyConnected_induce_scc C'
    obtain ⟨LC, hLC_path, hLC_last, hLC_mem⟩ :=
      (hD.induce C'.carrier).exists_hamiltonian_directedPath_getLast_of_isStronglyConnected
        hT_strong ⟨x', hx'⟩
    let L₂ : List V := LC.map Subtype.val
    have hL₂_path : D.IsDirectedPath L₂ := hLC_path.map_subtypeVal
    have hL₂_last : L₂.getLast? = some x' := by
      rw [List.getLast?_map, hLC_last]; rfl
    have hL₂_mem : ∀ v : V, v ∈ L₂ ↔ v ∈ C'.carrier := fun v ↦ by
      simp only [L₂, List.mem_map, Subtype.exists]
      exact ⟨fun ⟨w, hw, _, hwe⟩ ↦ hwe ▸ hw, fun hv ↦ ⟨v, hv, hLC_mem ⟨v, hv⟩, rfl⟩⟩
    let T : Finset D.SCC := Finset.univ.filter (· < C')
    by_cases hT : T.Nonempty
    · obtain ⟨C₀, hC₀_mem, hC₀_max_T⟩ := exists_max_of_le_total hD.scc_le_total T hT
      have hC₀_lt : C₀ < C' := (Finset.mem_filter.mp hC₀_mem).2
      have hC₀_max : ∀ C'' : D.SCC, C'' < C' → C'' ≤ C₀ := fun C'' hlt ↦
        hC₀_max_T C'' (Finset.mem_filter.mpr ⟨Finset.mem_univ C'', hlt⟩)
      have hsub : {v : V | D.toSCC v ≤ C₀} ⊂ {v : V | D.toSCC v ≤ C'} := by
        refine ssubset_iff_subset_ne.mpr ⟨fun v hv ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Set.mem_ofPred_eq] at hv ⊢
          exact le_trans hv hC₀_lt.le
        · have hx'_mem : x' ∈ {v : V | D.toSCC v ≤ C'} := (SCC.mem_carrier.mp hx').le
          rw [← heq] at hx'_mem
          simp only [Set.mem_ofPred_eq] at hx'_mem
          exact hC₀_lt.not_ge (SCC.mem_carrier.mp hx' ▸ hx'_mem)
      have hcard₀ : {v : V | D.toSCC v ≤ C₀}.ncard < n :=
        lt_of_lt_of_le (Set.ncard_lt_ncard hsub (Set.toFinite _)) hcard
      obtain ⟨y, hy⟩ := C₀.carrier_nonempty
      obtain ⟨L₁, hL₁_path, hL₁_last, hL₁_mem⟩ := ih _ hcard₀ C₀ y hy le_rfl
      let z : V := L₂.head hL₂_path.ne_nil
      have hzC' : z ∈ C'.carrier := (hL₂_mem z).mp (List.head_mem hL₂_path.ne_nil)
      have hyz : D.Adj y z := hD.adj_of_toSCC_lt hC₀_lt hy hzC'
      have hdisj : List.Disjoint L₁ L₂ := fun v hv₁ hv₂ ↦ by
        have hv₀ : D.toSCC v ≤ C₀ := (hL₁_mem v).mp hv₁
        have hvC' : D.toSCC v = C' := SCC.mem_carrier.mp ((hL₂_mem v).mp hv₂)
        exact hC₀_lt.not_ge (hvC' ▸ hv₀)
      have hchain : (L₁ ++ L₂).IsChain D.Adj := by
        rw [List.isChain_append]
        refine ⟨hL₁_path.isChain, hL₂_path.isChain, fun a ha b hb ↦ ?_⟩
        have hay : a = y := Option.some.inj (ha.symm.trans hL₁_last)
        have hbz : b = z := Option.some.inj
          (hb.symm.trans (List.head?_eq_some_head hL₂_path.ne_nil))
        rw [hay, hbz]; exact hyz
      refine ⟨L₁ ++ L₂, ⟨List.append_ne_nil_of_right_ne_nil L₁ hL₂_path.ne_nil,
        List.nodup_append.mpr ⟨hL₁_path.nodup, hL₂_path.nodup, List.disjoint_iff_ne.mp hdisj⟩,
        hchain⟩, by rw [List.getLast?_append_of_ne_nil _ hL₂_path.ne_nil, hL₂_last], fun v ↦ ?_⟩
      rw [List.mem_append, hL₁_mem, hL₂_mem, SCC.mem_carrier]
      exact ⟨fun h ↦ h.elim (fun hle ↦ le_trans hle hC₀_lt.le) (fun heq ↦ heq.le),
        fun hle ↦ (le_iff_eq_or_lt.mp hle).symm.imp (hC₀_max _) id⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hT
      have hno : ∀ C'' : D.SCC, ¬ C'' < C' := fun C'' hlt ↦ by
        have hmem : C'' ∈ T := Finset.mem_filter.mpr ⟨Finset.mem_univ C'', hlt⟩
        rw [hT] at hmem; exact Finset.notMem_empty C'' hmem
      refine ⟨L₂, hL₂_path, hL₂_last, fun v ↦ ?_⟩
      rw [hL₂_mem, SCC.mem_carrier]
      exact ⟨fun heq ↦ heq.le, fun hle ↦ (le_iff_eq_or_lt.mp hle).resolve_right (hno _)⟩

/-- `Copy` version of `IsTournament.exists_directedPath_initial_sccs`: every strongly connected
component `C` and vertex `x ∈ C.carrier` admit a directed `orientedPath` copy ending at `x` whose
range is `{v : V | D.toSCC v ≤ C}`. -/
theorem IsTournament.exists_copy_directedPath_initial_sccs [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (C : D.SCC) {x : V} (hx : x ∈ C.carrier) :
    ∃ (k : ℕ) (f : (orientedPath k (fun _ ↦ true)).Copy D),
      k + 1 = {v : V | D.toSCC v ≤ C}.ncard ∧
      f (Fin.last k) = x ∧ ∀ v : V, v ∈ Set.range f ↔ D.toSCC v ≤ C := by
  obtain ⟨L, hL_path, hL_last, hL_mem⟩ := hD.exists_directedPath_initial_sccs C hx
  have hpos : 0 < L.length := hL_path.length_pos
  let f : (orientedPath (L.length - 1) (fun _ ↦ true)).Copy D := directedPathToCopy hL_path
  have hrange : ∀ v : V, v ∈ Set.range f ↔ D.toSCC v ≤ C := fun v ↦ by
    rw [← hL_mem v, Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩; exact List.getElem_mem _
    · intro hv; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      exact ⟨⟨i, by omega⟩, rfl⟩
  have hcard : L.length - 1 + 1 = {v : V | D.toSCC v ≤ C}.ncard := by
    have hset : Set.range f = {v : V | D.toSCC v ≤ C} := Set.ext hrange
    rw [← hset, Set.ncard_range_of_injective f.injective, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hlast : f (Fin.last (L.length - 1)) = x := by
    change L[L.length - 1]'(by omega) = x
    rw [← List.getLast_eq_getElem hL_path.ne_nil]
    exact Option.some.inj ((List.getLast?_eq_some_getLast hL_path.ne_nil).symm.trans hL_last)
  exact ⟨L.length - 1, f, hcard, hlast, hrange⟩

end StrongComponentOrder

/-! ### Section 2: El Sahili–Ghazo Hanna Path-Reversal Symmetry -/

section PathReversalSymmetry
variable {V : Type*}

private def stepAdj (D : Digraph V) {k : ℕ} (dirs : Fin k → Bool)
    (f : Fin (k + 1) → V) (i : Fin k) : Prop :=
  if dirs i then D.Adj (f i.castSucc) (f i.succ) else D.Adj (f i.succ) (f i.castSucc)

private def copyEquivSubtype (D : Digraph V) (k : ℕ) (dirs : Fin k → Bool) :
    (orientedPath k dirs).Copy D ≃
      {f : Fin (k + 1) ↪ V // ∀ i : Fin k, stepAdj D dirs f i} where
  toFun c :=
    ⟨⟨c, c.injective⟩, fun i ↦ by
      dsimp only [stepAdj, Function.Embedding.coeFn_mk]
      cases hd : dirs i
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact c.map_adj ((orientedPath_adj k dirs i.succ i.castSucc).mpr
          (.inr ⟨i.isLt, by simp, hd⟩))
      · simp only [↓reduceIte]
        exact c.map_adj ((orientedPath_adj k dirs i.castSucc i.succ).mpr
          (.inl ⟨i.isLt, by simp, hd⟩))⟩
  invFun f :=
    ⟨⟨f.1, fun {u v} huv ↦ by
      rw [orientedPath_adj] at huv
      rcases huv with ⟨hu, hv1, hd⟩ | ⟨hv, hu1, hd⟩
      · have hstep := f.2 ⟨u.val, hu⟩
        simp only [stepAdj, hd, ↓reduceIte] at hstep
        simpa [show (⟨u.val, hu⟩ : Fin k).castSucc = u from Fin.ext rfl,
          show (⟨u.val, hu⟩ : Fin k).succ = v from Fin.ext hv1.symm] using hstep
      · have hstep := f.2 ⟨v.val, hv⟩
        simp only [stepAdj, hd, Bool.false_eq_true, ↓reduceIte] at hstep
        simpa [show (⟨v.val, hv⟩ : Fin k).castSucc = v from Fin.ext rfl,
          show (⟨v.val, hv⟩ : Fin k).succ = u from Fin.ext hu1.symm] using hstep⟩,
      f.1.injective⟩
  left_inv c := by ext; rfl
  right_inv f := by ext; rfl

private lemma exists_odd_maximal_interval_of_odd_card (T : Finset ℕ) (hodd : Odd T.card) :
    ∃ a b : ℕ, a ≤ b ∧ Odd (b - a + 1) ∧
      (∀ x : ℕ, a ≤ x → x ≤ b → x ∈ T) ∧
      (0 < a → a - 1 ∉ T) ∧ b + 1 ∉ T := by
  classical
  suffices h : ∀ (n : ℕ) (T : Finset ℕ), T.card ≤ n → Odd T.card →
      ∃ a b : ℕ, a ≤ b ∧ Odd (b - a + 1) ∧
        (∀ x : ℕ, a ≤ x → x ≤ b → x ∈ T) ∧
        (0 < a → a - 1 ∉ T) ∧ b + 1 ∉ T from
    h T.card T le_rfl hodd
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro T hle hT_odd
    have hne : T.Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0] at hT_odd; exact Nat.not_odd_zero hT_odd)
    let a : ℕ := T.min' hne
    have ha_mem : a ∈ T := Finset.min'_mem T hne
    have hex : ∃ m : ℕ, a ≤ m ∧ m ∉ T :=
      ⟨T.max' hne + 1, le_trans (Finset.min'_le _ _ (Finset.max'_mem _ _)) (Nat.le_succ _),
        fun hm ↦ Nat.not_lt_of_le (Finset.le_max' _ _ hm) (Nat.lt_succ_self _)⟩
    let m₀ : ℕ := Nat.find hex
    have hm₀_spec : a ≤ m₀ ∧ m₀ ∉ T := Nat.find_spec hex
    have ha_lt : a < m₀ := lt_of_le_of_ne hm₀_spec.1 fun hEq ↦ hm₀_spec.2 (hEq ▸ ha_mem)
    let b : ℕ := m₀ - 1
    have hab : a ≤ b := Nat.le_sub_one_of_lt ha_lt
    have hb_succ : b + 1 = m₀ := Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le a) ha_lt)
    have hIcc_mem : ∀ x : ℕ, a ≤ x → x ≤ b → x ∈ T := fun x hax hxb ↦ by
      by_contra hnot
      have hxm : x < m₀ := by omega
      exact Nat.find_min hex hxm ⟨hax, hnot⟩
    by_cases hlen_odd : Odd (b - a + 1)
    · refine ⟨a, b, hab, hlen_odd, hIcc_mem, fun ha_pos hm ↦ ?_, hb_succ.symm ▸ hm₀_spec.2⟩
      have hmin := Finset.min'_le T (a - 1) hm
      change a ≤ a - 1 at hmin
      omega
    · let T' : Finset ℕ := T \ Finset.Icc a b
      have hIcc_sub : Finset.Icc a b ⊆ T := fun x hx ↦
        hIcc_mem x (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hx).2
      have hcard_sum : T'.card + (Finset.Icc a b).card = T.card :=
        Finset.card_sdiff_add_card_eq_card hIcc_sub
      have hcard_Icc : (Finset.Icc a b).card = b - a + 1 := by rw [Nat.card_Icc]; omega
      have hT'_lt : T'.card < n := by
        rw [hcard_Icc] at hcard_sum
        omega
      have hT'_odd : Odd T'.card := by
        rw [hcard_Icc] at hcard_sum
        rw [Nat.odd_iff] at hT_odd ⊢
        rw [Nat.not_odd_iff_even, Nat.even_iff] at hlen_odd
        omega
      obtain ⟨a', b', ha'b', hodd', hmem', ha'_not, hb'_not⟩ := ih T'.card hT'_lt T' le_rfl hT'_odd
      have ha'_in : a' ∈ T' := hmem' a' le_rfl ha'b'
      have ha'_T : a' ∈ T := (Finset.mem_sdiff.mp ha'_in).1
      have ha'_not_Icc : a' ∉ Finset.Icc a b := (Finset.mem_sdiff.mp ha'_in).2
      have ha_le_a' : a ≤ a' := Finset.min'_le T a' ha'_T
      have hb_lt_a' : b < a' := by
        by_contra hle; exact ha'_not_Icc (Finset.mem_Icc.mpr ⟨ha_le_a', not_lt.mp hle⟩)
      have ha'_ne : a' ≠ b + 1 := fun hEq ↦ hm₀_spec.2 (hb_succ ▸ hEq ▸ ha'_T)
      have hb2_le_a' : b + 2 ≤ a' := by omega
      refine ⟨a', b', ha'b', hodd', fun x h1 h2 ↦ (Finset.mem_sdiff.mp (hmem' x h1 h2)).1,
        fun ha'_pos hx ↦ ?_, fun hx ↦ ?_⟩
      · have hx_T' : a' - 1 ∈ T' := Finset.mem_sdiff.mpr ⟨hx, fun hIcc ↦ by
          have := (Finset.mem_Icc.mp hIcc).2; omega⟩
        exact ha'_not ha'_pos hx_T'
      · have hx_T' : b' + 1 ∈ T' := Finset.mem_sdiff.mpr ⟨hx, fun hIcc ↦ by
          have := (Finset.mem_Icc.mp hIcc).2; omega⟩
        exact hb'_not hx_T'

private lemma sum_prod_eps_eq_zero_of_odd_card [Fintype V]
    {D : Digraph V} (hD : D.IsTournament) {k : ℕ} {S : Finset (Fin k)} (hodd : Odd S.card) :
    let ε : V → V → ℤ := by
      classical exact fun u v ↦ if D.Adj u v then 1 else if D.Adj v u then -1 else 0
    ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ) = 0 := by
  classical
  intro ε
  have heps_symm : ∀ u v : V, ε v u = - ε u v := fun u v ↦ by
    dsimp only [ε]
    by_cases huv : u = v
    · subst huv
      have hno := hD.isLoopless.not_adj_self u
      simp [hno]
    · by_cases hadj : D.Adj u v
      · have hnvu : ¬ D.Adj v u := hD.isOriented.not_adj_symm hadj
        simp [hadj, hnvu]
      · have hvu : D.Adj v u := (hD.adj_iff_not_adj (Ne.symm huv)).mpr hadj
        simp [hadj, hvu]
  let T : Finset ℕ := S.image Fin.val
  have hT_odd : Odd T.card := by rwa [Finset.card_image_of_injective _ Fin.val_injective]
  obtain ⟨a, b, hab, hlen_odd, hmemT, ha_notT, hb_notT⟩ :=
    exists_odd_maximal_interval_of_odd_card T hT_odd
  have hb_memT : b ∈ T := hmemT b hab le_rfl
  obtain ⟨ib, -, hib_eq⟩ := Finset.mem_image.mp hb_memT
  have hbk : b < k := hib_eq ▸ ib.isLt
  let σ_fun : Fin (k + 1) → Fin (k + 1) := fun t ↦
    if ht : a ≤ t.val ∧ t.val ≤ b + 1 then ⟨a + b + 1 - t.val, by omega⟩ else t
  have hσ_inv : Involutive σ_fun := fun t ↦ by
    dsimp only [σ_fun]
    split_ifs with h1 h2
    · exact Fin.ext (by dsimp; omega)
    · exfalso; exact h2 ⟨by dsimp; omega, by dsimp; omega⟩
    · rfl
  let σ : Fin (k + 1) ≃ Fin (k + 1) := hσ_inv.toPerm
  let τ_fun : Fin k → Fin k := fun i ↦
    if hi : a ≤ i.val ∧ i.val ≤ b then ⟨a + b - i.val, by omega⟩ else i
  have hτ_inv : Involutive τ_fun := fun i ↦ by
    dsimp only [τ_fun]
    split_ifs with h1 h2
    · exact Fin.ext (by dsimp; omega)
    · exfalso; exact h2 ⟨by dsimp; omega, by dsimp; omega⟩
    · rfl
  let swap : (Fin (k + 1) ↪ V) ≃ (Fin (k + 1) ↪ V) :=
    { toFun := fun f ↦ σ.toEmbedding.trans f
      invFun := fun f ↦ σ.toEmbedding.trans f
      left_inv := fun f ↦ by ext t; simp [σ, hσ_inv _]
      right_inv := fun f ↦ by ext t; simp [σ, hσ_inv _] }
  have hτ_mem : ∀ i : Fin k, i ∈ S → τ_fun i ∈ S := fun i hi ↦ by
    dsimp only [τ_fun]
    split_ifs with hIcc
    · have hmem : a + b - i.val ∈ T := hmemT _ (by omega) (by omega)
      obtain ⟨j, hjS, hjval⟩ := Finset.mem_image.mp hmem
      rwa [show (⟨a + b - i.val, by omega⟩ : Fin k) = j from Fin.ext hjval.symm]
    · exact hi
  have hterm : ∀ (f : Fin (k + 1) ↪ V) (i : Fin k), i ∈ S →
      ε (swap f i.castSucc) (swap f i.succ) =
        (if a ≤ i.val ∧ i.val ≤ b then -1 else 1) *
          ε (f (τ_fun i).castSucc) (f (τ_fun i).succ) := fun f i hiS ↦ by
    have hiT : i.val ∈ T := Finset.mem_image.mpr ⟨i, hiS, rfl⟩
    by_cases hIcc : a ≤ i.val ∧ i.val ≤ b
    · have h1 : σ i.castSucc = (τ_fun i).succ := by
        apply Fin.ext
        change (σ_fun i.castSucc).val = ((τ_fun i).succ).val
        have hlt1 : a ≤ i.castSucc.val ∧ i.castSucc.val ≤ b + 1 :=
          ⟨hIcc.1, by simp; omega⟩
        dsimp only [σ_fun, τ_fun]
        split_ifs
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have h2 : σ i.succ = (τ_fun i).castSucc := by
        apply Fin.ext
        change (σ_fun i.succ).val = ((τ_fun i).castSucc).val
        have hlt2 : a ≤ i.succ.val ∧ i.succ.val ≤ b + 1 :=
          ⟨by simp; omega, by simp; omega⟩
        dsimp only [σ_fun, τ_fun]
        split_ifs
        simp only [Fin.val_succ, Fin.val_castSucc]; omega
      have hite : (if a ≤ i.val ∧ i.val ≤ b then (-1 : ℤ) else 1) = -1 := by simp [hIcc]
      rw [hite]
      change ε (f (σ i.castSucc)) (f (σ i.succ)) =
        (-1) * ε (f (τ_fun i).castSucc) (f (τ_fun i).succ)
      rw [h1, h2, heps_symm]; ring
    · have hsep : i.val + 1 < a ∨ b + 1 < i.val := by
        rcases lt_or_ge i.val a with hlt | hge
        · have ha_pos : 0 < a := by omega
          have hne : i.val + 1 ≠ a := fun hEq ↦
            ha_notT ha_pos (by rwa [show a - 1 = i.val by omega])
          exact .inl (by omega)
        · have hgt : b < i.val := by omega
          have hne : i.val ≠ b + 1 := fun hEq ↦ hb_notT (hEq ▸ hiT)
          exact .inr (by omega)
      have h1 : σ i.castSucc = i.castSucc := by
        change σ_fun i.castSucc = i.castSucc
        dsimp only [σ_fun]
        split_ifs with h
        · exfalso; rcases hsep with hlt | hgt <;> simp at h <;> omega
        · rfl
      have h2 : σ i.succ = i.succ := by
        change σ_fun i.succ = i.succ
        dsimp only [σ_fun]
        split_ifs with h
        · exfalso; rcases hsep with hlt | hgt <;> simp at h <;> omega
        · rfl
      have hτi : τ_fun i = i := by simp [τ_fun, hIcc]
      have hite : (if a ≤ i.val ∧ i.val ≤ b then (-1 : ℤ) else 1) = 1 := by simp [hIcc]
      rw [hite, one_mul, hτi]
      change ε (f (σ i.castSucc)) (f (σ i.succ)) = _
      rw [h1, h2]
  have hprod : ∀ f : Fin (k + 1) ↪ V,
      ∏ i ∈ S, ε (swap f i.castSucc) (swap f i.succ) =
        - ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := fun f ↦ by
    have hreidx : ∏ i ∈ S, ε (f (τ_fun i).castSucc) (f (τ_fun i).succ) =
        ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := by
      refine Finset.prod_bij (fun i _ ↦ τ_fun i) hτ_mem (fun i₁ _ i₂ _ hEq ↦ by
        have := congrArg τ_fun hEq; rwa [hτ_inv, hτ_inv] at this)
        (fun j hj ↦ ⟨τ_fun j, hτ_mem j hj, hτ_inv j⟩) (fun _ _ ↦ rfl)
    have hsigns : ∏ i ∈ S, (if a ≤ i.val ∧ i.val ≤ b then (-1 : ℤ) else 1) = -1 := by
      let emb : ↥(Finset.Icc a b) ↪ Fin k :=
        ⟨fun x ↦ ⟨x.1, by have := (Finset.mem_Icc.mp x.2).2; omega⟩,
          fun x y h ↦ Subtype.ext (Fin.mk.inj h)⟩
      have hfilt : S.filter (fun i : Fin k ↦ a ≤ i.val ∧ i.val ≤ b) =
          (Finset.Icc a b).attach.map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_attach,
          true_and, Subtype.exists, Finset.mem_Icc]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨i.val, ⟨h1, h2⟩, Fin.ext rfl⟩
        · rintro ⟨x, ⟨hx1, hx2⟩, hEq⟩
          have hxT : x ∈ T := hmemT x hx1 hx2
          obtain ⟨j, hjS, hjval⟩ := Finset.mem_image.mp hxT
          have hval : i.val = x := (congrArg Fin.val hEq).symm
          have hij : i = j := Fin.ext (hval.trans hjval.symm)
          exact ⟨hij ▸ hjS, hval ▸ hx1, hval ▸ hx2⟩
      have hcard_filt : (S.filter (fun i : Fin k ↦ a ≤ i.val ∧ i.val ≤ b)).card = b - a + 1 := by
        rw [hfilt, Finset.card_map, Finset.card_attach, Nat.card_Icc]; omega
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, hcard_filt]
      exact hlen_odd.neg_one_pow
    calc
      ∏ i ∈ S, ε (swap f i.castSucc) (swap f i.succ)
          = ∏ i ∈ S, (if a ≤ i.val ∧ i.val ≤ b then (-1 : ℤ) else 1) *
              ε (f (τ_fun i).castSucc) (f (τ_fun i).succ) := Finset.prod_congr rfl (hterm f)
      _ = (∏ i ∈ S, if a ≤ i.val ∧ i.val ≤ b then (-1 : ℤ) else 1) *
            ∏ i ∈ S, ε (f (τ_fun i).castSucc) (f (τ_fun i).succ) := Finset.prod_mul_distrib
      _ = (-1) * ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := by rw [hsigns, hreidx]
      _ = - ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := by ring
  let totalSum : ℤ := ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ)
  have hsum_neg : totalSum = - totalSum := by
    calc
      totalSum = ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (swap f i.castSucc) (swap f i.succ) :=
        (Fintype.sum_equiv swap _ _ fun _ ↦ rfl).symm
      _ = ∑ f : Fin (k + 1) ↪ V, - ∏ i ∈ S, ε (f i.castSucc) (f i.succ) :=
        Finset.sum_congr rfl fun f _ ↦ hprod f
      _ = - ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ) :=
        Finset.sum_neg_distrib (s := Finset.univ)
          (f := fun f : Fin (k + 1) ↪ V ↦ ∏ i ∈ S, ε (f i.castSucc) (f i.succ))
  change totalSum = 0
  omega

private lemma sum_prod_one_add_mul_eps [Fintype V] {E : Digraph V} (hE : E.IsTournament)
    {k : ℕ} (dirs : Fin k → Bool) :
    let εE : V → V → ℤ := by
      classical exact fun u v ↦ if E.Adj u v then 1 else if E.Adj v u then -1 else 0
    let δ : Fin k → ℤ := fun i ↦ if dirs i then 1 else -1
    ∑ f : Fin (k + 1) ↪ V, ∏ i : Fin k, (1 + δ i * εE (f i.castSucc) (f i.succ)) =
      (2 : ℤ) ^ k * (Nat.card ((orientedPath k dirs).Copy E) : ℤ) := by
  classical
  intro εE δ
  have hfactor : ∀ (f : Fin (k + 1) ↪ V) (i : Fin k),
      1 + δ i * εE (f i.castSucc) (f i.succ) = if stepAdj E dirs f i then 2 else 0 := by
    intro f i
    have hne : f i.castSucc ≠ f i.succ := f.injective.ne (Fin.castSucc_lt_succ (i := i)).ne
    dsimp only [δ, εE, stepAdj]
    by_cases hd : dirs i = true
    · by_cases hadj : E.Adj (f i.castSucc) (f i.succ)
      · simp [hd, hadj]
      · have hrev : E.Adj (f i.succ) (f i.castSucc) := (hE.adj_iff_not_adj hne.symm).mpr hadj
        simp [hd, hadj, hrev]
    · by_cases hadj : E.Adj (f i.castSucc) (f i.succ)
      · have hnrev : ¬ E.Adj (f i.succ) (f i.castSucc) := hE.isOriented.not_adj_symm hadj
        simp [hd, hadj, hnrev]
      · have hrev : E.Adj (f i.succ) (f i.castSucc) := (hE.adj_iff_not_adj hne.symm).mpr hadj
        simp [hd, hadj, hrev]
  have hprod : ∀ f : Fin (k + 1) ↪ V,
      ∏ i : Fin k, (1 + δ i * εE (f i.castSucc) (f i.succ)) =
        if ∀ i : Fin k, stepAdj E dirs f i then (2 : ℤ) ^ k else 0 := fun f ↦ by
    simp_rw [hfactor f]
    split_ifs with hall
    · calc
        ∏ i : Fin k, (if stepAdj E dirs f i then (2 : ℤ) else 0)
            = ∏ _i : Fin k, (2 : ℤ) := Finset.prod_congr rfl fun i _ ↦ by simp [hall i]
        _ = (2 : ℤ) ^ k := by simp
    · push Not at hall
      obtain ⟨i₀, hi₀⟩ := hall
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
  have hcard :
      (Nat.card ((orientedPath k dirs).Copy E) : ℤ) =
        ((Finset.univ.filter fun f : Fin (k + 1) ↪ V ↦
          ∀ i : Fin k, stepAdj E dirs f i).card : ℤ) := by
    rw [Nat.card_congr (copyEquivSubtype E k dirs), Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  simp_rw [hprod, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
    nsmul_eq_mul, hcard, mul_comm]

/-- **El Sahili–Ghazo Hanna path-reversal symmetry**: in any finite tournament `D`, every
oriented path `orientedPath k dirs` has the exact same number of copies in `D` as in `D.reverse`.
-/
theorem IsTournament.natCard_copy_orientedPath_eq_reverse [Finite V] {D : Digraph V}
    (hD : D.IsTournament) (k : ℕ) (dirs : Fin k → Bool) :
    Nat.card ((orientedPath k dirs).Copy D) =
      Nat.card ((orientedPath k dirs).Copy D.reverse) := by
  cases nonempty_fintype V
  classical
  let ε : V → V → ℤ := fun u v ↦ if D.Adj u v then 1 else if D.Adj v u then -1 else 0
  let δ : Fin k → ℤ := fun i ↦ if dirs i then 1 else -1
  have heps_rev : ∀ (u v : V) [Decidable (D.reverse.Adj u v)] [Decidable (D.reverse.Adj v u)],
      (if D.reverse.Adj u v then (1 : ℤ) else if D.reverse.Adj v u then -1 else 0) = - ε u v :=
    fun u v _ _ ↦ by
      dsimp only [ε]
      by_cases huv : u = v
      · subst huv; simp [reverse_adj, hD.isLoopless.not_adj_self u]
      · by_cases hadj : D.Adj u v
        · simp [reverse_adj, hadj, hD.isOriented.not_adj_symm hadj]
        · simp [reverse_adj, hadj, (hD.adj_iff_not_adj (Ne.symm huv)).mpr hadj]
  have hsum_fwd := sum_prod_one_add_mul_eps hD dirs
  have hsum_rev_aux := sum_prod_one_add_mul_eps (isTournament_reverse_iff.mpr hD) dirs
  have hsum_rev :
      ∑ f : Fin (k + 1) ↪ V, ∏ i : Fin k, (1 + (-δ i) * ε (f i.castSucc) (f i.succ)) =
        (2 : ℤ) ^ k * (Nat.card ((orientedPath k dirs).Copy D.reverse) : ℤ) := by
    convert hsum_rev_aux using 2 with f
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    dsimp only
    rw [heps_rev]; ring
  have hexpand : ∀ (σ : Fin k → ℤ),
      ∑ f : Fin (k + 1) ↪ V, ∏ i : Fin k, (1 + σ i * ε (f i.castSucc) (f i.succ)) =
        ∑ S : Finset (Fin k), (∏ i ∈ S, σ i) *
          ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := fun σ ↦ by
    calc
      ∑ f : Fin (k + 1) ↪ V, ∏ i : Fin k, (1 + σ i * ε (f i.castSucc) (f i.succ))
          = ∑ f : Fin (k + 1) ↪ V, ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
              ∏ i ∈ S, (σ i * ε (f i.castSucc) (f i.succ)) := by
            refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_one_add Finset.univ
      _ = ∑ S : Finset (Fin k), ∑ f : Fin (k + 1) ↪ V,
            (∏ i ∈ S, σ i) * (∏ i ∈ S, ε (f i.castSucc) (f i.succ)) := by
          rw [Finset.powerset_univ, Finset.sum_comm]
          refine Finset.sum_congr rfl fun S _ ↦ Finset.sum_congr rfl fun f _ ↦ ?_
          exact Finset.prod_mul_distrib
      _ = ∑ S : Finset (Fin k), (∏ i ∈ S, σ i) *
            ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := by
          refine Finset.sum_congr rfl fun S _ ↦ (Finset.mul_sum _ _ _).symm
  have hdiff :
      (2 : ℤ) ^ k * ((Nat.card ((orientedPath k dirs).Copy D) : ℤ) -
          (Nat.card ((orientedPath k dirs).Copy D.reverse) : ℤ)) =
        ∑ S : Finset (Fin k), (1 - (-1 : ℤ) ^ S.card) * (∏ i ∈ S, δ i) *
          ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ) := by
    rw [mul_sub, ← hsum_fwd, ← hsum_rev, hexpand δ, hexpand (fun i ↦ -δ i),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hneg : ∏ i ∈ S, (-δ i) = (-1 : ℤ) ^ S.card * ∏ i ∈ S, δ i := by
      calc
        ∏ i ∈ S, (-δ i) = ∏ i ∈ S, (-1 : ℤ) * δ i := Finset.prod_congr rfl fun _ _ ↦ by ring
        _ = (∏ _i ∈ S, (-1 : ℤ)) * ∏ i ∈ S, δ i := Finset.prod_mul_distrib
        _ = (-1 : ℤ) ^ S.card * ∏ i ∈ S, δ i := by rw [Finset.prod_const]
    rw [hneg]; ring
  have hzero :
      (∑ S : Finset (Fin k), (1 - (-1 : ℤ) ^ S.card) * (∏ i ∈ S, δ i) *
        ∑ f : Fin (k + 1) ↪ V, ∏ i ∈ S, ε (f i.castSucc) (f i.succ)) = 0 := by
    refine Finset.sum_eq_zero fun S _ ↦ ?_
    rcases Nat.even_or_odd S.card with heven | hodd
    · rw [heven.neg_one_pow, sub_self, zero_mul, zero_mul]
    · rw [sum_prod_eps_eq_zero_of_odd_card hD hodd, mul_zero]
  rw [hzero] at hdiff
  have hpow_ne : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hsub_zero :
      (Nat.card ((orientedPath k dirs).Copy D) : ℤ) -
        (Nat.card ((orientedPath k dirs).Copy D.reverse) : ℤ) = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hpow_ne
  exact Int.ofNat.inj (sub_eq_zero.mp hsub_zero)

/-- In a finite tournament `D`, `orientedPath k dirs` embeds in `D.reverse` if and only if it
embeds in `D`. -/
theorem IsTournament.containsCopy_orientedPath_reverse_iff [Finite V] {D : Digraph V}
    (hD : D.IsTournament) {k : ℕ} (dirs : Fin k → Bool) :
    (orientedPath k dirs).ContainsCopy D.reverse ↔ (orientedPath k dirs).ContainsCopy D := by
  have hfin1 : Finite ((orientedPath k dirs).Copy D) :=
    Finite.of_injective (fun f : (orientedPath k dirs).Copy D ↦ (f : Fin (k + 1) → V))
      DFunLike.coe_injective
  have hfin2 : Finite ((orientedPath k dirs).Copy D.reverse) :=
    Finite.of_injective (fun f : (orientedPath k dirs).Copy D.reverse ↦ (f : Fin (k + 1) → V))
      DFunLike.coe_injective
  have hpos1 : 0 < Nat.card ((orientedPath k dirs).Copy D) ↔
      Nonempty ((orientedPath k dirs).Copy D) := by
    rw [Nat.card_pos_iff]; exact and_iff_left hfin1
  have hpos2 : 0 < Nat.card ((orientedPath k dirs).Copy D.reverse) ↔
      Nonempty ((orientedPath k dirs).Copy D.reverse) := by
    rw [Nat.card_pos_iff]; exact and_iff_left hfin2
  rw [containsCopy_iff, containsCopy_iff, ← hpos2, ← hpos1,
    hD.natCard_copy_orientedPath_eq_reverse k dirs]

/-- **Path-reversal invariance for arbitrary oriented paths**: in any finite tournament `D`, every
finite oriented path `P` embeds in `D.reverse` if and only if it embeds in `D`. -/
theorem IsTournament.containsCopy_isOrientedPath_reverse_iff {U V : Type*} [Fintype U] [Finite V]
    {P : Digraph U} (hP : P.IsOrientedPath) {D : Digraph V} (hD : D.IsTournament) :
    P.ContainsCopy D.reverse ↔ P.ContainsCopy D := by
  by_cases h0 : Fintype.card U = 0
  · have hempty : IsEmpty U := Fintype.card_eq_zero_iff.mp h0
    have hcopy : ∀ (E : Digraph V), P.ContainsCopy E := fun E ↦
      ⟨⟨⟨isEmptyElim, fun {u} _ ↦ isEmptyElim u⟩, fun u ↦ isEmptyElim u⟩⟩
    exact ⟨fun _ ↦ hcopy D, fun _ ↦ hcopy D.reverse⟩
  · obtain ⟨dirs, ⟨φ⟩⟩ := hP.exists_iso_orientedPath (Nat.pos_of_ne_zero h0)
    rw [φ.containsCopy_iff_left, φ.containsCopy_iff_left]
    exact hD.containsCopy_orientedPath_reverse_iff dirs

end PathReversalSymmetry

end Digraph
