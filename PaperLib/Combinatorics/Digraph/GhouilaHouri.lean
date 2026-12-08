module

public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander

import PaperLib.Combinatorics.Digraph.DirectedPathCycle

/-!
# Ghouila-Houri's Theorem and Directed Hamilton Paths

Ghouila-Houri's theorem and its directed Hamilton path corollary under standard Lean axioms via
the
Bondy–Thomassen longest-cycle and minimal-bypass argument:

1. **Ghouila-Houri's theorem**: every loopless strongly connected finite digraph `D` on
   `2 ≤ Fintype.card V` vertices with `Fintype.card V ≤ D.minTotalDegree` (or pointwise
   `Fintype.card V ≤ D.totalDegree v`) contains a directed Hamilton cycle.
2. **Directed Hamilton path corollary**: every loopless finite digraph `D` on `2 ≤ Fintype.card V`
   vertices with `Fintype.card V - 1 ≤ D.minTotalDegree` (or pointwise
   `Fintype.card V - 1 ≤ D.totalDegree v`) contains a directed Hamilton path, proved by adjoining a
   universal apex `none : Option V` and applying Ghouila-Houri's theorem.
3. **Non-vacuity and sharpness witnesses**: positive witnesses on `directedCycle 3` and
   `(⊤ : Digraph (Fin 4)).loopless`, and negative sharpness witnesses on `Fin 3` and `Fin 4`.

## Main declarations

- `Digraph.hasDirectedHamiltonCycle_of_isStronglyConnected_minTotalDegree`
- `Digraph.hasDirectedHamiltonCycle_of_isStronglyConnected_totalDegree`
- `Digraph.hasDirectedHamiltonPath_of_minTotalDegree`
- `Digraph.hasDirectedHamiltonPath_of_totalDegree`
- `Digraph.hasDirectedHamiltonCycle_directedCycle_fin3`,
  `Digraph.hasDirectedHamiltonCycle_top_loopless_gh_fin4`
- `Digraph.not_hasDirectedHamiltonCycle_two_cliques_bridge_fin4`,
  `Digraph.not_hasDirectedHamiltonCycle_completeBipartite_fin3`,
  `Digraph.not_hasDirectedHamiltonPath_two_disjoint_cliques_fin4`
-/

@[expose] public section

open Finset Function Relation

namespace Digraph

section Helpers

private lemma list_take_drop_split {α : Type*} {L : List α} {w : α} (hw : w ∈ L) :
    ∃ A B : List α, L = A ++ w :: B ∧ w ∉ A := by
  classical
  induction L with
  | nil => simp at hw
  | cons a t ih =>
    if haw : a = w then exact haw ▸ ⟨[], t, rfl, by simp⟩
    else
      obtain ⟨A, B, hEq, hwA⟩ := ih ((List.mem_cons.mp hw).resolve_left (Ne.symm haw))
      exact ⟨a :: A, B, by rw [hEq]; rfl, by simp [Ne.symm haw, hwA]⟩

private lemma prefix_pathFromTo {V : Type*} {D : Digraph V} {P A B : List V} {u v w : V}
    (hP : D.IsDirectedPathFromTo P u v) (hEq : P = A ++ w :: B) :
    D.IsDirectedPathFromTo (A ++ [w]) u w := by
  have hsub : List.Sublist (A ++ [w]) P := by
    rw [hEq]; exact (List.Sublist.refl A).append (List.Sublist.cons_cons w (List.nil_sublist B))
  have hpref : A ++ [w] <+: P := ⟨B, by rw [hEq]; simp [List.append_assoc]⟩
  have hhead : (A ++ [w]).head? = some u := by
    cases A <;> { have h := hP.2.1; rw [hEq] at h; simpa using h }
  exact ⟨⟨by simp, hP.1.nodup.sublist hsub, hP.1.isChain.prefix hpref⟩, hhead, List.getLast?_concat⟩

private lemma suffix_pathFromTo {V : Type*} {D : Digraph V} {P A B : List V} {u v w : V}
    (hP : D.IsDirectedPathFromTo P u v) (hEq : P = A ++ w :: B) :
    D.IsDirectedPathFromTo (w :: B) w v := by
  have hsuf : w :: B <:+ P := ⟨A, hEq.symm⟩
  refine ⟨⟨List.cons_ne_nil _ _, hP.1.nodup.sublist hsuf.sublist, hP.1.isChain.suffix hsuf⟩,
    rfl, ?_⟩
  have hlast := hP.2.2; rwa [hEq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast

private lemma pair_pathFromTo {V : Type*} {D : Digraph V} {u v : V} (hne : u ≠ v)
    (hadj : D.Adj u v) : D.IsDirectedPathFromTo [u, v] u v :=
  ⟨⟨by simp, List.nodup_cons.mpr ⟨by simp [hne], List.nodup_singleton _⟩,
    List.isChain_cons_cons.mpr ⟨hadj, List.isChain_singleton _⟩⟩, rfl, rfl⟩

private lemma exists_directedPath_of_reflTransGen {V : Type*} {D : Digraph V} {u v : V}
    (h : ReflTransGen D.Adj u v) : ∃ P : List V, D.IsDirectedPathFromTo P u v := by
  classical
  induction h with
  | refl => exact ⟨[u], ⟨isDirectedPath_singleton D u, rfl, rfl⟩⟩
  | @tail x y _ hxy ih =>
    obtain ⟨P, hP⟩ := ih
    if hy : y ∈ P then
      obtain ⟨A, B, hEq, _⟩ := list_take_drop_split hy; exact ⟨A ++ [y], prefix_pathFromTo hP hEq⟩
    else
      have hyx : x ≠ y := fun hEq ↦ hy (hEq ▸ List.mem_of_getLast? hP.2.2)
      exact ⟨P ++ [y], hP.append_tail (pair_pathFromTo hyx hxy) (by simp [hy])⟩

private lemma list_split_last {α : Type*} {L : List α} {a : α} (hne : L ≠ [])
    (hlast : L.getLast? = some a) : L = L.dropLast ++ [a] := by
  have h1 : L.getLast hne = a := by simpa [List.getLast?_eq_some_getLast hne] using hlast
  simpa [h1] using (List.dropLast_append_getLast hne).symm

private lemma exists_isDirectedCycle_of_isStronglyConnected {V : Type*} {D : Digraph V}
    (hnontriv : Nontrivial V) (hstrong : D.IsStronglyConnected) :
    ∃ C : List V, D.IsDirectedCycle C := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hnu : ({a} : Set V) ≠ Set.univ := fun h ↦
    hab.symm (by have : b ∈ ({a} : Set V) := h ▸ trivial; simpa using this)
  obtain ⟨u, hu, v, _, hadj⟩ := hstrong.exists_adj_mem_notMem ⟨a, rfl⟩ hnu
  rw [Set.mem_singleton_iff] at hu; subst hu
  obtain ⟨P, hP⟩ := exists_directedPath_of_reflTransGen (hstrong v u)
  have hl : P.getLast hP.1.ne_nil = u := by
    simpa [List.getLast?_eq_some_getLast hP.1.ne_nil] using hP.2.2
  have hh : P.head hP.1.ne_nil = v := by simpa [List.head?_eq_some_head hP.1.ne_nil] using hP.2.1
  exact ⟨P, hP.1.ne_nil, hP.1.nodup, hP.1.isChain, by rwa [hl, hh]⟩

private lemma exists_directedPath_from_set_aux {V : Type*} {D : Digraph V} (S : Set V) {v : V}
    (hv : v ∉ S) : ∀ P : List V, D.IsDirectedPath P → P.getLast? = some v → (∃ x ∈ P, x ∈ S) →
      ∃ u ∈ S, ∃ Q : List V, D.IsDirectedPathFromTo Q u v ∧ ∀ w ∈ Q.tail, w ∉ S
  | [], hP, _, _ => absurd rfl hP.ne_nil
  | [a], _, hlast, ⟨x, hx, hxS⟩ =>
    (hv ((by simpa using hlast : a = v) ▸ (by simpa using hx : x = a) ▸ hxS)).elim
  | a :: b :: t, hP, hlast, ⟨x, hx, hxS⟩ => by
    classical
    if hex : ∃ y ∈ b :: t, y ∈ S then
      exact exists_directedPath_from_set_aux S hv (b :: t)
        ⟨List.cons_ne_nil _ _, hP.nodup.of_cons, (List.isChain_cons_cons.mp hP.isChain).2⟩
        (by simpa [List.getLast?_cons_cons] using hlast) hex
    else
      exact ⟨a, (List.mem_cons.mp hx).elim (fun h ↦ h ▸ hxS) fun h ↦ (hex ⟨x, h, hxS⟩).elim,
        a :: b :: t, ⟨hP, rfl, hlast⟩, fun w hw hwS ↦ hex ⟨w, hw, hwS⟩⟩

private lemma exists_directedPath_from_set_of_reflTransGen {V : Type*} {D : Digraph V}
    (S : Set V) {u₀ v : V} (hu₀ : u₀ ∈ S) (hv : v ∉ S) (h : ReflTransGen D.Adj u₀ v) :
    ∃ u ∈ S, ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ ∀ w ∈ P.tail, w ∉ S := by
  obtain ⟨P, hP⟩ := exists_directedPath_of_reflTransGen h
  exact exists_directedPath_from_set_aux S hv P hP.1 hP.2.2 ⟨u₀, List.mem_of_head? hP.2.1, hu₀⟩

private lemma exists_directedPath_to_set_of_reflTransGen {V : Type*} {D : Digraph V}
    (S : Set V) {u v₀ : V} (hu : u ∉ S) (hv₀ : v₀ ∈ S) (h : ReflTransGen D.Adj u v₀) :
    ∃ v ∈ S, ∃ P : List V, D.IsDirectedPathFromTo P u v ∧ ∀ w ∈ P.dropLast, w ∉ S := by
  obtain ⟨v, hvS, Q, hQ, hQt⟩ :=
    exists_directedPath_from_set_of_reflTransGen S hv₀ hu (reflTransGen_reverse_iff.mpr h)
  refine ⟨v, hvS, Q.reverse, ⟨⟨by simp [hQ.1.ne_nil], List.nodup_reverse.mpr hQ.1.nodup,
    List.isChain_reverse.mpr (hQ.1.isChain.imp fun _ _ hadj ↦ reverse_adj.mp hadj)⟩,
    by rw [List.head?_reverse, hQ.2.2], by rw [List.getLast?_reverse, hQ.2.1]⟩, fun w hw ↦ ?_⟩
  rw [List.dropLast_reverse, List.mem_reverse] at hw; exact hQt w hw

private def degOn {V : Type*} (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (v : V) : ℕ :=
  #{w ∈ S | D.Adj w v} + #{w ∈ S | D.Adj v w}

private lemma degOn_le_of_imp {V : Type*} {D : Digraph V} [DecidableRel D.Adj] {S T : Finset V}
    {v : V} (h : ∀ w ∈ S, (D.Adj w v → w ∈ T) ∧ (D.Adj v w → w ∈ T)) :
    degOn D S v ≤ degOn D T v :=
  Nat.add_le_add (card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨(h _ (mem_filter.mp hw).1).1 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩)
    (card_le_card fun _ hw ↦ mem_filter.mpr
      ⟨(h _ (mem_filter.mp hw).1).2 (mem_filter.mp hw).2, (mem_filter.mp hw).2⟩)

private lemma degOn_union_disjoint {V : Type*} [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] {S T : Finset V} (h : Disjoint S T) (v : V) :
    degOn D (S ∪ T) v = degOn D S v + degOn D T v := by
  have hd : ∀ P : V → Prop, [DecidablePred P] → Disjoint (S.filter P) (T.filter P) :=
    fun _ _ ↦ h.mono_left (filter_subset _ _) |>.mono_right (filter_subset _ _)
  simp only [degOn, filter_union, card_union_of_disjoint (hd _)]; omega

private lemma totalDegree_eq_degOn_add_compl {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] (S : Finset V) (v : V) :
    D.totalDegree v = degOn D S v + degOn D (univ \ S) v := by
  have huniv : D.totalDegree v = degOn D univ v := by
    rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter, degOn, add_comm]
  rw [huniv, ← degOn_union_disjoint D disjoint_sdiff_self_right v,
    union_sdiff_of_subset (subset_univ S)]

private lemma degOn_le_two_mul_card_sub_one {V : Type*} {D : Digraph V}
    [DecidableRel D.Adj] (hloop : D.IsLoopless) {S : Finset V} {v : V} (hv : v ∈ S) :
    degOn D S v ≤ 2 * (#S - 1) := by
  classical
  have hs : ∀ P : V → Prop, [DecidablePred P] → ¬ P v → #(S.filter P) ≤ #S - 1 := fun P _ hPv ↦
    (card_le_card fun w hw ↦ mem_erase.mpr
      ⟨fun h : w = v ↦ hPv (h ▸ (mem_filter.mp hw).2), (mem_filter.mp hw).1⟩).trans_eq
      (card_erase_of_mem hv)
  have := hs (fun w ↦ D.Adj w v) (hloop v); have := hs (fun w ↦ D.Adj v w) (hloop v)
  rw [degOn]; omega

private lemma degree_into_cycle_le_of_not_insertable {V : Type*} [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] {C : List V} (hC : D.IsDirectedCycle C)
    (h2 : 2 ≤ C.length) {x : V}
    (hnoins : ∀ i : Fin C.length,
      ¬ (D.Adj C[i.val] x ∧ D.Adj x (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))))
    {M : ℕ} (hM1 : 1 ≤ M) (hML : M + 1 ≤ C.length)
    (hnoM : ∀ j : Fin C.length, 1 ≤ j.val → j.val ≤ M →
      ¬ D.Adj C[j.val] x ∧ ¬ D.Adj x C[j.val]) :
    degOn D C.toFinset x ≤ C.length - (M - 1) := by
  have hin_eq : #{i : Fin C.length | D.Adj C[i.val] x} = #{w ∈ C.toFinset | D.Adj w x} :=
    card_bij (fun i _ ↦ C[i.val])
      (fun i hi ↦ mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt),
        (mem_filter.mp hi).2⟩)
      (fun _ _ _ _ hEq ↦ Fin.ext ((List.Nodup.getElem_inj_iff hC.nodup).mp hEq))
      fun w hw ↦ by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp hw).1)
        exact ⟨⟨i, hi⟩, mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hw).2⟩, rfl⟩
  have hpred : ∀ j : Fin C.length,
      (((j.val + (C.length - 1)) % C.length) + 1) % C.length = j.val := fun j ↦ by
    rw [Nat.mod_add_mod, show j.val + (C.length - 1) + 1 = j.val + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hout_eq :
      #{i : Fin C.length | D.Adj x (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))} =
        #{w ∈ C.toFinset | D.Adj x w} :=
    card_bij (fun i _ ↦ C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))
      (fun i hi ↦ mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), (mem_filter.mp hi).2⟩)
      (fun i₁ _ i₂ _ hEq ↦ Fin.ext <| by
        have hm := (List.Nodup.getElem_inj_iff hC.nodup).mp hEq
        have h1 : (i₁.val + 1 + (C.length - 1)) % C.length =
            (i₂.val + 1 + (C.length - 1)) % C.length := by
          rw [← Nat.mod_add_mod, ← Nat.mod_add_mod (i₂.val + 1), hm]
        simpa only [show ∀ k < C.length, (k + 1 + (C.length - 1)) % C.length = k from fun k hk ↦ by
          rw [show k + 1 + (C.length - 1) = k + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt hk], i₁.isLt, i₂.isLt] using h1)
      fun w hw ↦ by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (mem_filter.mp hw).1)
        refine ⟨⟨(j + (C.length - 1)) % C.length, Nat.mod_lt _ (by omega)⟩,
          mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp only [hpred ⟨j, hj⟩]⟩
        simpa only [hpred ⟨j, hj⟩] using (mem_filter.mp hw).2
  let A_in := univ.filter fun i : Fin C.length ↦ D.Adj C[i.val] x
  let A_out := univ.filter fun i : Fin C.length ↦
    D.Adj x (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)))
  let B : Finset (Fin C.length) := univ.filter fun i ↦ 1 ≤ i.val ∧ i.val < M
  have hdisjA : Disjoint A_in A_out := disjoint_filter.mpr fun i _ h1 h2 ↦ hnoins i ⟨h1, h2⟩
  have hdisjB : Disjoint (A_in ∪ A_out) B := disjoint_left.mpr fun i hiAB hiB ↦ by
    obtain ⟨hi1, hiM⟩ := (mem_filter.mp hiB).2
    have hlt : i.val + 1 < C.length := by omega
    simp only [A_in, A_out, mem_union, mem_filter, mem_univ, true_and] at hiAB
    refine hiAB.elim (hnoM i hi1 (by omega)).1 fun h ↦ ?_
    simp only [Nat.mod_eq_of_lt hlt] at h
    exact (hnoM ⟨i.val + 1, hlt⟩ (by dsimp only; omega) (by dsimp only; omega)).2 h
  have hB_card : #B = M - 1 := by
    rw [← card_range (M - 1)]; symm
    exact card_bij (fun k hk ↦ ⟨k + 1, by have := mem_range.mp hk; omega⟩)
      (fun k hk ↦ mem_filter.mpr
        ⟨mem_univ _, by dsimp only; omega, by dsimp only; have := mem_range.mp hk; omega⟩)
      (fun _ _ _ _ h ↦ by have := Fin.mk.inj h; omega)
      fun i hi ↦ by
        obtain ⟨hi1, hiM⟩ := (mem_filter.mp hi).2
        exact ⟨i.val - 1, mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩
  have hcard_le : #(A_in ∪ A_out) + #B ≤ C.length := by
    rw [← card_union_of_disjoint hdisjB]; exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  rw [degOn, ← hin_eq, ← hout_eq]
  change #A_in + #A_out ≤ C.length - (M - 1); rw [← card_union_of_disjoint hdisjA]; omega

private lemma getElem_mem_pathInterior {V : Type*} {P C : List V} (hPnd : P.Nodup)
    (hpref : P <+: C) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j ≤ P.length - 2) :
    C[j]'(lt_of_lt_of_le (by omega) hpref.length_le) ∈ pathInterior P := by
  have hlen := hpref.length_le
  have hne : P ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨S, hS⟩ := hpref
  have hget : C[j]'(lt_of_lt_of_le (by omega) hlen) = P[j]'(by omega) := by
    have h1 : (P ++ S)[j]'(by rw [hS]; omega) = P[j]'(by omega) := List.getElem_append_left _
    rw [← h1]; congr 1; exact hS.symm
  rw [hget, mem_pathInterior_iff hPnd (List.head?_eq_some_head hne)
    (List.getLast?_eq_some_getLast hne)]
  refine ⟨List.getElem_mem (by omega), fun hEq ↦ ?_, fun hEq ↦ ?_⟩
  · have := (List.Nodup.getElem_inj_iff hPnd).mp
      (by simpa [List.head_eq_getElem_zero] using hEq : P[j]'(by omega) = P[0]'(by omega)); omega
  · have := (List.Nodup.getElem_inj_iff hPnd).mp
      (by simpa [List.getLast_eq_getElem] using hEq : P[j]'(by omega) = P[P.length - 1]'(by omega))
    omega

private lemma cycle_insert_at_pair_of_prefix {V : Type*} {D : Digraph V} {C : List V}
    (hC : D.IsDirectedCycle C) (h2 : 2 ≤ C.length) {x : V} (hxC : x ∉ C)
    (i : Fin C.length) (hax : D.Adj C[i.val] x)
    (hxb : D.Adj x (C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega))))
    {P : List V} (hPpref : P <+: C) (hP3 : 3 ≤ P.length)
    (hPx : ∀ w ∈ pathInterior P, ¬ D.Adj w x ∧ ¬ D.Adj x w) :
    ∃ C' : List V, D.IsDirectedCycle C' ∧ C'.length = C.length + 1 ∧ P <+: C' ∧
      (∀ w, w ∈ C' ↔ w ∈ C ∨ w = x) := by
  have hPC := hPpref.length_le; have hPnd := hC.nodup.sublist hPpref.sublist
  have hPi : P.length - 1 ≤ i.val := by
    by_contra hlt; have hi_lt : i.val + 1 < P.length := by omega
    if hi0 : i.val = 0 then
      simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le hi_lt hPC)] at hxb
      exact (hPx _ (getElem_mem_pathInterior hPnd hPpref (by omega) (by omega))).2 hxb
    else exact (hPx _ (getElem_mem_pathInterior hPnd hPpref (by omega) (by omega))).1 hax
  let A := C.take (i.val + 1); let B := C.drop (i.val + 1)
  have hAB : A ++ B = C := List.take_append_drop (i.val + 1) C
  have hAlen : A.length = i.val + 1 := by simp [A]
  have hBlen : B.length = C.length - (i.val + 1) := List.length_drop
  have hAne : A ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hAlast : A.getLast hAne = C[i.val] := by
    rw [List.getLast_eq_getElem, List.getElem_take]; congr 1; omega
  have hAhead : A.head hAne = C.head hC.ne_nil := by
    rw [List.head_eq_getElem_zero, List.head_eq_getElem_zero, List.getElem_take]
  have hP_pref_A : P <+: A := by
    obtain ⟨S, hS⟩ := hPpref
    have hPtake : A.take P.length = P := by
      simp only [A, List.take_take, Nat.min_eq_left (by omega : P.length ≤ i.val + 1), ← hS]; simp
    exact ⟨A.drop P.length, by nth_rw 1 [← hPtake]; exact List.take_append_drop P.length A⟩
  have hnd_AB : (A ++ B).Nodup := hAB.symm ▸ hC.nodup
  have hnd_AxB : (A ++ x :: B).Nodup := List.nodup_append.mpr ⟨hnd_AB.of_append_left,
    List.nodup_cons.mpr ⟨fun hxB ↦ hxC (hAB ▸ by simp [hxB]), hnd_AB.of_append_right⟩,
    fun w₁ hwA _ hwB hEq ↦ by
      subst hEq; exact (List.mem_cons.mp hwB).elim
        (fun hwx ↦ hxC (hAB ▸ List.mem_append_left B (hwx ▸ hwA)))
        fun hwB' ↦ (List.nodup_append.mp hnd_AB).2.2 w₁ hwA w₁ hwB' rfl⟩
  refine ⟨A ++ x :: B, ⟨by simp, hnd_AxB, ?_, ?_⟩, by simp [hAlen, B, List.length_drop]; omega,
    hP_pref_A.trans (List.prefix_append A (x :: B)),
    fun w ↦ by rw [← hAB]; simp only [List.mem_append, List.mem_cons]; tauto⟩
  · rw [List.isChain_append]
    refine ⟨hC.isChain.take (i.val + 1), ?_, fun u hu v hv ↦ ?_⟩
    · cases hB : B with
      | nil => exact List.isChain_singleton x
      | cons b bs =>
        have hi_lt : i.val + 1 < C.length := by have : 1 ≤ B.length := by rw [hB]; simp
                                                omega
        have hbi : b = C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) := by
          simp only [Nat.mod_eq_of_lt hi_lt]
          simpa [hB] using (by simp [B] : B[0]'(by rw [hB]; simp) = C[i.val + 1]'hi_lt)
        exact List.isChain_cons_cons.mpr
          ⟨hbi ▸ hxb, hB ▸ (List.isChain_append.mp (hAB.symm ▸ hC.isChain)).2.1⟩
    · rw [← (by simpa [List.getLast?_eq_some_getLast hAne, hAlast] using hu : C[i.val] = u),
        ← (by simpa using hv : x = v)]
      exact hax
  · cases hB : B with
    | nil =>
      have hi_eq : i.val + 1 = C.length := by have : B.length = 0 := by rw [hB]; simp
                                              omega
      rw [List.getLast_append_singleton, List.head_append_of_ne_nil hAne, hAhead,
        ← (by simp only [hi_eq, Nat.mod_self, List.head_eq_getElem_zero] :
          C[(i.val + 1) % C.length]'(Nat.mod_lt _ (by omega)) = C.head hC.ne_nil)]
      exact hxb
    | cons b bs =>
      have hBne : b :: bs ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast_append_of_ne_nil (by simp) (List.cons_ne_nil x _), List.getLast_cons hBne,
        List.head_append_of_ne_nil hAne, hAhead]
      have hBlast : (b :: bs).getLast hBne = C.getLast hC.ne_nil := by
        have := List.getLast_append_of_ne_nil (l := A) (by rw [← hB, hAB]; exact hC.ne_nil) hBne
        rw [← this]; congr 1; exact hB ▸ hAB
      rw [hBlast]; exact hC.adj_getLast_head

private def IsCycleBypass {V : Type*} (D : Digraph V) (C P : List V) (u v : V) : Prop :=
  u ∈ C ∧ v ∈ C ∧ u ≠ v ∧ D.IsDirectedPathFromTo P u v ∧ 3 ≤ P.length ∧
    ∀ w ∈ pathInterior P, w ∉ C

private lemma length_ge_three_of_interior_nonempty {V : Type*} {P : List V} {w : V}
    (hw : w ∈ pathInterior P) : 3 ≤ P.length := by
  rcases P with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩ <;> simp at hw ⊢

private lemma exists_bypass_of_paths_ne {V : Type*} {D : Digraph V} {C P₁ P₂ : List V}
    {u v y : V} (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v)
    (hP₁ : D.IsDirectedPathFromTo P₁ u y) (hP₁t : ∀ w ∈ P₁.tail, w ∉ C)
    (hP₂ : D.IsDirectedPathFromTo P₂ y v) (hP₂d : ∀ w ∈ P₂.dropLast, w ∉ C) :
    ∃ Q : List V, IsCycleBypass D C Q u v := by
  classical
  let S := P₁.filter fun z ↦ decide (z ∈ P₂)
  have hneS : S.toFinset.Nonempty := ⟨y, List.mem_toFinset.mpr <| List.mem_filter.mpr
    ⟨List.mem_of_getLast? hP₁.2.2, decide_eq_true (List.mem_of_head? hP₂.2.1)⟩⟩
  obtain ⟨w, hwS, hwmin⟩ := S.toFinset.exists_min_image (fun z ↦ P₁.idxOf z) hneS
  rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hwS; obtain ⟨hwP₁, hwP₂⟩ := hwS
  have hwu : w ≠ u := fun hEq ↦ by
    rw [hEq, list_split_last hP₂.1.ne_nil hP₂.2.2, List.mem_append, List.mem_singleton] at hwP₂
    exact hwP₂.elim (fun h ↦ hP₂d u h hu) huv
  have hw_notC : w ∉ C := by
    cases P₁ with
    | nil => exact absurd rfl hP₁.1.ne_nil
    | cons p₀ pt =>
      exact (List.mem_cons.mp hwP₁).elim
        (fun h ↦ (hwu (h.trans (by simpa using hP₁.2.1))).elim) (hP₁t w)
  obtain ⟨A, B, hP₁_eq, hwA⟩ := list_take_drop_split hwP₁
  obtain ⟨Q₁, Q₂, hP₂_eq, _⟩ := list_take_drop_split hwP₂
  have hA_sub := prefix_pathFromTo hP₁ hP₁_eq
  have hQ₂_sub := suffix_pathFromTo hP₂ hP₂_eq
  have hdisj : List.Disjoint (A ++ [w]) Q₂ := fun z hz1 hz2 ↦ by
    have hzP₂ : z ∈ P₂ := by rw [hP₂_eq]; simp [hz2]
    have hz_ne_w : z ≠ w := fun hzw ↦ (List.nodup_cons.mp hQ₂_sub.1.nodup).1 (hzw ▸ hz2)
    have hzA : z ∈ A := (List.mem_append.mp hz1).resolve_right fun h ↦ hz_ne_w (by simpa using h)
    have hle := hwmin z (List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨by rw [hP₁_eq]; simp [hzA], decide_eq_true hzP₂⟩))
    rw [hP₁_eq] at hle
    have h1 := (List.idxOf_append_of_mem hzA (l₂ := w :: B)).trans_lt
      (List.idxOf_lt_length_of_mem hzA)
    have h2 : (A ++ w :: B).idxOf w = A.length := by
      rw [List.idxOf_append_of_notMem hwA, List.idxOf_cons_self, add_zero]
    omega
  have hcomb := hA_sub.append_tail hQ₂_sub hdisj
  have hw_int : w ∈ pathInterior ((A ++ [w]) ++ Q₂) :=
    (mem_pathInterior_iff hcomb.1.nodup hcomb.2.1 hcomb.2.2).mpr
      ⟨by simp, hwu, fun hwv ↦ hw_notC (hwv ▸ hv)⟩
  refine ⟨(A ++ [w]) ++ Q₂, hu, hv, huv, hcomb, length_ge_three_of_interior_nonempty hw_int,
    fun z hz zC ↦ ?_⟩
  rcases (mem_pathInterior_iff hcomb.1.nodup hcomb.2.1 hcomb.2.2).mp hz with ⟨hzmem, hzu, hzv⟩
  rcases List.mem_append.mp hzmem with hzAw | hzQ₂
  · have hzP₁ : z ∈ P₁ := by rw [hP₁_eq]; rcases List.mem_append.mp hzAw with h | h <;> simp_all
    cases P₁ with
    | nil => exact absurd rfl hP₁.1.ne_nil
    | cons p₀ pt =>
      exact hP₁t z
        ((List.mem_cons.mp hzP₁).resolve_left ((by simpa using hP₁.2.1 : p₀ = u) ▸ hzu)) zC
  · have hzP₂ : z ∈ P₂ := by
      rw [hP₂_eq]; exact List.mem_append_right Q₁ (List.mem_cons_of_mem w hzQ₂)
    rw [list_split_last hP₂.1.ne_nil hP₂.2.2, List.mem_append, List.mem_singleton] at hzP₂
    exact hP₂d z (hzP₂.resolve_right hzv) zC

private lemma not_no_cycleBypass {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hstrong : D.IsStronglyConnected)
    (hdeg : ∀ v : V, Fintype.card V ≤ D.totalDegree v) {C : List V} (hC : D.IsDirectedCycle C)
    (hClt : C.length < Fintype.card V)
    (hnobypass : ∀ u v : V, ∀ P : List V, ¬ IsCycleBypass D C P u v) : False := by
  classical
  have hk2 := hC.two_le_length_of_isLoopless hloop
  have hCcard := List.toFinset_card_of_nodup hC.nodup
  have hUcard : #(univ \ C.toFinset) = Fintype.card V - C.length := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, hCcard]
  obtain ⟨c₀, hc₀⟩ := List.exists_mem_of_ne_nil C hC.ne_nil
  have hattach : ∀ y, y ∉ C → ∃ u ∈ C,
      (∃ P, D.IsDirectedPathFromTo P u y ∧ ∀ w ∈ P.tail, w ∉ C) ∧
      (∃ Q, D.IsDirectedPathFromTo Q y u ∧ ∀ w ∈ Q.dropLast, w ∉ C) := fun y hy ↦ by
    obtain ⟨u, huC, P, hP, hPt⟩ :=
      exists_directedPath_from_set_of_reflTransGen {z | z ∈ C} hc₀ hy (hstrong c₀ y)
    obtain ⟨v, hvC, Q, hQ, hQd⟩ :=
      exists_directedPath_to_set_of_reflTransGen {z | z ∈ C} hy hc₀ (hstrong y c₀)
    obtain rfl : u = v := by
      by_contra hne; obtain ⟨B, hB⟩ := exists_bypass_of_paths_ne huC hvC hne hP hPt hQ hQd
      exact hnobypass u v B hB
    exact ⟨u, huC, ⟨P, hP, hPt⟩, ⟨Q, hQ, hQd⟩⟩
  let att : {y : V // y ∉ C} → V := fun y ↦ (hattach y.1 y.2).choose
  have hatt_mem : ∀ y : {y : V // y ∉ C}, att y ∈ C := fun y ↦ (hattach y.1 y.2).choose_spec.1
  have hatt_in : ∀ (y : {y : V // y ∉ C}) {u : V}, u ∈ C → D.Adj u y.1 → u = att y :=
    fun y u hu hadj ↦ by
      obtain ⟨_, _, ⟨Q, hQ, hQd⟩⟩ := (hattach y.1 y.2).choose_spec
      by_contra hne; obtain ⟨B, hB⟩ := exists_bypass_of_paths_ne hu (hatt_mem y) hne
        (pair_pathFromTo (hloop.ne_of_adj hadj) hadj) (by simp [y.2]) hQ hQd
      exact hnobypass u (att y) B hB
  have hatt_out : ∀ (y : {y : V // y ∉ C}) {v : V}, v ∈ C → D.Adj y.1 v → v = att y :=
    fun y v hv hadj ↦ by
      obtain ⟨_, ⟨P, hP, hPt⟩, _⟩ := (hattach y.1 y.2).choose_spec
      by_contra hne; obtain ⟨B, hB⟩ := exists_bypass_of_paths_ne (hatt_mem y) hv (Ne.symm hne)
        hP hPt (pair_pathFromTo (hloop.ne_of_adj hadj) hadj) (by simp [y.2])
      exact hnobypass (att y) v B hB
  have hatt_adj : ∀ y z : {w : V // w ∉ C}, D.Adj y.1 z.1 → att y = att z := fun y z hadj ↦ by
    have hy_spec : att y ∈ C ∧
        (∃ P, D.IsDirectedPathFromTo P (att y) y.1 ∧ ∀ w ∈ P.tail, w ∉ C) ∧
        (∃ Q, D.IsDirectedPathFromTo Q y.1 (att y) ∧ ∀ w ∈ Q.dropLast, w ∉ C) :=
      (hattach y.1 y.2).choose_spec
    obtain ⟨_, ⟨P, hP, hPt⟩, _⟩ := hy_spec
    obtain ⟨_, _, ⟨Q, hQ, hQd⟩⟩ := (hattach z.1 z.2).choose_spec
    by_contra hne
    if hzP : z.1 ∈ P then
      obtain ⟨A, B, hEq, _⟩ := list_take_drop_split hzP
      have hAnil : A ≠ [] := fun hA ↦
        z.2 ((Option.some.inj (by simpa [hEq, hA] using hP.2.1)) ▸ hatt_mem y)
      have hPzt : ∀ w ∈ (A ++ [z.1]).tail, w ∉ C := fun w hw ↦ by
        cases A with
        | nil => exact (hAnil rfl).elim
        | cons a as =>
          apply hPt w; rw [hEq]
          simp only [List.cons_append, List.tail_cons, List.mem_append, List.mem_cons]
          exact (List.mem_append.mp hw).imp id fun h ↦ .inl (List.mem_singleton.mp h)
      obtain ⟨By, hBy⟩ := exists_bypass_of_paths_ne (hatt_mem y) (hatt_mem z) hne
        (prefix_pathFromTo hP hEq) hPzt hQ hQd
      exact hnobypass (att y) (att z) By hBy
    else
      have hPzt : ∀ w ∈ (P ++ [z.1]).tail, w ∉ C := by
        cases P with
        | nil => exact absurd rfl hP.1.ne_nil
        | cons p₀ pt =>
          exact fun w hw ↦
            (List.mem_append.mp hw).elim (hPt w) fun h ↦ (List.mem_singleton.mp h) ▸ z.2
      obtain ⟨By, hBy⟩ := exists_bypass_of_paths_ne (hatt_mem y) (hatt_mem z) hne
        (hP.append_tail (pair_pathFromTo (hloop.ne_of_adj hadj) hadj) (by simp [hzP])) hPzt hQ hQd
      exact hnobypass (att y) (att z) By hBy
  let rel : V → V → Prop := fun a b ↦ a ∉ C ∧ b ∉ C ∧ (D.Adj a b ∨ D.Adj b a)
  let compOf : V → Finset V := fun y ↦ (univ \ C.toFinset).filter fun z ↦ ReflTransGen rel y z
  have hmem_self : ∀ {y : V}, y ∉ C → y ∈ compOf y := fun {y} hy ↦
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, fun h ↦ hy (List.mem_toFinset.mp h)⟩, .refl⟩
  have hcomp_att : ∀ {y z : V} (hy : y ∉ C) (hz : z ∉ C),
      ReflTransGen rel y z → att ⟨y, hy⟩ = att ⟨z, hz⟩ := fun hy hz hr ↦ by
    induction hr with
    | refl => rfl
    | @tail a b _ hstep ih =>
      exact (ih hstep.1).trans <| hstep.2.2.elim (hatt_adj ⟨a, hstep.1⟩ ⟨b, hz⟩) fun h ↦
        (hatt_adj ⟨b, hz⟩ ⟨a, hstep.1⟩ h).symm
  have hdeg_comp : ∀ y : V, y ∉ C → D.totalDegree y ≤ 2 * #(compOf y) := fun y hy ↦ by
    rw [totalDegree_eq_degOn_add_compl D C.toFinset y]
    have hCdeg : degOn D C.toFinset y ≤ 2 :=
      (degOn_le_of_imp (T := {att ⟨y, hy⟩}) (v := y) fun w hw ↦
        ⟨fun h ↦ mem_singleton.mpr (hatt_in ⟨y, hy⟩ (List.mem_toFinset.mp hw) h),
         fun h ↦ mem_singleton.mpr (hatt_out ⟨y, hy⟩ (List.mem_toFinset.mp hw) h)⟩).trans <| by
        have h1 := card_filter_le ({att ⟨y, hy⟩} : Finset V) fun w ↦ D.Adj w y
        have h2 := card_filter_le ({att ⟨y, hy⟩} : Finset V) fun w ↦ D.Adj y w
        simp only [card_singleton] at h1 h2; rw [degOn]; omega
    have hUdeg : degOn D (univ \ C.toFinset) y ≤ 2 * (#(compOf y) - 1) :=
      (degOn_le_of_imp fun w hw ↦ by
        have hwC : w ∉ C := fun h ↦ (mem_sdiff.mp hw).2 (List.mem_toFinset.mpr h)
        exact ⟨fun h ↦ mem_filter.mpr ⟨hw, .single ⟨hy, hwC, .inr h⟩⟩,
          fun h ↦ mem_filter.mpr ⟨hw, .single ⟨hy, hwC, .inl h⟩⟩⟩).trans
        (degOn_le_two_mul_card_sub_one hloop (hmem_self hy))
    have : 1 ≤ #(compOf y) := card_pos.mpr ⟨y, hmem_self hy⟩; omega
  obtain ⟨y₀, hy₀U⟩ : (univ \ C.toFinset).Nonempty := card_pos.mp (by omega)
  have hy₀ : y₀ ∉ C := fun h ↦ (mem_sdiff.mp hy₀U).2 (List.mem_toFinset.mpr h)
  if hfull : compOf y₀ = univ \ C.toFinset then
    let u₀ := att ⟨y₀, hy₀⟩
    have hcard_er : #(C.toFinset.erase u₀) = C.length - 1 := by
      rw [card_erase_of_mem (List.mem_toFinset.mpr (hatt_mem ⟨y₀, hy₀⟩)), hCcard]
    obtain ⟨c, hc⟩ := card_pos.mp (by omega : 0 < #(C.toFinset.erase u₀))
    have hcC : c ∈ C := List.mem_toFinset.mp (mem_erase.mp hc).2
    have hnot_att : ∀ {z : V}, z ∈ univ \ C.toFinset →
        ∀ hzC : z ∉ C, c = att ⟨z, hzC⟩ → False := fun {z} hzU hzC hca ↦
      (mem_erase.mp hc).1 (hca.trans (hcomp_att hy₀ hzC (mem_filter.mp (hfull ▸ hzU)).2).symm)
    have hUc_zero : degOn D (univ \ C.toFinset) c = 0 := Nat.eq_zero_of_le_zero <|
      (degOn_le_of_imp (T := ∅) fun z hz ↦ by
        have hzC : z ∉ C := fun h ↦ (mem_sdiff.mp hz).2 (List.mem_toFinset.mpr h)
        exact ⟨fun h ↦ (hnot_att hz hzC (hatt_out _ hcC h)).elim,
          fun h ↦ (hnot_att hz hzC (hatt_in _ hcC h)).elim⟩).trans (by simp [degOn])
    have hc_deg : D.totalDegree c ≤ 2 * (C.length - 1) := by
      rw [totalDegree_eq_degOn_add_compl D C.toFinset c, hUc_zero, add_zero, ← hCcard]
      exact degOn_le_two_mul_card_sub_one hloop (List.mem_toFinset.mpr hcC)
    have hy₀_deg : D.totalDegree y₀ ≤ 2 * (Fintype.card V - C.length) := by
      have := hdeg_comp y₀ hy₀; rwa [hfull, hUcard] at this
    have := hdeg c; have := hdeg y₀; omega
  else
    obtain ⟨y₁, hy₁U, hy₁_not⟩ :=
      exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, hfull⟩)
    have hy₁ : y₁ ∉ C := fun h ↦ (mem_sdiff.mp hy₁U).2 (List.mem_toFinset.mpr h)
    have hsymm : ∀ {a b : V}, ReflTransGen rel a b → ReflTransGen rel b a := fun hr ↦ by
      induction hr with
      | refl => exact .refl
      | @tail _ _ _ hxy ih => exact (ReflTransGen.single ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩).trans ih
    have hdisj : Disjoint (compOf y₀) (compOf y₁) := disjoint_left.mpr fun z hz0 hz1 ↦
      hy₁_not (mem_filter.mpr ⟨hy₁U, (mem_filter.mp hz0).2.trans (hsymm (mem_filter.mp hz1).2)⟩)
    have hsum : #(compOf y₀) + #(compOf y₁) ≤ Fintype.card V - C.length := by
      rw [← card_union_of_disjoint hdisj, ← hUcard]
      exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
    have := (hdeg y₀).trans (hdeg_comp y₀ hy₀); have := (hdeg y₁).trans (hdeg_comp y₁ hy₁); omega

private lemma exists_prefix_segment_of_cycle {V : Type*} {C : List V} {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (huv : u ≠ v) :
    ∃ C₁ R S : List V, C ~r C₁ ∧ C₁ = R ++ S ∧ 2 ≤ R.length ∧
      R.head? = some u ∧ R.getLast? = some v := by
  obtain ⟨A, B, hEq, _⟩ := list_take_drop_split hu
  have hrot : C ~r (u :: B) ++ A := by
    rw [hEq]; simpa [List.cons_append] using (List.isRotated_append (l := A) (l' := u :: B))
  have hvBA : v ∈ B ++ A :=
    (List.mem_cons.mp (by simpa [List.cons_append] using hrot.mem_iff.mp hv)).resolve_left huv.symm
  obtain ⟨X, Y, hBA, _⟩ := list_take_drop_split hvBA
  refine ⟨(u :: B) ++ A, u :: X ++ [v], Y, hrot, ?_, by simp, rfl, List.getLast?_concat⟩
  simp [List.cons_append, hBA, List.append_assoc]

private lemma pathInterior_length {V : Type*} (P : List V) :
    (pathInterior P).length = P.length - 2 := by
  rw [pathInterior_def, List.length_dropLast, List.length_tail]; omega

private lemma no_adj_bypass_interior {V : Type*} {D : Digraph V} {C R P : List V} {u v x y : V}
    (hb : IsCycleBypass D C P u v) (hRnd : R.Nodup) (hRu : R.head? = some u)
    (hRv : R.getLast? = some v) (hxI : x ∈ pathInterior R) (hxC : x ∈ C)
    (hgap_l : ∀ Q, IsCycleBypass D C Q u x → False)
    (hgap_r : ∀ Q, IsCycleBypass D C Q x v → False)
    (hyP : y ∈ pathInterior P) : ¬ D.Adj x y ∧ ¬ D.Adj y x := by
  rcases hb with ⟨huC, hvC, _, hP, _, hPintC⟩
  have hx_memI := (mem_pathInterior_iff hRnd hRu hRv).mp hxI
  have hy_memP := (mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mp hyP
  have hxy_ne : x ≠ y := fun h ↦ hPintC y hyP (h ▸ hxC)
  obtain ⟨A, B, hP_eq, _⟩ := list_take_drop_split hy_memP.1
  have huA : u ∈ A := by
    cases A with
    | nil => exact (hy_memP.2.1 (Option.some.inj (by simpa [hP_eq] using hP.2.1))).elim
    | cons a as =>
      have : u = a := (Option.some.inj (by simpa [hP_eq] using hP.2.1)).symm; simp [this]
  have hv_yB : v ∈ y :: B := List.mem_of_getLast? (suffix_pathFromTo hP hP_eq).2.2
  have hnot_u_yB : ∀ {z}, z ∈ y :: B → z ≠ u := fun {z} hz hzu ↦
    (List.nodup_append.mp (hP_eq ▸ hP.1.nodup)).2.2 u huA z hz hzu.symm
  have hnot_v_Ay : ∀ {z}, z ∈ A ++ [y] → z ≠ v := fun {z} hz hzv ↦
    (List.mem_append.mp hz).elim
      (fun hzA ↦ (List.nodup_append.mp (hP_eq ▸ hP.1.nodup)).2.2 z hzA v hv_yB hzv)
      fun hzy ↦ hy_memP.2.2 ((List.mem_singleton.mp hzy).symm.trans hzv)
  refine ⟨fun hxy ↦ ?_, fun hyx ↦ ?_⟩
  · have hsuf := suffix_pathFromTo hP hP_eq
    have hdisj : List.Disjoint [x, y] B := fun z hz1 hzB ↦ by
      rcases List.mem_cons.mp hz1 with rfl | hzy
      · exact hPintC z ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
          ⟨by rw [hP_eq]; simp [hzB], hnot_u_yB (List.mem_cons_of_mem y hzB), hx_memI.2.2⟩) hxC
      · exact (List.nodup_cons.mp hsuf.1.nodup).1 (List.mem_singleton.mp hzy ▸ hzB)
    have hQ := (pair_pathFromTo hxy_ne hxy).append_tail hsuf hdisj
    have hy_int : y ∈ pathInterior (x :: y :: B) :=
      (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mpr ⟨by simp, hxy_ne.symm, hy_memP.2.2⟩
    refine hgap_r (x :: y :: B) ⟨hxC, hvC, hx_memI.2.2, hQ,
      length_ge_three_of_interior_nonempty hy_int, fun z hz ↦ ?_⟩
    rcases (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mp hz with ⟨hzmem, hzx, hzv⟩
    have hzYB := (List.mem_cons.mp hzmem).resolve_left hzx
    exact hPintC z ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
      ⟨by rw [hP_eq]; exact List.mem_append_right A hzYB, hnot_u_yB hzYB, hzv⟩)
  · have hpref := prefix_pathFromTo hP hP_eq
    have hdisj : List.Disjoint (A ++ [y]) [x] := fun z hz1 hzx ↦ by
      rw [List.mem_singleton] at hzx; subst hzx
      rcases List.mem_append.mp hz1 with hzA | hxy'
      · exact hPintC z ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
          ⟨by rw [hP_eq]; exact List.mem_append_left _ hzA, hx_memI.2.1, hx_memI.2.2⟩) hxC
      · exact hxy_ne (List.mem_singleton.mp hxy')
    have hQ := hpref.append_tail (pair_pathFromTo hxy_ne.symm hyx) hdisj
    have hy_int : y ∈ pathInterior ((A ++ [y]) ++ [x]) :=
      (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mpr ⟨by simp, hy_memP.2.1, hxy_ne.symm⟩
    refine hgap_l ((A ++ [y]) ++ [x]) ⟨huC, hxC, hx_memI.2.1.symm, hQ,
      length_ge_three_of_interior_nonempty hy_int, fun z hz ↦ ?_⟩
    rcases (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mp hz with ⟨hzmem, hzu, hzx⟩
    have hzAy := (List.mem_append.mp hzmem).resolve_right fun h ↦ hzx (List.mem_singleton.mp h)
    exact hPintC z ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
      ⟨by rw [hP_eq]; rcases List.mem_append.mp hzAy with h | h <;> simp_all,
        hzu, hnot_v_Ay hzAy⟩)

private lemma degOn_compl_sum_le_of_min_bypass {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hloop : D.IsLoopless) {C R P : List V} {u v x : V}
    (hC : D.IsDirectedCycle C) (hb : IsCycleBypass D C P u v) (hRnd : R.Nodup)
    (hRu : R.head? = some u) (hRv : R.getLast? = some v) (hxI : x ∈ pathInterior R) (hxC : x ∈ C)
    (hgap_l : ∀ Q, IsCycleBypass D C Q u x → False)
    (hgap_r : ∀ Q, IsCycleBypass D C Q x v → False)
    (hno_IP : ∀ y ∈ pathInterior P, ¬ D.Adj x y ∧ ¬ D.Adj y x) :
    degOn D (univ \ C.toFinset) x +
      degOn D (univ \ C.toFinset) (P[1]'(by have := hb.2.2.2.2.1; omega)) ≤
      2 * (Fintype.card V - C.length - 1) := by
  rcases hb with ⟨huC, hvC, _, hP, hP3, hPintC⟩
  let y₁ : V := P[1]'(by omega)
  have hy₁_Pint := getElem_mem_pathInterior hP.1.nodup (List.prefix_refl P) le_rfl (by omega)
  have hy₁_notC : y₁ ∉ C := hPintC y₁ hy₁_Pint
  have hP0_eq_u : P[0]'(by omega) = u := by
    simpa [List.head?_eq_some_head hP.1.ne_nil, List.head_eq_getElem_zero] using hP.2.1
  have hu_y₁ : D.Adj u y₁ := hP0_eq_u ▸ List.isChain_iff_getElem.mp hP.1.isChain 0 (by omega)
  have hxy₁_ne : x ≠ y₁ := fun h ↦ hy₁_notC (h ▸ hxC)
  have hx_memI := (mem_pathInterior_iff hRnd hRu hRv).mp hxI
  have hdeg_pair : ∀ z ∈ univ \ C.toFinset, z ≠ y₁ →
      (if D.Adj z x then 1 else 0) + (if D.Adj x z then 1 else 0) +
      (if D.Adj z y₁ then 1 else 0) + (if D.Adj y₁ z then 1 else 0) ≤ 2 := fun z hzU hzy₁ ↦ by
    have hz_notC : z ∉ C := fun h ↦ (mem_sdiff.mp hzU).2 (List.mem_toFinset.mpr h)
    if hzP : z ∈ pathInterior P then
      have hzx := hno_IP z hzP; simp only [hzx.1, hzx.2, ↓reduceIte, zero_add]; split_ifs <;> omega
    else
      have hbad1 : ¬ (D.Adj y₁ z ∧ D.Adj z x) := by
        rintro ⟨hyz, hzx⟩
        have hux := hx_memI.2.1.symm; have huz : u ≠ z := fun h ↦ hz_notC (h ▸ huC)
        have hQ : D.IsDirectedPathFromTo [u, y₁, z, x] u x :=
          ⟨⟨by simp, by simp [hloop.ne_of_adj hu_y₁, huz, hux, hzy₁.symm, hxy₁_ne.symm,
            hloop.ne_of_adj hzx], by simp [hu_y₁, hyz, hzx]⟩, rfl, rfl⟩
        exact hgap_l [u, y₁, z, x] ⟨huC, hxC, hux, hQ, by simp, fun w hw ↦ by
          simp only [pathInterior_def, List.tail_cons, List.dropLast_cons_of_ne_nil
            (List.cons_ne_nil _ _), List.dropLast_singleton, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          exact hw.elim (fun h ↦ h ▸ hy₁_notC) (fun h ↦ h ▸ hz_notC)⟩
      have hbad2 : ¬ (D.Adj x z ∧ D.Adj z y₁) := by
        rintro ⟨hxz, hzy⟩
        rcases hP_cases : P with _ | ⟨p₀, _ | ⟨p₁, ps⟩⟩
        · exact absurd hP_cases hP.1.ne_nil
        · simp [hP_cases] at hP3
        · have hp₀ : p₀ = u := Option.some.inj (by simpa [hP_cases] using hP.2.1)
          have hp₁ : p₁ = y₁ := by simp [y₁, hP_cases]
          have hsuf := suffix_pathFromTo hP (by simp [hP_cases, hp₀, hp₁] : P = [u] ++ y₁ :: ps)
          have hz_nt : z ∉ y₁ :: ps := fun hm ↦ if hzv : z = v then hz_notC (hzv ▸ hvC)
            else hzP ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
              ⟨by simp [hP_cases, hp₁, hm], fun hzu ↦ hz_notC (hzu ▸ huC), hzv⟩)
          have hx_nt : x ∉ y₁ :: ps := fun hm ↦ if hxv : x = v then hx_memI.2.2 hxv
            else hPintC x ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
              ⟨by simp [hP_cases, hp₁, hm], hx_memI.2.1, hxv⟩) hxC
          have hstep : D.IsDirectedPathFromTo [x, z, y₁] x y₁ :=
            ⟨⟨by simp, by simp [hloop.ne_of_adj hxz, hxy₁_ne, hzy₁], by simp [hxz, hzy]⟩, rfl, rfl⟩
          have hQ := hstep.append_tail hsuf fun w hw1 hw2 ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hw1
            rcases hw1 with rfl | rfl | rfl
            · exact hx_nt (List.mem_cons_of_mem y₁ hw2)
            · exact hz_nt (List.mem_cons_of_mem y₁ hw2)
            · exact (List.nodup_cons.mp hsuf.1.nodup).1 hw2
          have hz_int : z ∈ pathInterior ([x, z, y₁] ++ ps) :=
            (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mpr
              ⟨by simp, (hloop.ne_of_adj hxz).symm, fun hzv ↦ hz_notC (hzv ▸ hvC)⟩
          refine hgap_r ([x, z, y₁] ++ ps) ⟨hxC, hvC, hx_memI.2.2, hQ,
            length_ge_three_of_interior_nonempty hz_int, fun w hw ↦ ?_⟩
          rcases (mem_pathInterior_iff hQ.1.nodup hQ.2.1 hQ.2.2).mp hw with ⟨hwmem, hwx, hwv⟩
          simp only [List.tail_cons, List.cons_append, List.nil_append, List.mem_cons] at hwmem
          rcases hwmem with rfl | rfl | rfl | hwps
          · exact (hwx rfl).elim
          · exact hz_notC
          · exact hy₁_notC
          · exact hPintC w ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr
              ⟨hP_cases ▸ List.mem_cons_of_mem p₀ (List.mem_cons_of_mem p₁ hwps), fun hwu ↦
                (List.nodup_cons.mp (hP_cases ▸ hP.1.nodup)).1
                  (hp₀ ▸ hwu ▸ List.mem_cons_of_mem p₁ hwps), hwv⟩)
      have hc1 : (if D.Adj y₁ z then 1 else 0) + (if D.Adj z x then 1 else 0) ≤ 1 := by
        by_cases h4 : D.Adj y₁ z <;> by_cases h1 : D.Adj z x <;>
          [exact (hbad1 ⟨h4, h1⟩).elim; simp [h4, h1]; simp [h4, h1]; simp [h4, h1]]
      have hc2 : (if D.Adj x z then 1 else 0) + (if D.Adj z y₁ then 1 else 0) ≤ 1 := by
        by_cases h2 : D.Adj x z <;> by_cases h3 : D.Adj z y₁ <;>
          [exact (hbad2 ⟨h2, h3⟩).elim; simp [h2, h3]; simp [h2, h3]; simp [h2, h3]]
      omega
  have hy₁_memU : y₁ ∈ univ \ C.toFinset :=
    mem_sdiff.mpr ⟨mem_univ y₁, fun h ↦ hy₁_notC (List.mem_toFinset.mp h)⟩
  let U' : Finset V := (univ \ C.toFinset).erase y₁
  have hU'_card : #U' = Fintype.card V - C.length - 1 := by
    rw [card_erase_of_mem hy₁_memU, card_sdiff_of_subset (subset_univ _), card_univ,
      List.toFinset_card_of_nodup hC.nodup]
  have hxy₁_zero := hno_IP y₁ hy₁_Pint
  have hdeg_le_U' : degOn D (univ \ C.toFinset) x + degOn D (univ \ C.toFinset) y₁ ≤
      degOn D U' x + degOn D U' y₁ :=
    Nat.add_le_add
      (degOn_le_of_imp fun w hw ↦
        ⟨fun h ↦ mem_erase.mpr ⟨fun hEq ↦ hxy₁_zero.2 (hEq ▸ h), hw⟩,
         fun h ↦ mem_erase.mpr ⟨fun hEq ↦ hxy₁_zero.1 (hEq ▸ h), hw⟩⟩)
      (degOn_le_of_imp fun w hw ↦
        ⟨fun h ↦ mem_erase.mpr ⟨fun hEq ↦ hloop y₁ (hEq ▸ h), hw⟩,
         fun h ↦ mem_erase.mpr ⟨fun hEq ↦ hloop y₁ (hEq ▸ h), hw⟩⟩)
  refine hdeg_le_U'.trans ?_; rw [← hU'_card]; simp only [degOn, card_filter]
  calc
    (∑ z ∈ U', if D.Adj z x then 1 else 0) + (∑ z ∈ U', if D.Adj x z then 1 else 0) +
        ((∑ z ∈ U', if D.Adj z y₁ then 1 else 0) + (∑ z ∈ U', if D.Adj y₁ z then 1 else 0))
      = ∑ z ∈ U', ((if D.Adj z x then 1 else 0) + (if D.Adj x z then 1 else 0) +
          (if D.Adj z y₁ then 1 else 0) + (if D.Adj y₁ z then 1 else 0)) := by
        simp only [sum_add_distrib, add_assoc]
    _ ≤ ∑ _ ∈ U', 2 := sum_le_sum fun z hz ↦ hdeg_pair z (mem_erase.mp hz).2 (mem_erase.mp hz).1
    _ = 2 * #U' := by simp [Nat.mul_comm]

private lemma not_exists_cycleBypass_of_max_cycle {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hdeg : ∀ v : V, Fintype.card V ≤ D.totalDegree v)
    {C : List V} (hC : D.IsDirectedCycle C)
    (hCmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length)
    {u₀ v₀ : V} {P₀ : List V} (hb₀ : IsCycleBypass D C P₀ u₀ v₀) : False := by
  classical
  let ValidGap (m : ℕ) : Prop := ∃ u v P C₁ R S,
    IsCycleBypass D C P u v ∧ C ~r C₁ ∧ C₁ = R ++ S ∧
      R.head? = some u ∧ R.getLast? = some v ∧ R.length = m
  have hex_gap : ∃ m, ValidGap m := by
    obtain ⟨C₁, R, S, hrot, hRS, _, hRu, hRv⟩ :=
      exists_prefix_segment_of_cycle hb₀.1 hb₀.2.1 hb₀.2.2.1
    exact ⟨R.length, u₀, v₀, P₀, C₁, R, S, hb₀, hrot, hRS, hRu, hRv, rfl⟩
  obtain ⟨u, v, P, C₁, R, S, hb, hrot₁, hC₁eq, hRu, hRv, hRlen_eq⟩ := Nat.find_spec hex_gap
  rcases hb with ⟨huC, hvC, huv, hP, hP3, hPintC⟩
  have hmin_gap : ∀ {m}, ValidGap m → R.length ≤ m := fun h ↦ hRlen_eq ▸ Nat.find_min' hex_gap h
  have hC₁ := hC.of_isRotated hrot₁
  have hC₁len : C₁.length = C.length := hrot₁.perm.length_eq.symm
  have hRpref₁ : R <+: C₁ := ⟨S, hC₁eq.symm⟩
  have hRnd := hC₁.nodup.sublist hRpref₁.sublist
  have hR2 : 2 ≤ R.length := by
    rcases R with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · simp at hRu
    · exact (huv ((Option.some.inj hRu).symm.trans (Option.some.inj hRv))).elim
    · simp
  let I : List V := pathInterior R
  have hInd : I.Nodup := hRnd.sublist ((List.dropLast_sublist _).trans (List.tail_sublist R))
  have hPint_nd : (pathInterior P).Nodup :=
    hP.1.nodup.sublist ((List.dropLast_sublist _).trans (List.tail_sublist P))
  let r : ℕ := R.length - 1; let s : ℕ := (pathInterior P).length
  have hr_def : r = R.length - 1 := rfl
  have hs_def : s = (pathInterior P).length := rfl
  have hs_eq : s = P.length - 2 := pathInterior_length P
  have hs1 : 1 ≤ s := by omega
  have hIlen : I.length = r - 1 := by simp only [I, r, pathInterior_length R]; omega
  have hI_sub_C : I.toFinset ⊆ C.toFinset := fun w hw ↦
    List.mem_toFinset.mpr <| hrot₁.mem_iff.mpr <|
      hRpref₁.subset (pathInterior_subset R (List.mem_toFinset.mp hw))
  have hr_le_C : r - 1 ≤ C.length := by
    have := card_le_card hI_sub_C
    rwa [List.toFinset_card_of_nodup hInd, List.toFinset_card_of_nodup hC.nodup, hIlen] at this
  have hgap_left : ∀ {x : V}, x ∈ I → ∀ Q, IsCycleBypass D C Q u x → False :=
    fun {x} hxI Q hbQ ↦ by
      obtain ⟨A, B, hR_eq, _⟩ := list_take_drop_split (pathInterior_subset R hxI)
      have hBpos : 0 < B.length := List.length_pos_iff.mpr fun hB ↦
        ((mem_pathInterior_iff hRnd hRu hRv).mp hxI).2.2
          (Option.some.inj <| by simpa [hR_eq, hB, List.getLast?_concat] using hRv)
      have hR_sub_len : (A ++ [x]).length < R.length := by
        rw [hR_eq]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      have hheadA : (A ++ [x]).head? = some u := by
        cases A <;> { have h := hRu; rw [hR_eq] at h; simpa using h }
      exact Nat.not_le_of_lt hR_sub_len <| hmin_gap
        ⟨u, x, Q, C₁, A ++ [x], B ++ S, hbQ, hrot₁, by rw [hC₁eq, hR_eq]; simp [List.append_assoc],
          hheadA, List.getLast?_concat, rfl⟩
  have hgap_right : ∀ {x : V}, x ∈ I → ∀ Q, IsCycleBypass D C Q x v → False :=
    fun {x} hxI Q hbQ ↦ by
      obtain ⟨A, B, hR_eq, _⟩ := list_take_drop_split (pathInterior_subset R hxI)
      have hApos : 0 < A.length := List.length_pos_iff.mpr fun hA ↦
        ((mem_pathInterior_iff hRnd hRu hRv).mp hxI).2.1
          (Option.some.inj <| by simpa [hR_eq, hA] using hRu)
      have hR_sub_len : (x :: B).length < R.length := by
        rw [hR_eq, List.length_append, List.length_cons]; omega
      have hrot_x : C ~r (x :: B) ++ (S ++ A) := hrot₁.trans <| by
        rw [hC₁eq, hR_eq]
        simpa [List.append_assoc] using (List.isRotated_append (l := A) (l' := (x :: B) ++ S))
      have hlastB : (x :: B).getLast? = some v := by
        have h := hRv; rwa [hR_eq, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at h
      exact Nat.not_le_of_lt hR_sub_len <| hmin_gap
        ⟨x, v, Q, (x :: B) ++ (S ++ A), x :: B, S ++ A, hbQ, hrot_x, rfl, rfl, hlastB, rfl⟩
  have hno_IP : ∀ {x y : V}, x ∈ I → y ∈ pathInterior P → ¬ D.Adj x y ∧ ¬ D.Adj y x :=
    fun {x y} hxI hyP ↦ no_adj_bypass_interior ⟨huC, hvC, huv, hP, hP3, hPintC⟩ hRnd hRu hRv hxI
      (List.mem_toFinset.mp (hI_sub_C (List.mem_toFinset.mpr hxI)))
      (hgap_left hxI) (hgap_right hxI) hyP
  obtain ⟨C', hC', ⟨C'₀, hrotC', hPpref₀⟩, hC'mem, _⟩ :=
    hC.exists_replace_subpath ⟨C₁, hrot₁, hRpref₁⟩ hR2 hRu hRv hP hPintC
  have hC'₀ := hC'.of_isRotated hrotC'
  have hC'₀_mem : ∀ w, w ∈ C'₀ ↔ (w ∈ C ∧ w ∉ I) ∨ w ∈ pathInterior P := fun w ↦ by
    rw [← hrotC'.mem_iff, hC'mem]
    refine ⟨?_, fun h ↦ h.imp id fun hw ↦ pathInterior_subset P hw⟩
    rintro (⟨hwC, hwI⟩ | hwP)
    · exact .inl ⟨hwC, hwI⟩
    · if hwu : w = u then
        exact .inl ⟨hwu ▸ huC, fun h ↦ ((mem_pathInterior_iff hRnd hRu hRv).mp h).2.1 hwu⟩
      else if hwv : w = v then
        exact .inl ⟨hwv ▸ hvC, fun h ↦ ((mem_pathInterior_iff hRnd hRu hRv).mp h).2.2 hwv⟩
      else exact .inr ((mem_pathInterior_iff hP.1.nodup hP.2.1 hP.2.2).mpr ⟨hwP, hwu, hwv⟩)
  have hPint_disj_C : Disjoint (C.toFinset \ I.toFinset) (pathInterior P).toFinset :=
    disjoint_left.mpr fun w hw1 hw2 ↦
      hPintC w (List.mem_toFinset.mp hw2) (List.mem_toFinset.mp (mem_sdiff.mp hw1).1)
  have hC'₀_len : C'₀.length = C.length - (r - 1) + s := by
    rw [← List.toFinset_card_of_nodup hC'₀.nodup, show C'₀.toFinset =
      (C.toFinset \ I.toFinset) ∪ (pathInterior P).toFinset by ext w; simp [hC'₀_mem, I],
      card_union_of_disjoint hPint_disj_C, card_sdiff_of_subset hI_sub_C,
      List.toFinset_card_of_nodup hC.nodup, List.toFinset_card_of_nodup hInd, hIlen,
      List.toFinset_card_of_nodup hPint_nd, ← hs_def]
  have hs_le : s ≤ r - 1 := by have := hCmax C'₀ hC'₀; omega
  let Adm (Cs : List V) : Prop := D.IsDirectedCycle Cs ∧ P <+: Cs ∧
    (∀ w ∈ C'₀, w ∈ Cs) ∧ (∀ w ∈ Cs, w ∈ C'₀ ∨ w ∈ I)
  let Lset : Finset ℕ := (range (C.length + 1)).filter fun ℓ ↦ ∃ Cs, Adm Cs ∧ Cs.length = ℓ
  obtain ⟨ℓ_max, hℓ_mem, hℓ_max⟩ := exists_max_image Lset id ⟨C'₀.length, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (hCmax C'₀ hC'₀)),
      ⟨C'₀, ⟨hC'₀, hPpref₀, fun _ h ↦ h, fun _ h ↦ .inl h⟩, rfl⟩⟩⟩
  obtain ⟨C_star, ⟨hCs_cyc, hPpref_s, hsub_s, hsup_s⟩, hCs_len⟩ := (mem_filter.mp hℓ_mem).2
  have hCs_max_adm : ∀ C₂, Adm C₂ → C₂.length ≤ C_star.length := fun C₂ hAdm₂ ↦
    hCs_len ▸ hℓ_max C₂.length (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (hCmax C₂ hAdm₂.1)), ⟨C₂, hAdm₂, rfl⟩⟩)
  let J : Finset V := I.toFinset ∩ C_star.toFinset
  have hJ_disj : Disjoint C'₀.toFinset J := disjoint_left.mpr fun w hw0 hwJ ↦ by
    have hwI := List.mem_toFinset.mp (mem_inter.mp hwJ).1
    exact ((hC'₀_mem w).mp (List.mem_toFinset.mp hw0)).elim (fun h ↦ h.2 hwI) fun hwPint ↦
      hPintC w hwPint (List.mem_toFinset.mp (hI_sub_C (List.mem_toFinset.mpr hwI)))
  have hCs_card : C_star.length = C.length - (r - 1) + s + #J := by
    rw [← List.toFinset_card_of_nodup hCs_cyc.nodup, show C_star.toFinset = C'₀.toFinset ∪ J by
      ext w; simp only [J, mem_union, mem_inter, List.mem_toFinset]
      exact ⟨fun hw ↦ (hsup_s w hw).elim .inl fun hI ↦ .inr ⟨hI, hw⟩,
        fun h ↦ h.elim (hsub_s w) And.right⟩,
      card_union_of_disjoint hJ_disj, List.toFinset_card_of_nodup hC'₀.nodup, hC'₀_len]
  have hCs_le_C := hCmax C_star hCs_cyc
  have hIcard : #I.toFinset = r - 1 := (List.toFinset_card_of_nodup hInd).trans hIlen
  have hJ_sub : J ⊆ I.toFinset := inter_subset_left
  have hIJ_card : #(I.toFinset \ J) = r - 1 - #J := by
    rw [card_sdiff_of_subset hJ_sub, hIcard]
  have hJ_lt : #J < r - 1 := by omega
  obtain ⟨x_star, hx_star_mem⟩ : (I.toFinset \ J).Nonempty := card_pos.mp (by omega)
  have hx_I := List.mem_toFinset.mp (mem_sdiff.mp hx_star_mem).1
  have hx_not_Cs : x_star ∉ C_star := fun h ↦
    (mem_sdiff.mp hx_star_mem).2
      (mem_inter.mpr ⟨List.mem_toFinset.mpr hx_I, List.mem_toFinset.mpr h⟩)
  have hx_C := List.mem_toFinset.mp (hI_sub_C (List.mem_toFinset.mpr hx_I))
  have hCs2 := hCs_cyc.two_le_length_of_isLoopless hloop
  have hnoins_x : ∀ i : Fin C_star.length,
      ¬ (D.Adj C_star[i.val] x_star ∧
        D.Adj x_star (C_star[(i.val + 1) % C_star.length]'(Nat.mod_lt _ (by omega)))) := by
    rintro i ⟨h1, h2⟩
    obtain ⟨C'', hC''_cyc, hC''_len, hPpref'', hC''_mem⟩ :=
      cycle_insert_at_pair_of_prefix hCs_cyc hCs2 hx_not_Cs i h1 h2 hPpref_s hP3
        fun w hw ↦ ⟨(hno_IP hx_I hw).2, (hno_IP hx_I hw).1⟩
    have := hCs_max_adm C'' ⟨hC''_cyc, hPpref'',
      fun w hw ↦ (hC''_mem w).mpr (.inl (hsub_s w hw)),
      fun w hw ↦ ((hC''_mem w).mp hw).elim (hsup_s w) fun hEq ↦ .inr (hEq ▸ hx_I)⟩
    omega
  have hdeg_x_Cs : degOn D C_star.toFinset x_star ≤ C_star.length - (s - 1) :=
    degree_into_cycle_le_of_not_insertable hCs_cyc hCs2 hnoins_x hs1
      (by have := hPpref_s.length_le; omega) fun j hj1 hj2 ↦ by
        have hjP := getElem_mem_pathInterior hP.1.nodup hPpref_s hj1 (by omega)
        exact ⟨(hno_IP hx_I hjP).2, (hno_IP hx_I hjP).1⟩
  have hC_sub_union : C.toFinset ⊆ C_star.toFinset ∪ (I.toFinset \ J) := fun w hw ↦
    if hwI : w ∈ I.toFinset then
      if hwJ : w ∈ J then mem_union_left _ (mem_inter.mp hwJ).2
      else mem_union_right _ (mem_sdiff.mpr ⟨hwI, hwJ⟩)
    else mem_union_left _ <| List.mem_toFinset.mpr <| hsub_s w <|
      (hC'₀_mem w).mpr (.inl ⟨List.mem_toFinset.mp hw, fun h ↦ hwI (List.mem_toFinset.mpr h)⟩)
  have hdeg_x_C : degOn D C.toFinset x_star ≤ C.length + r - 2 - #J := by
    have hmono : degOn D C.toFinset x_star ≤
        degOn D (C_star.toFinset ∪ (I.toFinset \ J)) x_star :=
      degOn_le_of_imp fun w hw ↦ ⟨fun _ ↦ hC_sub_union hw, fun _ ↦ hC_sub_union hw⟩
    have hdisj_Cs_IJ : Disjoint C_star.toFinset (I.toFinset \ J) :=
      disjoint_right.mpr fun w hw hwCs ↦
        (mem_sdiff.mp hw).2 (mem_inter.mpr ⟨(mem_sdiff.mp hw).1, hwCs⟩)
    rw [degOn_union_disjoint D hdisj_Cs_IJ] at hmono
    have hIJ_deg : degOn D (I.toFinset \ J) x_star ≤ 2 * (r - 1 - #J - 1) := by
      have h1 := degOn_le_two_mul_card_sub_one hloop hx_star_mem
      rwa [hIJ_card] at h1
    omega
  let y₁ : V := P[1]'(by omega)
  have hy₁_Pint := getElem_mem_pathInterior hP.1.nodup (List.prefix_refl P) le_rfl (by omega)
  have hy₁_notC : y₁ ∉ C := hPintC y₁ hy₁_Pint
  have hy₁_notC₁ : y₁ ∉ C₁ := fun h ↦ hy₁_notC (hrot₁.mem_iff.mpr h)
  have hC₁_2 := hC₁.two_le_length_of_isLoopless hloop
  have hnoins_y₁ : ∀ i : Fin C₁.length,
      ¬ (D.Adj C₁[i.val] y₁ ∧
        D.Adj y₁ (C₁[(i.val + 1) % C₁.length]'(Nat.mod_lt _ (by omega)))) := by
    rintro i ⟨h1, h2⟩
    obtain ⟨C'', hC''_cyc, hC''_len, _, _⟩ :=
      cycle_insert_at_pair_of_prefix hC₁ hC₁_2 hy₁_notC₁ i h1 h2 hRpref₁ (by omega)
        fun w hw ↦ hno_IP hw hy₁_Pint
    have := hCmax C'' hC''_cyc; omega
  have hdeg_y₁_C : degOn D C.toFinset y₁ ≤ C.length + 2 - r := by
    have htoFin_eq : C.toFinset = C₁.toFinset := by ext w; simp [hrot₁.mem_iff]
    have hle : degOn D C₁.toFinset y₁ ≤ C₁.length - (r - 1 - 1) :=
      degree_into_cycle_le_of_not_insertable hC₁ hC₁_2 hnoins_y₁
        (M := r - 1) (by omega) (by have := hRpref₁.length_le; omega) fun j hj1 hj2 ↦ by
          have hjI : C₁[j.val] ∈ I := getElem_mem_pathInterior hRnd hRpref₁ hj1 (by omega)
          exact ⟨(hno_IP hjI hy₁_Pint).1, (hno_IP hjI hy₁_Pint).2⟩
    rw [← htoFin_eq, hC₁len] at hle; omega
  have hdeg_compl_sum := degOn_compl_sum_le_of_min_bypass hloop hC
    ⟨huC, hvC, huv, hP, hP3, hPintC⟩ hRnd hRu hRv hx_I hx_C
    (hgap_left hx_I) (hgap_right hx_I) fun y hy ↦ hno_IP hx_I hy
  have hy₁_memU : y₁ ∈ univ \ C.toFinset :=
    mem_sdiff.mpr ⟨mem_univ y₁, fun h ↦ hy₁_notC (List.mem_toFinset.mp h)⟩
  have hC_lt_n : C.length < Fintype.card V := by
    have hpos : 0 < #(univ \ C.toFinset) := card_pos.mpr ⟨y₁, hy₁_memU⟩
    rw [card_sdiff_of_subset (subset_univ _), card_univ, List.toFinset_card_of_nodup hC.nodup]
      at hpos; omega
  have hx_tot := totalDegree_eq_degOn_add_compl D C.toFinset x_star
  have hy₁_tot := totalDegree_eq_degOn_add_compl D C.toFinset y₁
  change degOn D (univ \ C.toFinset) x_star + degOn D (univ \ C.toFinset) y₁ ≤
    2 * (Fintype.card V - C.length - 1) at hdeg_compl_sum
  have := hdeg x_star; have := hdeg y₁; omega

end Helpers

/-! ### Main Theorems: Ghouila-Houri's Theorem and Directed Hamilton Paths -/

/-- **Ghouila-Houri's Theorem (pointwise total-degree form)** (C. R. Acad. Sci. Paris 250 (1960),
4254–4256): every loopless strongly connected finite digraph `D` on `2 ≤ Fintype.card V` vertices
whose every vertex satisfies `Fintype.card V ≤ D.totalDegree v` contains a directed Hamilton
cycle. -/
theorem hasDirectedHamiltonCycle_of_isStronglyConnected_totalDegree {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hcard : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) (hdeg : ∀ v : V, Fintype.card V ≤ D.totalDegree v) :
    D.HasDirectedHamiltonCycle := by
  classical
  obtain ⟨C₀, hC₀⟩ := exists_isDirectedCycle_of_isStronglyConnected
    (Fintype.one_lt_card_iff_nontrivial.mp (by omega)) hstrong
  let Lset : Finset ℕ :=
    (range (Fintype.card V + 1)).filter fun ℓ ↦ ∃ C, D.IsDirectedCycle C ∧ C.length = ℓ
  obtain ⟨ℓ_max, hℓ_mem, hℓ_max⟩ := exists_max_image Lset id ⟨C₀.length, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hC₀.nodup.length_le_card), ⟨C₀, hC₀, rfl⟩⟩⟩
  obtain ⟨C, hC, hClen⟩ := (mem_filter.mp hℓ_mem).2
  have hCmax : ∀ C' : List V, D.IsDirectedCycle C' → C'.length ≤ C.length := fun C' hC' ↦
    hClen ▸ hℓ_max C'.length (mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le hC'.nodup.length_le_card), ⟨C', hC', rfl⟩⟩)
  if hfull : C.length = Fintype.card V then
    exact exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mp ⟨C, hC, hfull⟩
  else
    have hClt : C.length < Fintype.card V := lt_of_le_of_ne hC.nodup.length_le_card hfull
    if hb : ∃ u v P, IsCycleBypass D C P u v then
      obtain ⟨u, v, P, hP⟩ := hb
      exact (not_exists_cycleBypass_of_max_cycle hloop hdeg hC hCmax hP).elim
    else
      exact (not_no_cycleBypass hloop hstrong hdeg hC hClt fun u v P hP ↦ hb ⟨u, v, P, hP⟩).elim

/-- **Ghouila-Houri's Theorem** (C. R. Acad. Sci. Paris 250 (1960), 4254–4256): every loopless
strongly connected finite digraph `D` on `2 ≤ Fintype.card V` vertices satisfying
`Fintype.card V ≤ D.minTotalDegree` contains a directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_of_isStronglyConnected_minTotalDegree {V : Type*} [Fintype V]
    {D : Digraph V} (hloop : D.IsLoopless) (hcard : 2 ≤ Fintype.card V)
    (hstrong : D.IsStronglyConnected) (hdeg : Fintype.card V ≤ D.minTotalDegree) :
    D.HasDirectedHamiltonCycle :=
  hasDirectedHamiltonCycle_of_isStronglyConnected_totalDegree hloop hcard hstrong
    fun v ↦ hdeg.trans (D.minTotalDegree_le v)

private def apexDigraph {V : Type*} (D : Digraph V) : Digraph (Option V) where
  Adj
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some u, some v => D.Adj u v

/-- **Directed Hamilton Path Corollary of Ghouila-Houri's Theorem (pointwise total-degree form)**:
every loopless finite digraph `D` on `2 ≤ Fintype.card V` vertices whose every vertex satisfies
`Fintype.card V - 1 ≤ D.totalDegree v` contains a directed Hamilton path. -/
theorem hasDirectedHamiltonPath_of_totalDegree {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hcard : 2 ≤ Fintype.card V)
    (hdeg : ∀ v : V, Fintype.card V - 1 ≤ D.totalDegree v) :
    D.HasDirectedHamiltonPath := by
  classical
  let n := Fintype.card V; let D' : Digraph (Option V) := apexDigraph D
  have hcard' : Fintype.card (Option V) = n + 1 := Fintype.card_option
  have hloop' : D'.IsLoopless := by rintro (_ | v) h; exacts [h, hloop v h]
  have hstrong' : D'.IsStronglyConnected := fun x y ↦
    (show ReflTransGen D'.Adj x none by cases x <;> [exact .refl; exact .single trivial]).trans
      (by cases y <;> [exact .refl; exact .single trivial])
  have hdeg' : ∀ x : Option V, Fintype.card (Option V) ≤ D'.totalDegree x := by
    intro x; rw [hcard', totalDegree_def]
    cases x with
    | none =>
      have hnone : ∀ P : Option V → Prop, [DecidablePred P] → ¬ P none → (∀ u : V, P (some u)) →
          #(univ.filter P) = n := fun P _ h0 hs ↦ by
        have heq : univ.filter P = univ.map ⟨some, Option.some_injective V⟩ := by
          ext (_ | u) <;> simp [h0, hs]
        rw [heq, card_map, card_univ]
      rw [outDegree_eq_card_filter, inDegree_eq_card_filter,
        hnone _ id (fun _ ↦ trivial), hnone _ id (fun _ ↦ trivial)]; omega
    | some v =>
      have hsome : ∀ (Q : Option V → Prop) (R : V → Prop), [DecidablePred Q] → [DecidablePred R] →
          Q none → (∀ u : V, Q (some u) ↔ R u) → #(univ.filter Q) = #(univ.filter R) + 1 :=
        fun Q R _ _ h0 hs ↦ by
          have heq : univ.filter Q =
              insert none ((univ.filter R).map ⟨some, Option.some_injective V⟩) :=
            by ext (_ | u) <;> simp [h0, hs]
          rw [heq, card_insert_of_notMem (by simp), card_map]
      rw [outDegree_eq_card_filter, inDegree_eq_card_filter,
        hsome _ (fun u ↦ D.Adj v u) trivial (fun _ ↦ .rfl),
        hsome _ (fun u ↦ D.Adj u v) trivial (fun _ ↦ .rfl)]
      have hv_tot : n - 1 ≤ #(univ.filter fun u ↦ D.Adj v u) + #(univ.filter fun u ↦ D.Adj u v) :=
        by simpa only [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter,
          filter_congr_decidable] using hdeg v
      omega
  obtain ⟨ψ₀, hψ₀⟩ := hasDirectedHamiltonCycle_iff.mp
    (hasDirectedHamiltonCycle_of_isStronglyConnected_totalDegree hloop' (by omega) hstrong' hdeg')
  have aux : ∀ (m : ℕ), Fintype.card (Option V) = m → ∀ (ψ : ZMod m ≃ Option V),
      (∀ t : ZMod m, D'.Adj (ψ t) (ψ (t + 1))) → D.HasDirectedHamiltonPath := by
    rintro _ rfl ψ hψ
    let t₀ : ZMod (Fintype.card (Option V)) := ψ.symm none
    have : NeZero (Fintype.card (Option V)) := ⟨by omega⟩
    have hne_none : ∀ i : Fin n,
        ψ (t₀ + 1 + (i.val : ZMod (Fintype.card (Option V)))) ≠ none := fun i hEq ↦ by
      have h1 : (1 + (i.val : ZMod (Fintype.card (Option V)))) = 0 := by
        have := ψ.injective (hEq.trans (ψ.apply_symm_apply none).symm)
        calc 1 + (i.val : ZMod (Fintype.card (Option V)))
            = (t₀ + 1 + (i.val : ZMod (Fintype.card (Option V)))) - t₀ := by ring
          _ = 0 := sub_eq_zero.mpr this
      have hlt : 1 + i.val < Fintype.card (Option V) := by omega
      have hval := congrArg ZMod.val h1
      rw [← Nat.cast_one, ← Nat.cast_add, ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval; omega
    let f : Fin n → V := fun i ↦
      (ψ (t₀ + 1 + (i.val : ZMod (Fintype.card (Option V))))).get
        (Option.isSome_iff_ne_none.mpr (hne_none i))
    have hsome_f : ∀ i : Fin n,
        some (f i) = ψ (t₀ + 1 + (i.val : ZMod (Fintype.card (Option V)))) :=
      fun _ ↦ Option.some_get _
    have hinj : Injective f := fun i j hij ↦ by
      have hcast := add_left_cancel
        (ψ.injective ((hsome_f i).symm.trans ((congrArg some hij).trans (hsome_f j))))
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv
      exact Fin.ext hv
    refine hasDirectedHamiltonPath_iff.mpr ⟨Fintype.card_pos_iff.mp (by omega),
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
        ⟨hinj, Fintype.card_fin n⟩), fun i hi ↦ ?_⟩
    have hadj' : D'.Adj (some (f ⟨i, Nat.lt_of_succ_lt hi⟩)) (some (f ⟨i + 1, hi⟩)) := by
      rw [hsome_f, hsome_f]; dsimp only; rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
      exact hψ (t₀ + 1 + (i : ZMod (Fintype.card (Option V))))
    exact hadj'
  exact aux (Fintype.card (Option V)) rfl ψ₀ hψ₀

/-- **Directed Hamilton Path Corollary of Ghouila-Houri's Theorem**: every loopless finite digraph
`D` on `2 ≤ Fintype.card V` vertices with `Fintype.card V - 1 ≤ D.minTotalDegree` contains a
directed Hamilton path. -/
theorem hasDirectedHamiltonPath_of_minTotalDegree {V : Type*} [Fintype V] {D : Digraph V}
    (hloop : D.IsLoopless) (hcard : 2 ≤ Fintype.card V)
    (hdeg : Fintype.card V - 1 ≤ D.minTotalDegree) :
    D.HasDirectedHamiltonPath :=
  hasDirectedHamiltonPath_of_totalDegree hloop hcard fun v ↦ hdeg.trans (D.minTotalDegree_le v)

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma totalDegree_eq_card_filter_add {V : Type*} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (v : V) :
    D.totalDegree v = #{w : V | D.Adj v w} + #{u : V | D.Adj u v} := by
  rw [totalDegree_def, outDegree_eq_card_filter, inDegree_eq_card_filter]

private lemma minTotalDegree_eq_of_witness {V : Type*} [Fintype V] {D : Digraph V}
    [DecidableRel D.Adj] {k : ℕ} (v₀ : V)
    (hle : #{w : V | D.Adj v₀ w} + #{u : V | D.Adj u v₀} ≤ k)
    (hge : ∀ v : V, k ≤ #{w : V | D.Adj v w} + #{u : V | D.Adj u v}) :
    D.minTotalDegree = k := by
  have : Nonempty V := ⟨v₀⟩
  exact le_antisymm
    ((D.minTotalDegree_le v₀).trans (by rw [totalDegree_eq_card_filter_add]; exact hle))
    (le_minTotalDegree_iff.mpr fun v ↦ by rw [totalDegree_eq_card_filter_add]; exact hge v)

/-- Positive witness on `Fin 3`: `directedCycle 3` is loopless, strongly connected, and contains a
directed Hamilton cycle. -/
theorem hasDirectedHamiltonCycle_directedCycle_fin3 :
    (directedCycle 3).IsLoopless ∧ 2 ≤ Fintype.card (Fin 3) ∧
      (directedCycle 3).IsStronglyConnected ∧ (directedCycle 3).HasDirectedHamiltonCycle := by
  have hham := hasDirectedHamiltonCycle_cycle (n := 3) (by decide)
  exact ⟨isLoopless_directedCycle (by decide), by decide,
    isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected, hham⟩

/-- Positive non-vacuity witness on `Fin 4` satisfying all hypotheses of Ghouila-Houri's theorem:
`(⊤ : Digraph (Fin 4)).loopless` is loopless, strongly connected, has `minTotalDegree = 6 ≥ 4`, and
contains both a directed Hamilton cycle and a directed Hamilton path. -/
theorem hasDirectedHamiltonCycle_top_loopless_gh_fin4 :
    (⊤ : Digraph (Fin 4)).loopless.IsLoopless ∧ 2 ≤ Fintype.card (Fin 4) ∧
      (⊤ : Digraph (Fin 4)).loopless.IsStronglyConnected ∧
      Fintype.card (Fin 4) ≤ (⊤ : Digraph (Fin 4)).loopless.minTotalDegree ∧
      (⊤ : Digraph (Fin 4)).loopless.HasDirectedHamiltonCycle ∧
      (⊤ : Digraph (Fin 4)).loopless.HasDirectedHamiltonPath := by
  have hham := hasDirectedHamiltonCycle_top_loopless_fin4
  have hdeg : Fintype.card (Fin 4) ≤ (⊤ : Digraph (Fin 4)).loopless.minTotalDegree := by
    rw [le_minTotalDegree_iff]; intro v
    have hdec : DecidableRel (⊤ : Digraph (Fin 4)).loopless.Adj := fun u w ↦ by
      simp only [loopless_adj, top_adj]; infer_instance
    rw [@totalDegree_eq_card_filter_add _ _ _ hdec v]
    simp only [loopless_adj, top_adj, true_and]; revert v; decide
  exact ⟨isLoopless_loopless _, by decide,
    isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected, hdeg, hham,
    hham.hasDirectedHamiltonPath⟩

private def twoCliquesBridgeFin4 : Digraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ 2 ≤ v.val)

private instance : DecidableRel twoCliquesBridgeFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ∨ 2 ≤ v.val)))

/-- Negative sharpness witness against dropping strong connectivity on `Fin 4`: two complete `K_2`
components `{0, 1}` and `{2, 3}` with all directed arcs from `{0, 1}` to `{2, 3}` satisfy
`minTotalDegree = 4 = Fintype.card (Fin 4)` and `IsLoopless`, yet fail to be strongly connected and
contain no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_two_cliques_bridge_fin4 :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ Fintype.card (Fin 4) ≤ D.minTotalDegree ∧
      ¬ D.IsStronglyConnected ∧ ¬ D.HasDirectedHamiltonCycle := by
  have hnot_sc : ¬ twoCliquesBridgeFin4.IsStronglyConnected := fun hsc ↦ by
    have hinv : ∀ {a b : Fin 4}, ReflTransGen twoCliquesBridgeFin4.Adj a b →
        2 ≤ a.val → 2 ≤ b.val := fun hr ha ↦ by
      induction hr with
      | refl => exact ha
      | @tail _ _ _ hxy ih => exact hxy.2.resolve_left (by omega)
    exact absurd (hinv (hsc 2 0) (by decide)) (by decide)
  refine ⟨twoCliquesBridgeFin4, fun _ h ↦ h.1 rfl, ?_, hnot_sc,
    fun hham ↦ hnot_sc (isStronglyConnected_iff_quiver.mpr hham.isStronglyConnected)⟩
  rw [le_minTotalDegree_iff]; intro v; rw [totalDegree_eq_card_filter_add]; revert v; decide

private def completeBipartiteFin3 : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)

private instance : DecidableRel completeBipartiteFin3.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (u ≠ 0 ∧ v = 0)))

/-- Negative sharpness witness against lowering `Fintype.card V ≤ D.minTotalDegree` by `1`: the
symmetric complete bipartite digraph `K_{1, 2}` on `Fin 3` is loopless, strongly connected, and has
`minTotalDegree = 2 = Fintype.card (Fin 3) - 1`, yet contains no directed Hamilton cycle. -/
theorem not_hasDirectedHamiltonCycle_completeBipartite_fin3 :
    ∃ D : Digraph (Fin 3), D.IsLoopless ∧ D.IsStronglyConnected ∧
      D.minTotalDegree = Fintype.card (Fin 3) - 1 ∧ ¬ D.HasDirectedHamiltonCycle := by
  refine ⟨completeBipartiteFin3, by intro v; fin_cases v <;> decide, fun u v ↦ ?_,
    minTotalDegree_eq_of_witness 1 (by decide) (by intro v; revert v; decide), fun hham ↦ ?_⟩
  · exact (show ReflTransGen completeBipartiteFin3.Adj u 0 by
      fin_cases u <;> [exact .refl; exact .single (by decide); exact .single (by decide)]).trans
      (by fin_cases v <;> [exact .refl; exact .single (by decide); exact .single (by decide)])
  · obtain ⟨C, hC, hlen⟩ :=
      exists_isDirectedCycle_length_card_iff_hasDirectedHamiltonCycle.mpr hham
    rcases C with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨_, _⟩⟩⟩⟩ <;>
      try (simp only [List.length_cons, List.length_nil, Fintype.card_fin] at hlen; omega)
    have h12 : completeBipartiteFin3.Adj a b := (List.isChain_cons_cons.mp hC.isChain).1
    have h23 : completeBipartiteFin3.Adj b c :=
      (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hC.isChain).2).1
    have h31 : completeBipartiteFin3.Adj c a := hC.adj_getLast_head
    clear hC hlen; revert a b c h12 h23 h31; decide

private def twoDisjointCliquesFin4 : Digraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u.val < 2 ↔ v.val < 2)

private instance : DecidableRel twoDisjointCliquesFin4.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ (u.val < 2 ↔ v.val < 2)))

/-- Negative sharpness witness against lowering `Fintype.card V - 1 ≤ D.minTotalDegree` by `1` in
the directed Hamilton path corollary: the disjoint union `K_2 ⊔ K_2` on `Fin 4` is loopless and has
`minTotalDegree = 2 = Fintype.card (Fin 4) - 2`, yet contains no directed Hamilton path. -/
theorem not_hasDirectedHamiltonPath_two_disjoint_cliques_fin4 :
    ∃ D : Digraph (Fin 4), D.IsLoopless ∧ D.minTotalDegree = Fintype.card (Fin 4) - 2 ∧
      ¬ D.HasDirectedHamiltonPath := by
  refine ⟨twoDisjointCliquesFin4, fun _ h ↦ h.1 rfl,
    minTotalDegree_eq_of_witness 0 (by decide) (by intro v; revert v; decide), fun hpath ↦ ?_⟩
  obtain ⟨_, ψ, hψ⟩ := hasDirectedHamiltonPath_iff.mp hpath
  have hstep : ∀ (i : ℕ) (hi : i < Fintype.card (Fin 4)),
      (ψ ⟨i, hi⟩).val < 2 ↔ (ψ ⟨0, by decide⟩).val < 2 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih => exact (hψ k hi).2.symm.trans (ih (Nat.lt_of_succ_lt hi))
  have h0 := hstep (ψ.symm 0).val (ψ.symm 0).isLt
  have h2 := hstep (ψ.symm 2).val (ψ.symm 2).isLt
  simp only [Fin.eta, Equiv.apply_symm_apply] at h0 h2
  exact absurd (h0.trans h2.symm) (by decide)

end Witnesses

end Digraph
