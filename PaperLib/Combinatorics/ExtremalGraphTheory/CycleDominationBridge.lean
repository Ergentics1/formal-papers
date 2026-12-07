module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.ZMod.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity
public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger
import PaperLib.Combinatorics.ExtremalGraphTheory.BlockBranch
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing
import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle

/-!
# Threshold Block-Branch Extraction and `q`-Bridge Structure for Cycle Domination

This module provides structural graph-theoretic lemmas supporting the mixed-degree regime
(`q + 2 ≤ t ≤ 2 * q - 2`, `3 ≤ λ ≤ q + 2`) of Nikoghosyan's 2009 theorem on longest cycles:

1. `exists_isPath_length_ge_of_isVertexConnected_two_except_one`: in any finite `2`-vertex-connected
   simple graph `G` with at most one vertex `c₀` of degree `< d` (`2 ≤ d`), every pair of distinct
   vertices is joined by a simple path of length at least `d` (combining the small-order Ore/Dirac
   case from `CycleGluing` with `DiracLongCycle` and `2`-disjoint-path gluing for larger graphs).
2. `exists_maximal_block_branch_or_heavy_block`: given a longest cycle `D` of length `t ≥ 4` in a
   finite simple graph `H` and a threshold `q ≥ 2` with `lam ≤ q + 2`, either `H` contains a
   `2`-vertex-connected induced block `S` on at least `lam` vertices with at most one vertex of
   degree `< q`, or there exist a maximal `2`-vertex-connected block `VB` containing `D.support`,
   an injective map `τ : VB → V`, and pairwise disjoint simple paths `T v : H.Walk v.1 (τ v)`
   meeting `VB` only at `v.1` such that `deg_B(v) ≤ q → deg_H(τ v) ≤ q`.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

private lemma mem_support_map_induce_bridge {s : Set V}
    {u v : s} {p : (G.induce s).Walk u v} {z : V}
    (hz : z ∈ (p.map (Embedding.induce s).toHom).support) :
    ∃ w : s, w ∈ p.support ∧ w.1 = z := by
  have h : (p.map (Embedding.induce s).toHom).support =
      p.support.map (Embedding.induce s).toHom := Walk.support_map _ p
  rw [h, List.mem_map] at hz
  exact hz

/-! ### 1. Universal `(x, y)`-path lower bound in `2`-connected graphs with one exception -/

section UniversalPathBound

/-- In any finite `2`-vertex-connected simple graph `G` where every vertex except possibly one
vertex `c₀` has degree at least `d` (`2 ≤ d`), any two distinct vertices `x ≠ y` are joined by a
simple path of length at least `d`. -/
theorem exists_isPath_length_ge_of_isVertexConnected_two_except_one
    [Fintype V] [DecidableRel G.Adj]
    (h2 : G.IsVertexConnected 2) (c₀ : V) {d : ℕ} (hd : 2 ≤ d)
    (hdeg : ∀ v : V, v ≠ c₀ → d ≤ G.degree v)
    {x y : V} (hxy : x ≠ y) :
    ∃ P : G.Walk x y, P.IsPath ∧ d ≤ P.length := by
  classical
  by_cases hsmall : Fintype.card V ≤ 2 * d - 2
  · exact exists_isPath_length_ge_of_isVertexConnected_two_except_one_small
      h2 c₀ hd hsmall hdeg hxy
  · obtain ⟨w₀, C, hC, hClen⟩ :=
      SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one h2 c₀ hd hdeg
    have hC_ge : 2 * d - 1 ≤ C.length := by omega
    have hC_pos : 3 ≤ C.length := hC.three_le_length
    let A : Finset V := {x, y}
    let B : Finset V := C.support.toFinset
    have hA_card : 2 ≤ A.card := by rw [Finset.card_pair hxy]
    have hB_card : 2 ≤ B.card := by
      have : NeZero C.length := ⟨by omega⟩
      have hcard : B.card = C.length := by
        have hbij : B.card = (Finset.univ : Finset (ZMod C.length)).card := by
          refine Finset.card_bij
            (fun z hz ↦ (exists_dv_eq hC (List.mem_toFinset.mp hz)).choose)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro z1 hz1 z2 hz2 heq
            have h1 := (exists_dv_eq hC (List.mem_toFinset.mp hz1)).choose_spec
            have h2' := (exists_dv_eq hC (List.mem_toFinset.mp hz2)).choose_spec
            rw [← h1, ← h2', heq]
          · intro p _
            refine ⟨dv C hC p, List.mem_toFinset.mpr (dv_mem_support hC p), ?_⟩
            exact dv_injective hC (exists_dv_eq hC (dv_mem_support hC p)).choose_spec
        simpa [ZMod.card] using hbij
      omega
    obtain ⟨a, b, P, ha, hb, hP, hint, hdisjP⟩ :=
      exists_two_disjoint_paths_between_sets h2 hA_card hB_card
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    -- Trim `P i` to `.nil` whenever `a i ∈ B`, so `P' i` meets `B` ONLY at its endpoint `b' i`.
    let b' : Fin 2 → V := fun i ↦ if a i ∈ B then a i else b i
    let P' : ∀ i : Fin 2, G.Walk (a i) (b' i) := fun i ↦
      if h : a i ∈ B then Walk.copy .nil rfl (by simp [b', h])
      else Walk.copy (P i) rfl (by simp [b', h])
    have hb'_mem : ∀ i : Fin 2, b' i ∈ B := fun i ↦ by
      by_cases h : a i ∈ B
      · simp [b', h]
      · simp [b', h, hb i]
    have hP'_sub : ∀ (i : Fin 2) (z : V), z ∈ (P' i).support → z ∈ (P i).support := fun i z hz ↦ by
      by_cases h : a i ∈ B
      · dsimp only [P'] at hz
        rw [dite_eq_left h, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
        exact hz ▸ (P i).start_mem_support
      · dsimp only [P'] at hz
        rwa [dite_eq_right h, Walk.support_copy] at hz
    have hP'_path : ∀ i : Fin 2, (P' i).IsPath := fun i ↦ by
      by_cases h : a i ∈ B
      · dsimp only [P']; rw [dite_eq_left h, Walk.isPath_def, Walk.support_copy]
        exact Walk.IsPath.nil.support_nodup
      · dsimp only [P']; rw [dite_eq_right h, Walk.isPath_def, Walk.support_copy]
        exact (hP i).support_nodup
    have hP'_meet_B : ∀ (i : Fin 2) (z : V), z ∈ (P' i).support → z ∈ B → z = b' i :=
      fun i z hz hzB ↦ by
      by_cases h : a i ∈ B
      · dsimp only [P'] at hz
        rw [dite_eq_left h, Walk.support_copy, Walk.support_nil, List.mem_singleton] at hz
        simp [b', h, hz]
      · dsimp only [P'] at hz
        rw [dite_eq_right h, Walk.support_copy] at hz
        have hza : z ≠ a i := fun heq ↦ h (heq ▸ hzB)
        have hzb : z = b i := by
          by_contra hne
          exact (hint i z hz hza hne).2 hzB
        simp [b', h, hzb]
    have ha01 : a 0 ≠ a 1 := fun h ↦ by
      have h1 : a 0 ∈ (P 1).support := by rw [h]; exact (P 1).start_mem_support
      exact List.disjoint_left.mp (hdisjP h01) (P 0).start_mem_support h1
    have hb'01 : b' 0 ≠ b' 1 := fun h ↦ by
      have h1 : b' 0 ∈ (P 1).support := by rw [h]; exact hP'_sub 1 (b' 1) (P' 1).end_mem_support
      exact List.disjoint_left.mp (hdisjP h01) (hP'_sub 0 (b' 0) (P' 0).end_mem_support) h1
    have hdisj' : (P' 0).support.Disjoint (P' 1).support :=
      List.disjoint_left.mpr fun z hz0 hz1 ↦
        List.disjoint_left.mp (hdisjP h01) (hP'_sub 0 z hz0) (hP'_sub 1 z hz1)
    have : NeZero C.length := ⟨by omega⟩
    obtain ⟨pv1, hpv1⟩ := exists_dv_eq hC (List.mem_toFinset.mp (hb'_mem 0))
    obtain ⟨pv2, hpv2⟩ := exists_dv_eq hC (List.mem_toFinset.mp (hb'_mem 1))
    have hpv_ne : pv1 ≠ pv2 := fun h ↦
      hb'01 (hpv1.symm.trans ((congrArg (dv C hC) h).trans hpv2))
    have hsum_arcs : (pv2 - pv1).val + (pv1 - pv2).val = C.length := by
      have hne0 : pv2 - pv1 ≠ 0 := sub_ne_zero.mpr hpv_ne.symm
      have hpos : 0 < (pv2 - pv1).val := Nat.pos_of_ne_zero fun h ↦ by
        have h0 := ZMod.natCast_zmod_val (pv2 - pv1)
        rw [h, Nat.cast_zero] at h0
        exact hne0 h0.symm
      have hlt : (pv2 - pv1).val < C.length := ZMod.val_lt _
      have hneg : pv1 - pv2 = -(pv2 - pv1) := by ring
      rw [hneg, ZMod.neg_val]
      simp [hne0]
      omega
    have hlong_arc : ∃ Q : G.Walk (b' 0) (b' 1), Q.IsPath ∧ d ≤ Q.length ∧
        ∀ z ∈ Q.support, z ∈ B := by
      by_cases hfwd : d ≤ (pv2 - pv1).val
      · obtain ⟨Q0, hQ0_path, hQ0_len, hQ0_supp⟩ :=
          dv_arc_path hC pv1 (pv2 - pv1).val (ZMod.val_lt _)
        have hend : dv C hC (pv1 + ((pv2 - pv1).val : ZMod C.length)) = b' 1 := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hpv2
        let Q : G.Walk (b' 0) (b' 1) := Q0.copy hpv1 hend
        have hQ_supp : Q.support = Q0.support := Walk.support_copy Q0 hpv1 hend
        have hQ_len : Q.length = Q0.length := Walk.length_copy Q0 hpv1 hend
        refine ⟨Q, by rw [Walk.isPath_def, hQ_supp]; exact hQ0_path.support_nodup,
          by rw [hQ_len, hQ0_len]; exact hfwd, fun z hz ↦ ?_⟩
        rw [hQ_supp] at hz
        obtain ⟨k, _, rfl⟩ := hQ0_supp z hz
        exact List.mem_toFinset.mpr (dv_mem_support hC _)
      · have hbwd : d ≤ (pv1 - pv2).val := by omega
        obtain ⟨Q0, hQ0_path, hQ0_len, hQ0_supp⟩ :=
          dv_arc_path hC pv2 (pv1 - pv2).val (ZMod.val_lt _)
        have hend : dv C hC (pv2 + ((pv1 - pv2).val : ZMod C.length)) = b' 0 := by
          rw [ZMod.natCast_zmod_val, add_sub_cancel]; exact hpv1
        let Q : G.Walk (b' 0) (b' 1) := Q0.reverse.copy hend hpv2
        have hQ_supp : Q.support = Q0.reverse.support := Walk.support_copy Q0.reverse hend hpv2
        have hQ_len : Q.length = Q0.reverse.length := Walk.length_copy Q0.reverse hend hpv2
        refine ⟨Q, by rw [Walk.isPath_def, hQ_supp]; exact hQ0_path.reverse.support_nodup,
          by rw [hQ_len, Walk.length_reverse, hQ0_len]; exact hbwd, fun z hz ↦ ?_⟩
        rw [hQ_supp, Walk.support_reverse, List.mem_reverse] at hz
        obtain ⟨k, _, rfl⟩ := hQ0_supp z hz
        exact List.mem_toFinset.mpr (dv_mem_support hC _)
    obtain ⟨Q, hQ_path, hQ_len, hQ_inB⟩ := hlong_arc
    have hP1Q_path : ((P' 0).append Q).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨(hP'_path 0).support_nodup, hQ_path.support_nodup.tail, fun u hu v hv huv ↦ ?_⟩
      subst huv
      have huB : u ∈ B := hQ_inB u (List.mem_of_mem_tail hv)
      have hu_eq : u = b' 0 := hP'_meet_B 0 u hu huB
      have hnd := hQ_path.support_nodup
      rw [← List.cons_head_tail Q.support_ne_nil, Walk.head_support, List.nodup_cons] at hnd
      exact hnd.1 (hu_eq ▸ hv)
    have hfull_path : (((P' 0).append Q).append (P' 1).reverse).IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hP1Q_path.support_nodup, (hP'_path 1).reverse.support_nodup.tail,
        fun u hu v hv huv ↦ ?_⟩
      subst huv
      have hv_supp : u ∈ (P' 1).support := by
        have := List.mem_of_mem_tail hv
        rwa [Walk.support_reverse, List.mem_reverse] at this
      have hu_ne_b1 : u ≠ b' 1 := by
        have hnd := (hP'_path 1).reverse.support_nodup
        rw [← List.cons_head_tail (P' 1).reverse.support_ne_nil, Walk.head_support,
          List.nodup_cons] at hnd
        rintro rfl; exact hnd.1 hv
      rw [Walk.support_append, List.mem_append] at hu
      rcases hu with hu0 | huQ
      · exact List.disjoint_left.mp hdisj' hu0 hv_supp
      · exact hu_ne_b1 (hP'_meet_B 1 u hv_supp (hQ_inB u (List.mem_of_mem_tail huQ)))
    have hfull_len : d ≤ (((P' 0).append Q).append (P' 1).reverse).length := by
      rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
      omega
    rcases Finset.mem_insert.mp (ha 0) with ha0x | ha0y
    · have ha1y : a 1 = y := by
        rcases Finset.mem_insert.mp (ha 1) with ha1x | h
        · exact (ha01 (ha0x.trans ha1x.symm)).elim
        · exact Finset.mem_singleton.mp h
      let W : G.Walk x y := (((P' 0).append Q).append (P' 1).reverse).copy ha0x ha1y
      have hW_supp : W.support = (((P' 0).append Q).append (P' 1).reverse).support :=
        Walk.support_copy _ _ _
      have hW_len : W.length = (((P' 0).append Q).append (P' 1).reverse).length :=
        Walk.length_copy _ _ _
      exact ⟨W, by rw [Walk.isPath_def, hW_supp]; exact hfull_path.support_nodup,
        hW_len ▸ hfull_len⟩
    · have ha0y' : a 0 = y := Finset.mem_singleton.mp ha0y
      have ha1x : a 1 = x := by
        rcases Finset.mem_insert.mp (ha 1) with h | h
        · exact h
        · exact (ha01 (ha0y'.trans (Finset.mem_singleton.mp h).symm)).elim
      let W : G.Walk x y := (((P' 0).append Q).append (P' 1).reverse).reverse.copy ha1x ha0y'
      have hW_supp : W.support = (((P' 0).append Q).append (P' 1).reverse).reverse.support :=
        Walk.support_copy _ _ _
      have hW_len : W.length = (((P' 0).append Q).append (P' 1).reverse).reverse.length :=
        Walk.length_copy _ _ _
      exact ⟨W, by rw [Walk.isPath_def, hW_supp]; exact hfull_path.reverse.support_nodup,
        by rw [hW_len, Walk.length_reverse]; exact hfull_len⟩

end UniversalPathBound

/-! ### 2. Threshold maximal block + branch map (or heavy `2`-connected block) -/

section ThresholdBlockBranch

/-- Helper: adding a vertex `v ∉ S` adjacent to at least `2` distinct vertices of a
`2`-vertex-connected induced subgraph `G[S]` preserves `2`-vertex-connectivity. -/
lemma isVertexConnected_two_insert_of_two_neighbors [DecidableEq V]
    {S : Finset V} (h2 : (G.induce (S : Set V)).IsVertexConnected 2)
    {v : V} (hv : v ∉ S) {u1 u2 : V} (hu1 : u1 ∈ S) (hu2 : u2 ∈ S) (hu12 : u1 ≠ u2)
    (hadj1 : G.Adj u1 v) (hadj2 : G.Adj v u2) :
    (G.induce ((insert v S : Finset V) : Set V)).IsVertexConnected 2 := by
  let P : G.Walk u1 u2 := Walk.cons hadj1 (Walk.cons hadj2 .nil)
  have hP_path : P.IsPath := by
    refine Walk.IsPath.cons (Walk.IsPath.cons Walk.IsPath.nil ?_) ?_
    · simp only [Walk.support_nil, List.mem_singleton]; exact hadj2.ne
    · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons]
      push Not; exact ⟨hadj1.ne, hu12, List.not_mem_nil⟩
  have hP_int : ∀ z ∈ P.support, z ≠ u1 → z ≠ u2 → z ∉ S := by
    intro z hz h1 h2'
    simp only [P, Walk.support_cons, Walk.support_nil, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact (h1 rfl).elim
    · exact hv
    · rcases hz with rfl | hz
      · exact (h2' rfl).elim
      · exact (List.not_mem_nil hz).elim
  have h2' := isVertexConnected_two_union_path h2 hu1 hu2 hu12 hP_path hP_int
  have hset : S ∪ P.support.toFinset = insert v S := by
    ext z
    simp only [P, Walk.support_cons, Walk.support_nil, List.toFinset_cons, List.toFinset_nil,
      Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro (hz | rfl | rfl | rfl)
      · exact Or.inr hz
      · exact Or.inr hu1
      · exact Or.inl rfl
      · exact Or.inr hu2
    · rintro (rfl | hz)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inl hz
  rwa [hset] at h2'

/-- **Threshold maximal `2`-connected block with external branch map**:
Given a longest cycle `D` in a finite simple graph `G`, a degree threshold `q ≥ 2`, and
`lam ≤ q + 2`, **either**:
1. `G` contains a `2`-vertex-connected induced block `S` on at least `lam` vertices with at most
   one vertex `c₀ ∈ S` of degree `< q` in `G[S]`, **or**
2. There exist a `2`-vertex-connected induced block `VB` containing `D.support`, an injective map
   `τ : VB → V`, and pairwise vertex-disjoint simple paths `T v : G.Walk v.1 (τ v)` meeting `VB`
   only at `v.1`, such that `∀ v : VB, (G.induce VB).degree v ≤ q → G.degree (τ v) ≤ q`. -/
theorem exists_maximal_block_branch_or_heavy_block
    [Fintype V] [DecidableRel G.Adj]
    {v₀ : V} {D : G.Walk v₀ v₀} (hD : D.IsCycle)
    {q lam : ℕ} (hq : 2 ≤ q) (hlam_le : lam ≤ q + 2) :
    (∃ (S : Finset V) (c₀ : ↥(S : Set V)),
      lam ≤ S.card ∧ (G.induce (S : Set V)).IsVertexConnected 2 ∧
      ∀ v : ↥(S : Set V), v ≠ c₀ → q ≤ (G.induce (S : Set V)).degree v) ∨
    (∃ (VB : Finset V) (τ : VB → V) (T : ∀ v : VB, G.Walk v.1 (τ v)),
      (∀ z ∈ D.support, z ∈ VB) ∧
      (G.induce (VB : Set V)).IsVertexConnected 2 ∧
      Function.Injective τ ∧
      (∀ v : VB, (T v).IsPath ∧ ∀ z ∈ (T v).support, z ∈ VB → z = v.1) ∧
      (∀ u v : VB, u ≠ v → (T u).support.Disjoint (T v).support) ∧
      (∀ v : VB, (G.induce (VB : Set V)).degree v ≤ q → G.degree (τ v) ≤ q)) := by
  classical
  let Dset : Finset V := D.support.toFinset
  let Blocks : Finset (Finset V) := Finset.univ.filter fun W : Finset V ↦
    Dset ⊆ W ∧ (G.induce (W : Set V)).IsVertexConnected 2
  have hBlocks_ne : Blocks.Nonempty :=
    ⟨Dset, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subset.rfl, isVertexConnected_two_of_cycle hD⟩⟩
  obtain ⟨VB, hVB_mem, hVB_max⟩ := Finset.exists_max_image Blocks Finset.card hBlocks_ne
  obtain ⟨hD_sub, hVB_2conn⟩ := (Finset.mem_filter.mp hVB_mem).2
  have huniq_attach : ∀ {u v : V}, u ∈ VB → v ∈ VB →
      ∀ {x y : V} (hx : x ∉ VB) (hy : y ∉ VB),
      G.Adj u x → G.Adj y v → (G.induce (VB : Set V)ᶜ).Reachable ⟨x, hx⟩ ⟨y, hy⟩ → u = v := by
    intro u v hu hv x y hx hy hux hyv hreach
    by_contra huv
    obtain ⟨p⟩ := hreach
    let pP := p.toPath
    let P0 : G.Walk x y := pP.1.map (Embedding.induce (G := G) (VB : Set V)ᶜ).toHom
    have hP0_path : P0.IsPath := pP.2.map Subtype.val_injective
    have hP0_out : ∀ z ∈ P0.support, z ∉ VB := by
      intro z hz
      obtain ⟨w, _, rfl⟩ := mem_support_map_induce_bridge hz
      exact w.2
    let P : G.Walk u v := Walk.cons hux (P0.concat hyv)
    have hP_path : P.IsPath := by
      have hP0c : (P0.concat hyv).IsPath := by
        rw [Walk.concat_eq_append, Walk.isPath_def, Walk.support_append, List.nodup_append]
        refine ⟨hP0_path.support_nodup, by simp, fun z hz w hw hzw ↦ ?_⟩
        subst hzw
        simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_singleton] at hw
        exact hP0_out z hz (hw ▸ hv)
      refine Walk.IsPath.cons hP0c fun hmem ↦ ?_
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmem | rfl
      · exact hP0_out u hmem hu
      · exact huv rfl
    have hP_int : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ VB := by
      intro z hz hzu hzv
      dsimp only [P] at hz
      rw [Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.mem_singleton] at hz
      rcases hz with rfl | hz
      · exact (hzu rfl).elim
      · rcases hz with hz0 | rfl
        · exact hP0_out z hz0
        · exact (hzv rfl).elim
    have h2' := isVertexConnected_two_union_path hVB_2conn hu hv huv hP_path hP_int
    let VB' : Finset V := VB ∪ P.support.toFinset
    have hVB'_mem : VB' ∈ Blocks :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hD_sub.trans Finset.subset_union_left, h2'⟩
    have hx_in : x ∈ VB' :=
      Finset.mem_union_right _
        (List.mem_toFinset.mpr (by simp [P, Walk.support_cons, Walk.support_concat]))
    have hlt : VB.card < VB'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_union_left, fun h ↦ hx (h ▸ hx_in)⟩)
    have hle := hVB_max VB' hVB'_mem
    omega
  let branch (v : VB) : Finset V :=
    insert v.1 (Finset.univ.filter fun x : V ↦
      ∃ (hx : x ∉ VB) (w : V) (hw : w ∉ VB),
        G.Adj v.1 w ∧ (G.induce (VB : Set V)ᶜ).Reachable ⟨w, hw⟩ ⟨x, hx⟩)
  have hv_mem_branch : ∀ v : VB, v.1 ∈ branch v := fun v ↦ Finset.mem_insert_self _ _
  have hbranch_meet_VB : ∀ (v : VB) (z : V), z ∈ branch v → z ∈ VB → z = v.1 := by
    intro v z hz hzVB
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · rfl
    · obtain ⟨hznot, _⟩ := (Finset.mem_filter.mp hz').2
      exact (hznot hzVB).elim
  have hbranch_disj : ∀ u v : VB, u ≠ v → Disjoint (branch u) (branch v) := by
    intro u v huv
    rw [Finset.disjoint_left]
    intro x hxu hxv
    by_cases hxVB : x ∈ VB
    · exact huv (Subtype.ext
        ((hbranch_meet_VB u x hxu hxVB).symm.trans (hbranch_meet_VB v x hxv hxVB)))
    · have hxu' := (Finset.mem_insert.mp hxu).resolve_left (fun h ↦ hxVB (h ▸ u.2))
      have hxv' := (Finset.mem_insert.mp hxv).resolve_left (fun h ↦ hxVB (h ▸ v.2))
      obtain ⟨hx1, w1, hw1, huw1, hr1⟩ := (Finset.mem_filter.mp hxu').2
      obtain ⟨hx2, w2, hw2, hvw2, hr2⟩ := (Finset.mem_filter.mp hxv').2
      exact huv (Subtype.ext (huniq_attach u.2 v.2 hw1 hw2 huw1 hvw2.symm (hr1.trans hr2.symm)))
  have hbranch_closed : ∀ (v : VB) (x : V), x ∈ branch v → x ≠ v.1 →
      ∀ y : V, G.Adj x y → y ∈ branch v := by
    intro v x hx hxv y hxy
    have hx' := (Finset.mem_insert.mp hx).resolve_left hxv
    obtain ⟨hx_out, w, hw_out, hvw, hreach⟩ := (Finset.mem_filter.mp hx').2
    by_cases hyVB : y ∈ VB
    · exact (huniq_attach v.2 hyVB hw_out hx_out hvw hxy hreach) ▸ hv_mem_branch v
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyVB, w, hw_out,
        hvw, hreach.trans ⟨Walk.cons (show (G.induce (VB : Set V)ᶜ).Adj
          ⟨x, hx_out⟩ ⟨y, hyVB⟩ from hxy) .nil⟩⟩)
  -- Either some `v : VB` has an exterior branch whose vertices all have degree `≥ q + 1`,
  -- yielding a heavy `2`-connected block on `≥ lam` vertices; or every `v : VB` has a branch path
  -- to a vertex of degree `≤ q` whenever `deg_{VB}(v) ≤ q`.
  by_cases hheavy : ∃ (v : VB), (branch v).erase v.1 ≠ ∅ ∧
      ∀ x ∈ (branch v).erase v.1, q + 1 ≤ G.degree x
  · left
    obtain ⟨v, hne, hall⟩ := hheavy
    obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hne
    let Bext : Finset V := (branch v).erase v.1
    let Gext := G.induce (Bext : Set V)
    let K : Finset V := Bext.filter fun x ↦ ∃ hx : x ∈ Bext, Gext.Reachable ⟨x₀, hx₀⟩ ⟨x, hx⟩
    have hK_sub : K ⊆ Bext := Finset.filter_subset _ Bext
    have hK_closed : ∀ x ∈ K, ∀ y ∈ Bext, G.Adj x y → y ∈ K := by
      intro x hx y hy hxy
      obtain ⟨hxB, hr⟩ := (Finset.mem_filter.mp hx).2
      exact Finset.mem_filter.mpr ⟨hy, hy, hr.trans ⟨Walk.cons (show Gext.Adj ⟨x, hxB⟩ ⟨y, hy⟩ from
        hxy) .nil⟩⟩
    have hK_conn : (G.induce (K : Set V)).Connected := by
      have : Nonempty ↥(K : Set V) :=
        ⟨⟨x₀, Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩⟩⟩
      refine ⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
      obtain ⟨hxB, hrx⟩ := (Finset.mem_filter.mp hx).2
      obtain ⟨hyB, hry⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := hrx.symm.trans hry
      refine ⟨(p.map (Embedding.induce _).toHom).induce (K : Set V) fun z hz ↦ ?_⟩
      obtain ⟨w, hw, rfl⟩ := mem_support_map_induce_bridge hz
      exact Finset.mem_filter.mpr ⟨w.2, w.2, hrx.trans ⟨p.takeUntil w hw⟩⟩
    have hK_deg : ∀ x : ↥(K : Set V), q ≤ (G.induce (K : Set V)).degree x := by
      intro x
      have hxB : x.1 ∈ Bext := hK_sub x.2
      have hx_br : x.1 ∈ branch v := Finset.mem_of_mem_erase hxB
      have hx_ne : x.1 ≠ v.1 := Finset.ne_of_mem_erase hxB
      have hsub : G.neighborFinset x.1 ⊆
          insert v.1 (((G.induce (K : Set V)).neighborFinset x).map
            (Function.Embedding.subtype _)) := by
        intro y hy
        have hxy : G.Adj x.1 y := (G.mem_neighborFinset x.1 y).mp hy
        by_cases hyv : y = v.1
        · exact Finset.mem_insert.mpr (Or.inl hyv)
        · have hy_br : y ∈ branch v := hbranch_closed v x.1 hx_br hx_ne y hxy
          have hyB : y ∈ Bext := Finset.mem_erase.mpr ⟨hyv, hy_br⟩
          have hyK : y ∈ K := hK_closed x.1 x.2 y hyB hxy
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
            ⟨⟨y, hyK⟩, ((G.induce (K : Set V)).mem_neighborFinset x ⟨y, hyK⟩).mpr hxy, rfl⟩)
      have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
      have hdx := hall x.1 hxB
      omega
    have hK_card2 : 2 ≤ Fintype.card ↥(K : Set V) := by
      have hx₀K : x₀ ∈ K := Finset.mem_filter.mpr ⟨hx₀, hx₀, Reachable.refl _⟩
      have h1 := hK_deg ⟨x₀, hx₀K⟩
      have h2' := (G.induce (K : Set V)).degree_lt_card_verts ⟨x₀, hx₀K⟩
      omega
    obtain ⟨S', c₀', hc₀'_S', hS'_card2, hS'_closed, hS'_type⟩ :=
      exists_end_block_of_connected hK_conn hK_card2
    let S : Finset V := S'.image Subtype.val
    have hS_card : S.card = S'.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS_sub_K : S ⊆ K := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨w, _, rfl⟩
      exact w.2
    have hc₀_in_S : c₀'.1 ∈ S := Finset.mem_image.mpr ⟨c₀', hc₀'_S', rfl⟩
    -- Every `x ∈ S \ {c₀'.1}` has `deg_{G[S]}(x) = deg_{G[K]}(x) ≥ q`.
    have hS_deg : ∀ x : ↥(S : Set V), x ≠ ⟨c₀'.1, hc₀_in_S⟩ →
        q ≤ (G.induce (S : Set V)).degree x := by
      intro x hx_ne
      have hxK : x.1 ∈ K := hS_sub_K x.2
      have hxS' : (⟨x.1, hxK⟩ : ↥(K : Set V)) ∈ S' := by
        rcases Finset.mem_image.mp x.2 with ⟨w, hw, hwx⟩
        have hw_eq : w = ⟨x.1, hxK⟩ := Subtype.ext hwx
        exact hw_eq ▸ hw
      have hx_ne' : (⟨x.1, hxK⟩ : ↥(K : Set V)) ≠ c₀' := fun h ↦
        hx_ne (Subtype.ext (congrArg (fun z : ↥(K : Set V) ↦ z.1) h))
      have hsub : ((G.induce (K : Set V)).neighborFinset ⟨x.1, hxK⟩).map
            (Function.Embedding.subtype _) ⊆
          ((G.induce (S : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
        intro y hy
        rcases Finset.mem_map.mp hy with ⟨w, hw, rfl⟩
        have hxw : (G.induce (K : Set V)).Adj ⟨x.1, hxK⟩ w :=
          ((G.induce (K : Set V)).mem_neighborFinset _ _).mp hw
        have hwS' : w ∈ S' := hS'_closed ⟨x.1, hxK⟩ hxS' hx_ne' w hxw
        have hwS : w.1 ∈ S := Finset.mem_image.mpr ⟨w, hwS', rfl⟩
        exact Finset.mem_map.mpr
          ⟨⟨w.1, hwS⟩, ((G.induce (S : Set V)).mem_neighborFinset x ⟨w.1, hwS⟩).mpr hxw, rfl⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree,
        card_neighborFinset_eq_degree] at hcard
      exact (hK_deg ⟨x.1, hxK⟩).trans hcard
    have hcardS : Fintype.card ↥(S : Set V) = S.card := by simp [Fintype.card_coe]
    have hS_gt2 : 3 ≤ S.card := by
      have hex : ∃ x : ↥(S : Set V), x ≠ ⟨c₀'.1, hc₀_in_S⟩ := by
        by_contra hnone; push Not at hnone
        have : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦ by
          have ha' := congrArg (fun z : ↥(S : Set V) ↦ z.1) (hnone ⟨a, ha⟩)
          have hb' := congrArg (fun z : ↥(S : Set V) ↦ z.1) (hnone ⟨b, hb⟩)
          exact ha'.trans hb'.symm
        omega
      obtain ⟨x, hx⟩ := hex
      have hd := hS_deg x hx
      have hlt := (G.induce (S : Set V)).degree_lt_card_verts x
      omega
    have hS_2conn : (G.induce (S : Set V)).IsVertexConnected 2 := by
      rcases hS'_type with ⟨h2c, _⟩ | h2S'
      · omega
      · let e : (G.induce (K : Set V)).induce (S' : Set ↥(K : Set V)) ≃g G.induce (S : Set V) :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun x ↦ ⟨⟨x.1, hS_sub_K x.2⟩, by
              rcases Finset.mem_image.mp x.2 with ⟨w, hw, hwx⟩
              have hw_eq : w = ⟨x.1, hS_sub_K x.2⟩ := Subtype.ext hwx
              exact hw_eq ▸ hw⟩
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_rel_iff' := Iff.rfl }
        exact e.symm.isVertexConnected_iff.mp h2S'
    have hS_ge_q1 : q + 1 ≤ S.card := by
      have hex : ∃ x : ↥(S : Set V), x ≠ ⟨c₀'.1, hc₀_in_S⟩ := by
        by_contra hnone; push Not at hnone
        have : S.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb ↦
          (congrArg (fun z : ↥(S : Set V) ↦ z.1) (hnone ⟨a, ha⟩)).trans
            (congrArg (fun z : ↥(S : Set V) ↦ z.1) (hnone ⟨b, hb⟩)).symm
        omega
      obtain ⟨x, hx⟩ := hex
      have hd := hS_deg x hx
      have hlt := (G.induce (S : Set V)).degree_lt_card_verts x
      omega
    by_cases hS_lam : lam ≤ S.card
    · exact ⟨S, ⟨c₀'.1, hc₀_in_S⟩, hS_lam, hS_2conn, hS_deg⟩
    · have hS_eq : S.card = q + 1 := by omega
      have hv_not_S : v.1 ∉ S := fun hvS ↦ (Finset.ne_of_mem_erase (hK_sub (hS_sub_K hvS))) rfl
      have hv_adj_all : ∀ x ∈ S.erase c₀'.1, G.Adj x v.1 := by
        intro x hx
        have hxS : x ∈ S := Finset.mem_of_mem_erase hx
        have hx_ne : (⟨x, hxS⟩ : ↥(S : Set V)) ≠ ⟨c₀'.1, hc₀_in_S⟩ := fun h ↦
          Finset.ne_of_mem_erase hx (congrArg (fun z : ↥(S : Set V) ↦ z.1) h)
        have hxK : x ∈ K := hS_sub_K hxS
        have hxB : x ∈ Bext := hK_sub hxK
        have hxS' : (⟨x, hxK⟩ : ↥(K : Set V)) ∈ S' := by
          rcases Finset.mem_image.mp hxS with ⟨w, hw, hwx⟩
          have hw_eq : w = ⟨x, hxK⟩ := Subtype.ext hwx
          exact hw_eq ▸ hw
        have hx_ne' : (⟨x, hxK⟩ : ↥(K : Set V)) ≠ c₀' := fun h ↦
          hx_ne (Subtype.ext (congrArg (fun z : ↥(K : Set V) ↦ z.1) h))
        by_contra hnot
        have hsub : G.neighborFinset x ⊆
            ((G.induce (S : Set V)).neighborFinset ⟨x, hxS⟩).map
              (Function.Embedding.subtype _) := by
          intro y hy
          have hxy : G.Adj x y := (G.mem_neighborFinset x y).mp hy
          have hyv : y ≠ v.1 := fun h ↦ hnot (h ▸ hxy)
          have hy_br : y ∈ branch v :=
            hbranch_closed v x (Finset.mem_of_mem_erase hxB) (Finset.ne_of_mem_erase hxB) y hxy
          have hyB : y ∈ Bext := Finset.mem_erase.mpr ⟨hyv, hy_br⟩
          have hyK : y ∈ K := hK_closed x hxK y hyB hxy
          have hyS' : (⟨y, hyK⟩ : ↥(K : Set V)) ∈ S' := hS'_closed ⟨x, hxK⟩ hxS' hx_ne' ⟨y, hyK⟩ hxy
          have hyS : y ∈ S := Finset.mem_image.mpr ⟨⟨y, hyK⟩, hyS', rfl⟩
          exact Finset.mem_map.mpr
            ⟨⟨y, hyS⟩, ((G.induce (S : Set V)).mem_neighborFinset ⟨x, hxS⟩ ⟨y, hyS⟩).mpr hxy, rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard
        have hlt := (G.induce (S : Set V)).degree_lt_card_verts ⟨x, hxS⟩
        have hdx := hall x hxB
        omega
      have herase_card : (S.erase c₀'.1).card = q := by
        rw [Finset.card_erase_of_mem hc₀_in_S]; omega
      have htwo : 1 < (S.erase c₀'.1).card := by omega
      obtain ⟨u1, hu1, u2, hu2, hu12⟩ := Finset.one_lt_card.mp htwo
      let Sv : Finset V := insert v.1 S
      have hSv_card : lam ≤ Sv.card := by
        rw [Finset.card_insert_of_notMem hv_not_S]; omega
      have hSv_2conn : (G.induce (Sv : Set V)).IsVertexConnected 2 :=
        isVertexConnected_two_insert_of_two_neighbors hS_2conn hv_not_S
          (Finset.mem_of_mem_erase hu1) (Finset.mem_of_mem_erase hu2) hu12
          (hv_adj_all u1 hu1) (hv_adj_all u2 hu2).symm
      have hc₀_in_Sv : c₀'.1 ∈ Sv := Finset.mem_insert_of_mem hc₀_in_S
      refine ⟨Sv, ⟨c₀'.1, hc₀_in_Sv⟩, hSv_card, hSv_2conn, fun x hx_ne ↦ ?_⟩
      by_cases hxv : x.1 = v.1
      · have hsub : S.erase c₀'.1 ⊆
            ((G.induce (Sv : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
          intro u hu
          have huS : u ∈ S := Finset.mem_of_mem_erase hu
          have huSv : u ∈ Sv := Finset.mem_insert_of_mem huS
          have hxu : G.Adj x.1 u := by rw [hxv]; exact (hv_adj_all u hu).symm
          exact Finset.mem_map.mpr
            ⟨⟨u, huSv⟩, ((G.induce (Sv : Set V)).mem_neighborFinset x ⟨u, huSv⟩).mpr hxu, rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, card_neighborFinset_eq_degree, herase_card] at hcard
        exact hcard
      · have hxS : x.1 ∈ S := (Finset.mem_insert.mp x.2).resolve_left hxv
        have hx_neS : (⟨x.1, hxS⟩ : ↥(S : Set V)) ≠ ⟨c₀'.1, hc₀_in_S⟩ := fun h ↦
          hx_ne (Subtype.ext (congrArg (fun z : ↥(S : Set V) ↦ z.1) h))
        have hsub : ((G.induce (S : Set V)).neighborFinset ⟨x.1, hxS⟩).map
              (Function.Embedding.subtype _) ⊆
            ((G.induce (Sv : Set V)).neighborFinset x).map (Function.Embedding.subtype _) := by
          intro u hu
          rcases Finset.mem_map.mp hu with ⟨w, hw, rfl⟩
          have hxw : G.Adj x.1 w.1 := ((G.induce (S : Set V)).mem_neighborFinset _ _).mp hw
          have hwSv : w.1 ∈ Sv := Finset.mem_insert_of_mem w.2
          exact Finset.mem_map.mpr
            ⟨⟨w.1, hwSv⟩, ((G.induce (Sv : Set V)).mem_neighborFinset x ⟨w.1, hwSv⟩).mpr hxw, rfl⟩
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_map, Finset.card_map, card_neighborFinset_eq_degree,
          card_neighborFinset_eq_degree] at hcard
        exact (hS_deg ⟨x.1, hxS⟩ hx_neS).trans hcard
  · right
    push Not at hheavy
    have hex_path : ∀ v : VB,
        ∃ (t : V) (P : G.Walk v.1 t), P.IsPath ∧ (∀ z ∈ P.support, z ∈ branch v) ∧
          ((G.induce (VB : Set V)).degree v ≤ q → G.degree t ≤ q) := by
      intro v
      by_cases hemp : (branch v).erase v.1 = ∅
      · refine ⟨v.1, .nil, Walk.IsPath.nil, fun z hz ↦ ?_, fun hdegB ↦ ?_⟩
        · simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hv_mem_branch v
        · have hsub : G.neighborFinset v.1 ⊆
              ((G.induce (VB : Set V)).neighborFinset v).map (Function.Embedding.subtype _) := by
            intro w hw
            have hadj : G.Adj v.1 w := (G.mem_neighborFinset v.1 w).mp hw
            have hwVB : w ∈ VB := by
              by_contra hw_out
              have hw_br : w ∈ branch v := Finset.mem_insert_of_mem
                (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, hw_out, w, hw_out, hadj, Reachable.refl _⟩)
              have hw_er : w ∈ (branch v).erase v.1 :=
                Finset.mem_erase.mpr ⟨hadj.ne.symm, hw_br⟩
              rw [hemp] at hw_er; exact Finset.notMem_empty _ hw_er
            exact Finset.mem_map.mpr
              ⟨⟨w, hwVB⟩, ((G.induce (VB : Set V)).mem_neighborFinset v ⟨w, hwVB⟩).mpr hadj, rfl⟩
          have hcard := Finset.card_le_card hsub
          rw [Finset.card_map, card_neighborFinset_eq_degree,
            card_neighborFinset_eq_degree] at hcard
          omega
      · obtain ⟨x, hx_er, hx_deg⟩ := hheavy v (Finset.nonempty_iff_ne_empty.mpr hemp)
        have hx_br : x ∈ branch v := Finset.mem_of_mem_erase hx_er
        have hx_ne : x ≠ v.1 := Finset.ne_of_mem_erase hx_er
        have hx_filt := (Finset.mem_insert.mp hx_br).resolve_left hx_ne
        obtain ⟨hx_out, w, hw_out, hvw, hreach⟩ := (Finset.mem_filter.mp hx_filt).2
        obtain ⟨p⟩ := hreach
        let pP := p.toPath
        let P0 : G.Walk w x := pP.1.map (Embedding.induce (G := G) (VB : Set V)ᶜ).toHom
        have hP0_path : P0.IsPath := pP.2.map Subtype.val_injective
        have hP0_in : ∀ z ∈ P0.support, z ∈ branch v ∧ z ∉ VB := by
          intro z hz
          obtain ⟨y, hy, rfl⟩ := mem_support_map_induce_bridge hz
          have hy_reach : (G.induce (VB : Set V)ᶜ).Reachable ⟨w, hw_out⟩ y :=
            ⟨pP.1.takeUntil y hy⟩
          exact ⟨Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2, w, hw_out, hvw, hy_reach⟩), y.2⟩
        let P : G.Walk v.1 x := Walk.cons hvw P0
        have hP_path : P.IsPath :=
          Walk.IsPath.cons hP0_path fun hmem ↦ (hP0_in v.1 hmem).2 v.2
        refine ⟨x, P, hP_path, fun z hz ↦ ?_, fun _ ↦ by omega⟩
        simp only [P, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz0
        · exact hv_mem_branch v
        · exact (hP0_in z hz0).1
    let τ : VB → V := fun v ↦ (hex_path v).choose
    let T : ∀ v : VB, G.Walk v.1 (τ v) := fun v ↦ (hex_path v).choose_spec.choose
    have hT_spec : ∀ v : VB, (T v).IsPath ∧ (∀ z ∈ (T v).support, z ∈ branch v) ∧
        ((G.induce (VB : Set V)).degree v ≤ q → G.degree (τ v) ≤ q) :=
      fun v ↦ (hex_path v).choose_spec.choose_spec
    refine ⟨VB, τ, T, fun z hz ↦ hD_sub (List.mem_toFinset.mpr hz), hVB_2conn, ?_, ?_, ?_, ?_⟩
    · intro u v huv
      by_contra hne
      have hu_in : τ u ∈ branch u := (hT_spec u).2.1 (τ u) (T u).end_mem_support
      have hv_in : τ v ∈ branch v := (hT_spec v).2.1 (τ v) (T v).end_mem_support
      exact Finset.disjoint_left.mp (hbranch_disj u v hne) hu_in (huv ▸ hv_in)
    · intro v
      exact ⟨(hT_spec v).1, fun z hz hzVB ↦ hbranch_meet_VB v z ((hT_spec v).2.1 z hz) hzVB⟩
    · intro u v huv
      rw [List.disjoint_left]
      intro z hzu hzv
      exact Finset.disjoint_left.mp (hbranch_disj u v huv)
        ((hT_spec u).2.1 z hzu) ((hT_spec v).2.1 z hzv)
    · intro v hdegB
      exact (hT_spec v).2.2 hdegB

end ThresholdBlockBranch

end PaperLib.SimpleGraph
