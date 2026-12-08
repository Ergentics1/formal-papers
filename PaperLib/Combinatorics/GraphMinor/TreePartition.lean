module

public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import Mathlib.Combinatorics.SimpleGraph.Copy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree-Partitions and Strong-Product Embeddings of Bounded-Degree, Bounded-Treewidth Graphs

This module proves the weighted forest separator lemma and the Ding–Oporowski–Wood bounded-degree
tree-partition embedding theorem under standard Lean axioms: every finite simple graph `H` of
maximum degree at most `d` and treewidth at most `t` embeds into the strong product `T ⊠ K_w` of a
bounded-degree tree `T` with a complete graph `K_w`, where `w = (4 * d ^ 2 + 2 * d) * (t + 1)` and
`Δ(T) ≤ d * w + 3`.

## Main definitions

* `PaperLib.SimpleGraph.strongProdComplete`: the strong product `T ⊠ K_w` on `I × Fin w`.

## Main results

* `PaperLib.SimpleGraph.strongProdComplete_adj`: adjacency characterization of `strongProdComplete`.
* `PaperLib.SimpleGraph.exists_acyclic_separator_of_weight`: weighted separator lemma for finite
  acyclic graphs.
* `PaperLib.SimpleGraph.exists_tree_strongProdComplete_embedding_of_treewidth_le`: Ding–Oporowski–
  Wood bounded-degree tree-partition embedding into `T ⊠ K_w`.

## References

* G. Ding and B. Oporowski, *Some results on tree decompositions of graphs*, J. Graph Theory
  **20** (1995), no. 4, 481–499, doi:10.1002/jgt.3190200412.
* D. R. Wood, *On tree-partition-width*, European J. Combin. **30** (2009), no. 5, 1245–1253,
  doi:10.1016/j.ejc.2008.11.010.
-/

public section

open Finset

namespace PaperLib.SimpleGraph

/-! ### 1. Strong Product with a Complete Graph -/

/-- The strong product `T ⊠ K_w` on `I × Fin w`: `(u, a)` and `(v, b)` are adjacent iff either
`u = v ∧ a ≠ b` or `T.Adj u v`. -/
def strongProdComplete {I : Type*} (T : SimpleGraph I) (w : ℕ) : SimpleGraph (I × Fin w) where
  Adj x y := (x.fst = y.fst ∧ x.snd ≠ y.snd) ∨ T.Adj x.fst y.fst
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | huv
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr huv.symm⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, haa⟩ | huu
    · exact haa rfl
    · exact T.loopless.irrefl x.fst huu⟩

/-- Adjacency characterization of `strongProdComplete`. -/
@[simp]
theorem strongProdComplete_adj {I : Type*} (T : SimpleGraph I) (w : ℕ)
    (x y : I × Fin w) :
    (strongProdComplete T w).Adj x y ↔
      (x.fst = y.fst ∧ x.snd ≠ y.snd) ∨ T.Adj x.fst y.fst := Iff.rfl

/-! ### 2. Weighted Forest Separator Lemma -/

section ForestSeparator

private lemma isAcyclic_induce {I : Type*} {F : SimpleGraph I} (hF : F.IsAcyclic) (S : Set I) :
    (F.induce S).IsAcyclic := by
  intro _ c hc
  let ι : F.induce S →g F := { toFun := Subtype.val, map_rel' := fun h ↦ h }
  exact hF (c.map ι) (hc.map Subtype.coe_injective)

private lemma isTree_induce_connectedComponent {I : Type*} {F : SimpleGraph I} (hF : F.IsAcyclic)
    (C : F.ConnectedComponent) : (F.induce C.supp).IsTree := by
  classical
  obtain ⟨u₀, hu₀⟩ := C.nonempty_supp
  refine ⟨@SimpleGraph.Connected.mk _ _ ?_ ⟨⟨u₀, hu₀⟩⟩, isAcyclic_induce hF C.supp⟩
  intro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  refine ⟨p.induce C.supp (fun w hw ↦ ?_)⟩
  exact (SimpleGraph.ConnectedComponent.sound (p.takeUntil w hw).reachable.symm).trans hu

private lemma subtree_child_closed {J : Type*} {T : SimpleGraph J} (hT : T.IsTree) (r u : J)
    {c v w : J} (hc_adj : T.Adj u c) (huc : u ≠ c)
    (hp_ru : ∀ p : T.Walk r c, p.IsPath → u ∈ p.support)
    (hv : ∀ p : T.Walk r v, p.IsPath → c ∈ p.support)
    (hvw : T.Adj v w) (hwu : w ≠ u) :
    ∀ q : T.Walk r w, q.IsPath → c ∈ q.support := by
  classical
  obtain ⟨pv, hpv, -⟩ := hT.existsUnique_path r v
  have hcv : c ∈ pv.support := hv pv hpv
  intro q hq
  by_cases hwin : w ∈ pv.support
  · have hq_eq : q = pv.takeUntil w hwin :=
      (hT.existsUnique_path r w).unique hq (hpv.takeUntil hwin)
    rw [hq_eq]
    have hdrop_eq : pv.dropUntil w hwin =
        SimpleGraph.Walk.cons hvw.symm SimpleGraph.Walk.nil :=
      (hT.existsUnique_path w v).unique (hpv.dropUntil hwin)
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [hvw.ne.symm]))
    by_contra hc_not
    have hsplit := SimpleGraph.Walk.take_spec pv hwin
    have hmem_app : c ∈ ((pv.takeUntil w hwin).append (pv.dropUntil w hwin)).support := by
      rw [hsplit]; exact hcv
    rw [SimpleGraph.Walk.support_append, List.mem_append, hdrop_eq] at hmem_app
    rcases hmem_app with hc1 | hc2
    · exact hc_not hc1
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_singleton] at hc2
      subst hc2
      have hu_in_pv : u ∈ pv.support := hp_ru pv hpv
      have hdrop_u : pv.dropUntil u hu_in_pv =
          SimpleGraph.Walk.cons hc_adj SimpleGraph.Walk.nil :=
        (hT.existsUnique_path u c).unique (hpv.dropUntil hu_in_pv)
          (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simp [huc]))
      have hsplit_u := SimpleGraph.Walk.take_spec pv hu_in_pv
      have hsup_eq : (pv.takeUntil w hwin).support ++ [c] =
          (pv.takeUntil u hu_in_pv).support ++ [c] := by
        have h1 : pv.support = (pv.takeUntil w hwin).support ++ [c] := by
          conv_lhs => rw [← hsplit]
          rw [SimpleGraph.Walk.support_append, hdrop_eq]; rfl
        have h2 : pv.support = (pv.takeUntil u hu_in_pv).support ++ [c] := by
          conv_lhs => rw [← hsplit_u]
          rw [SimpleGraph.Walk.support_append, hdrop_u]; rfl
        exact h1.symm.trans h2
      have hsup_take := List.append_inj_left' hsup_eq rfl
      have hlast : (pv.takeUntil w hwin).support.getLast (SimpleGraph.Walk.support_ne_nil _) =
          (pv.takeUntil u hu_in_pv).support.getLast (SimpleGraph.Walk.support_ne_nil _) := by
        simp only [hsup_take]
      rw [SimpleGraph.Walk.getLast_support, SimpleGraph.Walk.getLast_support] at hlast
      exact hwu hlast
  · have hpvw : (pv.concat hvw).IsPath := hpv.concat hwin hvw
    have hq_eq : q = pv.concat hvw := (hT.existsUnique_path r w).unique hq hpvw
    rw [hq_eq, SimpleGraph.Walk.support_concat]
    exact List.mem_append_left _ hcv

private lemma tree_parent_mem_of_not_eq_root {J : Type*} {T : SimpleGraph J} (hT : T.IsTree)
    (r u v : J) (huv : u ≠ v)
    (hv : ∀ p : T.Walk r v, p.IsPath → u ∈ p.support) :
    ∃ c : J, T.Adj u c ∧ u ≠ c ∧
      (∀ p : T.Walk r c, p.IsPath → u ∈ p.support) ∧
      (∀ p : T.Walk r v, p.IsPath → c ∈ p.support) := by
  classical
  obtain ⟨pv, hpv, -⟩ := hT.existsUnique_path r v
  have hu_mem : u ∈ pv.support := hv pv hpv
  cases hd_eq : pv.dropUntil u hu_mem with
  | nil => exact absurd rfl huv
  | @cons _ c _ huc_adj tail =>
    refine ⟨c, huc_adj, huc_adj.ne, ?_, ?_⟩
    · intro pc hpc
      have hsplit := SimpleGraph.Walk.take_spec pv hu_mem
      have hpu_path : (pv.takeUntil u hu_mem).IsPath := hpv.takeUntil hu_mem
      have hc_not_take : c ∉ (pv.takeUntil u hu_mem).support := by
        intro hc_mem
        have hnd : pv.support.Nodup := hpv.support_nodup
        rw [← hsplit, SimpleGraph.Walk.support_append, hd_eq] at hnd
        exact List.disjoint_of_nodup_append hnd hc_mem (by simp)
      have hpc_eq : pc = (pv.takeUntil u hu_mem).concat huc_adj :=
        (hT.existsUnique_path r c).unique hpc (hpu_path.concat hc_not_take huc_adj)
      rw [hpc_eq, SimpleGraph.Walk.support_concat]
      exact List.mem_append_left _ (SimpleGraph.Walk.end_mem_support _)
    · intro pv' hpv'
      rw [(hT.existsUnique_path r v).unique hpv' hpv]
      have hsplit := SimpleGraph.Walk.take_spec pv hu_mem
      rw [← hsplit, SimpleGraph.Walk.support_append, hd_eq]
      exact List.mem_append_right _ (by simp)

/-- **Weighted Forest Separator Lemma**: in any finite acyclic graph `F : SimpleGraph I` with
vertex weights `wt : I → ℕ` and threshold `L : ℕ`, there exists `Q : Finset I` with
`Q.card * L ≤ ∑ x, wt x` such that every connected component of `F.induce (Qᶜ : Set I)` has total
weight strictly less than `L`. -/
theorem exists_acyclic_separator_of_weight {I : Type*} [Fintype I] {F : SimpleGraph I}
    (hF : F.IsAcyclic) (wt : I → ℕ) (L : ℕ) :
    ∃ Q : Finset I,
      Q.card * L ≤ ∑ x : I, wt x ∧
      ∀ C : (F.induce ((Q : Set I)ᶜ)).ConnectedComponent,
        ∀ S : Finset {x : I // x ∉ Q},
          (∀ x ∈ S, (F.induce ((Q : Set I)ᶜ)).connectedComponentMk x = C) →
          (∑ x ∈ S, wt x.val) < L := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    by_cases hbig : ∃ C : F.ConnectedComponent,
        L ≤ ∑ x ∈ Finset.univ.filter (fun x : I ↦ F.connectedComponentMk x = C), wt x
    · obtain ⟨C₀, hC₀⟩ := hbig
      let J := C₀.supp
      let T := F.induce J
      have hT : T.IsTree := isTree_induce_connectedComponent hF C₀
      obtain ⟨r₀, hr₀⟩ := C₀.nonempty_supp
      let r : J := ⟨r₀, hr₀⟩
      let sub : J → Finset J := fun u ↦
        Finset.univ.filter (fun v : J ↦ ∀ p : T.Walk r v, p.IsPath → u ∈ p.support)
      have hsub_self : ∀ u : J, u ∈ sub u := fun u ↦ by
        simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and]
        intro p _; exact SimpleGraph.Walk.end_mem_support p
      have hsub_r : sub r = Finset.univ := by
        ext v
        simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        intro p _; exact SimpleGraph.Walk.start_mem_support p
      have hwt_r : L ≤ ∑ x ∈ sub r, wt x.val := by
        rw [hsub_r]
        have hbij : ∑ x : J, wt x.val =
            ∑ x ∈ Finset.univ.filter (fun x : I ↦ F.connectedComponentMk x = C₀), wt x := by
          refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun y hy ↦ ⟨⟨y, (Finset.mem_filter.mp hy).right⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩
        rw [hbij]; exact hC₀
      let heavy : Finset J := Finset.univ.filter (fun u : J ↦ L ≤ ∑ x ∈ sub u, wt x.val)
      have hheavy_ne : heavy.Nonempty := ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwt_r⟩⟩
      obtain ⟨u, hu_mem, hu_min⟩ := Finset.exists_min_image heavy (fun x ↦ (sub x).card) hheavy_ne
      have hu_heavy : L ≤ ∑ x ∈ sub u, wt x.val := (Finset.mem_filter.mp hu_mem).right
      let S_I : Finset I := (sub u).map ⟨Subtype.val, Subtype.coe_injective⟩
      have hu_in_SI : u.val ∈ S_I := Finset.mem_map.mpr ⟨u, hsub_self u, rfl⟩
      let I' := {x : I // x ∉ S_I}
      have hcard_lt : Fintype.card I' < n := by
        rw [← hn, Fintype.card_subtype, ← Finset.card_univ]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
        exact ⟨u.val, Finset.mem_univ _, by simp [hu_in_SI]⟩
      let F' : SimpleGraph I' := F.induce ((S_I : Set I)ᶜ)
      have hF' : F'.IsAcyclic := isAcyclic_induce hF _
      obtain ⟨Q', hQ'_card, hQ'_comp⟩ :=
        ih (Fintype.card I') hcard_lt hF' (fun x : I' ↦ wt x.val) rfl
      let Q : Finset I := insert u.val (Q'.map ⟨Subtype.val, Subtype.coe_injective⟩)
      have hu_not_Q' : u.val ∉ Q'.map ⟨Subtype.val, Subtype.coe_injective⟩ := by
        intro hmem
        rcases Finset.mem_map.mp hmem with ⟨x, -, hx⟩
        change x.val = u.val at hx
        exact x.property (by rw [hx]; exact hu_in_SI)
      refine ⟨Q, ?_, ?_⟩
      · have hQ_card : Q.card = Q'.card + 1 := by
          rw [Finset.card_insert_of_notMem hu_not_Q', Finset.card_map]
        have hsum_SI : ∑ x ∈ S_I, wt x = ∑ x ∈ sub u, wt x.val := by
          rw [Finset.sum_map]; rfl
        have hsum_I' : ∑ x : I', wt x.val = ∑ x ∈ Finset.univ \ S_I, wt x := by
          refine Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
            (fun y hy ↦ ⟨⟨y, (Finset.mem_sdiff.mp hy).right⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ ↦ rfl)
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, x.property⟩
        have hsum_split : ∑ x ∈ Finset.univ \ S_I, wt x + ∑ x ∈ S_I, wt x = ∑ x : I, wt x :=
          Finset.sum_sdiff (Finset.subset_univ S_I)
        rw [hQ_card, add_mul, one_mul]
        linarith
      · intro C S hS
        obtain ⟨⟨v, hv_notQ⟩, hv_eq⟩ := C.nonempty_supp
        let compSet : Finset I := S.map ⟨Subtype.val, Subtype.coe_injective⟩
        have hsum_compSet : ∑ x ∈ S, wt x.val = ∑ x ∈ compSet, wt x := by
          rw [Finset.sum_map]; rfl
        rw [hsum_compSet]
        by_cases hv_in_SI : v ∈ S_I
        · rcases Finset.mem_map.mp hv_in_SI with ⟨vJ, hvJ_sub, hvJ_eq⟩
          have hvJ_ne_u : u ≠ vJ := fun h ↦
            hv_notQ (by rw [← hvJ_eq, ← h]; exact Finset.mem_insert_self _ _)
          have hvJ_prop : ∀ p : T.Walk r vJ, p.IsPath → u ∈ p.support :=
            (Finset.mem_filter.mp hvJ_sub).right
          obtain ⟨c, huc_adj, huc_ne, hc_u, hvJ_c⟩ :=
            tree_parent_mem_of_not_eq_root hT r u vJ hvJ_ne_u hvJ_prop
          have hcomp_sub : compSet ⊆ (sub c).map ⟨Subtype.val, Subtype.coe_injective⟩ := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨⟨x, hx_notQ⟩, hxS, rfl⟩
            have hx_eq := hS ⟨x, hx_notQ⟩ hxS
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hv_eq.trans hx_eq.symm)
            suffices haux : ∀ {a b : {z : I // z ∉ Q}} (q : (F.induce ((Q : Set I)ᶜ)).Walk a b),
                (∃ aJ : J, aJ.val = a.val ∧ ∀ pw : T.Walk r aJ, pw.IsPath → c ∈ pw.support) →
                ∃ bJ : J, bJ.val = b.val ∧ ∀ pw : T.Walk r bJ, pw.IsPath → c ∈ pw.support by
              obtain ⟨xJ, hxJ_eq, hxJ_c⟩ := haux p ⟨vJ, hvJ_eq, hvJ_c⟩
              exact Finset.mem_map.mpr
                ⟨xJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxJ_c⟩, hxJ_eq⟩
            intro a b q
            induction q with
            | nil => exact id
            | @cons a b d hab tail ih_walk =>
              intro ⟨aJ, haJ_eq, haJ_c⟩
              apply ih_walk
              have hF_adj : F.Adj aJ.val b.val := by rw [haJ_eq]; exact hab
              have hb_in_C0 : b.val ∈ C₀.supp :=
                (SimpleGraph.ConnectedComponent.sound
                  (SimpleGraph.Adj.reachable hF_adj.symm)).trans aJ.property
              let bJ : J := ⟨b.val, hb_in_C0⟩
              have hbJ_ne_u : bJ ≠ u := fun h ↦
                b.property (by
                  rw [show b.val = u.val from congrArg Subtype.val h]
                  exact Finset.mem_insert_self _ _)
              exact ⟨bJ, rfl, subtree_child_closed hT r u huc_adj huc_ne hc_u haJ_c hF_adj hbJ_ne_u⟩
          have hsub_c_ssub : (sub c).card < (sub u).card := by
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
            · simp only [sub, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
              intro pz hpz
              have hc_in : c ∈ pz.support := hz pz hpz
              exact SimpleGraph.Walk.support_takeUntil_subset_support pz hc_in
                (hc_u _ (hpz.takeUntil hc_in))
            · have hu_in_c : u ∈ sub c := heq ▸ hsub_self u
              have hc_in_u : ∀ pu : T.Walk r u, pu.IsPath → c ∈ pu.support :=
                (Finset.mem_filter.mp hu_in_c).right
              obtain ⟨pu, hpu, -⟩ := hT.existsUnique_path r u
              have hc_mem : c ∈ pu.support := hc_in_u pu hpu
              have hpu_take : u ∈ (pu.takeUntil c hc_mem).support := hc_u _ (hpu.takeUntil hc_mem)
              have hsplit := SimpleGraph.Walk.take_spec pu hc_mem
              have hnd := hpu.support_nodup
              rw [← hsplit, SimpleGraph.Walk.support_append] at hnd
              cases hd_eq : pu.dropUntil c hc_mem with
              | nil => exact huc_ne.symm rfl
              | cons _ tail =>
                rw [hd_eq] at hnd
                exact List.disjoint_of_nodup_append hnd hpu_take
                  (SimpleGraph.Walk.end_mem_support tail)
          have hc_light : ∑ x ∈ sub c, wt x.val < L := by
            by_contra! hge
            have := hu_min c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge⟩)
            omega
          calc ∑ x ∈ compSet, wt x
              ≤ ∑ x ∈ (sub c).map ⟨Subtype.val, Subtype.coe_injective⟩, wt x :=
                Finset.sum_le_sum_of_subset hcomp_sub
            _ = ∑ x ∈ sub c, wt x.val := by rw [Finset.sum_map]; rfl
            _ < L := hc_light
        · have hv_notQ' : (⟨v, hv_in_SI⟩ : I') ∉ Q' := fun h ↦
            hv_notQ (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨v, hv_in_SI⟩, h, rfl⟩))
          let C' : (F'.induce ((Q' : Set I')ᶜ)).ConnectedComponent :=
            (F'.induce ((Q' : Set I')ᶜ)).connectedComponentMk ⟨⟨v, hv_in_SI⟩, hv_notQ'⟩
          let S' : Finset {x : I' // x ∉ Q'} := Finset.univ.filter (fun x ↦
            (F'.induce ((Q' : Set I')ᶜ)).connectedComponentMk x = C')
          have hcomp_sub : compSet ⊆ S'.map
              ⟨fun x ↦ x.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩ := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨⟨x, hx_notQ⟩, hxS, rfl⟩
            have hx_eq := hS ⟨x, hx_notQ⟩ hxS
            obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hv_eq.trans hx_eq.symm)
            suffices haux : ∀ {a b : {z : I // z ∉ Q}} (q : (F.induce ((Q : Set I)ᶜ)).Walk a b)
                (ha : a.val ∉ S_I),
                ∃ (hb : b.val ∉ S_I) (hb' : (⟨b.val, hb⟩ : I') ∉ Q'),
                  (F'.induce ((Q' : Set I')ᶜ)).Reachable
                    ⟨⟨a.val, ha⟩, fun h ↦ a.property
                      (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨a.val, ha⟩, h, rfl⟩))⟩
                    ⟨⟨b.val, hb⟩, hb'⟩ by
              obtain ⟨hx_notSI, hx_notQ', hr'⟩ := haux p hv_in_SI
              exact Finset.mem_map.mpr ⟨⟨⟨x, hx_notSI⟩, hx_notQ'⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                  (SimpleGraph.ConnectedComponent.sound hr').symm⟩, rfl⟩
            intro a b q
            induction q with
            | @nil a =>
              intro ha
              exact ⟨ha, fun h ↦ a.property
                (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨a.val, ha⟩, h, rfl⟩)), .refl _⟩
            | @cons a b d hab tail ih_walk =>
              intro ha
              have hb_notSI : b.val ∉ S_I := by
                intro hb_in
                rcases Finset.mem_map.mp hb_in with ⟨bJ, hbJ_sub, hbJ_eq⟩
                change bJ.val = b.val at hbJ_eq
                have hbJ_ne_u : u ≠ bJ := fun h ↦
                  b.property (by rw [← hbJ_eq, ← h]; exact Finset.mem_insert_self _ _)
                have hbJ_prop : ∀ pw : T.Walk r bJ, pw.IsPath → u ∈ pw.support :=
                  (Finset.mem_filter.mp hbJ_sub).right
                obtain ⟨c, huc_adj, huc_ne, hc_u, hbJ_c⟩ :=
                  tree_parent_mem_of_not_eq_root hT r u bJ hbJ_ne_u hbJ_prop
                have hF_adj : F.Adj bJ.val a.val := by rw [hbJ_eq]; exact hab.symm
                have ha_in_C0 : a.val ∈ C₀.supp :=
                  (SimpleGraph.ConnectedComponent.sound
                    (SimpleGraph.Adj.reachable hF_adj.symm)).trans bJ.property
                let aJ : J := ⟨a.val, ha_in_C0⟩
                have haJ_ne_u : aJ ≠ u := fun h ↦
                  a.property (by
                    rw [show a.val = u.val from congrArg Subtype.val h]
                    exact Finset.mem_insert_self _ _)
                have haJ_c :=
                  subtree_child_closed hT r u huc_adj huc_ne hc_u hbJ_c
                    (show T.Adj bJ aJ from hF_adj) haJ_ne_u
                have haJ_u : ∀ pw : T.Walk r aJ, pw.IsPath → u ∈ pw.support := fun pw hpw ↦ by
                  have hc_in := haJ_c pw hpw
                  exact SimpleGraph.Walk.support_takeUntil_subset_support pw hc_in
                    (hc_u _ (hpw.takeUntil hc_in))
                exact ha (Finset.mem_map.mpr
                  ⟨aJ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, haJ_u⟩, rfl⟩)
              obtain ⟨hd_notSI, hd_notQ', hr_tail⟩ := ih_walk hb_notSI
              have ha_notQ' : (⟨a.val, ha⟩ : I') ∉ Q' := fun h ↦
                a.property (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨a.val, ha⟩, h, rfl⟩))
              have hb_notQ' : (⟨b.val, hb_notSI⟩ : I') ∉ Q' := fun h ↦
                b.property
                  (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨b.val, hb_notSI⟩, h, rfl⟩))
              have hadj' : (F'.induce ((Q' : Set I')ᶜ)).Adj
                  ⟨⟨a.val, ha⟩, ha_notQ'⟩ ⟨⟨b.val, hb_notSI⟩, hb_notQ'⟩ := hab
              exact ⟨hd_notSI, hd_notQ', (SimpleGraph.Adj.reachable hadj').trans hr_tail⟩
          calc ∑ x ∈ compSet, wt x
              ≤ ∑ x ∈ S'.map ⟨fun x ↦ x.val.val, fun _ _ h ↦ Subtype.ext (Subtype.ext h)⟩,
                  wt x := Finset.sum_le_sum_of_subset hcomp_sub
            _ = ∑ x ∈ S', wt x.val.val := by rw [Finset.sum_map]; rfl
            _ < L := hQ'_comp C' S' (fun x hx ↦ (Finset.mem_filter.mp hx).right)
    · push Not at hbig
      refine ⟨∅, by simp, fun C S hS ↦ ?_⟩
      obtain ⟨⟨v, hv⟩, hv_eq⟩ := C.nonempty_supp
      let C₀ : F.ConnectedComponent := F.connectedComponentMk v
      have hsub : S.map ⟨Subtype.val, Subtype.coe_injective⟩ ⊆
          Finset.univ.filter (fun x : I ↦ F.connectedComponentMk x = C₀) := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨⟨x, hx0⟩, hxS, rfl⟩
        obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact (hv_eq.trans (hS _ hxS).symm)
        let ι : F.induce (((∅ : Finset I) : Set I)ᶜ) →g F :=
          { toFun := Subtype.val, map_rel' := fun h ↦ h }
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          SimpleGraph.ConnectedComponent.sound (p.map ι).reachable.symm⟩
      calc ∑ x ∈ S, wt x.val
          = ∑ x ∈ S.map ⟨Subtype.val, Subtype.coe_injective⟩, wt x := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ x ∈ Finset.univ.filter (fun x : I ↦ F.connectedComponentMk x = C₀), wt x :=
            Finset.sum_le_sum_of_subset hsub
        _ < L := hbig C₀

end ForestSeparator

/-! ### 3. Joining Trees by a Single Bridge Edge -/

section JoinTwoTrees

/-- Join two simple graphs `T₁` on `V₁` and `T₂` on `V₂` by a single bridge edge connecting
`u₁ : V₁` and `u₂ : V₂`. -/
private def joinTwoTrees {V₁ V₂ : Type*} (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u₁ : V₁) (u₂ : V₂) : SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | .inl a, .inl b => T₁.Adj a b
    | .inr a, .inr b => T₂.Adj a b
    | .inl a, .inr b => a = u₁ ∧ b = u₂
    | .inr a, .inl b => a = u₂ ∧ b = u₁
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h.symm
    · exact ⟨h.right, h.left⟩
    · exact ⟨h.right, h.left⟩
    · exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x
    · exact T₁.loopless.irrefl _ h
    · exact T₂.loopless.irrefl _ h⟩

private lemma isTree_joinTwoTrees {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree) (u₁ : V₁) (u₂ : V₂) :
    (joinTwoTrees T₁ T₂ u₁ u₂).IsTree := by
  classical
  let G := joinTwoTrees T₁ T₂ u₁ u₂
  let ι₁ : T₁ →g G := { toFun := Sum.inl, map_rel' := fun h ↦ h }
  let ι₂ : T₂ →g G := { toFun := Sum.inr, map_rel' := fun h ↦ h }
  refine ⟨@SimpleGraph.Connected.mk _ _ ?_ ⟨.inl u₁⟩, ?_⟩
  · suffices hreach : ∀ x : V₁ ⊕ V₂, G.Reachable x (.inl u₁) from
      fun x y ↦ (hreach x).trans (hreach y).symm
    rintro (a | b)
    · obtain ⟨p⟩ := hT₁.connected.preconnected a u₁
      exact (p.map ι₁).reachable
    · obtain ⟨p⟩ := hT₂.connected.preconnected b u₂
      exact (p.map ι₂).reachable.trans
        (SimpleGraph.Adj.reachable (show G.Adj (.inr u₂) (.inl u₁) from ⟨rfl, rfl⟩))
  · intro x c hc
    by_cases hcross : ∃ a b, s(Sum.inl a, Sum.inr b) ∈ c.edges
    · have hedge : s(Sum.inl u₁, Sum.inr u₂) ∈ c.edges := by
        rcases hcross with ⟨a, b, hab⟩
        rcases c.adj_of_mem_edges hab with ⟨rfl, rfl⟩
        exact hab
      have hmem_inl : Sum.inl u₁ ∈ c.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges c hedge
      let c' := c.rotate (.inl u₁) hmem_inl
      have hc' : c'.IsCycle := hc.rotate hmem_inl
      have hcount : ∀ {a b : V₁ ⊕ V₂} (w : G.Walk a b),
          (a.isLeft → b.isRight → s(Sum.inl u₁, Sum.inr u₂) ∈ w.edges) ∧
          (a.isRight → b.isLeft → s(Sum.inl u₁, Sum.inr u₂) ∈ w.edges) := by
        intro a b w
        induction w with
        | @nil a => exact ⟨fun h1 h2 ↦ by cases a <;> simp at h1 h2,
          fun h1 h2 ↦ by cases a <;> simp at h1 h2⟩
        | @cons a b d hab tail ih_w =>
          constructor
          · intro ha hd
            cases a with
            | inr _ => simp at ha
            | inl a' =>
              cases b with
              | inl _ => exact List.mem_cons_of_mem _ (ih_w.left rfl hd)
              | inr b' =>
                rcases hab with ⟨rfl, rfl⟩
                exact List.mem_cons_self
          · intro ha hd
            cases a with
            | inl _ => simp at ha
            | inr a' =>
              cases b with
              | inr _ => exact List.mem_cons_of_mem _ (ih_w.right rfl hd)
              | inl b' =>
                rcases hab with ⟨rfl, rfl⟩
                rw [Sym2.eq_swap]
                exact List.mem_cons_self
      have hmem_inr : Sum.inr u₂ ∈ c.support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges c hedge
      have hmem_inr' : Sum.inr u₂ ∈ c'.support := by
        rwa [SimpleGraph.Walk.mem_support_rotate_iff]
      let p1 := c'.takeUntil (.inr u₂) hmem_inr'
      let p2 := c'.dropUntil (.inr u₂) hmem_inr'
      have hsplit : p1.append p2 = c' := SimpleGraph.Walk.take_spec c' hmem_inr'
      have h1 : s(Sum.inl u₁, Sum.inr u₂) ∈ p1.edges := (hcount p1).left rfl rfl
      have h2 : s(Sum.inl u₁, Sum.inr u₂) ∈ p2.edges := (hcount p2).right rfl rfl
      have hnd : c'.edges.Nodup := hc'.edges_nodup
      rw [← hsplit, SimpleGraph.Walk.edges_append] at hnd
      exact List.disjoint_of_nodup_append hnd h1 h2
    · cases x with
      | inl x₁ =>
        have hlift : ∀ {a b : V₁ ⊕ V₂} (w : G.Walk a b) {a₁ : V₁},
            a = .inl a₁ → (∀ u v, s(Sum.inl u, Sum.inr v) ∉ w.edges) →
            ∃ (b₁ : V₁) (hb : b = .inl b₁) (w' : T₁.Walk a₁ b₁),
              w'.edges.map (Sym2.map Sum.inl) = w.edges ∧
              w'.support.map Sum.inl = w.support := by
          intro a b w
          induction w with
          | nil => rintro a₁ rfl _; exact ⟨a₁, rfl, .nil, rfl, rfl⟩
          | @cons a b d hab tail ih_w =>
            rintro a₁ rfl hno
            cases b with
            | inr b₂ => exact absurd List.mem_cons_self (hno a₁ b₂)
            | inl b₁ =>
              have hab₁ : T₁.Adj a₁ b₁ := hab
              have hno' : ∀ u v, s(Sum.inl u, Sum.inr v) ∉ tail.edges := fun u v h ↦
                hno u v (List.mem_cons_of_mem _ h)
              obtain ⟨d₁, rfl, wt, hed, hsup⟩ := ih_w rfl hno'
              exact ⟨d₁, rfl, .cons hab₁ wt,
                by rw [SimpleGraph.Walk.edges_cons, List.map_cons, hed]; rfl,
                by rw [SimpleGraph.Walk.support_cons, List.map_cons, hsup]; rfl⟩
        have hno : ∀ u v, s(Sum.inl u, Sum.inr v) ∉ c.edges := fun u v h ↦ hcross ⟨u, v, h⟩
        obtain ⟨b₁, hb, c', hed, hsup⟩ := hlift c rfl hno
        injection hb with hb'
        subst hb'
        refine hT₁.isAcyclic c' ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · exact List.Nodup.of_map _ (hed.symm ▸ hc.edges_nodup)
        · intro hnil
          rw [hnil] at hed
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at hed
        · have htail : c'.support.tail.map Sum.inl = c.support.tail := by
            rw [List.map_tail, hsup]
          exact List.Nodup.of_map _ (htail.symm ▸ hc.support_nodup)
      | inr x₂ =>
        have hlift : ∀ {a b : V₁ ⊕ V₂} (w : G.Walk a b) {a₂ : V₂},
            a = .inr a₂ → (∀ u v, s(Sum.inl u, Sum.inr v) ∉ w.edges) →
            ∃ (b₂ : V₂) (hb : b = .inr b₂) (w' : T₂.Walk a₂ b₂),
              w'.edges.map (Sym2.map Sum.inr) = w.edges ∧
              w'.support.map Sum.inr = w.support := by
          intro a b w
          induction w with
          | nil => rintro a₂ rfl _; exact ⟨a₂, rfl, .nil, rfl, rfl⟩
          | @cons a b d hab tail ih_w =>
            rintro a₂ rfl hno
            cases b with
            | inl b₁ =>
              exact absurd (by rw [Sym2.eq_swap]; exact List.mem_cons_self) (hno b₁ a₂)
            | inr b₂ =>
              have hab₂ : T₂.Adj a₂ b₂ := hab
              have hno' : ∀ u v, s(Sum.inl u, Sum.inr v) ∉ tail.edges := fun u v h ↦
                hno u v (List.mem_cons_of_mem _ h)
              obtain ⟨d₂, rfl, wt, hed, hsup⟩ := ih_w rfl hno'
              exact ⟨d₂, rfl, .cons hab₂ wt,
                by rw [SimpleGraph.Walk.edges_cons, List.map_cons, hed]; rfl,
                by rw [SimpleGraph.Walk.support_cons, List.map_cons, hsup]; rfl⟩
        have hno : ∀ u v, s(Sum.inl u, Sum.inr v) ∉ c.edges := fun u v h ↦ hcross ⟨u, v, h⟩
        obtain ⟨b₂, hb, c', hed, hsup⟩ := hlift c rfl hno
        injection hb with hb'
        subst hb'
        refine hT₂.isAcyclic c' ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · exact List.Nodup.of_map _ (hed.symm ▸ hc.edges_nodup)
        · intro hnil
          rw [hnil] at hed
          cases c with
          | nil => exact hc.ne_nil rfl
          | cons _ _ => simp at hed
        · have htail : c'.support.tail.map Sum.inr = c.support.tail := by
            rw [List.map_tail, hsup]
          exact List.Nodup.of_map _ (htail.symm ▸ hc.support_nodup)

private lemma ncard_neighborSet_joinTwoTrees_inl {V₁ V₂ : Type*} [Finite V₁]
    [DecidableEq V₁] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) (x : V₁) :
    ((joinTwoTrees T₁ T₂ u₁ u₂).neighborSet (.inl x)).ncard =
      (T₁.neighborSet x).ncard + if x = u₁ then 1 else 0 := by
  have hset : (joinTwoTrees T₁ T₂ u₁ u₂).neighborSet (.inl x) =
      (Sum.inl '' T₁.neighborSet x) ∪ if x = u₁ then {Sum.inr u₂} else ∅ := by
    ext (y | y)
    · simp [joinTwoTrees]
    · by_cases hx : x = u₁
      · subst hx; simp [joinTwoTrees]
      · simp [joinTwoTrees, hx]
  rw [hset]
  split_ifs with hx
  · rw [Set.ncard_union_eq (by
        rw [Set.disjoint_singleton_right]
        rintro ⟨z, -, hz⟩; exact Sum.inl_ne_inr hz)
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_singleton]
  · rw [Set.union_empty, Set.ncard_image_of_injective _ Sum.inl_injective, add_zero]

private lemma ncard_neighborSet_joinTwoTrees_inr {V₁ V₂ : Type*} [Finite V₂]
    [DecidableEq V₂] (T₁ : SimpleGraph V₁) (T₂ : SimpleGraph V₂) (u₁ : V₁) (u₂ : V₂) (x : V₂) :
    ((joinTwoTrees T₁ T₂ u₁ u₂).neighborSet (.inr x)).ncard =
      (T₂.neighborSet x).ncard + if x = u₂ then 1 else 0 := by
  have hset : (joinTwoTrees T₁ T₂ u₁ u₂).neighborSet (.inr x) =
      (Sum.inr '' T₂.neighborSet x) ∪ if x = u₂ then {Sum.inl u₁} else ∅ := by
    ext (y | y)
    · by_cases hx : x = u₂
      · subst hx; simp [joinTwoTrees]
      · simp [joinTwoTrees, hx]
    · simp [joinTwoTrees]
  rw [hset]
  split_ifs with hx
  · rw [Set.ncard_union_eq (by
        rw [Set.disjoint_singleton_right]
        rintro ⟨z, -, hz⟩; exact Sum.inr_ne_inl hz)
      (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_singleton]
  · rw [Set.union_empty, Set.ncard_image_of_injective _ Sum.inr_injective, add_zero]

end JoinTwoTrees

/-! ### 4. Ding–Oporowski–Wood Bounded-Degree Tree-Partition Embedding -/

section TreePartitionEmbedding

private lemma ncard_neighborSet_induce_le {V : Type*} [Finite V] {H : SimpleGraph V} {d : ℕ}
    (S : Set V) (hdeg : ∀ u : V, (H.neighborSet u).ncard ≤ d) (u : S) :
    ((H.induce S).neighborSet u).ncard ≤ d := by
  have himg : Subtype.val '' ((H.induce S).neighborSet u) ⊆ H.neighborSet u.val := by
    rintro _ ⟨w, hw, rfl⟩; exact hw
  exact (Set.ncard_image_of_injective _ Subtype.coe_injective).symm ▸
    (Set.ncard_le_ncard himg (Set.toFinite _)).trans (hdeg u.val)

private lemma treewidth_induce_le {V : Type*} [Finite V] {H : SimpleGraph V} {t : ℕ}
    (S : Set V) (htw : H.treewidth ≤ t) : (H.induce S).treewidth ≤ t := by
  rw [SimpleGraph.treewidth_le_iff_hasTreewidthLe] at htw ⊢
  obtain ⟨m, T, X, hTD, hbags⟩ := htw
  refine ⟨m, T, fun q ↦ Subtype.val ⁻¹' X q, ⟨hTD.isTree, ?_, ?_, ?_⟩, fun q ↦ ?_⟩
  · ext ⟨v, hv⟩
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_univ, iff_true]
    exact hTD.exists_mem_of_vertex v
  · intro ⟨u, hu⟩ ⟨v, hv⟩ huv
    exact hTD.exists_bag_of_adj huv
  · intro ⟨v, hv⟩
    exact hTD.preconnected_fiber v
  · refine ⟨(hbags q).left.preimage (Subtype.coe_injective.injOn), ?_⟩
    have himg : (Subtype.val : S → V) '' ((Subtype.val : S → V) ⁻¹' X q) ⊆ X q :=
      Set.image_preimage_subset _ _
    exact (Set.ncard_image_of_injective _ Subtype.coe_injective).symm ▸
      (Set.ncard_le_ncard himg (hbags q).left).trans (hbags q).right

private lemma iso_ncard_neighborSet_eq {V V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    (e : G ≃g G') (v : V) : (G.neighborSet v).ncard = (G'.neighborSet (e v)).ncard := by
  have himg : e '' G.neighborSet v = G'.neighborSet (e v) := by
    ext w
    simp only [Set.mem_image, SimpleGraph.mem_neighborSet]
    exact ⟨by rintro ⟨u, hu, rfl⟩; exact e.map_adj_iff.mpr hu,
      fun hw ↦ ⟨e.symm w, e.map_adj_iff.mp (by simpa using hw), e.apply_symm_apply w⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ e.injective]

private def finCastEq {n m : ℕ} (h : n = m) : Fin n ≃ Fin m :=
  Equiv.cast (congrArg Fin h)

private lemma isTree_bot_fin_one : (⊥ : SimpleGraph (Fin 1)).IsTree := by
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun a b ↦ by rw [Fin.eq_zero a, Fin.eq_zero b]) ⟨0⟩,
    fun {_} c hc ↦ ?_⟩
  cases c with
  | nil => exact hc.ne_nil rfl
  | cons h _ => exact h

/-- Star-gluing `p` rooted trees onto a fresh root vertex `r₀` by iterating `joinTwoTrees`,
keeping `deg(r₀) = p` and increasing each child root degree by `1`. -/
private lemma exists_starJoinTrees {p : ℕ} {D : ℕ}
    {s : Fin p → ℕ} (T : ∀ j : Fin p, SimpleGraph (Fin (s j)))
    (hT : ∀ j, (T j).IsTree) (r : ∀ j : Fin p, Fin (s j))
    (hdeg : ∀ j x, ((T j).neighborSet x).ncard ≤ if x = r j then D else D + 1) :
    ∃ (S : ℕ) (Tstar : SimpleGraph (Fin S)) (r₀ : Fin S)
      (emb : ∀ j : Fin p, Fin (s j) ↪ Fin S),
      S = 1 + ∑ j : Fin p, s j ∧
      Tstar.IsTree ∧
      (∀ j x, emb j x ≠ r₀) ∧
      (∀ j₁ j₂ x₁ x₂, emb j₁ x₁ = emb j₂ x₂ → j₁ = j₂) ∧
      (∀ j, Tstar.Adj r₀ (emb j (r j))) ∧
      (∀ j x y, (T j).Adj x y → Tstar.Adj (emb j x) (emb j y)) ∧
      (∀ z : Fin S, (Tstar.neighborSet z).ncard ≤ if z = r₀ then p else D + 1) := by
  classical
  induction p with
  | zero =>
    exact ⟨1, ⊥, 0, fun j ↦ j.elim0, by simp, isTree_bot_fin_one, fun j ↦ j.elim0,
      fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, fun z ↦ by simp⟩
  | succ p ih =>
    let T' : ∀ j : Fin p, SimpleGraph (Fin (s j.castSucc)) := fun j ↦ T j.castSucc
    let r' : ∀ j : Fin p, Fin (s j.castSucc) := fun j ↦ r j.castSucc
    obtain ⟨S', Tstar', r₀', emb', hS', hTree', hne', hdisj', hadj_r', hadj_t', hdeg'⟩ :=
      ih T' (fun j ↦ hT j.castSucc) r' (fun j x ↦ hdeg j.castSucc x)
    let jLast : Fin (p + 1) := Fin.last p
    let Gsum := joinTwoTrees Tstar' (T jLast) r₀' (r jLast)
    have hGsum_tree : Gsum.IsTree := isTree_joinTwoTrees hTree' (hT jLast) r₀' (r jLast)
    let S := S' + s jLast
    let eFin : Fin S' ⊕ Fin (s jLast) ≃ Fin S := finSumFinEquiv
    let Tstar : SimpleGraph (Fin S) := Gsum.comap eFin.symm
    let iso : Gsum ≃g Tstar :=
      { toEquiv := eFin
        map_rel_iff' := by
          intro a b
          change Gsum.Adj (eFin.symm (eFin a)) (eFin.symm (eFin b)) ↔ Gsum.Adj a b
          simp }
    let r₀ : Fin S := eFin (.inl r₀')
    let emb : ∀ j : Fin (p + 1), Fin (s j) ↪ Fin S := fun j ↦
      if h : j = jLast then
        (finCastEq (congrArg s h)).toEmbedding.trans
          ⟨fun x ↦ eFin (.inr x), eFin.injective.comp Sum.inr_injective⟩
      else
        (finCastEq (congrArg s (Fin.castSucc_castPred j h).symm)).toEmbedding.trans
          ((emb' (j.castPred h)).trans
            ⟨fun x ↦ eFin (.inl x), eFin.injective.comp Sum.inl_injective⟩)
    refine ⟨S, Tstar, r₀, emb, ?_, iso.isTree_iff.mp hGsum_tree, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [S, hS', Fin.sum_univ_castSucc, jLast]; omega
    · intro j x
      by_cases hj : j = jLast
      · simp only [emb, hj, ↓reduceDIte, Function.Embedding.trans_apply, r₀]
        intro h; exact Sum.inr_ne_inl (eFin.injective h)
      · simp only [emb, hj, ↓reduceDIte, Function.Embedding.trans_apply, r₀]
        intro h; exact hne' (j.castPred hj) _ (Sum.inl.inj (eFin.injective h))
    · intro j₁ j₂ x₁ x₂ heq
      by_cases h1 : j₁ = jLast <;> by_cases h2 : j₂ = jLast
      · exact h1.trans h2.symm
      · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
        exact absurd (eFin.injective heq) Sum.inr_ne_inl
      · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
        exact absurd (eFin.injective heq) Sum.inl_ne_inr
      · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
        have hcast := hdisj' (j₁.castPred h1) (j₂.castPred h2) _ _
          (Sum.inl.inj (eFin.injective heq))
        simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc hcast
    · intro j
      by_cases hj : j = jLast
      · subst hj
        simp only [emb, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          finCastEq, Equiv.cast_refl, Equiv.refl_apply, r₀]
        exact iso.map_adj_iff.mpr (show Gsum.Adj (.inl r₀') (.inr (r jLast)) from ⟨rfl, rfl⟩)
      · simp only [emb, hj, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          r₀]
        have hcast : ∀ (j₁ : Fin (p + 1)) (h : j₁ = (j.castPred hj).castSucc),
            finCastEq (congrArg s h) (r j₁) = r' (j.castPred hj) := by
          rintro _ rfl; rfl
        rw [hcast j (Fin.castSucc_castPred j hj).symm]
        exact iso.map_adj_iff.mpr (hadj_r' (j.castPred hj))
    · intro j x y hxy
      by_cases hj : j = jLast
      · subst hj
        simp only [emb, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
          finCastEq, Equiv.cast_refl, Equiv.refl_apply]
        exact iso.map_adj_iff.mpr hxy
      · simp only [emb, hj, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
        have hcast : ∀ (j₁ : Fin (p + 1)) (h : j₁ = (j.castPred hj).castSucc)
            (a b : Fin (s j₁)), (T j₁).Adj a b →
            (T' (j.castPred hj)).Adj (finCastEq (congrArg s h) a) (finCastEq (congrArg s h) b) := by
          rintro _ rfl a b hab; exact hab
        exact iso.map_adj_iff.mpr
          (hadj_t' (j.castPred hj) _ _ (hcast j (Fin.castSucc_castPred j hj).symm x y hxy))
    · intro z
      obtain ⟨w, rfl⟩ := eFin.surjective z
      change (Tstar.neighborSet (iso w)).ncard ≤ _
      rw [← iso_ncard_neighborSet_eq iso w]
      cases w with
      | inl w₁ =>
        rw [ncard_neighborSet_joinTwoTrees_inl]
        have h1 := hdeg' w₁
        by_cases hw : w₁ = r₀'
        · subst hw
          simp only [r₀, ↓reduceIte] at h1 ⊢
          omega
        · have hne_r0 : eFin (.inl w₁) ≠ r₀ := fun h ↦ hw (Sum.inl.inj (eFin.injective h))
          simp only [hw, hne_r0, ↓reduceIte, add_zero] at h1 ⊢
          exact h1
      | inr w₂ =>
        rw [ncard_neighborSet_joinTwoTrees_inr]
        have h2 := hdeg jLast w₂
        have hne_r0 : eFin (.inr w₂) ≠ r₀ := fun h ↦ Sum.inr_ne_inl (eFin.injective h)
        simp only [hne_r0, ↓reduceIte]
        by_cases hw : w₂ = r jLast
        · simp only [hw, ↓reduceIte] at h2 ⊢; omega
        · simp only [hw, ↓reduceIte, add_zero] at h2 ⊢; exact h2

/-- Path-gluing `c ≥ 1` rooted trees by adding path edges `r_0 - r_1 - ... - r_{c-1}`, keeping
maximum degree at most `D + 2` whenever every root has degree at most `D` and every non-root has
degree at most `D + 1`. -/
private lemma exists_pathJoinTrees {c : ℕ} (hc : 1 ≤ c) {D : ℕ}
    {s : Fin c → ℕ} (T : ∀ j : Fin c, SimpleGraph (Fin (s j)))
    (hT : ∀ j, (T j).IsTree) (r : ∀ j : Fin c, Fin (s j))
    (hdeg : ∀ j x, ((T j).neighborSet x).ncard ≤ if x = r j then D else D + 1) :
    ∃ (S : ℕ) (Tpath : SimpleGraph (Fin S)) (lastRoot : Fin S)
      (emb : ∀ j : Fin c, Fin (s j) ↪ Fin S),
      S = ∑ j : Fin c, s j ∧
      Tpath.IsTree ∧
      (∀ j₁ j₂ x₁ x₂, emb j₁ x₁ = emb j₂ x₂ → j₁ = j₂) ∧
      (∀ j x y, (T j).Adj x y → Tpath.Adj (emb j x) (emb j y)) ∧
      (∀ z : Fin S, (Tpath.neighborSet z).ncard ≤ if z = lastRoot then D + 1 else D + 2) := by
  classical
  induction c with
  | zero => omega
  | succ c ih =>
    cases c with
    | zero =>
      refine ⟨s 0, T 0, r 0, fun j ↦ (finCastEq (congrArg s (Fin.eq_zero j))).toEmbedding,
        by simp, hT 0, fun j₁ j₂ _ _ _ ↦ (Fin.eq_zero j₁).trans (Fin.eq_zero j₂).symm, ?_, ?_⟩
      · intro j x y hxy
        have hj : j = 0 := Fin.eq_zero j
        subst hj; exact hxy
      · intro z
        have h := hdeg 0 z
        split_ifs at h ⊢ <;> omega
    | succ c' =>
      let T' : ∀ j : Fin (c' + 1), SimpleGraph (Fin (s j.castSucc)) := fun j ↦ T j.castSucc
      let r' : ∀ j : Fin (c' + 1), Fin (s j.castSucc) := fun j ↦ r j.castSucc
      obtain ⟨S', Tpath', last', emb', hS', hTree', hdisj', hadj_t', hdeg'⟩ :=
        ih (Nat.succ_pos _) T' (fun j ↦ hT j.castSucc) r' (fun j x ↦ hdeg j.castSucc x)
      let jLast : Fin (c' + 2) := Fin.last (c' + 1)
      let Gsum := joinTwoTrees Tpath' (T jLast) last' (r jLast)
      have hGsum_tree : Gsum.IsTree := isTree_joinTwoTrees hTree' (hT jLast) last' (r jLast)
      let S := S' + s jLast
      let eFin : Fin S' ⊕ Fin (s jLast) ≃ Fin S := finSumFinEquiv
      let Tpath : SimpleGraph (Fin S) := Gsum.comap eFin.symm
      let iso : Gsum ≃g Tpath :=
        { toEquiv := eFin
          map_rel_iff' := by
            intro a b
            change Gsum.Adj (eFin.symm (eFin a)) (eFin.symm (eFin b)) ↔ Gsum.Adj a b
            simp }
      let lastRoot : Fin S := eFin (.inr (r jLast))
      let emb : ∀ j : Fin (c' + 2), Fin (s j) ↪ Fin S := fun j ↦
        if h : j = jLast then
          (finCastEq (congrArg s h)).toEmbedding.trans
            ⟨fun x ↦ eFin (.inr x), eFin.injective.comp Sum.inr_injective⟩
        else
          (finCastEq (congrArg s (Fin.castSucc_castPred j h).symm)).toEmbedding.trans
            ((emb' (j.castPred h)).trans
              ⟨fun x ↦ eFin (.inl x), eFin.injective.comp Sum.inl_injective⟩)
      refine ⟨S, Tpath, lastRoot, emb, ?_, iso.isTree_iff.mp hGsum_tree, ?_, ?_, ?_⟩
      · simp only [S, hS', Fin.sum_univ_castSucc, jLast]
      · intro j₁ j₂ x₁ x₂ heq
        by_cases h1 : j₁ = jLast <;> by_cases h2 : j₂ = jLast
        · exact h1.trans h2.symm
        · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
          exact absurd (eFin.injective heq) Sum.inr_ne_inl
        · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
          exact absurd (eFin.injective heq) Sum.inl_ne_inr
        · simp only [emb, h1, h2, ↓reduceDIte, Function.Embedding.trans_apply] at heq
          have hcast :=
            hdisj' (j₁.castPred h1) (j₂.castPred h2) _ _ (Sum.inl.inj (eFin.injective heq))
          simpa [Fin.castSucc_castPred] using congrArg Fin.castSucc hcast
      · intro j x y hxy
        by_cases hj : j = jLast
        · subst hj
          simp only [emb, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
            finCastEq, Equiv.cast_refl, Equiv.refl_apply]
          exact iso.map_adj_iff.mpr hxy
        · simp only [emb, hj, ↓reduceDIte, Function.Embedding.trans_apply, Equiv.toEmbedding_apply]
          have hcast : ∀ (j₁ : Fin (c' + 2)) (h : j₁ = (j.castPred hj).castSucc)
              (a b : Fin (s j₁)), (T j₁).Adj a b →
              (T' (j.castPred hj)).Adj
                (finCastEq (congrArg s h) a) (finCastEq (congrArg s h) b) := by
            rintro _ rfl a b hab; exact hab
          exact iso.map_adj_iff.mpr
            (hadj_t' (j.castPred hj) _ _ (hcast j (Fin.castSucc_castPred j hj).symm x y hxy))
      · intro z
        obtain ⟨w, rfl⟩ := eFin.surjective z
        change (Tpath.neighborSet (iso w)).ncard ≤ _
        rw [← iso_ncard_neighborSet_eq iso w]
        cases w with
        | inl w₁ =>
          rw [ncard_neighborSet_joinTwoTrees_inl]
          have h1 := hdeg' w₁
          have hne_last : eFin (.inl w₁) ≠ lastRoot := fun h ↦ Sum.inl_ne_inr (eFin.injective h)
          simp only [hne_last, ↓reduceIte]
          split_ifs at h1 ⊢ <;> omega
        | inr w₂ =>
          rw [ncard_neighborSet_joinTwoTrees_inr]
          have h2 := hdeg jLast w₂
          by_cases hw : w₂ = r jLast
          · subst hw
            simp only [lastRoot, ↓reduceIte] at h2 ⊢; omega
          · have hne_last : eFin (.inr w₂) ≠ lastRoot := fun h ↦
              hw (Sum.inr.inj (eFin.injective h))
            simp only [hw, hne_last, ↓reduceIte, add_zero] at h2 ⊢; omega

/-- Connected Ding–Oporowski–Wood induction: every finite connected graph `H` of maximum degree
`≤ d`, treewidth `≤ t`, with a nonempty seed set `A` of size `≤ 4 * d ^ 2 * (t + 1)`, admits a
rooted tree-partition `(T, r, f)` with bag sizes `≤ w = (4 * d ^ 2 + 2 * d) * (t + 1)`, `f(A) = r`,
root degree `≤ d * w`, and non-root degrees `≤ d * w + 1`. -/
private lemma exists_rooted_treePartition_of_connected {d t : ℕ} (hd : 1 ≤ d) (_ht : 1 ≤ t) :
    let M := 4 * d ^ 2 * (t + 1)
    let w := (4 * d ^ 2 + 2 * d) * (t + 1)
    ∀ (n : ℕ) {V : Type*} [Fintype V] (H : SimpleGraph V),
      Fintype.card V = n → H.Connected →
      (∀ u : V, (H.neighborSet u).ncard ≤ d) → H.treewidth ≤ t →
      ∀ (A : Finset V), A.Nonempty → A.card ≤ M →
      ∃ (s : ℕ) (T : SimpleGraph (Fin s)) (r : Fin s) (f : V → Fin s),
        1 ≤ s ∧ s ≤ n ∧ T.IsTree ∧
        (∀ x : Fin s, (Finset.univ.filter (fun v : V ↦ f v = x)).card ≤ w) ∧
        (∀ v ∈ A, f v = r) ∧
        (∀ u v : V, H.Adj u v → f u = f v ∨ T.Adj (f u) (f v)) ∧
        (∀ x : Fin s, (T.neighborSet x).ncard ≤ if x = r then d * w else d * w + 1) := by
  intro M w n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ H hcard hconn hdeg htw A hAne hAcard
    classical
    by_cases hsmall : n ≤ w
    · have hnpos : 1 ≤ n := by rw [← hcard]; exact Fintype.card_pos_iff.mpr ⟨hAne.choose⟩
      refine ⟨1, ⊥, 0, fun _ ↦ 0, le_rfl, hnpos, isTree_bot_fin_one, ?_,
        fun _ _ ↦ rfl, fun _ _ _ ↦ Or.inl rfl, fun _ ↦ by simp⟩
      intro x
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard]; exact hsmall)
    · obtain ⟨m, T₀, X, hTD, hbags⟩ := SimpleGraph.treewidth_le_iff_hasTreewidthLe.mp htw
      have hidx : ∀ v : V, ∃ q : Fin m, v ∈ X q := fun v ↦ hTD.exists_mem_of_vertex v
      let ι : V → Fin m := fun v ↦ Classical.choose (hidx v)
      have hι_mem : ∀ v : V, v ∈ X (ι v) := fun v ↦ Classical.choose_spec (hidx v)
      let wt : Fin m → ℕ := fun q ↦ (A.filter (fun v ↦ ι v = q)).card
      have hwt_sum : ∑ q : Fin m, wt q = A.card := by
        simpa [wt] using (Finset.card_eq_sum_card_fiberwise (f := ι) (s := A) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)).symm
      let L : ℕ := 2 * d * (t + 1)
      have hL : 1 ≤ L := by dsimp only [L]; nlinarith
      obtain ⟨Q, hQ_card, hQ_comp⟩ := exists_acyclic_separator_of_weight hTD.isTree.isAcyclic wt L
      have hQ_le : Q.card ≤ 2 * d := by
        have h1 : Q.card * L ≤ 2 * d * L := by
          calc Q.card * L ≤ ∑ q : Fin m, wt q := hQ_card
            _ = A.card := hwt_sum
            _ ≤ M := hAcard
            _ = 2 * d * L := by simp only [M, L]; ring
        exact Nat.le_of_mul_le_mul_right h1 hL
      let S : Finset V := Finset.univ.filter (fun v : V ↦ ∃ q ∈ Q, v ∈ X q)
      have hS_card : S.card ≤ 2 * d * (t + 1) := by
        have hsub : S ⊆ Q.biUnion (fun q ↦ Finset.univ.filter (fun v : V ↦ v ∈ X q)) := by
          intro v hv
          rcases (Finset.mem_filter.mp hv).right with ⟨q, hqQ, hvq⟩
          exact Finset.mem_biUnion.mpr ⟨q, hqQ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvq⟩⟩
        calc S.card
            ≤ (Q.biUnion (fun q ↦ Finset.univ.filter (fun v : V ↦ v ∈ X q))).card :=
              Finset.card_le_card hsub
          _ ≤ ∑ q ∈ Q, (Finset.univ.filter (fun v : V ↦ v ∈ X q)).card := Finset.card_biUnion_le
          _ ≤ ∑ _q ∈ Q, (t + 1) := Finset.sum_le_sum fun q _ ↦ by
              have hnc : (Finset.univ.filter (fun v : V ↦ v ∈ X q)).card = (X q).ncard := by
                rw [← Set.ncard_coe_finset]; congr 1; ext v; simp
              rw [hnc]; exact (hbags q).right
          _ = Q.card * (t + 1) := by simp
          _ ≤ 2 * d * (t + 1) := Nat.mul_le_mul_right (t + 1) hQ_le
      let Vr : Finset V := A ∪ S
      have hVr_ne : Vr.Nonempty := hAne.mono Finset.subset_union_left
      have hVr_card : Vr.card ≤ w := by
        calc Vr.card ≤ A.card + S.card := Finset.card_union_le A S
          _ ≤ M + 2 * d * (t + 1) := Nat.add_le_add hAcard hS_card
          _ = w := by simp only [M, w]; ring
      let Hrem := H.induce ((Vr : Set V)ᶜ)
      let p : ℕ := Nat.card Hrem.ConnectedComponent
      let eComp : Fin p ≃ Hrem.ConnectedComponent := (Finite.equivFin Hrem.ConnectedComponent).symm
      let compFinset : Fin p → Finset V := fun j ↦
        Finset.univ.filter (fun v : V ↦ ∃ hv : v ∉ Vr, Hrem.connectedComponentMk ⟨v, hv⟩ = eComp j)
      let Aj : Fin p → Finset V := fun j ↦
        (compFinset j).filter (fun u : V ↦ ∃ v ∈ Vr, H.Adj u v)
      have hAj_ne : ∀ j : Fin p, (Aj j).Nonempty := fun j ↦ by
        obtain ⟨⟨u₀, hu₀⟩, hu₀_eq⟩ := (eComp j).nonempty_supp
        obtain ⟨v₀, hv₀⟩ := hVr_ne
        obtain ⟨walk⟩ := hconn.preconnected u₀ v₀
        have hstep : ∀ {a b : V} (wk : H.Walk a b), (ha : a ∉ Vr) → b ∈ Vr →
            Hrem.connectedComponentMk ⟨a, ha⟩ = eComp j →
            ∃ u ∈ compFinset j, ∃ v ∈ Vr, H.Adj u v := by
          intro a b wk
          induction wk with
          | nil => intro ha hb _; exact absurd hb ha
          | @cons a b c hab tail ih_wk =>
            intro ha hc hcomp
            by_cases hb : b ∈ Vr
            · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hcomp⟩, b, hb, hab⟩
            · have hmk : Hrem.connectedComponentMk ⟨b, hb⟩ = Hrem.connectedComponentMk ⟨a, ha⟩ :=
                SimpleGraph.ConnectedComponent.sound
                  (SimpleGraph.Adj.reachable (show Hrem.Adj ⟨b, hb⟩ ⟨a, ha⟩ from hab.symm))
              exact ih_wk hb hc (hmk.trans hcomp)
        obtain ⟨u, hu_comp, v, hv_Vr, huv⟩ := hstep walk hu₀ hv₀ hu₀_eq
        exact ⟨u, Finset.mem_filter.mpr ⟨hu_comp, v, hv_Vr, huv⟩⟩
      have hp_le : p ≤ d * w := by
        have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) Aj := by
          intro j₁ _ j₂ _ hne
          change Disjoint (Aj j₁) (Aj j₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₁).left).right with ⟨_, heq₁⟩
          rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hu₂).left).right with ⟨_, heq₂⟩
          exact hne (eComp.injective (heq₁.symm.trans heq₂))
        have hsub_nbr : (Finset.univ : Finset (Fin p)).biUnion Aj ⊆
            Vr.biUnion (fun v ↦ Finset.univ.filter (fun u : V ↦ H.Adj v u)) := by
          intro u hu
          rcases Finset.mem_biUnion.mp hu with ⟨j, -, huj⟩
          rcases (Finset.mem_filter.mp huj).right with ⟨v, hv, huv⟩
          exact Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩
        calc p = ∑ _j : Fin p, 1 := by simp
          _ ≤ ∑ j : Fin p, (Aj j).card :=
              Finset.sum_le_sum fun j _ ↦ Finset.card_pos.mpr (hAj_ne j)
          _ = ((Finset.univ : Finset (Fin p)).biUnion Aj).card :=
              (Finset.card_biUnion hdisj).symm
          _ ≤ (Vr.biUnion (fun v ↦ Finset.univ.filter (fun u : V ↦ H.Adj v u))).card :=
              Finset.card_le_card hsub_nbr
          _ ≤ ∑ v ∈ Vr, (Finset.univ.filter (fun u : V ↦ H.Adj v u)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ Vr, d := Finset.sum_le_sum fun v _ ↦ by
              have hnc : (Finset.univ.filter (fun u : V ↦ H.Adj v u)).card =
                  (H.neighborSet v).ncard := by
                rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [SimpleGraph.mem_neighborSet]
              rw [hnc]; exact hdeg v
          _ = Vr.card * d := by simp
          _ ≤ w * d := Nat.mul_le_mul_right d hVr_card
          _ = d * w := mul_comm w d
      have hAj_card : ∀ j : Fin p, (Aj j).card ≤ M := fun j ↦ by
        obtain ⟨⟨u₀, hu₀⟩, hu₀_eq⟩ := (eComp j).nonempty_supp
        have hu₀_notS : u₀ ∉ S := fun h ↦ hu₀ (Finset.mem_union_right _ h)
        let HnoS := H.induce ((S : Set V)ᶜ)
        let Kcomp : HnoS.ConnectedComponent := HnoS.connectedComponentMk ⟨u₀, hu₀_notS⟩
        let K : Finset V := Finset.univ.filter (fun v : V ↦ ∃ hv : v ∉ S,
          HnoS.connectedComponentMk ⟨v, hv⟩ = Kcomp)
        have hcomp_sub_K : compFinset j ⊆ K := by
          intro v hv
          obtain ⟨hv_notVr, hv_eq⟩ := (Finset.mem_filter.mp hv).right
          have hv_notS : v ∉ S := fun h ↦ hv_notVr (Finset.mem_union_right _ h)
          obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (hu₀_eq.trans hv_eq.symm)
          let ι_rem : Hrem →g HnoS :=
            { toFun := fun x ↦ ⟨x.val, fun h ↦ x.property (Finset.mem_union_right _ h)⟩
              map_rel' := fun h ↦ h }
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv_notS,
            (SimpleGraph.ConnectedComponent.sound (wk.map ι_rem).reachable).symm⟩
        have hKA_lt : (K ∩ A).card < L := by
          by_cases hKA_ne : (K ∩ A).Nonempty
          · obtain ⟨a₀, ha₀⟩ := hKA_ne
            have ha₀_K : a₀ ∈ K := (Finset.mem_inter.mp ha₀).left
            have ha₀_notS : a₀ ∉ S := (Finset.mem_filter.mp ha₀_K).right.choose
            have hι0_notQ : ι a₀ ∉ Q := fun hq ↦
              ha₀_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι a₀, hq, hι_mem a₀⟩)
            let TnoQ := T₀.induce ((Q : Set (Fin m))ᶜ)
            let C_T : TnoQ.ConnectedComponent := TnoQ.connectedComponentMk ⟨ι a₀, hι0_notQ⟩
            have hfib_sub : ∀ a ∈ K ∩ A, ∃ hq : ι a ∉ Q,
                TnoQ.connectedComponentMk ⟨ι a, hq⟩ = C_T := by
              intro a ha
              obtain ⟨ha_notS, ha_Keq⟩ := (Finset.mem_filter.mp (Finset.mem_inter.mp ha).left).right
              obtain ⟨ha0_notS, ha0_Keq⟩ := (Finset.mem_filter.mp ha₀_K).right
              have hι_notQ : ι a ∉ Q := fun hq ↦
                ha_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ι a, hq, hι_mem a⟩)
              refine ⟨hι_notQ, ?_⟩
              obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (ha0_Keq.trans ha_Keq.symm)
              suffices hstep : ∀ {x y : {v : V // v ∉ S}} (w : HnoS.Walk x y),
                  ∀ (qx : Fin m) (hqx : qx ∉ Q), x.val ∈ X qx →
                  ∀ (qy : Fin m) (hqy : qy ∉ Q), y.val ∈ X qy →
                  TnoQ.Reachable ⟨qx, hqx⟩ ⟨qy, hqy⟩ by
                exact (SimpleGraph.ConnectedComponent.sound
                  (hstep wk (ι a₀) hι0_notQ (hι_mem a₀) (ι a) hι_notQ (hι_mem a))).symm
              intro x y w
              induction w with
              | @nil x =>
                intro qx hqx hx qy hqy hy
                obtain ⟨pw⟩ := hTD.preconnected_fiber x.val
                  (⟨qx, hx⟩ : {t : Fin m | x.val ∈ X t}) (⟨qy, hy⟩ : {t : Fin m | x.val ∈ X t})
                let ι_fib : T₀.induce {q : Fin m | x.val ∈ X q} →g TnoQ :=
                  { toFun := fun q ↦ ⟨q.val, fun hq ↦
                      x.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.val, hq, q.property⟩)⟩
                    map_rel' := fun h ↦ h }
                exact (pw.map ι_fib).reachable
              | @cons x y z hxy tail ih_w =>
                intro qx hqx hx qz hqz hz
                obtain ⟨qxy, hx_xy, hy_xy⟩ := hTD.exists_bag_of_adj hxy
                have hqxy_notQ : qxy ∉ Q := fun hq ↦
                  x.property (Finset.mem_filter.mpr ⟨Finset.mem_univ _, qxy, hq, hx_xy⟩)
                have h1 : TnoQ.Reachable ⟨qx, hqx⟩ ⟨qxy, hqxy_notQ⟩ := by
                  obtain ⟨pw⟩ := hTD.preconnected_fiber x.val
                    (⟨qx, hx⟩ : {t : Fin m | x.val ∈ X t})
                    (⟨qxy, hx_xy⟩ : {t : Fin m | x.val ∈ X t})
                  let ι_fib : T₀.induce {q : Fin m | x.val ∈ X q} →g TnoQ :=
                    { toFun := fun q ↦ ⟨q.val, fun hq ↦
                        x.property
                          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, q.val, hq, q.property⟩)⟩
                      map_rel' := fun h ↦ h }
                  exact (pw.map ι_fib).reachable
                exact h1.trans (ih_w qxy hqxy_notQ hy_xy qz hqz hz)
            let TcompSub : Finset {q : Fin m // q ∉ Q} :=
              Finset.univ.filter (fun q ↦ TnoQ.connectedComponentMk q = C_T)
            let Tcomp : Finset (Fin m) := TcompSub.map ⟨Subtype.val, Subtype.coe_injective⟩
            have hcard_le : (K ∩ A).card ≤ ∑ q ∈ Tcomp, wt q := by
              have h1 : (K ∩ A).card = ∑ q ∈ Tcomp, ((K ∩ A).filter (fun v ↦ ι v = q)).card :=
                Finset.card_eq_sum_card_fiberwise (f := ι) fun a ha ↦ by
                  obtain ⟨hq, hmk⟩ := hfib_sub a ha
                  exact Finset.mem_map.mpr
                    ⟨⟨ι a, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk⟩, rfl⟩
              rw [h1]
              exact Finset.sum_le_sum fun q _ ↦ Finset.card_le_card
                (Finset.filter_subset_filter _ Finset.inter_subset_right)
            have hsum_eq : ∑ q ∈ Tcomp, wt q = ∑ q ∈ TcompSub, wt q.val := by
              rw [Finset.sum_map]; rfl
            rw [hsum_eq] at hcard_le
            exact hcard_le.trans_lt
              (hQ_comp C_T TcompSub fun q hq ↦ (Finset.mem_filter.mp hq).right)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hKA_ne, Finset.card_empty]; omega
        have hAj_sub : Aj j ⊆ ((K ∩ A) ∪ S).biUnion
            (fun v ↦ Finset.univ.filter (fun u : V ↦ H.Adj v u)) := by
          intro u hu
          have hu_K : u ∈ K := hcomp_sub_K (Finset.mem_filter.mp hu).left
          rcases (Finset.mem_filter.mp hu).right with ⟨v, hv_Vr, huv⟩
          have hv_mem : v ∈ (K ∩ A) ∪ S := by
            by_cases hvS : v ∈ S
            · exact Finset.mem_union_right _ hvS
            · have hvA : v ∈ A := (Finset.mem_union.mp hv_Vr).resolve_right hvS
              obtain ⟨hu_notS, hu_Keq⟩ := (Finset.mem_filter.mp hu_K).right
              have hv_K : v ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvS, by
                have hmk : HnoS.connectedComponentMk ⟨v, hvS⟩ =
                    HnoS.connectedComponentMk ⟨u, hu_notS⟩ :=
                  SimpleGraph.ConnectedComponent.sound
                    (SimpleGraph.Adj.reachable (show HnoS.Adj ⟨v, hvS⟩ ⟨u, hu_notS⟩ from huv.symm))
                exact hmk.trans hu_Keq⟩
              exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hv_K, hvA⟩)
          exact Finset.mem_biUnion.mpr
            ⟨v, hv_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv.symm⟩⟩
        calc (Aj j).card
            ≤ (((K ∩ A) ∪ S).biUnion (fun v ↦ Finset.univ.filter (fun u : V ↦ H.Adj v u))).card :=
              Finset.card_le_card hAj_sub
          _ ≤ ∑ v ∈ (K ∩ A) ∪ S, (Finset.univ.filter (fun u : V ↦ H.Adj v u)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _v ∈ (K ∩ A) ∪ S, d := Finset.sum_le_sum fun v _ ↦ by
              have hnc : (Finset.univ.filter (fun u : V ↦ H.Adj v u)).card =
                  (H.neighborSet v).ncard := by
                rw [← Set.ncard_coe_finset]; congr 1; ext u; simp [SimpleGraph.mem_neighborSet]
              rw [hnc]; exact hdeg v
          _ = ((K ∩ A) ∪ S).card * d := by simp
          _ ≤ ((K ∩ A).card + S.card) * d := Nat.mul_le_mul_right d (Finset.card_union_le _ _)
          _ ≤ (L + 2 * d * (t + 1)) * d := Nat.mul_le_mul_right d (by omega)
          _ = M := by simp only [M, L]; ring
      have hIH_comp : ∀ j : Fin p,
          ∃ (sj : ℕ) (Tj : SimpleGraph (Fin sj)) (rj : Fin sj) (fj : compFinset j → Fin sj),
            1 ≤ sj ∧ sj ≤ (compFinset j).card ∧ Tj.IsTree ∧
            (∀ x : Fin sj, (Finset.univ.filter (fun v : compFinset j ↦ fj v = x)).card ≤ w) ∧
            (∀ v : compFinset j, v.val ∈ Aj j → fj v = rj) ∧
            (∀ u v : compFinset j, (H.induce (compFinset j : Set V)).Adj u v →
              fj u = fj v ∨ Tj.Adj (fj u) (fj v)) ∧
            (∀ x : Fin sj, (Tj.neighborSet x).ncard ≤ if x = rj then d * w else d * w + 1) := by
        intro j
        have hlt : (compFinset j).card < n := by
          rw [← hcard, ← Finset.card_univ]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          obtain ⟨v₀, hv₀⟩ := hVr_ne
          exact ⟨v₀, Finset.mem_univ _, fun hmem ↦ (Finset.mem_filter.mp hmem).right.choose hv₀⟩
        have hconn_j : (H.induce (compFinset j : Set V)).Connected := by
          obtain ⟨u₀, hu₀⟩ := hAj_ne j
          refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨u₀, (Finset.mem_filter.mp hu₀).left⟩⟩
          intro ⟨a, ha⟩ ⟨b, hb⟩
          obtain ⟨_, ha_eq⟩ := (Finset.mem_filter.mp ha).right
          obtain ⟨_, hb_eq⟩ := (Finset.mem_filter.mp hb).right
          obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (ha_eq.trans hb_eq.symm)
          have hmap : ∀ {x y : {v : V // v ∉ Vr}} (q : Hrem.Walk x y),
              Hrem.connectedComponentMk x = eComp j →
              ∃ (hx : x.val ∈ compFinset j) (hy : y.val ∈ compFinset j),
                (H.induce (compFinset j : Set V)).Reachable ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
            intro x y q
            induction q with
            | @nil x =>
              intro hx
              have hmem : x.val ∈ compFinset j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property, hx⟩
              exact ⟨hmem, hmem, .refl _⟩
            | @cons x y z hxy tail ih_q =>
              intro hx
              have hy : Hrem.connectedComponentMk y = eComp j :=
                (SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy.symm)).trans hx
              obtain ⟨hy_mem, hz_mem, hreach⟩ := ih_q hy
              have hx_mem : x.val ∈ compFinset j :=
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property, hx⟩
              have hadj : (H.induce (compFinset j : Set V)).Adj ⟨x.val, hx_mem⟩ ⟨y.val, hy_mem⟩ :=
                hxy
              exact ⟨hx_mem, hz_mem, (SimpleGraph.Adj.reachable hadj).trans hreach⟩
          obtain ⟨_, _, hreach⟩ := hmap wk ha_eq
          exact hreach
        let AjSub : Finset (compFinset j) := Finset.univ.filter (fun v ↦ v.val ∈ Aj j)
        have hAjSub_ne : AjSub.Nonempty := by
          obtain ⟨u, hu⟩ := hAj_ne j
          exact ⟨⟨u, (Finset.mem_filter.mp hu).left⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩⟩
        have hAjSub_card : AjSub.card ≤ M := by
          have heq : (AjSub.map ⟨Subtype.val, Subtype.coe_injective⟩) ⊆ Aj j := by
            intro x hx
            rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
            exact (Finset.mem_filter.mp hy).right
          exact ((Finset.card_map _).symm.le.trans (Finset.card_le_card heq)).trans (hAj_card j)
        obtain ⟨sj, Tj, rj, fj, hsj1, hsj_le, hTj, hbagj, hAj_eq, hadjj, hdegj⟩ :=
          ih (compFinset j).card hlt (H.induce (compFinset j : Set V)) (Fintype.card_coe _)
            hconn_j (ncard_neighborSet_induce_le _ hdeg) (treewidth_induce_le _ htw)
            AjSub hAjSub_ne hAjSub_card
        exact ⟨sj, Tj, rj, fj, hsj1, hsj_le, hTj, hbagj,
          fun v hv ↦ hAj_eq v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩), hadjj, hdegj⟩
      let sj : Fin p → ℕ := fun j ↦ (hIH_comp j).choose
      let Tj : ∀ j : Fin p, SimpleGraph (Fin (sj j)) := fun j ↦ (hIH_comp j).choose_spec.choose
      let rj : ∀ j : Fin p, Fin (sj j) := fun j ↦ (hIH_comp j).choose_spec.choose_spec.choose
      let fj : ∀ j : Fin p, compFinset j → Fin (sj j) :=
        fun j ↦ (hIH_comp j).choose_spec.choose_spec.choose_spec.choose
      have hspec := fun j ↦ (hIH_comp j).choose_spec.choose_spec.choose_spec.choose_spec
      obtain ⟨Stot, Tstar, r₀, emb, hS_eq, hTree, hne_r0, hdisj_emb, hadj_r, hadj_t, hdeg_star⟩ :=
        exists_starJoinTrees Tj (fun j ↦ (hspec j).right.right.left) rj
          (fun j x ↦ (hspec j).right.right.right.right.right.right x)
      let f : V → Fin Stot := fun v ↦
        if hv : v ∈ Vr then r₀
        else
          let j : Fin p := eComp.symm (Hrem.connectedComponentMk ⟨v, hv⟩)
          have hmem : v ∈ compFinset j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, (eComp.apply_symm_apply _).symm⟩
          emb j (fj j ⟨v, hmem⟩)
      refine ⟨Stot, Tstar, r₀, f, by omega, ?_, hTree, ?_, ?_, ?_, ?_⟩
      · have hdisj_comp : Set.PairwiseDisjoint (Finset.univ : Finset (Fin p)) compFinset := by
          intro j₁ _ j₂ _ hne
          change Disjoint (compFinset j₁) (compFinset j₂)
          rw [Finset.disjoint_left]
          intro u hu₁ hu₂
          rcases (Finset.mem_filter.mp hu₁).right with ⟨_, heq₁⟩
          rcases (Finset.mem_filter.mp hu₂).right with ⟨_, heq₂⟩
          exact hne (eComp.injective (heq₁.symm.trans heq₂))
        have hunion_comp :
            (Finset.univ : Finset (Fin p)).biUnion compFinset = Finset.univ \ Vr := by
          ext v
          simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff]
          exact ⟨by rintro ⟨j, hj⟩; exact (Finset.mem_filter.mp hj).right.choose,
            fun hv ↦ ⟨eComp.symm (Hrem.connectedComponentMk ⟨v, hv⟩),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, (eComp.apply_symm_apply _).symm⟩⟩⟩
        have hsum_comp : ∑ j : Fin p, (compFinset j).card = n - Vr.card := by
          rw [← Finset.card_biUnion hdisj_comp, hunion_comp,
            Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard]
        have hVr_pos : 1 ≤ Vr.card := Finset.card_pos.mpr hVr_ne
        have hVr_le : Vr.card ≤ n := by
          rw [← hcard, ← Finset.card_univ]; exact Finset.card_le_card (Finset.subset_univ _)
        have hsum_sj : ∑ j : Fin p, sj j ≤ ∑ j : Fin p, (compFinset j).card :=
          Finset.sum_le_sum fun j _ ↦ (hspec j).right.left
        omega
      · intro x
        by_cases hx : x = r₀
        · rw [hx]
          have hsub : Finset.univ.filter (fun v : V ↦ f v = r₀) ⊆ Vr := by
            intro v hv
            by_contra hv_not
            have hf_eq := (Finset.mem_filter.mp hv).right
            simp only [f, hv_not, ↓reduceDIte] at hf_eq
            exact hne_r0 _ _ hf_eq
          exact (Finset.card_le_card hsub).trans hVr_card
        · by_cases hex : ∃ (j : Fin p) (y : Fin (sj j)), emb j y = x
          · obtain ⟨j, y, rfl⟩ := hex
            have hsub : (Finset.univ.filter (fun v : V ↦ f v = emb j y)) ⊆
                (Finset.univ.filter (fun v : compFinset j ↦ fj j v = y)).map
                  ⟨Subtype.val, Subtype.coe_injective⟩ := by
              intro v hv
              have hfv := (Finset.mem_filter.mp hv).right
              have hv_not : v ∉ Vr := fun hvr ↦ by
                simp only [f, hvr, ↓reduceDIte] at hfv
                exact hne_r0 j y hfv.symm
              simp only [f, hv_not, ↓reduceDIte] at hfv
              have hj_eq : eComp.symm (Hrem.connectedComponentMk ⟨v, hv_not⟩) = j :=
                hdisj_emb _ j _ y hfv
              have hv_mem : v ∈ compFinset j := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hv_not, by rw [← hj_eq, eComp.apply_symm_apply]⟩
              refine Finset.mem_map.mpr
                ⟨⟨v, hv_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
              have hfv' : emb j (fj j ⟨v, hv_mem⟩) = emb j y := by
                have h1 : ∀ (j' : Fin p) (hm' : v ∈ compFinset j'),
                    j' = j → emb j' (fj j' ⟨v, hm'⟩) = emb j (fj j ⟨v, hv_mem⟩) := by
                  rintro _ _ rfl; rfl
                rw [← h1 _ _ hj_eq]; exact hfv
              exact (emb j).injective hfv'
            exact (Finset.card_le_card hsub).trans
              (by rw [Finset.card_map]; exact (hspec j).right.right.right.left y)
          · have hemp : Finset.univ.filter (fun v : V ↦ f v = x) = ∅ := by
              rw [Finset.eq_empty_iff_forall_notMem]
              intro v hv
              have hfv := (Finset.mem_filter.mp hv).right
              by_cases hvr : v ∈ Vr
              · simp only [f, hvr, ↓reduceDIte] at hfv; exact hx hfv.symm
              · simp only [f, hvr, ↓reduceDIte] at hfv; exact hex ⟨_, _, hfv⟩
            rw [hemp, Finset.card_empty]; exact Nat.zero_le _
      · intro v hvA
        have hvr : v ∈ Vr := Finset.mem_union_left S hvA
        dsimp only [f]
        split_ifs
        rfl
      · intro u v huv
        by_cases hu : u ∈ Vr <;> by_cases hv : v ∈ Vr
        · dsimp only [f]
          split_ifs
          exact Or.inl rfl
        · simp only [f, hu, hv, ↓reduceDIte]
          let j := eComp.symm (Hrem.connectedComponentMk ⟨v, hv⟩)
          have hv_mem : v ∈ compFinset j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, (eComp.apply_symm_apply _).symm⟩
          have hv_Aj : v ∈ Aj j := Finset.mem_filter.mpr ⟨hv_mem, u, hu, huv.symm⟩
          have hfj : fj j ⟨v, hv_mem⟩ = rj j :=
            (hspec j).right.right.right.right.left ⟨v, hv_mem⟩ hv_Aj
          change r₀ = emb j (fj j ⟨v, hv_mem⟩) ∨ Tstar.Adj r₀ (emb j (fj j ⟨v, hv_mem⟩))
          rw [hfj]
          exact Or.inr (hadj_r j)
        · simp only [f, hu, hv, ↓reduceDIte]
          let j := eComp.symm (Hrem.connectedComponentMk ⟨u, hu⟩)
          have hu_mem : u ∈ compFinset j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, (eComp.apply_symm_apply _).symm⟩
          have hu_Aj : u ∈ Aj j := Finset.mem_filter.mpr ⟨hu_mem, v, hv, huv⟩
          have hfj : fj j ⟨u, hu_mem⟩ = rj j :=
            (hspec j).right.right.right.right.left ⟨u, hu_mem⟩ hu_Aj
          change emb j (fj j ⟨u, hu_mem⟩) = r₀ ∨ Tstar.Adj (emb j (fj j ⟨u, hu_mem⟩)) r₀
          rw [hfj]
          exact Or.inr (hadj_r j).symm
        · simp only [f, hu, hv, ↓reduceDIte]
          have hsame : Hrem.connectedComponentMk ⟨u, hu⟩ = Hrem.connectedComponentMk ⟨v, hv⟩ :=
            SimpleGraph.ConnectedComponent.sound
              (SimpleGraph.Adj.reachable (show Hrem.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv))
          let j := eComp.symm (Hrem.connectedComponentMk ⟨u, hu⟩)
          have hj_eq : eComp.symm (Hrem.connectedComponentMk ⟨v, hv⟩) = j := by rw [← hsame]
          have hu_mem : u ∈ compFinset j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, (eComp.apply_symm_apply _).symm⟩
          have hv_mem : v ∈ compFinset j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, by rw [← hj_eq, eComp.apply_symm_apply]⟩
          have hfv_eq : emb (eComp.symm (Hrem.connectedComponentMk ⟨v, hv⟩))
              (fj _ ⟨v, Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hv, (eComp.apply_symm_apply _).symm⟩⟩) =
              emb j (fj j ⟨v, hv_mem⟩) := by
            generalize_proofs hm1; revert hm1; rw [hj_eq]; intro _; rfl
          rw [hfv_eq]
          rcases (hspec j).right.right.right.right.right.left ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ huv with
            hEq | hAdj
          · exact Or.inl (congrArg (emb j) hEq)
          · exact Or.inr (hadj_t j _ _ hAdj)
      · intro z
        have h := hdeg_star z
        split_ifs at h ⊢
        · exact h.trans hp_le
        · exact h

/-- **Ding–Oporowski–Wood Bounded-Degree Tree-Partition Embedding**: for all `1 ≤ d` and `1 ≤ t`,
setting `w = (4 * d ^ 2 + 2 * d) * (t + 1)` and `D = d * w + 3`, every finite nonempty simple graph
`H` on `m` vertices (`1 ≤ m`) with maximum degree at most `d` and treewidth at most `t` embeds into
the strong product `strongProdComplete T w` of a tree `T` on `s` vertices (`1 ≤ s ≤ m`) of maximum
degree at most `D`. -/
theorem exists_tree_strongProdComplete_embedding_of_treewidth_le {d t m : ℕ}
    (hd : 1 ≤ d) (ht : 1 ≤ t) (hm : 1 ≤ m) (H : SimpleGraph (Fin m))
    (hdeg : ∀ u : Fin m, (H.neighborSet u).ncard ≤ d) (htw : H.treewidth ≤ t) :
    let w := (4 * d ^ 2 + 2 * d) * (t + 1)
    ∃ (s : ℕ) (T : SimpleGraph (Fin s)),
      1 ≤ s ∧ s ≤ m ∧ T.IsTree ∧
      (∀ x : Fin s, (T.neighborSet x).ncard ≤ d * w + 3) ∧
      H.IsContained (strongProdComplete T w) := by
  classical
  intro w
  let c : ℕ := Nat.card H.ConnectedComponent
  have hc : 1 ≤ c := Nat.card_pos_iff.mpr ⟨⟨H.connectedComponentMk ⟨0, hm⟩⟩, inferInstance⟩
  let eComp : Fin c ≃ H.ConnectedComponent := (Finite.equivFin H.ConnectedComponent).symm
  let compSet : Fin c → Finset (Fin m) := fun j ↦
    Finset.univ.filter (fun v : Fin m ↦ H.connectedComponentMk v = eComp j)
  have hcomp_ne : ∀ j : Fin c, (compSet j).Nonempty := fun j ↦ by
    obtain ⟨v, hv⟩ := (eComp j).nonempty_supp
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩
  have hcomp_res : ∀ j : Fin c,
      ∃ (sj : ℕ) (Tj : SimpleGraph (Fin sj)) (rj : Fin sj) (fj : compSet j → Fin sj),
        1 ≤ sj ∧ sj ≤ (compSet j).card ∧ Tj.IsTree ∧
        (∀ x : Fin sj, (Finset.univ.filter (fun v : compSet j ↦ fj v = x)).card ≤ w) ∧
        (∀ u v : compSet j, (H.induce (compSet j : Set (Fin m))).Adj u v →
          fj u = fj v ∨ Tj.Adj (fj u) (fj v)) ∧
        (∀ x : Fin sj, (Tj.neighborSet x).ncard ≤ if x = rj then d * w else d * w + 1) := by
    intro j
    obtain ⟨v₀, hv₀⟩ := hcomp_ne j
    have hconn_j : (H.induce (compSet j : Set (Fin m))).Connected := by
      refine @SimpleGraph.Connected.mk _ _ ?_ ⟨⟨v₀, hv₀⟩⟩
      intro ⟨a, ha⟩ ⟨b, hb⟩
      have ha_eq : H.connectedComponentMk a = eComp j := (Finset.mem_filter.mp ha).right
      have hb_eq : H.connectedComponentMk b = eComp j := (Finset.mem_filter.mp hb).right
      obtain ⟨wk⟩ := SimpleGraph.ConnectedComponent.exact (ha_eq.trans hb_eq.symm)
      refine ⟨wk.induce (compSet j : Set (Fin m)) (fun z hz ↦ ?_)⟩
      have hmk : H.connectedComponentMk z = H.connectedComponentMk a :=
        SimpleGraph.ConnectedComponent.sound (wk.takeUntil z hz).reachable.symm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmk.trans ha_eq⟩
    have hM : 1 ≤ 4 * d ^ 2 * (t + 1) := by nlinarith
    obtain ⟨sj, Tj, rj, fj, hsj1, hsj_le, hTj, hbag, -, hadj, hdegj⟩ :=
      exists_rooted_treePartition_of_connected hd ht (compSet j).card
        (H.induce (compSet j : Set (Fin m))) (Fintype.card_coe _) hconn_j
        (ncard_neighborSet_induce_le _ hdeg) (treewidth_induce_le _ htw)
        {⟨v₀, hv₀⟩} (Finset.singleton_nonempty _) (by simpa using hM)
    exact ⟨sj, Tj, rj, fj, hsj1, hsj_le, hTj, hbag, hadj, hdegj⟩
  let sj : Fin c → ℕ := fun j ↦ (hcomp_res j).choose
  let Tj : ∀ j : Fin c, SimpleGraph (Fin (sj j)) := fun j ↦ (hcomp_res j).choose_spec.choose
  let rj : ∀ j : Fin c, Fin (sj j) := fun j ↦ (hcomp_res j).choose_spec.choose_spec.choose
  let fj : ∀ j : Fin c, compSet j → Fin (sj j) :=
    fun j ↦ (hcomp_res j).choose_spec.choose_spec.choose_spec.choose
  have hspec := fun j ↦ (hcomp_res j).choose_spec.choose_spec.choose_spec.choose_spec
  obtain ⟨S, Tpath, _, emb, hS_eq, hTree, hdisj, hadj_t, hdeg_path⟩ :=
    exists_pathJoinTrees hc Tj (fun j ↦ (hspec j).right.right.left) rj
      (fun j x ↦ (hspec j).right.right.right.right.right x)
  let f : Fin m → Fin S := fun v ↦
    let j : Fin c := eComp.symm (H.connectedComponentMk v)
    have hmem : v ∈ compSet j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eComp.apply_symm_apply _).symm⟩
    emb j (fj j ⟨v, hmem⟩)
  have hbag_le : ∀ x : Fin S, (Finset.univ.filter (fun v : Fin m ↦ f v = x)).card ≤ w := by
    intro x
    by_cases hex : ∃ (j : Fin c) (y : Fin (sj j)), emb j y = x
    · obtain ⟨j, y, rfl⟩ := hex
      have hsub : Finset.univ.filter (fun v : Fin m ↦ f v = emb j y) ⊆
          (Finset.univ.filter (fun v : compSet j ↦ fj j v = y)).map
            ⟨Subtype.val, Subtype.coe_injective⟩ := by
        intro v hv
        have hfv : f v = emb j y := (Finset.mem_filter.mp hv).right
        have hj_eq : eComp.symm (H.connectedComponentMk v) = j := hdisj _ j _ y hfv
        have hv_mem : v ∈ compSet j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hj_eq, eComp.apply_symm_apply]⟩
        refine Finset.mem_map.mpr
          ⟨⟨v, hv_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hfv' : emb j (fj j ⟨v, hv_mem⟩) = emb j y := by
          have h1 : ∀ (j' : Fin c) (hm' : v ∈ compSet j'),
              j' = j → emb j' (fj j' ⟨v, hm'⟩) = emb j (fj j ⟨v, hv_mem⟩) := by
            rintro _ _ rfl; rfl
          rw [← h1 _ _ hj_eq]; exact hfv
        exact (emb j).injective hfv'
      exact (Finset.card_le_card hsub).trans
        (by rw [Finset.card_map]; exact (hspec j).right.right.right.left y)
    · have hemp : Finset.univ.filter (fun v : Fin m ↦ f v = x) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro v hv; exact hex ⟨_, _, (Finset.mem_filter.mp hv).right⟩
      rw [hemp, Finset.card_empty]; exact Nat.zero_le _
  let idx : ∀ x : Fin S, {v : Fin m // v ∈ Finset.univ.filter (fun v : Fin m ↦ f v = x)} ↪ Fin w :=
    fun x ↦
      (Fintype.equivFin _).toEmbedding.trans
        (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hbag_le x))
  let φ : Fin m → Fin S × Fin w := fun v ↦
    (f v, idx (f v) ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
  have hφ_inj : Function.Injective φ := by
    intro u v huv
    have hsub : ∀ (x y : Fin S) (_ : x = y)
        (hu : u ∈ Finset.univ.filter (fun z : Fin m ↦ f z = x))
        (hv : v ∈ Finset.univ.filter (fun z : Fin m ↦ f z = y)),
        idx x ⟨u, hu⟩ = idx y ⟨v, hv⟩ → u = v := by
      rintro x _ rfl hu hv heq; exact congrArg Subtype.val ((idx x).injective heq)
    exact hsub (f u) (f v) (congrArg Prod.fst huv) _ _ (congrArg Prod.snd huv)
  have hφ_adj : ∀ {u v : Fin m}, H.Adj u v → (strongProdComplete Tpath w).Adj (φ u) (φ v) := by
    intro u v huv
    have hsame : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable huv)
    let j := eComp.symm (H.connectedComponentMk u)
    have hj_eq : eComp.symm (H.connectedComponentMk v) = j := by rw [← hsame]
    have hu_mem : u ∈ compSet j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eComp.apply_symm_apply _).symm⟩
    have hv_mem : v ∈ compSet j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [← hj_eq, eComp.apply_symm_apply]⟩
    have hfv_eq : f v = emb j (fj j ⟨v, hv_mem⟩) := by
      dsimp only [f]; generalize_proofs hm1; revert hm1; rw [hj_eq]; intro _; rfl
    have hfu_eq : f u = emb j (fj j ⟨u, hu_mem⟩) := rfl
    rw [strongProdComplete_adj]
    rcases (hspec j).right.right.right.right.left ⟨u, hu_mem⟩ ⟨v, hv_mem⟩ huv with hEq | hAdj
    · have hf_eq : f u = f v := by
        rw [hfu_eq, hfv_eq]
        exact congrArg (emb j) hEq
      refine Or.inl ⟨hf_eq, fun hsnd ↦ H.ne_of_adj huv (hφ_inj (Prod.ext hf_eq hsnd))⟩
    · refine Or.inr ?_
      change Tpath.Adj (f u) (f v)
      rw [hfu_eq, hfv_eq]
      exact hadj_t j _ _ hAdj
  refine ⟨S, Tpath, ?_, ?_, hTree, ?_, ⟨⟨⟨φ, hφ_adj⟩, hφ_inj⟩⟩⟩
  · calc 1 ≤ sj ⟨0, hc⟩ := (hspec ⟨0, hc⟩).left
      _ ≤ ∑ j : Fin c, sj j :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)
      _ = S := hS_eq.symm
  · have hdisj_comp : Set.PairwiseDisjoint (Finset.univ : Finset (Fin c)) compSet := by
      intro j₁ _ j₂ _ hne
      change Disjoint (compSet j₁) (compSet j₂)
      rw [Finset.disjoint_left]
      intro u hu₁ hu₂
      exact hne (eComp.injective
        ((Finset.mem_filter.mp hu₁).right.symm.trans (Finset.mem_filter.mp hu₂).right))
    have hunion_comp : (Finset.univ : Finset (Fin c)).biUnion compSet = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
      exact ⟨eComp.symm (H.connectedComponentMk v),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eComp.apply_symm_apply _).symm⟩⟩
    calc S = ∑ j : Fin c, sj j := hS_eq
      _ ≤ ∑ j : Fin c, (compSet j).card := Finset.sum_le_sum fun j _ ↦ (hspec j).right.left
      _ = ((Finset.univ : Finset (Fin c)).biUnion compSet).card :=
          (Finset.card_biUnion hdisj_comp).symm
      _ = m := by rw [hunion_comp, Finset.card_univ, Fintype.card_fin]
  · intro x
    have h := hdeg_path x
    split_ifs at h ⊢ <;> omega

end TreePartitionEmbedding

end PaperLib.SimpleGraph
