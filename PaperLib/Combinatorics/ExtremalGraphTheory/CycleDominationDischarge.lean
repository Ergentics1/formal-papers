/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google DeepMind
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationBridge
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationEmptyQ
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationSuborder
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationSmallM
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleDominationPath3a

/-!
# Final Mixed-Regime Discharge for Nikoghosyan's Theorem 2

This module wires together the four main ingredients for the mixed regime
(`3 ≤ lam ≤ q + 2`, `4 ≤ q`, `q + 2 ≤ t ≤ 2 * q - 2`, where `q := G.minDegree - lam` and
`t := (G.induce C.vertsᶜ).extCircumference`) of Nikoghosyan (2009) Theorem 2:

1. `exists_maximal_block_branch_or_heavy_block` (`CycleDominationBridge`): either a heavy
   `2`-connected block in `G - C` (dispatched via `hheavy_block`), or a maximal `2`-connected
   block `B = (G - C)[VB]` containing a longest cycle `D` of `G - C` with pairwise disjoint
   degree-preserving branch paths `(τ, T)`.
2. `exists_menger_matching_and_empty_Q_of_threshold` (`CycleDominationEmptyQ`): threshold-`q`
   Menger matching `(a, b, P, R, r)` in `B` with empty exterior `Q = ∅`.
3. `exists_cycle_suborder_of_two_mul_M_ge` + `mul_le_length_of_branch_cycle_suborder`
   (`CycleDominationSuborder`): when `q + 2 ≤ 2 * (|U_D| + k)`.
4. `exists_isPath_length_ge_of_small_M` (`CycleDominationSmallM`) + `hpath_block`: when
   `2 * (|U_D| + k) < q + 2`.
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph Finset

universe u

/-- **Main mixed regime of Nikoghosyan's Theorem 2**: when `3 ≤ lam ≤ q + 2`, `4 ≤ q`
(`q := G.minDegree - lam`), and `q + 2 ≤ t ≤ 2 * q - 2`
(`t := (G.induce C.vertsᶜ).extCircumference`),
combining block-branching, empty-`Q` Menger matching, cycle-suborder (`2 * |M| ≥ q + 2`), and
small-`M` path-block extraction (`2 * |M| < q + 2`) yields `lam * (q + 2) ≤ C.order`. -/
theorem ExtCycle.IsLongest.mul_le_order_of_main_regime
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 3 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hq4 : 4 ≤ G.minDegree - lam)
    (hlam_q2 : lam ≤ G.minDegree - lam + 2)
    (ht_lo : G.minDegree - lam + 2 ≤ (G.induce C.vertsᶜ).extCircumference)
    (ht_hi : (G.induce C.vertsᶜ).extCircumference ≤ 2 * (G.minDegree - lam) - 2)
    (hheavy_block : ∀ (S : Finset V), (∀ x ∈ S, x ∉ C.verts) → lam ≤ S.card →
      (G.induce (S : Set V)).IsVertexConnected 2 →
      ∀ (c₀ : ↥(S : Set V)),
        (∀ v : ↥(S : Set V), v ≠ c₀ → G.minDegree - lam ≤ (G.induce (S : Set V)).degree v) →
        lam * (G.minDegree - lam + 2) ≤ C.order)
    (hpath_block : ∀ {v₀ : V} {c : G.Walk v₀ v₀}, c.IsCycle →
      (∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length) →
      ∀ (A : Finset V), lam ≤ A.card → (∀ x ∈ A, x ∉ c.support) →
        (∀ x ∈ A, ∀ y ∈ A, x ≠ y →
          ∃ Q : G.Walk x y, Q.IsPath ∧ G.minDegree - lam ≤ Q.length ∧
            ∀ z ∈ Q.support, z ∈ A) →
        lam * (G.minDegree - lam + 2) ≤ c.length) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  classical
  set δ := G.minDegree
  set q := δ - lam
  have hC_eq : C.order = G.extCircumference := C.isLongest_iff.mp hC
  have hdirac : δ + 1 ≤ C.order := by
    rw [hC_eq]
    exact G.minDegree_add_one_le_extCircumference_of_one_le (by omega)
  have hC_ge3 : 3 ≤ C.order := by omega
  cases hC_def : C with
  | vertex v => rw [hC_def, ExtCycle.order_vertex] at hC_ge3; omega
  | edge h => rw [hC_def, ExtCycle.order_edge] at hC_ge3; omega
  | @cycle v₀ c hc =>
    subst hC_def
    have hC_order : (ExtCycle.cycle c hc).order = c.length := ExtCycle.order_cycle c hc
    have hverts_eq : (ExtCycle.cycle c hc).verts = (c.support.toFinset : Set V) := by
      ext x
      simp only [ExtCycle.verts_cycle, c.mem_verts_toSubgraph, Finset.mem_coe, List.mem_toFinset]
    have hcompl_eq : ((ExtCycle.cycle c hc).vertsᶜ : Set V) =
        ((c.support.toFinset : Set V)ᶜ : Set V) := by rw [hverts_eq]
    have hc_max : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length := by
      intro w c' hc'
      have hle := (ExtCycle.isLongest_iff_forall_le _).mp hC (ExtCycle.cycle c' hc')
      simpa using hle
    -- Work directly in `H := G.induce ((c.support.toFinset : Set V)ᶜ)` via the set equality.
    let H := G.induce ((c.support.toFinset : Set V)ᶜ : Set V)
    have ht_eq : (G.induce (ExtCycle.cycle c hc).vertsᶜ).extCircumference = H.extCircumference := by
      dsimp only [H]; rw [hcompl_eq]
    have ht_lo' : q + 2 ≤ H.extCircumference := by rw [← ht_eq]; exact ht_lo
    have ht_hi' : H.extCircumference ≤ 2 * q - 2 := by rw [← ht_eq]; exact ht_hi
    -- Extract a longest cycle `D` of `H` of length `H.extCircumference ≥ q + 2 ≥ 6`.
    have hH_ne : Nonempty ↥((c.support.toFinset : Set V)ᶜ : Set V) := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h0 : H.extCircumference = 0 := (extCircumference_eq_zero_iff H).mpr h
      omega
    obtain ⟨D_ext, hD_ext_long⟩ := exists_extCycle_isLongest H
    have hD_ord : D_ext.order = H.extCircumference := D_ext.isLongest_iff.mp hD_ext_long
    cases hD_def : D_ext with
    | vertex v => rw [hD_def, ExtCycle.order_vertex] at hD_ord; omega
    | edge h => rw [hD_def, ExtCycle.order_edge] at hD_ord; omega
    | @cycle vD D hD =>
      subst hD_def
      have hD_len : D.length = H.extCircumference := by
        rw [← ExtCycle.order_cycle D hD]; exact hD_ord
      have hD_max : ∀ (w : ↥((c.support.toFinset : Set V)ᶜ : Set V)) (c' : H.Walk w w),
          c'.IsCycle → c'.length ≤ D.length := by
        intro w c' hc'
        have hle := (ExtCycle.isLongest_iff_forall_le _).mp hD_ext_long (ExtCycle.cycle c' hc')
        simpa [ExtCycle.order_cycle] using hle
      -- Apply block-branching / heavy-block dichotomy to `(H, D)`.
      rcases exists_maximal_block_branch_or_heavy_block (G := H) hD (by omega : 2 ≤ q) hlam_q2
        with ⟨S, c₀, hS_card, hS_2conn, hS_deg⟩ |
             ⟨VB, τ, T, hD_sub_VB, hVB_2conn, hτ_inj, hT_prop, hT_disj, hT_deg⟩
      · -- Heavy-block branch: lift `S` from `H` to `G` and apply `hheavy_block`.
        let S' : Finset V := S.image Subtype.val
        have hS'_disj : ∀ x ∈ S', x ∉ (ExtCycle.cycle c hc).verts := by
          intro x hx
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
          rw [hverts_eq]; exact y.2
        have hS'_card : lam ≤ S'.card := by
          rwa [Finset.card_image_of_injective _ Subtype.val_injective]
        let iso : H.induce (S : Set _) ≃g G.induce (S' : Set V) :=
          { toFun := fun x ↦ ⟨x.1.1, Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩⟩
            invFun := fun x ↦
              ⟨⟨x.1, hverts_eq ▸ hS'_disj x.1 x.2⟩, by
                obtain ⟨y, hyS, hyEq⟩ := Finset.mem_image.mp x.2
                have : (⟨x.1, hverts_eq ▸ hS'_disj x.1 x.2⟩ :
                    ↥((c.support.toFinset : Set V)ᶜ : Set V)) = y := Subtype.ext hyEq.symm
                exact this ▸ hyS⟩
            left_inv := fun x ↦ Subtype.ext (Subtype.ext rfl)
            right_inv := fun x ↦ Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        have hS'_2conn : (G.induce (S' : Set V)).IsVertexConnected 2 :=
          isVertexConnected_two_of_iso iso hS_2conn
        refine hheavy_block S' hS'_disj hS'_card hS'_2conn (iso c₀) (fun v hv ↦ ?_)
        have hv_ne : iso.symm v ≠ c₀ := fun h ↦ hv (by rw [← h, iso.apply_symm_apply])
        have hdeg_eq : (G.induce (S' : Set V)).degree v =
            (H.induce (S : Set _)).degree (iso.symm v) := by
          rw [← iso.symm.degree_eq v]
        rw [hdeg_eq]
        exact hS_deg (iso.symm v) hv_ne
      · -- Maximal `2`-connected block branch `B := H.induce VB`.
        let B := H.induce (VB : Set _)
        have hvD_VB : vD ∈ VB := hD_sub_VB vD (Walk.start_mem_support D)
        let vB : ↥(VB : Set _) := ⟨vD, hvD_VB⟩
        let DB : B.Walk vB vB :=
          D.induce (VB : Set _) (fun z hz ↦ hD_sub_VB z hz)
        have hDB_cyc : DB.IsCycle := by
          have hmap : DB.map (Embedding.induce (G := H) (VB : Set _)).toHom = D :=
            Walk.map_induce _ _
          exact Walk.IsCycle.of_map (hmap.symm ▸ hD)
        have hDB_len : DB.length = D.length := by
          calc DB.length
              = (DB.map (Embedding.induce (G := H) (VB : Set _)).toHom).length :=
                (Walk.length_map _ _).symm
            _ = D.length := congrArg Walk.length (Walk.map_induce _ _)
        have hDB_max : ∀ (w : ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ : Set V)))
            (c' : B.Walk w w), c'.IsCycle → c'.length ≤ DB.length := by
          intro w c' hc'
          calc c'.length
              = (c'.map (Embedding.induce (G := H) (VB : Set _)).toHom).length :=
                (Walk.length_map _ _).symm
            _ ≤ D.length := hD_max _ _ (hc'.map Subtype.val_injective)
            _ = DB.length := hDB_len.symm
        -- Apply threshold-`q` Menger matching with empty exterior `Q = ∅` in `B`.
        obtain ⟨k, a, b, P, R, r, _, hR_not_UD, ha_WD, hb_Uout, hP_path, hP_meet_D, hP_disj,
          hr_supp, _, hr_inj, hR_eq_img, _, hWD_nbr_sub, har_adj⟩ :=
          exists_menger_matching_and_empty_Q_of_threshold (B := B) hVB_2conn hDB_cyc hDB_max
            hq4 (by omega : 4 ≤ DB.length) (by omega : DB.length ≤ 2 * q - 2)
        have hb_deg : ∀ i : Fin k, B.degree (b i) ≤ q := fun i ↦
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hb_Uout i)).1).2
        rw [hC_order]
        by_cases h2M : q + 2 ≤ 2 * (((Finset.univ.filter
            fun v : ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ : Set V)) ↦ B.degree v ≤ q) ∩
            DB.support.toFinset).card + k)
        · -- Large `|M|`: extract `(q + 1)`-cycle-suborder and apply branch-cycle-suborder bound.
          obtain ⟨m, hm, φ, p, h2m, hφ_deg, hadj, hall, hpath⟩ :=
            exists_cycle_suborder_of_two_mul_M_ge (B := B) hDB_cyc hDB_max hq4 (by omega)
              a b P hb_deg hP_path hP_disj hR_not_UD ha_WD hr_supp hr_inj hR_eq_img
              hP_meet_D hWD_nbr_sub har_adj h2M
          exact mul_le_length_of_branch_cycle_suborder hc hc_max (by omega : 2 ≤ lam) (by omega)
            (fun v ↦ G.minDegree_le_degree v) VB τ T hτ_inj hT_prop hT_disj hT_deg
            hm h2m φ hφ_deg p hadj hall hpath
        · -- Small `|M|`: extract `q`-path-connected block `AD ⊇ V(DB)` and apply `hpath_block`.
          push Not at h2M
          obtain ⟨AD, hDB_sub_AD, hAD_path⟩ :=
            exists_isPath_length_ge_of_small_M (B := B) hDB_cyc hq4 (by omega)
              a b P ha_WD hP_meet_D hP_disj hr_supp hR_eq_img hWD_nbr_sub har_adj h2M
          let liftV : ↥(VB : Set ↥((c.support.toFinset : Set V)ᶜ : Set V)) → V :=
            fun x ↦ x.1.1
          have hlift_inj : Function.Injective liftV :=
            fun _ _ h ↦ Subtype.ext (Subtype.ext h)
          let AD' : Finset V := AD.image liftV
          have hDB_card : DB.support.toFinset.card = DB.length := by
            have hnd : DB.support.tail.Nodup := hDB_cyc.support_nodup
            have hsp : DB.support = vB :: DB.support.tail := by
              have h := (List.cons_head_tail (Walk.support_ne_nil DB)).symm
              rwa [Walk.head_support] at h
            have hvB_mem : vB ∈ DB.support.tail := by
              have hlast : DB.support.getLast (Walk.support_ne_nil DB) = vB :=
                Walk.getLast_support DB
              have htail_ne : DB.support.tail ≠ [] := by
                intro hemp; have hlen := Walk.length_support DB
                have h3 := hDB_cyc.three_le_length
                rw [hsp, hemp] at hlen; simp only [List.length_singleton] at hlen; omega
              have hlast_eq : DB.support.tail.getLast htail_ne = vB :=
                (List.getLast_tail htail_ne).trans hlast
              have hmem := List.getLast_mem htail_ne
              rwa [hlast_eq] at hmem
            have hto : DB.support.toFinset = DB.support.tail.toFinset := by
              ext z; simp only [List.mem_toFinset]
              rw [hsp, List.mem_cons]; exact ⟨fun h ↦ h.elim (fun h1 ↦ h1 ▸ hvB_mem) id, Or.inr⟩
            rw [hto, List.toFinset_card_of_nodup hnd]
            have hlen := Walk.length_support DB; rw [hsp, List.length_cons] at hlen; omega
          have hAD'_card : lam ≤ AD'.card := by
            rw [Finset.card_image_of_injective _ hlift_inj]
            have := Finset.card_le_card hDB_sub_AD; omega
          have hAD'_disj : ∀ x ∈ AD', x ∉ c.support := by
            intro x hx
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
            exact fun hmem ↦ y.1.2 (Finset.mem_coe.mpr (List.mem_toFinset.mpr hmem))
          refine hpath_block hc hc_max AD' hAD'_card hAD'_disj (fun x hx y hy hxy ↦ ?_)
          obtain ⟨xB, hxB, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨yB, hyB, rfl⟩ := Finset.mem_image.mp hy
          have hxyB : xB ≠ yB := fun h ↦ hxy (congrArg liftV h)
          obtain ⟨QB, hQBp, hQBl, hQB_supp⟩ := hAD_path xB hxB yB hyB hxyB
          let fBG : B →g G :=
            { toFun := liftV
              map_rel' := fun h ↦ h }
          refine ⟨QB.map fBG, hQBp.map hlift_inj,
            by rw [Walk.length_map]; exact hQBl, fun z hz ↦ ?_⟩
          rw [Walk.support_map] at hz
          obtain ⟨wB, hwB, rfl⟩ := List.mem_map.mp hz
          exact Finset.mem_image.mpr ⟨wB, hQB_supp wB hwB, rfl⟩

end PaperLib.SimpleGraph
