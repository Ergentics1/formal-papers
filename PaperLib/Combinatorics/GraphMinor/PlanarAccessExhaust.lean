/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessBranch
public import PaperLib.Combinatorics.GraphMinor.PlanarAccessMenger

/-!
# Path Attachment and Branch-Path Splitting for 3-Connected Subdivisions

This module provides attachment, maximal branch path, and branch-path splitting lemmas for finite
subgraphs `H` that are subdivisions of finite 3-connected graphs (`IsSubdivThreeConn H`) inside a
3-vertex-connected graph `G`:

1. `exists_subdivEdge_walk`, `exists_attachPath_of_not_sameBranchPath`, `exists_attachFanThree`:
   attaching internally disjoint `G`-paths and 3-fans while preserving `IsSubdivThreeConn` and
   subgraph containment (`SubgraphExtends`).
2. `exists_maximal_branchPath` and `IsSubdivThreeConn.branchPath_eq`: maximal branch paths in
   `IsSubdivThreeConn` graphs, their closure under `SameBranchPath`, and uniqueness.
3. `exists_branch_chord` and `attach_branch_chord_splits`: finding a chord in `G` from a strictly
   internal vertex of a maximal branch path of length at least 2 and attaching it to strictly
   shorten any resulting maximal branch path between vertices of the original branch path.
-/

@[expose] public section

namespace SimpleGraph

open TauCeti

universe u

section Exhaustion

variable {V : Type u}

/-- A finite subgraph `(W', H')` extends `(W, H)` if `W ⊆ W'` and every edge of `H` is an edge
of `H'`. -/
def SubgraphExtends {W W' : Finset V} (H : SimpleGraph W) (H' : SimpleGraph W') : Prop :=
  ∃ hsub : W ⊆ W', ∀ (u v : W), H.Adj u v → H'.Adj ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩

@[simp]
lemma subgraphExtends_refl {W : Finset V} (H : SimpleGraph W) : SubgraphExtends H H :=
  ⟨Finset.Subset.refl W, fun _ _ h ↦ h⟩

lemma SubgraphExtends.trans {W₁ W₂ W₃ : Finset V} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃} (h12 : SubgraphExtends H₁ H₂)
    (h23 : SubgraphExtends H₂ H₃) : SubgraphExtends H₁ H₃ := by
  obtain ⟨s12, e12⟩ := h12
  obtain ⟨s23, e23⟩ := h23
  exact ⟨s12.trans s23, fun u v huv ↦ e23 ⟨u.1, s12 u.2⟩ ⟨v.1, s12 v.2⟩ (e12 u v huv)⟩

/-- Subdividing a single edge `s(a, b)` of an `IsSubdivThreeConn` graph `H` on `W` along the
internal vertices of a simple `G`-path `p : G.Walk a.1 b.1` whose internal vertices lie outside
`W`. -/
theorem exists_subdivEdge_walk {G : SimpleGraph V}
    {W : Finset V} {H : SimpleGraph W} (h : IsSubdivThreeConn H)
    {a b : W} (hab : H.Adj a b)
    (p : G.Walk a.1 b.1) (hp : p.IsPath)
    (hint : ∀ z ∈ p.support, z ∈ W → z = a.1 ∨ z = b.1) :
    ∃ (W' : Finset V) (H' : SimpleGraph W') (hsub : W ⊆ W'),
      (∀ z, z ∈ W' ↔ z ∈ W ∨ z ∈ p.support) ∧
      IsSubdivThreeConn H' ∧
      (∀ (u v : W), H.Adj u v → s(u, v) ≠ s(a, b) →
        H'.Adj ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩) ∧
      (∀ (u v : W'), s(u.1, v.1) ∈ p.edges → H'.Adj u v) ∧
      (∀ (u v : W'), H'.Adj u v →
        (∃ (hu : u.1 ∈ W) (hv : v.1 ∈ W), H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ ∧
          s(u.1, v.1) ≠ s(a.1, b.1)) ∨ s(u.1, v.1) ∈ p.edges) := by
  classical
  have hmain : ∀ {x y : V} (q : G.Walk x y), q.IsPath →
      ∀ {W : Finset V} {H : SimpleGraph W}, IsSubdivThreeConn H →
      ∀ {a b : W}, H.Adj a b → a.1 = x → b.1 = y →
      (∀ z ∈ q.support, z ∈ W → z = x ∨ z = y) →
      ∃ (W' : Finset V) (H' : SimpleGraph W') (hsub : W ⊆ W'),
        (∀ z, z ∈ W' ↔ z ∈ W ∨ z ∈ q.support) ∧
        IsSubdivThreeConn H' ∧
        (∀ (u v : W), H.Adj u v → s(u, v) ≠ s(a, b) →
          H'.Adj ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩) ∧
        (∀ (u v : W'), s(u.1, v.1) ∈ q.edges → H'.Adj u v) ∧
        (∀ (u v : W'), H'.Adj u v →
          (∃ (hu : u.1 ∈ W) (hv : v.1 ∈ W), H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩ ∧
            s(u.1, v.1) ≠ s(x, y)) ∨ s(u.1, v.1) ∈ q.edges) := by
    intro x y q
    induction q with
    | nil =>
      intro _ W H _ a b hab ha hb _
      exact (hab.ne (Subtype.ext (ha.trans hb.symm))).elim
    | @cons x w y hadj q' ih =>
      intro hq W H hH a b hab ha hb hint'
      cases q' with
      | nil =>
        refine ⟨W, H, Finset.Subset.refl W, ?_, hH, fun _ _ huv _ ↦ huv, ?_, ?_⟩
        · intro z
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false]
          exact ⟨Or.inl, fun h' ↦ h'.elim id fun hz ↦
            hz.elim (fun h1 ↦ h1 ▸ ha ▸ a.2) (fun h2 ↦ h2 ▸ hb ▸ b.2)⟩
        · intro u v he
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
            or_false, Sym2.eq_iff] at he
          rcases he with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact Subtype.ext (hu.trans ha.symm) ▸ Subtype.ext (hv.trans hb.symm) ▸ hab
          · exact Subtype.ext (hu.trans hb.symm) ▸ Subtype.ext (hv.trans ha.symm) ▸ hab.symm
        · intro u v huv
          by_cases he : s(u.1, v.1) = s(x, w)
          · exact Or.inr (by simp [he])
          · exact Or.inl ⟨u.2, v.2, huv, he⟩
      | @cons _ w' _ hadj₂ q'' =>
        have hq'_path : (Walk.cons hadj₂ q'').IsPath := (Walk.cons_isPath_iff hadj _).mp hq |>.1
        have hx_nmem : x ∉ (Walk.cons hadj₂ q'').support :=
          (Walk.cons_isPath_iff hadj _).mp hq |>.2
        have hw_ne_x : w ≠ x := hadj.ne.symm
        have hw_ne_y : w ≠ y := by
          have hw_nmem : w ∉ q''.support := (Walk.cons_isPath_iff hadj₂ q'').mp hq'_path |>.2
          intro hwy; exact hw_nmem (hwy ▸ Walk.end_mem_support q'')
        have hw_notW : w ∉ W := by
          intro hwW
          rcases hint' w (by simp) hwW with h1 | h2
          · exact hw_ne_x h1
          · exact hw_ne_y h2
        let W₁ : Finset V := insert w W
        let H₁ : SimpleGraph W₁ := subdivEdgeOneGraph H a b w hw_notW
        have hH₁ : IsSubdivThreeConn H₁ := hH.subdivEdgeOne hab hw_notW
        let w₁ : W₁ := ⟨w, Finset.mem_insert_self w W⟩
        let a₁ : W₁ := ⟨a.1, Finset.mem_insert_of_mem a.2⟩
        let b₁ : W₁ := ⟨b.1, Finset.mem_insert_of_mem b.2⟩
        have hwb₁ : H₁.Adj w₁ b₁ := Or.inr (Or.inl ⟨rfl, Or.inr rfl⟩)
        have haw₁ : H₁.Adj a₁ w₁ := Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
        have hint₁ : ∀ z ∈ (Walk.cons hadj₂ q'').support,
            z ∈ W₁ → z = w ∨ z = y := by
          intro z hz hz1
          rcases Finset.mem_insert.mp hz1 with rfl | hzW
          · exact Or.inl rfl
          · rcases hint' z (List.mem_cons_of_mem x hz) hzW with rfl | rfl
            · exact (hx_nmem hz).elim
            · exact Or.inr rfl
        obtain ⟨W', H', hsub₁, hmem', hH', hpres', hedges', hback'⟩ :=
          ih hq'_path hH₁ hwb₁ rfl hb hint₁
        have hsub : W ⊆ W' := (Finset.subset_insert w W).trans hsub₁
        refine ⟨W', H', hsub, ?_, hH', ?_, ?_, ?_⟩
        · intro z
          rw [hmem', Finset.mem_insert]
          simp only [Walk.support_cons, List.mem_cons]
          constructor
          · rintro ((rfl | hzW) | hz)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inl hzW
            · exact Or.inr (Or.inr hz)
          · rintro (hzW | rfl | hz)
            · exact Or.inl (Or.inr hzW)
            · exact Or.inl (Or.inr (ha ▸ a.2))
            · exact Or.inr hz
        · intro u v huv hne
          have huv₁ : H₁.Adj ⟨u.1, Finset.mem_insert_of_mem u.2⟩
              ⟨v.1, Finset.mem_insert_of_mem v.2⟩ := by
            refine Or.inl ⟨u.2, v.2, huv, ?_, ?_⟩
            · rintro ⟨h1, h2⟩
              exact hne (Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩))
            · rintro ⟨h1, h2⟩
              exact hne (Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩))
          have hne₁ : s((⟨u.1, Finset.mem_insert_of_mem u.2⟩ : W₁),
              ⟨v.1, Finset.mem_insert_of_mem v.2⟩) ≠ s(w₁, b₁) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact hw_notW ((by rw [Subtype.ext_iff] at h1; exact h1 : u.1 = w) ▸ u.2)
            · exact hw_notW ((by rw [Subtype.ext_iff] at h2; exact h2 : v.1 = w) ▸ v.2)
          exact hpres' _ _ huv₁ hne₁
        · intro u v he
          rw [Walk.edges_cons, List.mem_cons] at he
          rcases he with hxw | hq'e
          · have hne_aw : s(a₁, w₁) ≠ s(w₁, b₁) := by
              intro heq
              rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact hw_notW ((by rw [Subtype.ext_iff] at h1; exact h1 : a.1 = w) ▸ a.2)
              · exact hab.ne (Subtype.ext (by rw [Subtype.ext_iff] at h1; exact h1))
            have h1 := hpres' a₁ w₁ haw₁ hne_aw
            rcases Sym2.eq_iff.mp hxw with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · have hu' : u = ⟨a₁.1, hsub₁ a₁.2⟩ := Subtype.ext (hu.trans ha.symm)
              have hv' : v = ⟨w₁.1, hsub₁ w₁.2⟩ := Subtype.ext hv
              exact hu'.symm ▸ hv'.symm ▸ h1
            · have hu' : u = ⟨w₁.1, hsub₁ w₁.2⟩ := Subtype.ext hu
              have hv' : v = ⟨a₁.1, hsub₁ a₁.2⟩ := Subtype.ext (hv.trans ha.symm)
              exact hu'.symm ▸ hv'.symm ▸ h1.symm
          · exact hedges' u v hq'e
        · intro u v huv
          rcases hback' u v huv with ⟨hu1, hv1, hH1, hne1⟩ | hq'e
          · rcases hH1 with ⟨huW, hvW, hHuv, h1, h2⟩ | ⟨huw, hva | hvb⟩ |
              ⟨hvw, hua | hub⟩
            · refine Or.inl ⟨huW, hvW, hHuv, fun heq ↦ ?_⟩
              rcases Sym2.eq_iff.mp heq with ⟨hx1, hy1⟩ | ⟨hx1, hy1⟩
              · exact h1 ⟨hx1.trans ha.symm, hy1.trans hb.symm⟩
              · exact h2 ⟨hx1.trans hb.symm, hy1.trans ha.symm⟩
            · exact Or.inr (Walk.edges_cons _ _ ▸ List.mem_cons.mpr
                (Or.inl (Sym2.eq_iff.mpr (Or.inr ⟨huw, hva.trans ha⟩))))
            · exact (hne1 (Sym2.eq_iff.mpr (Or.inl ⟨huw, hvb.trans hb⟩))).elim
            · exact Or.inr (Walk.edges_cons _ _ ▸ List.mem_cons.mpr
                (Or.inl (Sym2.eq_iff.mpr (Or.inl ⟨hua.trans ha, hvw⟩))))
            · exact (hne1 (Sym2.eq_iff.mpr (Or.inr ⟨hub.trans hb, hvw⟩))).elim
          · exact Or.inr (Walk.edges_cons _ _ ▸ List.mem_cons_of_mem _ hq'e)
  exact hmain p hp h hab rfl rfl hint

/-- Attaching a simple `G`-path `p` between two vertices `a, b : W` that do not lie on a common
branch path of `H` (with internal vertices of `p` outside `W`) produces an `IsSubdivThreeConn`
extension of `(W, H)` inside `G` containing all vertices and edges of `p`. -/
theorem exists_attachPath_of_not_sameBranchPath {G : SimpleGraph V}
    {W : Finset V} {H : SimpleGraph W} (h : IsSubdivThreeConn H)
    (hG : H ≤ G.induce (W : Set V))
    {a b : W} (hab : a ≠ b) (hnsbp : ¬ H.SameBranchPath a b)
    (p : G.Walk a.1 b.1) (hp : p.IsPath)
    (hint : ∀ z ∈ p.support, z ∈ W → z = a.1 ∨ z = b.1) :
    ∃ (W' : Finset V) (H' : SimpleGraph W'),
      (∀ z, z ∈ W' ↔ z ∈ W ∨ z ∈ p.support) ∧
      SubgraphExtends H H' ∧
      IsSubdivThreeConn H' ∧
      H' ≤ G.induce (W' : Set V) ∧
      (∀ (u v : W'), s(u.1, v.1) ∈ p.edges → H'.Adj u v) ∧
      (∀ (u v : W'), H'.Adj u v →
        (∃ (hu : u.1 ∈ W) (hv : v.1 ∈ W), H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
          s(u.1, v.1) ∈ p.edges) := by
  classical
  have hH₀ : IsSubdivThreeConn (paAddEdge H a b) :=
    h.addEdge_of_not_sameBranchPath hab hnsbp
  have hab₀ : (paAddEdge H a b).Adj a b :=
    (paAddEdge_adj_iff hab).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨W', H', hsub, hmem, hH', hpres, hedges, hback⟩ :=
    exists_subdivEdge_walk hH₀ hab₀ p hp hint
  have hab_nadj : ¬ H.Adj a b := not_adj_of_not_sameBranchPath hnsbp
  have hback' : ∀ (u v : W'), H'.Adj u v →
      (∃ (hu : u.1 ∈ W) (hv : v.1 ∈ W), H.Adj ⟨u.1, hu⟩ ⟨v.1, hv⟩) ∨
        s(u.1, v.1) ∈ p.edges := by
    intro u v huv
    rcases hback u v huv with ⟨hu, hv, h0, hne⟩ | hpe
    · rw [paAddEdge_adj_iff hab] at h0
      rcases h0 with hHuv | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨hu, hv, hHuv⟩
      · exact (hne (Sym2.eq_iff.mpr
          (Or.inl ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))).elim
      · exact (hne (Sym2.eq_iff.mpr
          (Or.inr ⟨congrArg Subtype.val h1, congrArg Subtype.val h2⟩))).elim
    · exact Or.inr hpe
  refine ⟨W', H', hmem, ⟨hsub, fun u v huv ↦ ?_⟩, hH', ?_, hedges, hback'⟩
  · refine hpres u v ((paAddEdge_adj_iff hab).mpr (Or.inl huv)) fun heq ↦ ?_
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab_nadj huv
    · exact hab_nadj huv.symm
  · intro u v huv
    rcases hback' u v huv with ⟨hu, hv, hHuv⟩ | hpe
    · exact hG hHuv
    · change G.Adj u.1 v.1
      exact Walk.adj_of_mem_edges p hpe

/-- Attaching a fresh vertex `x ∉ W` to three distinct branch vertices `u₀, u₁, u₂ : W` via
three internally disjoint `G`-paths meeting `W` only at `u₀, u₁, u₂` produces an
`IsSubdivThreeConn` extension of `(W, H)` inside `G` covering `x`. -/
theorem exists_attachFanThree {G : SimpleGraph V}
    {W : Finset V} {H : SimpleGraph W} (h : IsSubdivThreeConn H)
    (hG : H ≤ G.induce (W : Set V))
    {x : V} (hx : x ∉ W) {u : Fin 3 → W} (hu_inj : Function.Injective u)
    (hbr : ∀ i, ¬ H.HasDegTwo (u i))
    (P : ∀ i, G.Walk x (u i).1) (hP : ∀ i, (P i).IsPath)
    (hPW : ∀ i, ∀ z ∈ (P i).support, z ∈ W → z = (u i).1)
    (hdisj : Pairwise fun i j ↦ ∀ z ∈ (P i).support, z ∈ (P j).support → z = x) :
    ∃ (W' : Finset V) (H' : SimpleGraph W'),
      x ∈ W' ∧ SubgraphExtends H H' ∧ IsSubdivThreeConn H' ∧
        H' ≤ G.induce (W' : Set V) := by
  classical
  let W₀ : Finset V := insert x W
  let H₀ : SimpleGraph W₀ := addVertexThreeGraph H (u 0) (u 1) (u 2) x hx
  have hH₀ : IsSubdivThreeConn H₀ :=
    h.addVertexThree (hu_inj.ne (by decide)) (hu_inj.ne (by decide)) (hu_inj.ne (by decide))
      (hbr 0) (hbr 1) (hbr 2) hx
  let x₀ : W₀ := ⟨x, Finset.mem_insert_self x W⟩
  let u₀ : W₀ := ⟨(u 0).1, Finset.mem_insert_of_mem (u 0).2⟩
  let u₁ : W₀ := ⟨(u 1).1, Finset.mem_insert_of_mem (u 1).2⟩
  let u₂ : W₀ := ⟨(u 2).1, Finset.mem_insert_of_mem (u 2).2⟩
  have hx0 : H₀.Adj x₀ u₀ := Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)
  have hx1 : H₀.Adj x₀ u₁ := Or.inr (Or.inl ⟨rfl, Or.inr (Or.inl rfl)⟩)
  have hx2 : H₀.Adj x₀ u₂ := Or.inr (Or.inl ⟨rfl, Or.inr (Or.inr rfl)⟩)
  have hint0 : ∀ z ∈ (P 0).support, z ∈ W₀ → z = x₀.1 ∨ z = u₀.1 := by
    intro z hz hz0
    rcases Finset.mem_insert.mp hz0 with rfl | hzW
    · exact Or.inl rfl
    · exact Or.inr (hPW 0 z hz hzW)
  obtain ⟨W₁, H₁, hsub01, hmem1, hH₁, hpres1, _, hback1⟩ :=
    exists_subdivEdge_walk hH₀ hx0 (P 0) (hP 0) hint0
  have hne01 : s(x₀, u₁) ≠ s(x₀, u₀) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hu_inj.ne (by decide : (1 : Fin 3) ≠ 0)
        (Subtype.ext (by rw [Subtype.ext_iff] at h1; exact h1))
    · exact hx ((by rw [Subtype.ext_iff] at h1; exact h1 : x = (u 0).1) ▸ (u 0).2)
  have hne02 : s(x₀, u₂) ≠ s(x₀, u₀) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hu_inj.ne (by decide : (2 : Fin 3) ≠ 0)
        (Subtype.ext (by rw [Subtype.ext_iff] at h1; exact h1))
    · exact hx ((by rw [Subtype.ext_iff] at h1; exact h1 : x = (u 0).1) ▸ (u 0).2)
  have hx1' : H₁.Adj ⟨x₀.1, hsub01 x₀.2⟩ ⟨u₁.1, hsub01 u₁.2⟩ :=
    hpres1 x₀ u₁ hx1 hne01
  have hx2' : H₁.Adj ⟨x₀.1, hsub01 x₀.2⟩ ⟨u₂.1, hsub01 u₂.2⟩ :=
    hpres1 x₀ u₂ hx2 hne02
  have hint1 : ∀ z ∈ (P 1).support, z ∈ W₁ → z = x₀.1 ∨ z = u₁.1 := by
    intro z hz hz1
    rw [hmem1] at hz1
    rcases hz1 with hz0 | hzP0
    · rcases Finset.mem_insert.mp hz0 with rfl | hzW
      · exact Or.inl rfl
      · exact Or.inr (hPW 1 z hz hzW)
    · exact Or.inl (hdisj (by decide : (1 : Fin 3) ≠ 0) z hz hzP0)
  obtain ⟨W₂, H₂, hsub12, hmem2, hH₂, hpres2, _, hback2⟩ :=
    exists_subdivEdge_walk hH₁ hx1' (P 1) (hP 1) hint1
  have hne12 : s((⟨x₀.1, hsub01 x₀.2⟩ : W₁), ⟨u₂.1, hsub01 u₂.2⟩) ≠
      s(⟨x₀.1, hsub01 x₀.2⟩, ⟨u₁.1, hsub01 u₁.2⟩) := by
    intro heq
    rcases Sym2.eq_iff.mp heq with ⟨_, h1⟩ | ⟨h1, _⟩
    · exact hu_inj.ne (by decide : (2 : Fin 3) ≠ 1)
        (Subtype.ext (by rw [Subtype.ext_iff] at h1; exact h1))
    · exact hx ((by rw [Subtype.ext_iff] at h1; exact h1 : x = (u 1).1) ▸ (u 1).2)
  have hx2'' : H₂.Adj ⟨x₀.1, hsub12 (hsub01 x₀.2)⟩ ⟨u₂.1, hsub12 (hsub01 u₂.2)⟩ :=
    hpres2 _ _ hx2' hne12
  have hint2 : ∀ z ∈ (P 2).support, z ∈ W₂ → z = x₀.1 ∨ z = u₂.1 := by
    intro z hz hz2
    rw [hmem2, hmem1] at hz2
    rcases hz2 with (hz0 | hzP0) | hzP1
    · rcases Finset.mem_insert.mp hz0 with rfl | hzW
      · exact Or.inl rfl
      · exact Or.inr (hPW 2 z hz hzW)
    · exact Or.inl (hdisj (by decide : (2 : Fin 3) ≠ 0) z hz hzP0)
    · exact Or.inl (hdisj (by decide : (2 : Fin 3) ≠ 1) z hz hzP1)
  obtain ⟨W₃, H₃, hsub23, _, hH₃, hpres3, _, hback3⟩ :=
    exists_subdivEdge_walk hH₂ hx2'' (P 2) (hP 2) hint2
  have hsubW : W ⊆ W₃ := ((Finset.subset_insert x W).trans hsub01).trans (hsub12.trans hsub23)
  refine ⟨W₃, H₃, hsub23 (hsub12 (hsub01 x₀.2)),
    ⟨hsubW, fun a b hab ↦ ?_⟩, hH₃, ?_⟩
  · have h0 : H₀.Adj ⟨a.1, Finset.mem_insert_of_mem a.2⟩
        ⟨b.1, Finset.mem_insert_of_mem b.2⟩ :=
      Or.inl ⟨a.2, b.2, hab⟩
    have h1 : H₁.Adj ⟨a.1, hsub01 (Finset.mem_insert_of_mem a.2)⟩
        ⟨b.1, hsub01 (Finset.mem_insert_of_mem b.2)⟩ := hpres1 _ _ h0 fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hx ((by rw [Subtype.ext_iff] at ha; exact ha : a.1 = x) ▸ a.2)
      · exact hx ((by rw [Subtype.ext_iff] at hb; exact hb : b.1 = x) ▸ b.2)
    have h2 : H₂.Adj ⟨a.1, hsub12 (hsub01 (Finset.mem_insert_of_mem a.2))⟩
        ⟨b.1, hsub12 (hsub01 (Finset.mem_insert_of_mem b.2))⟩ := hpres2 _ _ h1 fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hx ((by rw [Subtype.ext_iff] at ha; exact ha : a.1 = x) ▸ a.2)
      · exact hx ((by rw [Subtype.ext_iff] at hb; exact hb : b.1 = x) ▸ b.2)
    exact hpres3 _ _ h2 fun heq ↦ by
      rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hb⟩
      · exact hx ((by rw [Subtype.ext_iff] at ha; exact ha : a.1 = x) ▸ a.2)
      · exact hx ((by rw [Subtype.ext_iff] at hb; exact hb : b.1 = x) ▸ b.2)
  · intro a b hab
    rcases hback3 a b hab with ⟨ha2, hb2, hH2, hne2⟩ | hP2
    · rcases hback2 ⟨a.1, ha2⟩ ⟨b.1, hb2⟩ hH2 with ⟨ha1, hb1, hH1, hne1⟩ | hP1
      · rcases hback1 ⟨a.1, ha1⟩ ⟨b.1, hb1⟩ hH1 with ⟨ha0, hb0, hH0, hne0⟩ | hP0
        · rcases hH0 with ⟨haW, hbW, hHab⟩ | ⟨hax, hbu⟩ | ⟨hbx, hau⟩
          · exact hG hHab
          · rcases hbu with h0 | h1 | h2
            · exact (hne0 (Sym2.eq_iff.mpr (Or.inl ⟨hax, h0⟩))).elim
            · exact (hne1 (Sym2.eq_iff.mpr (Or.inl ⟨hax, h1⟩))).elim
            · exact (hne2 (Sym2.eq_iff.mpr (Or.inl ⟨hax, h2⟩))).elim
          · rcases hau with h0 | h1 | h2
            · exact (hne0 (Sym2.eq_iff.mpr (Or.inr ⟨h0, hbx⟩))).elim
            · exact (hne1 (Sym2.eq_iff.mpr (Or.inr ⟨h1, hbx⟩))).elim
            · exact (hne2 (Sym2.eq_iff.mpr (Or.inr ⟨h2, hbx⟩))).elim
        · change G.Adj a.1 b.1; exact Walk.adj_of_mem_edges (P 0) hP0
      · change G.Adj a.1 b.1; exact Walk.adj_of_mem_edges (P 1) hP1
    · change G.Adj a.1 b.1; exact Walk.adj_of_mem_edges (P 2) hP2

/-! ### Maximal Branch Paths and Uniqueness -/

/-- Every strictly internal vertex of a simple path `q` has two distinct neighbors in
`q.support`. -/
lemma exists_two_neighbors_mem_support {W : Type u} {H : SimpleGraph W}
    {a b : W} (q : H.Walk a b) (hq : q.IsPath)
    {z : W} (hz : z ∈ q.support) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ H.Adj z u₁ ∧ H.Adj z u₂ ∧
      u₁ ∈ q.support ∧ u₂ ∈ q.support := by
  induction q with
  | nil =>
    exact (hza (by simpa using hz)).elim
  | @cons a w b haw q' ih =>
    have hq' := (Walk.cons_isPath_iff haw q').mp hq
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact (hza rfl).elim
    · by_cases hzw : z = w
      · subst hzw
        cases q' with
        | nil => exact (hzb rfl).elim
        | @cons _ w₂ _ hww₂ q'' =>
          have haw2 : a ≠ w₂ := fun heq ↦ by
            have hno := hq'.2; rw [heq] at hno
            exact hno (List.mem_cons_of_mem z (Walk.start_mem_support q''))
          refine ⟨a, w₂, haw2, haw.symm, hww₂, List.mem_cons_self,
            List.mem_cons_of_mem a (List.mem_cons_of_mem z (Walk.start_mem_support q''))⟩
      · obtain ⟨u₁, u₂, hne, h1, h2, hm1, hm2⟩ := ih hq'.1 hz' hzw hzb
        exact ⟨u₁, u₂, hne, h1, h2, List.mem_cons_of_mem a hm1, List.mem_cons_of_mem a hm2⟩

/-- If `z` is a strictly internal degree-2 vertex of a simple path `q`, then every neighbor of `z`
already lies in `q.support`. -/
lemma mem_support_of_adj_internal {W : Type u} {H : SimpleGraph W}
    {a b : W} (q : H.Walk a b) (hq : q.IsPath)
    {z : W} (hz : z ∈ q.support) (hza : z ≠ a) (hzb : z ≠ b)
    (hdeg : H.HasDegTwo z) {v : W} (hzv : H.Adj z v) : v ∈ q.support := by
  obtain ⟨u₁, u₂, h12, hz1, hz2, hm1, hm2⟩ :=
    exists_two_neighbors_mem_support q hq hz hza hzb
  obtain ⟨d₁, d₂, _, _, _, honly⟩ := hdeg
  rcases honly u₁ hz1 with rfl | rfl <;> rcases honly u₂ hz2 with rfl | rfl
  · exact (h12 rfl).elim
  · rcases honly v hzv with rfl | rfl
    · exact hm1
    · exact hm2
  · rcases honly v hzv with rfl | rfl
    · exact hm2
    · exact hm1
  · exact (h12 rfl).elim

/-- If `q : H.Walk x y` is a maximal branch path (`¬ H.HasDegTwo x`, `¬ H.HasDegTwo y`), `a` is
strictly internal to `q`, and `H.SameBranchPath a b`, then `b ∈ q.support`. -/
lemma mem_support_of_sameBranchPath_internal {W : Type u} {H : SimpleGraph W}
    {x y : W} (q : H.Walk x y) (hq : q.IsPath)
    (hx : ¬ H.HasDegTwo x) (hy : ¬ H.HasDegTwo y)
    (hq_int : ∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z)
    {a b : W} (ha : a ∈ q.support) (hax : a ≠ x) (hay : a ≠ y)
    (hab : H.SameBranchPath a b) : b ∈ q.support := by
  have hwalk : ∀ {u v : W} (p : H.Walk u v),
      (∀ z ∈ p.support, z ≠ v → H.HasDegTwo z) →
      u ∈ q.support → u ≠ x → u ≠ y → v ∈ q.support := by
    intro u v p
    induction p with
    | nil => intro _ hu _ _; exact hu
    | @cons u w v huw p' ih =>
      intro hdeg hu hux huy
      have hw_mem : w ∈ q.support :=
        mem_support_of_adj_internal q hq hu hux huy (hq_int u hu hux huy) huw
      by_cases hwv : w = v
      · exact hwv ▸ hw_mem
      · have hw_deg : H.HasDegTwo w :=
          hdeg w (List.mem_cons_of_mem u (Walk.start_mem_support p')) hwv
        exact ih (fun z hz hzv ↦ hdeg z (List.mem_cons_of_mem u hz) hzv)
          hw_mem (fun h ↦ hx (h ▸ hw_deg)) (fun h ↦ hy (h ▸ hw_deg))
  obtain ⟨p, _, hp_int⟩ := hab
  refine hwalk p (fun z hz hzb ↦ ?_) ha hax hay
  by_cases hza : z = a
  · exact hza ▸ hq_int a ha hax hay
  · exact hp_int z hz hza hzb

lemma start_notMem_support_dropUntil {W : Type u} [DecidableEq W] {H : SimpleGraph W}
    {x y : W} (q : H.Walk x y) (hq : q.IsPath)
    {a : W} (ha : a ∈ q.support) (hax : a ≠ x) :
    x ∉ (q.dropUntil a ha).support := by
  induction q with
  | nil => exact (hax (by simpa using ha)).elim
  | @cons x w y hxw q' _ =>
    have hq' := (Walk.cons_isPath_iff hxw q').mp hq
    have hx_ne : x ≠ a := hax.symm
    have hmem : a ∈ q'.support := (List.mem_cons.mp ha).resolve_left hax
    have hdrop : (Walk.cons hxw q').dropUntil a ha = q'.dropUntil a hmem := by
      simp [Walk.dropUntil, hx_ne]
    rw [hdrop]
    intro hx_in
    exact hq'.2 (Walk.support_dropUntil_subset_support q' hmem hx_in)

lemma end_notMem_support_takeUntil {W : Type u} [DecidableEq W] {H : SimpleGraph W}
    {x y : W} (q : H.Walk x y) (hq : q.IsPath)
    {a : W} (ha : a ∈ q.support) (hay : a ≠ y) :
    y ∉ (q.takeUntil a ha).support := by
  induction q with
  | nil => exact (hay (by simpa using ha)).elim
  | @cons x w y hxw q' ih =>
    have hq' := (Walk.cons_isPath_iff hxw q').mp hq
    by_cases hxa : x = a
    · subst hxa
      simp [Walk.takeUntil, Ne.symm hay]
    · have hmem : a ∈ q'.support := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
      have htake : (Walk.cons hxw q').takeUntil a ha =
          Walk.cons hxw (q'.takeUntil a hmem) := by
        simp [Walk.takeUntil, hxa]
      rw [htake, Walk.support_cons, List.mem_cons]
      rintro (rfl | hy_in)
      · exact hq'.2 (Walk.end_mem_support q')
      · exact ih hq'.1 hmem hay hy_in

/-- Any two vertices on a simple path whose strictly internal vertices all have degree 2 satisfy
`SameBranchPath`. -/
lemma sameBranchPath_of_mem_support_of_branchPath {W : Type u} {H : SimpleGraph W}
    {x y : W} (q : H.Walk x y) (hq : q.IsPath)
    (hq_int : ∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z)
    {a b : W} (ha : a ∈ q.support) (hb : b ∈ q.support) :
    H.SameBranchPath a b := by
  classical
  have hsplit : b ∈ (q.takeUntil a ha).support ∨ b ∈ (q.dropUntil a ha).support := by
    have h := Walk.take_spec q ha
    rw [← h, Walk.mem_support_append_iff] at hb
    exact hb
  rcases hsplit with hb1 | hb2
  · have hq1 : (q.takeUntil a ha).IsPath := hq.takeUntil ha
    refine SameBranchPath.symm ⟨(q.takeUntil a ha).dropUntil b hb1, hq1.dropUntil hb1,
      fun z hz hzb hza ↦ ?_⟩
    have hz1 : z ∈ (q.takeUntil a ha).support :=
      Walk.support_dropUntil_subset_support (q.takeUntil a ha) hb1 hz
    have hzq : z ∈ q.support := Walk.support_takeUntil_subset_support q ha hz1
    refine hq_int z hzq (fun hzx ↦ ?_) (fun hzy ↦ ?_)
    · by_cases hbx : b = x
      · exact hzb (hzx.trans hbx.symm)
      · exact start_notMem_support_dropUntil (q.takeUntil a ha) hq1 hb1 hbx (hzx ▸ hz)
    · by_cases hay : a = y
      · exact hza (hzy.trans hay.symm)
      · exact end_notMem_support_takeUntil q hq ha hay (hzy ▸ hz1)
  · have hq2 : (q.dropUntil a ha).IsPath := hq.dropUntil ha
    refine ⟨(q.dropUntil a ha).takeUntil b hb2, hq2.takeUntil hb2, fun z hz hza hzb ↦ ?_⟩
    have hz2 : z ∈ (q.dropUntil a ha).support :=
      Walk.support_takeUntil_subset_support (q.dropUntil a ha) hb2 hz
    have hzq : z ∈ q.support := Walk.support_dropUntil_subset_support q ha hz2
    refine hq_int z hzq (fun hzx ↦ ?_) (fun hzy ↦ ?_)
    · by_cases hax : a = x
      · exact hza (hzx.trans hax.symm)
      · exact start_notMem_support_dropUntil q hq ha hax (hzx ▸ hz2)
    · by_cases hby : b = y
      · exact hzb (hzy.trans hby.symm)
      · exact end_notMem_support_takeUntil (q.dropUntil a ha) hq2 hb2 hby (hzy ▸ hz)

/-- Every pair of vertices with `SameBranchPath` in an `IsSubdivThreeConn` graph lies on a maximal
branch path connecting two distinct branch vertices. -/
theorem exists_maximal_branchPath {W : Type u} [Finite W] {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) {a b : W} (hbp : H.SameBranchPath a b) :
    ∃ (x y : W) (q : H.Walk x y), x ≠ y ∧ ¬ H.HasDegTwo x ∧ ¬ H.HasDegTwo y ∧
      q.IsPath ∧ (∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z) ∧
      a ∈ q.support ∧ b ∈ q.support := by
  classical
  cases nonempty_fintype W
  let P : ℕ → Prop := fun n ↦
    ∃ (x y : W) (q : H.Walk x y), q.length = n ∧ 1 ≤ q.length ∧ q.IsPath ∧
      (∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z) ∧
      a ∈ q.support ∧ b ∈ q.support
  have hbound : ∀ n, P n → n ≤ Fintype.card W := by
    rintro n ⟨x, y, q, rfl, _, hq, _, _, _⟩
    have hlen : q.support.length ≤ Fintype.card W := hq.support_nodup.length_le_card
    rw [Walk.length_support] at hlen
    omega
  have hex0 : ∃ n, n ≤ Fintype.card W ∧ P n := by
    by_cases hab : a = b
    · subst hab
      have hdeg := h.two_le_degree a
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have hne : (H.neighborFinset a).Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨w, hw⟩ := hne
      have haw : H.Adj a w := (mem_neighborFinset H a w).mp hw
      have hP1 : P 1 := ⟨a, w, Walk.cons haw Walk.nil, rfl, le_rfl,
        Walk.IsPath.cons Walk.IsPath.nil (by simp [haw.ne]),
        fun z hz hza hzw ↦ by
          simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hz
          rcases hz with rfl | rfl <;> contradiction,
        List.mem_cons_self, List.mem_cons_self⟩
      exact ⟨1, hbound 1 hP1, hP1⟩
    · obtain ⟨p, hp, hint⟩ := hbp
      have hpos : 1 ≤ p.length := by
        cases p with
        | nil => exact (hab rfl).elim
        | cons _ _ => simp
      have hPp : P p.length := ⟨a, b, p, rfl, hpos, hp, hint,
        Walk.start_mem_support p, Walk.end_mem_support p⟩
      exact ⟨p.length, hbound p.length hPp, hPp⟩
  let m := Nat.findGreatest P (Fintype.card W)
  obtain ⟨n0, hn0_le, hPn0⟩ := hex0
  have hPm : P m := Nat.findGreatest_spec hn0_le hPn0
  have hm_max : ∀ n, m < n → ¬ P n := fun n hmn hPn ↦
    Nat.findGreatest_is_greatest hmn (hbound n hPn) hPn
  have hnot_deg_start : ∀ {x y : W} (q : H.Walk x y), q.length = m → 1 ≤ q.length →
      q.IsPath → (∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z) →
      a ∈ q.support → b ∈ q.support → ¬ H.HasDegTwo x := by
    intro x y q hlen hpos hq hint ha hb hx
    cases q with
    | nil => simp at hpos
    | @cons x w y hxw q' =>
      have hq' := (Walk.cons_isPath_iff hxw q').mp hq
      have hxy : x ≠ y := fun h ↦ hq'.2 (h ▸ Walk.end_mem_support q')
      obtain ⟨u₁, u₂, hu1, hu2, hu12, honly⟩ := hx
      have hs_ex : ∃ s : W, H.Adj x s ∧ s ≠ w := by
        rcases honly w hxw with rfl | rfl
        · exact ⟨u₂, hu2, hu12.symm⟩
        · exact ⟨u₁, hu1, hu12⟩
      obtain ⟨s, hxs, hsw⟩ := hs_ex
      by_cases hs_mem : s ∈ (Walk.cons hxw q').support
      · rcases List.mem_cons.mp hs_mem with rfl | hs_q'
        · exact hxs.ne rfl
        · by_cases hsy : s = y
          · subst hsy
            have hclosed : ∀ u ∈ (Walk.cons hxw q').support, u ≠ s →
                ∀ v, H.Adj u v → v ∈ (Walk.cons hxw q').support := by
              intro u hu hus v huv
              by_cases hux : u = x
              · subst hux
                rcases honly v huv with hv1 | hv2 <;> rcases honly w hxw with hw1 | hw2
                · exact List.mem_cons_of_mem u
                    ((hv1.trans hw1.symm) ▸ Walk.start_mem_support q')
                · rcases honly s hxs with hs1 | hs2
                  · exact List.mem_cons_of_mem u
                      ((hv1.trans hs1.symm) ▸ Walk.end_mem_support q')
                  · exact (hsw (hs2.trans hw2.symm)).elim
                · rcases honly s hxs with hs1 | hs2
                  · exact (hsw (hs1.trans hw1.symm)).elim
                  · exact List.mem_cons_of_mem u
                      ((hv2.trans hs2.symm) ▸ Walk.end_mem_support q')
                · exact List.mem_cons_of_mem u
                    ((hv2.trans hw2.symm) ▸ Walk.start_mem_support q')
              · exact mem_support_of_adj_internal (Walk.cons hxw q') hq hu hux hus
                  (hint u hu hux hus) huv
            have hex_out : ∃ v : W, v ∉ (Walk.cons hxw q').support := by
              have hbr := h.four_le_card_branch
              let B := Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v
              change 4 ≤ B.card at hbr
              by_contra hall
              have hall' : ∀ v : W, v ∈ (Walk.cons hxw q').support :=
                fun v ↦ not_not.mp fun hv ↦ hall ⟨v, hv⟩
              have hsub : B ⊆ {s} := by
                intro v hv
                rw [Finset.mem_singleton]
                by_contra hvs
                have hv3 : 3 ≤ H.degree v := (Finset.mem_filter.mp hv).2
                have hv2 : H.HasDegTwo v := by
                  by_cases hvx : v = x
                  · exact hvx ▸ ⟨u₁, u₂, hu1, hu2, hu12, honly⟩
                  · exact hint v (hall' v) hvx hvs
                have := hasDegTwo_iff_degree_eq_two.mp hv2
                omega
              have hc := Finset.card_le_card hsub
              simp only [Finset.card_singleton] at hc
              omega
            obtain ⟨v, hv_out⟩ := hex_out
            have hvs : v ≠ s := fun h ↦
              hv_out (h ▸ (List.mem_cons_of_mem x (Walk.end_mem_support q') :
                s ∈ (Walk.cons hxw q').support))
            have hreach : (H.induce ({s} : Set W)ᶜ).Reachable ⟨x, hxy⟩ ⟨v, hvs⟩ :=
              isVertexReachable_def.mp ((h.isVertexConnected_two).isVertexReachable x v)
                (by simp) hxy hvs
            obtain ⟨p⟩ := hreach
            have hstep : ∀ {c d : (({s} : Set W)ᶜ : Set W)}
                (r : (H.induce ({s} : Set W)ᶜ).Walk c d),
                c.1 ∈ (Walk.cons hxw q').support → d.1 ∈ (Walk.cons hxw q').support := by
              intro c d r
              induction r with
              | nil => exact id
              | @cons c₁ c₂ c₃ hadj _ ihr =>
                intro hc1
                exact ihr (hclosed c₁.1 hc1 c₁.2 c₂.1 hadj)
            exact hv_out (hstep p List.mem_cons_self)
          · obtain ⟨v₁, v₂, hv12, hsv1, hsv2, hm1, hm2⟩ :=
              exists_two_neighbors_mem_support q' hq'.1 hs_q' hsw hsy
            have hs_deg : H.HasDegTwo s := hint s hs_mem hxs.ne.symm hsy
            obtain ⟨d₁, d₂, _, _, _, hdonly⟩ := hs_deg
            have hv1x : v₁ ≠ x := fun h ↦ hq'.2 (h ▸ hm1)
            have hv2x : v₂ ≠ x := fun h ↦ hq'.2 (h ▸ hm2)
            rcases hdonly v₁ hsv1 with rfl | rfl <;>
              rcases hdonly v₂ hsv2 with rfl | rfl <;>
              rcases hdonly x hxs.symm with h3 | h4
            · exact hv12 rfl
            · exact hv12 rfl
            · exact hv1x h3.symm
            · exact hv2x h4.symm
            · exact hv2x h3.symm
            · exact hv1x h4.symm
            · exact hv12 rfl
            · exact hv12 rfl
      · let q_ext : H.Walk s y := Walk.cons hxs.symm (Walk.cons hxw q')
        have hq_ext : q_ext.IsPath := Walk.IsPath.cons hq hs_mem
        have hP_ext : P (m + 1) := by
          refine ⟨s, y, q_ext, by simp [q_ext, ← hlen], by simp [q_ext], hq_ext,
            fun z hz hzs hzy ↦ ?_, List.mem_cons_of_mem s ha, List.mem_cons_of_mem s hb⟩
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact (hzs rfl).elim
          · by_cases hzx : z = x
            · exact hzx ▸ ⟨u₁, u₂, hu1, hu2, hu12, honly⟩
            · exact hint z hz' hzx hzy
        exact hm_max (m + 1) (Nat.lt_succ_self m) hP_ext
  obtain ⟨x, y, q, hlen, hpos, hq, hint, ha, hb⟩ := hPm
  have hxy : x ≠ y := by
    cases q with
    | nil => simp at hpos
    | @cons x w y hxw q' =>
      exact fun h ↦ ((Walk.cons_isPath_iff hxw q').mp hq).2 (h ▸ Walk.end_mem_support q')
  have hx_ndeg : ¬ H.HasDegTwo x := hnot_deg_start q hlen hpos hq hint ha hb
  have hy_ndeg : ¬ H.HasDegTwo y := hnot_deg_start q.reverse
    (by simp [hlen]) (by simp [hpos]) hq.reverse
    (fun z hz hzy hzx ↦ hint z (List.mem_reverse.mp (Walk.support_reverse q ▸ hz)) hzx hzy)
    (Walk.support_reverse q ▸ List.mem_reverse.mpr ha)
    (Walk.support_reverse q ▸ List.mem_reverse.mpr hb)
  exact ⟨x, y, q, hxy, hx_ndeg, hy_ndeg, hq, hint, ha, hb⟩

/-- In a finite 3-vertex-connected graph, no vertex has degree 2. -/
lemma not_hasDegTwo_of_isVertexConnected_three {W : Type u} [Finite W] {H : SimpleGraph W}
    (h3 : H.IsVertexConnected 3) (x : W) : ¬ H.HasDegTwo x := by
  classical
  cases nonempty_fintype W
  intro hd
  have h2 := hasDegTwo_iff_degree_eq_two.mp hd
  have h3d := h3.three_le_degree_of_three x
  omega

/-- Two simple paths with the same support are equal. -/
lemma walk_eq_of_support_eq {W : Type u} {H : SimpleGraph W}
    {x y : W} {q₁ q₂ : H.Walk x y} (h : q₁.support = q₂.support) : q₁ = q₂ := by
  induction q₁ with
  | nil =>
    cases q₂ with
    | nil => rfl
    | cons _ _ => simp at h
  | @cons x w₁ y h1 r1 ih =>
    cases q₂ with
    | nil => simp at h
    | @cons _ w₂ _ h2 r2 =>
      simp only [Walk.support_cons, List.cons.injEq, true_and] at h
      have hw : w₁ = w₂ := by cases r1 <;> cases r2 <;> simp_all
      subst hw
      rw [ih h]

/-- In an `IsSubdivThreeConn` graph, any two branch paths connecting the same pair of branch
vertices are identical. -/
theorem IsSubdivThreeConn.branchPath_eq {W : Type u} [hfin : Finite W] {H : SimpleGraph W}
    (h : IsSubdivThreeConn H) {x y : W}
    (hx : ¬ H.HasDegTwo x) (hy : ¬ H.HasDegTwo y)
    {q₁ q₂ : H.Walk x y} (hq₁ : q₁.IsPath) (hq₂ : q₂.IsPath)
    (hi₁ : ∀ z ∈ q₁.support, z ≠ x → z ≠ y → H.HasDegTwo z)
    (hi₂ : ∀ z ∈ q₂.support, z ≠ x → z ≠ y → H.HasDegTwo z) :
    q₁ = q₂ := by
  revert hfin x y q₁ q₂
  induction h with
  | @base W H h3 =>
    intro hfin x y hx hy q₁ q₂ hq₁ hq₂ hi₁ hi₂
    apply walk_eq_of_support_eq
    have hshort : ∀ (q : H.Walk x y), q.IsPath →
        (∀ z ∈ q.support, z ≠ x → z ≠ y → H.HasDegTwo z) →
        q.support = [x] ∨ q.support = [x, y] := by
      intro q hq hi
      cases q with
      | nil => exact Or.inl rfl
      | @cons x w y hxw q' =>
        cases q' with
        | nil => exact Or.inr rfl
        | @cons _ w₂ _ hww₂ q'' =>
          have hq' := (Walk.cons_isPath_iff hxw _).mp hq
          have hq'' := (Walk.cons_isPath_iff hww₂ _).mp hq'.1
          have hwy : w ≠ y := fun h ↦ hq''.2 (h ▸ Walk.end_mem_support q'')
          have hw_deg : H.HasDegTwo w :=
            hi w (List.mem_cons_of_mem x List.mem_cons_self) hxw.ne.symm hwy
          exact (not_hasDegTwo_of_isVertexConnected_three h3 w hw_deg).elim
    rcases hshort q₁ hq₁ hi₁ with h1 | h1 <;> rcases hshort q₂ hq₂ hi₂ with h2 | h2
    · exact h1.trans h2.symm
    · have hxy : x = y := by
        cases q₁ with
        | nil => rfl
        | cons _ _ => simp at h1
      subst hxy
      have hnd := hq₂.support_nodup
      rw [h2] at hnd
      simp at hnd
    · have hxy : x = y := by
        cases q₂ with
        | nil => rfl
        | cons _ _ => simp at h2
      subst hxy
      have hnd := hq₁.support_nodup
      rw [h1] at hnd
      simp at hnd
    · exact h1.trans h2.symm
  | @subdiv W H w u v hu hv huv_ne huv_nadj hdeg h' ih =>
    intro hfin x y hx hy q₁ q₂ hq₁ hq₂ hi₁ hi₂
    classical
    have hxw : x ≠ w := fun h' ↦ hx (h' ▸ ⟨u, v, hu, hv, huv_ne, hdeg⟩)
    have hyw : y ≠ w := fun h' ↦ hy (h' ▸ ⟨u, v, hu, hv, huv_ne, hdeg⟩)
    have hproj : ∀ (n : ℕ) {a b : W} (q : H.Walk a b),
        q.length ≤ n → q.IsPath → (haw : a ≠ w) → (hbw : b ≠ w) →
        ∃ q' : (contractEdgeSubtype H v w).Walk ⟨a, haw⟩ ⟨b, hbw⟩,
          q'.support.map Subtype.val = q.support.filter (fun t ↦ decide (t ≠ w)) := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihq =>
        intro a b q hlen hq haw hbw
        cases q with
        | nil =>
          exact ⟨Walk.nil, by simp [haw]⟩
        | @cons a c b hac r =>
          have hr := (Walk.cons_isPath_iff hac r).mp hq
          by_cases hcw : c = w
          · subst c
            cases r with
            | nil => exact (hbw rfl).elim
            | @cons _ d _ hwd r' =>
              have hr' := (Walk.cons_isPath_iff hwd r').mp hr.1
              have hdw : d ≠ w := hwd.ne.symm
              have had : a ≠ d := fun h ↦ by
                have hd_in : d ∈ (Walk.cons hwd r').support :=
                  List.mem_cons_of_mem w (Walk.start_mem_support r')
                have hno := hr.2
                rw [h] at hno
                exact hno hd_in
              obtain ⟨q', hq'⟩ :=
                ihq r'.length (by simp at hlen; omega) r' le_rfl hr'.1 hdw hbw
              have hadj : (contractEdgeSubtype H v w).Adj ⟨a, haw⟩ ⟨d, hdw⟩ := by
                rw [contractVertex_adj_iff]
                refine ⟨fun h' ↦ had (congrArg Subtype.val h'), ?_⟩
                rcases hdeg a hac.symm with rfl | rfl <;> rcases hdeg d hwd with rfl | rfl
                · exact (had rfl).elim
                · exact Or.inr (Or.inr ⟨rfl, hac⟩)
                · exact Or.inr (Or.inl ⟨rfl, hwd⟩)
                · exact (had rfl).elim
              refine ⟨Walk.cons hadj q', ?_⟩
              simp [haw, hq']
          · obtain ⟨q', hq'⟩ := ihq r.length (by simp at hlen; omega) r le_rfl hr.1 hcw hbw
            have hadj : (contractEdgeSubtype H v w).Adj ⟨a, haw⟩ ⟨c, hcw⟩ :=
              (contractVertex_adj_iff).mpr
                ⟨fun h' ↦ hac.ne (congrArg Subtype.val h'), Or.inl hac⟩
            refine ⟨Walk.cons hadj q', ?_⟩
            simp [haw, hq']
    obtain ⟨q₁', hq₁'_supp⟩ := hproj q₁.length q₁ le_rfl hq₁ hxw hyw
    obtain ⟨q₂', hq₂'_supp⟩ := hproj q₂.length q₂ le_rfl hq₂ hxw hyw
    have hq₁'_path : q₁'.IsPath := Walk.IsPath.mk'
      (List.Nodup.of_map Subtype.val (hq₁'_supp ▸ hq₁.support_nodup.filter _))
    have hq₂'_path : q₂'.IsPath := Walk.IsPath.mk'
      (List.Nodup.of_map Subtype.val (hq₂'_supp ▸ hq₂.support_nodup.filter _))
    have hmem_of_supp : ∀ {q : H.Walk x y}
        {q' : (contractEdgeSubtype H v w).Walk ⟨x, hxw⟩ ⟨y, hyw⟩},
        q'.support.map Subtype.val = q.support.filter (fun t ↦ decide (t ≠ w)) →
        ∀ z ∈ q'.support, z.1 ∈ q.support := by
      intro q q' hsp z hz
      have h1 : z.1 ∈ q'.support.map Subtype.val := List.mem_map_of_mem hz
      rw [hsp, List.mem_filter] at h1
      exact h1.1
    have hq'_eq : q₁' = q₂' := ih
      (fun hd ↦ hx ((hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg _).mp hd))
      (fun hd ↦ hy ((hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg _).mp hd))
      hq₁'_path hq₂'_path
      (fun z hz hzx hzy ↦ (hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg z).mpr
        (hi₁ z.1 (hmem_of_supp hq₁'_supp z hz)
          (fun h' ↦ hzx (Subtype.ext h')) (fun h' ↦ hzy (Subtype.ext h'))))
      (fun z hz hzx hzy ↦ (hasDegTwo_contractVertex_iff hu hv huv_ne huv_nadj hdeg z).mpr
        (hi₂ z.1 (hmem_of_supp hq₂'_supp z hz)
          (fun h' ↦ hzx (Subtype.ext h')) (fun h' ↦ hzy (Subtype.ext h'))))
    have hfilt : q₁.support.filter (fun t ↦ decide (t ≠ w)) =
        q₂.support.filter (fun t ↦ decide (t ≠ w)) := by
      rw [← hq₁'_supp, ← hq₂'_supp, hq'_eq]
    have hinj : ∀ (n : ℕ) {a b : W} (p₁ p₂ : H.Walk a b),
        p₁.length ≤ n → p₁.IsPath → p₂.IsPath → a ≠ w → b ≠ w →
        p₁.support.filter (fun t ↦ decide (t ≠ w)) =
          p₂.support.filter (fun t ↦ decide (t ≠ w)) → p₁ = p₂ := by
      intro n
      induction n using Nat.strongRecOn with
      | _ n ihp =>
        intro a b p₁ p₂ hlen hp₁ hp₂ haw hbw hfeq
        cases p₁ with
        | nil =>
          cases p₂ with
          | nil => rfl
          | @cons a c _ hac r₂ =>
            have hab : a ≠ a := fun _ ↦
              ((Walk.cons_isPath_iff hac r₂).mp hp₂).2 (Walk.end_mem_support r₂)
            exact (hab rfl).elim
        | @cons a c₁ b h1 r₁ =>
          have hr₁ := (Walk.cons_isPath_iff h1 r₁).mp hp₁
          cases p₂ with
          | nil =>
            exact (hr₁.2 (Walk.end_mem_support r₁)).elim
          | @cons _ c₂ _ h2 r₂ =>
            have hr₂ := (Walk.cons_isPath_iff h2 r₂).mp hp₂
            have hfeq' : r₁.support.filter (fun t ↦ decide (t ≠ w)) =
                r₂.support.filter (fun t ↦ decide (t ≠ w)) := by
              simpa [haw] using hfeq
            have hhead : ∀ {z : W} (q : H.Walk z b), z ≠ w →
                q.support.filter (fun t ↦ decide (t ≠ w)) =
                  z :: q.support.tail.filter (fun t ↦ decide (t ≠ w)) := by
              intro z q hzw
              cases q with
              | nil => simp [hzw]
              | cons _ _ => simp [hzw]
            by_cases hc1 : c₁ = w
            · subst c₁
              cases r₁ with
              | nil => exact (hbw rfl).elim
              | @cons _ d₁ _ h1d r₁' =>
                have hr₁' := (Walk.cons_isPath_iff h1d r₁').mp hr₁.1
                have hd1w : d₁ ≠ w := h1d.ne.symm
                have had1 : a ≠ d₁ := fun h ↦ by
                  have hd_in : d₁ ∈ (Walk.cons h1d r₁').support :=
                    List.mem_cons_of_mem w (Walk.start_mem_support r₁')
                  have hno := hr₁.2
                  rw [h] at hno
                  exact hno hd_in
                by_cases hc2 : c₂ = w
                · subst c₂
                  cases r₂ with
                  | nil => exact (hbw rfl).elim
                  | @cons _ d₂ _ h2d r₂' =>
                    have hr₂' := (Walk.cons_isPath_iff h2d r₂').mp hr₂.1
                    have hd2w : d₂ ≠ w := h2d.ne.symm
                    have hfeq'' : r₁'.support.filter (fun t ↦ decide (t ≠ w)) =
                        r₂'.support.filter (fun t ↦ decide (t ≠ w)) := by
                      simpa using hfeq'
                    rw [hhead r₁' hd1w, hhead r₂' hd2w, List.cons.injEq] at hfeq''
                    rcases hfeq'' with ⟨rfl, htail⟩
                    have htail' : r₁'.support.filter (fun t ↦ decide (t ≠ w)) =
                        r₂'.support.filter (fun t ↦ decide (t ≠ w)) := by
                      rw [hhead r₁' hd1w, hhead r₂' hd1w, htail]
                    rw [ihp r₁'.length (by simp at hlen; omega) r₁' r₂' le_rfl
                      hr₁'.1 hr₂'.1 hd1w hbw htail']
                · have hfeq'' : r₁'.support.filter (fun t ↦ decide (t ≠ w)) =
                      r₂.support.filter (fun t ↦ decide (t ≠ w)) := by
                    simpa using hfeq'
                  rw [hhead r₁' hd1w, hhead r₂ hc2, List.cons.injEq] at hfeq''
                  rcases hfeq'' with ⟨rfl, _⟩
                  rcases hdeg a h1.symm with rfl | rfl <;> rcases hdeg d₁ h1d with rfl | rfl
                  · exact (had1 rfl).elim
                  · exact (huv_nadj h2).elim
                  · exact (huv_nadj h2.symm).elim
                  · exact (had1 rfl).elim
            · by_cases hc2 : c₂ = w
              · subst c₂
                cases r₂ with
                | nil => exact (hbw rfl).elim
                | @cons _ d₂ _ h2d r₂' =>
                  have hd2w : d₂ ≠ w := h2d.ne.symm
                  have had2 : a ≠ d₂ := fun h ↦ by
                    have hd_in : d₂ ∈ (Walk.cons h2d r₂').support :=
                      List.mem_cons_of_mem w (Walk.start_mem_support r₂')
                    have hno := hr₂.2
                    rw [h] at hno
                    exact hno hd_in
                  have hfeq'' : r₁.support.filter (fun t ↦ decide (t ≠ w)) =
                      r₂'.support.filter (fun t ↦ decide (t ≠ w)) := by
                    simpa using hfeq'
                  rw [hhead r₁ hc1, hhead r₂' hd2w, List.cons.injEq] at hfeq''
                  rcases hfeq'' with ⟨rfl, _⟩
                  rcases hdeg a h2.symm with rfl | rfl <;> rcases hdeg c₁ h2d with rfl | rfl
                  · exact (had2 rfl).elim
                  · exact (huv_nadj h1).elim
                  · exact (huv_nadj h1.symm).elim
                  · exact (had2 rfl).elim
              · rw [hhead r₁ hc1, hhead r₂ hc2, List.cons.injEq] at hfeq'
                rcases hfeq' with ⟨rfl, htail⟩
                have htail' : r₁.support.filter (fun t ↦ decide (t ≠ w)) =
                    r₂.support.filter (fun t ↦ decide (t ≠ w)) := by
                  rw [hhead r₁ hc1, hhead r₂ hc1, htail]
                rw [ihp r₁.length (by simp at hlen; omega) r₁ r₂ le_rfl
                  hr₁.1 hr₂.1 hc1 hbw htail']
    exact hinj q₁.length q₁ q₂ le_rfl hq₁ hq₂ hxw hyw hfilt

/-! ### Path Trimming, Concatenation, and Branch-Path Splitting -/

/-- Along any simple path ending at a vertex satisfying `P`, there is a first vertex satisfying `P`,
and the prefix up to it meets `P` only at its endpoint. -/
lemma exists_first_mem_walk [DecidableEq V] {G : SimpleGraph V} {P : V → Prop}
    {s t : V} (p : G.Walk s t) (hp : p.IsPath) (ht : P t) :
    ∃ (v : V) (hv : v ∈ p.support), P v ∧
      ∀ z ∈ (p.takeUntil v hv).support, P z → z = v := by
  classical
  induction p with
  | @nil s =>
    exact ⟨s, Walk.start_mem_support _, ht, fun z hz _ ↦ by
      have hz' : z ∈ (Walk.nil : G.Walk s s).support :=
        Walk.support_takeUntil_subset_support _ _ hz
      simpa using hz'⟩
  | @cons s w t hsw p' ih =>
    have hp' := (Walk.cons_isPath_iff hsw p').mp hp
    by_cases hs : P s
    · refine ⟨s, List.mem_cons_self, hs, fun z hz _ ↦ ?_⟩
      simp only [Walk.takeUntil, dite_true, Walk.support_nil, List.mem_singleton] at hz
      exact hz
    · obtain ⟨v, hv, hPv, hfirst⟩ := ih hp'.1 ht
      have hsv : s ≠ v := fun h ↦ hs (h ▸ hPv)
      have hv_in : v ∈ (Walk.cons hsw p').support := List.mem_cons_of_mem s hv
      refine ⟨v, hv_in, hPv, fun z hz hPz ↦ ?_⟩
      have htake : (Walk.cons hsw p').takeUntil v hv_in = Walk.cons hsw (p'.takeUntil v hv) := by
        simp [Walk.takeUntil, hsv]
      rw [htake, Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact (hs hPz).elim
      · exact hfirst z hz' hPz

/-- Concatenating `p₁.reverse` and `p₂` for two simple paths starting at `x` whose supports
intersect only at `x` yields a simple path. -/
lemma isPath_reverse_append_of_inter_eq {G : SimpleGraph V} {x a b : V}
    (p₁ : G.Walk x a) (p₂ : G.Walk x b) (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hinter : ∀ z ∈ p₁.support, z ∈ p₂.support → z = x) :
    (p₁.reverse.append p₂).IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [Walk.support_append, List.nodup_append]
  have hsup2 : p₂.support = x :: p₂.support.tail := by cases p₂ <;> rfl
  have hnd2 : (x :: p₂.support.tail).Nodup := hsup2 ▸ hp₂.support_nodup
  have hnd2' := List.nodup_cons.mp hnd2
  refine ⟨hp₁.reverse.support_nodup, hnd2'.2, fun z hz1 w hz2 hzw ↦ ?_⟩
  subst hzw
  have hz_p1 : z ∈ p₁.support := List.mem_reverse.mp (Walk.support_reverse p₁ ▸ hz1)
  have hz_p2 : z ∈ p₂.support := hsup2 ▸ List.mem_cons_of_mem x hz2
  have hzx : z = x := hinter z hz_p1 hz_p2
  exact hnd2'.1 (hzx ▸ hz2)

/-- Given a maximal branch path `q : H.Walk x₀ y₀` of length at least 2 in a finite
`IsSubdivThreeConn` subgraph `(W, H)` of a 3-vertex-connected graph `G`, there exists a simple
`G`-path `R` from a strictly internal vertex `a₁` of `q` to `b₁ ∈ W \ q.support` whose internal
vertices lie outside `W`. -/
theorem exists_branch_chord {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {W : Finset V} {H : SimpleGraph W}
    (h : IsSubdivThreeConn H)
    {x₀ y₀ : W} (hx₀ : ¬ H.HasDegTwo x₀) (hy₀ : ¬ H.HasDegTwo y₀)
    {q : H.Walk x₀ y₀} (hq : q.IsPath) (hlen : 2 ≤ q.length)
    (hq_int : ∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z) :
    ∃ (a₁ b₁ : W) (R : G.Walk a₁.1 b₁.1),
      a₁ ∈ q.support ∧ a₁ ≠ x₀ ∧ a₁ ≠ y₀ ∧ b₁ ∉ q.support ∧
      R.IsPath ∧ (∀ z ∈ R.support, z ∈ W → z = a₁.1 ∨ z = b₁.1) ∧
      ¬ H.SameBranchPath a₁ b₁ := by
  classical
  have hex_int : ∃ a₀ : W, a₀ ∈ q.support ∧ a₀ ≠ x₀ ∧ a₀ ≠ y₀ := by
    cases q with
    | nil => simp at hlen
    | @cons x₀ w y₀ hxw q' =>
      cases q' with
      | nil => simp at hlen
      | @cons _ w₂ _ hww₂ q'' =>
        have hq' := (Walk.cons_isPath_iff hxw _).mp hq
        have hq'' := (Walk.cons_isPath_iff hww₂ _).mp hq'.1
        exact ⟨w, List.mem_cons_of_mem x₀ List.mem_cons_self, hxw.ne.symm,
          fun hwy ↦ hq''.2 (hwy ▸ Walk.end_mem_support q'')⟩
  obtain ⟨a₀, ha₀_mem, ha₀_x₀, ha₀_y₀⟩ := hex_int
  have hex_out : ∃ w₀ : W, w₀ ∉ q.support := by
    have hbr := h.four_le_card_branch
    let B := Finset.univ.filter fun v : W ↦ 3 ≤ H.degree v
    change 4 ≤ B.card at hbr
    by_contra hall
    have hall' : ∀ v : W, v ∈ q.support := fun v ↦ not_not.mp fun hv ↦ hall ⟨v, hv⟩
    have hsub : B ⊆ {x₀, y₀} := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases hvx : v = x₀
      · exact Or.inl hvx
      · by_cases hvy : v = y₀
        · exact Or.inr hvy
        · have hv3 : 3 ≤ H.degree v := (Finset.mem_filter.mp hv).2
          have hv2 := hasDegTwo_iff_degree_eq_two.mp (hq_int v (hall' v) hvx hvy)
          omega
    have hc := (Finset.card_le_card hsub).trans (Finset.card_le_two)
    omega
  obtain ⟨w₀, hw₀_out⟩ := hex_out
  have hw₀_x₀ : w₀ ≠ x₀ := fun h' ↦ hw₀_out (h' ▸ Walk.start_mem_support q)
  have hw₀_y₀ : w₀ ≠ y₀ := fun h' ↦ hw₀_out (h' ▸ Walk.end_mem_support q)
  have hS_card : ({x₀.1, y₀.1} : Set V).encard < 3 := by
    calc ({x₀.1, y₀.1} : Set V).encard
        = (({x₀.1, y₀.1} : Finset V) : Set V).encard := by simp
      _ = (({x₀.1, y₀.1} : Finset V).card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
      _ ≤ (2 : ℕ) := by exact_mod_cast Finset.card_le_two
      _ < 3 := by norm_num
  have ha₀_S : a₀.1 ∉ ({x₀.1, y₀.1} : Set V) := by
    rintro (h1 | h2)
    · exact ha₀_x₀ (Subtype.ext h1)
    · exact ha₀_y₀ (Subtype.ext h2)
  have hw₀_S : w₀.1 ∉ ({x₀.1, y₀.1} : Set V) := by
    rintro (h1 | h2)
    · exact hw₀_x₀ (Subtype.ext h1)
    · exact hw₀_y₀ (Subtype.ext h2)
  obtain ⟨r_ind⟩ :=
    isVertexReachable_def.mp (h3.isVertexReachable a₀.1 w₀.1) hS_card ha₀_S hw₀_S
  let r₀ : G.Walk a₀.1 w₀.1 :=
    r_ind.toPath.1.map (Embedding.induce ({x₀.1, y₀.1} : Set V)ᶜ).toHom
  have hr₀_path : r₀.IsPath :=
    r_ind.toPath.2.map (Embedding.induce (G := G) ({x₀.1, y₀.1} : Set V)ᶜ).injective
  have hr₀_noS : ∀ z ∈ r₀.support, z ≠ x₀.1 ∧ z ≠ y₀.1 := by
    intro z hz
    have hsup : r₀.support = r_ind.toPath.1.support.map Subtype.val := Walk.support_map _ _
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (hsup ▸ hz)
    exact ⟨fun h1 ↦ t.2 (Or.inl h1), fun h2 ↦ t.2 (Or.inr h2)⟩
  let Qset : Finset V := q.support.toFinset.image Subtype.val
  have hQset : ∀ z : V, z ∈ Qset ↔ ∃ hz : z ∈ W, (⟨z, hz⟩ : W) ∈ q.support := by
    intro z
    simp only [Qset, Finset.mem_image, List.mem_toFinset]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w.2, hw⟩
    · rintro ⟨hz, hw⟩; exact ⟨⟨z, hz⟩, hw, rfl⟩
  have hw₀_P1 : w₀.1 ∈ W ∧ w₀.1 ∉ Qset :=
    ⟨w₀.2, fun hm ↦ hw₀_out ((hQset w₀.1).mp hm).2⟩
  obtain ⟨b₁v, hb₁v, ⟨hb₁W, hb₁_nQ⟩, hfirst1⟩ :=
    exists_first_mem_walk (P := fun z ↦ z ∈ W ∧ z ∉ Qset) r₀ hr₀_path hw₀_P1
  let r₁ : G.Walk a₀.1 b₁v := r₀.takeUntil b₁v hb₁v
  have hr₁_path : r₁.IsPath := hr₀_path.takeUntil hb₁v
  have ha₀_in_rev : a₀.1 ∈ r₁.reverse.support :=
    Walk.support_reverse r₁ ▸ List.mem_reverse.mpr (Walk.start_mem_support r₁)
  have ha₀_Q : a₀.1 ∈ Qset := (hQset a₀.1).mpr ⟨a₀.2, ha₀_mem⟩
  obtain ⟨a₁v, ha₁v, ha₁_Q, hfirst2⟩ :=
    exists_first_mem_walk (P := fun z ↦ z ∈ Qset) r₁.reverse hr₁_path.reverse
      (by exact ha₀_Q)
  let R : G.Walk a₁v b₁v := (r₁.reverse.takeUntil a₁v ha₁v).reverse
  have hR_path : R.IsPath := (hr₁_path.reverse.takeUntil ha₁v).reverse
  obtain ⟨ha₁W, ha₁_q⟩ := (hQset a₁v).mp ha₁_Q
  let a₁ : W := ⟨a₁v, ha₁W⟩
  let b₁ : W := ⟨b₁v, hb₁W⟩
  have hR_sub_r0 : ∀ z ∈ R.support, z ∈ r₀.support := by
    intro z hz
    have h1 : z ∈ (r₁.reverse.takeUntil a₁v ha₁v).support :=
      List.mem_reverse.mp (Walk.support_reverse _ ▸ hz)
    have h2 : z ∈ r₁.reverse.support := Walk.support_takeUntil_subset_support _ ha₁v h1
    have h3 : z ∈ r₁.support := List.mem_reverse.mp (Walk.support_reverse _ ▸ h2)
    exact Walk.support_takeUntil_subset_support r₀ hb₁v h3
  have ha₁_x₀ : a₁ ≠ x₀ := fun h' ↦
    (hr₀_noS a₁v (hR_sub_r0 a₁v (Walk.start_mem_support R))).1 (congrArg Subtype.val h')
  have ha₁_y₀ : a₁ ≠ y₀ := fun h' ↦
    (hr₀_noS a₁v (hR_sub_r0 a₁v (Walk.start_mem_support R))).2 (congrArg Subtype.val h')
  have hb₁_out : b₁ ∉ q.support := fun hm ↦ hb₁_nQ ((hQset b₁v).mpr ⟨hb₁W, hm⟩)
  have hR_int : ∀ z ∈ R.support, z ∈ W → z = a₁.1 ∨ z = b₁.1 := by
    intro z hz hzW
    have h1 : z ∈ (r₁.reverse.takeUntil a₁v ha₁v).support :=
      List.mem_reverse.mp (Walk.support_reverse _ ▸ hz)
    by_cases hzQ : z ∈ Qset
    · exact Or.inl (hfirst2 z h1 hzQ)
    · have h2 : z ∈ r₁.support :=
        List.mem_reverse.mp (Walk.support_reverse _ ▸
          Walk.support_takeUntil_subset_support _ ha₁v h1)
      exact Or.inr (hfirst1 z h2 ⟨hzW, hzQ⟩)
  have hnsbp : ¬ H.SameBranchPath a₁ b₁ := fun hsbp ↦
    hb₁_out (mem_support_of_sameBranchPath_internal q hq hx₀ hy₀ hq_int
      ha₁_q ha₁_x₀ ha₁_y₀ hsbp)
  exact ⟨a₁, b₁, R, ha₁_q, ha₁_x₀, ha₁_y₀, hb₁_out, hR_path, hR_int, hnsbp⟩

/-- Attaching a chord `R` from a strictly internal vertex `a₁` of a maximal branch path
`q : H.Walk x₀ y₀` to `b₁ ∈ W \ q.support` splits `q` so that any maximal branch path of the
resulting graph `H₁` containing two distinct vertices of `q.support` has length strictly less than
`q.length`. -/
theorem attach_branch_chord_splits {G : SimpleGraph V}
    {W : Finset V} {H : SimpleGraph W} (h : IsSubdivThreeConn H)
    (hG : H ≤ G.induce (W : Set V))
    {x₀ y₀ : W} (hx₀ : ¬ H.HasDegTwo x₀) (hy₀ : ¬ H.HasDegTwo y₀)
    {q : H.Walk x₀ y₀} (hq : q.IsPath)
    (hq_int : ∀ z ∈ q.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z)
    {a₁ b₁ : W} (ha₁ : a₁ ∈ q.support) (ha₁_x₀ : a₁ ≠ x₀) (ha₁_y₀ : a₁ ≠ y₀)
    (hb₁_out : b₁ ∉ q.support) (R : G.Walk a₁.1 b₁.1) (hR_path : R.IsPath)
    (hR_int : ∀ z ∈ R.support, z ∈ W → z = a₁.1 ∨ z = b₁.1)
    (hnsbp : ¬ H.SameBranchPath a₁ b₁) :
    ∃ (W₁ : Finset V) (H₁ : SimpleGraph W₁) (hsub : W ⊆ W₁),
      (∀ z, z ∈ W₁ ↔ z ∈ W ∨ z ∈ R.support) ∧
      (∀ (u v : W), H.Adj u v → H₁.Adj ⟨u.1, hsub u.2⟩ ⟨v.1, hsub v.2⟩) ∧
      IsSubdivThreeConn H₁ ∧ H₁ ≤ G.induce (W₁ : Set V) ∧
      (∀ (u v : W), u ≠ v → u ∈ q.support → v ∈ q.support →
        ∀ (x₁ y₁ : W₁) (q₁ : H₁.Walk x₁ y₁),
          ¬ H₁.HasDegTwo x₁ → ¬ H₁.HasDegTwo y₁ → q₁.IsPath →
          (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
          ⟨u.1, hsub u.2⟩ ∈ q₁.support → ⟨v.1, hsub v.2⟩ ∈ q₁.support →
          q₁.length < q.length) := by
  classical
  have hab_ne : a₁ ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ ha₁)
  obtain ⟨W₁, H₁, hmem, ⟨hsub, hpres⟩, hH₁, hG₁, hRedges, hback⟩ :=
    exists_attachPath_of_not_sameBranchPath h hG hab_ne hnsbp R hR_path hR_int
  let hom : H →g H₁ := ⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun huv ↦ hpres _ _ huv⟩
  have hhom_inj : Function.Injective hom :=
    fun _ _ h' ↦ Subtype.ext (by rw [Subtype.ext_iff] at h'; exact h')
  have hndeg_of_H : ∀ w : W, ¬ H.HasDegTwo w → ¬ H₁.HasDegTwo (hom w) := by
    intro w hw h1
    have h2 : H₁.degree (hom w) = 2 := hasDegTwo_iff_degree_eq_two.mp h1
    have h3 : 3 ≤ H.degree w := by
      have h2w := h.two_le_degree w
      have hne2 : H.degree w ≠ 2 := fun hd ↦ hw (hasDegTwo_iff_degree_eq_two.mpr hd)
      omega
    have hle : H.degree w ≤ H₁.degree (hom w) := by
      have hsub_nb : (H.neighborFinset w).image hom ⊆ H₁.neighborFinset (hom w) := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
        exact (mem_neighborFinset H₁ _ _).mpr (hpres w s ((mem_neighborFinset H _ _).mp hs))
      have hc := Finset.card_le_card hsub_nb
      rw [Finset.card_image_of_injective _ hhom_inj] at hc
      exact hc
    omega
  have hx₀' : ¬ H₁.HasDegTwo (hom x₀) := hndeg_of_H x₀ hx₀
  have hy₀' : ¬ H₁.HasDegTwo (hom y₀) := hndeg_of_H y₀ hy₀
  have hdeg_ge3_end : ∀ w : W, (∃ t : W₁, H₁.Adj (hom w) t ∧
      ∀ ht : t.1 ∈ W, ¬ H.Adj w ⟨t.1, ht⟩) → ¬ H₁.HasDegTwo (hom w) := by
    rintro w ⟨t, hwt, hnew⟩ h1
    have h2 := hasDegTwo_iff_degree_eq_two.mp h1
    have h2w := h.two_le_degree w
    have hsub_nb : insert t ((H.neighborFinset w).image hom) ⊆ H₁.neighborFinset (hom w) := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact (mem_neighborFinset H₁ _ _).mpr hwt
      · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz'
        exact (mem_neighborFinset H₁ _ _).mpr (hpres w s ((mem_neighborFinset H _ _).mp hs))
    have ht_not : t ∉ (H.neighborFinset w).image hom := by
      intro hm
      obtain ⟨s, hs, hst⟩ := Finset.mem_image.mp hm
      have hst' : s.1 = t.1 := by rw [Subtype.ext_iff] at hst; exact hst
      have htW : t.1 ∈ W := hst' ▸ s.2
      have hsw : s = ⟨t.1, htW⟩ := Subtype.ext hst'
      exact hnew htW (hsw ▸ (mem_neighborFinset H _ _).mp hs)
    have hc := Finset.card_le_card hsub_nb
    rw [Finset.card_insert_of_notMem ht_not, Finset.card_image_of_injective _ hhom_inj] at hc
    change H.degree w + 1 ≤ H₁.degree (hom w) at hc
    omega
  have hwalk_first : ∀ {s t : V} (p : G.Walk s t), s ≠ t →
      ∃ w, G.Adj s w ∧ w ∈ p.support ∧ s(s, w) ∈ p.edges := by
    intro s t p hne
    cases p with
    | nil => exact (hne rfl).elim
    | @cons _ w _ hadj p' =>
      exact ⟨w, hadj, List.mem_cons_of_mem _ (Walk.start_mem_support p'), List.mem_cons_self⟩
  have ha₁' : ¬ H₁.HasDegTwo (hom a₁) := by
    obtain ⟨wR, haR, hwR_in, hedge⟩ := hwalk_first R (fun h' ↦ hab_ne (Subtype.ext h'))
    have hwR_W₁ : wR ∈ W₁ := (hmem wR).mpr (Or.inr hwR_in)
    refine hdeg_ge3_end a₁ ⟨⟨wR, hwR_W₁⟩, hRedges _ _ hedge, fun hwRW hadj ↦ ?_⟩
    rcases hR_int wR hwR_in hwRW with h1 | h2
    · exact haR.ne h1.symm
    · have hwb : (⟨wR, hwRW⟩ : W) = b₁ := Subtype.ext h2
      exact not_adj_of_not_sameBranchPath hnsbp (hwb ▸ hadj)
  have hb₁' : ¬ H₁.HasDegTwo (hom b₁) := by
    obtain ⟨wR, hbR, hwR_in_rev, hedge_rev⟩ :=
      hwalk_first R.reverse (fun h' ↦ hab_ne (Subtype.ext h'.symm))
    have hwR_in : wR ∈ R.support := List.mem_reverse.mp (Walk.support_reverse R ▸ hwR_in_rev)
    have hwR_W₁ : wR ∈ W₁ := (hmem wR).mpr (Or.inr hwR_in)
    have hedge : s(b₁.1, wR) ∈ R.edges := List.mem_reverse.mp (Walk.edges_reverse R ▸ hedge_rev)
    refine hdeg_ge3_end b₁ ⟨⟨wR, hwR_W₁⟩, hRedges _ _ hedge, fun hwRW hadj ↦ ?_⟩
    rcases hR_int wR hwR_in hwRW with h1 | h2
    · have hwa : (⟨wR, hwRW⟩ : W) = a₁ := Subtype.ext h1
      exact not_adj_of_not_sameBranchPath hnsbp (hwa ▸ hadj).symm
    · exact hbR.ne h2.symm
  have hdeg_keep : ∀ w : W, w ≠ a₁ → w ≠ b₁ → H.HasDegTwo w →
      H₁.HasDegTwo (hom w) := by
    intro w hwa hwb ⟨d₁, d₂, hd1, hd2, hd12, honly⟩
    refine ⟨hom d₁, hom d₂, hpres w d₁ hd1, hpres w d₂ hd2, hhom_inj.ne hd12,
      fun z hz ↦ ?_⟩
    rcases hback (hom w) z hz with ⟨_, hzW, hHwz⟩ | hRe
    · rcases honly ⟨z.1, hzW⟩ hHwz with h1 | h2
      · exact Or.inl (Subtype.ext (by rw [Subtype.ext_iff] at h1; exact h1))
      · exact Or.inr (Subtype.ext (by rw [Subtype.ext_iff] at h2; exact h2))
    · have hw_in : w.1 ∈ R.support := Walk.fst_mem_support_of_mem_edges R hRe
      rcases hR_int w.1 hw_in w.2 with h1 | h2
      · exact (hwa (Subtype.ext h1)).elim
      · exact (hwb (Subtype.ext h2)).elim
  let qL : H.Walk x₀ a₁ := q.takeUntil a₁ ha₁
  let qR : H.Walk a₁ y₀ := q.dropUntil a₁ ha₁
  have hqL_path : qL.IsPath := hq.takeUntil ha₁
  have hqR_path : qR.IsPath := hq.dropUntil ha₁
  have hq_len_sum : qL.length + qR.length = q.length := by
    have hsp := Walk.take_spec q ha₁
    have := congrArg Walk.length hsp
    rw [Walk.length_append] at this
    exact this
  have hqL_pos : 1 ≤ qL.length := by
    cases h : qL with
    | nil => exact (ha₁_x₀ rfl).elim
    | cons _ _ => simp
  have hqR_pos : 1 ≤ qR.length := by
    cases h : qR with
    | nil => exact (ha₁_y₀ rfl).elim
    | cons _ _ => simp
  have hqL_lt : qL.length < q.length := by omega
  have hqR_lt : qR.length < q.length := by omega
  let qL' : H₁.Walk (hom x₀) (hom a₁) := qL.map hom
  let qR' : H₁.Walk (hom a₁) (hom y₀) := qR.map hom
  have hqL'_len : qL'.length = qL.length := Walk.length_map hom qL
  have hqR'_len : qR'.length = qR.length := Walk.length_map hom qR
  have hqL'_path : qL'.IsPath := hqL_path.map hhom_inj
  have hqR'_path : qR'.IsPath := hqR_path.map hhom_inj
  have hqL'_int : ∀ z ∈ qL'.support, z ≠ hom x₀ → z ≠ hom a₁ →
      H₁.HasDegTwo z := by
    intro z hz hzx hza
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    change w ∈ (q.takeUntil a₁ ha₁).support at hw
    have hwq : w ∈ q.support := Walk.support_takeUntil_subset_support q ha₁ hw
    have hwx : w ≠ x₀ := fun h' ↦ hzx (congrArg hom h')
    have hwa : w ≠ a₁ := fun h' ↦ hza (congrArg hom h')
    have hwy : w ≠ y₀ := fun h' ↦
      end_notMem_support_takeUntil q hq ha₁ ha₁_y₀ (h' ▸ hw)
    have hwb : w ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ hwq)
    exact hdeg_keep w hwa hwb (hq_int w hwq hwx hwy)
  have hqR'_int : ∀ z ∈ qR'.support, z ≠ hom a₁ → z ≠ hom y₀ →
      H₁.HasDegTwo z := by
    intro z hz hza hzy
    rw [Walk.support_map, List.mem_map] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    change w ∈ (q.dropUntil a₁ ha₁).support at hw
    have hwq : w ∈ q.support := Walk.support_dropUntil_subset_support q ha₁ hw
    have hwa : w ≠ a₁ := fun h' ↦ hza (congrArg hom h')
    have hwy : w ≠ y₀ := fun h' ↦ hzy (congrArg hom h')
    have hwx : w ≠ x₀ := fun h' ↦
      start_notMem_support_dropUntil q hq ha₁ ha₁_x₀ (h' ▸ hw)
    have hwb : w ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ hwq)
    exact hdeg_keep w hwa hwb (hq_int w hwq hwx hwy)
  have hlen_of_internal : ∀ {p₀ p₁ : W₁} (p : H₁.Walk p₀ p₁),
      ¬ H₁.HasDegTwo p₀ → ¬ H₁.HasDegTwo p₁ → p.IsPath →
      (∀ z ∈ p.support, z ≠ p₀ → z ≠ p₁ → H₁.HasDegTwo z) →
      ∀ {x₁ y₁ : W₁} (q₁ : H₁.Walk x₁ y₁),
        ¬ H₁.HasDegTwo x₁ → ¬ H₁.HasDegTwo y₁ → q₁.IsPath →
        (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
        ∀ z, z ∈ p.support → z ≠ p₀ → z ≠ p₁ → z ∈ q₁.support →
          q₁.length = p.length := by
    intro p₀ p₁ p hp0 hp1 hp hp_int x₁ y₁ q₁ hx1 hy1 hq1 hq1_int z hzp hzp0 hzp1 hzq1
    have hz_deg : H₁.HasDegTwo z := hp_int z hzp hzp0 hzp1
    have hzx1 : z ≠ x₁ := fun h' ↦ hx1 (h' ▸ hz_deg)
    have hx1_in : x₁ ∈ p.support := mem_support_of_sameBranchPath_internal p hp hp0 hp1 hp_int
      hzp hzp0 hzp1 (sameBranchPath_of_mem_support_of_branchPath q₁ hq1 hq1_int hzq1
        (Walk.start_mem_support q₁))
    have hy1_in : y₁ ∈ p.support := mem_support_of_sameBranchPath_internal p hp hp0 hp1 hp_int
      hzp hzp0 hzp1 (sameBranchPath_of_mem_support_of_branchPath q₁ hq1 hq1_int hzq1
        (Walk.end_mem_support q₁))
    have hx1_end : x₁ = p₀ ∨ x₁ = p₁ := by
      by_cases h0 : x₁ = p₀
      · exact Or.inl h0
      · by_cases h1 : x₁ = p₁
        · exact Or.inr h1
        · exact (hx1 (hp_int x₁ hx1_in h0 h1)).elim
    have hy1_end : y₁ = p₀ ∨ y₁ = p₁ := by
      by_cases h0 : y₁ = p₀
      · exact Or.inl h0
      · by_cases h1 : y₁ = p₁
        · exact Or.inr h1
        · exact (hy1 (hp_int y₁ hy1_in h0 h1)).elim
    have hx1y1 : x₁ ≠ y₁ := fun h' ↦ by
      subst h'
      cases q₁ with
      | nil => exact hzx1 (by simpa using hzq1)
      | cons hstep r => exact ((Walk.cons_isPath_iff hstep r).mp hq1).2 (Walk.end_mem_support r)
    rcases hx1_end with rfl | rfl <;> rcases hy1_end with rfl | rfl
    · exact (hx1y1 rfl).elim
    · rw [hH₁.branchPath_eq hp0 hp1 hq1 hp hq1_int hp_int]
    · have hrev := hH₁.branchPath_eq hp0 hp1 hq1.reverse hp
        (fun t ht htp0 htp1 ↦ hq1_int t (List.mem_reverse.mp (Walk.support_reverse q₁ ▸ ht))
          htp1 htp0) hp_int
      simpa using congrArg Walk.length hrev
    · exact (hx1y1 rfl).elim
  have hcontra : ∀ (p : H₁.Walk (hom x₀) (hom y₀)), p.IsPath →
      (∀ z ∈ p.support, z ≠ hom x₀ → z ≠ hom y₀ → H₁.HasDegTwo z) → False := by
    intro p hp hp_int
    have hx0_b1 : x₀ ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ Walk.start_mem_support q)
    have hy0_b1 : y₀ ≠ b₁ := fun h' ↦ hb₁_out (h' ▸ Walk.end_mem_support q)
    have hno_R : ∀ {z₁ z₂ : W₁}, s(z₁, z₂) ∈ p.edges →
        ∃ (hz1 : z₁.1 ∈ W) (hz2 : z₂.1 ∈ W),
          H.Adj ⟨z₁.1, hz1⟩ ⟨z₂.1, hz2⟩ := by
      intro z₁ z₂ he
      rcases hback z₁ z₂ (Walk.adj_of_mem_edges p he) with hH_e | hR_e
      · exact hH_e
      · exfalso
        have hz1_in : z₁ ∈ p.support := Walk.fst_mem_support_of_mem_edges p he
        have hz1_R : z₁.1 ∈ R.support := Walk.fst_mem_support_of_mem_edges R hR_e
        have hnot_ab : ∀ w : W₁, w ∈ p.support → w ≠ hom a₁ ∧ w ≠ hom b₁ := by
          intro w hw
          refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
          · rw [h1] at hw
            exact ha₁' (hp_int _ hw (hhom_inj.ne ha₁_x₀) (hhom_inj.ne ha₁_y₀))
          · rw [h2] at hw
            exact hb₁' (hp_int _ hw (hhom_inj.ne hx0_b1.symm) (hhom_inj.ne hy0_b1.symm))
        have hwalk_out : ∀ {c d : W₁} (r : H₁.Walk c d),
            (∀ w ∈ r.support, w ≠ hom a₁ ∧ w ≠ hom b₁) →
            c.1 ∈ R.support → d.1 ∈ R.support := by
          intro c d r hr hcR
          induction r with
          | nil => exact hcR
          | @cons c₁ c₂ _ hc12 r' ihr =>
            have hc1_ab := hr c₁ List.mem_cons_self
            have hc1_notW : c₁.1 ∉ W := by
              intro hW
              rcases hR_int c₁.1 hcR hW with h1 | h2
              · exact hc1_ab.1 (Subtype.ext h1)
              · exact hc1_ab.2 (Subtype.ext h2)
            have hc2_R : c₂.1 ∈ R.support := by
              rcases hback c₁ c₂ hc12 with ⟨hW, _, _⟩ | hRe2
              · exact (hc1_notW hW).elim
              · exact Walk.snd_mem_support_of_mem_edges R hRe2
            exact ihr (fun w hw ↦ hr w (List.mem_cons_of_mem c₁ hw)) hc2_R
        have hy_R : (hom y₀).1 ∈ R.support :=
          hwalk_out (p.dropUntil z₁ hz1_in)
            (fun w hw ↦ hnot_ab w (Walk.support_dropUntil_subset_support p hz1_in hw)) hz1_R
        rcases hR_int y₀.1 hy_R y₀.2 with h1 | h2
        · exact ha₁_y₀ (Subtype.ext h1.symm)
        · exact hy0_b1 (Subtype.ext h2)
    have hlift_aux : ∀ {c d : W₁} (r : H₁.Walk c d),
        (∀ {z₁ z₂ : W₁}, s(z₁, z₂) ∈ r.edges →
          ∃ (hz1 : z₁.1 ∈ W) (hz2 : z₂.1 ∈ W),
            H.Adj ⟨z₁.1, hz1⟩ ⟨z₂.1, hz2⟩) →
        ∀ (hc : c.1 ∈ W) (hd : d.1 ∈ W),
          ∃ rH : H.Walk ⟨c.1, hc⟩ ⟨d.1, hd⟩, rH.support.map hom = r.support := by
      intro c d r
      induction r with
      | nil =>
        intro _ _ _
        exact ⟨Walk.nil, by simp only [Walk.support_nil, List.map_cons, List.map_nil]; rfl⟩
      | @cons c₁ c₂ d _ r' ihr =>
        intro hedge hc hd
        obtain ⟨hc1, hc2, hH12⟩ := hedge (z₁ := c₁) (z₂ := c₂) List.mem_cons_self
        obtain ⟨rH', hrH'⟩ := ihr (fun he ↦ hedge (List.mem_cons_of_mem _ he)) hc2 hd
        exact ⟨Walk.cons hH12 rH', by simp only [Walk.support_cons, List.map_cons, hrH']; rfl⟩
    obtain ⟨pH, hpH⟩ := hlift_aux p (fun he ↦ hno_R he) x₀.2 y₀.2
    have hpH_path : pH.IsPath := Walk.IsPath.mk'
      (List.Nodup.of_map hom (hpH.symm ▸ hp.support_nodup))
    have hpH_int : ∀ z ∈ pH.support, z ≠ x₀ → z ≠ y₀ → H.HasDegTwo z := by
      intro z hz hzx hzy
      have hz1 : hom z ∈ p.support := hpH ▸ List.mem_map_of_mem hz
      have h1 := hp_int (hom z) hz1 (hhom_inj.ne hzx) (hhom_inj.ne hzy)
      by_contra hnot2
      exact hndeg_of_H z hnot2 h1
    have hpH_eq : pH = q := h.branchPath_eq hx₀ hy₀ hpH_path hq hpH_int hq_int
    have ha₁_in_p : hom a₁ ∈ p.support := hpH ▸ List.mem_map_of_mem (hpH_eq ▸ ha₁)
    exact ha₁' (hp_int _ ha₁_in_p (hhom_inj.ne ha₁_x₀) (hhom_inj.ne ha₁_y₀))
  have hend_match : ∀ {x₁ y₁ : W₁} (q₁ : H₁.Walk x₁ y₁),
      (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
      ∀ w : W₁, ¬ H₁.HasDegTwo w → w ∈ q₁.support → w = x₁ ∨ w = y₁ := by
    intro x₁ y₁ q₁ hq1_int w hw hwm
    by_cases h1 : w = x₁
    · exact Or.inl h1
    · by_cases h2 : w = y₁
      · exact Or.inr h2
      · exact (hw (hq1_int w hwm h1 h2)).elim
  have hlen_pair : ∀ {p₀ p₁ : W₁} (p : H₁.Walk p₀ p₁),
      p₀ ≠ p₁ → ¬ H₁.HasDegTwo p₀ → ¬ H₁.HasDegTwo p₁ → p.IsPath →
      (∀ z ∈ p.support, z ≠ p₀ → z ≠ p₁ → H₁.HasDegTwo z) →
      ∀ {x₁ y₁ : W₁} (q₁ : H₁.Walk x₁ y₁), q₁.IsPath →
        (∀ z ∈ q₁.support, z ≠ x₁ → z ≠ y₁ → H₁.HasDegTwo z) →
        p₀ ∈ q₁.support → p₁ ∈ q₁.support → q₁.length = p.length := by
    intro p₀ p₁ p hpne hp0 hp1 hp hp_int x₁ y₁ q₁ hq1 hq1_int h0 h1
    rcases hend_match q₁ hq1_int p₀ hp0 h0 with rfl | rfl <;>
      rcases hend_match q₁ hq1_int p₁ hp1 h1 with rfl | rfl
    · exact (hpne rfl).elim
    · rw [hH₁.branchPath_eq hp0 hp1 hq1 hp hq1_int hp_int]
    · have hrev := hH₁.branchPath_eq hp0 hp1 hq1.reverse hp
        (fun t ht ha hb ↦ hq1_int t
          (List.mem_reverse.mp (Walk.support_reverse q₁ ▸ ht)) hb ha) hp_int
      simpa using congrArg Walk.length hrev
    · exact (hpne rfl).elim
  refine ⟨W₁, H₁, hsub, hmem, hpres, hH₁, hG₁, ?_⟩
  intro u v huv huq hvq x₁ y₁ q₁ hx₁ hy₁ hq₁ hq₁_int hu₁ hv₁
  have hcheck_u : ∀ w : W, w ∈ q.support → hom w ∈ q₁.support →
      w = x₀ ∨ w = a₁ ∨ w = y₀ ∨ q₁.length < q.length := by
    intro w hwq hw1
    by_cases hwx : w = x₀
    · exact Or.inl hwx
    · by_cases hwa : w = a₁
      · exact Or.inr (Or.inl hwa)
      · by_cases hwy : w = y₀
        · exact Or.inr (Or.inr (Or.inl hwy))
        · refine Or.inr (Or.inr (Or.inr ?_))
          have hsp := Walk.take_spec q ha₁
          rw [← hsp, Walk.mem_support_append_iff] at hwq
          rcases hwq with hwL | hwR
          · have hmemL : hom w ∈ qL'.support :=
              Walk.support_map hom qL ▸ List.mem_map_of_mem hwL
            have heq := hlen_of_internal qL' hx₀' ha₁' hqL'_path hqL'_int
              q₁ hx₁ hy₁ hq₁ hq₁_int (hom w) hmemL (hhom_inj.ne hwx) (hhom_inj.ne hwa) hw1
            exact (heq.trans hqL'_len).trans_lt hqL_lt
          · have hmemR : hom w ∈ qR'.support :=
              Walk.support_map hom qR ▸ List.mem_map_of_mem hwR
            have heq := hlen_of_internal qR' ha₁' hy₀' hqR'_path hqR'_int
              q₁ hx₁ hy₁ hq₁ hq₁_int (hom w) hmemR (hhom_inj.ne hwa) (hhom_inj.ne hwy) hw1
            exact (heq.trans hqR'_len).trans_lt hqR_lt
  have hx0y0 : x₀ ≠ y₀ := by
    rintro rfl
    cases q with
    | nil => exact ha₁_x₀ (by simpa using ha₁)
    | cons hstep r => exact ((Walk.cons_isPath_iff hstep r).mp hq).2 (Walk.end_mem_support r)
  have hnot_x0y0 : hom x₀ ∈ q₁.support → hom y₀ ∈ q₁.support → False := by
    intro hx0m hy0m
    rcases hend_match q₁ hq₁_int (hom x₀) hx₀' hx0m with rfl | rfl <;>
      rcases hend_match q₁ hq₁_int (hom y₀) hy₀' hy0m with hEq | hEq
    · exact hhom_inj.ne hx0y0.symm hEq
    · subst hEq; exact hcontra q₁ hq₁ hq₁_int
    · subst hEq
      exact hcontra q₁.reverse hq₁.reverse
        (fun t ht ha hb ↦ hq₁_int t
          (List.mem_reverse.mp (Walk.support_reverse q₁ ▸ ht)) hb ha)
    · exact hhom_inj.ne hx0y0.symm hEq
  rcases hcheck_u u huq hu₁ with rfl | rfl | rfl | hlt
  · rcases hcheck_u v hvq hv₁ with h | rfl | rfl | hlt
    · exact (huv h.symm).elim
    · have := hlen_pair qL' (hhom_inj.ne ha₁_x₀.symm) hx₀' ha₁' hqL'_path hqL'_int
        q₁ hq₁ hq₁_int hu₁ hv₁
      exact (this.trans hqL'_len).trans_lt hqL_lt
    · exact (hnot_x0y0 hu₁ hv₁).elim
    · exact hlt
  · rcases hcheck_u v hvq hv₁ with rfl | h | rfl | hlt
    · have := hlen_pair qL' (hhom_inj.ne ha₁_x₀.symm) hx₀' ha₁' hqL'_path hqL'_int
        q₁ hq₁ hq₁_int hv₁ hu₁
      exact (this.trans hqL'_len).trans_lt hqL_lt
    · exact (huv h.symm).elim
    · have := hlen_pair qR' (hhom_inj.ne ha₁_y₀) ha₁' hy₀' hqR'_path hqR'_int
        q₁ hq₁ hq₁_int hu₁ hv₁
      exact (this.trans hqR'_len).trans_lt hqR_lt
    · exact hlt
  · rcases hcheck_u v hvq hv₁ with rfl | rfl | h | hlt
    · exact (hnot_x0y0 hv₁ hu₁).elim
    · have := hlen_pair qR' (hhom_inj.ne ha₁_y₀) ha₁' hy₀' hqR'_path hqR'_int
        q₁ hq₁ hq₁_int hv₁ hu₁
      exact (this.trans hqR'_len).trans_lt hqR_lt
    · exact (huv h.symm).elim
    · exact hlt
  · exact hlt

end Exhaustion

end SimpleGraph
