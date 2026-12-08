/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.PairStability.Basic
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SpectralGraph.CanonicalGraphSpectra
public import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Connectivity, Bipartiteness, and Twin-Freeness of Direct Products

This module establishes the three direct-product inheritance criteria (`ProductCvn`) for
`SimpleGraph.tensorProd` — bipartiteness (`G.tensorProd H`), twin-freeness (`IsTwinFree`), and
Weichsel connectivity / two-component structure on bipartite connected pairs — together with the
elementary graph-invariant toolkit for complete graphs `completeGraph (Fin m)` and cycle graphs
`cycleGraph m` (`Connected`, `IsRegularOfDegree`, `IsVertexTransitive`, `IsTwinFree`,
`IsBipartite`), and explicit isolated-vertex sharpness witnesses for the twin-freeness criterion.

## Main declarations

* `SimpleGraph.tensorProd_isBipartite_of_left`, `SimpleGraph.tensorProd_isBipartite_of_right`,
  `SimpleGraph.tensorProd_isBipartite_iff`, `SimpleGraph.tensorProd_not_isBipartite_iff`:
  `G.tensorProd H` is non-bipartite iff both `G` and `H` are non-bipartite.
* `SimpleGraph.tensorProd_isTwinFree_of_isTwinFree`,
  `SimpleGraph.isTwinFree_left_of_tensorProd_isTwinFree`,
  `SimpleGraph.isTwinFree_right_of_tensorProd_isTwinFree`,
  `SimpleGraph.tensorProd_isTwinFree_iff`:
  twin-freeness of `G.tensorProd H` under the sharp non-isolated-vertex hypotheses.
* `SimpleGraph.Connected.neighborSet_nonempty`, `SimpleGraph.connected_of_tensorProd_connected`,
  `SimpleGraph.tensorProd_reachable_of_same_parity`, `SimpleGraph.Connected.exists_odd_closed_walk`,
  `SimpleGraph.tensorProd_connected_of_not_isBipartite`,
  `SimpleGraph.connectedComponentEquivBoolOfIsBipartite`,
  `SimpleGraph.not_tensorProd_connected_of_isBipartite`,
  `SimpleGraph.card_connectedComponent_tensorProd_of_isBipartite`,
  `SimpleGraph.tensorProd_connected_iff`:
  Weichsel connectivity and two-component theorem for direct products of connected graphs of
  order at least `2`.
* `SimpleGraph.not_isBipartite_completeGraph`, `SimpleGraph.nontrivial_aut_completeGraph`,
  `SimpleGraph.isVertexTransitive_cycleGraph`, `SimpleGraph.isTwinFree_cycleGraph_iff`,
  `SimpleGraph.isBipartite_cycleGraph_iff`, `SimpleGraph.nontrivial_aut_cycleGraph`: toolkit for
  `completeGraph (Fin m)` and `cycleGraph m`.
* Witnesses: `SimpleGraph.exists_nontrivial_isTwinFree_not_tensorProd_isTwinFree`,
  `SimpleGraph.isTwinFree_fin_one_completeGraph_fin_two_not_tensorProd_isTwinFree`,
  `SimpleGraph.card_connectedComponent_cycleGraph_four_six`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Bipartiteness of Direct Products -/

section ProductBipartite

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def walkRepeat {u : V} (p : G.Walk u u) :
    (k : ℕ) → {q : G.Walk u u // q.length = k * p.length}
  | 0 => ⟨Walk.nil, by simp⟩
  | k + 1 =>
    let q' := walkRepeat p k
    ⟨q'.1.append p, by rw [Walk.length_append, q'.2, Nat.succ_mul]⟩

private def walkPair {u₀ u₁ : V} {w₀ w₁ : W} :
    ∀ (p : G.Walk u₀ u₁) (q : H.Walk w₀ w₁),
      p.length = q.length → {r : (G.tensorProd H).Walk (u₀, w₀) (u₁, w₁) // r.length = p.length}
  | .nil, .nil, _ => ⟨Walk.nil, rfl⟩
  | .nil, .cons _ _, h => by simp at h
  | .cons _ _, .nil, h => by simp at h
  | .cons hp p', .cons hq q', hlen =>
    have hsub : p'.length = q'.length := by simpa [Walk.length_cons] using hlen
    let r' := walkPair p' q' hsub
    ⟨Walk.cons (tensorProd_adj.mpr ⟨hp, hq⟩) r'.1, by rw [Walk.length_cons, Walk.length_cons, r'.2]⟩

/-- If `G` is bipartite, then `G.tensorProd H` is bipartite. -/
theorem tensorProd_isBipartite_of_left (hG : G.IsBipartite) : (G.tensorProd H).IsBipartite := by
  obtain ⟨c⟩ := hG
  exact ⟨c.comp (G.tensorProdFst H)⟩

/-- If `H` is bipartite, then `G.tensorProd H` is bipartite. -/
theorem tensorProd_isBipartite_of_right (hH : H.IsBipartite) : (G.tensorProd H).IsBipartite := by
  obtain ⟨c⟩ := hH
  exact ⟨c.comp (G.tensorProdSnd H)⟩

/-- `G.tensorProd H` is bipartite if and only if at least one of `G` or `H` is bipartite. -/
theorem tensorProd_isBipartite_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProd H).IsBipartite ↔ G.IsBipartite ∨ H.IsBipartite := by
  refine ⟨fun hbip ↦ ?_,
    fun h ↦ h.elim tensorProd_isBipartite_of_left tensorProd_isBipartite_of_right⟩
  by_contra hboth
  rw [not_or] at hboth
  obtain ⟨hGnb, hHnb⟩ := hboth
  rw [isBipartite_iff_forall_walk_even] at hGnb hHnb hbip
  push Not at hGnb hHnb
  obtain ⟨u, p, hp⟩ := hGnb
  obtain ⟨w, q, hq⟩ := hHnb
  obtain ⟨p', hp'⟩ := walkRepeat p q.length
  obtain ⟨q', hq'⟩ := walkRepeat q p.length
  obtain ⟨r, hr⟩ := walkPair p' q' (by rw [hp', hq', mul_comm])
  have hodd : Odd r.length := by rw [hr, hp', mul_comm]; exact hp.mul hq
  exact (Nat.not_even_iff_odd.mpr hodd) (hbip (u, w) r)

/-- `G.tensorProd H` is non-bipartite if and only if both `G` and `H` are non-bipartite. -/
theorem tensorProd_not_isBipartite_iff (G : SimpleGraph V) (H : SimpleGraph W) :
    ¬ (G.tensorProd H).IsBipartite ↔ ¬ G.IsBipartite ∧ ¬ H.IsBipartite := by
  rw [tensorProd_isBipartite_iff, not_or]

end ProductBipartite

/-! ### 2. Twin-Freeness of Direct Products -/

section ProductTwinFree

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G` and `H` are twin-free and neither graph has isolated vertices, then `G.tensorProd H`
is twin-free. -/
theorem tensorProd_isTwinFree_of_isTwinFree (hG : G.IsTwinFree) (hH : H.IsTwinFree)
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty) (hHne : ∀ w : W, (H.neighborSet w).Nonempty) :
    (G.tensorProd H).IsTwinFree := by
  rw [isTwinFree_iff] at hG hH ⊢
  rintro ⟨u₁, w₁⟩ ⟨u₂, w₂⟩ hN
  have hNiff : ∀ v w, (G.Adj u₁ v ∧ H.Adj w₁ w) ↔ (G.Adj u₂ v ∧ H.Adj w₂ w) := fun v w ↦ by
    have h := Set.ext_iff.mp hN (v, w)
    simpa [mem_neighborSet, tensorProd_adj] using h
  obtain ⟨v₀, hv₀⟩ := hGne u₁
  obtain ⟨w₀, hw₀⟩ := hHne w₁
  have h00 := (hNiff v₀ w₀).mp ⟨hv₀, hw₀⟩
  have hu : u₁ = u₂ := hG <| Set.ext fun v ↦ by
    simp only [mem_neighborSet]
    exact ⟨fun h1 ↦ ((hNiff v w₀).mp ⟨h1, hw₀⟩).1, fun h2 ↦ ((hNiff v w₀).mpr ⟨h2, h00.2⟩).1⟩
  have hw : w₁ = w₂ := hH <| Set.ext fun w ↦ by
    simp only [mem_neighborSet]
    exact ⟨fun h1 ↦ ((hNiff v₀ w).mp ⟨hv₀, h1⟩).2, fun h2 ↦ ((hNiff v₀ w).mpr ⟨h00.1, h2⟩).2⟩
  exact Prod.ext hu hw

/-- If `W` is nonempty and `G.tensorProd H` is twin-free, then `G` is twin-free. -/
theorem isTwinFree_left_of_tensorProd_isTwinFree [Nonempty W] (htf : (G.tensorProd H).IsTwinFree) :
    G.IsTwinFree := by
  rw [isTwinFree_iff] at htf ⊢
  obtain ⟨w₀⟩ := ‹Nonempty W›
  intro u₁ u₂ huN
  have hpair : (G.tensorProd H).neighborSet (u₁, w₀) = (G.tensorProd H).neighborSet (u₂, w₀) := by
    ext ⟨v, w⟩
    have hv := Set.ext_iff.mp huN v
    simp only [mem_neighborSet, tensorProd_adj] at hv ⊢
    exact and_congr_left fun _ ↦ hv
  exact congrArg Prod.fst (htf hpair)

/-- If `V` is nonempty and `G.tensorProd H` is twin-free, then `H` is twin-free. -/
theorem isTwinFree_right_of_tensorProd_isTwinFree [Nonempty V] (htf : (G.tensorProd H).IsTwinFree) :
    H.IsTwinFree := by
  rw [isTwinFree_iff] at htf ⊢
  obtain ⟨v₀⟩ := ‹Nonempty V›
  intro w₁ w₂ hwN
  have hpair : (G.tensorProd H).neighborSet (v₀, w₁) = (G.tensorProd H).neighborSet (v₀, w₂) := by
    ext ⟨v, w⟩
    have hw := Set.ext_iff.mp hwN w
    simp only [mem_neighborSet, tensorProd_adj] at hw ⊢
    exact and_congr_right fun _ ↦ hw
  exact congrArg Prod.snd (htf hpair)

/-- When `G` and `H` are nonempty graphs without isolated vertices, `G.tensorProd H` is twin-free
if and only if both `G` and `H` are twin-free. -/
theorem tensorProd_isTwinFree_iff [Nonempty V] [Nonempty W]
    (hGne : ∀ v : V, (G.neighborSet v).Nonempty) (hHne : ∀ w : W, (H.neighborSet w).Nonempty) :
    (G.tensorProd H).IsTwinFree ↔ G.IsTwinFree ∧ H.IsTwinFree :=
  ⟨fun h ↦ ⟨isTwinFree_left_of_tensorProd_isTwinFree h,
      isTwinFree_right_of_tensorProd_isTwinFree h⟩,
    fun ⟨hG, hH⟩ ↦ tensorProd_isTwinFree_of_isTwinFree hG hH hGne hHne⟩

end ProductTwinFree

/-! ### 3. Connectivity and Two-Component Structure of Direct Products -/

section ProductConnected

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Every vertex in a connected graph on at least two vertices has a nonempty neighborhood. -/
theorem Connected.neighborSet_nonempty [Nontrivial V] (hconn : G.Connected) (v : V) :
    (G.neighborSet v).Nonempty := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne V
  have hz : ∃ z, z ≠ v := by
    by_cases h : a = v
    · exact ⟨b, h ▸ hab.symm⟩
    · exact ⟨a, h⟩
  obtain ⟨z, hzv⟩ := hz
  obtain ⟨p⟩ := hconn.preconnected v z
  cases p with
  | nil => exact absurd rfl hzv
  | @cons _ w _ hadj _ => exact ⟨w, hadj⟩

/-- If `G.tensorProd H` is connected, then both `G` and `H` are connected. -/
theorem connected_of_tensorProd_connected (hconn : (G.tensorProd H).Connected) :
    G.Connected ∧ H.Connected := by
  obtain ⟨⟨v₀, w₀⟩⟩ := hconn.nonempty
  have : Nonempty V := ⟨v₀⟩
  have : Nonempty W := ⟨w₀⟩
  refine ⟨⟨fun u₁ u₂ ↦ ?_⟩, ⟨fun w₁ w₂ ↦ ?_⟩⟩
  · obtain ⟨p⟩ := hconn.preconnected (u₁, w₀) (u₂, w₀)
    exact (p.map (G.tensorProdFst H)).reachable
  · obtain ⟨p⟩ := hconn.preconnected (v₀, w₁) (v₀, w₂)
    exact (p.map (G.tensorProdSnd H)).reachable

private def walkExtendTwoStep {a : V} {b : V} (hadj : G.Adj a b) :
    (k : ℕ) → {w : G.Walk a a // w.length = 2 * k}
  | 0 => ⟨Walk.nil, rfl⟩
  | k + 1 =>
    let w' := walkExtendTwoStep hadj k
    ⟨Walk.cons hadj (Walk.cons hadj.symm w'.1),
      by rw [Walk.length_cons, Walk.length_cons, w'.2]; omega⟩

/-- In `G.tensorProd H`, two pairs `(u₀, w₀)` and `(u₁, w₁)` are reachable whenever there exist
walks in `G` and `H` between their coordinates whose lengths have the same parity. -/
theorem tensorProd_reachable_of_same_parity [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) {u₀ u₁ : V} {w₀ w₁ : W}
    (p : G.Walk u₀ u₁) (q : H.Walk w₀ w₁) (hpar : p.length % 2 = q.length % 2) :
    (G.tensorProd H).Reachable (u₀, w₀) (u₁, w₁) := by
  rcases le_or_gt p.length q.length with hpq | hqp
  · obtain ⟨u', hu'⟩ := hG.neighborSet_nonempty u₀
    have hk_eq : q.length - p.length = 2 * ((q.length - p.length) / 2) := by omega
    obtain ⟨loop, hloop⟩ := walkExtendTwoStep hu' ((q.length - p.length) / 2)
    have hlen : (loop.append p).length = q.length := by
      rw [Walk.length_append, hloop]; omega
    exact (walkPair (loop.append p) q hlen).1.reachable
  · obtain ⟨w', hw'⟩ := hH.neighborSet_nonempty w₀
    have hk_eq : p.length - q.length = 2 * ((p.length - q.length) / 2) := by omega
    obtain ⟨loop, hloop⟩ := walkExtendTwoStep hw' ((p.length - q.length) / 2)
    have hlen : p.length = (loop.append q).length := by
      rw [Walk.length_append, hloop]; omega
    exact (walkPair p (loop.append q) hlen).1.reachable

/-- In a connected non-bipartite graph, every vertex lies on an odd closed walk. -/
theorem Connected.exists_odd_closed_walk (hG : G.Connected) (hnb : ¬ G.IsBipartite) (u : V) :
    ∃ c : G.Walk u u, Odd c.length := by
  rw [isBipartite_iff_forall_walk_even] at hnb
  push Not at hnb
  obtain ⟨v, c₀, hcv⟩ := hnb
  obtain ⟨p⟩ := hG.preconnected u v
  refine ⟨p.append (c₀.append p.reverse), ?_⟩
  rw [Walk.length_append, Walk.length_append, Walk.length_reverse]
  obtain ⟨m, hm⟩ := hcv
  exact ⟨m + p.length, by omega⟩

private lemma tensorProd_connected_of_left_not_isBipartite [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) (hnb : ¬ G.IsBipartite) :
    (G.tensorProd H).Connected := by
  have : Nonempty (V × W) := ⟨(hG.nonempty.some, hH.nonempty.some)⟩
  refine ⟨fun ⟨u₀, w₀⟩ ⟨u₁, w₁⟩ ↦ ?_⟩
  obtain ⟨p⟩ := hG.preconnected u₀ u₁
  obtain ⟨q⟩ := hH.preconnected w₀ w₁
  rcases Nat.mod_two_eq_zero_or_one p.length with hp | hp <;>
    rcases Nat.mod_two_eq_zero_or_one q.length with hq | hq
  · exact tensorProd_reachable_of_same_parity hG hH p q (hp.trans hq.symm)
  · obtain ⟨c, hc⟩ := hG.exists_odd_closed_walk hnb u₀
    have hpar : (c.append p).length % 2 = q.length % 2 := by
      rw [Walk.length_append]; obtain ⟨m, hm⟩ := hc; omega
    exact tensorProd_reachable_of_same_parity hG hH (c.append p) q hpar
  · obtain ⟨c, hc⟩ := hG.exists_odd_closed_walk hnb u₀
    have hpar : (c.append p).length % 2 = q.length % 2 := by
      rw [Walk.length_append]; obtain ⟨m, hm⟩ := hc; omega
    exact tensorProd_reachable_of_same_parity hG hH (c.append p) q hpar
  · exact tensorProd_reachable_of_same_parity hG hH p q (hp.trans hq.symm)

/-- **Weichsel's connectivity theorem (sufficient direction)**: if `G` and `H` are connected graphs
on at least two vertices and at least one of them is non-bipartite, then `G.tensorProd H` is
connected. -/
theorem tensorProd_connected_of_not_isBipartite [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) (hnb : ¬ G.IsBipartite ∨ ¬ H.IsBipartite) :
    (G.tensorProd H).Connected := by
  rcases hnb with hGnb | hHnb
  · exact tensorProd_connected_of_left_not_isBipartite hG hH hGnb
  · have hconn := tensorProd_connected_of_left_not_isBipartite hH hG hHnb
    exact (Iso.tensorProdComm : G.tensorProd H ≃g H.tensorProd G).connected_iff.mpr hconn

/-- Explicit bijection between the connected components of `G.tensorProd H` and `Bool` when `G`
and `H` are connected bipartite graphs on at least two vertices. -/
noncomputable def connectedComponentEquivBoolOfIsBipartite [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) (hGbip : G.IsBipartite) (hHbip : H.IsBipartite) :
    (G.tensorProd H).ConnectedComponent ≃ Bool := by
  classical
  let cG : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv hGbip.some
  let cH : H.Coloring Bool := H.recolorOfEquiv finTwoEquiv hHbip.some
  let u₀ : V := hG.nonempty.some
  let w₀ : W := hH.nonempty.some
  have hw₁_ex : ∃ w : W, H.Adj w₀ w := hH.neighborSet_nonempty w₀
  let w₁ : W := hw₁_ex.choose
  have hw₁ : H.Adj w₀ w₁ := hw₁_ex.choose_spec
  have hreach_col : ∀ {x y : V × W}, (G.tensorProd H).Reachable x y →
      (cG x.1 == cH x.2) = (cG y.1 == cH y.2) := by
    intro x y ⟨r⟩
    induction r with
    | nil => rfl
    | @cons a b _ hadj _ ih =>
      have hstep : (cG a.1 == cH a.2) = (cG b.1 == cH b.2) := by
        have ha1 := cG.valid (tensorProd_adj.mp hadj).1
        have ha2 := cH.valid (tensorProd_adj.mp hadj).2
        cases h1 : cG a.1 <;> cases h2 : cH a.2 <;>
          cases h3 : cG b.1 <;> cases h4 : cH b.2 <;> simp_all
      exact hstep.trans ih
  let f : (G.tensorProd H).ConnectedComponent → Bool :=
    ConnectedComponent.lift (fun x ↦ cG x.1 == cH x.2)
      fun {x y} (w : (G.tensorProd H).Walk x y) _ ↦ hreach_col ⟨w⟩
  have hf_inj : Function.Injective f := by
    intro a b
    refine Quot.inductionOn a fun x ↦ Quot.inductionOn b fun y hxy ↦ ?_
    apply ConnectedComponent.sound
    obtain ⟨p⟩ := hG.preconnected x.1 y.1
    obtain ⟨q⟩ := hH.preconnected x.2 y.2
    have hp := cG.even_length_iff_congr p
    have hq := cH.even_length_iff_congr q
    have hsame : (cG x.1 = true ↔ cG y.1 = true) ↔ (cH x.2 = true ↔ cH y.2 = true) := by
      have hxy' : (cG x.1 == cH x.2) = (cG y.1 == cH y.2) := hxy
      cases h1 : cG x.1 <;> cases h2 : cH x.2 <;>
        cases h3 : cG y.1 <;> cases h4 : cH y.2 <;> simp_all
    have hev : Even p.length ↔ Even q.length := hp.trans (hsame.trans hq.symm)
    have hpar : p.length % 2 = q.length % 2 := by
      rcases Nat.even_or_odd p.length with hp0 | hp1 <;>
        rcases Nat.even_or_odd q.length with hq0 | hq1
      · obtain ⟨m, hm⟩ := hp0; obtain ⟨n, hn⟩ := hq0; omega
      · exact absurd (hev.mp hp0) (Nat.not_even_iff_odd.mpr hq1)
      · exact absurd (hev.mpr hq0) (Nat.not_even_iff_odd.mpr hp1)
      · obtain ⟨m, hm⟩ := hp1; obtain ⟨n, hn⟩ := hq1; omega
    exact tensorProd_reachable_of_same_parity hG hH p q hpar
  have hf_surj : Function.Surjective f := fun b ↦ by
    have hcHne : cH w₀ ≠ cH w₁ := cH.valid hw₁
    have hmk : ∀ x, f ((G.tensorProd H).connectedComponentMk x) = (cG x.1 == cH x.2) :=
      fun _ ↦ rfl
    cases hb : b <;> cases hb0 : cG u₀ <;> cases hw0 : cH w₀ <;> cases hw1 : cH w₁
    all_goals first
      | exact absurd (hw0.trans hw1.symm) hcHne
      | exact ⟨(G.tensorProd H).connectedComponentMk (u₀, w₀),
          by rw [hmk, hb0, hw0]; decide⟩
      | exact ⟨(G.tensorProd H).connectedComponentMk (u₀, w₁),
          by rw [hmk, hb0, hw1]; decide⟩
  exact Equiv.ofBijective f ⟨hf_inj, hf_surj⟩

/-- If `G` and `H` are connected bipartite graphs on at least two vertices, then `G.tensorProd H`
is disconnected. -/
theorem not_tensorProd_connected_of_isBipartite [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) (hGbip : G.IsBipartite) (hHbip : H.IsBipartite) :
    ¬ (G.tensorProd H).Connected := fun hconn ↦ by
  let e := connectedComponentEquivBoolOfIsBipartite hG hH hGbip hHbip
  have hsub : Subsingleton (G.tensorProd H).ConnectedComponent :=
    ⟨fun a b ↦ Quot.inductionOn a fun x ↦ Quot.inductionOn b fun y ↦
      ConnectedComponent.eq.mpr (hconn.preconnected x y)⟩
  have heq : e (e.symm false) = e (e.symm true) := congrArg e (hsub.elim _ _)
  rw [e.apply_symm_apply, e.apply_symm_apply] at heq
  exact Bool.false_ne_true heq

/-- If `G` and `H` are connected bipartite graphs on at least two vertices, then `G.tensorProd H`
has exactly two connected components. -/
theorem card_connectedComponent_tensorProd_of_isBipartite [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) (hGbip : G.IsBipartite) (hHbip : H.IsBipartite) :
    Nat.card (G.tensorProd H).ConnectedComponent = 2 := by
  rw [Nat.card_congr (connectedComponentEquivBoolOfIsBipartite hG hH hGbip hHbip),
    Nat.card_eq_fintype_card, Fintype.card_bool]

/-- **Weichsel's theorem**: for connected graphs `G` and `H` on at least two vertices,
`G.tensorProd H` is connected if and only if at least one of `G` or `H` is non-bipartite. -/
theorem tensorProd_connected_iff [Nontrivial V] [Nontrivial W]
    (hG : G.Connected) (hH : H.Connected) :
    (G.tensorProd H).Connected ↔ ¬ G.IsBipartite ∨ ¬ H.IsBipartite := by
  refine ⟨fun hconn ↦ ?_, tensorProd_connected_of_not_isBipartite hG hH⟩
  by_contra hboth
  push Not at hboth
  exact not_tensorProd_connected_of_isBipartite hG hH hboth.1 hboth.2 hconn

end ProductConnected

/-! ### 4. Complete Graph and Cycle Graph Invariant Toolkit -/

section CompleteAndCycle

/-- Every complete graph on at least three vertices is non-bipartite. -/
theorem not_isBipartite_completeGraph {m : ℕ} (hm : 3 ≤ m) :
    ¬ (completeGraph (Fin m)).IsBipartite := by
  rw [completeGraph_eq_top, ← eoddGirth_eq_top]
  rw [eoddGirth_top (by simp [hm])]
  decide

/-- Every complete graph on at least two vertices has a nontrivial automorphism group. -/
theorem nontrivial_aut_completeGraph {m : ℕ} (hm : 2 ≤ m) :
    Nontrivial (completeGraph (Fin m) ≃g completeGraph (Fin m)) := by
  let e : Equiv.Perm (Fin m) := Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩
  refine ⟨1, Iso.completeGraph e, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h ⟨0, by omega⟩
  have h1 : (⟨0, by omega⟩ : Fin m) = (Iso.completeGraph e) ⟨0, by omega⟩ := h0
  change (⟨0, by omega⟩ : Fin m) = e ⟨0, by omega⟩ at h1
  rw [Equiv.swap_apply_left] at h1
  have hv := congrArg Fin.val h1
  dsimp at hv
  omega

/-- Every cycle graph `cycleGraph m` is vertex-transitive. -/
theorem isVertexTransitive_cycleGraph (m : ℕ) : (cycleGraph m).IsVertexTransitive := by
  cases m with
  | zero =>
    rw [isVertexTransitive_iff]
    intro u
    exact u.elim0
  | succ n =>
    rw [cycleGraph_eq_circulantGraph n]
    exact circulantGraph_isVertexTransitive {1}

private lemma four_ne_zero_fin_of_five_le {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (4 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 4 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

private lemma two_ne_zero_fin_of_five_le {m : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (2 : Fin m) ≠ 0 := by
  intro h
  have hv := congrArg Fin.val h
  change 2 % m = 0 at hv
  rw [Nat.mod_eq_of_lt (by omega)] at hv
  omega

/-- For `3 ≤ m`, `cycleGraph m` is twin-free if and only if `m ≠ 4`. -/
theorem isTwinFree_cycleGraph_iff {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsTwinFree ↔ m ≠ 4 := by
  rcases eq_or_ne m 4 with rfl | hne4
  · refine ⟨fun htf ↦ ?_, fun h ↦ absurd rfl h⟩
    have h02 : (0 : Fin 4) = 2 := htf (by ext x; fin_cases x <;> decide)
    exact absurd h02 (by decide)
  · refine ⟨fun _ ↦ hne4, fun _ ↦ ?_⟩
    rcases eq_or_lt_of_le hm with rfl | h4le
    · rw [cycleGraph_three_eq_top]
      exact isTwinFree_completeGraph (Fin 3)
    · have hm5 : 5 ≤ m := by omega
      obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      rw [isTwinFree_iff]
      intro u v huv
      have hset : ({u - 1, u + 1} : Set (Fin (n + 2))) = {v - 1, v + 1} := by
        simpa only [cycleGraph_neighborSet] using huv
      have hmem1 : u + 1 = v - 1 ∨ u + 1 = v + 1 := by
        have h := Set.ext_iff.mp hset (u + 1)
        have hm := h.mp (Or.inr rfl)
        simpa [or_comm] using hm
      have hmem2 : u - 1 = v - 1 ∨ u - 1 = v + 1 := by
        have h := Set.ext_iff.mp hset (u - 1)
        exact h.mp (Or.inl rfl)
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · have heq2 : u + 1 = u - 1 := h1.trans h2.symm
        have h2eq : (2 : Fin (n + 2)) = 1 + 1 := by
          ext; change 2 % (n + 2) = (1 % (n + 2) + 1 % (n + 2)) % (n + 2)
          simp only [Nat.mod_eq_of_lt (by omega : 1 < n + 2),
            Nat.mod_eq_of_lt (by omega : 2 < n + 2)]
        have hz : (2 : Fin (n + 2)) = 0 := by
          calc
            (2 : Fin (n + 2)) = 1 + 1 := h2eq
            _ = (u + 1) - (u - 1) := by abel
            _ = 0 := sub_eq_zero.mpr heq2
        exact absurd hz (two_ne_zero_fin_of_five_le hm5)
      · have hv_eq : v = u + (1 + 1) := by
          calc
            v = (v - 1) + 1 := (sub_add_cancel v 1).symm
            _ = (u + 1) + 1 := by rw [← h1]
            _ = u + (1 + 1) := by abel
        have h4eq : (4 : Fin (n + 2)) = 1 + 1 + 1 + 1 := by
          ext
          change 4 % (n + 2) =
            (((1 % (n + 2) + 1 % (n + 2)) % (n + 2) + 1 % (n + 2)) % (n + 2) +
              1 % (n + 2)) % (n + 2)
          simp only [Nat.mod_eq_of_lt (by omega : 1 < n + 2),
            Nat.mod_eq_of_lt (by omega : 2 < n + 2),
            Nat.mod_eq_of_lt (by omega : 3 < n + 2),
            Nat.mod_eq_of_lt (by omega : 4 < n + 2)]
        have hz : (4 : Fin (n + 2)) = 0 := by
          calc
            (4 : Fin (n + 2)) = 1 + 1 + 1 + 1 := h4eq
            _ = (u + (1 + 1) + 1) - (u - 1) := by abel
            _ = (v + 1) - (u - 1) := by rw [← hv_eq]
            _ = 0 := sub_eq_zero.mpr h2.symm
        exact absurd hz (four_ne_zero_fin_of_five_le hm5)
      · exact sub_left_inj.mp h2
      · exact add_right_cancel h1

/-- For `3 ≤ m`, `cycleGraph m` is bipartite if and only if `m` is even. -/
theorem isBipartite_cycleGraph_iff {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).IsBipartite ↔ Even m := by
  refine ⟨fun hbip ↦ ?_, fun hev ↦ ?_⟩
  · rcases Nat.even_or_odd m with he | ho
    · exact he
    · obtain ⟨k, rfl⟩ := ho
      have hk : 1 ≤ k := by omega
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      have hodd := not_isBipartite_cycleGraph_odd j
      rw [show 2 * (j + 1) + 1 = 2 * j + 3 by omega] at hbip
      exact absurd hbip hodd
  · obtain ⟨k, rfl⟩ := hev
    rw [← two_mul]
    exact isBipartite_cycleGraph_even k

/-- For `3 ≤ m`, `cycleGraph m` has a nontrivial automorphism group. -/
theorem nontrivial_aut_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    Nontrivial (cycleGraph m ≃g cycleGraph m) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  let φ : cycleGraph (n + 1) ≃g cycleGraph (n + 1) :=
    { toEquiv := Equiv.addRight (1 : Fin (n + 1))
      map_rel_iff' := by
        rw [cycleGraph_eq_circulantGraph n]
        intro u v
        exact circulantGraph_adj_translate }
  refine ⟨1, φ, fun h ↦ ?_⟩
  have h0 := DFunLike.congr_fun h (0 : Fin (n + 1))
  have h0' : (1 : Fin (n + 1)) = 0 := by
    simpa [φ] using h0
  have hv := congrArg Fin.val h0'
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hv
  exact one_ne_zero hv

end CompleteAndCycle

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Sharpness witness for `tensorProd_isTwinFree_iff`: even on nonempty finite graphs of order at
least `2` (`K_2 ⊕g K_1` and `K_2`), both factors can be twin-free while their direct product has
twins (`(inr 0, 0)` and `(inr 0, 1)` are both isolated). -/
theorem exists_nontrivial_isTwinFree_not_tensorProd_isTwinFree :
    ∃ (G : SimpleGraph (Fin 2 ⊕ Fin 1)) (H : SimpleGraph (Fin 2)),
      G.IsTwinFree ∧ H.IsTwinFree ∧ ¬ (G.tensorProd H).IsTwinFree := by
  let G : SimpleGraph (Fin 2 ⊕ Fin 1) := completeGraph (Fin 2) ⊕g completeGraph (Fin 1)
  let H : SimpleGraph (Fin 2) := completeGraph (Fin 2)
  refine ⟨G, H, ?_, isTwinFree_completeGraph (Fin 2), fun htf ↦ ?_⟩
  · rw [isTwinFree_iff]
    intro u v huv
    rcases u with u | u <;> rcases v with v | v
    · have h0 : ∀ w : Fin 2, (completeGraph (Fin 2)).Adj u w ↔ (completeGraph (Fin 2)).Adj v w :=
        fun w ↦ by simpa [G, mem_neighborSet] using Set.ext_iff.mp huv (.inl w)
      exact congrArg Sum.inl (isTwinFree_completeGraph (Fin 2) (Set.ext h0))
    · have hu : G.Adj (.inl u) (.inl (1 - u)) := by
        change (completeGraph (Fin 2)).Adj u (1 - u)
        fin_cases u <;> decide
      have hv : G.Adj (.inr v) (.inl (1 - u)) := (Set.ext_iff.mp huv (.inl (1 - u))).mp hu
      simp [G] at hv
    · have hv : G.Adj (.inr u) (.inl (1 - v)) := (Set.ext_iff.mp huv (.inl (1 - v))).mpr (by
        change (completeGraph (Fin 2)).Adj v (1 - v)
        fin_cases v <;> decide)
      simp [G] at hv
    · exact congrArg Sum.inr (Subsingleton.elim u v)
  · rw [isTwinFree_iff] at htf
    have hpair : (G.tensorProd H).neighborSet (.inr (0 : Fin 1), (0 : Fin 2)) =
        (G.tensorProd H).neighborSet (.inr (0 : Fin 1), (1 : Fin 2)) := by
      ext ⟨x, y⟩
      rcases x with x | x
      · simp [G, mem_neighborSet, tensorProd_adj]
      · simp [G, mem_neighborSet, tensorProd_adj, Subsingleton.elim x (0 : Fin 1)]
    have heq := congrArg Prod.snd (htf hpair)
    exact Fin.zero_ne_one heq

/-- Boundary sharpness witness for `tensorProd_isTwinFree_iff`: even when both factors are
connected and twin-free (`K_1` and `K_2`), their direct product `K_1.tensorProd K_2 ≅ ⊥_2` has
twins. -/
theorem isTwinFree_fin_one_completeGraph_fin_two_not_tensorProd_isTwinFree :
    (completeGraph (Fin 1)).Connected ∧ (completeGraph (Fin 2)).Connected ∧
      (completeGraph (Fin 1)).IsTwinFree ∧ (completeGraph (Fin 2)).IsTwinFree ∧
      ¬ ((completeGraph (Fin 1)).tensorProd (completeGraph (Fin 2))).IsTwinFree := by
  refine ⟨connected_top, connected_top, isTwinFree_completeGraph (Fin 1),
    isTwinFree_completeGraph (Fin 2), fun htf ↦ ?_⟩
  rw [isTwinFree_iff] at htf
  have hpair : ((completeGraph (Fin 1)).tensorProd (completeGraph (Fin 2))).neighborSet (0, 0) =
      ((completeGraph (Fin 1)).tensorProd (completeGraph (Fin 2))).neighborSet (0, 1) := by
    ext ⟨x, y⟩
    simp [mem_neighborSet, tensorProd_adj, Subsingleton.elim x (0 : Fin 1)]
  exact Fin.zero_ne_one (congrArg Prod.snd (htf hpair))

/-- Concrete Weichsel witness: `(cycleGraph 4).tensorProd (cycleGraph 6)` has exactly `2`
connected components. -/
theorem card_connectedComponent_cycleGraph_four_six :
    Nat.card ((cycleGraph 4).tensorProd (cycleGraph 6)).ConnectedComponent = 2 :=
  card_connectedComponent_tensorProd_of_isBipartite connected_cycleGraph_add_one
    connected_cycleGraph_add_one (isBipartite_cycleGraph_even 2) (isBipartite_cycleGraph_even 3)

end Witnesses

end SimpleGraph
