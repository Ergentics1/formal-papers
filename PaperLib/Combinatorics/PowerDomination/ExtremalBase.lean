module

public import PaperLib.Combinatorics.PowerDomination.SpiderCover

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Set.Card

/-!
# Extremal Power Domination: Zhao–Kang–Chang Graphs and Cut Lifting

This module introduces the extremal graph family of Zhao, Kang, and Chang (2006) for power
domination, establishes its exact power domination number, and proves reusable zero-forcing and
cut-decomposition lifting lemmas used in the proof of the sharp upper bound
`3 * γ_P(G) ≤ |V(G)|`.

## Main declarations

- `SimpleGraph.zkcGraph`: given a base graph `H` on `W` and a predicate `tri : W → Prop`, the
  graph on `W × Fin 3` attaching either a pendant cherry (`¬ tri w`) or a pendant triangle
  (`tri w`) at each base vertex `(w, 0)`.
- `SimpleGraph.zkcGraph_connected`: connectedness of `zkcGraph H tri` when `H` is connected.
- `SimpleGraph.powerDomNumber_zkcGraph`: `γ_P(zkcGraph H tri) = |W|` for finite `W`.
- `SimpleGraph.IsZKCGraph`: predicate that `G` is isomorphic to `zkcGraph (G.induce U) tri` for
  some connected induced subgraph `G.induce U`.
- `SimpleGraph.zeroForcingClosure_subset_of_zeroForcingStep_eq`,
  `SimpleGraph.mem_of_zeroForcingStep_eq`, `SimpleGraph.zeroForcingClosure_induce_subset`,
  `SimpleGraph.isZeroForcingSet_of_compl_subsingleton`,
- `SimpleGraph.isPowerDominatingSet_union_of_cut`,
  `SimpleGraph.mul_powerDomNumber_le_of_cut`,
  `SimpleGraph.three_mul_powerDomNumber_le_of_cut`,
  `SimpleGraph.exists_small_large_components`: cut-lifting and component decomposition lemmas.
- `SimpleGraph.three_mul_powerDomNumber_eq_natCard_of_isZKCGraph`,
  `SimpleGraph.three_mul_powerDomNumber_eq_natCard_of_iso_completeBipartiteGraph_three`,
  `SimpleGraph.three_mul_powerDomNumber_of_natCard_le_six`: extremal equality for the
  Zhao–Kang–Chang family and `K_{3,3}`, and the base case `3 ≤ |V(G)| ≤ 6`.
-/

public section

namespace SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

/-! ### The Zhao–Kang–Chang extremal graph family -/

/-- The Zhao–Kang–Chang graph built from a base graph `H` on `W` and a triangle indicator
`tri : W → Prop`: vertices are `W × Fin 3`, base vertices `(w, 0)` inherit the edges of `H`,
each `(w, 0)` is adjacent to `(w, 1)` and `(w, 2)`, and `(w, 1)` is adjacent to `(w, 2)` if and
only if `tri w`. -/
def zkcGraph {W : Type u} (H : SimpleGraph W) (tri : W → Prop) : SimpleGraph (W × Fin 3) where
  Adj p q :=
    (p.2 = 0 ∧ q.2 = 0 ∧ H.Adj p.1 q.1) ∨
    (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (p.2 ≠ 0 ∧ q.2 = 0) ∨
      (tri p.1 ∧ p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ p.2 ≠ q.2)))
  symm := ⟨by
    intro p q h
    rcases h with ⟨hp, hq, hadj⟩ | ⟨heq, hcase⟩
    · exact Or.inl ⟨hq, hp, hadj.symm⟩
    · refine Or.inr ⟨heq.symm, ?_⟩
      rcases hcase with h1 | h2 | ⟨htri, hp0, hq0, hne⟩
      · exact Or.inr (Or.inl ⟨h1.2, h1.1⟩)
      · exact Or.inl ⟨h2.2, h2.1⟩
      · exact Or.inr (Or.inr ⟨heq ▸ htri, hq0, hp0, hne.symm⟩)⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨_, _, hadj⟩ | ⟨_, hcase⟩
    · exact H.loopless.irrefl p.1 hadj
    · rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, _, hne⟩
      · exact h2 h1
      · exact h1 h2
      · exact hne rfl⟩

/-- Adjacency characterization for `zkcGraph`. -/
lemma zkcGraph_adj {W : Type u} (H : SimpleGraph W) (tri : W → Prop) (p q : W × Fin 3) :
    (zkcGraph H tri).Adj p q ↔
      (p.2 = 0 ∧ q.2 = 0 ∧ H.Adj p.1 q.1) ∨
      (p.1 = q.1 ∧ ((p.2 = 0 ∧ q.2 ≠ 0) ∨ (p.2 ≠ 0 ∧ q.2 = 0) ∨
        (tri p.1 ∧ p.2 ≠ 0 ∧ q.2 ≠ 0 ∧ p.2 ≠ q.2))) := by
  rfl

/-- If the base graph `H` is connected, then `zkcGraph H tri` is connected. -/
theorem zkcGraph_connected {W : Type u} {H : SimpleGraph W} (hH : H.Connected) (tri : W → Prop) :
    (zkcGraph H tri).Connected := by
  have hbase : ∀ u v : W, (zkcGraph H tri).Reachable (u, 0) (v, 0) := by
    intro u v
    obtain ⟨p⟩ := hH u v
    induction p with
    | nil => exact Reachable.refl _
    | @cons a b c hab _ ih =>
      exact (Adj.reachable ((zkcGraph_adj H tri _ _).mpr (Or.inl ⟨rfl, rfl, hab⟩))).trans ih
  have hfiber : ∀ (w : W) (i : Fin 3), (zkcGraph H tri).Reachable (w, i) (w, 0) := by
    intro w i
    by_cases hi : i = 0
    · subst hi; exact Reachable.refl _
    · exact Adj.reachable ((zkcGraph_adj H tri _ _).mpr
        (Or.inr ⟨rfl, Or.inr (Or.inl ⟨hi, rfl⟩)⟩))
  obtain ⟨w₀⟩ := hH.nonempty
  refine @Connected.mk _ _ (fun p q ↦ ?_) ⟨(w₀, 0)⟩
  exact (hfiber p.1 p.2).trans ((hbase p.1 q.1).trans (hfiber q.1 q.2).symm)

/-! ### Elementary zero-forcing closure lemmas -/

/-- If `B ⊆ C` and `C` is closed under one zero-forcing step, then the entire zero-forcing closure
of `B` is contained in `C`. -/
theorem zeroForcingClosure_subset_of_zeroForcingStep_eq {G : SimpleGraph V} {B C : Set V}
    (hBC : B ⊆ C) (hC : G.zeroForcingStep C = C) : G.zeroForcingClosure B ⊆ C := by
  have hiter : ∀ n : ℕ, (G.zeroForcingStep)^[n] B ⊆ C := by
    intro n
    induction n with
    | zero => exact hBC
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (G.zeroForcingStep_mono ih).trans hC.subset
  intro v hv
  rw [mem_zeroForcingClosure] at hv
  obtain ⟨n, hn⟩ := hv
  exact hiter n hn

/-- In a zero-forcing closed set `C`, if `u ∈ C` is adjacent to `v` and every other neighbor of `u`
belongs to `C`, then `v ∈ C`. -/
lemma mem_of_zeroForcingStep_eq {G : SimpleGraph V} {C : Set V} (hC : G.zeroForcingStep C = C)
    {u v : V} (hu : u ∈ C) (huv : G.Adj u v) (huniq : ∀ w : V, G.Adj u w → w ≠ v → w ∈ C) :
    v ∈ C := by
  by_contra hv
  have hzf : G.ZeroForces C u v :=
    (zeroForces_iff G C u v).mpr ⟨hu, hv, huv, fun w huw hw ↦ by
      by_contra hne
      exact hw (huniq w huw hne)⟩
  have hstep : v ∈ G.zeroForcingStep C := (mem_zeroForcingStep G C v).mpr (Or.inr ⟨u, hzf⟩)
  rw [hC] at hstep
  exact hv hstep

/-- Lifting zero-forcing closure from an induced subgraph `G.induce K`: if `C` is zero-forcing
closed in `G`, contains all external neighbors of `K`, and contains the image of `B_K`, then `C`
contains the image of the zero-forcing closure of `B_K` in `G.induce K`. -/
theorem zeroForcingClosure_induce_subset {G : SimpleGraph V} {K C : Set V}
    (hC : G.zeroForcingStep C = C) (hbdry : ∀ u ∈ K, ∀ w : V, w ∉ K → G.Adj u w → w ∈ C)
    {B_K : Set K} (hB : Subtype.val '' B_K ⊆ C) :
    Subtype.val '' (G.induce K).zeroForcingClosure B_K ⊆ C := by
  have hiter : ∀ n : ℕ, ∀ x : K, x ∈ ((G.induce K).zeroForcingStep)^[n] B_K → x.1 ∈ C := by
    intro n
    induction n with
    | zero =>
      intro x hx
      exact hB ⟨x, hx, rfl⟩
    | succ n ih =>
      intro y hy
      rw [Function.iterate_succ_apply', mem_zeroForcingStep] at hy
      rcases hy with hy | ⟨u, hu⟩
      · exact ih y hy
      · obtain ⟨huA, _, huy, huniq⟩ := (zeroForces_iff (G.induce K) _ u y).mp hu
        refine mem_of_zeroForcingStep_eq hC (ih u huA) huy (fun w huw hwy ↦ ?_)
        by_cases hwK : w ∈ K
        · by_contra hwC
          have hwA : (⟨w, hwK⟩ : K) ∉ ((G.induce K).zeroForcingStep)^[n] B_K :=
            fun hmem ↦ hwC (ih ⟨w, hwK⟩ hmem)
          exact hwy (congrArg Subtype.val (huniq ⟨w, hwK⟩ huw hwA))
        · exact hbdry u.1 u.2 w hwK huw
  rintro _ ⟨x, hx, rfl⟩
  rw [mem_zeroForcingClosure] at hx
  obtain ⟨n, hn⟩ := hx
  exact hiter n x hn

/-- In a connected graph, any nonempty set omitting at most one vertex is a zero forcing set. -/
theorem isZeroForcingSet_of_compl_subsingleton {G : SimpleGraph V} (hconn : G.Connected)
    {B : Set V} (hB : B.Nonempty) (hsub : (Set.univ \ B).Subsingleton) :
    G.IsZeroForcingSet B := by
  rw [isZeroForcingSet_iff]
  apply Set.eq_univ_of_forall
  intro u
  by_cases hu : u ∈ B
  · exact subset_zeroForcingClosure G B hu
  · obtain ⟨v, hvB⟩ := hB
    have huv : u ≠ v := fun h ↦ hu (h ▸ hvB)
    obtain ⟨p⟩ := hconn u v
    cases p with
    | nil => exact absurd rfl huv
    | @cons _ w _ huw _ =>
      have hwB : w ∈ B := by
        by_contra hw
        have heq : w = u := hsub ⟨trivial, hw⟩ ⟨trivial, hu⟩
        exact G.ne_of_adj huw heq.symm
      have hzf : G.ZeroForces B w u :=
        (zeroForces_iff G B w u).mpr ⟨hwB, hu, huw.symm, fun z _ hzB ↦
          hsub ⟨trivial, hzB⟩ ⟨trivial, hu⟩⟩
      exact zeroForcingStep_subset_zeroForcingClosure G B
        ((mem_zeroForcingStep G B u).mpr (Or.inr ⟨w, hzf⟩))

/-- For any finite base type `W`, the Zhao–Kang–Chang graph `zkcGraph H tri` has power domination
number equal to `Nat.card W`. -/
theorem powerDomNumber_zkcGraph [Finite W] (H : SimpleGraph W) (tri : W → Prop) :
    (zkcGraph H tri).powerDomNumber = Nat.card W := by
  classical
  set G := zkcGraph H tri
  apply le_antisymm
  · let S : Set (W × Fin 3) := Set.range fun w : W ↦ (w, (0 : Fin 3))
    have hdom : G.IsDominatingSet S := by
      rw [isDominatingSet_iff]
      intro p
      by_cases hp0 : p.2 = 0
      · exact Or.inl ⟨p.1, Prod.ext rfl hp0.symm⟩
      · exact Or.inr ⟨(p.1, 0), ⟨p.1, rfl⟩,
          (zkcGraph_adj H tri _ _).mpr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨hp0, rfl⟩)⟩)⟩
    have hle := G.powerDomNumber_le_of_isPowerDominatingSet hdom.isPowerDominatingSet
    have hcard : S.ncard = Nat.card W := by
      change (Set.range fun w : W ↦ (w, (0 : Fin 3))).ncard = Nat.card W
      rw [← Set.image_univ,
        Set.ncard_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
        Set.ncard_univ]
    omega
  · rw [le_powerDomNumber_iff]
    intro S hS
    have hmeet : ∀ w : W, ∃ i : Fin 3, (w, i) ∈ S := by
      intro w
      by_contra hmiss
      push Not at hmiss
      let C : Set (W × Fin 3) := {p | p.1 ≠ w ∨ p.2 = 0}
      have hNsub : G.setClosedNeighborSet S ⊆ C := by
        intro p hp
        rw [mem_setClosedNeighborSet] at hp
        rcases hp with hpS | ⟨q, hqS, hqp⟩
        · by_cases hpw : p.1 = w
          · exact absurd (hpw ▸ hpS) (hmiss p.2)
          · exact Or.inl hpw
        · by_cases hpw : p.1 = w
          · rcases (zkcGraph_adj H tri q p).mp hqp with ⟨_, hp0, _⟩ | ⟨hqp1, _⟩
            · exact Or.inr hp0
            · exact absurd ((hqp1.trans hpw) ▸ hqS) (hmiss q.2)
          · exact Or.inl hpw
      have hCclosed : G.zeroForcingStep C = C := by
        apply Set.Subset.antisymm _ (subset_zeroForcingStep G C)
        intro p hp
        rw [mem_zeroForcingStep] at hp
        rcases hp with hpC | ⟨u, hu⟩
        · exact hpC
        · obtain ⟨huC, hpnotC, hup, huniq⟩ := (zeroForces_iff G C u p).mp hu
          have hpw : p.1 = w ∧ p.2 ≠ 0 := by
            simp only [C, Set.mem_ofPred_eq, not_or, not_ne_iff] at hpnotC
            exact hpnotC
          have huw : u = (w, 0) := by
            rcases (zkcGraph_adj H tri u p).mp hup with ⟨_, hp0, _⟩ | ⟨hup1, _⟩
            · exact absurd hp0 hpw.2
            · have hu1 : u.1 = w := hup1.trans hpw.1
              have hu0 : u.2 = 0 := by
                rcases huC with huw' | hu0
                · exact absurd hu1 huw'
                · exact hu0
              exact Prod.ext hu1 hu0
          subst huw
          have h1 : (w, (1 : Fin 3)) = p := huniq (w, 1)
            ((zkcGraph_adj H tri _ _).mpr
              (Or.inr ⟨rfl, Or.inl ⟨rfl, show (1 : Fin 3) ≠ 0 by decide⟩⟩))
            (by simp [C])
          have h2 : (w, (2 : Fin 3)) = p := huniq (w, 2)
            ((zkcGraph_adj H tri _ _).mpr
              (Or.inr ⟨rfl, Or.inl ⟨rfl, show (2 : Fin 3) ≠ 0 by decide⟩⟩))
            (by simp [C])
          have h12 : (1 : Fin 3) = 2 := congrArg Prod.snd (h1.trans h2.symm)
          exact absurd h12 (by decide)
      have hcl : G.zeroForcingClosure (G.setClosedNeighborSet S) ⊆ C :=
        zeroForcingClosure_subset_of_zeroForcingStep_eq hNsub hCclosed
      rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff] at hS
      rw [hS] at hcl
      have hmem : (w, (1 : Fin 3)) ∈ C := hcl trivial
      simp [C] at hmem
    choose f hf using hmeet
    have hsub : Set.range (fun w : W ↦ (w, f w)) ⊆ S := by
      rintro _ ⟨w, rfl⟩
      exact hf w
    have hle := Set.ncard_le_ncard hsub (Set.toFinite S)
    have hcard : (Set.range (fun w : W ↦ (w, f w))).ncard = Nat.card W := by
      rw [← Set.image_univ,
        Set.ncard_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h),
        Set.ncard_univ]
    omega

/-! ### The `IsZKCGraph` predicate and isomorphism invariance -/

/-- A simple graph `G` is a *Zhao–Kang–Chang graph* if there is a vertex subset `U` whose induced
subgraph is connected and a triangle indicator `tri : U → Prop` such that `G` is isomorphic to
`zkcGraph (G.induce U) tri`. -/
def IsZKCGraph (G : SimpleGraph V) : Prop :=
  ∃ (U : Set V) (tri : U → Prop),
    (G.induce U).Connected ∧ Nonempty (G ≃g zkcGraph (G.induce U) tri)

lemma isZKCGraph_def (G : SimpleGraph V) :
    G.IsZKCGraph =
      ∃ (U : Set V) (tri : U → Prop),
        (G.induce U).Connected ∧ Nonempty (G ≃g zkcGraph (G.induce U) tri) := by
  rfl

/-- Characterization of `IsZKCGraph` by its defining existential condition. -/
lemma isZKCGraph_iff (G : SimpleGraph V) :
    G.IsZKCGraph ↔
      ∃ (U : Set V) (tri : U → Prop),
        (G.induce U).Connected ∧ Nonempty (G ≃g zkcGraph (G.induce U) tri) :=
  Iff.rfl

/-- Any graph isomorphic to `zkcGraph H tri` (with `H` connected, possibly in another universe)
satisfies `IsZKCGraph`. -/
theorem isZKCGraph_of_iso_zkcGraph {G : SimpleGraph V} {H : SimpleGraph W} {tri : W → Prop}
    (hH : H.Connected) (e : G ≃g zkcGraph H tri) : G.IsZKCGraph := by
  let U : Set V := Set.range fun w : W ↦ e.symm (w, 0)
  let eU : G.induce U ≃g H :=
    { toFun := fun u ↦ (e u.1).1
      invFun := fun w ↦ ⟨e.symm (w, 0), w, rfl⟩
      left_inv := by
        rintro ⟨v, w, rfl⟩
        apply Subtype.ext
        simp only [e.apply_symm_apply]
      right_inv := by
        intro w
        simp only [e.apply_symm_apply]
      map_rel_iff' := by
        rintro ⟨u₁, w₁, rfl⟩ ⟨u₂, w₂, rfl⟩
        change H.Adj (e (e.symm (w₁, 0))).1 (e (e.symm (w₂, 0))).1 ↔
          G.Adj (e.symm (w₁, 0)) (e.symm (w₂, 0))
        rw [e.apply_symm_apply, e.apply_symm_apply, ← e.map_rel_iff,
          e.apply_symm_apply, e.apply_symm_apply, zkcGraph_adj]
        simp }
  let tri' : U → Prop := fun u ↦ tri (eU u)
  have hUconn : (G.induce U).Connected := by
    obtain ⟨w₀⟩ := hH.nonempty
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨eU.symm w₀⟩
    obtain ⟨p⟩ := hH (eU a) (eU b)
    exact ⟨(p.map eU.symm.toHom).copy (eU.symm_apply_apply a) (eU.symm_apply_apply b)⟩
  let eZ : zkcGraph H tri ≃g zkcGraph (G.induce U) tri' :=
    { toFun := fun p ↦ (eU.symm p.1, p.2)
      invFun := fun q ↦ (eU q.1, q.2)
      left_inv := fun ⟨w, i⟩ ↦ Prod.ext (eU.apply_symm_apply w) rfl
      right_inv := fun ⟨u, i⟩ ↦ Prod.ext (eU.symm_apply_apply u) rfl
      map_rel_iff' := by
        intro p q
        change (zkcGraph (G.induce U) tri').Adj (eU.symm p.1, p.2) (eU.symm q.1, q.2) ↔
          (zkcGraph H tri).Adj p q
        simp only [zkcGraph_adj, tri', eU.apply_symm_apply, eU.symm.map_rel_iff,
          EmbeddingLike.apply_eq_iff_eq] }
  exact ⟨U, tri', hUconn, ⟨e.trans eZ⟩⟩

/-- Every `zkcGraph H tri` with connected base `H` satisfies `IsZKCGraph`. -/
theorem isZKCGraph_zkcGraph {H : SimpleGraph V} (hH : H.Connected) (tri : V → Prop) :
    (zkcGraph H tri).IsZKCGraph :=
  isZKCGraph_of_iso_zkcGraph hH Iso.refl

/-- `IsZKCGraph` is invariant under graph isomorphism across universes. -/
theorem Iso.isZKCGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsZKCGraph ↔ H.IsZKCGraph := by
  constructor
  · rintro ⟨U, tri, hUconn, ⟨φ⟩⟩
    exact isZKCGraph_of_iso_zkcGraph hUconn (e.symm.trans φ)
  · rintro ⟨U, tri, hUconn, ⟨φ⟩⟩
    exact isZKCGraph_of_iso_zkcGraph hUconn (e.trans φ)

/-- Equivalent existential characterization of `IsZKCGraph` in the same universe. -/
theorem isZKCGraph_iff_exists_iso {G : SimpleGraph V} :
    G.IsZKCGraph ↔
      ∃ (W : Type u) (H : SimpleGraph W) (tri : W → Prop),
        H.Connected ∧ Nonempty (G ≃g zkcGraph H tri) := by
  constructor
  · rintro ⟨U, tri, hUconn, hIso⟩
    exact ⟨U, G.induce U, tri, hUconn, hIso⟩
  · rintro ⟨W, H, tri, hH, ⟨e⟩⟩
    exact isZKCGraph_of_iso_zkcGraph hH e

/-! ### Cut-lifting lemma for power dominating sets -/

/-- Cut-lifting lemma: suppose `D, M : Set V` have the property that every edge between `D`
and `Dᶜ` meets `D` inside `M`, and `ℱ` covers `Dᶜ` by pieces with no edges between a piece
`K ∈ ℱ` and `Dᶜ \ K`. If `S_D` observes `M` in `G` and observes `D` once `Dᶜ` is observed,
and `S_ext` restricts to a power dominating set on each `G.induce K` (`K ∈ ℱ`), then
`S_D ∪ S_ext` is a power dominating set of `G`. -/
theorem isPowerDominatingSet_union_of_cut [Finite V] {G : SimpleGraph V}
    {D M S_D S_ext : Set V} {ℱ : Set (Set V)}
    (hcut : ∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ M)
    (hcover : ⋃ K ∈ ℱ, K = Dᶜ)
    (hclosed_parts : ∀ K ∈ ℱ, ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    (hM : M ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D))
    (hD : D ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D ∪ Dᶜ))
    (hparts : ∀ K ∈ ℱ, (G.induce K).IsPowerDominatingSet (Subtype.val ⁻¹' S_ext)) :
    G.IsPowerDominatingSet (S_D ∪ S_ext) := by
  set C := G.zeroForcingClosure (G.setClosedNeighborSet (S_D ∪ S_ext))
  have hCstep : G.zeroForcingStep C = C := G.zeroForcingStep_zeroForcingClosure _
  have hSD_sub : G.setClosedNeighborSet S_D ⊆ G.setClosedNeighborSet (S_D ∪ S_ext) := by
    intro v hv
    rw [mem_setClosedNeighborSet] at hv ⊢
    rcases hv with hv | ⟨u, hu, huv⟩
    · exact Or.inl (Or.inl hv)
    · exact Or.inr ⟨u, Or.inl hu, huv⟩
  have hMC : M ⊆ C := hM.trans (G.zeroForcingClosure_mono hSD_sub)
  have hDcC : Dᶜ ⊆ C := by
    intro v hv
    rw [← hcover, Set.mem_iUnion₂] at hv
    obtain ⟨K, hKℱ, hvK⟩ := hv
    have hKsub : K ⊆ Dᶜ := by
      rw [← hcover]
      exact Set.subset_biUnion_of_mem (u := id) hKℱ
    have hbdry : ∀ u ∈ K, ∀ w : V, w ∉ K → G.Adj u w → w ∈ C := by
      intro u huK w hwK huw
      by_cases hwD : w ∈ D
      · exact hMC (hcut w hwD u (hKsub huK) huw.symm)
      · exact absurd (hclosed_parts K hKℱ u huK w hwD huw) hwK
    have hBK : Subtype.val '' (G.induce K).setClosedNeighborSet (Subtype.val ⁻¹' S_ext) ⊆ C := by
      rintro _ ⟨x, hx, rfl⟩
      apply subset_zeroForcingClosure
      rw [mem_setClosedNeighborSet] at hx ⊢
      rcases hx with hx | ⟨y, hy, hyx⟩
      · exact Or.inl (Or.inr hx)
      · exact Or.inr ⟨y.1, Or.inr hy, hyx⟩
    have hlift := zeroForcingClosure_induce_subset hCstep hbdry hBK
    have hKpds := (isZeroForcingSet_iff _ _).mp
      ((isPowerDominatingSet_iff_isZeroForcingSet _ _).mp (hparts K hKℱ))
    rw [hKpds] at hlift
    exact hlift ⟨⟨v, hvK⟩, trivial, rfl⟩
  have hDC : D ⊆ C := by
    have hsub : G.setClosedNeighborSet S_D ∪ Dᶜ ⊆ C :=
      Set.union_subset (hSD_sub.trans (subset_zeroForcingClosure G _)) hDcC
    exact hD.trans ((G.zeroForcingClosure_mono hsub).trans (G.zeroForcingClosure_idem _).subset)
  rw [isPowerDominatingSet_iff_isZeroForcingSet, isZeroForcingSet_iff]
  apply Set.eq_univ_of_forall
  intro v
  by_cases hv : v ∈ D
  · exact hDC hv
  · exact hDcC hv

/-- Quantitative cut bound: under the hypotheses of `isPowerDominatingSet_union_of_cut`, if every
piece `K ∈ ℱ` satisfies `c * γ_P(G[K]) ≤ |K|`, then `c * γ_P(G) ≤ c * |S_D| + |Dᶜ|`, and equality
with `c * |S_D| ≤ |D|` forces `c * |S_D| = |D|` and `c * γ_P(G[K]) = |K|` for all `K ∈ ℱ`. -/
theorem mul_powerDomNumber_le_of_cut [Finite V] {G : SimpleGraph V}
    {D M S_D : Set V} {ℱ : Set (Set V)} (c : ℕ)
    (hcut : ∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ M)
    (hdisj : ℱ.PairwiseDisjoint id)
    (hcover : ⋃ K ∈ ℱ, K = Dᶜ)
    (hclosed_parts : ∀ K ∈ ℱ, ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    (hM : M ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D))
    (hD : D ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D ∪ Dᶜ))
    (hIH : ∀ K ∈ ℱ, c * (G.induce K).powerDomNumber ≤ K.ncard) :
    c * G.powerDomNumber ≤ c * S_D.ncard + Dᶜ.ncard ∧
    (c * S_D.ncard ≤ D.ncard → c * G.powerDomNumber = Nat.card V →
      c * S_D.ncard = D.ncard ∧
        ∀ K ∈ ℱ, c * (G.induce K).powerDomNumber = K.ncard) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hpick : ∀ K : Set V, ∃ S : Set K,
      (G.induce K).IsPowerDominatingSet S ∧ S.ncard = (G.induce K).powerDomNumber :=
    fun K ↦ (G.induce K).exists_isPowerDominatingSet_ncard_eq
  choose f hf_pds hf_card using hpick
  let ℱfin : Finset (Set V) := ℱ.toFinset
  let S_ext : Set V := ⋃ K ∈ ℱ, Subtype.val '' f K
  have hparts : ∀ K ∈ ℱ, (G.induce K).IsPowerDominatingSet (Subtype.val ⁻¹' S_ext) := by
    intro K hKℱ
    refine (hf_pds K).mono fun x hx ↦ ?_
    exact Set.mem_biUnion hKℱ ⟨x, hx, rfl⟩
  have hpds : G.IsPowerDominatingSet (S_D ∪ S_ext) :=
    isPowerDominatingSet_union_of_cut hcut hcover hclosed_parts hM hD hparts
  have hSext_le : S_ext.ncard ≤ ∑ K ∈ ℱfin, (G.induce K).powerDomNumber := by
    have hbi : S_ext = ⋃ K ∈ ℱfin, Subtype.val '' f K := by
      ext v; simp [S_ext, ℱfin]
    rw [hbi]
    have hfin_union : ∀ (s : Finset (Set V)),
        (⋃ K ∈ s, Subtype.val '' f K).ncard ≤ ∑ K ∈ s, (G.induce K).powerDomNumber := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert K s hKs ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert hKs]
        have h1 := Set.ncard_union_le (Subtype.val '' f K) (⋃ L ∈ s, Subtype.val '' f L)
        have h2 : (Subtype.val '' f K).ncard = (G.induce K).powerDomNumber := by
          rw [Set.ncard_image_of_injective _ Subtype.val_injective, hf_card K]
        omega
    exact hfin_union ℱfin
  have hDc_sum : Dᶜ.ncard = ∑ K ∈ ℱfin, K.ncard := by
    have hbi : Dᶜ = ⋃ K ∈ ℱfin, K := by
      rw [← hcover]; ext v; simp [ℱfin]
    rw [hbi]
    have hsum_disj : ∀ (s : Finset (Set V)), (s : Set (Set V)).PairwiseDisjoint id →
        (⋃ K ∈ s, K).ncard = ∑ K ∈ s, K.ncard := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert K s hKs ih =>
        intro hs
        rw [Finset.set_biUnion_insert, Finset.sum_insert hKs]
        have hdisjK : Disjoint K (⋃ L ∈ s, L) := by
          rw [Set.disjoint_iUnion₂_right]
          intro L hLs
          exact hs (Finset.mem_insert_self K s) (Finset.mem_insert_of_mem hLs)
            (fun h ↦ hKs (h ▸ hLs))
        rw [Set.ncard_union_eq hdisjK (Set.toFinite K) (Set.toFinite _)]
        have hs' : (s : Set (Set V)).PairwiseDisjoint id :=
          hs.subset (fun L hL ↦ Finset.mem_insert_of_mem hL)
        rw [ih hs']
    exact hsum_disj ℱfin (by simpa [ℱfin] using hdisj)
  have hle_sum : c * G.powerDomNumber ≤
      c * S_D.ncard + ∑ K ∈ ℱfin, c * (G.induce K).powerDomNumber := by
    have h1 := G.powerDomNumber_le_of_isPowerDominatingSet hpds
    have h2 := Set.ncard_union_le S_D S_ext
    calc c * G.powerDomNumber
        ≤ c * (S_D ∪ S_ext).ncard := Nat.mul_le_mul_left c h1
      _ ≤ c * (S_D.ncard + S_ext.ncard) := Nat.mul_le_mul_left c h2
      _ = c * S_D.ncard + c * S_ext.ncard := Nat.mul_add c _ _
      _ ≤ c * S_D.ncard + c * ∑ K ∈ ℱfin, (G.induce K).powerDomNumber :=
          Nat.add_le_add_left (Nat.mul_le_mul_left c hSext_le) _
      _ = c * S_D.ncard + ∑ K ∈ ℱfin, c * (G.induce K).powerDomNumber := by
          rw [Finset.mul_sum]
  have hsum_le : ∑ K ∈ ℱfin, c * (G.induce K).powerDomNumber ≤ ∑ K ∈ ℱfin, K.ncard :=
    Finset.sum_le_sum fun K hK ↦ hIH K (Set.mem_toFinset.mp hK)
  have hcard_split : D.ncard + Dᶜ.ncard = Nat.card V := by
    have hunion : D ∪ Dᶜ = Set.univ := Set.union_compl_self D
    have hcard := Set.ncard_union_eq disjoint_compl_right (Set.toFinite D) (Set.toFinite Dᶜ)
    rw [hunion, Set.ncard_univ] at hcard
    exact hcard.symm
  refine ⟨by omega, fun hSD_le heq ↦ ?_⟩
  have hsum_eq : ∑ K ∈ ℱfin, c * (G.induce K).powerDomNumber = ∑ K ∈ ℱfin, K.ncard := by
    omega
  refine ⟨by omega, fun K hKℱ ↦ ?_⟩
  have hKfin : K ∈ ℱfin := Set.mem_toFinset.mpr hKℱ
  by_contra hne
  have hlt : c * (G.induce K).powerDomNumber < K.ncard :=
    lt_of_le_of_ne (hIH K hKℱ) hne
  have hstrict : ∑ L ∈ ℱfin, c * (G.induce L).powerDomNumber < ∑ L ∈ ℱfin, L.ncard :=
    Finset.sum_lt_sum (fun L hL ↦ hIH L (Set.mem_toFinset.mp hL)) ⟨K, hKfin, hlt⟩
  omega

/-- Quantitative cut bound for the factor `3`: specialization of `mul_powerDomNumber_le_of_cut` to
`c = 3`. -/
theorem three_mul_powerDomNumber_le_of_cut [Finite V] {G : SimpleGraph V}
    {D M S_D : Set V} {ℱ : Set (Set V)}
    (hcut : ∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ M)
    (hdisj : ℱ.PairwiseDisjoint id)
    (hcover : ⋃ K ∈ ℱ, K = Dᶜ)
    (hclosed_parts : ∀ K ∈ ℱ, ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K)
    (hM : M ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D))
    (hD : D ⊆ G.zeroForcingClosure (G.setClosedNeighborSet S_D ∪ Dᶜ))
    (hIH : ∀ K ∈ ℱ, 3 * (G.induce K).powerDomNumber ≤ K.ncard) :
    3 * G.powerDomNumber ≤ 3 * S_D.ncard + Dᶜ.ncard ∧
    (3 * S_D.ncard ≤ D.ncard → 3 * G.powerDomNumber = Nat.card V →
      3 * S_D.ncard = D.ncard ∧
        ∀ K ∈ ℱ, 3 * (G.induce K).powerDomNumber = K.ncard) :=
  mul_powerDomNumber_le_of_cut 3 hcut hdisj hcover hclosed_parts hM hD hIH

/-- Component decomposition of `V \ A` according to `Set.ncard`: `smallComps` collects components
with `S.ncard ≤ 2`, `largeComps` collects components with `3 ≤ K.ncard`, and `D` is `A` together
with the union of `smallComps`. For finite `V`, this partitions the components of `G - A` into
those of size `≤ 2` and those of size `≥ 3` (for infinite `V`, infinite components satisfy
`ncard = 0` and therefore belong to `smallComps`). -/
theorem exists_small_large_components (G : SimpleGraph V) (A : Set V) :
    ∃ (D : Set V) (smallComps largeComps : Set (Set V)),
      A ⊆ D ∧
      smallComps.PairwiseDisjoint id ∧
      ⋃ S ∈ smallComps, S = D \ A ∧
      (∀ S ∈ smallComps, S.Nonempty ∧ S.ncard ≤ 2 ∧ (G.induce S).Connected ∧
        ∀ u ∈ S, ∀ w ∉ A, G.Adj u w → w ∈ S) ∧
      largeComps.PairwiseDisjoint id ∧
      ⋃ K ∈ largeComps, K = Dᶜ ∧
      (∀ K ∈ largeComps, 3 ≤ K.ncard ∧ (G.induce K).Connected ∧
        ∀ u ∈ K, ∀ w ∉ D, G.Adj u w → w ∈ K) ∧
      (∀ u ∈ D, ∀ w ∉ D, G.Adj u w → u ∈ A) := by
  classical
  let H := G.induce Aᶜ
  let Kof : H.ConnectedComponent → Set V := fun c ↦ Subtype.val '' c.supp
  have hKof_sub : ∀ c : H.ConnectedComponent, Kof c ⊆ Aᶜ := by
    rintro c _ ⟨x, _, rfl⟩
    exact x.2
  have hKof_ne : ∀ c : H.ConnectedComponent, (Kof c).Nonempty := by
    intro c
    obtain ⟨x, hx⟩ := c.nonempty_supp
    exact ⟨x.1, x, hx, rfl⟩
  have hKof_conn : ∀ c : H.ConnectedComponent, (G.induce (Kof c)).Connected := by
    intro c
    obtain ⟨x₀, hx₀⟩ := c.nonempty_supp
    refine @Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨x₀.1, x₀, hx₀, rfl⟩⟩
    obtain ⟨⟨x, hxA⟩, hxc, hxa⟩ := a.2
    obtain ⟨⟨y, hyA⟩, hyc, hyb⟩ := b.2
    have hreach : H.Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ :=
      ConnectedComponent.exact (hxc.trans hyc.symm)
    obtain ⟨p⟩ := hreach
    have hp : ∀ v ∈ p.support, v.1 ∈ Kof c := by
      intro v hv
      refine ⟨v, ?_, rfl⟩
      have hrv : H.Reachable ⟨x, hxA⟩ v := ⟨p.takeUntil v hv⟩
      exact (ConnectedComponent.sound hrv).symm.trans hxc
    have liftWalk : ∀ {u v : ↥Aᶜ} (q : H.Walk u v),
        (∀ z ∈ q.support, z.1 ∈ Kof c) →
        ∀ (hu : u.1 ∈ Kof c) (hv : v.1 ∈ Kof c),
        (G.induce (Kof c)).Reachable ⟨u.1, hu⟩ ⟨v.1, hv⟩ := by
      intro u v q
      induction q with
      | nil => intro _ hu hv; exact Reachable.refl _
      | @cons u w v huw q' ih =>
        intro hq hu hv
        have hw : w.1 ∈ Kof c := hq w (by simp)
        have h1 : (G.induce (Kof c)).Adj ⟨u.1, hu⟩ ⟨w.1, hw⟩ := huw
        exact h1.reachable.trans (ih (fun z hz ↦ hq z (by simp [hz])) hw hv)
    change x = a.1 at hxa
    change y = b.1 at hyb
    have ha_eq : (⟨x, hxa ▸ a.2⟩ : Kof c) = a := Subtype.ext hxa
    have hb_eq : (⟨y, hyb ▸ b.2⟩ : Kof c) = b := Subtype.ext hyb
    have hres := liftWalk p hp (hxa ▸ a.2) (hyb ▸ b.2)
    simpa [ha_eq, hb_eq] using hres
  have hKof_closed : ∀ c : H.ConnectedComponent, ∀ u ∈ Kof c, ∀ w ∉ A, G.Adj u w → w ∈ Kof c := by
    rintro c _ ⟨x, hxc, rfl⟩ w hwA hxw
    refine ⟨⟨w, hwA⟩, ?_, rfl⟩
    have hadj : H.Adj x ⟨w, hwA⟩ := hxw
    exact (ConnectedComponent.connectedComponentMk_eq_of_adj hadj).symm.trans hxc
  have hKof_disj : ∀ c₁ c₂ : H.ConnectedComponent, c₁ ≠ c₂ → Disjoint (Kof c₁) (Kof c₂) := by
    intro c₁ c₂ hne
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy2, hxy⟩
    have hxy' : x = y := Subtype.ext hxy.symm
    subst hxy'
    exact hne (hx1.symm.trans hy2)
  let smallComps : Set (Set V) := {S | ∃ c : H.ConnectedComponent, S = Kof c ∧ S.ncard ≤ 2}
  let largeComps : Set (Set V) := {K | ∃ c : H.ConnectedComponent, K = Kof c ∧ 3 ≤ K.ncard}
  let D : Set V := A ∪ ⋃ S ∈ smallComps, S
  have hdisj_small : smallComps.PairwiseDisjoint id := by
    rintro S₁ ⟨c₁, rfl, _⟩ S₂ ⟨c₂, rfl, _⟩ hne
    exact hKof_disj c₁ c₂ (fun h ↦ hne (h ▸ rfl))
  have hdisj_large : largeComps.PairwiseDisjoint id := by
    rintro K₁ ⟨c₁, rfl, _⟩ K₂ ⟨c₂, rfl, _⟩ hne
    exact hKof_disj c₁ c₂ (fun h ↦ hne (h ▸ rfl))
  have hsmall_union : ⋃ S ∈ smallComps, S = D \ A := by
    ext v
    simp only [D, Set.mem_sdiff, Set.mem_union, Set.mem_iUnion, exists_prop]
    constructor
    · rintro ⟨S, ⟨c, rfl, hc⟩, hvS⟩
      exact ⟨Or.inr ⟨Kof c, ⟨c, rfl, hc⟩, hvS⟩, hKof_sub c hvS⟩
    · rintro ⟨hvA | h, hvnotA⟩
      · exact absurd hvA hvnotA
      · exact h
  have hlarge_union : ⋃ K ∈ largeComps, K = Dᶜ := by
    ext v
    simp only [D, Set.mem_compl_iff, Set.mem_union, Set.mem_iUnion, exists_prop, not_or,
      not_exists, not_and]
    constructor
    · rintro ⟨K, ⟨c, rfl, hc3⟩, hvK⟩
      refine ⟨hKof_sub c hvK, fun S ⟨c', hSc', hc'2⟩ hvS ↦ ?_⟩
      subst hSc'
      by_cases hcc' : c = c'
      · subst hcc'; omega
      · exact Set.disjoint_left.mp (hKof_disj c c' hcc') hvK hvS
    · rintro ⟨hvA, hnotSmall⟩
      let c := H.connectedComponentMk ⟨v, hvA⟩
      have hvc : v ∈ Kof c := ⟨⟨v, hvA⟩, rfl, rfl⟩
      have hge3 : 3 ≤ (Kof c).ncard := by
        by_contra hlt
        exact hnotSmall (Kof c) ⟨c, rfl, by omega⟩ hvc
      exact ⟨Kof c, ⟨c, rfl, hge3⟩, hvc⟩
  refine ⟨D, smallComps, largeComps, Set.subset_union_left, hdisj_small, hsmall_union, ?_,
    hdisj_large, hlarge_union, ?_, ?_⟩
  · rintro S ⟨c, rfl, hc2⟩
    exact ⟨hKof_ne c, hc2, hKof_conn c, hKof_closed c⟩
  · rintro K ⟨c, rfl, hc3⟩
    refine ⟨hc3, hKof_conn c, fun u huK w hwD huw ↦ ?_⟩
    have hwA : w ∉ A := fun hwA ↦ hwD (Set.subset_union_left hwA)
    exact hKof_closed c u huK w hwA huw
  · intro u huD w hwD huw
    by_contra huA
    have hu_small : u ∈ ⋃ S ∈ smallComps, S := by
      rw [hsmall_union]; exact ⟨huD, huA⟩
    rw [Set.mem_iUnion₂] at hu_small
    obtain ⟨S, ⟨c, rfl, hc2⟩, huS⟩ := hu_small
    have hwA : w ∉ A := fun hwA ↦ hwD (Set.subset_union_left hwA)
    have hwS : w ∈ Kof c := hKof_closed c u huS w hwA huw
    exact hwD (Or.inr (Set.mem_biUnion ⟨c, rfl, hc2⟩ hwS))

/-! ### Extremal equality for `IsZKCGraph` and `K_{3,3}`, and small-order classification -/

/-- Every finite Zhao–Kang–Chang graph satisfies `3 * γ_P(G) = |V(G)|`. -/
theorem three_mul_powerDomNumber_eq_natCard_of_isZKCGraph [Finite V] {G : SimpleGraph V}
    (hG : G.IsZKCGraph) : 3 * G.powerDomNumber = Nat.card V := by
  obtain ⟨U, tri, _, ⟨e⟩⟩ := hG
  have _ : Finite U := Set.finite_coe_iff.mpr (Set.toFinite U)
  rw [e.powerDomNumber_eq, powerDomNumber_zkcGraph, Nat.card_congr e.toEquiv,
    Nat.card_prod, Nat.card_fin]
  ring

/-- Any graph isomorphic to `K_{3,3}` satisfies `3 * γ_P(G) = |V(G)|`. -/
theorem three_mul_powerDomNumber_eq_natCard_of_iso_completeBipartiteGraph_three
    {G : SimpleGraph V} (e : G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :
    3 * G.powerDomNumber = Nat.card V := by
  rw [e.powerDomNumber_eq,
    powerDomNumber_completeBipartiteGraph (by decide) (by decide),
    Nat.card_congr e.toEquiv, Nat.card_sum, Nat.card_fin]

private lemma isZKCGraph_of_natCard_eq_three [Finite V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : Nat.card V = 3) : G.IsZKCGraph := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  have hfc : Fintype.card V = 3 := by rwa [Nat.card_eq_fintype_card] at hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ :
      ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ∀ v : V, v = x ∨ v = y ∨ v = z := by
    have e := Fintype.equivFinOfCardEq hfc
    refine ⟨e.symm 0, e.symm 1, e.symm 2, ?_, ?_, ?_, fun v ↦ ?_⟩
    · exact fun h ↦ absurd (e.symm.injective h) (by decide)
    · exact fun h ↦ absurd (e.symm.injective h) (by decide)
    · exact fun h ↦ absurd (e.symm.injective h) (by decide)
    · have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
      rcases hfin3 (e v) with h | h | h
      · exact Or.inl (by rw [← h, e.symm_apply_apply])
      · exact Or.inr (Or.inl (by rw [← h, e.symm_apply_apply]))
      · exact Or.inr (Or.inr (by rw [← h, e.symm_apply_apply]))
  have hcenter : ∃ c a b : V, c ≠ a ∧ c ≠ b ∧ a ≠ b ∧ G.Adj c a ∧ G.Adj c b ∧
      ∀ v : V, v = c ∨ v = a ∨ v = b := by
    have hpair : ∀ u : V, ∃ w : V, G.Adj u w := by
      intro u
      obtain ⟨w, hne⟩ : ∃ w : V, w ≠ u := by
        by_cases hux : u = x
        · exact ⟨y, fun h ↦ hxy (hux ▸ h.symm)⟩
        · exact ⟨x, Ne.symm hux⟩
      obtain ⟨p⟩ := hconn u w
      cases p with
      | nil => exact absurd rfl hne.symm
      | @cons _ v _ huv _ => exact ⟨v, huv⟩
    obtain ⟨u₁, hxu₁⟩ := hpair x
    have hu₁_ne : u₁ ≠ x := (G.ne_of_adj hxu₁).symm
    rcases huniv u₁ with hu₁ | hu₁ | hu₁
    · exact absurd hu₁ hu₁_ne
    · rw [hu₁] at hxu₁
      obtain ⟨u₂, hzu₂⟩ := hpair z
      rcases huniv u₂ with hu₂ | hu₂ | hu₂
      · rw [hu₂] at hzu₂
        exact ⟨x, y, z, hxy, hxz, hyz, hxu₁, hzu₂.symm, huniv⟩
      · rw [hu₂] at hzu₂
        exact ⟨y, x, z, hxy.symm, hyz, hxz, hxu₁.symm, hzu₂.symm,
          fun v ↦ by rcases huniv v with h | h | h <;> tauto⟩
      · rw [hu₂] at hzu₂; exact absurd hzu₂ (G.loopless.irrefl z)
    · rw [hu₁] at hxu₁
      obtain ⟨u₂, hyu₂⟩ := hpair y
      rcases huniv u₂ with hu₂ | hu₂ | hu₂
      · rw [hu₂] at hyu₂
        exact ⟨x, y, z, hxy, hxz, hyz, hyu₂.symm, hxu₁, huniv⟩
      · rw [hu₂] at hyu₂; exact absurd hyu₂ (G.loopless.irrefl y)
      · rw [hu₂] at hyu₂
        exact ⟨z, x, y, hxz.symm, hyz.symm, hxy, hxu₁.symm, hyu₂.symm,
          fun v ↦ by rcases huniv v with h | h | h <;> tauto⟩
  obtain ⟨c, a, b, hca, hcb, hab, hadj_ca, hadj_cb, hall⟩ := hcenter
  let tri : Unit → Prop := fun _ ↦ G.Adj a b
  have hHconn : (⊥ : SimpleGraph Unit).Connected :=
    @Connected.mk _ _ (fun _ _ ↦ Reachable.refl _) ⟨()⟩
  let e : G ≃g zkcGraph (⊥ : SimpleGraph Unit) tri :=
    { toFun := fun v ↦ if v = c then ((), 0) else if v = a then ((), 1) else ((), 2)
      invFun := fun p ↦ if p.2 = 0 then c else if p.2 = 1 then a else b
      left_inv := fun v ↦ by
        rcases hall v with rfl | rfl | rfl <;> simp [hca.symm, hcb.symm, hab.symm]
      right_inv := fun ⟨⟨⟩, i⟩ ↦ by
        fin_cases i <;> simp [hca.symm, hcb.symm, hab.symm]
      map_rel_iff' := fun {u v} ↦ by
        rcases hall u with rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl <;>
          simp [zkcGraph_adj, tri, hca.symm, hcb.symm, hab.symm,
            hadj_ca, hadj_ca.symm, hadj_cb, hadj_cb.symm, adj_comm] }
  exact isZKCGraph_of_iso_zkcGraph hHconn e

private lemma exists_three_of_ncard_eq_three {S : Set V} (hS : S.ncard = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h2 : (S \ {a}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (S \ {a}).ncard ≠ 0)
  have hba : b ≠ a := hb.2
  have h1 : ((S \ {a}) \ {b}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Set.ncard_eq_one.mp h1
  have hcmem : c ∈ (S \ {a}) \ {b} := hc ▸ Set.mem_singleton c
  have hca : c ≠ a := hcmem.1.2
  have hcb : c ≠ b := hcmem.2
  refine ⟨a, b, c, hba.symm, hca.symm, hcb.symm, ?_⟩
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    · by_cases hvb : v = b
      · exact Or.inr (Or.inl hvb)
      · have hmem : v ∈ (S \ {a}) \ {b} := ⟨⟨hv, hva⟩, hvb⟩
        rw [hc] at hmem
        exact Or.inr (Or.inr hmem)
  · rintro (rfl | rfl | rfl)
    · exact ha
    · exact hb.1
    · exact hcmem.1.1

private lemma exists_two_of_ncard_eq_two {S : Set V} (hS : S.ncard = 2) :
    ∃ a b : V, a ≠ b ∧ S = {a, b} := by
  obtain ⟨a, ha⟩ := Set.nonempty_of_ncard_ne_zero (by omega : S.ncard ≠ 0)
  have h1 : (S \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Set.ncard_eq_one.mp h1
  have hbmem : b ∈ S \ {a} := hb ▸ Set.mem_singleton b
  have hba : b ≠ a := hbmem.2
  refine ⟨a, b, hba.symm, ?_⟩
  ext v
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hv
    by_cases hva : v = a
    · exact Or.inl hva
    · have hmem : v ∈ S \ {a} := ⟨hv, hva⟩
      rw [hb] at hmem
      exact Or.inr hmem
  · rintro (rfl | rfl)
    · exact ha
    · exact hbmem.1

private lemma iso_completeBipartiteGraph_three_of_parts {G : SimpleGraph V}
    (u w : Fin 3 → V) (hu : Function.Injective u) (hw : Function.Injective w)
    (hdisj : ∀ i j, u i ≠ w j) (hall : ∀ z : V, (∃ i, z = u i) ∨ (∃ j, z = w j))
    (huu : ∀ i i', ¬ G.Adj (u i) (u i')) (hww : ∀ j j', ¬ G.Adj (w j) (w j'))
    (huw : ∀ i j, G.Adj (u i) (w j)) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  have hbij : Function.Bijective (Sum.elim u w) := by
    refine ⟨?_, ?_⟩
    · rintro (i | j) (i' | j') h
      · exact congrArg Sum.inl (hu h)
      · exact absurd h (hdisj i j')
      · exact absurd h.symm (hdisj i' j)
      · exact congrArg Sum.inr (hw h)
    · intro z
      rcases hall z with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr j, rfl⟩
  let e := Equiv.ofBijective (Sum.elim u w) hbij
  refine ⟨Iso.symm
    { toEquiv := e
      map_rel_iff' := fun {s t} ↦ by
        change G.Adj (Sum.elim u w s) (Sum.elim u w t) ↔
          (completeBipartiteGraph (Fin 3) (Fin 3)).Adj s t
        rcases s with i | j <;> rcases t with i' | j'
        · simp [completeBipartiteGraph_adj, huu i i']
        · simp [completeBipartiteGraph_adj, huw i j']
        · simp [completeBipartiteGraph_adj, (huw i' j).symm]
        · simp [completeBipartiteGraph_adj, hww j j'] }⟩

private lemma iso_completeBipartiteGraph_three_of_six {G : SimpleGraph V}
    {v a b w₁ w₂ w₃ : V}
    (hva_ne : v ≠ a) (hvb_ne : v ≠ b) (hab : a ≠ b)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hd1 : w₁ ≠ v ∧ w₁ ≠ a ∧ w₁ ≠ b)
    (hd2 : w₂ ≠ v ∧ w₂ ≠ a ∧ w₂ ≠ b)
    (hd3 : w₃ ≠ v ∧ w₃ ≠ a ∧ w₃ ≠ b)
    (h6 : ∀ z : V, z = v ∨ z = a ∨ z = b ∨ z = w₁ ∨ z = w₂ ∨ z = w₃)
    (hN_eq : G.neighborSet v = {w₁, w₂, w₃})
    (ha_nbhd : G.neighborSet a = {w₁, w₂, w₃})
    (hb_nbhd : G.neighborSet b = {w₁, w₂, w₃})
    (hw₁_nb : G.neighborSet w₁ = {v, a, b})
    (hw₂_nb : G.neighborSet w₂ = {v, a, b})
    (hw₃_nb : G.neighborSet w₃ = {v, a, b}) :
    Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  let u : Fin 3 → V := ![v, a, b]
  let w : Fin 3 → V := ![w₁, w₂, w₃]
  have hu : Function.Injective u := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [u, hva_ne, hva_ne.symm, hvb_ne, hvb_ne.symm, hab, hab.symm] at hij ⊢
  have hw : Function.Injective w := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [w, hw₁₂, hw₁₂.symm, hw₁₃, hw₁₃.symm, hw₂₃, hw₂₃.symm] at hij ⊢
  have hdisj : ∀ i j, u i ≠ w j := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [u, w, hd1.1.symm, hd1.2.1.symm, hd1.2.2.symm,
        hd2.1.symm, hd2.2.1.symm, hd2.2.2.symm,
        hd3.1.symm, hd3.2.1.symm, hd3.2.2.symm]
  have hall : ∀ z : V, (∃ i, z = u i) ∨ (∃ j, z = w j) := by
    intro z
    rcases h6 z with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl ⟨0, rfl⟩
    · exact Or.inl ⟨1, rfl⟩
    · exact Or.inl ⟨2, rfl⟩
    · exact Or.inr ⟨0, rfl⟩
    · exact Or.inr ⟨1, rfl⟩
    · exact Or.inr ⟨2, rfl⟩
  have huw : ∀ i j, G.Adj (u i) (w j) := by
    intro i j
    change w j ∈ G.neighborSet (u i)
    fin_cases i <;> fin_cases j <;> simp [u, w, hN_eq, ha_nbhd, hb_nbhd]
  have huu : ∀ i i', ¬ G.Adj (u i) (u i') := by
    intro i i' hadj
    have hmem : u i' ∈ G.neighborSet (u i) := hadj
    fin_cases i <;> fin_cases i' <;>
      simp [u, hN_eq, ha_nbhd, hb_nbhd,
        hd1.1.symm, hd1.2.1.symm, hd1.2.2.symm,
        hd2.1.symm, hd2.2.1.symm, hd2.2.2.symm,
        hd3.1.symm, hd3.2.1.symm, hd3.2.2.symm] at hmem
  have hww : ∀ j j', ¬ G.Adj (w j) (w j') := by
    intro j j' hadj
    have hmem : w j' ∈ G.neighborSet (w j) := hadj
    fin_cases j <;> fin_cases j' <;>
      simp [w, hw₁_nb, hw₂_nb, hw₃_nb,
        hd1.1, hd1.2.1, hd1.2.2,
        hd2.1, hd2.2.1, hd2.2.2,
        hd3.1, hd3.2.1, hd3.2.2] at hmem
  exact iso_completeBipartiteGraph_three_of_parts u w hu hw hdisj hall huu hww huw

/-- Base case `3 ≤ |V(G)| ≤ 6` of the Zhao–Kang–Chang theorem: any finite connected graph on at
least `3` and at most `6` vertices satisfies `3 * γ_P(G) ≤ |V(G)|`, with equality if and only if
`G` is a Zhao–Kang–Chang graph or isomorphic to `K_{3,3}`. -/
theorem three_mul_powerDomNumber_of_natCard_le_six [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hn3 : 3 ≤ Nat.card V) (hn6 : Nat.card V ≤ 6) :
    3 * G.powerDomNumber ≤ Nat.card V ∧
      (3 * G.powerDomNumber = Nat.card V →
        G.IsZKCGraph ∨ Nonempty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) := by
  classical
  by_cases hdeg2 : ∀ v : V, (G.neighborSet v).encard ≤ 2
  · have h1 := powerDomNumber_eq_one_of_deg_le_two hconn hdeg2
    refine ⟨by omega, fun heq ↦ Or.inl (isZKCGraph_of_natCard_eq_three hconn (by omega))⟩
  · push Not at hdeg2
    obtain ⟨v, hv_gt⟩ := hdeg2
    have hv3 : 3 ≤ (G.neighborSet v).ncard := by
      have hfin := Set.toFinite (G.neighborSet v)
      rw [← hfin.cast_ncard_eq] at hv_gt
      exact_mod_cast Order.add_one_le_of_lt hv_gt
    have hcn_card : (G.closedNeighborSet v).ncard = (G.neighborSet v).ncard + 1 := by
      have hnot : v ∉ G.neighborSet v := fun h ↦ G.loopless.irrefl v h
      have heq : G.closedNeighborSet v = insert v (G.neighborSet v) := by
        ext u; simp [mem_closedNeighborSet, mem_neighborSet]
      rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have hcompl_card : ∀ S : Set V, (Set.univ \ S).ncard + S.ncard = Nat.card V := by
      intro S
      rw [Set.ncard_sdiff (Set.subset_univ S), Set.ncard_univ]
      have hle : S.ncard ≤ Nat.card V := by
        simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite _)
      omega
    by_cases hlt6 : Nat.card V ≤ 5
    · have hsub : (Set.univ \ G.closedNeighborSet v).Subsingleton := by
        have hle1 : (Set.univ \ G.closedNeighborSet v).ncard ≤ 1 := by
          have := hcompl_card (G.closedNeighborSet v); omega
        exact Set.ncard_le_one_iff_subsingleton.mp hle1
      have hpds : G.IsPowerDominatingSet {v} := by
        rw [isPowerDominatingSet_iff_isZeroForcingSet, setClosedNeighborSet_singleton]
        exact isZeroForcingSet_of_compl_subsingleton hconn ⟨v, self_mem_closedNeighborSet G v⟩ hsub
      have hle := G.powerDomNumber_le_of_isPowerDominatingSet hpds
      rw [Set.ncard_singleton] at hle
      have hge4 : 4 ≤ Nat.card V := by
        have := hcompl_card (G.closedNeighborSet v); omega
      exact ⟨by omega, fun heq ↦ by omega⟩
    · have hn : Nat.card V = 6 := by omega
      by_cases hdeg4 : ∃ u : V, 4 ≤ (G.neighborSet u).ncard
      · obtain ⟨u, hu4⟩ := hdeg4
        have hucn : (G.closedNeighborSet u).ncard = (G.neighborSet u).ncard + 1 := by
          have hnot : u ∉ G.neighborSet u := fun h ↦ G.loopless.irrefl u h
          have heq : G.closedNeighborSet u = insert u (G.neighborSet u) := by
            ext z; simp [mem_closedNeighborSet, mem_neighborSet]
          rw [heq, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
        have hle1 : (Set.univ \ G.closedNeighborSet u).ncard ≤ 1 := by
          have := hcompl_card (G.closedNeighborSet u); omega
        have hpds : G.IsPowerDominatingSet {u} := by
          rw [isPowerDominatingSet_iff_isZeroForcingSet, setClosedNeighborSet_singleton]
          exact isZeroForcingSet_of_compl_subsingleton hconn ⟨u, self_mem_closedNeighborSet G u⟩
            (Set.ncard_le_one_iff_subsingleton.mp hle1)
        have hle := G.powerDomNumber_le_of_isPowerDominatingSet hpds
        rw [Set.ncard_singleton] at hle
        exact ⟨by omega, fun heq ↦ by omega⟩
      · push Not at hdeg4
        have hdeg_le3 : ∀ u : V, (G.neighborSet u).ncard ≤ 3 := fun u ↦ by
          have := hdeg4 u; omega
        have hv_eq3 : (G.neighborSet v).ncard = 3 := by have := hdeg_le3 v; omega
        have hrem_card : (Set.univ \ G.closedNeighborSet v).ncard = 2 := by
          have := hcompl_card (G.closedNeighborSet v); omega
        obtain ⟨a, b, hab, hrem⟩ := exists_two_of_ncard_eq_two hrem_card
        have ha_not : a ∉ G.closedNeighborSet v := by
          have : a ∈ Set.univ \ G.closedNeighborSet v := hrem ▸ Set.mem_insert a {b}
          exact this.2
        have hb_not : b ∉ G.closedNeighborSet v := by
          have : b ∈ Set.univ \ G.closedNeighborSet v := hrem ▸ Or.inr rfl
          exact this.2
        have h2pds : G.IsPowerDominatingSet {v, a} := by
          rw [isPowerDominatingSet_iff_isZeroForcingSet]
          have hsub : (Set.univ \ G.setClosedNeighborSet {v, a}).Subsingleton := by
            intro x hx y hy
            have hxn : x ∈ Set.univ \ G.closedNeighborSet v := ⟨trivial, fun h ↦ hx.2
              ((mem_setClosedNeighborSet G _ x).mpr (by
                rw [mem_closedNeighborSet] at h
                rcases h with rfl | h'
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr ⟨v, Or.inl rfl, h'⟩))⟩
            have hyn : y ∈ Set.univ \ G.closedNeighborSet v := ⟨trivial, fun h ↦ hy.2
              ((mem_setClosedNeighborSet G _ y).mpr (by
                rw [mem_closedNeighborSet] at h
                rcases h with rfl | h'
                · exact Or.inl (Or.inl rfl)
                · exact Or.inr ⟨v, Or.inl rfl, h'⟩))⟩
            rw [hrem] at hxn hyn
            have hxa : x ≠ a := fun h ↦ hx.2
              ((mem_setClosedNeighborSet G _ x).mpr (Or.inl (Or.inr h)))
            have hya : y ≠ a := fun h ↦ hy.2
              ((mem_setClosedNeighborSet G _ y).mpr (Or.inl (Or.inr h)))
            rcases hxn with rfl | rfl
            · exact absurd rfl hxa
            · rcases hyn with rfl | rfl
              · exact absurd rfl hya
              · rfl
          exact isZeroForcingSet_of_compl_subsingleton hconn
            ⟨v, (mem_setClosedNeighborSet G _ v).mpr (Or.inl (Or.inl rfl))⟩ hsub
        have hgp_le2 : G.powerDomNumber ≤ 2 := by
          have h := G.powerDomNumber_le_of_isPowerDominatingSet h2pds
          have hne : v ≠ a := fun h ↦ ha_not (h ▸ self_mem_closedNeighborSet G v)
          rwa [Set.ncard_pair hne] at h
        refine ⟨by omega, fun heq ↦ ?_⟩
        have hno_sing : ∀ u : V, ¬ G.IsPowerDominatingSet {u} := by
          intro u hu
          have hle := G.powerDomNumber_le_of_isPowerDominatingSet hu
          rw [Set.ncard_singleton] at hle
          omega
        have h_adj_iff : ∀ w ∈ G.neighborSet v, G.Adj w a ↔ G.Adj w b := by
          intro w hw
          have hforce : ∀ x y : V, x ≠ y → ({x, y} : Set V) = Set.univ \ G.closedNeighborSet v →
              G.Adj w x → ¬ G.Adj w y → False := by
            intro x y hxy hxy_eq hwx hwy
            apply hno_sing v
            rw [isPowerDominatingSet_iff_isZeroForcingSet, setClosedNeighborSet_singleton,
              isZeroForcingSet_iff]
            have hx_not : x ∉ G.closedNeighborSet v := by
              have : x ∈ Set.univ \ G.closedNeighborSet v := hxy_eq ▸ Or.inl rfl
              exact this.2
            have hzf : G.ZeroForces (G.closedNeighborSet v) w x := by
              refine (zeroForces_iff G _ w x).mpr
                ⟨(mem_closedNeighborSet G v w).mpr (Or.inr hw), hx_not, hwx, fun z hwz hz ↦ ?_⟩
              have hz' : z ∈ ({x, y} : Set V) := hxy_eq.symm ▸ ⟨trivial, hz⟩
              rcases hz' with rfl | rfl
              · rfl
              · exact absurd hwz hwy
            have hx_cl : x ∈ G.zeroForcingClosure (G.closedNeighborSet v) :=
              zeroForcingStep_subset_zeroForcingClosure G _
                ((mem_zeroForcingStep G _ x).mpr (Or.inr ⟨w, hzf⟩))
            have hsub : (Set.univ \ G.zeroForcingClosure (G.closedNeighborSet v)).Subsingleton := by
              intro p hp q hq
              have hp' : p ∈ ({x, y} : Set V) :=
                hxy_eq.symm ▸ ⟨trivial, fun h ↦ hp.2 (subset_zeroForcingClosure G _ h)⟩
              have hq' : q ∈ ({x, y} : Set V) :=
                hxy_eq.symm ▸ ⟨trivial, fun h ↦ hq.2 (subset_zeroForcingClosure G _ h)⟩
              rcases hp' with rfl | rfl
              · exact absurd hx_cl hp.2
              · rcases hq' with rfl | rfl
                · exact absurd hx_cl hq.2
                · rfl
            have hzf2 := isZeroForcingSet_of_compl_subsingleton hconn
              ⟨v, subset_zeroForcingClosure G _ (self_mem_closedNeighborSet G v)⟩ hsub
            rw [isZeroForcingSet_iff, G.zeroForcingClosure_idem] at hzf2
            exact hzf2
          constructor
          · intro hwa
            by_contra hwb
            exact hforce a b hab hrem.symm hwa hwb
          · intro hwb
            by_contra hwa
            exact hforce b a hab.symm (by rw [Set.pair_comm]; exact hrem.symm) hwb hwa
        let N' : Set V := {w ∈ G.neighborSet v | G.Adj w a}
        have hN'_sub : N' ⊆ G.neighborSet v := fun w hw ↦ hw.1
        have hN'_ne : N'.Nonempty := by
          obtain ⟨p⟩ := hconn v a
          have hex : ∃ w ∈ G.closedNeighborSet v, ∃ z ∉ G.closedNeighborSet v, G.Adj w z := by
            have hwalk : ∀ {u t : V} (q : G.Walk u t), u ∈ G.closedNeighborSet v →
                t ∉ G.closedNeighborSet v →
                ∃ w ∈ G.closedNeighborSet v, ∃ z ∉ G.closedNeighborSet v, G.Adj w z := by
              intro u t q
              induction q with
              | nil => intro hu ht; exact absurd hu ht
              | @cons u s t hus q' ih =>
                intro hu ht
                by_cases hs : s ∈ G.closedNeighborSet v
                · exact ih hs ht
                · exact ⟨u, hu, s, hs, hus⟩
            exact hwalk p (self_mem_closedNeighborSet G v) ha_not
          obtain ⟨w, hw, z, hz, hwz⟩ := hex
          have hzv : w ≠ v := by
            intro h
            exact hz ((mem_closedNeighborSet G v z).mpr (Or.inr (h ▸ hwz)))
          have hwN : w ∈ G.neighborSet v := by
            rw [mem_closedNeighborSet] at hw
            exact hw.resolve_left hzv
          have hz_ab : z = a ∨ z = b := by
            have : z ∈ Set.univ \ G.closedNeighborSet v := ⟨trivial, hz⟩
            rwa [hrem] at this
          rcases hz_ab with rfl | rfl
          · exact ⟨w, hwN, hwz⟩
          · exact ⟨w, hwN, (h_adj_iff w hwN).mpr hwz⟩
        have hN'_le3 : N'.ncard ≤ 3 :=
          (Set.ncard_le_ncard hN'_sub (Set.toFinite _)).trans (le_of_eq hv_eq3)
        have hN'_ge1 : 1 ≤ N'.ncard := Nat.one_le_iff_ne_zero.mpr
          (Set.ncard_ne_zero_of_mem hN'_ne.some_mem (Set.toFinite _))
        have hfull_nbhd : ∀ w ∈ N', G.neighborSet w = {v, a, b} := by
          intro w hw
          have hsub3 : ({v, a, b} : Set V) ⊆ G.neighborSet w := by
            rintro z (rfl | rfl | rfl)
            · exact hw.1.symm
            · exact hw.2
            · exact (h_adj_iff w hw.1).mp hw.2
          have hva_ne : v ≠ a := fun h ↦ ha_not (h ▸ self_mem_closedNeighborSet G v)
          have hvb_ne : v ≠ b := fun h ↦ hb_not (h ▸ self_mem_closedNeighborSet G v)
          have hcard3 : ({v, a, b} : Set V).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [hva_ne, hvb_ne]), Set.ncard_pair hab]
          exact (Set.eq_of_subset_of_ncard_le hsub3
            (by rw [hcard3]; exact hdeg_le3 w) (Set.toFinite _)).symm
        have hdisj_N : ∀ u ∈ G.neighborSet v, u ≠ v ∧ u ≠ a ∧ u ≠ b := by
          intro u hu
          refine ⟨(G.ne_of_adj hu).symm, fun h ↦ ha_not (h ▸ (mem_closedNeighborSet G v u).mpr
            (Or.inr hu)), fun h ↦ hb_not (h ▸ (mem_closedNeighborSet G v u).mpr (Or.inr hu))⟩
        have hall_V : ∀ z : V, z = v ∨ z = a ∨ z = b ∨ z ∈ G.neighborSet v := by
          intro z
          by_cases hz : z ∈ G.closedNeighborSet v
          · rw [mem_closedNeighborSet] at hz
            rcases hz with rfl | hzN
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr hzN))
          · have : z ∈ Set.univ \ G.closedNeighborSet v := ⟨trivial, hz⟩
            rw [hrem] at this
            rcases this with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
        have hcase : N'.ncard = 1 ∨ N'.ncard = 2 ∨ N'.ncard = 3 := by omega
        rcases hcase with h1 | h2 | h3
        · -- `k = 1`: `G` is a Zhao–Kang–Chang graph on `K_2`
          obtain ⟨w₁, hw₁_eq⟩ := Set.ncard_eq_one.mp h1
          have hw₁N' : w₁ ∈ N' := hw₁_eq ▸ Set.mem_singleton w₁
          have hdiff_card : (G.neighborSet v \ {w₁}).ncard = 2 := by
            rw [Set.ncard_sdiff_singleton_of_mem hw₁N'.1, hv_eq3]
          obtain ⟨w₂, w₃, hw₂₃, hdiff_eq⟩ := exists_two_of_ncard_eq_two hdiff_card
          have hw₂N : w₂ ∈ G.neighborSet v :=
            (hdiff_eq ▸ Or.inl rfl : w₂ ∈ G.neighborSet v \ {w₁}).1
          have hw₃N : w₃ ∈ G.neighborSet v :=
            (hdiff_eq ▸ Or.inr rfl : w₃ ∈ G.neighborSet v \ {w₁}).1
          have hw₂_ne1 : w₂ ≠ w₁ := (hdiff_eq ▸ Or.inl rfl : w₂ ∈ G.neighborSet v \ {w₁}).2
          have hw₃_ne1 : w₃ ≠ w₁ := (hdiff_eq ▸ Or.inr rfl : w₃ ∈ G.neighborSet v \ {w₁}).2
          have hw₂_not_a : ¬ G.Adj w₂ a := fun h ↦
            hw₂_ne1 (Set.mem_singleton_iff.mp (hw₁_eq ▸ (⟨hw₂N, h⟩ : w₂ ∈ N')))
          have hw₃_not_a : ¬ G.Adj w₃ a := fun h ↦
            hw₃_ne1 (Set.mem_singleton_iff.mp (hw₁_eq ▸ (⟨hw₃N, h⟩ : w₃ ∈ N')))
          have hw₂_not_b : ¬ G.Adj w₂ b := fun h ↦ hw₂_not_a ((h_adj_iff w₂ hw₂N).mpr h)
          have hw₃_not_b : ¬ G.Adj w₃ b := fun h ↦ hw₃_not_a ((h_adj_iff w₃ hw₃N).mpr h)
          have hw₁_nbhd := hfull_nbhd w₁ hw₁N'
          have hw₁_not_w₂ : ¬ G.Adj w₁ w₂ := by
            intro h
            have hmem : w₂ ∈ ({v, a, b} : Set V) := hw₁_nbhd ▸ h
            have hd := hdisj_N w₂ hw₂N
            rcases hmem with rfl | rfl | rfl <;> tauto
          have hw₁_not_w₃ : ¬ G.Adj w₁ w₃ := by
            intro h
            have hmem : w₃ ∈ ({v, a, b} : Set V) := hw₁_nbhd ▸ h
            have hd := hdisj_N w₃ hw₃N
            rcases hmem with rfl | rfl | rfl <;> tauto
          have hv_not_a : ¬ G.Adj v a := fun h ↦
            ha_not ((mem_closedNeighborSet G v a).mpr (Or.inr h))
          have hv_not_b : ¬ G.Adj v b := fun h ↦
            hb_not ((mem_closedNeighborSet G v b).mpr (Or.inr h))
          have hw₁b : G.Adj w₁ b := (h_adj_iff w₁ hw₁N'.1).mp hw₁N'.2
          have h6 : ∀ z : V, z = v ∨ z = w₁ ∨ z = w₂ ∨ z = w₃ ∨ z = a ∨ z = b := by
            intro z
            rcases hall_V z with rfl | rfl | rfl | hzN
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
            · by_cases hzw₁ : z = w₁
              · exact Or.inr (Or.inl hzw₁)
              · have : z ∈ G.neighborSet v \ {w₁} := ⟨hzN, hzw₁⟩
                rw [hdiff_eq] at this
                rcases this with rfl | rfl
                · exact Or.inr (Or.inr (Or.inl rfl))
                · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          have hva_ne : v ≠ a := fun h ↦ ha_not (h ▸ self_mem_closedNeighborSet G v)
          have hvb_ne : v ≠ b := fun h ↦ hb_not (h ▸ self_mem_closedNeighborSet G v)
          have hd1 := hdisj_N w₁ hw₁N'.1
          have hd2 := hdisj_N w₂ hw₂N
          have hd3 := hdisj_N w₃ hw₃N
          let tri : Bool → Prop := fun t ↦ if t then G.Adj a b else G.Adj w₂ w₃
          have hK2conn : (⊤ : SimpleGraph Bool).Connected :=
            @Connected.mk _ _ (fun x y ↦ by
              by_cases hxy : x = y
              · subst hxy; exact Reachable.refl _
              · exact Adj.reachable hxy) ⟨false⟩
          let eInv : zkcGraph (⊤ : SimpleGraph Bool) tri ≃g G :=
            { toFun := fun p ↦
                match p.1, p.2 with
                | false, ⟨0, _⟩ => v
                | false, ⟨1, _⟩ => w₂
                | false, ⟨2, _⟩ => w₃
                | true, ⟨0, _⟩ => w₁
                | true, ⟨1, _⟩ => a
                | true, ⟨2, _⟩ => b
              invFun := fun z ↦
                if z = v then (false, 0)
                else if z = w₂ then (false, 1)
                else if z = w₃ then (false, 2)
                else if z = w₁ then (true, 0)
                else if z = a then (true, 1)
                else (true, 2)
              left_inv := fun ⟨t, i⟩ ↦ by
                cases t <;> fin_cases i <;>
                  simp [hva_ne.symm, hvb_ne.symm, hab.symm,
                    hd1.1, hd1.2.1.symm, hd1.2.2.symm,
                    hd2.1, hd2.2.1.symm, hd2.2.2.symm,
                    hd3.1, hd3.2.1.symm, hd3.2.2.symm,
                    hw₂_ne1.symm, hw₃_ne1.symm, hw₂₃.symm]
              right_inv := fun z ↦ by
                rcases h6 z with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  simp [hva_ne.symm, hvb_ne.symm, hab.symm,
                    hd1.1, hd1.2.1.symm, hd1.2.2.symm,
                    hd2.1, hd2.2.1.symm, hd2.2.2.symm,
                    hd3.1, hd3.2.1.symm, hd3.2.2.symm,
                    hw₂_ne1.symm, hw₃_ne1.symm, hw₂₃.symm]
              map_rel_iff' := fun {p q} ↦ by
                rcases p with ⟨tp, ip⟩; rcases q with ⟨tq, iq⟩
                have hvw₁ : G.Adj v w₁ := hw₁N'.1
                have hvw₂ : G.Adj v w₂ := hw₂N
                have hvw₃ : G.Adj v w₃ := hw₃N
                have hw₁a : G.Adj w₁ a := hw₁N'.2
                have ha_not_v : ¬ G.Adj a v := fun h ↦ hv_not_a h.symm
                have hb_not_v : ¬ G.Adj b v := fun h ↦ hv_not_b h.symm
                have hw₂_not_w₁ : ¬ G.Adj w₂ w₁ := fun h ↦ hw₁_not_w₂ h.symm
                have hw₃_not_w₁ : ¬ G.Adj w₃ w₁ := fun h ↦ hw₁_not_w₃ h.symm
                have ha_not_w₂ : ¬ G.Adj a w₂ := fun h ↦ hw₂_not_a h.symm
                have ha_not_w₃ : ¬ G.Adj a w₃ := fun h ↦ hw₃_not_a h.symm
                have hb_not_w₂ : ¬ G.Adj b w₂ := fun h ↦ hw₂_not_b h.symm
                have hb_not_w₃ : ¬ G.Adj b w₃ := fun h ↦ hw₃_not_b h.symm
                have hba_iff : G.Adj b a ↔ G.Adj a b := G.adj_comm b a
                have hw₃₂_iff : G.Adj w₃ w₂ ↔ G.Adj w₂ w₃ := G.adj_comm w₃ w₂
                have hirr : ∀ x : V, ¬ G.Adj x x := G.loopless.irrefl
                cases tp <;> cases tq <;> fin_cases ip <;> fin_cases iq <;>
                  { change _ ↔ (zkcGraph (⊤ : SimpleGraph Bool) tri).Adj _ _
                    rw [zkcGraph_adj, top_adj]
                    dsimp [tri]
                    try rw [hba_iff]
                    try rw [hw₃₂_iff]
                    constructor <;> intro hAdj
                    · first
                      | exact absurd hAdj (hirr _)
                      | exact absurd hAdj hv_not_a
                      | exact absurd hAdj ha_not_v
                      | exact absurd hAdj hv_not_b
                      | exact absurd hAdj hb_not_v
                      | exact absurd hAdj hw₁_not_w₂
                      | exact absurd hAdj hw₂_not_w₁
                      | exact absurd hAdj hw₁_not_w₃
                      | exact absurd hAdj hw₃_not_w₁
                      | exact absurd hAdj hw₂_not_a
                      | exact absurd hAdj ha_not_w₂
                      | exact absurd hAdj hw₃_not_a
                      | exact absurd hAdj ha_not_w₃
                      | exact absurd hAdj hw₂_not_b
                      | exact absurd hAdj hb_not_w₂
                      | exact absurd hAdj hw₃_not_b
                      | exact absurd hAdj hb_not_w₃
                      | exact Or.inl (by decide)
                      | exact Or.inr ⟨rfl, Or.inl (by decide)⟩
                      | exact Or.inr ⟨rfl, Or.inr (Or.inl (by decide))⟩
                      | exact Or.inr ⟨rfl, Or.inr (Or.inr ⟨hAdj, by decide, by decide, by decide⟩)⟩
                    · first
                      | exact hvw₁
                      | exact hvw₁.symm
                      | exact hvw₂
                      | exact hvw₂.symm
                      | exact hvw₃
                      | exact hvw₃.symm
                      | exact hw₁a
                      | exact hw₁a.symm
                      | exact hw₁b
                      | exact hw₁b.symm
                      | { rcases hAdj with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
                          · exfalso; revert h1 h2 h3; decide
                          · rcases h2 with ⟨h2, h3⟩ | ⟨h2, h3⟩ | ⟨ht, h3, h4, h5⟩
                            · exfalso; revert h1 h2 h3; decide
                            · exfalso; revert h1 h2 h3; decide
                            · first
                              | exact ht
                              | { exfalso; revert h1 h3 h4 h5; decide } } } }
          exact Or.inl (isZKCGraph_of_iso_zkcGraph hK2conn eInv.symm)
        · -- `k = 2`: `{w₁}` is a power dominating set, contradiction
          obtain ⟨w₁, w₂, hw₁₂, hN'_eq⟩ := exists_two_of_ncard_eq_two h2
          have hw₁N' : w₁ ∈ N' := hN'_eq ▸ Or.inl rfl
          have hw₂N' : w₂ ∈ N' := hN'_eq ▸ Or.inr rfl
          have hdiff_card : (G.neighborSet v \ N').ncard = 1 := by
            rw [Set.ncard_sdiff hN'_sub, hv_eq3, h2]
          obtain ⟨w₃, hw₃_eq⟩ := Set.ncard_eq_one.mp hdiff_card
          have hw₃_mem : w₃ ∈ G.neighborSet v \ N' := hw₃_eq ▸ Set.mem_singleton w₃
          have hw₃_not_a : ¬ G.Adj w₃ a := fun h ↦ hw₃_mem.2 ⟨hw₃_mem.1, h⟩
          have hw₁_nbhd := hfull_nbhd w₁ hw₁N'
          exfalso
          apply hno_sing w₁
          rw [isPowerDominatingSet_iff_isZeroForcingSet, setClosedNeighborSet_singleton,
            isZeroForcingSet_iff]
          have hcn1 : G.closedNeighborSet w₁ = {w₁, v, a, b} := by
            ext z
            simp only [mem_closedNeighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
            have : G.Adj w₁ z ↔ z ∈ ({v, a, b} : Set V) := by
              change z ∈ G.neighborSet w₁ ↔ _; rw [hw₁_nbhd]
            simp [this]
          have hw₂_not : w₂ ∉ G.closedNeighborSet w₁ := by
            rw [hcn1]
            have hd2 := hdisj_N w₂ hw₂N'.1
            simp [hw₁₂.symm, hd2.1, hd2.2.1, hd2.2.2]
          have hzf : G.ZeroForces (G.closedNeighborSet w₁) a w₂ := by
            refine (zeroForces_iff G _ a w₂).mpr ⟨?_, hw₂_not, hw₂N'.2.symm, fun z haz hz ↦ ?_⟩
            · rw [hcn1]; simp
            · rcases hall_V z with rfl | rfl | rfl | hzN
              · exact absurd (by rw [hcn1]; simp) hz
              · exact absurd (by rw [hcn1]; simp) hz
              · exact absurd (by rw [hcn1]; simp) hz
              · by_cases hzN' : z ∈ N'
                · rw [hN'_eq] at hzN'
                  rcases hzN' with rfl | rfl
                  · exact absurd (by rw [hcn1]; simp) hz
                  · rfl
                · have hzw₃ : z = w₃ := by
                    have : z ∈ G.neighborSet v \ N' := ⟨hzN, hzN'⟩
                    rwa [hw₃_eq] at this
                  exact absurd (hzw₃ ▸ haz.symm) hw₃_not_a
          have hw₂_cl : w₂ ∈ G.zeroForcingClosure (G.closedNeighborSet w₁) :=
            zeroForcingStep_subset_zeroForcingClosure G _
              ((mem_zeroForcingStep G _ w₂).mpr (Or.inr ⟨a, hzf⟩))
          have hsub :
              (Set.univ \ G.zeroForcingClosure (G.closedNeighborSet w₁)).Subsingleton := by
            intro p hp q hq
            have hpin : ∀ x : V, x ∉ G.zeroForcingClosure (G.closedNeighborSet w₁) → x = w₃ := by
              intro x hx
              have hx1 : x ∉ G.closedNeighborSet w₁ :=
                fun h ↦ hx (subset_zeroForcingClosure G _ h)
              rw [hcn1] at hx1
              rcases hall_V x with rfl | rfl | rfl | hxN
              · exact absurd (by simp) hx1
              · exact absurd (by simp) hx1
              · exact absurd (by simp) hx1
              · by_cases hxN' : x ∈ N'
                · rw [hN'_eq] at hxN'
                  rcases hxN' with rfl | rfl
                  · exact absurd (by simp) hx1
                  · exact absurd hw₂_cl hx
                · have : x ∈ G.neighborSet v \ N' := ⟨hxN, hxN'⟩
                  rwa [hw₃_eq] at this
            exact (hpin p hp.2).trans (hpin q hq.2).symm
          have hzf2 := isZeroForcingSet_of_compl_subsingleton hconn
            ⟨w₁, subset_zeroForcingClosure G _ (self_mem_closedNeighborSet G w₁)⟩ hsub
          rw [isZeroForcingSet_iff, G.zeroForcingClosure_idem] at hzf2
          exact hzf2
        · -- `k = 3`: `G ≃g K_{3,3}`
          have hN'_eq : N' = G.neighborSet v :=
            Set.eq_of_subset_of_ncard_le hN'_sub (by rw [hv_eq3, h3]) (Set.toFinite _)
          obtain ⟨w₁, w₂, w₃, hw₁₂, hw₁₃, hw₂₃, hN_eq⟩ := exists_three_of_ncard_eq_three hv_eq3
          have hw₁N' : w₁ ∈ N' := hN'_eq ▸ hN_eq ▸ Or.inl rfl
          have hw₂N' : w₂ ∈ N' := hN'_eq ▸ hN_eq ▸ Or.inr (Or.inl rfl)
          have hw₃N' : w₃ ∈ N' := hN'_eq ▸ hN_eq ▸ Or.inr (Or.inr rfl)
          have ha_nbhd : G.neighborSet a = {w₁, w₂, w₃} := by
            have hsub : ({w₁, w₂, w₃} : Set V) ⊆ G.neighborSet a := by
              rintro z (rfl | rfl | rfl)
              · exact hw₁N'.2.symm
              · exact hw₂N'.2.symm
              · exact hw₃N'.2.symm
            have hc3 : ({w₁, w₂, w₃} : Set V).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [hw₁₂, hw₁₃]), Set.ncard_pair hw₂₃]
            exact (Set.eq_of_subset_of_ncard_le hsub
              (by rw [hc3]; exact hdeg_le3 a) (Set.toFinite _)).symm
          have hb_nbhd : G.neighborSet b = {w₁, w₂, w₃} := by
            have hsub : ({w₁, w₂, w₃} : Set V) ⊆ G.neighborSet b := by
              rintro z (hz | hz | hz)
              · exact hz ▸ ((h_adj_iff w₁ hw₁N'.1).mp hw₁N'.2).symm
              · exact hz ▸ ((h_adj_iff w₂ hw₂N'.1).mp hw₂N'.2).symm
              · exact hz ▸ ((h_adj_iff w₃ hw₃N'.1).mp hw₃N'.2).symm
            have hc3 : ({w₁, w₂, w₃} : Set V).ncard = 3 := by
              rw [Set.ncard_insert_of_notMem (by simp [hw₁₂, hw₁₃]), Set.ncard_pair hw₂₃]
            exact (Set.eq_of_subset_of_ncard_le hsub
              (by rw [hc3]; exact hdeg_le3 b) (Set.toFinite _)).symm
          have hva_ne : v ≠ a := fun h ↦ ha_not (h ▸ self_mem_closedNeighborSet G v)
          have hvb_ne : v ≠ b := fun h ↦ hb_not (h ▸ self_mem_closedNeighborSet G v)
          have hd1 := hdisj_N w₁ hw₁N'.1
          have hd2 := hdisj_N w₂ hw₂N'.1
          have hd3 := hdisj_N w₃ hw₃N'.1
          have hw₁_nb := hfull_nbhd w₁ hw₁N'
          have hw₂_nb := hfull_nbhd w₂ hw₂N'
          have hw₃_nb := hfull_nbhd w₃ hw₃N'
          have h6 : ∀ z : V, z = v ∨ z = a ∨ z = b ∨ z = w₁ ∨ z = w₂ ∨ z = w₃ := by
            intro z
            rcases hall_V z with rfl | rfl | rfl | hzN
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · rw [hN_eq] at hzN
              rcases hzN with rfl | rfl | rfl
              · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
          exact Or.inr (iso_completeBipartiteGraph_three_of_six hva_ne hvb_ne hab hw₁₂ hw₁₃ hw₂₃
            hd1 hd2 hd3 h6 hN_eq ha_nbhd hb_nbhd hw₁_nb hw₂_nb hw₃_nb)

end SimpleGraph

