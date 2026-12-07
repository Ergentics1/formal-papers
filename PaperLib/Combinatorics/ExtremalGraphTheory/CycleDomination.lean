module

public import PaperLib.Combinatorics.ExtremalGraphTheory.ExtendedCycle
public import PaperLib.Meta.Megatheorem
public import Mathlib.Basic.Real.Basic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.Hamiltonian
import PaperLib.Combinatorics.ExtremalGraphTheory.ComponentCycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGap
import PaperLib.Combinatorics.ExtremalGraphTheory.CycleGluing
import PaperLib.Combinatorics.ExtremalGraphTheory.DiracLongCycle
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Menger

/-!
# Generalized Cycle Domination and Nikoghosyan's Theorems

This module develops the relationship between vertex connectivity, minimum degree, and generalized
$\mathrm{CD}_\lambda$-cycle domination for finite simple graphs:

1. **Connectivity, minimum degree, and degree-bound duality**: `IsVertexConnected.le_minDegree`
   (Whitney's inequality combined with `IsEdgeConnected.le_degree`), `minDegree_add_two_div_le_iff`,
   and the exact duality equivalence `minDegree_duality_iff` under $\mu = \delta - \lambda + 1$.
2. **Unconditional $\lambda = 1$ base cases and sharpness witnesses (under standard Lean axioms)**:
   Dirac's theorem establishes the $\lambda = 1$ cases of both Nikoghosyan theorems; explicit small
   witnesses (`Fin 7` two $K_4$'s sharing a cut-vertex, `Fin 8` universal $K_2$ joined to three
   disjoint $K_2$'s, and $K_4$ on `Fin 4`) prove necessity of $\kappa \ge 2$, the $\delta$ lower
   bound, and the $\overline{c} \ge \lambda - 1$ hypothesis.
3. **Nikoghosyan's 2009 theorems (`megatheorem` Theorem 2 and derived Theorem 1)**:
   formalizes Theorem 2 of Nikoghosyan (*Discrete Mathematics* 309, 2009, 1925–1930) as a
   `megatheorem` on canonical `SimpleGraph.ExtCycle` and `SimpleGraph.IsVertexConnected` carriers,
   and derives Theorem 1 (`ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`) as
   a `@[megatheorem_corollary]` theorem by combining Theorem 2 with the unconditional Claim (II)
   component-circumference bound (`ExtCycle.IsLongest.component_circumference_bound`), together
   with `SimpleGraph.ExtCycle.IsCDCycle` and `SimpleGraph.vertexConnectivity` corollaries.

## Main declarations

* `PaperLib.SimpleGraph.IsVertexConnected.le_minDegree`: `λ`-vertex-connectivity (`1 ≤ λ`) forces
  `λ ≤ G.minDegree`.
* `PaperLib.SimpleGraph.minDegree_add_two_div_le_iff`, `PaperLib.SimpleGraph.minDegree_duality_iff`:
  integer/real characterization and duality symmetry of `(n + 2) / (λ + 1) + λ - 2 ≤ δ`.
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_eq_zero_of_isVertexConnected_one`
  and `PaperLib.SimpleGraph.ExtCycle.IsLongest.minDegree_add_one_le_order_of_one`: $\lambda = 1$
  base cases under standard Lean axioms.
* `PaperLib.SimpleGraph.not_forall_extCircumference_delete_le_without_two_connected`,
  `PaperLib.SimpleGraph.not_forall_reverse_bound_without_two_connected`,
  `PaperLib.SimpleGraph.not_forall_extCircumference_delete_le_without_minDegree_bound`,
  `PaperLib.SimpleGraph.not_forall_reverse_bound_without_cbar_bound`: hypothesis-sharpness
  counterexamples under standard Lean axioms.
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_isVertexConnected`: Nikoghosyan (2009)
  Theorem 2 (`megatheorem` declaration).
* `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.isCDCycle_of_isVertexConnected`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.extCircumference_delete_le_of_le_vertexConnectivity`,
  `PaperLib.SimpleGraph.ExtCycle.IsLongest.mul_le_order_of_le_vertexConnectivity`,
  `PaperLib.SimpleGraph.mul_minDegree_sub_add_two_le_extCircumference_of_isVertexConnected`:
  Nikoghosyan (2009) Theorem 1 and `@[megatheorem_corollary]` formulations.
-/

public section

open Finset SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### 1. Minimum degree, connectivity, and degree-bound duality -/

section ConnectivityAndDuality

universe u

/-- On a finite simple graph, `lam`-vertex-connectivity with `1 ≤ lam` implies `lam ≤ G.minDegree`
via Whitney's inequality and `IsEdgeConnected.le_degree`. -/
theorem IsVertexConnected.le_minDegree {V : Type u} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {lam : ℕ} (hlam : 1 ≤ lam) (hconn : G.IsVertexConnected lam) :
    lam ≤ G.minDegree := by
  have hcard : lam + 1 ≤ Nat.card V := hconn.add_one_le_natCard
  rw [Nat.card_eq_fintype_card] at hcard
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty V := inferInstance
  have hedge := hconn.isEdgeConnected
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact_mod_cast hedge.le_degree (u := v)

/-- For `lam ≤ δ`, the real inequality `(n + 2) / (lam + 1) + lam - 2 ≤ δ` is equivalent to the
integer product bound `n + 2 ≤ (δ - lam + 2) * (lam + 1)`. -/
theorem minDegree_add_two_div_le_iff {n δ lam : ℕ} (hlam : lam ≤ δ) :
    ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (δ : ℝ) ↔
      n + 2 ≤ (δ - lam + 2) * (lam + 1) := by
  have hden : (0 : ℝ) < (lam : ℝ) + 1 := by positivity
  have hsub : ((δ - lam + 2 : ℕ) : ℝ) = (δ : ℝ) - (lam : ℝ) + 2 := by
    rw [Nat.cast_add, Nat.cast_sub hlam]
    norm_num
  constructor <;> intro h
  · have h1 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (δ : ℝ) - (lam : ℝ) + 2 := by linarith
    have h2 : (n : ℝ) + 2 ≤ ((δ : ℝ) - (lam : ℝ) + 2) * ((lam : ℝ) + 1) :=
      (div_le_iff₀ hden).mp h1
    rw [← hsub] at h2
    exact_mod_cast h2
  · have h1 : (n : ℝ) + 2 ≤ ((δ - lam + 2 : ℕ) : ℝ) * ((lam : ℝ) + 1) := by exact_mod_cast h
    rw [hsub] at h1
    have h2 : ((n : ℝ) + 2) / ((lam : ℝ) + 1) ≤ (δ : ℝ) - (lam : ℝ) + 2 :=
      (div_le_iff₀ hden).mpr h1
    linarith

/-- Duality symmetry of the degree-bound hypothesis: for `1 ≤ lam ≤ δ` and `mu = δ - lam + 1`,
`(n + 2) / (lam + 1) + lam - 2 ≤ δ` holds if and only if `(n + 2) / (mu + 1) + mu - 2 ≤ δ`. -/
theorem minDegree_duality_iff {n δ lam : ℕ} (hlam1 : 1 ≤ lam) (hlamδ : lam ≤ δ) :
    ((n : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (δ : ℝ) ↔
      ((n : ℝ) + 2) / (((δ - lam + 1 : ℕ) : ℝ) + 1) +
        ((δ - lam + 1 : ℕ) : ℝ) - 2 ≤ (δ : ℝ) := by
  have hmu : δ - lam + 1 ≤ δ := by omega
  rw [minDegree_add_two_div_le_iff hlamδ, minDegree_add_two_div_le_iff hmu]
  have heq1 : δ - (δ - lam + 1) + 2 = lam + 1 := by omega
  have heq2 : δ - lam + 1 + 1 = δ - lam + 2 := by omega
  rw [heq1, heq2, mul_comm]

end ConnectivityAndDuality

/-! ### 2. Unconditional `λ = 1` base cases (under standard Lean axioms) -/

section BaseCases

universe u

/-- **Unconditional `λ = 1` base case of Nikoghosyan Theorem 1 (under standard Lean axioms)**:
if `G` is `1`-vertex-connected with `1 ≤ G.minDegree` and `(n + 2) / 2 + 1 - 2 ≤ δ`, then every
longest extended cycle `C` is Hamiltonian and `G - C` has extended circumference `0`. -/
theorem ExtCycle.IsLongest.extCircumference_delete_eq_zero_of_isVertexConnected_one
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) (hconn : G.IsVertexConnected 1)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((1 : ℝ) + 1) + (1 : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference = 0 := by
  classical
  have hcard_le : Fintype.card V ≤ 2 * G.minDegree := by
    have hδ' : ((Fintype.card V : ℝ) + 2) / (((1 : ℕ) : ℝ) + 1) + ((1 : ℕ) : ℝ) - 2 ≤
        (G.minDegree : ℝ) := by simpa using hδ
    have hmul := (minDegree_add_two_div_le_iff hδ1).mp hδ'
    omega
  have hcard2 : 2 ≤ Fintype.card V := by
    have h := hconn.add_one_le_natCard
    rw [Nat.card_eq_fintype_card] at h
    exact h
  have hC_ord : C.order = Fintype.card V := by
    rw [C.isLongest_iff.mp hC]
    refine le_antisymm ?_ ?_
    · simpa [Nat.card_eq_fintype_card] using G.extCircumference_le_natCard
    · rcases eq_or_lt_of_le hcard2 with h2 | h3
      · rw [← h2]
        exact h2 ▸ (by omega : 2 ≤ G.minDegree + 1).trans
          (G.minDegree_add_one_le_extCircumference_of_one_le hδ1)
      · have hdirac : ∀ v : V, Fintype.card V ≤ 2 * G.degree v := fun v ↦
          hcard_le.trans (Nat.mul_le_mul_left 2 (G.minDegree_le_degree v))
        have hHam : G.IsHamiltonian := isHamiltonian_of_dirac h3 hdirac
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v₀⟩ := hnt.to_nonempty
        obtain ⟨p, hp⟩ := hHam.exists_isHamiltonianCycle v₀
        have hcyc : G.HasExtCycleOfLength (Fintype.card V) :=
          (G.hasExtCycleOfLength_iff _).mpr ⟨.cycle p hp.isCycle,
            by rw [ExtCycle.order_cycle, hp.length_eq]⟩
        exact hcyc.le_extCircumference
  have hHamC : C.IsHamiltonian := by
    rw [ExtCycle.isHamiltonian_iff]
    have hsub : C.verts ⊆ Set.univ := Set.subset_univ _
    have hncard : (Set.univ : Set V).ncard ≤ C.verts.ncard := by
      rw [← C.order_eq_ncard_verts, hC_ord, Set.ncard_univ, Nat.card_eq_fintype_card]
    exact Set.eq_of_subset_of_ncard_le hsub hncard (Set.toFinite _)
  exact C.isHamiltonian_iff_extCircumference_delete_eq_zero.mp hHamC

/-- **Unconditional `λ = 1` base case of Nikoghosyan Theorem 2 (under standard Lean axioms)**:
every longest extended cycle in a finite simple graph with `1 ≤ G.minDegree` satisfies
`1 * (G.minDegree - 1 + 2) ≤ C.order`. -/
theorem ExtCycle.IsLongest.minDegree_add_one_le_order_of_one
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ1 : 1 ≤ G.minDegree) {C : G.ExtCycle} (hC : C.IsLongest) :
    1 * (G.minDegree - 1 + 2) ≤ C.order := by
  have hord : C.order = G.extCircumference := C.isLongest_iff.mp hC
  have hdirac := G.minDegree_add_one_le_extCircumference_of_one_le hδ1
  omega

end BaseCases

/-! ### 3. Sharpness counterexamples (under standard Lean axioms) -/

section SharpnessWitnesses

/-- Two copies of `K_4` sharing the single cut-vertex `3` on `Fin 7`. -/
private def twoK4SharingVertexGraph : SimpleGraph (Fin 7) where
  Adj u v := u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun a ↦ ⟨a.2, a.1⟩) (fun a ↦ ⟨a.2, a.1⟩)⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelTwoK4SharingVertex :
    DecidableRel twoK4SharingVertexGraph.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val ≤ 3 ∧ v.val ≤ 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

private lemma twoK4_walk_mem_three {a b : Fin 7} (w : twoK4SharingVertexGraph.Walk a b)
    (ha : a.val < 3) (hb : 3 < b.val) : (3 : Fin 7) ∈ w.support := by
  induction w with
  | nil => omega
  | @cons x y _ hxy w' ih =>
    have hxy' : x ≠ y ∧ ((x.val ≤ 3 ∧ y.val ≤ 3) ∨ (3 ≤ x.val ∧ 3 ≤ y.val)) := hxy
    by_cases hy3 : y = 3
    · subst hy3; exact List.mem_cons_of_mem _ w'.start_mem_support
    · have hy : y.val < 3 := by
        have hne_val : y.val ≠ 3 := fun h ↦ hy3 (Fin.ext h)
        omega
      exact List.mem_cons_of_mem _ (ih hy hb)

private lemma twoK4_cycle_not_both_sides {u : Fin 7} {c : twoK4SharingVertexGraph.Walk u u}
    (hc : c.IsCycle) :
    (∀ x ∈ c.support, x.val ≤ 3) ∨ (∀ x ∈ c.support, 3 ≤ x.val) := by
  by_contra h
  push Not at h
  obtain ⟨⟨a, ha_mem, ha⟩, ⟨b, hb_mem, hb⟩⟩ := h
  have ha0 : 3 < a.val := ha
  have hb0 : b.val < 3 := hb
  have hconn2 := hc.isVertexConnected_two_toSubgraph
  have hs_lt : ({x : c.toSubgraph.verts | x.1 = 3} : Set c.toSubgraph.verts).encard < 2 := by
    have hsub : ({x : c.toSubgraph.verts | x.1 = 3} : Set c.toSubgraph.verts).Subsingleton :=
      fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
    exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
  have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
  have hb3 : b ≠ 3 := fun h3 ↦ by subst h3; omega
  have ha3 : a ≠ 3 := fun h3 ↦ by subst h3; omega
  have hreach := hpre ⟨⟨b, c.mem_verts_toSubgraph.mpr hb_mem⟩, by simp [hb3]⟩
    ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha3]⟩
  obtain ⟨p⟩ := hreach
  let q : twoK4SharingVertexGraph.Walk b a :=
    (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
  have h3_mem : (3 : Fin 7) ∈ q.support := twoK4_walk_mem_three q hb0 ha0
  change (3 : Fin 7) ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at h3_mem
  rw [Walk.support_map, Walk.support_map, List.mem_map] at h3_mem
  obtain ⟨y, hy, hy3⟩ := h3_mem
  rw [List.mem_map] at hy
  obtain ⟨z, _, rfl⟩ := hy
  exact z.2 hy3

private lemma twoK4_isVertexConnected_one : twoK4SharingVertexGraph.IsVertexConnected 1 := by
  rw [isVertexConnected_one]
  refine ⟨?_, inferInstance⟩
  refine (connected_iff _).mpr ⟨fun u v ↦ ?_, ⟨0⟩⟩
  have hreach3 : ∀ x : Fin 7, twoK4SharingVertexGraph.Reachable x 3 := fun x ↦ by
    by_cases hx : x = 3
    · subst hx; exact .refl 3
    · have hadj : twoK4SharingVertexGraph.Adj x 3 := ⟨hx, by omega⟩
      exact hadj.reachable
  exact (hreach3 u).trans (hreach3 v).symm

private lemma twoK4_minDegree_eq : twoK4SharingVertexGraph.minDegree = 3 := by
  have hle : 3 ≤ twoK4SharingVertexGraph.minDegree := by decide
  have hdeg0 : twoK4SharingVertexGraph.degree 0 = 3 := by decide
  exact le_antisymm (hdeg0 ▸ twoK4SharingVertexGraph.minDegree_le_degree 0) hle

private lemma twoK4_cycle_left_four :
    twoK4SharingVertexGraph.HasExtCycleOfLength 4 := by
  rw [twoK4SharingVertexGraph.hasExtCycleOfLength_iff]
  let cyc : twoK4SharingVertexGraph.Walk 0 0 :=
    Walk.cons (v := (1 : Fin 7)) (by decide)
      (Walk.cons (v := (2 : Fin 7)) (by decide)
        (Walk.cons (v := (3 : Fin 7)) (by decide)
          (Walk.cons (v := (0 : Fin 7)) (by decide) .nil)))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  exact ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩

private lemma twoK4_longest_verts_side (C : twoK4SharingVertexGraph.ExtCycle)
    (hC : C.IsLongest) :
    (∀ x ∈ C.verts, x.val ≤ 3) ∨ (∀ x ∈ C.verts, 3 ≤ x.val) := by
  have h4 : 4 ≤ C.order :=
    (C.isLongest_iff.mp hC) ▸ twoK4_cycle_left_four.le_extCircumference
  cases C with
  | vertex _ => simp at h4
  | edge _ => simp at h4
  | cycle p hp =>
    simpa [ExtCycle.verts_cycle, Walk.mem_verts_toSubgraph] using twoK4_cycle_not_both_sides hp

private lemma twoK4_delete_extCircumference_ge_three
    {C : twoK4SharingVertexGraph.ExtCycle} (hC : C.IsLongest) :
    3 ≤ (twoK4SharingVertexGraph.induce C.vertsᶜ).extCircumference := by
  rcases twoK4_longest_verts_side C hC with hleft | hright
  · have h4 : (4 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 4 h; omega
    have h5 : (5 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 5 h; omega
    have h6 : (6 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hleft 6 h; omega
    have a45 : twoK4SharingVertexGraph.Adj 4 5 := by decide
    have a56 : twoK4SharingVertexGraph.Adj 5 6 := by decide
    have a64 : twoK4SharingVertexGraph.Adj 6 4 := by decide
    let h45 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨4, h4⟩ ⟨5, h5⟩ := induce_adj.mpr a45
    let h56 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨5, h5⟩ ⟨6, h6⟩ := induce_adj.mpr a56
    let h64 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨6, h6⟩ ⟨4, h4⟩ := induce_adj.mpr a64
    let q : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨5, h5⟩ ⟨4, h4⟩ :=
      Walk.cons h56 (Walk.cons h64 .nil)
    let cyc : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨4, h4⟩ ⟨4, h4⟩ :=
      Walk.cons h45 q
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨by simp [q, Walk.isPath_def], ?_⟩
      simp [q]
    have hex : (twoK4SharingVertexGraph.induce C.vertsᶜ).HasExtCycleOfLength 3 :=
      ((twoK4SharingVertexGraph.induce C.vertsᶜ).hasExtCycleOfLength_iff 3).mpr
        ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩
    exact hex.le_extCircumference
  · have h0 : (0 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 0 h; omega
    have h1 : (1 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 1 h; omega
    have h2 : (2 : Fin 7) ∈ C.vertsᶜ := fun h ↦ by have := hright 2 h; omega
    have a01 : twoK4SharingVertexGraph.Adj 0 1 := by decide
    have a12 : twoK4SharingVertexGraph.Adj 1 2 := by decide
    have a20 : twoK4SharingVertexGraph.Adj 2 0 := by decide
    let h01 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨0, h0⟩ ⟨1, h1⟩ := induce_adj.mpr a01
    let h12 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨1, h1⟩ ⟨2, h2⟩ := induce_adj.mpr a12
    let h20 : (twoK4SharingVertexGraph.induce C.vertsᶜ).Adj ⟨2, h2⟩ ⟨0, h0⟩ := induce_adj.mpr a20
    let q : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨1, h1⟩ ⟨0, h0⟩ :=
      Walk.cons h12 (Walk.cons h20 .nil)
    let cyc : (twoK4SharingVertexGraph.induce C.vertsᶜ).Walk ⟨0, h0⟩ ⟨0, h0⟩ :=
      Walk.cons h01 q
    have hcyc : cyc.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨by simp [q, Walk.isPath_def], ?_⟩
      simp [q]
    have hex : (twoK4SharingVertexGraph.induce C.vertsᶜ).HasExtCycleOfLength 3 :=
      ((twoK4SharingVertexGraph.induce C.vertsᶜ).hasExtCycleOfLength_iff 3).mpr
        ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩
    exact hex.le_extCircumference

/-- **Sharpness of `2`-vertex-connectivity in Nikoghosyan Theorem 1 (under standard Lean axioms)**:
weakening `G.IsVertexConnected 2` to `G.IsVertexConnected 1` at `λ = 2` allows a counterexample on
`Fin 7` satisfying `2 ≤ δ` and `(n + 2) / 3 + 2 - 2 ≤ δ`. -/
theorem not_forall_extCircumference_delete_le_without_two_connected :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 1 →
        ((Fintype.card V : ℝ) + 2) / ((2 : ℝ) + 1) + (2 : ℝ) - 2 ≤ (G.minDegree : ℝ) →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ 2 - 1 := by
  intro h
  obtain ⟨C, hC⟩ := twoK4SharingVertexGraph.exists_extCycle_isLongest
  have h3 := twoK4_delete_extCircumference_ge_three hC
  have hle := h twoK4SharingVertexGraph (by rw [twoK4_minDegree_eq]; omega)
    twoK4_isVertexConnected_one (by rw [twoK4_minDegree_eq, Fintype.card_fin]; norm_num) C hC
  omega

/-- **Sharpness of `2`-vertex-connectivity in Nikoghosyan Theorem 2 (under standard Lean axioms)**:
weakening `G.IsVertexConnected 2` to `G.IsVertexConnected 1` at `λ = 2` allows a `Fin 7`
counterexample with `c_bar ≥ 1` and `C.order < 2 * δ`. -/
theorem not_forall_reverse_bound_without_two_connected :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 1 →
        ∀ C : G.ExtCycle, C.IsLongest →
        2 - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
        2 * (G.minDegree - 2 + 2) ≤ C.order := by
  intro h
  obtain ⟨C, hC⟩ := twoK4SharingVertexGraph.exists_extCycle_isLongest
  have h3 := twoK4_delete_extCircumference_ge_three hC
  have hord_le : C.order ≤ 4 := by
    rw [C.order_eq_ncard_verts]
    rcases twoK4_longest_verts_side C hC with hleft | hright
    · have hsub : C.verts ⊆ ({0, 1, 2, 3} : Finset (Fin 7)) := fun x hx ↦ by
        have := hleft x hx
        fin_cases x <;> simp_all
      exact (Set.ncard_le_ncard hsub).trans (by simp)
    · have hsub : C.verts ⊆ ({3, 4, 5, 6} : Finset (Fin 7)) := fun x hx ↦ by
        have := hright x hx
        fin_cases x <;> simp_all
      exact (Set.ncard_le_ncard hsub).trans (by simp)
  have hbound := h twoK4SharingVertexGraph (by rw [twoK4_minDegree_eq]; omega)
    twoK4_isVertexConnected_one C hC (by omega)
  rw [twoK4_minDegree_eq] at hbound
  omega

/-- Universal `K_2 = {0, 1}` joined to three disjoint edges `{2, 3}`, `{4, 5}`, `{6, 7}` on
`Fin 8`: `2`-vertex-connected with `δ = 3 < (8 + 2) / 3` and longest cycle order `6`. -/
private def pairThreeEdgesGraph : SimpleGraph (Fin 8) where
  Adj u v := u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)
  symm.symm _ _ h := ⟨h.1.symm, by rcases h.2 with h1 | h2 | h3 <;> tauto⟩
  loopless.irrefl _ h := h.1 rfl

private instance instDecidableRelPairThreeEdges : DecidableRel pairThreeEdgesGraph.Adj :=
  fun u v ↦ inferInstanceAs
    (Decidable (u ≠ v ∧ (u.val < 2 ∨ v.val < 2 ∨ u.val / 2 = v.val / 2)))

private lemma pairThreeEdges_isVertexConnected_two :
    pairThreeEdgesGraph.IsVertexConnected 2 := by
  rw [isVertexConnected_iff]
  refine ⟨?_, fun {s} hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  · have hsub : s.Subsingleton := Set.encard_le_one_iff_subsingleton.mp (ENat.lt_two_iff.mp hs)
    have ⟨hub, hhub_lt, hhub_not⟩ : ∃ u : Fin 8, u.val < 2 ∧ u ∉ s := by
      by_cases h0 : (0 : Fin 8) ∉ s
      · exact ⟨0, by decide, h0⟩
      · push Not at h0
        refine ⟨1, by decide, fun h1 ↦ ?_⟩
        exact absurd (hsub h0 h1) (by decide)
    have hreach : ∀ (x : ↑(sᶜ : Set (Fin 8))),
        (pairThreeEdgesGraph.induce sᶜ).Reachable x ⟨hub, hhub_not⟩ := by
      rintro ⟨x, hx⟩
      by_cases hxh : x = hub
      · subst hxh; exact .refl _
      · have hadj : (pairThreeEdgesGraph.induce sᶜ).Adj ⟨x, hx⟩ ⟨hub, hhub_not⟩ :=
          induce_adj.mpr ⟨hxh, Or.inr (Or.inl hhub_lt)⟩
        exact hadj.reachable
    exact fun x y ↦ (hreach x).trans (hreach y).symm

private lemma pairThreeEdges_minDegree_eq : pairThreeEdgesGraph.minDegree = 3 := by
  have hle : 3 ≤ pairThreeEdgesGraph.minDegree := by decide
  have hdeg2 : pairThreeEdgesGraph.degree 2 = 3 := by decide
  exact le_antisymm (hdeg2 ▸ pairThreeEdgesGraph.minDegree_le_degree 2) hle

private lemma pairThreeEdges_walk_div_two_eq {a b : Fin 8} (w : pairThreeEdgesGraph.Walk a b)
    (hw : ∀ z ∈ w.support, 2 ≤ z.val) :
    ∀ z ∈ w.support, z.val / 2 = a.val / 2 := by
  induction w with
  | nil =>
    intro z hz
    rw [Walk.support_nil, List.mem_singleton] at hz
    subst hz
    rfl
  | @cons x y _ hxy w' ih =>
    have hx2 : 2 ≤ x.val := hw x List.mem_cons_self
    have hy2 : 2 ≤ y.val := hw y (List.mem_cons_of_mem _ w'.start_mem_support)
    have hxy_div : x.val / 2 = y.val / 2 := by
      rcases hxy.2 with hx1 | hy1 | hdiv
      · omega
      · omega
      · exact hdiv
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · rfl
    · exact (ih (fun u hu ↦ hw u (List.mem_cons_of_mem _ hu)) z hz').trans hxy_div.symm

private lemma pairThreeEdges_cycle_blocks {u : Fin 8} {c : pairThreeEdgesGraph.Walk u u}
    (hc : c.IsCycle) :
    ∃ k₁ k₂ : ℕ, ∀ z ∈ c.support, 2 ≤ z.val → z.val / 2 = k₁ ∨ z.val / 2 = k₂ := by
  by_cases h0 : (0 : Fin 8) ∈ c.support
  · by_cases h1 : (1 : Fin 8) ∈ c.support
    · let c0 := c.rotate 0 h0
      have hc0 : c0.IsCycle := hc.rotate h0
      have h1_c0 : (1 : Fin 8) ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr h1
      have h1_tail : (1 : Fin 8) ∈ c0.tail.support := by
        have hsupp : c0.support = 0 :: c0.tail.support :=
          (c0.cons_support_tail hc0.not_nil).symm
        rw [hsupp, List.mem_cons] at h1_c0
        exact h1_c0.resolve_left (by decide)
      let p := c0.tail.takeUntil 1 h1_tail
      let q := c0.tail.dropUntil 1 h1_tail
      have hpq : p.append q = c0.tail := c0.tail.take_spec h1_tail
      have htail_path : c0.tail.IsPath := hc0.isPath_tail
      have hp_path : p.IsPath := htail_path.takeUntil h1_tail
      have hq_path : q.IsPath := htail_path.dropUntil h1_tail
      have hp_no0 : (0 : Fin 8) ∉ p.support := by
        intro h0p
        have hnd := htail_path.support_nodup
        have hsupp_pq : c0.tail.support = p.support ++ q.support.tail := by
          rw [← hpq, Walk.support_append]
        have h0q : (0 : Fin 8) ∈ q.support.tail := by
          have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
            by_contra hlen
            have hq0 : q.length = 0 := by omega
            have heq := Walk.eq_of_length_eq_zero hq0
            exact absurd heq (by decide))
          exact q.end_mem_tail_support hq_nn
        rw [hsupp_pq, List.nodup_append'] at hnd
        exact hnd.2.2 h0p h0q
      have hp_block : ∃ k₁ : ℕ, ∀ z ∈ p.support, 2 ≤ z.val → z.val / 2 = k₁ := by
        by_cases hlen : p.length = 0
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hnil : p.Nil := Walk.length_eq_zero_iff.mp hlen
          have hsupp0 : p.support = [c0.snd] := Walk.nil_iff_support_eq.mp hnil
          have hc0_eq : c0.snd = 1 := Walk.eq_of_length_eq_zero hlen
          rw [hsupp0, hc0_eq, List.mem_singleton] at hz
          subst hz
          omega
        · have hp_nn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
          let p' := p.dropLast
          have hp'_supp : ∀ z ∈ p'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_p : z ∈ p.support := by
              rw [← p.support_dropLast_concat hp_nn]
              exact List.mem_append_left _ hz
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ hp_no0 (h ▸ hz_p))
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hp_path.support_nodup
              rw [← p.support_dropLast_concat hp_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨c0.snd.val / 2, fun z hz hz2 ↦ ?_⟩
          have hsupp : p.support = p'.support ++ [1] := (p.support_dropLast_concat hp_nn).symm
          rw [hsupp, List.mem_append, List.mem_singleton] at hz
          rcases hz with hz' | rfl
          · exact pairThreeEdges_walk_div_two_eq p' hp'_supp z hz'
          · omega
      have hq_block : ∃ k₂ : ℕ, ∀ z ∈ q.support, 2 ≤ z.val → z.val / 2 = k₂ := by
        have hq_nn : ¬ q.Nil := Walk.not_nil_iff_lt_length.mpr (by
          by_contra hlen
          have hq0 : q.length = 0 := by omega
          exact absurd (Walk.eq_of_length_eq_zero hq0) (by decide))
        by_cases hlen1 : q.length ≤ 1
        · refine ⟨0, fun z hz hz2 ↦ ?_⟩
          have hqt_len : q.tail.length = 0 := by rw [Walk.length_tail]; omega
          have hqt_nil : q.tail.Nil := Walk.length_eq_zero_iff.mp hqt_len
          have hq_snd : q.snd = 0 := Walk.eq_of_length_eq_zero hqt_len
          have h10 : q.support = [1, 0] := by
            rw [← q.cons_support_tail hq_nn, Walk.nil_iff_support_eq.mp hqt_nil, hq_snd]
          rw [h10, List.mem_cons, List.mem_singleton] at hz
          rcases hz with rfl | rfl <;> omega
        · have hqt_nn : ¬ q.tail.Nil := by
            rw [Walk.not_nil_iff_lt_length, Walk.length_tail]; omega
          let q' := q.tail.dropLast
          have hq'_supp : ∀ z ∈ q'.support, 2 ≤ z.val := fun z hz ↦ by
            have hz_qt : z ∈ q.tail.support := by
              rw [← q.tail.support_dropLast_concat hqt_nn]
              exact List.mem_append_left _ hz
            have hz1 : z.val ≠ 1 := Fin.val_ne_of_ne (fun h : z = 1 ↦ by
              have hnd := hq_path.support_nodup
              rw [← q.cons_support_tail hq_nn, List.nodup_cons] at hnd
              exact hnd.1 (h ▸ hz_qt))
            have hz0 : z.val ≠ 0 := Fin.val_ne_of_ne (fun h : z = 0 ↦ by
              have hnd := hq_path.tail.support_nodup
              rw [← q.tail.support_dropLast_concat hqt_nn, List.nodup_append'] at hnd
              exact hnd.2.2 hz (by simp [h]))
            omega
          refine ⟨q.snd.val / 2, fun z hz hz2 ↦ ?_⟩
          have hsupp : q.support = 1 :: (q'.support ++ [0]) := by
            rw [← q.cons_support_tail hq_nn, ← q.tail.support_dropLast_concat hqt_nn]
          rw [hsupp, List.mem_cons, List.mem_append, List.mem_singleton] at hz
          rcases hz with rfl | hz' | rfl
          · omega
          · exact pairThreeEdges_walk_div_two_eq q' hq'_supp z hz'
          · omega
      obtain ⟨k₁, hk₁⟩ := hp_block
      obtain ⟨k₂, hk₂⟩ := hq_block
      refine ⟨k₁, k₂, fun z hz hz2 ↦ ?_⟩
      have hzc0 : z ∈ c0.support := (c.mem_support_rotate_iff 0 h0).mpr hz
      have hsupp : c0.support = 0 :: c0.tail.support :=
        (c0.cons_support_tail hc0.not_nil).symm
      rw [hsupp, List.mem_cons] at hzc0
      rcases hzc0 with rfl | hz_tail
      · omega
      · rw [← hpq, Walk.support_append, List.mem_append] at hz_tail
        rcases hz_tail with hzp | hzq
        · exact .inl (hk₁ z hzp hz2)
        · exact .inr (hk₂ z (List.mem_of_mem_tail hzq) hz2)
    · have hconn2 := hc.isVertexConnected_two_toSubgraph
      have hs_lt : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).encard < 2 := by
        have hsub : ({x : c.toSubgraph.verts | x.1 = 0} : Set c.toSubgraph.verts).Subsingleton :=
          fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
        exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
      have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
      by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
      · obtain ⟨a, ha_mem, ha2⟩ := hne
        refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
        have hza : z ≠ 0 := by intro h; subst h; omega
        have ha0 : a ≠ 0 := by intro h; subst h; omega
        obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hza]⟩
          ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha0]⟩
        let q : pairThreeEdgesGraph.Walk z a :=
          (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
        have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
          change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
          rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
          obtain ⟨y, hy, rfl⟩ := hw
          rw [List.mem_map] at hy
          obtain ⟨x, _, rfl⟩ := hy
          have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
          have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne x.2
          have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne (fun h1' : x.1.1 = 1 ↦ h1 (h1' ▸ hw_c))
          change 2 ≤ x.1.1.val
          omega
        exact (pairThreeEdges_walk_div_two_eq q hq2 a q.end_mem_support).symm
      · push Not at hne
        exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩
  · have hconn2 := hc.isVertexConnected_two_toSubgraph
    have hs_lt : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).encard < 2 := by
      have hsub : ({x : c.toSubgraph.verts | x.1 = 1} : Set c.toSubgraph.verts).Subsingleton :=
        fun _ hx _ hy ↦ Subtype.ext (hx.trans hy.symm)
      exact (Set.encard_le_one_iff_subsingleton.mpr hsub).trans_lt (by norm_num)
    have hpre := (isVertexConnected_iff.mp hconn2).2 hs_lt
    by_cases hne : ∃ a ∈ c.support, 2 ≤ a.val
    · obtain ⟨a, ha_mem, ha2⟩ := hne
      refine ⟨a.val / 2, a.val / 2, fun z hz hz2 ↦ .inl ?_⟩
      have hz1 : z ≠ 1 := by intro h; subst h; omega
      have ha1 : a ≠ 1 := by intro h; subst h; omega
      obtain ⟨p⟩ := hpre ⟨⟨z, c.mem_verts_toSubgraph.mpr hz⟩, by simp [hz1]⟩
        ⟨⟨a, c.mem_verts_toSubgraph.mpr ha_mem⟩, by simp [ha1]⟩
      let q : pairThreeEdgesGraph.Walk z a :=
        (p.map (Embedding.induce _).toHom).map c.toSubgraph.hom
      have hq2 : ∀ w ∈ q.support, 2 ≤ w.val := fun w hw ↦ by
        change w ∈ ((p.map (Embedding.induce _).toHom).map c.toSubgraph.hom).support at hw
        rw [Walk.support_map, Walk.support_map, List.mem_map] at hw
        obtain ⟨y, hy, rfl⟩ := hw
        rw [List.mem_map] at hy
        obtain ⟨x, _, rfl⟩ := hy
        have hw_c : x.1.1 ∈ c.support := c.mem_verts_toSubgraph.mp x.1.2
        have hw1 : x.1.1.val ≠ 1 := Fin.val_ne_of_ne x.2
        have hw0 : x.1.1.val ≠ 0 := Fin.val_ne_of_ne (fun h0' : x.1.1 = 0 ↦ h0 (h0' ▸ hw_c))
        change 2 ≤ x.1.1.val
        omega
      exact (pairThreeEdges_walk_div_two_eq q hq2 a q.end_mem_support).symm
    · push Not at hne
      exact ⟨0, 0, fun z hz hz2 ↦ absurd (hne z hz) (by omega)⟩

private lemma pairThreeEdges_cycle_six : pairThreeEdgesGraph.HasExtCycleOfLength 6 := by
  rw [pairThreeEdgesGraph.hasExtCycleOfLength_iff]
  let cyc : pairThreeEdgesGraph.Walk 0 0 :=
    Walk.cons (v := (2 : Fin 8)) (by decide)
      (Walk.cons (v := (3 : Fin 8)) (by decide)
        (Walk.cons (v := (1 : Fin 8)) (by decide)
          (Walk.cons (v := (4 : Fin 8)) (by decide)
            (Walk.cons (v := (5 : Fin 8)) (by decide)
              (Walk.cons (v := (0 : Fin 8)) (by decide) .nil)))))
  have hcyc : cyc.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    exact ⟨by simp [Walk.isPath_def], by decide⟩
  exact ⟨.cycle cyc hcyc, by rw [ExtCycle.order_cycle]; rfl⟩

private lemma pairThreeEdges_delete_extCircumference_ge_two
    {C : pairThreeEdgesGraph.ExtCycle} (hC : C.IsLongest) :
    2 ≤ (pairThreeEdgesGraph.induce C.vertsᶜ).extCircumference := by
  have h6 : 6 ≤ C.order :=
    (C.isLongest_iff.mp hC) ▸ pairThreeEdges_cycle_six.le_extCircumference
  cases C with
  | vertex _ => simp at h6
  | edge _ => simp at h6
  | cycle p hp =>
    obtain ⟨k₁, k₂, hk⟩ := pairThreeEdges_cycle_blocks hp
    have hex : ∃ m : ℕ, m ∈ ({1, 2, 3} : Finset ℕ) ∧ m ≠ k₁ ∧ m ≠ k₂ := by
      by_contra! hnone
      have hsub : ({1, 2, 3} : Finset ℕ) ⊆ {k₁, k₂} := fun m hm ↦ by
        rcases eq_or_ne m k₁ with rfl | hne1
        · simp
        · simp [hnone m hm hne1]
      have hcard := Finset.card_le_card hsub
      have hcard1 : ({1, 2, 3} : Finset ℕ).card = 3 := by decide
      have hcard2 : ({k₁, k₂} : Finset ℕ).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨m, hm, hm1, hm2⟩ := hex
    have hm_bounds : 2 * m < 8 ∧ 2 * m + 1 < 8 ∧ 2 ≤ 2 * m := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> omega
    let x : Fin 8 := ⟨2 * m, hm_bounds.1⟩
    let y : Fin 8 := ⟨2 * m + 1, hm_bounds.2.1⟩
    have hx_not : x ∉ (ExtCycle.cycle p hp).verts := fun hx ↦ by
      rw [ExtCycle.verts_cycle, p.mem_verts_toSubgraph] at hx
      have hdiv := hk x hx hm_bounds.2.2
      have hxm : x.val / 2 = m := by dsimp [x]; omega
      omega
    have hy_not : y ∉ (ExtCycle.cycle p hp).verts := fun hy ↦ by
      rw [ExtCycle.verts_cycle, p.mem_verts_toSubgraph] at hy
      have hdiv := hk y hy (by dsimp [y]; omega)
      have hym : y.val / 2 = m := by dsimp [y]; omega
      omega
    have hadj : (pairThreeEdgesGraph.induce (ExtCycle.cycle p hp).vertsᶜ).Adj
        ⟨x, hx_not⟩ ⟨y, hy_not⟩ := by
      refine ⟨fun heq ↦ ?_, Or.inr (Or.inr ?_)⟩
      · have hval := congrArg Fin.val heq
        dsimp [x, y] at hval
        omega
      · dsimp [x, y]; omega
    exact HasExtCycleOfLength.le_extCircumference
      (((pairThreeEdgesGraph.induce (ExtCycle.cycle p hp).vertsᶜ).hasExtCycleOfLength_iff 2).mpr
        ⟨.edge hadj, by simp⟩)

/-- **Sharpness of the minimum-degree inequality in Nikoghosyan Theorem 1 (under standard Lean
axioms)**: dropping `(n + 2) / (λ + 1) + λ - 2 ≤ δ` at `λ = 2` allows a `2`-vertex-connected
counterexample on `Fin 8` with `δ = 3 < 10 / 3` and `c_bar ≥ 2 > 1`. -/
theorem not_forall_extCircumference_delete_le_without_minDegree_bound :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        2 ≤ G.minDegree → G.IsVertexConnected 2 →
        ∀ C : G.ExtCycle, C.IsLongest → (G.induce C.vertsᶜ).extCircumference ≤ 2 - 1 := by
  intro h
  obtain ⟨C, hC⟩ := pairThreeEdgesGraph.exists_extCycle_isLongest
  have h2 := pairThreeEdges_delete_extCircumference_ge_two hC
  have hle := h pairThreeEdgesGraph (by rw [pairThreeEdges_minDegree_eq]; omega)
    pairThreeEdges_isVertexConnected_two C hC
  omega

/-- **Sharpness of `c_bar ≥ λ - 1` in Nikoghosyan Theorem 2 (under standard Lean axioms)**:
dropping `λ - 1 ≤ extCircumference (G - C)` allows `completeGraph (Fin 4)` at `λ = 3` (`κ = 3`,
`δ = 3`, `C.order = 4 < 6`). -/
theorem not_forall_reverse_bound_without_cbar_bound :
    ¬ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
        3 ≤ G.minDegree → G.IsVertexConnected 3 →
        ∀ C : G.ExtCycle, C.IsLongest →
        3 * (G.minDegree - 3 + 2) ≤ C.order := by
  intro h
  let G := completeGraph (Fin 4)
  obtain ⟨C, hC⟩ := G.exists_extCycle_isLongest
  have hconn : G.IsVertexConnected 3 := by
    rw [isVertexConnected_top_iff, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    norm_num
  have hδ : G.minDegree = 3 := by
    have hle : 3 ≤ G.minDegree := by decide
    have hdeg0 : G.degree 0 = 3 := by decide
    exact le_antisymm (hdeg0 ▸ G.minDegree_le_degree 0) hle
  have hord : C.order ≤ 4 := by
    rw [C.isLongest_iff.mp hC]
    simpa [Nat.card_eq_fintype_card] using G.extCircumference_le_natCard
  have hbound := h G (by omega) hconn C hC
  omega

end SharpnessWitnesses

/-! ### 4. Unconditional regimes of Nikoghosyan's Theorem 2 (under standard Lean axioms) -/

section UnconditionalRegimes

universe u

/-- **Claim-II quadratic regime of Nikoghosyan's Theorem 2 (under standard Lean axioms)**:
if `1 ≤ lam ≤ G.minDegree` and `t = (G.induce C.vertsᶜ).extCircumference` lies in
`[lam - 1, G.minDegree - lam + 1]`, then `lam * (G.minDegree - lam + 2) ≤ C.order` with no
connectivity hypothesis. -/
theorem ExtCycle.IsLongest.mul_le_order_of_extCircumference_le_sub
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference)
    (ht_le : (G.induce C.vertsᶜ).extCircumference ≤ G.minDegree - lam + 1) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  by_cases h1 : lam = 1
  · subst h1
    exact ExtCycle.IsLongest.minDegree_add_one_le_order_of_one hlam_le hC
  · set t := (G.induce C.vertsᶜ).extCircumference
    set δ := G.minDegree
    have hclaim2 : (t + 1) * (δ - t + 1) ≤ C.order :=
      ExtCycle.IsLongest.component_circumference_bound hC (by omega) (by omega)
    have hquad : lam * (δ - lam + 2) ≤ (t + 1) * (δ - t + 1) := by
      have h1z : ((δ - lam + 2 : ℕ) : ℤ) = (δ : ℤ) - lam + 2 := by omega
      have h2z : ((δ - t + 1 : ℕ) : ℤ) = (δ : ℤ) - t + 1 := by omega
      have hz : (lam : ℤ) * ((δ - lam + 2 : ℕ) : ℤ) ≤
          ((t + 1 : ℕ) : ℤ) * ((δ - t + 1 : ℕ) : ℤ) := by
        rw [h1z, h2z]
        push_cast
        have ht1 : (lam : ℤ) - 1 ≤ (t : ℤ) := by omega
        have ht2 : (t : ℤ) ≤ (δ : ℤ) - lam + 1 := by omega
        nlinarith
      exact_mod_cast hz
    exact hquad.trans hclaim2

/-- **Unconditional `λ = 2` case of Nikoghosyan's Theorem 2 (under standard Lean axioms)**:
in a `2`-vertex-connected finite simple graph with `2 ≤ G.minDegree`, any non-Hamiltonian longest
extended cycle `C` (`1 ≤ (G.induce C.vertsᶜ).extCircumference`) satisfies
`2 * G.minDegree ≤ C.order`, via Dirac's long-cycle theorem. -/
theorem ExtCycle.IsLongest.mul_le_order_of_isVertexConnected_two
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hδ2 : 2 ≤ G.minDegree) (hconn : G.IsVertexConnected 2)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    2 * G.minDegree ≤ C.order := by
  classical
  obtain ⟨w, c, hc, hmin⟩ :=
    SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two hconn hδ2
      (fun v ↦ G.minDegree_le_degree v)
  have hc_le : c.length ≤ C.order := by
    have hle := (ExtCycle.isLongest_iff_forall_le C).mp hC (ExtCycle.cycle c hc)
    simpa using hle
  have hC_lt : C.order < Fintype.card V := by
    have hne : Nonempty ↥(C.vertsᶜ : Set V) := by
      by_contra hne
      have : IsEmpty ↥(C.vertsᶜ : Set V) := not_nonempty_iff.mp hne
      have h0 : (G.induce C.vertsᶜ).extCircumference = 0 :=
        (extCircumference_eq_zero_iff (G.induce C.vertsᶜ)).mpr this
      omega
    have hS_pos : 0 < Fintype.card ↥(C.vertsᶜ : Set V) := Fintype.card_pos_iff.mpr hne
    have hS_eq : Fintype.card ↥(C.vertsᶜ : Set V) = Fintype.card V - Fintype.card ↥C.verts :=
      Fintype.card_subtype_compl (fun x : V ↦ x ∈ C.verts)
    have hC_card : C.order = Fintype.card ↥C.verts := by
      rw [C.order_eq_ncard_verts, Set.ncard_eq_toFinset_card']
      exact (Fintype.card_of_subtype C.verts.toFinset (fun _ ↦ Set.mem_toFinset)).symm
    have hle_n : Fintype.card ↥C.verts ≤ Fintype.card V := Fintype.card_subtype_le _
    omega
  omega

/-- Stripping the last edge from a nonempty simple path `P : G.Walk a b` gives an adjacent
predecessor `u` of `b` and a subpath `Q : G.Walk a u` avoiding `b` whose support is a subset of
`P.support`. -/
private lemma exists_prefix_adj_end_of_isPath {V : Type u} {G : SimpleGraph V}
    {a b : V} (P : G.Walk a b) (hP : P.IsPath) (hab : a ≠ b) :
    ∃ (u : V), G.Adj u b ∧ ∃ (Q : G.Walk a u),
      Q.IsPath ∧ b ∉ Q.support ∧ (∀ z ∈ Q.support, z ∈ P.support) := by
  cases hrev : P.reverse with
  | nil => exact (hab rfl).elim
  | @cons _ u _ hbu Qrev =>
    have hrevP : (Walk.cons hbu Qrev).IsPath := by
      rw [← hrev]
      exact hP.reverse
    have hnd := hrevP.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hQrev_path : Qrev.IsPath := hrevP.of_cons
    refine ⟨u, hbu.symm, Qrev.reverse, hQrev_path.reverse, ?_, ?_⟩
    · rw [Walk.support_reverse, List.mem_reverse]
      exact hnd.1
    · intro z hz
      rw [Walk.support_reverse, List.mem_reverse] at hz
      have hz' : z ∈ P.reverse.support := by
        rw [hrev, Walk.support_cons]
        exact List.mem_cons_of_mem b hz
      rwa [Walk.support_reverse, List.mem_reverse] at hz'

/-- **Set-to-Set Menger path-block lower bound**: if `c` is a longest simple cycle of length at
least `lam ≥ 2` in a `lam`-vertex-connected finite graph `G`, and `AD ⊆ c.supportᶜ` has cardinality
at least `lam` with every pair of distinct vertices connected by a simple path inside `AD` of length
at least `q`, then `lam * (q + 2) ≤ c.length`. -/
private theorem mul_le_length_of_exists_path_block
    {V : Type u} [Finite V] {G : SimpleGraph V}
    {v₀ : V} {c : G.Walk v₀ v₀} (hc : c.IsCycle)
    (hc_max : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length)
    {lam q : ℕ} (hlam : 2 ≤ lam) (hconn : G.IsVertexConnected lam)
    (hlam_c : lam ≤ c.length)
    (AD : Finset V) (hAD_card : lam ≤ AD.card) (hAD_disj : ∀ x ∈ AD, x ∉ c.support)
    (hAD_path : ∀ x ∈ AD, ∀ y ∈ AD, x ≠ y →
      ∃ Q : G.Walk x y, Q.IsPath ∧ q ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ AD) :
    lam * (q + 2) ≤ c.length := by
  classical
  let BC : Finset V := Finset.univ.image (cycleVert c)
  have hBC_card : BC.card = c.length := by
    rw [Finset.card_image_of_injective _ (cycleVert_injective hc), Finset.card_fin]
  have hBC_mem : ∀ x : V, x ∈ BC ↔ x ∈ c.support := fun x ↦ by
    constructor
    · intro hx
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact cycleVert_mem_support c k
    · intro hx
      obtain ⟨k, rfl⟩ := exists_cycleVert_eq hc hx
      exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hmenger_hyp : ∀ X : Finset V, #X < lam →
      ∃ a ∈ AD, ∃ b ∈ BC, ∃ p : G.Walk a b, ∀ v ∈ p.support, v ∉ X := by
    intro X hX
    have hA_diff : (AD \ X).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter AD X
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := AD) (s₂ := X))
      omega)
    have hB_diff : (BC \ X).Nonempty := Finset.card_pos.mp (by
      have := Finset.card_sdiff_add_card_inter BC X
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := BC) (s₂ := X))
      omega)
    obtain ⟨a, ha⟩ := hA_diff
    obtain ⟨b, hb⟩ := hB_diff
    obtain ⟨haA, haX⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨hbB, hbX⟩ := Finset.mem_sdiff.mp hb
    have hX_encard : (X : Set V).encard < lam := by
      rw [Set.encard_coe_eq_coe_finsetCard]; exact_mod_cast hX
    have hpre := (G.isVertexConnected_iff.mp hconn).2 hX_encard
    obtain ⟨w⟩ := hpre ⟨a, haX⟩ ⟨b, hbX⟩
    refine ⟨a, haA, b, hbB, w.map (Embedding.induce _).toHom, fun v hv ↦ ?_⟩
    have hv' : v ∈ List.map (Embedding.induce (G := G) (X : Set V)ᶜ).toHom w.support := by
      rwa [← Walk.support_map]
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hv'
    exact y.2
  obtain ⟨a, b, P, haA, hbB, hPpath, hPint, hPdisj⟩ :=
    (SimpleGraph.forall_exists_walk_iff_exists_paths AD BC lam).mp hmenger_hyp
  have hidx_ex : ∀ i : Fin lam, ∃ k : Fin c.length, cycleVert c k = b i :=
    fun i ↦ exists_cycleVert_eq hc ((hBC_mem (b i)).mp (hbB i))
  choose idx hidx using hidx_ex
  have hidx_inj : Function.Injective idx := by
    intro i j hij
    by_contra hne
    have hbeq : b i = b j := by rw [← hidx i, ← hidx j, hij]
    have hmemj : b i ∈ (P j).support := by rw [hbeq]; exact (P j).end_mem_support
    exact List.disjoint_left.mp (hPdisj hne) (P i).end_mem_support hmemj
  let Kset : Finset (Fin c.length) := Finset.univ.image idx
  have hK_card : Kset.card = lam := by
    rw [Finset.card_image_of_injective _ hidx_inj, Finset.card_fin]
  let ks : List (Fin c.length) := Kset.sort (· ≤ ·)
  have hks_len : ks.length = lam := by rw [Finset.length_sort, hK_card]
  have hks_strict : ks.Pairwise (· < ·) :=
    ((Finset.pairwise_sort Kset (· ≤ ·)).and (Finset.sort_nodup Kset (· ≤ ·))).imp
      fun h ↦ lt_of_le_of_ne h.1 h.2
  let kOrd : Fin lam → Fin c.length := fun r ↦ ks[r.val]'(by omega)
  have hkOrd_strict : StrictMono kOrd := by
    intro r₁ r₂ hr
    exact List.pairwise_iff_getElem.mp hks_strict r₁.val r₂.val (by omega) (by omega) hr
  have hkOrd_mem : ∀ r : Fin lam, ∃ i : Fin lam, idx i = kOrd r := by
    intro r
    have hmem : kOrd r ∈ Kset := (Finset.mem_sort (r := (· ≤ ·))).mp (List.getElem_mem _)
    exact Finset.mem_image.mp hmem |> fun ⟨i, _, hi⟩ ↦ ⟨i, hi⟩
  choose perm hperm using hkOrd_mem
  have hperm_inj : Function.Injective perm := by
    intro r₁ r₂ h
    have heq : kOrd r₁ = kOrd r₂ := by rw [← hperm r₁, ← hperm r₂, h]
    exact hkOrd_strict.injective heq
  let nextR : Fin lam → Fin lam := fun r ↦ ⟨(r.val + 1) % lam, Nat.mod_lt _ (by omega)⟩
  let gap : Fin lam → ℕ := fun r ↦
    ((kOrd (nextR r)).val + c.length - (kOrd r).val) % c.length
  have hgap_ge : ∀ r : Fin lam, q + 2 ≤ gap r := by
    intro r
    set i := perm r
    set j := perm (nextR r)
    have hr_ne : r ≠ nextR r := by
      intro h
      have hv : r.val = (r.val + 1) % lam := congrArg Fin.val h
      by_cases hlast : r.val + 1 < lam
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have : r.val + 1 = lam := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hij : i ≠ j := fun h ↦ hr_ne (hperm_inj h)
    have hab_i : a i ≠ b i := fun h ↦ hAD_disj (a i) (haA i) (h ▸ (hBC_mem _).mp (hbB i))
    have hab_j : a j ≠ b j := fun h ↦ hAD_disj (a j) (haA j) (h ▸ (hBC_mem _).mp (hbB j))
    obtain ⟨ui, hui_adj, Pi', hPi'_path, hbi_not, hPi'_sub⟩ :=
      exists_prefix_adj_end_of_isPath (P i) (hPpath i) hab_i
    obtain ⟨uj, huj_adj, Pj', hPj'_path, hbj_not, hPj'_sub⟩ :=
      exists_prefix_adj_end_of_isPath (P j) (hPpath j) hab_j
    have hai_ne_aj : a i ≠ a j := by
      intro h
      have hmemj : a i ∈ (P j).support := by rw [h]; exact (P j).start_mem_support
      exact List.disjoint_left.mp (hPdisj hij) (P i).start_mem_support hmemj
    obtain ⟨Q, hQpath, hQlen, hQsub⟩ := hAD_path (a i) (haA i) (a j) (haA j) hai_ne_aj
    have hPi'_disj_AD : ∀ z ∈ Pi'.support, z ∈ AD → z = a i := by
      intro z hz hzA
      by_contra hne
      have hzb : z ≠ b i := fun h ↦ hbi_not (h ▸ hz)
      exact (hPint i z (hPi'_sub z hz) hne hzb).1 hzA
    have hPj'_disj_AD : ∀ z ∈ Pj'.support, z ∈ AD → z = a j := by
      intro z hz hzA
      by_contra hne
      have hzb : z ≠ b j := fun h ↦ hbj_not (h ▸ hz)
      exact (hPint j z (hPj'_sub z hz) hne hzb).1 hzA
    let R1 : G.Walk ui (a j) := Pi'.reverse.append Q
    have hR1_path : R1.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hPi'_path.reverse.support_nodup, hQpath.support_nodup.tail,
        fun z hzi w hqw hzw ↦ ?_⟩
      subst hzw
      rw [Walk.support_reverse, List.mem_reverse] at hzi
      have hza : z = a i := hPi'_disj_AD z hzi (hQsub z (List.mem_of_mem_tail hqw))
      have hQ_eq : Q.support = a i :: Q.support.tail := by
        have h := (List.cons_head_tail (Walk.support_ne_nil Q)).symm
        rwa [Walk.head_support] at h
      have hnd := hQpath.support_nodup
      rw [hQ_eq, List.nodup_cons] at hnd
      exact hnd.1 (hza ▸ hqw)
    let R : G.Walk ui uj := R1.append Pj'
    have hR_path : R.IsPath := by
      rw [Walk.isPath_def, Walk.support_append, List.nodup_append]
      refine ⟨hR1_path.support_nodup, hPj'_path.support_nodup.tail,
        fun z hz1 w hwj hzw ↦ ?_⟩
      subst hzw
      have hzj := List.mem_of_mem_tail hwj
      rw [Walk.support_append, List.mem_append] at hz1
      rcases hz1 with hzi | hzq
      · rw [Walk.support_reverse, List.mem_reverse] at hzi
        exact List.disjoint_left.mp (hPdisj hij) (hPi'_sub z hzi) (hPj'_sub z hzj)
      · have hza : z = a j := hPj'_disj_AD z hzj (hQsub z (List.mem_of_mem_tail hzq))
        have hPj_eq : Pj'.support = a j :: Pj'.support.tail := by
          have h := (List.cons_head_tail (Walk.support_ne_nil Pj')).symm
          rwa [Walk.head_support] at h
        have hnd := hPj'_path.support_nodup
        rw [hPj_eq, List.nodup_cons] at hnd
        exact hnd.1 (hza ▸ hwj)
    have hR_disj : ∀ z ∈ R.support, z ∉ c.support := by
      intro z hz hzc
      rw [Walk.support_append, List.mem_append] at hz
      rcases hz with hz1 | hzj
      · rw [Walk.support_append, List.mem_append] at hz1
        rcases hz1 with hzi | hzq
        · rw [Walk.support_reverse, List.mem_reverse] at hzi
          have hzb : z ≠ b i := fun h ↦ hbi_not (h ▸ hzi)
          by_cases hza : z = a i
          · exact hAD_disj (a i) (haA i) (hza ▸ hzc)
          · exact (hPint i z (hPi'_sub z hzi) hza hzb).2 ((hBC_mem z).mpr hzc)
        · exact hAD_disj z (hQsub z (List.mem_of_mem_tail hzq)) hzc
      · have hzj' := List.mem_of_mem_tail hzj
        have hzb : z ≠ b j := fun h ↦ hbj_not (h ▸ hzj')
        by_cases hza : z = a j
        · exact hAD_disj (a j) (haA j) (hza ▸ hzc)
        · exact (hPint j z (hPj'_sub z hzj') hza hzb).2 ((hBC_mem z).mpr hzc)
    have hR_len : q ≤ R.length := by
      simp only [R, R1, Walk.length_append, Walk.length_reverse]
      omega
    have hk_ne : kOrd r ≠ kOrd (nextR r) := fun h ↦ hr_ne (hkOrd_strict.injective h)
    have hu_adj : G.Adj (cycleVert c (kOrd r)) ui := by
      rw [← hperm r, hidx i]; exact hui_adj.symm
    have hv_adj : G.Adj uj (cycleVert c (kOrd (nextR r))) := by
      rw [← hperm (nextR r), hidx j]; exact huj_adj
    have hfg := cycle_forward_gap_ge_of_external_path hc hc_max hk_ne hu_adj hv_adj R hR_path
      hR_disj
    dsimp only [gap]
    omega
  have hgap_sum : ∑ r : Fin lam, gap r = c.length := by
    have hgap_eq : ∀ r : Fin lam, gap r =
        if h : r.val + 1 < lam then (kOrd ⟨r.val + 1, h⟩).val - (kOrd r).val
        else (kOrd ⟨0, by omega⟩).val + c.length - (kOrd r).val := by
      intro r
      dsimp only [gap, nextR]
      split_ifs with h
      · have hmod : (r.val + 1) % lam = r.val + 1 := Nat.mod_eq_of_lt h
        have hlt : (kOrd r).val < (kOrd ⟨r.val + 1, h⟩).val :=
          hkOrd_strict (show r < ⟨r.val + 1, h⟩ from Nat.lt_succ_self _)
        have h2 : (kOrd ⟨(r.val + 1) % lam, Nat.mod_lt _ (by omega)⟩).val =
            (kOrd ⟨r.val + 1, h⟩).val := by
          congr 2; exact Fin.ext hmod
        rw [h2]
        have hlen := (kOrd ⟨r.val + 1, h⟩).isLt
        have : (kOrd ⟨r.val + 1, h⟩).val + c.length - (kOrd r).val =
            ((kOrd ⟨r.val + 1, h⟩).val - (kOrd r).val) + c.length := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hlast : r.val + 1 = lam := by omega
        have h2 : (kOrd ⟨(r.val + 1) % lam, Nat.mod_lt _ (by omega)⟩).val =
            (kOrd ⟨0, by omega⟩).val := by
          congr 2; exact Fin.ext (by simp [hlast])
        rw [h2]
        have h0lt : (kOrd ⟨0, by omega⟩).val < (kOrd r).val :=
          hkOrd_strict (show (⟨0, by omega⟩ : Fin lam) < r by
            change 0 < r.val; omega)
        have hlen := (kOrd r).isLt
        exact Nat.mod_eq_of_lt (by omega)
    have htele : ∀ m (hm : m < lam),
        ∑ r ∈ Finset.univ.filter (fun r : Fin lam ↦ r.val < m), gap r =
          (kOrd ⟨m, hm⟩).val - (kOrd ⟨0, by omega⟩).val := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        have hm_lt : m < lam := by omega
        have hfilt : Finset.univ.filter (fun r : Fin lam ↦ r.val < m + 1) =
            insert ⟨m, hm_lt⟩ (Finset.univ.filter (fun r : Fin lam ↦ r.val < m)) := by
          ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          constructor
          · intro h
            by_cases heq : r.val = m
            · left; exact Fin.ext heq
            · right; omega
          · rintro (rfl | h)
            · change m < m + 1; omega
            · omega
        rw [hfilt, Finset.sum_insert (by simp)]
        rw [ih hm_lt, hgap_eq ⟨m, hm_lt⟩]
        have hcond : (⟨m, hm_lt⟩ : Fin lam).val + 1 < lam := hm
        rw [dite_eq_left hcond]
        have h0le : (kOrd ⟨0, by omega⟩).val ≤ (kOrd ⟨m, hm_lt⟩).val := by
          by_cases hm0 : m = 0
          · subst hm0; exact le_rfl
          · exact le_of_lt (hkOrd_strict (show (⟨0, by omega⟩ : Fin lam) < ⟨m, hm_lt⟩ by
              change 0 < m; omega))
        have hmlt : (kOrd ⟨m, hm_lt⟩).val < (kOrd ⟨m + 1, hm⟩).val :=
          hkOrd_strict (show (⟨m, hm_lt⟩ : Fin lam) < ⟨m + 1, hm⟩ from Nat.lt_succ_self _)
        have hkeq : (kOrd ⟨(⟨m, hm_lt⟩ : Fin lam).val + 1, hcond⟩).val =
            (kOrd ⟨m + 1, hm⟩).val := rfl
        rw [hkeq]
        omega
    have huniv : (Finset.univ : Finset (Fin lam)) =
        insert ⟨lam - 1, by omega⟩
          (Finset.univ.filter (fun r : Fin lam ↦ r.val < lam - 1)) := by
      ext r; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        true_iff]
      by_cases heq : r.val = lam - 1
      · left; exact Fin.ext heq
      · right; omega
    have hnot : ¬ ((⟨lam - 1, by omega⟩ : Fin lam).val + 1 < lam) := by
      change ¬ (lam - 1 + 1 < lam); omega
    rw [huniv, Finset.sum_insert (by simp), htele (lam - 1) (by omega),
      hgap_eq ⟨lam - 1, by omega⟩, dite_eq_right hnot]
    have h0lt : (kOrd ⟨0, by omega⟩).val < (kOrd ⟨lam - 1, by omega⟩).val :=
      hkOrd_strict (show (⟨0, by omega⟩ : Fin lam) < ⟨lam - 1, by omega⟩ by
        change 0 < lam - 1; omega)
    have hlen := (kOrd ⟨lam - 1, by omega⟩).isLt
    omega
  have hsum_ge : lam * (q + 2) ≤ ∑ r : Fin lam, gap r := by
    calc lam * (q + 2) = ∑ _r : Fin lam, (q + 2) := by simp
      _ ≤ ∑ r : Fin lam, gap r := Finset.sum_le_sum (fun r _ ↦ hgap_ge r)
  rw [← hgap_sum]
  exact hsum_ge

/-- **Set-to-Set Menger regime of Nikoghosyan's Theorem 2 (under standard Lean axioms)**:
if `2 ≤ lam ≤ G.minDegree`, `G` is `lam`-vertex-connected, `C` is a longest extended cycle, and
`t = (G.induce C.vertsᶜ).extCircumference` satisfies `lam ≤ t` and
`2 * (G.minDegree - lam) ≤ t + 1`, then `lam * (G.minDegree - lam + 2) ≤ C.order`. -/
theorem ExtCycle.IsLongest.mul_le_order_of_two_mul_sub_le_extCircumference
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 2 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hlam_t : lam ≤ (G.induce C.vertsᶜ).extCircumference)
    (h2q : 2 * (G.minDegree - lam) ≤ (G.induce C.vertsᶜ).extCircumference + 1) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  classical
  set H := G.induce C.vertsᶜ
  set t := H.extCircumference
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
    have hC_verts : ∀ x : V, x ∈ (ExtCycle.cycle c hc).verts ↔ x ∈ c.support := fun x ↦ by
      rw [ExtCycle.verts_cycle]; exact c.mem_verts_toSubgraph
    have hc_max : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length := by
      intro w c' hc'
      have hle := (ExtCycle.isLongest_iff_forall_le _).mp hC (ExtCycle.cycle c' hc')
      simpa using hle
    have hH_ne : Nonempty ↥((ExtCycle.cycle c hc).vertsᶜ : Set V) := by
      by_contra hne
      have : IsEmpty ↥((ExtCycle.cycle c hc).vertsᶜ : Set V) := not_nonempty_iff.mp hne
      have h0 : H.extCircumference = 0 := (extCircumference_eq_zero_iff H).mpr this
      omega
    have : Nonempty ↥((ExtCycle.cycle c hc).vertsᶜ : Set V) := hH_ne
    -- Extract a vertex set `AD ⊆ C.vertsᶜ` of card `t ≥ lam` with internal paths of length ≥ `q`.
    have hAD_exists : ∃ AD : Finset V, lam ≤ AD.card ∧ (∀ x ∈ AD, x ∉ c.support) ∧
        ∀ x ∈ AD, ∀ y ∈ AD, x ≠ y →
          ∃ Q : G.Walk x y, Q.IsPath ∧ q ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ AD := by
      by_cases ht2 : t = 2
      · obtain ⟨u, v, huv⟩ : ∃ u v : ↥((ExtCycle.cycle c hc).vertsᶜ), H.Adj u v := by
          have hex : H.HasExtCycleOfLength 2 := by
            rw [← ht2]; exact exists_extCycle_order_eq_extCircumference H
          rw [hasExtCycleOfLength_iff] at hex
          obtain ⟨D, hDlen⟩ := hex
          cases D with
          | vertex _ => simp at hDlen
          | @edge u v huv => exact ⟨u, v, huv⟩
          | cycle p hp => have := hp.three_le_length; simp at hDlen; omega
        have huv_ne : u.1 ≠ v.1 := fun h ↦ huv.ne (Subtype.ext h)
        refine ⟨{u.1, v.1}, ?_, ?_, ?_⟩
        · rw [Finset.card_pair huv_ne]; omega
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact fun h ↦ u.2 ((hC_verts _).mpr h)
          · exact fun h ↦ v.2 ((hC_verts _).mpr h)
        · intro x hx y hy hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
          have huvG : G.Adj u.1 v.1 := huv
          rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
          · exact (hxy rfl).elim
          · refine ⟨Walk.cons huvG .nil, Walk.IsPath.cons Walk.IsPath.nil (by simp [huv_ne]),
              by change q ≤ 1; omega, fun z hz ↦ ?_⟩
            change z ∈ ([u.1, v.1] : List V) at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hz
          · refine ⟨Walk.cons huvG.symm .nil,
              Walk.IsPath.cons Walk.IsPath.nil (by simp [huv_ne.symm]),
              by change q ≤ 1; omega, fun z hz ↦ ?_⟩
            change z ∈ ([v.1, u.1] : List V) at hz
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact hz.symm
          · exact (hxy rfl).elim
      · have ht3 : 3 ≤ t := by omega
        obtain ⟨w₀, D, hD, hDlen⟩ := (hasExtCycleOfLength_iff_hasCycleOfLength ht3).mp
          (exists_extCycle_order_eq_extCircumference H)
        let fH : H →g G := (Embedding.induce _).toHom
        let DG : G.Walk (fH w₀) (fH w₀) := D.map fH
        have hDG_cyc : DG.IsCycle := hD.map Subtype.val_injective
        have hDG_len : DG.length = t := by dsimp only [DG]; rw [Walk.length_map, hDlen]
        let AD : Finset V := Finset.univ.image (cycleVert DG)
        have hAD_card : AD.card = t := by
          rw [Finset.card_image_of_injective _ (cycleVert_injective hDG_cyc),
            Finset.card_fin, hDG_len]
        have hAD_disj : ∀ x ∈ AD, x ∉ c.support := by
          intro x hx
          obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
          have hmem : cycleVert DG k ∈ DG.support := cycleVert_mem_support DG k
          dsimp only [DG] at hmem
          rw [Walk.support_map, List.mem_map] at hmem
          obtain ⟨y, _, hy⟩ := hmem
          rw [← hy]
          exact fun h ↦ y.2 ((hC_verts y.1).mpr h)
        refine ⟨AD, by omega, hAD_disj, ?_⟩
        intro x hx y hy hxy
        obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy
        have hixy : ix ≠ iy := fun h ↦ hxy (congrArg (cycleVert DG) h)
        let d1 : ℕ := (iy.val + DG.length - ix.val) % DG.length
        let d2 : ℕ := (ix.val + DG.length - iy.val) % DG.length
        have hd1_lt : d1 < DG.length := Nat.mod_lt _ (by omega)
        have hd2_lt : d2 < DG.length := Nat.mod_lt _ (by omega)
        have hd_sum : d1 + d2 = DG.length := by
          have hne : ix.val ≠ iy.val := fun h ↦ hixy (Fin.ext h)
          have hxlt := ix.isLt
          have hylt := iy.isLt
          by_cases hlt : ix.val < iy.val
          · have h1 : d1 = iy.val - ix.val := by
              dsimp [d1]
              have : iy.val + DG.length - ix.val = (iy.val - ix.val) + DG.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            have h2 : d2 = ix.val + DG.length - iy.val := by
              dsimp [d2]
              exact Nat.mod_eq_of_lt (by omega)
            omega
          · have h1 : d1 = iy.val + DG.length - ix.val := by
              dsimp [d1]
              exact Nat.mod_eq_of_lt (by omega)
            have h2 : d2 = ix.val - iy.val := by
              dsimp [d2]
              have : ix.val + DG.length - iy.val = (ix.val - iy.val) + DG.length := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            omega
        by_cases h12 : d2 ≤ d1
        · obtain ⟨Q, hQpath, hQlen, hQsupp⟩ := exists_cycle_arc_path hDG_cyc ix d1 hd1_lt
          have hend : (⟨(ix.val + d1) % DG.length, Nat.mod_lt _ (by omega)⟩ : Fin DG.length) =
              iy := by
            ext
            dsimp [d1]
            have hxlt := ix.isLt
            have hylt := iy.isLt
            rw [Nat.add_mod_mod]
            have : ix.val + (iy.val + DG.length - ix.val) = iy.val + DG.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hylt]
          have hQcopy : (Q.copy rfl (congrArg (cycleVert DG) hend)).IsPath := by
            rw [Walk.isPath_def, Walk.support_copy]; exact hQpath.support_nodup
          refine ⟨Q.copy rfl (congrArg (cycleVert DG) hend), hQcopy, ?_, ?_⟩
          · rw [Walk.length_copy, hQlen]; omega
          · intro z hz
            rw [Walk.support_copy] at hz
            obtain ⟨s, _, rfl⟩ := hQsupp z hz
            exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · obtain ⟨Q, hQpath, hQlen, hQsupp⟩ := exists_cycle_arc_path hDG_cyc iy d2 hd2_lt
          have hend : (⟨(iy.val + d2) % DG.length, Nat.mod_lt _ (by omega)⟩ : Fin DG.length) =
              ix := by
            ext
            dsimp [d2]
            have hxlt := ix.isLt
            have hylt := iy.isLt
            rw [Nat.add_mod_mod]
            have : iy.val + (ix.val + DG.length - iy.val) = ix.val + DG.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hxlt]
          have hQcopy : (Q.copy rfl (congrArg (cycleVert DG) hend)).IsPath := by
            rw [Walk.isPath_def, Walk.support_copy]; exact hQpath.support_nodup
          refine ⟨(Q.copy rfl (congrArg (cycleVert DG) hend)).reverse, hQcopy.reverse, ?_, ?_⟩
          · rw [Walk.length_reverse, Walk.length_copy, hQlen]; omega
          · intro z hz
            rw [Walk.support_reverse, List.mem_reverse, Walk.support_copy] at hz
            obtain ⟨s, _, rfl⟩ := hQsupp z hz
            exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    obtain ⟨AD, hAD_card, hAD_disj, hAD_path⟩ := hAD_exists
    rw [hC_order]
    exact mul_le_length_of_exists_path_block hc hc_max hlam hconn (by omega)
      AD hAD_card hAD_disj hAD_path

/-- **Lemma A (heavy 2-connected block regime of Nikoghosyan's Theorem 2, under standard Lean
axioms)**: if `2 ≤ lam ≤ G.minDegree` with `2 ≤ G.minDegree - lam`, `G` is `lam`-vertex-connected,
`C` is a longest extended cycle with `(G.induce C.vertsᶜ).extCircumference ≤ 2 * (G.minDegree - lam)
- 2`, and `G - C` contains a `2`-vertex-connected induced block `B = G.induce S` on at least `lam`
vertices in which every vertex except at most one `c₀` has degree at least `G.minDegree - lam`
inside `B`, then `lam * (G.minDegree - lam + 2) ≤ C.order`. -/
theorem ExtCycle.IsLongest.mul_le_order_of_exists_block_except_one_ge_sub
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 2 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hq2 : 2 ≤ G.minDegree - lam)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (ht_le : (G.induce C.vertsᶜ).extCircumference ≤ 2 * (G.minDegree - lam) - 2)
    (S : Finset V) (hS_disj : ∀ x ∈ S, x ∉ C.verts) (hS_card : lam ≤ S.card)
    (hB_2conn : (G.induce (S : Set V)).IsVertexConnected 2)
    (c₀ : ↥(S : Set V))
    (hdeg : ∀ v : ↥(S : Set V), v ≠ c₀ →
      G.minDegree - lam ≤ (G.induce (S : Set V)).degree v) :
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
    have hC_verts : ∀ x : V, x ∈ (ExtCycle.cycle c hc).verts ↔ x ∈ c.support := fun x ↦ by
      rw [ExtCycle.verts_cycle]; exact c.mem_verts_toSubgraph
    have hc_max : ∀ (w : V) (c' : G.Walk w w), c'.IsCycle → c'.length ≤ c.length := by
      intro w c' hc'
      have hle := (ExtCycle.isLongest_iff_forall_le _).mp hC (ExtCycle.cycle c' hc')
      simpa using hle
    let B := G.induce (S : Set V)
    -- Every cycle in `B` embeds into `G - C`, so `B` has no cycle longer than `2 * q - 2`.
    obtain ⟨wB, cB, hcB, hminB⟩ :=
      SimpleGraph.exists_isCycle_length_ge_min_of_isVertexConnected_two_except_one
        (G := B) hB_2conn c₀ hq2 hdeg
    let fBH : B →g G.induce ((ExtCycle.cycle c hc).vertsᶜ : Set V) :=
      { toFun := fun x ↦ ⟨x.1, hS_disj x.1 x.2⟩
        map_rel' := fun h ↦ h }
    have hfBH_inj : Function.Injective fBH := fun _ _ h ↦
      Subtype.ext (congrArg (fun z : ↥((ExtCycle.cycle c hc).vertsᶜ : Set V) ↦ z.1) h)
    have hcB_le :
        cB.length ≤ (G.induce ((ExtCycle.cycle c hc).vertsᶜ : Set V)).extCircumference := by
      let cH := cB.map fBH
      have hcH : cH.IsCycle := hcB.map hfBH_inj
      have h1 := (ExtCycle.cycle cH hcH).order_le_extCircumference
      rw [ExtCycle.order_cycle] at h1
      have hlen : cH.length = cB.length := Walk.length_map fBH cB
      omega
    have hB_small : Fintype.card ↥(S : Set V) ≤ 2 * q - 2 := by omega
    have hS_path : ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
        ∃ Q : G.Walk x y, Q.IsPath ∧ q ≤ Q.length ∧ ∀ z ∈ Q.support, z ∈ S := by
      intro x hx y hy hxy
      have hxy' : (⟨x, hx⟩ : ↥(S : Set V)) ≠ ⟨y, hy⟩ := fun h ↦ hxy (congrArg Subtype.val h)
      obtain ⟨PB, hPB_path, hPB_len⟩ :=
        exists_isPath_length_ge_of_isVertexConnected_two_except_one_small
          (G := B) hB_2conn c₀ hq2 hB_small hdeg hxy'
      let fBG : B →g G := (Embedding.induce (G := G) (S : Set V)).toHom
      let PG : G.Walk (fBG ⟨x, hx⟩) (fBG ⟨y, hy⟩) := PB.map fBG
      have hPG_path : PG.IsPath := hPB_path.map Subtype.val_injective
      have hPG_len : PG.length = PB.length := Walk.length_map fBG PB
      let PGc : G.Walk x y := PG.copy (rfl : fBG ⟨x, hx⟩ = x) (rfl : fBG ⟨y, hy⟩ = y)
      have hPG_copy_supp : PGc.support = PG.support := Walk.support_copy PG _ _
      have hPG_copy_path : PGc.IsPath := by
        rw [Walk.isPath_def, hPG_copy_supp]; exact hPG_path.support_nodup
      have hPG_copy_len : PGc.length = PB.length := (Walk.length_copy PG _ _).trans hPG_len
      refine ⟨PGc, hPG_copy_path, hPG_copy_len ▸ hPB_len, fun z hz ↦ ?_⟩
      rw [hPG_copy_supp, Walk.support_map] at hz
      obtain ⟨y', _, rfl⟩ := List.mem_map.mp hz
      exact y'.2
    rw [hC_order]
    exact mul_le_length_of_exists_path_block hc hc_max hlam hconn (by omega)
      S hS_card (fun x hx hxc ↦ hS_disj x hx ((hC_verts x).mpr hxc)) hS_path

/-- **Duality reduction for Nikoghosyan's Theorem 2 (under standard Lean axioms)**:
if `G.minDegree - lam + 2 < lam` and `G.minDegree - lam + 2 ≤ (G.induce C.vertsᶜ).extCircumference`,
then `mu := G.minDegree - lam + 2` satisfies `2 ≤ mu < lam`, `mu ≤ G.minDegree`,
`G.IsVertexConnected mu`, `mu - 1 ≤ (G.induce C.vertsᶜ).extCircumference`, and
`lam * (G.minDegree - lam + 2) = mu * (G.minDegree - mu + 2)`. -/
theorem ExtCycle.IsLongest.mul_le_order_of_duality
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle}
    (hdual : G.minDegree - lam + 2 < lam)
    (ht : G.minDegree - lam + 2 ≤ (G.induce C.vertsᶜ).extCircumference)
    (hstep : ∀ mu : ℕ, 2 ≤ mu → mu < lam → mu ≤ G.minDegree → G.IsVertexConnected mu →
      mu - 1 ≤ (G.induce C.vertsᶜ).extCircumference →
      mu * (G.minDegree - mu + 2) ≤ C.order) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  set mu := G.minDegree - lam + 2
  have hmu_le_lam : (mu : ℕ∞) ≤ (lam : ℕ∞) := by exact_mod_cast le_of_lt hdual
  have hconn_mu : G.IsVertexConnected mu := by
    rw [SimpleGraph.isVertexConnected_iff] at hconn ⊢
    refine ⟨le_trans (add_le_add hmu_le_lam le_rfl) hconn.1,
      fun s hs ↦ hconn.2 (lt_of_lt_of_le hs hmu_le_lam)⟩
  have hres := hstep mu (by omega) hdual (by omega) hconn_mu (by omega)
  have heq : lam * (G.minDegree - lam + 2) = mu * (G.minDegree - mu + 2) := by
    have h1 : G.minDegree - mu + 2 = lam := by omega
    rw [h1, Nat.mul_comm]
  rw [heq]
  exact hres

end UnconditionalRegimes

/-! ### 5. Nikoghosyan's 2009 theorems (`megatheorem`) and corollaries -/

section NikoghosyanMegatheorems

universe u

/-- **Nikoghosyan's 2009 reverse circumference theorem (Theorem 2)**: if $G$ is a finite
`lam`-vertex-connected simple graph with $1 \le \lambda \le \delta(G)$ and a longest extended cycle
$C$ satisfies $c_{\mathrm{ext}}(G - C) \ge \lambda - 1$, then
$|C| \ge \lambda(\delta(G) - \lambda + 2)$.

*Citation*: Zh. G. Nikoghosyan, *Dirac-type generalizations concerning large cycles in graphs*,
Discrete Mathematics **309** (2009), 1925–1930, Theorem 2. -/
megatheorem ExtCycle.IsLongest.mul_le_order_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order

/-- Numerical vertex-connectivity (`(lam : ℕ∞) ≤ G.vertexConnectivity`) form of Nikoghosyan's
Theorem 2. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.mul_le_order_of_le_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : (lam : ℕ∞) ≤ G.vertexConnectivity)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ C.order := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected lam := (isVertexConnected_iff_le_vertexConnectivity lam).mpr hκ
  exact ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC hcbar

/-- Extended-circumference formulation of Nikoghosyan's Theorem 2. -/
@[megatheorem_corollary]
theorem mul_minDegree_sub_add_two_le_extCircumference_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    {C : G.ExtCycle} (hC : C.IsLongest)
    (hcbar : lam - 1 ≤ (G.induce C.vertsᶜ).extCircumference) :
    lam * (G.minDegree - lam + 2) ≤ G.extCircumference := by
  rw [← C.isLongest_iff.mp hC]
  exact ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC hcbar

/-- **Nikoghosyan's 2009 $\mathrm{CD}_\lambda$-cycle theorem (Theorem 1)**: if $G$ is a finite
`lam`-vertex-connected simple graph with $1 \le \lambda \le \delta(G)$ and
$\delta(G) \ge \frac{|V(G)| + 2}{\lambda + 1} + \lambda - 2$, then every longest extended cycle
$C$ in $G$ satisfies $c_{\mathrm{ext}}(G - C) \le \lambda - 1$.

Derived from Nikoghosyan's Theorem 2 (`mul_le_order_of_isVertexConnected`) together with the
unconditional component-circumference lower bound (`component_circumference_bound`).

*Citation*: Zh. G. Nikoghosyan, *Dirac-type generalizations concerning large cycles in graphs*,
Discrete Mathematics **309** (2009), 1925–1930, Theorem 1. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  classical
  by_contra hgt
  set t := (G.induce C.vertsᶜ).extCircumference
  set δ := G.minDegree
  set n := Fintype.card V
  have hlam_le_t : lam ≤ t := by omega
  have hmul : n + 2 ≤ (δ - lam + 2) * (lam + 1) :=
    (minDegree_add_two_div_le_iff hlam_le).mp hδ
  have hsum_le : C.order + t ≤ n := by
    let S : Set V := C.vertsᶜ
    have ht_le : t ≤ Nat.card ↥S := (G.induce S).extCircumference_le_natCard
    rw [Nat.card_eq_fintype_card] at ht_le
    have hS_eq : Fintype.card ↥S = n - Fintype.card ↥C.verts :=
      Fintype.card_subtype_compl (fun x : V ↦ x ∈ C.verts)
    have hC_card : C.order = Fintype.card ↥C.verts := by
      rw [C.order_eq_ncard_verts, Set.ncard_eq_toFinset_card']
      exact (Fintype.card_of_subtype C.verts.toFinset (fun _ ↦ Set.mem_toFinset)).symm
    have hle_n : Fintype.card ↥C.verts ≤ n := Fintype.card_subtype_le _
    omega
  by_cases hcase : δ - lam + 1 ≤ t
  · have hthm2 : lam * (δ - lam + 2) ≤ C.order :=
      ExtCycle.IsLongest.mul_le_order_of_isVertexConnected hlam hlam_le hconn hC (by omega)
    have hprod : (δ - lam + 2) * (lam + 1) = lam * (δ - lam + 2) + (δ - lam + 2) := by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (δ - lam + 2) lam]
    omega
  · have ht_le_sub : t ≤ δ - lam := by omega
    have hclaim2 : (t + 1) * (δ - t + 1) ≤ C.order :=
      ExtCycle.IsLongest.component_circumference_bound hC (by omega) (by omega)
    have hprod_le : (δ - lam + 2) * (lam + 1) ≤ (t + 1) * (δ - t + 1) + t + 1 := by
      have h1 : (t : ℤ) ≥ lam := by exact_mod_cast hlam_le_t
      have h2 : (t : ℤ) + lam ≤ δ := by omega
      have h3 : ((δ - lam + 2 : ℕ) : ℤ) = (δ : ℤ) - lam + 2 := by omega
      have h4 : ((δ - t + 1 : ℕ) : ℤ) = (δ : ℤ) - t + 1 := by omega
      have hz : ((δ - lam + 2 : ℕ) : ℤ) * ((lam + 1 : ℕ) : ℤ) ≤
          ((t + 1 : ℕ) : ℤ) * ((δ - t + 1 : ℕ) : ℤ) + (t : ℤ) + 1 := by
        rw [h3, h4]
        push_cast
        nlinarith
      exact_mod_cast hz
    omega

/-- Under the hypotheses of Nikoghosyan's Theorem 1, every longest extended cycle `C` is a
$\mathrm{CD}_\lambda$-cycle. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.isCDCycle_of_isVertexConnected
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hconn : G.IsVertexConnected lam)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    C.IsCDCycle lam :=
  (C.isCDCycle_iff_extCircumference_delete_le hlam).mpr
    (ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected hlam hlam_le hconn hδ hC)

/-- Numerical vertex-connectivity (`(lam : ℕ∞) ≤ G.vertexConnectivity`) form of Nikoghosyan's
Theorem 1. -/
@[megatheorem_corollary]
theorem ExtCycle.IsLongest.extCircumference_delete_le_of_le_vertexConnectivity
    {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {lam : ℕ} (hlam : 1 ≤ lam) (hlam_le : lam ≤ G.minDegree)
    (hκ : (lam : ℕ∞) ≤ G.vertexConnectivity)
    (hδ : ((Fintype.card V : ℝ) + 2) / ((lam : ℝ) + 1) + (lam : ℝ) - 2 ≤ (G.minDegree : ℝ))
    {C : G.ExtCycle} (hC : C.IsLongest) :
    (G.induce C.vertsᶜ).extCircumference ≤ lam - 1 := by
  have : Nonempty V := (nontrivial_of_one_le_minDegree (hlam.trans hlam_le)).to_nonempty
  have hconn : G.IsVertexConnected lam := (isVertexConnected_iff_le_vertexConnectivity lam).mpr hκ
  exact ExtCycle.IsLongest.extCircumference_delete_le_of_isVertexConnected hlam hlam_le hconn hδ hC

end NikoghosyanMegatheorems

end PaperLib.SimpleGraph
