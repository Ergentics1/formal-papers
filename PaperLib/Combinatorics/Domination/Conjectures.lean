module

public import PaperLib.Combinatorics.Domination.Independent
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Regular Independent Domination Bounds and Cubic Domination Conjectures

Unconditional extremal bounds and canonical `Prop` formulations for open conjectures and
questions on the independent domination number $i(G)$ and domination number $\gamma(G)$ of finite
regular and cubic simple graphs:

- **Rosenfeld's regular independent domination bound** (Rosenfeld, *Israel J. Math.* **2**, 1964,
  262–272): every finite `k`-regular simple graph with $k \ge 1$ satisfies $2 i(G) \le |V(G)|$,
  attained with equality by every balanced complete bipartite graph $K_{k,k}$, which for
  $k \ge 3$ also strictly exceeds the regular bound $(2k - 1) i(G) \le (k - 1) |V(G)|$.
- `SimpleGraph.VerstraeteCubicIndepDominationConjecture`: Verstraëte's conjecture (Goddard and
  Henning, *Discrete Math.* **313**, 2013) asserting that every finite cubic graph of girth at
  least `6` satisfies $3 i(G) \le |V(G)|$.
- `SimpleGraph.GoddardHenningLyleSoutheyBipartiteCubicConjecture`: Goddard, Henning, Lyle, and
  Southey's conjecture (*Ann. Comb.* **16**, 2012) asserting that every finite connected bipartite
  cubic graph not isomorphic to $K_{3,3}$ satisfies $11 i(G) \le 4 |V(G)|$.
- `SimpleGraph.OWestCubicDominationRatioQuestion`: O and West's question (*Graphs Combin.* **32**,
  2016, 773–776) asking whether every sufficiently large finite connected cubic graph satisfies
  $4 i(G) \le 5 \gamma(G)$, together with the $K_{3,3}$ small-order counterexample forcing any
  threshold $N_0$ to satisfy $N_0 \ge 7$.
- `SimpleGraph.ExistsCubicC4FreeDominationRatioFiveFourths`: the attainment question asking
  whether there exists a nonempty finite $C_4$-free cubic graph satisfying
  $4 i(G) = 5 \gamma(G)$.

All unconditional theorems in this module hold under standard Lean axioms.

## Main declarations

- `SimpleGraph.two_mul_indepDominationNumber_le_card_of_isRegularOfDegree`,
  `SimpleGraph.indepDominationNumber_completeBipartiteGraph_eq`,
  `SimpleGraph.two_mul_indepDominationNumber_completeBipartiteGraph_eq_card`,
  `SimpleGraph.dominationNumber_completeBipartiteGraph_eq_two`,
  `SimpleGraph.not_mul_indepDominationNumber_le_completeBipartiteGraph`.
- `SimpleGraph.VerstraeteCubicIndepDominationConjecture`,
  `SimpleGraph.verstraeteCubicIndepDominationConjecture_def`,
  `SimpleGraph.verstraeteCubicIndepDominationConjecture_iff`,
  `SimpleGraph.verstraeteCubicIndepDominationConjecture_iff_egirth`,
  `SimpleGraph.verstraeteCubicIndepDominationConjecture_iff_fintype`,
  `SimpleGraph.three_mul_indepDominationNumber_le_of_verstraete`,
  `SimpleGraph.eleven_mul_indepDominationNumber_le_four_mul_card_of_verstraete`.
- `SimpleGraph.GoddardHenningLyleSoutheyBipartiteCubicConjecture`,
  `SimpleGraph.goddardHenningLyleSoutheyBipartiteCubicConjecture_def`,
  `SimpleGraph.goddardHenningLyleSoutheyBipartiteCubicConjecture_iff`,
  `SimpleGraph.goddardHenningLyleSoutheyBipartiteCubicConjecture_iff_fintype`,
  `SimpleGraph.eleven_mul_indepDominationNumber_le_four_mul_card_of_bipartite_cubic`,
  `SimpleGraph.not_eleven_mul_indepDominationNumber_le_four_mul_card_k33`.
- `SimpleGraph.OWestCubicDominationRatioQuestion`,
  `SimpleGraph.oWestCubicDominationRatioQuestion_def`,
  `SimpleGraph.oWestCubicDominationRatioQuestion_iff`,
  `SimpleGraph.oWestCubicDominationRatioQuestion_iff_fintype`,
  `SimpleGraph.exists_threshold_of_oWestCubicDominationRatioQuestion`,
  `SimpleGraph.not_four_mul_indepDominationNumber_le_five_mul_dominationNumber_k33`,
  `SimpleGraph.seven_le_of_oWestCubicDominationRatio_threshold`.
- `SimpleGraph.ExistsCubicC4FreeDominationRatioFiveFourths`,
  `SimpleGraph.existsCubicC4FreeDominationRatioFiveFourths_def`,
  `SimpleGraph.existsCubicC4FreeDominationRatioFiveFourths_iff`,
  `SimpleGraph.existsCubicC4FreeDominationRatioFiveFourths_iff_univ`,
  `SimpleGraph.existsCubicC4FreeDominationRatioFiveFourths_of_witness`.

## Formalization notes

None.
-/

public section

namespace SimpleGraph

/-! ### 1. Helpers for Degree-Bounded, Complete Bipartite, and Isomorphic Finite Graphs -/

section Helpers

private lemma not_isAcyclic_of_forall_two_le_degree {V : Type*} [Finite V] [Nonempty V]
    {G : SimpleGraph V} [G.LocallyFinite] (hmin : ∀ v : V, 2 ≤ G.degree v) :
    ¬ G.IsAcyclic := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  intro hacyc
  have h1 : 2 * Fintype.card V ≤ ∑ v : V, G.degree v := by
    calc 2 * Fintype.card V
        = ∑ _v : V, 2 := by simp [Finset.sum_const, mul_comm]
      _ ≤ ∑ v : V, G.degree v := Finset.sum_le_sum fun v _ ↦ hmin v
  have h2 : ∑ v : V, G.degree v = 2 * G.edgeFinset.card := by
    convert G.sum_degrees_eq_twice_card_edges
  have h3 : G.edgeSet.ncard + 1 ≤ Nat.card V := hacyc.ncard_edgeSet_add_one_le_card
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, Nat.card_eq_fintype_card] at h3
  omega

private lemma six_le_girth_iff_six_le_egirth_of_isRegularOfDegree_three {V : Type*} [Finite V]
    [Nonempty V] {G : SimpleGraph V} [G.LocallyFinite] (hreg : G.IsRegularOfDegree 3) :
    6 ≤ G.girth ↔ (6 : ℕ∞) ≤ G.egirth := by
  have hna : ¬ G.IsAcyclic :=
    not_isAcyclic_of_forall_two_le_degree fun v ↦ by rw [hreg.degree_eq v]; omega
  rw [egirth_eq_coe_girth_of_not_isAcyclic hna]
  exact Nat.cast_le.symm

private lemma isRegularOfDegree_iso_target {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} [G.LocallyFinite] [H.LocallyFinite]
    (e : G ≃g H) {d : ℕ} (hreg : G.IsRegularOfDegree d) : H.IsRegularOfDegree d := by
  intro w
  rw [← card_neighborSet_eq_degree, ← hreg.degree_eq (e.symm w), ← card_neighborSet_eq_degree]
  refine Fintype.card_congr ?_
  exact
    { toFun := fun ⟨u, hu⟩ ↦ ⟨e.symm u, by
        rw [mem_neighborSet] at hu ⊢
        simpa using e.symm.map_adj_iff.mpr hu⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨e v, by
        rw [mem_neighborSet] at hv ⊢
        simpa using e.map_adj_iff.mpr hv⟩
      left_inv := fun ⟨u, _⟩ ↦ Subtype.ext (e.apply_symm_apply u)
      right_inv := fun ⟨v, _⟩ ↦ Subtype.ext (e.symm_apply_apply v) }

private lemma isBipartite_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hb : G.IsBipartite) : H.IsBipartite := by
  obtain ⟨c⟩ := hb
  exact ⟨c.comp e.symm.toHom⟩

private def uliftGraphIso.{u} {n : ℕ} (G : SimpleGraph (Fin n)) :
    SimpleGraph.comap (ULift.down : ULift.{u} (Fin n) → Fin n) G ≃g G where
  toEquiv := Equiv.ulift
  map_rel_iff' := Iff.rfl

private lemma connected_completeBipartiteGraph_fin {k : ℕ} (hk : 1 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).Connected := by
  let z : Fin k := ⟨0, hk⟩
  have hne : Nonempty (Fin k ⊕ Fin k) := ⟨.inl z⟩
  refine ⟨fun u v ↦ ?_⟩
  rcases u with a | b <;> rcases v with c | d
  · exact (Adj.reachable (by simp :
      (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inl a) (.inr z))).trans
      (Adj.reachable (by simp))
  · exact Adj.reachable (by simp)
  · exact Adj.reachable (by simp)
  · exact (Adj.reachable (by simp :
      (completeBipartiteGraph (Fin k) (Fin k)).Adj (.inr b) (.inl z))).trans
      (Adj.reachable (by simp))

private lemma isRegularOfDegree_completeBipartiteGraph_fin (k : ℕ)
    [(completeBipartiteGraph (Fin k) (Fin k)).LocallyFinite] :
    (completeBipartiteGraph (Fin k) (Fin k)).IsRegularOfDegree k := by
  classical
  rintro (a | b)
  · have heq : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (.inl a) =
        Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (x | x) <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]
  · have heq : (completeBipartiteGraph (Fin k) (Fin k)).neighborFinset (.inr b) =
        Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (x | x) <;> simp
    rw [← card_neighborFinset_eq_degree, heq, Finset.card_map, Finset.card_univ,
      Fintype.card_fin]

end Helpers

/-! ### 2. Rosenfeld's Regular Independent Domination Bound and $K_{k,k}$ Tightness -/

section Rosenfeld

/-- **Rosenfeld's regular independent domination bound** (Rosenfeld, *Israel J. Math.* **2**,
1964, 262–272): every finite `k`-regular simple graph with $k \ge 1$ satisfies
$2 i(G) \le |V(G)|$. -/
theorem two_mul_indepDominationNumber_le_card_of_isRegularOfDegree
    {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    {k : ℕ} (hk : 1 ≤ k) (hreg : G.IsRegularOfDegree k) :
    2 * G.indepDominationNumber ≤ Fintype.card V := by
  classical
  obtain ⟨S, hS, hcard⟩ := G.exists_isIndepDominatingSet_card_eq_indepDominationNumber
  rw [← hcard]
  have hsub : ∀ u ∈ S, G.neighborFinset u ⊆ Sᶜ := by
    intro u hu v hv
    rw [mem_neighborFinset] at hv
    rw [Finset.mem_compl]
    intro hvS
    exact hS.isIndepSet hu hvS (G.ne_of_adj hv) hv
  have hsum_left : ∑ u ∈ S, ∑ v ∈ Sᶜ, (if G.Adj u v then 1 else 0) = k * S.card := by
    have hterm : ∀ u ∈ S, (∑ v ∈ Sᶜ, if G.Adj u v then 1 else 0) = k := by
      intro u hu
      rw [Finset.sum_boole, Nat.cast_id]
      have hflt : Sᶜ.filter (G.Adj u) = G.neighborFinset u := by
        ext v
        simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
        exact fun hadj ↦ hsub u hu ((mem_neighborFinset G u v).mpr hadj)
      rw [hflt, card_neighborFinset_eq_degree, hreg.degree_eq u]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hsum_right : ∑ v ∈ Sᶜ, ∑ u ∈ S, (if G.Adj u v then 1 else 0) ≤ k * Sᶜ.card := by
    calc ∑ v ∈ Sᶜ, ∑ u ∈ S, (if G.Adj u v then 1 else 0)
        ≤ ∑ v ∈ Sᶜ, k := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          rw [Finset.sum_boole, Nat.cast_id]
          calc (S.filter fun u ↦ G.Adj u v).card
              ≤ (G.neighborFinset v).card := by
                refine Finset.card_le_card fun u hu ↦ ?_
                rw [Finset.mem_filter] at hu
                exact (mem_neighborFinset G v u).mpr hu.2.symm
            _ = k := by rw [card_neighborFinset_eq_degree, hreg.degree_eq v]
      _ = k * Sᶜ.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [Finset.sum_comm] at hsum_left
  have hle : k * S.card ≤ k * Sᶜ.card := hsum_left ▸ hsum_right
  have hsc : S.card ≤ Sᶜ.card := Nat.le_of_mul_le_mul_left hle hk
  have hcompl : S.card + Sᶜ.card = Fintype.card V := Finset.card_add_card_compl S
  omega

/-- Every balanced complete bipartite graph $K_{k,k}$ has independent domination number $k$. -/
theorem indepDominationNumber_completeBipartiteGraph_eq (k : ℕ) :
    (completeBipartiteGraph (Fin k) (Fin k)).indepDominationNumber = k := by
  classical
  apply le_antisymm
  · let L : Finset (Fin k ⊕ Fin k) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hL_id :
        (completeBipartiteGraph (Fin k) (Fin k)).IsIndepDominatingSet
          (L : Set (Fin k ⊕ Fin k)) := by
      rw [isIndepDominatingSet_iff, isDominatingSet_iff]
      refine ⟨fun u hu v hv _ hadj ↦ ?_, fun u ↦ ?_⟩
      · rw [Finset.mem_coe, Finset.mem_map] at hu hv
        rcases hu with ⟨a, _, rfl⟩
        rcases hv with ⟨b, _, rfl⟩
        exact absurd hadj (by simp)
      · rcases u with a | b
        · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩))
        · exact Or.inr ⟨.inl b, Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩),
            by simp⟩
    calc (completeBipartiteGraph (Fin k) (Fin k)).indepDominationNumber
        ≤ L.card := indepDominationNumber_le_of_isIndepDominatingSet hL_id
      _ = k := by simp [L]
  · let K := completeBipartiteGraph (Fin k) (Fin k)
    obtain ⟨S, hS, hcard⟩ := K.exists_isIndepDominatingSet_card_eq_indepDominationNumber
    rw [← hcard]
    have hdom := isDominatingSet_iff.mp hS.isDominatingSet
    have hL_or_R : (∀ a : Fin k, Sum.inl a ∈ S) ∨ (∀ b : Fin k, Sum.inr b ∈ S) := by
      by_cases hL : ∃ a : Fin k, Sum.inl a ∈ S
      · obtain ⟨a, ha⟩ := hL
        refine Or.inl fun c ↦ ?_
        by_contra hc
        obtain ⟨v, hvS, hadj⟩ := (hdom (.inl c)).resolve_left hc
        rcases v with a' | b'
        · exact absurd hadj (by simp [K])
        · exact hS.isIndepSet ha hvS (by simp) (by simp [K])
      · push Not at hL
        refine Or.inr fun b ↦ ?_
        by_contra hb
        obtain ⟨v, hvS, hadj⟩ := (hdom (.inr b)).resolve_left hb
        rcases v with a' | b'
        · exact hL a' hvS
        · exact absurd hadj (by simp [K])
    rcases hL_or_R with hL | hR
    · have hinj : Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ ⊆ S := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩; exact hL a
      calc k = (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩).card := by simp
        _ ≤ S.card := Finset.card_le_card hinj
    · have hinj : Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ ⊆ S := fun x hx ↦ by
        rcases Finset.mem_map.mp hx with ⟨b, _, rfl⟩; exact hR b
      calc k = (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩).card := by simp
        _ ≤ S.card := Finset.card_le_card hinj

/-- Tightness of Rosenfeld's bound on $K_{k,k}$: $2 i(K_{k,k}) = |V(K_{k,k})|$. -/
theorem two_mul_indepDominationNumber_completeBipartiteGraph_eq_card (k : ℕ) :
    2 * (completeBipartiteGraph (Fin k) (Fin k)).indepDominationNumber =
      Fintype.card (Fin k ⊕ Fin k) := by
  rw [indepDominationNumber_completeBipartiteGraph_eq, Fintype.card_sum, Fintype.card_fin]
  omega

/-- Every balanced complete bipartite graph $K_{k,k}$ with $k \ge 2$ has domination number `2`. -/
theorem dominationNumber_completeBipartiteGraph_eq_two {k : ℕ} (hk : 2 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).dominationNumber = 2 := by
  classical
  let z₀ : Fin k := ⟨0, by omega⟩
  let z₁ : Fin k := ⟨1, by omega⟩
  apply le_antisymm
  · let S : Finset (Fin k ⊕ Fin k) := {.inl z₀, .inr z₀}
    have hdom : (completeBipartiteGraph (Fin k) (Fin k)).IsDominatingSet
        (S : Set (Fin k ⊕ Fin k)) := by
      rw [isDominatingSet_iff]
      intro u
      rcases u with a | b
      · exact Or.inr ⟨.inr z₀, by simp [S], by simp⟩
      · exact Or.inr ⟨.inl z₀, by simp [S], by simp⟩
    calc (completeBipartiteGraph (Fin k) (Fin k)).dominationNumber
        ≤ S.card := dominationNumber_le_of_isDominatingSet hdom
      _ = 2 := by simp [S]
  · obtain ⟨T, hT, hcard⟩ :=
      (completeBipartiteGraph (Fin k) (Fin k)).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hcard]
    have hdom := isDominatingSet_iff.mp hT
    by_contra! hlt
    rcases hTc : T.card with _ | m
    · rw [Finset.card_eq_zero] at hTc
      subst hTc
      obtain ⟨v, hv, _⟩ := (hdom (.inl z₀)).resolve_left (by simp)
      simp at hv
    · have hm0 : m = 0 := by omega
      subst hm0
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hTc
      rcases w with a | b
      · let c : Fin k := if a = z₀ then z₁ else z₀
        have hca : c ≠ a := by
          rcases eq_or_ne a z₀ with rfl | ha
          · simp [c, z₀, z₁]
          · simp [c, ha, ha.symm]
        obtain ⟨v, hv, hadj⟩ := (hdom (.inl c)).resolve_left (by simp [hca])
        rw [Finset.mem_coe, Finset.mem_singleton] at hv
        subst hv
        exact absurd hadj (by simp)
      · let d : Fin k := if b = z₀ then z₁ else z₀
        have hdb : d ≠ b := by
          rcases eq_or_ne b z₀ with rfl | hb
          · simp [d, z₀, z₁]
          · simp [d, hb, hb.symm]
        obtain ⟨v, hv, hadj⟩ := (hdom (.inr d)).resolve_left (by simp [hdb])
        rw [Finset.mem_coe, Finset.mem_singleton] at hv
        subst hv
        exact absurd hadj (by simp)

/-- For every $k \ge 3$, the balanced complete bipartite graph $K_{k,k}$ is connected and
`k`-regular, yet $(2k - 1) i(K_{k,k}) = (2k - 1) k > (k - 1) (2k) = (k - 1) |V(K_{k,k})|$. -/
theorem not_mul_indepDominationNumber_le_completeBipartiteGraph {k : ℕ} (hk : 3 ≤ k) :
    (completeBipartiteGraph (Fin k) (Fin k)).Connected ∧
    (let _ : (completeBipartiteGraph (Fin k) (Fin k)).LocallyFinite :=
       fun _ ↦ Fintype.ofFinite _
     (completeBipartiteGraph (Fin k) (Fin k)).IsRegularOfDegree k) ∧
    ¬ ((2 * k - 1) * (completeBipartiteGraph (Fin k) (Fin k)).indepDominationNumber ≤
      (k - 1) * Fintype.card (Fin k ⊕ Fin k)) := by
  let _ : (completeBipartiteGraph (Fin k) (Fin k)).LocallyFinite :=
    fun _ ↦ Fintype.ofFinite _
  refine ⟨connected_completeBipartiteGraph_fin (by omega),
    isRegularOfDegree_completeBipartiteGraph_fin k, ?_⟩
  rw [indepDominationNumber_completeBipartiteGraph_eq, Fintype.card_sum, Fintype.card_fin]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  have hsub1 : 2 * (3 + m) - 1 = 5 + 2 * m := by omega
  have hsub2 : 3 + m - 1 = 2 + m := by omega
  rw [hsub1, hsub2]
  intro hle
  nlinarith

end Rosenfeld

/-! ### 3. Verstraëte's Conjecture on Cubic Graphs of Girth at Least `6` -/

section Verstraete

/-- **Verstraëte's conjecture** (open problem; see Goddard and Henning, *Discrete Math.* **313**,
2013): every finite cubic simple graph of girth at least `6` satisfies $3 i(G) \le |V(G)|$. -/
def VerstraeteCubicIndepDominationConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
    G.IsRegularOfDegree 3 → 6 ≤ G.girth → 3 * G.indepDominationNumber ≤ n

lemma verstraeteCubicIndepDominationConjecture_def :
    VerstraeteCubicIndepDominationConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.IsRegularOfDegree 3 → 6 ≤ G.girth → 3 * G.indepDominationNumber ≤ n := Iff.rfl

/-- Simp unfolding equivalence for `VerstraeteCubicIndepDominationConjecture`. -/
@[simp] theorem verstraeteCubicIndepDominationConjecture_iff :
    VerstraeteCubicIndepDominationConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.IsRegularOfDegree 3 → 6 ≤ G.girth → 3 * G.indepDominationNumber ≤ n := Iff.rfl

/-- Verstraëte's conjecture holds with `6 ≤ G.girth` if and only if it holds with
`(6 : ℕ∞) ≤ G.egirth`. -/
theorem verstraeteCubicIndepDominationConjecture_iff_egirth :
    VerstraeteCubicIndepDominationConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.IsRegularOfDegree 3 → (6 : ℕ∞) ≤ G.egirth → 3 * G.indepDominationNumber ≤ n := by
  refine ⟨fun h n G _ hreg heg ↦ ?_, fun h n G _ hreg hg ↦ ?_⟩
  · cases n with
    | zero => simp
    | succ m =>
      exact h G hreg
        ((six_le_girth_iff_six_le_egirth_of_isRegularOfDegree_three hreg).mpr heg)
  · cases n with
    | zero => simp
    | succ m =>
      exact h G hreg
        ((six_le_girth_iff_six_le_egirth_of_isRegularOfDegree_three hreg).mp hg)

/-- Equivalence of `VerstraeteCubicIndepDominationConjecture` across all finite vertex types
in `Type u`. -/
theorem verstraeteCubicIndepDominationConjecture_iff_fintype.{u} :
    VerstraeteCubicIndepDominationConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        G.IsRegularOfDegree 3 → 6 ≤ G.girth → 3 * G.indepDominationNumber ≤ Fintype.card V := by
  refine ⟨fun h V _ G _ hreg hg ↦ ?_, fun h n G _ hreg hg ↦ ?_⟩
  · classical
    let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
    let iso : G ≃g H := G.overFinIso rfl
    have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
    have hgH : 6 ≤ H.girth := by rwa [← iso.girth_eq]
    have hbound := h H hregH hgH
    rwa [iso.indepDominationNumber_eq]
  · classical
    let iso := uliftGraphIso.{u} G
    let _ : (SimpleGraph.comap (ULift.down : ULift.{u} (Fin n) → Fin n) G).LocallyFinite :=
      fun _ ↦ Fintype.ofFinite _
    have hbound := h _ (isRegularOfDegree_iso_target iso.symm hreg) (by rwa [iso.girth_eq])
    simpa [iso.indepDominationNumber_eq] using hbound

/-- Assuming `VerstraeteCubicIndepDominationConjecture`, every finite cubic graph of girth at least
`6` satisfies `3 * G.indepDominationNumber ≤ Fintype.card V`. -/
theorem three_mul_indepDominationNumber_le_of_verstraete
    (hconj : VerstraeteCubicIndepDominationConjecture)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hg : 6 ≤ G.girth) :
    3 * G.indepDominationNumber ≤ Fintype.card V := by
  classical
  let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g H := G.overFinIso rfl
  have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
  have hgH : 6 ≤ H.girth := by rwa [← iso.girth_eq]
  have hbound := hconj H hregH hgH
  rwa [iso.indepDominationNumber_eq]

/-- Conditional derivation of the Abrishami–Henning `4 / 11` bound from Verstraëte's conjecture. -/
theorem eleven_mul_indepDominationNumber_le_four_mul_card_of_verstraete
    (hconj : VerstraeteCubicIndepDominationConjecture)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hg : 6 ≤ G.girth) :
    11 * G.indepDominationNumber ≤ 4 * Fintype.card V := by
  have h := three_mul_indepDominationNumber_le_of_verstraete hconj G hreg hg
  omega

end Verstraete

/-! ### 4. Goddard–Henning–Lyle–Southey Conjecture on Bipartite Cubic Graphs -/

section GoddardHenningLyleSouthey

/-- **Goddard–Henning–Lyle–Southey conjecture** (open problem; *Ann. Comb.* **16**, 2012): every
finite connected bipartite cubic simple graph not isomorphic to $K_{3,3}$ satisfies
$11 i(G) \le 4 |V(G)|$. -/
def GoddardHenningLyleSoutheyBipartiteCubicConjecture : Prop :=
  ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
    G.Connected → G.IsBipartite → G.IsRegularOfDegree 3 →
    IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
    11 * G.indepDominationNumber ≤ 4 * n

lemma goddardHenningLyleSoutheyBipartiteCubicConjecture_def :
    GoddardHenningLyleSoutheyBipartiteCubicConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.Connected → G.IsBipartite → G.IsRegularOfDegree 3 →
        IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
        11 * G.indepDominationNumber ≤ 4 * n := Iff.rfl

/-- Simp unfolding equivalence for `GoddardHenningLyleSoutheyBipartiteCubicConjecture`. -/
@[simp] theorem goddardHenningLyleSoutheyBipartiteCubicConjecture_iff :
    GoddardHenningLyleSoutheyBipartiteCubicConjecture ↔
      ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.Connected → G.IsBipartite → G.IsRegularOfDegree 3 →
        IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
        11 * G.indepDominationNumber ≤ 4 * n := Iff.rfl

/-- Equivalence of `GoddardHenningLyleSoutheyBipartiteCubicConjecture` across all finite vertex
types in `Type u`. -/
theorem goddardHenningLyleSoutheyBipartiteCubicConjecture_iff_fintype.{u} :
    GoddardHenningLyleSoutheyBipartiteCubicConjecture ↔
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → G.IsBipartite → G.IsRegularOfDegree 3 →
        IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3)) →
        11 * G.indepDominationNumber ≤ 4 * Fintype.card V := by
  refine ⟨fun h V _ G _ hconn hbip hreg hne ↦ ?_, fun h n G _ hconn hbip hreg hne ↦ ?_⟩
  · classical
    let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
    let iso : G ≃g H := G.overFinIso rfl
    have hconnH : H.Connected := iso.connected_iff.mp hconn
    have hbipH : H.IsBipartite := isBipartite_of_iso iso hbip
    have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
    have hneH : IsEmpty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
      ⟨fun iso' ↦ hne.false (iso.trans iso')⟩
    have hbound := h H hconnH hbipH hregH hneH
    rwa [iso.indepDominationNumber_eq]
  · classical
    let iso := uliftGraphIso.{u} G
    let _ : (SimpleGraph.comap (ULift.down : ULift.{u} (Fin n) → Fin n) G).LocallyFinite :=
      fun _ ↦ Fintype.ofFinite _
    have hbound := h _ (iso.symm.connected_iff.mp hconn) (isBipartite_of_iso iso.symm hbip)
      (isRegularOfDegree_iso_target iso.symm hreg) ⟨fun iso' ↦ hne.false (iso.symm.trans iso')⟩
    simpa [iso.indepDominationNumber_eq] using hbound

/-- Assuming `GoddardHenningLyleSoutheyBipartiteCubicConjecture`, every finite connected bipartite
cubic graph not isomorphic to $K_{3,3}$ satisfies
`11 * G.indepDominationNumber ≤ 4 * Fintype.card V`. -/
theorem eleven_mul_indepDominationNumber_le_four_mul_card_of_bipartite_cubic
    (hconj : GoddardHenningLyleSoutheyBipartiteCubicConjecture)
    {V : Type*} [Fintype V] (G : SimpleGraph V) [G.LocallyFinite]
    (hconn : G.Connected) (hbip : G.IsBipartite) (hreg : G.IsRegularOfDegree 3)
    (hne : IsEmpty (G ≃g completeBipartiteGraph (Fin 3) (Fin 3))) :
    11 * G.indepDominationNumber ≤ 4 * Fintype.card V := by
  classical
  let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g H := G.overFinIso rfl
  have hconnH : H.Connected := iso.connected_iff.mp hconn
  have hbipH : H.IsBipartite := isBipartite_of_iso iso hbip
  have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
  have hneH : IsEmpty (H ≃g completeBipartiteGraph (Fin 3) (Fin 3)) :=
    ⟨fun iso' ↦ hne.false (iso.trans iso')⟩
  have hbound := hconj H hconnH hbipH hregH hneH
  rwa [iso.indepDominationNumber_eq]

/-- Sharpness witness for excluding $K_{3,3}$ in
`GoddardHenningLyleSoutheyBipartiteCubicConjecture`: $K_{3,3}$ is connected, bipartite, and
`3`-regular, with $i(K_{3,3}) = 3$, violating $11 i(G) \le 4 |V(G)|$. -/
theorem not_eleven_mul_indepDominationNumber_le_four_mul_card_k33 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsBipartite ∧
    (let _ : (completeBipartiteGraph (Fin 3) (Fin 3)).LocallyFinite :=
       fun _ ↦ Fintype.ofFinite _
     (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3) ∧
    ¬ (11 * (completeBipartiteGraph (Fin 3) (Fin 3)).indepDominationNumber ≤
      4 * Fintype.card (Fin 3 ⊕ Fin 3)) := by
  let _ : (completeBipartiteGraph (Fin 3) (Fin 3)).LocallyFinite :=
    fun _ ↦ Fintype.ofFinite _
  refine ⟨connected_completeBipartiteGraph_fin (by decide),
    IsBipartite.completeBipartiteGraph (Fin 3) (Fin 3),
    isRegularOfDegree_completeBipartiteGraph_fin 3, ?_⟩
  rw [indepDominationNumber_completeBipartiteGraph_eq]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

end GoddardHenningLyleSouthey

/-! ### 5. O–West Cubic Domination-Ratio Question -/

section OWest

/-- **O–West cubic domination-ratio question** (open problem; O and West, *Graphs Combin.* **32**,
2016, 773–776): does there exist an order threshold $N_0$ such that every finite connected cubic
simple graph on $n \ge N_0$ vertices satisfies $4 i(G) \le 5 \gamma(G)$? -/
def OWestCubicDominationRatioQuestion : Prop :=
  ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
      G.Connected → G.IsRegularOfDegree 3 →
      4 * G.indepDominationNumber ≤ 5 * G.dominationNumber

lemma oWestCubicDominationRatioQuestion_def :
    OWestCubicDominationRatioQuestion ↔
      ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
          G.Connected → G.IsRegularOfDegree 3 →
          4 * G.indepDominationNumber ≤ 5 * G.dominationNumber := Iff.rfl

/-- Simp unfolding equivalence for `OWestCubicDominationRatioQuestion`. -/
@[simp] theorem oWestCubicDominationRatioQuestion_iff :
    OWestCubicDominationRatioQuestion ↔
      ∃ N₀ : ℕ, ∀ {n : ℕ}, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
          G.Connected → G.IsRegularOfDegree 3 →
          4 * G.indepDominationNumber ≤ 5 * G.dominationNumber := Iff.rfl

/-- Equivalence of `OWestCubicDominationRatioQuestion` across all finite vertex types in
`Type u`. -/
theorem oWestCubicDominationRatioQuestion_iff_fintype.{u} :
    OWestCubicDominationRatioQuestion ↔
      ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V], N₀ ≤ Fintype.card V →
        ∀ (G : SimpleGraph V) [G.LocallyFinite],
          G.Connected → G.IsRegularOfDegree 3 →
          4 * G.indepDominationNumber ≤ 5 * G.dominationNumber := by
  refine ⟨fun ⟨N₀, hN₀⟩ ↦ ⟨N₀, fun {V} _ hn G _ hconn hreg ↦ ?_⟩,
    fun ⟨N₀, hN₀⟩ ↦ ⟨N₀, fun {n} hn G _ hconn hreg ↦ ?_⟩⟩
  · classical
    let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
    let iso : G ≃g H := G.overFinIso rfl
    have hconnH : H.Connected := iso.connected_iff.mp hconn
    have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
    have hbound := hN₀ hn H hconnH hregH
    rwa [iso.indepDominationNumber_eq, iso.dominationNumber_eq]
  · classical
    let iso := uliftGraphIso.{u} G
    let _ : (SimpleGraph.comap (ULift.down : ULift.{u} (Fin n) → Fin n) G).LocallyFinite :=
      fun _ ↦ Fintype.ofFinite _
    have hbound := hN₀ (by simpa using hn) _ (iso.symm.connected_iff.mp hconn)
      (isRegularOfDegree_iso_target iso.symm hreg)
    rwa [iso.indepDominationNumber_eq, iso.dominationNumber_eq] at hbound

/-- Universe-polymorphic transfer of `OWestCubicDominationRatioQuestion` to arbitrary finite vertex
types `V : Type u`. -/
theorem exists_threshold_of_oWestCubicDominationRatioQuestion.{u}
    (hq : OWestCubicDominationRatioQuestion) :
    ∃ N₀ : ℕ, ∀ {V : Type u} [Fintype V], N₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [G.LocallyFinite],
        G.Connected → G.IsRegularOfDegree 3 →
        4 * G.indepDominationNumber ≤ 5 * G.dominationNumber := by
  obtain ⟨N₀, hN₀⟩ := hq
  refine ⟨N₀, fun {V} _ hn G _ hconn hreg ↦ ?_⟩
  classical
  let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
  let iso : G ≃g H := G.overFinIso rfl
  have hconnH : H.Connected := iso.connected_iff.mp hconn
  have hregH : H.IsRegularOfDegree 3 := isRegularOfDegree_iso_target iso hreg
  have hbound := hN₀ hn H hconnH hregH
  rwa [iso.indepDominationNumber_eq, iso.dominationNumber_eq]

/-- Small-order counterexample explaining why `OWestCubicDominationRatioQuestion` requires a
vertex-count threshold $N_0$: $K_{3,3}$ is connected and cubic on `6` vertices, with
$i(K_{3,3}) = 3$ and $\gamma(K_{3,3}) = 2$, so $4 i(K_{3,3}) = 12 > 10 = 5 \gamma(K_{3,3})$. -/
theorem not_four_mul_indepDominationNumber_le_five_mul_dominationNumber_k33 :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Connected ∧
    (let _ : (completeBipartiteGraph (Fin 3) (Fin 3)).LocallyFinite :=
       fun _ ↦ Fintype.ofFinite _
     (completeBipartiteGraph (Fin 3) (Fin 3)).IsRegularOfDegree 3) ∧
    ¬ (4 * (completeBipartiteGraph (Fin 3) (Fin 3)).indepDominationNumber ≤
      5 * (completeBipartiteGraph (Fin 3) (Fin 3)).dominationNumber) := by
  let _ : (completeBipartiteGraph (Fin 3) (Fin 3)).LocallyFinite :=
    fun _ ↦ Fintype.ofFinite _
  refine ⟨connected_completeBipartiteGraph_fin (by decide),
    isRegularOfDegree_completeBipartiteGraph_fin 3, ?_⟩
  rw [indepDominationNumber_completeBipartiteGraph_eq,
    dominationNumber_completeBipartiteGraph_eq_two (by decide)]
  omega

/-- Every threshold $N_0$ witnessing `OWestCubicDominationRatioQuestion` satisfies $7 \le N_0$. -/
theorem seven_le_of_oWestCubicDominationRatio_threshold {N₀ : ℕ}
    (hN₀ : ∀ {n : ℕ}, N₀ ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [G.LocallyFinite],
        G.Connected → G.IsRegularOfDegree 3 →
        4 * G.indepDominationNumber ≤ 5 * G.dominationNumber) :
    7 ≤ N₀ := by
  by_contra! hlt
  classical
  let K : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)
  let _ : K.LocallyFinite := fun _ ↦ Fintype.ofFinite _
  let H : SimpleGraph (Fin (Fintype.card (Fin 3 ⊕ Fin 3))) := K.overFin rfl
  let iso : K ≃g H := K.overFinIso rfl
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
  have hconnH : H.Connected :=
    iso.connected_iff.mp (connected_completeBipartiteGraph_fin (by decide))
  have hregH : H.IsRegularOfDegree 3 :=
    isRegularOfDegree_iso_target iso (isRegularOfDegree_completeBipartiteGraph_fin 3)
  have hbound := hN₀ (by omega : N₀ ≤ Fintype.card (Fin 3 ⊕ Fin 3)) H hconnH hregH
  rw [← iso.indepDominationNumber_eq, ← iso.dominationNumber_eq] at hbound
  exact not_four_mul_indepDominationNumber_le_five_mul_dominationNumber_k33.2.2 hbound

end OWest

/-! ### 6. Cubic $C_4$-Free $5/4$-Domination-Ratio Attainment Question -/

section CubicC4FreeDominationRatio

/-- **Cubic $C_4$-free $5/4$-domination-ratio attainment question** (open problem): does there
exist a nonempty finite cubic simple graph without `4`-cycles satisfying
$4 i(G) = 5 \gamma(G)$? -/
def ExistsCubicC4FreeDominationRatioFiveFourths : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
    G.IsRegularOfDegree 3 ∧ (cycleGraph 4).Free G ∧
    4 * G.indepDominationNumber = 5 * G.dominationNumber

lemma existsCubicC4FreeDominationRatioFiveFourths_def :
    ExistsCubicC4FreeDominationRatioFiveFourths ↔
      ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree 3 ∧ (cycleGraph 4).Free G ∧
        4 * G.indepDominationNumber = 5 * G.dominationNumber := Iff.rfl

/-- Simp unfolding equivalence for `ExistsCubicC4FreeDominationRatioFiveFourths`. -/
@[simp] theorem existsCubicC4FreeDominationRatioFiveFourths_iff :
    ExistsCubicC4FreeDominationRatioFiveFourths ↔
      ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)) (_ : G.LocallyFinite),
        G.IsRegularOfDegree 3 ∧ (cycleGraph 4).Free G ∧
        4 * G.indepDominationNumber = 5 * G.dominationNumber := Iff.rfl

/-- Universe-polymorphic characterization of `ExistsCubicC4FreeDominationRatioFiveFourths` across
all nonempty finite vertex types in `Type u`. -/
theorem existsCubicC4FreeDominationRatioFiveFourths_iff_univ.{u} :
    ExistsCubicC4FreeDominationRatioFiveFourths ↔
      ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (_ : G.LocallyFinite),
        G.IsRegularOfDegree 3 ∧ (cycleGraph 4).Free G ∧
        4 * G.indepDominationNumber = 5 * G.dominationNumber := by
  refine ⟨fun ⟨n, hnz, G, _, hreg, hfree, hratio⟩ ↦ ?_,
    fun ⟨V, _, hne, G, _, hreg, hfree, hratio⟩ ↦ ?_⟩
  · classical
    let iso := uliftGraphIso.{u} G
    let _ : (SimpleGraph.comap (ULift.down : ULift.{u} (Fin n) → Fin n) G).LocallyFinite :=
      fun _ ↦ Fintype.ofFinite _
    refine ⟨ULift.{u} (Fin n), inferInstance, ⟨ULift.up 0⟩, _, inferInstance,
      isRegularOfDegree_iso_target iso.symm hreg,
      (free_congr_right iso.symm).mp hfree, ?_⟩
    rw [iso.indepDominationNumber_eq, iso.dominationNumber_eq]
    exact hratio
  · classical
    let H : SimpleGraph (Fin (Fintype.card V)) := G.overFin rfl
    let iso : G ≃g H := G.overFinIso rfl
    have hnz : NeZero (Fintype.card V) := ⟨Fintype.card_ne_zero⟩
    refine ⟨Fintype.card V, hnz, H, inferInstance,
      isRegularOfDegree_iso_target iso hreg,
      (free_congr_right iso).mp hfree, ?_⟩
    rw [← iso.indepDominationNumber_eq, ← iso.dominationNumber_eq]
    exact hratio

/-- Any nonempty finite $C_4$-free cubic graph satisfying $4 i(G) = 5 \gamma(G)$ on a vertex type
in any universe witnesses `ExistsCubicC4FreeDominationRatioFiveFourths`. -/
theorem existsCubicC4FreeDominationRatioFiveFourths_of_witness
    {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) [G.LocallyFinite]
    (hreg : G.IsRegularOfDegree 3) (hfree : (cycleGraph 4).Free G)
    (hratio : 4 * G.indepDominationNumber = 5 * G.dominationNumber) :
    ExistsCubicC4FreeDominationRatioFiveFourths :=
  existsCubicC4FreeDominationRatioFiveFourths_iff_univ.mpr
    ⟨V, inferInstance, inferInstance, G, inferInstance, hreg, hfree, hratio⟩

end CubicC4FreeDominationRatio

end SimpleGraph
