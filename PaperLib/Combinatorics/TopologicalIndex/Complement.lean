/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations

import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Complement and Single-Edge Surgery for Zagreb Indices

Theory (under standard Lean axioms) of the Cauchy–Schwarz regularity defect, complement-graph
identities, and single-edge deletion/addition formulas for the first and second Zagreb indices on
finite simple graphs `G : SimpleGraph V`:

1. **Cauchy–Schwarz regularity characterization for $M_1(G)$**: exact variance-defect identity
   $\sum_{v \in V} (|V|\,d_v - 2|E|)^2 = |V|\,(|V|\,M_1(G) - 4|E|^2)$, the unconditional
   inequality $4|E|^2 \le |V|\,M_1(G)$, the equality characterization
   $|V|\,M_1(G) = 4|E|^2 \iff G.\mathrm{IsRegular}$ on nonempty graphs, and strict inequality
   $4|E|^2 < |V|\,M_1(G)$ for non-regular graphs.
2. **Complement-graph Zagreb identities (Das–Gutman 2004, Das–Xu–Nam 2015)**: edge-count
   conservation $|E(G)| + |E(G^c)| = \binom{|V|}{2}$, closed-form formulas for $M_1(G^c)$ and
   $M_2(G^c)$ in terms of $|V|$, $|E(G)|$, $M_1(G)$, and $M_2(G)$, and the Das–Xu–Nam
   difference identity $|V|\,M_2(G^c) - |E(G^c)|\,M_1(G^c) =
   (|V| - 2)\bigl(\tfrac{|V|}{2} M_1(G) - 2|E(G)|^2\bigr) + (|E(G)|\,M_1(G) - |V|\,M_2(G))$.
3. **Single-edge deletion and addition surgery & regular-graph reconstruction**: exact vertex
   degrees, edge counts, and $M_1$ formulas under `G.deleteEdges {s(u, v)}` and `G ⊔ edge u v`,
   closed-form $M_1$ and $M_2$ surgery formulas on $d$-regular graphs, complement regularity
   (`IsRegular.compl`), and isomorphism reconstruction for regular graphs from single-edge
   deletions (`IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso`).
4. **Concrete `[Nontrivial]` witnesses on `Fin 3` and `Fin 4`**: explicit Zagreb evaluations on
   `(⊤ : SimpleGraph (Fin 4))ᶜ`, `(⊤ : SimpleGraph (Fin 4)).deleteEdges {s(0, 1)}`, and strict
   Cauchy–Schwarz gap on `pathGraph 3`.

## Main declarations

- `SimpleGraph.sum_card_mul_degree_sub_two_mul_edges_sq`,
  `SimpleGraph.four_mul_card_edgeFinset_sq_le_card_mul_firstZagrebIndex`,
  `SimpleGraph.card_mul_firstZagrebIndex_eq_four_mul_sq_iff_isRegular`,
  `SimpleGraph.four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_of_not_isRegular`.
- `SimpleGraph.card_edgeFinset_add_card_edgeFinset_compl`, `SimpleGraph.card_edgeFinset_compl`,
  `SimpleGraph.firstZagrebIndex_compl`, `SimpleGraph.secondZagrebIndex_compl`,
  `SimpleGraph.card_mul_secondZagrebIndex_compl_sub`.
- `SimpleGraph.degree_deleteEdge_of_adj`, `SimpleGraph.card_edgeFinset_deleteEdge_of_adj`,
  `SimpleGraph.firstZagrebIndex_deleteEdge`, `SimpleGraph.degree_sup_edge_of_not_adj`,
  `SimpleGraph.card_edgeFinset_sup_edge_of_not_adj`, `SimpleGraph.firstZagrebIndex_sup_edge`,
  `SimpleGraph.IsRegularOfDegree.firstZagrebIndex_deleteEdge`,
  `SimpleGraph.IsRegularOfDegree.secondZagrebIndex_deleteEdge`,
  `SimpleGraph.IsRegularOfDegree.firstZagrebIndex_sup_edge`,
  `SimpleGraph.IsRegularOfDegree.secondZagrebIndex_sup_edge`,
  `SimpleGraph.IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso`, `SimpleGraph.IsRegular.compl`.
- `SimpleGraph.firstZagrebIndex_compl_top_fin_four`,
  `SimpleGraph.secondZagrebIndex_compl_top_fin_four`,
  `SimpleGraph.isRegular_compl_top_fin_four`,
  `SimpleGraph.firstZagrebIndex_top_deleteEdge_fin_four`,
  `SimpleGraph.secondZagrebIndex_top_deleteEdge_fin_four`,
  `SimpleGraph.firstZagrebIndex_cycleFour_sup_edge_fin_four`,
  `SimpleGraph.secondZagrebIndex_cycleFour_sup_edge_fin_four`,
  `SimpleGraph.four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_pathGraph_three`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Cauchy–Schwarz Regularity Characterization for `firstZagrebIndex` -/

section CauchySchwarzRegularity
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Exact variance-defect identity for the first Zagreb index:
`∑ v, (|V| * d_v - 2 * |E|)^2 = |V| * (|V| * M_1(G) - 4 * |E|^2)`. -/
theorem sum_card_mul_degree_sub_two_mul_edges_sq :
    ∑ v : V, ((Fintype.card V : ℝ) * (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 =
      (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) := by
  have hexp : ∀ v : V,
      ((Fintype.card V : ℝ) * (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 =
        (Fintype.card V : ℝ) ^ 2 * (G.degree v : ℝ) ^ 2 -
          4 * (Fintype.card V : ℝ) * (#G.edgeFinset : ℝ) * (G.degree v : ℝ) +
          4 * (#G.edgeFinset : ℝ) ^ 2 := fun _ ↦ by ring
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← G.firstZagrebIndex_eq_sum_degree_sq, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Cauchy–Schwarz lower bound: `4 * |E(G)|^2 ≤ |V| * M_1(G)`. -/
theorem four_mul_card_edgeFinset_sq_le_card_mul_firstZagrebIndex :
    4 * (#G.edgeFinset : ℝ) ^ 2 ≤ (Fintype.card V : ℝ) * G.firstZagrebIndex := by
  cases isEmpty_or_nonempty V
  · have hm : #G.edgeFinset = 0 :=
      Nat.le_zero.mp (by simpa using G.card_edgeFinset_le_card_choose_two)
    simp [hm]
  · have hnn : 0 ≤ (Fintype.card V : ℝ) *
        ((Fintype.card V : ℝ) * G.firstZagrebIndex - 4 * (#G.edgeFinset : ℝ) ^ 2) := by
      rw [← G.sum_card_mul_degree_sub_two_mul_edges_sq]
      exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    nlinarith

/-- On a nonempty finite graph, `|V| * M_1(G) = 4 * |E(G)|^2` if and only if `G` is regular. -/
theorem card_mul_firstZagrebIndex_eq_four_mul_sq_iff_isRegular [Nonempty V] :
    (Fintype.card V : ℝ) * G.firstZagrebIndex = 4 * (#G.edgeFinset : ℝ) ^ 2 ↔ G.IsRegular := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun h ↦ ?_, fun ⟨d, hd⟩ ↦ ?_⟩
  · have hsum : ∑ v : V,
        ((Fintype.card V : ℝ) * (G.degree v : ℝ) - 2 * (#G.edgeFinset : ℝ)) ^ 2 = 0 := by
      rw [G.sum_card_mul_degree_sub_two_mul_edges_sq, h, sub_self, mul_zero]
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hsum
    have hdeg : ∀ v : V, (Fintype.card V : ℝ) * (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) :=
      fun v ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hsum v (Finset.mem_univ v)))
    obtain ⟨v₀⟩ := ‹Nonempty V›
    refine ⟨G.degree v₀, fun v ↦ Nat.cast_injective (R := ℝ) ?_⟩
    exact mul_left_cancel₀ hne ((hdeg v).trans (hdeg v₀).symm)
  · have h2m : (Fintype.card V : ℝ) * (d : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
      have hs := G.sum_degrees_eq_twice_card_edges
      simp only [hd.degree_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      exact_mod_cast hs
    rw [hd.firstZagrebIndex_eq]
    calc (Fintype.card V : ℝ) * ((#G.edgeFinset : ℝ) * (2 * (d : ℝ)))
        = 2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) * (d : ℝ)) := by ring
      _ = 2 * (#G.edgeFinset : ℝ) * (2 * (#G.edgeFinset : ℝ)) := by rw [h2m]
      _ = 4 * (#G.edgeFinset : ℝ) ^ 2 := by ring

/-- Strict Cauchy–Schwarz gap: if `G` is not regular, then `4 * |E(G)|^2 < |V| * M_1(G)`. -/
theorem four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_of_not_isRegular
    (h : ¬ G.IsRegular) :
    4 * (#G.edgeFinset : ℝ) ^ 2 < (Fintype.card V : ℝ) * G.firstZagrebIndex := by
  have : Nonempty V := by
    by_contra! hempty
    let _ := hempty
    exact h ⟨0, IsRegularOfDegree.of_isEmpty⟩
  refine lt_of_le_of_ne G.four_mul_card_edgeFinset_sq_le_card_mul_firstZagrebIndex ?_
  intro heq
  exact h (G.card_mul_firstZagrebIndex_eq_four_mul_sq_iff_isRegular.mp heq.symm)

end CauchySchwarzRegularity

/-! ### 2. Complement Graph Zagreb Index Identities -/

section ComplementZagreb
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma edgeFinset_union_compl :
    G.edgeFinset ∪ Gᶜ.edgeFinset = (⊤ : SimpleGraph V).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v => by_cases h : G.Adj u v <;> simp [h, G.ne_of_adj]

private lemma disjoint_edgeFinset_compl : Disjoint G.edgeFinset Gᶜ.edgeFinset := by
  rw [Finset.disjoint_left]
  intro e
  induction e using Sym2.ind with
  | _ u v => by_cases h : G.Adj u v <;> simp [h]

private lemma nat_choose_two_cast (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | k
  · simp
  · rw [Nat.choose_two_right]
    simp only [Nat.add_sub_cancel]
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have hdiv : (m + m + 1) * (m + m) / 2 = (m + m + 1) * m := by
        rw [show (m + m + 1) * (m + m) = ((m + m + 1) * m) * 2 by ring,
          Nat.mul_div_cancel _ zero_lt_two]
      rw [hdiv]
      push_cast
      ring
    · have hdiv : (2 * m + 1 + 1) * (2 * m + 1) / 2 = (m + 1) * (2 * m + 1) := by
        rw [show (2 * m + 1 + 1) * (2 * m + 1) = ((m + 1) * (2 * m + 1)) * 2 by ring,
          Nat.mul_div_cancel _ zero_lt_two]
      rw [hdiv]
      push_cast
      ring

private lemma degree_compl_cast (v : V) :
    (Gᶜ.degree v : ℝ) = (Fintype.card V : ℝ) - 1 - (G.degree v : ℝ) := by
  have hle : G.degree v ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  rw [G.degree_compl, Nat.cast_sub hle, Nat.cast_sub hpos, Nat.cast_one]

private lemma edgeWeightSum_add_edgeWeightSum_compl (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    G.symEdgeWeightSum w hw + Gᶜ.symEdgeWeightSum w hw =
      (⊤ : SimpleGraph V).symEdgeWeightSum w hw := by
  rw [edgeWeightSum_def, edgeWeightSum_def, edgeWeightSum_def,
    ← Finset.sum_union G.disjoint_edgeFinset_compl, G.edgeFinset_union_compl]

private lemma two_mul_edgeWeightSum_top (w : V → V → ℝ) (hw : ∀ u v, w u v = w v u) :
    2 * (⊤ : SimpleGraph V).symEdgeWeightSum w hw =
      (∑ u : V, ∑ v : V, w u v) - ∑ u : V, w u u := by
  have hdart : ∑ d : (⊤ : SimpleGraph V).Dart, w d.fst d.snd =
      2 * (⊤ : SimpleGraph V).symEdgeWeightSum w hw := by
    rw [edgeWeightSum_def, ← Finset.sum_fiberwise_of_maps_to (g := Dart.edge)
      (t := (⊤ : SimpleGraph V).edgeFinset)
      (fun d _ ↦ (⊤ : SimpleGraph V).mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : (⊤ : SimpleGraph V).Adj u v := (⊤ : SimpleGraph V).mem_edgeFinset.mp he
      have hpair : (Finset.univ.filter fun d : (⊤ : SimpleGraph V).Dart ↦ d.edge = s(u, v)) =
          {⟨(u, v), huv⟩, ⟨(v, u), huv.symm⟩} := by
        ext ⟨⟨a, b⟩, hab⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (h | h)
          · cases h; rfl
          · cases h; exact Sym2.eq_swap
      have hne : (⟨(u, v), huv⟩ : (⊤ : SimpleGraph V).Dart) ≠ ⟨(v, u), huv.symm⟩ := fun h ↦
        (⊤ : SimpleGraph V).ne_of_adj huv (congrArg (fun d : (⊤ : SimpleGraph V).Dart ↦ d.fst) h)
      rw [hpair, Finset.sum_pair hne, hw v u, two_mul]
      rfl
  have hfst : ∑ d : (⊤ : SimpleGraph V).Dart, w d.fst d.snd =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, w u v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : (⊤ : SimpleGraph V).Dart ↦ d.fst)
      (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    refine Finset.sum_bij (fun d _ ↦ d.snd)
      (fun d hd ↦ Finset.mem_erase.mpr ⟨((⊤ : SimpleGraph V).ne_of_adj
        (by simpa [(Finset.mem_filter.mp hd).2] using d.adj)).symm, Finset.mem_univ _⟩)
      (fun d₁ hd₁ d₂ hd₂ hsnd ↦ by
        have hf₁ : d₁.fst = u := (Finset.mem_filter.mp hd₁).2
        have hf₂ : d₂.fst = u := (Finset.mem_filter.mp hd₂).2
        rcases d₁ with ⟨⟨a₁, b₁⟩, _⟩; rcases d₂ with ⟨⟨a₂, b₂⟩, _⟩
        change a₁ = u at hf₁; change a₂ = u at hf₂; change b₁ = b₂ at hsnd
        subst hf₁ hf₂ hsnd; rfl)
      (fun v hv ↦ ⟨⟨(u, v), (Finset.mem_erase.mp hv).1.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2])
  have hdiag : (∑ u : V, w u u) + ∑ u : V, ∑ v ∈ Finset.univ.erase u, w u v =
      ∑ u : V, ∑ v : V, w u v := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.add_sum_erase Finset.univ (w u) (Finset.mem_univ u)
  linarith

/-- Edge-count conservation between a graph and its complement:
`|E(G)| + |E(G^c)| = choose(|V|, 2)`. -/
theorem card_edgeFinset_add_card_edgeFinset_compl :
    #G.edgeFinset + #Gᶜ.edgeFinset = (Fintype.card V).choose 2 := by
  rw [← Finset.card_union_of_disjoint G.disjoint_edgeFinset_compl, G.edgeFinset_union_compl,
    card_edgeFinset_top_eq_card_choose_two]

/-- Complement edge count in `ℝ`: `|E(G^c)| = choose(|V|, 2) - |E(G)|`. -/
theorem card_edgeFinset_compl :
    (#Gᶜ.edgeFinset : ℝ) = ((Fintype.card V).choose 2 : ℝ) - (#G.edgeFinset : ℝ) := by
  have h : (#G.edgeFinset : ℝ) + (#Gᶜ.edgeFinset : ℝ) = ((Fintype.card V).choose 2 : ℝ) := by
    exact_mod_cast G.card_edgeFinset_add_card_edgeFinset_compl
  linarith

/-- First Zagreb index of the complement graph (Das–Gutman 2004):
`M_1(G^c) = |V| * (|V| - 1)^2 - 4 * |E(G)| * (|V| - 1) + M_1(G)`. -/
theorem firstZagrebIndex_compl :
    Gᶜ.firstZagrebIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 -
        4 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) + G.firstZagrebIndex := by
  rw [Gᶜ.firstZagrebIndex_eq_sum_degree_sq]
  have hexp : ∀ v : V, (Gᶜ.degree v : ℝ) ^ 2 =
      ((Fintype.card V : ℝ) - 1) ^ 2 - 2 * ((Fintype.card V : ℝ) - 1) * (G.degree v : ℝ) +
        (G.degree v : ℝ) ^ 2 := fun v ↦ by
    rw [G.degree_compl_cast v]
    ring
  have hsum : ∑ v : V, (G.degree v : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← G.firstZagrebIndex_eq_sum_degree_sq, hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Second Zagreb index of the complement graph (Das–Gutman 2004):
`M_2(G^c) = |V|*(|V|-1)^3/2 - 3*|E|*(|V|-1)^2 + 2*|E|^2 + (|V| - 3/2)*M_1(G) - M_2(G)`. -/
theorem secondZagrebIndex_compl :
    Gᶜ.secondZagrebIndex =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 3 / 2 -
        3 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) ^ 2 +
        2 * (#G.edgeFinset : ℝ) ^ 2 +
        ((Fintype.card V : ℝ) - 3 / 2) * G.firstZagrebIndex - G.secondZagrebIndex := by
  have hsum_deg : ∑ u : V, (G.degree u : ℝ) = 2 * (#G.edgeFinset : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have htop_add : (⊤ : SimpleGraph V).symEdgeWeightSum
      (fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ)) (fun _ _ ↦ add_comm _ _) =
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) := by
    rw [(⊤ : SimpleGraph V).edgeWeightSum_add_eq_sum_degree_mul (fun u ↦ (G.degree u : ℝ))]
    have hterm : ∀ u : V, ((⊤ : SimpleGraph V).degree u : ℝ) * (G.degree u : ℝ) =
        ((Fintype.card V : ℝ) - 1) * (G.degree u : ℝ) := fun u ↦ by
      have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr ⟨u⟩
      rw [complete_graph_degree u, Nat.cast_sub hpos, Nat.cast_one]
    simp_rw [hterm, ← Finset.mul_sum, hsum_deg]
    ring
  have hcompl_add : Gᶜ.symEdgeWeightSum (fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ))
      (fun _ _ ↦ add_comm _ _) =
      2 * (#G.edgeFinset : ℝ) * ((Fintype.card V : ℝ) - 1) - G.firstZagrebIndex := by
    have h := G.edgeWeightSum_add_edgeWeightSum_compl
      (fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ)) (fun _ _ ↦ add_comm _ _)
    have hG1 : G.symEdgeWeightSum (fun u v ↦ (G.degree u : ℝ) + (G.degree v : ℝ))
        (fun _ _ ↦ add_comm _ _) = G.firstZagrebIndex := rfl
    rw [htop_add, hG1] at h
    linarith
  have htop_mul : (⊤ : SimpleGraph V).symEdgeWeightSum
      (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ)) (fun _ _ ↦ mul_comm _ _) =
      2 * (#G.edgeFinset : ℝ) ^ 2 - G.firstZagrebIndex / 2 := by
    have h2 := two_mul_edgeWeightSum_top
      (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ)) (fun _ _ ↦ mul_comm _ _)
    have hdiag : ∑ u : V, (G.degree u : ℝ) * (G.degree u : ℝ) = G.firstZagrebIndex := by
      rw [G.firstZagrebIndex_eq_sum_degree_sq]
      exact Finset.sum_congr rfl fun u _ ↦ (sq (G.degree u : ℝ)).symm
    have hpairs : ∑ u : V, ∑ v : V, (G.degree u : ℝ) * (G.degree v : ℝ) =
        4 * (#G.edgeFinset : ℝ) ^ 2 := by
      rw [← Finset.sum_mul_sum, hsum_deg]
      ring
    linarith
  have hcompl_mul : Gᶜ.symEdgeWeightSum (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ))
      (fun _ _ ↦ mul_comm _ _) =
      2 * (#G.edgeFinset : ℝ) ^ 2 - G.firstZagrebIndex / 2 - G.secondZagrebIndex := by
    have h := G.edgeWeightSum_add_edgeWeightSum_compl
      (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ)) (fun _ _ ↦ mul_comm _ _)
    have hG2 : G.symEdgeWeightSum (fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ))
        (fun _ _ ↦ mul_comm _ _) = G.secondZagrebIndex := rfl
    rw [htop_mul, hG2] at h
    linarith
  have hcongr : Gᶜ.secondZagrebIndex = Gᶜ.symEdgeWeightSum
      (fun u v ↦ ((Fintype.card V : ℝ) - 1) ^ 2 +
        (-((Fintype.card V : ℝ) - 1)) * ((G.degree u : ℝ) + (G.degree v : ℝ)) +
        (G.degree u : ℝ) * (G.degree v : ℝ))
      (fun u v ↦ by rw [add_comm (G.degree u : ℝ), mul_comm (G.degree u : ℝ)]) := by
    rw [secondZagrebIndex_def, edgeDegreeSum_def]
    refine Gᶜ.edgeWeightSum_congr _ _ fun u v _ ↦ ?_
    rw [G.degree_compl_cast u, G.degree_compl_cast v]
    ring
  rw [hcongr,
    Gᶜ.edgeWeightSum_add
      (w₁ := fun u v ↦ ((Fintype.card V : ℝ) - 1) ^ 2 +
        (-((Fintype.card V : ℝ) - 1)) * ((G.degree u : ℝ) + (G.degree v : ℝ)))
      (w₂ := fun u v ↦ (G.degree u : ℝ) * (G.degree v : ℝ))
      (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]) (fun _ _ ↦ mul_comm _ _),
    Gᶜ.edgeWeightSum_add
      (w₁ := fun _ _ ↦ ((Fintype.card V : ℝ) - 1) ^ 2)
      (w₂ := fun u v ↦ (-((Fintype.card V : ℝ) - 1)) * ((G.degree u : ℝ) + (G.degree v : ℝ)))
      (fun _ _ ↦ rfl) (fun u v ↦ by rw [add_comm (G.degree u : ℝ)]),
    Gᶜ.edgeWeightSum_const,
    Gᶜ.edgeWeightSum_mul_left (-((Fintype.card V : ℝ) - 1)) (fun _ _ ↦ add_comm _ _),
    G.card_edgeFinset_compl, nat_choose_two_cast, hcompl_add, hcompl_mul]
  ring

/-- Das–Xu–Nam (2015) identity comparing `|V| * M_2(G^c) - |E(G^c)| * M_1(G^c)` with
`|E(G)| * M_1(G) - |V| * M_2(G)` and the Cauchy–Schwarz regularity defect. -/
theorem card_mul_secondZagrebIndex_compl_sub :
    (Fintype.card V : ℝ) * Gᶜ.secondZagrebIndex -
        (#Gᶜ.edgeFinset : ℝ) * Gᶜ.firstZagrebIndex =
      ((Fintype.card V : ℝ) - 2) *
        ((Fintype.card V : ℝ) / 2 * G.firstZagrebIndex - 2 * (#G.edgeFinset : ℝ) ^ 2) +
        ((#G.edgeFinset : ℝ) * G.firstZagrebIndex -
          (Fintype.card V : ℝ) * G.secondZagrebIndex) := by
  rw [G.secondZagrebIndex_compl, G.firstZagrebIndex_compl, G.card_edgeFinset_compl,
    nat_choose_two_cast]
  ring

end ComplementZagreb

/-! ### 3. Single-Edge Deletion, Single-Edge Addition, and Regular Reconstruction -/

section EdgeSurgery
variable {V : Type*}

private lemma neighborFinset_deleteEdge_eq_erase [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).neighborFinset u = (G.neighborFinset u).erase v := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, Finset.mem_erase,
    ne_comm (a := y) (b := v)]
  rw [and_comm (a := v ≠ y)]
  refine and_congr_right fun _ ↦ ?_
  rw [not_iff_not, Sym2.eq_iff]
  have hne : u ≠ v := G.ne_of_adj huv
  aesop

private lemma neighborFinset_deleteEdge_of_ne [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (G.deleteEdges {s(u, v)}).neighborFinset x = G.neighborFinset x := by
  ext y
  simp only [mem_neighborFinset, deleteEdges_adj, Set.mem_singleton_iff, and_iff_left_iff_imp]
  intro _ h
  rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact hxu rfl
  · exact hxv rfl

/-- Vertex degrees after deleting an edge `s(u, v)` from `G`. -/
theorem degree_deleteEdge_of_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) (x : V) :
    (G.deleteEdges {s(u, v)}).degree x =
      if x = u ∨ x = v then G.degree x - 1 else G.degree x := by
  rcases eq_or_ne x u with rfl | hxu
  · simp [← card_neighborFinset_eq_degree, G.neighborFinset_deleteEdge_eq_erase huv,
      Finset.card_erase_of_mem ((G.mem_neighborFinset x v).mpr huv)]
  · rcases eq_or_ne x v with rfl | hxv
    · have hswap : (G.deleteEdges {s(u, x)}).neighborFinset x =
          (G.neighborFinset x).erase u := by
        rw [Sym2.eq_swap]
        exact G.neighborFinset_deleteEdge_eq_erase huv.symm
      simp [hxu, ← card_neighborFinset_eq_degree, hswap,
        Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr huv.symm)]
    · simp [hxu, hxv, ← card_neighborFinset_eq_degree, G.neighborFinset_deleteEdge_of_ne hxu hxv]

/-- Edge count after deleting an edge `s(u, v)` from `G`. -/
theorem card_edgeFinset_deleteEdge_of_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    #(G.deleteEdges {s(u, v)}).edgeFinset = #G.edgeFinset - 1 := by
  have hset : (G.deleteEdges {s(u, v)}).edgeFinset = G.edgeFinset.erase s(u, v) := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp [Finset.mem_erase, and_comm]
  rw [hset, Finset.card_erase_of_mem (G.mem_edgeFinset.mpr huv)]

private lemma neighborFinset_sup_edge_eq_insert_left [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    (G ⊔ edge u v).neighborFinset u = insert v (G.neighborFinset u) := by
  ext y
  simp only [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert]
  aesop

private lemma neighborFinset_sup_edge_eq_insert_right [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) :
    (G ⊔ edge u v).neighborFinset v = insert u (G.neighborFinset v) := by
  ext y
  simp only [mem_neighborFinset, sup_adj, edge_adj, Finset.mem_insert]
  aesop

private lemma neighborFinset_sup_edge_of_ne [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (hxu : x ≠ u) (hxv : x ≠ v) :
    (G ⊔ edge u v).neighborFinset x = G.neighborFinset x := by
  ext y
  simp only [mem_neighborFinset, sup_adj, edge_adj, or_iff_left_iff_imp]
  aesop

/-- Vertex degrees after adding a non-edge `edge u v` to `G`. -/
theorem degree_sup_edge_of_not_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) (x : V) :
    (G ⊔ edge u v).degree x =
      if x = u ∨ x = v then G.degree x + 1 else G.degree x := by
  rcases eq_or_ne x u with rfl | hxu
  · rw [← card_neighborFinset_eq_degree, G.neighborFinset_sup_edge_eq_insert_left hne,
      Finset.card_insert_of_notMem ((G.mem_neighborFinset x v).not.mpr huv)]
    simp
  · rcases eq_or_ne x v with rfl | hxv
    · rw [← card_neighborFinset_eq_degree, G.neighborFinset_sup_edge_eq_insert_right hne,
        Finset.card_insert_of_notMem ((G.mem_neighborFinset x u).not.mpr (fun h ↦ huv h.symm))]
      simp [hxu]
    · simp [hxu, hxv, ← card_neighborFinset_eq_degree, G.neighborFinset_sup_edge_of_ne hxu hxv]

/-- Edge count after adding a non-edge `edge u v` to `G`. -/
theorem card_edgeFinset_sup_edge_of_not_adj [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    #(G ⊔ edge u v).edgeFinset = #G.edgeFinset + 1 := by
  have hset : (G ⊔ edge u v).edgeFinset = insert s(u, v) G.edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp; aesop
  rw [hset, Finset.card_insert_of_notMem (by simpa using huv)]

private lemma sum_sub_eq_of_eq_on_ne [Fintype V] (f g : V → ℝ)
    {u v : V} (huv : u ≠ v) (heq : ∀ x : V, x ≠ u → x ≠ v → f x = g x) :
    (∑ x : V, f x) - (∑ x : V, g x) = (f u - g u) + (f v - g v) := by
  classical
  rw [← Finset.sum_sub_distrib, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.add_sum_erase (Finset.univ.erase u) _ (Finset.mem_erase.mpr ⟨huv.symm,
      Finset.mem_univ v⟩)]
  have hzero : ∑ x ∈ (Finset.univ.erase u).erase v, (f x - g x) = 0 :=
    Finset.sum_eq_zero fun x hx ↦ by
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      exact sub_eq_zero.mpr (heq x hx.2.1 hx.1)
  rw [hzero, add_zero]

/-- First Zagreb index after deleting an edge `s(u, v)`:
`M_1(G - uv) = M_1(G) - 2 * (d_u + d_v) + 2`. -/
theorem firstZagrebIndex_deleteEdge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).firstZagrebIndex =
      G.firstZagrebIndex - 2 * ((G.degree u : ℝ) + (G.degree v : ℝ)) + 2 := by
  rw [(G.deleteEdges {s(u, v)}).firstZagrebIndex_eq_sum_degree_sq,
    G.firstZagrebIndex_eq_sum_degree_sq]
  have hne : u ≠ v := G.ne_of_adj huv
  have hu1 : 1 ≤ G.degree u := huv.degree_pos_left
  have hv1 : 1 ≤ G.degree v := huv.symm.degree_pos_left
  have hdiff := sum_sub_eq_of_eq_on_ne
    (fun x : V ↦ ((G.deleteEdges {s(u, v)}).degree x : ℝ) ^ 2)
    (fun x : V ↦ (G.degree x : ℝ) ^ 2) hne fun x hxu hxv ↦ by
      have hnot : ¬ (x = u ∨ x = v) := not_or.mpr ⟨hxu, hxv⟩
      simp [G.degree_deleteEdge_of_adj huv x, hnot]
  rw [G.degree_deleteEdge_of_adj huv u, G.degree_deleteEdge_of_adj huv v] at hdiff
  simp only [true_or, or_true, ↓reduceIte] at hdiff
  rw [Nat.cast_sub hu1, Nat.cast_sub hv1, Nat.cast_one] at hdiff
  linarith

/-- First Zagreb index after adding a non-edge `edge u v`:
`M_1(G + uv) = M_1(G) + 2 * (d_u + d_v) + 2`. -/
theorem firstZagrebIndex_sup_edge [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    (G ⊔ edge u v).firstZagrebIndex =
      G.firstZagrebIndex + 2 * ((G.degree u : ℝ) + (G.degree v : ℝ)) + 2 := by
  rw [(G ⊔ edge u v).firstZagrebIndex_eq_sum_degree_sq, G.firstZagrebIndex_eq_sum_degree_sq]
  have hdiff := sum_sub_eq_of_eq_on_ne
    (fun x : V ↦ ((G ⊔ edge u v).degree x : ℝ) ^ 2)
    (fun x : V ↦ (G.degree x : ℝ) ^ 2) hne fun x hxu hxv ↦ by
      have hnot : ¬ (x = u ∨ x = v) := not_or.mpr ⟨hxu, hxv⟩
      simp [G.degree_sup_edge_of_not_adj hne huv x, hnot]
  rw [G.degree_sup_edge_of_not_adj hne huv u, G.degree_sup_edge_of_not_adj hne huv v] at hdiff
  simp only [true_or, or_true, ↓reduceIte, Nat.cast_add, Nat.cast_one] at hdiff
  linarith

private lemma secondZagrebIndex_eq_of_degree_add [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) [DecidableRel H.Adj] (d : ℕ) (c : ℝ) {u v : V} (huv : u ≠ v)
    (hdeg : ∀ x : V, (H.degree x : ℝ) = (d : ℝ) + if x = u ∨ x = v then c else 0) :
    H.secondZagrebIndex = (#H.edgeFinset : ℝ) * (d : ℝ) ^ 2 +
      (d : ℝ) * (2 * ((d : ℝ) + c) * c) + (if H.Adj u v then c ^ 2 else 0) := by
  let δ : V → ℝ := fun x ↦ if x = u ∨ x = v then c else 0
  have hcongr : H.secondZagrebIndex = H.symEdgeWeightSum
      (fun x y ↦ (d : ℝ) ^ 2 + (d : ℝ) * (δ x + δ y) + δ x * δ y)
      (fun x y ↦ by rw [add_comm (δ x), mul_comm (δ x)]) := by
    rw [secondZagrebIndex_def, edgeDegreeSum_def]
    refine H.edgeWeightSum_congr _ _ fun x y _ ↦ ?_
    rw [hdeg x, hdeg y]
    change ((d : ℝ) + δ x) * ((d : ℝ) + δ y) = (d : ℝ) ^ 2 + (d : ℝ) * (δ x + δ y) + δ x * δ y
    ring
  have hlinear : H.symEdgeWeightSum (fun x y ↦ δ x + δ y) (fun _ _ ↦ add_comm _ _) =
      2 * ((d : ℝ) + c) * c := by
    rw [H.edgeWeightSum_add_eq_sum_degree_mul δ]
    have hsum : ∑ x : V, (H.degree x : ℝ) * δ x =
        (H.degree u : ℝ) * δ u + (H.degree v : ℝ) * δ v := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u),
        ← Finset.add_sum_erase (Finset.univ.erase u) _
          (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩)]
      have hz : ∑ x ∈ (Finset.univ.erase u).erase v, (H.degree x : ℝ) * δ x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          rw [Finset.mem_erase, Finset.mem_erase] at hx
          simp [δ, hx.2.1, hx.1]
      rw [hz, add_zero]
    rw [hsum, hdeg u, hdeg v]
    simp only [δ, true_or, or_true, ↓reduceIte]
    ring
  have hquad : H.symEdgeWeightSum (fun x y ↦ δ x * δ y) (fun _ _ ↦ mul_comm _ _) =
      if H.Adj u v then c ^ 2 else 0 := by
    rw [edgeWeightSum_def]
    have hterm : ∀ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun x y ↦ δ x * δ y, fun _ _ ↦ mul_comm _ _⟩ e =
          if e = s(u, v) then c ^ 2 else 0 := fun e he ↦ by
      induction e using Sym2.ind with
      | _ x y =>
        have hxy : x ≠ y := H.ne_of_adj (H.mem_edgeFinset.mp he)
        by_cases h1 : x = u ∨ x = v <;> by_cases h2 : y = u ∨ y = v
        · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact absurd rfl hxy
          · simp [δ, sq]
          · simp [δ, Sym2.eq_swap, sq]
          · exact absurd rfl hxy
        · have hne : s(x, y) ≠ s(u, v) := fun h ↦
            h2 (by rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp)
          simp [δ, h2, hne]
        · have hne : s(x, y) ≠ s(u, v) := fun h ↦
            h1 (by rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
          simp [δ, h1, hne]
        · have hne : s(x, y) ≠ s(u, v) := fun h ↦
            h1 (by rcases Sym2.eq_iff.mp h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
          simp [δ, h1, hne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    by_cases hadj : H.Adj u v <;> simp [hadj]
  rw [hcongr,
    H.edgeWeightSum_add
      (w₁ := fun x y ↦ (d : ℝ) ^ 2 + (d : ℝ) * (δ x + δ y))
      (w₂ := fun x y ↦ δ x * δ y)
      (fun x y ↦ by rw [add_comm (δ x)]) (fun _ _ ↦ mul_comm _ _),
    H.edgeWeightSum_add
      (w₁ := fun _ _ ↦ (d : ℝ) ^ 2)
      (w₂ := fun x y ↦ (d : ℝ) * (δ x + δ y))
      (fun _ _ ↦ rfl) (fun x y ↦ by rw [add_comm (δ x)]),
    H.edgeWeightSum_const, H.edgeWeightSum_mul_left (d : ℝ) (fun _ _ ↦ add_comm _ _),
    hlinear, hquad]

/-- First Zagreb index after deleting an edge from a `d`-regular graph. -/
theorem IsRegularOfDegree.firstZagrebIndex_deleteEdge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).firstZagrebIndex =
      (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) - 4 * (d : ℝ) + 2 := by
  rw [G.firstZagrebIndex_deleteEdge huv, h.firstZagrebIndex_eq, h u, h v]
  ring

/-- Second Zagreb index after deleting an edge from a `d`-regular graph. -/
theorem IsRegularOfDegree.secondZagrebIndex_deleteEdge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    {u v : V} (huv : G.Adj u v) :
    (G.deleteEdges {s(u, v)}).secondZagrebIndex =
      (#G.edgeFinset : ℝ) * (d : ℝ) ^ 2 - 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) := by
  have hd1 : 1 ≤ d := by rw [← h u]; exact huv.degree_pos_left
  have hm1 : 1 ≤ #G.edgeFinset := Finset.card_pos.mpr ⟨s(u, v), G.mem_edgeFinset.mpr huv⟩
  have hdeg : ∀ x : V, ((G.deleteEdges {s(u, v)}).degree x : ℝ) =
      (d : ℝ) + if x = u ∨ x = v then (-1 : ℝ) else 0 := fun x ↦ by
    rw [G.degree_deleteEdge_of_adj huv x, h x]
    split_ifs
    · rw [Nat.cast_sub hd1, Nat.cast_one]; ring
    · simp
  have h2 := secondZagrebIndex_eq_of_degree_add (G.deleteEdges {s(u, v)}) d (-1)
    (G.ne_of_adj huv) hdeg
  have hnadj : ¬ (G.deleteEdges {s(u, v)}).Adj u v := by simp
  have hcard : ∀ inst : Fintype (G.deleteEdges {s(u, v)}).edgeSet,
      @Finset.card _ (@SimpleGraph.edgeFinset V (G.deleteEdges {s(u, v)}) inst) =
        #G.edgeFinset - 1 := fun inst ↦ by
    convert G.card_edgeFinset_deleteEdge_of_adj huv
  simp only [hnadj, ↓reduceIte] at h2
  rw [hcard _, Nat.cast_sub hm1, Nat.cast_one] at h2
  rw [h2]
  ring

/-- First Zagreb index after adding a non-edge to a `d`-regular graph. -/
theorem IsRegularOfDegree.firstZagrebIndex_sup_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    (G ⊔ edge u v).firstZagrebIndex =
      (#G.edgeFinset : ℝ) * (2 * (d : ℝ)) + 4 * (d : ℝ) + 2 := by
  rw [G.firstZagrebIndex_sup_edge hne huv, h.firstZagrebIndex_eq, h u, h v]
  ring

/-- Second Zagreb index after adding a non-edge to a `d`-regular graph. -/
theorem IsRegularOfDegree.secondZagrebIndex_sup_edge [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d)
    {u v : V} (hne : u ≠ v) (huv : ¬ G.Adj u v) :
    (G ⊔ edge u v).secondZagrebIndex =
      (#G.edgeFinset : ℝ) * (d : ℝ) ^ 2 + 3 * (d : ℝ) ^ 2 + 2 * (d : ℝ) + 1 := by
  have hdeg : ∀ x : V, ((G ⊔ edge u v).degree x : ℝ) =
      (d : ℝ) + if x = u ∨ x = v then (1 : ℝ) else 0 := fun x ↦ by
    rw [G.degree_sup_edge_of_not_adj hne huv x, h x]
    split_ifs <;> simp
  have h2 := secondZagrebIndex_eq_of_degree_add (G ⊔ edge u v) d 1 hne hdeg
  have hadj : (G ⊔ edge u v).Adj u v :=
    Or.inr ((edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hne⟩)
  have hcard : ∀ inst : Fintype (G ⊔ edge u v).edgeSet,
      @Finset.card _ (@SimpleGraph.edgeFinset V (G ⊔ edge u v) inst) =
        #G.edgeFinset + 1 := fun inst ↦ by
    convert G.card_edgeFinset_sup_edge_of_not_adj hne huv
  simp only [hadj, ↓reduceIte] at h2
  rw [hcard _, Nat.cast_add, Nat.cast_one] at h2
  rw [h2]
  ring

/-- The complement of a regular finite simple graph is regular. -/
theorem IsRegular.compl [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.IsRegular) : Gᶜ.IsRegular :=
  let ⟨k, hk⟩ := h; ⟨Fintype.card V - 1 - k, hk.compl⟩

/-- Regular-graph reconstruction from single-edge deletion: if `G₁` (`r₁`-regular, `1 ≤ r₁`) and
`G₂` (`r₂`-regular, `1 ≤ r₂`) on `|V| > 3` vertices have isomorphic single-edge deletions
`G₁ - u₁v₁ ≃g G₂ - u₂v₂`, then `G₁ ≃g G₂`. -/
theorem IsRegularOfDegree.nonempty_iso_of_deleteEdge_iso [Fintype V]
    {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] {r₁ r₂ : ℕ}
    (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) (hcard : 3 < Fintype.card V)
    (hreg₁ : G₁.IsRegularOfDegree r₁) (hreg₂ : G₂.IsRegularOfDegree r₂)
    {u₁ v₁ u₂ v₂ : V} (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂)
    (hiso : Nonempty ((G₁.deleteEdges {s(u₁, v₁)}) ≃g (G₂.deleteEdges {s(u₂, v₂)}))) :
    Nonempty (G₁ ≃g G₂) := by
  classical
  obtain ⟨φ⟩ := hiso
  have huv₁ : u₁ ≠ v₁ := G₁.ne_of_adj h₁
  have huv₂ : u₂ ≠ v₂ := G₂.ne_of_adj h₂
  have hdeg₁ : ∀ x : V, (G₁.deleteEdges {s(u₁, v₁)}).degree x =
      if x = u₁ ∨ x = v₁ then r₁ - 1 else r₁ := fun x ↦ by
    rw [G₁.degree_deleteEdge_of_adj h₁ x, hreg₁ x]
  have hdeg₂ : ∀ y : V, (G₂.deleteEdges {s(u₂, v₂)}).degree y =
      if y = u₂ ∨ y = v₂ then r₂ - 1 else r₂ := fun y ↦ by
    rw [G₂.degree_deleteEdge_of_adj h₂ y, hreg₂ y]
  have hr : r₁ = r₂ := by
    by_contra hne
    let S : Finset V := Finset.univ \ {u₁, v₁}
    have hScard : 2 ≤ S.card := by
      have hsub : ({u₁, v₁} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
      have hle : ({u₁, v₁} : Finset V).card ≤ 2 := Finset.card_le_two
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_univ]
      omega
    have himgcard : 2 ≤ (S.image φ).card := by
      rwa [Finset.card_image_of_injective S φ.injective]
    by_cases hsub : S.image φ ⊆ ({u₂, v₂} : Finset V)
    · have himgeq : S.image φ = ({u₂, v₂} : Finset V) :=
        Finset.eq_of_subset_of_card_le hsub (Finset.card_le_two.trans himgcard)
      obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hx1 : x ≠ u₁ ∧ x ≠ v₁ := by simpa [S] using hx
      have hφx : φ x = u₂ ∨ φ x = v₂ := by
        have hmem : φ x ∈ ({u₂, v₂} : Finset V) := himgeq ▸ Finset.mem_image_of_mem φ hx
        simpa using hmem
      have heq1 : r₂ - 1 = r₁ := by
        have hde := φ.degree_eq x
        simp only [hdeg₂ (φ x), hφx, ↓reduceIte, hdeg₁ x, not_or.mpr hx1] at hde
        exact hde
      have hu1mem : φ u₁ ∉ ({u₂, v₂} : Finset V) := by
        rw [← himgeq, Finset.mem_image]
        rintro ⟨z, hz, hzu⟩
        have hzu' : z = u₁ := φ.injective hzu
        subst hzu'
        simp [S] at hz
      have hφu1 : ¬ (φ u₁ = u₂ ∨ φ u₁ = v₂) := by simpa using hu1mem
      have heq2 : r₂ = r₁ - 1 := by
        have hde := φ.degree_eq u₁
        simp only [hdeg₂ (φ u₁), hφu1, ↓reduceIte, hdeg₁ u₁, true_or] at hde
        exact hde
      omega
    · rw [Finset.not_subset] at hsub
      obtain ⟨y, hyimg, hy2⟩ := hsub
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hyimg
      have hx1 : x ≠ u₁ ∧ x ≠ v₁ := by simpa [S] using hx
      have hφx : ¬ (φ x = u₂ ∨ φ x = v₂) := by simpa using hy2
      have hde := φ.degree_eq x
      simp only [hdeg₂ (φ x), hφx, ↓reduceIte, hdeg₁ x, not_or.mpr hx1] at hde
      exact hne hde.symm
  subst hr
  have hmem_iff : ∀ x : V, φ x = u₂ ∨ φ x = v₂ ↔ x = u₁ ∨ x = v₁ := fun x ↦ by
    have hde := φ.degree_eq x
    rw [hdeg₂ (φ x), hdeg₁ x] at hde
    by_cases hL : φ x = u₂ ∨ φ x = v₂ <;> by_cases hR : x = u₁ ∨ x = v₁ <;>
      simp [hL, hR] at hde ⊢ <;> omega
  have hpair : s(φ u₁, φ v₁) = s(u₂, v₂) := by
    have hneφ : φ u₁ ≠ φ v₁ := fun h ↦ huv₁ (φ.injective h)
    rcases (hmem_iff u₁).mpr (Or.inl rfl) with hu | hu <;>
      rcases (hmem_iff v₁).mpr (Or.inr rfl) with hv | hv
    · exact absurd (hu.trans hv.symm) hneφ
    · rw [hu, hv]
    · rw [hu, hv, Sym2.eq_swap]
    · exact absurd (hu.trans hv.symm) hneφ
  refine ⟨{ toEquiv := φ.toEquiv, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  by_cases hab : s(a, b) = s(u₁, v₁)
  · have hfab : s(φ a, φ b) = s(u₂, v₂) := by
      have hmap : Sym2.map φ s(a, b) = Sym2.map φ s(u₁, v₁) := congrArg (Sym2.map φ) hab
      simpa [Sym2.map_mk, hpair] using hmap
    have hadj1 : G₁.Adj a b := by
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h₁
      · exact h₁.symm
    have hadj2 : G₂.Adj (φ a) (φ b) := by
      rcases Sym2.eq_iff.mp hfab with ⟨hL, hR⟩ | ⟨hL, hR⟩
      · rw [hL, hR]; exact h₂
      · rw [hL, hR]; exact h₂.symm
    exact iff_of_true hadj2 hadj1
  · have hfab : s(φ a, φ b) ≠ s(u₂, v₂) := fun h ↦ by
      have hmap : Sym2.map φ s(a, b) = Sym2.map φ s(u₁, v₁) := by
        simpa [Sym2.map_mk, hpair] using h
      exact hab (Sym2.map.injective φ.injective hmap)
    have hdel := φ.map_rel_iff (a := a) (b := b)
    simp only [deleteEdges_adj, Set.mem_singleton_iff, hfab, not_false_eq_true, and_true,
      hab] at hdel
    exact hdel

end EdgeSurgery

/-! ### 4. Concrete `[Nontrivial]` Witnesses on `Fin 3` and `Fin 4` -/

section Witnesses

/-- First Zagreb index of `(⊤ : SimpleGraph (Fin 4))ᶜ`: $M_1(\overline{K}_4) = 0$. -/
theorem firstZagrebIndex_compl_top_fin_four :
    (⊤ : SimpleGraph (Fin 4))ᶜ.firstZagrebIndex = 0 := by
  have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [(⊤ : SimpleGraph (Fin 4)).firstZagrebIndex_compl, firstZagrebIndex_top,
    card_edgeFinset_top_eq_card_choose_two, hch]
  norm_num

/-- Second Zagreb index of `(⊤ : SimpleGraph (Fin 4))ᶜ`: $M_2(\overline{K}_4) = 0$. -/
theorem secondZagrebIndex_compl_top_fin_four :
    (⊤ : SimpleGraph (Fin 4))ᶜ.secondZagrebIndex = 0 := by
  have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [(⊤ : SimpleGraph (Fin 4)).secondZagrebIndex_compl, firstZagrebIndex_top,
    secondZagrebIndex_top, card_edgeFinset_top_eq_card_choose_two, hch]
  norm_num

/-- Complement regularity witness on `Fin 4`: `(⊤ : SimpleGraph (Fin 4))ᶜ` is regular. -/
theorem isRegular_compl_top_fin_four : (⊤ : SimpleGraph (Fin 4))ᶜ.IsRegular :=
  isRegular_top.compl

/-- First Zagreb index of `K_4 - e` on `Fin 4`: $M_1(K_4 - e) = 26$. -/
theorem firstZagrebIndex_top_deleteEdge_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 1)}).firstZagrebIndex = 26 := by
  have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [IsRegularOfDegree.top.firstZagrebIndex_deleteEdge (by decide),
    card_edgeFinset_top_eq_card_choose_two, hch]
  norm_num

/-- Second Zagreb index of `K_4 - e` on `Fin 4`: $M_2(K_4 - e) = 33$. -/
theorem secondZagrebIndex_top_deleteEdge_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 1)}).secondZagrebIndex = 33 := by
  have hch : (Fintype.card (Fin 4)).choose 2 = 6 := by decide
  rw [IsRegularOfDegree.top.secondZagrebIndex_deleteEdge (by decide),
    card_edgeFinset_top_eq_card_choose_two, hch]
  norm_num

/-- First Zagreb index after adding a chord to `C_4` on `Fin 4`: $M_1(C_4 + e) = 26$. -/
theorem firstZagrebIndex_cycleFour_sup_edge_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2), s(1, 3)} ⊔
      edge (0 : Fin 4) 2).firstZagrebIndex = 26 := by
  let C4 := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2), s(1, 3)}
  have hreg : C4.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hm : #C4.edgeFinset = 4 := by decide
  rw [hreg.firstZagrebIndex_sup_edge (by decide) (by decide), hm]
  norm_num

/-- Second Zagreb index after adding a chord to `C_4` on `Fin 4`: $M_2(C_4 + e) = 33$. -/
theorem secondZagrebIndex_cycleFour_sup_edge_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2), s(1, 3)} ⊔
      edge (0 : Fin 4) 2).secondZagrebIndex = 33 := by
  let C4 := (⊤ : SimpleGraph (Fin 4)).deleteEdges {s((0 : Fin 4), 2), s(1, 3)}
  have hreg : C4.IsRegularOfDegree 2 := fun v ↦ by fin_cases v <;> decide
  have hm : #C4.edgeFinset = 4 := by decide
  rw [hreg.secondZagrebIndex_sup_edge (by decide) (by decide), hm]
  norm_num

/-- Strict Cauchy–Schwarz gap witness on `pathGraph 3` (`P_3` on `Fin 3`, not regular):
`4 * |E(P_3)|^2 = 16 < 18 = 3 * M_1(P_3)`. -/
theorem four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_pathGraph_three :
    4 * (#(pathGraph 3).edgeFinset : ℝ) ^ 2 <
      (Fintype.card (Fin 3) : ℝ) * (pathGraph 3).firstZagrebIndex := by
  refine (pathGraph 3).four_mul_card_edgeFinset_sq_lt_card_mul_firstZagrebIndex_of_not_isRegular ?_
  rintro ⟨d, hd⟩
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have e0 := hd 0
  have e1 := hd 1
  omega

end Witnesses

end SimpleGraph
