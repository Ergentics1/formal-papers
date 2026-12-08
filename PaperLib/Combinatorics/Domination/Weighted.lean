module

public import PaperLib.Combinatorics.Domination.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import Mathlib.Probability.Distributions.SetBernoulli
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import TauCeti.Probability.Independence.InfinitePi

/-!
# Weighted Graph Domination and Probabilistic Upper Bounds

Reusable foundations for vertex-weighted graph domination, minimum-cardinality weighted domination,
heterogeneous Bernoulli random vertex subsets, probabilistic alteration, and the Caro–Roditty and
Alon–Spencer minimum-degree upper bounds on finite simple graphs (`SimpleGraph`).

## Main declarations

- **Vertex weights and extremal/average statistics**: `SimpleGraph.subsetWeight`,
  `SimpleGraph.subsetWeight_def`, `SimpleGraph.subsetWeight_empty`,
  `SimpleGraph.subsetWeight_singleton`, `SimpleGraph.subsetWeight_insert`,
  `SimpleGraph.subsetWeight_union_disjoint`, `SimpleGraph.subsetWeight_mono`,
  `SimpleGraph.univWeight`, `SimpleGraph.univWeight_def`,
  `SimpleGraph.univWeight_eq_subsetWeight_univ`, `SimpleGraph.maxWeight`,
  `SimpleGraph.le_maxWeight`, `SimpleGraph.exists_eq_maxWeight`, `SimpleGraph.minWeight`,
  `SimpleGraph.minWeight_le`, `SimpleGraph.exists_eq_minWeight`, `SimpleGraph.aveWeight`,
  `SimpleGraph.minWeight_le_aveWeight`, `SimpleGraph.aveWeight_le_maxWeight`,
  `SimpleGraph.minWeight_le_maxWeight`, `SimpleGraph.univWeight_eq_card_mul_aveWeight`.
- **Weighted domination numbers**: `SimpleGraph.weightedDominationNumber`,
  `SimpleGraph.weightedDominationNumber_def`,
  `SimpleGraph.weightedDominationNumber_le_of_isDominatingSet`,
  `SimpleGraph.exists_isDominatingSet_weight_eq_weightedDominationNumber`,
  `SimpleGraph.weightedDominationNumber_nonneg_of_nonneg`,
  `SimpleGraph.weightedDominationNumber_le_univWeight`,
  `SimpleGraph.weightedDominationNumber_const_one`, `SimpleGraph.weightedDominationNumber_smul_pos`,
  `SimpleGraph.Iso.weightedDominationNumber_eq`, `SimpleGraph.minCardWeightedDominationNumber`,
  `SimpleGraph.minCardWeightedDominationNumber_def`,
  `SimpleGraph.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq`,
  `SimpleGraph.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber`,
  `SimpleGraph.weightedDominationNumber_le_minCardWeightedDominationNumber`,
  `SimpleGraph.minCardWeightedDominationNumber_nonneg_of_nonneg`,
  `SimpleGraph.minCardWeightedDominationNumber_le_univWeight`,
  `SimpleGraph.minCardWeightedDominationNumber_const_one`,
  `SimpleGraph.Iso.minCardWeightedDominationNumber_eq`.
- **Heterogeneous random vertex sets and domination alteration**:
  `ProbabilityTheory.inhomogeneousSetMeasure`, `ProbabilityTheory.inhomogeneousSetMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureInhomogeneousSetMeasure`,
  `ProbabilityTheory.inhomogeneousSetMeasure_real_mem`,
  `ProbabilityTheory.inhomogeneousSetMeasure_real_disjoint`,
  `ProbabilityTheory.inhomogeneousSetMeasure_const`, `SimpleGraph.domAlteration`,
  `SimpleGraph.isDominatingSet_domAlteration`, `SimpleGraph.disjoint_domAlteration_sdiff`,
  `SimpleGraph.weightedDominationNumber_le_sum_prob`,
  `SimpleGraph.weightedDominationNumber_le_sum_prob_closedNeighborFinset`.
- **Caro–Roditty and Alon–Spencer bounds and concrete witnesses**:
  `SimpleGraph.weightedDominationNumber_le_caroRoditty`,
  `SimpleGraph.weightedDominationNumber_le_alonSpencer`,
  `SimpleGraph.weightedDominationNumber_le_alonSpencer_signed`,
  `SimpleGraph.dominationNumber_le_caroRoditty`, `SimpleGraph.dominationNumber_le_alonSpencer`,
  `SimpleGraph.minCardWeightedDominationNumber_le_caroRoditty_of_const_nonneg`,
  `SimpleGraph.minCardWeightedDominationNumber_le_alonSpencer_of_const_nonneg`,
  `SimpleGraph.weightedDomination_bounds_top_fin_two`,
  `SimpleGraph.weightedDomination_bounds_cycleGraph_five`,
  `SimpleGraph.weightedDominationNumber_lt_minCardWeightedDominationNumber_witness`,
  `SimpleGraph.not_minCardWeightedDominationNumber_le_alonSpencer_of_neg_witness`,
  `SimpleGraph.not_minCardWeightedDominationNumber_le_alonSpencer_mul_aveWeight_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal

namespace SimpleGraph

/-! ### 1. Vertex Weights, Extremal Statistics, and Weighted Domination Numbers -/

section VertexWeights

variable {V W : Type*}

/-- The total weight $\sum_{v \in S} w(v)$ of a finite vertex subset `S` under `w : V → ℝ`. -/
def subsetWeight (w : V → ℝ) (S : Finset V) : ℝ :=
  ∑ v ∈ S, w v

/-- Definitional expansion of `SimpleGraph.subsetWeight`. -/
theorem subsetWeight_def (w : V → ℝ) (S : Finset V) :
    subsetWeight w S = ∑ v ∈ S, w v := rfl

/-- The weight of the empty vertex finset is `0`. -/
@[simp, grind =]
theorem subsetWeight_empty (w : V → ℝ) : subsetWeight w ∅ = 0 := by
  simp [subsetWeight_def]

/-- The weight of a singleton `{v}` equals `w v`. -/
@[simp, grind =]
theorem subsetWeight_singleton (w : V → ℝ) (v : V) : subsetWeight w {v} = w v := by
  simp [subsetWeight_def]

/-- Inserting a vertex `v ∉ S` adds `w v` to `subsetWeight w S`. -/
@[simp]
theorem subsetWeight_insert [DecidableEq V] (w : V → ℝ) {v : V} {S : Finset V} (hv : v ∉ S) :
    subsetWeight w (insert v S) = w v + subsetWeight w S := by
  simp [subsetWeight_def, hv]

/-- `subsetWeight` is additive across disjoint finset unions. -/
@[simp]
theorem subsetWeight_union_disjoint [DecidableEq V] (w : V → ℝ) {S T : Finset V}
    (hST : Disjoint S T) :
    subsetWeight w (S ∪ T) = subsetWeight w S + subsetWeight w T := by
  simp [subsetWeight_def, Finset.sum_union hST]

/-- Under a nonnegative vertex weight `0 ≤ w v`, `subsetWeight w` is monotone with respect to
subset inclusion. -/
theorem subsetWeight_mono {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) {S T : Finset V} (hST : S ⊆ T) :
    subsetWeight w S ≤ subsetWeight w T :=
  Finset.sum_le_sum_of_subset_of_nonneg hST fun v _ _ ↦ hw v

/-- Nonnegative vertex weights yield nonnegative subset weights. -/
theorem subsetWeight_nonneg {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    0 ≤ subsetWeight w S :=
  Finset.sum_nonneg fun v _ ↦ hw v

/-- Evaluating `subsetWeight` at the constant weight `1` gives the cardinality `(S.card : ℝ)`. -/
@[simp]
theorem subsetWeight_const_one (S : Finset V) :
    subsetWeight (fun _ : V ↦ (1 : ℝ)) S = (S.card : ℝ) := by
  simp [subsetWeight_def]

/-- Evaluating `subsetWeight` at a constant weight `c` gives `(S.card : ℝ) * c`. -/
@[simp]
theorem subsetWeight_const (c : ℝ) (S : Finset V) :
    subsetWeight (fun _ : V ↦ c) S = (S.card : ℝ) * c := by
  simp [subsetWeight_def]

/-- `subsetWeight` scales homogeneously under scalar multiplication of the weight function. -/
theorem subsetWeight_smul (c : ℝ) (w : V → ℝ) (S : Finset V) :
    subsetWeight (fun v ↦ c * w v) S = c * subsetWeight w S := by
  simp [subsetWeight_def, Finset.mul_sum]

/-- Mapping a finset along an embedding preserves `subsetWeight` of the pulled-back weight. -/
theorem subsetWeight_map (e : V ↪ W) (w : W → ℝ) (S : Finset V) :
    subsetWeight w (S.map e) = subsetWeight (w ∘ e) S := by
  simp [subsetWeight_def]

section FintypeWeights

variable [Fintype V]

/-- The total weight $\sum_{v \in V} w(v)$ of all vertices of a finite type `V`. -/
def univWeight (w : V → ℝ) : ℝ :=
  ∑ v : V, w v

/-- Definitional expansion of `SimpleGraph.univWeight`. -/
theorem univWeight_def (w : V → ℝ) : univWeight w = ∑ v : V, w v := rfl

/-- `univWeight w` coincides with `subsetWeight w Finset.univ`. -/
theorem univWeight_eq_subsetWeight_univ (w : V → ℝ) :
    univWeight w = subsetWeight w Finset.univ := rfl

/-- Under nonnegative vertex weights, any subset has weight at most `univWeight w`. -/
theorem subsetWeight_le_univWeight {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) (S : Finset V) :
    subsetWeight w S ≤ univWeight w :=
  subsetWeight_mono hw (Finset.subset_univ S)

/-- Evaluating `univWeight` at the constant weight `1` yields `(Fintype.card V : ℝ)`. -/
@[simp]
theorem univWeight_const_one :
    univWeight (fun _ : V ↦ (1 : ℝ)) = (Fintype.card V : ℝ) := by
  simp [univWeight_eq_subsetWeight_univ]

/-- Evaluating `univWeight` at a constant weight `c` yields `(Fintype.card V : ℝ) * c`. -/
@[simp]
theorem univWeight_const (c : ℝ) :
    univWeight (fun _ : V ↦ c) = (Fintype.card V : ℝ) * c := by
  simp [univWeight_eq_subsetWeight_univ]

/-- Total weight on an empty vertex type is `0`. -/
@[simp]
theorem univWeight_of_isEmpty [IsEmpty V] (w : V → ℝ) : univWeight w = 0 := by
  simp [univWeight_eq_subsetWeight_univ]

/-- For a nonempty finite vertex set `V`, the maximum vertex weight $\max_{v \in V} w(v)$. -/
def maxWeight [Nonempty V] (w : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty w

/-- Definitional expansion of `SimpleGraph.maxWeight`. -/
theorem maxWeight_def [Nonempty V] (w : V → ℝ) :
    maxWeight w = Finset.univ.sup' Finset.univ_nonempty w := rfl

/-- Every vertex weight is at most `maxWeight w`. -/
theorem le_maxWeight [Nonempty V] (w : V → ℝ) (v : V) : w v ≤ maxWeight w :=
  Finset.le_sup' w (Finset.mem_univ v)

/-- Some vertex in `V` attains `maxWeight w`. -/
theorem exists_eq_maxWeight [Nonempty V] (w : V → ℝ) : ∃ v : V, w v = maxWeight w := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty w
  exact ⟨v, hv.symm⟩

/-- For a nonempty finite vertex set `V`, the minimum vertex weight $\min_{v \in V} w(v)$. -/
def minWeight [Nonempty V] (w : V → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty w

/-- Definitional expansion of `SimpleGraph.minWeight`. -/
theorem minWeight_def [Nonempty V] (w : V → ℝ) :
    minWeight w = Finset.univ.inf' Finset.univ_nonempty w := rfl

/-- `minWeight w` is at most every vertex weight `w v`. -/
theorem minWeight_le [Nonempty V] (w : V → ℝ) (v : V) : minWeight w ≤ w v :=
  Finset.inf'_le w (Finset.mem_univ v)

/-- Some vertex in `V` attains `minWeight w`. -/
theorem exists_eq_minWeight [Nonempty V] (w : V → ℝ) : ∃ v : V, w v = minWeight w := by
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty w
  exact ⟨v, hv.symm⟩

/-- The average vertex weight $\frac{1}{|V|} \sum_{v \in V} w(v)$ on a finite vertex set `V`
(intended for nonempty `V`; yields `0` when `V` is empty). -/
noncomputable def aveWeight (w : V → ℝ) : ℝ :=
  (∑ v : V, w v) / (Fintype.card V : ℝ)

/-- Definitional expansion of `SimpleGraph.aveWeight`. -/
theorem aveWeight_def (w : V → ℝ) :
    aveWeight w = (∑ v : V, w v) / (Fintype.card V : ℝ) := rfl

/-- `univWeight w` equals `|V| * aveWeight w` on any nonempty finite vertex set `V`. -/
theorem univWeight_eq_card_mul_aveWeight [Nonempty V] (w : V → ℝ) :
    univWeight w = (Fintype.card V : ℝ) * aveWeight w := by
  have hcard : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [univWeight_def, aveWeight_def, mul_div_cancel₀ _ hcard]

/-- The minimum vertex weight is at most the average vertex weight. -/
theorem minWeight_le_aveWeight [Nonempty V] (w : V → ℝ) : minWeight w ≤ aveWeight w := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [aveWeight_def, le_div_iff₀ hcard, mul_comm]
  calc
    (Fintype.card V : ℝ) * minWeight w = ∑ _v : V, minWeight w := by simp
    _ ≤ ∑ v : V, w v := Finset.sum_le_sum fun v _ ↦ minWeight_le w v

/-- The average vertex weight is at most the maximum vertex weight. -/
theorem aveWeight_le_maxWeight [Nonempty V] (w : V → ℝ) : aveWeight w ≤ maxWeight w := by
  have hcard : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [aveWeight_def, div_le_iff₀ hcard, mul_comm]
  calc
    ∑ v : V, w v ≤ ∑ _v : V, maxWeight w := Finset.sum_le_sum fun v _ ↦ le_maxWeight w v
    _ = (Fintype.card V : ℝ) * maxWeight w := by simp

/-- The minimum vertex weight is at most the maximum vertex weight. -/
theorem minWeight_le_maxWeight [Nonempty V] (w : V → ℝ) : minWeight w ≤ maxWeight w :=
  (minWeight_le_aveWeight w).trans (aveWeight_le_maxWeight w)

end FintypeWeights

end VertexWeights

section WeightedDominationNumber

variable {V W : Type*} [Fintype V]

/-- Every finite simple graph has a nonempty finset of dominating subsets (witnessed by
`Finset.univ`). -/
theorem dominatingFinsets_nonempty (G : SimpleGraph V) : G.dominatingFinsets.Nonempty :=
  ⟨Finset.univ, G.univ_mem_dominatingFinsets⟩

/-- Every finite simple graph has a nonempty finset of minimum-cardinality dominating sets. -/
theorem dominatingSetsOfCard_dominationNumber_nonempty (G : SimpleGraph V) :
    (G.dominatingSetsOfCard G.dominationNumber).Nonempty := by
  obtain ⟨D, hD, hc⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
  exact ⟨D, (G.mem_dominatingSetsOfCard G.dominationNumber D).mpr ⟨hD, hc⟩⟩

/-- The **weighted domination number** $\gamma_w(G)$ of a finite simple graph `G` with vertex
weights `w : V → ℝ`: the minimum of `subsetWeight w D` over all dominating finsets `D` of `G`. -/
noncomputable def weightedDominationNumber (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  (G.dominatingFinsets.image (subsetWeight w)).min'
    (G.dominatingFinsets_nonempty.image (subsetWeight w))

/-- Definitional expansion of `SimpleGraph.weightedDominationNumber`. -/
theorem weightedDominationNumber_def (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w =
      (let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
       (G.dominatingFinsets.image (subsetWeight w)).min'
         (G.dominatingFinsets_nonempty.image (subsetWeight w))) := rfl

/-- Any dominating finset `D` of `G` has weight at least `G.weightedDominationNumber w`. -/
theorem weightedDominationNumber_le_of_isDominatingSet {G : SimpleGraph V} {D : Finset V}
    (hD : G.IsDominatingSet (D : Set V)) (w : V → ℝ) :
    G.weightedDominationNumber w ≤ subsetWeight w D := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  rw [weightedDominationNumber_def]
  exact Finset.min'_le _ _
    (Finset.mem_image.mpr ⟨D, (G.mem_dominatingFinsets D).mpr hD, rfl⟩)

/-- Every finite simple graph admits a dominating finset achieving
`G.weightedDominationNumber w`. -/
theorem exists_isDominatingSet_weight_eq_weightedDominationNumber (G : SimpleGraph V)
    (w : V → ℝ) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧
      subsetWeight w D = G.weightedDominationNumber w := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  have hmem := Finset.min'_mem (G.dominatingFinsets.image (subsetWeight w))
    (G.dominatingFinsets_nonempty.image (subsetWeight w))
  obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp hmem
  exact ⟨D, (G.mem_dominatingFinsets D).mp hD, hEq⟩

/-- To bound `G.weightedDominationNumber w` from below by `c`, it suffices to check `c ≤ w(D)` on
every dominating finset `D`. -/
theorem le_weightedDominationNumber_of_forall {G : SimpleGraph V} {w : V → ℝ} {c : ℝ}
    (h : ∀ D : Finset V, G.IsDominatingSet (D : Set V) → c ≤ subsetWeight w D) :
    c ≤ G.weightedDominationNumber w := by
  obtain ⟨D, hD, hEq⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber w
  exact hEq ▸ h D hD

/-- When `0 ≤ w v` for all `v`, `G.weightedDominationNumber w` is nonnegative. -/
theorem weightedDominationNumber_nonneg_of_nonneg (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    0 ≤ G.weightedDominationNumber w :=
  le_weightedDominationNumber_of_forall fun D _ ↦ subsetWeight_nonneg hw D

/-- Always `G.weightedDominationNumber w ≤ univWeight w` since `Finset.univ` dominates `G`. -/
theorem weightedDominationNumber_le_univWeight (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w ≤ univWeight w :=
  G.weightedDominationNumber_le_of_isDominatingSet (D := Finset.univ) (by simp) w

/-- On an empty vertex type, `weightedDominationNumber` is `0` for every weight function. -/
@[simp]
theorem weightedDominationNumber_of_isEmpty [IsEmpty V] (G : SimpleGraph V) (w : V → ℝ) :
    G.weightedDominationNumber w = 0 := by
  have hem : G.IsDominatingSet ((∅ : Finset V) : Set V) := by
    rw [Finset.coe_empty, isDominatingSet_empty_iff]
    infer_instance
  refine le_antisymm ?_ ?_
  · simpa using G.weightedDominationNumber_le_of_isDominatingSet hem w
  · refine le_weightedDominationNumber_of_forall fun D _ ↦ ?_
    rw [Subsingleton.elim D ∅, subsetWeight_empty]

/-- At the unit weight `w = 1`, `G.weightedDominationNumber` recovers `(G.dominationNumber : ℝ)`. -/
@[simp]
theorem weightedDominationNumber_const_one (G : SimpleGraph V) :
    G.weightedDominationNumber (fun _ ↦ (1 : ℝ)) = (G.dominationNumber : ℝ) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hc⟩ := G.exists_isDominatingSet_card_eq_dominationNumber
    calc
      G.weightedDominationNumber (fun _ ↦ (1 : ℝ)) ≤
          subsetWeight (fun _ ↦ (1 : ℝ)) D :=
        G.weightedDominationNumber_le_of_isDominatingSet hD _
      _ = (G.dominationNumber : ℝ) := by simp [hc]
  · refine le_weightedDominationNumber_of_forall fun D hD ↦ ?_
    rw [subsetWeight_const_one]
    exact Nat.cast_le.mpr (G.dominationNumber_le_of_isDominatingSet hD)

/-- Positive homogeneous scaling: for `0 ≤ c`, `weightedDominationNumber` scales by `c`. -/
theorem weightedDominationNumber_smul_nonneg (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (w : V → ℝ) :
    G.weightedDominationNumber (fun v ↦ c * w v) = c * G.weightedDominationNumber w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hEq⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber w
    calc
      G.weightedDominationNumber (fun v ↦ c * w v) ≤ subsetWeight (fun v ↦ c * w v) D :=
        G.weightedDominationNumber_le_of_isDominatingSet hD _
      _ = c * G.weightedDominationNumber w := by rw [subsetWeight_smul, hEq]
  · refine le_weightedDominationNumber_of_forall fun D hD ↦ ?_
    rw [subsetWeight_smul]
    exact mul_le_mul_of_nonneg_left (G.weightedDominationNumber_le_of_isDominatingSet hD w) hc

/-- Strictly positive homogeneous scaling of `weightedDominationNumber`. -/
theorem weightedDominationNumber_smul_pos (G : SimpleGraph V) {c : ℝ} (hc : 0 < c)
    (w : V → ℝ) :
    G.weightedDominationNumber (fun v ↦ c * w v) = c * G.weightedDominationNumber w :=
  G.weightedDominationNumber_smul_nonneg hc.le w

/-- Graph isomorphism invariance of `weightedDominationNumber` along pulled-back weights. -/
theorem Iso.weightedDominationNumber_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W → ℝ) :
    G.weightedDominationNumber (w ∘ e) = H.weightedDominationNumber w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hEq⟩ := H.exists_isDominatingSet_weight_eq_weightedDominationNumber w
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : G.IsDominatingSet (S : Set V) := by
      simpa [S, Finset.coe_map] using (e.symm.isDominatingSet_image_iff (T : Set W)).mpr hT
    calc
      G.weightedDominationNumber (w ∘ e) ≤ subsetWeight (w ∘ e) S :=
        G.weightedDominationNumber_le_of_isDominatingSet hS _
      _ = subsetWeight w T := by
        rw [subsetWeight_map]
        exact Finset.sum_congr rfl fun x _ ↦ by simp
      _ = H.weightedDominationNumber w := hEq
  · obtain ⟨S, hS, hEq⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber (w ∘ e)
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hT : H.IsDominatingSet (T : Set W) := by
      simpa [T, Finset.coe_map] using (e.isDominatingSet_image_iff (S : Set V)).mpr hS
    calc
      H.weightedDominationNumber w ≤ subsetWeight w T :=
        H.weightedDominationNumber_le_of_isDominatingSet hT w
      _ = subsetWeight (w ∘ e) S := subsetWeight_map e.toEquiv.toEmbedding w S
      _ = G.weightedDominationNumber (w ∘ e) := hEq

/-- The **minimum-cardinality weighted domination number** $\gamma_w^{\min}(G)$ of a finite simple
graph `G`: the minimum of `subsetWeight w D` over all dominating finsets `D` of minimum cardinality
`D.card = G.dominationNumber`. -/
noncomputable def minCardWeightedDominationNumber (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  ((G.dominatingSetsOfCard G.dominationNumber).image (subsetWeight w)).min'
    (G.dominatingSetsOfCard_dominationNumber_nonempty.image (subsetWeight w))

/-- Definitional expansion of `SimpleGraph.minCardWeightedDominationNumber`. -/
theorem minCardWeightedDominationNumber_def (G : SimpleGraph V) (w : V → ℝ) :
    G.minCardWeightedDominationNumber w =
      (let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
       ((G.dominatingSetsOfCard G.dominationNumber).image (subsetWeight w)).min'
         (G.dominatingSetsOfCard_dominationNumber_nonempty.image (subsetWeight w))) := rfl

/-- Any dominating finset `D` of minimum cardinality `G.dominationNumber` has weight at least
`G.minCardWeightedDominationNumber w`. -/
theorem minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq {G : SimpleGraph V}
    {D : Finset V} (hD : G.IsDominatingSet (D : Set V)) (hc : D.card = G.dominationNumber)
    (w : V → ℝ) :
    G.minCardWeightedDominationNumber w ≤ subsetWeight w D := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  rw [minCardWeightedDominationNumber_def]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr
    ⟨D, (G.mem_dominatingSetsOfCard G.dominationNumber D).mpr ⟨hD, hc⟩, rfl⟩)

/-- Every finite simple graph admits a dominating finset of cardinality `G.dominationNumber`
achieving `G.minCardWeightedDominationNumber w`. -/
theorem exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
    (G : SimpleGraph V) (w : V → ℝ) :
    ∃ D : Finset V, G.IsDominatingSet (D : Set V) ∧ D.card = G.dominationNumber ∧
      subsetWeight w D = G.minCardWeightedDominationNumber w := by
  let _ : DecidableEq ℝ := Classical.typeDecidableEq ℝ
  have hmem := Finset.min'_mem
    ((G.dominatingSetsOfCard G.dominationNumber).image (subsetWeight w))
    (G.dominatingSetsOfCard_dominationNumber_nonempty.image (subsetWeight w))
  obtain ⟨D, hD, hEq⟩ := Finset.mem_image.mp hmem
  obtain ⟨hdom, hcard⟩ := (G.mem_dominatingSetsOfCard G.dominationNumber D).mp hD
  exact ⟨D, hdom, hcard, hEq⟩

/-- Unconstrained weighted domination never exceeds minimum-cardinality weighted domination:
`G.weightedDominationNumber w ≤ G.minCardWeightedDominationNumber w`. -/
theorem weightedDominationNumber_le_minCardWeightedDominationNumber (G : SimpleGraph V)
    (w : V → ℝ) :
    G.weightedDominationNumber w ≤ G.minCardWeightedDominationNumber w := by
  obtain ⟨D, hD, _, hEq⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  exact hEq ▸ G.weightedDominationNumber_le_of_isDominatingSet hD w

/-- When `0 ≤ w v` for all `v`, `G.minCardWeightedDominationNumber w` is nonnegative. -/
theorem minCardWeightedDominationNumber_nonneg_of_nonneg (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    0 ≤ G.minCardWeightedDominationNumber w :=
  (G.weightedDominationNumber_nonneg_of_nonneg hw).trans
    (G.weightedDominationNumber_le_minCardWeightedDominationNumber w)

/-- When `0 ≤ w v` for all `v`, `G.minCardWeightedDominationNumber w` is at most `univWeight w`. -/
theorem minCardWeightedDominationNumber_le_univWeight (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ v, 0 ≤ w v) :
    G.minCardWeightedDominationNumber w ≤ univWeight w := by
  obtain ⟨D, _, _, hEq⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
  exact hEq ▸ subsetWeight_le_univWeight hw D

/-- At the unit weight `w = 1`, `G.minCardWeightedDominationNumber` equals
`(G.dominationNumber : ℝ)`. -/
@[simp]
theorem minCardWeightedDominationNumber_const_one (G : SimpleGraph V) :
    G.minCardWeightedDominationNumber (fun _ ↦ (1 : ℝ)) = (G.dominationNumber : ℝ) := by
  obtain ⟨D, _, hc, hEq⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber (fun _ ↦ (1 : ℝ))
  rw [← hEq, subsetWeight_const_one, hc]

/-- At any constant weight `w = fun _ ↦ c` (even negative), `minCardWeightedDominationNumber`
equals `(G.dominationNumber : ℝ) * c`. -/
@[simp]
theorem minCardWeightedDominationNumber_const (G : SimpleGraph V) (c : ℝ) :
    G.minCardWeightedDominationNumber (fun _ ↦ c) = (G.dominationNumber : ℝ) * c := by
  obtain ⟨D, _, hc, hEq⟩ :=
    G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber (fun _ ↦ c)
  rw [← hEq, subsetWeight_const, hc]

/-- Positive homogeneous scaling of `minCardWeightedDominationNumber` for `0 ≤ c`. -/
theorem minCardWeightedDominationNumber_smul_nonneg (G : SimpleGraph V) {c : ℝ} (hc : 0 ≤ c)
    (w : V → ℝ) :
    G.minCardWeightedDominationNumber (fun v ↦ c * w v) =
      c * G.minCardWeightedDominationNumber w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hcD, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    calc
      G.minCardWeightedDominationNumber (fun v ↦ c * w v) ≤ subsetWeight (fun v ↦ c * w v) D :=
        G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hD hcD _
      _ = c * G.minCardWeightedDominationNumber w := by rw [subsetWeight_smul, hEq]
  · obtain ⟨D, hD, hcD, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber (fun v ↦ c * w v)
    rw [← hEq, subsetWeight_smul]
    exact mul_le_mul_of_nonneg_left
      (G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hD hcD w) hc

/-- Graph isomorphism invariance of `minCardWeightedDominationNumber` along pulled-back weights. -/
theorem Iso.minCardWeightedDominationNumber_eq [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (w : W → ℝ) :
    G.minCardWeightedDominationNumber (w ∘ e) = H.minCardWeightedDominationNumber w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hcT, hEq⟩ :=
      H.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber w
    let S : Finset V := T.map e.symm.toEquiv.toEmbedding
    have hS : G.IsDominatingSet (S : Set V) := by
      simpa [S, Finset.coe_map] using (e.symm.isDominatingSet_image_iff (T : Set W)).mpr hT
    have hcS : S.card = G.dominationNumber := by
      rw [Finset.card_map, hcT, e.dominationNumber_eq]
    calc
      G.minCardWeightedDominationNumber (w ∘ e) ≤ subsetWeight (w ∘ e) S :=
        G.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hS hcS _
      _ = subsetWeight w T := by
        rw [subsetWeight_map]
        exact Finset.sum_congr rfl fun x _ ↦ by simp
      _ = H.minCardWeightedDominationNumber w := hEq
  · obtain ⟨S, hS, hcS, hEq⟩ :=
      G.exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber (w ∘ e)
    let T : Finset W := S.map e.toEquiv.toEmbedding
    have hT : H.IsDominatingSet (T : Set W) := by
      simpa [T, Finset.coe_map] using (e.isDominatingSet_image_iff (S : Set V)).mpr hS
    have hcT : T.card = H.dominationNumber := by
      rw [Finset.card_map, hcS, ← e.dominationNumber_eq]
    calc
      H.minCardWeightedDominationNumber w ≤ subsetWeight w T :=
        H.minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq hT hcT w
      _ = subsetWeight (w ∘ e) S := subsetWeight_map e.toEquiv.toEmbedding w S
      _ = G.minCardWeightedDominationNumber (w ∘ e) := hEq

end WeightedDominationNumber

end SimpleGraph

/-! ### 2. Heterogeneous Probabilistic Domination Alteration -/

namespace ProbabilityTheory

/-- The **inhomogeneous Bernoulli random subset measure** on `Set V` with vertex inclusion
probabilities `p : V → unitInterval`, defined by pushing the product measure
`Measure.infinitePi (fun v ↦ bernoulliMeasure True False (p v))` forward along
`fun q : V → Prop ↦ {v | q v}`. -/
noncomputable def inhomogeneousSetMeasure {V : Type*} (p : V → unitInterval) :
    Measure (Set V) :=
  (Measure.infinitePi fun v ↦ bernoulliMeasure True False (p v)).map (fun q ↦ {v | q v})

/-- Definitional expansion of `ProbabilityTheory.inhomogeneousSetMeasure`. -/
theorem inhomogeneousSetMeasure_def {V : Type*} (p : V → unitInterval) :
    inhomogeneousSetMeasure p =
      (Measure.infinitePi fun v ↦ bernoulliMeasure True False (p v)).map (fun q ↦ {v | q v}) :=
  rfl

/-- `ProbabilityTheory.inhomogeneousSetMeasure p` is a probability measure for any vertex
probability profile `p : V → unitInterval`. -/
instance instIsProbabilityMeasureInhomogeneousSetMeasure {V : Type*} (p : V → unitInterval) :
    IsProbabilityMeasure (inhomogeneousSetMeasure p) := by
  rw [inhomogeneousSetMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff measurable_setOfPred.aemeasurable).mpr inferInstance

/-- Under `inhomogeneousSetMeasure p`, a vertex `v` lies in the random subset with exact real
probability `(p v : ℝ)`. -/
@[simp]
theorem inhomogeneousSetMeasure_real_mem {V : Type*} (p : V → unitInterval) (v : V) :
    (inhomogeneousSetMeasure p).real {A : Set V | v ∈ A} = (p v : ℝ) := by
  have heq : (fun q : V → Prop ↦ {u | q u}) ⁻¹' {A : Set V | v ∈ A} =
      (({v} : Finset V) : Set V).pi (fun _ ↦ {True}) := by
    ext q; simp
  rw [measureReal_def, inhomogeneousSetMeasure_def,
    Measure.map_apply measurable_setOfPred (measurableSet_mem v), heq,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete)]
  simp

/-- Under `inhomogeneousSetMeasure p`, the event that the random subset `A` is disjoint from a
finite set `S : Finset V` has exact real probability $\prod_{u \in S} (1 - p(u))$. -/
theorem inhomogeneousSetMeasure_real_disjoint {V : Type*} (p : V → unitInterval)
    (S : Finset V) :
    (inhomogeneousSetMeasure p).real {A : Set V | Disjoint (S : Set V) A} =
      ∏ u ∈ S, (1 - (p u : ℝ)) := by
  have hmeas : MeasurableSet {A : Set V | Disjoint (S : Set V) A} := by
    have hInter : {A : Set V | Disjoint (S : Set V) A} = ⋂ u ∈ S, {A : Set V | u ∉ A} := by
      ext A; simp [Set.disjoint_left]
    rw [hInter]
    exact S.measurableSet_biInter fun u _ ↦ measurableSet_notMem u
  have heq : (fun q : V → Prop ↦ {u | q u}) ⁻¹' {A : Set V | Disjoint (S : Set V) A} =
      (S : Set V).pi (fun _ ↦ {False}) := by
    ext q; simp [Set.disjoint_left]
  rw [measureReal_def, inhomogeneousSetMeasure_def,
    Measure.map_apply measurable_setOfPred hmeas, heq,
    Measure.infinitePi_pi _ (fun _ _ ↦ MeasurableSet.of_discrete), ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun u _ ↦ ?_
  have hber : bernoulliMeasure True False (p u) {False} = toNNReal (σ (p u)) :=
    bernoulliMeasure_apply_of_notMem_of_mem (p u) MeasurableSet.of_discrete (by simp) (by simp)
  rw [hber]
  simp

/-- For a constant inclusion probability `p : unitInterval`, `inhomogeneousSetMeasure` coincides
with the homogeneous Bernoulli subset measure `setBernoulli Set.univ p` on `V`. -/
@[simp]
theorem inhomogeneousSetMeasure_const {V : Type*} (p : unitInterval) :
    inhomogeneousSetMeasure (fun _ : V ↦ p) = setBernoulli Set.univ p := by
  simp [inhomogeneousSetMeasure_def, setBernoulli_eq_map]

end ProbabilityTheory

namespace SimpleGraph

section ProbabilisticAlteration

private lemma integrable_and_integral_finset_sum {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ ∧
      (∫ x, (∑ i ∈ s, f i x) ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s (fun _ ↦ by simp) fun i t hit ih hf ↦ ?_
  obtain ⟨hint, heq⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
  have hi : Integrable (f i) μ := hf i (Finset.mem_insert_self i t)
  simp_rw [Finset.sum_insert hit]
  exact ⟨hi.add hint, by rw [integral_add hi hint, heq]⟩

/-- **Domination alteration** of a vertex finset `A` in a finite graph `G`: adjoin to `A` all
vertices not dominated by `A`, i.e., `A ∪ (Finset.univ \ G.finsetClosedNeighborFinset A)`. -/
noncomputable def domAlteration {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) : Finset V :=
  A ∪ (Finset.univ \ G.finsetClosedNeighborFinset A)

/-- Definitional expansion of `SimpleGraph.domAlteration`. -/
theorem domAlteration_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) :
    G.domAlteration A = A ∪ (Finset.univ \ G.finsetClosedNeighborFinset A) := rfl

/-- Membership characterization for `SimpleGraph.domAlteration`: a vertex `v` lies in
`G.domAlteration A` iff `v ∈ A` or `v ∉ G.finsetClosedNeighborFinset A`. -/
@[simp, grind =]
theorem mem_domAlteration {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (A : Finset V) (v : V) :
    v ∈ G.domAlteration A ↔ v ∈ A ∨ v ∉ G.finsetClosedNeighborFinset A := by
  simp [domAlteration_def]

/-- For every finset `A`, `G.domAlteration A` is a dominating set of `G`. -/
theorem isDominatingSet_domAlteration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    G.IsDominatingSet (G.domAlteration A : Set V) := by
  refine isDominatingSet_iff.mpr fun u ↦ or_iff_not_imp_left.mpr fun hu ↦ ?_
  have hu' : u ∉ G.domAlteration A := by simpa using hu
  rw [mem_domAlteration, not_or, not_not] at hu'
  obtain ⟨huA, huN⟩ := hu'
  rw [mem_finsetClosedNeighborFinset] at huN
  obtain ⟨v, hvA, hadj⟩ := huN.resolve_left huA
  exact ⟨v, Finset.mem_coe.mpr (Finset.mem_union_left _ hvA), hadj.symm⟩

/-- `A` and the undominated remainder `Finset.univ \ G.finsetClosedNeighborFinset A` are always
disjoint. -/
theorem disjoint_domAlteration_sdiff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (A : Finset V) :
    Disjoint A (Finset.univ \ G.finsetClosedNeighborFinset A) := by
  rw [Finset.disjoint_right]
  intro v hv hvA
  exact (Finset.mem_sdiff.mp hv).2 ((G.mem_finsetClosedNeighborFinset A v).mpr (Or.inl hvA))

/-- Exact vertex-weight decomposition of `G.domAlteration A` into the weight on `A` plus the
weight on `Finset.univ \ G.finsetClosedNeighborFinset A`. -/
theorem subsetWeight_domAlteration {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (A : Finset V) :
    subsetWeight w (G.domAlteration A) =
      subsetWeight w A + subsetWeight w (Finset.univ \ G.finsetClosedNeighborFinset A) :=
  subsetWeight_union_disjoint w (G.disjoint_domAlteration_sdiff A)

/-- **Probabilistic weighted domination master bound** (`closedNeighborFinset` form): for any
finite simple graph `G`, any (possibly signed) vertex weight `w : V → ℝ`, and any vertex inclusion
probabilities `p : V → unitInterval`,
$$\gamma_w(G) \le \sum_{v \in V} w(v)\Bigl(p(v) + \prod_{u \in N_G[v]} (1 - p(u))\Bigr).$$ -/
theorem weightedDominationNumber_le_sum_prob_closedNeighborFinset {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (w : V → ℝ) (p : V → unitInterval) :
    G.weightedDominationNumber w ≤
      ∑ v : V, w v * ((p v : ℝ) + ∏ u ∈ G.closedNeighborFinset v, (1 - (p u : ℝ))) := by
  let μ : Measure (Set V) := inhomogeneousSetMeasure p
  let E₁ : V → Set (Set V) := fun v ↦ {A : Set V | v ∈ A}
  let E₂ : V → Set (Set V) := fun v ↦
    {A : Set V | Disjoint (G.closedNeighborFinset v : Set V) A}
  have hmeas₁ : ∀ v : V, MeasurableSet (E₁ v) := fun v ↦ measurableSet_mem v
  have hmeas₂ : ∀ v : V, MeasurableSet (E₂ v) := fun v ↦ by
    have hInter : E₂ v = ⋂ u ∈ G.closedNeighborFinset v, {A : Set V | u ∉ A} := by
      ext A; simp [E₂, Set.disjoint_left]
    rw [hInter]
    exact (G.closedNeighborFinset v).measurableSet_biInter fun u _ ↦ measurableSet_notMem u
  let term : V → Set V → ℝ := fun v A ↦
    (E₁ v).indicator (fun _ ↦ w v) A + (E₂ v).indicator (fun _ ↦ w v) A
  have hint_term : ∀ v : V, Integrable (term v) μ := fun v ↦
    ((integrable_const (w v)).indicator (hmeas₁ v)).add
      ((integrable_const (w v)).indicator (hmeas₂ v))
  obtain ⟨hint_sum, hint_sum_eq⟩ :=
    integrable_and_integral_finset_sum μ Finset.univ term fun v _ ↦ hint_term v
  have hsum_ite : ∀ S : Finset V, subsetWeight w S = ∑ v : V, if v ∈ S then w v else 0 := by
    intro S
    rw [subsetWeight_def, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp
  have hp_bound : ∀ A : Set V,
      G.weightedDominationNumber w ≤ ∑ v : V, term v A := by
    intro A
    let Af : Finset V := (Set.toFinite A).toFinset
    have hmem_Af : ∀ u : V, u ∈ Af ↔ u ∈ A := fun u ↦ Set.Finite.mem_toFinset (Set.toFinite A)
    have hdom : G.IsDominatingSet (G.domAlteration Af : Set V) :=
      G.isDominatingSet_domAlteration Af
    have hle := G.weightedDominationNumber_le_of_isDominatingSet hdom w
    refine hle.trans_eq ?_
    rw [G.subsetWeight_domAlteration w Af, hsum_ite Af,
      hsum_ite (Finset.univ \ G.finsetClosedNeighborFinset Af), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hv1 : (v ∈ Af) ↔ A ∈ E₁ v := hmem_Af v
    have hv2 : (v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af) ↔ A ∈ E₂ v := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_finsetClosedNeighborFinset,
        E₂, Set.mem_ofPred_eq, Set.disjoint_left, Finset.mem_coe, mem_closedNeighborFinset]
      refine ⟨fun hnot u huv huA ↦ hnot ?_, fun hdisj hv ↦ ?_⟩
      · rcases huv with rfl | hadj
        · exact Or.inl ((hmem_Af u).mpr huA)
        · exact Or.inr ⟨u, (hmem_Af u).mpr huA, hadj.symm⟩
      · rcases hv with hvA | ⟨u, huA, hadj⟩
        · exact hdisj (Or.inl rfl) ((hmem_Af v).mp hvA)
        · exact hdisj (Or.inr hadj.symm) ((hmem_Af u).mp huA)
    have heq1 : (if v ∈ Af then w v else 0) = (E₁ v).indicator (fun _ ↦ w v) A := by
      by_cases h1 : v ∈ Af
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h, Set.indicator_of_mem (hv1.mp h1)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, Set.indicator_of_notMem (mt hv1.mpr h1)]
    have heq2 : (if v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af then w v else 0) =
        (E₂ v).indicator (fun _ ↦ w v) A := by
      by_cases h2 : v ∈ Finset.univ \ G.finsetClosedNeighborFinset Af
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h2 h, Set.indicator_of_mem (hv2.mp h2)]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h2, Set.indicator_of_notMem (mt hv2.mpr h2)]
    dsimp only [term]
    rw [heq1, heq2]
  have hint_const : Integrable (fun _ : Set V ↦ G.weightedDominationNumber w) μ :=
    integrable_const _
  have hmono : ∫ _A, G.weightedDominationNumber w ∂μ ≤ ∫ A, (∑ v : V, term v A) ∂μ :=
    integral_mono hint_const hint_sum hp_bound
  have hlhs : ∫ _A, G.weightedDominationNumber w ∂μ = G.weightedDominationNumber w := by
    simp
  have hrhs : ∫ A, (∑ v : V, term v A) ∂μ =
      ∑ v : V, w v * ((p v : ℝ) + ∏ u ∈ G.closedNeighborFinset v, (1 - (p u : ℝ))) := by
    rw [hint_sum_eq]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hadd := integral_add (μ := μ)
      ((integrable_const (w v)).indicator (hmeas₁ v))
      ((integrable_const (w v)).indicator (hmeas₂ v))
    dsimp only [term]
    rw [hadd, integral_indicator_const _ (hmeas₁ v), integral_indicator_const _ (hmeas₂ v),
      smul_eq_mul, smul_eq_mul, inhomogeneousSetMeasure_real_mem p v,
      inhomogeneousSetMeasure_real_disjoint p (G.closedNeighborFinset v)]
    ring
  rwa [hlhs, hrhs] at hmono

/-- **Probabilistic weighted domination master bound**: for any finite simple graph `G` (without
requiring `[DecidableEq V]`), any vertex weight `w : V → ℝ`, and any vertex inclusion probabilities
`p : V → unitInterval`,
$$\gamma_w(G) \le \sum_{v \in V} w(v)\Bigl(p(v) + \prod_{u \in N_G[v]} (1 - p(u))\Bigr).$$ -/
theorem weightedDominationNumber_le_sum_prob {V : Type*} [Fintype V]
    (G : SimpleGraph V) (w : V → ℝ) (p : V → unitInterval) :
    G.weightedDominationNumber w ≤
      ∑ v : V, w v *
        ((p v : ℝ) + ∏ u ∈ (Set.toFinite (G.closedNeighborSet v)).toFinset, (1 - (p u : ℝ))) := by
  classical
  refine (G.weightedDominationNumber_le_sum_prob_closedNeighborFinset w p).trans_eq ?_
  refine Finset.sum_congr rfl fun v _ ↦ congrArg (w v * ·) (congrArg ((p v : ℝ) + ·) ?_)
  exact Finset.prod_congr (by ext u; simp) fun _ _ ↦ rfl

end ProbabilisticAlteration

/-! ### 3. Uniform Weighted and Unweighted Caro–Roditty and Alon–Spencer Bounds -/

section UniformBounds

private lemma card_toFinset_closedNeighborSet {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    (Set.toFinite (G.closedNeighborSet v)).toFinset.card = G.degree v + 1 := by
  have hncard : (G.closedNeighborSet v).ncard = G.degree v + 1 := by
    rw [closedNeighborSet_def,
      Set.ncard_insert_of_notMem (by simp) (Set.toFinite (G.neighborSet v)), ncard_neighborSet]
  rwa [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]

private lemma weightedDominationNumber_le_uniform_prob {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ v, 0 ≤ w v)
    (p : unitInterval) :
    G.weightedDominationNumber w ≤
      ((p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1)) * univWeight w := by
  have h0 : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
  have h1 : 1 - (p : ℝ) ≤ 1 := sub_le_self 1 (unitInterval.nonneg p)
  calc
    G.weightedDominationNumber w ≤
        ∑ v : V, w v *
          ((p : ℝ) + ∏ _u ∈ (Set.toFinite (G.closedNeighborSet v)).toFinset, (1 - (p : ℝ))) :=
      G.weightedDominationNumber_le_sum_prob w fun _ ↦ p
    _ = ∑ v : V, w v * ((p : ℝ) + (1 - (p : ℝ)) ^ (G.degree v + 1)) := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.prod_const, card_toFinset_closedNeighborSet]
    _ ≤ ∑ v : V, w v * ((p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1)) := by
      refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (hw v)
      exact pow_le_pow_of_le_one h0 h1 (Nat.add_le_add_right (G.minDegree_le_degree v) 1)
    _ = ((p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1)) * univWeight w := by
      rw [univWeight_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

/-- **Weighted Caro–Roditty bound**: for every finite simple graph `G` with minimum degree
`δ = G.minDegree ≥ 1` and every nonnegative vertex weight `w : V → ℝ`,
$$\gamma_w(G) \le \left(1 - \frac{\delta}{(1 + \delta)^{1 + 1/\delta}}\right) W(V).$$ -/
theorem weightedDominationNumber_le_caroRoditty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    G.weightedDominationNumber w ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
        univWeight w := by
  set d : ℝ := (G.minDegree : ℝ)
  have hd_ge_one : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hδ
  have hd_pos : 0 < d := by linarith
  have h1d_pos : 0 < 1 + d := by linarith
  have h1d_ge : 1 ≤ 1 + d := by linarith
  let q : ℝ := (1 + d) ^ (-(1 / d))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos h1d_pos _
  have hneg : -(1 / d) ≤ 0 := neg_nonpos.mpr (div_nonneg zero_le_one hd_pos.le)
  have hq_le_one : q ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1d_ge hneg
  let p : unitInterval := ⟨1 - q, sub_nonneg.mpr hq_le_one, by linarith⟩
  have hp_sub : 1 - (p : ℝ) = q := by change 1 - (1 - q) = q; ring
  have hpow : (1 - (p : ℝ)) ^ (G.minDegree + 1) =
      1 / (1 + d) ^ (1 + 1 / d) := by
    rw [hp_sub, ← Real.rpow_natCast q (G.minDegree + 1), ← Real.rpow_mul h1d_pos.le]
    have hexp : -(1 / d) * ((G.minDegree + 1 : ℕ) : ℝ) = -(1 + 1 / d) := by
      have hcast : ((G.minDegree + 1 : ℕ) : ℝ) = d + 1 := by simp [d]
      rw [hcast]
      field_simp [hd_pos.ne']
    rw [hexp, Real.rpow_neg h1d_pos.le, ← one_div]
  have hfactor : (p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1) =
      1 - d / (1 + d) ^ (1 + 1 / d) := by
    have hq_split : q = (1 + d) / (1 + d) ^ (1 + 1 / d) := by
      have hden_pos : 0 < (1 + d) ^ (1 + 1 / d) := Real.rpow_pos_of_pos h1d_pos _
      rw [eq_div_iff hden_pos.ne', ← Real.rpow_add h1d_pos]
      have hexp2 : -(1 / d) + (1 + 1 / d) = (1 : ℝ) := by ring
      change (1 + d) ^ (-(1 / d) + (1 + 1 / d)) = 1 + d
      rw [hexp2, Real.rpow_one]
    change 1 - q + (1 - (p : ℝ)) ^ (G.minDegree + 1) = 1 - d / (1 + d) ^ (1 + 1 / d)
    rw [hpow, hq_split]
    ring
  exact (weightedDominationNumber_le_uniform_prob G hw p).trans_eq (by rw [hfactor])

/-- **Unweighted Caro–Roditty bound**: for every finite simple graph `G` with minimum
degree `δ = G.minDegree ≥ 1`,
$$\gamma(G) \le \left(1 - \frac{\delta}{(1 + \delta)^{1 + 1/\delta}}\right) |V|.$$ -/
theorem dominationNumber_le_caroRoditty {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree) :
    (G.dominationNumber : ℝ) ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
        (Fintype.card V : ℝ) := by
  simpa using G.weightedDominationNumber_le_caroRoditty hδ (fun _ ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one)

/-- **Weighted Alon–Spencer bound**: for every finite simple graph `G` and every nonnegative vertex
weight `w : V → ℝ`,
$$\gamma_w(G) \le \frac{\ln(\delta(G) + 1) + 1}{\delta(G) + 1}\, W(V).$$ -/
theorem weightedDominationNumber_le_alonSpencer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (hw : ∀ v, 0 ≤ w v) :
    G.weightedDominationNumber w ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * univWeight w := by
  by_cases hδ : G.minDegree = 0
  · rw [hδ]
    simpa using G.weightedDominationNumber_le_univWeight w
  · set d1 : ℝ := (G.minDegree : ℝ) + 1
    have hd_ge : 1 ≤ G.minDegree := Nat.pos_of_ne_zero hδ
    have hd_ge_one : (1 : ℝ) ≤ (G.minDegree : ℝ) := Nat.one_le_cast.mpr hd_ge
    have hd1_ge_two : 2 ≤ d1 := by linarith
    have hd1_pos : 0 < d1 := by linarith
    have hlog_nonneg : 0 ≤ Real.log d1 := Real.log_nonneg (by linarith)
    have hlog_le : Real.log d1 ≤ d1 := by
      linarith [Real.log_le_sub_one_of_pos hd1_pos]
    let p : unitInterval :=
      ⟨Real.log d1 / d1, div_nonneg hlog_nonneg hd1_pos.le,
        (div_le_one hd1_pos).mpr hlog_le⟩
    have h1mp_nonneg : 0 ≤ 1 - (p : ℝ) := unitInterval.one_sub_nonneg p
    have h1mp_le_exp : 1 - (p : ℝ) ≤ Real.exp (-(p : ℝ)) := by
      linarith [Real.add_one_le_exp (-(p : ℝ))]
    have hpow_le : (1 - (p : ℝ)) ^ (G.minDegree + 1) ≤ 1 / d1 := by
      calc
        (1 - (p : ℝ)) ^ (G.minDegree + 1) ≤ (Real.exp (-(p : ℝ))) ^ (G.minDegree + 1) :=
          pow_le_pow_left₀ h1mp_nonneg h1mp_le_exp (G.minDegree + 1)
        _ = Real.exp (-(Real.log d1)) := by
          rw [← Real.exp_nat_mul]
          congr 1
          have hcast : ((G.minDegree + 1 : ℕ) : ℝ) = d1 := by simp [d1]
          rw [hcast]
          change d1 * -(Real.log d1 / d1) = -Real.log d1
          field_simp [hd1_pos.ne']
        _ = 1 / d1 := by rw [Real.exp_neg, Real.exp_log hd1_pos, one_div]
    have hcoeff : (p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1) ≤
        (Real.log d1 + 1) / d1 := by
      calc
        (p : ℝ) + (1 - (p : ℝ)) ^ (G.minDegree + 1) ≤ Real.log d1 / d1 + 1 / d1 :=
          add_le_add_right hpow_le _
        _ = (Real.log d1 + 1) / d1 := by ring
    exact (weightedDominationNumber_le_uniform_prob G hw p).trans
      (mul_le_mul_of_nonneg_right hcoeff (subsetWeight_nonneg hw Finset.univ))

/-- **Signed weighted Alon–Spencer bound**: because unconstrained dominating sets can freely absorb
all negative-weight vertices and the Alon–Spencer factor satisfies
$\frac{\ln(\delta + 1) + 1}{\delta + 1} \le 1$, the bound
$\gamma_w(G) \le \frac{\ln(\delta + 1) + 1}{\delta + 1} W(V)$ holds for **every** real vertex
weight `w : V → ℝ` (without nonnegativity). -/
theorem weightedDominationNumber_le_alonSpencer_signed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) :
    G.weightedDominationNumber w ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * univWeight w := by
  classical
  set d1 : ℝ := (G.minDegree : ℝ) + 1
  set c : ℝ := (Real.log d1 + 1) / d1
  have hd1_pos : 0 < d1 := by positivity
  have hc_le_one : c ≤ 1 := by
    rw [div_le_one hd1_pos]
    linarith [Real.log_le_sub_one_of_pos hd1_pos]
  let wPos : V → ℝ := fun v ↦ max (w v) 0
  have hwPos : ∀ v, 0 ≤ wPos v := fun v ↦ le_max_right _ _
  let N : Finset V := Finset.univ.filter fun v ↦ w v < 0
  obtain ⟨Dpos, hDpos, hEqPos⟩ := G.exists_isDominatingSet_weight_eq_weightedDominationNumber wPos
  let D : Finset V := Dpos ∪ N
  have hD : G.IsDominatingSet (D : Set V) :=
    hDpos.mono (by intro u hu; exact Finset.mem_coe.mpr (Finset.mem_union_left N hu))
  have hwD : subsetWeight w D = subsetWeight wPos Dpos + subsetWeight w N := by
    rw [subsetWeight_def, subsetWeight_def, subsetWeight_def]
    have hsplitD : D = (Dpos \ N) ∪ N := Finset.sdiff_union_self_eq_union.symm
    rw [hsplitD, Finset.sum_union Finset.sdiff_disjoint]
    have hsplitPos : ∑ v ∈ Dpos, wPos v = ∑ v ∈ Dpos \ N, w v := by
      conv_lhs => rw [← Finset.sdiff_union_inter Dpos N]
      rw [Finset.sum_union (Finset.disjoint_sdiff_inter Dpos N)]
      have h0 : ∑ v ∈ Dpos ∩ N, wPos v = 0 := Finset.sum_eq_zero fun v hv ↦ by
        have hlt : w v < 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
        exact max_eq_right hlt.le
      rw [h0, add_zero]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hge : 0 ≤ w v := le_of_not_gt fun hlt ↦
        (Finset.mem_sdiff.mp hv).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hlt⟩)
      exact max_eq_left hge
    linarith
  have htot : univWeight w = univWeight wPos + subsetWeight w N := by
    rw [univWeight_def, univWeight_def, subsetWeight_def,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ w v < 0)]
    have hposUniv : ∑ v : V, wPos v = ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ w v < 0), w v := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v ↦ w v < 0)]
      have h0 : ∑ v ∈ Finset.univ.filter (fun v ↦ w v < 0), wPos v = 0 :=
        Finset.sum_eq_zero fun v hv ↦ max_eq_right (Finset.mem_filter.mp hv).2.le
      rw [h0, zero_add]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      exact max_eq_left (not_lt.mp (Finset.mem_filter.mp hv).2)
    change ∑ v ∈ N, w v + ∑ v ∈ Finset.univ.filter (fun v ↦ ¬ w v < 0), w v = _
    linarith
  have hN_nonpos : subsetWeight w N ≤ 0 :=
    Finset.sum_nonpos fun v hv ↦ (Finset.mem_filter.mp hv).2.le
  have hASPos : G.weightedDominationNumber wPos ≤ c * univWeight wPos :=
    G.weightedDominationNumber_le_alonSpencer wPos hwPos
  have hleD := G.weightedDominationNumber_le_of_isDominatingSet hD w
  have hmulN : (1 - c) * subsetWeight w N ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc_le_one) hN_nonpos
  nlinarith

/-- **Unweighted Alon–Spencer bound**: for every finite simple graph `G`,
$$\gamma(G) \le \frac{\ln(\delta(G) + 1) + 1}{\delta(G) + 1}\, |V|.$$ -/
theorem dominationNumber_le_alonSpencer {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.dominationNumber : ℝ) ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) *
        (Fintype.card V : ℝ) := by
  simpa using G.weightedDominationNumber_le_alonSpencer (fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)

/-- For any nonnegative constant vertex weight `w = fun _ ↦ c` (`0 ≤ c`) on a graph with
`1 ≤ G.minDegree`, `minCardWeightedDominationNumber` satisfies the Caro–Roditty bound. -/
theorem minCardWeightedDominationNumber_le_caroRoditty_of_const_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hδ : 1 ≤ G.minDegree)
    {c : ℝ} (hc : 0 ≤ c) :
    G.minCardWeightedDominationNumber (fun _ ↦ c) ≤
      (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
        univWeight (fun _ : V ↦ c) := by
  rw [minCardWeightedDominationNumber_const, univWeight_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (G.dominationNumber_le_caroRoditty hδ) hc

/-- For any nonnegative constant vertex weight `w = fun _ ↦ c` (`0 ≤ c`),
`minCardWeightedDominationNumber` satisfies the Alon–Spencer bound. -/
theorem minCardWeightedDominationNumber_le_alonSpencer_of_const_nonneg {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {c : ℝ} (hc : 0 ≤ c) :
    G.minCardWeightedDominationNumber (fun _ ↦ c) ≤
      ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) *
        univWeight (fun _ : V ↦ c) := by
  rw [minCardWeightedDominationNumber_const, univWeight_const, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right G.dominationNumber_le_alonSpencer hc

end UniformBounds

/-! ### 4. Concrete Nontrivial Witnesses and Hypothesis Sharpness -/

section Witnesses

/-- Concrete evaluation on $K_2$ with asymmetric positive weights $w(0) = 2$, $w(1) = 5$:
$\gamma_w(K_2) = \gamma_w^{\min}(K_2) = 2$, $\mathrm{ave}(w) = 7/2$, and both the Caro–Roditty
bound $(3/4)\cdot 7 = 21/4$ and the Alon–Spencer bound $\frac{\ln 2 + 1}{2}\cdot 7$ hold
strictly. -/
theorem weightedDomination_bounds_top_fin_two :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := ![2, 5]
    G.weightedDominationNumber w = 2 ∧
      G.minCardWeightedDominationNumber w = 2 ∧
      aveWeight w = 7 / 2 ∧
      G.weightedDominationNumber w <
        (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
          univWeight w ∧
      G.weightedDominationNumber w <
        ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * univWeight w := by
  dsimp only
  have hminDeg : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by simp
  have htot : univWeight (![2, 5] : Fin 2 → ℝ) = 7 := by
    rw [univWeight_def, Fin.sum_univ_two]
    norm_num
  have haveW : aveWeight (![2, 5] : Fin 2 → ℝ) = 7 / 2 := by
    rw [aveWeight_def, Fin.sum_univ_two]
    norm_num
  have hdom0 :
      (⊤ : SimpleGraph (Fin 2)).IsDominatingSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
    rw [isDominatingSet_iff]
    intro u
    fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by decide⟩
  have hw_low : ∀ D : Finset (Fin 2),
      (⊤ : SimpleGraph (Fin 2)).IsDominatingSet (D : Set (Fin 2)) →
        (2 : ℝ) ≤ subsetWeight (![2, 5] : Fin 2 → ℝ) D := by
    intro D hD
    have hne : D.Nonempty := by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      subst hem
      rw [Finset.coe_empty, isDominatingSet_empty_iff] at hD
      exact hD.false 0
    obtain ⟨v, hv⟩ := hne
    calc
      (2 : ℝ) ≤ (![2, 5] : Fin 2 → ℝ) v := by fin_cases v <;> norm_num
      _ = subsetWeight (![2, 5] : Fin 2 → ℝ) {v} := (subsetWeight_singleton _ v).symm
      _ ≤ subsetWeight (![2, 5] : Fin 2 → ℝ) D :=
        subsetWeight_mono (fun u ↦ by fin_cases u <;> norm_num)
          (Finset.singleton_subset_iff.mpr hv)
  have hwd : (⊤ : SimpleGraph (Fin 2)).weightedDominationNumber (![2, 5] : Fin 2 → ℝ) = 2 := by
    refine le_antisymm ?_ (le_weightedDominationNumber_of_forall hw_low)
    simpa [subsetWeight_singleton] using
      (⊤ : SimpleGraph (Fin 2)).weightedDominationNumber_le_of_isDominatingSet hdom0
        (![2, 5] : Fin 2 → ℝ)
  have hmcd :
      (⊤ : SimpleGraph (Fin 2)).minCardWeightedDominationNumber (![2, 5] : Fin 2 → ℝ) = 2 := by
    refine le_antisymm ?_ ?_
    · have hc0 : ({0} : Finset (Fin 2)).card = (⊤ : SimpleGraph (Fin 2)).dominationNumber := by
        rw [dominationNumber_top_fin_two]; rfl
      simpa [subsetWeight_singleton] using
        (⊤ : SimpleGraph (Fin 2)).minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq
          hdom0 hc0 (![2, 5] : Fin 2 → ℝ)
    · refine le_trans ?_
        ((⊤ : SimpleGraph (Fin 2)).weightedDominationNumber_le_minCardWeightedDominationNumber
          (![2, 5] : Fin 2 → ℝ))
      rw [hwd]
  refine ⟨hwd, hmcd, haveW, ?_, ?_⟩
  · rw [hwd, hminDeg, htot]
    have hpow2 : ((1 : ℝ) + 1) ^ ((1 : ℝ) + 1 / 1) = 4 := by norm_num
    norm_num [hpow2]
  · rw [hwd, hminDeg, htot]
    have hlog2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have heq : (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [heq]
    linarith

/-- Concrete evaluation on the $5$-cycle $C_5$ with unit weights: $\gamma(C_5) = 2$,
$\delta(C_5) = 2$, and both the Caro–Roditty and Alon–Spencer bounds hold strictly on $C_5$. -/
theorem weightedDomination_bounds_cycleGraph_five :
    let G := cycleGraph 5
    G.weightedDominationNumber (fun _ ↦ (1 : ℝ)) = 2 ∧
      G.minDegree = 2 ∧
      (G.dominationNumber : ℝ) ≤
        (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) * 5 ∧
      (G.dominationNumber : ℝ) <
        ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * 5 := by
  dsimp only
  have hreg : (cycleGraph 5).IsRegularOfDegree 2 :=
    fun v ↦ cycleGraph_degree_three_le (n := 2)
  have hminDeg : (cycleGraph 5).minDegree = 2 := hreg.minDegree_eq
  have hdom5 : (cycleGraph 5).dominationNumber = 2 := by
    refine le_antisymm ?_ ?_
    · refine (cycleGraph 5).dominationNumber_le_of_isDominatingSet (S := {0, 2})
        (isDominatingSet_iff.mpr fun u ↦ ?_)
      fin_cases u
      · exact Or.inl (by simp)
      · exact Or.inr ⟨0, by simp, by decide⟩
      · exact Or.inl (by simp)
      · exact Or.inr ⟨2, by simp, by decide⟩
      · exact Or.inr ⟨0, by simp, by decide⟩
    · obtain ⟨S, hS, hcard⟩ := (cycleGraph 5).exists_isDominatingSet_card_eq_dominationNumber
      rw [← hcard]
      by_contra! hlt
      rcases (by omega : S.card = 0 ∨ S.card = 1) with hc0 | hc1
      · rw [Finset.card_eq_zero.mp hc0, Finset.coe_empty, isDominatingSet_empty_iff] at hS
        exact hS.false 0
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hS (v + 2)).resolve_left (by simp)
        obtain rfl : v = w := (Finset.mem_singleton.mp hw).symm
        fin_cases v <;> revert hadj <;> decide
  refine ⟨by rw [weightedDominationNumber_const_one, hdom5]; norm_num, hminDeg, ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      (cycleGraph 5).dominationNumber_le_caroRoditty (by omega)
  · rw [hdom5, hminDeg]
    have hlog3 : (1.09 : ℝ) < Real.log 3 := lt_trans (by norm_num) Real.log_three_gt_d9
    have heq : (((2 : ℕ) : ℝ) + 1) = (3 : ℝ) := by norm_num
    rw [heq]
    linarith

/-- Strict separation witness between unconstrained and minimum-cardinality weighted domination:
on $K_2$ with negative weights $w(0) = -3$, $w(1) = -2$, the full vertex set `{0, 1}` achieves
$\gamma_w(K_2) = -5$, whereas every cardinality-$1$ dominating set has weight at least $-3$, so
$\gamma_w(K_2) = -5 < -3 = \gamma_w^{\min}(K_2)$. -/
theorem weightedDominationNumber_lt_minCardWeightedDominationNumber_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := ![-3, -2]
    G.weightedDominationNumber w = -5 ∧
      G.minCardWeightedDominationNumber w = -3 ∧
      G.weightedDominationNumber w < G.minCardWeightedDominationNumber w := by
  dsimp only
  have hwd : (⊤ : SimpleGraph (Fin 2)).weightedDominationNumber (![-3, -2] : Fin 2 → ℝ) = -5 := by
    refine le_antisymm ?_ ?_
    · have huniv := (⊤ : SimpleGraph (Fin 2)).weightedDominationNumber_le_univWeight
        (![-3, -2] : Fin 2 → ℝ)
      rw [univWeight_def, Fin.sum_univ_two] at huniv
      norm_num at huniv
      exact huniv
    · refine le_weightedDominationNumber_of_forall fun D _ ↦ ?_
      have hsub : D ⊆ Finset.univ := Finset.subset_univ D
      have hsdiff : subsetWeight (![-3, -2] : Fin 2 → ℝ) Finset.univ =
          subsetWeight (![-3, -2] : Fin 2 → ℝ) D +
            subsetWeight (![-3, -2] : Fin 2 → ℝ) (Finset.univ \ D) := by
        rw [← subsetWeight_union_disjoint _ disjoint_sdiff_self_right,
          Finset.union_sdiff_of_subset hsub]
      have hneg : subsetWeight (![-3, -2] : Fin 2 → ℝ) (Finset.univ \ D) ≤ 0 :=
        Finset.sum_nonpos fun v _ ↦ by fin_cases v <;> norm_num
      have htot : subsetWeight (![-3, -2] : Fin 2 → ℝ) Finset.univ = -5 := by
        rw [subsetWeight_def, Fin.sum_univ_two]; norm_num
      linarith
  have hmcd :
      (⊤ : SimpleGraph (Fin 2)).minCardWeightedDominationNumber (![-3, -2] : Fin 2 → ℝ) = -3 := by
    have hdom0 :
        (⊤ : SimpleGraph (Fin 2)).IsDominatingSet (({0} : Finset (Fin 2)) : Set (Fin 2)) := by
      rw [isDominatingSet_iff]
      intro u
      fin_cases u
      · exact Or.inl (by simp)
      · exact Or.inr ⟨0, by simp, by decide⟩
    have hc0 : ({0} : Finset (Fin 2)).card = (⊤ : SimpleGraph (Fin 2)).dominationNumber := by
      rw [dominationNumber_top_fin_two]; rfl
    refine le_antisymm ?_ ?_
    · simpa [subsetWeight_singleton] using
        (⊤ : SimpleGraph (Fin 2)).minCardWeightedDominationNumber_le_of_isDominatingSet_card_eq
          hdom0 hc0 (![-3, -2] : Fin 2 → ℝ)
    · obtain ⟨D, _, hc, hEq⟩ :=
        exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
          (⊤ : SimpleGraph (Fin 2)) (![-3, -2] : Fin 2 → ℝ)
      rw [dominationNumber_top_fin_two] at hc
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
      rw [← hEq, subsetWeight_singleton]
      fin_cases v <;> norm_num
  exact ⟨hwd, hmcd, by linarith⟩

/-- Negative-weight sharpness witness for `minCardWeightedDominationNumber`: on $K_2$ with constant
negative weight `w = -1`, both the Alon–Spencer bound and the Caro–Roditty bound for
`minCardWeightedDominationNumber` fail (`-1 > -(ln 2 + 1)` and `-1 > -3/2`). -/
theorem not_minCardWeightedDominationNumber_le_alonSpencer_of_neg_witness :
    let G : SimpleGraph (Fin 2) := ⊤
    let w : Fin 2 → ℝ := fun _ ↦ -1
    ¬ (G.minCardWeightedDominationNumber w ≤
        ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * univWeight w) ∧
    ¬ (G.minCardWeightedDominationNumber w ≤
        (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
          univWeight w) := by
  dsimp only
  have hminDeg : (⊤ : SimpleGraph (Fin 2)).minDegree = 1 := by simp
  rw [minCardWeightedDominationNumber_const, dominationNumber_top_fin_two, univWeight_const,
    hminDeg]
  refine ⟨?_, ?_⟩
  · have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have heq : (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [heq]
    norm_num
    linarith
  · have hpow2 : ((1 : ℝ) + 1) ^ ((1 : ℝ) + 1 / 1) = 4 := by norm_num
    norm_num [hpow2]

/-- Asymmetric positive-weight sharpness witness for `minCardWeightedDominationNumber`: even with
strictly positive weights (`0 < w v`), `minCardWeightedDominationNumber` can violate both the
Alon–Spencer and Caro–Roditty total-weight bounds. Specifically, on the $3$-vertex path $P_3$
(`pathGraph 3`, $\delta = 1$, $\gamma = 1$, unique minimum-cardinality dominating set `{1}`) with
$w(0) = 1$, $w(1) = 20$, $w(2) = 1$ ($W(V) = 22$), one has $\gamma_w^{\min}(P_3) = 20$ whereas
$(3/4)\cdot 22 = 33/2 < 20$ and $\frac{\ln 2 + 1}{2}\cdot 22 < 19 < 20$, while unconstrained
weighted domination selects the two leaves `{0, 2}` of total weight $\gamma_w(P_3) = 2$. -/
theorem not_minCardWeightedDominationNumber_le_alonSpencer_mul_aveWeight_witness :
    let G : SimpleGraph (Fin 3) := pathGraph 3
    let w : Fin 3 → ℝ := ![1, 20, 1]
    (∀ v, 0 < w v) ∧
      G.weightedDominationNumber w = 2 ∧
      G.minCardWeightedDominationNumber w = 20 ∧
      ¬ (G.minCardWeightedDominationNumber w ≤
          ((Real.log ((G.minDegree : ℝ) + 1) + 1) / ((G.minDegree : ℝ) + 1)) * univWeight w) ∧
      ¬ (G.minCardWeightedDominationNumber w ≤
          (1 - (G.minDegree : ℝ) / (1 + (G.minDegree : ℝ)) ^ (1 + 1 / (G.minDegree : ℝ))) *
            univWeight w) := by
  dsimp only
  have hpos : ∀ v : Fin 3, 0 < (![1, 20, 1] : Fin 3 → ℝ) v := fun v ↦ by
    fin_cases v <;> norm_num
  have hdeg0 : (pathGraph 3).degree (0 : Fin 3) = 1 := by
    rw [← card_neighborFinset_eq_degree]
    decide
  have hdeg_ge : ∀ v : Fin 3, 1 ≤ (pathGraph 3).degree v := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hminDeg : (pathGraph 3).minDegree = 1 := by
    refine le_antisymm ?_ ?_
    · simpa [hdeg0] using (pathGraph 3).minDegree_le_degree (0 : Fin 3)
    · obtain ⟨v, hv⟩ := (pathGraph 3).exists_minimal_degree_vertex
      rw [hv]
      exact hdeg_ge v
  have hdom1 : (pathGraph 3).IsDominatingSet (({1} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [isDominatingSet_iff]
    intro u
    fin_cases u
    · exact Or.inr ⟨1, by simp, by decide⟩
    · exact Or.inl (by simp)
    · exact Or.inr ⟨1, by simp, by decide⟩
  have hdomNum : (pathGraph 3).dominationNumber = 1 := by
    refine le_antisymm ?_ (pathGraph 3).one_le_dominationNumber_of_nonempty
    exact (pathGraph 3).dominationNumber_le_of_isDominatingSet hdom1
  have huniq1 : ∀ D : Finset (Fin 3),
      (pathGraph 3).IsDominatingSet (D : Set (Fin 3)) → D.card = 1 → D = {1} := by
    intro D hD hc
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc
    fin_cases v
    · exfalso
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD 2).resolve_left (by simp)
      obtain rfl : w = 0 := Finset.mem_singleton.mp hw
      revert hadj; decide
    · rfl
    · exfalso
      obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD 0).resolve_left (by simp)
      obtain rfl : w = 2 := Finset.mem_singleton.mp hw
      revert hadj; decide
  have hmcd :
      (pathGraph 3).minCardWeightedDominationNumber (![1, 20, 1] : Fin 3 → ℝ) = 20 := by
    obtain ⟨D, hD, hc, hEq⟩ :=
      exists_isDominatingSet_card_eq_weight_eq_minCardWeightedDominationNumber
        (pathGraph 3) (![1, 20, 1] : Fin 3 → ℝ)
    rw [hdomNum] at hc
    rw [← hEq, huniq1 D hD hc, subsetWeight_singleton]
    norm_num
  have hdom02 : (pathGraph 3).IsDominatingSet (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    rw [isDominatingSet_iff]
    intro u
    fin_cases u
    · exact Or.inl (by simp)
    · exact Or.inr ⟨0, by simp, by decide⟩
    · exact Or.inl (by simp)
  have hwd : (pathGraph 3).weightedDominationNumber (![1, 20, 1] : Fin 3 → ℝ) = 2 := by
    refine le_antisymm ?_ ?_
    · refine ((pathGraph 3).weightedDominationNumber_le_of_isDominatingSet hdom02 _).trans_eq ?_
      rw [subsetWeight_insert _ (by decide), subsetWeight_singleton]
      norm_num
    · refine le_weightedDominationNumber_of_forall fun D hD ↦ ?_
      by_cases h1 : (1 : Fin 3) ∈ D
      · calc
          (2 : ℝ) ≤ 20 := by norm_num
          _ = subsetWeight (![1, 20, 1] : Fin 3 → ℝ) {1} := by
            rw [subsetWeight_singleton]; norm_num
          _ ≤ subsetWeight (![1, 20, 1] : Fin 3 → ℝ) D :=
            subsetWeight_mono (fun v ↦ (hpos v).le) (Finset.singleton_subset_iff.mpr h1)
      · have h0 : (0 : Fin 3) ∈ D := by
          by_contra h0
          obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD 0).resolve_left h0
          fin_cases w
          · exact h0 hw
          · exact h1 hw
          · revert hadj; decide
        have h2 : (2 : Fin 3) ∈ D := by
          by_contra h2
          obtain ⟨w, hw, hadj⟩ := (isDominatingSet_iff.mp hD 2).resolve_left h2
          fin_cases w
          · revert hadj; decide
          · exact h1 hw
          · exact h2 hw
        have hsub : ({0, 2} : Finset (Fin 3)) ⊆ D := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        calc
          (2 : ℝ) = subsetWeight (![1, 20, 1] : Fin 3 → ℝ) {0, 2} := by
            rw [subsetWeight_insert _ (by decide), subsetWeight_singleton]; norm_num
          _ ≤ subsetWeight (![1, 20, 1] : Fin 3 → ℝ) D :=
            subsetWeight_mono (fun v ↦ (hpos v).le) hsub
  have htot : univWeight (![1, 20, 1] : Fin 3 → ℝ) = 22 := by
    rw [univWeight_def, Fin.sum_univ_three]
    norm_num
  refine ⟨hpos, hwd, hmcd, ?_, ?_⟩
  · rw [hmcd, hminDeg, htot]
    have hlog2 : Real.log 2 < 0.7 := lt_trans Real.log_two_lt_d9 (by norm_num)
    have heq : (((1 : ℕ) : ℝ) + 1) = (2 : ℝ) := by norm_num
    rw [heq]
    linarith
  · rw [hmcd, hminDeg, htot]
    have hpow2 : ((1 : ℝ) + 1) ^ ((1 : ℝ) + 1 / 1) = 4 := by norm_num
    norm_num [hpow2]

end Witnesses

end SimpleGraph
