/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spanner.Multiplicative
public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Optimization.Combinatorial.SpanningTree

import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Weighted Spanners, Lightness, Weighted Girth, and the Greedy Spanner Algorithm

This module develops multiplicative spanners, minimum spanning forest weight and spanner lightness,
normalized cycle weight and extended-real weighted girth, and the Althöfer--Das--Dobkin--Joseph--
Soares greedy weighted spanner algorithm on `SimpleGraph V`:

1. **Unordered edge weights, total edge weight, MSF/MST weight, and lightness**:
   `SimpleGraph.sym2EdgeWeight`, `SimpleGraph.sumEdgeWeights`, `SimpleGraph.mstWeight` (via
   `Finset.inf'` over `SimpleGraph.spanningForestFinsets`), `SimpleGraph.spannerLightness`,
   `SimpleGraph.selfLightness`, and Kruskal bridge `SimpleGraph.mstWeight_eq_sum_kruskalFinset`.
2. **Weighted multiplicative spanners (`SimpleGraph.IsWeightedSpanner`)**: componentwise triangle
   inequality `SimpleGraph.Reachable.weightedDist_triangle`, finite geodesic path attainment,
   unit-weight `IsMultSpanner` equivalence, and `SimpleGraph.isWeightedSpanner_iff_forall_adj`.
3. **Normalized cycle weight and weighted girth**: `SimpleGraph.Walk.maxEdgeWeight`,
   `SimpleGraph.Walk.normalizedWeight`, and `EReal`-valued `SimpleGraph.weightedGirth`, with finite
   cycle attainment, `SimpleGraph.coe_lt_weightedGirth_iff`, and `SimpleGraph.egirth` bridges.
4. **Greedy weighted spanner and weighted Althöfer theorem**: `SimpleGraph.greedySpannerChain`,
   `SimpleGraph.greedySpannerFinset`, and `SimpleGraph.greedySpanner`, proving `t`-spanner
   correctness, `(t + 1 : EReal) < H.weightedGirth w`, unconditional Kruskal containment,
   `mstWeight` preservation, and `SimpleGraph.exists_isWeightedSpanner_card_le`.
5. **Non-vacuity and sharpness witnesses**: non-uniform positive weight `SimpleGraph.pathFourWeight`
   on `⊤ : SimpleGraph (Fin 4)` (`1` along `pathGraph 4`, `2` off `pathGraph 4`).

## Main declarations

* `SimpleGraph.sym2EdgeWeight`, `SimpleGraph.sumEdgeWeights`,
  `SimpleGraph.spanningForestFinsets`, `SimpleGraph.mstWeight`,
  `SimpleGraph.spannerLightness`, `SimpleGraph.selfLightness`
* `SimpleGraph.Reachable.weightedDist_triangle`,
  `SimpleGraph.Reachable.exists_isPath_weight_eq_weightedDist`,
  `SimpleGraph.IsWeightedSpanner`, `SimpleGraph.isWeightedSpanner_iff_forall_adj`,
  `SimpleGraph.isWeightedSpanner_const_one_iff_isMultSpanner`
* `SimpleGraph.Walk.maxEdgeWeight`, `SimpleGraph.Walk.normalizedWeight`,
  `SimpleGraph.weightedGirth`, `SimpleGraph.coe_lt_weightedGirth_iff`,
  `SimpleGraph.le_egirth_of_lt_weightedGirth`, `SimpleGraph.weightedGirth_const_pos_eq_egirth`
* `SimpleGraph.greedySpannerChain`, `SimpleGraph.greedySpannerFinset`,
  `SimpleGraph.greedySpanner`, `SimpleGraph.isWeightedSpanner_greedySpanner`,
  `SimpleGraph.lt_weightedGirth_greedySpanner`,
  `SimpleGraph.kruskalFinset_subset_greedySpannerFinset`,
  `SimpleGraph.mstWeight_greedySpanner_eq`, `SimpleGraph.exists_isWeightedSpanner_card_le`
* `SimpleGraph.pathFourWeight`, `SimpleGraph.exists_nontrivial_weighted_althofer_witness`
-/

@[expose] public section

open scoped BigOperators ENNReal

namespace SimpleGraph

/-! ### Unordered edge weights, total edge weight, MSF/MST weight, and lightness -/

section EdgeWeightsLightness
variable {V : Type*}

/-- Restricting a positive symmetric edge weight to a subgraph preserves `IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.anti {H G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (hHG : H ≤ G) : H.IsPosEdgeWeight w :=
  ⟨fun _ _ h ↦ hw.pos (hHG h), hw.symm⟩

/-- Scaling a positive symmetric edge weight by `0 < c` preserves `IsPosEdgeWeight`. -/
theorem IsPosEdgeWeight.smul {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {c : ℝ} (hc : 0 < c) :
    G.IsPosEdgeWeight (fun x y ↦ c * w x y) :=
  ⟨fun _ _ h ↦ mul_pos hc (hw.pos h), fun x y ↦ by dsimp only; rw [hw.symm x y]⟩

/-- Lift `w : V → V → ℝ` to unordered pairs `e : Sym2 V` via `Quot.out`; equals `w u v` on `s(u, v)`
whenever `w` is symmetric. -/
noncomputable def sym2EdgeWeight (w : V → V → ℝ) (e : Sym2 V) : ℝ := w e.out.1 e.out.2

lemma sym2EdgeWeight_def (w : V → V → ℝ) (e : Sym2 V) : sym2EdgeWeight w e = w e.out.1 e.out.2 :=
  rfl

/-- On symmetric weights `w`, `sym2EdgeWeight w s(u, v)` equals `w u v`. -/
theorem sym2EdgeWeight_mk {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (u v : V) :
    sym2EdgeWeight w s(u, v) = w u v := by
  have hout := Sym2.mk_fst_out_snd_out s(u, v); rw [Sym2.eq_iff] at hout; rw [sym2EdgeWeight_def]
  rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2, hw]

/-- On `G.IsPosEdgeWeight w`, `sym2EdgeWeight w s(u, v)` equals `w u v`. -/
theorem IsPosEdgeWeight.sym2EdgeWeight_mk {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) (u v : V) : sym2EdgeWeight w s(u, v) = w u v :=
  SimpleGraph.sym2EdgeWeight_mk hw.symm u v

/-- Every edge of `G` has strictly positive `sym2EdgeWeight` under `G.IsPosEdgeWeight w`. -/
theorem IsPosEdgeWeight.sym2EdgeWeight_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 < sym2EdgeWeight w e := by
  induction e using Sym2.ind with | _ u v => rw [hw.sym2EdgeWeight_mk]; exact hw.pos he

/-- Every edge of `G` has nonnegative `sym2EdgeWeight` under `G.IsPosEdgeWeight w`. -/
theorem IsPosEdgeWeight.sym2EdgeWeight_nonneg {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {e : Sym2 V} (he : e ∈ G.edgeSet) : 0 ≤ sym2EdgeWeight w e :=
  (hw.sym2EdgeWeight_pos he).le

@[simp] lemma sym2EdgeWeight_const (c : ℝ) (e : Sym2 V) : sym2EdgeWeight (fun _ _ ↦ c) e = c := rfl

@[simp] lemma sym2EdgeWeight_smul (c : ℝ) (w : V → V → ℝ) (e : Sym2 V) :
    sym2EdgeWeight (fun x y ↦ c * w x y) e = c * sym2EdgeWeight w e := rfl

/-- For symmetric `w`, summing `sym2EdgeWeight w` along `p.edges` equals `p.weight w`. -/
theorem Walk.sum_map_edges_sym2EdgeWeight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    (p.edges.map (sym2EdgeWeight w)).sum = p.weight w := by
  induction p with | nil => simp | cons _ p ih => simp [sym2EdgeWeight_mk hw, ih]

/-- For an edge-simple trail `p` and symmetric `w`, summing `sym2EdgeWeight w` over
`p.edges.toFinset` equals `p.weight w`. -/
theorem Walk.IsTrail.sum_toFinset_edges_sym2EdgeWeight [DecidableEq V] {G : SimpleGraph V}
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) {u v : V} {p : G.Walk u v} (hp : p.IsTrail) :
    ∑ e ∈ p.edges.toFinset, sym2EdgeWeight w e = p.weight w := by
  rw [List.sum_toFinset _ hp.edges_nodup, Walk.sum_map_edges_sym2EdgeWeight hw p]

/-- Total edge weight `∑ e ∈ E(G), w(e)` of a simple graph `G` on a finite vertex type `V`. -/
noncomputable def sumEdgeWeights (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ := by
  classical exact ∑ e ∈ G.edgeFinset, sym2EdgeWeight w e

lemma sumEdgeWeights_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    G.sumEdgeWeights w = ∑ e ∈ (by classical exact G.edgeFinset), sym2EdgeWeight w e := rfl

/-- Evaluation of `sumEdgeWeights` as a sum over any `[Fintype G.edgeSet]` instance. -/
theorem sumEdgeWeights_eq_sum_edgeFinset (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (w : V → V → ℝ) : G.sumEdgeWeights w = ∑ e ∈ G.edgeFinset, sym2EdgeWeight w e := by
  rw [sumEdgeWeights_def]; convert rfl

@[simp, grind =] theorem sumEdgeWeights_bot [Fintype V] (w : V → V → ℝ) :
    (⊥ : SimpleGraph V).sumEdgeWeights w = 0 := by
  classical
  rw [sumEdgeWeights_eq_sum_edgeFinset]; simp

/-- Total edge weight is nonnegative under `G.IsPosEdgeWeight w`. -/
theorem sumEdgeWeights_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : 0 ≤ G.sumEdgeWeights w := by
  classical
  rw [G.sumEdgeWeights_eq_sum_edgeFinset]
  exact Finset.sum_nonneg fun _ he ↦ hw.sym2EdgeWeight_nonneg (mem_edgeFinset.mp he)

/-- Total edge weight is monotone with respect to subgraphs `H ≤ G` under `G.IsPosEdgeWeight w`. -/
theorem sumEdgeWeights_mono {H G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hHG : H ≤ G) (hw : G.IsPosEdgeWeight w) : H.sumEdgeWeights w ≤ G.sumEdgeWeights w := by
  classical
  rw [H.sumEdgeWeights_eq_sum_edgeFinset, G.sumEdgeWeights_eq_sum_edgeFinset]
  exact Finset.sum_le_sum_of_subset_of_nonneg (edgeFinset_mono hHG)
    fun _ he _ ↦ hw.sym2EdgeWeight_nonneg (mem_edgeFinset.mp he)

/-- Under a constant weight `c`, `G.sumEdgeWeights` equals `c * G.edgeFinset.card`. -/
theorem sumEdgeWeights_const (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet] (c : ℝ) :
    G.sumEdgeWeights (fun _ _ ↦ c) = c * G.edgeFinset.card := by
  rw [G.sumEdgeWeights_eq_sum_edgeFinset]; simp [mul_comm]

/-- Scalar homogeneity of `SimpleGraph.sumEdgeWeights`. -/
theorem sumEdgeWeights_smul (G : SimpleGraph V) [Fintype V] (c : ℝ) (w : V → V → ℝ) :
    G.sumEdgeWeights (fun x y ↦ c * w x y) = c * G.sumEdgeWeights w := by
  classical
  simp only [sumEdgeWeights_eq_sum_edgeFinset, sym2EdgeWeight_smul, ← Finset.mul_sum]

/-- Edge-weight additivity across a subgraph `H ≤ G` and its complement `G \ H`. -/
theorem sumEdgeWeights_sdiff_add {H G : SimpleGraph V} [Fintype V] (hHG : H ≤ G) (w : V → V → ℝ) :
    (G \ H).sumEdgeWeights w + H.sumEdgeWeights w = G.sumEdgeWeights w := by
  classical
  simp only [sumEdgeWeights_eq_sum_edgeFinset]
  have hsdiff : (G \ H).edgeFinset = G.edgeFinset \ H.edgeFinset := by ext e; simp [mem_edgeFinset]
  rw [hsdiff]; exact Finset.sum_sdiff (edgeFinset_mono hHG)

/-- The `Finset` of all maximal spanning forests `T : Finset (Sym2 V)` of a finite graph `G`. -/
noncomputable def spanningForestFinsets (G : SimpleGraph V) [Fintype V] :
    Finset (Finset (Sym2 V)) := by
  classical
  exact G.edgeFinset.powerset.filter
    fun (T : Finset (Sym2 V)) ↦ G.IsSpanningForest (T : Set (Sym2 V))

lemma spanningForestFinsets_def (G : SimpleGraph V) [Fintype V] :
    G.spanningForestFinsets = (by
      classical
      exact G.edgeFinset.powerset.filter
        fun (T : Finset (Sym2 V)) ↦ G.IsSpanningForest (T : Set (Sym2 V))) := rfl

@[simp, grind =] theorem mem_spanningForestFinsets_iff {G : SimpleGraph V} [Fintype V]
    {T : Finset (Sym2 V)} :
    T ∈ G.spanningForestFinsets ↔ G.IsSpanningForest (T : Set (Sym2 V)) := by
  classical
  dsimp only [spanningForestFinsets]; rw [Finset.mem_filter, Finset.mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ he ↦ mem_edgeFinset.mpr (h.1 he), h⟩⟩

/-- Every graph on a finite vertex type admits at least one maximal spanning forest. -/
theorem spanningForestFinsets_nonempty (G : SimpleGraph V) [Fintype V] :
    G.spanningForestFinsets.Nonempty := by
  classical
  let σ := (Fintype.equivFin ↥G.edgeFinset).symm
  exact ⟨G.kruskalFinset σ, mem_spanningForestFinsets_iff.mpr (G.isSpanningForest_kruskalFinset σ)⟩

/-- Minimum spanning forest weight (minimum spanning tree weight when `G` is connected) of `G` on
a finite vertex type `V`, defined via `Finset.inf'` over `G.spanningForestFinsets`. -/
noncomputable def mstWeight (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  G.spanningForestFinsets.inf' G.spanningForestFinsets_nonempty
    (fun T ↦ ∑ e ∈ T, sym2EdgeWeight w e)

lemma mstWeight_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    G.mstWeight w = G.spanningForestFinsets.inf' G.spanningForestFinsets_nonempty
      (fun T ↦ ∑ e ∈ T, sym2EdgeWeight w e) := rfl

/-- `G.mstWeight w` is at most the weight of any maximal spanning forest `T` of `G`. -/
theorem mstWeight_le_of_isSpanningForest {G : SimpleGraph V} [Fintype V] (w : V → V → ℝ)
    {T : Finset (Sym2 V)} (hT : G.IsSpanningForest (T : Set (Sym2 V))) :
    G.mstWeight w ≤ ∑ e ∈ T, sym2EdgeWeight w e :=
  Finset.inf'_le _ (mem_spanningForestFinsets_iff.mpr hT)

/-- Attainment of `G.mstWeight w` by a finite maximal spanning forest `T` of `G`. -/
theorem exists_isSpanningForest_sum_eq_mstWeight (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    ∃ T : Finset (Sym2 V),
      G.IsSpanningForest (T : Set (Sym2 V)) ∧ ∑ e ∈ T, sym2EdgeWeight w e = G.mstWeight w := by
  obtain ⟨T, hT, hsum⟩ := Finset.exists_mem_eq_inf' G.spanningForestFinsets_nonempty
    (fun T ↦ ∑ e ∈ T, sym2EdgeWeight w e)
  exact ⟨T, mem_spanningForestFinsets_iff.mp hT, hsum.symm⟩

/-- On a connected graph `G`, `G.mstWeight w` is at most the weight of any spanning tree `T`. -/
theorem Connected.mstWeight_le_of_isSpanningTree {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) (w : V → V → ℝ) {T : Finset (Sym2 V)}
    (hT : PaperLib.SimpleGraph.IsSpanningTree G (T : Set (Sym2 V))) :
    G.mstWeight w ≤ ∑ e ∈ T, sym2EdgeWeight w e :=
  G.mstWeight_le_of_isSpanningForest w (hG.isSpanningForest_iff_isSpanningTree.mpr hT)

/-- On a connected graph `G`, `G.mstWeight w` is attained by a spanning tree `T` of `G`. -/
theorem Connected.exists_isSpanningTree_sum_eq_mstWeight {G : SimpleGraph V} [Fintype V]
    (hG : G.Connected) (w : V → V → ℝ) :
    ∃ T : Finset (Sym2 V),
      PaperLib.SimpleGraph.IsSpanningTree G (T : Set (Sym2 V)) ∧
        ∑ e ∈ T, sym2EdgeWeight w e = G.mstWeight w := by
  obtain ⟨T, hT, hsum⟩ := G.exists_isSpanningForest_sum_eq_mstWeight w
  exact ⟨T, hG.isSpanningForest_iff_isSpanningTree.mp hT, hsum⟩

/-- Along any `w`-nondecreasing enumeration `τ`, `G.kruskalFinset τ` achieves `G.mstWeight w`. -/
theorem mstWeight_eq_sum_kruskalFinset {m : ℕ} (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (w : V → V → ℝ) {τ : Fin m ≃ ↥G.edgeFinset}
    (hwτ : Monotone (fun i ↦ sym2EdgeWeight w (τ i))) :
    G.mstWeight w = ∑ e ∈ G.kruskalFinset τ, sym2EdgeWeight w e := by
  refine le_antisymm (G.mstWeight_le_of_isSpanningForest w (G.isSpanningForest_kruskalFinset τ)) ?_
  obtain ⟨T, hT, hsum⟩ := G.exists_isSpanningForest_sum_eq_mstWeight w
  rw [← hsum]; exact G.sum_kruskalFinset_le_sum_of_isSpanningForest hwτ hT

@[simp, grind =] theorem mstWeight_bot [Fintype V] (w : V → V → ℝ) :
    (⊥ : SimpleGraph V).mstWeight w = 0 := by
  obtain ⟨T, hT, hsum⟩ := (⊥ : SimpleGraph V).exists_isSpanningForest_sum_eq_mstWeight w
  have hTeq : T = ∅ := Finset.eq_empty_of_forall_notMem fun _ he ↦ by simpa using hT.1 he
  rw [← hsum, hTeq, Finset.sum_empty]

/-- Minimum spanning forest weight is nonnegative under `G.IsPosEdgeWeight w`. -/
theorem mstWeight_nonneg {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : 0 ≤ G.mstWeight w := by
  obtain ⟨T, hT, hsum⟩ := G.exists_isSpanningForest_sum_eq_mstWeight w
  rw [← hsum]; exact Finset.sum_nonneg fun _ he ↦ hw.sym2EdgeWeight_nonneg (hT.1 he)

/-- Under `G.IsPosEdgeWeight w`, `0 < G.mstWeight w` if and only if `G ≠ ⊥`. -/
theorem mstWeight_pos_iff_ne_bot {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) : 0 < G.mstWeight w ↔ G ≠ ⊥ := by
  refine ⟨fun hpos hbot ↦ by subst hbot; simp at hpos, fun hne ↦ ?_⟩
  obtain ⟨T, hT, hsum⟩ := G.exists_isSpanningForest_sum_eq_mstWeight w
  have ⟨u, v, hadj⟩ : ∃ u v : V, G.Adj u v := by
    by_contra! hall; exact hne (by ext u v; simpa using hall u v)
  obtain ⟨p⟩ := hT.2.2.symm ▸ hadj.reachable
  have hTne : T.Nonempty := by
    cases p with
    | nil => exact absurd rfl hadj.ne
    | @cons _ z _ hxz _ =>
      have hmem := (fromEdgeSet (T : Set (Sym2 V))).mem_edgeSet.mpr hxz
      rw [edgeSet_fromEdgeSet] at hmem; exact ⟨s(u, z), Finset.mem_coe.mp hmem.1⟩
  rw [← hsum]; exact Finset.sum_pos (fun _ he ↦ hw.sym2EdgeWeight_pos (hT.1 he)) hTne

/-- On connected `G` with `2 ≤ Fintype.card V` and `G.IsPosEdgeWeight w`, `0 < G.mstWeight w`. -/
theorem Connected.mstWeight_pos {G : SimpleGraph V} [Fintype V] (hG : G.Connected)
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (hV : 2 ≤ Fintype.card V) :
    0 < G.mstWeight w := by
  rw [mstWeight_pos_iff_ne_bot hw]
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  intro hbot; obtain ⟨p⟩ := hG u v
  cases p with | nil => exact huv rfl | cons hadj _ => rw [hbot] at hadj; exact hadj

/-- Nonnegative scalar homogeneity of `SimpleGraph.mstWeight`. -/
theorem mstWeight_smul (G : SimpleGraph V) [Fintype V] {c : ℝ} (hc : 0 ≤ c) (w : V → V → ℝ) :
    G.mstWeight (fun x y ↦ c * w x y) = c * G.mstWeight w := by
  refine le_antisymm ?_ ?_
  · obtain ⟨T, hT, hsum⟩ := G.exists_isSpanningForest_sum_eq_mstWeight w
    refine (G.mstWeight_le_of_isSpanningForest _ hT).trans ?_
    simp only [sym2EdgeWeight_smul, ← Finset.mul_sum, hsum, le_rfl]
  · obtain ⟨T', hT', hsum'⟩ := G.exists_isSpanningForest_sum_eq_mstWeight (fun x y ↦ c * w x y)
    refine (mul_le_mul_of_nonneg_left (G.mstWeight_le_of_isSpanningForest w hT') hc).trans ?_
    simp only [← hsum', sym2EdgeWeight_smul, ← Finset.mul_sum, le_rfl]

/-- On a connected graph `G`, constant weight `c` yields `G.mstWeight = c * (|V| - 1)`. -/
theorem Connected.mstWeight_const {G : SimpleGraph V} [Fintype V] (hG : G.Connected) (c : ℝ) :
    G.mstWeight (fun _ _ ↦ c) = c * (Fintype.card V - 1 : ℕ) := by
  obtain ⟨T, hT, hsum⟩ := hG.exists_isSpanningTree_sum_eq_mstWeight (fun _ _ ↦ c)
  rw [← hsum]; simp [hT.card_eq, mul_comm]

/-- If `H ≤ G` has the same reachability relation as `G`, then `G.mstWeight w ≤ H.mstWeight w`. -/
theorem mstWeight_le_of_le_of_reachable_eq {H G : SimpleGraph V} [Fintype V] (hHG : H ≤ G)
    (hreach : H.Reachable = G.Reachable) (w : V → V → ℝ) : G.mstWeight w ≤ H.mstWeight w := by
  obtain ⟨T, hT, hsum⟩ := H.exists_isSpanningForest_sum_eq_mstWeight w; rw [← hsum]
  exact G.mstWeight_le_of_isSpanningForest w
    ⟨hT.1.trans (edgeSet_mono hHG), hT.2.1, hT.2.2.trans hreach⟩

/-- Lightness `H.sumEdgeWeights w / G.mstWeight w` of `H` relative to `G` under `w`. -/
noncomputable def spannerLightness (G : SimpleGraph V) [Fintype V]
    (w : V → V → ℝ) (H : SimpleGraph V) : ℝ := H.sumEdgeWeights w / G.mstWeight w

lemma spannerLightness_def (G : SimpleGraph V) [Fintype V] (w : V → V → ℝ) (H : SimpleGraph V) :
    G.spannerLightness w H = H.sumEdgeWeights w / G.mstWeight w := rfl

/-- Self-lightness `H.sumEdgeWeights w / H.mstWeight w` of a finite weighted graph `H`. -/
noncomputable abbrev selfLightness (H : SimpleGraph V) [Fintype V] (w : V → V → ℝ) : ℝ :=
  H.spannerLightness w H

lemma selfLightness_def (H : SimpleGraph V) [Fintype V] (w : V → V → ℝ) :
    H.selfLightness w = H.sumEdgeWeights w / H.mstWeight w := rfl

/-- Positive-scalar invariance of `SimpleGraph.spannerLightness`. -/
theorem spannerLightness_smul (G : SimpleGraph V) [Fintype V] {c : ℝ} (hc : 0 < c)
    (w : V → V → ℝ) (H : SimpleGraph V) :
    G.spannerLightness (fun x y ↦ c * w x y) H = G.spannerLightness w H := by
  rw [spannerLightness_def, spannerLightness_def, H.sumEdgeWeights_smul,
    G.mstWeight_smul hc.le, mul_div_mul_left _ _ hc.ne']

/-- Upper-bound characterization of `G.spannerLightness w H ≤ L` when `0 < G.mstWeight w`. -/
theorem spannerLightness_le_iff {G : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hmst : 0 < G.mstWeight w) {H : SimpleGraph V} {L : ℝ} :
    G.spannerLightness w H ≤ L ↔ H.sumEdgeWeights w ≤ L * G.mstWeight w := by
  rw [spannerLightness_def, div_le_iff₀ hmst]

/-- `G.spannerLightness w H` is nonnegative for any `H ≤ G` under `G.IsPosEdgeWeight w`. -/
theorem spannerLightness_nonneg {G H : SimpleGraph V} [Fintype V] {w : V → V → ℝ}
    (hHG : H ≤ G) (hw : G.IsPosEdgeWeight w) : 0 ≤ G.spannerLightness w H :=
  div_nonneg (sumEdgeWeights_nonneg (hw.anti hHG)) (mstWeight_nonneg hw)
end EdgeWeightsLightness

/-! ### Weighted multiplicative spanners -/

section WeightedSpanners
variable {V : Type*}

@[simp, grind =] lemma Walk.weight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ)
    {u v : V} (p : H.Walk u v) : (p.mapLe hHG).weight w = p.weight w := by
  induction p with | nil => simp | cons _ p ih => simp [ih]

@[simp] lemma Walk.weight_const {G : SimpleGraph V} (c : ℝ) {u v : V} (p : G.Walk u v) :
    p.weight (fun _ _ ↦ c) = p.length * c := by
  induction p with
  | nil => simp
  | cons _ p ih =>
    simp only [Walk.weight_cons, ih, Walk.length_cons, Nat.cast_add, Nat.cast_one]; ring

@[simp] lemma Walk.weight_smul {G : SimpleGraph V} (c : ℝ) (w : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : p.weight (fun x y ↦ c * w x y) = c * p.weight w := by
  induction p with | nil => simp | cons _ p ih => simp only [Walk.weight_cons, ih]; ring

/-- If `H ≤ G` and `H.Reachable u v`, then `G.weightedDist w u v ≤ H.weightedDist w u v` under
nonnegative edge weights on `G`. -/
theorem Reachable.weightedDist_anti {H G : SimpleGraph V} {u v : V} (hr : H.Reachable u v)
    (hHG : H ≤ G) {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    G.weightedDist w u v ≤ H.weightedDist w u v := by
  obtain ⟨p₀⟩ := hr; rw [H.weightedDist_def]
  refine le_csInf ⟨Walk.weight w p₀, p₀, rfl⟩ ?_
  rintro _ ⟨p, rfl⟩; simpa using G.weightedDist_le_weight hw (p.mapLe hHG)

/-- Componentwise triangle inequality for `SimpleGraph.weightedDist` along reachable pairs under
nonnegative edge weights, without requiring global connectivity of `G`. -/
theorem Reachable.weightedDist_triangle {G : SimpleGraph V} {u v z : V}
    (huv : G.Reachable u v) (hvz : G.Reachable v z) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    G.weightedDist w u z ≤ G.weightedDist w u v + G.weightedDist w v z := by
  obtain ⟨p₀⟩ := huv; obtain ⟨q₀⟩ := hvz
  have h1 : ∀ p : G.Walk u v, G.weightedDist w u z - Walk.weight w p ≤ G.weightedDist w v z := by
    intro p; rw [G.weightedDist_def w v z]; refine le_csInf ⟨Walk.weight w q₀, q₀, rfl⟩ ?_
    rintro _ ⟨q, rfl⟩; have hle := G.weightedDist_le_weight hw (p.append q)
    rw [Walk.weight_append] at hle; linarith
  have h2 : G.weightedDist w u z - G.weightedDist w v z ≤ G.weightedDist w u v := by
    rw [G.weightedDist_def w u v]; refine le_csInf ⟨Walk.weight w p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩; linarith [h1 p]
  linarith

/-- On `[Finite V]` with nonnegative edge weights, every `G.Reachable u v` pair admits a geodesic
simple path attaining `G.weightedDist w u v`. -/
theorem Reachable.exists_isPath_weight_eq_weightedDist [Finite V] {G : SimpleGraph V} {u v : V}
    (huv : G.Reachable u v) {w : V → V → ℝ} (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) :
    ∃ p : G.Walk u v, p.IsPath ∧ p.weight w = G.weightedDist w u v := by
  classical
  cases nonempty_fintype V; obtain ⟨q₀⟩ := huv
  obtain ⟨p, -, hp_min⟩ := Finset.exists_min_image Finset.univ
    (fun p : G.Path u v ↦ Walk.weight w p.val) ⟨⟨q₀.bypass, q₀.bypass_isPath⟩, Finset.mem_univ _⟩
  refine ⟨p.val, p.property, le_antisymm ?_ (G.weightedDist_le_weight hw p.val)⟩
  rw [G.weightedDist_def]; refine le_csInf ⟨Walk.weight w q₀, q₀, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  exact (hp_min ⟨q.bypass, q.bypass_isPath⟩ (Finset.mem_univ _)).trans (q.weight_bypass_le hw)

/-- Under unit edge weight `1`, `G.weightedDist` equals `(G.dist u v : ℝ)` for reachable `u, v`. -/
theorem Reachable.weightedDist_const_one {G : SimpleGraph V} {u v : V} (huv : G.Reachable u v) :
    G.weightedDist (fun _ _ ↦ 1) u v = G.dist u v := by
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  refine le_antisymm
    ((G.weightedDist_le_weight (fun _ _ _ ↦ zero_le_one) p).trans_eq (by simp [hp])) ?_
  rw [G.weightedDist_def]; refine le_csInf ⟨Walk.weight (fun _ _ ↦ 1) p, p, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩; simp only [Walk.weight_const, mul_one, Nat.cast_le]; exact G.dist_le q

/-- A subgraph `H` of `G` is a **weighted multiplicative `t`-spanner** of `(G, w)` if `H ≤ G` and
every `G`-reachable pair `(u, v)` remains `H`-reachable with
`H.weightedDist w u v ≤ t * G.weightedDist w u v`. -/
def IsWeightedSpanner (G : SimpleGraph V) (w : V → V → ℝ) (t : ℝ) (H : SimpleGraph V) : Prop :=
  H ≤ G ∧ ∀ u v : V, G.Reachable u v →
    H.Reachable u v ∧ H.weightedDist w u v ≤ t * G.weightedDist w u v

lemma isWeightedSpanner_def (G : SimpleGraph V) (w : V → V → ℝ) (t : ℝ) (H : SimpleGraph V) :
    G.IsWeightedSpanner w t H = (H ≤ G ∧ ∀ u v : V, G.Reachable u v →
      H.Reachable u v ∧ H.weightedDist w u v ≤ t * G.weightedDist w u v) := rfl

@[simp, grind =] lemma isWeightedSpanner_iff {G H : SimpleGraph V} {w : V → V → ℝ} {t : ℝ} :
    G.IsWeightedSpanner w t H ↔ H ≤ G ∧ ∀ u v : V, G.Reachable u v →
      H.Reachable u v ∧ H.weightedDist w u v ≤ t * G.weightedDist w u v := Iff.rfl

lemma IsWeightedSpanner.le {G H : SimpleGraph V} {w : V → V → ℝ} {t : ℝ}
    (h : G.IsWeightedSpanner w t H) : H ≤ G := h.1

lemma IsWeightedSpanner.reachable {G H : SimpleGraph V} {w : V → V → ℝ} {t : ℝ}
    (h : G.IsWeightedSpanner w t H) {u v : V} (hr : G.Reachable u v) : H.Reachable u v :=
  (h.2 u v hr).1

lemma IsWeightedSpanner.weightedDist_le {G H : SimpleGraph V} {w : V → V → ℝ} {t : ℝ}
    (h : G.IsWeightedSpanner w t H) {u v : V} (hr : G.Reachable u v) :
    H.weightedDist w u v ≤ t * G.weightedDist w u v := (h.2 u v hr).2

/-- Every graph `G` with nonnegative weights is a weighted `t`-spanner of itself for `1 ≤ t`. -/
theorem isWeightedSpanner_refl (G : SimpleGraph V) {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {t : ℝ} (ht : 1 ≤ t) : G.IsWeightedSpanner w t G :=
  ⟨le_rfl, fun u v hr ↦ ⟨hr, by
    simpa using mul_le_mul_of_nonneg_right ht (G.weightedDist_nonneg hw u v)⟩⟩

/-- Increasing the stretch factor preserves `IsWeightedSpanner` under nonnegative weights. -/
lemma IsWeightedSpanner.mono_stretch {G H : SimpleGraph V} {w : V → V → ℝ} {t₁ t₂ : ℝ}
    (h : G.IsWeightedSpanner w t₁ H) (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) (ht : t₁ ≤ t₂) :
    G.IsWeightedSpanner w t₂ H :=
  ⟨h.le, fun u v hr ↦ ⟨h.reachable hr, (h.weightedDist_le hr).trans
    (mul_le_mul_of_nonneg_right ht (G.weightedDist_nonneg hw u v))⟩⟩

/-- Adding edges inside `G` preserves `IsWeightedSpanner` under nonnegative weights. -/
lemma IsWeightedSpanner.mono_graph {G H H' : SimpleGraph V} {w : V → V → ℝ} {t : ℝ}
    (h : G.IsWeightedSpanner w t H) (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    (hHH' : H ≤ H') (hH'G : H' ≤ G) : G.IsWeightedSpanner w t H' :=
  ⟨hH'G, fun _ _ hr ↦ ⟨(h.reachable hr).mono hHH',
    ((h.reachable hr).weightedDist_anti hHH' (fun _ _ hadj ↦ hw (hH'G hadj))).trans
      (h.weightedDist_le hr)⟩⟩

/-- At unit weight `1`, `G.IsWeightedSpanner` coincides with `G.IsMultSpanner`. -/
theorem isWeightedSpanner_const_one_iff_isMultSpanner (G : SimpleGraph V) (t : ℝ)
    (H : SimpleGraph V) : G.IsWeightedSpanner (fun _ _ ↦ 1) t H ↔ G.IsMultSpanner t H := by
  rw [isWeightedSpanner_iff, isMultSpanner_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun u v ↦ imp_congr_right fun hrG ↦ ?_
  exact and_congr_right fun hrH ↦ by rw [hrH.weightedDist_const_one, hrG.weightedDist_const_one]

/-- Edgewise sufficiency criterion for `IsWeightedSpanner` under nonnegative weights and `0 ≤ t`. -/
theorem isWeightedSpanner_of_forall_adj {G H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) (hHG : H ≤ G)
    (hadj : ∀ u v : V, G.Adj u v → H.Reachable u v ∧ H.weightedDist w u v ≤ t * w u v) :
    G.IsWeightedSpanner w t H := by
  have hwH : ∀ ⦃x y : V⦄, H.Adj x y → 0 ≤ w x y := fun _ _ h ↦ hw (hHG h)
  have hwalk : ∀ {a b : V} (p : G.Walk a b),
      H.Reachable a b ∧ H.weightedDist w a b ≤ t * Walk.weight w p := by
    intro a b p; induction p with
    | nil => exact ⟨.rfl, by simp [H.weightedDist_self hwH]⟩
    | @cons a b c hab q ih =>
      obtain ⟨hr1, hd1⟩ := hadj a b hab; obtain ⟨hr2, hd2⟩ := ih
      exact ⟨hr1.trans hr2, (hr1.weightedDist_triangle hr2 hwH).trans
        ((add_le_add hd1 hd2).trans_eq (by simp [mul_add]))⟩
  refine ⟨hHG, fun u v ⟨p₀⟩ ↦ ⟨(hwalk p₀).1, ?_⟩⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simpa using (hwalk p₀).2
  · rw [← div_le_iff₀' ht_pos, G.weightedDist_def]
    refine le_csInf ⟨Walk.weight w p₀, p₀, rfl⟩ ?_
    rintro _ ⟨p, rfl⟩; exact (div_le_iff₀' ht_pos).mpr (hwalk p).2

/-- Edgewise characterization of `IsWeightedSpanner` under nonnegative weights and `0 ≤ t`. -/
theorem isWeightedSpanner_iff_forall_adj {G H : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y) {t : ℝ} (ht : 0 ≤ t) :
    G.IsWeightedSpanner w t H ↔
      H ≤ G ∧ ∀ u v : V, G.Adj u v → H.Reachable u v ∧ H.weightedDist w u v ≤ t * w u v :=
  ⟨fun h ↦ ⟨h.le, fun _ _ huv ↦ ⟨h.reachable huv.reachable, (h.weightedDist_le huv.reachable).trans
    (mul_le_mul_of_nonneg_left (G.weightedDist_adj_le hw huv) ht)⟩⟩,
    fun ⟨hHG, hadj⟩ ↦ isWeightedSpanner_of_forall_adj hw ht hHG hadj⟩
end WeightedSpanners

/-! ### Normalized cycle weight and `EReal`-valued weighted girth -/

section WeightedGirth
variable {V : Type*}

/-- Maximum edge weight along a walk `p : G.Walk u v` (`0` on `.nil`). -/
def Walk.maxEdgeWeight {G : SimpleGraph V} (w : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => max (w u v) (Walk.maxEdgeWeight w p)

@[simp, grind =] lemma Walk.maxEdgeWeight_nil {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    Walk.maxEdgeWeight w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp, grind =] lemma Walk.maxEdgeWeight_cons {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (h : G.Adj u v) (p : G.Walk v z) :
    Walk.maxEdgeWeight w (Walk.cons h p) = max (w u v) (Walk.maxEdgeWeight w p) := rfl

lemma Walk.maxEdgeWeight_nonneg {G : SimpleGraph V} (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    0 ≤ Walk.maxEdgeWeight w p := by
  induction p with | nil => exact le_rfl | cons _ _ ih => exact le_max_of_le_right ih

@[simp, grind =] lemma Walk.maxEdgeWeight_append {G : SimpleGraph V} (w : V → V → ℝ) {u v z : V}
    (p : G.Walk u v) (q : G.Walk v z) :
    Walk.maxEdgeWeight w (p.append q) = max (Walk.maxEdgeWeight w p) (Walk.maxEdgeWeight w q) := by
  induction p with
  | nil => simp [max_eq_right (Walk.maxEdgeWeight_nonneg w q)]
  | cons _ _ ih => simp [ih, max_assoc]

@[simp] lemma Walk.maxEdgeWeight_reverse {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} (p : G.Walk u v) :
    Walk.maxEdgeWeight w p.reverse = Walk.maxEdgeWeight w p := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [Walk.reverse_cons, Walk.maxEdgeWeight_append, ih, Walk.maxEdgeWeight_cons,
      Walk.maxEdgeWeight_nil, hw, max_comm (Walk.maxEdgeWeight w p), max_assoc,
      max_eq_right (Walk.maxEdgeWeight_nonneg w p), Walk.maxEdgeWeight_cons]

@[simp, grind =] lemma Walk.maxEdgeWeight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G) (w : V → V → ℝ)
    {u v : V} (p : H.Walk u v) : Walk.maxEdgeWeight w (p.mapLe hHG) = Walk.maxEdgeWeight w p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

/-- For symmetric `w`, every `e ∈ p.edges` has `sym2EdgeWeight w e ≤ Walk.maxEdgeWeight w p`. -/
theorem Walk.le_maxEdgeWeight_of_mem_edges {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : ∀ x y, w x y = w y x) {u v : V} {p : G.Walk u v} {e : Sym2 V} (he : e ∈ p.edges) :
    sym2EdgeWeight w e ≤ Walk.maxEdgeWeight w p := by
  induction p with
  | nil => simp at he
  | cons _ _ ih =>
    rw [Walk.edges_cons] at he; rcases List.mem_cons.mp he with rfl | he'
    · rw [sym2EdgeWeight_mk hw]; exact le_max_left _ _
    · exact le_max_of_le_right (ih he')

/-- For a nontrivial walk `¬ p.Nil` under symmetric nonnegative edge weights, some edge
`e ∈ p.edges` achieves `sym2EdgeWeight w e = Walk.maxEdgeWeight w p`. -/
theorem Walk.exists_mem_edges_eq_maxEdgeWeight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw_symm : ∀ x y, w x y = w y x) (hw_nn : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ w x y)
    {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) :
    ∃ e ∈ p.edges, sym2EdgeWeight w e = Walk.maxEdgeWeight w p := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | @cons a b _ hab q ih =>
    cases q with
    | nil => exact ⟨s(a, b), by simp, by simp [sym2EdgeWeight_mk hw_symm, max_eq_left (hw_nn hab)]⟩
    | cons hbc q' =>
      obtain ⟨e, he, heq⟩ := ih (by simp)
      rcases max_cases (w a b) (Walk.maxEdgeWeight w (Walk.cons hbc q')) with ⟨hm, _⟩ | ⟨hm, _⟩
      · exact ⟨s(a, b), by simp, by rw [Walk.maxEdgeWeight_cons, hm, sym2EdgeWeight_mk hw_symm]⟩
      · exact ⟨e, List.mem_cons_of_mem _ he, by rw [Walk.maxEdgeWeight_cons, hm, heq]⟩

/-- Every nontrivial walk has strictly positive `maxEdgeWeight` under `G.IsPosEdgeWeight w`. -/
theorem Walk.maxEdgeWeight_pos {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) :
    0 < Walk.maxEdgeWeight w p := by
  cases p with
  | nil => exact absurd Walk.Nil.nil hp
  | cons h _ => exact (hw.pos h).trans_le (le_max_left _ _)

lemma Walk.maxEdgeWeight_const_of_not_nil {G : SimpleGraph V} {c : ℝ} (hc : 0 ≤ c)
    {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) : Walk.maxEdgeWeight (fun _ _ ↦ c) p = c := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hp
  | cons _ q ih => cases q with | nil => simp [hc] | cons _ _ => simp [ih (by simp)]

lemma Walk.maxEdgeWeight_smul {G : SimpleGraph V} {α : ℝ} (hα : 0 ≤ α)
    (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    Walk.maxEdgeWeight (fun x y ↦ α * w x y) p = α * Walk.maxEdgeWeight w p := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, mul_max_of_nonneg _ _ hα]

lemma Walk.weight_le_length_mul_maxEdgeWeight {G : SimpleGraph V} (w : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : Walk.weight w p ≤ (p.length : ℝ) * Walk.maxEdgeWeight w p := by
  induction p with
  | nil => simp
  | @cons a b _ _ q ih =>
    simp only [Walk.weight_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one,
      Walk.maxEdgeWeight_cons]
    linarith [le_max_left (w a b) (Walk.maxEdgeWeight w q),
      mul_le_mul_of_nonneg_left (le_max_right (w a b) (Walk.maxEdgeWeight w q))
        (Nat.cast_nonneg q.length)]

/-- Normalized walk weight `Walk.weight w p / Walk.maxEdgeWeight w p` (`w^*(C)`). -/
noncomputable def Walk.normalizedWeight {G : SimpleGraph V} (w : V → V → ℝ)
    {u v : V} (p : G.Walk u v) : ℝ := Walk.weight w p / Walk.maxEdgeWeight w p

lemma Walk.normalizedWeight_def {G : SimpleGraph V} (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    Walk.normalizedWeight w p = Walk.weight w p / Walk.maxEdgeWeight w p := rfl

@[simp, grind =] lemma Walk.normalizedWeight_nil {G : SimpleGraph V} (w : V → V → ℝ) (u : V) :
    Walk.normalizedWeight w (Walk.nil : G.Walk u u) = 0 := by simp [Walk.normalizedWeight_def]

@[simp, grind =] lemma Walk.normalizedWeight_mapLe {H G : SimpleGraph V} (hHG : H ≤ G)
    (w : V → V → ℝ) {u v : V} (p : H.Walk u v) :
    Walk.normalizedWeight w (p.mapLe hHG) = Walk.normalizedWeight w p := by
  simp [Walk.normalizedWeight_def]

/-- Under `G.IsPosEdgeWeight w`, every nontrivial walk satisfies `normalizedWeight ≤ length`. -/
theorem Walk.normalizedWeight_le_length {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) :
    Walk.normalizedWeight w p ≤ p.length :=
  (div_le_iff₀ (Walk.maxEdgeWeight_pos hw hp)).mpr (Walk.weight_le_length_mul_maxEdgeWeight w p)

private lemma exists_split_walk_of_mem_edges_nodup_weighted {G : SimpleGraph V} {e₀ : Sym2 V} :
    ∀ {a b : V} (p : G.Walk a b), p.edges.Nodup → e₀ ∈ p.edges →
      ∃ (x y : V) (p₁ : G.Walk a x) (p₂ : G.Walk y b),
        G.Adj x y ∧ s(x, y) = e₀ ∧ p₁.length + p₂.length + 1 = p.length ∧
        (∀ w : V → V → ℝ, Walk.weight w p₁ + w x y + Walk.weight w p₂ = Walk.weight w p) ∧
        (∀ f, f ∈ p₁.edges ∨ f ∈ p₂.edges → f ∈ p.edges ∧ f ≠ e₀)
  | _, _, .nil, _, hmem => by simp at hmem
  | a, _, .cons (v := z) hadj q, hnodup, hmem => by
    rw [Walk.edges_cons, List.nodup_cons] at hnodup; rw [Walk.edges_cons] at hmem
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · refine ⟨a, z, .nil, q, hadj, rfl, by simp [Nat.add_comm], fun _ ↦ by simp, fun f hf ↦ ?_⟩
      rcases hf with hf₁ | hf₂
      · simp at hf₁
      · exact ⟨List.mem_cons_of_mem _ hf₂, fun heq ↦ hnodup.1 (heq ▸ hf₂)⟩
    · obtain ⟨x, y, p₁, p₂, hxy_adj, hxy_eq, hlen, hwt, hrem⟩ :=
        exists_split_walk_of_mem_edges_nodup_weighted q hnodup.2 hmem'
      refine ⟨x, y, .cons hadj p₁, p₂, hxy_adj, hxy_eq, by simp [Walk.length_cons]; omega,
        fun w ↦ by have := hwt w; simp [Walk.weight_cons]; linarith, fun f hf ↦ ?_⟩
      rcases hf with hf₁ | hf₂
      · rw [Walk.edges_cons] at hf₁; rcases List.mem_cons.mp hf₁ with rfl | hf₁'
        · exact ⟨List.mem_cons_self, fun heq ↦ hnodup.1 (heq ▸ hmem')⟩
        · exact ⟨List.mem_cons_of_mem _ (hrem f (Or.inl hf₁')).1, (hrem f (Or.inl hf₁')).2⟩
      · exact ⟨List.mem_cons_of_mem _ (hrem f (Or.inr hf₂)).1, (hrem f (Or.inr hf₂)).2⟩

/-- Every simple cycle `c` has `1 < Walk.normalizedWeight w c` under `G.IsPosEdgeWeight w`. -/
theorem Walk.IsCycle.one_lt_normalizedWeight {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    1 < Walk.normalizedWeight w c := by
  obtain ⟨e₀, he₀, he₀_max⟩ :=
    Walk.exists_mem_edges_eq_maxEdgeWeight hw.symm (fun _ _ h ↦ hw.nonneg h) hc.not_nil
  obtain ⟨x, y, p₁, p₂, _, hxy_eq, hlen, hwt, _⟩ :=
    exists_split_walk_of_mem_edges_nodup_weighted c hc.isTrail.edges_nodup he₀
  have hmax_pos : 0 < Walk.maxEdgeWeight w c := Walk.maxEdgeWeight_pos hw hc.not_nil
  have hwxy : w x y = Walk.maxEdgeWeight w c := by rw [← he₀_max, ← hxy_eq, hw.sym2EdgeWeight_mk]
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  have hrem_pos : 0 < Walk.weight w (p₂.append p₁) := by
    have hrem_len : 0 < (p₂.append p₁).length := by rw [Walk.length_append]; omega
    cases hr : p₂.append p₁ with
    | nil => simp [hr] at hrem_len
    | cons hadj q =>
      exact add_pos_of_pos_of_nonneg (hw.pos hadj) (q.weight_nonneg fun _ _ h ↦ hw.nonneg h)
  rw [Walk.normalizedWeight_def, one_lt_div hmax_pos, ← hwt w, hwxy]
  rw [Walk.weight_append] at hrem_pos; linarith

/-- On constant positive weight `0 < c`, `Walk.normalizedWeight` equals `p.length` for `¬ p.Nil`. -/
theorem Walk.normalizedWeight_const_pos {G : SimpleGraph V} {c : ℝ} (hc : 0 < c)
    {u v : V} {p : G.Walk u v} (hp : ¬ p.Nil) :
    Walk.normalizedWeight (fun _ _ ↦ c) p = p.length := by
  rw [Walk.normalizedWeight_def, Walk.weight_const, Walk.maxEdgeWeight_const_of_not_nil hc.le hp,
    mul_div_cancel_right₀ _ hc.ne']

/-- Positive-scalar invariance of `SimpleGraph.Walk.normalizedWeight`. -/
theorem Walk.normalizedWeight_smul {G : SimpleGraph V} {α : ℝ} (hα : 0 < α)
    (w : V → V → ℝ) {u v : V} (p : G.Walk u v) :
    Walk.normalizedWeight (fun x y ↦ α * w x y) p = Walk.normalizedWeight w p := by
  rw [Walk.normalizedWeight_def, Walk.normalizedWeight_def, Walk.weight_smul,
    Walk.maxEdgeWeight_smul hα.le, mul_div_mul_left _ _ hα.ne']

/-- Extended-real weighted girth of `(G, w)`, defined as the infimum in `EReal` of
`Walk.normalizedWeight w c` over all simple cycles `c` in `G` (`⊤` when `G` is acyclic). -/
noncomputable def weightedGirth (G : SimpleGraph V) (w : V → V → ℝ) : EReal :=
  ⨅ (u : V) (c : G.Walk u u) (_ : c.IsCycle), (Walk.normalizedWeight w c : EReal)

lemma weightedGirth_def (G : SimpleGraph V) (w : V → V → ℝ) :
    G.weightedGirth w =
      ⨅ (u : V) (c : G.Walk u u) (_ : c.IsCycle), (Walk.normalizedWeight w c : EReal) := rfl

/-- `G.weightedGirth w` is at most `Walk.normalizedWeight w c` for every simple cycle `c`. -/
theorem Walk.IsCycle.weightedGirth_le {G : SimpleGraph V} (w : V → V → ℝ)
    {u : V} {c : G.Walk u u} (hc : c.IsCycle) :
    G.weightedGirth w ≤ (Walk.normalizedWeight w c : EReal) :=
  iInf_le_of_le u (iInf_le_of_le c (iInf_le _ hc))

@[simp, grind =] theorem weightedGirth_eq_top_iff_isAcyclic {G : SimpleGraph V} {w : V → V → ℝ} :
    G.weightedGirth w = ⊤ ↔ G.IsAcyclic := by
  refine ⟨fun htop u c hc ↦ ?_, fun hacyc ↦ ?_⟩
  · have hle := hc.weightedGirth_le w; rw [htop, top_le_iff] at hle; exact EReal.coe_ne_top _ hle
  · rw [weightedGirth_def]; simp only [iInf_eq_top]; exact fun _ c hc ↦ (hacyc c hc).elim

/-- Weighted girth is antitone with respect to graph inclusion `H ≤ G`. -/
theorem weightedGirth_anti {H G : SimpleGraph V} (hHG : H ≤ G) {w : V → V → ℝ} :
    G.weightedGirth w ≤ H.weightedGirth w := by
  rw [H.weightedGirth_def]; exact le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hc ↦ by
    simpa using (hc.mapLe hHG).weightedGirth_le w

/-- Positive-scalar invariance of `SimpleGraph.weightedGirth`. -/
theorem weightedGirth_smul (G : SimpleGraph V) {α : ℝ} (hα : 0 < α) (w : V → V → ℝ) :
    G.weightedGirth (fun x y ↦ α * w x y) = G.weightedGirth w := by
  simp only [weightedGirth_def, Walk.normalizedWeight_smul hα]

/-- On `[Finite V]`, the set of normalized weights of simple cycles in `G` is finite. -/
theorem finite_setOf_isCycle_normalizedWeight [Finite V] (G : SimpleGraph V) (w : V → V → ℝ) :
    {r : ℝ | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ Walk.normalizedWeight w c = r}.Finite := by
  classical
  cases nonempty_fintype V
  let N := Fintype.card V + 1
  let f : (Σ u : V, {c : G.Walk u u // c.length < N}) → ℝ := fun x ↦ Walk.normalizedWeight w x.2.val
  refine (Set.finite_range f).subset fun r ⟨u, c, hc, hr⟩ ↦ ?_
  have hlen := c.length_support
  have htail : c.support.tail.length = c.length := by
    cases hs : c.support with
    | nil => exact absurd hs c.support_ne_nil
    | cons _ _ => simp [hs] at hlen ⊢; omega
  have hle : c.support.tail.length ≤ Fintype.card V := hc.support_nodup.length_le_card
  exact ⟨⟨u, ⟨c, by omega⟩⟩, hr⟩

/-- On `[Finite V]`, any non-acyclic graph `G` has a simple cycle attaining `G.weightedGirth w`. -/
theorem exists_isCycle_normalizedWeight_eq_weightedGirth [Finite V] {G : SimpleGraph V}
    (hG : ¬ G.IsAcyclic) (w : V → V → ℝ) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧
      (Walk.normalizedWeight w c : EReal) = G.weightedGirth w := by
  have ⟨u₁, c₁, hc₁⟩ : ∃ (u : V) (c : G.Walk u u), c.IsCycle := by
    by_contra! hall; exact hG fun {u} c hc ↦ hall u c hc
  have hfin := G.finite_setOf_isCycle_normalizedWeight w
  obtain ⟨r₀, hr₀_mem, hr₀_min⟩ := Finset.exists_min_image hfin.toFinset id
    ⟨Walk.normalizedWeight w c₁, hfin.mem_toFinset.mpr ⟨u₁, c₁, hc₁, rfl⟩⟩
  obtain ⟨u₀, c₀, hc₀, rfl⟩ := hfin.mem_toFinset.mp hr₀_mem
  refine ⟨u₀, c₀, hc₀, le_antisymm ?_ (hc₀.weightedGirth_le w)⟩
  rw [G.weightedGirth_def]
  refine le_iInf fun u ↦ le_iInf fun c ↦ le_iInf fun hc ↦ EReal.coe_le_coe_iff.mpr ?_
  exact hr₀_min (Walk.normalizedWeight w c) (hfin.mem_toFinset.mpr ⟨u, c, hc, rfl⟩)

@[simp, grind =] theorem coe_lt_weightedGirth_iff [Finite V] (G : SimpleGraph V)
    (w : V → V → ℝ) (t : ℝ) :
    (t : EReal) < G.weightedGirth w ↔
      ∀ (u : V) (c : G.Walk u u), c.IsCycle → t < Walk.normalizedWeight w c := by
  refine ⟨fun hlt u c hc ↦ EReal.coe_lt_coe_iff.mp (hlt.trans_le (hc.weightedGirth_le w)),
    fun hall ↦ ?_⟩
  by_cases hacyc : G.IsAcyclic
  · rw [weightedGirth_eq_top_iff_isAcyclic.mpr hacyc]; exact EReal.coe_lt_top t
  · obtain ⟨u, c, hc, heq⟩ := exists_isCycle_normalizedWeight_eq_weightedGirth hacyc w
    rw [← heq]; exact EReal.coe_lt_coe_iff.mpr (hall u c hc)

/-- If `G.IsPosEdgeWeight w` and `(k : EReal) < G.weightedGirth w` for `k : ℕ`, then
`((k + 1 : ℕ) : ℕ∞) ≤ G.egirth`. -/
theorem le_egirth_of_lt_weightedGirth {G : SimpleGraph V} {w : V → V → ℝ}
    (hw : G.IsPosEdgeWeight w) {k : ℕ} (hk : ((k : ℝ) : EReal) < G.weightedGirth w) :
    ((k + 1 : ℕ) : ℕ∞) ≤ G.egirth := by
  rw [le_egirth]; intro u c hc
  have hlt := EReal.coe_lt_coe_iff.mp (hk.trans_le (hc.weightedGirth_le w))
  exact Nat.cast_le.mpr (Nat.succ_le_of_lt
    (Nat.cast_lt.mp (hlt.trans_le (Walk.normalizedWeight_le_length hw hc.not_nil))))

/-- Under positive constant edge weight `0 < c`, `G.weightedGirth` equals `G.egirth` in `EReal`. -/
theorem weightedGirth_const_pos_eq_egirth (G : SimpleGraph V) {c : ℝ} (hc : 0 < c) :
    G.weightedGirth (fun _ _ ↦ c) = ((G.egirth : ℝ≥0∞) : EReal) := by
  by_cases hacyc : G.IsAcyclic
  · rw [weightedGirth_eq_top_iff_isAcyclic.mpr hacyc, hacyc.egirth_eq_top]; rfl
  · obtain ⟨_, c₀, hc₀, hc₀_len⟩ := exists_egirth_eq_length.mpr hacyc
    refine le_antisymm ?_ ?_
    · refine (hc₀.weightedGirth_le _).trans_eq ?_
      rw [Walk.normalizedWeight_const_pos hc hc₀.not_nil, EReal.coe_natCast, hc₀_len]; simp
    · rw [G.weightedGirth_def]; refine le_iInf fun _ ↦ le_iInf fun q ↦ le_iInf fun hq ↦ ?_
      have hle : c₀.length ≤ q.length := Nat.cast_le.mp (hc₀_len ▸ hq.egirth_le_length)
      rw [Walk.normalizedWeight_const_pos hc hq.not_nil, hc₀_len]
      simpa using (Nat.cast_le.mpr hle : (c₀.length : EReal) ≤ q.length)
end WeightedGirth

/-! ### Greedy weighted spanner algorithm, weighted girth bound, and weighted Althöfer theorem -/

section GreedyWeightedSpanner
variable {V : Type*} {m : ℕ}

private def greedyStepCond (w : V → V → ℝ) (t : ℝ) (e : Sym2 V) (F : Finset (Sym2 V)) : Prop :=
  ¬ (fromEdgeSet (F : Set (Sym2 V))).Reachable e.out.1 e.out.2 ∨
    t * sym2EdgeWeight w e < (fromEdgeSet (F : Set (Sym2 V))).weightedDist w e.out.1 e.out.2

/-- Edge-selection chain `(S_k^σ)_{0 ≤ k ≤ m}` of the greedy `t`-spanner algorithm on `G` along
`σ : Fin m ≃ ↥G.edgeFinset`: starting from `∅`, step `i` inserts `e = (σ i).val` whenever its
endpoints are disconnected in `fromEdgeSet S_i` or have weighted distance strictly greater than
`t * sym2EdgeWeight w e`. -/
noncomputable def greedySpannerChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : Fin (m + 1) → Finset (Sym2 V) := by
  classical exact Fin.induction ∅ fun i F ↦
    if ¬ (fromEdgeSet (F : Set (Sym2 V))).Reachable (σ i).val.out.1 (σ i).val.out.2 ∨
        t * sym2EdgeWeight w (σ i).val <
          (fromEdgeSet (F : Set (Sym2 V))).weightedDist w (σ i).val.out.1 (σ i).val.out.2
    then insert (σ i).val F else F

@[simp, grind =] theorem greedySpannerChain_zero (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    G.greedySpannerChain w t σ 0 = ∅ := by classical exact Fin.induction_zero _ _

private lemma greedySpannerChain_succ_of_cond [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {w : V → V → ℝ} {t : ℝ} {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (hc : greedyStepCond w t (σ i).val (G.greedySpannerChain w t σ i.castSucc)) :
    G.greedySpannerChain w t σ i.succ =
      insert (σ i).val (G.greedySpannerChain w t σ i.castSucc) := by
  dsimp only [greedySpannerChain]; rw [Fin.induction_succ]
  split_ifs with h
  · ext x; simp
  · exact (h hc).elim

private lemma greedySpannerChain_succ_of_not_cond {G : SimpleGraph V} [Fintype G.edgeSet]
    {w : V → V → ℝ} {t : ℝ} {σ : Fin m ≃ ↥G.edgeFinset} {i : Fin m}
    (hnc : ¬ greedyStepCond w t (σ i).val (G.greedySpannerChain w t σ i.castSucc)) :
    G.greedySpannerChain w t σ i.succ = G.greedySpannerChain w t σ i.castSucc := by
  dsimp only [greedySpannerChain]; rw [Fin.induction_succ]
  split_ifs with h
  · exact (hnc h).elim
  · rfl

/-- `G.greedySpannerChain w t σ` is monotone in the step index `k : Fin (m + 1)`. -/
theorem greedySpannerChain_mono (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    Monotone (G.greedySpannerChain w t σ) := by
  classical
  refine Fin.monotone_iff_le_succ.mpr fun i ↦ ?_
  by_cases hc : greedyStepCond w t (σ i).val (G.greedySpannerChain w t σ i.castSucc)
  · rw [greedySpannerChain_succ_of_cond hc]; exact Finset.subset_insert _ _
  · rw [greedySpannerChain_succ_of_not_cond hc]

private lemma greedySpannerChain_subset_image_chainPrefix (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    (G.greedySpannerChain w t σ k : Set (Sym2 V)) ⊆
      Subtype.val '' (chainPrefix σ k : Set ↥G.edgeFinset) := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    rw [chainPrefix_succ, Finset.coe_insert, Set.image_insert_eq]
    by_cases hc : greedyStepCond w t (σ i).val (G.greedySpannerChain w t σ i.castSucc)
    · rw [greedySpannerChain_succ_of_cond hc, Finset.coe_insert]; exact Set.insert_subset_insert ih
    · rw [greedySpannerChain_succ_of_not_cond hc]; exact ih.trans (Set.subset_insert _ _)

/-- Every stage of `G.greedySpannerChain w t σ` is contained in `G.edgeFinset`. -/
theorem greedySpannerChain_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    G.greedySpannerChain w t σ k ⊆ G.edgeFinset := fun _ he ↦ by
  obtain ⟨x, -, rfl⟩ :=
    G.greedySpannerChain_subset_image_chainPrefix w t σ k (Finset.mem_coe.mpr he)
  exact x.prop

private lemma notMem_greedySpannerChain_castSucc (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (i : Fin m) :
    (σ i).val ∉ G.greedySpannerChain w t σ i.castSucc := fun hmem ↦ by
  obtain ⟨x, hx, hval⟩ :=
    G.greedySpannerChain_subset_image_chainPrefix w t σ i.castSucc (Finset.mem_coe.mpr hmem)
  obtain rfl : x = σ i := Subtype.ext hval
  exact notMem_chainPrefix_castSucc σ i (Finset.mem_coe.mp hx)

/-- Coordinate-free membership criterion for `(σ i).val = s(u, v)` at step `i.succ` when `w` is
symmetric. -/
theorem mem_greedySpannerChain_succ_iff (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : V → V → ℝ} (hw : ∀ x y, w x y = w y x) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset)
    (i : Fin m) {u v : V} (huv : (σ i).val = s(u, v)) :
    (σ i).val ∈ G.greedySpannerChain w t σ i.succ ↔
      ¬ (fromEdgeSet (G.greedySpannerChain w t σ i.castSucc : Set _)).Reachable u v ∨
        t * w u v <
          (fromEdgeSet (G.greedySpannerChain w t σ i.castSucc : Set _)).weightedDist w u v := by
  classical
  let F := G.greedySpannerChain w t σ i.castSucc
  let H := fromEdgeSet (F : Set (Sym2 V))
  have hout : s((σ i).val.out.1, (σ i).val.out.2) = s(u, v) :=
    (Sym2.mk_fst_out_snd_out (σ i).val).trans huv
  have hcond_iff : greedyStepCond w t (σ i).val F ↔
      (¬ H.Reachable u v ∨ t * w u v < H.weightedDist w u v) := by
    dsimp only [greedyStepCond]
    have hew : sym2EdgeWeight w (σ i).val = w u v := by rw [huv, sym2EdgeWeight_mk hw]
    rcases Sym2.eq_iff.mp hout with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2, hew]
    · rw [h1, h2, hew, reachable_comm, H.weightedDist_symm hw v u]
  by_cases hc : greedyStepCond w t (σ i).val F
  · rw [greedySpannerChain_succ_of_cond hc]
    exact ⟨fun _ ↦ hcond_iff.mp hc, fun _ ↦ Finset.mem_insert_self _ _⟩
  · rw [greedySpannerChain_succ_of_not_cond hc]
    exact ⟨fun hm ↦ (G.notMem_greedySpannerChain_castSucc w t σ i hm).elim,
      fun h ↦ (hc (hcond_iff.mpr h)).elim⟩

/-- Final edge `Finset` produced by the greedy `t`-spanner algorithm along `σ`. -/
noncomputable def greedySpannerFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : Finset (Sym2 V) :=
  G.greedySpannerChain w t σ (Fin.last m)

lemma greedySpannerFinset_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    G.greedySpannerFinset w t σ = G.greedySpannerChain w t σ (Fin.last m) := rfl

/-- `G.greedySpannerFinset w t σ` is a subset of `G.edgeFinset`. -/
theorem greedySpannerFinset_subset_edgeFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    G.greedySpannerFinset w t σ ⊆ G.edgeFinset :=
  G.greedySpannerChain_subset_edgeFinset w t σ (Fin.last m)

/-- Because `σ` inspects each edge once, `(σ j).val` lies in `greedySpannerFinset` iff it was
inserted at step `j.succ`. -/
theorem mem_greedySpannerFinset_iff_mem_succ (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (j : Fin m) :
    (σ j).val ∈ G.greedySpannerFinset w t σ ↔
      (σ j).val ∈ G.greedySpannerChain w t σ j.succ := by
  classical
  suffices ∀ k : Fin (m + 1), j.succ ≤ k →
      ((σ j).val ∈ G.greedySpannerChain w t σ k ↔
        (σ j).val ∈ G.greedySpannerChain w t σ j.succ) from this (Fin.last m) (Fin.le_last _)
  intro k; induction k using Fin.induction with
  | zero => intro hk; simp at hk
  | succ l ih =>
    intro hjl; rcases eq_or_lt_of_le hjl with heq | hlt
    · rw [heq]
    · have hjle : j.succ ≤ l.castSucc := Fin.le_castSucc_iff.mpr hlt
      have hne : (σ j).val ≠ (σ l).val := fun hv ↦
        (Fin.succ_le_castSucc_iff.mp hjle).ne (σ.injective (Subtype.ext hv))
      rw [← ih hjle]
      by_cases hc : greedyStepCond w t (σ l).val (G.greedySpannerChain w t σ l.castSucc)
      · rw [greedySpannerChain_succ_of_cond hc]; simp [hne]
      · rw [greedySpannerChain_succ_of_not_cond hc]

/-- Output subgraph `fromEdgeSet (G.greedySpannerFinset w t σ)` of the greedy `t`-spanner algorithm
(Althöfer et al.) on `G` with edge weights `w`, stretch parameter `t`, and edge enumeration `σ`. -/
noncomputable def greedySpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : SimpleGraph V :=
  fromEdgeSet (G.greedySpannerFinset w t σ : Set (Sym2 V))

lemma greedySpanner_def (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    G.greedySpanner w t σ = fromEdgeSet (G.greedySpannerFinset w t σ : Set (Sym2 V)) := rfl

/-- `G.greedySpanner w t σ` is a spanning subgraph of `G`. -/
theorem greedySpanner_le (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) : G.greedySpanner w t σ ≤ G := by
  rw [greedySpanner_def, fromEdgeSet_le]; exact Set.sdiff_subset.trans (by
    simpa only [← coe_edgeFinset] using
      Finset.coe_subset.mpr (G.greedySpannerFinset_subset_edgeFinset w t σ))

private lemma edgeSet_fromEdgeSet_eq_of_subset {G : SimpleGraph V} {s : Set (Sym2 V)}
    (hs : s ⊆ G.edgeSet) : (fromEdgeSet s).edgeSet = s := by
  rw [edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ he hdiag ↦ G.not_isDiag_of_mem_edgeSet (hs he) hdiag

/-- The edge set of `G.greedySpanner w t σ` equals `(G.greedySpannerFinset w t σ : Set _)`. -/
theorem edgeSet_greedySpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.greedySpanner w t σ).edgeSet = (G.greedySpannerFinset w t σ : Set (Sym2 V)) :=
  edgeSet_fromEdgeSet_eq_of_subset (G := G) (by
    simpa only [← coe_edgeFinset] using
      Finset.coe_subset.mpr (G.greedySpannerFinset_subset_edgeFinset w t σ))

/-- **Greedy Weighted Spanner Correctness**: for any `G` with finite edge set, positive symmetric
edge weight `w`, stretch `1 ≤ t`, and edge enumeration `σ`, `G.greedySpanner w t σ` is a weighted
`t`-spanner of `G`. -/
theorem isWeightedSpanner_greedySpanner (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {t : ℝ} (ht : 1 ≤ t)
    (σ : Fin m ≃ ↥G.edgeFinset) : G.IsWeightedSpanner w t (G.greedySpanner w t σ) := by
  let H := G.greedySpanner w t σ
  have hHG : H ≤ G := G.greedySpanner_le w t σ
  refine isWeightedSpanner_of_forall_adj (fun _ _ h ↦ hw.nonneg h) (zero_le_one.trans ht) hHG ?_
  intro u v hadj
  let i : Fin m := σ.symm ⟨s(u, v), mem_edgeFinset.mpr hadj⟩
  have hi : (σ i).val = s(u, v) := congrArg Subtype.val (σ.apply_symm_apply _)
  have hpreH : fromEdgeSet (G.greedySpannerChain w t σ i.castSucc : Set (Sym2 V)) ≤ H :=
    fromEdgeSet_mono (Finset.coe_subset.mpr (G.greedySpannerChain_mono w t σ (Fin.le_last _)))
  by_cases hmem : (σ i).val ∈ G.greedySpannerChain w t σ i.succ
  · have hadjH : H.Adj u v := H.mem_edgeSet.mp <| by
      rw [G.edgeSet_greedySpanner, Finset.mem_coe, ← hi, G.mem_greedySpannerFinset_iff_mem_succ]
      exact hmem
    exact ⟨hadjH.reachable, (H.weightedDist_adj_le (fun _ _ h ↦ hw.nonneg (hHG h)) hadjH).trans
      (by simpa using mul_le_mul_of_nonneg_right ht (hw.nonneg hadj))⟩
  · rw [G.mem_greedySpannerChain_succ_iff hw.symm t σ i hi, not_or, not_not, not_lt] at hmem
    exact ⟨hmem.1.mono hpreH,
      (hmem.1.weightedDist_anti hpreH (fun _ _ h ↦ hw.nonneg (hHG h))).trans hmem.2⟩

private lemma transfer_walk_subset_edges {H₁ H₂ : SimpleGraph V} :
    ∀ {a b : V} (p : H₂.Walk a b), (∀ e ∈ p.edges, e ∈ H₁.edgeSet) →
      ∃ q : H₁.Walk a b, ∀ w : V → V → ℝ, Walk.weight w q = Walk.weight w p
  | _, _, .nil, _ => ⟨.nil, fun _ ↦ rfl⟩
  | a, _, .cons (v := z) _ p, hsub => by
    obtain ⟨q, hq⟩ := transfer_walk_subset_edges p (fun e he ↦ hsub e (List.mem_cons_of_mem _ he))
    exact ⟨.cons (H₁.mem_edgeSet.mp (hsub s(a, z) List.mem_cons_self)) q, fun w ↦ by simp [hq w]⟩

/-- **Elkin--Neiman--Solomon Weighted Girth Lemma**: when `σ` enumerates `G.edgeFinset` in
nondecreasing order of `sym2EdgeWeight w`, the greedy `t`-spanner has weighted girth strictly
greater than `t + 1`. -/
theorem lt_weightedGirth_greedySpanner [Finite V] (G : SimpleGraph V) [Fintype G.edgeSet]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) (t : ℝ)
    {σ : Fin m ≃ ↥G.edgeFinset} (hwσ : Monotone (fun i ↦ sym2EdgeWeight w (σ i))) :
    ((t + 1 : ℝ) : EReal) < (G.greedySpanner w t σ).weightedGirth w := by
  classical
  let H := G.greedySpanner w t σ
  rw [coe_lt_weightedGirth_iff]; intro u₀ c hc
  have hcedges_G : ∀ e ∈ c.edges, e ∈ G.edgeFinset := fun e he ↦ by
    have hm := c.edges_subset_edgeSet he; rw [G.edgeSet_greedySpanner] at hm
    exact G.greedySpannerFinset_subset_edgeFinset w t σ (Finset.mem_coe.mp hm)
  let idxSet : Finset (Fin m) := Finset.univ.filter fun i ↦ (σ i).val ∈ c.edges
  have hidx_ne : idxSet.Nonempty := by
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ z _ _ q =>
      have he₀ : s(u₀, z) ∈ (Walk.cons ‹_› q).edges := List.mem_cons_self
      exact ⟨σ.symm ⟨s(u₀, z), hcedges_G _ he₀⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  obtain ⟨i_max, hi_mem, hi_max⟩ := Finset.exists_max_image idxSet id hidx_ne
  have he_max_c : (σ i_max).val ∈ c.edges := (Finset.mem_filter.mp hi_mem).2
  have hmax_wt : Walk.maxEdgeWeight w c = sym2EdgeWeight w (σ i_max).val := by
    refine le_antisymm ?_ (Walk.le_maxEdgeWeight_of_mem_edges hw.symm he_max_c)
    obtain ⟨f, hf, hfeq⟩ := Walk.exists_mem_edges_eq_maxEdgeWeight hw.symm
      (fun _ _ h ↦ hw.nonneg (G.greedySpanner_le w t σ h)) hc.not_nil
    let j := σ.symm ⟨f, hcedges_G f hf⟩
    simpa [j, hfeq] using hwσ (hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j]⟩))
  obtain ⟨x, y, p₁, p₂, hxy_adj, hxy_eq, -, hwt, hrem⟩ :=
    exists_split_walk_of_mem_edges_nodup_weighted c hc.isTrail.edges_nodup he_max_c
  let H_pre := fromEdgeSet (G.greedySpannerChain w t σ i_max.castSucc : Set (Sym2 V))
  have hpre_edges : ∀ f ∈ (p₂.append p₁).edges, f ∈ H_pre.edgeSet := fun f hf ↦ by
    obtain ⟨hf_c, hf_ne⟩ := hrem f ((List.mem_append.mp (Walk.edges_append p₂ p₁ ▸ hf)).symm)
    let j := σ.symm ⟨f, hcedges_G f hf_c⟩
    have hj_val : (σ j).val = f := congrArg Subtype.val (σ.apply_symm_apply _)
    have hj_lt : j < i_max := lt_of_le_of_ne
      (hi_max j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [hj_val]⟩))
      (fun h ↦ hf_ne (hj_val ▸ h ▸ rfl))
    have hm : f ∈ H.edgeSet := c.edges_subset_edgeSet hf_c
    rw [G.edgeSet_greedySpanner, Finset.mem_coe, ← hj_val,
      G.mem_greedySpannerFinset_iff_mem_succ] at hm
    rw [edgeSet_fromEdgeSet_eq_of_subset (G := G) (by
      simpa only [← coe_edgeFinset] using Finset.coe_subset.mpr
        (G.greedySpannerChain_subset_edgeFinset w t σ i_max.castSucc))]
    exact hj_val ▸ G.greedySpannerChain_mono w t σ (Fin.succ_le_castSucc_iff.mpr hj_lt) hm
  obtain ⟨r_pre, hr_wt⟩ := transfer_walk_subset_edges (p₂.append p₁) hpre_edges
  have hpreG : H_pre ≤ G := by
    rw [fromEdgeSet_le]; exact Set.sdiff_subset.trans (by
      simpa only [← coe_edgeFinset] using Finset.coe_subset.mpr
        (G.greedySpannerChain_subset_edgeFinset w t σ i_max.castSucc))
  have hdist_le : H_pre.weightedDist w x y ≤ Walk.weight w c - w x y := by
    refine (H_pre.weightedDist_le_weight (fun _ _ h ↦ hw.nonneg (hpreG h)) r_pre.reverse).trans ?_
    have hcwt := hwt w; rw [r_pre.weight_reverse hw.symm, hr_wt w, Walk.weight_append]; linarith
  have he_max_succ : (σ i_max).val ∈ G.greedySpannerChain w t σ i_max.succ := by
    have hm := c.edges_subset_edgeSet he_max_c
    rwa [G.edgeSet_greedySpanner, Finset.mem_coe, G.mem_greedySpannerFinset_iff_mem_succ] at hm
  have hgt : t * w x y < H_pre.weightedDist w x y :=
    ((G.mem_greedySpannerChain_succ_iff hw.symm t σ i_max hxy_eq.symm).mp he_max_succ).resolve_left
      (not_not.mpr r_pre.reverse.reachable)
  have hwxy_max : w x y = Walk.maxEdgeWeight w c := by
    rw [hmax_wt, ← hxy_eq, hw.sym2EdgeWeight_mk]
  rw [Walk.normalizedWeight_def, ← hwxy_max,
    lt_div_iff₀ (hw.pos (G.greedySpanner_le w t σ hxy_adj))]; linarith

private lemma reachable_sup_congr {H₁ H₂ K : SimpleGraph V} (h : H₁.Reachable = H₂.Reachable) :
    (H₁ ⊔ K).Reachable = (H₂ ⊔ K).Reachable := by
  have htr : ∀ {A B : SimpleGraph V}, A.Reachable = B.Reachable →
      ∀ {u v : V}, (A ⊔ K).Walk u v → (B ⊔ K).Reachable u v := by
    intro A B hAB _ _ p; induction p with
    | nil => exact .rfl
    | cons hadj _ ih =>
      rcases (sup_adj ..).mp hadj with hA | hK
      · exact ((hAB ▸ hA.reachable : B.Reachable _ _).mono le_sup_left).trans ih
      · exact ((le_sup_right : K ≤ B ⊔ K) hK).reachable.trans ih
  ext u v; exact ⟨fun ⟨p⟩ ↦ htr h p, fun ⟨p⟩ ↦ htr h.symm p⟩

private lemma reachable_kruskalChain_eq_prefix (G : SimpleGraph V) [Fintype G.edgeSet]
    (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    (fromEdgeSet (G.kruskalChain σ k : Set (Sym2 V))).Reachable =
      (fromEdgeSet (Subtype.val '' (chainPrefix σ k : Set ↥G.edgeFinset))).Reachable := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    let P := Subtype.val '' (chainPrefix σ i.castSucc : Set ↥G.edgeFinset)
    have hP : Subtype.val '' (chainPrefix σ i.succ : Set ↥G.edgeFinset) = insert (σ i).val P := by
      rw [chainPrefix_succ, Finset.coe_insert, Set.image_insert_eq]
    induction he_ind : (σ i).val using Sym2.ind with
    | _ u v =>
      rw [hP, he_ind, Set.insert_eq, fromEdgeSet_union]
      by_cases hr : (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable u v
      · rw [kruskalChain_succ_of_reachable he_ind hr, ih]
        have hrP : (fromEdgeSet P).Reachable u v := ih ▸ hr
        have hcol : ∀ {a b : V}, (fromEdgeSet {s(u, v)} ⊔ fromEdgeSet P).Walk a b →
            (fromEdgeSet P).Reachable a b := by
          intro a b p; induction p with
          | nil => exact .rfl
          | cons hxy _ ihp =>
            rcases (sup_adj ..).mp hxy with he_xy | hP_xy
            · rw [fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at he_xy
              rcases he_xy.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hrP.trans ihp
              · exact hrP.symm.trans ihp
            · exact hP_xy.reachable.trans ihp
        ext a b; exact ⟨fun hab ↦ hab.mono le_sup_right, fun ⟨p⟩ ↦ hcol p⟩
      · rw [kruskalChain_succ_of_not_reachable he_ind hr, Finset.coe_insert, he_ind,
          Set.insert_eq, fromEdgeSet_union, sup_comm, sup_comm (fromEdgeSet {s(u, v)})]
        exact reachable_sup_congr ih

/-- **Kruskal Chain Containment**: at every step `0 ≤ k ≤ m`, Kruskal's spanning-forest chain along
`σ` is unconditionally contained in `G.greedySpannerChain w t σ k`. -/
theorem kruskalChain_subset_greedySpannerChain (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) (k : Fin (m + 1)) :
    G.kruskalChain σ k ⊆ G.greedySpannerChain w t σ k := by
  classical
  induction k using Fin.induction with
  | zero => simp
  | succ i ih =>
    have hout := (Sym2.mk_fst_out_snd_out (σ i).val).symm
    by_cases hr : (fromEdgeSet (G.kruskalChain σ i.castSucc : Set _)).Reachable
        (σ i).val.out.1 (σ i).val.out.2
    · rw [kruskalChain_succ_of_reachable hout hr]
      exact ih.trans (G.greedySpannerChain_mono w t σ (Fin.castSucc_le_succ i))
    · have hnr : ¬ (fromEdgeSet (G.greedySpannerChain w t σ i.castSucc : Set _)).Reachable
          (σ i).val.out.1 (σ i).val.out.2 := fun hr_g ↦ hr <| by
        have hr_P := hr_g.mono (fromEdgeSet_mono
          (G.greedySpannerChain_subset_image_chainPrefix w t σ i.castSucc))
        rwa [← G.reachable_kruskalChain_eq_prefix σ i.castSucc] at hr_P
      rw [kruskalChain_succ_of_not_reachable hout hr,
        greedySpannerChain_succ_of_cond (Or.inl hnr)]
      exact Finset.insert_subset_insert _ ih

/-- Kruskal's `G.kruskalFinset σ` is unconditionally contained in `G.greedySpannerFinset w t σ`. -/
theorem kruskalFinset_subset_greedySpannerFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    G.kruskalFinset σ ⊆ G.greedySpannerFinset w t σ :=
  G.kruskalChain_subset_greedySpannerChain w t σ (Fin.last m)

/-- `G.greedySpanner w t σ` has the exact same reachability relation as `G` unconditionally. -/
theorem reachable_greedySpanner_eq (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.greedySpanner w t σ).Reachable = G.Reachable := by
  have hK := G.isSpanningForest_kruskalFinset σ
  have hKH := fromEdgeSet_mono
    (Finset.coe_subset.mpr (G.kruskalFinset_subset_greedySpannerFinset w t σ))
  ext u v; exact ⟨fun hr ↦ hr.mono (G.greedySpanner_le w t σ), fun hr ↦ (hK.2.2.symm ▸ hr).mono hKH⟩

/-- `G.kruskalFinset σ` is unconditionally a maximal spanning forest of `G.greedySpanner w t σ`. -/
theorem isSpanningForest_greedySpanner_kruskalFinset (G : SimpleGraph V) [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) (σ : Fin m ≃ ↥G.edgeFinset) :
    (G.greedySpanner w t σ).IsSpanningForest (G.kruskalFinset σ : Set (Sym2 V)) := by
  have hK := G.isSpanningForest_kruskalFinset σ
  refine ⟨?_, hK.2.1, hK.2.2.trans (G.reachable_greedySpanner_eq w t σ).symm⟩
  rw [G.edgeSet_greedySpanner]
  exact Finset.coe_subset.mpr (G.kruskalFinset_subset_greedySpannerFinset w t σ)

/-- Along any `w`-nondecreasing enumeration `σ`, `G.greedySpanner w t σ` preserves `mstWeight`. -/
theorem mstWeight_greedySpanner_eq (G : SimpleGraph V) [Fintype V] [Fintype G.edgeSet]
    (w : V → V → ℝ) (t : ℝ) {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Monotone (fun i ↦ sym2EdgeWeight w (σ i))) :
    (G.greedySpanner w t σ).mstWeight w = G.mstWeight w := by
  refine le_antisymm ?_ (mstWeight_le_of_le_of_reachable_eq (G.greedySpanner_le w t σ)
    (G.reachable_greedySpanner_eq w t σ) w)
  rw [G.mstWeight_eq_sum_kruskalFinset w hwσ]
  exact (G.greedySpanner w t σ).mstWeight_le_of_isSpanningForest w
    (G.isSpanningForest_greedySpanner_kruskalFinset w t σ)

/-- Along any `w`-nondecreasing enumeration `σ`, relative lightness equals self-lightness. -/
theorem spannerLightness_greedySpanner_eq_selfLightness (G : SimpleGraph V) [Fintype V]
    [Fintype G.edgeSet] (w : V → V → ℝ) (t : ℝ) {σ : Fin m ≃ ↥G.edgeFinset}
    (hwσ : Monotone (fun i ↦ sym2EdgeWeight w (σ i))) :
    G.spannerLightness w (G.greedySpanner w t σ) = (G.greedySpanner w t σ).selfLightness w := by
  rw [spannerLightness_def, selfLightness_def, G.mstWeight_greedySpanner_eq w t hwσ]

/-- **Weighted Althöfer--Das--Dobkin--Joseph--Soares `(2k - 1)`-Spanner Theorem**: every finite
simple graph `G` on `n = Fintype.card V` vertices with `G.IsPosEdgeWeight w` and `1 ≤ k` admits a
subgraph `H ≤ G` that is a weighted `(2k - 1)`-spanner of `G`, satisfies
`(2k : EReal) < H.weightedGirth w`, `((2k + 1 : ℕ) : ℕ∞) ≤ H.egirth`, and
`H.mstWeight w = G.mstWeight w`, and has at most `n * (n ^ (1 / k) + 1)` edges. -/
theorem exists_isWeightedSpanner_card_le (G : SimpleGraph V) [Fintype V]
    {w : V → V → ℝ} (hw : G.IsPosEdgeWeight w) {k : ℕ} (hk : 1 ≤ k) :
    ∃ H : SimpleGraph V,
      G.IsWeightedSpanner w (2 * (k : ℝ) - 1) H ∧
      ((2 * (k : ℝ) : ℝ) : EReal) < H.weightedGirth w ∧
      ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth ∧
      H.mstWeight w = G.mstWeight w ∧
      ∀ [Fintype H.edgeSet],
        (H.edgeFinset.card : ℝ) ≤
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) ^ ((1 : ℝ) / k) + 1) := by
  classical
  obtain ⟨σ, hwσ⟩ := exists_equiv_monotone (fun e : ↥G.edgeFinset ↦ sym2EdgeWeight w e.val)
  let t : ℝ := 2 * (k : ℝ) - 1
  let H : SimpleGraph V := G.greedySpanner w t σ
  have ht1 : 1 ≤ t := by have : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk; dsimp [t]; linarith
  have hwtg : ((2 * (k : ℝ) : ℝ) : EReal) < H.weightedGirth w := by
    have h := G.lt_weightedGirth_greedySpanner hw t hwσ
    rwa [show t + 1 = 2 * (k : ℝ) by dsimp [t]; ring] at h
  have heg : ((2 * k + 1 : ℕ) : ℕ∞) ≤ H.egirth :=
    le_egirth_of_lt_weightedGirth (hw.anti (G.greedySpanner_le w t σ))
      ((show ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) by push_cast; ring) ▸ hwtg)
  exact ⟨H, G.isWeightedSpanner_greedySpanner hw ht1 σ, hwtg, heg,
    G.mstWeight_greedySpanner_eq w t hwσ, fun [_] ↦ card_edgeFinset_le_of_egirth_ge H hk heg⟩
end GreedyWeightedSpanner

/-! ### Concrete non-vacuity and sharpness witnesses on `Fin 4` -/

section Witnesses

/-- Non-uniform positive symmetric weight on `Fin 4` assigning weight `1` to edges of `pathGraph 4`
(`0-1-2-3`) and weight `2` to all other pairs. -/
def pathFourWeight (u v : Fin 4) : ℝ := if (pathGraph 4).Adj u v then 1 else 2

lemma pathFourWeight_def :
    pathFourWeight = fun u v : Fin 4 ↦ if (pathGraph 4).Adj u v then 1 else 2 := rfl

@[grind =] lemma pathFourWeight_apply (u v : Fin 4) :
    pathFourWeight u v = if (pathGraph 4).Adj u v then 1 else 2 := rfl

/-- `pathFourWeight` is a positive symmetric edge weight on `⊤ : SimpleGraph (Fin 4)`. -/
theorem isPosEdgeWeight_pathFourWeight :
    (⊤ : SimpleGraph (Fin 4)).IsPosEdgeWeight pathFourWeight :=
  ⟨fun u v _ ↦ by rw [pathFourWeight_apply]; split_ifs <;> norm_num,
    fun u v ↦ by simp only [pathFourWeight_apply, adj_comm]⟩

private lemma one_le_pathFourWeight (u v : Fin 4) : 1 ≤ pathFourWeight u v := by
  rw [pathFourWeight_apply]; split_ifs <;> norm_num

private lemma isSpanningTree_top_pathGraph4 :
    PaperLib.SimpleGraph.IsSpanningTree (⊤ : SimpleGraph (Fin 4))
      ((pathGraph 4).edgeFinset : Set (Sym2 (Fin 4))) := by
  refine ⟨fun e he ↦ ?_, ?_⟩
  · rw [Finset.mem_coe, mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v => exact (⊤ : SimpleGraph (Fin 4)).mem_edgeSet.mpr ((pathGraph 4).mem_edgeSet.mp he).ne
  · rw [coe_edgeFinset, fromEdgeSet_edgeSet]
    exact ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩

private lemma sum_edgeFinset_pathGraph4_pathFourWeight :
    ∑ e ∈ (pathGraph 4).edgeFinset, sym2EdgeWeight pathFourWeight e = 3 := by
  have h1 : ∑ e ∈ (pathGraph 4).edgeFinset, sym2EdgeWeight pathFourWeight e =
      ∑ _e ∈ (pathGraph 4).edgeFinset, (1 : ℝ) := Finset.sum_congr rfl fun e he ↦ by
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have hp : (pathGraph 4).Adj u v := he
      simp [isPosEdgeWeight_pathFourWeight.sym2EdgeWeight_mk, pathFourWeight_apply, hp]
  have hcard : (pathGraph 4).edgeFinset.card = 3 := by
    simpa using isSpanningTree_top_pathGraph4.card_eq
  rw [h1]; simp [hcard]

/-- The minimum spanning tree weight of `(⊤ : SimpleGraph (Fin 4), pathFourWeight)` is `3`. -/
theorem mstWeight_top_pathFourWeight :
    (⊤ : SimpleGraph (Fin 4)).mstWeight pathFourWeight = 3 := by
  have htop : (⊤ : SimpleGraph (Fin 4)).Connected := connected_top
  refine le_antisymm ?_ ?_
  · exact (htop.mstWeight_le_of_isSpanningTree pathFourWeight
      isSpanningTree_top_pathGraph4).trans_eq sum_edgeFinset_pathGraph4_pathFourWeight
  · obtain ⟨T, hT, hsum⟩ := htop.exists_isSpanningTree_sum_eq_mstWeight pathFourWeight
    have hcard : T.card = 3 := by simpa using hT.card_eq
    rw [← hsum, show (3 : ℝ) = ∑ _e ∈ T, (1 : ℝ) by simp [hcard]]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      rw [isPosEdgeWeight_pathFourWeight.sym2EdgeWeight_mk]; exact one_le_pathFourWeight u v

/-- Concrete non-vacuity and sharpness witness on `Fin 4` (`K₄` with `pathFourWeight`):
`pathGraph 4` is a proper subgraph of `⊤` with `mstWeight = 3` and `spannerLightness = 1`, is a
weighted `2`-spanner (and `3`-spanner) with `(3 : EReal) < (pathGraph 4).weightedGirth w` while
`(⊤ : SimpleGraph (Fin 4)).weightedGirth w ≤ 2`, and is not a weighted `1`-spanner. -/
theorem exists_nontrivial_weighted_althofer_witness :
    (⊤ : SimpleGraph (Fin 4)).IsPosEdgeWeight pathFourWeight ∧
    pathFourWeight 0 1 ≠ pathFourWeight 0 3 ∧
    (⊤ : SimpleGraph (Fin 4)).mstWeight pathFourWeight = 3 ∧
    ((⊤ : SimpleGraph (Fin 4)).weightedGirth pathFourWeight ≤ 2) ∧
    ∃ H : SimpleGraph (Fin 4),
      (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight 2 H ∧
      (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight 3 H ∧
      (⊤ : SimpleGraph (Fin 4)).spannerLightness pathFourWeight H = 1 ∧
      (3 : EReal) < H.weightedGirth pathFourWeight ∧
      H ≠ (⊤ : SimpleGraph (Fin 4)) ∧
      ¬ (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight 1 H := by
  have hw := isPosEdgeWeight_pathFourWeight
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
  have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
  have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
  have hn03 : ¬ (pathGraph 4).Adj 0 3 := by simp [pathGraph_adj]
  have hn02 : ¬ (pathGraph 4).Adj 0 2 := by simp [pathGraph_adj]
  have hH_nn : ∀ ⦃x y : Fin 4⦄, (pathGraph 4).Adj x y → 0 ≤ pathFourWeight x y :=
    fun x y _ ↦ zero_le_one.trans (one_le_pathFourWeight x y)
  have hwt1 : ∀ {a b : Fin 4} (r : (pathGraph 4).Walk a b),
      Walk.weight pathFourWeight r = r.length := by
    intro a b r; induction r with
    | nil => simp
    | cons hadj _ ih => simp [pathFourWeight_apply, hadj, ih, add_comm]
  have h2 : (⊤ : SimpleGraph (Fin 4)).IsWeightedSpanner pathFourWeight 2 (pathGraph 4) := by
    refine isWeightedSpanner_of_forall_adj (fun _ _ h ↦ hw.nonneg h) (by norm_num)
      (fun _ _ h ↦ h.ne) fun u v _ ↦ ⟨hconn u v, ?_⟩
    obtain ⟨q⟩ := hconn u v
    have hlt4 : q.bypass.length < 4 := by simpa using q.bypass_isPath.length_lt
    have hle3 : (pathGraph 4).weightedDist pathFourWeight u v ≤ 3 :=
      (((pathGraph 4).weightedDist_le_weight hH_nn q.bypass).trans_eq (hwt1 q.bypass)).trans
        (by exact_mod_cast Nat.le_of_lt_succ hlt4)
    by_cases hp : (pathGraph 4).Adj u v
    · linarith [(pathGraph 4).weightedDist_adj_le hH_nn hp, one_le_pathFourWeight u v]
    · have hw2 : pathFourWeight u v = 2 := by simp [pathFourWeight_apply, hp]
      linarith
  refine ⟨hw, by simp [pathFourWeight_apply, h01, hn03], mstWeight_top_pathFourWeight, ?_,
    pathGraph 4, h2, h2.mono_stretch (fun _ _ h ↦ hw.nonneg h) (by norm_num), ?_, ?_, ?_, ?_⟩
  · have ht01 : (⊤ : SimpleGraph (Fin 4)).Adj 0 1 := by decide
    have ht12 : (⊤ : SimpleGraph (Fin 4)).Adj 1 2 := by decide
    have ht20 : (⊤ : SimpleGraph (Fin 4)).Adj 2 0 := by decide
    let tri : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 := .cons ht01 (.cons ht12 (.cons ht20 .nil))
    have htri_cyc : tri.IsCycle :=
      { edges_nodup := by simp [tri, Sym2.eq_swap]
        ne_nil := by simp [tri]
        support_nodup := by simp [tri] }
    refine (htri_cyc.weightedGirth_le _).trans_eq ?_
    have hwt : Walk.weight pathFourWeight tri = 4 := by
      simp [tri, pathFourWeight_apply, h01, h12, adj_comm (G := pathGraph 4) 2 0, hn02]; norm_num
    have hmx : Walk.maxEdgeWeight pathFourWeight tri = 2 := by
      simp [tri, pathFourWeight_apply, h01, h12, adj_comm (G := pathGraph 4) 2 0, hn02]
    rw [show Walk.normalizedWeight pathFourWeight tri = 2 by
      rw [Walk.normalizedWeight_def, hwt, hmx]; norm_num]; rfl
  · rw [spannerLightness_def, mstWeight_top_pathFourWeight,
      (pathGraph 4).sumEdgeWeights_eq_sum_edgeFinset, sum_edgeFinset_pathGraph4_pathFourWeight]
    norm_num
  · rw [weightedGirth_eq_top_iff_isAcyclic.mpr (isAcyclic_pathGraph 4)]; exact EReal.coe_lt_top 3
  · intro heq; exact hn03 (heq ▸ (by decide : (⊤ : SimpleGraph (Fin 4)).Adj 0 3))
  · intro h1
    have ht03 : (⊤ : SimpleGraph (Fin 4)).Adj 0 3 := by decide
    have hdG : (⊤ : SimpleGraph (Fin 4)).weightedDist pathFourWeight 0 3 ≤ 2 :=
      ((⊤ : SimpleGraph (Fin 4)).weightedDist_adj_le (fun _ _ h ↦ hw.nonneg h) ht03).trans_eq
        (by simp [pathFourWeight_apply, hn03])
    have hwalk3 : ∀ {u v : Fin 4} (p : (pathGraph 4).Walk u v),
        ((v.val : ℝ) - u.val) ≤ Walk.weight pathFourWeight p := by
      intro u v p; induction p with
      | nil => simp
      | @cons a b _ hab _ ih =>
        have hab' := hab; rw [pathGraph_adj] at hab'
        have hstep : (b.val : ℝ) ≤ (a.val : ℝ) + 1 := by
          exact_mod_cast (by omega : b.val ≤ a.val + 1)
        rw [Walk.weight_cons, show pathFourWeight a b = 1 by simp [pathFourWeight_apply, hab]]
        linarith
    have hdH : 3 ≤ (pathGraph 4).weightedDist pathFourWeight 0 3 := by
      rw [weightedDist_def]
      refine le_csInf ⟨3, Walk.cons h01 (Walk.cons h12 (Walk.cons h23 .nil)), ?_⟩ ?_
      · simp [pathFourWeight_apply, h01, h12, h23]; norm_num
      · rintro _ ⟨p, rfl⟩; simpa using hwalk3 p
    linarith [h1.weightedDist_le ht03.reachable]
end Witnesses

end SimpleGraph

