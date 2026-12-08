module

public import PaperLib.Combinatorics.SimpleGraph.FoldedGraph
public import PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Mean Distance of Finite Simple Graphs and the Vertex-Transitive Diameter Bound

This module develops the mean distance `SimpleGraph.meanDist` of a finite simple graph, proves the
sharp inequality `G.diam < 2 * G.meanDist` for finite connected vertex-transitive graphs on at least
two vertices (reusing `SimpleGraph.IsVertexTransitive` from
`PaperLib.NumberTheory.PseudoCographsPolar.PseudoCograph`), establishes asymptotic tightness
along even cycles `cycleGraph (2 * n)` and hypercubes `hypercubeGraph n`, and constructs the
clique-path family `SimpleGraph.cliquePathGraph` exhibiting an $\Omega(\sqrt{n})$ gap
`diam / meanDist` when vertex-transitivity is dropped.

## Main declarations

* **Mean distance and basic API**: `SimpleGraph.meanDist`, `SimpleGraph.meanDist_def`,
  `SimpleGraph.meanDist_eq_sum_sym2_div_choose_two`, `SimpleGraph.meanDist_eq_sum_univ_div`,
  `SimpleGraph.meanDist_of_subsingleton`, `SimpleGraph.meanDist_nonneg`,
  `SimpleGraph.Connected.meanDist_pos`, `SimpleGraph.meanDist_le_diam`,
  `SimpleGraph.Iso.meanDist_eq`, `SimpleGraph.meanDist_top`, `SimpleGraph.meanDist_bot`.
* **Vertex-transitive average-distance and diameter bounds**:
  `SimpleGraph.IsVertexTransitive.sum_dist_eq`,
  `SimpleGraph.IsVertexTransitive.meanDist_eq_sum_dist_div`,
  `SimpleGraph.IsVertexTransitive.uniformAvgDist_eq`,
  `SimpleGraph.IsVertexTransitive.card_mul_diam_le`,
  `SimpleGraph.IsVertexTransitive.diam_le_two_mul_uniformAvgDist`,
  `SimpleGraph.IsVertexTransitive.diam_lt_two_mul_meanDist`.
* **Asymptotic tightness on even cycles and hypercubes**:
  `SimpleGraph.cycleGraph_isVertexTransitive`, `SimpleGraph.diam_cycleGraph_two_mul`,
  `SimpleGraph.meanDist_cycleGraph_two_mul`, `SimpleGraph.hypercubeGraph_isVertexTransitive`,
  `SimpleGraph.diam_hypercubeGraph` (re-exported via `FoldedGraph`),
  `SimpleGraph.meanDist_hypercubeGraph`.
* **Clique-path separation construction**: `SimpleGraph.cliquePathGraph`,
  `SimpleGraph.cliquePathGraph_def`, `SimpleGraph.connected_cliquePathGraph`,
  `SimpleGraph.diam_cliquePathGraph`, `SimpleGraph.meanDist_cliquePathGraph_le`,
  `SimpleGraph.exists_simpleGraph_card_diam_div_meanDist_ge`.
* **Concrete `[Nontrivial]` witnesses**: `SimpleGraph.meanDist_cycleGraph_four`,
  `SimpleGraph.diam_lt_two_mul_meanDist_cycleGraph_four`,
  `SimpleGraph.not_connected_bot_fin_two_diam_eq_two_mul_meanDist`,
  `SimpleGraph.not_isVertexTransitive_cliquePathGraph_ten_three_witness`.
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Mean Distance and Basic API -/

section MeanDistBasic

variable {V W : Type*}

/-- The *mean distance* of a finite simple graph `G` on `V`, defined as the average of
`G.dist u v` over all ordered pairs `(u, v)` of distinct vertices (defaulting to `0` when
`Fintype.card V ≤ 1` via real division by `0`). -/
noncomputable def meanDist (G : SimpleGraph V) [Fintype V] : ℝ :=
  (∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ)) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))

/-- Definitional expansion of `SimpleGraph.meanDist`. -/
theorem meanDist_def (G : SimpleGraph V) [Fintype V] :
    G.meanDist = (∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := rfl

private lemma offDiag_eq_univ_sum [Fintype V] (G : SimpleGraph V) :
    ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) := by
  classical
  have hoff : (Finset.univ : Finset V).offDiag =
      ((Finset.univ : Finset V) ×ˢ (Finset.univ : Finset V)).filter (fun p ↦ p.1 ≠ p.2) := by
    ext p; simp
  rw [hoff, Finset.sum_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    by_cases huv : u = v <;> simp [huv]

/-- Alternative formula for `SimpleGraph.meanDist` summing over all ordered vertex pairs
`(u, v) : V × V` (valid since `G.dist u u = 0`). -/
theorem meanDist_eq_sum_univ_div [Fintype V] (G : SimpleGraph V) :
    G.meanDist = (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [meanDist_def, offDiag_eq_univ_sum]

private lemma card_mul_card_sub_one_eq_two_mul_choose_two (n : ℕ) :
    (n : ℝ) * ((n : ℝ) - 1) = 2 * ((n.choose 2 : ℕ) : ℝ) := by
  cases n with
  | zero => simp
  | succ m =>
    have h2 : (m + 1).choose 2 * 2 = (m + 1) * m := by
      rw [Nat.choose_two_right]; exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
    have h2r : ((m + 1).choose 2 : ℝ) * 2 = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast h2
    push_cast at h2r ⊢; linarith

/-- Unordered-pair formulation of `SimpleGraph.meanDist` over non-diagonal pairs in `Sym2 V`,
divided by `Nat.choose (Fintype.card V) 2`. -/
theorem meanDist_eq_sum_sym2_div_choose_two [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    G.meanDist =
      (∑ s ∈ (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag),
        Sym2.lift ⟨fun u v ↦ (G.dist u v : ℝ), fun u v ↦ by simp [dist_comm]⟩ s) /
        ((Fintype.card V).choose 2 : ℝ) := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun u v ↦ (G.dist u v : ℝ), fun u v ↦ by simp [dist_comm]⟩
  let P := (Finset.univ : Finset (Sym2 V)).filter (fun s ↦ ¬ s.IsDiag)
  have hfib : ∑ p ∈ (Finset.univ : Finset V).offDiag, f s(p.1, p.2) =
      ∑ s ∈ P, ∑ p ∈ ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s),
        f s(p.1, p.2) :=
    (Finset.sum_fiberwise_of_maps_to (fun p hp ↦ by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
      exact (Finset.mem_offDiag.mp hp).2.2) _).symm
  have hinner : ∀ s ∈ P,
      ∑ p ∈ ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s),
        f s(p.1, p.2) = 2 * f s := fun s hs ↦ by
    induction s using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by simpa [P, Sym2.mk_isDiag_iff] using hs
      have hset : ((Finset.univ : Finset V).offDiag).filter (fun p ↦ s(p.1, p.2) = s(u, v)) =
          {(u, v), (v, u)} := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
          Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
        exact ⟨fun h ↦ h.2, fun h ↦ h.elim (fun h1 ↦ ⟨h1.1 ▸ h1.2 ▸ huv, Or.inl h1⟩)
          fun h2 ↦ ⟨h2.1 ▸ h2.2 ▸ huv.symm, Or.inr h2⟩⟩
      rw [hset, Finset.sum_pair (by simp [huv]), congrArg f Sym2.eq_swap, two_mul]
  have hnum : ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) = 2 * ∑ s ∈ P, f s := by
    change ∑ p ∈ (Finset.univ : Finset V).offDiag, f s(p.1, p.2) = _
    rw [hfib, Finset.sum_congr rfl hinner, Finset.mul_sum]
  rw [meanDist_def, hnum, card_mul_card_sub_one_eq_two_mul_choose_two (Fintype.card V),
    mul_div_mul_left _ _ two_ne_zero]

/-- On a subsingleton vertex type (`|V| ≤ 1`), `G.meanDist = 0`. -/
@[simp] theorem meanDist_of_subsingleton [Fintype V] [Subsingleton V] (G : SimpleGraph V) :
    G.meanDist = 0 := by
  rw [meanDist_eq_sum_univ_div]
  have hsum : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) = 0 :=
    Finset.sum_eq_zero fun u _ ↦ Finset.sum_eq_zero fun v _ ↦ by
      obtain rfl := Subsingleton.elim u v; simp
  rw [hsum, zero_div]

private lemma card_mul_card_sub_one_nonneg (n : ℕ) : (0 : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) := by
  cases n with
  | zero => simp
  | succ m => have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; push_cast; nlinarith only [hm]

private lemma card_offDiag_univ_eq [Fintype V] :
    (((Finset.univ : Finset V).offDiag.card : ℕ) : ℝ) =
      (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
  rw [Finset.offDiag_card, Finset.card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]; ring

/-- The mean distance of any finite simple graph is nonnegative. -/
theorem meanDist_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ G.meanDist := by
  rw [meanDist_eq_sum_univ_div]
  exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
    (card_mul_card_sub_one_nonneg (Fintype.card V))

/-- A finite connected graph on at least two vertices has strictly positive mean distance. -/
theorem Connected.meanDist_pos [Fintype V] {G : SimpleGraph V} (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) : 0 < G.meanDist := by
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
  have hden : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith only [hn]
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  have hpos : (0 : ℝ) < (G.dist u v : ℝ) := Nat.cast_pos.mpr (hconn.pos_dist_of_ne huv)
  have hmem : (u, v) ∈ (Finset.univ : Finset V).offDiag :=
    Finset.mem_offDiag.mpr ⟨Finset.mem_univ u, Finset.mem_univ v, huv⟩
  have hle : (G.dist u v : ℝ) ≤ ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) :=
    Finset.single_le_sum (f := fun p : V × V ↦ (G.dist p.1 p.2 : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) hmem
  rw [meanDist_def]; exact div_pos (lt_of_lt_of_le hpos hle) hden

/-- For every finite connected graph, `G.meanDist ≤ (G.diam : ℝ)`. -/
theorem meanDist_le_diam [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    G.meanDist ≤ (G.diam : ℝ) := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · rw [meanDist_of_subsingleton]; exact Nat.cast_nonneg _
  · have hed : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
    have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
    have hden : 0 < (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by nlinarith only [hn]
    have hsum : ∑ p ∈ (Finset.univ : Finset V).offDiag, (G.dist p.1 p.2 : ℝ) ≤
        (G.diam : ℝ) * ((Finset.univ : Finset V).offDiag.card : ℝ) :=
      (Finset.sum_le_sum fun p _ ↦ Nat.cast_le.mpr (dist_le_diam hed)).trans
        (by simp [nsmul_eq_mul, mul_comm])
    rw [meanDist_def, div_le_iff₀ hden]; rwa [card_offDiag_univ_eq] at hsum

/-- Graph isomorphisms preserve `SimpleGraph.meanDist`. -/
theorem Iso.meanDist_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.meanDist = H.meanDist := by
  rw [meanDist_eq_sum_univ_div, meanDist_eq_sum_univ_div, Fintype.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun u ↦ Fintype.sum_equiv e.toEquiv _ _ fun v ↦
    congrArg Nat.cast (e.dist_eq u v).symm

/-- On a nontrivial finite vertex type, the complete graph `⊤` has mean distance `1`. -/
@[simp] theorem meanDist_top [Fintype V] [Nontrivial V] : (⊤ : SimpleGraph V).meanDist = 1 := by
  have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hden : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ≠ 0 := by nlinarith only [hn]
  have hsum : ∑ p ∈ (Finset.univ : Finset V).offDiag, ((⊤ : SimpleGraph V).dist p.1 p.2 : ℝ) =
      ((Finset.univ : Finset V).offDiag.card : ℝ) := by
    have h1 : ∑ p ∈ (Finset.univ : Finset V).offDiag, ((⊤ : SimpleGraph V).dist p.1 p.2 : ℝ) =
        ∑ _p ∈ (Finset.univ : Finset V).offDiag, (1 : ℝ) := Finset.sum_congr rfl fun p hp ↦ by
      rw [dist_top_of_ne (Finset.mem_offDiag.mp hp).2.2]; norm_num
    rw [h1]; simp
  rw [meanDist_def, hsum, card_offDiag_univ_eq, div_self hden]

/-- The edgeless graph `⊥` on any finite vertex type has mean distance `0`. -/
@[simp] theorem meanDist_bot [Fintype V] : (⊥ : SimpleGraph V).meanDist = 0 := by
  rw [meanDist_eq_sum_univ_div]; simp

end MeanDistBasic

/-! ### 2. Vertex-Transitive Average-Distance and Diameter Bounds -/

section VertexTransitive

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- In a finite vertex-transitive graph, the total distance from any vertex `u` equals the total
distance from any vertex `x`. -/
theorem IsVertexTransitive.sum_dist_eq (hvt : G.IsVertexTransitive) (u x : V) :
    ∑ v : V, (G.dist u v : ℝ) = ∑ v : V, (G.dist x v : ℝ) := by
  obtain ⟨φ, rfl⟩ := (isVertexTransitive_iff.mp hvt) u x
  exact Fintype.sum_equiv φ.toEquiv _ _ fun v ↦ congrArg Nat.cast (φ.dist_eq u v).symm

/-- In a finite vertex-transitive graph on `≥ 2` vertices, `G.meanDist` equals the sum of
distances from any fixed vertex `x` divided by `|V| - 1`. -/
theorem IsVertexTransitive.meanDist_eq_sum_dist_div (hvt : G.IsVertexTransitive)
    (hcard : 2 ≤ Fintype.card V) (x : V) :
    G.meanDist = (∑ v : V, (G.dist x v : ℝ)) / ((Fintype.card V : ℝ) - 1) := by
  have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ∑ u : V, ∑ v : V, (G.dist u v : ℝ) =
      (Fintype.card V : ℝ) * ∑ v : V, (G.dist x v : ℝ) := by
    calc ∑ u : V, ∑ v : V, (G.dist u v : ℝ)
        = ∑ _u : V, ∑ v : V, (G.dist x v : ℝ) := Finset.sum_congr rfl fun u _ ↦ hvt.sum_dist_eq u x
      _ = (Fintype.card V : ℝ) * ∑ v : V, (G.dist x v : ℝ) := by simp [nsmul_eq_mul]
  rw [meanDist_eq_sum_univ_div, hsum, mul_div_mul_left _ _ hn0]

/-- In a finite vertex-transitive graph, the uniform average distance from `x` (including `x`
itself) equals `((|V| - 1) / |V|) * G.meanDist`. -/
theorem IsVertexTransitive.uniformAvgDist_eq (hvt : G.IsVertexTransitive) (x : V) :
    (Fintype.card V : ℝ)⁻¹ * ∑ v : V, (G.dist x v : ℝ) =
      ((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ) * G.meanDist := by
  rcases Nat.lt_or_ge (Fintype.card V) 2 with hlt | hcard
  · have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hsum0 : ∑ v : V, (G.dist x v : ℝ) = 0 :=
      Finset.sum_eq_zero fun v _ ↦ by obtain rfl := hsub.elim x v; simp
    rw [meanDist_of_subsingleton, hsum0, mul_zero, mul_zero]
  · rw [hvt.meanDist_eq_sum_dist_div hcard x]
    have hn1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
      linarith
    have hn0 : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp

/-- For every finite connected vertex-transitive graph and every vertex `x`,
`|V| * G.diam ≤ 2 * ∑ v, G.dist x v`. -/
theorem IsVertexTransitive.card_mul_diam_le (hvt : G.IsVertexTransitive) (hconn : G.Connected)
    (x : V) :
    (Fintype.card V : ℝ) * (G.diam : ℝ) ≤ 2 * ∑ v : V, (G.dist x v : ℝ) := by
  have : Nonempty V := ⟨x⟩
  obtain ⟨u, w, huw⟩ := G.exists_dist_eq_diam
  obtain ⟨φ, hφ⟩ := (isVertexTransitive_iff.mp hvt) u x
  set y := φ w
  have hxy : G.dist x y = G.diam := by rw [← hφ, φ.dist_eq u w, huw]
  have htri : ∀ v : V, (G.diam : ℝ) ≤ (G.dist x v : ℝ) + (G.dist y v : ℝ) := fun v ↦ by
    have hnat : G.dist x y ≤ G.dist x v + G.dist v y := hconn.dist_triangle
    rw [hxy, dist_comm (u := v) (v := y)] at hnat; exact_mod_cast hnat
  calc (Fintype.card V : ℝ) * (G.diam : ℝ) = ∑ _v : V, (G.diam : ℝ) := by simp [nsmul_eq_mul]
    _ ≤ ∑ v : V, ((G.dist x v : ℝ) + (G.dist y v : ℝ)) := Finset.sum_le_sum fun v _ ↦ htri v
    _ = (∑ v : V, (G.dist x v : ℝ)) + ∑ v : V, (G.dist y v : ℝ) := Finset.sum_add_distrib
    _ = 2 * ∑ v : V, (G.dist x v : ℝ) := by rw [hvt.sum_dist_eq y x, two_mul]

/-- For every finite connected vertex-transitive graph and every vertex `x`, the diameter is at
most twice the uniform average distance from `x` (including `x` itself). -/
theorem IsVertexTransitive.diam_le_two_mul_uniformAvgDist (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (x : V) :
    (G.diam : ℝ) ≤ 2 * ((Fintype.card V : ℝ)⁻¹ * ∑ v : V, (G.dist x v : ℝ)) := by
  have hn : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨x⟩)
  have hmul := hvt.card_mul_diam_le hconn x
  rw [← mul_assoc, mul_comm 2 _, mul_assoc, ← div_eq_inv_mul, le_div_iff₀' hn]; exact hmul

/-- Every finite connected vertex-transitive graph on at least two vertices satisfies the strict
inequality `G.diam < 2 * G.meanDist`. -/
theorem IsVertexTransitive.diam_lt_two_mul_meanDist (hvt : G.IsVertexTransitive)
    (hconn : G.Connected) (hcard : 2 ≤ Fintype.card V) :
    (G.diam : ℝ) < 2 * G.meanDist := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x⟩ := hconn.nonempty
  have hdiam_pos : (0 : ℝ) < (G.diam : ℝ) := Nat.cast_pos.mpr
    (Nat.pos_of_ne_zero (diam_ne_zero_of_ediam_ne_top (connected_iff_ediam_ne_top.mp hconn)))
  have hn1_pos : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by
    have hn : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hcard
    linarith
  have h1 : ((Fintype.card V : ℝ) - 1) * (G.diam : ℝ) < (Fintype.card V : ℝ) * (G.diam : ℝ) := by
    nlinarith only [hdiam_pos]
  have h2 := hvt.card_mul_diam_le hconn x
  rw [hvt.meanDist_eq_sum_dist_div hcard x]
  have hne : (Fintype.card V : ℝ) - 1 ≠ 0 := hn1_pos.ne'
  have h3 : ((Fintype.card V : ℝ) - 1) * (G.diam : ℝ) < ((Fintype.card V : ℝ) - 1) *
      (2 * ((∑ v : V, (G.dist x v : ℝ)) / ((Fintype.card V : ℝ) - 1))) := by
    calc ((Fintype.card V : ℝ) - 1) * (G.diam : ℝ)
        < 2 * ∑ v : V, (G.dist x v : ℝ) := lt_of_lt_of_le h1 h2
      _ = _ := by field_simp
  exact lt_of_mul_lt_mul_left h3 hn1_pos.le

end VertexTransitive

/-! ### 3. Asymptotic Tightness on Even Cycles and Hypercubes -/

section TightnessExamples

/-- Every cycle graph `cycleGraph n` is vertex-transitive. -/
theorem cycleGraph_isVertexTransitive (n : ℕ) : (cycleGraph n).IsVertexTransitive := by
  cases n with
  | zero => intro u; exact u.elim0
  | succ m => rw [cycleGraph_eq_circulantGraph m]; exact circulantGraph_isVertexTransitive {1}

private def cycleHalfDist {m : ℕ} (v : Fin m) : ℕ := min v.val (m - v.val)

private lemma cycleHalfDist_le_walk_length {m : ℕ} (hm : 2 ≤ m) {u v : Fin m}
    (w : (cycleGraph m).Walk u v) :
    cycleHalfDist v ≤ cycleHalfDist u + w.length := by
  have hstep : ∀ {x y : Fin m}, (cycleGraph m).Adj x y →
      cycleHalfDist y ≤ cycleHalfDist x + 1 := by
    intro x y hadj
    have : NeZero m := ⟨by omega⟩
    have hval : ∀ z : Fin m, (z + 1).val = if z.val + 1 < m then z.val + 1 else 0 := fun z ↦ by
      have h1 : (1 : Fin m).val = 1 := by rw [Fin.val_one' m, Nat.mod_eq_of_lt (by omega)]
      rw [Fin.val_add, h1]
      split_ifs with h
      · exact Nat.mod_eq_of_lt h
      · have : z.val + 1 = m := by omega
        simp [this]
    rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with rfl | rfl
    · dsimp only [cycleHalfDist]; rw [hval x]; split_ifs <;> omega
    · dsimp only [cycleHalfDist]; rw [hval y]; split_ifs <;> omega
  induction w with
  | nil => simp
  | @cons _ _ _ hab _ ih => rw [Walk.length_cons]; have := hstep hab; omega

private lemma exists_walk_cycleGraph_lt {m : ℕ} (hm : 2 ≤ m) :
    ∀ k (hk : k < m), ∃ w : (cycleGraph m).Walk ⟨0, by omega⟩ ⟨k, hk⟩, w.length = k
  | 0, _ => ⟨.nil, rfl⟩
  | k + 1, hk => by
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_lt hm k (by omega)
    have hadj : (cycleGraph m).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    exact ⟨w'.concat hadj, by simp [hw']⟩

private lemma exists_walk_cycleGraph_to_zero {m : ℕ} (hm : 2 ≤ m) :
    ∀ d (u : Fin m), 1 ≤ d → u.val + d = m →
      ∃ w : (cycleGraph m).Walk u ⟨0, by omega⟩, w.length = d
  | 0, _, h1, _ => by omega
  | 1, u, _, hu => by
    obtain ⟨r, rfl⟩ : ∃ r, m = r + 2 := ⟨m - 2, by omega⟩
    have hadj : (cycleGraph (r + 2)).Adj u ⟨0, by omega⟩ := by
      rw [cycleGraph_adj]; right; ext
      change ((0 : Fin (r + 2)) - u).val = (1 : Fin (r + 2)).val
      rw [zero_sub, Fin.val_neg]
      have hne : u ≠ 0 := fun h ↦ by
        have hval := congrArg Fin.val h; simp only [Fin.val_zero] at hval; omega
      simp [hne]; omega
    exact ⟨.cons hadj .nil, rfl⟩
  | d + 2, u, _, hu => by
    have hadj : (cycleGraph m).Adj u ⟨u.val + 1, by omega⟩ :=
      pathGraph_le_cycleGraph (pathGraph_adj.mpr (Or.inl rfl))
    obtain ⟨w', hw'⟩ := exists_walk_cycleGraph_to_zero hm (d + 1) ⟨u.val + 1, by omega⟩
      (by omega) (by dsimp only; omega)
    exact ⟨.cons hadj w', by simp [hw']⟩

private lemma dist_cycleGraph_zero {m : ℕ} (hm : 2 ≤ m) (v : Fin m) :
    (cycleGraph m).dist ⟨0, by omega⟩ v = min v.val (m - v.val) := by
  have hle1 : (cycleGraph m).dist ⟨0, by omega⟩ v ≤ v.val := by
    obtain ⟨w, hw⟩ := exists_walk_cycleGraph_lt hm v.val v.isLt
    exact (dist_le w).trans_eq hw
  have hle2 : (cycleGraph m).dist ⟨0, by omega⟩ v ≤ m - v.val := by
    rcases Nat.eq_zero_or_pos v.val with hv0 | hvpos
    · have hv_eq : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv_eq, dist_self]; omega
    · obtain ⟨w, hw⟩ := exists_walk_cycleGraph_to_zero hm (m - v.val) v (by omega) (by omega)
      rw [dist_comm]
      exact (dist_le w).trans_eq hw
  have hge : min v.val (m - v.val) ≤ (cycleGraph m).dist ⟨0, by omega⟩ v := by
    have hconn : (cycleGraph m).Connected := by
      obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
      rw [hr]; exact connected_cycleGraph_add_one
    obtain ⟨w, hw⟩ := hconn.exists_walk_length_eq_dist ⟨0, by omega⟩ v
    have hwalk := cycleHalfDist_le_walk_length hm w
    have h0' : cycleHalfDist (⟨0, by omega⟩ : Fin m) = 0 := by simp [cycleHalfDist]
    rw [h0', zero_add, hw] at hwalk; exact hwalk
  omega

/-- The diameter of the even cycle `cycleGraph (2 * n)` (`1 ≤ n`) is `n`. -/
theorem diam_cycleGraph_two_mul {n : ℕ} (hn : 1 ≤ n) : (cycleGraph (2 * n)).diam = n := by
  have hm : 2 ≤ 2 * n := by omega
  have hconn : (cycleGraph (2 * n)).Connected := by
    obtain ⟨r, hr⟩ : ∃ r, 2 * n = r + 1 := ⟨2 * n - 1, by omega⟩
    rw [hr]; exact connected_cycleGraph_add_one
  have : Nonempty (Fin (2 * n)) := hconn.nonempty
  have hed : (cycleGraph (2 * n)).ediam ≤ (n : ENat) := by
    rw [ediam_le_iff]; intro u v
    obtain ⟨φ, hφ⟩ :=
      (isVertexTransitive_iff.mp (cycleGraph_isVertexTransitive (2 * n))) u ⟨0, by omega⟩
    have hbound : (cycleGraph (2 * n)).dist u v ≤ n := by
      rw [← φ.dist_eq u v, hφ, dist_cycleGraph_zero hm]; omega
    rw [← (hconn u v).coe_dist_eq_edist]; exact_mod_cast hbound
  have hne : (cycleGraph (2 * n)).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hle : (cycleGraph (2 * n)).diam ≤ n := by
    rw [← ENat.natCast_toNat hne] at hed; exact_mod_cast hed
  have hge : n ≤ (cycleGraph (2 * n)).diam := by
    have hdist : (cycleGraph (2 * n)).dist ⟨0, by omega⟩ ⟨n, by omega⟩ = n := by
      rw [dist_cycleGraph_zero hm]; dsimp only; omega
    calc n = (cycleGraph (2 * n)).dist ⟨0, by omega⟩ ⟨n, by omega⟩ := hdist.symm
      _ ≤ (cycleGraph (2 * n)).diam := dist_le_diam hne
  exact le_antisymm hle hge

private lemma sum_range_min_two_mul (n : ℕ) :
    ∑ k ∈ Finset.range (2 * n), min k (2 * n - k) = n ^ 2 := by
  rw [two_mul, Finset.sum_range_add]
  have h1 : ∑ k ∈ Finset.range n, min k (n + n - k) = ∑ k ∈ Finset.range n, k :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; omega
  have h2 : ∑ k ∈ Finset.range n, min (n + k) (n + n - (n + k)) = ∑ k ∈ Finset.range n, (n - k) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; omega
  have h3 : ∑ k ∈ Finset.range n, (n - k) = ∑ k ∈ Finset.range n, (k + 1) := by
    rw [← Finset.sum_range_reflect (fun k ↦ k + 1) n]
    exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_range] at hk; omega
  rw [h1, h2, h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  have hid := Finset.sum_range_id_mul_two n
  cases n with
  | zero => simp
  | succ m =>
    have hmul : (∑ i ∈ Finset.range (m + 1), i) * 2 = (m + 1) * m := by simpa using hid
    zify at hmul ⊢
    have hsq : ((m : ℤ) + 1) * (m : ℤ) + ((m : ℤ) + 1) = ((m : ℤ) + 1) ^ 2 := by ring
    linarith

/-- The mean distance of the even cycle `cycleGraph (2 * n)` (`1 ≤ n`) equals
`(n : ℝ) ^ 2 / (2 * n - 1)`. -/
theorem meanDist_cycleGraph_two_mul {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (2 * n)).meanDist = (n : ℝ) ^ 2 / (2 * n - 1) := by
  have hm : 2 ≤ 2 * n := by omega
  have hcard : 2 ≤ Fintype.card (Fin (2 * n)) := by simpa using hm
  let z : Fin (2 * n) := ⟨0, by omega⟩
  rw [(cycleGraph_isVertexTransitive (2 * n)).meanDist_eq_sum_dist_div hcard z]
  have hsum_nat : ∑ v : Fin (2 * n), (cycleGraph (2 * n)).dist z v = n ^ 2 := by
    calc ∑ v : Fin (2 * n), (cycleGraph (2 * n)).dist z v
        = ∑ v : Fin (2 * n), min v.val (2 * n - v.val) :=
          Finset.sum_congr rfl fun v _ ↦ dist_cycleGraph_zero hm v
      _ = ∑ k ∈ Finset.range (2 * n), min k (2 * n - k) :=
          Fin.sum_univ_eq_sum_range (fun k ↦ min k (2 * n - k)) (2 * n)
      _ = n ^ 2 := sum_range_min_two_mul n
  have hsum : ∑ v : Fin (2 * n), ((cycleGraph (2 * n)).dist z v : ℝ) = (n : ℝ) ^ 2 := by
    exact_mod_cast hsum_nat
  rw [hsum, Fintype.card_fin]; push_cast; ring

/-- Every binary hypercube graph `hypercubeGraph n` is vertex-transitive. -/
theorem hypercubeGraph_isVertexTransitive (n : ℕ) : (hypercubeGraph n).IsVertexTransitive := by
  intro x y
  let mask : Fin n → Bool := fun i ↦ xor (x i) (y i)
  refine ⟨{
    toFun := fun z i ↦ xor (z i) (mask i), invFun := fun z i ↦ xor (z i) (mask i)
    left_inv := fun z ↦ funext fun i ↦ by simp
    right_inv := fun z ↦ funext fun i ↦ by simp
    map_rel_iff' := fun {a b} ↦ by
      have hxor : ∀ (u v m : Bool), xor u m = xor v m ↔ u = v := by decide
      simp only [Equiv.coe_fn_mk, hypercubeGraph_adj, ne_eq]
      exact ⟨fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne ((hxor _ _ _).mpr h), fun j hj ↦
        (hxor _ _ _).mp (heq j hj)⟩, fun ⟨i, hne, heq⟩ ↦ ⟨i, fun h ↦ hne ((hxor _ _ _).mp h),
        fun j hj ↦ (hxor _ _ _).mpr (heq j hj)⟩⟩ }, ?_⟩
  funext i; dsimp [mask]; cases x i <;> cases y i <;> rfl

/-- The mean distance of the $n$-dimensional binary hypercube `hypercubeGraph n` (`1 ≤ n`) equals
`(n : ℝ) * 2 ^ (n - 1) / (2 ^ n - 1)`. -/
theorem meanDist_hypercubeGraph {n : ℕ} (hn : 1 ≤ n) :
    (hypercubeGraph n).meanDist = (n : ℝ) * 2 ^ (n - 1) / (2 ^ n - 1) := by
  have hcard_eq : Fintype.card (Fin n → Bool) = 2 ^ n := by simp
  have hcard : 2 ≤ Fintype.card (Fin n → Bool) := by
    rw [hcard_eq]; exact le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  let x₀ : Fin n → Bool := fun _ ↦ false
  rw [(hypercubeGraph_isVertexTransitive n).meanDist_eq_sum_dist_div hcard x₀]
  let flip : (Fin n → Bool) ≃ (Fin n → Bool) :=
    ⟨fun y i ↦ !y i, fun y i ↦ !y i, fun y ↦ funext fun i ↦ Bool.not_not _,
      fun y ↦ funext fun i ↦ Bool.not_not _⟩
  have hsum_flip : ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ (flip y) =
      ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ y := Fintype.sum_equiv flip _ _ fun _ ↦ rfl
  have hpair : ∀ y : Fin n → Bool,
      (hypercubeGraph n).dist x₀ y + (hypercubeGraph n).dist x₀ (flip y) = n := fun y ↦ by
    rw [dist_hypercubeGraph, dist_hypercubeGraph]
    have h := hammingDist_add_hammingDist_not y x₀
    rwa [hammingDist_comm y x₀, hammingDist_comm (fun i ↦ !y i) x₀, Fintype.card_fin] at h
  have htwo : 2 * ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ y = n * 2 ^ n := by
    calc 2 * ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ y
        = ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ y +
            ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ (flip y) := by
          conv_lhs => rw [two_mul]; rhs; rw [← hsum_flip]
      _ = ∑ y : Fin n → Bool, ((hypercubeGraph n).dist x₀ y +
            (hypercubeGraph n).dist x₀ (flip y)) := Finset.sum_add_distrib.symm
      _ = ∑ _y : Fin n → Bool, n := Finset.sum_congr rfl fun y _ ↦ hpair y
      _ = n * 2 ^ n := by simp [hcard_eq, mul_comm]
  have hpow_split : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn]; rw [pow_succ']
  have hsum_nat : ∑ y : Fin n → Bool, (hypercubeGraph n).dist x₀ y = n * 2 ^ (n - 1) := by
    rw [hpow_split, mul_left_comm] at htwo; exact Nat.mul_left_cancel (by decide : 0 < 2) htwo
  have hsum : ∑ y : Fin n → Bool, ((hypercubeGraph n).dist x₀ y : ℝ) =
      (n : ℝ) * (2 : ℝ) ^ (n - 1) := by exact_mod_cast hsum_nat
  rw [hsum, hcard_eq]; push_cast; ring

end TightnessExamples

/-! ### 4. Clique-Path Separation Construction -/

section CliquePathGap

/-- The *clique-path graph* on `Fin k ⊕ Fin l`, consisting of the complete graph `⊤` on `Fin k`,
the path graph `pathGraph l` on `Fin l`, and (when `k ≥ 1` and `l ≥ 1`) a single bridge edge
joining `.inl ⟨0, _⟩` to `.inr ⟨0, _⟩`. -/
def cliquePathGraph (k l : ℕ) : SimpleGraph (Fin k ⊕ Fin l) where
  Adj u v :=
    match u, v with
    | .inl a, .inl b => a ≠ b
    | .inr i, .inr j => (pathGraph l).Adj i j
    | .inl a, .inr i => a.val = 0 ∧ i.val = 0
    | .inr i, .inl a => i.val = 0 ∧ a.val = 0
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> simp_all [Ne.symm, adj_comm]⟩
  loopless := ⟨fun u h ↦ by cases u with | inl a => exact h rfl | inr i => exact ne_of_adj _ h rfl⟩

/-- Definitional expansion of `SimpleGraph.cliquePathGraph`. -/
theorem cliquePathGraph_def (k l : ℕ) :
    cliquePathGraph k l =
      { Adj := fun u v ↦
          match u, v with
          | .inl a, .inl b => a ≠ b
          | .inr i, .inr j => (pathGraph l).Adj i j
          | .inl a, .inr i => a.val = 0 ∧ i.val = 0
          | .inr i, .inl a => i.val = 0 ∧ a.val = 0
        symm := (cliquePathGraph k l).symm
        loopless := (cliquePathGraph k l).loopless } := rfl

@[simp, grind =] theorem cliquePathGraph_adj_inl_inl {k l : ℕ} (a b : Fin k) :
    (cliquePathGraph k l).Adj (.inl a) (.inl b) ↔ a ≠ b := Iff.rfl

@[simp, grind =] theorem cliquePathGraph_adj_inr_inr {k l : ℕ} (i j : Fin l) :
    (cliquePathGraph k l).Adj (.inr i) (.inr j) ↔ (pathGraph l).Adj i j := Iff.rfl

@[simp, grind =] theorem cliquePathGraph_adj_inl_inr {k l : ℕ} (a : Fin k) (i : Fin l) :
    (cliquePathGraph k l).Adj (.inl a) (.inr i) ↔ a.val = 0 ∧ i.val = 0 := Iff.rfl

@[simp, grind =] theorem cliquePathGraph_adj_inr_inl {k l : ℕ} (i : Fin l) (a : Fin k) :
    (cliquePathGraph k l).Adj (.inr i) (.inl a) ↔ i.val = 0 ∧ a.val = 0 := Iff.rfl

/-- Decidable adjacency instance for `SimpleGraph.cliquePathGraph`. -/
instance instDecidableRelCliquePathGraphAdj (k l : ℕ) :
    DecidableRel (cliquePathGraph k l).Adj
  | .inl a, .inl b => inferInstanceAs (Decidable (a ≠ b))
  | .inr i, .inr j => inferInstanceAs (Decidable ((pathGraph l).Adj i j))
  | .inl a, .inr i => inferInstanceAs (Decidable (a.val = 0 ∧ i.val = 0))
  | .inr i, .inl a => inferInstanceAs (Decidable (i.val = 0 ∧ a.val = 0))

private def cliquePathInrHom (k l : ℕ) : pathGraph l →g cliquePathGraph k l := ⟨Sum.inr, id⟩

/-- Whenever `1 ≤ k` and `1 ≤ l`, `cliquePathGraph k l` is connected. -/
theorem connected_cliquePathGraph {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (cliquePathGraph k l).Connected := by
  let a₀ : Fin k := ⟨0, hk⟩; let i₀ : Fin l := ⟨0, hl⟩
  have hto : ∀ u : Fin k ⊕ Fin l, (cliquePathGraph k l).Reachable u (.inr i₀) := fun u ↦ by
    have hbridge : (cliquePathGraph k l).Adj (.inl a₀) (.inr i₀) := by simp [a₀, i₀]
    cases u with
    | inl a =>
      by_cases ha : a = a₀
      · subst ha; exact hbridge.reachable
      · exact (Adj.reachable (show (cliquePathGraph k l).Adj (.inl a) (.inl a₀) from ha)).trans
          hbridge.reachable
    | inr i => exact (preconnected_pathGraph l i i₀).map (cliquePathInrHom k l)
  exact connected_iff _ |>.mpr ⟨fun u v ↦ (hto u).trans (hto v).symm, ⟨.inl a₀⟩⟩

private def cliquePathPotential (k l : ℕ) : Fin k ⊕ Fin l → ℤ
  | .inl a => if a.val = 0 then -1 else -2
  | .inr i => (i.val : ℤ)

private lemma cliquePathPotential_le_walk_length {k l : ℕ} {u v : Fin k ⊕ Fin l}
    (w : (cliquePathGraph k l).Walk u v) :
    Int.natAbs (cliquePathPotential k l u - cliquePathPotential k l v) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    rw [Walk.length_cons]
    have hstep : Int.natAbs (cliquePathPotential k l x - cliquePathPotential k l y) ≤ 1 := by
      cases x <;> cases y
      · dsimp [cliquePathPotential]; split_ifs <;> omega
      · obtain ⟨hx, hy⟩ := (cliquePathGraph_adj_inl_inr _ _).mp hxy
        simp [cliquePathPotential, hx, hy]
      · obtain ⟨hx, hy⟩ := (cliquePathGraph_adj_inr_inl _ _).mp hxy
        simp [cliquePathPotential, hx, hy]
      · have hp := pathGraph_adj.mp ((cliquePathGraph_adj_inr_inr _ _).mp hxy)
        dsimp [cliquePathPotential]; omega
    omega

private lemma exists_walk_pathGraph_le {l : ℕ} :
    ∀ d (i j : Fin l), i.val + d = j.val → ∃ w : (pathGraph l).Walk i j, w.length = d
  | 0, i, j, hij => by obtain rfl : i = j := Fin.ext (by omega); exact ⟨.nil, rfl⟩
  | d + 1, i, j, hij => by
    let i' : Fin l := ⟨i.val + 1, by omega⟩
    obtain ⟨w', hw'⟩ := exists_walk_pathGraph_le d i' j (by dsimp [i']; omega)
    exact ⟨.cons (pathGraph_adj.mpr (Or.inl rfl)) w', by simp [hw']⟩

/-- Distance between two clique vertices in `cliquePathGraph k l`. -/
theorem dist_cliquePathGraph_inl_inl {k l : ℕ} (a b : Fin k) :
    (cliquePathGraph k l).dist (.inl a) (.inl b) = if a = b then 0 else 1 := by
  split_ifs with hab
  · subst hab; simp
  · exact dist_eq_one_iff_adj.mpr hab

/-- Distance from a clique vertex `.inl a` to a path vertex `.inr i` in `cliquePathGraph k l`. -/
theorem dist_cliquePathGraph_inl_inr {k l : ℕ} (a : Fin k) (i : Fin l) :
    (cliquePathGraph k l).dist (.inl a) (.inr i) = (if a.val = 0 then 1 else 2) + i.val := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) a.isLt)
  have hl : 1 ≤ l := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hge : (if a.val = 0 then 1 else 2) + i.val ≤
      (cliquePathGraph k l).dist (.inl a) (.inr i) := by
    obtain ⟨w, hw⟩ := (connected_cliquePathGraph hk hl).exists_walk_length_eq_dist (.inl a) (.inr i)
    have hpot := cliquePathPotential_le_walk_length w
    rw [hw] at hpot; dsimp only [cliquePathPotential] at hpot; split_ifs at hpot ⊢ <;> omega
  have hle : (cliquePathGraph k l).dist (.inl a) (.inr i) ≤
      (if a.val = 0 then 1 else 2) + i.val := by
    let a₀ : Fin k := ⟨0, hk⟩; let i₀ : Fin l := ⟨0, hl⟩
    obtain ⟨wp, hwp⟩ := exists_walk_pathGraph_le i.val i₀ i (by simp [i₀])
    have hbridge : (cliquePathGraph k l).Adj (.inl a₀) (.inr i₀) := by simp [a₀, i₀]
    let w₀ : (cliquePathGraph k l).Walk (.inl a₀) (.inr i) :=
      .cons hbridge ((wp.map (cliquePathInrHom k l)).copy rfl rfl)
    have hw₀ : w₀.length = 1 + i.val := by
      calc w₀.length = (wp.map (cliquePathInrHom k l)).length + 1 := rfl
        _ = wp.length + 1 := by rw [Walk.length_map]
        _ = 1 + i.val := by rw [hwp, Nat.add_comm]
    split_ifs with ha0
    · obtain rfl : a = a₀ := Fin.ext ha0; exact (dist_le w₀).trans_eq hw₀
    · have hadj : (cliquePathGraph k l).Adj (.inl a) (.inl a₀) := fun h ↦ ha0 (congrArg Fin.val h)
      exact (dist_le (Walk.cons hadj w₀)).trans_eq (by rw [Walk.length_cons, hw₀]; omega)
  exact le_antisymm hle hge

/-- Distance from a path vertex `.inr i` to a clique vertex `.inl a` in `cliquePathGraph k l`. -/
theorem dist_cliquePathGraph_inr_inl {k l : ℕ} (i : Fin l) (a : Fin k) :
    (cliquePathGraph k l).dist (.inr i) (.inl a) = (if a.val = 0 then 1 else 2) + i.val := by
  rw [dist_comm, dist_cliquePathGraph_inl_inr]

/-- Distance between two path vertices in `cliquePathGraph k l`. -/
theorem dist_cliquePathGraph_inr_inr {k l : ℕ} (i j : Fin l) :
    (cliquePathGraph k l).dist (.inr i) (.inr j) = Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
  have hle : (cliquePathGraph k l).dist (.inr i) (.inr j) ≤
      Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) := by
    rcases le_total i.val j.val with hij | hji
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_le (j.val - i.val) i j (by omega)
      exact (dist_le (w.map (cliquePathInrHom k l))).trans_eq (by simp [hw]; omega)
    · obtain ⟨w, hw⟩ := exists_walk_pathGraph_le (i.val - j.val) j i (by omega)
      exact (dist_le (w.reverse.map (cliquePathInrHom k l))).trans_eq (by simp [hw]; omega)
  have hge : Int.natAbs ((i.val : ℤ) - (j.val : ℤ)) ≤
      (cliquePathGraph k l).dist (.inr i) (.inr j) := by
    have hreach : (cliquePathGraph k l).Reachable (.inr i) (.inr j) :=
      (preconnected_pathGraph l i j).map (cliquePathInrHom k l)
    obtain ⟨w, hw⟩ := hreach.exists_walk_length_eq_dist
    simpa [cliquePathPotential, hw] using cliquePathPotential_le_walk_length w
  exact le_antisymm hle hge

/-- For `2 ≤ k` and `1 ≤ l`, the diameter of `cliquePathGraph k l` equals `l + 1`. -/
theorem diam_cliquePathGraph {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) :
    (cliquePathGraph k l).diam = l + 1 := by
  have hconn := connected_cliquePathGraph (by omega : 1 ≤ k) hl
  have : Nonempty (Fin k ⊕ Fin l) := hconn.nonempty
  have hne : (cliquePathGraph k l).ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hconn
  have hed : (cliquePathGraph k l).ediam ≤ ((l + 1 : ℕ) : ENat) := by
    rw [ediam_le_iff]; intro u v
    have hdist : (cliquePathGraph k l).dist u v ≤ l + 1 := by
      cases u <;> cases v
      · rw [dist_cliquePathGraph_inl_inl]; split_ifs <;> omega
      · rw [dist_cliquePathGraph_inl_inr]; split_ifs <;> omega
      · rw [dist_cliquePathGraph_inr_inl]; split_ifs <;> omega
      · rw [dist_cliquePathGraph_inr_inr]; omega
    rw [← (hconn u v).coe_dist_eq_edist]; exact_mod_cast hdist
  have hle : (cliquePathGraph k l).diam ≤ l + 1 := by
    rw [← ENat.natCast_toNat hne] at hed; exact_mod_cast hed
  have hge : l + 1 ≤ (cliquePathGraph k l).diam := by
    have hdist : (cliquePathGraph k l).dist (.inl ⟨1, by omega⟩) (.inr ⟨l - 1, by omega⟩) =
        l + 1 := by rw [dist_cliquePathGraph_inl_inr]; dsimp only; norm_num; omega
    calc l + 1 = (cliquePathGraph k l).dist (.inl ⟨1, by omega⟩) (.inr ⟨l - 1, by omega⟩) :=
          hdist.symm
      _ ≤ (cliquePathGraph k l).diam := dist_le_diam hne
  exact le_antisymm hle hge

private lemma sum_fin_add_two_mul_two (l : ℕ) :
    2 * ∑ i : Fin l, (i.val + 2) = l * (l + 3) := by
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ i + 2) l]
  induction l with | zero => simp | succ m ih => rw [Finset.sum_range_succ]; linarith

/-- Explicit upper bound on the mean distance of `cliquePathGraph k l` for `1 ≤ k`, `1 ≤ l`. -/
theorem meanDist_cliquePathGraph_le {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (cliquePathGraph k l).meanDist ≤
      ((k : ℝ) * ((k : ℝ) - 1) + (k : ℝ) * (l : ℝ) * ((l : ℝ) + 3) +
          (l : ℝ) ^ 2 * ((l : ℝ) - 1)) /
        (((k + l : ℕ) : ℝ) * (((k + l : ℕ) : ℝ) - 1)) := by
  rw [meanDist_eq_sum_univ_div, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
  refine div_le_div_of_nonneg_right ?_ (card_mul_card_sub_one_nonneg (k + l))
  have hsplit : ∑ u : Fin k ⊕ Fin l, ∑ v : Fin k ⊕ Fin l, ((cliquePathGraph k l).dist u v : ℝ) =
      (∑ a : Fin k, ∑ b : Fin k, ((cliquePathGraph k l).dist (.inl a) (.inl b) : ℝ)) +
      (∑ a : Fin k, ∑ i : Fin l, ((cliquePathGraph k l).dist (.inl a) (.inr i) : ℝ)) +
      (∑ i : Fin l, ∑ a : Fin k, ((cliquePathGraph k l).dist (.inr i) (.inl a) : ℝ)) +
      (∑ i : Fin l, ∑ j : Fin l, ((cliquePathGraph k l).dist (.inr i) (.inr j) : ℝ)) := by
    simp only [Fintype.sum_sum_type, Finset.sum_add_distrib]; ring
  have hkk : ∑ a : Fin k, ∑ b : Fin k, ((cliquePathGraph k l).dist (.inl a) (.inl b) : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) := by
    have hterm : ∀ a : Fin k, ∑ b : Fin k, (cliquePathGraph k l).dist (.inl a) (.inl b) ≤
        k - 1 := fun a ↦ by
      rw [Finset.sum_congr rfl fun b _ ↦ dist_cliquePathGraph_inl_inl a b,
        ← Finset.add_sum_erase Finset.univ (fun b ↦ if a = b then 0 else 1) (Finset.mem_univ a)]
      simp only [↓reduceIte, zero_add]
      have heq : ∑ b ∈ Finset.univ.erase a, (if a = b then 0 else 1) =
          ∑ _b ∈ Finset.univ.erase a, 1 :=
        Finset.sum_congr rfl fun b hb ↦ by simp [(Finset.mem_erase.mp hb).1.symm]
      rw [heq]; simp [Finset.card_erase_of_mem (Finset.mem_univ a)]
    have hcast : ∑ a : Fin k, ∑ b : Fin k, ((cliquePathGraph k l).dist (.inl a) (.inl b) : ℝ) ≤
        ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.sum_le_sum fun a _ ↦ hterm a).trans (by simp [smul_eq_mul])
    rwa [Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one] at hcast
  have hkl : ∑ a : Fin k, ∑ i : Fin l, ((cliquePathGraph k l).dist (.inl a) (.inr i) : ℝ) +
      ∑ i : Fin l, ∑ a : Fin k, ((cliquePathGraph k l).dist (.inr i) (.inl a) : ℝ) ≤
        (k : ℝ) * (l : ℝ) * ((l : ℝ) + 3) := by
    have hcomm : ∑ i : Fin l, ∑ a : Fin k, ((cliquePathGraph k l).dist (.inr i) (.inl a) : ℝ) =
        ∑ a : Fin k, ∑ i : Fin l, ((cliquePathGraph k l).dist (.inl a) (.inr i) : ℝ) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [dist_comm]
    rw [hcomm, ← two_mul]
    have hnat : 2 * ∑ a : Fin k, ∑ i : Fin l, (cliquePathGraph k l).dist (.inl a) (.inr i) ≤
        k * (l * (l + 3)) := by
      calc 2 * ∑ a : Fin k, ∑ i : Fin l, (cliquePathGraph k l).dist (.inl a) (.inr i)
          ≤ 2 * ∑ _a : Fin k, ∑ i : Fin l, (i.val + 2) := Nat.mul_le_mul_left 2
            (Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun i _ ↦ by
              rw [dist_cliquePathGraph_inl_inr]; split_ifs <;> omega)
        _ = k * (2 * ∑ i : Fin l, (i.val + 2)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_left_comm]
        _ = k * (l * (l + 3)) := by rw [sum_fin_add_two_mul_two l]
    have hcast : 2 * ∑ a : Fin k, ∑ i : Fin l, ((cliquePathGraph k l).dist (.inl a) (.inr i) : ℝ) ≤
        ((k * (l * (l + 3)) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  have hll : ∑ i : Fin l, ∑ j : Fin l, ((cliquePathGraph k l).dist (.inr i) (.inr j) : ℝ) ≤
      (l : ℝ) ^ 2 * ((l : ℝ) - 1) := by
    have hnat : ∑ i : Fin l, ∑ j : Fin l, (cliquePathGraph k l).dist (.inr i) (.inr j) ≤
        l * l * (l - 1) := by
      calc ∑ i : Fin l, ∑ j : Fin l, (cliquePathGraph k l).dist (.inr i) (.inr j)
          ≤ ∑ _i : Fin l, ∑ _j : Fin l, (l - 1) := Finset.sum_le_sum fun i _ ↦
            Finset.sum_le_sum fun j _ ↦ by
              rw [dist_cliquePathGraph_inr_inr]; have := i.isLt; have := j.isLt; omega
        _ = l * l * (l - 1) := by simp [mul_assoc]
    have hcast : ∑ i : Fin l, ∑ j : Fin l, ((cliquePathGraph k l).dist (.inr i) (.inr j) : ℝ) ≤
        ((l * l * (l - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hl, Nat.cast_one] at hcast; linarith
  linarith

/-- For sufficiently large `n`, there exists a connected simple graph on `Fin n` whose diameter to
mean-distance ratio is at least `c * Real.sqrt n` for an absolute constant `c > 0`. -/
theorem exists_simpleGraph_card_diam_div_meanDist_ge :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∃ G : SimpleGraph (Fin n),
      G.Connected ∧ c * Real.sqrt (n : ℝ) ≤ (G.diam : ℝ) / G.meanDist := by
  refine ⟨1 / 8, by norm_num, 9, fun n hn ↦ ?_⟩
  set l : ℕ := Nat.sqrt n
  set k : ℕ := n - l
  have hl_ge : 3 ≤ l := Nat.le_sqrt.mpr (by omega)
  have hl_sq : l ^ 2 ≤ n := by simpa [sq] using Nat.sqrt_le n
  have hn_lt : n < (l + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt n
  have hl_add : l + 2 ≤ n := by nlinarith only [hl_ge, hl_sq]
  have hk_ge : 2 ≤ k := by dsimp [k]; omega
  have hkl : k + l = n := by dsimp [k]; omega
  let e : Fin k ⊕ Fin l ≃ Fin n := finSumFinEquiv.trans (finCongr hkl)
  let G : SimpleGraph (Fin n) := (cliquePathGraph k l).comap e.symm
  let φ : cliquePathGraph k l ≃g G := { toEquiv := e, map_rel_iff' := by simp [G] }
  have hconn : G.Connected := φ.connected_iff.mp (connected_cliquePathGraph (by omega) (by omega))
  have hdiam : G.diam = l + 1 := by rw [φ.diam_eq, diam_cliquePathGraph hk_ge (by omega)]
  have hmean_pos : 0 < G.meanDist := hconn.meanDist_pos (by simp; omega)
  have hmean_le : G.meanDist ≤ 8 := by
    rw [φ.symm.meanDist_eq]
    have hle := meanDist_cliquePathGraph_le (by omega : 1 ≤ k) (by omega : 1 ≤ l)
    have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg _
    have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hk_le_n : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n l
    have hl_le_nr : (l : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show l ≤ n by omega)
    have hl_sq_r : (l : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hl_sq
    have hl_r : (3 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_ge
    have hn_r : (9 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    rw [show (((k + l : ℕ) : ℝ)) = (n : ℝ) by exact_mod_cast hkl] at hle
    have hnum1 : (k : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      calc (k : ℝ) * ((k : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) := by gcongr <;> linarith
        _ = (n : ℝ) ^ 2 := (sq _).symm
    have hnum2 : (k : ℝ) * (l : ℝ) * ((l : ℝ) + 3) ≤ 2 * (n : ℝ) ^ 2 := by
      calc (k : ℝ) * (l : ℝ) * ((l : ℝ) + 3) ≤ (n : ℝ) * (l : ℝ) * (2 * (l : ℝ)) := by
            gcongr; linarith
        _ = 2 * (n : ℝ) * (l : ℝ) ^ 2 := by ring
        _ ≤ 2 * (n : ℝ) * (n : ℝ) := by gcongr
        _ = 2 * (n : ℝ) ^ 2 := by ring
    have hnum3 : (l : ℝ) ^ 2 * ((l : ℝ) - 1) ≤ (n : ℝ) ^ 2 := by
      calc (l : ℝ) ^ 2 * ((l : ℝ) - 1) ≤ (n : ℝ) * (n : ℝ) := by gcongr <;> linarith
        _ = (n : ℝ) ^ 2 := (sq _).symm
    have hden_pos : (0 : ℝ) < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith only [hn_r]
    have hden_ge : (1 / 2 : ℝ) * (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith only [hn_r]
    exact hle.trans ((div_le_iff₀ hden_pos).mpr (by linarith))
  have hsqrt_le : Real.sqrt (n : ℝ) ≤ (G.diam : ℝ) := by
    rw [hdiam]
    have hsq := Real.sqrt_le_sqrt (show (n : ℝ) ≤ ((l : ℝ) + 1) ^ 2 by exact_mod_cast hn_lt.le)
    rw [Real.sqrt_sq (by positivity)] at hsq; push_cast; exact hsq
  refine ⟨G, hconn, ?_⟩
  rw [le_div_iff₀ hmean_pos]
  calc (1 / 8 : ℝ) * Real.sqrt (n : ℝ) * G.meanDist ≤ (1 / 8 : ℝ) * (G.diam : ℝ) * 8 := by gcongr
    _ = (G.diam : ℝ) := by ring

end CliquePathGap

/-! ### 5. Concrete `[Nontrivial]` Positive and Sharpness Witnesses -/

section Witnesses

/-- Concrete evaluation on `cycleGraph 4`: `meanDist = 4 / 3`. -/
theorem meanDist_cycleGraph_four : (cycleGraph 4).meanDist = 4 / 3 := by
  have h := meanDist_cycleGraph_two_mul (n := 2) (by decide)
  norm_num at h ⊢; exact h

/-- Positive `[Nontrivial]` witness for `IsVertexTransitive.diam_lt_two_mul_meanDist`:
`cycleGraph 4` is connected and vertex-transitive with `diam = 2 < 8 / 3 = 2 * meanDist`. -/
theorem diam_lt_two_mul_meanDist_cycleGraph_four :
    (cycleGraph 4).Connected ∧ (cycleGraph 4).IsVertexTransitive ∧
      (cycleGraph 4).diam = 2 ∧ ((cycleGraph 4).diam : ℝ) < 2 * (cycleGraph 4).meanDist := by
  refine ⟨connected_cycleGraph_add_one (n := 3), cycleGraph_four_isVertexTransitive,
    diam_cycleGraph_two_mul (n := 2) (by decide), ?_⟩
  rw [diam_cycleGraph_two_mul (n := 2) (by decide), meanDist_cycleGraph_four]; norm_num

/-- Sharpness witness for connectedness in `IsVertexTransitive.diam_lt_two_mul_meanDist`:
`(⊥ : SimpleGraph (Fin 2))` is vertex-transitive on `2` vertices, yet violates connectedness and
satisfies `diam = 0 = 2 * meanDist`. -/
theorem not_connected_bot_fin_two_diam_eq_two_mul_meanDist :
    ¬ (⊥ : SimpleGraph (Fin 2)).Connected ∧ (⊥ : SimpleGraph (Fin 2)).IsVertexTransitive ∧
      ((⊥ : SimpleGraph (Fin 2)).diam : ℝ) = 2 * (⊥ : SimpleGraph (Fin 2)).meanDist := by
  refine ⟨not_connected_bot, fun u v ↦ ⟨⟨Equiv.swap u v, by simp⟩, Equiv.swap_apply_left u v⟩, ?_⟩
  simp

/-- Sharpness witness for vertex-transitivity in `IsVertexTransitive.diam_lt_two_mul_meanDist`:
`cliquePathGraph 10 3` is connected on `13` vertices, yet violates vertex-transitivity and has
`2 * meanDist < diam`. -/
theorem not_isVertexTransitive_cliquePathGraph_ten_three_witness :
    (cliquePathGraph 10 3).Connected ∧ ¬ (cliquePathGraph 10 3).IsVertexTransitive ∧
      2 * (cliquePathGraph 10 3).meanDist < ((cliquePathGraph 10 3).diam : ℝ) := by
  have hconn := connected_cliquePathGraph (k := 10) (l := 3) (by decide) (by decide)
  have hdiam : (cliquePathGraph 10 3).diam = 4 := diam_cliquePathGraph (by decide) (by decide)
  have hle := meanDist_cliquePathGraph_le (k := 10) (l := 3) (by decide) (by decide)
  norm_num at hle
  have hlt : 2 * (cliquePathGraph 10 3).meanDist < ((cliquePathGraph 10 3).diam : ℝ) := by
    rw [hdiam]; norm_num; linarith
  exact ⟨hconn, fun hvt ↦ by linarith [hvt.diam_lt_two_mul_meanDist hconn (by simp)], hlt⟩

end Witnesses

end SimpleGraph
