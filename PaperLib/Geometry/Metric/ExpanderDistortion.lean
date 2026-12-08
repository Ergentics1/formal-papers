module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic
public import PaperLib.Topology.MetricSpace.BiLipschitzDistortion
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import PaperLib.Combinatorics.SpectralGraph.ExpanderFamily

/-!
# Spectral Expander Metrics and Euclidean Distortion Lower Bounds

This module develops shortest-path metric retractions on connected simple graphs, spectral
Poincaré inequalities for finite `(d, μ)`-spectral expanders valued in real Hilbert and Euclidean
spaces, quantitative Hilbert and Euclidean bi-Lipschitz distortion lower bounds for bounded-degree
spectral expanders, and the unconditional Linial–London–Rabinovich $\Omega(\log N)$ Euclidean
distortion lower bound across all finite cardinalities $N \ge 2$ under standard Lean axioms.

## Main declarations

- **Shortest-path metric properties and graph retractions**:
  - `SimpleGraph.edist_apply_le_of_adj_imp_eq_or_adj`,
    `SimpleGraph.Reachable.dist_apply_le_of_adj_imp_eq_or_adj`,
    `SimpleGraph.Connected.lipschitzWith_one_of_adj_imp_eq_or_adj`
  - `SimpleGraph.Connected.dist_eq_of_hom_retract`,
    `SimpleGraph.Connected.isometry_of_hom_retract`
  - `SimpleGraph.Connected.metricSpace_dist_eq_one_of_adj`,
    `SimpleGraph.Connected.one_le_metricSpace_dist_of_ne`,
    `SimpleGraph.Connected.mem_metricBall_iff_dist_le`,
    `SimpleGraph.Connected.notMem_metricBall_iff_succ_le_dist`
- **Spectral Poincaré inequalities**:
  - `SimpleGraph.IsSpectralExpander.poincare_inequality_real_toDigraph`,
    `SimpleGraph.IsSpectralExpander.poincare_inequality_real`
  - `SimpleGraph.IsSpectralExpander.poincare_inequality_toDigraph`,
    `SimpleGraph.IsSpectralExpander.poincare_inequality`,
    `SimpleGraph.IsSpectralExpander.poincare_inequality_euclideanSpace`
- **Quantitative expander distortion and Linial–London–Rabinovich lower bounds**:
  - `Metric.expander_hilbert_distortion_of_edge_lipschitz`,
    `Metric.expander_hilbert_distortion_lower_bound`,
    `Metric.expander_l2_distortion_lower_bound`,
    `Metric.expander_l2_distortion_log_lower_bound`
  - `Metric.linial_london_rabinovich_hilbert_distortion_lower_bound`,
    `Metric.linial_london_rabinovich_l2_distortion_lower_bound`,
    `Metric.exists_fin_metricSpace_l2_distortion_lower_bound`
- **Concrete non-vacuity and sharpness witnesses**:
  - `Metric.euler_quadrilateral_norm_sq_le`,
    `Metric.cycleGraph_four_hilbert_distortion_lower_bound`,
    `Metric.exists_cycleGraph_four_l2_distortion_sqrt_two`,
    `Metric.top_fin_three_poincare_witness`
-/

public section

open Finset
open scoped ENNReal NNReal RealInnerProductSpace

/-! ### 1. Shortest-Path Metric Properties, Metric Balls, and Graph Retractions -/

namespace SimpleGraph

section GraphRetractions

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}

private lemma edist_apply_le_walk_length {π : W → V}
    (hπ : ∀ ⦃x y : W⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y))
    {x y : W} (p : G'.Walk x y) :
    G.edist (π x) (π y) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u v w huv q ih =>
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hπ huv with heq | hadj
    · rw [heq]
      exact ih.trans le_self_add
    · calc
        G.edist (π u) (π w) ≤ G.edist (π u) (π v) + G.edist (π v) (π w) := G.edist_triangle
        _ = G.edist (π v) (π w) + 1 := by rw [G.edist_eq_one_iff_adj.mpr hadj, add_comm]
        _ ≤ (q.length : ℕ∞) + 1 := add_le_add_left ih 1

/-- A vertex map `π : W → V` sending every edge of `G'` either to an equal pair or to an edge of
`G` is non-expanding with respect to extended shortest-walk distance `SimpleGraph.edist`. -/
theorem edist_apply_le_of_adj_imp_eq_or_adj {π : W → V}
    (hπ : ∀ ⦃x y : W⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y)) (x y : W) :
    G.edist (π x) (π y) ≤ G'.edist x y :=
  le_iInf fun p ↦ edist_apply_le_walk_length hπ p

/-- On reachable vertex pairs in `G'`, a weak homomorphism `π : W → V` sending every edge of `G'`
either to an equal pair or to an edge of `G` does not increase `SimpleGraph.dist`. -/
theorem Reachable.dist_apply_le_of_adj_imp_eq_or_adj {x y : W} (hr : G'.Reachable x y)
    {π : W → V} (hπ : ∀ ⦃u v : W⦄, G'.Adj u v → π u = π v ∨ G.Adj (π u) (π v)) :
    G.dist (π x) (π y) ≤ G'.dist x y := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  have hed : G.edist (π x) (π y) ≤ (G'.dist x y : ℕ∞) := by
    rw [← hp]
    exact edist_apply_le_walk_length hπ p
  have hne_top : G.edist (π x) (π y) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
  have hreach : G.Reachable (π x) (π y) := reachable_of_edist_ne_top hne_top
  exact (Nat.cast_le (α := ℕ∞)).mp (by rwa [hreach.coe_dist_eq_edist])

/-- Between connected simple graphs equipped with their shortest-walk metrics
`SimpleGraph.Connected.metricSpace`, any map sending edges either to equal vertices or to edges
is `1`-Lipschitz. -/
theorem Connected.lipschitzWith_one_of_adj_imp_eq_or_adj (hG : G.Connected) (hG' : G'.Connected)
    {π : W → V} (hπ : ∀ ⦃x y : W⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y)) :
    @LipschitzWith W V hG'.metricSpace.toPseudoEMetricSpace
      hG.metricSpace.toPseudoEMetricSpace 1 π := by
  refine @LipschitzWith.of_dist_le_mul W V hG'.metricSpace.toPseudoMetricSpace
    hG.metricSpace.toPseudoMetricSpace 1 π fun x y ↦ ?_
  rw [hG.metricSpace_dist_eq, hG'.metricSpace_dist_eq, NNReal.coe_one, one_mul]
  exact Nat.cast_le.mpr ((hG' x y).dist_apply_le_of_adj_imp_eq_or_adj hπ)

/-- If `φ : G →g G'` is a graph homomorphism between connected graphs admitting a left inverse
`π : W → V` that sends every edge of `G'` either to an equal pair or to an edge of `G`, then `φ`
preserves shortest-walk distances `SimpleGraph.dist` exactly. -/
theorem Connected.dist_eq_of_hom_retract (hG : G.Connected) (hG' : G'.Connected)
    (φ : G →g G') {π : W → V} (hπφ : ∀ u : V, π (φ u) = u)
    (hπ : ∀ ⦃x y : W⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y)) (u v : V) :
    G'.dist (φ u) (φ v) = G.dist u v := by
  apply le_antisymm
  · obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
    calc
      G'.dist (φ u) (φ v) ≤ (p.map φ).length := G'.dist_le (p.map φ)
      _ = p.length := Walk.length_map _ _
      _ = G.dist u v := hp
  · have hle := (hG' (φ u) (φ v)).dist_apply_le_of_adj_imp_eq_or_adj hπ
    rwa [hπφ u, hπφ v] at hle

/-- A graph homomorphism between connected graphs admitting a weak-homomorphism retraction is an
isometric embedding of shortest-walk metric spaces. -/
theorem Connected.isometry_of_hom_retract (hG : G.Connected) (hG' : G'.Connected)
    (φ : G →g G') {π : W → V} (hπφ : ∀ u : V, π (φ u) = u)
    (hπ : ∀ ⦃x y : W⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y)) :
    @Isometry V W hG.metricSpace.toPseudoEMetricSpace hG'.metricSpace.toPseudoEMetricSpace φ := by
  refine @Isometry.of_dist_eq V W hG.metricSpace.toPseudoMetricSpace
    hG'.metricSpace.toPseudoMetricSpace φ fun u v ↦ ?_
  rw [hG.metricSpace_dist_eq, hG'.metricSpace_dist_eq,
    hG.dist_eq_of_hom_retract hG' φ hπφ hπ u v]

/-- Adjacent vertices in a connected simple graph have distance `1` in `hG.metricSpace`. -/
theorem Connected.metricSpace_dist_eq_one_of_adj (hG : G.Connected) {u v : V} (h : G.Adj u v) :
    @Dist.dist V hG.metricSpace.toDist u v = 1 := by
  rw [hG.metricSpace_dist_eq, G.dist_eq_one_iff_adj.mpr h, Nat.cast_one]

/-- Distinct vertices in a connected simple graph have distance at least `1` in
`hG.metricSpace`. -/
theorem Connected.one_le_metricSpace_dist_of_ne (hG : G.Connected) {u v : V} (hne : u ≠ v) :
    1 ≤ @Dist.dist V hG.metricSpace.toDist u v := by
  rw [hG.metricSpace_dist_eq]
  exact_mod_cast hG.pos_dist_of_ne hne

/-- In a connected simple graph `G`, membership in `G.metricBall u r` is equivalent to
`G.dist u v ≤ r`. -/
theorem Connected.mem_metricBall_iff_dist_le (hG : G.Connected) {u v : V} {r : ℕ} :
    v ∈ G.metricBall u r ↔ G.dist u v ≤ r := by
  rw [mem_metricBall_iff, ← (hG u v).coe_dist_eq_edist, Nat.cast_le]

/-- In a connected simple graph `G`, lying outside `G.metricBall u r` is equivalent to
`r + 1 ≤ G.dist u v`. -/
theorem Connected.notMem_metricBall_iff_succ_le_dist (hG : G.Connected) {u v : V} {r : ℕ} :
    v ∉ G.metricBall u r ↔ r + 1 ≤ G.dist u v := by
  rw [hG.mem_metricBall_iff_dist_le, not_le, Nat.lt_iff_add_one_le]

end GraphRetractions

/-! ### 2. Spectral Poincaré Inequalities on `(d, μ)`-Spectral Expanders -/

section SpectralPoincare

private lemma sum_toDigraph_adjMatrix_mul_eq_sum_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [G.LocallyFinite] (u : V) (h : V → ℝ) :
    ∑ v : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * h v =
      ∑ v ∈ G.neighborFinset u, h v := by
  refine (sum_subset (subset_univ (G.neighborFinset u)) fun v _ hv ↦ ?_).symm.trans
    (sum_congr rfl fun v hv ↦ ?_)
  · have hadj : ¬ G.Adj u v := mt (G.mem_neighborFinset u v).mpr hv
    have hD : ¬ G.toDigraph.Adj u v := fun hc ↦ hadj ((G.toDigraph_adj u v).mp hc)
    exact (congrArg (· * h v) (Digraph.adjMatrix_apply_of_not_adj hD)).trans (zero_mul (h v))
  · have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
    have hD : G.toDigraph.Adj u v := (G.toDigraph_adj u v).mpr hadj
    exact (congrArg (· * h v) (Digraph.adjMatrix_apply_of_adj hD)).trans (one_mul (h v))

/-- Scalar spectral Poincaré inequality on a finite `(d, μ)`-spectral expander `G`, stated in
terms of the `(0, 1)`-adjacency matrix of `G.toDigraph` without decidability assumptions. -/
theorem IsSpectralExpander.poincare_inequality_real_toDigraph {V : Type*} [Fintype V]
    {G : SimpleGraph V} {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (g : V → ℝ) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, (g u - g v) ^ 2 ≤
      (Fintype.card V : ℝ) *
        ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * (g u - g v) ^ 2 := by
  have : Nonempty V := hG.nonempty
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let avg : ℝ := (∑ w : V, g w) / (n : ℝ)
  let z : V → ℝ := fun u ↦ g u - avg
  have hz_sum : ∑ u : V, z u = 0 := by
    simp only [z, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_div_cancel₀ _ hn_ne, sub_self]
  have hdiff : ∀ u v : V, g u - g v = z u - z v := fun u v ↦ by
    simp only [z]
    ring
  let S : ℝ := ∑ u : V, z u ^ 2
  have hS_nonneg : 0 ≤ S := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hall_inner : ∀ u : V, ∑ v : V, (g u - g v) ^ 2 = (n : ℝ) * z u ^ 2 + S := fun u ↦ by
    have hexp : ∀ v : V, (g u - g v) ^ 2 = (z u ^ 2 + z v ^ 2) - 2 * z u * z v := fun v ↦ by
      rw [hdiff u v]
      ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
      ← mul_sum, hz_sum, mul_zero, sub_zero]
    rfl
  have hall : ∑ u : V, ∑ v : V, (g u - g v) ^ 2 = 2 * (n : ℝ) * S := by
    simp_rw [hall_inner, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
    ring
  let D := G.toDigraph
  have hD : D.IsSpectralExpander d μ := hG.toDigraph_isSpectralExpander
  have hreg : D.IsRegularOfDegree d := hD.isRegularOfDegree
  have hrow : ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z u ^ 2 = (d : ℝ) * S := by
    simp_rw [← sum_mul, hreg.sum_adjMatrix_row ℝ, ← mul_sum]
    rfl
  have hcol : ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z v ^ 2 = (d : ℝ) * S := by
    rw [sum_comm]
    simp_rw [← sum_mul, hreg.sum_adjMatrix_col ℝ, ← mul_sum]
    rfl
  have hedge : ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * (g u - g v) ^ 2 =
      2 * (d : ℝ) * S -
        2 * ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z u * z v := by
    have hexp : ∀ u v : V, PaperLib.Digraph.adjMatrix D ℝ u v * (g u - g v) ^ 2 =
        (PaperLib.Digraph.adjMatrix D ℝ u v * z u ^ 2 +
            PaperLib.Digraph.adjMatrix D ℝ u v * z v ^ 2) -
          2 * (PaperLib.Digraph.adjMatrix D ℝ u v * z u * z v) := fun u v ↦ by
      rw [hdiff u v]
      ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    rw [hrow, hcol]
    ring
  have hbil_abs := hD.bilinear_bound_real hz_sum hz_sum
  have hbil : ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z u * z v ≤ μ * S := by
    calc
      ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z u * z v
        ≤ |∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * z u * z v| := le_abs_self _
      _ ≤ μ * Real.sqrt S * Real.sqrt S := hbil_abs
      _ = μ * S := by rw [mul_assoc, Real.mul_self_sqrt hS_nonneg]
  have hedge_lb : 2 * ((d : ℝ) - μ) * S ≤
      ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * (g u - g v) ^ 2 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hedge_lb hn_pos.le
  calc
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, (g u - g v) ^ 2
      = (n : ℝ) * (2 * ((d : ℝ) - μ) * S) := by rw [hall]; ring
    _ ≤ (n : ℝ) *
        ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix D ℝ u v * (g u - g v) ^ 2 := hmul

/-- Scalar spectral Poincaré inequality on a finite `(d, μ)`-spectral expander `G`, expressed as
a sum over neighbor sets `G.neighborFinset u`. -/
theorem IsSpectralExpander.poincare_inequality_real {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (g : V → ℝ) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, (g u - g v) ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, (g u - g v) ^ 2 := by
  simpa only [sum_toDigraph_adjMatrix_mul_eq_sum_neighborFinset] using
    hG.poincare_inequality_real_toDigraph g

/-- Spectral Poincaré inequality on a finite `(d, μ)`-spectral expander `G` for maps into any
real inner product space `E`, stated via `PaperLib.Digraph.adjMatrix G.toDigraph ℝ`. -/
theorem IsSpectralExpander.poincare_inequality_toDigraph {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {d : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (f : V → E) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 ≤
      (Fintype.card V : ℝ) *
        ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * ‖f u - f v‖ ^ 2 := by
  let W : Submodule ℝ E := Submodule.span ℝ (Set.range f)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  let b := stdOrthonormalBasis ℝ W
  let fw : V → W := fun u ↦ ⟨f u, Submodule.subset_span ⟨u, rfl⟩⟩
  have hnorm : ∀ u v : V,
      ‖f u - f v‖ ^ 2 = ∑ i, (⟪b i, fw u⟫ - ⟪b i, fw v⟫) ^ 2 := fun u v ↦ by
    have hcoe : ‖f u - f v‖ = ‖fw u - fw v‖ := (Submodule.norm_coe (fw u - fw v)).symm
    rw [hcoe, ← b.sum_sq_inner_right (fw u - fw v)]
    exact sum_congr rfl fun i _ ↦ by rw [inner_sub_right]
  have hlhs : ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 =
      ∑ i, ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, (⟪b i, fw u⟫ - ⟪b i, fw v⟫) ^ 2 := by
    have hswap : (∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2) =
        ∑ i, ∑ u : V, ∑ v : V, (⟪b i, fw u⟫ - ⟪b i, fw v⟫) ^ 2 :=
      (sum_congr rfl fun u _ ↦ (sum_congr rfl fun v _ ↦ hnorm u v).trans sum_comm).trans sum_comm
    rw [hswap, mul_sum]
  have hrhs : (Fintype.card V : ℝ) *
        ∑ u : V, ∑ v : V, PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * ‖f u - f v‖ ^ 2 =
      ∑ i, (Fintype.card V : ℝ) *
        ∑ u : V, ∑ v : V,
          PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * (⟪b i, fw u⟫ - ⟪b i, fw v⟫) ^ 2 := by
    have hswap : (∑ u : V, ∑ v : V,
          PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * ‖f u - f v‖ ^ 2) =
        ∑ i, ∑ u : V, ∑ v : V,
          PaperLib.Digraph.adjMatrix G.toDigraph ℝ u v * (⟪b i, fw u⟫ - ⟪b i, fw v⟫) ^ 2 :=
      (sum_congr rfl fun u _ ↦
        (sum_congr rfl fun v _ ↦ (congrArg _ (hnorm u v)).trans (mul_sum _ _ _)).trans
          sum_comm).trans sum_comm
    exact (congrArg ((Fintype.card V : ℝ) * ·) hswap).trans (mul_sum _ _ _)
  rw [hlhs, hrhs]
  exact sum_le_sum fun i _ ↦ hG.poincare_inequality_real_toDigraph fun u ↦ ⟪b i, fw u⟫

/-- Spectral Poincaré inequality on a finite `(d, μ)`-spectral expander `G` for maps into any
real inner product space `E`, expressed over `G.neighborFinset u`. -/
theorem IsSpectralExpander.poincare_inequality {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} [G.LocallyFinite]
    {d : ℕ} {μ : ℝ} (hG : G.IsSpectralExpander d μ) (f : V → E) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖f u - f v‖ ^ 2 := by
  simpa only [sum_toDigraph_adjMatrix_mul_eq_sum_neighborFinset] using
    hG.poincare_inequality_toDigraph f

/-- Euclidean spectral Poincaré inequality on a finite `(d, μ)`-spectral expander `G` for maps
`f : V → EuclideanSpace ℝ (Fin m)`. -/
theorem IsSpectralExpander.poincare_inequality_euclideanSpace {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] {d m : ℕ} {μ : ℝ}
    (hG : G.IsSpectralExpander d μ) (f : V → EuclideanSpace ℝ (Fin m)) :
    ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ‖f u - f v‖ ^ 2 ≤
      (Fintype.card V : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖f u - f v‖ ^ 2 :=
  hG.poincare_inequality f

end SpectralPoincare

end SimpleGraph

/-! ### 3. Quantitative Expander Distortion and Linial–London–Rabinovich Lower Bounds -/

namespace Metric

section QuantitativeExpanderDistortion

private lemma pow_floor_log_div_two_log_le_half {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) :
    ((d : ℝ) + 1) ^ ⌊Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ ≤ (n : ℝ) / 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hd1_gt1 : (1 : ℝ) < (d : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hlog_d : 0 < Real.log ((d : ℝ) + 1) := Real.log_pos hd1_gt1
  have hlog_n : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
  let r : ℕ := ⌊Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊
  have hr_le : (r : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1)) :=
    Nat.floor_le (div_nonneg hlog_n (by positivity))
  have hr_mul : 2 * ((r : ℝ) * Real.log ((d : ℝ) + 1)) ≤ Real.log (n : ℝ) := by
    have h2pos : 0 < 2 * Real.log ((d : ℝ) + 1) := by positivity
    have := (le_div_iff₀ h2pos).mp hr_le
    linarith
  let B : ℝ := ((d : ℝ) + 1) ^ r
  have hB_pos : 0 < B := pow_pos hd1_pos r
  have hB_sq_log : Real.log (B ^ 2) ≤ Real.log (n : ℝ) := by
    have hlogB : Real.log (B ^ 2) = 2 * ((r : ℝ) * Real.log ((d : ℝ) + 1)) := by
      rw [Real.log_pow, Real.log_pow]
      push_cast
      ring
    linarith
  have hB_sq_le : B ^ 2 ≤ (n : ℝ) :=
    (Real.log_le_log_iff (sq_pos_of_pos hB_pos) hn_pos).mp hB_sq_log
  nlinarith

/-- Quantitative Hilbert-space stretch lower bound for any map `g : V → E` on a `(d, μ)`-spectral
expander `G` (`μ < d`, `4 ≤ Fintype.card V`) that is `D`-Lipschitz on edges (`0 ≤ D`) and
non-contracting with respect to `G.dist`. -/
theorem expander_hilbert_distortion_of_edge_lipschitz {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {d : ℕ} {μ D : ℝ}
    (hG : G.IsSpectralExpander d μ) (hμ : μ < (d : ℝ)) (hcard : 4 ≤ Fintype.card V)
    (hD : 0 ≤ D) {g : V → E}
    (hedge : ∀ ⦃u v : V⦄, G.Adj u v → ‖g u - g v‖ ≤ D)
    (hexp : ∀ u v : V, (G.dist u v : ℝ) ≤ ‖g u - g v‖) :
    Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) *
        ((⌊Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1) ≤ D := by
  classical
  let n : ℕ := Fintype.card V
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hG.nonneg hμ
  have hd_pos : 0 < d := Nat.cast_pos.mp hd_pos_real
  have hd1 : 1 ≤ d := hd_pos
  have hreg : G.IsRegularOfDegree d := hG.isRegularOfDegree
  have hconn : G.Connected := hG.connected
  let r : ℕ := ⌊Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊
  have hball_half : ((d : ℝ) + 1) ^ r ≤ (n : ℝ) / 2 :=
    pow_floor_log_div_two_log_le_half hcard hd1
  have hfar_sum_u : ∀ u : V, ((n : ℝ) / 2) * ((r : ℝ) + 1) ^ 2 ≤ ∑ v : V, ‖g u - g v‖ ^ 2 := by
    intro u
    let B : Finset V := (G.metricBall u r).toFinset
    have hB_card_nat : #B ≤ (d + 1) ^ r := by
      have hncard : (G.metricBall u r).ncard = #B := Set.ncard_eq_toFinset_card' _
      rw [← hncard]
      exact G.ncard_metricBall_le (fun v ↦ (hreg v).le) u r
    have hB_card : (#B : ℝ) ≤ ((d : ℝ) + 1) ^ r := by exact_mod_cast hB_card_nat
    have hcompl_card_nat : #B + #Bᶜ = n := card_add_card_compl B
    have hcompl_card : (n : ℝ) / 2 ≤ (#Bᶜ : ℝ) := by
      have hsum : (#B : ℝ) + (#Bᶜ : ℝ) = (n : ℝ) := by exact_mod_cast hcompl_card_nat
      linarith
    have hpt : ∀ v ∈ Bᶜ, ((r : ℝ) + 1) ^ 2 ≤ ‖g u - g v‖ ^ 2 := fun v hv ↦ by
      have hv_not : v ∉ G.metricBall u r := by simpa [B] using hv
      have hdist_ge : r + 1 ≤ G.dist u v := hconn.notMem_metricBall_iff_succ_le_dist.mp hv_not
      have hdist_real : (r : ℝ) + 1 ≤ ‖g u - g v‖ :=
        (show (r : ℝ) + 1 ≤ (G.dist u v : ℝ) by exact_mod_cast hdist_ge).trans (hexp u v)
      exact sq_le_sq₀ (by positivity) (norm_nonneg _) |>.mpr hdist_real
    calc
      ((n : ℝ) / 2) * ((r : ℝ) + 1) ^ 2
        ≤ (#Bᶜ : ℝ) * ((r : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right hcompl_card (by positivity)
      _ = ∑ _v ∈ Bᶜ, ((r : ℝ) + 1) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ Bᶜ, ‖g u - g v‖ ^ 2 := sum_le_sum hpt
      _ ≤ ∑ v : V, ‖g u - g v‖ ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
  have hall_lb : ((n : ℝ) ^ 2 / 2) * ((r : ℝ) + 1) ^ 2 ≤
      ∑ u : V, ∑ v : V, ‖g u - g v‖ ^ 2 := by
    calc
      ((n : ℝ) ^ 2 / 2) * ((r : ℝ) + 1) ^ 2
        = ∑ _u : V, ((n : ℝ) / 2) * ((r : ℝ) + 1) ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          ring
      _ ≤ ∑ u : V, ∑ v : V, ‖g u - g v‖ ^ 2 := sum_le_sum fun u _ ↦ hfar_sum_u u
  have hedge_ub : ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖g u - g v‖ ^ 2 ≤
      (n : ℝ) * (d : ℝ) * D ^ 2 := by
    have hu : ∀ u : V, ∑ v ∈ G.neighborFinset u, ‖g u - g v‖ ^ 2 ≤ (d : ℝ) * D ^ 2 := fun u ↦ by
      calc
        ∑ v ∈ G.neighborFinset u, ‖g u - g v‖ ^ 2
          ≤ ∑ _v ∈ G.neighborFinset u, D ^ 2 := by
            refine sum_le_sum fun v hv ↦ ?_
            have hadj : G.Adj u v := (G.mem_neighborFinset u v).mp hv
            exact sq_le_sq₀ (norm_nonneg _) hD |>.mpr (hedge hadj)
        _ = (d : ℝ) * D ^ 2 := by
            rw [sum_const, G.card_neighborFinset_eq_degree, hreg u, nsmul_eq_mul]
    calc
      ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖g u - g v‖ ^ 2
        ≤ ∑ _u : V, (d : ℝ) * D ^ 2 := sum_le_sum fun u _ ↦ hu u
      _ = (n : ℝ) * (d : ℝ) * D ^ 2 := by
          rw [sum_const, card_univ, nsmul_eq_mul, mul_assoc]
  have hpoinc := hG.poincare_inequality g
  have hgap_pos : 0 < (d : ℝ) - μ := sub_pos.mpr hμ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hcomb : ((d : ℝ) - μ) * (((n : ℝ) ^ 2 / 2) * ((r : ℝ) + 1) ^ 2) ≤
      (n : ℝ) * ((n : ℝ) * (d : ℝ) * D ^ 2) := by
    calc
      ((d : ℝ) - μ) * (((n : ℝ) ^ 2 / 2) * ((r : ℝ) + 1) ^ 2)
        ≤ ((d : ℝ) - μ) * ∑ u : V, ∑ v : V, ‖g u - g v‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hall_lb hgap_pos.le
      _ ≤ (n : ℝ) * ∑ u : V, ∑ v ∈ G.neighborFinset u, ‖g u - g v‖ ^ 2 := hpoinc
      _ ≤ (n : ℝ) * ((n : ℝ) * (d : ℝ) * D ^ 2) :=
          mul_le_mul_of_nonneg_left hedge_ub hn_pos.le
  have hsq : (((d : ℝ) - μ) / (2 * (d : ℝ))) * ((r : ℝ) + 1) ^ 2 ≤ D ^ 2 := by
    have h2d_pos : 0 < (n : ℝ) ^ 2 * (2 * (d : ℝ)) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * (d : ℝ))]
    have hrew : ((d : ℝ) - μ) * ((r : ℝ) + 1) ^ 2 * (n : ℝ) ^ 2 ≤
        D ^ 2 * (2 * (d : ℝ)) * (n : ℝ) ^ 2 := by linarith
    exact le_of_mul_le_mul_right hrew (sq_pos_of_pos hn_pos)
  have hsqrt := Real.sqrt_le_sqrt hsq
  have hratio_nonneg : 0 ≤ ((d : ℝ) - μ) / (2 * (d : ℝ)) := by positivity
  rwa [Real.sqrt_mul hratio_nonneg, Real.sqrt_sq (by positivity : 0 ≤ (r : ℝ) + 1),
    Real.sqrt_sq hD] at hsqrt

/-- Quantitative Hilbert-space bi-Lipschitz distortion lower bound on any `(d, μ)`-spectral
expander `G` with `μ < d` and `4 ≤ Fintype.card V`, equipped with `hG.connected.metricSpace`. -/
theorem expander_hilbert_distortion_lower_bound {V E : Type*} [Fintype V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {G : SimpleGraph V} {d : ℕ} {μ D : ℝ}
    (hG : G.IsSpectralExpander d μ) (hμ : μ < (d : ℝ)) (hcard : 4 ≤ Fintype.card V)
    (f : V → E)
    (hf : @IsBiLipschitzDistortion V E hG.connected.metricSpace.toPseudoMetricSpace
      inferInstance D f) :
    Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) *
        ((⌊Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1) ≤ D := by
  let instM : MetricSpace V := hG.connected.metricSpace
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have h1leD : 1 ≤ D := @IsBiLipschitzDistortion.one_le E inferInstance V instM hnt D f hf
  obtain ⟨g, hg⟩ :=
    @IsBiLipschitzDistortion.exists_normalized V E instM.toPseudoMetricSpace _ _ D f hf
  refine expander_hilbert_distortion_of_edge_lipschitz (g := g) hG hμ hcard (by linarith)
    (fun u v hadj ↦ ?_) (fun u v ↦ ?_)
  · have hhi := (hg u v).2
    rw [dist_eq_norm, hG.connected.metricSpace_dist_eq_one_of_adj hadj, mul_one] at hhi
    exact hhi
  · have hlo := (hg u v).1
    rwa [dist_eq_norm, hG.connected.metricSpace_dist_eq] at hlo

/-- Quantitative Euclidean (`EuclideanSpace ℝ (Fin m)`) bi-Lipschitz distortion lower bound on
any `(d, μ)`-spectral expander `G` with `μ < d` and `4 ≤ Fintype.card V`. -/
theorem expander_l2_distortion_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d m : ℕ} {μ D : ℝ} (hG : G.IsSpectralExpander d μ) (hμ : μ < (d : ℝ))
    (hcard : 4 ≤ Fintype.card V) (f : V → EuclideanSpace ℝ (Fin m))
    (hf : @IsBiLipschitzDistortion V (EuclideanSpace ℝ (Fin m))
      hG.connected.metricSpace.toPseudoMetricSpace inferInstance D f) :
    Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) *
        ((⌊Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1) ≤ D :=
  expander_hilbert_distortion_lower_bound hG hμ hcard f hf

/-- Logarithmic Euclidean bi-Lipschitz distortion lower bound on any `(d, μ)`-spectral expander
`G` with `μ < d` and `4 ≤ Fintype.card V`. -/
theorem expander_l2_distortion_log_lower_bound {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d m : ℕ} {μ D : ℝ} (hG : G.IsSpectralExpander d μ) (hμ : μ < (d : ℝ))
    (hcard : 4 ≤ Fintype.card V) (f : V → EuclideanSpace ℝ (Fin m))
    (hf : @IsBiLipschitzDistortion V (EuclideanSpace ℝ (Fin m))
      hG.connected.metricSpace.toPseudoMetricSpace inferInstance D f) :
    (Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) / (2 * Real.log ((d : ℝ) + 1))) *
        Real.log (Fintype.card V : ℝ) ≤ D := by
  have hbd := expander_l2_distortion_lower_bound hG hμ hcard f hf
  have hd_pos : (0 : ℝ) < (d : ℝ) := lt_of_le_of_lt hG.nonneg hμ
  have hlog_pos : 0 < Real.log ((d : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.cast_pos.mp hd_pos
    linarith
  have hfloor : Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1)) ≤
      (⌊Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1 :=
    (Nat.lt_floor_add_one _).le
  have hsqrt_nonneg : 0 ≤ Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) := Real.sqrt_nonneg _
  calc
    (Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) / (2 * Real.log ((d : ℝ) + 1))) *
        Real.log (Fintype.card V : ℝ)
      = Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) *
          (Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))) := by ring
    _ ≤ Real.sqrt (((d : ℝ) - μ) / (2 * (d : ℝ))) *
          ((⌊Real.log (Fintype.card V : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hfloor hsqrt_nonneg
    _ ≤ D := hbd

end QuantitativeExpanderDistortion

section LinialLondonRabinovich

private def finLeafExtend {n N : ℕ} (G : SimpleGraph (Fin n)) (hn1 : 1 ≤ n) :
    SimpleGraph (Fin N) where
  Adj x y :=
    (∃ (hx : x.1 < n) (hy : y.1 < n), G.Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩) ∨
      (x.1 = 0 ∧ n ≤ y.1) ∨ (y.1 = 0 ∧ n ≤ x.1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hx, hy, hadj⟩ | ⟨hx0, hyn⟩ | ⟨hy0, hxn⟩
    · exact Or.inl ⟨hy, hx, hadj.symm⟩
    · exact Or.inr (Or.inr ⟨hx0, hyn⟩)
    · exact Or.inr (Or.inl ⟨hy0, hxn⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨_, _, hadj⟩ | ⟨hx0, hxn⟩ | ⟨hx0, hxn⟩
    · exact G.ne_of_adj hadj rfl
    · omega
    · omega⟩

private def finLeafExtend_hom {n N : ℕ} (G : SimpleGraph (Fin n)) (hn1 : 1 ≤ n)
    (hnN : n ≤ N) :
    G →g finLeafExtend (N := N) G hn1 where
  toFun := Fin.castLE hnN
  map_rel' {u v} hadj := Or.inl ⟨u.2, v.2, hadj⟩

private lemma finLeafExtend_connected {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    (finLeafExtend G hn1 (N := N)).Connected := by
  let G' := finLeafExtend G hn1 (N := N)
  let φ : G →g G' := finLeafExtend_hom G hn1 hnN
  let u₀ : Fin n := ⟨0, hn1⟩
  have hreach0 : ∀ x : Fin N, G'.Reachable (φ u₀) x := fun x ↦ by
    by_cases hx : x.1 < n
    · have hEq : φ ⟨x.1, hx⟩ = x := Fin.ext rfl
      rw [← hEq]
      exact (hG u₀ ⟨x.1, hx⟩).map φ
    · have hxn : n ≤ x.1 := Nat.le_of_not_lt hx
      have hadj : G'.Adj (φ u₀) x := Or.inr (Or.inl ⟨rfl, hxn⟩)
      exact hadj.reachable
  exact
    { preconnected := fun x y ↦ (hreach0 x).symm.trans (hreach0 y)
      nonempty := ⟨φ u₀⟩ }

private lemma finLeafExtend_isometry {n N : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    @Isometry (Fin n) (Fin N) hG.metricSpace.toPseudoEMetricSpace
      (finLeafExtend_connected hG hn1 hnN).metricSpace.toPseudoEMetricSpace
      (Fin.castLE hnN) := by
  let G' := finLeafExtend G hn1 (N := N)
  let φ : G →g G' := finLeafExtend_hom G hn1 hnN
  let π : Fin N → Fin n := fun x ↦ if hx : x.1 < n then ⟨x.1, hx⟩ else ⟨0, hn1⟩
  have hπ_lt : ∀ (x : Fin N) (hx : x.1 < n), π x = ⟨x.1, hx⟩ := fun x hx ↦ by
    dsimp only [π]
    split_ifs
    rfl
  have hπ_ge : ∀ (x : Fin N), n ≤ x.1 → π x = ⟨0, hn1⟩ := fun x hge ↦ by
    dsimp only [π]
    split_ifs with hlt
    · omega
    · rfl
  have hπφ : ∀ u : Fin n, π (φ u) = u := fun u ↦ (hπ_lt (φ u) u.2).trans (Fin.ext rfl)
  have hπ : ∀ ⦃x y : Fin N⦄, G'.Adj x y → π x = π y ∨ G.Adj (π x) (π y) := by
    rintro x y (⟨hx, hy, hadj⟩ | ⟨hx0, hyn⟩ | ⟨hy0, hxn⟩)
    · right
      rwa [hπ_lt x hx, hπ_lt y hy]
    · left
      have hx_lt : x.1 < n := by omega
      exact (hπ_lt x hx_lt).trans ((Fin.ext hx0).trans (hπ_ge y hyn).symm)
    · left
      have hy_lt : y.1 < n := by omega
      exact (hπ_ge x hxn).trans ((Fin.ext hy0).symm.trans (hπ_lt y hy_lt).symm)
  exact hG.isometry_of_hom_retract (finLeafExtend_connected hG hn1 hnN) φ hπφ hπ

universe u in
/-- Unconditional Linial–London–Rabinovich Hilbert-space distortion lower bound: there exists an
absolute constant `c > 0` such that every `N ≥ 2` admits a `MetricSpace (Fin N)` for which every
`D`-bi-Lipschitz map into any real inner product space `E` satisfies `c * Real.log N ≤ D`. -/
theorem linial_london_rabinovich_hilbert_distortion_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ (_ : MetricSpace (Fin N)),
        ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] ⦃D : ℝ⦄
          (f : Fin N → E), IsBiLipschitzDistortion D f → c * Real.log (N : ℝ) ≤ D := by
  obtain ⟨d, hd1, hd3, N₀, hfam⟩ :=
    SimpleGraph.exists_isSpectralExpander_family_ge 3 (ε := 1 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  let M₀ : ℕ := max 8 N₀
  have hM₀_ge8 : 8 ≤ M₀ := le_max_left 8 N₀
  have hlog_d_pos : 0 < Real.log ((d : ℝ) + 1) := by
    refine Real.log_pos ?_
    have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
    linarith
  have hlog_M₀_pos : 0 < Real.log (M₀ : ℝ) := by
    refine Real.log_pos ?_
    have : (8 : ℝ) ≤ (M₀ : ℝ) := by exact_mod_cast hM₀_ge8
    linarith
  let c₁ : ℝ := 1 / (8 * Real.log ((d : ℝ) + 1))
  let c₂ : ℝ := 1 / Real.log (M₀ : ℝ)
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := lt_min (by positivity) (by positivity)
  refine ⟨c, hc_pos, fun N hN2 ↦ ?_⟩
  have hlog_N_nonneg : 0 ≤ Real.log (N : ℝ) := by
    refine Real.log_nonneg ?_
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
    linarith
  by_cases hNM₀ : M₀ ≤ N
  · have hNN₀ : N₀ ≤ N := (le_max_right 8 N₀).trans hNM₀
    have hN8 : 8 ≤ N := hM₀_ge8.trans hNM₀
    obtain ⟨n, ⟨hn_ge_half, hn_le_N_real⟩, G, hG⟩ := hfam N hNN₀
    have hn_ge_half' : (1 / 2 : ℝ) * (N : ℝ) ≤ (n : ℝ) := by linarith
    have hn4 : 4 ≤ n := by
      have hN8_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      have : (4 : ℝ) ≤ (n : ℝ) := by linarith
      exact_mod_cast this
    have hn1 : 1 ≤ n := by omega
    have hnN : n ≤ N := by exact_mod_cast hn_le_N_real
    let instMN : MetricSpace (Fin N) :=
      (finLeafExtend_connected hG.connected hn1 hnN).metricSpace
    refine ⟨instMN, ?_⟩
    intro E _ _ D f hf
    let instMn : MetricSpace (Fin n) := hG.connected.metricSpace
    have hiso : @Isometry (Fin n) (Fin N) instMn.toPseudoEMetricSpace
        instMN.toPseudoEMetricSpace (Fin.castLE hnN) :=
      finLeafExtend_isometry hG.connected hn1 hnN
    have hf_sub : @IsBiLipschitzDistortion (Fin n) E instMn.toPseudoMetricSpace
        inferInstance D (f ∘ Fin.castLE hnN) := by
      have hcomp :=
        @IsBiLipschitzDistortion.comp (Fin n) (Fin N) instMn.toPseudoMetricSpace
          instMN.toPseudoMetricSpace E inferInstance 1 D (Fin.castLE hnN) f hf
          (@Isometry.isBiLipschitzDistortion (Fin n) (Fin N) instMn.toPseudoMetricSpace
            instMN.toPseudoMetricSpace (Fin.castLE hnN) hiso)
      simpa only [one_mul] using hcomp
    have hd_pos_real : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
    have hμ_lt_d : (1 / 2 : ℝ) * (d : ℝ) < (d : ℝ) := by linarith
    have hcard_n : 4 ≤ Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hn4
    have hexp_bd := expander_hilbert_distortion_lower_bound hG hμ_lt_d hcard_n
      (f ∘ Fin.castLE hnN) hf_sub
    have hsqrt_half :
        Real.sqrt (((d : ℝ) - (1 / 2 : ℝ) * (d : ℝ)) / (2 * (d : ℝ))) = 1 / 2 := by
      have hval : ((d : ℝ) - (1 / 2 : ℝ) * (d : ℝ)) / (2 * (d : ℝ)) = (1 / 2 : ℝ) ^ 2 := by
        field_simp [hd_pos_real.ne']
        ring
      rw [hval, Real.sqrt_sq (by norm_num)]
    rw [hsqrt_half, Fintype.card_fin] at hexp_bd
    have hfloor_lb : Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1)) ≤
        (⌊Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1 :=
      (Nat.lt_floor_add_one _).le
    have hlog_n_bd : (1 / (4 * Real.log ((d : ℝ) + 1))) * Real.log (n : ℝ) ≤ D := by
      calc
        (1 / (4 * Real.log ((d : ℝ) + 1))) * Real.log (n : ℝ)
          = (1 / 2 : ℝ) * (Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))) := by ring
        _ ≤ (1 / 2 : ℝ) * ((⌊Real.log (n : ℝ) / (2 * Real.log ((d : ℝ) + 1))⌋₊ : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hfloor_lb (by norm_num)
        _ ≤ D := hexp_bd
    have hN_le_sq : (N : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hN8_real : (8 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN8
      nlinarith
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hlog_N_le_two_log_n : Real.log (N : ℝ) ≤ 2 * Real.log (n : ℝ) := by
      have h := Real.log_le_log hN_pos hN_le_sq
      rwa [Real.log_pow, Nat.cast_ofNat] at h
    calc
      c * Real.log (N : ℝ)
        ≤ c₁ * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hlog_N_nonneg
      _ ≤ (1 / (8 * Real.log ((d : ℝ) + 1))) * (2 * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_N_le_two_log_n (by positivity)
      _ = (1 / (4 * Real.log ((d : ℝ) + 1))) * Real.log (n : ℝ) := by ring
      _ ≤ D := hlog_n_bd
  · let instMN : MetricSpace (Fin N) :=
      MetricSpace.induced (fun i : Fin N ↦ (i.1 : ℝ))
        (fun _ _ h ↦ Fin.ext (Nat.cast_injective h)) inferInstance
    refine ⟨instMN, ?_⟩
    intro E _ _ D f hf
    have hnt : Nontrivial (Fin N) := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
    have h1leD : 1 ≤ D :=
      @IsBiLipschitzDistortion.one_le E inferInstance (Fin N) instMN hnt D f hf
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have : 0 < N := by omega
      exact_mod_cast this
    have hN_le_M₀ : (N : ℝ) ≤ (M₀ : ℝ) := by
      have : N ≤ M₀ := Nat.le_of_not_ge hNM₀
      exact_mod_cast this
    have hlog_le : Real.log (N : ℝ) ≤ Real.log (M₀ : ℝ) := Real.log_le_log hN_pos hN_le_M₀
    calc
      c * Real.log (N : ℝ)
        ≤ c₂ * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hlog_N_nonneg
      _ ≤ (1 / Real.log (M₀ : ℝ)) * Real.log (M₀ : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = 1 := one_div_mul_cancel hlog_M₀_pos.ne'
      _ ≤ D := h1leD

/-- Unconditional Linial–London–Rabinovich Euclidean ($\ell_2$) bi-Lipschitz distortion lower
bound: there exists an absolute constant `c > 0` such that for every `N ≥ 2`, some metric space on
`Fin N` requires distortion at least `c * Real.log N` into `EuclideanSpace ℝ (Fin m)` for all
dimensions `m`. -/
theorem linial_london_rabinovich_l2_distortion_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 2 ≤ N →
      ∃ (_ : MetricSpace (Fin N)),
        ∀ ⦃m : ℕ⦄ ⦃D : ℝ⦄ (f : Fin N → EuclideanSpace ℝ (Fin m)),
          IsBiLipschitzDistortion D f → c * Real.log (N : ℝ) ≤ D := by
  obtain ⟨c, hc, hN⟩ := linial_london_rabinovich_hilbert_distortion_lower_bound.{0}
  exact ⟨c, hc, fun N hN2 ↦
    let ⟨instM, hM⟩ := hN N hN2
    ⟨instM, fun {_m _D} f hf ↦ hM f hf⟩⟩

/-- Pointwise existence form of the Linial–London–Rabinovich Euclidean ($\ell_2$) distortion lower
bound for a given finite size `N ≥ 2`. -/
theorem exists_fin_metricSpace_l2_distortion_lower_bound (N : ℕ) (hN : 2 ≤ N) :
    ∃ (c : ℝ) (_ : MetricSpace (Fin N)),
      0 < c ∧
      ∀ ⦃m : ℕ⦄ ⦃D : ℝ⦄ (f : Fin N → EuclideanSpace ℝ (Fin m)),
        IsBiLipschitzDistortion D f → c * Real.log (N : ℝ) ≤ D := by
  obtain ⟨c, hc, hfam⟩ := linial_london_rabinovich_l2_distortion_lower_bound
  obtain ⟨instM, hM⟩ := hfam N hN
  exact ⟨c, instM, hc, hM⟩

end LinialLondonRabinovich

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Euler's quadrilateral inequality in any real inner product space `E`: the sum of squared
lengths of the two diagonals of a four-point configuration is at most the sum of squared lengths
of its four sides. -/
theorem euler_quadrilateral_norm_sq_le {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x₀ x₁ x₂ x₃ : E) :
    ‖x₀ - x₂‖ ^ 2 + ‖x₁ - x₃‖ ^ 2 ≤
      ‖x₀ - x₁‖ ^ 2 + ‖x₁ - x₂‖ ^ 2 + ‖x₂ - x₃‖ ^ 2 + ‖x₃ - x₀‖ ^ 2 := by
  let p : E := x₁ - x₀
  let q : E := x₂ - x₀
  let r : E := x₃ - x₀
  have h01 : ‖x₀ - x₁‖ = ‖p‖ := by rw [← norm_neg, neg_sub]
  have h02 : ‖x₀ - x₂‖ = ‖q‖ := by rw [← norm_neg, neg_sub]
  have h12 : x₁ - x₂ = p - q := by simp only [p, q, sub_sub_sub_cancel_right]
  have h23 : x₂ - x₃ = q - r := by simp only [q, r, sub_sub_sub_cancel_right]
  have h13 : x₁ - x₃ = p - r := by simp only [p, r, sub_sub_sub_cancel_right]
  have h1 : ‖(p - q) + r‖ ^ 2 = ‖p - q‖ ^ 2 + 2 * (⟪p, r⟫ - ⟪q, r⟫) + ‖r‖ ^ 2 := by
    rw [norm_add_sq_real, inner_sub_left]
  have h2 : ‖q - r‖ ^ 2 = ‖q‖ ^ 2 - 2 * ⟪q, r⟫ + ‖r‖ ^ 2 := norm_sub_sq_real q r
  have h3 : ‖p - r‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, r⟫ + ‖r‖ ^ 2 := norm_sub_sq_real p r
  have hnn : 0 ≤ ‖(p - q) + r‖ ^ 2 := sq_nonneg _
  rw [h01, h02, h12, h23, h13]
  change ‖q‖ ^ 2 + ‖p - r‖ ^ 2 ≤ ‖p‖ ^ 2 + ‖p - q‖ ^ 2 + ‖q - r‖ ^ 2 + ‖r‖ ^ 2
  linarith

private lemma cycleGraph_four_dist_antipodal_zero_two :
    (SimpleGraph.cycleGraph 4).dist 0 2 = 2 := by
  have hconn := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hed : (SimpleGraph.cycleGraph 4).edist 0 2 = 2 := by
    refine SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, ?_⟩⟩
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨by decide, by decide⟩
  exact (Nat.cast_inj (R := ℕ∞)).mp (((hconn 0 2).coe_dist_eq_edist).trans hed)

private lemma cycleGraph_four_dist_antipodal_one_three :
    (SimpleGraph.cycleGraph 4).dist 1 3 = 2 := by
  have hconn := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  have hed : (SimpleGraph.cycleGraph 4).edist 1 3 = 2 := by
    refine SimpleGraph.edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨2, ?_⟩⟩
    rw [SimpleGraph.mem_commonNeighbors]
    exact ⟨by decide, by decide⟩
  exact (Nat.cast_inj (R := ℕ∞)).mp (((hconn 1 3).coe_dist_eq_edist).trans hed)

/-- Sharp lower bound on the four-cycle metric `(Fin 4, cycleGraph 4)`: every `D`-bi-Lipschitz
map into any real inner product space `E` satisfies `√2 ≤ D`; in particular, `cycleGraph 4` does
not embed isometrically into any Hilbert space. -/
theorem cycleGraph_four_hilbert_distortion_lower_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {D : ℝ} (f : Fin 4 → E)
    (hf : @IsBiLipschitzDistortion (Fin 4) E
      (SimpleGraph.connected_cycleGraph_add_one (n := 3)).metricSpace.toPseudoMetricSpace
      inferInstance D f) :
    Real.sqrt 2 ≤ D := by
  let hconn := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  let instM : MetricSpace (Fin 4) := hconn.metricSpace
  have h1leD : 1 ≤ D :=
    @IsBiLipschitzDistortion.one_le E inferInstance (Fin 4) instM inferInstance D f hf
  have hD_nonneg : 0 ≤ D := by linarith
  obtain ⟨g, hg⟩ :=
    @IsBiLipschitzDistortion.exists_normalized (Fin 4) E instM.toPseudoMetricSpace _ _ D f hf
  have hedge_sq : ∀ u v : Fin 4, (SimpleGraph.cycleGraph 4).Adj u v → ‖g u - g v‖ ^ 2 ≤ D ^ 2 := by
    intro u v hadj
    have hhi := (hg u v).2
    rw [dist_eq_norm, hconn.metricSpace_dist_eq_one_of_adj hadj, mul_one] at hhi
    exact sq_le_sq₀ (norm_nonneg _) hD_nonneg |>.mpr hhi
  have h02_sq : (4 : ℝ) ≤ ‖g 0 - g 2‖ ^ 2 := by
    have hlo := (hg 0 2).1
    rw [dist_eq_norm, hconn.metricSpace_dist_eq, cycleGraph_four_dist_antipodal_zero_two] at hlo
    norm_num at hlo
    nlinarith [norm_nonneg (g 0 - g 2)]
  have h13_sq : (4 : ℝ) ≤ ‖g 1 - g 3‖ ^ 2 := by
    have hlo := (hg 1 3).1
    rw [dist_eq_norm, hconn.metricSpace_dist_eq, cycleGraph_four_dist_antipodal_one_three] at hlo
    norm_num at hlo
    nlinarith [norm_nonneg (g 1 - g 3)]
  have hquad := euler_quadrilateral_norm_sq_le (g 0) (g 1) (g 2) (g 3)
  have he01 : ‖g 0 - g 1‖ ^ 2 ≤ D ^ 2 := hedge_sq 0 1 (by decide)
  have he12 : ‖g 1 - g 2‖ ^ 2 ≤ D ^ 2 := hedge_sq 1 2 (by decide)
  have he23 : ‖g 2 - g 3‖ ^ 2 ≤ D ^ 2 := hedge_sq 2 3 (by decide)
  have he30 : ‖g 3 - g 0‖ ^ 2 ≤ D ^ 2 := hedge_sq 3 0 (by decide)
  have h2_le_Dsq : (2 : ℝ) ≤ D ^ 2 := by linarith
  simpa only [Real.sqrt_sq hD_nonneg] using Real.sqrt_le_sqrt h2_le_Dsq

/-- Sharpness witness for `cycleGraph_four_hilbert_distortion_lower_bound`: mapping the vertices
of `cycleGraph 4` to the corners of the unit square in `EuclideanSpace ℝ (Fin 2)` achieves
bi-Lipschitz distortion `√2`. -/
theorem exists_cycleGraph_four_l2_distortion_sqrt_two :
    ∃ f : Fin 4 → EuclideanSpace ℝ (Fin 2),
      @IsBiLipschitzDistortion (Fin 4) (EuclideanSpace ℝ (Fin 2))
        (SimpleGraph.connected_cycleGraph_add_one (n := 3)).metricSpace.toPseudoMetricSpace
        inferInstance (Real.sqrt 2) f := by
  let hconn := SimpleGraph.connected_cycleGraph_add_one (n := 3)
  let instM : MetricSpace (Fin 4) := hconn.metricSpace
  let f : Fin 4 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![0, 0]
    | 1 => WithLp.toLp 2 ![1, 0]
    | 2 => WithLp.toLp 2 ![1, 1]
    | 3 => WithLp.toLp 2 ![0, 1]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨f, @IsBiLipschitzDistortion.of_dist_bounds (Fin 4) (EuclideanSpace ℝ (Fin 2))
    instM.toPseudoMetricSpace inferInstance (1 / Real.sqrt 2) 1 (Real.sqrt 2) f
    (by positivity) (one_div_one_div (Real.sqrt 2)).le fun u v ↦ ?_⟩
  rw [hconn.metricSpace_dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  change 1 / Real.sqrt 2 * ((SimpleGraph.cycleGraph 4).dist u v : ℝ) ≤
      Real.sqrt (dist ((f u).ofLp 0) ((f v).ofLp 0) ^ 2 +
        dist ((f u).ofLp 1) ((f v).ofLp 1) ^ 2) ∧
    Real.sqrt (dist ((f u).ofLp 0) ((f v).ofLp 0) ^ 2 +
        dist ((f u).ofLp 1) ((f v).ofLp 1) ^ 2) ≤
      1 * ((SimpleGraph.cycleGraph 4).dist u v : ℝ)
  by_cases huv : u = v
  · subst huv
    simp
  · by_cases hadj : (SimpleGraph.cycleGraph 4).Adj u v
    · rw [SimpleGraph.dist_eq_one_iff_adj.mpr hadj]
      have hval : dist ((f u).ofLp 0) ((f v).ofLp 0) ^ 2 +
          dist ((f u).ofLp 1) ((f v).ofLp 1) ^ 2 = 1 := by
        fin_cases u <;> fin_cases v
        all_goals
          first
          | exact absurd rfl huv
          | exact absurd hadj (by decide)
          | (simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]; norm_num)
      rw [hval, Real.sqrt_one, Nat.cast_one, mul_one, mul_one, one_div]
      exact ⟨inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by norm_num)), le_rfl⟩
    · have hanti : (SimpleGraph.cycleGraph 4).dist u v = 2 := by
        fin_cases u <;> fin_cases v
        all_goals
          try exact absurd rfl huv
          try exact absurd (by decide) hadj
        · exact cycleGraph_four_dist_antipodal_zero_two
        · exact cycleGraph_four_dist_antipodal_one_three
        · exact SimpleGraph.dist_comm.trans cycleGraph_four_dist_antipodal_zero_two
        · exact SimpleGraph.dist_comm.trans cycleGraph_four_dist_antipodal_one_three
      have hval : dist ((f u).ofLp 0) ((f v).ofLp 0) ^ 2 +
          dist ((f u).ofLp 1) ((f v).ofLp 1) ^ 2 = 2 := by
        fin_cases u <;> fin_cases v
        all_goals
          first
          | exact absurd rfl huv
          | exact absurd (by decide) hadj
          | (simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]; norm_num)
      rw [hanti, hval, Nat.cast_ofNat, one_mul, one_div]
      refine ⟨?_, (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)⟩
      exact le_of_eq <| calc
        (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt (by norm_num)]
        _ = Real.sqrt 2 := inv_mul_cancel_left₀ hsqrt2_pos.ne' _

/-- Non-vacuity witness for `SimpleGraph.IsSpectralExpander.poincare_inequality_euclideanSpace` on
`⊤ : SimpleGraph (Fin 3)` (a `(2, 1)`-spectral expander) with a non-constant map into
`EuclideanSpace ℝ (Fin 2)` having strictly positive total squared displacement. -/
theorem top_fin_three_poincare_witness :
    ∃ f : Fin 3 → EuclideanSpace ℝ (Fin 2),
      0 < (∑ u : Fin 3, ∑ v : Fin 3, ‖f u - f v‖ ^ 2) ∧
      ((2 : ℝ) - 1) * ∑ u : Fin 3, ∑ v : Fin 3, ‖f u - f v‖ ^ 2 ≤
        (Fintype.card (Fin 3) : ℝ) *
          ∑ u : Fin 3, ∑ v ∈ (⊤ : SimpleGraph (Fin 3)).neighborFinset u, ‖f u - f v‖ ^ 2 := by
  let f : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    match i with
    | 0 => WithLp.toLp 2 ![1, 0]
    | 1 => WithLp.toLp 2 ![-1, 0]
    | 2 => WithLp.toLp 2 ![0, 0]
  refine ⟨f, ?_, SimpleGraph.isSpectralExpander_top_fin_three.poincare_inequality_euclideanSpace f⟩
  have h01 : 0 < ‖f 0 - f 1‖ ^ 2 := by
    rw [← dist_eq_norm, EuclideanSpace.dist_eq, Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, Real.dist_eq]
    norm_num
  have hpos_u0 : 0 < ∑ v : Fin 3, ‖f 0 - f v‖ ^ 2 := by
    rw [Fin.sum_univ_three]
    positivity
  rw [Fin.sum_univ_three]
  positivity

end Witnesses

end Metric
