module

public import PaperLib.Combinatorics.HypergraphRegularity.Container
public import PaperLib.Combinatorics.TrianglePacking.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Triangle Graph Container Theorem and Binomial-Tail Bounds

This module specializes the Balogh–Morris–Samotij / Saxton–Thomason hypergraph container
theorem (`TauCeti.UniformHypergraph.exists_container_family`) to the `3`-uniform triangle
hypergraph on the edge set of the complete graph `K_V`, yielding the triangle graph container
theorem on finite simple graphs together with reusable binomial-tail and logarithmic bounds.

## Main declarations

- **Elementary binomial-sum and exponential-tail inequalities**:
  `SimpleGraph.sum_choose_le_inv_pow_mul_add_pow`, `SimpleGraph.one_add_le_two_rpow_two_mul`,
  `SimpleGraph.sum_choose_le_mul_pow`, `SimpleGraph.sum_choose_le_two_rpow_of_sq`,
  `SimpleGraph.log_le_four_mul_rpow_one_fourth`,
  `SimpleGraph.mul_log_mul_rpow_three_halves_le_mul_sq`.
- **The triangle `3`-uniform hypergraph on `K_V`**:
  `SimpleGraph.triangleEdgeFinset`, `SimpleGraph.triangleEdgeFinset_def`,
  `SimpleGraph.mem_triangleEdgeFinset_iff`, `SimpleGraph.card_triangleEdgeFinset`,
  `SimpleGraph.biUnion_triangleEdgeFinset`, `SimpleGraph.triangleEdgeFinset_injOn`,
  `SimpleGraph.triangleHypergraph`, `SimpleGraph.triangleHypergraph_def`,
  `SimpleGraph.edges_triangleHypergraph`, `SimpleGraph.mem_edges_triangleHypergraph_iff`,
  `SimpleGraph.card_edges_triangleHypergraph`, `SimpleGraph.codegree_triangleHypergraph_one`,
  `SimpleGraph.codegree_triangleHypergraph_two_le_one`,
  `SimpleGraph.codegree_triangleHypergraph_three_le_one`,
  `SimpleGraph.isCodegreeBounded_triangleHypergraph`.
- **Edge-subset / simple-graph correspondence**:
  `SimpleGraph.graphOfTopEdges`, `SimpleGraph.graphOfTopEdges_def`,
  `SimpleGraph.graphOfTopEdges_adj`, `SimpleGraph.graphOfTopEdges_mono`,
  `SimpleGraph.graphOfTopEdges_bot`, `SimpleGraph.graphOfTopEdges_univ`,
  `SimpleGraph.topEdgesOfGraph`, `SimpleGraph.topEdgesOfGraph_def`,
  `SimpleGraph.mem_topEdgesOfGraph_iff`, `SimpleGraph.topEdgesOfGraph_mono`,
  `SimpleGraph.graphOfTopEdges_topEdgesOfGraph`, `SimpleGraph.topEdgesOfGraph_graphOfTopEdges`,
  `SimpleGraph.card_edges_induce_triangleHypergraph`,
  `SimpleGraph.isWeakIndep_triangleHypergraph_iff`.
- **Triangle graph container theorem**:
  `SimpleGraph.IsTriangleContainerFamily`, `SimpleGraph.isTriangleContainerFamily_def`,
  `SimpleGraph.isTriangleContainerFamily_iff`, `SimpleGraph.IsTriangleContainerFamily.mono_delta`,
  `SimpleGraph.exists_nontrivial_isTriangleContainerFamily_and_not_isTriangleContainerFamily`,
  `SimpleGraph.exists_triangleContainerFamily_log`,
  `SimpleGraph.exists_triangleContainerFamily_logb`,
  `SimpleGraph.exists_triangleContainerFamily_log_and_le_two_rpow_sq`,
  `SimpleGraph.exists_triangleContainerFamily_le_two_rpow_sq`.
-/

public section

open Finset

namespace SimpleGraph

/-! ### Elementary binomial-sum and exponential-tail inequalities -/

section BinomialTailBounds

/-- Chernoff-style upper bound on a truncated sum of binomial coefficients: for `0 < x ≤ 1` and
all `N, k : ℕ`, `∑_{j=0}^k N.choose j ≤ x⁻¹ ^ k * (1 + x) ^ N`. -/
theorem sum_choose_le_inv_pow_mul_add_pow {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) (N k : ℕ) :
    ((∑ j ∈ Finset.range (k + 1), N.choose j : ℕ) : ℝ) ≤ x⁻¹ ^ k * (1 + x) ^ N := by
  have hmul :
      x ^ k * ((∑ j ∈ Finset.range (k + 1), N.choose j : ℕ) : ℝ) ≤ (1 + x) ^ N := by
    rw [Nat.cast_sum, Finset.mul_sum]
    have hstep :
        ∑ j ∈ Finset.range (k + 1), x ^ k * (N.choose j : ℝ) ≤
          ∑ j ∈ Finset.range (k + 1), x ^ j * (N.choose j : ℝ) :=
      Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hx0.le hx1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
        (Nat.cast_nonneg _)
    have hrange :
        ∑ j ∈ Finset.range (k + 1), x ^ j * (N.choose j : ℝ) ≤
          ∑ j ∈ Finset.range (N + 1), x ^ j * (N.choose j : ℝ) := by
      rcases le_or_gt k N with hkN | hNk
      · exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.succ_le_succ hkN)) fun _ _ _ ↦ by positivity
      · refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hNk.le))
          fun j _ hjN ↦ ?_).ge
        have hlt : N < j :=
          Nat.lt_of_not_ge fun hle ↦ hjN (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
        simp only [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
    have hbinom : ∑ j ∈ Finset.range (N + 1), x ^ j * (N.choose j : ℝ) = (1 + x) ^ N := by
      rw [add_comm (1 : ℝ) x, add_pow]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp only [one_pow, mul_one]
    exact hstep.trans (hrange.trans_eq hbinom)
  have hinv_cancel : x⁻¹ ^ k * x ^ k = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hx0.ne', one_pow]
  calc ((∑ j ∈ Finset.range (k + 1), N.choose j : ℕ) : ℝ)
      = x⁻¹ ^ k * (x ^ k * ((∑ j ∈ Finset.range (k + 1), N.choose j : ℕ) : ℝ)) := by
          rw [← mul_assoc, hinv_cancel, one_mul]
    _ ≤ x⁻¹ ^ k * (1 + x) ^ N := mul_le_mul_of_nonneg_left hmul (by positivity)

private lemma half_le_log_two : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (by positivity : (0 : ℝ) < 2)]

/-- Elementary exponential-base-2 upper bound: for all `0 ≤ x`, `1 + x ≤ 2 ^ (2 * x)`. -/
theorem one_add_le_two_rpow_two_mul {x : ℝ} (hx : 0 ≤ x) :
    1 + x ≤ (2 : ℝ) ^ (2 * x) := by
  have hlog2 := half_le_log_two
  calc 1 + x = x + 1 := add_comm _ _
    _ ≤ Real.exp x := Real.add_one_le_exp x
    _ ≤ Real.exp (Real.log 2 * (2 * x)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = (2 : ℝ) ^ (2 * x) := (Real.rpow_def_of_pos (by positivity) (2 * x)).symm

private lemma choose_le_pow (N j : ℕ) : N.choose j ≤ N ^ j := by
  calc N.choose j
      ≤ j.factorial * N.choose j := Nat.le_mul_of_pos_left _ (Nat.factorial_pos j)
    _ = N.descFactorial j := (Nat.descFactorial_eq_factorial_mul_choose N j).symm
    _ ≤ N ^ j := Nat.descFactorial_le_pow N j

/-- Polynomial upper bound on a truncated sum of binomial coefficients: for `1 ≤ N` and all
`k : ℕ`, `∑_{j=0}^k N.choose j ≤ (k + 1) * N ^ k`. -/
theorem sum_choose_le_mul_pow {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), N.choose j ≤ (k + 1) * N ^ k := by
  calc ∑ j ∈ Finset.range (k + 1), N.choose j
      ≤ ∑ _j ∈ Finset.range (k + 1), N ^ k := Finset.sum_le_sum fun j hj ↦
          (choose_le_pow N j).trans
            (Nat.pow_le_pow_right hN (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    _ = (k + 1) * N ^ k := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

/-- Exponential-tail bound for binomial sums of degree `n ^ 2`: for `0 < η ≤ 1`,
`0 ≤ ε ≤ η ^ 2 / 32`, and all `n : ℕ`,
`∑_{j ≤ ⌊2 * ε * n ^ 2⌋₊} (n ^ 2).choose j ≤ 2 ^ (η * n ^ 2)`. -/
theorem sum_choose_le_two_rpow_of_sq {η ε : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ η ^ 2 / 32) (n : ℕ) :
    ((∑ j ∈ Finset.range (⌊2 * ε * (n : ℝ) ^ 2⌋₊ + 1),
        (n ^ 2).choose j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (η * (n : ℝ) ^ 2) := by
  set k : ℕ := ⌊2 * ε * (n : ℝ) ^ 2⌋₊
  have h1 := sum_choose_le_inv_pow_mul_add_pow (show 0 < η / 4 by linarith)
    (show η / 4 ≤ 1 by linarith) (n ^ 2) k
  have hbase_inv : (η / 4)⁻¹ ≤ (2 : ℝ) ^ (8 / η) := by
    rw [show (η / 4)⁻¹ = 4 / η by field_simp]
    have h2 := one_add_le_two_rpow_two_mul (by positivity : 0 ≤ 4 / η)
    rw [show 2 * (4 / η) = 8 / η by ring] at h2
    linarith
  have hfac1 : (η / 4)⁻¹ ^ k ≤ (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) := by
    have hk_le : (k : ℝ) ≤ 2 * ε * (n : ℝ) ^ 2 := Nat.floor_le (by positivity)
    have h16 : (8 / η) * (2 * ε) ≤ η / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hη0]; nlinarith
    have hexp_le : (8 / η) * (k : ℝ) ≤ η / 2 * (n : ℝ) ^ 2 := by
      calc (8 / η) * (k : ℝ)
          ≤ (8 / η) * (2 * ε * (n : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hk_le (by positivity)
        _ = (8 / η) * (2 * ε) * (n : ℝ) ^ 2 := by ring
        _ ≤ η / 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h16 (by positivity)
    calc (η / 4)⁻¹ ^ k
        ≤ ((2 : ℝ) ^ (8 / η)) ^ k := pow_le_pow_left₀ (by positivity) hbase_inv k
      _ = (2 : ℝ) ^ ((8 / η) * (k : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      _ ≤ (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  have hfac2 : (1 + η / 4) ^ (n ^ 2) ≤ (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) := by
    have hbase2 : 1 + η / 4 ≤ (2 : ℝ) ^ (η / 2) := by
      simpa only [show 2 * (η / 4) = η / 2 by ring] using
        one_add_le_two_rpow_two_mul (by positivity : 0 ≤ η / 4)
    calc (1 + η / 4) ^ (n ^ 2)
        ≤ ((2 : ℝ) ^ (η / 2)) ^ (n ^ 2) := pow_le_pow_left₀ (by positivity) hbase2 (n ^ 2)
      _ = (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; rfl
  calc ((∑ j ∈ Finset.range (k + 1), (n ^ 2).choose j : ℕ) : ℝ)
      ≤ (η / 4)⁻¹ ^ k * (1 + η / 4) ^ (n ^ 2) := h1
    _ ≤ (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) * (2 : ℝ) ^ (η / 2 * (n : ℝ) ^ 2) :=
        mul_le_mul hfac1 hfac2 (by positivity) (by positivity)
    _ = (2 : ℝ) ^ (η * (n : ℝ) ^ 2) := by rw [← Real.rpow_add (by positivity)]; ring_nf

/-- Elementary polynomial domination of `Real.log`: for all `1 ≤ x`,
`Real.log x ≤ 4 * x ^ (1 / 4)`. -/
theorem log_le_four_mul_rpow_one_fourth {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ 4 * x ^ ((1 : ℝ) / 4) := by
  have hxpos : 0 < x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos ((1 : ℝ) / 4))
  rw [Real.log_rpow hxpos] at hlog
  linarith

/-- Quantitative domination of `c * log x * x ^ (3 / 2)` by `ε * x ^ 2`: for `0 ≤ c`, `0 < ε`,
`1 ≤ x`, and `(4 * c / ε) ^ 4 ≤ x`, we have `c * Real.log x * x ^ (3 / 2) ≤ ε * x ^ 2`. -/
theorem mul_log_mul_rpow_three_halves_le_mul_sq {c ε x : ℝ} (hc : 0 ≤ c) (hε : 0 < ε)
    (hx1 : 1 ≤ x) (hx : (4 * c / ε) ^ 4 ≤ x) :
    c * Real.log x * x ^ ((3 : ℝ) / 2) ≤ ε * x ^ 2 := by
  have hxpos : 0 < x := by linarith
  have hq : 4 * c / ε ≤ x ^ ((1 : ℝ) / 4) := by
    have hrpow := Real.rpow_le_rpow (by positivity) hx (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show ((4 : ℕ) : ℝ) * (1 / 4) = 1 by norm_num, Real.rpow_one] at hrpow
  have h4c : 4 * c ≤ ε * x ^ ((1 : ℝ) / 4) := by rw [div_le_iff₀ hε] at hq; linarith
  calc c * Real.log x * x ^ ((3 : ℝ) / 2)
      ≤ c * (4 * x ^ ((1 : ℝ) / 4)) * x ^ ((3 : ℝ) / 2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (log_le_four_mul_rpow_one_fourth hx1) hc) (by positivity)
    _ = (4 * c) * (x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 2)) := by ring
    _ ≤ (ε * x ^ ((1 : ℝ) / 4)) * (x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right h4c (by positivity)
    _ = ε * (x ^ ((1 : ℝ) / 4) * (x ^ ((1 : ℝ) / 4) * x ^ ((3 : ℝ) / 2))) := by ring
    _ = ε * x ^ ((1 : ℝ) / 4 + ((1 : ℝ) / 4 + (3 : ℝ) / 2)) := by
        rw [← Real.rpow_add hxpos, ← Real.rpow_add hxpos]
    _ = ε * x ^ 2 := by
        rw [show (1 : ℝ) / 4 + ((1 : ℝ) / 4 + (3 : ℝ) / 2) = (2 : ℕ) by norm_num,
          Real.rpow_natCast]

end BinomialTailBounds

/-! ### The triangle `3`-uniform hypergraph on `K_V` -/

section TriangleHypergraph

private lemma card_toFinset_of_mem_top_edgeSet {V : Type*} [DecidableEq V]
    (e : (⊤ : SimpleGraph V).edgeSet) : #e.1.toFinset = 2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => rw [Sym2.toFinset_mk_eq, Finset.card_pair ((⊤ : SimpleGraph V).mem_edgeSet.mp he)]

private lemma eq_of_toFinset_eq_of_mem_top_edgeSet {V : Type*} [DecidableEq V]
    {e₁ e₂ : (⊤ : SimpleGraph V).edgeSet}
    (h : e₁.1.toFinset = e₂.1.toFinset) : e₁ = e₂ := by
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  apply Subtype.ext
  dsimp only
  induction e₁ using Sym2.ind with
  | _ u₁ v₁ =>
    induction e₂ using Sym2.ind with
    | _ u₂ v₂ =>
      have hne₁ : u₁ ≠ v₁ := (⊤ : SimpleGraph V).mem_edgeSet.mp he₁
      rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
      have hu₁ : u₁ ∈ ({u₂, v₂} : Finset V) := h ▸ Finset.mem_insert_self u₁ {v₁}
      have hv₁ : v₁ ∈ ({u₂, v₂} : Finset V) :=
        h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v₁)
      rcases Finset.mem_insert.mp hu₁ with rfl | hu₁v₂
      · rcases Finset.mem_insert.mp hv₁ with hvu | hv₁v₂
        · exact absurd hvu.symm hne₁
        · rw [Finset.mem_singleton.mp hv₁v₂]
      · rw [Finset.mem_singleton.mp hu₁v₂] at hne₁ ⊢
        rcases Finset.mem_insert.mp hv₁ with rfl | hv₁v₂
        · exact Sym2.eq_swap
        · exact absurd (Finset.mem_singleton.mp hv₁v₂).symm hne₁

private lemma cliqueFinset_three_top {V : Type*} [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).cliqueFinset 3 = (Finset.univ : Finset V).powersetCard 3 := by
  ext s
  simp only [mem_cliqueFinset_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact ⟨fun h ↦ h.card_eq, fun h ↦ ⟨fun _ _ _ _ hne ↦ hne, h⟩⟩

section TriangleEdgeFinset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finset of edges of the complete graph `K_V` whose endpoints both lie in `s : Finset V`. -/
def triangleEdgeFinset (s : Finset V) : Finset (⊤ : SimpleGraph V).edgeSet :=
  Finset.univ.filter fun e ↦ e.1.toFinset ⊆ s

/-- Definitional unfolding of `SimpleGraph.triangleEdgeFinset`. -/
lemma triangleEdgeFinset_def (s : Finset V) :
    triangleEdgeFinset s =
      Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ e.1.toFinset ⊆ s := by
  rfl

/-- Membership characterization of `SimpleGraph.triangleEdgeFinset`. -/
@[simp, grind =] lemma mem_triangleEdgeFinset_iff {s : Finset V}
    {e : (⊤ : SimpleGraph V).edgeSet} :
    e ∈ triangleEdgeFinset s ↔ e.1.toFinset ⊆ s := by
  rw [triangleEdgeFinset_def, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]

/-- The number of edges of `K_V` inside `s` is `(#s).choose 2`. -/
theorem card_triangleEdgeFinset (s : Finset V) :
    #(triangleEdgeFinset s) = (#s).choose 2 := by
  rw [← Finset.card_powersetCard 2 s]
  refine Finset.card_bij (fun e _ ↦ e.1.toFinset)
    (fun e he ↦ Finset.mem_powersetCard.mpr
      ⟨mem_triangleEdgeFinset_iff.mp he, card_toFinset_of_mem_top_edgeSet e⟩)
    (fun _ _ _ _ ↦ eq_of_toFinset_eq_of_mem_top_edgeSet) fun p hp ↦ ?_
  rcases Finset.mem_powersetCard.mp hp with ⟨hps, hpcard⟩
  rcases Finset.card_eq_two.mp hpcard with ⟨u, v, huv, rfl⟩
  refine ⟨⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr huv⟩, ?_, Sym2.toFinset_mk_eq⟩
  rwa [mem_triangleEdgeFinset_iff, Sym2.toFinset_mk_eq]

/-- For any subset `s` of size at least `2`, taking the union of the endpoint pairs of all edges in
`triangleEdgeFinset s` recovers `s`. -/
theorem biUnion_triangleEdgeFinset {s : Finset V} (hs : 2 ≤ #s) :
    (triangleEdgeFinset s).biUnion (fun e ↦ e.1.toFinset) = s := by
  ext u
  simp only [Finset.mem_biUnion, mem_triangleEdgeFinset_iff]
  refine ⟨fun ⟨_, hes, hue⟩ ↦ hes hue, fun hu ↦ ?_⟩
  have hpos : 0 < #(s.erase u) := by rw [Finset.card_erase_of_mem hu]; omega
  rcases Finset.card_pos.mp hpos with ⟨v, hv⟩
  rcases Finset.mem_erase.mp hv with ⟨hvu, hvs⟩
  refine ⟨⟨s(u, v), (⊤ : SimpleGraph V).mem_edgeSet.mpr hvu.symm⟩, ?_, ?_⟩ <;>
    rw [Sym2.toFinset_mk_eq]
  · exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hvs)
  · exact Finset.mem_insert_self u {v}

/-- `SimpleGraph.triangleEdgeFinset` is injective on vertex subsets of cardinality at least `2`. -/
theorem triangleEdgeFinset_injOn :
    Set.InjOn (triangleEdgeFinset (V := V)) {s : Finset V | 2 ≤ #s} := by
  intro s₁ hs₁ s₂ hs₂ hEq
  rw [← biUnion_triangleEdgeFinset hs₁, ← biUnion_triangleEdgeFinset hs₂, hEq]

end TriangleEdgeFinset

/-- The **triangle `3`-uniform hypergraph** on the edge set of `K_V`: its hyperedges are the
`3`-element edge sets of triangles `{u, v, w}` in `K_V`. -/
def triangleHypergraph (V : Type*) [Fintype V] [DecidableEq V] :
    TauCeti.UniformHypergraph 3 (⊤ : SimpleGraph V).edgeSet where
  edges := ((⊤ : SimpleGraph V).cliqueFinset 3).image triangleEdgeFinset
  edge_card f hf := by
    rcases Finset.mem_image.mp hf with ⟨s, hs, rfl⟩
    rw [card_triangleEdgeFinset, (mem_cliqueFinset_iff.mp hs).card_eq]
    rfl

/-- Definitional unfolding of `SimpleGraph.triangleHypergraph`. -/
lemma triangleHypergraph_def (V : Type*) [Fintype V] [DecidableEq V] :
    triangleHypergraph V =
      ⟨((⊤ : SimpleGraph V).cliqueFinset 3).image triangleEdgeFinset, fun f hf ↦ by
        rcases Finset.mem_image.mp hf with ⟨s, hs, rfl⟩
        rw [card_triangleEdgeFinset, (mem_cliqueFinset_iff.mp hs).card_eq]; rfl⟩ := by
  rfl

/-- Definitional characterization of the edge finset of `SimpleGraph.triangleHypergraph`. -/
lemma edges_triangleHypergraph (V : Type*) [Fintype V] [DecidableEq V] :
    (triangleHypergraph V).edges =
      ((⊤ : SimpleGraph V).cliqueFinset 3).image triangleEdgeFinset := by
  rfl

/-- The triangle `3`-uniform hypergraph on `K_V` has `(|V|).choose 3` hyperedges. -/
theorem card_edges_triangleHypergraph (V : Type*) [Fintype V] [DecidableEq V] :
    #(triangleHypergraph V).edges = (Fintype.card V).choose 3 := by
  rw [edges_triangleHypergraph, Finset.card_image_of_injOn]
  · rw [cliqueFinset_three_top, Finset.card_powersetCard, Finset.card_univ]
  · exact fun s₁ hs₁ s₂ hs₂ ↦ triangleEdgeFinset_injOn
      (show 2 ≤ #s₁ by rw [(mem_cliqueFinset_iff.mp hs₁).card_eq]; omega)
      (show 2 ≤ #s₂ by rw [(mem_cliqueFinset_iff.mp hs₂).card_eq]; omega)

private lemma card_top_edgeSet_eq_choose_two (V : Type*) [Fintype V] [DecidableEq V] :
    Fintype.card (⊤ : SimpleGraph V).edgeSet = (Fintype.card V).choose 2 := by
  rw [← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]

section TriangleHypergraphCodegree

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Membership characterization of `(triangleHypergraph V).edges`. -/
@[simp, grind =] lemma mem_edges_triangleHypergraph_iff
    {f : Finset (⊤ : SimpleGraph V).edgeSet} :
    f ∈ (triangleHypergraph V).edges ↔
      ∃ s : Finset V, #s = 3 ∧ triangleEdgeFinset s = f := by
  rw [edges_triangleHypergraph, Finset.mem_image]
  exact ⟨fun ⟨s, hs, hf⟩ ↦ ⟨s, (mem_cliqueFinset_iff.mp hs).card_eq, hf⟩,
    fun ⟨s, hs, hf⟩ ↦
      ⟨s, mem_cliqueFinset_iff.mpr ⟨fun _ _ _ _ hne ↦ hne, hs⟩, hf⟩⟩

private lemma codegree_triangleHypergraph_eq_card_filter
    (T : Finset (⊤ : SimpleGraph V).edgeSet) :
    (triangleHypergraph V).codegree T =
      #(((Finset.univ : Finset V).powersetCard 3).filter
        fun s ↦ T.biUnion (fun e ↦ e.1.toFinset) ⊆ s) := by
  rw [TauCeti.UniformHypergraph.codegree_def]
  symm
  let fn : (⊤ : SimpleGraph V).edgeSet → Finset V := fun e ↦ e.1.toFinset
  refine Finset.card_bij (fun s _ ↦ triangleEdgeFinset s) ?_ ?_ ?_
  · intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs3, hTs⟩
    refine Finset.mem_filter.mpr
      ⟨mem_edges_triangleHypergraph_iff.mpr ⟨s, (Finset.mem_powersetCard.mp hs3).2, rfl⟩,
        fun e heT ↦ mem_triangleEdgeFinset_iff.mpr
          ((Finset.subset_biUnion_of_mem fn heT).trans hTs)⟩
  · intro s₁ hs₁ s₂ hs₂ hEq
    have h1 : #s₁ = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₁).1).2
    have h2 : #s₂ = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hs₂).1).2
    exact triangleEdgeFinset_injOn (show 2 ≤ #s₁ by omega) (show 2 ≤ #s₂ by omega) hEq
  · intro f hf
    rcases Finset.mem_filter.mp hf with ⟨hfH, hTf⟩
    rcases mem_edges_triangleHypergraph_iff.mp hfH with ⟨s, hs, rfl⟩
    have hsub : T.biUnion fn ⊆ s :=
      Finset.biUnion_subset.mpr fun e heT ↦ mem_triangleEdgeFinset_iff.mp (hTf heT)
    exact ⟨s, Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs⟩, hsub⟩, rfl⟩

/-- Every single edge of `K_V` belongs to exactly `|V| - 2` triangles in `triangleHypergraph V`. -/
theorem codegree_triangleHypergraph_one {T : Finset (⊤ : SimpleGraph V).edgeSet}
    (hT : #T = 1) :
    (triangleHypergraph V).codegree T = Fintype.card V - 2 := by
  rcases Finset.card_eq_one.mp hT with ⟨e, rfl⟩
  rw [codegree_triangleHypergraph_eq_card_filter, Finset.singleton_biUnion]
  have hecard : #e.1.toFinset = 2 := card_toFinset_of_mem_top_edgeSet e
  have hbij :
      #(((Finset.univ : Finset V).powersetCard 3).filter (e.1.toFinset ⊆ ·)) =
        #(Finset.univ \ e.1.toFinset) := by
    symm
    refine Finset.card_bij (fun w _ ↦ insert w e.1.toFinset) ?_ ?_ ?_
    · intro w hw
      have hwnot : w ∉ e.1.toFinset := (Finset.mem_sdiff.mp hw).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.subset_insert w e.1.toFinset⟩
      rw [Finset.card_insert_of_notMem hwnot, hecard]
    · intro w₁ hw₁ w₂ _ hEq
      have hmem : w₁ ∈ insert w₂ e.1.toFinset :=
        hEq ▸ Finset.mem_insert_self w₁ e.1.toFinset
      exact (Finset.mem_insert.mp hmem).resolve_right (Finset.mem_sdiff.mp hw₁).2
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hs3, hes⟩
      have hsdiff : #(s \ e.1.toFinset) = 1 := by
        rw [Finset.card_sdiff_of_subset hes, (Finset.mem_powersetCard.mp hs3).2, hecard]
      rcases Finset.card_eq_one.mp hsdiff with ⟨w, hw⟩
      have hwnot : w ∉ e.1.toFinset :=
        (Finset.mem_sdiff.mp (hw ▸ Finset.mem_singleton_self w)).2
      refine ⟨w, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwnot⟩, ?_⟩
      rw [← Finset.union_singleton, ← hw, Finset.union_comm, Finset.sdiff_union_of_subset hes]
  rw [hbij, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hecard]

/-- Any two distinct edges of `K_V` lie together in at most `1` triangle. -/
theorem codegree_triangleHypergraph_two_le_one {T : Finset (⊤ : SimpleGraph V).edgeSet}
    (hT : #T = 2) :
    (triangleHypergraph V).codegree T ≤ 1 := by
  rw [codegree_triangleHypergraph_eq_card_filter]
  rcases Finset.card_eq_two.mp hT with ⟨e₁, e₂, hne, rfl⟩
  let fn : (⊤ : SimpleGraph V).edgeSet → Finset V := fun e ↦ e.1.toFinset
  set U : Finset V := ({e₁, e₂} : Finset (⊤ : SimpleGraph V).edgeSet).biUnion fn
  have hU3 : 3 ≤ #U := by
    have h1sub : e₁.1.toFinset ⊆ U :=
      Finset.subset_biUnion_of_mem fn (Finset.mem_insert_self e₁ {e₂})
    have h2sub : e₂.1.toFinset ⊆ U :=
      Finset.subset_biUnion_of_mem fn (Finset.mem_insert_of_mem (Finset.mem_singleton_self e₂))
    have hc1 := card_toFinset_of_mem_top_edgeSet e₁
    have hc2 := card_toFinset_of_mem_top_edgeSet e₂
    have hge2 : 2 ≤ #U := hc1 ▸ Finset.card_le_card h1sub
    by_contra! hlt
    have heq1 : e₁.1.toFinset = U := Finset.eq_of_subset_of_card_le h1sub (by omega)
    have heq2 : e₂.1.toFinset = U := Finset.eq_of_subset_of_card_le h2sub (by omega)
    exact hne (eq_of_toFinset_eq_of_mem_top_edgeSet (heq1.trans heq2.symm))
  have hsub : (((Finset.univ : Finset V).powersetCard 3).filter (U ⊆ ·)) ⊆ {U} := by
    intro s hs
    rcases Finset.mem_filter.mp hs with ⟨hs3, hUs⟩
    have hscard : #s = 3 := (Finset.mem_powersetCard.mp hs3).2
    exact Finset.mem_singleton.mpr (Finset.eq_of_subset_of_card_le hUs (by omega)).symm
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton U)

/-- Any three distinct edges of `K_V` lie together in at most `1` triangle. -/
theorem codegree_triangleHypergraph_three_le_one {T : Finset (⊤ : SimpleGraph V).edgeSet}
    (hT : #T = 3) :
    (triangleHypergraph V).codegree T ≤ 1 :=
  (triangleHypergraph V).codegree_le_one_of_card_eq hT

private lemma choose_two_cast_eq (n : ℕ) :
    ((n.choose 2 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  rcases n with _ | m
  · simp only [Nat.choose_zero_succ, Nat.cast_zero, zero_mul, zero_div]
  · have hnat : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have hreal : (2 : ℝ) * (((m + 1).choose 2 : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hnat
    push_cast at hreal ⊢
    linarith

private lemma choose_three_cast_eq {n : ℕ} (hn : 2 ≤ n) :
    ((n.choose 3 : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6 := by
  have hdesc : 6 * n.choose 3 = n * (n - 1) * (n - 2) := by
    have h := Nat.descFactorial_eq_factorial_mul_choose n 3
    rw [show Nat.factorial 3 = 6 by rfl, Nat.descFactorial_succ, Nat.descFactorial_succ,
      Nat.descFactorial_succ, Nat.descFactorial_zero, mul_one, Nat.sub_zero] at h
    rw [← h]; ring
  have hreal : (6 : ℝ) * ((n.choose 3 : ℕ) : ℝ) =
      (n : ℝ) * ((n - 1 : ℕ) : ℝ) * ((n - 2 : ℕ) : ℝ) := by exact_mod_cast hdesc
  rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn] at hreal
  push_cast at hreal
  linarith

/-- **Co-degree boundedness of the triangle hypergraph**: whenever `6 ≤ |V|`, the `3`-uniform
triangle hypergraph on the edge set of `K_V` is `(6, |V| ^ (-1 / 2))`-codegree bounded. -/
theorem isCodegreeBounded_triangleHypergraph (hV : 6 ≤ Fintype.card V) :
    (triangleHypergraph V).IsCodegreeBounded 6 ((Fintype.card V : ℝ) ^ (-(1 : ℝ) / 2)) := by
  rw [TauCeti.UniformHypergraph.isCodegreeBounded_iff]
  intro ℓ h1 h3 T hT
  rw [card_top_edgeSet_eq_choose_two, card_edges_triangleHypergraph]
  set n : ℕ := Fintype.card V
  have hn6 : (6 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hV
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  rw [choose_two_cast_eq, choose_three_cast_eq (by omega : 2 ≤ n)]
  have hℓ : ℓ = 1 ∨ ℓ = 2 ∨ ℓ = 3 := by omega
  rcases hℓ with rfl | rfl | rfl
  · rw [codegree_triangleHypergraph_one hT, Nat.sub_self, pow_zero, mul_one,
      show Fintype.card V = n from rfl, Nat.cast_sub (by omega : 2 ≤ n)]
    push_cast
    linarith [mul_nonneg (show 0 ≤ (n : ℝ) * ((n : ℝ) - 1) by nlinarith)
      (show 0 ≤ (n : ℝ) - 2 by linarith)]
  · rw [show (2 : ℕ) - 1 = 1 by rfl, pow_one]
    have hc : ((triangleHypergraph V).codegree T : ℝ) ≤ 1 := by
      exact_mod_cast codegree_triangleHypergraph_two_le_one hT
    have hsqrt : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * ((n : ℝ) - 2) := by
      have hsq : ((n : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 ≤ (2 * ((n : ℝ) - 2)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num; nlinarith
      nlinarith [Real.rpow_nonneg hnpos.le ((1 : ℝ) / 2)]
    have hstep : (1 : ℝ) / 2 ≤ (n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) - 2) := by
      have hprod := mul_le_mul_of_nonneg_left hsqrt (Real.rpow_nonneg hnpos.le (-(1 : ℝ) / 2))
      rw [← Real.rpow_add hnpos, show -(1 : ℝ) / 2 + 1 / 2 = 0 by norm_num,
        Real.rpow_zero] at hprod
      linarith
    calc ((triangleHypergraph V).codegree T : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ≤ 1 * ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_right hc (by nlinarith)
      _ = (n : ℝ) * ((n : ℝ) - 1) * (1 / 2) := by ring
      _ ≤ (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) ^ (-(1 : ℝ) / 2) * ((n : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_left hstep (by nlinarith)
      _ = 6 * (n : ℝ) ^ (-(1 : ℝ) / 2) *
            ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) := by ring
  · rw [show (3 : ℕ) - 1 = 2 by rfl]
    have hc : ((triangleHypergraph V).codegree T : ℝ) ≤ 1 := by
      exact_mod_cast codegree_triangleHypergraph_three_le_one hT
    have hpow2 : ((n : ℝ) ^ (-(1 : ℝ) / 2)) ^ (2 : ℕ) = (n : ℝ)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]
      norm_num
      exact Real.rpow_neg_one (n : ℝ)
    rw [hpow2, show 6 * (n : ℝ)⁻¹ * ((n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) / 6) =
      ((n : ℝ) - 1) * ((n : ℝ) - 2) by field_simp [hnpos.ne']]
    calc ((triangleHypergraph V).codegree T : ℝ) * ((n : ℝ) * ((n : ℝ) - 1) / 2)
        ≤ 1 * ((n : ℝ) * ((n : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_right hc (by nlinarith)
      _ ≤ ((n : ℝ) - 1) * ((n : ℝ) - 2) := by nlinarith

end TriangleHypergraphCodegree

end TriangleHypergraph

/-! ### Correspondence between edge finsets of `K_V` and simple graphs -/

section EdgeGraphCorrespondence

/-- The simple graph on `V` whose edge set is given by a finset `E` of edges of `K_V`. -/
def graphOfTopEdges {V : Type*} (E : Finset (⊤ : SimpleGraph V).edgeSet) : SimpleGraph V where
  Adj u v := ∃ h : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet, ⟨s(u, v), h⟩ ∈ E
  symm := ⟨fun u v ⟨h, hmem⟩ ↦ by
    have hswap : s(v, u) ∈ (⊤ : SimpleGraph V).edgeSet := by rwa [Sym2.eq_swap]
    refine ⟨hswap, ?_⟩
    convert hmem using 1
    exact Subtype.ext Sym2.eq_swap⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ ((⊤ : SimpleGraph V).mem_edgeSet.mp h) rfl⟩

/-- Definitional characterization of adjacency in `SimpleGraph.graphOfTopEdges`. -/
lemma graphOfTopEdges_def {V : Type*} (E : Finset (⊤ : SimpleGraph V).edgeSet) (u v : V) :
    (graphOfTopEdges E).Adj u v =
      (∃ h : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet, ⟨s(u, v), h⟩ ∈ E) := by
  rfl

/-- Adjacency characterization of `SimpleGraph.graphOfTopEdges`. -/
@[simp, grind =] lemma graphOfTopEdges_adj {V : Type*}
    {E : Finset (⊤ : SimpleGraph V).edgeSet} {u v : V} :
    (graphOfTopEdges E).Adj u v ↔
      ∃ h : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet, ⟨s(u, v), h⟩ ∈ E := by
  rfl

/-- The empty edge finset corresponds to the empty graph `⊥`. -/
@[simp, grind =] lemma graphOfTopEdges_bot {V : Type*} :
    graphOfTopEdges (∅ : Finset (⊤ : SimpleGraph V).edgeSet) = ⊥ := by
  ext u v; simp only [graphOfTopEdges_adj, Finset.notMem_empty, exists_false, bot_adj]

/-- `SimpleGraph.graphOfTopEdges` is monotone with respect to subset inclusion. -/
lemma graphOfTopEdges_mono {V : Type*} {E₁ E₂ : Finset (⊤ : SimpleGraph V).edgeSet}
    (h : E₁ ⊆ E₂) : graphOfTopEdges E₁ ≤ graphOfTopEdges E₂ := fun _ _ hadj ↦
  let ⟨he, hmem⟩ := graphOfTopEdges_adj.mp hadj
  graphOfTopEdges_adj.mpr ⟨he, h hmem⟩

variable {V : Type*} [DecidableEq V]

/-- Decidability of adjacency in `SimpleGraph.graphOfTopEdges E`. -/
instance instDecidableRelAdjGraphOfTopEdges (E : Finset (⊤ : SimpleGraph V).edgeSet) :
    DecidableRel (graphOfTopEdges E).Adj := fun u v ↦
  if h : s(u, v) ∈ (⊤ : SimpleGraph V).edgeSet then
    decidable_of_iff (⟨s(u, v), h⟩ ∈ E)
      ⟨fun hm ↦ graphOfTopEdges_adj.mpr ⟨h, hm⟩,
        fun hadj ↦ (graphOfTopEdges_adj.mp hadj).2⟩
  else
    isFalse fun hadj ↦ h (graphOfTopEdges_adj.mp hadj).1

/-- The finset of edges of `K_V` belonging to a finite simple graph `G`. -/
def topEdgesOfGraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (⊤ : SimpleGraph V).edgeSet :=
  Finset.univ.filter fun e ↦ e.1 ∈ G.edgeSet

/-- Definitional unfolding of `SimpleGraph.topEdgesOfGraph`. -/
lemma topEdgesOfGraph_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    topEdgesOfGraph G =
      Finset.univ.filter fun e : (⊤ : SimpleGraph V).edgeSet ↦ e.1 ∈ G.edgeSet := by
  rfl

/-- Membership characterization of `SimpleGraph.topEdgesOfGraph`. -/
@[simp, grind =] lemma mem_topEdgesOfGraph_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : (⊤ : SimpleGraph V).edgeSet} :
    e ∈ topEdgesOfGraph G ↔ e.1 ∈ G.edgeSet := by
  rw [topEdgesOfGraph_def, Finset.mem_filter, and_iff_right (Finset.mem_univ e)]

/-- Round-trip identity: `graphOfTopEdges (topEdgesOfGraph G) = G`. -/
@[simp, grind =] theorem graphOfTopEdges_topEdgesOfGraph [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : graphOfTopEdges (topEdgesOfGraph G) = G := by
  ext u v
  simp only [graphOfTopEdges_adj, mem_topEdgesOfGraph_iff, mem_edgeSet]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h.ne, h⟩⟩

/-- Round-trip identity: `topEdgesOfGraph (graphOfTopEdges E) = E`. -/
@[simp, grind =] theorem topEdgesOfGraph_graphOfTopEdges [Fintype V]
    (E : Finset (⊤ : SimpleGraph V).edgeSet) :
    topEdgesOfGraph (graphOfTopEdges E) = E := by
  ext ⟨e, he⟩
  rw [mem_topEdgesOfGraph_iff]
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet, graphOfTopEdges_adj]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨he, hm⟩⟩

/-- `SimpleGraph.topEdgesOfGraph` is monotone with respect to the subgraph order. -/
lemma topEdgesOfGraph_mono [Fintype V] {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G ≤ H) : topEdgesOfGraph G ⊆ topEdgesOfGraph H := fun _ he ↦
  mem_topEdgesOfGraph_iff H |>.mpr (edgeSet_mono h ((mem_topEdgesOfGraph_iff G).mp he))

/-- The universal finset of `K_V`-edges corresponds to the complete graph `⊤`. -/
@[simp, grind =] lemma graphOfTopEdges_univ [Fintype V] :
    graphOfTopEdges (Finset.univ : Finset (⊤ : SimpleGraph V).edgeSet) = ⊤ := by
  ext u v
  simp only [graphOfTopEdges_adj, Finset.mem_univ, exists_const_iff, and_true, mem_edgeSet,
    top_adj, nonempty_prop]

/-- Induced hyperedges of `triangleHypergraph V` on an edge subset `E` biject with triangles of
`graphOfTopEdges E`. -/
theorem card_edges_induce_triangleHypergraph [Fintype V]
    (E : Finset (⊤ : SimpleGraph V).edgeSet) [DecidableRel (graphOfTopEdges E).Adj] :
    #((triangleHypergraph V).induce E).edges = (graphOfTopEdges E).triangleCount := by
  rw [triangleCount_def]
  symm
  refine Finset.card_bij (fun s _ ↦ triangleEdgeFinset s) ?_ ?_ ?_
  · intro s hs
    rcases mem_cliqueFinset_iff.mp hs with ⟨hcl, hcard⟩
    refine TauCeti.UniformHypergraph.mem_induce_edges_iff.mpr
      ⟨mem_edges_triangleHypergraph_iff.mpr ⟨s, hcard, rfl⟩, fun ⟨e, htop⟩ he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hsub : ({u, v} : Finset V) ⊆ s := by
        simpa only [Sym2.toFinset_mk_eq] using mem_triangleEdgeFinset_iff.mp he
      have hu : u ∈ s := hsub (Finset.mem_insert_self u {v})
      have hv : v ∈ s := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      exact (graphOfTopEdges_adj.mp (hcl hu hv ((⊤ : SimpleGraph V).mem_edgeSet.mp htop))).2
  · exact fun s₁ hs₁ s₂ hs₂ ↦ triangleEdgeFinset_injOn
      (show 2 ≤ #s₁ by rw [(mem_cliqueFinset_iff.mp hs₁).card_eq]; omega)
      (show 2 ≤ #s₂ by rw [(mem_cliqueFinset_iff.mp hs₂).card_eq]; omega)
  · intro f hf
    rcases TauCeti.UniformHypergraph.mem_induce_edges_iff.mp hf with ⟨hfH, hfE⟩
    rcases mem_edges_triangleHypergraph_iff.mp hfH with ⟨s, hcard, rfl⟩
    refine ⟨s, mem_cliqueFinset_iff.mpr ⟨fun u hu v hv huv ↦ ?_, hcard⟩, rfl⟩
    refine graphOfTopEdges_adj.mpr ⟨(⊤ : SimpleGraph V).mem_edgeSet.mpr huv, hfE ?_⟩
    rw [mem_triangleEdgeFinset_iff, Sym2.toFinset_mk_eq]
    exact Finset.insert_subset hu (Finset.singleton_subset_iff.mpr hv)

/-- Weak independent sets of `triangleHypergraph V` are precisely the edge sets of triangle-free
simple graphs on `V`. -/
theorem isWeakIndep_triangleHypergraph_iff [Fintype V]
    (E : Finset (⊤ : SimpleGraph V).edgeSet) :
    (triangleHypergraph V).IsWeakIndep E ↔ (graphOfTopEdges E).CliqueFree 3 := by
  rw [← TauCeti.UniformHypergraph.isWeakIndep_induce_edges_eq_empty_iff,
    ← Finset.card_eq_zero, card_edges_induce_triangleHypergraph, triangleCount_eq_zero_iff]

end EdgeGraphCorrespondence

/-! ### Triangle graph container theorem -/

section TriangleContainerTheorem

/-- A finite family `ℱ` of simple graphs on `V` is a **`δ`-triangle container family** if every
container `F ∈ ℱ` has at most `δ * |V| ^ 3` triangles and every triangle-free graph `G` on `V`
is a subgraph of some `F ∈ ℱ`. -/
def IsTriangleContainerFamily {V : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (SimpleGraph V)) (δ : ℝ) : Prop :=
  (∀ F ∈ ℱ, ∀ [DecidableRel F.Adj],
    (F.triangleCount : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3) ∧
    (∀ G : SimpleGraph V, G.CliqueFree 3 → ∃ F ∈ ℱ, G ≤ F)

/-- Definitional unfolding of `SimpleGraph.IsTriangleContainerFamily`. -/
lemma isTriangleContainerFamily_def {V : Type*} [Fintype V] [DecidableEq V]
    (ℱ : Finset (SimpleGraph V)) (δ : ℝ) :
    IsTriangleContainerFamily ℱ δ =
      ((∀ F ∈ ℱ, ∀ [DecidableRel F.Adj],
          (F.triangleCount : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3) ∧
        (∀ G : SimpleGraph V, G.CliqueFree 3 → ∃ F ∈ ℱ, G ≤ F)) := by
  rfl

/-- Characterization of `SimpleGraph.IsTriangleContainerFamily`. -/
@[simp, grind =] lemma isTriangleContainerFamily_iff {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Finset (SimpleGraph V)} {δ : ℝ} :
    IsTriangleContainerFamily ℱ δ ↔
      (∀ F ∈ ℱ, ∀ [DecidableRel F.Adj],
        (F.triangleCount : ℝ) ≤ δ * (Fintype.card V : ℝ) ^ 3) ∧
        (∀ G : SimpleGraph V, G.CliqueFree 3 → ∃ F ∈ ℱ, G ≤ F) := by
  rfl

/-- Monotonicity of `IsTriangleContainerFamily` in the triangle-density parameter `δ`. -/
lemma IsTriangleContainerFamily.mono_delta {V : Type*} [Fintype V] [DecidableEq V]
    {ℱ : Finset (SimpleGraph V)} {δ₁ δ₂ : ℝ} (h : IsTriangleContainerFamily ℱ δ₁)
    (hδ : δ₁ ≤ δ₂) : IsTriangleContainerFamily ℱ δ₂ :=
  ⟨fun F hF _ ↦ (h.1 F hF).trans (mul_le_mul_of_nonneg_right hδ (by positivity)), h.2⟩

private lemma triangleCount_top_eq_choose_three (V : Type*) [Fintype V] [DecidableEq V]
    [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).triangleCount = (Fintype.card V).choose 3 := by
  rw [triangleCount_def, cliqueFinset_three_top, Finset.card_powersetCard, Finset.card_univ]

/-- Positive and negative non-vacuity witnesses for `IsTriangleContainerFamily` on `Fin 3` and
`Fin 4`: `{(⊤ : SimpleGraph (Fin 3))}` is a `(1 / 27)`-triangle container family but not a
`0`-triangle container family, and `{(⊤ : SimpleGraph (Fin 4))}` is a `(1 / 16)`-triangle
container family but not a `(1 / 17)`-triangle container family. -/
theorem exists_nontrivial_isTriangleContainerFamily_and_not_isTriangleContainerFamily :
    IsTriangleContainerFamily
        ({(⊤ : SimpleGraph (Fin 3))} : Finset (SimpleGraph (Fin 3))) (1 / 27) ∧
      ¬ IsTriangleContainerFamily
        ({(⊤ : SimpleGraph (Fin 3))} : Finset (SimpleGraph (Fin 3))) 0 ∧
      IsTriangleContainerFamily
        ({(⊤ : SimpleGraph (Fin 4))} : Finset (SimpleGraph (Fin 4))) (1 / 16) ∧
      ¬ IsTriangleContainerFamily
        ({(⊤ : SimpleGraph (Fin 4))} : Finset (SimpleGraph (Fin 4))) (1 / 17) := by
  refine ⟨⟨fun F hF _ ↦ ?_, fun _ _ ↦ ⟨⊤, Finset.mem_singleton_self _, le_top⟩⟩,
    fun h ↦ ?_,
    ⟨fun F hF _ ↦ ?_, fun _ _ ↦ ⟨⊤, Finset.mem_singleton_self _, le_top⟩⟩,
    fun h ↦ ?_⟩
  · obtain rfl := Finset.mem_singleton.mp hF
    rw [triangleCount_top_eq_choose_three, Fintype.card_fin]; norm_num
  · have h0 := h.1 ⊤ (Finset.mem_singleton_self _)
    rw [triangleCount_top_eq_choose_three, Fintype.card_fin] at h0; norm_num at h0
  · obtain rfl := Finset.mem_singleton.mp hF
    rw [triangleCount_top_eq_choose_three, Fintype.card_fin]; norm_num
  · have h0 := h.1 ⊤ (Finset.mem_singleton_self _)
    rw [triangleCount_top_eq_choose_three, Fintype.card_fin] at h0; norm_num at h0

private lemma succ_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => simp only [zero_add, pow_zero, le_refl]
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    rw [pow_succ]; omega

/-- **Triangle Graph Container Theorem** (Balogh–Morris–Samotij / Saxton–Thomason): for every
`δ > 0`, there exist `c > 0` and `n₀ : ℕ` such that every finite vertex type `V` with
`|V| ≥ n₀` admits a `δ`-triangle container family `ℱ` of size at most
`2 ^ (c * log |V| * |V| ^ (3 / 2))`. -/
theorem exists_triangleContainerFamily_log.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ ℱ : Finset (SimpleGraph V),
          (#ℱ : ℝ) ≤ (2 : ℝ) ^ (c * Real.log (Fintype.card V : ℝ) *
            (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) ∧
          IsTriangleContainerFamily ℱ δ := by
  rcases TauCeti.UniformHypergraph.exists_container_family.{u}
      (r := 3) (by omega) (K := 6) (by norm_num) hδ with ⟨C, hC, hfam⟩
  refine ⟨8 * C, by positivity, 6, fun V _ _ hV ↦ ?_⟩
  classical
  set n : ℕ := Fintype.card V
  set H := triangleHypergraph V
  set τ : ℝ := (n : ℝ) ^ (-(1 : ℝ) / 2)
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hnpos : (0 : ℝ) < (n : ℝ) := by linarith
  have hτ1 : τ ≤ 1 :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)).trans_eq (Real.rpow_zero _)
  rcases hfam H (Real.rpow_pos_of_pos hnpos _) hτ1 (isCodegreeBounded_triangleHypergraph hV) with
    ⟨𝒞, hcov, hedge, hcard⟩
  refine ⟨𝒞.image graphOfTopEdges, ?_, ?_⟩
  · set N : ℕ := Fintype.card (⊤ : SimpleGraph V).edgeSet
    set k : ℕ := ⌊C * τ * (N : ℝ)⌋₊
    have hN_eq : N = n.choose 2 := card_top_edgeSet_eq_choose_two V
    have hN2 : 2 ≤ N :=
      hN_eq ▸ (show 2 ≤ (6 : ℕ).choose 2 by decide).trans (Nat.choose_le_choose 2 hV)
    have hN_le_sq : N ≤ n ^ 2 := by
      have h2N : 2 * n.choose 2 = n * (n - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
      have hmul : n * (n - 1) ≤ n ^ 2 := sq n ▸ Nat.mul_le_mul_left n (Nat.sub_le n 1)
      omega
    have hcard_nat : #(𝒞.image graphOfTopEdges) ≤ n ^ (4 * k) := by
      calc #(𝒞.image graphOfTopEdges)
          ≤ #𝒞 := Finset.card_image_le
        _ ≤ ∑ j ∈ Finset.range (k + 1), N.choose j := hcard
        _ ≤ (k + 1) * N ^ k := sum_choose_le_mul_pow (by omega) k
        _ ≤ 2 ^ k * N ^ k := Nat.mul_le_mul_right _ (succ_le_two_pow k)
        _ ≤ N ^ k * N ^ k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hN2 k)
        _ = N ^ (2 * k) := by rw [← pow_add, two_mul]
        _ ≤ (n ^ 2) ^ (2 * k) := Nat.pow_le_pow_left hN_le_sq (2 * k)
        _ = n ^ (4 * k) := by rw [← pow_mul]; ring_nf
    have hk_le : (k : ℝ) ≤ C * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      have hN_real : (N : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hN_le_sq
      have hpow : τ * (n : ℝ) ^ 2 = (n : ℝ) ^ ((3 : ℝ) / 2) := by
        change (n : ℝ) ^ (-(1 : ℝ) / 2) * (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ ((3 : ℝ) / 2)
        rw [← Real.rpow_natCast, ← Real.rpow_add hnpos]; norm_num
      calc (k : ℝ) ≤ C * τ * (N : ℝ) := Nat.floor_le (by positivity)
        _ ≤ C * τ * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hN_real (by positivity)
        _ = C * (τ * (n : ℝ) ^ 2) := by ring
        _ = C * (n : ℝ) ^ ((3 : ℝ) / 2) := by rw [hpow]
    have hlog2 := half_le_log_two
    have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have hpow_le_two :
        ((n ^ (4 * k) : ℕ) : ℝ) ≤ (2 : ℝ) ^ (8 * (k : ℝ) * Real.log (n : ℝ)) := by
      have hcast :
          ((n ^ (4 * k) : ℕ) : ℝ) = Real.exp (Real.log (n : ℝ) * (4 * (k : ℝ))) := by
        push_cast; rw [← Real.rpow_natCast, Real.rpow_def_of_pos hnpos]; push_cast; ring_nf
      rw [hcast, Real.rpow_def_of_pos (by positivity)]
      exact Real.exp_le_exp.mpr
        (by nlinarith [show 0 ≤ Real.log (n : ℝ) * (4 * (k : ℝ)) by positivity])
    have hexp_le :
        8 * (k : ℝ) * Real.log (n : ℝ) ≤
          (8 * C) * Real.log (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by
      calc 8 * (k : ℝ) * Real.log (n : ℝ)
          ≤ 8 * (C * (n : ℝ) ^ ((3 : ℝ) / 2)) * Real.log (n : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk_le (by norm_num)) hlogn_nn
        _ = (8 * C) * Real.log (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2) := by ring
    calc (#(𝒞.image graphOfTopEdges) : ℝ)
        ≤ ((n ^ (4 * k) : ℕ) : ℝ) := by exact_mod_cast hcard_nat
      _ ≤ (2 : ℝ) ^ (8 * (k : ℝ) * Real.log (n : ℝ)) := hpow_le_two
      _ ≤ (2 : ℝ) ^ ((8 * C) * Real.log (n : ℝ) * (n : ℝ) ^ ((3 : ℝ) / 2)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le
  · refine ⟨fun F hF _ ↦ ?_, fun G hG ↦ ?_⟩
    · rcases Finset.mem_image.mp hF with ⟨A, hA, rfl⟩
      calc ((graphOfTopEdges A).triangleCount : ℝ)
          = (#(H.induce A).edges : ℝ) := by
            exact_mod_cast (card_edges_induce_triangleHypergraph A).symm
        _ ≤ δ * (#H.edges : ℝ) := hedge A hA
        _ = δ * ((n.choose 3 : ℕ) : ℝ) := by rw [card_edges_triangleHypergraph]
        _ ≤ δ * (n : ℝ) ^ 3 :=
            mul_le_mul_of_nonneg_left (by exact_mod_cast choose_le_pow n 3) hδ.le
    · have hind : H.IsWeakIndep (topEdgesOfGraph G) := by
        rwa [isWeakIndep_triangleHypergraph_iff, graphOfTopEdges_topEdgesOfGraph]
      rcases hcov (topEdgesOfGraph G) hind with ⟨A, hA, hGA⟩
      refine ⟨graphOfTopEdges A, Finset.mem_image_of_mem graphOfTopEdges hA, ?_⟩
      simpa only [graphOfTopEdges_topEdgesOfGraph] using graphOfTopEdges_mono hGA

/-- **Triangle Graph Container Theorem (base-2 logarithm form)**: for every `δ > 0`, there
exist `c > 0` and `n₀ : ℕ` such that every finite vertex type `V` with `|V| ≥ n₀` admits a
`δ`-triangle container family `ℱ` of size at most `2 ^ (c * logb 2 |V| * |V| ^ (3 / 2))`. -/
theorem exists_triangleContainerFamily_logb.{u} {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ ℱ : Finset (SimpleGraph V),
          (#ℱ : ℝ) ≤ (2 : ℝ) ^ (c * Real.logb 2 (Fintype.card V : ℝ) *
            (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) ∧
          IsTriangleContainerFamily ℱ δ := by
  rcases exists_triangleContainerFamily_log.{u} hδ with ⟨c, hc, n₀, hcont⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨c * Real.log 2, mul_pos hc hlog2, n₀, fun V _ _ hV ↦ ?_⟩
  rcases hcont V hV with ⟨ℱ, hcard, hfam⟩
  refine ⟨ℱ, ?_, hfam⟩
  have heq : c * Real.log 2 * Real.logb 2 (Fintype.card V : ℝ) =
      c * Real.log (Fintype.card V : ℝ) := by
    rw [Real.logb]; field_simp [hlog2.ne']
  rwa [heq]

/-- **Combined logarithmic and quadratic-exponent triangle container theorem**: for every `δ > 0`
and `ε > 0`, there exist `c > 0` and `n₀ : ℕ` such that every finite vertex type `V` with
`|V| ≥ n₀` admits a `δ`-triangle container family `ℱ` satisfying both
`#ℱ ≤ 2 ^ (c * log |V| * |V| ^ (3 / 2))` and `#ℱ ≤ 2 ^ (ε * |V| ^ 2)`. -/
theorem exists_triangleContainerFamily_log_and_le_two_rpow_sq.{u} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ c > 0, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ ℱ : Finset (SimpleGraph V),
          (#ℱ : ℝ) ≤ (2 : ℝ) ^ (c * Real.log (Fintype.card V : ℝ) *
            (Fintype.card V : ℝ) ^ ((3 : ℝ) / 2)) ∧
          (#ℱ : ℝ) ≤ (2 : ℝ) ^ (ε * (Fintype.card V : ℝ) ^ 2) ∧
          IsTriangleContainerFamily ℱ δ := by
  rcases exists_triangleContainerFamily_log.{u} hδ with ⟨c, hc, n₁, hcont⟩
  refine ⟨c, hc, max (max n₁ 1) ⌈(4 * c / ε) ^ 4⌉₊, fun V _ _ hV ↦ ?_⟩
  have hn1 : n₁ ≤ Fintype.card V := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hV
  have h1 : 1 ≤ Fintype.card V := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hV
  have hceil : ⌈(4 * c / ε) ^ 4⌉₊ ≤ Fintype.card V := le_trans (le_max_right _ _) hV
  rcases hcont V hn1 with ⟨ℱ, hcard, hfam⟩
  refine ⟨ℱ, hcard, ?_, hfam⟩
  have hx1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
  have hx : (4 * c / ε) ^ 4 ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  exact hcard.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_log_mul_rpow_three_halves_le_mul_sq hc.le hε hx1 hx))

/-- **Quadratic-exponent triangle container theorem**: for every `δ > 0` and `ε > 0`, there
exists `n₀ : ℕ` such that every finite vertex type `V` with `|V| ≥ n₀` admits a
`δ`-triangle container family `ℱ` of size at most `2 ^ (ε * |V| ^ 2)`. -/
theorem exists_triangleContainerFamily_le_two_rpow_sq.{u} {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
        ∃ ℱ : Finset (SimpleGraph V),
          (#ℱ : ℝ) ≤ (2 : ℝ) ^ (ε * (Fintype.card V : ℝ) ^ 2) ∧
          IsTriangleContainerFamily ℱ δ := by
  rcases exists_triangleContainerFamily_log_and_le_two_rpow_sq.{u} hδ hε with
    ⟨_, _, n₀, hcont⟩
  exact ⟨n₀, fun V _ _ hV ↦ let ⟨ℱ, _, hsq, hfam⟩ := hcont V hV; ⟨ℱ, hsq, hfam⟩⟩

end TriangleContainerTheorem

end SimpleGraph
