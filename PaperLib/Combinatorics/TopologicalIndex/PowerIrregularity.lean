/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Irregularity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Tactic

/-!
# Total Power $\sigma$-Irregularity of Graphs and Sequences

Unified (under standard Lean axioms) theory of the total $p$-power pair deviation $D_t^p(f)$ on
sequences $f : V \to \mathbb{N}$ and total $p$-power $\sigma$-irregularity $\sigma_t^p(G)$ on
finite simple graphs `G : SimpleGraph V` (`[Fintype V] [DecidableRel G.Adj]`):

1. **Total $p$-power pair deviation**: `SimpleGraph.pairPowerDeviation`
   ($D_t^p(f) = \sum_{\{u, v\} \in E(K_V)} |f(u) - f(v)|^p$) with nonnegativity, ordered-pair
   factorization $2\,D_t^p(f) = \sum_{u, v} |f(u) - f(v)|^p$ (for $p > 0$), bijection invariance
   `Equiv.pairPowerDeviation_eq`, exponent monotonicity, and constant-shift invariance.
2. **Total $p$-power $\sigma$-irregularity**: `SimpleGraph.sigmaTotalPowerIrregularity`
   ($\sigma_t^p(G) = D_t^p(\deg_G)$) with `DecidableRel` congruence, `Iso` invariance, quadratic
   specialization $\sigma_t^2(G) = \sigma_t(G)$, complement invariance
   $\sigma_t^p(\overline{G}) = \sigma_t^p(G)$ (for $p \ge 0$), vanishing on
   `⊥`/`⊤`/subsingleton/regular graphs (for $p > 0$), regularity characterization
   $\sigma_t^p(G) = 0 \iff G.\mathrm{IsRegular}$ (for $p > 0$), and global spread upper bound
   $\sigma_t^p(G) \le \binom{|V|}{2}(\Delta(G) - \delta(G))^p$ (for $p \ge 0$).
3. **Ordered-pair, value-class partition, and pair-counting bounds**: `Fin`-indexed ordered sums
   (`pairPowerDeviation_fin`), strict value-order factorization
   (`pairPowerDeviation_eq_sum_diff_lt`), value-class and degree-class partition identities
   (`pairPowerDeviation_eq_sum_valueClasses`, `sigmaTotalPowerIrregularity_eq_sum_degreeClasses`),
   and distinct-pair cardinality lower bounds
   (`card_distinct_degree_pairs_le_sigmaTotalPowerIrregularity` and strict separation when
   $|d_u - d_v| \ge 2$).
4. **Graph families and the subdivided claw $Y_n$**: exact closed forms on path graphs
   (`sigmaTotalPowerIrregularity_pathGraph_of_three_le`,
   `sigmaTotalPowerIrregularity_pathGraph_of_le_two`), star graphs
   (`sigmaTotalPowerIrregularity_starGraph_center`, `sigmaTotalPowerIrregularity_starGraph`), and
   the subdivided claw `SimpleGraph.subdividedClawFin` ($Y_n$, proved to be a tree for
   $n \ge 4$ with $\sigma_t^p(Y_n) = (4n - 16) + 3 \cdot 2^p$).
5. **Concrete `[Nontrivial]` and sharpness witnesses**: explicit evaluations on `pathGraph 4`
   at $p = 1/2$, `subdividedClawFin 5`, disconnected complement separation
   `(starGraph (0 : Fin 4))ᶜ`, and the $p = 0$ counterexample on `⊤ : SimpleGraph (Fin 3)`.

## Main declarations

- `SimpleGraph.pairPowerDeviation`, `SimpleGraph.pairPowerDeviation_def`,
  `SimpleGraph.pairPowerDeviation_eq_sum_top_edgeFinset`, `SimpleGraph.pairPowerDeviation_nonneg`,
  `SimpleGraph.two_mul_pairPowerDeviation_eq_sum_pairs`, `SimpleGraph.Equiv.pairPowerDeviation_eq`,
  `SimpleGraph.pairPowerDeviation_congr`.
- `SimpleGraph.sigmaTotalPowerIrregularity`, `SimpleGraph.sigmaTotalPowerIrregularity_def`,
  `SimpleGraph.sigmaTotalPowerIrregularity_congr_decidable`,
  `SimpleGraph.sigmaTotalPowerIrregularity_nonneg`,
  `SimpleGraph.two_mul_sigmaTotalPowerIrregularity_eq_sum_pairs`,
  `SimpleGraph.Iso.sigmaTotalPowerIrregularity_eq`, `SimpleGraph.sigmaTotalPowerIrregularity_two`,
  `SimpleGraph.sigmaTotalPowerIrregularity_compl`, `SimpleGraph.sigmaTotalPowerIrregularity_bot`,
  `SimpleGraph.sigmaTotalPowerIrregularity_top`,
  `SimpleGraph.IsRegularOfDegree.sigmaTotalPowerIrregularity_eq_zero`,
  `SimpleGraph.IsRegular.sigmaTotalPowerIrregularity_eq_zero`,
  `SimpleGraph.sigmaTotalPowerIrregularity_eq_zero_iff_isRegular`.
- `SimpleGraph.pairPowerDeviation_eq_sum_lt`, `SimpleGraph.pairPowerDeviation_fin`,
  `SimpleGraph.pairPowerDeviation_eq_sum_diff_lt`,
  `SimpleGraph.pairPowerDeviation_eq_sum_valueClasses`,
  `SimpleGraph.sigmaTotalPowerIrregularity_eq_sum_degreeClasses`,
  `SimpleGraph.card_distinct_pairs_le_pairPowerDeviation`,
  `SimpleGraph.card_distinct_degree_pairs_le_sigmaTotalPowerIrregularity`,
  `SimpleGraph.card_distinct_degree_pairs_lt_sigmaTotalPowerIrregularity`.
- `SimpleGraph.sigmaTotalPowerIrregularity_pathGraph_of_three_le`,
  `SimpleGraph.sigmaTotalPowerIrregularity_pathGraph_of_le_two`,
  `SimpleGraph.sigmaTotalPowerIrregularity_starGraph_center`,
  `SimpleGraph.sigmaTotalPowerIrregularity_starGraph`,
  `SimpleGraph.subdividedClawFin`, `SimpleGraph.isTree_subdividedClawFin`,
  `SimpleGraph.degree_subdividedClawFin`,
  `SimpleGraph.sigmaTotalPowerIrregularity_subdividedClawFin`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 0. Shared Private Helpers -/

section PowerIrregularityHelpers

private lemma one_le_abs_sub_cast_of_ne {a b : ℕ} (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))]
    have h1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    linarith
  · rw [abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hgt))]
    have h1 : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    linarith

private lemma one_le_abs_sub_rpow_of_ne {a b : ℕ} {p : ℝ} (hp : 0 ≤ p) (hab : a ≠ b) :
    (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| ^ p :=
  Real.one_le_rpow (one_le_abs_sub_cast_of_ne hab) hp

private lemma sum_filter_prod_eq_nested {V : Type*} [Fintype V] (R : V → V → Prop)
    [DecidableRel R] (w : V → V → ℝ) :
    ∑ q ∈ Finset.univ.filter (fun q : V × V ↦ R q.1 q.2), w q.1 q.2 =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ R u v), w u v := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_filter _ _).symm

private lemma isRegular_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) : (pathGraph n).IsRegular := by
  interval_cases n
  · exact (pathGraph 0).isRegular_iff.mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩
  · exact (pathGraph 1).isRegular_iff.mpr ⟨0, fun u ↦ by fin_cases u; decide⟩
  · exact (pathGraph 2).isRegular_iff.mpr ⟨1, fun u ↦ by fin_cases u <;> decide⟩

private lemma degree_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨0, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
    ext v; rw [mem_neighborFinset, pathGraph_adj]
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hnb, Finset.card_singleton]

private lemma degree_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (pathGraph n).degree ⟨n - 1, by omega⟩ = 1 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
    ext v; rw [mem_neighborFinset, pathGraph_adj]
    simp only [Finset.mem_singleton, Fin.ext_iff]; omega
  rw [hnb, Finset.card_singleton]

private lemma degree_pathGraph_interior {n : ℕ} {u : Fin n} (hu₀ : 0 < u.val)
    (hu₁ : u.val < n - 1) : (pathGraph n).degree u = 2 := by
  rw [← (pathGraph n).card_neighborFinset_eq_degree]
  have hnb : (pathGraph n).neighborFinset u =
      {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
    ext v; rw [mem_neighborFinset, pathGraph_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have hne : (⟨u.val - 1, by omega⟩ : Fin n) ≠ ⟨u.val + 1, by omega⟩ := fun h ↦ by
    have hval := congrArg Fin.val h; dsimp at hval; omega
  rw [hnb, Finset.card_pair hne]

end PowerIrregularityHelpers

/-! ### 1. Total $p$-Power Pair Deviation -/

section PairPowerDeviation
variable {V W : Type*}

/-- The **total $p$-power pair deviation**
$D_t^p(f) = \sum_{\{u, v\} \in E(K_V)} |f(u) - f(v)|^p$ of a natural-valued vertex function
`f : V → ℕ`, defined without `[DecidableEq V]` via `(⊤ : SimpleGraph V).symEdgeWeightSum`. -/
noncomputable def pairPowerDeviation [Fintype V] (p : ℝ) (f : V → ℕ) : ℝ :=
  let _ := Classical.decEq V
  (⊤ : SimpleGraph V).symEdgeWeightSum (fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p)
    (fun _ _ ↦ by rw [abs_sub_comm])

/-- Definitional unfolding of `SimpleGraph.pairPowerDeviation`. -/
theorem pairPowerDeviation_def [Fintype V] (p : ℝ) (f : V → ℕ) :
    pairPowerDeviation p f =
      let _ := Classical.decEq V
      (⊤ : SimpleGraph V).symEdgeWeightSum (fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p)
        (fun _ _ ↦ by rw [abs_sub_comm]) := rfl

/-- Evaluation of `SimpleGraph.pairPowerDeviation` as a `Finset.sum` over
`(⊤ : SimpleGraph V).edgeFinset`. -/
theorem pairPowerDeviation_eq_sum_top_edgeFinset [Fintype V] [DecidableEq V]
    (p : ℝ) (f : V → ℕ) :
    pairPowerDeviation p f =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p,
          fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e := by
  rw [pairPowerDeviation_def]
  have hdec : Classical.decEq V = ‹DecidableEq V› := Subsingleton.elim _ _
  dsimp only; rw [hdec, edgeWeightSum_def]

/-- Congruence of `SimpleGraph.pairPowerDeviation` under pointwise equality. -/
theorem pairPowerDeviation_congr [Fintype V] (p : ℝ) {f g : V → ℕ} (h : ∀ v, f v = g v) :
    pairPowerDeviation p f = pairPowerDeviation p g := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset, pairPowerDeviation_eq_sum_top_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with | _ u v => simp [h u, h v]

/-- Complementation / reflection invariance of `SimpleGraph.pairPowerDeviation` under
`v ↦ c - f v` whenever `f v ≤ c` everywhere. -/
theorem pairPowerDeviation_const_sub [Fintype V] (p : ℝ) {f : V → ℕ} {c : ℕ}
    (h : ∀ v, f v ≤ c) :
    pairPowerDeviation p (fun v ↦ c - f v) = pairPowerDeviation p f := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset, pairPowerDeviation_eq_sum_top_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change |((c - f u : ℕ) : ℝ) - ((c - f v : ℕ) : ℝ)| ^ p = |(f u : ℝ) - (f v : ℝ)| ^ p
    rw [Nat.cast_sub (h u), Nat.cast_sub (h v),
      show ((c : ℝ) - (f u : ℝ)) - ((c : ℝ) - (f v : ℝ)) = -((f u : ℝ) - (f v : ℝ)) by ring,
      abs_neg]

/-- Unconditional nonnegativity of `SimpleGraph.pairPowerDeviation` for every `p : ℝ`. -/
theorem pairPowerDeviation_nonneg [Fintype V] (p : ℝ) (f : V → ℕ) :
    0 ≤ pairPowerDeviation p f := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset]
  exact Finset.sum_nonneg fun e _ ↦ by
    induction e using Sym2.ind with | _ u v => exact Real.rpow_nonneg (abs_nonneg _) p

/-- At `p = 0`, `pairPowerDeviation 0 f` counts all pairs in `K_V` (`0 ^ 0 = 1`). -/
theorem pairPowerDeviation_zero [Fintype V] (f : V → ℕ) :
    pairPowerDeviation 0 f = (((Fintype.card V).choose 2 : ℕ) : ℝ) := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset]
  have h1 : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
      ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ (0 : ℝ),
        fun _ _ ↦ congrArg (· ^ (0 : ℝ)) (abs_sub_comm _ _)⟩ e =
      ∑ _e ∈ (⊤ : SimpleGraph V).edgeFinset, (1 : ℝ) :=
    Finset.sum_congr rfl fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => simp [Real.rpow_zero]
  rw [h1, Finset.sum_const, card_edgeFinset_top_eq_card_choose_two, nsmul_eq_mul, mul_one]

/-- On a subsingleton vertex type, `pairPowerDeviation p f = 0` for all `p : ℝ`. -/
theorem pairPowerDeviation_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (p : ℝ) (f : V → ℕ) : pairPowerDeviation p f = 0 := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset]
  exact Finset.sum_eq_zero fun e he ↦ by
    induction e using Sym2.ind with | _ u v => simp [Subsingleton.elim u v] at he

/-- Ordered-pair identity for `0 < p`:
`2 * pairPowerDeviation p f = ∑ u, ∑ v, |f u - f v| ^ p`. -/
theorem two_mul_pairPowerDeviation_eq_sum_pairs [Fintype V] {p : ℝ} (hp : 0 < p) (f : V → ℕ) :
    2 * pairPowerDeviation p f = ∑ u : V, ∑ v : V, |(f u : ℝ) - (f v : ℝ)| ^ p := by
  classical
  let φ : Sym2 V → ℝ := Sym2.lift
    ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p, fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩
  have hite : ∑ u : V, ∑ v : V, |(f u : ℝ) - (f v : ℝ)| ^ p =
      ∑ u : V, ∑ v : V, if (⊤ : SimpleGraph V).Adj u v then |(f u : ℝ) - (f v : ℝ)| ^ p else 0 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rcases eq_or_ne u v with rfl | huv <;> simp [Real.zero_rpow hp.ne', *]
  have hdart : ∑ u : V, ∑ v : V,
        (if (⊤ : SimpleGraph V).Adj u v then |(f u : ℝ) - (f v : ℝ)| ^ p else 0) =
      ∑ d : (⊤ : SimpleGraph V).Dart, φ d.edge := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
    refine Finset.sum_bij
      (fun q hq ↦ (⟨q, (Finset.mem_filter.mp hq).2⟩ : (⊤ : SimpleGraph V).Dart))
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Dart.toProd h)
      (fun d _ ↦ ⟨d.toProd, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d.adj⟩, rfl⟩)
      fun _ _ ↦ rfl
  have hfiber : ∑ d : (⊤ : SimpleGraph V).Dart, φ d.edge =
      2 * ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, φ e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := (⊤ : SimpleGraph V).edgeFinset)
      (fun d _ ↦ (⊤ : SimpleGraph V).mem_edgeFinset.mpr d.edge_mem), Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [Finset.sum_congr rfl (fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]), Finset.sum_const,
      (⊤ : SimpleGraph V).dart_edge_fiber_card e ((⊤ : SimpleGraph V).mem_edgeFinset.mp he),
      nsmul_eq_mul, Nat.cast_ofNat]
  rw [hite, hdart, hfiber, ← pairPowerDeviation_eq_sum_top_edgeFinset]

/-- Bijective reindexing invariance of `SimpleGraph.pairPowerDeviation`. -/
theorem Equiv.pairPowerDeviation_eq [Fintype V] [Fintype W] (e : V ≃ W) (p : ℝ) (f : W → ℕ) :
    pairPowerDeviation p (f ∘ e) = pairPowerDeviation p f := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset, pairPowerDeviation_eq_sum_top_edgeFinset]
  refine Finset.sum_bij (fun a _ ↦ Sym2.map e a)
    (fun a ha ↦ (⊤ : SimpleGraph W).mem_edgeFinset.mpr <| by
      induction a using Sym2.ind with
      | _ u v => exact e.injective.ne ((⊤ : SimpleGraph V).mem_edgeFinset.mp ha))
    (fun _ _ _ _ h ↦ Sym2.map.injective e.injective h)
    (fun b hb ↦ ⟨Sym2.map e.symm b, (⊤ : SimpleGraph V).mem_edgeFinset.mpr <| by
      induction b using Sym2.ind with
      | _ u v => exact e.symm.injective.ne ((⊤ : SimpleGraph W).mem_edgeFinset.mp hb),
      by induction b using Sym2.ind with | _ u v => simp⟩)
    (fun a _ ↦ by induction a using Sym2.ind with | _ u v => rfl)

/-- For `p > 0`, `pairPowerDeviation p f = 0` holds iff `f` is constant on `V`. -/
theorem pairPowerDeviation_eq_zero_iff_forall_eq [Fintype V] {p : ℝ} (hp : 0 < p) (f : V → ℕ) :
    pairPowerDeviation p f = 0 ↔ ∀ u v : V, f u = f v := by
  classical
  rw [pairPowerDeviation_eq_sum_top_edgeFinset,
    Finset.sum_eq_zero_iff_of_nonneg fun e _ ↦ by
      induction e using Sym2.ind with | _ u v => exact Real.rpow_nonneg (abs_nonneg _) p]
  refine ⟨fun h u v ↦ ?_, fun h e _ ↦ ?_⟩
  · rcases eq_or_ne u v with rfl | huv
    · rfl
    · have hzero : |(f u : ℝ) - (f v : ℝ)| ^ p = 0 :=
        h s(u, v) ((⊤ : SimpleGraph V).mem_edgeFinset.mpr huv)
      rw [Real.rpow_eq_zero (abs_nonneg _) hp.ne', abs_eq_zero, sub_eq_zero, Nat.cast_inj] at hzero
      exact hzero
  · induction e using Sym2.ind with
    | _ u v =>
      change |(f u : ℝ) - (f v : ℝ)| ^ p = 0
      rw [h u v, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- Exponent monotonicity of `SimpleGraph.pairPowerDeviation` for positive exponents `0 < p ≤ q`. -/
theorem pairPowerDeviation_le_of_le [Fintype V] {p q : ℝ} (hp : 0 < p)
    (hpq : p ≤ q) (f : V → ℕ) :
    pairPowerDeviation p f ≤ pairPowerDeviation q f := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  rw [pairPowerDeviation_eq_sum_top_edgeFinset, pairPowerDeviation_eq_sum_top_edgeFinset]
  refine Finset.sum_le_sum fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change |(f u : ℝ) - (f v : ℝ)| ^ p ≤ |(f u : ℝ) - (f v : ℝ)| ^ q
    rcases eq_or_ne (f u) (f v) with huv | huv
    · simp [huv, Real.zero_rpow hp.ne', Real.zero_rpow hq.ne']
    · exact Real.rpow_le_rpow_of_exponent_le (one_le_abs_sub_cast_of_ne huv) hpq

end PairPowerDeviation

/-! ### 2. Total $p$-Power $\sigma$-Irregularity and Basic Invariances -/

section SigmaTotalPowerIrregularity
variable {V W : Type*}

/-- The **total $p$-power $\sigma$-irregularity**
$\sigma_t^p(G) = \sum_{\{u, v\} \in E(K_V)} |d_u - d_v|^p$ of a finite simple graph `G`. -/
noncomputable def sigmaTotalPowerIrregularity [Fintype V] (p : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℝ :=
  pairPowerDeviation p fun u ↦ G.degree u

/-- Definitional unfolding of `SimpleGraph.sigmaTotalPowerIrregularity`. -/
theorem sigmaTotalPowerIrregularity_def [Fintype V] (p : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalPowerIrregularity p = pairPowerDeviation p fun u ↦ G.degree u := rfl

/-- Evaluation of `SimpleGraph.sigmaTotalPowerIrregularity` as a `Finset.sum` over
`(⊤ : SimpleGraph V).edgeFinset`. -/
theorem sigmaTotalPowerIrregularity_eq_sum_top_edgeFinset [Fintype V] [DecidableEq V]
    (p : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.sigmaTotalPowerIrregularity p =
      ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ p,
          fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e :=
  pairPowerDeviation_eq_sum_top_edgeFinset p fun u ↦ G.degree u

/-- Proof-irrelevance congruence over `[DecidableRel G.Adj]` instances. -/
theorem sigmaTotalPowerIrregularity_congr_decidable [Fintype V] (p : ℝ) (G : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel G.Adj) :
    @sigmaTotalPowerIrregularity V _ p G inst₁ = @sigmaTotalPowerIrregularity V _ p G inst₂ := by
  obtain rfl : inst₁ = inst₂ := Subsingleton.elim _ _; rfl

/-- Nonnegativity of `SimpleGraph.sigmaTotalPowerIrregularity` for every `0 ≤ p`. -/
theorem sigmaTotalPowerIrregularity_nonneg [Fintype V] (p : ℝ) (G : SimpleGraph V)
    [DecidableRel G.Adj] : 0 ≤ G.sigmaTotalPowerIrregularity p :=
  pairPowerDeviation_nonneg p fun u ↦ G.degree u

/-- Ordered-pair identity for `0 < p`:
`2 * G.sigmaTotalPowerIrregularity p = ∑ u, ∑ v, |d_u - d_v| ^ p`. -/
theorem two_mul_sigmaTotalPowerIrregularity_eq_sum_pairs [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    2 * G.sigmaTotalPowerIrregularity p =
      ∑ u : V, ∑ v : V, |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ p :=
  two_mul_pairPowerDeviation_eq_sum_pairs hp fun u ↦ G.degree u

/-- Graph isomorphisms preserve `SimpleGraph.sigmaTotalPowerIrregularity`. -/
theorem Iso.sigmaTotalPowerIrregularity_eq [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (p : ℝ) :
    G.sigmaTotalPowerIrregularity p = H.sigmaTotalPowerIrregularity p := by
  rw [sigmaTotalPowerIrregularity_def, sigmaTotalPowerIrregularity_def]
  have h1 : (pairPowerDeviation p fun v ↦ G.degree v) =
      pairPowerDeviation p ((fun w ↦ H.degree w) ∘ e.toEquiv) :=
    pairPowerDeviation_congr p fun v ↦ by simp [e.degree_eq]
  exact h1.trans (Equiv.pairPowerDeviation_eq e.toEquiv p fun w ↦ H.degree w)

/-- Specialization to `p = 2` recovers `SimpleGraph.sigmaTotalIrregularity`. -/
@[simp] theorem sigmaTotalPowerIrregularity_two [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalPowerIrregularity 2 = G.sigmaTotalIrregularity := by
  classical
  rw [sigmaTotalPowerIrregularity_eq_sum_top_edgeFinset,
    sigmaTotalIrregularity_eq_sum_top_edgeFinset]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ u v =>
    change |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ (2 : ℝ) =
      ((G.degree u : ℝ) - (G.degree v : ℝ)) ^ 2
    rw [Real.rpow_ofNat, sq_abs]

/-- Complement invariance: `(Gᶜ).sigmaTotalPowerIrregularity p =
G.sigmaTotalPowerIrregularity p`. -/
theorem sigmaTotalPowerIrregularity_compl [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (p : ℝ) :
    (Gᶜ).sigmaTotalPowerIrregularity p = G.sigmaTotalPowerIrregularity p := by
  rw [sigmaTotalPowerIrregularity_def, sigmaTotalPowerIrregularity_def]
  have hdeg : ∀ u : V, (Gᶜ).degree u = Fintype.card V - 1 - G.degree u := fun u ↦ G.degree_compl u
  rw [pairPowerDeviation_congr p hdeg]
  exact pairPowerDeviation_const_sub p fun u ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts u)

/-- Every `d`-regular graph has `G.sigmaTotalPowerIrregularity p = 0` for `0 < p`. -/
theorem IsRegularOfDegree.sigmaTotalPowerIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (h : G.IsRegularOfDegree d) {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p = 0 := by
  classical
  rw [sigmaTotalPowerIrregularity_eq_sum_top_edgeFinset]
  exact Finset.sum_eq_zero fun e _ ↦ by
    induction e using Sym2.ind with
    | _ u v =>
      change |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ p = 0
      rw [h u, h v, sub_self, abs_zero, Real.zero_rpow hp.ne']

/-- Every regular graph has `G.sigmaTotalPowerIrregularity p = 0` for `0 < p`. -/
theorem IsRegular.sigmaTotalPowerIrregularity_eq_zero [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.IsRegular) {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p = 0 :=
  let ⟨_, hd⟩ := G.isRegular_iff.mp h; hd.sigmaTotalPowerIrregularity_eq_zero hp

/-- The edgeless graph `⊥` has `sigmaTotalPowerIrregularity p = 0` for `0 < p`. -/
theorem sigmaTotalPowerIrregularity_bot [Fintype V] {p : ℝ} (hp : 0 < p) :
    (⊥ : SimpleGraph V).sigmaTotalPowerIrregularity p = 0 :=
  IsRegularOfDegree.bot.sigmaTotalPowerIrregularity_eq_zero hp

/-- The complete graph `⊤` has `sigmaTotalPowerIrregularity p = 0` for `0 < p`. -/
theorem sigmaTotalPowerIrregularity_top [Fintype V] [DecidableEq V] {p : ℝ} (hp : 0 < p) :
    (⊤ : SimpleGraph V).sigmaTotalPowerIrregularity p = 0 :=
  IsRegularOfDegree.top.sigmaTotalPowerIrregularity_eq_zero hp

/-- On any subsingleton vertex type, `G.sigmaTotalPowerIrregularity p = 0` for all `p : ℝ`. -/
theorem sigmaTotalPowerIrregularity_eq_zero_of_subsingleton [Fintype V] [Subsingleton V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ) :
    G.sigmaTotalPowerIrregularity p = 0 :=
  pairPowerDeviation_eq_zero_of_subsingleton p fun u ↦ G.degree u

/-- Regularity characterization for `0 < p`:
`G.sigmaTotalPowerIrregularity p = 0 ↔ G.IsRegular`. -/
theorem sigmaTotalPowerIrregularity_eq_zero_iff_isRegular [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p = 0 ↔ G.IsRegular := by
  rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_eq_zero_iff_forall_eq hp]
  refine ⟨fun h ↦ ?_, fun h u v ↦ ?_⟩
  · cases isEmpty_or_nonempty V
    · exact G.isRegular_iff.mpr ⟨0, IsRegularOfDegree.of_isEmpty⟩
    · obtain ⟨u₀⟩ := ‹Nonempty V›
      exact G.isRegular_iff.mpr ⟨G.degree u₀, fun v ↦ h v u₀⟩
  · obtain ⟨d, hd⟩ := G.isRegular_iff.mp h
    rw [hd u, hd v]

/-- Exponent monotonicity of `SimpleGraph.sigmaTotalPowerIrregularity` for positive exponents
`0 < p ≤ q`. -/
theorem sigmaTotalPowerIrregularity_le_of_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) :
    G.sigmaTotalPowerIrregularity p ≤ G.sigmaTotalPowerIrregularity q :=
  pairPowerDeviation_le_of_le hp hpq fun u ↦ G.degree u

/-- Comparison inequality $\sigma_t^1(G) \le \sigma_t(G)$. -/
theorem sigmaTotalPowerIrregularity_one_le_sigmaTotalIrregularity [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.sigmaTotalPowerIrregularity 1 ≤ G.sigmaTotalIrregularity := by
  simpa only [sigmaTotalPowerIrregularity_two] using
    G.sigmaTotalPowerIrregularity_le_of_le (q := 2) one_pos (by norm_num)

/-- Global degree-spread upper bound for `p ≥ 0`:
$\sigma_t^p(G) \le \binom{|V|}{2}(\Delta(G) - \delta(G))^p$. -/
theorem sigmaTotalPowerIrregularity_le_choose_two_mul_rpow [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 ≤ p) :
    G.sigmaTotalPowerIrregularity p ≤
      (((Fintype.card V).choose 2 : ℕ) : ℝ) *
        ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ p := by
  classical
  rw [sigmaTotalPowerIrregularity_eq_sum_top_edgeFinset]
  calc ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
        ⟨fun u v ↦ |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ p,
          fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e
      ≤ ∑ _e ∈ (⊤ : SimpleGraph V).edgeFinset,
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ p := by
        refine Finset.sum_le_sum fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          change |(G.degree u : ℝ) - (G.degree v : ℝ)| ^ p ≤
            ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ p
          have hu₁ : (G.minDegree : ℝ) ≤ G.degree u := Nat.cast_le.mpr (G.minDegree_le_degree u)
          have hu₂ : (G.degree u : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree u)
          have hv₁ : (G.minDegree : ℝ) ≤ G.degree v := Nat.cast_le.mpr (G.minDegree_le_degree v)
          have hv₂ : (G.degree v : ℝ) ≤ G.maxDegree := Nat.cast_le.mpr (G.degree_le_maxDegree v)
          have habs : |(G.degree u : ℝ) - (G.degree v : ℝ)| ≤
              (G.maxDegree : ℝ) - (G.minDegree : ℝ) := abs_le.mpr ⟨by linarith, by linarith⟩
          exact Real.rpow_le_rpow (abs_nonneg _) habs hp
    _ = (((Fintype.card V).choose 2 : ℕ) : ℝ) *
          ((G.maxDegree : ℝ) - (G.minDegree : ℝ)) ^ p := by
        rw [Finset.sum_const, card_edgeFinset_top_eq_card_choose_two, nsmul_eq_mul]

end SigmaTotalPowerIrregularity

/-! ### 3. Ordered Sums, Value-Class Partitions, and Pair-Counting Bounds -/

section PartitionCounting
variable {V : Type*}

/-- On any linearly ordered finite vertex type `V`, `pairPowerDeviation p f` equals the ordered
double sum over `u < v`. -/
theorem pairPowerDeviation_eq_sum_lt [Fintype V] [LinearOrder V] (p : ℝ) (f : V → ℕ) :
    pairPowerDeviation p f =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ u < v), |(f u : ℝ) - (f v : ℝ)| ^ p := by
  rw [pairPowerDeviation_eq_sum_top_edgeFinset,
    ← sum_filter_prod_eq_nested (fun u v : V ↦ u < v)]
  symm
  refine Finset.sum_bij (fun q _ ↦ s(q.1, q.2))
    (fun q hq ↦ (⊤ : SimpleGraph V).mem_edgeFinset.mpr ((Finset.mem_filter.mp hq).2.ne))
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      have h1 : q₁.1 < q₁.2 := (Finset.mem_filter.mp hq₁).2
      have h2 : q₂.1 < q₂.2 := (Finset.mem_filter.mp hq₂).2
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact False.elim (lt_asymm h1 (hb ▸ ha ▸ h2)))
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        rcases lt_or_gt_of_ne ((⊤ : SimpleGraph V).mem_edgeFinset.mp he) with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩)
    (fun _ _ ↦ rfl)

/-- Ordered index-pair formula on `Fin n` for `SimpleGraph.pairPowerDeviation`. -/
theorem pairPowerDeviation_fin {n : ℕ} (p : ℝ) (f : Fin n → ℕ) :
    pairPowerDeviation p f =
      ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ i < j),
        |(f i : ℝ) - (f j : ℝ)| ^ p :=
  pairPowerDeviation_eq_sum_lt p f

/-- Strict value-order factorization for `0 < p`: `pairPowerDeviation p f` sums `((f v) - (f u))^p`
over ordered pairs `(u, v)` with `f u < f v`. -/
theorem pairPowerDeviation_eq_sum_diff_lt [Fintype V] {p : ℝ} (hp : 0 < p) (f : V → ℕ) :
    pairPowerDeviation p f =
      ∑ u : V, ∑ v ∈ Finset.univ.filter (fun v ↦ f u < f v), ((f v : ℝ) - (f u : ℝ)) ^ p := by
  classical
  let s : Finset (Sym2 V) := (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (f u ≠ f v), fun _ _ ↦ by simp [ne_comm]⟩ e = true
  have hs : pairPowerDeviation p f =
      ∑ e ∈ s, Sym2.lift ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p,
        fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e := by
    rw [pairPowerDeviation_eq_sum_top_edgeFinset,
      ← Finset.sum_sdiff (show s ⊆ (⊤ : SimpleGraph V).edgeFinset from Finset.filter_subset _ _)]
    have hzero : ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset \ s, Sym2.lift
        ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p,
          fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e = 0 := by
      refine Finset.sum_eq_zero fun e he ↦ ?_
      induction e using Sym2.ind with
      | _ u v =>
        obtain ⟨htop, hnots⟩ := Finset.mem_sdiff.mp he
        have heq : f u = f v := by
          by_contra hne
          exact hnots (Finset.mem_filter.mpr ⟨htop, by simp [hne]⟩)
        change |(f u : ℝ) - (f v : ℝ)| ^ p = 0
        rw [heq, sub_self, abs_zero, Real.zero_rpow hp.ne']
    rw [hzero, zero_add]
  rw [hs, ← sum_filter_prod_eq_nested (fun u v ↦ f u < f v)]
  symm
  refine Finset.sum_bij (fun q _ ↦ s(q.1, q.2))
    (fun q hq ↦ by
      have hlt : f q.1 < f q.2 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr
        (fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt), by simp [hlt.ne]⟩)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      have h1 : f q₁.1 < f q₁.2 := (Finset.mem_filter.mp hq₁).2
      have h2 : f q₂.1 < f q₂.2 := (Finset.mem_filter.mp hq₂).2
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact False.elim (lt_asymm h1 (hb ▸ ha ▸ h2)))
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hne : f u ≠ f v := by simpa [s] using (Finset.mem_filter.mp he).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩)
    (fun q hq ↦ by
      have hlt : f q.1 < f q.2 := (Finset.mem_filter.mp hq).2
      change ((f q.2 : ℝ) - (f q.1 : ℝ)) ^ p = |(f q.1 : ℝ) - (f q.2 : ℝ)| ^ p
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr hlt))])

/-- Value-class partition identity over any finite superset `S` containing the range of `f`. -/
theorem pairPowerDeviation_eq_sum_classes_of_subset [Fintype V] {p : ℝ} (hp : 0 < p)
    (f : V → ℕ) {S : Finset ℕ} (hS : ∀ v : V, f v ∈ S) :
    pairPowerDeviation p f =
      ∑ x ∈ S, ∑ y ∈ S.filter (fun y ↦ x < y),
        (#(Finset.univ.filter fun u ↦ f u = x) : ℝ) *
          (#(Finset.univ.filter fun v ↦ f v = y) : ℝ) * ((y : ℝ) - (x : ℝ)) ^ p := by
  rw [pairPowerDeviation_eq_sum_diff_lt hp f]
  have hinner : ∀ u : V,
      ∑ v ∈ Finset.univ.filter (fun v ↦ f u < f v), ((f v : ℝ) - (f u : ℝ)) ^ p =
        ∑ y ∈ S.filter (fun y ↦ f u < y),
          (#(Finset.univ.filter fun v ↦ f v = y) : ℝ) * ((y : ℝ) - (f u : ℝ)) ^ p := fun u ↦ by
    rw [← Finset.sum_fiberwise_of_maps_to (g := f)
      (t := S.filter (fun y ↦ f u < y))
      (fun v hv ↦ Finset.mem_filter.mpr ⟨hS v, (Finset.mem_filter.mp hv).2⟩)]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have huy : f u < y := (Finset.mem_filter.mp hy).2
    have hfilt : (Finset.univ.filter (fun v ↦ f u < f v)).filter (fun v ↦ f v = y) =
        Finset.univ.filter (fun v ↦ f v = y) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ huy, h⟩⟩
    rw [hfilt, Finset.sum_congr rfl fun v hv ↦ by
      rw [(Finset.mem_filter.mp hv).2], Finset.sum_const, nsmul_eq_mul]
  simp_rw [hinner]
  rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := S) fun u _ ↦ hS u]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hconst : ∑ u ∈ Finset.univ.filter (fun u ↦ f u = x),
        ∑ y ∈ S.filter (fun y ↦ f u < y),
          (#(Finset.univ.filter fun v ↦ f v = y) : ℝ) * ((y : ℝ) - (f u : ℝ)) ^ p =
      (#(Finset.univ.filter fun u ↦ f u = x) : ℝ) *
        ∑ y ∈ S.filter (fun y ↦ x < y),
          (#(Finset.univ.filter fun v ↦ f v = y) : ℝ) * ((y : ℝ) - (x : ℝ)) ^ p := by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [hconst, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by ring

/-- Exact value-class partition formula over `Finset.univ.image f` (`0 < p`). -/
theorem pairPowerDeviation_eq_sum_valueClasses [Fintype V] {p : ℝ} (hp : 0 < p) (f : V → ℕ) :
    pairPowerDeviation p f =
      ∑ x ∈ Finset.univ.image f, ∑ y ∈ (Finset.univ.image f).filter (fun y ↦ x < y),
        (#(Finset.univ.filter fun u ↦ f u = x) : ℝ) *
          (#(Finset.univ.filter fun v ↦ f v = y) : ℝ) * ((y : ℝ) - (x : ℝ)) ^ p :=
  pairPowerDeviation_eq_sum_classes_of_subset hp f
    fun v ↦ Finset.mem_image_of_mem f (Finset.mem_univ v)

/-- Degree-class partition formula for `SimpleGraph.sigmaTotalPowerIrregularity` (`0 < p`). -/
theorem sigmaTotalPowerIrregularity_eq_sum_degreeClasses [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    G.sigmaTotalPowerIrregularity p =
      ∑ x ∈ Finset.univ.image (fun u ↦ G.degree u),
        ∑ y ∈ (Finset.univ.image (fun u ↦ G.degree u)).filter (fun y ↦ x < y),
          (#(Finset.univ.filter fun u ↦ G.degree u = x) : ℝ) *
            (#(Finset.univ.filter fun v ↦ G.degree v = y) : ℝ) * ((y : ℝ) - (x : ℝ)) ^ p :=
  pairPowerDeviation_eq_sum_valueClasses hp fun u ↦ G.degree u

/-- The number of unordered vertex pairs `{u, v}` with `f u ≠ f v` equals the number of ordered
pairs `(u, v)` with `f u < f v`. -/
theorem card_distinct_pairs_eq_card_diff_lt [Fintype V] [DecidableEq V] (f : V → ℕ) :
    #((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (f u ≠ f v), fun _ _ ↦ by simp [ne_comm]⟩ e = true) =
      #(Finset.univ.filter fun q : V × V ↦ f q.1 < f q.2) := by
  symm
  refine Finset.card_bij (fun q _ ↦ s(q.1, q.2))
    (fun q hq ↦ by
      have hlt : f q.1 < f q.2 := (Finset.mem_filter.mp hq).2
      exact Finset.mem_filter.mpr ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr
        (fun heq ↦ by rw [heq] at hlt; exact lt_irrefl _ hlt), by simp [hlt.ne]⟩)
    (fun q₁ hq₁ q₂ hq₂ h ↦ by
      have h1 : f q₁.1 < f q₁.2 := (Finset.mem_filter.mp hq₁).2
      have h2 : f q₂.1 < f q₂.2 := (Finset.mem_filter.mp hq₂).2
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Prod.ext ha hb
      · exact False.elim (lt_asymm h1 (hb ▸ ha ▸ h2)))
    (fun e he ↦ by
      induction e using Sym2.ind with
      | _ u v =>
        have hne : f u ≠ f v := by simpa using (Finset.mem_filter.mp he).2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
        · exact ⟨(v, u), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Sym2.eq_swap⟩)

/-- For `p > 0`, every pair `{u, v}` with `f u ≠ f v` contributes at least `1` to
`pairPowerDeviation p f`. -/
theorem card_distinct_pairs_le_pairPowerDeviation [Fintype V] [DecidableEq V]
    {p : ℝ} (hp : 0 < p) (f : V → ℕ) :
    (#((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (f u ≠ f v), fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) ≤
      pairPowerDeviation p f := by
  let s := (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ decide (f u ≠ f v), fun _ _ ↦ by simp [ne_comm]⟩ e = true
  rw [pairPowerDeviation_eq_sum_top_edgeFinset]
  calc (#s : ℝ)
      = ∑ _e ∈ s, (1 : ℝ) := by simp
    _ ≤ ∑ e ∈ s, Sym2.lift ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p,
          fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with
        | _ u v =>
          have hne : f u ≠ f v := by simpa [s] using (Finset.mem_filter.mp he).2
          exact one_le_abs_sub_rpow_of_ne hp.le hne
    _ ≤ ∑ e ∈ (⊤ : SimpleGraph V).edgeFinset, Sym2.lift
          ⟨fun u v ↦ |(f u : ℝ) - (f v : ℝ)| ^ p,
            fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩ e :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ by
          induction e using Sym2.ind with | _ u v => exact Real.rpow_nonneg (abs_nonneg _) p

/-- Strict distinct-pair lower bound: if `p > 0` and some pair `{u, v}` satisfies
`2 ≤ |f u - f v|`, then the count of pairs with `f a ≠ f b` is strictly less than
`pairPowerDeviation p f`. -/
theorem card_distinct_pairs_lt_pairPowerDeviation [Fintype V] [DecidableEq V]
    {p : ℝ} (hp : 0 < p) (f : V → ℕ) {u v : V}
    (huv : 2 ≤ |(f u : ℝ) - (f v : ℝ)|) :
    (#((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ decide (f a ≠ f b), fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) <
      pairPowerDeviation p f := by
  let s := (⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun a b ↦ decide (f a ≠ f b), fun _ _ ↦ by simp [ne_comm]⟩ e = true
  let w : Sym2 V → ℝ := Sym2.lift
    ⟨fun a b ↦ |(f a : ℝ) - (f b : ℝ)| ^ p, fun _ _ ↦ congrArg (· ^ p) (abs_sub_comm _ _)⟩
  have hfne : f u ≠ f v := fun heq ↦ by rw [heq, sub_self, abs_zero] at huv; linarith
  have hne : u ≠ v := fun heq ↦ hfne (congrArg f heq)
  have he₀ : s(u, v) ∈ s := Finset.mem_filter.mpr
    ⟨(⊤ : SimpleGraph V).mem_edgeFinset.mpr hne, by simp [hfne]⟩
  have hcard : (#s : ℝ) = 1 + (#(s.erase s(u, v)) : ℝ) := by
    have hs1 : #s = #(s.erase s(u, v)) + 1 := (Finset.card_erase_add_one he₀).symm
    rw [hs1, Nat.cast_add, Nat.cast_one, add_comm]
  have hlt_head : (1 : ℝ) < w s(u, v) := Real.one_lt_rpow (by linarith) hp
  have htail : (#(s.erase s(u, v)) : ℝ) ≤ ∑ e ∈ s.erase s(u, v), w e := by
    calc (#(s.erase s(u, v)) : ℝ)
        = ∑ _e ∈ s.erase s(u, v), (1 : ℝ) := by simp
      _ ≤ ∑ e ∈ s.erase s(u, v), w e := by
          refine Finset.sum_le_sum fun e he ↦ ?_
          induction e using Sym2.ind with
          | _ a b =>
            have hab : f a ≠ f b := by
              simpa [s] using (Finset.mem_filter.mp (Finset.erase_subset _ _ he)).2
            exact one_le_abs_sub_rpow_of_ne hp.le hab
  have hsum_le : ∑ e ∈ s, w e ≤ pairPowerDeviation p f := by
    rw [pairPowerDeviation_eq_sum_top_edgeFinset]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦ by
      induction e using Sym2.ind with | _ a b => exact Real.rpow_nonneg (abs_nonneg _) p
  have hsplit : ∑ e ∈ s, w e = w s(u, v) + ∑ e ∈ s.erase s(u, v), w e :=
    (Finset.add_sum_erase s w he₀).symm
  linarith

/-- For `p > 0`, the number of unordered vertex pairs with distinct degrees is at most
`G.sigmaTotalPowerIrregularity p`. -/
theorem card_distinct_degree_pairs_le_sigmaTotalPowerIrregularity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) :
    (#((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun u v ↦ decide (G.degree u ≠ G.degree v),
          fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) ≤
      G.sigmaTotalPowerIrregularity p :=
  card_distinct_pairs_le_pairPowerDeviation hp fun u ↦ G.degree u

/-- Strict version: if `p > 0` and some pair `{u, v}` satisfies `2 ≤ |d_u - d_v|`, then the
number of distinct-degree vertex pairs is strictly less than `G.sigmaTotalPowerIrregularity p`. -/
theorem card_distinct_degree_pairs_lt_sigmaTotalPowerIrregularity [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ} (hp : 0 < p) {u v : V}
    (huv : 2 ≤ |(G.degree u : ℝ) - (G.degree v : ℝ)|) :
    (#((⊤ : SimpleGraph V).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦ decide (G.degree a ≠ G.degree b),
          fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) <
      G.sigmaTotalPowerIrregularity p :=
  card_distinct_pairs_lt_pairPowerDeviation hp (fun w ↦ G.degree w) huv

end PartitionCounting

/-! ### 4. Path Graphs, Star Graphs, and the Subdivided Claw $Y_n$ -/

section Families

/-- Exact evaluation on $P_n$ for $n \ge 3$ and $0 < p$:
`(pathGraph n).sigmaTotalPowerIrregularity p = 2 * ((n : ℝ) - 2)`. -/
theorem sigmaTotalPowerIrregularity_pathGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    (pathGraph n).sigmaTotalPowerIrregularity p = 2 * ((n : ℝ) - 2) := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨n - 1, by omega⟩
  have hv₀₁ : v₀ ≠ v₁ := by simp [v₀, v₁, Fin.ext_iff]; omega
  have hmem : ∀ u : Fin n, (pathGraph n).degree u ∈ ({1, 2} : Finset ℕ) := fun u ↦ by
    by_cases h0 : u.val = 0
    · rw [(Fin.ext h0 : u = v₀), degree_pathGraph_zero (by omega)]; simp
    · by_cases h1 : u.val = n - 1
      · rw [(Fin.ext h1 : u = v₁), degree_pathGraph_last (by omega)]; simp
      · rw [degree_pathGraph_interior (by omega) (by omega)]; simp
  have hf1 : Finset.univ.filter (fun u : Fin n ↦ (pathGraph n).degree u = 1) = {v₀, v₁} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hd ↦ by_contra fun hnot ↦ ?_, ?_⟩
    · have h0 : u.val ≠ 0 := fun h ↦ hnot (Or.inl (Fin.ext h))
      have h1 : u.val ≠ n - 1 := fun h ↦ hnot (Or.inr (Fin.ext h))
      rw [degree_pathGraph_interior (by omega) (by omega)] at hd; omega
    · rintro (rfl | rfl)
      · exact degree_pathGraph_zero (by omega)
      · exact degree_pathGraph_last (by omega)
  have hf2 : Finset.univ.filter (fun u : Fin n ↦ (pathGraph n).degree u = 2) =
      (Finset.univ.erase v₀).erase v₁ := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    refine ⟨fun hd ↦ ⟨fun hu₁ ↦ ?_, fun hu₀ ↦ ?_⟩, fun ⟨hu₁, hu₀⟩ ↦ ?_⟩
    · rw [hu₁, degree_pathGraph_last (by omega)] at hd; omega
    · rw [hu₀, degree_pathGraph_zero (by omega)] at hd; omega
    · have h0 : u.val ≠ 0 := fun h ↦ hu₀ (Fin.ext h)
      have h1 : u.val ≠ n - 1 := fun h ↦ hu₁ (Fin.ext h)
      exact degree_pathGraph_interior (by omega) (by omega)
  have hcard1 : #(Finset.univ.filter fun u : Fin n ↦ (pathGraph n).degree u = 1) = 2 := by
    rw [hf1, Finset.card_pair hv₀₁]
  have hcard2 : #(Finset.univ.filter fun u : Fin n ↦ (pathGraph n).degree u = 2) = n - 2 := by
    rw [hf2, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀₁.symm, Finset.mem_univ v₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    omega
  rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_eq_sum_classes_of_subset hp _ hmem]
  have hs1 : ({1, 2} : Finset ℕ).filter (fun y ↦ 1 < y) = {2} := by decide
  have hs2 : ({1, 2} : Finset ℕ).filter (fun y ↦ 2 < y) = ∅ := by decide
  rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), hs1, hs2, Finset.sum_singleton, Finset.sum_empty,
    add_zero, hcard1, hcard2, Nat.cast_sub (by omega : 2 ≤ n), Nat.cast_ofNat]
  norm_num [Real.one_rpow]

/-- For $n \le 2$ and $0 < p$, `(pathGraph n).sigmaTotalPowerIrregularity p = 0`. -/
theorem sigmaTotalPowerIrregularity_pathGraph_of_le_two {n : ℕ} (hn : n ≤ 2) {p : ℝ}
    (hp : 0 < p) :
    (pathGraph n).sigmaTotalPowerIrregularity p = 0 :=
  (isRegular_pathGraph_of_le_two hn).sigmaTotalPowerIrregularity_eq_zero hp

/-- Exact evaluation on any finite star graph `starGraph c` with `2 ≤ Fintype.card V` and
`0 < p`. -/
theorem sigmaTotalPowerIrregularity_starGraph_center {V : Type*} [Fintype V] [DecidableEq V]
    (c : V) (hV : 2 ≤ Fintype.card V) {p : ℝ} (hp : 0 < p) :
    (starGraph c).sigmaTotalPowerIrregularity p =
      ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) ^ p := by
  rcases eq_or_lt_of_le hV with h2 | h3
  · have hreg : (starGraph c).IsRegularOfDegree 1 := fun u ↦ by
      by_cases huc : u = c
      · rw [huc, degree_starGraph_center, ← h2]
      · exact degree_starGraph_of_ne_center huc
    rw [hreg.sigmaTotalPowerIrregularity_eq_zero hp, ← h2, Nat.cast_ofNat,
      show (2 : ℝ) - 2 = 0 by norm_num, Real.zero_rpow hp.ne', mul_zero]
  · let d : ℕ := Fintype.card V - 1
    have hd1 : 1 < d := by omega
    have hmem : ∀ u : V, (starGraph c).degree u ∈ ({1, d} : Finset ℕ) := fun u ↦ by
      by_cases huc : u = c
      · rw [huc, degree_starGraph_center]; simp [d]
      · rw [degree_starGraph_of_ne_center huc]; simp
    have hf1 : Finset.univ.filter (fun u : V ↦ (starGraph c).degree u = 1) =
        Finset.univ.erase c := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
      exact ⟨fun hu huc ↦ by rw [huc, degree_starGraph_center] at hu; omega,
        degree_starGraph_of_ne_center⟩
    have hfd : Finset.univ.filter (fun u : V ↦ (starGraph c).degree u = d) = {c} := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun hu ↦ by_contra fun huc ↦ by
        rw [degree_starGraph_of_ne_center huc] at hu; omega,
        fun h ↦ by subst h; exact degree_starGraph_center⟩
    have hcard1 : #(Finset.univ.filter fun u : V ↦ (starGraph c).degree u = 1) =
        Fintype.card V - 1 := by
      rw [hf1, Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    have hcardd : #(Finset.univ.filter fun u : V ↦ (starGraph c).degree u = d) = 1 := by
      rw [hfd, Finset.card_singleton]
    rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_eq_sum_classes_of_subset hp _ hmem]
    have hs1 : ({1, d} : Finset ℕ).filter (fun y ↦ 1 < y) = {d} := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
    have hsd : ({1, d} : Finset ℕ).filter (fun y ↦ d < y) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      omega
    rw [Finset.sum_pair hd1.ne, hs1, hsd, Finset.sum_singleton, Finset.sum_empty, add_zero,
      hcard1, hcardd, Nat.cast_one, mul_one, Nat.cast_sub (by omega : 1 ≤ Fintype.card V),
      Nat.cast_one, show (Fintype.card V : ℝ) - 1 - 1 = (Fintype.card V : ℝ) - 2 by ring]

/-- Exact evaluation on the `n`-vertex star graph `starGraph (0 : Fin n)` for `2 ≤ n` and
`0 < p`. -/
theorem sigmaTotalPowerIrregularity_starGraph {n : ℕ} [NeZero n] (hn : 2 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    (starGraph (0 : Fin n)).sigmaTotalPowerIrregularity p = ((n : ℝ) - 1) * ((n : ℝ) - 2) ^ p := by
  simpa using sigmaTotalPowerIrregularity_starGraph_center (0 : Fin n) (by simpa using hn) hp

/-- The **subdivided claw graph** $Y_n$ on `Fin n` (for `n ≥ 4`), obtained from the `4`-vertex
star at center `0` with pendant leaves `1`, `2`, and `0 - 3 - 4 - ⋯ - (n - 1)` subdividing the
third edge `n - 4` times. -/
def subdividedClawFin (n : ℕ) : SimpleGraph (Fin n) where
  Adj u v :=
    ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3))) ∨
    ((3 ≤ u.val ∧ u.val + 1 = v.val) ∨ (3 ≤ v.val ∧ v.val + 1 = u.val))
  symm := ⟨fun _ _ h ↦ by tauto⟩
  loopless := ⟨fun _ h ↦ by omega⟩

/-- Decidable adjacency instance for `SimpleGraph.subdividedClawFin`. -/
instance instDecidableRelSubdividedClawFin (n : ℕ) :
    DecidableRel (subdividedClawFin n).Adj :=
  fun u v ↦ inferInstanceAs (Decidable
    (((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
      (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3))) ∨
    ((3 ≤ u.val ∧ u.val + 1 = v.val) ∨ (3 ≤ v.val ∧ v.val + 1 = u.val))))

/-- Adjacency characterization of `SimpleGraph.subdividedClawFin`. -/
theorem subdividedClawFin_adj {n : ℕ} (u v : Fin n) :
    (subdividedClawFin n).Adj u v ↔
      ((u.val = 0 ∧ (v.val = 1 ∨ v.val = 2 ∨ v.val = 3)) ∨
        (v.val = 0 ∧ (u.val = 1 ∨ u.val = 2 ∨ u.val = 3))) ∨
      ((3 ≤ u.val ∧ u.val + 1 = v.val) ∨ (3 ≤ v.val ∧ v.val + 1 = u.val)) := Iff.rfl

/-- At `n = 4`, `subdividedClawFin 4` coincides with the $4$-vertex star `starGraph 0`. -/
theorem subdividedClawFin_four_eq_starGraph :
    subdividedClawFin 4 = starGraph (0 : Fin 4) := by
  ext u v; fin_cases u <;> fin_cases v <;> decide

/-- Degree of the center vertex `0` in `subdividedClawFin n` (`4 ≤ n`) is `3`. -/
theorem degree_subdividedClawFin_zero {n : ℕ} (hn : 4 ≤ n) :
    (subdividedClawFin n).degree ⟨0, by omega⟩ = 3 := by
  rw [← (subdividedClawFin n).card_neighborFinset_eq_degree]
  have hnb : (subdividedClawFin n).neighborFinset ⟨0, by omega⟩ =
      {⟨1, by omega⟩, ⟨2, by omega⟩, ⟨3, by omega⟩} := by
    ext v
    rw [mem_neighborFinset, subdividedClawFin_adj]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((⟨_, h⟩ | ⟨_, h⟩) | (⟨h3, _⟩ | ⟨_, h0⟩))
      · rcases h with h | h | h
        · exact Or.inl (Fin.ext h)
        · exact Or.inr (Or.inl (Fin.ext h))
        · exact Or.inr (Or.inr (Fin.ext h))
      · omega
      · omega
      · omega
    · rintro (rfl | rfl | rfl) <;> left <;> left <;> simp
  rw [hnb, Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
    Finset.card_pair (by simp [Fin.ext_iff])]

/-- Degree of the pendant leaf `1` in `subdividedClawFin n` (`4 ≤ n`) is `1`. -/
theorem degree_subdividedClawFin_one {n : ℕ} (hn : 4 ≤ n) :
    (subdividedClawFin n).degree ⟨1, by omega⟩ = 1 := by
  rw [← (subdividedClawFin n).card_neighborFinset_eq_degree]
  have hnb : (subdividedClawFin n).neighborFinset ⟨1, by omega⟩ = {⟨0, by omega⟩} := by
    ext v
    rw [mem_neighborFinset, subdividedClawFin_adj, Finset.mem_singleton]
    constructor
    · rintro ((⟨h0, _⟩ | ⟨hv0, _⟩) | (⟨h3, _⟩ | ⟨h3, h1⟩))
      · dsimp only at h0; omega
      · exact Fin.ext hv0
      · dsimp only at h3; omega
      · dsimp only at h1; omega
    · rintro rfl; left; right; simp
  rw [hnb, Finset.card_singleton]

/-- Degree of the pendant leaf `2` in `subdividedClawFin n` (`4 ≤ n`) is `1`. -/
theorem degree_subdividedClawFin_two {n : ℕ} (hn : 4 ≤ n) :
    (subdividedClawFin n).degree ⟨2, by omega⟩ = 1 := by
  rw [← (subdividedClawFin n).card_neighborFinset_eq_degree]
  have hnb : (subdividedClawFin n).neighborFinset ⟨2, by omega⟩ = {⟨0, by omega⟩} := by
    ext v
    rw [mem_neighborFinset, subdividedClawFin_adj, Finset.mem_singleton]
    constructor
    · rintro ((⟨h0, _⟩ | ⟨hv0, _⟩) | (⟨h3, _⟩ | ⟨h3, h2⟩))
      · dsimp only at h0; omega
      · exact Fin.ext hv0
      · dsimp only at h3; omega
      · dsimp only at h2; omega
    · rintro rfl; left; right; simp
  rw [hnb, Finset.card_singleton]

/-- Degree of the last vertex `n - 1` in `subdividedClawFin n` (`4 ≤ n`) is `1`. -/
theorem degree_subdividedClawFin_last {n : ℕ} (hn : 4 ≤ n) :
    (subdividedClawFin n).degree ⟨n - 1, by omega⟩ = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn5
  · exact (by decide : (subdividedClawFin 4).degree ⟨3, by omega⟩ = 1)
  · rw [← (subdividedClawFin n).card_neighborFinset_eq_degree]
    have hnb : (subdividedClawFin n).neighborFinset ⟨n - 1, by omega⟩ =
        {⟨n - 2, by omega⟩} := by
      ext v; have hv := v.isLt; rw [mem_neighborFinset, subdividedClawFin_adj]
      simp only [Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.card_singleton]

/-- Degree of every subdivided interior vertex `3 ≤ u.val < n - 1` in `subdividedClawFin n` is
`2`. -/
theorem degree_subdividedClawFin_interior {n : ℕ} {u : Fin n} (hu₀ : 3 ≤ u.val)
    (hu₁ : u.val < n - 1) : (subdividedClawFin n).degree u = 2 := by
  rw [← (subdividedClawFin n).card_neighborFinset_eq_degree]
  rcases eq_or_lt_of_le hu₀ with h3 | h4
  · have hnb : (subdividedClawFin n).neighborFinset u = {⟨0, by omega⟩, ⟨4, by omega⟩} := by
      ext v; rw [mem_neighborFinset, subdividedClawFin_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hnb, Finset.card_pair (by simp [Fin.ext_iff])]
  · have hnb : (subdividedClawFin n).neighborFinset u =
        {⟨u.val - 1, by omega⟩, ⟨u.val + 1, by omega⟩} := by
      ext v; rw [mem_neighborFinset, subdividedClawFin_adj]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
    have hne : (⟨u.val - 1, by omega⟩ : Fin n) ≠ ⟨u.val + 1, by omega⟩ := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp at hval; omega
    rw [hnb, Finset.card_pair hne]

/-- Complete degree specification of `subdividedClawFin n` for `5 ≤ n`. -/
theorem degree_subdividedClawFin {n : ℕ} (hn : 5 ≤ n) :
    (subdividedClawFin n).degree ⟨0, by omega⟩ = 3 ∧
      (subdividedClawFin n).degree ⟨1, by omega⟩ = 1 ∧
      (subdividedClawFin n).degree ⟨2, by omega⟩ = 1 ∧
      (subdividedClawFin n).degree ⟨n - 1, by omega⟩ = 1 ∧
      ∀ u : Fin n, 3 ≤ u.val → u.val < n - 1 → (subdividedClawFin n).degree u = 2 :=
  ⟨degree_subdividedClawFin_zero (by omega), degree_subdividedClawFin_one (by omega),
    degree_subdividedClawFin_two (by omega), degree_subdividedClawFin_last (by omega),
    fun _ hu0 hu1 ↦ degree_subdividedClawFin_interior hu0 hu1⟩

private lemma subdividedClawFin_degree_classes {n : ℕ} (hn : 4 ≤ n) :
    (∀ u : Fin n, (subdividedClawFin n).degree u ∈ ({1, 2, 3} : Finset ℕ)) ∧
      #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 1) = 3 ∧
      #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 2) = n - 4 ∧
      #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 3) = 1 := by
  let v₀ : Fin n := ⟨0, by omega⟩
  let v₁ : Fin n := ⟨1, by omega⟩
  let v₂ : Fin n := ⟨2, by omega⟩
  let vlast : Fin n := ⟨n - 1, by omega⟩
  have hv₁₂ : v₁ ≠ v₂ := by simp [v₁, v₂, Fin.ext_iff]
  have hv₁l : v₁ ≠ vlast := by simp [v₁, vlast, Fin.ext_iff]; omega
  have hv₂l : v₂ ≠ vlast := by simp [v₂, vlast, Fin.ext_iff]; omega
  have hmem : ∀ u : Fin n, (subdividedClawFin n).degree u ∈ ({1, 2, 3} : Finset ℕ) := fun u ↦ by
    by_cases h0 : u.val = 0
    · rw [(Fin.ext h0 : u = v₀), degree_subdividedClawFin_zero hn]; simp
    · by_cases h1 : u.val = 1
      · rw [(Fin.ext h1 : u = v₁), degree_subdividedClawFin_one hn]; simp
      · by_cases h2 : u.val = 2
        · rw [(Fin.ext h2 : u = v₂), degree_subdividedClawFin_two hn]; simp
        · by_cases hl : u.val = n - 1
          · rw [(Fin.ext hl : u = vlast), degree_subdividedClawFin_last hn]; simp
          · rw [degree_subdividedClawFin_interior (by omega) (by omega)]; simp
  have hf1 : Finset.univ.filter (fun u : Fin n ↦ (subdividedClawFin n).degree u = 1) =
      {v₁, v₂, vlast} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun hd ↦ by_contra fun hnot ↦ ?_, ?_⟩
    · have h1 : u.val ≠ 1 := fun h ↦ hnot (Or.inl (Fin.ext h))
      have h2 : u.val ≠ 2 := fun h ↦ hnot (Or.inr (Or.inl (Fin.ext h)))
      have hl : u.val ≠ n - 1 := fun h ↦ hnot (Or.inr (Or.inr (Fin.ext h)))
      by_cases h0 : u.val = 0
      · rw [(Fin.ext h0 : u = v₀), degree_subdividedClawFin_zero hn] at hd; omega
      · rw [degree_subdividedClawFin_interior (by omega) (by omega)] at hd; omega
    · rintro (rfl | rfl | rfl)
      · exact degree_subdividedClawFin_one hn
      · exact degree_subdividedClawFin_two hn
      · exact degree_subdividedClawFin_last hn
  have hf2 : Finset.univ.filter (fun u : Fin n ↦ (subdividedClawFin n).degree u = 2) =
      (((Finset.univ.erase v₀).erase v₁).erase v₂).erase vlast := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, and_true]
    refine ⟨fun hd ↦ ⟨fun hul ↦ ?_, fun hu₂ ↦ ?_, fun hu₁ ↦ ?_, fun hu₀ ↦ ?_⟩,
      fun ⟨hul, hu₂, hu₁, hu₀⟩ ↦ ?_⟩
    · rw [hul, degree_subdividedClawFin_last hn] at hd; omega
    · rw [hu₂, degree_subdividedClawFin_two hn] at hd; omega
    · rw [hu₁, degree_subdividedClawFin_one hn] at hd; omega
    · rw [hu₀, degree_subdividedClawFin_zero hn] at hd; omega
    · have h0 : u.val ≠ 0 := fun h ↦ hu₀ (Fin.ext h)
      have h1 : u.val ≠ 1 := fun h ↦ hu₁ (Fin.ext h)
      have h2 : u.val ≠ 2 := fun h ↦ hu₂ (Fin.ext h)
      have hl : u.val ≠ n - 1 := fun h ↦ hul (Fin.ext h)
      exact degree_subdividedClawFin_interior (by omega) (by omega)
  have hf3 : Finset.univ.filter (fun u : Fin n ↦ (subdividedClawFin n).degree u = 3) =
      {v₀} := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun hd ↦ by_contra fun h0 ↦ ?_, fun h ↦ h ▸ degree_subdividedClawFin_zero hn⟩
    have h0' : u.val ≠ 0 := fun h ↦ h0 (Fin.ext h)
    by_cases h1 : u.val = 1
    · rw [(Fin.ext h1 : u = v₁), degree_subdividedClawFin_one hn] at hd; omega
    · by_cases h2 : u.val = 2
      · rw [(Fin.ext h2 : u = v₂), degree_subdividedClawFin_two hn] at hd; omega
      · by_cases hl : u.val = n - 1
        · rw [(Fin.ext hl : u = vlast), degree_subdividedClawFin_last hn] at hd; omega
        · rw [degree_subdividedClawFin_interior (by omega) (by omega)] at hd; omega
  have hcard1 : #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 1) = 3 := by
    rw [hf1, Finset.card_insert_of_notMem (by simp [hv₁₂, hv₁l]), Finset.card_pair hv₂l]
  have hcard2 :
      #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 2) = n - 4 := by
    have hv₀₁ : v₁ ≠ v₀ := by simp [v₀, v₁, Fin.ext_iff]
    have hv₀₂ : v₂ ≠ v₀ := by simp [v₀, v₂, Fin.ext_iff]
    have hv₀l : vlast ≠ v₀ := by simp [v₀, vlast, Fin.ext_iff]; omega
    rw [hf2,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₂l.symm, Finset.mem_erase.mpr
        ⟨hv₁l.symm, Finset.mem_erase.mpr ⟨hv₀l, Finset.mem_univ vlast⟩⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₁₂.symm, Finset.mem_erase.mpr
        ⟨hv₀₂, Finset.mem_univ v₂⟩⟩),
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv₀₁, Finset.mem_univ v₁⟩),
      Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ, Fintype.card_fin]
    omega
  have hcard3 : #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = 3) = 1 := by
    rw [hf3, Finset.card_singleton]
  exact ⟨hmem, hcard1, hcard2, hcard3⟩

/-- For `n ≥ 4`, `subdividedClawFin n` is connected. -/
theorem connected_subdividedClawFin {n : ℕ} (hn : 4 ≤ n) : (subdividedClawFin n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine Connected.mk fun u v ↦ ?_
  have hreach : ∀ k (hk : k < n), (subdividedClawFin n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k by omega) with
        rfl | rfl | rfl | rfl | hk4
      · exact Reachable.refl _
      · exact Adj.reachable (by rw [subdividedClawFin_adj]; simp)
      · exact Adj.reachable (by rw [subdividedClawFin_adj]; simp)
      · exact Adj.reachable (by rw [subdividedClawFin_adj]; simp)
      · have hprev := ih (k - 1) (by omega) (by omega)
        have hadj : (subdividedClawFin n).Adj ⟨k - 1, by omega⟩ ⟨k, hk⟩ := by
          rw [subdividedClawFin_adj]; right; left; dsimp only; exact ⟨by omega, by omega⟩
        exact hprev.trans hadj.reachable
  exact (hreach u.val u.isLt).symm.trans (hreach v.val v.isLt)

/-- Edge count of `subdividedClawFin n`: `#(subdividedClawFin n).edgeFinset = n - 1`
for `4 ≤ n`. -/
theorem card_edgeFinset_subdividedClawFin {n : ℕ} (hn : 4 ≤ n) :
    #(subdividedClawFin n).edgeFinset = n - 1 := by
  obtain ⟨hmem, hcard1, hcard2, hcard3⟩ := subdividedClawFin_degree_classes hn
  have hsum := (subdividedClawFin n).sum_degrees_eq_twice_card_edges
  have hfib : ∑ u : Fin n, (subdividedClawFin n).degree u =
      ∑ d ∈ ({1, 2, 3} : Finset ℕ),
        #(Finset.univ.filter fun u : Fin n ↦ (subdividedClawFin n).degree u = d) * d := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u ↦ (subdividedClawFin n).degree u)
      (t := ({1, 2, 3} : Finset ℕ)) fun u _ ↦ hmem u]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_congr rfl fun u hu ↦ (Finset.mem_filter.mp hu).2, Finset.sum_const,
      smul_eq_mul]
  have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have h23 : (2 : ℕ) ≠ 3 := by decide
  rw [hfib, Finset.sum_insert h12, Finset.sum_pair h23, hcard1, hcard2, hcard3] at hsum
  omega

/-- For `n ≥ 4`, the subdivided claw `subdividedClawFin n` is a tree. -/
theorem isTree_subdividedClawFin {n : ℕ} (hn : 4 ≤ n) : (subdividedClawFin n).IsTree := by
  rw [isTree_iff_connected_and_card]
  refine ⟨connected_subdividedClawFin hn, ?_⟩
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, card_edgeFinset_subdividedClawFin hn,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  omega

/-- Exact evaluation on the subdivided claw $Y_n$ (`subdividedClawFin n`) for `4 ≤ n` and
`0 < p`: `(subdividedClawFin n).sigmaTotalPowerIrregularity p = (4 * (n : ℝ) - 16) + 3 * 2 ^ p`.
-/
theorem sigmaTotalPowerIrregularity_subdividedClawFin {n : ℕ} (hn : 4 ≤ n) {p : ℝ}
    (hp : 0 < p) :
    (subdividedClawFin n).sigmaTotalPowerIrregularity p =
      (4 * (n : ℝ) - 16) + 3 * (2 : ℝ) ^ p := by
  obtain ⟨hmem, hcard1, hcard2, hcard3⟩ := subdividedClawFin_degree_classes hn
  rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_eq_sum_classes_of_subset hp _ hmem]
  have h12 : (1 : ℕ) ∉ ({2, 3} : Finset ℕ) := by decide
  have h23 : (2 : ℕ) ≠ 3 := by decide
  have hf1 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 1 < y) = {2, 3} := by decide
  have hf2 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 2 < y) = {3} := by decide
  have hf3 : ({1, 2, 3} : Finset ℕ).filter (fun y ↦ 3 < y) = ∅ := by decide
  rw [Finset.sum_insert h12, Finset.sum_pair h23, hf1, hf2, hf3,
    Finset.sum_pair h23, Finset.sum_singleton, Finset.sum_empty, add_zero,
    hcard1, hcard2, hcard3, Nat.cast_sub hn]
  norm_num [Real.one_rpow]
  ring

end Families

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Evaluation on `pathGraph 4` at `p = 1 / 2`: `(pathGraph 4).sigmaTotalPowerIrregularity (1 / 2)
= 4`. -/
theorem sigmaTotalPowerIrregularity_pathGraph_four_half :
    (pathGraph 4).sigmaTotalPowerIrregularity (1 / 2) = 4 := by
  rw [sigmaTotalPowerIrregularity_pathGraph_of_three_le (by decide) (by norm_num)]
  norm_num

/-- Negative regularity witness: `pathGraph 4` is not regular (detected at `p = 1 / 2`). -/
theorem not_isRegular_pathGraph_four : ¬(pathGraph 4).IsRegular := by
  rw [← (pathGraph 4).sigmaTotalPowerIrregularity_eq_zero_iff_isRegular
      (by norm_num : (0 : ℝ) < 1 / 2),
    sigmaTotalPowerIrregularity_pathGraph_four_half]
  norm_num

/-- Positive non-vacuity witness: `subdividedClawFin 5` is a tree. -/
theorem isTree_subdividedClawFin_five : (subdividedClawFin 5).IsTree :=
  isTree_subdividedClawFin (by decide)

/-- Evaluation on `subdividedClawFin 5` for `0 < p`: `4 + 3 * 2 ^ p`. -/
theorem sigmaTotalPowerIrregularity_subdividedClawFin_five {p : ℝ} (hp : 0 < p) :
    (subdividedClawFin 5).sigmaTotalPowerIrregularity p = 4 + 3 * (2 : ℝ) ^ p := by
  rw [sigmaTotalPowerIrregularity_subdividedClawFin (by decide) hp]
  norm_num

/-- Evaluation on `subdividedClawFin 5` at `p = 1`: `10`. -/
theorem sigmaTotalPowerIrregularity_subdividedClawFin_five_one :
    (subdividedClawFin 5).sigmaTotalPowerIrregularity 1 = 10 := by
  rw [sigmaTotalPowerIrregularity_subdividedClawFin_five one_pos]
  norm_num

/-- Evaluation on `subdividedClawFin 5` at `p = 2`: `16`. -/
theorem sigmaTotalPowerIrregularity_subdividedClawFin_five_two :
    (subdividedClawFin 5).sigmaTotalPowerIrregularity 2 = 16 := by
  rw [sigmaTotalPowerIrregularity_subdividedClawFin_five two_pos]
  norm_num

/-- Negative regularity witness: `subdividedClawFin 5` is not regular. -/
theorem not_isRegular_subdividedClawFin_five : ¬(subdividedClawFin 5).IsRegular := by
  rw [← (subdividedClawFin 5).sigmaTotalPowerIrregularity_eq_zero_iff_isRegular
      (by norm_num : (0 : ℝ) < 1),
    sigmaTotalPowerIrregularity_subdividedClawFin_five_one]
  norm_num

/-- Strictness witness for the distinct-degree pair bound on `subdividedClawFin 5` at `p = 1`:
there are `7` distinct-degree pairs while `sigmaTotalPowerIrregularity 1 = 10`. -/
theorem card_distinct_degree_pairs_lt_subdividedClawFin_five :
    (#((⊤ : SimpleGraph (Fin 5)).edgeFinset.filter fun e ↦
        Sym2.lift ⟨fun a b ↦
          decide ((subdividedClawFin 5).degree a ≠ (subdividedClawFin 5).degree b),
          fun _ _ ↦ by simp [ne_comm]⟩ e = true) : ℝ) <
      (subdividedClawFin 5).sigmaTotalPowerIrregularity 1 := by
  refine card_distinct_degree_pairs_lt_sigmaTotalPowerIrregularity
    (subdividedClawFin 5) (by norm_num : (0 : ℝ) < 1)
    (u := ⟨0, by decide⟩) (v := ⟨1, by decide⟩) ?_
  rw [degree_subdividedClawFin_zero (by decide), degree_subdividedClawFin_one (by decide)]
  norm_num

/-- Positive regularity witness: `⊤ : SimpleGraph (Fin 4)` is regular with vanishing
`sigmaTotalPowerIrregularity (1 / 2) = 0`. -/
theorem sigmaTotalPowerIrregularity_top_fin_four_half :
    (⊤ : SimpleGraph (Fin 4)).IsRegular ∧
      (⊤ : SimpleGraph (Fin 4)).sigmaTotalPowerIrregularity (1 / 2) = 0 :=
  ⟨isRegular_top, sigmaTotalPowerIrregularity_top (by norm_num)⟩

/-- Complement-invariance evaluation on the disconnected `Fin 4` graph `(starGraph (0 : Fin 4))ᶜ`.
-/
theorem sigmaTotalPowerIrregularity_compl_starGraph_fin_four {p : ℝ} (hp : 0 < p) :
    ((starGraph (0 : Fin 4))ᶜ).sigmaTotalPowerIrregularity p = 3 * (2 : ℝ) ^ p := by
  rw [sigmaTotalPowerIrregularity_compl, sigmaTotalPowerIrregularity_starGraph (by decide) hp]
  norm_num

/-- Disconnected separation witness for arbitrary `p > 0`: `(starGraph (0 : Fin 4))ᶜ` has
vanishing edgewise $\sigma$-irregularity yet strictly positive `sigmaTotalPowerIrregularity p`. -/
theorem exists_disconnected_sigmaIrregularity_zero_power_pos_fin_four {p : ℝ} (hp : 0 < p) :
    ∃ G : SimpleGraph (Fin 4), ∀ [DecidableRel G.Adj],
      ¬G.Connected ∧ ¬G.IsRegular ∧ G.sigmaIrregularity = 0 ∧
        0 < G.sigmaTotalPowerIrregularity p := by
  let d₀ : DecidableRel (starGraph (0 : Fin 4))ᶜ.Adj := inferInstance
  refine ⟨(starGraph (0 : Fin 4))ᶜ, ?_⟩
  intro hDec
  obtain rfl : hDec = d₀ := Subsingleton.elim _ _
  have hpos : 0 < ((starGraph (0 : Fin 4))ᶜ).sigmaTotalPowerIrregularity p := by
    rw [sigmaTotalPowerIrregularity_compl_starGraph_fin_four hp]
    positivity
  exact ⟨not_connected_compl_starGraph_fin_four, not_isRegular_compl_starGraph_fin_four,
    sigmaIrregularity_compl_starGraph_fin_four, hpos⟩

/-- Sharpness witness for `p = 0`: the regular graph `⊤ : SimpleGraph (Fin 3)` has
`sigmaTotalPowerIrregularity 0 = 3 ≠ 0`. -/
theorem sigmaTotalPowerIrregularity_top_fin_three_zero :
    (⊤ : SimpleGraph (Fin 3)).sigmaTotalPowerIrregularity 0 = 3 := by
  rw [sigmaTotalPowerIrregularity_def, pairPowerDeviation_zero]
  norm_num

end Witnesses

end SimpleGraph
