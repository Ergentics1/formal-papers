module

public import PaperLib.Combinatorics.SimpleGraph.TwoDensity
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Copy

import PaperLib.Combinatorics.ExtremalGraphTheory.ErdosStone
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.CopyHypergraph
import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Ramsey
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Data.Fintype.Perm
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# The Supersaturated Random Turán Theorem in $G(n, p)$

This module establishes edge-count concentration for binomial random graphs $G(n, p)$, proves the
**supersaturated random Turán theorem** (the KŁR-regime sparse supersaturated
Erdős–Stone–Simonovits theorem of Conlon–Gowers, Schacht, and Conlon–Gowers–Samotij–Schacht)
unconditionally under standard Lean axioms via the Balogh–Morris–Samotij / Saxton–Thomason
hypergraph container method, derives its labelled-copy and $L$-free random Turán consequences, and
proves explicit base cases and hypothesis-sharpness counterexamples:

1. **Edge-count concentration in $G(n, p)$**: whenever $p_n n^2 \to +\infty$ and $\delta > 0$,
   the edge count $|E(G)|$ of $G \sim G(n, p_n)$ satisfies
   $||E(G)| - p_n \binom{n}{2}| \le \delta p_n \binom{n}{2}$ with probability tending to $1$
   (`SimpleGraph.tendsto_binomialRandom_edgeSet_ncard_abs_sub_le`).
2. **Explicit base cases**: the single-edge regime $|E(L)| = 1$ with arbitrary isolated vertices
   (`SimpleGraph.supersaturated_random_turan_of_ncard_eq_one`) and the dense deterministic regime
   $p \equiv 1$, i.e. the Erdős–Simonovits supersaturation theorem
   (`SimpleGraph.supersaturated_turan_const_one`), deduced via subset double counting from
   `SimpleGraph.erdos_stone_of_density`.
3. **Supersaturated random Turán theorem and corollaries**:
   `SimpleGraph.supersaturated_random_turan` for any finite graph $L$ with $E(L) \neq \emptyset$
   above the $2$-density threshold $p_n n^{1 / m_2(L)} \to +\infty$ (proved by combining
   `SimpleGraph.supersaturated_turan_const_one` with
   `PaperLib.SimpleGraph.tendsto_supersaturated_random_of_deterministic`), together with its
   labelled copy count transfer (`SimpleGraph.supersaturated_random_turan_labelledCopyCount`) and
   the random Turán / Erdős–Stone–Simonovits theorem (`SimpleGraph.random_turan`).
4. **Sharpness counterexamples**: failure at $\varepsilon = 0$ witnessed by bipartite balanced Turán
   graphs for $K_3$ (`SimpleGraph.not_supersaturated_turan_zero_eps_triangle`), and failure below
   the $2$-density threshold at $p_n = n^{-4/3} \ll n^{-1 / m_2(K_3)} = n^{-1/2}$ despite
   $p_n n^2 \to +\infty$
   (`SimpleGraph.not_supersaturated_random_turan_below_threshold_triangle`).

## Main declarations

- **Edge-count concentration**: `SimpleGraph.tendsto_binomialRandom_edgeSet_ncard_abs_sub_le`.
- **Base cases**: `SimpleGraph.supersaturated_random_turan_of_ncard_eq_one`,
  `SimpleGraph.supersaturated_turan_const_one`.
- **Main theorem & corollaries**: `SimpleGraph.supersaturated_random_turan`,
  `SimpleGraph.supersaturated_random_turan_labelledCopyCount`, `SimpleGraph.random_turan`.
- **Sharpness counterexamples**: `SimpleGraph.not_supersaturated_turan_zero_eps_triangle`,
  `SimpleGraph.not_supersaturated_random_turan_below_threshold_triangle`.

## References

- D. Conlon and W. T. Gowers, *Combinatorial theorems in sparse random sets*, Ann. of Math. (2)
  **184** (2016), no. 2, 367–454.
- M. Schacht, *Extremal results for random discrete structures*, Ann. of Math. (2) **184** (2016),
  no. 2, 333–365.
- D. Conlon, W. T. Gowers, W. Samotij, and M. Schacht, *Sparse regularity lemmas and the KŁR
  conjecture*, Israel J. Math. **203** (2014), no. 1, 535–580, Theorem 1.10.
- J. Balogh, R. Morris, and W. Samotij, *Independent sets in hypergraphs*, J. Amer. Math. Soc.
  **28** (2015), no. 3, 669–709.
- D. Saxton and A. Thomason, *Hypergraph containers*, Invent. Math. **201** (2015), no. 3,
  925–992.
- P. Erdős and M. Simonovits, *Supersaturated graphs and hypergraphs*, Combinatorica **3** (1983),
  no. 2, 181–192.
-/

public section

namespace SimpleGraph

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

/-! ### 1. Edge-Count Concentration in $G(n, p)$ -/

private lemma sq_le_four_mul_choose_two {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := by
  have h2 : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
  have hnat : n ^ 2 ≤ 4 * n.choose 2 := by
    have hle : n ≤ 2 * (n - 1) := by lia
    calc
      n ^ 2 = n * n := sq n
      _ ≤ n * (2 * (n - 1)) := Nat.mul_le_mul_left n hle
      _ = 2 * (n * (n - 1)) := by ring
      _ = 2 * (2 * n.choose 2) := by rw [h2]
      _ = 4 * n.choose 2 := by ring
  exact_mod_cast hnat

/-- **Edge-count concentration in $G(n, p)$**: for any sequence of edge probabilities
`p : ℕ → unitInterval` with `(p n : ℝ) * (n : ℝ) ^ 2 → +∞` and any relative tolerance `0 < δ`,
the probability under `G(Fin n, p n)` that
`|(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)|` is at most
`δ * (p n : ℝ) * (n.choose 2 : ℝ)` tends to `1` as `n → ∞`. -/
theorem tendsto_binomialRandom_edgeSet_ncard_abs_sub_le {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)| ≤
            δ * (p n : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  let A : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)| ≤
        δ * (p n : ℝ) * (n.choose 2 : ℝ)}
  have hcompl_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)ᶜ) Filter.atTop (nhds 0) := by
    have hupper :
        Filter.Tendsto (fun n : ℕ ↦ 4 * (δ ^ 2 * ((p n : ℝ) * (n : ℝ) ^ 2))⁻¹)
          Filter.atTop (nhds 0) := by
      simpa using
        ((tendsto_inv_atTop_zero.comp
          (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hδ) hp)).const_mul 4)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hp.eventually (Filter.eventually_ge_atTop 4)] with n hn4
    have hn2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : (n : ℝ) ≤ 1 := by exact_mod_cast (by lia : n ≤ 1)
      have hp1 : (p n : ℝ) ≤ 1 := (p n).2.2
      have hprod : (p n : ℝ) * (n : ℝ) ^ 2 ≤ 1 := by
        nlinarith [(p n).2.1, Nat.cast_nonneg (α := ℝ) n]
      linarith
    have hpn_pos : 0 < (p n : ℝ) := by
      by_contra hle
      have hp0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
      simp [hp0] at hn4
      linarith
    have hc2_pos : (0 : ℝ) < (n.choose 2 : ℝ) := by
      exact_mod_cast Nat.choose_pos hn2
    let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (G.edgeSet.ncard : ℝ)
    have hX_meas : Measurable X := fun s _ ↦ (Set.toFinite (X ⁻¹' s)).measurableSet
    have hX_Lp : MemLp X 2 G(Fin n, p n) :=
      MemLp.of_bound hX_meas.aestronglyMeasurable (Nat.card (Sym2 (Fin n)) : ℝ)
        (Filter.Eventually.of_forall fun G ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
          exact_mod_cast G.edgeSet.ncard_le_card)
    set c : ℝ := δ * (p n : ℝ) * (n.choose 2 : ℝ)
    have hc_pos : 0 < c := by positivity
    have hmean : ∫ G, X G ∂G(Fin n, p n) = (p n : ℝ) * (n.choose 2 : ℝ) := by
      rw [integral_edgeSet_ncard_binomialRandom, Fintype.card_fin, mul_comm]
    have hsub : (A n)ᶜ ⊆ {G : SimpleGraph (Fin n) | c ≤ |X G - ∫ G', X G' ∂G(Fin n, p n)|} := by
      intro G hG
      simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
      simp only [Set.mem_ofPred_eq, hmean]
      exact hG.le
    have hcheb_enn :=
      ProbabilityTheory.meas_ge_le_variance_div_sq (μ := G(Fin n, p n)) hX_Lp hc_pos
    have hvar_nn : 0 ≤ Var[X; G(Fin n, p n)] / c ^ 2 :=
      div_nonneg (variance_nonneg _ _) (sq_nonneg c)
    have hcheb : (G(Fin n, p n)).real (A n)ᶜ ≤ Var[X; G(Fin n, p n)] / c ^ 2 := by
      calc
        (G(Fin n, p n)).real (A n)ᶜ
          ≤ (G(Fin n, p n)).real {G | c ≤ |X G - ∫ G', X G' ∂G(Fin n, p n)|} :=
            measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ (ENNReal.ofReal (Var[X; G(Fin n, p n)] / c ^ 2)).toReal := by
            rw [measureReal_def]
            exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn
        _ = Var[X; G(Fin n, p n)] / c ^ 2 := ENNReal.toReal_ofReal hvar_nn
    have hvar_le : Var[X; G(Fin n, p n)] ≤ (p n : ℝ) * (n.choose 2 : ℝ) := by
      rw [variance_edgeSet_ncard_binomialRandom, Fintype.card_fin]
      have h1 : 1 - (p n : ℝ) ≤ 1 := by linarith [(p n).2.1]
      nlinarith
    have hsq4 : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := sq_le_four_mul_choose_two hn2
    have hpc_pos : 0 < (p n : ℝ) * (n.choose 2 : ℝ) := mul_pos hpn_pos hc2_pos
    have hpn2_pos : 0 < (p n : ℝ) * (n : ℝ) ^ 2 := by linarith
    calc
      (G(Fin n, p n)).real (A n)ᶜ ≤ Var[X; G(Fin n, p n)] / c ^ 2 := hcheb
      _ ≤ ((p n : ℝ) * (n.choose 2 : ℝ)) / (δ * (p n : ℝ) * (n.choose 2 : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
      _ = (δ ^ 2 * ((p n : ℝ) * (n.choose 2 : ℝ)))⁻¹ := by
          field_simp [hδ.ne', hpc_pos.ne']
      _ ≤ 4 * (δ ^ 2 * ((p n : ℝ) * (n : ℝ) ^ 2))⁻¹ := by
          rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀
            (mul_pos (sq_pos_of_pos hδ) hpc_pos) (mul_pos (sq_pos_of_pos hδ) hpn2_pos)]
          calc
            1 * (δ ^ 2 * ((p n : ℝ) * (n : ℝ) ^ 2))
              = (δ ^ 2 * (p n : ℝ)) * (n : ℝ) ^ 2 := by ring
            _ ≤ (δ ^ 2 * (p n : ℝ)) * (4 * (n.choose 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hsq4 (by positivity)
            _ = 4 * (δ ^ 2 * ((p n : ℝ) * (n.choose 2 : ℝ))) := by ring
  have heq : (fun n : ℕ ↦ (G(Fin n, p n)).real (A n)) =
      fun n : ℕ ↦ 1 - (G(Fin n, p n)).real (A n)ᶜ := by
    ext n
    rw [probReal_compl_eq_one_sub (Set.toFinite (A n)).measurableSet]
    ring
  rw [heq]
  simpa using tendsto_const_nhds.sub hcompl_tendsto

/-! ### 2. Explicit Base Cases -/

private lemma labelledCopyCount_le_factorial_mul_copyCount {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (L : SimpleGraph W) :
    G.labelledCopyCount L ≤ (Fintype.card W).factorial * G.copyCount L := by
  classical
  rw [labelledCopyCount, ← Finset.card_univ, copyCount_eq_card_image_copyToSubgraph]
  let U : Finset (Copy L G) := Finset.univ
  have hfib_le : ∀ H ∈ U.image Copy.toSubgraph,
      #(U.filter fun c : Copy L G ↦ c.toSubgraph = H) ≤ (Fintype.card W).factorial := by
    intro H hH
    obtain ⟨c₀, -, rfl⟩ := Finset.mem_image.mp hH
    let F : Finset (Copy L G) := U.filter fun c : Copy L G ↦ c.toSubgraph = c₀.toSubgraph
    rw [← Fintype.card_coe F, ← Fintype.card_perm]
    let e₀ : W ≃ Set.range c₀ := Equiv.ofInjective c₀ c₀.injective
    have hrange : ∀ c : F, Set.range c.1 = Set.range c₀ := by
      intro c
      have heq : c.1.toSubgraph = c₀.toSubgraph := (Finset.mem_filter.mp c.2).2
      have hv := congrArg Subgraph.verts heq
      simpa [Copy.toSubgraph] using hv
    let Φ : F → Equiv.Perm W := fun c ↦
      ((Equiv.ofInjective c.1 c.1.injective).trans
        (Equiv.subtypeEquivRight fun y ↦ by rw [hrange c])).trans e₀.symm
    refine Fintype.card_le_of_injective Φ fun c₁ c₂ hΦ ↦ Subtype.ext <| Copy.ext fun x ↦ ?_
    have hx := congrArg (fun (π : Equiv.Perm W) ↦ (e₀ (π x)).1) hΦ
    simpa [Φ, e₀] using hx
  calc
    #U = ∑ H ∈ U.image Copy.toSubgraph, #(U.filter fun c ↦ c.toSubgraph = H) :=
      Finset.card_eq_sum_card_fiberwise fun _ _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ _)
    _ ≤ ∑ _ ∈ U.image Copy.toSubgraph, (Fintype.card W).factorial := Finset.sum_le_sum hfib_le
    _ = (Fintype.card W).factorial * #(U.image Copy.toSubgraph) := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma pow_le_two_pow_mul_descFactorial_sub_two {n k : ℕ} (hn : 2 * (k + 2) ≤ n) :
    n ^ k ≤ 2 ^ k * (n - 2).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn' : 2 * (k + 2) ≤ n := by lia
    have hstep : n ≤ 2 * (n - 2 - k) := by lia
    calc
      n ^ (k + 1) = n ^ k * n := pow_succ n k
      _ ≤ (2 ^ k * (n - 2).descFactorial k) * (2 * (n - 2 - k)) :=
        Nat.mul_le_mul (ih hn') hstep
      _ = 2 ^ (k + 1) * ((n - 2 - k) * (n - 2).descFactorial k) := by ring
      _ = 2 ^ (k + 1) * (n - 2).descFactorial (k + 1) := by
        rw [Nat.descFactorial_succ]

private lemma pow_le_two_pow_mul_descFactorial {n k : ℕ} (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * n.descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hn' : 2 * k ≤ n := by lia
    have hstep : n ≤ 2 * (n - k) := by lia
    calc
      n ^ (k + 1) = n ^ k * n := pow_succ n k
      _ ≤ (2 ^ k * n.descFactorial k) * (2 * (n - k)) :=
        Nat.mul_le_mul (ih hn') hstep
      _ = 2 ^ (k + 1) * ((n - k) * n.descFactorial k) := by ring
      _ = 2 ^ (k + 1) * n.descFactorial (k + 1) := by
        rw [Nat.descFactorial_succ]

private lemma card_subtype_ne_pair {α : Type*} [Fintype α] [DecidableEq α]
    {a b : α} (hab : a ≠ b) :
    Fintype.card {x : α // x ≠ a ∧ x ≠ b} = Fintype.card α - 2 := by
  let s : Finset α := (Finset.univ.erase a).erase b
  calc
    Fintype.card {x : α // x ≠ a ∧ x ≠ b}
      = #(Finset.univ.filter fun x : α ↦ x ≠ a ∧ x ≠ b) := Fintype.card_subtype _
    _ = #s := by
        congr 1
        ext x
        simp [s, and_comm]
    _ = Fintype.card α - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ]
        lia

private lemma two_mul_edgeSet_ncard_mul_descFactorial_le_labelledCopyCount_of_ncard_eq_one
    {V W : Type*} [Fintype V] [Fintype W] (G : SimpleGraph V) {L : SimpleGraph W}
    (hL : L.edgeSet.ncard = 1) :
    2 * G.edgeSet.ncard * (Fintype.card V - 2).descFactorial (Fintype.card W - 2) ≤
      G.labelledCopyCount L := by
  classical
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hL
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have hadj₀ : L.Adj u₀ v₀ := by
    rw [← L.mem_edgeSet, he₀]
    exact Set.mem_singleton _
  have hne₀ : u₀ ≠ v₀ := L.ne_of_adj hadj₀
  have hL_adj : ∀ {x y : W}, L.Adj x y ↔ (x = u₀ ∧ y = v₀) ∨ (x = v₀ ∧ y = u₀) := by
    intro x y
    rw [← L.mem_edgeSet, he₀, Set.mem_singleton_iff, Sym2.eq_iff]
  let W' := {x : W // x ≠ u₀ ∧ x ≠ v₀}
  let V' : G.Dart → Type _ := fun d ↦ {y : V // y ≠ d.fst ∧ y ≠ d.snd}
  let Ψ : (Σ d : G.Dart, W' ↪ V' d) → Copy L G := fun ⟨d, ι⟩ ↦
    let f : W → V := fun x ↦
      if hx₁ : x = u₀ then d.fst else if hx₂ : x = v₀ then d.snd else (ι ⟨x, hx₁, hx₂⟩).1
    have hd_ne : d.fst ≠ d.snd := G.ne_of_adj d.adj
    have hf_u : f u₀ = d.fst := dite_eq_left rfl
    have hf_v : f v₀ = d.snd := (dite_eq_right hne₀.symm).trans (dite_eq_left rfl)
    have hf_other : ∀ {z : W} (hz₁ : z ≠ u₀) (hz₂ : z ≠ v₀), f z = (ι ⟨z, hz₁, hz₂⟩).1 :=
      fun hz₁ hz₂ ↦ (dite_eq_right hz₁).trans (dite_eq_right hz₂)
    have hf_hom : ∀ {x y : W}, L.Adj x y → G.Adj (f x) (f y) := by
      intro x y hxy
      rcases hL_adj.mp hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hf_u, hf_v]; exact d.adj
      · rw [hf_v, hf_u]; exact d.adj.symm
    have hf_inj : Function.Injective f := by
      intro x y hxy
      by_cases hx₁ : x = u₀
      · rw [hx₁, hf_u] at hxy
        by_cases hy₁ : y = u₀
        · exact hx₁.trans hy₁.symm
        · by_cases hy₂ : y = v₀
          · rw [hy₂, hf_v] at hxy; exact (hd_ne hxy).elim
          · rw [hf_other hy₁ hy₂] at hxy; exact ((ι ⟨y, hy₁, hy₂⟩).2.1 hxy.symm).elim
      · by_cases hx₂ : x = v₀
        · rw [hx₂, hf_v] at hxy
          by_cases hy₁ : y = u₀
          · rw [hy₁, hf_u] at hxy; exact (hd_ne hxy.symm).elim
          · by_cases hy₂ : y = v₀
            · exact hx₂.trans hy₂.symm
            · rw [hf_other hy₁ hy₂] at hxy; exact ((ι ⟨y, hy₁, hy₂⟩).2.2 hxy.symm).elim
        · rw [hf_other hx₁ hx₂] at hxy
          by_cases hy₁ : y = u₀
          · rw [hy₁, hf_u] at hxy; exact ((ι ⟨x, hx₁, hx₂⟩).2.1 hxy).elim
          · by_cases hy₂ : y = v₀
            · rw [hy₂, hf_v] at hxy; exact ((ι ⟨x, hx₁, hx₂⟩).2.2 hxy).elim
            · rw [hf_other hy₁ hy₂] at hxy
              exact congrArg Subtype.val (ι.injective (Subtype.ext hxy))
    ⟨⟨f, hf_hom⟩, hf_inj⟩
  have hΨ_inj : Function.Injective Ψ := by
    rintro ⟨d₁, ι₁⟩ ⟨d₂, ι₂⟩ hEq
    have hu : Ψ ⟨d₁, ι₁⟩ u₀ = Ψ ⟨d₂, ι₂⟩ u₀ := congrArg (fun c : Copy L G ↦ c u₀) hEq
    have hv : Ψ ⟨d₁, ι₁⟩ v₀ = Ψ ⟨d₂, ι₂⟩ v₀ := congrArg (fun c : Copy L G ↦ c v₀) hEq
    have hd_fst : d₁.fst = d₂.fst := by simpa [Ψ] using hu
    have hd_snd : d₁.snd = d₂.snd := by simpa [Ψ, hne₀.symm] using hv
    have hd : d₁ = d₂ := Dart.ext _ _ (Prod.ext hd_fst hd_snd)
    subst hd
    refine Sigma.ext rfl (heq_of_eq <| DFunLike.ext _ _ fun x ↦ Subtype.ext ?_)
    have hx := congrArg (fun c : Copy L G ↦ c x.1) hEq
    simpa [Ψ, x.2.1, x.2.2] using hx
  have hcard_le : Fintype.card (Σ d : G.Dart, W' ↪ V' d) ≤ G.labelledCopyCount L := by
    rw [labelledCopyCount]
    exact Fintype.card_le_of_injective Ψ hΨ_inj
  have hW'_card : Fintype.card W' = Fintype.card W - 2 := card_subtype_ne_pair hne₀
  have hsigma : Fintype.card (Σ d : G.Dart, W' ↪ V' d) =
      2 * G.edgeSet.ncard * (Fintype.card V - 2).descFactorial (Fintype.card W - 2) := by
    rw [Fintype.card_sigma]
    have hterm : ∀ d : G.Dart, Fintype.card (W' ↪ V' d) =
        (Fintype.card V - 2).descFactorial (Fintype.card W - 2) := by
      intro d
      rw [Fintype.card_embedding_eq, hW'_card, card_subtype_ne_pair (G.ne_of_adj d.adj)]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, G.dart_card_eq_twice_card_edges,
      ← Set.ncard_coe_finset, coe_edgeFinset]
  linarith

/-- **Unconditional single-edge base case** (`L.edgeSet.ncard = 1`) of
`SimpleGraph.supersaturated_random_turan`, proved under standard Lean axioms for an arbitrary
finite vertex set `W` (allowing any number of isolated vertices alongside the single edge). -/
theorem supersaturated_random_turan_of_ncard_eq_one {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.ncard = 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                    (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                  (G'.copyCount L : ℝ)})
          Filter.atTop (nhds 1) := by
  cases nonempty_fintype W
  classical
  obtain ⟨e₀, he₀⟩ := Set.ncard_eq_one.mp hL
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have hadj₀ : L.Adj u₀ v₀ := by
    rw [← L.mem_edgeSet, he₀]
    exact Set.mem_singleton _
  have hne₀ : u₀ ≠ v₀ := L.ne_of_adj hadj₀
  have hw2 : 2 ≤ Fintype.card W := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, hne₀⟩
  have hcol2 : L.Colorable 2 := by
    refine ⟨Coloring.mk (fun x ↦ if x = u₀ then 0 else 1) fun {x y} hxy ↦ ?_⟩
    have hmem : s(x, y) ∈ L.edgeSet := L.mem_edgeSet.mpr hxy
    rw [he₀, Set.mem_singleton_iff, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hne₀.symm]
  have hchr : L.chromaticNumber = 2 :=
    le_antisymm hcol2.chromaticNumber_le (two_le_chromaticNumber_of_adj hadj₀)
  have hchr_toNat : (L.chromaticNumber.toNat : ℝ) = 2 := by
    rw [hchr]; norm_num
  set w : ℕ := Fintype.card W
  let δ : ℝ := ε / (2 * (2 : ℝ) ^ (w - 2) * (w.factorial : ℝ))
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun p _ ↦ ?_⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 * w)] with n hn
  have hn2 : 2 ≤ n := by lia
  have huniv :
      {G : SimpleGraph (Fin n) |
        ∀ G' : SimpleGraph (Fin n), G' ≤ G →
          (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
              (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
            (G'.copyCount L : ℝ)} = Set.univ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro G' _ hedge
    rw [hchr_toNat] at hedge
    have hedge' : ε * (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by linarith
    have hsq4 : (n : ℝ) ^ 2 ≤ 4 * (n.choose 2 : ℝ) := sq_le_four_mul_choose_two hn2
    have hedge_sq : (ε / 4) * (p n : ℝ) * (n : ℝ) ^ 2 ≤ (G'.edgeSet.ncard : ℝ) := by
      calc
        (ε / 4) * (p n : ℝ) * (n : ℝ) ^ 2
          = ((ε / 4) * (p n : ℝ)) * (n : ℝ) ^ 2 := by ring
        _ ≤ ((ε / 4) * (p n : ℝ)) * (4 * (n.choose 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsq4 (mul_nonneg (by positivity) (p n).2.1)
        _ = ε * (p n : ℝ) * (n.choose 2 : ℝ) := by ring
        _ ≤ (G'.edgeSet.ncard : ℝ) := hedge'
    have hdesc_nat : n ^ (w - 2) ≤ 2 ^ (w - 2) * (n - 2).descFactorial (w - 2) :=
      pow_le_two_pow_mul_descFactorial_sub_two (by lia : 2 * (w - 2 + 2) ≤ n)
    have hdesc_real :
        (n : ℝ) ^ (w - 2) / (2 : ℝ) ^ (w - 2) ≤ ((n - 2).descFactorial (w - 2) : ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      have hcast :
          ((n ^ (w - 2) : ℕ) : ℝ) ≤
            ((2 ^ (w - 2) * (n - 2).descFactorial (w - 2) : ℕ) : ℝ) := by
        exact_mod_cast hdesc_nat
      simpa [mul_comm] using hcast
    have hlab_nat :=
      two_mul_edgeSet_ncard_mul_descFactorial_le_labelledCopyCount_of_ncard_eq_one G' hL
    have hlab_real :
        2 * (G'.edgeSet.ncard : ℝ) * ((n - 2).descFactorial (w - 2) : ℝ) ≤
          (G'.labelledCopyCount L : ℝ) := by
      simpa [Fintype.card_fin] using (Nat.cast_le (α := ℝ).mpr hlab_nat)
    have hcopy_nat := labelledCopyCount_le_factorial_mul_copyCount G' L
    have hcopy_real :
        (G'.labelledCopyCount L : ℝ) ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
      exact_mod_cast hcopy_nat
    have hpow_w : (n : ℝ) ^ w = (n : ℝ) ^ 2 * (n : ℝ) ^ (w - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hw2]
    have hprod_le :
        (ε / (2 * (2 : ℝ) ^ (w - 2))) * (n : ℝ) ^ w * (p n : ℝ) ≤
          (G'.labelledCopyCount L : ℝ) := by
      calc
        (ε / (2 * (2 : ℝ) ^ (w - 2))) * (n : ℝ) ^ w * (p n : ℝ)
          = 2 * ((ε / 4) * (p n : ℝ) * (n : ℝ) ^ 2) *
              ((n : ℝ) ^ (w - 2) / (2 : ℝ) ^ (w - 2)) := by
            rw [hpow_w]; ring
        _ ≤ 2 * (G'.edgeSet.ncard : ℝ) * ((n - 2).descFactorial (w - 2) : ℝ) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hedge_sq zero_le_two) hdesc_real
              (by positivity) (by positivity)
        _ ≤ (G'.labelledCopyCount L : ℝ) := hlab_real
    rw [Nat.card_eq_fintype_card, hL, pow_one]
    have hmul_fac :
        (w.factorial : ℝ) * (δ * (n : ℝ) ^ w * (p n : ℝ)) ≤
          (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
      calc
        (w.factorial : ℝ) * (δ * (n : ℝ) ^ w * (p n : ℝ))
          = (ε / (2 * (2 : ℝ) ^ (w - 2))) * (n : ℝ) ^ w * (p n : ℝ) := by
            dsimp [δ]; field_simp [hfac_pos.ne']
        _ ≤ (G'.labelledCopyCount L : ℝ) := hprod_le
        _ ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := hcopy_real
    exact le_of_mul_le_mul_left hmul_fac hfac_pos
  rw [huniv, probReal_univ]

private lemma card_powersetCard_filter_subset {α : Type*} [Fintype α] [DecidableEq α]
    {T : Finset α} {k : ℕ} (hTk : #T ≤ k) :
    #((Finset.univ : Finset α).powersetCard k |>.filter fun S ↦ T ⊆ S) =
      (Fintype.card α - #T).choose (k - #T) := by
  let A := (Finset.univ : Finset α).powersetCard k |>.filter fun S ↦ T ⊆ S
  let B := ((Finset.univ : Finset α) \ T).powersetCard (k - #T)
  have hbij : A ≃ B :=
    { toFun := fun S ↦ ⟨S.1 \ T, by
        obtain ⟨hSpow, hTS⟩ := Finset.mem_filter.mp S.2
        have hScard : #S.1 = k := (Finset.mem_powersetCard.mp hSpow).2
        refine Finset.mem_powersetCard.mpr ⟨fun x hx ↦ ?_, ?_⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
        · rw [Finset.card_sdiff_of_subset hTS, hScard]⟩
      invFun := fun R ↦ ⟨T ∪ R.1, by
        obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp R.2
        have hdisj : Disjoint T R.1 :=
          Finset.disjoint_left.mpr fun x hxT hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
          Finset.subset_union_left⟩
        rw [Finset.card_union_of_disjoint hdisj, hRcard, Nat.add_sub_of_le hTk]⟩
      left_inv := fun S ↦ Subtype.ext (Finset.union_sdiff_of_subset (Finset.mem_filter.mp S.2).2)
      right_inv := fun R ↦ Subtype.ext <| by
        have hRsub := (Finset.mem_powersetCard.mp R.2).1
        have hdisj : Disjoint T R.1 :=
          Finset.disjoint_left.mpr fun x hxT hxR ↦ (Finset.mem_sdiff.mp (hRsub hxR)).2 hxT
        exact Finset.union_sdiff_cancel_left hdisj }
  rw [← Fintype.card_coe A, Fintype.card_congr hbij, Fintype.card_coe B,
    Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ T),
    Finset.card_univ]

private lemma sum_powersetCard_card_edgeFinset_induce {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : ℕ} (hM : 2 ≤ M) :
    ∑ S ∈ (Finset.univ : Finset V).powersetCard M,
        (G.induce (S : Set V)).edgeFinset.card =
      G.edgeFinset.card * (Fintype.card V - 2).choose (M - 2) := by
  classical
  have h2_ind : ∀ S : Finset V,
      2 * (G.induce (S : Set V)).edgeFinset.card =
        ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0 := by
    intro S
    rw [← (G.induce (S : Set V)).sum_degrees_eq_twice_card_edges]
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree]
    have hbij : (G.induce (S : Set V)).neighborFinset u ≃ S.filter (G.Adj u.1) :=
      { toFun := fun v ↦ ⟨v.1.1, Finset.mem_filter.mpr ⟨v.1.2,
          (mem_neighborFinset (G.induce (S : Set V)) u v.1).mp v.2⟩⟩
        invFun := fun v ↦ ⟨⟨v.1, (Finset.mem_filter.mp v.2).1⟩,
          (mem_neighborFinset (G.induce (S : Set V)) u ⟨v.1, (Finset.mem_filter.mp v.2).1⟩).mpr
            (Finset.mem_filter.mp v.2).2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    rw [← Fintype.card_coe, Fintype.card_congr hbij, Fintype.card_coe, Finset.card_filter]
  have h2_G : 2 * G.edgeFinset.card =
      ∑ u : V, ∑ v : V, if G.Adj u v then 1 else 0 := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [← card_neighborFinset_eq_degree, ← Finset.card_filter]
    congr 1
    ext v
    simp [mem_neighborFinset]
  suffices hmul2 :
      2 * (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
        (G.induce (S : Set V)).edgeFinset.card) =
      2 * (G.edgeFinset.card * (Fintype.card V - 2).choose (M - 2)) from
    Nat.eq_of_mul_eq_mul_left Nat.zero_lt_two hmul2
  rw [Finset.mul_sum]
  simp_rw [h2_ind]
  have hexpand : ∀ S : Finset V,
      (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then 1 else 0) =
        ∑ u : V, ∑ v : V, if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0 := by
    intro S
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun u _ hu ↦ by simp [hu])]
    refine Finset.sum_congr rfl fun u hu ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ by simp [hv])]
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    simp [hu, hv]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext u
    rw [Finset.sum_comm]
  have hinner : ∀ u v : V,
      (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
          if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0) =
        (if G.Adj u v then 1 else 0) * (Fintype.card V - 2).choose (M - 2) := by
    intro u v
    by_cases huv : G.Adj u v
    · have hne : u ≠ v := G.ne_of_adj huv
      let T : Finset V := {u, v}
      have hTcard : #T = 2 := Finset.card_pair hne
      have hfilt :
          (∑ S ∈ (Finset.univ : Finset V).powersetCard M,
              if u ∈ S ∧ v ∈ S ∧ G.Adj u v then 1 else 0) =
            #((Finset.univ : Finset V).powersetCard M |>.filter fun S ↦ T ⊆ S) := by
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hsub_iff : T ⊆ S ↔ u ∈ S ∧ v ∈ S := by
          simp [T, Finset.insert_subset_iff]
        simp [huv, hsub_iff]
      rw [hfilt, card_powersetCard_filter_subset (hTcard ▸ hM), hTcard, ite_eq_left huv, one_mul]
    · simp [huv]
  simp_rw [hinner]
  conv_lhs =>
    arg 2; ext u
    rw [← Finset.sum_mul]
  rw [← Finset.sum_mul, ← h2_G, mul_assoc]

private lemma subset_averaging_labelledCopyCount_ge {W : Type*} [Fintype W]
    {L : SimpleGraph W} {r M n : ℕ} {ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (hM_w : Fintype.card W ≤ M) (hM_2 : 2 ≤ M) (hn : M ≤ n)
    (G' : SimpleGraph (Fin n))
    (hedge : (1 - 1 / (r : ℝ) + ε) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ))
    (hcont : ∀ S : Finset (Fin n), #S = M →
      (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
        ((G'.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) →
      L ⊑ G'.induce (S : Set (Fin n))) :
    (ε / 2) * (n.choose (Fintype.card W) : ℝ) ≤
      (M.choose (Fintype.card W) : ℝ) * (G'.labelledCopyCount L : ℝ) := by
  classical
  set w : ℕ := Fintype.card W
  have hedge_fin :
      (1 - 1 / (r : ℝ) + ε) * (n.choose 2 : ℝ) ≤ (G'.edgeFinset.card : ℝ) := by
    rwa [← Set.ncard_coe_finset, coe_edgeFinset]
  let P : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard M
  let D : Finset (Finset (Fin n)) := P.filter fun S ↦
    (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
      ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)
  have hsum_edges :
      (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) =
        (G'.edgeFinset.card : ℝ) * ((n - 2).choose (M - 2) : ℝ) := by
    have hnat := sum_powersetCard_card_edgeFinset_induce G' hM_2
    simpa [P, Fintype.card_fin] using congrArg (Nat.cast (R := ℝ)) hnat
  have hchoose_2 : (n.choose M : ℝ) * (M.choose 2 : ℝ) =
      (n.choose 2 : ℝ) * ((n - 2).choose (M - 2) : ℝ) := by
    exact_mod_cast Nat.choose_mul hM_2 (n := n)
  have hsum_lower :
      (1 - 1 / (r : ℝ) + ε) * (n.choose M : ℝ) * (M.choose 2 : ℝ) ≤
        ∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
    rw [hsum_edges, mul_assoc, hchoose_2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hedge_fin (Nat.cast_nonneg _)
  have h1r_nonneg : 0 ≤ 1 - 1 / (r : ℝ) + ε / 2 := by
    have hr1_real : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    have hdiv : 1 / (r : ℝ) ≤ 1 := div_le_one_of_le₀ hr1_real (by positivity)
    linarith
  have hsum_upper :
      (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ)) ≤
        (1 - 1 / (r : ℝ) + ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) +
          (#D : ℝ) * (M.choose 2 : ℝ) := by
    have hterm : ∀ S ∈ P,
        ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤
          (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) +
            (if S ∈ D then (M.choose 2 : ℝ) else 0) := by
      intro S hSP
      by_cases hSD : S ∈ D
      · rw [ite_eq_left hSD]
        have hScard : #S = M := (Finset.mem_powersetCard.mp hSP).2
        have hle_M2 : (G'.induce (S : Set (Fin n))).edgeFinset.card ≤ M.choose 2 := by
          rw [← Set.ncard_coe_finset, coe_edgeFinset]
          have htop : (Sym2.diagSetᶜ : Set (Sym2 S)).ncard = M.choose 2 := by
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl,
              Fintype.card_coe, hScard]
          rw [← htop]
          exact Set.ncard_le_ncard (G'.induce (S : Set (Fin n))).edgeSet_subset_compl_diagSet
            (Set.toFinite _)
        have hle_real :
            ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) ≤ (M.choose 2 : ℝ) := by
          exact_mod_cast hle_M2
        nlinarith [Nat.cast_nonneg (α := ℝ) (M.choose 2)]
      · rw [ite_eq_right hSD, add_zero]
        have hlt : ¬ (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
            ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) :=
          fun hge ↦ hSD (Finset.mem_filter.mpr ⟨hSP, hge⟩)
        linarith
    calc
      (∑ S ∈ P, ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ))
        ≤ ∑ S ∈ P, ((1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) +
            if S ∈ D then (M.choose 2 : ℝ) else 0) := Finset.sum_le_sum hterm
      _ = (∑ _ ∈ P, (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ)) +
            ∑ S ∈ P, (if S ∈ D then (M.choose 2 : ℝ) else 0) := Finset.sum_add_distrib
      _ = (1 - 1 / (r : ℝ) + ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) +
            (#D : ℝ) * (M.choose 2 : ℝ) := by
          have hPcard : #P = n.choose M := by simp [P, Finset.card_powersetCard]
          have hDsub : P.filter (· ∈ D) = D := by
            ext S
            simp only [Finset.mem_filter]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨(Finset.mem_filter.mp h).1, h⟩⟩
          rw [Finset.sum_const, hPcard, nsmul_eq_mul, ← Finset.sum_filter, hDsub,
            Finset.sum_const, nsmul_eq_mul]
          ring
  have hD_card_ge : (ε / 2) * (n.choose M : ℝ) ≤ (#D : ℝ) := by
    have hM2_pos : (0 : ℝ) < (M.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_2)
    have hmul :
        (ε / 2) * (n.choose M : ℝ) * (M.choose 2 : ℝ) ≤ (#D : ℝ) * (M.choose 2 : ℝ) := by
      linarith
    exact le_of_mul_le_mul_right hmul hM2_pos
  have hD_cont : ∀ S ∈ D, L ⊑ G'.induce (S : Set (Fin n)) := by
    intro S hSD
    obtain ⟨hSP, hSdens⟩ := Finset.mem_filter.mp hSD
    rw [← Set.ncard_coe_finset, coe_edgeFinset] at hSdens
    exact hcont S (Finset.mem_powersetCard.mp hSP).2 hSdens
  let pickCopy : ∀ S : D, Copy L G' := fun S ↦
    (Copy.induce G' (S.1 : Set (Fin n))).comp (hD_cont S.1 S.2).some
  have hpick_sub : ∀ S : D, Finset.univ.map (pickCopy S).toEmbedding ⊆ S.1 := by
    intro S x hx
    obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hx
    exact ((hD_cont S.1 S.2).some u).2
  have hD_le_copies : #D ≤ (n - w).choose (M - w) * G'.labelledCopyCount L := by
    let U : Finset D := Finset.univ
    have hfib : ∀ c ∈ U.image pickCopy,
        #(U.filter fun S : D ↦ pickCopy S = c) ≤ (n - w).choose (M - w) := by
      intro c _
      let T : Finset (Fin n) := Finset.univ.map c.toEmbedding
      have hTcard : #T = w := by simp [T, w]
      let target := P.filter fun S : Finset (Fin n) ↦ T ⊆ S
      have htarget_card : #target = (n - w).choose (M - w) := by
        rw [card_powersetCard_filter_subset (hTcard.symm ▸ hM_w), Fintype.card_fin, hTcard]
      rw [← htarget_card]
      refine Finset.card_le_card_of_injOn (fun S : D ↦ S.1) (fun S hS ↦ ?_)
        (fun S₁ _ S₂ _ h ↦ Subtype.ext h)
      have hc : pickCopy S = c := (Finset.mem_filter.mp hS).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp S.2).1, ?_⟩
      simpa [T, hc] using hpick_sub S
    calc
      #D = #U := (Fintype.card_coe D).symm
      _ = ∑ c ∈ U.image pickCopy, #(U.filter fun S : D ↦ pickCopy S = c) :=
          Finset.card_eq_sum_card_fiberwise fun _ _ ↦
            Finset.mem_image_of_mem _ (Finset.mem_univ _)
      _ ≤ ∑ _ ∈ U.image pickCopy, (n - w).choose (M - w) := Finset.sum_le_sum hfib
      _ = (n - w).choose (M - w) * #(U.image pickCopy) := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ (n - w).choose (M - w) * G'.labelledCopyCount L := by
          apply Nat.mul_le_mul_left
          rw [labelledCopyCount, Fintype.card_eq_nat_card, ← Fintype.card_eq_nat_card]
          exact (U.image pickCopy).card_le_univ
  have hM_choose_w_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_w)
  have hchoose_w : (n.choose M : ℝ) * (M.choose w : ℝ) =
      (n.choose w : ℝ) * ((n - w).choose (M - w) : ℝ) := by
    exact_mod_cast Nat.choose_mul hM_w (n := n)
  have hnw_pos : (0 : ℝ) < ((n - w).choose (M - w) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by lia : M - w ≤ n - w))
  have hD_le_real : (#D : ℝ) ≤ ((n - w).choose (M - w) : ℝ) * (G'.labelledCopyCount L : ℝ) := by
    exact_mod_cast hD_le_copies
  have hmul :
      ((ε / 2) * (n.choose w : ℝ)) * ((n - w).choose (M - w) : ℝ) ≤
        ((M.choose w : ℝ) * (G'.labelledCopyCount L : ℝ)) *
          ((n - w).choose (M - w) : ℝ) := by
    calc
      ((ε / 2) * (n.choose w : ℝ)) * ((n - w).choose (M - w) : ℝ)
        = (ε / 2) * ((n.choose w : ℝ) * ((n - w).choose (M - w) : ℝ)) := by ring
      _ = (ε / 2) * ((n.choose M : ℝ) * (M.choose w : ℝ)) := by rw [hchoose_w]
      _ = ((ε / 2) * (n.choose M : ℝ)) * (M.choose w : ℝ) := by ring
      _ ≤ (#D : ℝ) * (M.choose w : ℝ) :=
          mul_le_mul_of_nonneg_right hD_card_ge hM_choose_w_pos.le
      _ ≤ (((n - w).choose (M - w) : ℝ) * (G'.labelledCopyCount L : ℝ)) *
            (M.choose w : ℝ) :=
          mul_le_mul_of_nonneg_right hD_le_real hM_choose_w_pos.le
      _ = ((M.choose w : ℝ) * (G'.labelledCopyCount L : ℝ)) *
            ((n - w).choose (M - w) : ℝ) := by ring
  exact le_of_mul_le_mul_right hmul hnw_pos

/-- **Erdős–Simonovits Supersaturation Theorem** (`p ≡ 1` deterministic base case of
`SimpleGraph.supersaturated_random_turan`), proved unconditionally under standard Lean axioms from
`SimpleGraph.erdos_stone_of_density`: for every finite graph `L` with `L.edgeSet.Nonempty` and
every `0 < ε`, there exists `0 < δ` such that for all sufficiently large `n`, every graph
`G' : SimpleGraph (Fin n)` with at least
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (n.choose 2 : ℝ)` edges contains at least
`δ * (n : ℝ) ^ Nat.card W` unlabelled copies of `L`. -/
theorem supersaturated_turan_const_one {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ G' : SimpleGraph (Fin n),
          (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (n.choose 2 : ℝ) ≤
            (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ Nat.card W ≤ (G'.copyCount L : ℝ) := by
  cases nonempty_fintype W
  classical
  set w : ℕ := Fintype.card W
  obtain ⟨e₀, he₀⟩ := hL
  induction e₀ using Sym2.ind with | _ u₀ v₀ =>
  have hadj₀ : L.Adj u₀ v₀ := L.mem_edgeSet.mp he₀
  have hw2 : 2 ≤ w := Fintype.one_lt_card_iff.mpr ⟨u₀, v₀, L.ne_of_adj hadj₀⟩
  have hchr_ge : 2 ≤ L.chromaticNumber := two_le_chromaticNumber_of_adj hadj₀
  have hchr_le : L.chromaticNumber ≤ w := chromaticNumber_le_card
  have hchr_ne_top : L.chromaticNumber ≠ ⊤ := (hchr_le.trans_lt (ENat.natCast_lt_top w)).ne
  set p_chr : ℕ := L.chromaticNumber.toNat
  have hp_chr_ge : 2 ≤ p_chr := by
    have hcast : (p_chr : ℕ∞) = L.chromaticNumber := ENat.natCast_toNat_eq_self.mpr hchr_ne_top
    exact Nat.cast_le (α := ℕ∞).mp (hchr_ge.trans_eq hcast.symm)
  set r : ℕ := p_chr - 1
  have hr : 0 < r := by lia
  have hr1 : r + 1 = p_chr := by lia
  have hL_emb : L ⊑ completeEquipartiteGraph (r + 1) w := by
    have hcol : L.Colorable (r + 1) := by
      rw [hr1]
      exact colorable_chromaticNumber_of_fintype L
    obtain ⟨C⟩ := hcol
    let eW : W ≃ Fin w := Fintype.equivFin W
    refine ⟨⟨⟨fun x ↦ (C x, eW x), fun {x y} hxy ↦ ?_⟩,
      fun x y hxy ↦ eW.injective (congrArg Prod.snd hxy)⟩⟩
    simpa [completeEquipartiteGraph_adj] using C.valid hxy
  obtain ⟨M₀, hES⟩ := erdos_stone_of_density hr w (show 0 < ε / 4 by positivity)
  let M : ℕ := max (max M₀ w) (max 2 ⌈4 * (1 + ε) / ε⌉₊)
  have hM_M₀ : M₀ ≤ M := (le_max_left M₀ w).trans (le_max_left _ _)
  have hM_w : w ≤ M := (le_max_right M₀ w).trans (le_max_left _ _)
  have hM_2 : 2 ≤ M := (le_max_left 2 _).trans (le_max_right _ _)
  have hM_ceil : 4 * (1 + ε) / ε ≤ (M : ℝ) := by
    calc
      4 * (1 + ε) / ε ≤ (⌈4 * (1 + ε) / ε⌉₊ : ℝ) := Nat.le_ceil _
      _ ≤ (max 2 ⌈4 * (1 + ε) / ε⌉₊ : ℝ) := by exact_mod_cast le_max_right 2 _
      _ ≤ (M : ℝ) := by exact_mod_cast le_max_right (max M₀ w) _
  have hfac_pos : (0 : ℝ) < (w.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos w)
  have hM_choose_w_pos : (0 : ℝ) < (M.choose w : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hM_w)
  let δ : ℝ := ε / (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop (2 * M)] with n hn G' hedge
  have hr_eq : ((L.chromaticNumber.toNat : ℝ) - 1) = (r : ℝ) := by
    change (p_chr : ℝ) - 1 = (r : ℝ)
    have : (r : ℝ) + 1 = (p_chr : ℝ) := by exact_mod_cast hr1
    linarith
  rw [hr_eq] at hedge
  have hcont : ∀ S : Finset (Fin n), #S = M →
      (1 - 1 / (r : ℝ) + ε / 2) * (M.choose 2 : ℝ) ≤
        ((G'.induce (S : Set (Fin n))).edgeSet.ncard : ℝ) →
      L ⊑ G'.induce (S : Set (Fin n)) := by
    intro S hS_card hSdens
    have hScard : Fintype.card (S : Set (Fin n)) = M := (Fintype.card_coe S).trans hS_card
    have hM2_eq : (M.choose 2 : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
      have h2 : 2 * M.choose 2 = M * (M - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self M).two_dvd
      have h2r : (2 : ℝ) * (M.choose 2 : ℝ) = (M : ℝ) * ((M : ℝ) - 1) := by
        have := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_sub (by lia : 1 ≤ M)] using this
      linarith
    have hεM : 1 + ε ≤ (ε / 4) * (M : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hM_ceil (show (0 : ℝ) ≤ ε / 4 by positivity)
      have hcancel : (ε / 4) * (4 * (1 + ε) / ε) = 1 + ε := by field_simp [hε.ne']
      linarith
    have hdens_ES :
        (1 - 1 / (r : ℝ) + ε / 4) * ((Fintype.card (S : Set (Fin n)) : ℝ) ^ 2 / 2) ≤
          ((G'.induce (S : Set (Fin n))).edgeFinset.card : ℝ) := by
      rw [hScard]
      rw [← (G'.induce (S : Set (Fin n))).coe_edgeFinset, Set.ncard_coe_finset, hM2_eq] at hSdens
      have h1r_pos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      have hdiff :
          (1 - 1 / (r : ℝ) + ε / 2) * ((M : ℝ) * ((M : ℝ) - 1) / 2) -
            (1 - 1 / (r : ℝ) + ε / 4) * ((M : ℝ) ^ 2 / 2) =
          ((M : ℝ) / 2) * ((ε / 4) * (M : ℝ) - (1 - 1 / (r : ℝ) + ε / 2)) := by ring
      have hsub_nn : 0 ≤ (ε / 4) * (M : ℝ) - (1 - 1 / (r : ℝ) + ε / 2) := by linarith
      have hprod_nn : 0 ≤ ((M : ℝ) / 2) * ((ε / 4) * (M : ℝ) - (1 - 1 / (r : ℝ) + ε / 2)) :=
        mul_nonneg (by positivity) hsub_nn
      linarith
    exact hL_emb.trans (hES (G'.induce (S : Set (Fin n))) (hScard ▸ hM_M₀) hdens_ES)
  have hlab_lower :=
    subset_averaging_labelledCopyCount_ge hr hε hM_w hM_2 (by lia : M ≤ n) G' hedge hcont
  have hpow_le_choose : (n : ℝ) ^ w ≤ (2 : ℝ) ^ w * (w.factorial : ℝ) * (n.choose w : ℝ) := by
    have hnat : n ^ w ≤ 2 ^ w * (w.factorial * n.choose w) := by
      rw [← Nat.descFactorial_eq_factorial_mul_choose]
      exact pow_le_two_pow_mul_descFactorial (by lia : 2 * w ≤ n)
    simpa [mul_assoc] using (Nat.cast_le (α := ℝ).mpr hnat)
  have hcopy_real : (G'.labelledCopyCount L : ℝ) ≤ (w.factorial : ℝ) * (G'.copyCount L : ℝ) := by
    exact_mod_cast labelledCopyCount_le_factorial_mul_copyCount G' L
  rw [Nat.card_eq_fintype_card]
  have hdenom_pos : (0 : ℝ) < 2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ) := by
    positivity
  have hkey :
      (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) * (δ * (n : ℝ) ^ w) ≤
        (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) *
          (G'.copyCount L : ℝ) := by
    calc
      (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) * (δ * (n : ℝ) ^ w)
        = ε * (n : ℝ) ^ w := by
          dsimp [δ]
          field_simp [hdenom_pos.ne']
      _ ≤ ε * ((2 : ℝ) ^ w * (w.factorial : ℝ) * (n.choose w : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_le_choose hε.le
      _ = (2 * (2 : ℝ) ^ w * (w.factorial : ℝ)) * ((ε / 2) * (n.choose w : ℝ)) := by ring
      _ ≤ (2 * (2 : ℝ) ^ w * (w.factorial : ℝ)) *
            ((M.choose w : ℝ) * (G'.labelledCopyCount L : ℝ)) :=
          mul_le_mul_of_nonneg_left hlab_lower (by positivity)
      _ = (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) * (M.choose w : ℝ)) *
            (G'.labelledCopyCount L : ℝ) := by ring
      _ ≤ (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) * (M.choose w : ℝ)) *
            ((w.factorial : ℝ) * (G'.copyCount L : ℝ)) :=
          mul_le_mul_of_nonneg_left hcopy_real (by positivity)
      _ = (2 * (2 : ℝ) ^ w * (w.factorial : ℝ) ^ 2 * (M.choose w : ℝ)) *
            (G'.copyCount L : ℝ) := by ring
  exact le_of_mul_le_mul_left hkey hdenom_pos

/-! ### 3. The Supersaturated Random Turán Theorem and Corollaries -/

/-- **Supersaturated Random Turán Theorem** (Conlon–Gowers, *Ann. of Math.* (2) **184** (2016),
no. 2, 367–454; Schacht, *Ann. of Math.* (2) **184** (2016), no. 2, 333–365;
Conlon–Gowers–Samotij–Schacht, *Israel J. Math.* **203** (2014), no. 1, 535–580, Theorem 1.10;
Balogh–Morris–Samotij, *J. Amer. Math. Soc.* **28** (2015), no. 3, 669–709;
Saxton–Thomason, *Invent. Math.* **201** (2015), no. 3, 925–992):
for every simple graph `L` on a finite vertex type `W` with at least one edge
(`L.edgeSet.Nonempty`) and every `0 < ε`, there exists `0 < δ` such that for any edge-probability
sequence `p : ℕ → unitInterval` above the `2`-density threshold
`(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞`, with probability tending to `1` in
`G(Fin n, p n)`, every subgraph `G' ≤ G` having at least
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (p n : ℝ) * (n.choose 2 : ℝ)` edges contains
at least `δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard` unlabelled copies of `L`. -/
theorem supersaturated_random_turan {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                    (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                  (G'.copyCount L : ℝ)})
          Filter.atTop (nhds 1) := by
  cases nonempty_fintype W
  obtain ⟨c₀, hc₀, hES⟩ :=
    supersaturated_turan_const_one hL (show 0 < min ε (1 / 4) / 2 by positivity)
  simpa only [Nat.card_eq_fintype_card] using
    PaperLib.SimpleGraph.tendsto_supersaturated_random_of_deterministic hL hε hc₀
      (by simpa only [Nat.card_eq_fintype_card] using hES)

/-- Labelled-copy corollary of `SimpleGraph.supersaturated_random_turan`: above the `2`-density
threshold, with probability tending to `1` in `G(Fin n, p n)`, every dense subgraph `G' ≤ G`
contains at least `δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard` labelled copies
`G'.labelledCopyCount L` of `L`. -/
theorem supersaturated_random_turan_labelledCopyCount {W : Type*} [Fintype W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ p : ℕ → unitInterval,
        Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
          Filter.atTop Filter.atTop →
        Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                    (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ Fintype.card W * (p n : ℝ) ^ L.edgeSet.ncard ≤
                  (G'.labelledCopyCount L : ℝ)})
          Filter.atTop (nhds 1) := by
  obtain ⟨δ, hδ, hp_lim⟩ := supersaturated_random_turan hL hε
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (hp_lim p hp) tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  refine measureReal_mono (fun G hG G' hG' hedge ↦ ?_) (measure_ne_top _ _)
  have hcopy := hG G' hG' hedge
  rw [Nat.card_eq_fintype_card] at hcopy
  exact hcopy.trans (Nat.cast_le.mpr copyCount_le_labelledCopyCount)

/-- **Random Turán / Erdős–Stone–Simonovits Theorem** (Conlon–Gowers 2016; Schacht 2016): for
every simple graph `L` on a finite vertex type `W` with `L.edgeSet.Nonempty`, every `0 < ε`, and
every `p : ℕ → unitInterval` with `(p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity) → +∞`, with
probability tending to `1` in `G(Fin n, p n)`, every `L`-free subgraph `G' ≤ G` has at most
`(1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) * (p n : ℝ) * (n.choose 2 : ℝ)` edges. -/
theorem random_turan {W : Type*} [Finite W]
    {L : SimpleGraph W} (hL : L.edgeSet.Nonempty) {ε : ℝ} (hε : 0 < ε)
    {p : ℕ → unitInterval}
    (hp : Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ (1 / L.twoDensity))
      Filter.atTop Filter.atTop) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real
        {G : SimpleGraph (Fin n) |
          ∀ G' : SimpleGraph (Fin n), G' ≤ G → L.Free G' →
            (G'.edgeSet.ncard : ℝ) ≤
              (1 - 1 / ((L.chromaticNumber.toNat : ℝ) - 1) + ε) *
                (p n : ℝ) * (n.choose 2 : ℝ)})
      Filter.atTop (nhds 1) := by
  obtain ⟨δ, hδ, hp_lim⟩ := supersaturated_random_turan hL hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hp_lim p hp) tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ ↦
      (measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)).trans_eq probReal_univ)
  filter_upwards [Filter.eventually_ge_atTop 1,
    hp.eventually (Filter.eventually_gt_atTop 0)] with n hn1 hprod_pos
  refine measureReal_mono (fun G hG G' hG' hfree ↦ ?_) (measure_ne_top _ _)
  by_contra! hgt
  have hpn_pos : 0 < (p n : ℝ) := by
    by_contra hle
    have hp0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp hle) (p n).2.1
    simp [hp0] at hprod_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hpos : 0 < δ * (n : ℝ) ^ Nat.card W * (p n : ℝ) ^ L.edgeSet.ncard := by positivity
  have hcopy := hG G' hG' hgt.le
  have hzero : G'.copyCount L = 0 := copyCount_eq_zero.mpr hfree
  rw [hzero, Nat.cast_zero] at hcopy
  linarith

/-! ### 4. Hypothesis-Sharpness Counterexamples -/

private lemma chromaticNumber_toNat_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) = 3 := by
  rw [chromaticNumber_top, Fintype.card_fin]
  norm_num

/-- **Sharpness at `ε = 0` (`K_3` Turán-graph obstruction)**: the positive density surplus `0 < ε`
cannot be omitted even deterministically (`p ≡ 1`). On even vertex counts `n = 2 * m` (`m ≥ 1`),
the balanced bipartite Turán graph `turanGraph (2 * m) 2` has `m ^ 2 > (1 / 2) * (2 * m).choose 2`
edges yet contains zero copies of `K_3`. -/
theorem not_supersaturated_turan_zero_eps_triangle :
    ¬ (∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ n : ℕ in Filter.atTop,
        ∀ G' : SimpleGraph (Fin n),
          (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1)) *
              (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
          δ * (n : ℝ) ^ 3 ≤ (G'.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ)) := by
  rintro ⟨δ, hδ, hev⟩
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hev
  let m : ℕ := max N₀ 1
  have hm1 : 1 ≤ m := le_max_right N₀ 1
  have hmN₀ : N₀ ≤ 2 * m := by
    have : N₀ ≤ m := le_max_left N₀ 1
    lia
  let G' : SimpleGraph (Fin (2 * m)) := turanGraph (2 * m) 2
  have hturan_le := sub_le_card_edgeFinset_turanGraph_real (2 * m) 2 (by decide)
  have hchoose2 : ((2 * m).choose 2 : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) / 2 := by
    have h2 : 2 * (2 * m).choose 2 = (2 * m) * (2 * m - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (2 * m)).two_dvd
    have h2r : (2 : ℝ) * ((2 * m).choose 2 : ℝ) = (2 * (m : ℝ)) * (2 * (m : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) h2
      simpa [Nat.cast_sub (by lia : 1 ≤ 2 * m)] using this
    linarith
  have hedge :
      (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1)) *
          ((2 * m).choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) := by
    classical
    rw [chromaticNumber_toNat_top_fin_three, ← G'.coe_edgeFinset, Set.ncard_coe_finset]
    change _ ≤ ((turanGraph (2 * m) 2).edgeFinset.card : ℝ)
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hcast2m : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast2m] at hturan_le
    rw [hchoose2]
    nlinarith
  have hcf : G'.CliqueFree 3 := turanGraph_cliqueFree (n := 2 * m) (r := 2) (by decide)
  have hfree : (⊤ : SimpleGraph (Fin 3)).Free G' := by
    rw [Free, not_nonempty_iff, ← cliqueFree_iff_isEmpty_copy_top_fin]
    exact hcf
  have hcopy0 : G'.copyCount (⊤ : SimpleGraph (Fin 3)) = 0 := copyCount_eq_zero.mpr hfree
  have hbound := hN₀ (2 * m) hmN₀ G' hedge
  rw [hcopy0, Nat.cast_zero] at hbound
  have hm_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (by lia : 0 < 2 * m)
  have hpos : 0 < δ * ((2 * m : ℕ) : ℝ) ^ 3 := by positivity
  linarith

/-- **Sharpness below the `2`-density threshold**: for `K_3` (`m_2(K_3) = 2`, critical threshold
`n^{-1/2}`), there exists `p : ℕ → unitInterval` (`p n = n^{-4/3}` for `n ≥ 1`) satisfying
`p n * n ^ 2 = n ^ (2 / 3) → +∞` such that for every `0 < δ`, the supersaturated random Turán
conclusion at `ε = 1 / 4` fails to hold with probability tending to `1` (in fact its probability
tends to `0`, because `G(Fin n, p n)` simultaneously has `(1 ± o(1)) p n * n.choose 2` edges and
is `K_3`-free with probability tending to `1`). -/
theorem not_supersaturated_random_turan_below_threshold_triangle :
    ∃ p : ℕ → unitInterval,
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop ∧
      ∀ δ : ℝ, 0 < δ →
        ¬ Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real
            {G : SimpleGraph (Fin n) |
              ∀ G' : SimpleGraph (Fin n), G' ≤ G →
                (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1) + 1 / 4) *
                    (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
                δ * (n : ℝ) ^ 3 * (p n : ℝ) ^ 3 ≤
                  (G'.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ)})
          Filter.atTop (nhds 1) := by
  let p : ℕ → unitInterval := fun n ↦
    if hn : n = 0 then 0
    else
      ⟨(n : ℝ) ^ (-(4 / 3 : ℝ)), Real.rpow_nonneg (Nat.cast_nonneg n) _, by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
        simpa using Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : -(4 / 3 : ℝ) ≤ 0)⟩
  have hp_val : ∀ {n : ℕ}, 1 ≤ n → (p n : ℝ) = (n : ℝ) ^ (-(4 / 3 : ℝ)) := by
    intro n hn
    have hne : n ≠ 0 := by lia
    simp [p, hne]
  have hp_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (p n : ℝ) * (n : ℝ) ^ 2) Filter.atTop Filter.atTop := by
    have hrpow :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 / 3 : ℝ))) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    refine hrpow.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [hp_val hn1, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  refine ⟨p, hp_tendsto, fun δ hδ hlim1 ↦ ?_⟩
  let S : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      ∀ G' : SimpleGraph (Fin n), G' ≤ G →
        (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1) + 1 / 4) *
            (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G'.edgeSet.ncard : ℝ) →
        δ * (n : ℝ) ^ 3 * (p n : ℝ) ^ 3 ≤
          (G'.copyCount (⊤ : SimpleGraph (Fin 3)) : ℝ)}
  let E₁ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) |
      |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)| ≤
        (1 / 4 : ℝ) * (p n : ℝ) * (n.choose 2 : ℝ)}
  let E₂ : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n ↦
    {G : SimpleGraph (Fin n) | (⊤ : SimpleGraph (Fin 3)) ⊑ G}
  have hE₁_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (E₁ n)ᶜ) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (E₁ n))
        Filter.atTop (nhds 1) :=
      tendsto_binomialRandom_edgeSet_ncard_abs_sub_le hp_tendsto (by norm_num : (0 : ℝ) < 1 / 4)
    have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rw [sub_self] at hsub
    exact hsub.congr fun n ↦
      (probReal_compl_eq_one_sub (Set.toFinite (E₁ n)).measurableSet).symm
  have hK3_edges : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
    decide
  have hE₂_tendsto :
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (E₂ n)) Filter.atTop (nhds 0) := by
    refine PaperLib.SimpleGraph.tendsto_binomialRandom_real_isContained
      (⊤ : SimpleGraph (Fin 3)) Fin p ?_
    have hneg1 :
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 : ℝ))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop zero_lt_one).comp tendsto_natCast_atTop_atTop
    refine hneg1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    rw [Fintype.card_fin, Fintype.card_fin, hK3_edges, hp_val hn1,
      ← Real.rpow_natCast ((n : ℝ) ^ (-(4 / 3 : ℝ))) 3, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_add hn_pos]
    congr 1
    norm_num
  have hS_tendsto0 :
      Filter.Tendsto (fun n : ℕ ↦ (G(Fin n, p n)).real (S n)) Filter.atTop (nhds 0) := by
    have hsum0 :
        Filter.Tendsto
          (fun n : ℕ ↦ (G(Fin n, p n)).real (E₁ n)ᶜ + (G(Fin n, p n)).real (E₂ n))
          Filter.atTop (nhds 0) := by
      simpa using hE₁_tendsto.add hE₂_tendsto
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum0
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn1
    have hsub : S n ⊆ (E₁ n)ᶜ ∪ E₂ n := by
      intro G hGS
      by_cases hGE₁ : G ∈ E₁ n
      · right
        have habs :
            |(G.edgeSet.ncard : ℝ) - (p n : ℝ) * (n.choose 2 : ℝ)| ≤
              (1 / 4 : ℝ) * (p n : ℝ) * (n.choose 2 : ℝ) := hGE₁
        have hedge :
            (1 - 1 / (((⊤ : SimpleGraph (Fin 3)).chromaticNumber.toNat : ℝ) - 1) + 1 / 4) *
                (p n : ℝ) * (n.choose 2 : ℝ) ≤ (G.edgeSet.ncard : ℝ) := by
          rw [chromaticNumber_toNat_top_fin_three]
          linarith [(abs_sub_le_iff.mp habs).2]
        have hcopy := hGS G le_rfl hedge
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hp_pos : 0 < (p n : ℝ) := by
          rw [hp_val hn1]
          exact Real.rpow_pos_of_pos hn_pos _
        have hpos : 0 < δ * (n : ℝ) ^ 3 * (p n : ℝ) ^ 3 := by positivity
        have hcopy_pos : 0 < G.copyCount (⊤ : SimpleGraph (Fin 3)) := by
          exact_mod_cast (hpos.trans_le hcopy)
        exact copyCount_pos.mp hcopy_pos
      · exact Or.inl hGE₁
    exact (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique hlim1 hS_tendsto0
  norm_num at h10

end SimpleGraph
