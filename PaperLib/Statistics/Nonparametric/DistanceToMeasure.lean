/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Data.Fintype.OrderStatistic
public import PaperLib.Statistics.Nonparametric.NearestNeighbors
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Function.Monotone

/-!
# Distance-to-a-Measure, $p$-Nearest-Neighbor Radii, and Empirical $k$-NN Bridges

General probability-measure distance-to-a-measure (DTM) theory on pseudo-metric spaces following
Chazal, Cohen-Steiner, and Mérigot (2011): the $p$-nearest-neighbor radius
`ProbabilityTheory.nnRadius`, the normalized uniform reference measure
`ProbabilityTheory.dtmRefMeasure` on $(0, m)$, the $L^q$ distance-to-a-measure functional
`ProbabilityTheory.distanceToMeasure` for $q \in [1, \infty]$, $1$-Lipschitz spatial stability and
pointwise/square-root stability bounds, exact characterization of the empirical $p$-NN radius and
empirical DTM in terms of distance order statistics and tie-free `ProbabilityTheory.knnSet` sums,
and nontrivial continuous and empirical witnesses. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

- `ProbabilityTheory.nnRadius`: the $p$-nearest-neighbor radius $\delta_{P, p}(x)$.
- `ProbabilityTheory.dtmRefMeasure`: normalized uniform reference probability measure on $(0, m)$.
- `ProbabilityTheory.distanceToMeasure`: the $L^q(\nu_m)$ distance-to-a-measure functional.

## Main results

- `ProbabilityTheory.nnRadius_le_iff_le_measureReal`,
  `ProbabilityTheory.abs_nnRadius_sub_le_dist`, `ProbabilityTheory.nnRadius_eq_sSup_Ioo`,
  `ProbabilityTheory.measurable_nnRadius`: Galois equivalence, Lipschitz regularity,
  left-continuity, and Borel measurability of `nnRadius`.
- `ProbabilityTheory.distanceToMeasure_top`, `ProbabilityTheory.distanceToMeasure_eq_integral`,
  `ProbabilityTheory.abs_distanceToMeasure_sub_le_dist`,
  `ProbabilityTheory.abs_distanceToMeasure_sub_le_of_sqrt`: representations and stability of DTM.
- `ProbabilityTheory.nnRadius_empirical_eq_orderStatistic`,
  `ProbabilityTheory.distanceToMeasure_empirical_eq_sum_of_mul`,
  `ProbabilityTheory.distanceToMeasure_empirical_eq_sum_knnSet`,
  `ProbabilityTheory.exists_nontrivial_distanceToMeasure_witness`: empirical order-statistic and
  $k$-NN formulas and nontrivial continuous/empirical witnesses.

## References

* F. Chazal, D. Cohen-Steiner, and Q. Mérigot, *Geometric Inference for Probability Measures*,
  Foundations of Computational Mathematics **11** (2011), 733–751,
  doi:10.1007/s10208-011-9098-0.
* O. Kallenberg, *Foundations of Modern Probability*, 3rd ed., Probability Theory and Stochastic
  Modelling **99**, Springer, Cham, 2021, doi:10.1007/978-3-030-61871-1, ISBN 978-3-030-61870-4.

## Tags

distance-to-a-measure, nearest-neighbor radius, order statistics, empirical measure, stability
-/

public section

open Filter MeasureTheory Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### $p$-Nearest-Neighbor Radius -/

section NNRadius

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- The $p$-nearest-neighbor radius of a measure `P` at query `x`:
$\delta_{P, p}(x) = \inf \{ r > 0 : P(\overline{B}(x, r)) \ge p \}$. -/
@[expose] noncomputable def nnRadius (P : Measure α) (p : ℝ) (x : α) : ℝ :=
  sInf {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)}

/-- Definitional unfolding of `ProbabilityTheory.nnRadius`. -/
theorem nnRadius_def (P : Measure α) (p : ℝ) (x : α) :
    nnRadius P p x = sInf {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)} :=
  (rfl)

/-- Unconditional nonnegativity of `nnRadius`. -/
theorem nnRadius_nonneg (P : Measure α) (p : ℝ) (x : α) : 0 ≤ nnRadius P p x := by
  rw [nnRadius_def]; exact Real.sInf_nonneg fun _ hr ↦ hr.1.le

/-- Lower boundedness of the defining set of `nnRadius`. -/
theorem bddBelow_nnRadius_set (P : Measure α) (p : ℝ) (x : α) :
    BddBelow {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)} :=
  ⟨0, fun _ hr ↦ hr.1.le⟩

/-- For any probability measure `P` and level $p < 1$, the defining set of `nnRadius P p x` is
nonempty. -/
theorem nonempty_nnRadius_set {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1)
    (x : α) : {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)}.Nonempty := by
  let s : ℕ → Set α := fun n ↦ Metric.closedBall x ((n : ℝ) + 1)
  have hs_union : ⋃ n : ℕ, s n = Set.univ := Set.eq_univ_of_forall fun y ↦ by
    obtain ⟨n, hn⟩ := exists_nat_gt (dist y x)
    exact Set.mem_iUnion.mpr ⟨n, Metric.mem_closedBall.mpr (by linarith)⟩
  have htend : Tendsto (fun n : ℕ ↦ P (s n)) atTop (𝓝 (1 : ℝ≥0∞)) := by
    have h := MeasureTheory.tendsto_measure_iUnion_atTop (μ := P) (s := s) fun _ _ _ _ hy ↦
      Metric.mem_closedBall.mpr ((Metric.mem_closedBall.mp hy).trans (by gcongr))
    rwa [hs_union, measure_univ] at h
  obtain ⟨n, hn⟩ := (htend.eventually (eventually_gt_nhds (ENNReal.ofReal_lt_one.mpr hp))).exists
  exact ⟨(n : ℝ) + 1, by positivity, hn.le⟩

/-- At any nonpositive level $p \le 0$, `nnRadius P p x = 0`. -/
@[simp]
theorem nnRadius_of_nonpos (P : Measure α) {p : ℝ} (hp : p ≤ 0) (x : α) :
    nnRadius P p x = 0 := by
  have hset : {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)} = Set.Ioi 0 := by
    ext r; simp [ENNReal.ofReal_of_nonpos hp]
  rw [nnRadius_def, hset, csInf_Ioi]

/-- For a probability measure `P` and level $p > 1$, `nnRadius P p x` equals `0`. -/
theorem nnRadius_of_one_lt {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : 1 < p)
    (x : α) : nnRadius P p x = 0 := by
  have h1 : (1 : ℝ≥0∞) < ENNReal.ofReal p := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp)).mpr hp
  have hset : {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hr ↦ not_lt_of_ge (hr.2.trans prob_le_one) h1
  rw [nnRadius_def, hset, Real.sInf_empty]

/-- Monotonicity of `nnRadius` in the mass level $p < 1$. -/
@[gcongr]
theorem nnRadius_mono_left {P : Measure α} [IsProbabilityMeasure P] {p₁ p₂ : ℝ} (hp₂ : p₂ < 1)
    (hp : p₁ ≤ p₂) (x : α) : nnRadius P p₁ x ≤ nnRadius P p₂ x := by
  rw [nnRadius_def, nnRadius_def]
  exact csInf_le_csInf (bddBelow_nnRadius_set P p₁ x) (nonempty_nnRadius_set hp₂ x)
    fun r hr ↦ ⟨hr.1, (ENNReal.ofReal_le_ofReal hp).trans hr.2⟩

/-- Upper bound on `nnRadius P p x` whenever a closed ball of radius $r \ge 0$ carries mass at
least $p$. -/
theorem nnRadius_le_of_le_measureReal {P : Measure α} [IsFiniteMeasure P] {p r : ℝ} (hr : 0 ≤ r)
    {x : α} (h : p ≤ P.real (Metric.closedBall x r)) : nnRadius P p x ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hmass : ENNReal.ofReal p ≤ P (Metric.closedBall x (r + ε)) :=
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mpr h).trans
      (measure_mono (Metric.closedBall_subset_closedBall (by linarith)))
  rw [nnRadius_def]
  exact csInf_le (bddBelow_nnRadius_set P p x) ⟨by linarith, hmass⟩

/-- Outer continuity of closed-ball mass at `nnRadius P p x` for $p < 1$. -/
theorem le_measureReal_closedBall_nnRadius [OpensMeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) (x : α) :
    p ≤ P.real (Metric.closedBall x (nnRadius P p x)) := by
  let r₀ := nnRadius P p x
  let s : ℕ → Set α := fun k ↦ Metric.closedBall x (r₀ + 1 / ((k : ℝ) + 1))
  have hs_inter : ⋂ k : ℕ, s k = Metric.closedBall x r₀ := by
    ext y; simp only [s, Set.mem_iInter, Metric.mem_closedBall]
    refine ⟨fun hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_,
      fun hy k ↦ hy.trans (le_add_of_nonneg_right (by positivity))⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε; exact (hy k).trans (by linarith)
  have htend : Tendsto (fun k ↦ P (s k)) atTop (𝓝 (P (Metric.closedBall x r₀))) := by
    rw [← hs_inter]
    exact MeasureTheory.tendsto_measure_iInter_atTop
      (fun k ↦ Metric.isClosed_closedBall.measurableSet.nullMeasurableSet)
      (fun _ _ _ ↦ Metric.closedBall_subset_closedBall (by gcongr)) ⟨0, measure_ne_top P _⟩
  have hle : ∀ k : ℕ, ENNReal.ofReal p ≤ P (s k) := fun k ↦ by
    have hlt : nnRadius P p x < r₀ + 1 / ((k : ℝ) + 1) := by
      dsimp only [r₀]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    rw [nnRadius_def] at hlt
    obtain ⟨r', hr'mem, hr'lt⟩ := exists_lt_of_csInf_lt (nonempty_nnRadius_set hp x) hlt
    exact hr'mem.2.trans (measure_mono (Metric.closedBall_subset_closedBall hr'lt.le))
  exact (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp
    (ge_of_tendsto htend (Filter.Eventually.of_forall hle))

/-- Galois characterization of `nnRadius`: for $r \ge 0$ and $p < 1$,
$\delta_{P, p}(x) \le r \iff P(\overline{B}(x, r)) \ge p$. -/
theorem nnRadius_le_iff_le_measureReal [OpensMeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) (x : α) {r : ℝ} (hr : 0 ≤ r) :
    nnRadius P p x ≤ r ↔ p ≤ P.real (Metric.closedBall x r) :=
  ⟨fun h ↦ (le_measureReal_closedBall_nnRadius hp x).trans
      (measureReal_mono (Metric.closedBall_subset_closedBall h)),
    nnRadius_le_of_le_measureReal hr⟩

/-- Strict lower bound: if $r \ge 0$ and $P(\overline{B}(x, r)) < p < 1$, then
$r < \delta_{P, p}(x)$. -/
theorem lt_of_measureReal_lt_nnRadius [OpensMeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) {x : α} {r : ℝ} (hr : 0 ≤ r)
    (h : P.real (Metric.closedBall x r) < p) : r < nnRadius P p x :=
  lt_of_not_ge fun hle ↦ not_lt_of_ge ((nnRadius_le_iff_le_measureReal hp x hr).mp hle) h

/-- Equivalence characterizing $r < \delta_{P, p}(x)$ for $r \ge 0$ and $p < 1$. -/
theorem lt_nnRadius_iff_measureReal_lt [OpensMeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) (x : α) {r : ℝ} (hr : 0 ≤ r) :
    r < nnRadius P p x ↔ P.real (Metric.closedBall x r) < p := by
  rw [← not_le, ← not_le, nnRadius_le_iff_le_measureReal hp x hr]

/-- Exact formula for `nnRadius` of a Dirac point mass: for $p \in (0, 1)$,
$\delta_{\delta_y, p}(x) = d(x, y)$. -/
theorem nnRadius_dirac [OpensMeasurableSpace α] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x y : α) :
    nnRadius (Measure.dirac y) p x = dist x y := by
  refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · refine nnRadius_le_of_le_measureReal dist_nonneg ?_
    rw [measureReal_def, Measure.dirac_apply_of_mem (by rw [Metric.mem_closedBall, dist_comm]),
      ENNReal.toReal_one]
    exact hp1.le
  · have hnot : y ∉ Metric.closedBall x (nnRadius (Measure.dirac y) p x) := by
      rw [Metric.mem_closedBall, dist_comm]; exact not_le_of_gt hlt
    have hzero : (Measure.dirac y).real (Metric.closedBall x (nnRadius (Measure.dirac y) p x)) =
        0 := by
      rw [measureReal_def, Measure.dirac_apply' _ Metric.isClosed_closedBall.measurableSet,
        Set.indicator_of_notMem hnot, ENNReal.toReal_zero]
    linarith [le_measureReal_closedBall_nnRadius hp1 (P := Measure.dirac y) x]

private lemma nnRadius_sub_le_dist {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1)
    (x y : α) : nnRadius P p y - nnRadius P p x ≤ dist x y := by
  have hle : ∀ r ∈ {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)},
      nnRadius P p y - dist x y ≤ r := fun r hr ↦ by
    have hsub : Metric.closedBall x r ⊆ Metric.closedBall y (r + dist x y) := fun z hz ↦ by
      rw [Metric.mem_closedBall] at hz ⊢; exact (dist_triangle z x y).trans (add_le_add hz le_rfl)
    rw [nnRadius_def]
    have hcs := csInf_le (bddBelow_nnRadius_set P p y)
      ⟨add_pos_of_pos_of_nonneg hr.1 dist_nonneg, hr.2.trans (measure_mono hsub)⟩
    linarith
  have hinf := le_csInf (nonempty_nnRadius_set hp x) hle
  rw [← nnRadius_def] at hinf; linarith

/-- Spatial $1$-Lipschitz property of `nnRadius`: $|\delta_{P, p}(x) - \delta_{P, p}(y)| \le
d(x, y)$ for $p < 1$. -/
theorem abs_nnRadius_sub_le_dist {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1)
    (x y : α) : |nnRadius P p x - nnRadius P p y| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨by rw [dist_comm]; exact nnRadius_sub_le_dist (P := P) hp y x,
    nnRadius_sub_le_dist (P := P) hp x y⟩

/-- Packaged `LipschitzWith 1` bound for `x ↦ nnRadius P p x` when $p < 1$. -/
theorem lipschitzWith_nnRadius {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) :
    LipschitzWith 1 (fun x ↦ nnRadius P p x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_nnRadius_sub_le_dist hp x y

/-- Continuity of `x ↦ nnRadius P p x` when $p < 1$. -/
@[fun_prop]
theorem continuous_nnRadius {P : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1) :
    Continuous (fun x ↦ nnRadius P p x) :=
  (lipschitzWith_nnRadius hp).continuous

/-- Stochastic closed-ball dominance: if $P(\overline{B}(x, r)) \le Q(\overline{B}(x, r))$ for
all $r > 0$, then $\delta_{Q, p}(x) \le \delta_{P, p}(x)$. -/
theorem nnRadius_le_of_measure_le {P Q : Measure α} [IsProbabilityMeasure P] {p : ℝ} (hp : p < 1)
    {x : α} (h : ∀ r > 0, P (Metric.closedBall x r) ≤ Q (Metric.closedBall x r)) :
    nnRadius Q p x ≤ nnRadius P p x := by
  rw [nnRadius_def, nnRadius_def]
  exact csInf_le_csInf (bddBelow_nnRadius_set Q p x) (nonempty_nnRadius_set hp x)
    fun r hr ↦ ⟨hr.1, hr.2.trans (h r hr.1)⟩

/-- Upper boundedness of `p ↦ nnRadius P p x` on $(0, m)$ when $m < 1$. -/
theorem bddAbove_nnRadius_Ioo {P : Measure α} [IsProbabilityMeasure P] {m : ℝ} (hm1 : m < 1)
    (x : α) : BddAbove ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m) :=
  ⟨nnRadius P m x, by rintro _ ⟨p, hp, rfl⟩; exact nnRadius_mono_left hm1 hp.2.le x⟩

/-- Left-continuity supremum representation: for $m \in (0, 1)$,
$\delta_{P, m}(x) = \sup_{p \in (0, m)} \delta_{P, p}(x)$. -/
theorem nnRadius_eq_sSup_Ioo [OpensMeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : α) :
    nnRadius P m x = sSup ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m) := by
  have hne : ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m).Nonempty :=
    ⟨_, m / 2, ⟨by linarith, by linarith⟩, rfl⟩
  refine le_antisymm ?_ (csSup_le hne fun _ ⟨p, hp, hp_eq⟩ ↦
    hp_eq ▸ nnRadius_mono_left hm1 hp.2.le x)
  let r := sSup ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m)
  have hr0 : 0 ≤ r := (nnRadius_nonneg P (m / 2) x).trans
    (le_csSup (bddAbove_nnRadius_Ioo hm1 x) ⟨m / 2, ⟨by linarith, by linarith⟩, rfl⟩)
  refine nnRadius_le_of_le_measureReal hr0 (by_contra fun hlt ↦ ?_)
  rw [not_le] at hlt
  let q := (max 0 (P.real (Metric.closedBall x r)) + m) / 2
  have hmax0 : 0 ≤ max 0 (P.real (Metric.closedBall x r)) := le_max_left _ _
  have hmaxm : max 0 (P.real (Metric.closedBall x r)) < m := max_lt hm0 hlt
  have hq_mem : q ∈ Set.Ioo 0 m := ⟨by dsimp [q]; linarith, by dsimp [q]; linarith⟩
  have hq_mass : q ≤ P.real (Metric.closedBall x r) :=
    (nnRadius_le_iff_le_measureReal (hq_mem.2.trans hm1) x hr0).mp
      (le_csSup (bddAbove_nnRadius_Ioo hm1 x) ⟨q, hq_mem, rfl⟩)
  have hle_max : P.real (Metric.closedBall x r) ≤ max 0 (P.real (Metric.closedBall x r)) :=
    le_max_right _ _
  dsimp only [q] at hq_mass; linarith

/-- Left-continuity of $p \mapsto \delta_{P, p}(x)$ at any $m \in (0, 1)$. -/
theorem tendsto_nnRadius_nhdsWithin_Iio [OpensMeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : α) :
    Tendsto (fun p ↦ nnRadius P p x) (𝓝[<] m) (𝓝 (nnRadius P m x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  by_cases hm_zero : nnRadius P m x = 0
  · refine Filter.Eventually.mono (Ioo_mem_nhdsLT hm0) fun p hp ↦ ?_
    have hp_eq : nnRadius P p x = 0 :=
      le_antisymm (hm_zero ▸ nnRadius_mono_left hm1 hp.2.le x) (nnRadius_nonneg P p x)
    simpa [hm_zero, hp_eq] using hε
  · have hlt : nnRadius P m x - ε < sSup ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m) := by
      rw [← nnRadius_eq_sSup_Ioo hm0 hm1 x]; linarith
    obtain ⟨_, ⟨p₀, hp₀, rfl⟩, hp₀_lt⟩ := exists_lt_of_lt_csSup
      (⟨_, m / 2, ⟨by linarith, by linarith⟩, rfl⟩ :
        ((fun p ↦ nnRadius P p x) '' Set.Ioo 0 m).Nonempty) hlt
    refine Filter.Eventually.mono (Ioo_mem_nhdsLT hp₀.2) fun p hp ↦ ?_
    have h1 := nnRadius_mono_left (P := P) (hp.2.trans hm1) hp.1.le x
    have h2 := nnRadius_mono_left (P := P) hm1 hp.2.le x
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h2), neg_sub]; linarith

/-- Global Borel measurability of $p \mapsto \delta_{P, p}(x)$ for any probability measure `P`. -/
@[fun_prop]
theorem measurable_nnRadius {P : Measure α} [IsProbabilityMeasure P] (x : α) :
    Measurable (fun p ↦ nnRadius P p x) :=
  MonotoneOn.measurable_of_eq_const (a := 0) (b := 1) (c := 0)
    (fun _ _ _ hp₂ hp ↦ nnRadius_mono_left hp₂.2 hp x)
    (fun _ hp ↦ hp.elim (fun h ↦ nnRadius_of_nonpos P h.le x) (fun h ↦ nnRadius_of_one_lt h x))

/-- Almost-everywhere strong measurability of $p \mapsto \delta_{P, p}(x)$ with respect to any
measure on $\mathbb{R}$. -/
@[fun_prop]
theorem aestronglyMeasurable_nnRadius {P : Measure α} [IsProbabilityMeasure P] (x : α)
    (μ : Measure ℝ) : AEStronglyMeasurable (fun p ↦ nnRadius P p x) μ :=
  (measurable_nnRadius x).aestronglyMeasurable

end NNRadius

/-! ### Distance-to-a-Measure Functional and Stability -/

section DistanceToMeasure

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- Normalized uniform reference probability measure on $(0, m)$, given by
$m^{-1} \cdot \mathrm{Lebesgue}|_{(0, m)}$. -/
@[expose] noncomputable def dtmRefMeasure (m : ℝ) : Measure ℝ :=
  (ENNReal.ofReal m)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) m)

/-- Definitional unfolding of `ProbabilityTheory.dtmRefMeasure`. -/
theorem dtmRefMeasure_def (m : ℝ) :
    dtmRefMeasure m = (ENNReal.ofReal m)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) m) := (rfl)

/-- For $m \le 0$, `dtmRefMeasure m` is the zero measure. -/
@[simp]
theorem dtmRefMeasure_of_nonpos {m : ℝ} (hm : m ≤ 0) : dtmRefMeasure m = 0 := by
  rw [dtmRefMeasure_def, Set.Ioo_eq_empty (not_lt.mpr hm), Measure.restrict_empty, smul_zero]

/-- Total mass of `dtmRefMeasure m` equals $1$ whenever $m > 0$. -/
theorem dtmRefMeasure_univ {m : ℝ} (hm : 0 < m) : dtmRefMeasure m Set.univ = 1 := by
  rw [dtmRefMeasure_def, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Ioo, sub_zero]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hm).ne' ENNReal.ofReal_ne_top

/-- For $m > 0$, `dtmRefMeasure m` is a probability measure. -/
theorem isProbabilityMeasure_dtmRefMeasure {m : ℝ} (hm : 0 < m) :
    IsProbabilityMeasure (dtmRefMeasure m) := ⟨dtmRefMeasure_univ hm⟩

/-- Almost every point under `dtmRefMeasure m` lies in $(0, m)$. -/
theorem ae_mem_Ioo_dtmRefMeasure (m : ℝ) : ∀ᵐ p ∂dtmRefMeasure m, p ∈ Set.Ioo (0 : ℝ) m := by
  have hc0 : (ENNReal.ofReal m)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  rw [dtmRefMeasure_def, Measure.ae_ennreal_smul_measure_iff hc0]
  exact ae_restrict_mem measurableSet_Ioo

/-- Distance-to-a-measure $d_{P, m, q}(x)$ of order $q \in [1, \infty]$ with smoothing parameter
$m \in (0, 1)$, defined as the $L^q(\nu_m)$ norm of $p \mapsto \delta_{P, p}(x)$. -/
@[expose] noncomputable def distanceToMeasure (P : Measure α) (m : ℝ) (q : ℝ≥0∞) (x : α) : ℝ :=
  (MeasureTheory.eLpNorm (fun p ↦ nnRadius P p x) q (dtmRefMeasure m)).toReal

/-- Definitional unfolding of `ProbabilityTheory.distanceToMeasure`. -/
theorem distanceToMeasure_def (P : Measure α) (m : ℝ) (q : ℝ≥0∞) (x : α) :
    distanceToMeasure P m q x =
      (MeasureTheory.eLpNorm (fun p ↦ nnRadius P p x) q (dtmRefMeasure m)).toReal := (rfl)

/-- Expanded expression for `distanceToMeasure` without `dtmRefMeasure`. -/
theorem distanceToMeasure_eq_eLpNorm_smul (P : Measure α) (m : ℝ) (q : ℝ≥0∞) (x : α) :
    distanceToMeasure P m q x =
      (MeasureTheory.eLpNorm (fun p ↦ nnRadius P p x) q
        ((ENNReal.ofReal m)⁻¹ • volume.restrict (Set.Ioo (0 : ℝ) m))).toReal := (rfl)

/-- Unconditional nonnegativity of `distanceToMeasure`. -/
theorem distanceToMeasure_nonneg (P : Measure α) (m : ℝ) (q : ℝ≥0∞) (x : α) :
    0 ≤ distanceToMeasure P m q x := ENNReal.toReal_nonneg

/-- For $m \le 0$, `distanceToMeasure P m q x = 0`. -/
@[simp]
theorem distanceToMeasure_of_nonpos (P : Measure α) {m : ℝ} (hm : m ≤ 0) (q : ℝ≥0∞) (x : α) :
    distanceToMeasure P m q x = 0 := by
  rw [distanceToMeasure_def, dtmRefMeasure_of_nonpos hm, eLpNorm_measure_zero, ENNReal.toReal_zero]

/-- At exponent $q = 0$, `distanceToMeasure P m 0 x = 0`. -/
@[simp]
theorem distanceToMeasure_zero_exponent (P : Measure α) (m : ℝ) (x : α) :
    distanceToMeasure P m 0 x = 0 := by
  rw [distanceToMeasure_def]
  by_cases h : AEStronglyMeasurable (fun p ↦ nnRadius P p x) (dtmRefMeasure m)
  · simp [h]
  · simp [eLpNorm_of_not_aestronglyMeasurable h]

/-- For any probability measure `P` and $m < 1$, $p \mapsto \delta_{P, p}(x)$ lies in
$L^q(\nu_m)$ for all $q \in [0, \infty]$. -/
theorem memLp_nnRadius {P : Measure α} [IsProbabilityMeasure P] {m : ℝ} (hm1 : m < 1)
    (q : ℝ≥0∞) (x : α) : MemLp (fun p ↦ nnRadius P p x) q (dtmRefMeasure m) := by
  rcases le_or_gt m 0 with hm | hm0
  · simp [MemLp, dtmRefMeasure_of_nonpos hm]
  · have : IsProbabilityMeasure (dtmRefMeasure m) := isProbabilityMeasure_dtmRefMeasure hm0
    refine (memLp_const (nnRadius P m x)).mono' (aestronglyMeasurable_nnRadius x _) ?_
    refine (ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ ?_
    rw [Real.norm_of_nonneg (nnRadius_nonneg P p x)]
    exact nnRadius_mono_left hm1 hp.2.le x

private lemma eLpNorm_const_dtmRefMeasure {m : ℝ} (hm0 : 0 < m) {q : ℝ≥0∞} (hq0 : q ≠ 0)
    {c : ℝ} (hc : 0 ≤ c) :
    eLpNorm (fun _ : ℝ ↦ c) q (dtmRefMeasure m) = ENNReal.ofReal c := by
  have : IsProbabilityMeasure (dtmRefMeasure m) := isProbabilityMeasure_dtmRefMeasure hm0
  rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero (dtmRefMeasure m)),
    measure_univ, ENNReal.one_rpow, mul_one, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hc]

/-- Representation at $q = \infty$: for $m \in (0, 1)$ on an `OpensMeasurableSpace`,
$d_{P, m, \infty}(x) = \delta_{P, m}(x)$. -/
theorem distanceToMeasure_top [OpensMeasurableSpace α] {P : Measure α} [IsProbabilityMeasure P]
    {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) (x : α) :
    distanceToMeasure P m ⊤ x = nnRadius P m x := by
  rw [distanceToMeasure_def, eLpNorm_exponent_top (aestronglyMeasurable_nnRadius x _)]
  let c : ℝ≥0∞ := eLpNormEssSup (fun p ↦ nnRadius P p x) (dtmRefMeasure m)
  have hc_le : c ≤ ENNReal.ofReal (nnRadius P m x) :=
    essSup_le_of_ae_le _ ((ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nnRadius_nonneg P p x)]
      exact ENNReal.ofReal_le_ofReal (nnRadius_mono_left hm1 hp.2.le x))
  have hc_ne_top : c ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hc_le
  refine le_antisymm ?_ ?_
  -- Step 1: Upper bound `c.toReal ≤ nnRadius P m x` from pointwise monotonicity on `(0, m)`.
  · rw [← ENNReal.ofReal_toReal hc_ne_top] at hc_le
    exact (ENNReal.ofReal_le_ofReal_iff (nnRadius_nonneg P m x)).mp hc_le
  -- Step 2: Lower bound via left-continuity and positive Lebesgue measure of `(p₀, m)`.
  · rw [nnRadius_eq_sSup_Ioo hm0 hm1 x]
    refine csSup_le ⟨_, m / 2, ⟨by linarith, by linarith⟩, rfl⟩ fun _ ⟨p₀, hp₀, hp₀_eq⟩ ↦ ?_
    rw [← hp₀_eq]
    have hae : ∀ᵐ p ∂dtmRefMeasure m, ‖nnRadius P p x‖ₑ ≤ c := ae_le_essSup
    rw [dtmRefMeasure_def, Measure.ae_ennreal_smul_measure_iff
      (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hae
    have hpos : volume.restrict (Set.Ioo (0 : ℝ) m) (Set.Ioo p₀ m) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_self_of_subset_left (Set.Ioo_subset_Ioo hp₀.1.le le_rfl), Real.volume_Ioo]
      exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hp₀.2)).ne'
    have hinter : (Set.Ioo p₀ m ∩ {p | ‖nnRadius P p x‖ₑ ≤ c}).Nonempty := by_contra fun hemp ↦
      hpos (measure_mono_null (fun p hp ↦ show ¬ ‖nnRadius P p x‖ₑ ≤ c from fun hle ↦
        Set.eq_empty_iff_forall_notMem.mp (Set.not_nonempty_iff_eq_empty.mp hemp) p ⟨hp, hle⟩)
        (ae_iff.mp hae))
    obtain ⟨p, hp_mem, hp_le⟩ := hinter
    rw [Set.mem_ofPred_eq, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nnRadius_nonneg P p x),
      ← ENNReal.ofReal_toReal hc_ne_top] at hp_le
    exact (nnRadius_mono_left (hp_mem.2.trans hm1) hp_mem.1.le x).trans
      ((ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hp_le)

private lemma integrableOn_nnRadius_rpow {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm1 : m < 1) {r : ℝ} (hr : 0 ≤ r) (x : α) :
    IntegrableOn (fun p ↦ nnRadius P p x ^ r) (Set.Ioo 0 m) volume := by
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioo (0 : ℝ) m)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound ((measurable_nnRadius x).pow_const r).aestronglyMeasurable
    (nnRadius P m x ^ r) ((ae_restrict_mem measurableSet_Ioo).mono fun p hp ↦ ?_)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (nnRadius_nonneg P p x) r)]
  exact Real.rpow_le_rpow (nnRadius_nonneg P p x) (nnRadius_mono_left hm1 hp.2.le x) hr

/-- Integral representation of `distanceToMeasure` for finite positive exponent
$0 < q < \infty$. -/
theorem distanceToMeasure_eq_integral_of_pos {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq0 : 0 < q) (hqtop : q ≠ ⊤) (x : α) :
    distanceToMeasure P m q x =
      (m⁻¹ * ∫ p in Set.Ioo 0 m, nnRadius P p x ^ q.toReal) ^ q.toReal⁻¹ := by
  have hq_pos : 0 < q.toReal := ENNReal.toReal_pos hq0.ne' hqtop
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) m)] fun p ↦ nnRadius P p x ^ q.toReal :=
    Filter.Eventually.of_forall fun p ↦ Real.rpow_nonneg (nnRadius_nonneg P p x) q.toReal
  have hlint : ∫⁻ p, ‖nnRadius P p x‖ₑ ^ q.toReal ∂dtmRefMeasure m =
      ENNReal.ofReal (m⁻¹ * ∫ p in Set.Ioo 0 m, nnRadius P p x ^ q.toReal) := by
    rw [dtmRefMeasure_def, lintegral_smul_measure, smul_eq_mul]
    have hcongr : (∫⁻ p in Set.Ioo 0 m, ‖nnRadius P p x‖ₑ ^ q.toReal) =
        ∫⁻ p in Set.Ioo 0 m, ENNReal.ofReal (nnRadius P p x ^ q.toReal) :=
      lintegral_congr fun p ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (nnRadius_nonneg P p x),
          ENNReal.ofReal_rpow_of_nonneg (nnRadius_nonneg P p x) hq_pos.le]
    rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (integrableOn_nnRadius_rpow (P := P) hm1 hq_pos.le x) hnn,
      ENNReal.ofReal_mul (inv_nonneg.mpr hm0.le), ENNReal.ofReal_inv_of_pos hm0]
  have hint_nn : 0 ≤ m⁻¹ * ∫ p in Set.Ioo 0 m, nnRadius P p x ^ q.toReal :=
    mul_nonneg (inv_nonneg.mpr hm0.le)
      (integral_nonneg fun p ↦ Real.rpow_nonneg (nnRadius_nonneg P p x) q.toReal)
  rw [distanceToMeasure_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0.ne' hqtop (aestronglyMeasurable_nnRadius x _),
    hlint, ← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hint_nn, one_div]

/-- Integral representation of `distanceToMeasure` for finite exponent $1 \le q < \infty$. -/
theorem distanceToMeasure_eq_integral {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ⊤) (x : α) :
    distanceToMeasure P m q x =
      (m⁻¹ * ∫ p in Set.Ioo 0 m, nnRadius P p x ^ q.toReal) ^ q.toReal⁻¹ :=
  distanceToMeasure_eq_integral_of_pos hm0 hm1 (zero_lt_one.trans_le hq) hqtop x

/-- Monotonicity of `distanceToMeasure` with respect to $q \in [0, \infty]$. -/
@[gcongr]
theorem distanceToMeasure_mono_exponent {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) {q₁ q₂ : ℝ≥0∞} (hq : q₁ ≤ q₂) (x : α) :
    distanceToMeasure P m q₁ x ≤ distanceToMeasure P m q₂ x := by
  have : IsProbabilityMeasure (dtmRefMeasure m) := isProbabilityMeasure_dtmRefMeasure hm0
  rw [distanceToMeasure_def, distanceToMeasure_def]
  exact ENNReal.toReal_mono (memLp_nnRadius hm1 q₂ x).ne (eLpNorm_le_eLpNorm_of_exponent_le hq)

/-- Upper bound `distanceToMeasure P m q x ≤ nnRadius P m x` for all $q \in [0, \infty]$. -/
theorem distanceToMeasure_le_nnRadius {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) (q : ℝ≥0∞) (x : α) :
    distanceToMeasure P m q x ≤ nnRadius P m x := by
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [distanceToMeasure_zero_exponent]; exact nnRadius_nonneg P m x
  · rw [distanceToMeasure_def]
    have hle : eLpNorm (fun p ↦ nnRadius P p x) q (dtmRefMeasure m) ≤
        ENNReal.ofReal (nnRadius P m x) := by
      rw [← eLpNorm_const_dtmRefMeasure hm0 hq0 (nnRadius_nonneg P m x)]
      refine eLpNorm_mono_ae_real (aestronglyMeasurable_nnRadius x _)
        ((ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ ?_)
      rw [Real.norm_of_nonneg (nnRadius_nonneg P p x)]
      exact nnRadius_mono_left hm1 hp.2.le x
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (nnRadius_nonneg P m x)] at hto

private lemma abs_toReal_eLpNorm_sub_le {ν : Measure ℝ} {q : ℝ≥0∞} (hq : 1 ≤ q) {f g : ℝ → ℝ}
    (hf : MemLp f q ν) (hg : MemLp g q ν) :
    |(eLpNorm f q ν).toReal - (eLpNorm g q ν).toReal| ≤ (eLpNorm (f - g) q ν).toReal := by
  have hstep : ∀ {u v : ℝ → ℝ}, MemLp u q ν → MemLp v q ν →
      (eLpNorm u q ν).toReal - (eLpNorm v q ν).toReal ≤ (eLpNorm (u - v) q ν).toReal :=
    fun {u v} hu hv ↦ by
      have huv : MemLp (u - v) q ν := hu.sub hv
      have hle : eLpNorm u q ν ≤ eLpNorm v q ν + eLpNorm (u - v) q ν := by
        simpa only [add_sub_cancel] using eLpNorm_add_le (f := v) (g := u - v) hq
      have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hv.ne, huv.ne⟩) hle
      rw [ENNReal.toReal_add hv.ne huv.ne] at hto; linarith
  refine abs_sub_le_iff.mpr ⟨hstep hf hg, ?_⟩
  have hba := hstep hg hf
  rwa [← neg_sub f g, eLpNorm_neg] at hba

/-- Pointwise extended-real stability bound for `distanceToMeasure` between two probability
measures `P` and `Q`. -/
theorem ofReal_abs_distanceToMeasure_sub_le_of_pointwise {P Q : Measure α}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {m : ℝ} (hm1 : m < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (x : α) {f : ℝ → ℝ}
    (h : ∀ p ∈ Set.Ioo 0 m, |nnRadius P p x - nnRadius Q p x| ≤ f p) :
    ENNReal.ofReal |distanceToMeasure P m q x - distanceToMeasure Q m q x| ≤
      eLpNorm f q (dtmRefMeasure m) := by
  have hf_le : eLpNorm (fun p ↦ nnRadius P p x - nnRadius Q p x) q (dtmRefMeasure m) ≤
      eLpNorm f q (dtmRefMeasure m) :=
    eLpNorm_mono_ae_real ((aestronglyMeasurable_nnRadius x _).sub
      (aestronglyMeasurable_nnRadius x _))
      ((ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ by rw [Real.norm_eq_abs]; exact h p hp)
  have hmemP := memLp_nnRadius hm1 q x (P := P)
  have hmemQ := memLp_nnRadius hm1 q x (P := Q)
  have hdiff := abs_toReal_eLpNorm_sub_le hq hmemP hmemQ
  rw [← distanceToMeasure_def, ← distanceToMeasure_def] at hdiff
  exact ((ENNReal.ofReal_le_iff_le_toReal (hmemP.sub hmemQ).ne).mpr hdiff).trans hf_le

/-- Pointwise $L^q(\nu_m)$ stability bound for `distanceToMeasure` between two probability
measures `P` and `Q`. -/
theorem abs_distanceToMeasure_sub_le_of_pointwise {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m : ℝ} (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : α) {f : ℝ → ℝ} (hf : MemLp f q (dtmRefMeasure m))
    (h : ∀ p ∈ Set.Ioo 0 m, |nnRadius P p x - nnRadius Q p x| ≤ f p) :
    |distanceToMeasure P m q x - distanceToMeasure Q m q x| ≤
      (eLpNorm f q (dtmRefMeasure m)).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hf.ne).mp
    (ofReal_abs_distanceToMeasure_sub_le_of_pointwise hm1 hq x h)

/-- Constant pointwise perturbation stability bound for `distanceToMeasure`. -/
theorem abs_distanceToMeasure_sub_le_of_const {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : α) {B : ℝ} (h : ∀ p ∈ Set.Ioo 0 m, |nnRadius P p x - nnRadius Q p x| ≤ B) :
    |distanceToMeasure P m q x - distanceToMeasure Q m q x| ≤ B := by
  have : IsProbabilityMeasure (dtmRefMeasure m) := isProbabilityMeasure_dtmRefMeasure hm0
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (h (m / 2) ⟨by linarith, by linarith⟩)
  have hpt := abs_distanceToMeasure_sub_le_of_pointwise hm1 hq x (memLp_const B) h
  rwa [eLpNorm_const_dtmRefMeasure hm0 (zero_lt_one.trans_le hq).ne' hB0,
    ENNReal.toReal_ofReal hB0] at hpt

/-- Square-root perturbation stability bound for `distanceToMeasure`: if
$|\delta_{P, p}(x) - \delta_{Q, p}(x)| \le C (\beta^2 + \beta \sqrt{p})$ on $(0, m)$ with
$C, \beta \ge 0$, then $|d_{P, m, q}(x) - d_{Q, m, q}(x)| \le C \beta (\beta + \sqrt{m})$. -/
theorem abs_distanceToMeasure_sub_le_of_sqrt {P Q : Measure α} [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q)
    (x : α) {C β : ℝ} (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (h : ∀ p ∈ Set.Ioo 0 m, |nnRadius P p x - nnRadius Q p x| ≤ C * (β ^ 2 + β * √p)) :
    |distanceToMeasure P m q x - distanceToMeasure Q m q x| ≤ C * β * (β + √m) := by
  refine abs_distanceToMeasure_sub_le_of_const hm0 hm1 hq x fun p hp ↦ ?_
  have hsqrt : √p ≤ √m := Real.sqrt_le_sqrt hp.2.le
  have hle : C * (β ^ 2 + β * √p) ≤ C * (β ^ 2 + β * √m) := by gcongr
  exact (h p hp).trans (hle.trans_eq (by ring))

/-- Spatial $1$-Lipschitz property of `distanceToMeasure` for all $q \in [1, \infty]$ and
$m \in (0, 1)$. -/
theorem abs_distanceToMeasure_sub_le_dist {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) (x y : α) :
    |distanceToMeasure P m q x - distanceToMeasure P m q y| ≤ dist x y := by
  have hmemx := memLp_nnRadius hm1 q x (P := P)
  have hmemy := memLp_nnRadius hm1 q y (P := P)
  have hdiff := abs_toReal_eLpNorm_sub_le hq hmemx hmemy
  rw [← distanceToMeasure_def, ← distanceToMeasure_def] at hdiff
  have hle : eLpNorm (fun p ↦ nnRadius P p x - nnRadius P p y) q (dtmRefMeasure m) ≤
      ENNReal.ofReal (dist x y) := by
    rw [← eLpNorm_const_dtmRefMeasure hm0 (zero_lt_one.trans_le hq).ne' dist_nonneg]
    refine eLpNorm_mono_ae_real ((aestronglyMeasurable_nnRadius x _).sub
      (aestronglyMeasurable_nnRadius y _))
      ((ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_nnRadius_sub_le_dist (hp.2.trans hm1) x y
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal dist_nonneg] at hto
  exact hdiff.trans hto

/-- Packaged `LipschitzWith 1` bound for `x ↦ distanceToMeasure P m q x` when $m \in (0, 1)$ and
$1 \le q$. -/
theorem lipschitzWith_distanceToMeasure {P : Measure α} [IsProbabilityMeasure P] {m : ℝ}
    (hm0 : 0 < m) (hm1 : m < 1) {q : ℝ≥0∞} (hq : 1 ≤ q) :
    LipschitzWith 1 (fun x ↦ distanceToMeasure P m q x) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq] using abs_distanceToMeasure_sub_le_dist hm0 hm1 hq x y

/-- Distance-to-a-measure of a Dirac point mass equals the metric distance:
$d_{\delta_y, m, q}(x) = d(x, y)$ for all $m \in (0, 1)$ and $q \in [1, \infty]$. -/
theorem distanceToMeasure_dirac [OpensMeasurableSpace α] {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) (x y : α) :
    distanceToMeasure (Measure.dirac y) m q x = dist x y := by
  have hae : (fun p ↦ nnRadius (Measure.dirac y) p x) =ᵐ[dtmRefMeasure m] fun _ ↦ dist x y :=
    (ae_mem_Ioo_dtmRefMeasure m).mono fun p hp ↦ nnRadius_dirac hp.1 (hp.2.trans hm1) x y
  rw [distanceToMeasure_def, eLpNorm_congr_ae hae,
    eLpNorm_const_dtmRefMeasure hm0 (zero_lt_one.trans_le hq).ne' dist_nonneg,
    ENNReal.toReal_ofReal dist_nonneg]

end DistanceToMeasure

/-! ### Empirical $p$-NN Radius and Empirical DTM ($k$-NN Order-Statistic Bridge) -/

section KnnSetBridge

variable {α κ : Type*} [PseudoMetricSpace α] [Fintype κ]

private lemma dist_eq_orderStatistic_of_injective_dist (X : κ → α) (x : α)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) (i : κ)
    (h_lt : knnCloserOrEqualCount X x i - 1 < Fintype.card κ) :
    dist x (X i) =
      PaperLib.Fintype.orderStatistic ⟨knnCloserOrEqualCount X x i - 1, h_lt⟩
        (fun l ↦ dist x (X l)) := by
  classical
  let d : κ → ℝ := fun l ↦ dist x (X l)
  symm; rw [PaperLib.Fintype.orderStatistic_eq_iff]
  have h1 := one_le_knnCloserOrEqualCount X x i
  have hcard : (Finset.univ.filter fun l : κ ↦ d l ≤ d i).card = knnCloserOrEqualCount X x i := by
    rw [knnCloserOrEqualCount_def]
  have hlt_sub : (Finset.univ.filter fun l : κ ↦ d l < d i) =
      (Finset.univ.filter fun l : κ ↦ d l ≤ d i).erase i := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    refine ⟨fun hlt ↦ ⟨fun hli ↦ by rw [hli] at hlt; exact lt_irrefl _ hlt, hlt.le⟩,
      fun ⟨hne, hle⟩ ↦ lt_of_le_of_ne hle fun hdeq ↦ hne (hinj hdeq)⟩
  have himem : i ∈ Finset.univ.filter fun l : κ ↦ d l ≤ d i :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩
  exact ⟨by dsimp only; rw [hcard]; omega,
    by dsimp only; rw [hlt_sub, Finset.card_erase_of_mem himem, hcard]⟩

private lemma sum_indicator_closedBall_eq_card (X : κ → α) (z : α) (r : ℝ) :
    ∑ i : κ, (Metric.closedBall z r).indicator (1 : α → ℝ≥0∞) (X i) =
      ((Finset.univ.filter fun i : κ ↦ dist z (X i) ≤ r).card : ℕ) := by
  classical
  have hcongr : ∀ i : κ, (Metric.closedBall z r).indicator (1 : α → ℝ≥0∞) (X i) =
      if dist z (X i) ≤ r then 1 else 0 := fun i ↦ by
    by_cases hi : dist z (X i) ≤ r <;> simp [Metric.mem_closedBall, dist_comm, hi]
  simp_rw [hcongr, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    mul_one]

/-- When query-to-sample distances $i \mapsto d(x, X_i)$ are pairwise distinct, summing any function
$f(d(x, X_i))$ over `knnSet k X x` equals summing $f$ over the first $k$ distance order
statistics. -/
theorem sum_knnSet_eq_sum_orderStatistic {k : ℕ} (hk : k ≤ Fintype.card κ) (X : κ → α) (x : α)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) (f : ℝ → ℝ) :
    ∑ i ∈ knnSet k X x, f (dist x (X i)) =
      ∑ j : Fin k, f (PaperLib.Fintype.orderStatistic (j.castLE hk) (fun i ↦ dist x (X i))) := by
  classical
  have hrank_lt : ∀ i ∈ knnSet k X x, knnCloserOrEqualCount X x i - 1 < k := fun i hi ↦ by
    have := one_le_knnCloserOrEqualCount X x i; have := mem_knnSet_iff.mp hi; omega
  refine Finset.sum_bij (fun i hi ↦ ⟨knnCloserOrEqualCount X x i - 1, hrank_lt i hi⟩)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro i₁ _ i₂ _ heq
    have hval := congrArg Fin.val heq
    dsimp only at hval
    have := one_le_knnCloserOrEqualCount X x i₁
    have := one_le_knnCloserOrEqualCount X x i₂
    exact injective_knnCloserOrEqualCount_of_injective_dist hinj (by omega)
  · intro j _
    have hmem : (j : ℕ) + 1 ∈ Finset.Icc 1 (Fintype.card κ) :=
      Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt (lt_of_lt_of_le j.2 hk)⟩
    rw [← image_knnCloserOrEqualCount_eq_Icc hinj] at hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hmem
    exact ⟨i, mem_knnSet_iff.mpr (hi ▸ Nat.succ_le_of_lt j.2), by ext; simp [hi]⟩
  · intro i hi
    exact congrArg f (dist_eq_orderStatistic_of_injective_dist X x hinj i
      (lt_of_lt_of_le (hrank_lt i hi) hk))

/-- Under injective query-to-sample distances and $1 \le k \le |\kappa|$, the maximum distance over
`knnSet k X x` equals the $(k - 1)$-th distance order statistic. -/
theorem sup'_knnSet_eq_orderStatistic {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card κ)
    (X : κ → α) (x : α) (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) :
    (knnSet k X x).sup' (knnSet_nonempty_of_injective_dist hk1 hkn hinj) (fun i ↦ dist x (X i)) =
      PaperLib.Fintype.orderStatistic ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hkn⟩
        (fun i ↦ dist x (X i)) := by
  have hmem : k ∈ Finset.Icc 1 (Fintype.card κ) := Finset.mem_Icc.mpr ⟨hk1, hkn⟩
  rw [← image_knnCloserOrEqualCount_eq_Icc hinj] at hmem
  obtain ⟨i_max, -, hi_max⟩ := Finset.mem_image.mp hmem
  have hk_lt : k - 1 < Fintype.card κ := Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hkn
  have hi_dist :
      dist x (X i_max) = PaperLib.Fintype.orderStatistic ⟨k - 1, hk_lt⟩ (fun i ↦ dist x (X i)) := by
    simpa [hi_max] using dist_eq_orderStatistic_of_injective_dist X x hinj i_max (hi_max ▸ hk_lt)
  refine le_antisymm ?_
    (hi_dist ▸ Finset.le_sup' (fun i ↦ dist x (X i)) (mem_knnSet_iff.mpr hi_max.le))
  refine Finset.sup'_le _ _ fun i hi ↦ by_contra fun hlt ↦ ?_
  rw [← hi_dist, not_le] at hlt
  have hr_lt := knnCloserOrEqualCount_lt_of_dist_lt hlt
  have hr_le := mem_knnSet_iff.mp hi; omega

end KnnSetBridge

section EmpiricalDTM

variable {α κ : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [Fintype κ] [Nonempty κ]

private lemma nnRadius_empirical_eq_orderStatistic_aux (X : κ → α) (x : α)
    (hclosed : ∀ r : ℝ, (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α)
        (Metric.closedBall x r) =
      ((Fintype.card κ : ℕ) : ℝ≥0∞)⁻¹ *
        ((Finset.univ.filter fun i : κ ↦ dist x (X i) ≤ r).card : ℕ))
    {j : ℕ} (hj : j < Fintype.card κ) {p : ℝ}
    (hp_lo : (j : ℝ) / Fintype.card κ < p) (hp_hi : p ≤ ((j : ℝ) + 1) / Fintype.card κ) :
    nnRadius (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) p x =
      PaperLib.Fintype.orderStatistic ⟨j, hj⟩ (fun i ↦ dist x (X i)) := by
  let P : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α)
  let n : ℕ := Fintype.card κ
  let dj : ℝ := PaperLib.Fintype.orderStatistic ⟨j, hj⟩ (fun i ↦ dist x (X i))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have h_iff : ∀ r : ℝ, ENNReal.ofReal p ≤ P (Metric.closedBall x r) ↔ dj ≤ r := fun r ↦ by
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _), hclosed r, ENNReal.toReal_mul,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_inv_mul,
      le_div_iff₀ hn_pos]
    let c : ℕ := (Finset.univ.filter fun i : κ ↦ dist x (X i) ≤ r).card
    change p * n ≤ (c : ℝ) ↔ dj ≤ r
    have hpn_lo : (j : ℝ) < p * n := (div_lt_iff₀ hn_pos).mp hp_lo
    have hpn_hi : p * n ≤ (j : ℝ) + 1 := (le_div_iff₀ hn_pos).mp hp_hi
    have hc_iff : p * n ≤ (c : ℝ) ↔ j < c :=
      ⟨fun h ↦ by exact_mod_cast lt_of_lt_of_le hpn_lo h,
       fun h ↦ hpn_hi.trans (by exact_mod_cast Nat.succ_le_of_lt h)⟩
    rw [hc_iff, PaperLib.Fintype.orderStatistic_le_iff]
  have hdj_nn : 0 ≤ dj := by
    obtain ⟨i, hi⟩ := PaperLib.Fintype.exists_eq_orderStatistic ⟨j, hj⟩ (fun i ↦ dist x (X i))
    dsimp only [dj]; rw [← hi]; exact dist_nonneg
  have hne : {r : ℝ | 0 < r ∧ ENNReal.ofReal p ≤ P (Metric.closedBall x r)}.Nonempty :=
    ⟨dj + 1, by linarith, (h_iff (dj + 1)).mpr (by linarith)⟩
  refine le_antisymm ?_ (by rw [nnRadius_def]; exact le_csInf hne fun r hr ↦ (h_iff r).mp hr.2)
  exact nnRadius_le_of_le_measureReal hdj_nn
    ((ENNReal.ofReal_le_iff_le_toReal (measure_ne_top P _)).mp ((h_iff dj).mpr le_rfl))

/-- On an `OpensMeasurableSpace`, the empirical $p$-nearest-neighbor radius is constant on
$(j/n, (j+1)/n]$ and equals the $j$-th distance order statistic (indexed from $0$). -/
theorem nnRadius_empirical_eq_orderStatistic [OpensMeasurableSpace α] (X : κ → α) (x : α)
    {j : ℕ} (hj : j < Fintype.card κ) {p : ℝ}
    (hp_lo : (j : ℝ) / Fintype.card κ < p) (hp_hi : p ≤ ((j : ℝ) + 1) / Fintype.card κ) :
    nnRadius (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) p x =
      PaperLib.Fintype.orderStatistic ⟨j, hj⟩ (fun i ↦ dist x (X i)) :=
  nnRadius_empirical_eq_orderStatistic_aux X x (fun r ↦ by
    rw [TauCeti.Probability.empiricalMeasureOfFintype_apply
      Metric.isClosed_closedBall.measurableSet, sum_indicator_closedBall_eq_card]) hj hp_lo hp_hi

/-- On a `MeasurableSingletonClass`, the empirical $p$-nearest-neighbor radius on
$(j/n, (j+1)/n]$ equals the $j$-th distance order statistic. -/
theorem nnRadius_empirical_eq_orderStatistic_of_singleton [MeasurableSingletonClass α]
    (X : κ → α) (x : α) {j : ℕ} (hj : j < Fintype.card κ) {p : ℝ}
    (hp_lo : (j : ℝ) / Fintype.card κ < p) (hp_hi : p ≤ ((j : ℝ) + 1) / Fintype.card κ) :
    nnRadius (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) p x =
      PaperLib.Fintype.orderStatistic ⟨j, hj⟩ (fun i ↦ dist x (X i)) := by
  refine nnRadius_empirical_eq_orderStatistic_aux X x (fun r ↦ ?_) hj hp_lo hp_hi
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Measure.dirac_apply, ← Finset.mul_sum, sum_indicator_closedBall_eq_card]

private lemma ioc_eq_biUnion_div {n k : ℕ} (hn_pos : (0 : ℝ) < n) :
    Set.Ioc (0 : ℝ) ((k : ℝ) / n) =
      ⋃ j ∈ Finset.range k, Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by
  ext p
  simp only [Set.mem_Ioc, Set.mem_iUnion, Finset.mem_range, exists_prop]
  refine ⟨fun ⟨hp0, hpm⟩ ↦ ?_, fun ⟨j, hj, hp_lo, hp_hi⟩ ↦
    ⟨lt_of_le_of_lt (by positivity) hp_lo,
      hp_hi.trans (by gcongr; exact_mod_cast Nat.succ_le_of_lt hj)⟩⟩
  have hpnk : p * n ≤ k := (le_div_iff₀ hn_pos).mp hpm
  have hceil_pos : 1 ≤ Nat.ceil (p * n) := Nat.ceil_pos.mpr (mul_pos hp0 hn_pos)
  have hceil_le : Nat.ceil (p * n) ≤ k := Nat.ceil_le.mpr hpnk
  refine ⟨Nat.ceil (p * n) - 1, by omega, ?_, ?_⟩
  · rw [div_lt_iff₀ hn_pos]; by_contra hle; have := Nat.ceil_le.mpr (not_lt.mp hle); omega
  · rw [le_div_iff₀ hn_pos, show ((Nat.ceil (p * n) - 1 : ℕ) : ℝ) + 1 = Nat.ceil (p * n) by
      exact_mod_cast (show Nat.ceil (p * n) - 1 + 1 = Nat.ceil (p * n) by omega)]
    exact Nat.le_ceil (p * n)

private lemma pairwise_disjoint_ioc_div (n k : ℕ) :
    Set.Pairwise (Finset.range k : Set ℕ)
      (Function.onFun Disjoint fun j : ℕ ↦ Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) :=
  fun _ _ _ _ hne ↦ (lt_or_gt_of_ne hne).elim
    (fun hlt ↦ Set.Ioc_disjoint_Ioc_of_le (by gcongr; exact_mod_cast Nat.succ_le_of_lt hlt))
    (fun hlt ↦ (Set.Ioc_disjoint_Ioc_of_le
      (by gcongr; exact_mod_cast Nat.succ_le_of_lt hlt)).symm)

/-- Exact empirical DTM order-statistic formula: whenever $m |\kappa| = k$ with $1 \le k < |\kappa|$
and $1 \le q < \infty$, the empirical distance-to-a-measure equals the $L^q$ mean of the first $k$
distance order statistics (valid under arbitrary distance ties). -/
theorem distanceToMeasure_empirical_eq_sum_of_mul [OpensMeasurableSpace α] (X : κ → α) (x : α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card κ) {m : ℝ}
    (hm_eq : (k : ℝ) = m * (Fintype.card κ : ℝ)) {q : ℝ≥0∞} (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    distanceToMeasure (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) m q x =
      ((k : ℝ)⁻¹ * ∑ j : Fin k,
        PaperLib.Fintype.orderStatistic (j.castLE hkn.le) (fun i ↦ dist x (X i)) ^ q.toReal) ^
          q.toReal⁻¹ := by
  let P : Measure α := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α)
  let n : ℕ := Fintype.card κ
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hm_val : m = (k : ℝ) / n := (eq_div_iff hn_pos.ne').mpr hm_eq.symm
  have hm0 : 0 < m := by rw [hm_val]; positivity
  have hm1 : m < 1 := by rw [hm_val, div_lt_one hn_pos]; exact_mod_cast hkn
  rw [distanceToMeasure_eq_integral hm0 hm1 hq hqtop x]
  -- Step 1: Partition `(0, m]` into `k` disjoint intervals `(j/n, (j+1)/n]`.
  have hcover : Set.Ioc (0 : ℝ) m =
      ⋃ j ∈ Finset.range k, Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n) := by
    rw [hm_val]; exact ioc_eq_biUnion_div hn_pos
  have hdisj := pairwise_disjoint_ioc_div n k
  have hint_Ioc : IntegrableOn (fun p ↦ nnRadius P p x ^ q.toReal) (Set.Ioc 0 m) volume := by
    simpa only [IntegrableOn, MeasureTheory.restrict_Ioo_eq_restrict_Ioc] using
      integrableOn_nnRadius_rpow hm1 ENNReal.toReal_nonneg x
  -- Step 2: Evaluate `nnRadius P p x` as a constant order statistic on each interval.
  let g : ℕ → ℝ := fun j ↦ PaperLib.Fintype.orderStatistic
    ⟨min j (n - 1), lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.pred_lt Fintype.card_ne_zero)⟩
    (fun i ↦ dist x (X i)) ^ q.toReal
  have hint_eq : ∫ p in Set.Ioo 0 m, nnRadius P p x ^ q.toReal =
      ∑ j ∈ Finset.range k, (n : ℝ)⁻¹ * g j := by
    rw [MeasureTheory.restrict_Ioo_eq_restrict_Ioc, hcover,
      MeasureTheory.integral_biUnion_finset (Finset.range k) (fun _ _ ↦ measurableSet_Ioc) hdisj
        fun j hj ↦ hint_Ioc.mono_set fun p hp ↦ hcover ▸ Set.mem_iUnion₂.mpr ⟨j, hj, hp⟩]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_n : j < n := (Finset.mem_range.mp hj).trans hkn
    have hcongr : Set.EqOn (fun p ↦ nnRadius P p x ^ q.toReal) (fun _ ↦ g j)
        (Set.Ioc ((j : ℝ) / n) (((j : ℝ) + 1) / n)) := fun p hp ↦ by
      dsimp only [P, g]; rw [nnRadius_empirical_eq_orderStatistic X x hj_n hp.1 hp.2]
      congr 2; ext; exact (Nat.min_eq_left (Nat.le_pred_of_lt hj_n)).symm
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hcongr,
      MeasureTheory.setIntegral_const, measureReal_def, Real.volume_Ioc, smul_eq_mul]
    congr 1; rw [← sub_div, add_sub_cancel_left, one_div,
      ENNReal.toReal_ofReal (inv_nonneg.mpr hn_pos.le)]
  -- Step 3: Normalize by `m⁻¹ = n / k` and reindex `Finset.range k` to `Fin k`.
  rw [hint_eq, ← Finset.mul_sum, show m⁻¹ * ((n : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g j) =
    (k : ℝ)⁻¹ * ∑ j ∈ Finset.range k, g j by rw [hm_val]; field_simp [hn_pos.ne']]
  congr 2; rw [← Fin.sum_univ_eq_sum_range g]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp only [g]; congr 2; ext; exact Nat.min_eq_left (Nat.le_pred_of_lt (j.2.trans hkn))

/-- Under pairwise distinct distances from `x`, empirical DTM with $m |\kappa| = k$ and
$1 \le k < |\kappa|$ equals the $L^q$ mean over `knnSet k X x`. -/
theorem distanceToMeasure_empirical_eq_sum_knnSet [OpensMeasurableSpace α] (X : κ → α) (x : α)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < Fintype.card κ) {m : ℝ} (hm_eq : (k : ℝ) = m * (Fintype.card κ : ℝ)) {q : ℝ≥0∞}
    (hq : 1 ≤ q) (hqtop : q ≠ ⊤) :
    distanceToMeasure (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) m q x =
      ((k : ℝ)⁻¹ * ∑ i ∈ knnSet k X x, dist x (X i) ^ q.toReal) ^ q.toReal⁻¹ := by
  rw [distanceToMeasure_empirical_eq_sum_of_mul X x hk1 hkn hm_eq hq hqtop,
    sum_knnSet_eq_sum_orderStatistic hkn.le X x hinj (fun r ↦ r ^ q.toReal)]

/-- At $q = \infty$, the empirical DTM with $m |\kappa| = k$ ($1 \le k < |\kappa|$) equals the
$(k - 1)$-th distance order statistic. -/
theorem distanceToMeasure_empirical_top_of_mul [OpensMeasurableSpace α] (X : κ → α) (x : α)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k < Fintype.card κ) {m : ℝ}
    (hm_eq : (k : ℝ) = m * (Fintype.card κ : ℝ)) :
    distanceToMeasure (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) m ⊤ x =
      PaperLib.Fintype.orderStatistic
        ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hkn.le⟩
        (fun i ↦ dist x (X i)) := by
  have hn_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hm_val : m = (k : ℝ) / Fintype.card κ := (eq_div_iff hn_pos.ne').mpr hm_eq.symm
  rw [distanceToMeasure_top (by rw [hm_val]; positivity)
    (by rw [hm_val, div_lt_one hn_pos]; exact_mod_cast hkn) x]
  have hp_lo : ((k - 1 : ℕ) : ℝ) / Fintype.card κ < m := by
    rw [hm_val]
    exact div_lt_div_of_pos_right (by exact_mod_cast Nat.sub_lt hk1 zero_lt_one) hn_pos
  have hp_hi : m ≤ (((k - 1 : ℕ) : ℝ) + 1) / Fintype.card κ := by
    rw [hm_val, show ((k - 1 : ℕ) : ℝ) + 1 = k by exact_mod_cast (show k - 1 + 1 = k by omega)]
  exact nnRadius_empirical_eq_orderStatistic X x
    (Nat.lt_of_lt_of_le (Nat.sub_lt hk1 zero_lt_one) hkn.le) hp_lo hp_hi

/-- Under pairwise distinct distances from `x`, the empirical $L^\infty$-DTM with $m |\kappa| = k$
($1 \le k < |\kappa|$) equals the maximum distance in `knnSet k X x`. -/
theorem distanceToMeasure_empirical_top_knnSet [OpensMeasurableSpace α] (X : κ → α) (x : α)
    (hinj : Function.Injective (fun i : κ ↦ dist x (X i))) {k : ℕ} (hk1 : 1 ≤ k)
    (hkn : k < Fintype.card κ) {m : ℝ} (hm_eq : (k : ℝ) = m * (Fintype.card κ : ℝ)) :
    distanceToMeasure (TauCeti.Probability.empiricalMeasureOfFintype X : Measure α) m ⊤ x =
      (knnSet k X x).sup' (knnSet_nonempty_of_injective_dist hk1 hkn.le hinj)
        (fun i ↦ dist x (X i)) := by
  rw [distanceToMeasure_empirical_top_of_mul X x hk1 hkn hm_eq,
    sup'_knnSet_eq_orderStatistic hk1 hkn.le X x hinj]

end EmpiricalDTM

/-! ### Nontrivial Witnesses -/

section Witnesses

private lemma orderStatistic_eq_of_strictMono {n : ℕ} {d : Fin n → ℝ} (hd : StrictMono d)
    (j : Fin (Fintype.card (Fin n))) :
    PaperLib.Fintype.orderStatistic j d = d (j.cast (Fintype.card_fin n)) := by
  let j' := j.cast (Fintype.card_fin n)
  rw [PaperLib.Fintype.orderStatistic_eq_iff]
  have ha : (Finset.univ.filter fun i : Fin n ↦ d i ≤ d j') = Finset.Iic j' := by
    ext i; simp [hd.le_iff_le]
  have hb : (Finset.univ.filter fun i : Fin n ↦ d i < d j') = Finset.Iio j' := by
    ext i; simp [hd.lt_iff_lt]
  rw [ha, hb, Fin.card_Iic, Fin.card_Iio]; exact ⟨by simp [j'], by simp [j']⟩

private lemma exists_empirical_fin3_distanceToMeasure_witness :
    ∃ (X : Fin 3 → ℝ) (P : Measure ℝ),
      IsProbabilityMeasure P ∧
      Function.Injective (fun i : Fin 3 ↦ dist (0 : ℝ) (X i)) ∧
      knnSet 2 X 0 = {0, 1} ∧ nnRadius P (1 / 3) 0 = 1 ∧ nnRadius P (2 / 3) 0 = 7 ∧
      distanceToMeasure P (2 / 3) 2 0 = 5 ∧ distanceToMeasure P (2 / 3) ⊤ 0 = 7 ∧
      distanceToMeasure P (2 / 3) ⊤ 1 = 6 ∧
      |distanceToMeasure P (2 / 3) ⊤ 0 - distanceToMeasure P (2 / 3) ⊤ 1| = dist (0 : ℝ) 1 := by
  let X : Fin 3 → ℝ := ![1, 7, 10]
  let P : Measure ℝ := (TauCeti.Probability.empiricalMeasureOfFintype X : Measure ℝ)
  have hmono0 : StrictMono (fun i : Fin 3 ↦ dist (0 : ℝ) (X i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, X, Real.dist_eq]; norm_num
  have hmono1 : StrictMono (fun i : Fin 3 ↦ dist (1 : ℝ) (X i)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [Fin.lt_def, X, Real.dist_eq]; all_goals norm_num
  have hknn : knnSet 2 X 0 = {0, 1} := by
    have h0 := knnCloserOrEqualCount_lt_of_dist_lt (X := X) (x := 0) (i₁ := 0) (i₂ := 1)
      (by simp [X, Real.dist_eq])
    have h1 := knnCloserOrEqualCount_lt_of_dist_lt (X := X) (x := 0) (i₁ := 1) (i₂ := 2)
      (by norm_num [X, Real.dist_eq])
    have h0ge := one_le_knnCloserOrEqualCount X 0 0
    have h2le : knnCloserOrEqualCount X 0 2 ≤ 3 := by
      simpa using knnCloserOrEqualCount_le_card X 0 2
    ext i; fin_cases i <;> simp only [mem_knnSet_iff] <;> simp <;> omega
  have hr1 : nnRadius P (1 / 3) 0 = 1 := by
    have h := nnRadius_empirical_eq_orderStatistic X (0 : ℝ) (j := 0) (p := 1 / 3)
      (by decide) (by norm_num) (by norm_num)
    rw [orderStatistic_eq_of_strictMono hmono0] at h; simpa [P, X, Real.dist_eq] using h
  have hr2 : nnRadius P (2 / 3) 0 = 7 := by
    have h := nnRadius_empirical_eq_orderStatistic X (0 : ℝ) (j := 1) (p := 2 / 3)
      (by decide) (by norm_num) (by norm_num)
    rw [orderStatistic_eq_of_strictMono hmono0] at h; simpa [P, X, Real.dist_eq] using h
  have hm_eq : ((2 : ℕ) : ℝ) = (2 / 3 : ℝ) * (Fintype.card (Fin 3) : ℝ) := by norm_num
  have hdtm2 : distanceToMeasure P (2 / 3) 2 0 = 5 := by
    have h := distanceToMeasure_empirical_eq_sum_knnSet X (0 : ℝ) hmono0.injective (by decide)
      (by decide) hm_eq (q := 2) (by norm_num) (by norm_num)
    change distanceToMeasure P (2 / 3) 2 0 = _ at h; rw [h, hknn]; norm_num [X, Real.dist_eq]
  have hdtm_top0 : distanceToMeasure P (2 / 3) ⊤ 0 = 7 := by
    rw [distanceToMeasure_top (by norm_num) (by norm_num) 0, hr2]
  have hdtm_top1 : distanceToMeasure P (2 / 3) ⊤ 1 = 6 := by
    have h := distanceToMeasure_empirical_top_of_mul X (1 : ℝ) (by decide) (by decide) hm_eq
    rw [orderStatistic_eq_of_strictMono hmono1] at h
    simpa [P, X, Real.dist_eq, show |(1 : ℝ) - 7| = 6 by norm_num] using h
  refine ⟨X, P, inferInstance, hmono0.injective, hknn, hr1, hr2, hdtm2, hdtm_top0, hdtm_top1, ?_⟩
  rw [hdtm_top0, hdtm_top1, Real.dist_eq]; norm_num

private lemma exists_uniform_Icc_distanceToMeasure_witness :
    ∃ U : Measure ℝ,
      IsProbabilityMeasure U ∧
      (∀ p ∈ Set.Ioo (0 : ℝ) 1, nnRadius U p 0 = p) ∧
      (∀ m ∈ Set.Ioo (0 : ℝ) 1,
        distanceToMeasure U m ⊤ 0 = m ∧ distanceToMeasure U m 2 0 = m / √3) := by
  let U : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hU : IsProbabilityMeasure U :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩
  have hnnU : ∀ p ∈ Set.Ioo (0 : ℝ) 1, nnRadius U p 0 = p := fun p hp ↦ by
    have hmass : ∀ r ≥ 0, U.real (Metric.closedBall 0 r) = min r 1 := fun r hr ↦ by
      have hinter : Metric.closedBall (0 : ℝ) r ∩ Set.Icc 0 1 = Set.Icc 0 (min r 1) := by
        ext y; simp only [Set.mem_inter_iff, Metric.mem_closedBall, Real.dist_eq, sub_zero,
          abs_le, Set.mem_Icc, le_min_iff]
        exact ⟨fun ⟨⟨_, hy2⟩, hy3, hy4⟩ ↦ ⟨hy3, hy2, hy4⟩,
          fun ⟨hy1, hy2, hy3⟩ ↦ ⟨⟨by linarith, hy2⟩, hy1, hy3⟩⟩
      rw [measureReal_def, Measure.restrict_apply Metric.isClosed_closedBall.measurableSet,
        hinter, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (le_min hr zero_le_one)]
    refine le_antisymm (nnRadius_le_of_le_measureReal hp.1.le (by
      rw [hmass p hp.1.le, min_eq_left hp.2.le])) (le_of_not_gt fun hlt ↦ ?_)
    have h1 := le_measureReal_closedBall_nnRadius hp.2 (P := U) 0
    rw [hmass _ (nnRadius_nonneg U p 0)] at h1; linarith [min_le_left (nnRadius U p 0) 1]
  refine ⟨U, hU, hnnU, fun m hm ↦ ⟨by rw [distanceToMeasure_top hm.1 hm.2 0, hnnU m hm], ?_⟩⟩
  rw [distanceToMeasure_eq_integral hm.1 hm.2 (by norm_num) (by norm_num) 0]
  have hcongr : Set.EqOn (fun p ↦ nnRadius U p 0 ^ (2 : ℝ≥0∞).toReal) (fun p ↦ p ^ (2 : ℝ))
      (Set.Ioo 0 m) := fun p hp ↦ by
    dsimp only; rw [hnnU p ⟨hp.1, hp.2.trans hm.2⟩, ENNReal.toReal_ofNat]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hm.1.le,
    integral_rpow (Or.inl (by norm_num))]
  norm_num
  have hbase : m⁻¹ * (m ^ (3 : ℕ) / 3) = (m / √3) ^ (2 : ℝ) := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_pow,
      Real.sq_sqrt (by norm_num)]; field_simp [hm.1.ne']
  rw [hbase, ← Real.rpow_mul (div_nonneg hm.1.le (Real.sqrt_nonneg 3))]; norm_num

/-- Nontrivial continuous and empirical witnesses for `nnRadius` and `distanceToMeasure`:
1. For the empirical measure of $X = (1, 7, 10) : \mathrm{Fin}\,3 \to \mathbb{R}$ at $m = 2/3$
   ($k = 2$), distances from $0$ are injective, `knnSet 2 X 0 = {0, 1}`,
   $d_{P, 2/3, 2}(0) = 5$, $d_{P, 2/3, \infty}(0) = 7$, $d_{P, 2/3, \infty}(1) = 6$, and
   $1$-Lipschitzness is sharp with $|d_{P, 2/3, \infty}(0) - d_{P, 2/3, \infty}(1)| = d(0, 1) = 1$.
2. For the uniform probability measure $U = \mathrm{Lebesgue}|_{[0, 1]}$ on $\mathbb{R}$,
   $\delta_{U, p}(0) = p$, $d_{U, m, \infty}(0) = m$, and $d_{U, m, 2}(0) = m / \sqrt{3}$
   for every $p, m \in (0, 1)$. -/
theorem exists_nontrivial_distanceToMeasure_witness :
    (∃ (X : Fin 3 → ℝ) (P : Measure ℝ),
        IsProbabilityMeasure P ∧
        Function.Injective (fun i : Fin 3 ↦ dist (0 : ℝ) (X i)) ∧
        knnSet 2 X 0 = {0, 1} ∧ nnRadius P (1 / 3) 0 = 1 ∧ nnRadius P (2 / 3) 0 = 7 ∧
        distanceToMeasure P (2 / 3) 2 0 = 5 ∧ distanceToMeasure P (2 / 3) ⊤ 0 = 7 ∧
        distanceToMeasure P (2 / 3) ⊤ 1 = 6 ∧
        |distanceToMeasure P (2 / 3) ⊤ 0 - distanceToMeasure P (2 / 3) ⊤ 1| = dist (0 : ℝ) 1) ∧
    (∃ U : Measure ℝ,
        IsProbabilityMeasure U ∧
        (∀ p ∈ Set.Ioo (0 : ℝ) 1, nnRadius U p 0 = p) ∧
        (∀ m ∈ Set.Ioo (0 : ℝ) 1,
          distanceToMeasure U m ⊤ 0 = m ∧ distanceToMeasure U m 2 0 = m / √3)) :=
  ⟨exists_empirical_fin3_distanceToMeasure_witness, exists_uniform_Icc_distanceToMeasure_witness⟩

end Witnesses

end ProbabilityTheory
