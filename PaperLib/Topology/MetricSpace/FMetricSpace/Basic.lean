module

public import PaperLib.Topology.MetricSpace.QuasiPseudometricType.Completeness
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.ContinuousOn

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# Jleli--Samet $\mathcal{F}$-Metric Spaces, Bounded $2$-Metrics, and Boundedness

This module develops the foundational theory of Jleli--Samet $\mathcal{F}$-metric spaces,
Gähler $2$-metric spaces, bridges from metric types, metric spaces, and bounded $2$-metric spaces,
and the characterization of $\mathcal{F}$-metrics via $\mathcal{F}$-metric boundedness:

1. **Control functions (`PaperLib.FMetric.IsControlFunction`)**: nondecreasing functions
   $f \colon (0, +\infty) \to \mathbb{R}$ satisfying the sequential boundary divergence
   equivalence $t_n \to 0^+ \iff f(t_n) \to -\infty$, equivalence with right-hand limit
   divergence $\lim_{t \to 0^+} f(t) = -\infty$, quantitative sub-level extraction
   `PaperLib.FMetric.IsControlFunction.exists_delta_lt`, monotonicity inversion, congruence on
   $(0, +\infty)$, canonical witnesses `PaperLib.FMetric.logControl` ($t \mapsto \ln t$) and
   `PaperLib.FMetric.negInvControl` ($t \mapsto -1/t$), and non-examples (`id` and constants).
2. **$\mathcal{F}$-metric spaces (`PaperLib.FMetric.IsFMetricWith`, `PaperLib.FMetric.IsFMetric`)**:
   witness-paired and existential $\mathcal{F}$-metrics, basic axioms and chain-sum positivity
   `PaperLib.FMetric.chainSum_pos_of_pos`, equivalence `PaperLib.FMetric.isFMetricWith_iff_fin`
   between list-based and finite-index polygonal chain formulations, monotonicity in $\alpha$,
   pullbacks along injective maps, subtype restrictions, and non-degeneracy of the zero distance on
   nontrivial carriers.
3. **Gähler $2$-metric spaces and bridges (`PaperLib.FMetric.IsTwoMetric`,
   `PaperLib.FMetric.IsBoundedTwoMetric`, `PaperLib.FMetric.twoMetricSupDist`)**: ternary area-like
   $2$-metrics and bounded $2$-metrics (including positive-constant truncation), the supremum
   distance $D_\sigma(x, y) = \sup_{a \in X} \sigma(a, x, y)$, the bridge showing $D_\sigma$ is a
   `PaperLib.Metric.IsMetricType` with constant $K = 2$ and hence an $\mathcal{F}$-metric, the
   discrete $2$-metric witness `PaperLib.FMetric.discreteTwoMetric` on $\mathbb{N}$ and Euclidean
   triangle-area $2$-metric `PaperLib.FMetric.euclideanAreaTwoMetric` on $\mathbb{R} \times
   \mathbb{R}$ (vanishing on distinct collinear triples), and embeddings of
   `PaperLib.Metric.IsMetricType` ($K \ge 1$) and `MetricSpace` into $\mathcal{F}$-metric spaces
   via `PaperLib.FMetric.logControl`.
4. **$\mathcal{F}$-metric boundedness (`PaperLib.FMetric.IsFMetricBounded`)**: equivalence
   `PaperLib.FMetric.isFMetricBounded_iff_exists_dist` with $K = 1$ metric types via
   `Metric.symmetrizeMetricSpace`, extraction of a bounding metric from right-continuous
   $\mathcal{F}$-metrics via `PaperLib.QuasiUniformity.chainInfDist`, the converse for strictly
   increasing control functions, the combined equivalence
   `PaperLib.FMetric.isFMetricWith_iff_isFMetricBounded`, and a separating witness
   `PaperLib.FMetric.exists_isFMetricBounded_not_isFMetricWith` on `Fin 3` showing that strict
   monotonicity on $(0, +\infty)$ is essential.

## Main definitions

- `PaperLib.FMetric.IsControlFunction`, `PaperLib.FMetric.logControl`,
  `PaperLib.FMetric.negInvControl`: Jleli--Samet control functions and canonical witnesses.
- `PaperLib.FMetric.IsFMetricWith`, `PaperLib.FMetric.IsFMetric`: witnessed and existential
  $\mathcal{F}$-metrics.
- `PaperLib.FMetric.IsTwoMetric`, `PaperLib.FMetric.IsBoundedTwoMetric`,
  `PaperLib.FMetric.twoMetricSupDist`, `PaperLib.FMetric.discreteTwoMetric`,
  `PaperLib.FMetric.euclideanAreaTwoMetric`: Gähler $2$-metrics, bounded $2$-metrics, the supremum
  distance, the discrete $2$-metric, and the Euclidean planar triangle-area $2$-metric.
- `PaperLib.FMetric.IsFMetricBounded`: $\mathcal{F}$-metric boundedness with respect to a control
  function and additive slack.

## Main results

- `PaperLib.FMetric.isControlFunction_iff_lt`,
  `PaperLib.FMetric.IsControlFunction.lt_of_lt_of_pos`,
  `PaperLib.FMetric.IsControlFunction.exists_delta_lt`,
  `PaperLib.FMetric.isControlFunction_iff_tendsto_nhdsWithin`,
  `PaperLib.FMetric.isControlFunction_log`, `PaperLib.FMetric.isControlFunction_neg_inv`,
  `PaperLib.FMetric.not_isControlFunction_id`, `PaperLib.FMetric.not_isControlFunction_const`.
- `PaperLib.FMetric.chainSum_pos_of_pos`, `PaperLib.FMetric.isFMetricWith_iff_fin`,
  `PaperLib.FMetric.IsFMetricWith.chain_le_fin`, `PaperLib.FMetric.IsFMetricWith.mono_alpha`,
  `PaperLib.FMetric.IsFMetricWith.comp_injective`, `PaperLib.FMetric.IsFMetric.comp_injective`,
  `PaperLib.FMetric.IsFMetricWith.subtype`, `PaperLib.FMetric.IsFMetric.subtype`,
  `PaperLib.FMetric.not_isFMetric_const_zero`.
- `PaperLib.FMetric.isBoundedTwoMetric_iff_bddAbove`,
  `PaperLib.FMetric.IsTwoMetric.isBoundedTwoMetric_min`,
  `PaperLib.FMetric.IsBoundedTwoMetric.isMetricType_two_twoMetricSupDist`,
  `PaperLib.FMetric.IsBoundedTwoMetric.isFMetric_twoMetricSupDist`,
  `PaperLib.FMetric.isBoundedTwoMetric_discreteTwoMetric_nat`,
  `PaperLib.FMetric.isTwoMetric_euclideanAreaTwoMetric`,
  `PaperLib.FMetric.exists_isBoundedTwoMetric_vanishing_distinct`,
  `PaperLib.FMetric.isFMetricWith_log_of_isMetricType`,
  `PaperLib.FMetric.isFMetric_of_isMetricType`, `PaperLib.FMetric.isFMetricWith_dist`,
  `PaperLib.FMetric.isFMetric_dist`.
- `PaperLib.FMetric.isFMetricBounded_iff_exists_dist`,
  `PaperLib.FMetric.IsFMetricWith.isFMetricBounded_of_continuousWithinAt`,
  `PaperLib.FMetric.isFMetricWith_of_isFMetricBounded_of_strictMonoOn`,
  `PaperLib.FMetric.isFMetricWith_iff_isFMetricBounded`,
  `PaperLib.FMetric.exists_isFMetricBounded_not_isFMetricWith`.

## References

- M. Jleli and B. Samet, *On a new generalization of metric spaces*, J. Fixed Point Theory Appl.
  20 (2018), Art. 128, `doi:10.1007/s11784-018-0606-6`.
- S. Gähler, *2-metrische Räume und ihre topologische Struktur*, Math. Nachr. 26 (1963), 115--148,
  `doi:10.1002/mana.19630260109`.
- R. Engelking, *General Topology*, 2nd ed., Heldermann Verlag, Berlin, 1989, `ISBN:3-88538-006-4`.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, `doi:10.1007/978-0-387-21593-8`.
-/

public section

open Filter Set
open scoped Topology

namespace PaperLib.FMetric

/-! ### Jleli--Samet Control Functions -/

section ControlFunctions

/-- A function $f \colon \mathbb{R} \to \mathbb{R}$ is a *Jleli--Samet control function* if it is
nondecreasing on $(0, +\infty)$ and satisfies $\lim_{n \to \infty} t_n = 0 \iff
\lim_{n \to \infty} f(t_n) = -\infty$ for every sequence $(t_n)$ in $(0, +\infty)$. -/
@[expose]
def IsControlFunction (f : ℝ → ℝ) : Prop :=
  MonotoneOn f (Ioi 0) ∧
    ∀ t : ℕ → ℝ, (∀ n, 0 < t n) → (Tendsto t atTop (nhds 0) ↔ Tendsto (f ∘ t) atTop atBot)

/-- Definitional unfolding of `PaperLib.FMetric.IsControlFunction`. -/
lemma isControlFunction_def (f : ℝ → ℝ) :
    IsControlFunction f =
      (MonotoneOn f (Ioi 0) ∧
        ∀ t : ℕ → ℝ, (∀ n, 0 < t n) →
          (Tendsto t atTop (nhds 0) ↔ Tendsto (f ∘ t) atTop atBot)) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsControlFunction`. -/
@[grind =]
lemma isControlFunction_iff {f : ℝ → ℝ} :
    IsControlFunction f ↔
      MonotoneOn f (Ioi 0) ∧
        ∀ t : ℕ → ℝ, (∀ n, 0 < t n) →
          (Tendsto t atTop (nhds 0) ↔ Tendsto (f ∘ t) atTop atBot) := Iff.rfl

/-- Strict-inequality monotonicity characterization of `PaperLib.FMetric.IsControlFunction`. -/
theorem isControlFunction_iff_lt {f : ℝ → ℝ} :
    IsControlFunction f ↔
      (∀ ⦃s t : ℝ⦄, 0 < s → s < t → f s ≤ f t) ∧
        ∀ t : ℕ → ℝ, (∀ n, 0 < t n) →
          (Tendsto t atTop (nhds 0) ↔ Tendsto (f ∘ t) atTop atBot) := by
  rw [isControlFunction_iff]
  refine and_congr_left fun _ ↦ ⟨fun h s t hs hst ↦ h hs (hs.trans hst) hst.le,
    fun h s hs t _ hst ↦ hst.eq_or_lt.elim (fun heq ↦ heq ▸ le_rfl) (h hs)⟩

/-- A control function is nondecreasing on $(0, +\infty)$. -/
lemma IsControlFunction.monotoneOn {f : ℝ → ℝ} (hf : IsControlFunction f) :
    MonotoneOn f (Ioi 0) := hf.1

/-- Monotonicity evaluation $0 < a \le b \implies f(a) \le f(b)$ for a control function. -/
lemma IsControlFunction.le_of_le {f : ℝ → ℝ} (hf : IsControlFunction f) {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) : f a ≤ f b :=
  hf.monotoneOn ha (ha.trans_le hab) hab

/-- Monotonicity inversion for a control function: $0 < b$ and $f(a) < f(b)$ imply $a < b$. -/
theorem IsControlFunction.lt_of_lt_of_pos {f : ℝ → ℝ} (hf : IsControlFunction f) {a b : ℝ}
    (hb : 0 < b) (hfab : f a < f b) : a < b := by
  by_contra hab
  push Not at hab
  exact hfab.not_ge (hf.le_of_le hb hab)

/-- Forward sequential boundary divergence for a control function: positive sequences tending to
$0$ are mapped to sequences diverging to $-\infty$. -/
theorem IsControlFunction.tendsto_atBot_of_tendsto_zero {f : ℝ → ℝ} (hf : IsControlFunction f)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (nhds 0)) :
    Tendsto (f ∘ t) atTop atBot :=
  (hf.2 t ht_pos).mp ht0

/-- Backward sequential boundary divergence for a control function: positive sequences whose
images diverge to $-\infty$ must converge to $0$. -/
theorem IsControlFunction.tendsto_zero_of_tendsto_atBot {f : ℝ → ℝ} (hf : IsControlFunction f)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (hft : Tendsto (f ∘ t) atTop atBot) :
    Tendsto t atTop (nhds 0) :=
  (hf.2 t ht_pos).mpr hft

/-- Quantitative sub-level extraction for a control function: for every $r > 0$ and $\alpha \in
\mathbb{R}$, there exists $\delta > 0$ such that $f(t) < f(r) - \alpha$ whenever $0 < t < \delta$.
-/
theorem IsControlFunction.exists_delta_lt {f : ℝ → ℝ} (hf : IsControlFunction f)
    {r α : ℝ} (hr : 0 < r) :
    ∃ δ > 0, ∀ {t : ℝ}, 0 < t → t < δ → f t < f r - α := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ t : ℝ,
      0 < t ∧ t < min r (1 / ((n : ℝ) + 1)) ∧ f r - α ≤ f t :=
    fun n ↦ hno (min r (1 / ((n : ℝ) + 1))) (lt_min hr (by positivity))
  choose t ht_pos ht_lt hft using hseq
  have ht0 : Tendsto t atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat
      (fun n ↦ (ht_pos n).le) (fun n ↦ (ht_lt n).le.trans (min_le_right _ _))
  have hbot : Tendsto (f ∘ t) atTop atBot := hf.tendsto_atBot_of_tendsto_zero ht_pos ht0
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_lt_atBot (f r - α)))
  have hN' : f (t N) < f r - α := hN N le_rfl
  linarith [hft N, hN']

/-- Filter boundary divergence $\lim_{t \to 0^+} f(t) = -\infty$ for any control function. -/
theorem IsControlFunction.tendsto_nhdsWithin_Ioi_atBot {f : ℝ → ℝ} (hf : IsControlFunction f) :
    Tendsto f (nhdsWithin 0 (Ioi 0)) atBot := by
  rw [tendsto_atBot]
  intro b
  obtain ⟨δ, hδ, hlt⟩ := hf.exists_delta_lt (r := 1) (α := f 1 - b) zero_lt_one
  have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
    rw [← Ioi_inter_Iio]
    exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
  refine Filter.mem_of_superset hmem fun t ⟨ht0, htδ⟩ ↦ ?_
  change f t ≤ b
  linarith [hlt ht0 htδ]

/-- Filter characterization of `PaperLib.FMetric.IsControlFunction`: $f$ is a control function if
and only if $f$ is nondecreasing on $(0, +\infty)$ and $\lim_{t \to 0^+} f(t) = -\infty$. -/
theorem isControlFunction_iff_tendsto_nhdsWithin {f : ℝ → ℝ} :
    IsControlFunction f ↔ MonotoneOn f (Ioi 0) ∧ Tendsto f (nhdsWithin 0 (Ioi 0)) atBot := by
  refine ⟨fun hf ↦ ⟨hf.monotoneOn, hf.tendsto_nhdsWithin_Ioi_atBot⟩, fun ⟨hmono, htend⟩ ↦ ?_⟩
  refine ⟨hmono, fun t ht_pos ↦ ⟨fun ht0 ↦ ?_, fun hft ↦ ?_⟩⟩
  · exact htend.comp (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩)
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hft.eventually (eventually_lt_atBot (f ε - 1)))
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (ht_pos n).le]
    by_contra hge
    push Not at hge
    have hle : f ε ≤ f (t n) := hmono hε (ht_pos n) hge
    have hlt : f (t n) < f ε - 1 := hN n hn
    linarith

/-- Congruence on $(0, +\infty)$ preserves `PaperLib.FMetric.IsControlFunction`. -/
theorem IsControlFunction.congr {f g : ℝ → ℝ} (hf : IsControlFunction f)
    (hfg : Set.EqOn f g (Ioi 0)) : IsControlFunction g := by
  refine ⟨hf.monotoneOn.congr hfg, fun t ht_pos ↦ ?_⟩
  have hcomp : f ∘ t = g ∘ t := funext fun n ↦ hfg (ht_pos n)
  simpa only [hcomp] using hf.2 t ht_pos

/-- Equivalence of `PaperLib.FMetric.IsControlFunction` under agreement on $(0, +\infty)$. -/
theorem isControlFunction_congr {f g : ℝ → ℝ} (hfg : Set.EqOn f g (Ioi 0)) :
    IsControlFunction f ↔ IsControlFunction g :=
  ⟨fun hf ↦ hf.congr hfg, fun hg ↦ hg.congr hfg.symm⟩

/-- Logarithmic control function $t \mapsto \ln t$ on $(0, +\infty)$. -/
@[expose]
noncomputable def logControl : ℝ → ℝ := Real.log

/-- Definitional unfolding of `PaperLib.FMetric.logControl`. -/
lemma logControl_def : logControl = Real.log := rfl

/-- Pointwise evaluation of `PaperLib.FMetric.logControl`. -/
@[simp, grind =]
lemma logControl_apply (t : ℝ) : logControl t = Real.log t := rfl

/-- The natural logarithm `PaperLib.FMetric.logControl` is a Jleli--Samet control function. -/
theorem isControlFunction_log : IsControlFunction logControl := by
  refine ⟨fun a ha b _ hab ↦ Real.log_le_log ha hab, fun t ht_pos ↦ ⟨fun ht0 ↦ ?_, fun hft ↦ ?_⟩⟩
  · exact Real.tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨ht0, Eventually.of_forall ht_pos⟩)
  · have hexp : Tendsto (fun n ↦ Real.exp (logControl (t n))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp hft
    have heq : (fun n ↦ Real.exp (logControl (t n))) = t :=
      funext fun n ↦ Real.exp_log (ht_pos n)
    rwa [heq] at hexp

/-- Reciprocal control function $t \mapsto -1 / t$ on $(0, +\infty)$. -/
@[expose]
noncomputable def negInvControl : ℝ → ℝ := fun t ↦ -1 / t

/-- Definitional unfolding of `PaperLib.FMetric.negInvControl`. -/
lemma negInvControl_def : negInvControl = fun t ↦ -1 / t := rfl

/-- Pointwise evaluation of `PaperLib.FMetric.negInvControl`. -/
@[simp, grind =]
lemma negInvControl_apply (t : ℝ) : negInvControl t = -1 / t := rfl

/-- The reciprocal function `PaperLib.FMetric.negInvControl` ($t \mapsto -1/t$) is a Jleli--Samet
control function. -/
theorem isControlFunction_neg_inv : IsControlFunction negInvControl := by
  refine isControlFunction_iff_tendsto_nhdsWithin.mpr ⟨fun a ha b _ hab ↦ ?_, ?_⟩
  · simp only [negInvControl_apply, neg_div]
    exact neg_le_neg (one_div_le_one_div_of_le ha hab)
  · rw [tendsto_atBot]
    intro b
    let δ : ℝ := 1 / (|b| + 1)
    have hδ : 0 < δ := by positivity
    have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
      rw [← Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
    refine Filter.mem_of_superset hmem fun t ⟨ht0, htδ⟩ ↦ ?_
    change negInvControl t ≤ b
    rw [negInvControl_apply, neg_div]
    have h1 : |b| + 1 < 1 / t := (lt_div_iff₀ ht0).mpr (by
      have hmul := (lt_div_iff₀ (by positivity : 0 < |b| + 1)).mp htδ
      linarith)
    have h2 : -b ≤ |b| := neg_le_abs b
    linarith

/-- The identity map on $\mathbb{R}$ is not a Jleli--Samet control function. -/
theorem not_isControlFunction_id : ¬ IsControlFunction id := by
  intro hid
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
  have hbot : Tendsto t atTop atBot :=
    hid.tendsto_atBot_of_tendsto_zero ht_pos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_le_atBot 0))
  linarith [ht_pos N, hN N le_rfl]

/-- No constant function on $\mathbb{R}$ is a Jleli--Samet control function. -/
theorem not_isControlFunction_const (c : ℝ) : ¬ IsControlFunction (fun _ : ℝ ↦ c) := by
  intro hconst
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht_pos : ∀ n, 0 < t n := fun n ↦ by positivity
  have hbot : Tendsto (fun _ : ℕ ↦ c) atTop atBot :=
    hconst.tendsto_atBot_of_tendsto_zero ht_pos tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hbot.eventually (eventually_lt_atBot c))
  linarith [hN N le_rfl]

end ControlFunctions

/-! ### $\mathcal{F}$-Metric Spaces -/

section FMetricSpaces

variable {X Y : Type*}

/-- A binary function $D \colon X \times X \to \mathbb{R}$ is an *$\mathcal{F}$-metric with
witness $(f, \alpha)$* if $f$ is a control function, $\alpha \ge 0$, $D$ is nonnegative,
symmetric, vanishes iff its arguments coincide, and satisfies $f(D(x, y)) \le
f(\mathrm{chainSum}\;D\;x\;zs\;y) + \alpha$ whenever $D(x, y) > 0$. -/
@[expose]
def IsFMetricWith {X : Type*} (f : ℝ → ℝ) (α : ℝ) (D : X → X → ℝ) : Prop :=
  IsControlFunction f ∧ 0 ≤ α ∧ (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y = 0 ↔ x = y) ∧
    (∀ x y, D x y = D y x) ∧
    ∀ x y : X, ∀ zs : List X, 0 < D x y →
      f (D x y) ≤ f (PaperLib.QuasiUniformity.chainSum D x zs y) + α

/-- A binary function $D \colon X \times X \to \mathbb{R}$ is an *$\mathcal{F}$-metric* if there
exist a control function $f$ and $\alpha \ge 0$ witnessing
`PaperLib.FMetric.IsFMetricWith f α D`. -/
@[expose]
def IsFMetric {X : Type*} (D : X → X → ℝ) : Prop :=
  ∃ f α, IsFMetricWith f α D

/-- Definitional unfolding of `PaperLib.FMetric.IsFMetricWith`. -/
lemma isFMetricWith_def (f : ℝ → ℝ) (α : ℝ) (D : X → X → ℝ) :
    IsFMetricWith f α D =
      (IsControlFunction f ∧ 0 ≤ α ∧ (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y = 0 ↔ x = y) ∧
        (∀ x y, D x y = D y x) ∧
        ∀ x y : X, ∀ zs : List X, 0 < D x y →
          f (D x y) ≤ f (PaperLib.QuasiUniformity.chainSum D x zs y) + α) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsFMetricWith`. -/
@[grind =]
lemma isFMetricWith_iff {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    IsFMetricWith f α D ↔
      IsControlFunction f ∧ 0 ≤ α ∧ (∀ x y, 0 ≤ D x y) ∧ (∀ x y, D x y = 0 ↔ x = y) ∧
        (∀ x y, D x y = D y x) ∧
        ∀ x y : X, ∀ zs : List X, 0 < D x y →
          f (D x y) ≤ f (PaperLib.QuasiUniformity.chainSum D x zs y) + α := Iff.rfl

/-- Definitional unfolding of `PaperLib.FMetric.IsFMetric`. -/
lemma isFMetric_def (D : X → X → ℝ) :
    IsFMetric D = (∃ f α, IsFMetricWith f α D) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsFMetric`. -/
@[grind =]
lemma isFMetric_iff {D : X → X → ℝ} :
    IsFMetric D ↔ ∃ f α, IsFMetricWith f α D := Iff.rfl

/-- Any witnessed $\mathcal{F}$-metric is an $\mathcal{F}$-metric. -/
lemma IsFMetricWith.isFMetric {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) : IsFMetric D :=
  ⟨f, α, h⟩

/-- The first component $f$ of an $\mathcal{F}$-metric witness is a control function. -/
lemma IsFMetricWith.isControlFunction {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) : IsControlFunction f := h.1

/-- The additive slack $\alpha$ of an $\mathcal{F}$-metric witness is nonnegative. -/
lemma IsFMetricWith.alpha_nonneg {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) : 0 ≤ α := h.2.1

/-- Every witnessed $\mathcal{F}$-metric takes nonnegative values. -/
lemma IsFMetricWith.nonneg {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (x y : X) : 0 ≤ D x y := h.2.2.1 x y

/-- Point separation $D(x, y) = 0 \iff x = y$ for a witnessed $\mathcal{F}$-metric. -/
lemma IsFMetricWith.eq_zero_iff {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) {x y : X} : D x y = 0 ↔ x = y := h.2.2.2.1 x y

/-- Self-distance vanishes for a witnessed $\mathcal{F}$-metric. -/
lemma IsFMetricWith.self {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (x : X) : D x x = 0 := h.eq_zero_iff.mpr rfl

/-- Distinct points have strictly positive distance under a witnessed $\mathcal{F}$-metric. -/
lemma IsFMetricWith.pos_of_ne {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) {x y : X} (hxy : x ≠ y) : 0 < D x y :=
  lt_of_le_of_ne (h.nonneg x y) (Ne.symm (mt h.eq_zero_iff.mp hxy))

/-- Symmetry $D(x, y) = D(y, x)$ for a witnessed $\mathcal{F}$-metric. -/
lemma IsFMetricWith.symm {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (x y : X) : D x y = D y x := h.2.2.2.2.1 x y

/-- Chain-sum inequality $f(D(x, y)) \le f(\mathrm{chainSum}\;D\;x\;zs\;y) + \alpha$ whenever
$D(x, y) > 0$. -/
lemma IsFMetricWith.chain_le {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (x y : X) (zs : List X) (hxy : 0 < D x y) :
    f (D x y) ≤ f (PaperLib.QuasiUniformity.chainSum D x zs y) + α := h.2.2.2.2.2 x y zs hxy

/-- One-step $\mathcal{F}$-triangle inequality $f(D(x, y)) \le f(D(x, z) + D(z, y)) + \alpha$
whenever $D(x, y) > 0$. -/
theorem IsFMetricWith.triangle {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (x y z : X) (hxy : 0 < D x y) :
    f (D x y) ≤ f (D x z + D z y) + α := by
  simpa only [PaperLib.QuasiUniformity.chainSum_singleton] using h.chain_le x y [z] hxy

/-- Every $\mathcal{F}$-metric takes nonnegative values. -/
lemma IsFMetric.nonneg {D : X → X → ℝ} (h : IsFMetric D) (x y : X) : 0 ≤ D x y :=
  let ⟨_, _, hf⟩ := h
  hf.nonneg x y

/-- Point separation $D(x, y) = 0 \iff x = y$ for any $\mathcal{F}$-metric. -/
lemma IsFMetric.eq_zero_iff {D : X → X → ℝ} (h : IsFMetric D) {x y : X} : D x y = 0 ↔ x = y :=
  let ⟨_, _, hf⟩ := h
  hf.eq_zero_iff

/-- Self-distance vanishes for any $\mathcal{F}$-metric. -/
lemma IsFMetric.self {D : X → X → ℝ} (h : IsFMetric D) (x : X) : D x x = 0 :=
  h.eq_zero_iff.mpr rfl

/-- Distinct points have strictly positive distance under any $\mathcal{F}$-metric. -/
lemma IsFMetric.pos_of_ne {D : X → X → ℝ} (h : IsFMetric D) {x y : X} (hxy : x ≠ y) :
    0 < D x y :=
  let ⟨_, _, hf⟩ := h
  hf.pos_of_ne hxy

/-- Symmetry $D(x, y) = D(y, x)$ for any $\mathcal{F}$-metric. -/
lemma IsFMetric.symm {D : X → X → ℝ} (h : IsFMetric D) (x y : X) : D x y = D y x :=
  let ⟨_, _, hf⟩ := h
  hf.symm x y

/-- Positivity of chain sums: if $D \ge 0$, $D(a, b) = 0 \iff a = b$, and $D(x, y) > 0$, then
every chain sum from $x$ to $y$ is strictly positive. -/
theorem chainSum_pos_of_pos {D : X → X → ℝ} (hnonneg : ∀ a b : X, 0 ≤ D a b)
    (hzero : ∀ a b : X, D a b = 0 ↔ a = b) {x y : X} (zs : List X) (hxy : 0 < D x y) :
    0 < PaperLib.QuasiUniformity.chainSum D x zs y := by
  induction zs generalizing x with
  | nil => simpa only [PaperLib.QuasiUniformity.chainSum_nil] using hxy
  | cons z zs ih =>
    rw [PaperLib.QuasiUniformity.chainSum_cons]
    by_cases hxz : x = z
    · subst hxz
      rw [(hzero x x).mpr rfl, zero_add]
      exact ih hxy
    · have hpos : 0 < D x z := lt_of_le_of_ne (hnonneg x z) (Ne.symm (mt (hzero x z).mp hxz))
      exact add_pos_of_pos_of_nonneg hpos (PaperLib.QuasiUniformity.chainSum_nonneg hnonneg z zs y)

private lemma exists_fin_chain_of_list (D : X → X → ℝ) (y : X) :
    ∀ (zs : List X) (x : X),
      ∃ (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
        u ⟨0, by omega⟩ = x ∧ u ⟨N - 1, by omega⟩ = y ∧
          (∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
            PaperLib.QuasiUniformity.chainSum D x zs y
  | [], x => by
    refine ⟨2, le_rfl, fun i ↦ if i.1 = 0 then x else y, rfl, rfl, ?_⟩
    rw [Fin.sum_univ_one, PaperLib.QuasiUniformity.chainSum_nil]
    rfl
  | z :: zs, x => by
    obtain ⟨N', hN', u', hx', hy', hsum'⟩ := exists_fin_chain_of_list D y zs z
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN'
    let u : Fin (m + 3) → X := fun i ↦ if _ : i.1 = 0 then x else u' ⟨i.1 - 1, by omega⟩
    refine ⟨m + 3, by omega, u, rfl, ?_, ?_⟩
    · have hy'' : u' ⟨m + 1, by omega⟩ = y := hy'
      change u' ⟨m + 1, by omega⟩ = y
      exact hy''
    · rw [PaperLib.QuasiUniformity.chainSum_cons, ← hsum']
      change (∑ i : Fin (m + 2), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) =
        D x z + ∑ i : Fin (m + 1), D (u' ⟨i.1, by omega⟩) (u' ⟨i.1 + 1, by omega⟩)
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, zero_add]
      have h0 : u ⟨0, by omega⟩ = x := rfl
      have h1 : u ⟨1, by omega⟩ = z := hx'
      rw [h0, h1]
      congr 1

private lemma exists_list_chain_of_fin (D : X → X → ℝ) :
    ∀ (m : ℕ) (u : Fin (m + 2) → X),
      ∃ zs : List X,
        PaperLib.QuasiUniformity.chainSum D (u ⟨0, by omega⟩) zs (u ⟨m + 1, by omega⟩) =
          ∑ i : Fin (m + 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)
  | 0, u => by
    refine ⟨[], ?_⟩
    rw [PaperLib.QuasiUniformity.chainSum_nil, Fin.sum_univ_one]
    rfl
  | m + 1, u => by
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin D m (fun j ↦ u ⟨j.1 + 1, by omega⟩)
    refine ⟨u ⟨1, by omega⟩ :: zs, ?_⟩
    rw [PaperLib.QuasiUniformity.chainSum_cons, hzs]
    symm
    rw [Fin.sum_univ_succ]
    rfl

/-- Equivalence between the list-chain definition `PaperLib.FMetric.IsFMetricWith` and the
finite-sequence polygonal chain formulation over `Fin N`. -/
theorem isFMetricWith_iff_fin {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    IsFMetricWith f α D ↔
      IsControlFunction f ∧ 0 ≤ α ∧ (∀ x y, 0 ≤ D x y) ∧
        (∀ x y, D x y = 0 ↔ x = y) ∧ (∀ x y, D x y = D y x) ∧
        ∀ (x y : X) (N : ℕ) (hN : 2 ≤ N) (u : Fin N → X),
          u ⟨0, by omega⟩ = x → u ⟨N - 1, by omega⟩ = y → 0 < D x y →
            f (D x y) ≤
              f (∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) + α := by
  rw [isFMetricWith_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨fun h x y N hN u hx hy hxy ↦ ?_,
      fun h x y zs hxy ↦ ?_⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hN
    obtain ⟨zs, hzs⟩ := exists_list_chain_of_fin D m u
    have h0 : u ⟨0, by omega⟩ = x := hx
    have h1 : u ⟨m + 1, by omega⟩ = y := hy
    rcases h0 with rfl
    rcases h1 with rfl
    change f (D (u ⟨0, by omega⟩) (u ⟨m + 1, by omega⟩)) ≤
      f (∑ i : Fin (m + 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) + α
    rw [← hzs]
    exact h (u ⟨0, by omega⟩) (u ⟨m + 1, by omega⟩) zs hxy
  · obtain ⟨N, hN, u, hx, hy, hsum⟩ := exists_fin_chain_of_list D y zs x
    rw [← hsum]
    exact h x y N hN u hx hy hxy

/-- Finite-sequence polygonal chain inequality for a witnessed $\mathcal{F}$-metric. -/
theorem IsFMetricWith.chain_le_fin {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) {x y : X} {N : ℕ} (hN : 2 ≤ N) (u : Fin N → X)
    (hx : u ⟨0, by omega⟩ = x) (hy : u ⟨N - 1, by omega⟩ = y) (hxy : 0 < D x y) :
    f (D x y) ≤
      f (∑ i : Fin (N - 1), D (u ⟨i.1, by omega⟩) (u ⟨i.1 + 1, by omega⟩)) + α :=
  (isFMetricWith_iff_fin.mp h).2.2.2.2.2 x y N hN u hx hy hxy

/-- Monotonicity of `PaperLib.FMetric.IsFMetricWith` in the additive slack $\alpha$. -/
theorem IsFMetricWith.mono_alpha {f : ℝ → ℝ} {α β : ℝ} {D : X → X → ℝ}
    (h : IsFMetricWith f α D) (hαβ : α ≤ β) : IsFMetricWith f β D :=
  ⟨h.isControlFunction, h.alpha_nonneg.trans hαβ, h.nonneg, fun _ _ ↦ h.eq_zero_iff, h.symm,
    fun x y zs hxy ↦ (h.chain_le x y zs hxy).trans (add_le_add le_rfl hαβ)⟩

private lemma chainSum_comp (D : Y → Y → ℝ) (φ : X → Y) (x : X) (zs : List X) (y : X) :
    PaperLib.QuasiUniformity.chainSum (fun a b ↦ D (φ a) (φ b)) x zs y =
      PaperLib.QuasiUniformity.chainSum D (φ x) (zs.map φ) (φ y) := by
  induction zs generalizing x with
  | nil => simp
  | cons z zs ih => simp [ih z]

/-- Pulling back a witnessed $\mathcal{F}$-metric along an injective map preserves
`PaperLib.FMetric.IsFMetricWith` with the same witness $(f, \alpha)$. -/
theorem IsFMetricWith.comp_injective {f : ℝ → ℝ} {α : ℝ} {D : Y → Y → ℝ}
    (hD : IsFMetricWith f α D) {φ : X → Y} (hφ : Function.Injective φ) :
    IsFMetricWith f α (fun x y ↦ D (φ x) (φ y)) := by
  refine ⟨hD.isControlFunction, hD.alpha_nonneg, fun x y ↦ hD.nonneg (φ x) (φ y),
    fun x y ↦ hD.eq_zero_iff.trans hφ.eq_iff, fun x y ↦ hD.symm (φ x) (φ y),
    fun x y zs hxy ↦ ?_⟩
  rw [chainSum_comp]
  exact hD.chain_le (φ x) (φ y) (zs.map φ) hxy

/-- Pulling back an $\mathcal{F}$-metric along an injective map yields an $\mathcal{F}$-metric. -/
theorem IsFMetric.comp_injective {D : Y → Y → ℝ} (hD : IsFMetric D)
    {φ : X → Y} (hφ : Function.Injective φ) :
    IsFMetric (fun x y ↦ D (φ x) (φ y)) :=
  let ⟨f, α, h⟩ := hD
  ⟨f, α, h.comp_injective hφ⟩

/-- Restricting a witnessed $\mathcal{F}$-metric to any subset preserves
`PaperLib.FMetric.IsFMetricWith` with the same witness $(f, \alpha)$. -/
theorem IsFMetricWith.subtype {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) (S : Set X) :
    IsFMetricWith f α (fun x y : S ↦ D x.1 y.1) :=
  hD.comp_injective Subtype.coe_injective

/-- Restricting an $\mathcal{F}$-metric to any subset yields an $\mathcal{F}$-metric. -/
theorem IsFMetric.subtype {D : X → X → ℝ} (hD : IsFMetric D) (S : Set X) :
    IsFMetric (fun x y : S ↦ D x.1 y.1) :=
  hD.comp_injective Subtype.coe_injective

/-- On any carrier with at least two distinct points, the identically zero function is not an
$\mathcal{F}$-metric. -/
theorem not_isFMetric_const_zero [Nontrivial X] :
    ¬ IsFMetric (fun _ _ : X ↦ (0 : ℝ)) := by
  rintro ⟨f, α, h⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  exact hxy (h.eq_zero_iff.mp rfl)

end FMetricSpaces

/-! ### Gähler $2$-Metric Spaces and Generalized Metric Bridges -/

section TwoMetricAndBridges

variable {X : Type*}

/-- A ternary function $\sigma \colon X \times X \times X \to \mathbb{R}$ is a *Gähler $2$-metric*
on $X$ if it is nonnegative, separates distinct pairs via some third point, vanishes whenever at
least two arguments coincide, is totally symmetric under permutations, and satisfies the tetrahedron
inequality $\sigma(a, b, c) \le \sigma(a, b, d) + \sigma(b, c, d) + \sigma(c, a, d)$. -/
@[expose]
def IsTwoMetric {X : Type*} (σ : X → X → X → ℝ) : Prop :=
  (∀ a b c, 0 ≤ σ a b c) ∧
    (∀ a b, a ≠ b → ∃ c, σ a b c ≠ 0) ∧
    (∀ a b c, a = b ∨ b = c ∨ a = c → σ a b c = 0) ∧
    (∀ a b c, σ a b c = σ a c b ∧ σ a b c = σ b a c) ∧
    ∀ a b c d, σ a b c ≤ σ a b d + σ b c d + σ c a d

/-- Definitional unfolding of `PaperLib.FMetric.IsTwoMetric`. -/
lemma isTwoMetric_def (σ : X → X → X → ℝ) :
    IsTwoMetric σ =
      ((∀ a b c, 0 ≤ σ a b c) ∧
        (∀ a b, a ≠ b → ∃ c, σ a b c ≠ 0) ∧
        (∀ a b c, a = b ∨ b = c ∨ a = c → σ a b c = 0) ∧
        (∀ a b c, σ a b c = σ a c b ∧ σ a b c = σ b a c) ∧
        ∀ a b c d, σ a b c ≤ σ a b d + σ b c d + σ c a d) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsTwoMetric`. -/
@[grind =]
lemma isTwoMetric_iff {σ : X → X → X → ℝ} :
    IsTwoMetric σ ↔
      (∀ a b c, 0 ≤ σ a b c) ∧
        (∀ a b, a ≠ b → ∃ c, σ a b c ≠ 0) ∧
        (∀ a b c, a = b ∨ b = c ∨ a = c → σ a b c = 0) ∧
        (∀ a b c, σ a b c = σ a c b ∧ σ a b c = σ b a c) ∧
        ∀ a b c d, σ a b c ≤ σ a b d + σ b c d + σ c a d := Iff.rfl

/-- Nonnegativity of a $2$-metric. -/
lemma IsTwoMetric.nonneg {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c : X) :
    0 ≤ σ a b c := hσ.1 a b c

/-- Non-degeneracy of a $2$-metric: distinct points $a \ne b$ admit $c$ with
$\sigma(a, b, c) \ne 0$. -/
lemma IsTwoMetric.exists_ne_zero {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) {a b : X}
    (hab : a ≠ b) : ∃ c, σ a b c ≠ 0 := hσ.2.1 a b hab

/-- Vanishing of a $2$-metric whenever at least two arguments coincide. -/
lemma IsTwoMetric.eq_zero_of_eq {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) {a b c : X}
    (h : a = b ∨ b = c ∨ a = c) : σ a b c = 0 := hσ.2.2.1 a b c h

/-- Vanishing of a $2$-metric when the first two arguments coincide. -/
lemma IsTwoMetric.self_left {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a c : X) :
    σ a a c = 0 := hσ.eq_zero_of_eq (Or.inl rfl)

/-- Vanishing of a $2$-metric when the last two arguments coincide. -/
lemma IsTwoMetric.self_right {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b : X) :
    σ a b b = 0 := hσ.eq_zero_of_eq (Or.inr (Or.inl rfl))

/-- Vanishing of a $2$-metric when the first and third arguments coincide. -/
lemma IsTwoMetric.self_outer {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b : X) :
    σ a b a = 0 := hσ.eq_zero_of_eq (Or.inr (Or.inr rfl))

/-- Transposition of the second and third arguments of a $2$-metric. -/
lemma IsTwoMetric.swap_right {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c : X) :
    σ a b c = σ a c b := (hσ.2.2.2.1 a b c).1

/-- Transposition of the first and second arguments of a $2$-metric. -/
lemma IsTwoMetric.swap_left {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c : X) :
    σ a b c = σ b a c := (hσ.2.2.2.1 a b c).2

/-- Transposition of the first and third arguments of a $2$-metric. -/
lemma IsTwoMetric.swap_outer {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c : X) :
    σ a b c = σ c b a :=
  (hσ.swap_left a b c).trans ((hσ.swap_right b a c).trans (hσ.swap_left b c a))

/-- Cyclic permutation symmetry of a $2$-metric. -/
lemma IsTwoMetric.cyclic {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c : X) :
    σ a b c = σ b c a :=
  (hσ.swap_left a b c).trans (hσ.swap_right b a c)

/-- Tetrahedron inequality for a $2$-metric. -/
lemma IsTwoMetric.tetrahedron {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ) (a b c d : X) :
    σ a b c ≤ σ a b d + σ b c d + σ c a d := hσ.2.2.2.2 a b c d

/-- A ternary function $\sigma \colon X \times X \times X \to \mathbb{R}$ is a *bounded $2$-metric*
if it is a $2$-metric that is uniformly bounded above on $X^3$. -/
@[expose]
def IsBoundedTwoMetric {X : Type*} (σ : X → X → X → ℝ) : Prop :=
  IsTwoMetric σ ∧ ∃ M : ℝ, ∀ a b c, σ a b c ≤ M

/-- Definitional unfolding of `PaperLib.FMetric.IsBoundedTwoMetric`. -/
lemma isBoundedTwoMetric_def (σ : X → X → X → ℝ) :
    IsBoundedTwoMetric σ = (IsTwoMetric σ ∧ ∃ M : ℝ, ∀ a b c, σ a b c ≤ M) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsBoundedTwoMetric`. -/
@[grind =]
lemma isBoundedTwoMetric_iff {σ : X → X → X → ℝ} :
    IsBoundedTwoMetric σ ↔ IsTwoMetric σ ∧ ∃ M : ℝ, ∀ a b c, σ a b c ≤ M := Iff.rfl

/-- Every bounded $2$-metric is a $2$-metric. -/
lemma IsBoundedTwoMetric.isTwoMetric {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ) :
    IsTwoMetric σ := hσ.1

/-- Extraction of a uniform upper bound for a bounded $2$-metric. -/
lemma IsBoundedTwoMetric.exists_upper_bound {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ) :
    ∃ M : ℝ, ∀ a b c, σ a b c ≤ M := hσ.2

/-- Upper boundedness of the one-variable slice $\{ \sigma(a, x, y) \mid a \in X \}$. -/
lemma IsBoundedTwoMetric.bddAbove_range {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ) (x y : X) :
    BddAbove (Set.range fun a ↦ σ a x y) := by
  obtain ⟨M, hM⟩ := hσ.exists_upper_bound
  refine ⟨M, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact hM a x y

/-- Characterization of `PaperLib.FMetric.IsBoundedTwoMetric` via `BddAbove` over
$X \times X \times X$. -/
theorem isBoundedTwoMetric_iff_bddAbove {σ : X → X → X → ℝ} :
    IsBoundedTwoMetric σ ↔
      IsTwoMetric σ ∧ BddAbove (Set.range fun p : X × X × X ↦ σ p.1 p.2.1 p.2.2) := by
  rw [isBoundedTwoMetric_iff]
  refine and_congr_right fun _ ↦ ⟨fun ⟨M, hM⟩ ↦ ⟨M, ?_⟩, fun ⟨M, hM⟩ ↦ ⟨M, fun a b c ↦ ?_⟩⟩
  · rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact hM a b c
  · exact hM ⟨(a, b, c), rfl⟩

/-- Binary supremum distance $D_\sigma(x, y) = \sup_{a \in X} \sigma(a, x, y)$ associated with a
ternary function $\sigma \colon X \times X \times X \to \mathbb{R}$. -/
@[expose]
noncomputable def twoMetricSupDist {X : Type*} (σ : X → X → X → ℝ) (x y : X) : ℝ :=
  sSup (Set.range fun a ↦ σ a x y)

/-- Definitional unfolding of `PaperLib.FMetric.twoMetricSupDist`. -/
lemma twoMetricSupDist_def (σ : X → X → X → ℝ) (x y : X) :
    twoMetricSupDist σ x y = sSup (Set.range fun a ↦ σ a x y) := rfl

/-- Pointwise evaluation of `PaperLib.FMetric.twoMetricSupDist`. -/
@[simp, grind =]
lemma twoMetricSupDist_apply (σ : X → X → X → ℝ) (x y : X) :
    twoMetricSupDist σ x y = sSup (Set.range fun a ↦ σ a x y) := rfl

private lemma le_twoMetricSupDist {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ) (a x y : X) :
    σ a x y ≤ twoMetricSupDist σ x y :=
  le_csSup (hσ.bddAbove_range x y) ⟨a, rfl⟩

private lemma twoMetricSupDist_nonneg {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ) (x y : X) :
    0 ≤ twoMetricSupDist σ x y :=
  (hσ.isTwoMetric.nonneg x x y).trans (le_twoMetricSupDist hσ x x y)

private lemma twoMetricSupDist_chain_pointwise {σ : X → X → X → ℝ} (hσ : IsBoundedTwoMetric σ)
    (a x y : X) (zs : List X) :
    σ a x y ≤ 2 * PaperLib.QuasiUniformity.chainSum (twoMetricSupDist σ) x zs y := by
  induction zs generalizing x with
  | nil =>
    rw [PaperLib.QuasiUniformity.chainSum_nil]
    linarith [le_twoMetricSupDist hσ a x y, twoMetricSupDist_nonneg hσ x y]
  | cons z zs ih =>
    rw [PaperLib.QuasiUniformity.chainSum_cons]
    have htet := hσ.isTwoMetric.tetrahedron a x y z
    have h1 : σ a x z ≤ twoMetricSupDist σ x z := le_twoMetricSupDist hσ a x z
    have h2 : σ x y z ≤ twoMetricSupDist σ x z := by
      rw [hσ.isTwoMetric.swap_left x y z]
      exact le_twoMetricSupDist hσ y x z
    have h3 : σ y a z ≤ 2 * PaperLib.QuasiUniformity.chainSum (twoMetricSupDist σ) z zs y := by
      rw [hσ.isTwoMetric.swap_left y a z, hσ.isTwoMetric.swap_right a y z]
      exact ih z
    linarith

/-- For every bounded $2$-metric $\sigma$, the supremum distance $D_\sigma$ is a
`PaperLib.Metric.IsMetricType` with constant $K = 2$. -/
theorem IsBoundedTwoMetric.isMetricType_two_twoMetricSupDist {σ : X → X → X → ℝ}
    (hσ : IsBoundedTwoMetric σ) :
    PaperLib.Metric.IsMetricType 2 (twoMetricSupDist σ) := by
  rw [PaperLib.Metric.isMetricType_iff_axioms]
  refine ⟨by norm_num, twoMetricSupDist_nonneg hσ, fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
    fun x y ↦ ?_, fun x y zs ↦ ?_⟩
  · by_contra hne
    obtain ⟨c, hc⟩ := hσ.isTwoMetric.exists_ne_zero hne
    rw [← hσ.isTwoMetric.cyclic c x y] at hc
    have hpos : 0 < σ c x y := lt_of_le_of_ne (hσ.isTwoMetric.nonneg c x y) (Ne.symm hc)
    linarith [le_twoMetricSupDist hσ c x y]
  · subst hxy
    refine le_antisymm ?_ (twoMetricSupDist_nonneg hσ x x)
    refine csSup_le ⟨σ x x x, x, rfl⟩ ?_
    rintro _ ⟨a, rfl⟩
    exact (hσ.isTwoMetric.self_right a x).le
  · simp only [twoMetricSupDist_apply]
    congr 1
    ext r
    simp only [Set.mem_range]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, (hσ.isTwoMetric.swap_right a y x).trans ha⟩,
      fun ⟨a, ha⟩ ↦ ⟨a, (hσ.isTwoMetric.swap_right a x y).trans ha⟩⟩
  · exact csSup_le ⟨σ x x y, x, rfl⟩ fun _ ⟨a, ha⟩ ↦
      ha ▸ twoMetricSupDist_chain_pointwise hσ a x y zs

/-- Every `PaperLib.Metric.IsMetricType` with constant $K \ge 1$ is an $\mathcal{F}$-metric with
witness $(t \mapsto \ln t, \ln K)$. -/
theorem isFMetricWith_log_of_isMetricType {K : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.Metric.IsMetricType K d) (hK : 1 ≤ K) :
    IsFMetricWith logControl (logControl K) d := by
  refine ⟨isControlFunction_log, Real.log_nonneg hK, hd.nonneg, fun _ _ ↦ hd.eq_zero_iff,
    hd.symm, fun x y zs hxy ↦ ?_⟩
  simp only [logControl_apply]
  have hS : 0 < PaperLib.QuasiUniformity.chainSum d x zs y :=
    chainSum_pos_of_pos hd.nonneg (fun _ _ ↦ hd.eq_zero_iff) zs hxy
  have hKpos : 0 < K := by linarith
  have hle : d x y ≤ K * PaperLib.QuasiUniformity.chainSum d x zs y := hd.chain_le x y zs
  calc
    Real.log (d x y) ≤ Real.log (K * PaperLib.QuasiUniformity.chainSum d x zs y) :=
      Real.log_le_log hxy hle
    _ = Real.log K + Real.log (PaperLib.QuasiUniformity.chainSum d x zs y) :=
      Real.log_mul hKpos.ne' hS.ne'
    _ = Real.log (PaperLib.QuasiUniformity.chainSum d x zs y) + Real.log K :=
      add_comm _ _

/-- Every `PaperLib.Metric.IsMetricType` with constant $K \ge 1$ is an $\mathcal{F}$-metric. -/
theorem isFMetric_of_isMetricType {K : ℝ} {d : X → X → ℝ}
    (hd : PaperLib.Metric.IsMetricType K d) (hK : 1 ≤ K) :
    IsFMetric d :=
  (isFMetricWith_log_of_isMetricType hd hK).isFMetric

/-- For every bounded $2$-metric $\sigma$, the supremum distance
`PaperLib.FMetric.twoMetricSupDist σ` is an $\mathcal{F}$-metric on $X$. -/
theorem IsBoundedTwoMetric.isFMetric_twoMetricSupDist {σ : X → X → X → ℝ}
    (hσ : IsBoundedTwoMetric σ) :
    IsFMetric (twoMetricSupDist σ) :=
  isFMetric_of_isMetricType hσ.isMetricType_two_twoMetricSupDist (by norm_num)

/-- Discrete $2$-metric on a type with decidable equality, assigning $0$ when at least two
arguments coincide and $1$ when all three arguments are pairwise distinct. -/
@[expose]
def discreteTwoMetric {X : Type*} [DecidableEq X] (a b c : X) : ℝ :=
  if a = b ∨ b = c ∨ a = c then 0 else 1

/-- Definitional unfolding of `PaperLib.FMetric.discreteTwoMetric`. -/
lemma discreteTwoMetric_def {X : Type*} [DecidableEq X] (a b c : X) :
    discreteTwoMetric a b c = if a = b ∨ b = c ∨ a = c then 0 else 1 := rfl

/-- Pointwise evaluation of `PaperLib.FMetric.discreteTwoMetric`. -/
@[simp, grind =]
lemma discreteTwoMetric_apply {X : Type*} [DecidableEq X] (a b c : X) :
    discreteTwoMetric a b c = if a = b ∨ b = c ∨ a = c then 0 else 1 := rfl

/-- The discrete $2$-metric `PaperLib.FMetric.discreteTwoMetric` on $\mathbb{N}$ is a bounded
$2$-metric. -/
theorem isBoundedTwoMetric_discreteTwoMetric_nat :
    IsBoundedTwoMetric (discreteTwoMetric (X := ℕ)) := by
  refine ⟨⟨fun a b c ↦ ?_, fun a b hab ↦ ?_, fun a b c h ↦ ?_, fun a b c ↦ ?_, fun a b c d ↦ ?_⟩,
    ⟨1, fun a b c ↦ ?_⟩⟩
  · dsimp only [discreteTwoMetric]
    split_ifs <;> norm_num
  · refine ⟨a + b + 1, ?_⟩
    dsimp only [discreteTwoMetric]
    split_ifs with h
    · exfalso
      omega
    · exact one_ne_zero
  · simp [discreteTwoMetric, h]
  · simp only [discreteTwoMetric_apply]
    constructor <;> split_ifs <;> simp_all [eq_comm]
  · dsimp only [discreteTwoMetric]
    by_cases h1 : a = b ∨ b = c ∨ a = c
    · simp only [h1, ↓reduceIte]
      split_ifs <;> norm_num
    · by_cases h2 : a = b ∨ b = d ∨ a = d <;>
        by_cases h3 : b = c ∨ c = d ∨ b = d <;>
        by_cases h4 : c = a ∨ a = d ∨ c = d <;>
        simp only [h1, h2, h3, h4, ↓reduceIte] <;>
        first
          | (norm_num; done)
          | (exfalso; omega)
  · dsimp only [discreteTwoMetric]
    split_ifs <;> norm_num

/-- Truncating any $2$-metric by a strictly positive constant $M > 0$ yields a bounded $2$-metric.
-/
theorem IsTwoMetric.isBoundedTwoMetric_min {σ : X → X → X → ℝ} (hσ : IsTwoMetric σ)
    {M : ℝ} (hM : 0 < M) :
    IsBoundedTwoMetric (fun a b c ↦ min (σ a b c) M) := by
  refine ⟨⟨fun a b c ↦ le_min (hσ.nonneg a b c) hM.le, fun a b hab ↦ ?_, fun a b c h ↦ ?_,
    fun a b c ↦ ?_, fun a b c d ↦ ?_⟩, ⟨M, fun a b c ↦ min_le_right _ _⟩⟩
  · obtain ⟨c, hc⟩ := hσ.exists_ne_zero hab
    have hpos : 0 < σ a b c := lt_of_le_of_ne (hσ.nonneg a b c) (Ne.symm hc)
    exact ⟨c, ne_of_gt (lt_min hpos hM)⟩
  · dsimp only
    rw [hσ.eq_zero_of_eq h, min_eq_left hM.le]
  · dsimp only
    exact ⟨by rw [hσ.swap_right a b c], by rw [hσ.swap_left a b c]⟩
  · dsimp only
    have htet := hσ.tetrahedron a b c d
    have h1 := hσ.nonneg a b d
    have h2 := hσ.nonneg b c d
    have h3 := hσ.nonneg c a d
    rcases le_or_gt M (σ a b d) with hm1 | hm1
    · have : min (σ a b c) M ≤ M := min_le_right _ _
      have : min (σ a b d) M = M := min_eq_right hm1
      have : 0 ≤ min (σ b c d) M := le_min h2 hM.le
      have : 0 ≤ min (σ c a d) M := le_min h3 hM.le
      linarith
    · rcases le_or_gt M (σ b c d) with hm2 | hm2
      · have : min (σ a b c) M ≤ M := min_le_right _ _
        have : 0 ≤ min (σ a b d) M := le_min h1 hM.le
        have : min (σ b c d) M = M := min_eq_right hm2
        have : 0 ≤ min (σ c a d) M := le_min h3 hM.le
        linarith
      · rcases le_or_gt M (σ c a d) with hm3 | hm3
        · have : min (σ a b c) M ≤ M := min_le_right _ _
          have : 0 ≤ min (σ a b d) M := le_min h1 hM.le
          have : 0 ≤ min (σ b c d) M := le_min h2 hM.le
          have : min (σ c a d) M = M := min_eq_right hm3
          linarith
        · have : min (σ a b c) M ≤ σ a b c := min_le_left _ _
          rw [min_eq_left hm1.le, min_eq_left hm2.le, min_eq_left hm3.le]
          linarith

/-- Canonical planar triangle-area $2$-metric on $\mathbb{R} \times \mathbb{R}$, given by
$\sigma_{\mathrm{area}}(a, b, c) = \frac{1}{2}|(b_1 - a_1)(c_2 - a_2) - (b_2 - a_2)(c_1 - a_1)|$.
It vanishes on all collinear triples, including pairwise distinct collinear triples. -/
@[expose]
noncomputable def euclideanAreaTwoMetric (a b c : ℝ × ℝ) : ℝ :=
  |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2

/-- Definitional unfolding of `PaperLib.FMetric.euclideanAreaTwoMetric`. -/
lemma euclideanAreaTwoMetric_def (a b c : ℝ × ℝ) :
    euclideanAreaTwoMetric a b c =
      |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2 := rfl

/-- Pointwise evaluation of `PaperLib.FMetric.euclideanAreaTwoMetric`. -/
@[simp, grind =]
lemma euclideanAreaTwoMetric_apply (a b c : ℝ × ℝ) :
    euclideanAreaTwoMetric a b c =
      |(b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)| / 2 := rfl

/-- The Euclidean planar triangle-area function `PaperLib.FMetric.euclideanAreaTwoMetric` is a
Gähler $2$-metric on $\mathbb{R} \times \mathbb{R}$. -/
theorem isTwoMetric_euclideanAreaTwoMetric : IsTwoMetric euclideanAreaTwoMetric := by
  refine ⟨fun a b c ↦ by dsimp only [euclideanAreaTwoMetric]; positivity,
    fun a b hab ↦ ?_, fun a b c h ↦ ?_, fun a b c ↦ ?_, fun a b c d ↦ ?_⟩
  · refine ⟨(a.1 - (b.2 - a.2), a.2 + (b.1 - a.1)), ?_⟩
    dsimp only [euclideanAreaTwoMetric]
    have hne : b.1 - a.1 ≠ 0 ∨ b.2 - a.2 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hab (Prod.ext (by linarith) (by linarith))
    have hpos : 0 < (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by
      rcases hne with h1 | h2 <;> positivity
    have hdet :
        (b.1 - a.1) * (a.2 + (b.1 - a.1) - a.2) - (b.2 - a.2) * (a.1 - (b.2 - a.2) - a.1) =
          (b.1 - a.1) ^ 2 + (b.2 - a.2) ^ 2 := by ring
    rw [hdet, abs_of_pos hpos]
    positivity
  · dsimp only [euclideanAreaTwoMetric]
    rcases h with rfl | rfl | rfl
    · simp
    · have : (b.1 - a.1) * (b.2 - a.2) - (b.2 - a.2) * (b.1 - a.1) = 0 := by ring
      simp [this]
    · simp
  · dsimp only [euclideanAreaTwoMetric]
    constructor
    · congr 1
      rw [← abs_neg]
      congr 1
      ring
    · congr 1
      rw [← abs_neg]
      congr 1
      ring
  · dsimp only [euclideanAreaTwoMetric]
    have hdet :
        (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1) =
          ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) +
            ((c.1 - b.1) * (d.2 - b.2) - (c.2 - b.2) * (d.1 - b.1)) +
            ((a.1 - c.1) * (d.2 - c.2) - (a.2 - c.2) * (d.1 - c.1)) := by ring
    rw [hdet]
    have h1 := abs_add_le
      (((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1)) +
        ((c.1 - b.1) * (d.2 - b.2) - (c.2 - b.2) * (d.1 - b.1)))
      ((a.1 - c.1) * (d.2 - c.2) - (a.2 - c.2) * (d.1 - c.1))
    have h2 := abs_add_le
      ((b.1 - a.1) * (d.2 - a.2) - (b.2 - a.2) * (d.1 - a.1))
      ((c.1 - b.1) * (d.2 - b.2) - (c.2 - b.2) * (d.1 - b.1))
    linarith

/-- There exists a bounded $2$-metric on $\mathbb{R} \times \mathbb{R}$ (namely the truncated
Euclidean triangle-area $2$-metric $\min(\sigma_{\mathrm{area}}, 1)$) that vanishes on a triple of
pairwise distinct collinear points. -/
theorem exists_isBoundedTwoMetric_vanishing_distinct :
    ∃ (σ : (ℝ × ℝ) → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (a b c : ℝ × ℝ),
      IsBoundedTwoMetric σ ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ σ a b c = 0 := by
  refine ⟨fun x y z ↦ min (euclideanAreaTwoMetric x y z) 1, (0, 0), (1, 0), (2, 0),
    isTwoMetric_euclideanAreaTwoMetric.isBoundedTwoMetric_min zero_lt_one,
    by simp, by simp, by simp, ?_⟩
  simp [euclideanAreaTwoMetric]

/-- On any metric space $X$, `dist` is an $\mathcal{F}$-metric with witness
$(t \mapsto \ln t, 0)$. -/
theorem isFMetricWith_dist [MetricSpace X] :
    IsFMetricWith logControl 0 (dist : X → X → ℝ) := by
  have h := isFMetricWith_log_of_isMetricType (PaperLib.Metric.isMetricType_dist (X := X)) le_rfl
  rwa [logControl_apply, Real.log_one] at h

/-- On any metric space $X$, `dist` is an $\mathcal{F}$-metric. -/
theorem isFMetric_dist [MetricSpace X] :
    IsFMetric (dist : X → X → ℝ) :=
  isFMetricWith_dist.isFMetric

end TwoMetricAndBridges

/-! ### Characterization via $\mathcal{F}$-Metric Boundedness -/

section FMetricBounded

variable {X : Type*}

/-- A pair $(X, D)$ is *$\mathcal{F}$-metric bounded* with respect to $(f, \alpha)$ if there
exists a metric `m : MetricSpace X` such that $f(d_m(x, y)) \le f(D(x, y)) \le
f(d_m(x, y)) + \alpha$ whenever $D(x, y) > 0$. -/
@[expose]
def IsFMetricBounded {X : Type*} (f : ℝ → ℝ) (α : ℝ) (D : X → X → ℝ) : Prop :=
  ∃ m : MetricSpace X, ∀ x y : X, 0 < D x y →
    f (@dist X m.toPseudoMetricSpace.toDist x y) ≤ f (D x y) ∧
      f (D x y) ≤ f (@dist X m.toPseudoMetricSpace.toDist x y) + α

/-- Definitional unfolding of `PaperLib.FMetric.IsFMetricBounded`. -/
lemma isFMetricBounded_def (f : ℝ → ℝ) (α : ℝ) (D : X → X → ℝ) :
    IsFMetricBounded f α D =
      (∃ m : MetricSpace X, ∀ x y : X, 0 < D x y →
        f (@dist X m.toPseudoMetricSpace.toDist x y) ≤ f (D x y) ∧
          f (D x y) ≤ f (@dist X m.toPseudoMetricSpace.toDist x y) + α) := rfl

/-- Unfolding characterization of `PaperLib.FMetric.IsFMetricBounded`. -/
@[grind =]
lemma isFMetricBounded_iff {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    IsFMetricBounded f α D ↔
      ∃ m : MetricSpace X, ∀ x y : X, 0 < D x y →
        f (@dist X m.toPseudoMetricSpace.toDist x y) ≤ f (D x y) ∧
          f (D x y) ≤ f (@dist X m.toPseudoMetricSpace.toDist x y) + α := Iff.rfl

/-- Equivalence between `PaperLib.FMetric.IsFMetricBounded` and existence of a
`PaperLib.Metric.IsMetricType 1` distance function satisfying the same two-sided $f$-comparison,
constructed via `Metric.symmetrizeMetricSpace`. -/
theorem isFMetricBounded_iff_exists_dist {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ} :
    IsFMetricBounded f α D ↔
      ∃ d : X → X → ℝ, PaperLib.Metric.IsMetricType 1 d ∧
        ∀ x y, 0 < D x y → f (d x y) ≤ f (D x y) ∧ f (D x y) ≤ f (d x y) + α := by
  rw [isFMetricBounded_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ⟨@dist X m.toPseudoMetricSpace.toDist,
    @PaperLib.Metric.isMetricType_dist X m, hm⟩, fun ⟨d, hd, hbound⟩ ↦ ?_⟩
  have hweak : Metric.IsWeakMetric d :=
    (PaperLib.Metric.isMetricType_one_iff_isMetricDist.mp hd).isWeakMetric
  refine ⟨Metric.symmetrizeMetricSpace hweak, fun x y hxy ↦ ?_⟩
  have hdist :
      @dist X (Metric.symmetrizeMetricSpace hweak).toPseudoMetricSpace.toDist x y = d x y := by
    rw [Metric.dist_symmetrizeMetricSpace, Metric.symmetrizeDist_apply, hd.symm y x, max_self]
  simpa only [hdist] using hbound x y hxy

private lemma bddBelow_range_chainSum_of_nonneg {D : X → X → ℝ}
    (hnonneg : ∀ a b : X, 0 ≤ D a b) (x y : X) :
    BddBelow (Set.range fun zs : List X ↦ PaperLib.QuasiUniformity.chainSum D x zs y) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨zs, rfl⟩
  exact PaperLib.QuasiUniformity.chainSum_nonneg hnonneg x zs y

private lemma chainInfDist_nonneg_of_isFMetricWith {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) (x y : X) :
    0 ≤ PaperLib.QuasiUniformity.chainInfDist D x y := by
  rw [PaperLib.QuasiUniformity.chainInfDist_def]
  exact le_csInf (Set.range_nonempty _) fun _ ⟨zs, hEq⟩ ↦
    hEq ▸ PaperLib.QuasiUniformity.chainSum_nonneg hD.nonneg x zs y

private lemma chainInfDist_le_of_isFMetricWith {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) (x y : X) :
    PaperLib.QuasiUniformity.chainInfDist D x y ≤ D x y := by
  rw [PaperLib.QuasiUniformity.chainInfDist_def]
  exact csInf_le (bddBelow_range_chainSum_of_nonneg hD.nonneg x y)
    ⟨[], PaperLib.QuasiUniformity.chainSum_nil D x y⟩

private lemma chainInfDist_triangle_of_isFMetricWith {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) (x y z : X) :
    PaperLib.QuasiUniformity.chainInfDist D x z ≤
      PaperLib.QuasiUniformity.chainInfDist D x y +
        PaperLib.QuasiUniformity.chainInfDist D y z := by
  have hbdd := bddBelow_range_chainSum_of_nonneg hD.nonneg
  have hstep : ∀ zs₁ zs₂ : List X,
      PaperLib.QuasiUniformity.chainInfDist D x z ≤
        PaperLib.QuasiUniformity.chainSum D x zs₁ y + PaperLib.QuasiUniformity.chainSum D y zs₂ z :=
    fun zs₁ zs₂ ↦ by
      rw [PaperLib.QuasiUniformity.chainInfDist_def, ← PaperLib.QuasiUniformity.chainSum_append]
      exact csInf_le (hbdd x z) ⟨zs₁ ++ y :: zs₂, rfl⟩
  have h1 : ∀ zs₁ : List X,
      PaperLib.QuasiUniformity.chainInfDist D x z - PaperLib.QuasiUniformity.chainSum D x zs₁ y ≤
        PaperLib.QuasiUniformity.chainInfDist D y z := fun zs₁ ↦ by
    rw [PaperLib.QuasiUniformity.chainInfDist_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨zs₂, rfl⟩
    dsimp only
    rw [← PaperLib.QuasiUniformity.chainInfDist_def]
    linarith [hstep zs₁ zs₂]
  have h2 :
      PaperLib.QuasiUniformity.chainInfDist D x z - PaperLib.QuasiUniformity.chainInfDist D y z ≤
        PaperLib.QuasiUniformity.chainInfDist D x y := by
    rw [PaperLib.QuasiUniformity.chainInfDist_def]
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨zs₁, rfl⟩
    dsimp only
    rw [← PaperLib.QuasiUniformity.chainInfDist_def]
    linarith [h1 zs₁]
  linarith

private lemma chainInfDist_pos_of_pos {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hD : IsFMetricWith f α D) {x y : X} (hxy : 0 < D x y) :
    0 < PaperLib.QuasiUniformity.chainInfDist D x y := by
  by_contra hle
  push Not at hle
  obtain ⟨δ, hδ, hlt⟩ := hD.isControlFunction.exists_delta_lt (α := α) hxy
  have hlt_inf : PaperLib.QuasiUniformity.chainInfDist D x y < δ := by linarith
  rw [PaperLib.QuasiUniformity.chainInfDist_def] at hlt_inf
  obtain ⟨_, ⟨zs, rfl⟩, hzs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt_inf
  dsimp only at hzs
  have hpos : 0 < PaperLib.QuasiUniformity.chainSum D x zs y :=
    chainSum_pos_of_pos hD.nonneg (fun _ _ ↦ hD.eq_zero_iff) zs hxy
  linarith [hlt hpos hzs, hD.chain_le x y zs hxy]

/-- Any witnessed $\mathcal{F}$-metric whose control function $f$ is right-continuous on
$(0, +\infty)$ is $\mathcal{F}$-metric bounded with respect to $(f, \alpha)$, witnessed by the
chain-infimal envelope `PaperLib.QuasiUniformity.chainInfDist D`. -/
theorem IsFMetricWith.isFMetricBounded_of_continuousWithinAt {f : ℝ → ℝ} {α : ℝ}
    {D : X → X → ℝ} (hD : IsFMetricWith f α D)
    (hf_rc : ∀ t > 0, ContinuousWithinAt f (Ici t) t) :
    IsFMetricBounded f α D := by
  rw [isFMetricBounded_iff_exists_dist]
  refine ⟨PaperLib.QuasiUniformity.chainInfDist D, ?_, fun x y hxy ↦ ?_⟩
  · rw [PaperLib.Metric.isMetricType_iff_axioms]
    refine ⟨zero_lt_one, chainInfDist_nonneg_of_isFMetricWith hD,
      fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
      PaperLib.QuasiUniformity.chainInfDist_symm hD.symm, fun x y zs ↦ ?_⟩
    · by_contra hne
      linarith [chainInfDist_pos_of_pos hD (hD.pos_of_ne hne)]
    · subst hxy
      exact le_antisymm ((chainInfDist_le_of_isFMetricWith hD x x).trans_eq (hD.self x))
        (chainInfDist_nonneg_of_isFMetricWith hD x x)
    · rw [one_mul]
      induction zs generalizing x with
      | nil => rw [PaperLib.QuasiUniformity.chainSum_nil]
      | cons z zs ih =>
        rw [PaperLib.QuasiUniformity.chainSum_cons]
        exact (chainInfDist_triangle_of_isFMetricWith hD x z y).trans (add_le_add le_rfl (ih z))
  · set d := PaperLib.QuasiUniformity.chainInfDist D x y
    have hd_pos : 0 < d := chainInfDist_pos_of_pos hD hxy
    have hd_le : d ≤ D x y := chainInfDist_le_of_isFMetricWith hD x y
    refine ⟨hD.isControlFunction.le_of_le hd_pos hd_le, ?_⟩
    have hseq : ∀ n : ℕ, ∃ zs : List X,
        d ≤ PaperLib.QuasiUniformity.chainSum D x zs y ∧
          PaperLib.QuasiUniformity.chainSum D x zs y < d + 1 / ((n : ℝ) + 1) := by
      intro n
      have hlt : PaperLib.QuasiUniformity.chainInfDist D x y < d + 1 / ((n : ℝ) + 1) := by
        change d < d + 1 / ((n : ℝ) + 1)
        linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      rw [PaperLib.QuasiUniformity.chainInfDist_def] at hlt
      obtain ⟨_, ⟨zs, rfl⟩, hzs⟩ := exists_lt_of_csInf_lt (Set.range_nonempty _) hlt
      refine ⟨zs, ?_, hzs⟩
      change PaperLib.QuasiUniformity.chainInfDist D x y ≤
        PaperLib.QuasiUniformity.chainSum D x zs y
      rw [PaperLib.QuasiUniformity.chainInfDist_def]
      exact csInf_le (bddBelow_range_chainSum_of_nonneg hD.nonneg x y) ⟨zs, rfl⟩
    choose zs hzs_ge hzs_lt using hseq
    let u : ℕ → ℝ := fun n ↦ PaperLib.QuasiUniformity.chainSum D x (zs n) y
    have hrec : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (nhds d) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hu_lim : Tendsto u atTop (nhds d) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrec
        hzs_ge (fun n ↦ (hzs_lt n).le)
    have hu_within : Tendsto u atTop (nhdsWithin d (Ici d)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hu_lim, Eventually.of_forall hzs_ge⟩
    have hfu : Tendsto (fun n ↦ f (u n) + α) atTop (nhds (f d + α)) :=
      ((hf_rc d hd_pos).tendsto.comp hu_within).add tendsto_const_nhds
    exact ge_of_tendsto hfu (Eventually.of_forall fun n ↦ hD.chain_le x y (zs n) hxy)

/-- Conversely, if $f$ is a strictly increasing control function on $(0, +\infty)$, $\alpha \ge 0$,
and $(X, D)$ satisfies nonnegativity, point separation, symmetry, and $\mathcal{F}$-metric
boundedness with respect to $(f, \alpha)$, then $D$ is an $\mathcal{F}$-metric with witness
$(f, \alpha)$. -/
theorem isFMetricWith_of_isFMetricBounded_of_strictMonoOn {f : ℝ → ℝ} {α : ℝ}
    {D : X → X → ℝ} (hf : IsControlFunction f) (hf_strict : StrictMonoOn f (Ioi 0))
    (hα : 0 ≤ α) (hnonneg : ∀ x y, 0 ≤ D x y) (hzero : ∀ x y, D x y = 0 ↔ x = y)
    (hsymm : ∀ x y, D x y = D y x) (hbdd : IsFMetricBounded f α D) :
    IsFMetricWith f α D := by
  obtain ⟨d, hd, hbound⟩ := isFMetricBounded_iff_exists_dist.mp hbdd
  have hd_le_D : ∀ u v : X, d u v ≤ D u v := by
    intro u v
    by_cases huv : u = v
    · subst huv
      rw [hd.self u]
      exact hnonneg u u
    · have hd_pos : 0 < d u v := hd.pos_of_ne huv
      have hD_pos : 0 < D u v :=
        lt_of_le_of_ne (hnonneg u v) (Ne.symm (mt (hzero u v).mp huv))
      by_contra hlt
      push Not at hlt
      exact (hf_strict hD_pos hd_pos hlt).not_ge (hbound u v hD_pos).1
  refine ⟨hf, hα, hnonneg, hzero, hsymm, fun x y zs hxy ↦ ?_⟩
  have hne : x ≠ y := fun h ↦ by subst h; linarith [(hzero x x).mpr rfl]
  have hd_pos : 0 < d x y := hd.pos_of_ne hne
  have hchain_d : d x y ≤ PaperLib.QuasiUniformity.chainSum d x zs y := by
    simpa only [one_mul] using hd.chain_le x y zs
  have hchain_D :
      PaperLib.QuasiUniformity.chainSum d x zs y ≤ PaperLib.QuasiUniformity.chainSum D x zs y :=
    PaperLib.QuasiUniformity.chainSum_le_of_le hd_le_D x zs y
  have hf_le : f (d x y) ≤ f (PaperLib.QuasiUniformity.chainSum D x zs y) :=
    hf.le_of_le hd_pos (hchain_d.trans hchain_D)
  linarith [(hbound x y hxy).2]

/-- Equivalence between `PaperLib.FMetric.IsFMetricWith` and `PaperLib.FMetric.IsFMetricBounded`
when the control function $f$ is both strictly increasing and right-continuous on $(0, +\infty)$. -/
theorem isFMetricWith_iff_isFMetricBounded {f : ℝ → ℝ} {α : ℝ} {D : X → X → ℝ}
    (hf : IsControlFunction f) (hf_strict : StrictMonoOn f (Ioi 0))
    (hf_rc : ∀ t > 0, ContinuousWithinAt f (Ici t) t) (hα : 0 ≤ α)
    (hnonneg : ∀ x y, 0 ≤ D x y) (hzero : ∀ x y, D x y = 0 ↔ x = y)
    (hsymm : ∀ x y, D x y = D y x) :
    IsFMetricWith f α D ↔ IsFMetricBounded f α D :=
  ⟨fun hD ↦ hD.isFMetricBounded_of_continuousWithinAt hf_rc,
    isFMetricWith_of_isFMetricBounded_of_strictMonoOn hf hf_strict hα hnonneg hzero hsymm⟩

private noncomputable def flatIntervalControl (t : ℝ) : ℝ :=
  min (1 - 1 / (2 * t)) 0 + max (t - 5 / 4) 0

private noncomputable def threePointFlatPremetric (x y : Fin 3) : ℝ :=
  match x.1, y.1 with
  | 0, 1 => 1 / 2
  | 1, 0 => 1 / 2
  | 1, 2 => 1 / 2
  | 2, 1 => 1 / 2
  | 0, 2 => 3 / 2
  | 2, 0 => 3 / 2
  | _, _ => 0

private noncomputable def threePointFlatMetricDist (x y : Fin 3) : ℝ :=
  match x.1, y.1 with
  | 0, 1 => 3 / 4
  | 1, 0 => 3 / 4
  | 1, 2 => 3 / 4
  | 2, 1 => 3 / 4
  | 0, 2 => 3 / 2
  | 2, 0 => 3 / 2
  | _, _ => 0

private lemma threePointFlatMetricDist_triangle (x y z : Fin 3) :
    threePointFlatMetricDist x z ≤
      threePointFlatMetricDist x y + threePointFlatMetricDist y z := by
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    dsimp only [threePointFlatMetricDist] <;> norm_num

/-- Sharpness counterexample on `Fin 3`: strict monotonicity of $f$ on $(0, +\infty)$ is essential
in `PaperLib.FMetric.isFMetricWith_of_isFMetricBounded_of_strictMonoOn`, even for continuous
control functions and $\alpha = 0$. -/
theorem exists_isFMetricBounded_not_isFMetricWith :
    ∃ (f : ℝ → ℝ) (D : Fin 3 → Fin 3 → ℝ),
      IsControlFunction f ∧
      ContinuousOn f (Ioi 0) ∧
      (∀ x y, 0 ≤ D x y) ∧
      (∀ x y, D x y = 0 ↔ x = y) ∧
      (∀ x y, D x y = D y x) ∧
      IsFMetricBounded f 0 D ∧
      ¬ IsFMetricWith f 0 D := by
  have hf_mono : MonotoneOn flatIntervalControl (Ioi 0) := by
    intro a ha b _ hab
    have h1 : 1 - 1 / (2 * a) ≤ 1 - 1 / (2 * b) := by
      have hdiv : 1 / (2 * b) ≤ 1 / (2 * a) :=
        one_div_le_one_div_of_le (mul_pos two_pos ha) (by linarith)
      linarith
    exact add_le_add (min_le_min_right 0 h1) (max_le_max_right 0 (by linarith))
  have hf_bot : Tendsto flatIntervalControl (nhdsWithin 0 (Ioi 0)) atBot := by
    rw [tendsto_atBot]
    intro C
    have hCpos : (0 : ℝ) < |C| + 2 := add_pos_of_nonneg_of_pos (abs_nonneg C) (by norm_num)
    have h2C : (0 : ℝ) < 2 * (|C| + 2) := mul_pos (by norm_num) hCpos
    let δ : ℝ := min 1 (1 / (2 * (|C| + 2)))
    have hδ : 0 < δ := lt_min zero_lt_one (one_div_pos.mpr h2C)
    have hmem : Ioo (0 : ℝ) δ ∈ nhdsWithin (0 : ℝ) (Ioi 0) := by
      rw [← Ioi_inter_Iio]
      exact inter_mem_nhdsWithin (Ioi 0) (Iio_mem_nhds hδ)
    refine Filter.mem_of_superset hmem fun t ⟨ht0, htδ⟩ ↦ ?_
    have ht1 : t < 1 := lt_of_lt_of_le htδ (min_le_left _ _)
    have ht2 : t < 1 / (2 * (|C| + 2)) := lt_of_lt_of_le htδ (min_le_right _ _)
    have hmax : max (t - 5 / 4) 0 = 0 := max_eq_right (by linarith)
    have hmul : 2 * t * (|C| + 2) < 1 := by
      have h := (lt_div_iff₀ h2C).mp ht2
      linarith
    have h2t : (0 : ℝ) < 2 * t := by positivity
    have hrecip : |C| + 2 < 1 / (2 * t) := (lt_div_iff₀ h2t).mpr (by linarith)
    have hC : -C ≤ |C| := neg_le_abs C
    have hmin : min (1 - 1 / (2 * t)) 0 ≤ 1 - 1 / (2 * t) := min_le_left _ _
    change flatIntervalControl t ≤ C
    dsimp only [flatIntervalControl]
    linarith
  have hf_ctrl : IsControlFunction flatIntervalControl :=
    isControlFunction_iff_tendsto_nhdsWithin.mpr ⟨hf_mono, hf_bot⟩
  have hf_cont : ContinuousOn flatIntervalControl (Ioi 0) := by
    have h1 : ContinuousOn (fun t : ℝ ↦ 1 - 1 / (2 * t)) (Ioi 0) :=
      continuousOn_const.sub
        (continuousOn_const.div (continuousOn_const.mul continuousOn_id)
          fun t ht ↦ mul_ne_zero two_ne_zero (ne_of_gt ht))
    exact (continuous_min.comp_continuousOn (h1.prodMk continuousOn_const)).add
      (continuous_max.comp_continuousOn
        ((continuousOn_id.sub continuousOn_const).prodMk continuousOn_const))
  let m : MetricSpace (Fin 3) :=
    { dist := threePointFlatMetricDist
      dist_self := fun x ↦ by fin_cases x <;> rfl
      dist_comm := fun x y ↦ by fin_cases x <;> fin_cases y <;> rfl
      dist_triangle := threePointFlatMetricDist_triangle
      eq_of_dist_eq_zero := fun {x y} h ↦ by
        fin_cases x <;> fin_cases y <;>
          dsimp only [threePointFlatMetricDist] at h <;> norm_num at h <;> rfl }
  have hbdd : IsFMetricBounded flatIntervalControl 0 threePointFlatPremetric := by
    refine ⟨m, fun x y hxy ↦ ?_⟩
    change flatIntervalControl (threePointFlatMetricDist x y) ≤
        flatIntervalControl (threePointFlatPremetric x y) ∧
      flatIntervalControl (threePointFlatPremetric x y) ≤
        flatIntervalControl (threePointFlatMetricDist x y) + 0
    fin_cases x <;> fin_cases y <;>
      dsimp only [threePointFlatPremetric, threePointFlatMetricDist, flatIntervalControl] at hxy ⊢
    · exact False.elim (lt_irrefl 0 hxy)
    · norm_num
    · norm_num
    · norm_num
    · exact False.elim (lt_irrefl 0 hxy)
    · norm_num
    · norm_num
    · norm_num
    · exact False.elim (lt_irrefl 0 hxy)
  have hnot : ¬ IsFMetricWith flatIntervalControl 0 threePointFlatPremetric := by
    intro h
    have hchain := h.chain_le 0 2 [1] (by dsimp only [threePointFlatPremetric]; norm_num)
    rw [PaperLib.QuasiUniformity.chainSum_singleton] at hchain
    dsimp only [threePointFlatPremetric, flatIntervalControl] at hchain
    norm_num at hchain
  refine ⟨flatIntervalControl, threePointFlatPremetric, hf_ctrl, hf_cont,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> dsimp only [threePointFlatPremetric] <;> norm_num,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> dsimp only [threePointFlatPremetric] <;> norm_num,
    fun x y ↦ by fin_cases x <;> fin_cases y <;> rfl, hbdd, hnot⟩

end FMetricBounded

end PaperLib.FMetric
