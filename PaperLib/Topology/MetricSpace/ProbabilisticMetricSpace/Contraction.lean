module

public import PaperLib.Topology.MetricSpace.ProbabilisticMetricSpace.Defs
public import PaperLib.Topology.FixedPoint.ClassicalContraction
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Contraction Fixed-Point Theorems in Menger Probabilistic Metric Spaces

This module develops probabilistic contraction mappings and fixed-point theorems in Menger
probabilistic metric spaces:

1. **Probabilistic contraction predicates**:
   `PaperLib.ProbabilisticMetric.IsProbBanachContraction`,
   `PaperLib.ProbabilisticMetric.IsProbKannanContraction`,
   `PaperLib.ProbabilisticMetric.IsProbChatterjeaContraction`,
   `PaperLib.ProbabilisticMetric.IsProbZamfirescuContraction`, and
   `PaperLib.ProbabilisticMetric.IsProbCiricQuasiContraction`, together with hierarchy bridges into
   probabilistic Ćirić quasi-contractions.
2. **Kannan fixed-point theorem for continuous $t$-norms**:
   `PaperLib.ProbabilisticMetric.IsProbKannanContraction.existsUnique_fixedPt`,
   `PaperLib.ProbabilisticMetric.IsProbKannanContraction.fixedPoint`,
   `PaperLib.ProbabilisticMetric.IsProbKannanContraction.isFixedPt_fixedPoint`, and
   `PaperLib.ProbabilisticMetric.IsProbKannanContraction.tauConvergesTo_iterate`, valid on every
   nonempty complete Menger space with an arbitrary continuous $t$-norm.
3. **Hadžić–Ćirić fixed-point theorem for $H$-type $t$-norms**:
   `PaperLib.ProbabilisticMetric.IsProbCiricQuasiContraction.existsUnique_fixedPt` and its
   specializations to probabilistic Chatterjea, Zamfirescu, and Banach contractions under continuous
   Hadžić $H$-type $t$-norms.
4. **Metric and $L^p$ Menger space models**: discontinuous Kannan witness on
   `(ℝ, metricDistFun, tNormMin)` (not a probabilistic Banach contraction), the $L^p$ Menger
   space `PaperLib.ProbabilisticMetric.lpDistFun` over any probability space with respect to the
   Łukasiewicz $t$-norm `tNormLukasiewicz`, and fixed-point bridge theorems for bundled
   `PaperLib.ProbabilisticMetricSpace` structures.

## Main declarations

- `PaperLib.ProbabilisticMetric.IsProbBanachContraction`,
  `PaperLib.ProbabilisticMetric.IsProbKannanContraction`,
  `PaperLib.ProbabilisticMetric.IsProbChatterjeaContraction`,
  `PaperLib.ProbabilisticMetric.IsProbZamfirescuContraction`,
  `PaperLib.ProbabilisticMetric.IsProbCiricQuasiContraction`.
- `PaperLib.ProbabilisticMetric.IsProbKannanContraction.existsUnique_fixedPt`,
  `PaperLib.ProbabilisticMetric.IsProbKannanContraction.fixedPoint`,
  `PaperLib.ProbabilisticMetric.IsProbKannanContraction.tauConvergesTo_iterate`,
  `IsProbKannanContraction.existsUnique_fixedPt_of_probabilisticMetricSpace`.
- `PaperLib.ProbabilisticMetric.IsProbCiricQuasiContraction.existsUnique_fixedPt`,
  `IsProbCiricQuasiContraction.existsUnique_fixedPt_of_probabilisticMetricSpace`,
  `PaperLib.ProbabilisticMetric.IsProbChatterjeaContraction.existsUnique_fixedPt`,
  `PaperLib.ProbabilisticMetric.IsProbZamfirescuContraction.existsUnique_fixedPt`,
  `PaperLib.ProbabilisticMetric.IsProbBanachContraction.existsUnique_fixedPt`.
- `PaperLib.ProbabilisticMetric.isProbKannanContraction_kannanDiscontinuousMap`,
  `PaperLib.ProbabilisticMetric.lpDistFun`,
  `PaperLib.ProbabilisticMetric.isMengerSpace_lpDistFun_lukasiewicz`.

## References

- R. Kannan, *Some results on fixed points*, Bull. Calcutta Math. Soc. 60 (1968), 71–76.
- V. M. Sehgal and A. T. Bharucha-Reid, *Fixed points of contraction mappings on probabilistic
  metric spaces*, Math. Systems Theory 6 (1972), 97–102, DOI: 10.1007/BF01706080.
- B. Schweizer and A. Sklar, *Probabilistic Metric Spaces*, North-Holland, New York, 1983,
  ISBN 978-0-486-44514-4.
- O. Hadžić and E. Pap, *Fixed Point Theory in Probabilistic Metric Spaces*, Springer
  Netherlands, 2001, DOI: 10.1007/978-94-017-1560-7, ISBN 978-94-017-1560-7.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace PaperLib.ProbabilisticMetric

/-! ### Probabilistic Contraction Predicates -/

section ContractionDefs

/-- A mapping $f : X \to X$ is a *probabilistic Banach contraction* with parameter
$\alpha \in (0, 1)$ if $F_{f(x), f(y)}(t) \ge F_{x,y}(t / \alpha)$ for all $x, y \in X$ and
$t > 0$. -/
@[expose] def IsProbBanachContraction {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    Prop :=
  0 < α ∧ α < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → F x y (t / α) ≤ F (f x) (f y) t

lemma isProbBanachContraction_def {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    IsProbBanachContraction F α f =
      (0 < α ∧ α < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → F x y (t / α) ≤ F (f x) (f y) t) := rfl

@[grind =]
lemma isProbBanachContraction_iff {X : Type*} {F : X → X → ℝ → ℝ} {α : ℝ} {f : X → X} :
    IsProbBanachContraction F α f ↔
      0 < α ∧ α < 1 ∧ ∀ x y : X, ∀ t : ℝ, 0 < t → F x y (t / α) ≤ F (f x) (f y) t := Iff.rfl

/-- A mapping $f : X \to X$ is a *probabilistic Kannan contraction* with parameter
$\alpha \in (0, 1/2)$ if
$F_{f(x), f(y)}(t) \ge \min\{F_{x, f(x)}(t / (2\alpha)), F_{y, f(y)}(t / (2\alpha))\}$ for all
$x, y \in X$ and $t > 0$. -/
@[expose] def IsProbKannanContraction {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    Prop :=
  0 < α ∧ α < 1 / 2 ∧
    ∀ x y : X, ∀ t : ℝ, 0 < t →
      min (F x (f x) (t / (2 * α))) (F y (f y) (t / (2 * α))) ≤ F (f x) (f y) t

lemma isProbKannanContraction_def {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    IsProbKannanContraction F α f =
      (0 < α ∧ α < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x (f x) (t / (2 * α))) (F y (f y) (t / (2 * α))) ≤ F (f x) (f y) t) := rfl

@[grind =]
lemma isProbKannanContraction_iff {X : Type*} {F : X → X → ℝ → ℝ} {α : ℝ} {f : X → X} :
    IsProbKannanContraction F α f ↔
      0 < α ∧ α < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x (f x) (t / (2 * α))) (F y (f y) (t / (2 * α))) ≤ F (f x) (f y) t := Iff.rfl

/-- A mapping $f : X \to X$ is a *probabilistic Chatterjea contraction* with parameter
$\alpha \in (0, 1/2)$ if
$F_{f(x), f(y)}(t) \ge \min\{F_{x, f(y)}(t / (2\alpha)), F_{y, f(x)}(t / (2\alpha))\}$ for all
$x, y \in X$ and $t > 0$. -/
@[expose] def IsProbChatterjeaContraction {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    Prop :=
  0 < α ∧ α < 1 / 2 ∧
    ∀ x y : X, ∀ t : ℝ, 0 < t →
      min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α))) ≤ F (f x) (f y) t

lemma isProbChatterjeaContraction_def {X : Type*} (F : X → X → ℝ → ℝ) (α : ℝ) (f : X → X) :
    IsProbChatterjeaContraction F α f =
      (0 < α ∧ α < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α))) ≤ F (f x) (f y) t) := rfl

@[grind =]
lemma isProbChatterjeaContraction_iff {X : Type*} {F : X → X → ℝ → ℝ} {α : ℝ} {f : X → X} :
    IsProbChatterjeaContraction F α f ↔
      0 < α ∧ α < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α))) ≤ F (f x) (f y) t := Iff.rfl

/-- A mapping $f : X \to X$ is a *probabilistic Zamfirescu contraction* with parameters
$\alpha \in (0, 1)$ and $\beta, \gamma \in (0, 1/2)$ if for all $x, y \in X$ and $t > 0$, at
least one of the Banach ($\alpha$), Kannan ($\beta$), or Chatterjea ($\gamma$) inequalities
holds. -/
@[expose] def IsProbZamfirescuContraction {X : Type*} (F : X → X → ℝ → ℝ) (α β γ : ℝ)
    (f : X → X) : Prop :=
  0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 / 2 ∧ 0 < γ ∧ γ < 1 / 2 ∧
    ∀ x y : X, ∀ t : ℝ, 0 < t →
      F x y (t / α) ≤ F (f x) (f y) t ∨
        min (F x (f x) (t / (2 * β))) (F y (f y) (t / (2 * β))) ≤ F (f x) (f y) t ∨
        min (F x (f y) (t / (2 * γ))) (F y (f x) (t / (2 * γ))) ≤ F (f x) (f y) t

lemma isProbZamfirescuContraction_def {X : Type*} (F : X → X → ℝ → ℝ) (α β γ : ℝ) (f : X → X) :
    IsProbZamfirescuContraction F α β γ f =
      (0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 / 2 ∧ 0 < γ ∧ γ < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          F x y (t / α) ≤ F (f x) (f y) t ∨
            min (F x (f x) (t / (2 * β))) (F y (f y) (t / (2 * β))) ≤ F (f x) (f y) t ∨
            min (F x (f y) (t / (2 * γ))) (F y (f x) (t / (2 * γ))) ≤ F (f x) (f y) t) := rfl

@[grind =]
lemma isProbZamfirescuContraction_iff {X : Type*} {F : X → X → ℝ → ℝ} {α β γ : ℝ} {f : X → X} :
    IsProbZamfirescuContraction F α β γ f ↔
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 / 2 ∧ 0 < γ ∧ γ < 1 / 2 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          F x y (t / α) ≤ F (f x) (f y) t ∨
            min (F x (f x) (t / (2 * β))) (F y (f y) (t / (2 * β))) ≤ F (f x) (f y) t ∨
            min (F x (f y) (t / (2 * γ))) (F y (f x) (t / (2 * γ))) ≤ F (f x) (f y) t :=
  Iff.rfl

/-- A mapping $f : X \to X$ is a *probabilistic Ćirić quasi-contraction* with parameter
$q \in (0, 1)$ if $F_{f(x), f(y)}(t)$ is bounded below by the minimum of the five orbital
quantities $F_{x,y}(t/q)$, $F_{x, f(x)}(t/q)$, $F_{y, f(y)}(t/q)$, $F_{x, f(y)}(t/q)$, and
$F_{y, f(x)}(t/q)$ for all $x, y \in X$ and $t > 0$. -/
@[expose] def IsProbCiricQuasiContraction {X : Type*} (F : X → X → ℝ → ℝ) (q : ℝ) (f : X → X) :
    Prop :=
  0 < q ∧ q < 1 ∧
    ∀ x y : X, ∀ t : ℝ, 0 < t →
      min (F x y (t / q))
        (min (F x (f x) (t / q))
          (min (F y (f y) (t / q))
            (min (F x (f y) (t / q)) (F y (f x) (t / q))))) ≤ F (f x) (f y) t

lemma isProbCiricQuasiContraction_def {X : Type*} (F : X → X → ℝ → ℝ) (q : ℝ) (f : X → X) :
    IsProbCiricQuasiContraction F q f =
      (0 < q ∧ q < 1 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x y (t / q))
            (min (F x (f x) (t / q))
              (min (F y (f y) (t / q))
                (min (F x (f y) (t / q)) (F y (f x) (t / q))))) ≤ F (f x) (f y) t) := rfl

@[grind =]
lemma isProbCiricQuasiContraction_iff {X : Type*} {F : X → X → ℝ → ℝ} {q : ℝ} {f : X → X} :
    IsProbCiricQuasiContraction F q f ↔
      0 < q ∧ q < 1 ∧
        ∀ x y : X, ∀ t : ℝ, 0 < t →
          min (F x y (t / q))
            (min (F x (f x) (t / q))
              (min (F y (f y) (t / q))
                (min (F x (f y) (t / q)) (F y (f x) (t / q))))) ≤ F (f x) (f y) t :=
  Iff.rfl

end ContractionDefs

/-! ### Kannan Fixed-Point Theorem for Continuous $t$-Norms -/

namespace IsProbKannanContraction

/-- Any two fixed points of a probabilistic Kannan contraction in a Menger space coincide. -/
theorem eq_of_isFixedPt {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f)
    {p q : X} (hp : Function.IsFixedPt f p) (hq : Function.IsFixedPt f q) : p = q := by
  refine (hF.eq_iff p q).mp fun t ht ↦ ?_
  have hpos : 0 < t / (2 * α) := div_pos ht (by linarith [hf.1])
  have hle := hf.2.2 p q t ht
  rw [hp.eq, hq.eq, hF.self p hpos, hF.self q hpos, min_self] at hle
  exact le_antisymm ((hF.isDistFun p q).le_one t) hle

private lemma step_le {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f)
    (x₀ : X) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    F (f^[n] x₀) (f^[n + 1] x₀) (t / (2 * α)) ≤ F (f^[n + 1] x₀) (f^[n + 2] x₀) t := by
  have hq0 : 0 < 2 * α := by linarith [hf.1]
  have hq1 : 2 * α < 1 := by linarith [hf.2.1]
  by_contra! hlt
  let M : ℝ := F (f^[n + 1] x₀) (f^[n + 2] x₀) t
  have hiter_le : ∀ k : ℕ, F (f^[n + 1] x₀) (f^[n + 2] x₀) (t / (2 * α) ^ k) ≤ M := fun k ↦ by
    induction k with
    | zero => simp [M]
    | succ m ih =>
      have hpos_m : 0 < t / (2 * α) ^ m := div_pos ht (pow_pos hq0 m)
      have hq_le : t / (2 * α) ≤ t / (2 * α) ^ (m + 1) := by
        refine div_le_div_of_nonneg_left ht.le (pow_pos hq0 (m + 1)) ?_
        calc
          (2 * α) ^ (m + 1) ≤ (2 * α) ^ 1 :=
            pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_succ (Nat.zero_le m))
          _ = 2 * α := pow_one (2 * α)
      have hfn_gt : M < F (f^[n] x₀) (f^[n + 1] x₀) (t / (2 * α) ^ (m + 1)) :=
        hlt.trans_le ((hF.isDistFun _ _).monotone hq_le)
      have hkan_m : min (F (f^[n] x₀) (f^[n + 1] x₀) (t / (2 * α) ^ (m + 1)))
          (F (f^[n + 1] x₀) (f^[n + 2] x₀) (t / (2 * α) ^ (m + 1))) ≤
          F (f^[n + 1] x₀) (f^[n + 2] x₀) (t / (2 * α) ^ m) := by
        have h := hf.2.2 (f^[n] x₀) (f^[n + 1] x₀) (t / (2 * α) ^ m) hpos_m
        simp only [← Function.iterate_succ_apply', div_div, ← pow_succ] at h
        exact h
      by_contra! hgt
      exact absurd (lt_min hfn_gt hgt |>.trans_le (hkan_m.trans ih)) (lt_irrefl M)
  have hM_lt1 : M < 1 := hlt.trans_le ((hF.isDistFun (f^[n] x₀) (f^[n + 1] x₀)).le_one _)
  have hlim : Tendsto (fun k : ℕ ↦ F (f^[n + 1] x₀) (f^[n + 2] x₀) (t / (2 * α) ^ k))
      atTop (𝓝 1) := by
    have hpow0 : Tendsto (fun k : ℕ ↦ (2 * α) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
    have hinv : Tendsto (fun k : ℕ ↦ t / (2 * α) ^ k) atTop atTop :=
      Tendsto.const_mul_atTop ht
        ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
          (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos hq0 k))).inv_tendsto_nhdsGT_zero)
    exact (hF.isDistFun _ _).tendsto_atTop.comp hinv
  have h1_le : 1 ≤ M := le_of_tendsto hlim (Eventually.of_forall hiter_le)
  linarith

private lemma iterate_succ_le {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f)
    (x₀ : X) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    F x₀ (f x₀) (t / (2 * α) ^ n) ≤ F (f^[n] x₀) (f^[n + 1] x₀) t := by
  have hq0 : 0 < 2 * α := by linarith [hf.1]
  induction n generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← div_div]
    exact (ih (div_pos ht hq0)).trans (step_le hF hf x₀ k ht)

/-- Along any Picard orbit of a probabilistic Kannan contraction, the successive step
distributions satisfy $F_{f^n(x_0), f^{n+1}(x_0)}(t) \to 1$ for every $t > 0$. -/
theorem iterate_succ_tendsto_one {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f)
    (x₀ : X) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ F (f^[n] x₀) (f^[n + 1] x₀) t) atTop (𝓝 1) := by
  have hq0 : 0 < 2 * α := by linarith [hf.1]
  have hq1 : 2 * α < 1 := by linarith [hf.2.1]
  have hpow0 : Tendsto (fun k : ℕ ↦ (2 * α) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hinv : Tendsto (fun k : ℕ ↦ t / (2 * α) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop ht
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
        (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos hq0 k))).inv_tendsto_nhdsGT_zero)
  have hlim : Tendsto (fun k : ℕ ↦ F x₀ (f x₀) (t / (2 * α) ^ k)) atTop (𝓝 1) :=
    (hF.isDistFun x₀ (f x₀)).tendsto_atTop.comp hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim tendsto_const_nhds
    (fun n ↦ iterate_succ_le hF hf x₀ n ht) (fun n ↦ (hF.isDistFun _ _).le_one t)

/-- Every Picard orbit of a probabilistic Kannan contraction in a Menger space is Cauchy (for any
$t$-norm $T$). -/
theorem isCauchySeq_iterate {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f)
    (x₀ : X) : IsCauchySeq F (fun n ↦ f^[n] x₀) := by
  have hq0 : 0 < 2 * α := by linarith [hf.1]
  have hq1 : 2 * α < 1 := by linarith [hf.2.1]
  intro ε hε
  have hpow0 : Tendsto (fun k : ℕ ↦ (2 * α) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hinv : Tendsto (fun k : ℕ ↦ ε / (2 * α) ^ k) atTop atTop :=
    Tendsto.const_mul_atTop hε
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
        (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos hq0 k))).inv_tendsto_nhdsGT_zero)
  have hlim : Tendsto (fun k : ℕ ↦ F x₀ (f x₀) (ε / (2 * α) ^ k)) atTop (𝓝 1) :=
    (hF.isDistFun x₀ (f x₀)).tendsto_atTop.comp hinv
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (1 - ε) (by linarith))
  refine ⟨N + 1, fun m hm n hn ↦ ?_⟩
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hm)
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
  have hm_ge : N ≤ m' := Nat.le_of_add_le_add_right hm
  have hn_ge : N ≤ n' := Nat.le_of_add_le_add_right hn
  have hε_div : 0 < ε / (2 * α) := div_pos hε hq0
  have hkan : min (F (f^[m'] x₀) (f^[m' + 1] x₀) (ε / (2 * α)))
      (F (f^[n'] x₀) (f^[n' + 1] x₀) (ε / (2 * α))) ≤
      F (f^[m' + 1] x₀) (f^[n' + 1] x₀) ε := by
    simpa only [Function.iterate_succ_apply'] using hf.2.2 (f^[m'] x₀) (f^[n'] x₀) ε hε
  have hm_bound : 1 - ε < F (f^[m'] x₀) (f^[m' + 1] x₀) (ε / (2 * α)) := by
    have hpow : (2 * α) ^ (m' + 1) ≤ (2 * α) ^ N :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ_of_le hm_ge)
    have harg : ε / (2 * α) ^ N ≤ ε / (2 * α) ^ (m' + 1) :=
      div_le_div_of_nonneg_left hε.le (pow_pos hq0 _) hpow
    have h1 := (hF.isDistFun x₀ (f x₀)).monotone harg
    have h2 : F x₀ (f x₀) (ε / (2 * α) ^ (m' + 1)) ≤
        F (f^[m'] x₀) (f^[m' + 1] x₀) (ε / (2 * α)) := by
      rw [pow_succ', ← div_div]
      exact iterate_succ_le hF hf x₀ m' hε_div
    exact (hN N le_rfl).trans_le (h1.trans h2)
  have hn_bound : 1 - ε < F (f^[n'] x₀) (f^[n' + 1] x₀) (ε / (2 * α)) := by
    have hpow : (2 * α) ^ (n' + 1) ≤ (2 * α) ^ N :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.le_succ_of_le hn_ge)
    have harg : ε / (2 * α) ^ N ≤ ε / (2 * α) ^ (n' + 1) :=
      div_le_div_of_nonneg_left hε.le (pow_pos hq0 _) hpow
    have h1 := (hF.isDistFun x₀ (f x₀)).monotone harg
    have h2 : F x₀ (f x₀) (ε / (2 * α) ^ (n' + 1)) ≤
        F (f^[n'] x₀) (f^[n' + 1] x₀) (ε / (2 * α)) := by
      rw [pow_succ', ← div_div]
      exact iterate_succ_le hF hf x₀ n' hε_div
    exact (hN N le_rfl).trans_le (h1.trans h2)
  exact (lt_min hm_bound hn_bound).trans_le hkan

/-- Any $\tau$-limit of a Picard orbit of a probabilistic Kannan contraction in a Menger space
with a continuous $t$-norm is a fixed point of $f$. -/
theorem isFixedPt_of_tauConvergesTo_iterate {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) {α : ℝ} {f : X → X}
    (hf : IsProbKannanContraction F α f) {x₀ p : X}
    (hp : TauConvergesTo F (fun n ↦ f^[n] x₀) p) : Function.IsFixedPt f p := by
  have hq0 : 0 < 2 * α := by linarith [hf.1]
  have hq1 : 2 * α < 1 := by linarith [hf.2.1]
  let c : ℝ := (1 + 2 * α) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc_lt : c < 1 := by dsimp only [c]; linarith
  let r : ℝ := c / (2 * α)
  have hr : 1 < r := (one_lt_div hq0).mpr (by dsimp only [c]; linarith)
  have hstep : ∀ t : ℝ, 0 < t → F p (f p) (r * t) ≤ F (f p) p t := fun t ht ↦ by
    have h1c : 0 < (1 - c) * t := mul_pos (sub_pos.mpr hc_lt) ht
    have hct : 0 < c * t := mul_pos hc0 ht
    have hrt : c * t / (2 * α) = r * t := by dsimp only [r]; ring
    have h_step_lim : Tendsto (fun n : ℕ ↦ F (f^[n] x₀) (f^[n + 1] x₀) (r * t)) atTop (𝓝 1) := by
      have hpow0 : Tendsto (fun n : ℕ ↦ (2 * α) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      have hinv : Tendsto (fun n : ℕ ↦ r * t / (2 * α) ^ n) atTop atTop :=
        Tendsto.const_mul_atTop (mul_pos (zero_lt_one.trans hr) ht)
          ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
            (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos hq0 k))).inv_tendsto_nhdsGT_zero)
      have hlim0 : Tendsto (fun n : ℕ ↦ F x₀ (f x₀) (r * t / (2 * α) ^ n)) atTop (𝓝 1) :=
        (hF.isDistFun x₀ (f x₀)).tendsto_atTop.comp hinv
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim0 tendsto_const_nhds
        (fun n ↦ iterate_succ_le hF hf x₀ n (mul_pos (zero_lt_one.trans hr) ht))
        fun n ↦ (hF.isDistFun _ _).le_one _
    have h_tail_lim : Tendsto (fun n : ℕ ↦ F (f^[n + 1] x₀) p ((1 - c) * t)) atTop (𝓝 1) :=
      (hF.tauConvergesTo_iff_tendsto.mp (IsMengerSpace.tauConvergesTo_shift 1 hp)) ((1 - c) * t) h1c
    have h_min_lim : Tendsto (fun n ↦
        min (F p (f p) (r * t)) (F (f^[n] x₀) (f^[n + 1] x₀) (r * t)))
        atTop (𝓝 (min (F p (f p) (r * t)) 1)) :=
      tendsto_const_nhds.min h_step_lim
    have hmin_eq : min (F p (f p) (r * t)) 1 = F p (f p) (r * t) :=
      min_eq_left ((hF.isDistFun p (f p)).le_one _)
    rw [hmin_eq] at h_min_lim
    have hT_mem₁ : ∀ n : ℕ,
        min (F p (f p) (r * t)) (F (f^[n] x₀) (f^[n + 1] x₀) (r * t)) ∈ Set.Icc (0 : ℝ) 1 :=
      fun n ↦ ⟨le_min ((hF.isDistFun p (f p)).nonneg _) ((hF.isDistFun _ _).nonneg _),
        (min_le_left _ _).trans ((hF.isDistFun p (f p)).le_one _)⟩
    have hT_mem₂ : ∀ n : ℕ, F (f^[n + 1] x₀) p ((1 - c) * t) ∈ Set.Icc (0 : ℝ) 1 :=
      fun n ↦ (hF.isDistFun _ _).mem_Icc _
    have hT_cont : ContinuousWithinAt (Function.uncurry T)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (F p (f p) (r * t), 1) :=
      hTc.continuousOn _ ⟨(hF.isDistFun p (f p)).mem_Icc _, ⟨zero_le_one, le_rfl⟩⟩
    have hT_at_1 : Function.uncurry T (F p (f p) (r * t), 1) = F p (f p) (r * t) :=
      hF.isTNorm.one_right ((hF.isDistFun p (f p)).mem_Icc _)
    dsimp only [ContinuousWithinAt] at hT_cont
    rw [hT_at_1] at hT_cont
    have hT_lim : Tendsto (fun n : ℕ ↦
        T (min (F p (f p) (r * t)) (F (f^[n] x₀) (f^[n + 1] x₀) (r * t)))
          (F (f^[n + 1] x₀) p ((1 - c) * t)))
        atTop (𝓝 (F p (f p) (r * t))) :=
      hT_cont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h_min_lim.prodMk_nhds h_tail_lim) (Eventually.of_forall fun n ↦ ⟨hT_mem₁ n, hT_mem₂ n⟩))
    have hbound : ∀ n : ℕ,
        T (min (F p (f p) (r * t)) (F (f^[n] x₀) (f^[n + 1] x₀) (r * t)))
          (F (f^[n + 1] x₀) p ((1 - c) * t)) ≤ F (f p) p t := fun n ↦ by
      have hkan : min (F p (f p) (r * t)) (F (f^[n] x₀) (f^[n + 1] x₀) (r * t)) ≤
          F (f p) (f^[n + 1] x₀) (c * t) := by
        simpa only [Function.iterate_succ_apply', hrt] using hf.2.2 p (f^[n] x₀) (c * t) hct
      have htri : T (F (f p) (f^[n + 1] x₀) (c * t)) (F (f^[n + 1] x₀) p ((1 - c) * t)) ≤
          F (f p) p t := by
        simpa only [show c * t + (1 - c) * t = t by ring] using
          hF.triangle (f p) (f^[n + 1] x₀) p hct h1c
      exact (hF.isTNorm.mono_left (hT_mem₁ n) ((hF.isDistFun _ _).mem_Icc _) (hT_mem₂ n)
        hkan).trans htri
    exact le_of_tendsto hT_lim (Eventually.of_forall hbound)
  change f p = p
  refine ((hF.eq_iff (f p) p).mp fun t ht ↦ ?_)
  have hiter : ∀ k : ℕ, ∀ {s : ℝ}, 0 < s → F (f p) p (r ^ k * s) ≤ F (f p) p s := fun k ↦ by
    induction k with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs
      rw [pow_succ, mul_assoc]
      have h1 := ih (mul_pos (zero_lt_one.trans hr) hs)
      have h2 := hstep s hs
      rw [hF.symm p (f p)] at h2
      exact h1.trans h2
  have hpow : Tendsto (fun k : ℕ ↦ r ^ k * t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const ht
  have hlim : Tendsto (fun k : ℕ ↦ F (f p) p (r ^ k * t)) atTop (𝓝 1) :=
    (hF.isDistFun (f p) p).tendsto_atTop.comp hpow
  exact le_antisymm ((hF.isDistFun (f p) p).le_one t)
    (le_of_tendsto hlim (Eventually.of_forall fun k ↦ hiter k ht))

/-- **Probabilistic Kannan fixed-point theorem**: every probabilistic Kannan contraction on a
nonempty complete Menger space with a continuous $t$-norm admits a unique fixed point. -/
theorem existsUnique_fixedPt {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) :
    ∃! p : X, Function.IsFixedPt f p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := hC _ (hf.isCauchySeq_iterate hF x₀)
  have hfix : Function.IsFixedPt f p := hf.isFixedPt_of_tauConvergesTo_iterate hF hTc hp
  exact ⟨p, hfix, fun q hq ↦ hf.eq_of_isFixedPt hF hq hfix⟩

/-- Distinguished unique fixed point of a probabilistic Kannan contraction. -/
@[expose] noncomputable def fixedPoint {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) : X :=
  (hf.existsUnique_fixedPt hF hTc hC).choose

lemma fixedPoint_def {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) :
    hf.fixedPoint hF hTc hC = (hf.existsUnique_fixedPt hF hTc hC).choose := rfl

theorem isFixedPt_fixedPoint {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) :
    Function.IsFixedPt f (hf.fixedPoint hF hTc hC) :=
  (hf.existsUnique_fixedPt hF hTc hC).choose_spec.1

theorem eq_fixedPoint_of_isFixedPt {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) {q : X}
    (hq : Function.IsFixedPt f q) : q = hf.fixedPoint hF hTc hC :=
  (hf.existsUnique_fixedPt hF hTc hC).choose_spec.2 q hq

/-- Every Picard orbit of a probabilistic Kannan contraction $\tau$-converges to its unique fixed
point. -/
theorem tauConvergesTo_iterate {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hC : IsComplete F)
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) (x₀ : X) :
    TauConvergesTo F (fun n ↦ f^[n] x₀) (hf.fixedPoint hF hTc hC) := by
  obtain ⟨p, hp⟩ := hC _ (hf.isCauchySeq_iterate hF x₀)
  rwa [← hf.eq_fixedPoint_of_isFixedPt hF hTc hC
    (hf.isFixedPt_of_tauConvergesTo_iterate hF hTc hp)]

end IsProbKannanContraction

/-! ### Hierarchy Bridges into Probabilistic Ćirić Quasi-Contractions -/

section Hierarchy

/-- Every probabilistic Banach contraction ($\alpha \in (0, 1)$) in a Menger space is a
probabilistic Ćirić quasi-contraction with parameter $\alpha$. -/
theorem IsProbBanachContraction.isProbCiricQuasiContraction {X : Type*} {F : X → X → ℝ → ℝ}
    {α : ℝ} {f : X → X} (hf : IsProbBanachContraction F α f) :
    IsProbCiricQuasiContraction F α f := by
  refine ⟨hf.1, hf.2.1, fun x y t ht ↦ ?_⟩
  exact (min_le_left _ _).trans (hf.2.2 x y t ht)

/-- Every probabilistic Kannan contraction ($\alpha \in (0, 1/2)$) is a probabilistic Ćirić
quasi-contraction with parameter $2\alpha$. -/
theorem IsProbKannanContraction.isProbCiricQuasiContraction {X : Type*} {F : X → X → ℝ → ℝ}
    {α : ℝ} {f : X → X} (hf : IsProbKannanContraction F α f) :
    IsProbCiricQuasiContraction F (2 * α) f := by
  refine ⟨by linarith [hf.1], by linarith [hf.2.1], fun x y t ht ↦ ?_⟩
  have h1 : min (F x (f x) (t / (2 * α))) (F y (f y) (t / (2 * α))) ≤ F (f x) (f y) t :=
    hf.2.2 x y t ht
  have hle : min (F x y (t / (2 * α)))
      (min (F x (f x) (t / (2 * α)))
        (min (F y (f y) (t / (2 * α)))
          (min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α)))))) ≤
      min (F x (f x) (t / (2 * α))) (F y (f y) (t / (2 * α))) := by
    refine le_min ?_ ?_
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  exact hle.trans h1

/-- Every probabilistic Chatterjea contraction ($\alpha \in (0, 1/2)$) is a probabilistic Ćirić
quasi-contraction with parameter $2\alpha$. -/
theorem IsProbChatterjeaContraction.isProbCiricQuasiContraction {X : Type*} {F : X → X → ℝ → ℝ}
    {α : ℝ} {f : X → X} (hf : IsProbChatterjeaContraction F α f) :
    IsProbCiricQuasiContraction F (2 * α) f := by
  refine ⟨by linarith [hf.1], by linarith [hf.2.1], fun x y t ht ↦ ?_⟩
  have h1 : min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α))) ≤ F (f x) (f y) t :=
    hf.2.2 x y t ht
  have hle : min (F x y (t / (2 * α)))
      (min (F x (f x) (t / (2 * α)))
        (min (F y (f y) (t / (2 * α)))
          (min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α)))))) ≤
      min (F x (f y) (t / (2 * α))) (F y (f x) (t / (2 * α))) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact hle.trans h1

/-- Every probabilistic Zamfirescu contraction ($\alpha \in (0, 1)$, $\beta, \gamma \in (0, 1/2)$)
in a Menger space is a probabilistic Ćirić quasi-contraction with parameter
$\max(\alpha, \max(2\beta, 2\gamma)) \in (0, 1)$. -/
theorem IsProbZamfirescuContraction.isProbCiricQuasiContraction {X : Type*} {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) {α β γ : ℝ} {f : X → X}
    (hf : IsProbZamfirescuContraction F α β γ f) :
    IsProbCiricQuasiContraction F (max α (max (2 * β) (2 * γ))) f := by
  let q : ℝ := max α (max (2 * β) (2 * γ))
  have hα0 : 0 < α := hf.1
  have hα1 : α < 1 := hf.2.1
  have hβ0 : 0 < β := hf.2.2.1
  have hβ1 : β < 1 / 2 := hf.2.2.2.1
  have hγ0 : 0 < γ := hf.2.2.2.2.1
  have hγ1 : γ < 1 / 2 := hf.2.2.2.2.2.1
  have hq0 : 0 < q := lt_max_of_lt_left hα0
  have hq1 : q < 1 := max_lt hα1 (max_lt (by linarith) (by linarith))
  refine ⟨hq0, hq1, fun x y t ht ↦ ?_⟩
  rcases hf.2.2.2.2.2.2 x y t ht with hB | hK | hC
  · have harg : t / q ≤ t / α := div_le_div_of_nonneg_left ht.le hα0 (le_max_left _ _)
    exact (min_le_left _ _).trans (((hF.isDistFun x y).monotone harg).trans hB)
  · have harg : t / q ≤ t / (2 * β) :=
      div_le_div_of_nonneg_left ht.le (by linarith) ((le_max_left _ _).trans (le_max_right _ _))
    have hm₁ := (hF.isDistFun x (f x)).monotone harg
    have hm₂ := (hF.isDistFun y (f y)).monotone harg
    have hmin1 : min (F x (f x) (t / q)) (F y (f y) (t / q)) ≤
        min (F x (f x) (t / (2 * β))) (F y (f y) (t / (2 * β))) := min_le_min hm₁ hm₂
    have hmin2 : min (F x y (t / q))
        (min (F x (f x) (t / q))
          (min (F y (f y) (t / q)) (min (F x (f y) (t / q)) (F y (f x) (t / q))))) ≤
        min (F x (f x) (t / q)) (F y (f y) (t / q)) :=
      le_min ((min_le_right _ _).trans (min_le_left _ _))
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact (hmin2.trans hmin1).trans hK
  · have harg : t / q ≤ t / (2 * γ) :=
      div_le_div_of_nonneg_left ht.le (by linarith) ((le_max_right _ _).trans (le_max_right _ _))
    have hm₁ := (hF.isDistFun x (f y)).monotone harg
    have hm₂ := (hF.isDistFun y (f x)).monotone harg
    have hmin1 : min (F x (f y) (t / q)) (F y (f x) (t / q)) ≤
        min (F x (f y) (t / (2 * γ))) (F y (f x) (t / (2 * γ))) := min_le_min hm₁ hm₂
    have hmin2 : min (F x y (t / q))
        (min (F x (f x) (t / q))
          (min (F y (f y) (t / q)) (min (F x (f y) (t / q)) (F y (f x) (t / q))))) ≤
        min (F x (f y) (t / q)) (F y (f x) (t / q)) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (hmin2.trans hmin1).trans hC

end Hierarchy

/-! ### Hadžić–Ćirić Fixed-Point Theorem for $H$-Type Continuous $t$-Norms -/

namespace IsProbCiricQuasiContraction

/-- Any two fixed points of a probabilistic Ćirić quasi-contraction in a Menger space coincide. -/
theorem eq_of_isFixedPt {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f)
    {x y : X} (hx : Function.IsFixedPt f x) (hy : Function.IsFixedPt f y) : x = y := by
  have hstep : ∀ t : ℝ, 0 < t → F x y (t / q) ≤ F x y t := fun t ht ↦ by
    have hpos : 0 < t / q := div_pos ht hf.1
    have hmin := hf.2.2 x y t ht
    rw [hx.eq, hy.eq, hF.self x hpos, hF.self y hpos, hF.symm y x] at hmin
    have hle1 : F x y (t / q) ≤ 1 := (hF.isDistFun x y).le_one _
    simpa only [min_eq_right hle1, min_self, min_eq_left hle1] using hmin
  refine (hF.eq_iff x y).mp fun t ht ↦ ?_
  have hiter : ∀ k : ℕ, ∀ {s : ℝ}, 0 < s → F x y (s / q ^ k) ≤ F x y s := fun k ↦ by
    induction k with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs
      rw [pow_succ', ← div_div]
      exact (ih (div_pos hs hf.1)).trans (hstep s hs)
  have hpow0 : Tendsto (fun k : ℕ ↦ q ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hf.1.le hf.2.1
  have hinv : Tendsto (fun k : ℕ ↦ t / q ^ k) atTop atTop :=
    Tendsto.const_mul_atTop ht
      ((tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpow0
        (Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (pow_pos hf.1 k))).inv_tendsto_nhdsGT_zero)
  have hlim : Tendsto (fun k : ℕ ↦ F x y (t / q ^ k)) atTop (𝓝 1) :=
    (hF.isDistFun x y).tendsto_atTop.comp hinv
  exact le_antisymm ((hF.isDistFun x y).le_one t)
    (le_of_tendsto hlim (Eventually.of_forall fun k ↦ hiter k ht))

private noncomputable def orbitMin {X : Type*} (F : X → X → ℝ → ℝ) (f : X → X) (x₀ : X)
    (N : ℕ) (u : ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty
    (fun p : Fin (N + 1) × Fin (N + 1) ↦ F (f^[p.1.1] x₀) (f^[p.2.1] x₀) u)

private lemma orbitMin_le {X : Type*} (F : X → X → ℝ → ℝ) (f : X → X) (x₀ : X)
    {N i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) (u : ℝ) :
    orbitMin F f x₀ N u ≤ F (f^[i] x₀) (f^[j] x₀) u := by
  let p : Fin (N + 1) × Fin (N + 1) :=
    (⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩)
  exact Finset.inf'_le _ (Finset.mem_univ p)

private lemma orbitMin_mem_Icc {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (f : X → X) (x₀ : X) (N : ℕ) (u : ℝ) :
    orbitMin F f x₀ N u ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨(Finset.le_inf'_iff _ _).mpr fun p _ ↦ (hF.isDistFun _ _).nonneg u, ?_⟩
  exact (orbitMin_le F f x₀ (Nat.zero_le N) (Nat.zero_le N) u).trans
    ((hF.isDistFun x₀ x₀).le_one u)

private lemma orbitMin_mono {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (f : X → X) (x₀ : X) (N : ℕ) {u v : ℝ} (huv : u ≤ v) :
    orbitMin F f x₀ N u ≤ orbitMin F f x₀ N v :=
  (Finset.le_inf'_iff _ _).mpr fun p _ ↦
    (orbitMin_le F f x₀ (Nat.le_of_lt_succ p.1.2) (Nat.le_of_lt_succ p.2.2) u).trans
      ((hF.isDistFun _ _).monotone huv)

private lemma orbitMin_step {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f)
    (x₀ : X) (N : ℕ) {u : ℝ} (hu : 0 < u) :
    T (F x₀ (f x₀) ((1 - (1 + q) / 2) * u))
        (orbitMin F f x₀ N (((1 + q) / 2 / q) * u)) ≤
      orbitMin F f x₀ N u := by
  let c : ℝ := (1 + q) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith [hf.1]
  have hc1 : c < 1 := by dsimp only [c]; linarith [hf.2.1]
  let r : ℝ := c / q
  have h1c : 0 < (1 - c) * u := mul_pos (sub_pos.mpr hc1) hu
  have hcu : 0 < c * u := mul_pos hc0 hu
  have hru_le : r * u ≤ u / q := by
    have hmul : c * u ≤ u := mul_le_of_le_one_left hu.le hc1.le
    calc
      r * u = c * u / q := by dsimp only [r]; ring
      _ ≤ u / q := div_le_div_of_nonneg_right hmul hf.1.le
  have hcu_div : c * u / q = r * u := by dsimp only [r]; ring
  have ha_mem : F x₀ (f x₀) ((1 - c) * u) ∈ Set.Icc (0 : ℝ) 1 :=
    (hF.isDistFun x₀ (f x₀)).mem_Icc _
  have hb_mem : orbitMin F f x₀ N (r * u) ∈ Set.Icc (0 : ℝ) 1 :=
    orbitMin_mem_Icc hF f x₀ N _
  have hT_le_b : T (F x₀ (f x₀) ((1 - c) * u)) (orbitMin F f x₀ N (r * u)) ≤
      orbitMin F f x₀ N (r * u) :=
    (hF.isTNorm.le_min ha_mem hb_mem).trans (min_le_right _ _)
  have hsucc : ∀ {a b : ℕ}, a < N → b < N → ∀ {v : ℝ}, 0 < v →
      orbitMin F f x₀ N (v / q) ≤ F (f^[a + 1] x₀) (f^[b + 1] x₀) v := by
    intro a b ha hb v hv
    have hha : a ≤ N := ha.le
    have hhb : b ≤ N := hb.le
    have ha1 : a + 1 ≤ N := ha
    have hb1 : b + 1 ≤ N := hb
    have hq_min : min (F (f^[a] x₀) (f^[b] x₀) (v / q))
        (min (F (f^[a] x₀) (f^[a + 1] x₀) (v / q))
          (min (F (f^[b] x₀) (f^[b + 1] x₀) (v / q))
            (min (F (f^[a] x₀) (f^[b + 1] x₀) (v / q))
              (F (f^[b] x₀) (f^[a + 1] x₀) (v / q))))) ≤
        F (f^[a + 1] x₀) (f^[b + 1] x₀) v := by
      simpa only [Function.iterate_succ_apply'] using hf.2.2 (f^[a] x₀) (f^[b] x₀) v hv
    have hB_le : orbitMin F f x₀ N (v / q) ≤
        min (F (f^[a] x₀) (f^[b] x₀) (v / q))
          (min (F (f^[a] x₀) (f^[a + 1] x₀) (v / q))
            (min (F (f^[b] x₀) (f^[b + 1] x₀) (v / q))
              (min (F (f^[a] x₀) (f^[b + 1] x₀) (v / q))
                (F (f^[b] x₀) (f^[a + 1] x₀) (v / q))))) :=
      le_min (orbitMin_le F f x₀ hha hhb _)
        (le_min (orbitMin_le F f x₀ hha ha1 _)
          (le_min (orbitMin_le F f x₀ hhb hb1 _)
            (le_min (orbitMin_le F f x₀ hha hb1 _) (orbitMin_le F f x₀ hhb ha1 _))))
    exact hB_le.trans hq_min
  refine (Finset.le_inf'_iff _ _).mpr fun p _ ↦ ?_
  rcases p with ⟨⟨i, hi_lt⟩, ⟨j, hj_lt⟩⟩
  cases i with
  | zero =>
    cases j with
    | zero =>
      change T (F x₀ (f x₀) ((1 - c) * u)) (orbitMin F f x₀ N (r * u)) ≤ F x₀ x₀ u
      rw [hF.self x₀ hu]
      exact hF.isTNorm.le_one ha_mem hb_mem
    | succ j' =>
      cases N with
      | zero => exact absurd hj_lt (by omega)
      | succ M =>
        have htri : T (F x₀ (f x₀) ((1 - c) * u)) (F (f^[1] x₀) (f^[j' + 1] x₀) (c * u)) ≤
            F x₀ (f^[j' + 1] x₀) u := by
          simpa only [Function.iterate_one, show (1 - c) * u + c * u = u by ring] using
            hF.triangle x₀ (f x₀) (f^[j' + 1] x₀) h1c hcu
        have hj'M : j' < M + 1 := Nat.lt_of_succ_lt_succ hj_lt
        have hB : orbitMin F f x₀ (M + 1) (r * u) ≤
            F (f^[1] x₀) (f^[j' + 1] x₀) (c * u) := by
          rw [← hcu_div]
          exact hsucc (Nat.zero_lt_succ M) hj'M hcu
        exact (hF.isTNorm.mono_right ha_mem hb_mem ((hF.isDistFun _ _).mem_Icc _) hB).trans htri
  | succ i' =>
    cases j with
    | zero =>
      cases N with
      | zero => exact absurd hi_lt (by omega)
      | succ M =>
        change T (F x₀ (f x₀) ((1 - c) * u)) (orbitMin F f x₀ (M + 1) (r * u)) ≤
          F (f^[i' + 1] x₀) x₀ u
        have htri : T (F x₀ (f x₀) ((1 - c) * u)) (F (f^[1] x₀) (f^[i' + 1] x₀) (c * u)) ≤
            F x₀ (f^[i' + 1] x₀) u := by
          simpa only [Function.iterate_one, show (1 - c) * u + c * u = u by ring] using
            hF.triangle x₀ (f x₀) (f^[i' + 1] x₀) h1c hcu
        have hi'M : i' < M + 1 := Nat.lt_of_succ_lt_succ hi_lt
        have hB : orbitMin F f x₀ (M + 1) (r * u) ≤
            F (f^[1] x₀) (f^[i' + 1] x₀) (c * u) := by
          rw [← hcu_div]
          exact hsucc (Nat.zero_lt_succ M) hi'M hcu
        rw [hF.symm (f^[i' + 1] x₀) x₀]
        exact (hF.isTNorm.mono_right ha_mem hb_mem ((hF.isDistFun _ _).mem_Icc _) hB).trans htri
    | succ j' =>
      have hiN : i' < N := Nat.lt_of_succ_lt_succ hi_lt
      have hjN : j' < N := Nat.lt_of_succ_lt_succ hj_lt
      exact hT_le_b.trans
        ((orbitMin_mono hF f x₀ N hru_le).trans (hsucc hiN hjN hu))

private lemma iterTNorm_le_orbitMin {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f)
    (x₀ : X) (N k : ℕ) {u a : ℝ} (hu : 0 < u) (ha_mem : a ∈ Set.Icc (0 : ℝ) 1)
    (ha_step : a ≤ F x₀ (f x₀) ((1 - (1 + q) / 2) * u))
    (ha_tail : a ≤ orbitMin F f x₀ N (((1 + q) / 2 / q) ^ k * u)) :
    iterTNorm T (k + 1) a ≤ orbitMin F f x₀ N u := by
  let c : ℝ := (1 + q) / 2
  let r : ℝ := c / q
  have hr : 1 < r := (one_lt_div hf.1).mpr (by dsimp only [c]; linarith [hf.2.1])
  have hc1 : c < 1 := by dsimp only [c]; linarith [hf.2.1]
  induction k generalizing u with
  | zero =>
    simp only [zero_add, iterTNorm_succ, iterTNorm_zero, hF.isTNorm.one_left ha_mem,
      pow_zero, one_mul] at ha_tail ⊢
    exact ha_tail
  | succ m ih =>
    have hru : 0 < r * u := mul_pos (zero_lt_one.trans hr) hu
    have hstep_ru : a ≤ F x₀ (f x₀) ((1 - c) * (r * u)) := by
      refine ha_step.trans ((hF.isDistFun x₀ (f x₀)).monotone ?_)
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hu.le hr.le) (sub_nonneg.mpr hc1.le)
    have htail_ru : a ≤ orbitMin F f x₀ N (r ^ m * (r * u)) := by
      have harg : r ^ (m + 1) * u = r ^ m * (r * u) := by rw [pow_succ, mul_assoc]
      change a ≤ orbitMin F f x₀ N (r ^ (m + 1) * u) at ha_tail
      rwa [harg] at ha_tail
    have hIH := ih hru hstep_ru htail_ru
    have hcomm : iterTNorm T (m + 2) a = T a (iterTNorm T (m + 1) a) := by
      rw [iterTNorm_succ, hF.isTNorm.comm (hF.isTNorm.iterTNorm_mem_Icc (m + 1) ha_mem) ha_mem]
    rw [hcomm]
    have hmono := hF.isTNorm.mono ha_mem ((hF.isDistFun x₀ (f x₀)).mem_Icc _)
      (hF.isTNorm.iterTNorm_mem_Icc (m + 1) ha_mem) (orbitMin_mem_Icc hF f x₀ N (r * u))
      ha_step hIH
    exact hmono.trans (orbitMin_step hF hf x₀ N hu)

/-- Every Picard orbit of a probabilistic Ćirić quasi-contraction in a Menger space with a Hadžić
$H$-type $t$-norm is Cauchy. -/
theorem isCauchySeq_iterate {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hHT : IsHTypeTNorm T) {q : ℝ} {f : X → X}
    (hf : IsProbCiricQuasiContraction F q f) (x₀ : X) :
    IsCauchySeq F (fun n ↦ f^[n] x₀) := by
  let c : ℝ := (1 + q) / 2
  let r : ℝ := c / q
  have hc1 : c < 1 := by dsimp only [c]; linarith [hf.2.1]
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  have hr : 1 < r := (one_lt_div hf.1).mpr (by dsimp only [c]; linarith [hf.2.1])
  intro ε hε
  obtain ⟨δ, hδ, hH⟩ := hHT.2 ε hε
  obtain ⟨u₀, hu₀_pos, hu₀_step⟩ : ∃ u₀ : ℝ, 0 < u₀ ∧ 1 - δ < F x₀ (f x₀) ((1 - c) * u₀) := by
    have hlim : Tendsto (fun u : ℝ ↦ F x₀ (f x₀) ((1 - c) * u)) atTop (𝓝 1) :=
      (hF.isDistFun x₀ (f x₀)).tendsto_atTop.comp (tendsto_id.const_mul_atTop' h1c_pos)
    obtain ⟨U, hU⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).1 (1 - δ) (by linarith))
    refine ⟨max U 1, zero_lt_one.trans_le (le_max_right U 1), hU _ (le_max_left U 1)⟩
  have huniform : ∀ i j : ℕ, 1 - ε < F (f^[i] x₀) (f^[j] x₀) u₀ := fun i j ↦ by
    let N : ℕ := max i j
    have hpow : Tendsto (fun k : ℕ ↦ r ^ k * u₀) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hu₀_pos
    have hpair : ∀ p : Fin (N + 1) × Fin (N + 1),
        ∃ K : ℕ, ∀ k ≥ K, 1 - δ < F (f^[p.1.1] x₀) (f^[p.2.1] x₀) (r ^ k * u₀) := fun p ↦ by
      have hlim := (hF.isDistFun (f^[p.1.1] x₀) (f^[p.2.1] x₀)).tendsto_atTop.comp hpow
      exact eventually_atTop.mp ((tendsto_order.mp hlim).1 (1 - δ) (by linarith))
    choose K hK using hpair
    let k : ℕ := Finset.univ.sup K
    have hB_gt : 1 - δ < orbitMin F f x₀ N (r ^ k * u₀) := by
      dsimp only [orbitMin]
      rw [Finset.lt_inf'_iff]
      intro p _
      exact hK p k (Finset.le_sup (Finset.mem_univ p))
    let a : ℝ := min (F x₀ (f x₀) ((1 - c) * u₀)) (orbitMin F f x₀ N (r ^ k * u₀))
    have ha_mem : a ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_min ((hF.isDistFun x₀ (f x₀)).nonneg _) (orbitMin_mem_Icc hF f x₀ N _).1,
        (min_le_left _ _).trans ((hF.isDistFun x₀ (f x₀)).le_one _)⟩
    have ha_gt : 1 - δ < a := lt_min hu₀_step hB_gt
    have hiter := iterTNorm_le_orbitMin hF hf x₀ N k hu₀_pos ha_mem (min_le_left _ _)
      (min_le_right _ _)
    have horb : orbitMin F f x₀ N u₀ ≤ F (f^[i] x₀) (f^[j] x₀) u₀ :=
      orbitMin_le F f x₀ (le_max_left i j) (le_max_right i j) u₀
    exact (hH a ha_mem ha_gt (k + 1)).trans_le (hiter.trans horb)
  have hpow0 : Tendsto (fun m : ℕ ↦ q ^ m * u₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hf.1.le hf.2.1).mul_const u₀
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp hpow0).2 ε hε)
  have hM_arg : u₀ ≤ ε / q ^ M := (le_div_iff₀ (pow_pos hf.1 M)).mpr (by linarith [hM M le_rfl])
  have hstep_ind : ∀ d : ℕ, ∀ m n : ℕ, d ≤ m → d ≤ n → ∀ t : ℝ, 0 < t →
      (∀ i j : ℕ, 1 - ε < F (f^[i] x₀) (f^[j] x₀) (t / q ^ d)) →
      1 - ε < F (f^[m] x₀) (f^[n] x₀) t := fun d ↦ by
    induction d with
    | zero =>
      intro m n _ _ t _ h
      simpa only [pow_zero, div_one] using h m n
    | succ d ih =>
      intro m n hm hn t ht h
      obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hm)
      obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hn)
      have hm' : d ≤ m' := Nat.le_of_add_le_add_right hm
      have hn' : d ≤ n' := Nat.le_of_add_le_add_right hn
      have htq : 0 < t / q := div_pos ht hf.1
      have h' : ∀ i j : ℕ, 1 - ε < F (f^[i] x₀) (f^[j] x₀) ((t / q) / q ^ d) := fun i j ↦ by
        rw [div_div, ← pow_succ']
        exact h i j
      have h1 := ih m' n' hm' hn' (t / q) htq h'
      have h2 := ih m' (m' + 1) hm' (Nat.le_succ_of_le hm') (t / q) htq h'
      have h3 := ih n' (n' + 1) hn' (Nat.le_succ_of_le hn') (t / q) htq h'
      have h4 := ih m' (n' + 1) hm' (Nat.le_succ_of_le hn') (t / q) htq h'
      have h5 := ih n' (m' + 1) hn' (Nat.le_succ_of_le hm') (t / q) htq h'
      have hmin := lt_min h1 (lt_min h2 (lt_min h3 (lt_min h4 h5)))
      have hq := hf.2.2 (f^[m'] x₀) (f^[n'] x₀) t ht
      simp only [← Function.iterate_succ_apply'] at hq
      exact hmin.trans_le hq
  refine ⟨M, fun m hm n hn ↦ hstep_ind M m n hm hn ε hε fun i j ↦ ?_⟩
  exact (huniform i j).trans_le ((hF.isDistFun _ _).monotone hM_arg)

/-- Any $\tau$-limit of a Picard orbit of a probabilistic Ćirić quasi-contraction in a Menger
space with a continuous $t$-norm is a fixed point of $f$. -/
theorem isFixedPt_of_tauConvergesTo_iterate {X : Type*} {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) {q : ℝ} {f : X → X}
    (hf : IsProbCiricQuasiContraction F q f) {x₀ p : X}
    (hp : TauConvergesTo F (fun n ↦ f^[n] x₀) p) : Function.IsFixedPt f p := by
  let c : ℝ := (1 + q) / 2
  have hc0 : 0 < c := by dsimp only [c]; linarith [hf.1]
  have hc1 : c < 1 := by dsimp only [c]; linarith [hf.2.1]
  let r : ℝ := c / q
  have hr : 1 < r := (one_lt_div hf.1).mpr (by dsimp only [c]; linarith [hf.2.1])
  let ρ : ℝ := (r + 1) / 2
  have hρ : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ_lt : ρ < r := by dsimp only [ρ]; linarith
  have hrρ : 0 < (r - 1) / 2 := by linarith
  have hstep : ∀ t : ℝ, 0 < t → F p (f p) (ρ * t) ≤ F (f p) p t := fun t ht ↦ by
    have h1c : 0 < (1 - c) * t := mul_pos (sub_pos.mpr hc1) ht
    have hct : 0 < c * t := mul_pos hc0 ht
    have hrt : c * t / q = r * t := by dsimp only [r]; ring
    have h_pp_le : F p (f p) (ρ * t) ≤ F p (f p) (r * t) :=
      (hF.isDistFun p (f p)).monotone (mul_le_mul_of_nonneg_right hρ_lt.le ht.le)
    let M : ℕ → ℝ := fun n ↦
      min (F p (f^[n] x₀) (r * t))
        (min (F p (f p) (ρ * t))
          (min (F (f^[n] x₀) (f^[n + 1] x₀) (r * t))
            (min (F p (f^[n + 1] x₀) (r * t))
              (T (F (f^[n] x₀) p ((r - 1) / 2 * t)) (F p (f p) (ρ * t))))))
    have h_cauchy : IsCauchySeq F (fun n ↦ f^[n] x₀) :=
      hF.isCauchySeq_of_tauConvergesTo hTc hp
    have h_step_lim : Tendsto (fun n : ℕ ↦ F (f^[n] x₀) (f^[n + 1] x₀) (r * t)) atTop (𝓝 1) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      let δ : ℝ := min (r * t) ε
      have hδ : 0 < δ := lt_min (mul_pos (zero_lt_one.trans hr) ht) hε
      obtain ⟨N, hN⟩ := h_cauchy δ hδ
      refine ⟨N, fun n hn ↦ ?_⟩
      have hgt := hN n hn (n + 1) (Nat.le_succ_of_le hn)
      have hmono := (hF.isDistFun (f^[n] x₀) (f^[n + 1] x₀)).monotone (min_le_left (r * t) ε)
      have hle1 : F (f^[n] x₀) (f^[n + 1] x₀) (r * t) ≤ 1 := (hF.isDistFun _ _).le_one _
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
      linarith [min_le_right (r * t) ε]
    have h_pn_lim : Tendsto (fun n : ℕ ↦ F p (f^[n] x₀) (r * t)) atTop (𝓝 1) := by
      simp_rw [hF.symm p]
      exact (hF.tauConvergesTo_iff_tendsto.mp hp) (r * t) (mul_pos (zero_lt_one.trans hr) ht)
    have h_pn1_lim : Tendsto (fun n : ℕ ↦ F p (f^[n + 1] x₀) (r * t)) atTop (𝓝 1) := by
      simp_rw [hF.symm p]
      exact (hF.tauConvergesTo_iff_tendsto.mp (IsMengerSpace.tauConvergesTo_shift 1 hp)) (r * t)
        (mul_pos (zero_lt_one.trans hr) ht)
    have h_np_lim : Tendsto (fun n : ℕ ↦ F (f^[n] x₀) p ((r - 1) / 2 * t)) atTop (𝓝 1) :=
      (hF.tauConvergesTo_iff_tendsto.mp hp) ((r - 1) / 2 * t) (mul_pos hrρ ht)
    have h_T_pp_lim : Tendsto (fun n : ℕ ↦
        T (F (f^[n] x₀) p ((r - 1) / 2 * t)) (F p (f p) (ρ * t)))
        atTop (𝓝 (F p (f p) (ρ * t))) := by
      have hcont : ContinuousWithinAt (Function.uncurry T)
          (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (1, F p (f p) (ρ * t)) :=
        hTc.continuousOn _ ⟨⟨zero_le_one, le_rfl⟩, (hF.isDistFun p (f p)).mem_Icc _⟩
      have h1 : Function.uncurry T (1, F p (f p) (ρ * t)) = F p (f p) (ρ * t) :=
        hF.isTNorm.one_left ((hF.isDistFun p (f p)).mem_Icc _)
      dsimp only [ContinuousWithinAt] at hcont
      rw [h1] at hcont
      exact hcont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (h_np_lim.prodMk_nhds tendsto_const_nhds)
        (Eventually.of_forall fun n ↦
          ⟨(hF.isDistFun _ _).mem_Icc _, (hF.isDistFun p (f p)).mem_Icc _⟩))
    have hM_lim : Tendsto M atTop (𝓝 (F p (f p) (ρ * t))) := by
      have hmin4 : Tendsto (fun n ↦ min (F p (f^[n + 1] x₀) (r * t))
          (T (F (f^[n] x₀) p ((r - 1) / 2 * t)) (F p (f p) (ρ * t))))
          atTop (𝓝 (min 1 (F p (f p) (ρ * t)))) :=
        h_pn1_lim.min h_T_pp_lim
      rw [min_eq_right ((hF.isDistFun p (f p)).le_one _)] at hmin4
      have hmin3 := h_step_lim.min hmin4
      rw [min_eq_right ((hF.isDistFun p (f p)).le_one _)] at hmin3
      have hmin2 := (tendsto_const_nhds (x := F p (f p) (ρ * t))).min hmin3
      rw [min_self] at hmin2
      have hmin1 := h_pn_lim.min hmin2
      rw [min_eq_right ((hF.isDistFun p (f p)).le_one _)] at hmin1
      exact hmin1
    have h_tail_lim : Tendsto (fun n : ℕ ↦ F (f^[n + 1] x₀) p ((1 - c) * t)) atTop (𝓝 1) :=
      (hF.tauConvergesTo_iff_tendsto.mp (IsMengerSpace.tauConvergesTo_shift 1 hp)) ((1 - c) * t) h1c
    have hM_mem : ∀ n : ℕ, M n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
      dsimp only [M]
      refine ⟨le_min ((hF.isDistFun _ _).nonneg _) (le_min ((hF.isDistFun _ _).nonneg _)
        (le_min ((hF.isDistFun _ _).nonneg _) (le_min ((hF.isDistFun _ _).nonneg _)
          (hF.isTNorm.nonneg ((hF.isDistFun _ _).mem_Icc _) ((hF.isDistFun _ _).mem_Icc _))))),
        (min_le_left _ _).trans ((hF.isDistFun _ _).le_one _)⟩
    have hT_cont : ContinuousWithinAt (Function.uncurry T)
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (F p (f p) (ρ * t), 1) :=
      hTc.continuousOn _ ⟨(hF.isDistFun p (f p)).mem_Icc _, ⟨zero_le_one, le_rfl⟩⟩
    have hT1 : Function.uncurry T (F p (f p) (ρ * t), 1) = F p (f p) (ρ * t) :=
      hF.isTNorm.one_right ((hF.isDistFun p (f p)).mem_Icc _)
    dsimp only [ContinuousWithinAt] at hT_cont
    rw [hT1] at hT_cont
    have hT_lim : Tendsto (fun n : ℕ ↦ T (M n) (F (f^[n + 1] x₀) p ((1 - c) * t)))
        atTop (𝓝 (F p (f p) (ρ * t))) :=
      hT_cont.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hM_lim.prodMk_nhds h_tail_lim)
        (Eventually.of_forall fun n ↦ ⟨hM_mem n, (hF.isDistFun _ _).mem_Icc _⟩))
    have hbound : ∀ n : ℕ, T (M n) (F (f^[n + 1] x₀) p ((1 - c) * t)) ≤ F (f p) p t := fun n ↦ by
      have h_tri_np : T (F (f^[n] x₀) p ((r - 1) / 2 * t)) (F p (f p) (ρ * t)) ≤
          F (f^[n] x₀) (f p) (r * t) := by
        simpa only [show (r - 1) / 2 * t + ρ * t = r * t by dsimp only [ρ]; ring] using
          hF.triangle (f^[n] x₀) p (f p) (mul_pos hrρ ht) (mul_pos (zero_lt_one.trans hρ) ht)
      have hM_le_q : M n ≤ min (F p (f^[n] x₀) (r * t))
          (min (F p (f p) (r * t))
            (min (F (f^[n] x₀) (f^[n + 1] x₀) (r * t))
              (min (F p (f^[n + 1] x₀) (r * t)) (F (f^[n] x₀) (f p) (r * t))))) :=
        min_le_min le_rfl (min_le_min h_pp_le (min_le_min le_rfl (min_le_min le_rfl h_tri_np)))
      have h_ciric : min (F p (f^[n] x₀) (r * t))
          (min (F p (f p) (r * t))
            (min (F (f^[n] x₀) (f^[n + 1] x₀) (r * t))
              (min (F p (f^[n + 1] x₀) (r * t)) (F (f^[n] x₀) (f p) (r * t))))) ≤
          F (f p) (f^[n + 1] x₀) (c * t) := by
        simpa only [Function.iterate_succ_apply', hrt] using hf.2.2 p (f^[n] x₀) (c * t) hct
      have htri : T (F (f p) (f^[n + 1] x₀) (c * t)) (F (f^[n + 1] x₀) p ((1 - c) * t)) ≤
          F (f p) p t := by
        simpa only [show c * t + (1 - c) * t = t by ring] using
          hF.triangle (f p) (f^[n + 1] x₀) p hct h1c
      exact (hF.isTNorm.mono_left (hM_mem n) ((hF.isDistFun _ _).mem_Icc _)
        ((hF.isDistFun _ _).mem_Icc _) (hM_le_q.trans h_ciric)).trans htri
    exact le_of_tendsto hT_lim (Eventually.of_forall hbound)
  change f p = p
  refine ((hF.eq_iff (f p) p).mp fun t ht ↦ ?_)
  have hiter : ∀ k : ℕ, ∀ {s : ℝ}, 0 < s → F (f p) p (ρ ^ k * s) ≤ F (f p) p s := fun k ↦ by
    induction k with
    | zero => intro s _; simp
    | succ m ih =>
      intro s hs
      rw [pow_succ, mul_assoc]
      have h1 := ih (mul_pos (zero_lt_one.trans hρ) hs)
      have h2 := hstep s hs
      rw [hF.symm p (f p)] at h2
      exact h1.trans h2
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k * t) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hρ).atTop_mul_const ht
  have hlim : Tendsto (fun k : ℕ ↦ F (f p) p (ρ ^ k * t)) atTop (𝓝 1) :=
    (hF.isDistFun (f p) p).tendsto_atTop.comp hpow
  exact le_antisymm ((hF.isDistFun (f p) p).le_one t)
    (le_of_tendsto hlim (Eventually.of_forall fun k ↦ hiter k ht))

/-- **Hadžić–Ćirić fixed-point theorem**: every probabilistic Ćirić quasi-contraction on a
nonempty complete Menger space with a continuous Hadžić $H$-type $t$-norm admits a unique fixed
point. -/
theorem existsUnique_fixedPt {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f) :
    ∃! p : X, Function.IsFixedPt f p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := hC _ (hf.isCauchySeq_iterate hF hHT x₀)
  have hfix : Function.IsFixedPt f p := hf.isFixedPt_of_tauConvergesTo_iterate hF hTc hp
  exact ⟨p, hfix, fun y hy ↦ hf.eq_of_isFixedPt hF hy hfix⟩

/-- Distinguished unique fixed point of a probabilistic Ćirić quasi-contraction. -/
@[expose] noncomputable def fixedPoint {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ}
    {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f) : X :=
  (hf.existsUnique_fixedPt hF hTc hHT hC).choose

lemma fixedPoint_def {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f) :
    hf.fixedPoint hF hTc hHT hC = (hf.existsUnique_fixedPt hF hTc hHT hC).choose := rfl

theorem isFixedPt_fixedPoint {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f) :
    Function.IsFixedPt f (hf.fixedPoint hF hTc hHT hC) :=
  (hf.existsUnique_fixedPt hF hTc hHT hC).choose_spec.1

theorem eq_fixedPoint_of_isFixedPt {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f) {y : X}
    (hy : Function.IsFixedPt f y) : y = hf.fixedPoint hF hTc hHT hC :=
  (hf.existsUnique_fixedPt hF hTc hHT hC).choose_spec.2 y hy

/-- Every Picard orbit of a probabilistic Ćirić quasi-contraction under an $H$-type continuous
$t$-norm $\tau$-converges to its unique fixed point. -/
theorem tauConvergesTo_iterate {X : Type*} [Nonempty X] {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ}
    (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T) (hHT : IsHTypeTNorm T)
    (hC : IsComplete F) {q : ℝ} {f : X → X} (hf : IsProbCiricQuasiContraction F q f)
    (x₀ : X) : TauConvergesTo F (fun n ↦ f^[n] x₀) (hf.fixedPoint hF hTc hHT hC) := by
  obtain ⟨p, hp⟩ := hC _ (hf.isCauchySeq_iterate hF hHT x₀)
  rwa [← hf.eq_fixedPoint_of_isFixedPt hF hTc hHT hC
    (hf.isFixedPt_of_tauConvergesTo_iterate hF hTc hp)]

end IsProbCiricQuasiContraction

/-! ### Chatterjea, Zamfirescu, and Banach Corollaries under $H$-Type $t$-Norms -/

section Corollaries

/-- Every probabilistic Chatterjea contraction on a nonempty complete Menger space with a
continuous Hadžić $H$-type $t$-norm admits a unique fixed point. -/
theorem IsProbChatterjeaContraction.existsUnique_fixedPt {X : Type*} [Nonempty X]
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T)
    (hHT : IsHTypeTNorm T) (hC : IsComplete F) {α : ℝ} {f : X → X}
    (hf : IsProbChatterjeaContraction F α f) : ∃! p : X, Function.IsFixedPt f p :=
  hf.isProbCiricQuasiContraction.existsUnique_fixedPt hF hTc hHT hC

/-- Every probabilistic Zamfirescu contraction on a nonempty complete Menger space with a
continuous Hadžić $H$-type $t$-norm admits a unique fixed point. -/
theorem IsProbZamfirescuContraction.existsUnique_fixedPt {X : Type*} [Nonempty X]
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T)
    (hHT : IsHTypeTNorm T) (hC : IsComplete F) {α β γ : ℝ} {f : X → X}
    (hf : IsProbZamfirescuContraction F α β γ f) : ∃! p : X, Function.IsFixedPt f p :=
  (hf.isProbCiricQuasiContraction hF).existsUnique_fixedPt hF hTc hHT hC

/-- Every probabilistic Banach contraction on a nonempty complete Menger space with a continuous
Hadžić $H$-type $t$-norm admits a unique fixed point. -/
theorem IsProbBanachContraction.existsUnique_fixedPt {X : Type*} [Nonempty X]
    {F : X → X → ℝ → ℝ} {T : ℝ → ℝ → ℝ} (hF : IsMengerSpace F T) (hTc : IsContinuousTNorm T)
    (hHT : IsHTypeTNorm T) (hC : IsComplete F) {α : ℝ} {f : X → X}
    (hf : IsProbBanachContraction F α f) : ∃! p : X, Function.IsFixedPt f p :=
  hf.isProbCiricQuasiContraction.existsUnique_fixedPt hF hTc hHT hC

end Corollaries

/-! ### Separating Witness and $L^p$ Menger Space Model -/

section Models

/-- The discontinuous real step map `kannanDiscontinuousMap` is a probabilistic Kannan contraction
with parameter $1/4$ on `(ℝ, metricDistFun)`. -/
theorem isProbKannanContraction_kannanDiscontinuousMap :
    IsProbKannanContraction (metricDistFun : ℝ → ℝ → ℝ → ℝ) (1 / 4) kannanDiscontinuousMap := by
  refine ⟨by norm_num, by norm_num, fun x y t _ ↦ ?_⟩
  simp only [metricDistFun_apply, unitStepDist_apply]
  by_cases hx : dist x (kannanDiscontinuousMap x) < t / (2 * (1 / 4)) <;>
    by_cases hy : dist y (kannanDiscontinuousMap y) < t / (2 * (1 / 4))
  · have hkan := isKannanContraction_kannanDiscontinuousMap.2.2 x y
    have hmax : max (dist x (kannanDiscontinuousMap x))
        (dist y (kannanDiscontinuousMap y)) < t / (2 * (1 / 4)) := max_lt hx hy
    have hlt : dist (kannanDiscontinuousMap x) (kannanDiscontinuousMap y) < t := by
      have h1 : (1 / 4 : ℝ) * (dist x (kannanDiscontinuousMap x) +
          dist y (kannanDiscontinuousMap y)) ≤ (1 / 4) *
          (2 * max (dist x (kannanDiscontinuousMap x)) (dist y (kannanDiscontinuousMap y))) := by
        nlinarith [le_max_left (dist x (kannanDiscontinuousMap x))
          (dist y (kannanDiscontinuousMap y)),
          le_max_right (dist x (kannanDiscontinuousMap x))
            (dist y (kannanDiscontinuousMap y))]
      have h2 : (1 / 4 : ℝ) *
          (2 * max (dist x (kannanDiscontinuousMap x)) (dist y (kannanDiscontinuousMap y))) <
          t := by
        have hdiv : t / (2 * (1 / 4 : ℝ)) = 2 * t := by ring
        rw [hdiv] at hmax
        linarith
      exact hkan.trans_lt (h1.trans_lt h2)
    simp only [hx, hy, hlt, ↓reduceIte, min_self, le_refl]
  · simp only [hx, hy, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hx, hy, ↓reduceIte]
    split_ifs <;> norm_num
  · simp only [hx, hy, ↓reduceIte]
    split_ifs <;> norm_num

/-- `kannanDiscontinuousMap` is not a probabilistic Banach contraction on `(ℝ, metricDistFun)` for
any parameter $\alpha$. -/
theorem not_isProbBanachContraction_kannanDiscontinuousMap (α : ℝ) :
    ¬ IsProbBanachContraction (metricDistFun : ℝ → ℝ → ℝ → ℝ) α kannanDiscontinuousMap := by
  intro ⟨hα0, hα1, h⟩
  have h1 := h 2 (2 + α / 4) (1 / 3) (by norm_num)
  simp only [metricDistFun_apply, unitStepDist_apply] at h1
  have h2_le : kannanDiscontinuousMap (2 : ℝ) = 0 := by
    rw [kannanDiscontinuousMap_apply]
    simp
  have h2_gt : kannanDiscontinuousMap (2 + α / 4) = -1 / 2 := by
    rw [kannanDiscontinuousMap_apply]
    have hgt : ¬ (2 + α / 4 ≤ 2) := by linarith
    simp [hgt]
  have hd_left : dist (2 : ℝ) (2 + α / 4) = α / 4 := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]; ring
  have hd_right : dist (0 : ℝ) (-1 / 2) = 1 / 2 := by rw [Real.dist_eq]; norm_num
  have hlt_arg : α / 4 < (1 / 3) / α := by
    have hsq : α * α < 1 := by nlinarith
    exact (lt_div_iff₀ hα0).mpr (by linarith)
  have h1_eq : (if dist (2 : ℝ) (2 + α / 4) < (1 / 3) / α then (1 : ℝ) else 0) = 1 := by
    rw [hd_left]
    simp only [hlt_arg, ↓reduceIte]
  have h2_eq :
      (if dist (kannanDiscontinuousMap (2 : ℝ)) (kannanDiscontinuousMap (2 + α / 4)) < 1 / 3
        then (1 : ℝ) else 0) = 0 := by
    rw [h2_le, h2_gt, hd_right]
    norm_num
  rw [h1_eq, h2_eq] at h1
  norm_num at h1

/-- Probabilistic distance function
$F_{X, Y}(t) = \mu(\{\omega : \|X(\omega) - Y(\omega)\| < t\})$ on $L^p(\Omega, E)$. -/
@[expose] noncomputable def lpDistFun {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure Ω) (X Y : Lp E p μ) (t : ℝ) : ℝ :=
  probDistFun μ (fun ω ↦ ‖X ω - Y ω‖) t

lemma lpDistFun_def {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure Ω) (X Y : Lp E p μ) (t : ℝ) :
    lpDistFun p μ X Y t = probDistFun μ (fun ω ↦ ‖X ω - Y ω‖) t := rfl

@[simp, grind =]
lemma lpDistFun_apply {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
    (p : ℝ≥0∞) (μ : Measure Ω) (X Y : Lp E p μ) (t : ℝ) :
    lpDistFun p μ X Y t = probDistFun μ (fun ω ↦ ‖X ω - Y ω‖) t := rfl

/-- For any probability space $(\Omega, \mu)$, normed space $E$, and $p \in [1, \infty]$,
$(L^p(\Omega, E), F_{\mathrm{lp}}, T_L)$ is a Menger probabilistic metric space under the
Łukasiewicz $t$-norm `tNormLukasiewicz`. -/
theorem isMengerSpace_lpDistFun_lukasiewicz {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] (p : ℝ≥0∞) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsMengerSpace (lpDistFun p μ : Lp E p μ → Lp E p μ → ℝ → ℝ) tNormLukasiewicz := by
  have hae_meas : ∀ X Y : Lp E p μ, AEMeasurable (fun ω ↦ ‖X ω - Y ω‖) μ := fun X Y ↦
    ((Lp.aestronglyMeasurable X).sub (Lp.aestronglyMeasurable Y)).norm.aemeasurable
  have hcompl_real : ∀ {A : Set Ω}, NullMeasurableSet A μ →
      μ.real A + μ.real Aᶜ = 1 := fun {A} hA ↦ by
    obtain ⟨B, hB_meas, hAB⟩ := hA
    have hAc : Aᶜ =ᵐ[μ] Bᶜ := hAB.compl
    have hadd : μ B + μ Bᶜ = 1 := by
      simpa only [measure_univ] using measure_add_measure_compl hB_meas (μ := μ)
    rw [measureReal_congr hAB, measureReal_congr hAc, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), hadd, ENNReal.toReal_one]
  refine isMengerSpace_iff.mpr ⟨isTNorm_tNormLukasiewicz,
    fun X Y ↦ isDistFun_probDistFun μ (hae_meas X Y), fun X Y ↦ ?_, fun X Y ↦ ?_, fun X Y ↦ ?_,
    fun X Y Z t s _ _ ↦ ?_⟩
  · simp only [lpDistFun_apply, probDistFun_apply]
    have hempty : {ω | ‖X ω - Y ω‖ < (0 : ℝ)} = ∅ := by
      ext ω
      simp [not_lt.mpr (norm_nonneg _)]
    simp [hempty]
  · constructor
    · intro h
      have h0 : ∀ n : ℕ, μ {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖X ω - Y ω‖} = 0 := fun n ↦ by
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        have h1 : lpDistFun p μ X Y (1 / ((n : ℝ) + 1)) = 1 := h _ hpos
        rw [lpDistFun_apply, probDistFun_apply] at h1
        have hset : {ω | 1 / ((n : ℝ) + 1) ≤ ‖X ω - Y ω‖} =
            {ω | ‖X ω - Y ω‖ < 1 / ((n : ℝ) + 1)}ᶜ := by
          ext ω; simp [not_lt]
        have hnm : NullMeasurableSet {ω | ‖X ω - Y ω‖ < 1 / ((n : ℝ) + 1)} μ :=
          nullMeasurableSet_lt (hae_meas X Y) aemeasurable_const
        have hcompl := hcompl_real hnm
        rw [← hset] at hcompl
        have hreal0 : μ.real {ω | 1 / ((n : ℝ) + 1) ≤ ‖X ω - Y ω‖} = 0 := by linarith
        rw [measureReal_def] at hreal0
        exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top μ _)
      have hUnion : {ω | X ω ≠ Y ω} ⊆
          ⋃ n : ℕ, {ω | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖X ω - Y ω‖} := by
        intro ω hω
        have hpos : 0 < ‖X ω - Y ω‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
        exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
      have hnull : μ {ω | X ω ≠ Y ω} = 0 :=
        measure_mono_null hUnion (measure_iUnion_null h0)
      exact Lp.ext (ae_iff.mpr hnull)
    · rintro rfl t ht
      simp only [lpDistFun_apply, probDistFun_apply, sub_self, norm_zero, ht, Set.ofPred_true,
        measureReal_def, measure_univ, ENNReal.toReal_one]
  · ext t
    simp only [lpDistFun_apply, probDistFun_apply, norm_sub_rev]
  · simp only [lpDistFun_apply, tNormLukasiewicz_apply, probDistFun_apply]
    have hnm₁ : NullMeasurableSet {ω | ‖X ω - Y ω‖ < t} μ :=
      nullMeasurableSet_lt (hae_meas X Y) aemeasurable_const
    have hnm₂ : NullMeasurableSet {ω | ‖Y ω - Z ω‖ < s} μ :=
      nullMeasurableSet_lt (hae_meas Y Z) aemeasurable_const
    have hnm₃ : NullMeasurableSet {ω | ‖X ω - Z ω‖ < t + s} μ :=
      nullMeasurableSet_lt (hae_meas X Z) aemeasurable_const
    have hsub : {ω | t + s ≤ ‖X ω - Z ω‖} ⊆
        {ω | t ≤ ‖X ω - Y ω‖} ∪ {ω | s ≤ ‖Y ω - Z ω‖} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      by_contra! hboth
      have htri : ‖X ω - Z ω‖ ≤ ‖X ω - Y ω‖ + ‖Y ω - Z ω‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      linarith
    have heq₁ : {ω | ‖X ω - Y ω‖ < t}ᶜ = {ω | t ≤ ‖X ω - Y ω‖} := by ext ω; simp [not_lt]
    have heq₂ : {ω | ‖Y ω - Z ω‖ < s}ᶜ = {ω | s ≤ ‖Y ω - Z ω‖} := by ext ω; simp [not_lt]
    have heq₃ : {ω | ‖X ω - Z ω‖ < t + s}ᶜ = {ω | t + s ≤ ‖X ω - Z ω‖} := by
      ext ω; simp [not_lt]
    have hc₁ := hcompl_real hnm₁
    have hc₂ := hcompl_real hnm₂
    have hc₃ := hcompl_real hnm₃
    rw [heq₁] at hc₁
    rw [heq₂] at hc₂
    rw [heq₃] at hc₃
    have hmeas_union : μ.real {ω | t + s ≤ ‖X ω - Z ω‖} ≤
        μ.real {ω | t ≤ ‖X ω - Y ω‖} + μ.real {ω | s ≤ ‖Y ω - Z ω‖} :=
      (measureReal_mono hsub).trans (measureReal_union_le _ _)
    have hle1 : μ.real {ω | t + s ≤ ‖X ω - Z ω‖} ≤ 1 := measureReal_le_one
    exact max_le (by linarith) (by linarith)

end Models

/-! ### Contraction Fixed Points on Bundled ProbabilisticMetricSpace -/

section BundledProbabilisticMetricSpace

/-- **Probabilistic Kannan fixed-point theorem on a bundled `PaperLib.ProbabilisticMetricSpace`**:
every probabilistic Kannan contraction on a nonempty complete bundled probabilistic metric space
over a continuous $t$-norm $T$ satisfying `PaperLib.IsLimProbabilisticMetricSpace T X` admits a
unique fixed point. -/
theorem IsProbKannanContraction.existsUnique_fixedPt_of_probabilisticMetricSpace
    (T : PaperLib.ContinuousTNorm) {X : Type*} [Nonempty X]
    [PaperLib.ProbabilisticMetricSpace T X] (hlim : PaperLib.IsLimProbabilisticMetricSpace T X)
    (hC : IsComplete (fun x y : X ↦ toRealDist (ProbabilisticMetricSpace.distProb x y)))
    {α : ℝ} {f : X → X}
    (hf : IsProbKannanContraction
      (fun x y : X ↦ toRealDist (ProbabilisticMetricSpace.distProb x y)) α f) :
    ∃! p : X, Function.IsFixedPt f p :=
  hf.existsUnique_fixedPt (isMengerSpace_of_probabilisticMetricSpace T X hlim)
    (isContinuousTNorm_ofTNorm_iff.mpr T.continuous_toFun) hC

/-- **Hadžić–Ćirić fixed-point theorem on a bundled `PaperLib.ProbabilisticMetricSpace`**:
every probabilistic Ćirić quasi-contraction on a nonempty complete bundled probabilistic metric
space over a continuous $t$-norm $T$ whose real extension `ofTNorm T.toTNorm` is of Hadžić
$H$-type, satisfying `PaperLib.IsLimProbabilisticMetricSpace T X`, admits a unique fixed point. -/
theorem IsProbCiricQuasiContraction.existsUnique_fixedPt_of_probabilisticMetricSpace
    (T : PaperLib.ContinuousTNorm) {X : Type*} [Nonempty X]
    [PaperLib.ProbabilisticMetricSpace T X] (hlim : PaperLib.IsLimProbabilisticMetricSpace T X)
    (hHT : IsHTypeTNorm (ofTNorm T.toTNorm))
    (hC : IsComplete (fun x y : X ↦ toRealDist (ProbabilisticMetricSpace.distProb x y)))
    {q : ℝ} {f : X → X}
    (hf : IsProbCiricQuasiContraction
      (fun x y : X ↦ toRealDist (ProbabilisticMetricSpace.distProb x y)) q f) :
    ∃! p : X, Function.IsFixedPt f p :=
  hf.existsUnique_fixedPt (isMengerSpace_of_probabilisticMetricSpace T X hlim)
    (isContinuousTNorm_ofTNorm_iff.mpr T.continuous_toFun) hHT hC

end BundledProbabilisticMetricSpace

end PaperLib.ProbabilisticMetric
