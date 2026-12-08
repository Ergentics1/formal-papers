module

public import PaperLib.Analysis.Normed.ProbabilisticNorm.Basic
public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic

/-!
# George–Veeramani Fuzzy Metric Spaces

This module develops the foundational axiomatization of fuzzy metric spaces in the sense of George
and Veeramani (with zero boundary value at $t = 0$) over canonical continuous triangular norms
(`PaperLib.TNorm.IsContinuous`), together with the asymptotic-one condition as $t \to \infty$,
standard fuzzy metrics induced by metric spaces, and the discrete-threshold fuzzy metric witness
on `Bool`:

1. **Fuzzy metric predicate and API**: `PaperLib.FuzzyMetric.IsFuzzyMetricSpace`, projection laws
   (`pos_of_pos`, `eq_one_iff_of_pos`, `eq_one_iff`, `self_of_pos`, `symm`, `triangle`,
   `continuousOn_time`), monotonicity-in-time and strict separation laws (`monotoneOn_time`,
   `lt_one_of_ne`, `ne_one_of_ne`, `of_le`), and non-existence of an identically zero fuzzy metric
   on any nonempty carrier.
2. **Bundled fuzzy metric spaces**: `PaperLib.FuzzyMetric.FuzzyMetricSpace` (carrying
   `tNorm : TNorm` with continuity proof `PaperLib.TNorm.IsContinuous tNorm`), `CoeFun` coercion,
   extensionality, conversion `ofIsFuzzyMetricSpace`, and `@[simp]` evaluation lemmas.
3. **Asymptotic-one condition and canonical examples**: `PaperLib.FuzzyMetric.HasAsymptoticOne`,
   the standard metric-induced fuzzy metric `PaperLib.FuzzyMetric.ofMetricFun` (valid for every
   `T : TNorm`), and the discrete-threshold fuzzy metric
   `PaperLib.FuzzyMetric.discreteThresholdFun` with `PaperLib.FuzzyMetric.discreteThresholdSpace`
   on `Bool` failing `HasAsymptoticOne`.

## Main declarations

- `PaperLib.FuzzyMetric.IsFuzzyMetricSpace`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.pos_of_pos`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.eq_one_iff_of_pos`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.monotoneOn_time`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.lt_one_of_ne`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.ne_one_of_ne`,
  `PaperLib.FuzzyMetric.IsFuzzyMetricSpace.of_le`,
  `PaperLib.FuzzyMetric.not_isFuzzyMetricSpace_const_zero`.
- `PaperLib.FuzzyMetric.FuzzyMetricSpace`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.ofIsFuzzyMetricSpace`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.isFuzzyMetricSpace`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.isContinuousTNorm`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.pos_of_pos`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.eq_one_iff_of_pos`,
  `PaperLib.FuzzyMetric.FuzzyMetricSpace.lt_one_of_ne`.
- `PaperLib.FuzzyMetric.HasAsymptoticOne`, `PaperLib.FuzzyMetric.ofMetricFun`,
  `PaperLib.FuzzyMetric.isFuzzyMetricSpace_ofMetricFun`,
  `PaperLib.FuzzyMetric.hasAsymptoticOne_ofMetricFun`,
  `PaperLib.FuzzyMetric.ofMetricSpace`, `PaperLib.FuzzyMetric.realProductSpace`.
- `PaperLib.FuzzyMetric.discreteThresholdFun`,
  `PaperLib.FuzzyMetric.isFuzzyMetricSpace_discreteThresholdFun`,
  `PaperLib.FuzzyMetric.not_hasAsymptoticOne_discreteThresholdFun`,
  `PaperLib.FuzzyMetric.discreteThresholdSpace`.

## References

- A. George and P. Veeramani, *On some results in fuzzy metric spaces*, Fuzzy Sets and Systems
  64 (1994), 395–399, DOI: 10.1016/0165-0114(94)90162-7.
- M. Grabiec, *Fixed points in fuzzy metric spaces*, Fuzzy Sets and Systems 27 (1988), 385–389,
  DOI: 10.1016/0165-0114(88)90064-4.
- E. P. Klement, R. Mesiar, and E. Pap, *Triangular Norms*, Trends in Logic, Kluwer Academic
  Publishers, Dordrecht, 2000, DOI: 10.1007/978-94-015-9540-7.
- O. Hadžić and E. Pap, *Fixed Point Theory in Probabilistic Metric Spaces*, Kluwer Academic
  Publishers, Dordrecht, 2001, DOI: 10.1007/978-94-017-1560-7.
-/

public section

namespace PaperLib.FuzzyMetric

/-! ### George–Veeramani Fuzzy Metric Spaces -/

section Predicate

variable {X : Type*}

/-- A mapping $M : X \times X \times \mathbb{R} \to [0, 1]$ together with a triangular norm $T$
forms a George–Veeramani fuzzy metric on $X$ (extended with zero boundary value at $t = 0$) if:
(0) $M(x, y, 0) = 0$;
(1) $M(x, y, t) > 0$ for all $t > 0$;
(2) $M(x, y, t) = 1 \iff x = y$ for all $t > 0$;
(3) $M(x, y, t) = M(y, x, t)$ for all $t \in \mathbb{R}$;
(4) $T(M(x, y, t), M(y, z, s)) \le M(x, z, t + s)$ for all $t, s > 0$;
(5) $t \mapsto M(x, y, t)$ is continuous on $(0, \infty)$. -/
@[expose]
def IsFuzzyMetricSpace (M : X → X → ℝ → unitInterval) (T : TNorm) : Prop :=
  (∀ x y : X, M x y 0 = 0) ∧
    (∀ x y : X, ∀ t : ℝ, 0 < t → 0 < M x y t) ∧
    (∀ x y : X, ∀ t : ℝ, 0 < t → (M x y t = 1 ↔ x = y)) ∧
    (∀ x y : X, ∀ t : ℝ, M x y t = M y x t) ∧
    (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s → T (M x y t) (M y z s) ≤ M x z (t + s)) ∧
    (∀ x y : X, ContinuousOn (fun t : ℝ ↦ (M x y t : ℝ)) (Set.Ioi 0))

/-- Definitional unfolding of `PaperLib.FuzzyMetric.IsFuzzyMetricSpace`. -/
lemma isFuzzyMetricSpace_def (M : X → X → ℝ → unitInterval) (T : TNorm) :
    IsFuzzyMetricSpace M T =
      ((∀ x y : X, M x y 0 = 0) ∧
        (∀ x y : X, ∀ t : ℝ, 0 < t → 0 < M x y t) ∧
        (∀ x y : X, ∀ t : ℝ, 0 < t → (M x y t = 1 ↔ x = y)) ∧
        (∀ x y : X, ∀ t : ℝ, M x y t = M y x t) ∧
        (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s →
          T (M x y t) (M y z s) ≤ M x z (t + s)) ∧
        (∀ x y : X, ContinuousOn (fun t : ℝ ↦ (M x y t : ℝ)) (Set.Ioi 0))) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.IsFuzzyMetricSpace`. -/
@[grind =]
lemma isFuzzyMetricSpace_iff {M : X → X → ℝ → unitInterval} {T : TNorm} :
    IsFuzzyMetricSpace M T ↔
      (∀ x y : X, M x y 0 = 0) ∧
        (∀ x y : X, ∀ t : ℝ, 0 < t → 0 < M x y t) ∧
        (∀ x y : X, ∀ t : ℝ, 0 < t → (M x y t = 1 ↔ x = y)) ∧
        (∀ x y : X, ∀ t : ℝ, M x y t = M y x t) ∧
        (∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s →
          T (M x y t) (M y z s) ≤ M x z (t + s)) ∧
        (∀ x y : X, ContinuousOn (fun t : ℝ ↦ (M x y t : ℝ)) (Set.Ioi 0)) := Iff.rfl

/-- At time $t = 0$, any fuzzy metric evaluates to $0$. -/
lemma IsFuzzyMetricSpace.zero_time {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y : X) : M x y 0 = 0 := hM.1 x y

/-- George–Veeramani positivity: at any positive time $t > 0$, a fuzzy metric is strictly
positive. -/
lemma IsFuzzyMetricSpace.pos_of_pos {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y : X) {t : ℝ} (ht : 0 < t) : 0 < M x y t :=
  hM.2.1 x y t ht

/-- George–Veeramani identity of indiscernibles: at each positive time $t > 0$,
$M(x, y, t) = 1 \iff x = y$. -/
lemma IsFuzzyMetricSpace.eq_one_iff_of_pos {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) {x y : X} {t : ℝ} (ht : 0 < t) : M x y t = 1 ↔ x = y :=
  hM.2.2.1 x y t ht

/-- Global identity of indiscernibles for a fuzzy metric: $M(x, y, t) = 1$ for all $t > 0$ iff
$x = y$. -/
lemma IsFuzzyMetricSpace.eq_one_iff {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) {x y : X} : (∀ t : ℝ, 0 < t → M x y t = 1) ↔ x = y :=
  ⟨fun h ↦ (hM.eq_one_iff_of_pos zero_lt_one).mp (h 1 zero_lt_one),
    fun h _ ht ↦ (hM.eq_one_iff_of_pos ht).mpr h⟩

/-- At identical points and positive time $t > 0$, a fuzzy metric equals $1$. -/
lemma IsFuzzyMetricSpace.self_of_pos {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x : X) {t : ℝ} (ht : 0 < t) : M x x t = 1 :=
  (hM.eq_one_iff_of_pos ht).mpr rfl

/-- Symmetry of a fuzzy metric in its spatial arguments. -/
lemma IsFuzzyMetricSpace.symm {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y : X) (t : ℝ) : M x y t = M y x t := hM.2.2.2.1 x y t

/-- Fuzzy triangle inequality for positive times $t, s > 0$. -/
lemma IsFuzzyMetricSpace.triangle {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y z : X) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    T (M x y t) (M y z s) ≤ M x z (t + s) := hM.2.2.2.2.1 x y z t s ht hs

/-- Continuity of $t \mapsto M(x, y, t)$ on $(0, \infty)$. -/
lemma IsFuzzyMetricSpace.continuousOn_time {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y : X) :
    ContinuousOn (fun t : ℝ ↦ (M x y t : ℝ)) (Set.Ioi 0) := hM.2.2.2.2.2 x y

/-- Monotonicity in time on $(0, \infty)$: if $0 < t \le s$, then $M(x, y, t) \le M(x, y, s)$. -/
theorem IsFuzzyMetricSpace.monotoneOn_time {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) (x y : X) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    M x y t ≤ M x y s := by
  rcases hts.eq_or_lt with rfl | hlt
  · exact le_rfl
  · have hδ : 0 < s - t := sub_pos.mpr hlt
    have htri := hM.triangle x y y ht hδ
    rw [hM.self_of_pos y hδ, T.one_right, add_sub_cancel] at htri
    exact htri

/-- At distinct points and every positive time $t > 0$, a George–Veeramani fuzzy metric is
strictly less than $1$. -/
theorem IsFuzzyMetricSpace.lt_one_of_ne {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) {x y : X} (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) :
    M x y t < 1 :=
  lt_of_le_of_ne (unitInterval.le_one _) fun h ↦ hxy ((hM.eq_one_iff_of_pos ht).mp h)

/-- Distinct points admit a positive time at which the fuzzy metric is strictly less than $1$. -/
theorem IsFuzzyMetricSpace.ne_one_of_ne {M : X → X → ℝ → unitInterval} {T : TNorm}
    (hM : IsFuzzyMetricSpace M T) {x y : X} (hxy : x ≠ y) : ∃ t > 0, M x y t < 1 :=
  ⟨1, zero_lt_one, hM.lt_one_of_ne hxy zero_lt_one⟩

/-- Strengthening monotonicity in the t-norm: if $T_1 \le T_2$ and $(M, T_2)$ is a fuzzy metric,
then $(M, T_1)$ is also a fuzzy metric. -/
theorem IsFuzzyMetricSpace.of_le {M : X → X → ℝ → unitInterval} {T₁ T₂ : TNorm}
    (hM : IsFuzzyMetricSpace M T₂) (hT : T₁ ≤ T₂) : IsFuzzyMetricSpace M T₁ := by
  refine ⟨hM.zero_time, fun x y _ ht ↦ hM.pos_of_pos x y ht,
    fun _ _ _ ht ↦ hM.eq_one_iff_of_pos ht, hM.symm, fun x y z t s ht hs ↦ ?_,
    hM.continuousOn_time⟩
  exact (hT (M x y t) (M y z s)).trans (hM.triangle x y z ht hs)

/-- On any nonempty type, the identically zero map fails to be a fuzzy metric for any t-norm. -/
theorem not_isFuzzyMetricSpace_const_zero [Nonempty X] (T : TNorm) :
    ¬ IsFuzzyMetricSpace (fun (_ _ : X) (_ : ℝ) ↦ (0 : unitInterval)) T := by
  intro hM; obtain ⟨x⟩ := ‹Nonempty X›; exact zero_ne_one (hM.self_of_pos x zero_lt_one)

end Predicate

/-! ### Bundled Fuzzy Metric Space Structure -/

/-- Bundled structure of a fuzzy metric space $(X, M, T)$ with a continuous triangular norm $T$
and a fuzzy metric $M : X \times X \times \mathbb{R} \to [0, 1]$ satisfying the George–Veeramani
axioms (with $M(x, y, 0) = 0$). -/
structure FuzzyMetricSpace (X : Type*) where
  /-- The underlying degree-of-nearness function $M(x, y, t) \in [0, 1]$. -/
  toFun : X → X → ℝ → unitInterval
  /-- The continuous triangular norm governing the triangle inequality. -/
  tNorm : TNorm
  /-- Continuity of the triangular norm `tNorm`. -/
  continuous_tNorm' : PaperLib.TNorm.IsContinuous tNorm
  /-- Zero boundary condition at $t = 0$. -/
  zero_time' : ∀ x y : X, toFun x y 0 = 0
  /-- George–Veeramani strict positivity at positive times $t > 0$. -/
  pos_of_pos' : ∀ x y : X, ∀ t : ℝ, 0 < t → 0 < toFun x y t
  /-- George–Veeramani identity of indiscernibles at each positive time $t > 0$. -/
  eq_one_iff_of_pos' : ∀ x y : X, ∀ t : ℝ, 0 < t → (toFun x y t = 1 ↔ x = y)
  /-- Symmetry in the spatial arguments. -/
  symm' : ∀ x y : X, ∀ t : ℝ, toFun x y t = toFun y x t
  /-- Triangle inequality with respect to `tNorm`. -/
  triangle' : ∀ x y z : X, ∀ t s : ℝ, 0 < t → 0 < s →
    tNorm (toFun x y t) (toFun y z s) ≤ toFun x z (t + s)
  /-- Continuity in the time parameter on $(0, \infty)$. -/
  continuousOn_time' : ∀ x y : X, ContinuousOn (fun t : ℝ ↦ (toFun x y t : ℝ)) (Set.Ioi 0)

namespace FuzzyMetricSpace

section API

variable {X : Type*}

/-- Underlying curried function of a bundled fuzzy metric space. -/
@[expose, coe]
def coeFn (F : FuzzyMetricSpace X) : X → X → ℝ → unitInterval := F.toFun

/-- Coercion of a bundled `FuzzyMetricSpace X` to `X → X → ℝ → unitInterval`. -/
instance instCoeFun : CoeFun (FuzzyMetricSpace X) (fun _ ↦ X → X → ℝ → unitInterval) where
  coe := coeFn

/-- The raw `toFun` projection agrees with the function coercion. -/
@[simp, grind =]
lemma toFun_eq_coe (F : FuzzyMetricSpace X) : F.toFun = ⇑F := rfl

/-- Two bundled fuzzy metric spaces are equal iff they agree pointwise and share the same t-norm. -/
@[ext]
lemma ext {F₁ F₂ : FuzzyMetricSpace X} (hfun : ∀ x y t, F₁ x y t = F₂ x y t)
    (hT : F₁.tNorm = F₂.tNorm) : F₁ = F₂ := by
  cases F₁; cases F₂; congr; funext x y t; exact hfun x y t

/-- Construct a bundled `FuzzyMetricSpace X` from a function satisfying `IsFuzzyMetricSpace` and a
continuous t-norm. -/
@[expose]
def ofIsFuzzyMetricSpace (M : X → X → ℝ → unitInterval) (T : TNorm)
    (hM : IsFuzzyMetricSpace M T) (hT : PaperLib.TNorm.IsContinuous T) : FuzzyMetricSpace X where
  toFun := M
  tNorm := T
  continuous_tNorm' := hT
  zero_time' := hM.1
  pos_of_pos' := hM.2.1
  eq_one_iff_of_pos' := hM.2.2.1
  symm' := hM.2.2.2.1
  triangle' := hM.2.2.2.2.1
  continuousOn_time' := hM.2.2.2.2.2

/-- Evaluating `FuzzyMetricSpace.ofIsFuzzyMetricSpace` recovers the underlying function $M$. -/
@[simp, grind =]
lemma ofIsFuzzyMetricSpace_apply (M : X → X → ℝ → unitInterval) (T : TNorm)
    (hM : IsFuzzyMetricSpace M T) (hT : PaperLib.TNorm.IsContinuous T) (x y : X) (t : ℝ) :
    ofIsFuzzyMetricSpace M T hM hT x y t = M x y t := rfl

/-- The t-norm of `FuzzyMetricSpace.ofIsFuzzyMetricSpace` is the supplied t-norm $T$. -/
@[simp, grind =]
lemma ofIsFuzzyMetricSpace_tNorm (M : X → X → ℝ → unitInterval) (T : TNorm)
    (hM : IsFuzzyMetricSpace M T) (hT : PaperLib.TNorm.IsContinuous T) :
    (ofIsFuzzyMetricSpace M T hM hT).tNorm = T := rfl

/-- Every bundled `FuzzyMetricSpace X` satisfies `IsFuzzyMetricSpace` with its t-norm. -/
lemma isFuzzyMetricSpace (F : FuzzyMetricSpace X) : IsFuzzyMetricSpace F F.tNorm :=
  ⟨F.zero_time', F.pos_of_pos', F.eq_one_iff_of_pos', F.symm', F.triangle',
    F.continuousOn_time'⟩

/-- Every bundled `FuzzyMetricSpace X` carries a continuous t-norm. -/
lemma isContinuousTNorm (F : FuzzyMetricSpace X) : PaperLib.TNorm.IsContinuous F.tNorm :=
  F.continuous_tNorm'

/-- At $t = 0$, any bundled fuzzy metric space evaluates to $0$. -/
@[simp, grind =]
lemma zero_time (F : FuzzyMetricSpace X) (x y : X) : F x y 0 = 0 := F.zero_time' x y

/-- George–Veeramani positivity for a bundled fuzzy metric space: $F(x, y, t) > 0$ for $t > 0$. -/
lemma pos_of_pos (F : FuzzyMetricSpace X) (x y : X) {t : ℝ} (ht : 0 < t) : 0 < F x y t :=
  F.pos_of_pos' x y t ht

/-- George–Veeramani identity of indiscernibles for a bundled fuzzy metric space:
$F(x, y, t) = 1 \iff x = y$ for each $t > 0$. -/
lemma eq_one_iff_of_pos (F : FuzzyMetricSpace X) {x y : X} {t : ℝ} (ht : 0 < t) :
    F x y t = 1 ↔ x = y := F.eq_one_iff_of_pos' x y t ht

/-- Global identity of indiscernibles for a bundled fuzzy metric space. -/
lemma eq_one_iff (F : FuzzyMetricSpace X) {x y : X} :
    (∀ t : ℝ, 0 < t → F x y t = 1) ↔ x = y :=
  F.isFuzzyMetricSpace.eq_one_iff

/-- At identical points and positive time $t > 0$, a bundled fuzzy metric space equals $1$. -/
@[simp]
lemma self_of_pos (F : FuzzyMetricSpace X) (x : X) {t : ℝ} (ht : 0 < t) : F x x t = 1 :=
  F.isFuzzyMetricSpace.self_of_pos x ht

/-- Symmetry of a bundled fuzzy metric space in its spatial arguments. -/
lemma symm (F : FuzzyMetricSpace X) (x y : X) (t : ℝ) : F x y t = F y x t := F.symm' x y t

/-- Fuzzy triangle inequality for a bundled fuzzy metric space. -/
lemma triangle (F : FuzzyMetricSpace X) (x y z : X) {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    F.tNorm (F x y t) (F y z s) ≤ F x z (t + s) := F.triangle' x y z t s ht hs

/-- Time continuity on $(0, \infty)$ for a bundled fuzzy metric space. -/
lemma continuousOn_time (F : FuzzyMetricSpace X) (x y : X) :
    ContinuousOn (fun t : ℝ ↦ (F x y t : ℝ)) (Set.Ioi 0) := F.continuousOn_time' x y

/-- Monotonicity in time on $(0, \infty)$ for a bundled fuzzy metric space. -/
lemma monotoneOn_time (F : FuzzyMetricSpace X) (x y : X) {t s : ℝ} (ht : 0 < t) (hts : t ≤ s) :
    F x y t ≤ F x y s := F.isFuzzyMetricSpace.monotoneOn_time x y ht hts

/-- Distinct points in a bundled fuzzy metric space satisfy $F(x, y, t) < 1$ for every $t > 0$. -/
lemma lt_one_of_ne (F : FuzzyMetricSpace X) {x y : X} (hxy : x ≠ y) {t : ℝ} (ht : 0 < t) :
    F x y t < 1 := F.isFuzzyMetricSpace.lt_one_of_ne hxy ht

/-- Distinct points in a bundled fuzzy metric space admit $t > 0$ with $F(x, y, t) < 1$. -/
lemma ne_one_of_ne (F : FuzzyMetricSpace X) {x y : X} (hxy : x ≠ y) : ∃ t > 0, F x y t < 1 :=
  F.isFuzzyMetricSpace.ne_one_of_ne hxy

end API

end FuzzyMetricSpace

/-! ### Asymptotic-One Condition -/

section AsymptoticOne

variable {X : Type*}

/-- A fuzzy metric function $M : X \times X \times \mathbb{R} \to [0, 1]$ satisfies the
asymptotic-one condition if $\lim_{t \to \infty} M(x, y, t) = 1$ for all $x, y \in X$. -/
@[expose]
def HasAsymptoticOne (M : X → X → ℝ → unitInterval) : Prop :=
  ∀ x y : X, Filter.Tendsto (fun t : ℝ ↦ (M x y t : ℝ)) Filter.atTop (nhds 1)

/-- Definitional unfolding of `PaperLib.FuzzyMetric.HasAsymptoticOne`. -/
lemma hasAsymptoticOne_def (M : X → X → ℝ → unitInterval) :
    HasAsymptoticOne M =
      (∀ x y : X, Filter.Tendsto (fun t : ℝ ↦ (M x y t : ℝ)) Filter.atTop (nhds 1)) := rfl

/-- Unfolding characterization of `PaperLib.FuzzyMetric.HasAsymptoticOne`. -/
@[grind =]
lemma hasAsymptoticOne_iff {M : X → X → ℝ → unitInterval} :
    HasAsymptoticOne M ↔
      ∀ x y : X, Filter.Tendsto (fun t : ℝ ↦ (M x y t : ℝ)) Filter.atTop (nhds 1) := Iff.rfl

end AsymptoticOne

/-! ### Standard Metric-Induced Fuzzy Metric -/

section InducedMetric

variable {X : Type*}

/-- The standard fuzzy metric induced by a pseudometric $d(x, y) = \mathrm{dist}(x, y)$:
$M_d(x, y, t) = \frac{t}{t + d(x, y)}$ for $t > 0$ and $M_d(x, y, t) = 0$ for $t \le 0$. -/
@[expose]
noncomputable def ofMetricFun [PseudoMetricSpace X] (x y : X) (t : ℝ) : unitInterval :=
  if ht : 0 < t then
    ⟨t / (t + dist x y), unitInterval.div_mem ht.le (add_nonneg ht.le dist_nonneg)
      (le_add_of_nonneg_right dist_nonneg)⟩
  else 0

/-- For $t > 0$, the standard metric-induced fuzzy metric equals $t / (t + \mathrm{dist}(x, y))$. -/
lemma ofMetricFun_of_pos [PseudoMetricSpace X] (x y : X) {t : ℝ} (ht : 0 < t) :
    (ofMetricFun x y t : ℝ) = t / (t + dist x y) := by
  dsimp only [ofMetricFun]; split_ifs; rfl

/-- For $t \le 0$, the standard metric-induced fuzzy metric vanishes. -/
lemma ofMetricFun_of_nonpos [PseudoMetricSpace X] (x y : X) {t : ℝ} (ht : t ≤ 0) :
    ofMetricFun x y t = 0 := by
  have hnt : ¬ 0 < t := not_lt_of_ge ht
  dsimp only [ofMetricFun]; split_ifs; rfl

/-- At $t = 0$, the standard metric-induced fuzzy metric vanishes. -/
@[simp]
lemma ofMetricFun_zero [PseudoMetricSpace X] (x y : X) : ofMetricFun x y 0 = 0 :=
  ofMetricFun_of_nonpos x y le_rfl

private lemma ofMetricFun_triangle_le [PseudoMetricSpace X] (x y z : X) {t s : ℝ}
    (ht : 0 < t) (hs : 0 < s) :
    min (ofMetricFun x y t) (ofMetricFun y z s) ≤ ofMetricFun x z (t + s) := by
  have hts : 0 < t + s := add_pos ht hs
  have hda : 0 < t + dist x y := add_pos_of_pos_of_nonneg ht dist_nonneg
  have hdb : 0 < s + dist y z := add_pos_of_pos_of_nonneg hs dist_nonneg
  have hdc : 0 < t + s + dist x z := add_pos_of_pos_of_nonneg hts dist_nonneg
  have htri : dist x z ≤ dist x y + dist y z := dist_triangle x y z
  rw [min_le_iff]
  by_cases h : dist x z * t ≤ dist x y * (t + s)
  · left; rw [← Subtype.coe_le_coe, ofMetricFun_of_pos x y ht, ofMetricFun_of_pos x z hts,
      div_le_div_iff₀ hda hdc]; linarith
  · right
    have hmul : dist x z * (t + s) ≤ (dist x y + dist y z) * (t + s) :=
      mul_le_mul_of_nonneg_right htri hts.le
    rw [← Subtype.coe_le_coe, ofMetricFun_of_pos y z hs, ofMetricFun_of_pos x z hts,
      div_le_div_iff₀ hdb hdc]; linarith

/-- For any metric space $(X, \mathrm{dist})$ and any triangular norm $T$, the standard induced
function `ofMetricFun` satisfies `IsFuzzyMetricSpace (ofMetricFun (X := X)) T`. -/
theorem isFuzzyMetricSpace_ofMetricFun [MetricSpace X] (T : TNorm) :
    IsFuzzyMetricSpace (ofMetricFun (X := X)) T := by
  refine ⟨ofMetricFun_zero, fun x y t ht ↦ ?_,
    fun x y t ht ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩,
    fun x y t ↦ ?_, fun x y z t s ht hs ↦ ?_, fun x y ↦ ?_⟩
  · rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero, ofMetricFun_of_pos x y ht]
    exact div_pos ht (add_pos_of_pos_of_nonneg ht dist_nonneg)
  · have h1 := congrArg Subtype.val h
    rw [ofMetricFun_of_pos x y ht] at h1
    have hpos : (0 : ℝ) < t + dist x y := add_pos_of_pos_of_nonneg ht dist_nonneg
    have hmul := (div_eq_one_iff_eq hpos.ne').mp h1
    exact dist_eq_zero.mp (by linarith)
  · subst h; apply Subtype.ext
    rw [ofMetricFun_of_pos x x ht, dist_self, add_zero, div_self ht.ne']; rfl
  · by_cases ht : 0 < t
    · apply Subtype.ext; rw [ofMetricFun_of_pos x y ht, ofMetricFun_of_pos y x ht, dist_comm]
    · have hle : t ≤ 0 := le_of_not_gt ht
      rw [ofMetricFun_of_nonpos x y hle, ofMetricFun_of_nonpos y x hle]
  · exact (T.le_min _ _).trans (ofMetricFun_triangle_le x y z ht hs)
  · have hcont : ContinuousOn (fun t : ℝ ↦ t / (t + dist x y)) (Set.Ioi 0) :=
      continuousOn_id.div (continuousOn_id.add continuousOn_const) fun t ht ↦
        (add_pos_of_pos_of_nonneg ht dist_nonneg).ne'
    exact hcont.congr fun t ht ↦ ofMetricFun_of_pos x y ht

/-- The standard metric-induced fuzzy metric satisfies the asymptotic-one condition on any
pseudometric space. -/
theorem hasAsymptoticOne_ofMetricFun [PseudoMetricSpace X] :
    HasAsymptoticOne (ofMetricFun (X := X)) := by
  intro x y
  have hev : (fun t : ℝ ↦ (ofMetricFun x y t : ℝ)) =ᶠ[Filter.atTop]
      fun t : ℝ ↦ 1 - dist x y / (t + dist x y) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    rw [ofMetricFun_of_pos x y ht]
    have hpos : (t + dist x y) ≠ 0 := (add_pos_of_pos_of_nonneg ht dist_nonneg).ne'
    field_simp; ring
  refine Filter.Tendsto.congr' hev.symm ?_
  have hadd : Filter.Tendsto (fun t : ℝ ↦ t + dist x y) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right Filter.atTop (dist x y) Filter.tendsto_id
  have hinv : Filter.Tendsto (fun t : ℝ ↦ (t + dist x y)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hadd
  have hdiv : Filter.Tendsto (fun t : ℝ ↦ dist x y / (t + dist x y)) Filter.atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  simpa using tendsto_const_nhds.sub hdiv

/-- The bundled fuzzy metric space on a metric space $X$ induced by the standard fuzzy metric
`ofMetricFun` and a continuous triangular norm $T$. -/
@[expose]
noncomputable def ofMetricSpace [MetricSpace X] (T : TNorm)
    (hT : PaperLib.TNorm.IsContinuous T) : FuzzyMetricSpace X :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace (ofMetricFun (X := X)) T
    (isFuzzyMetricSpace_ofMetricFun T) hT

/-- Evaluating `ofMetricSpace` recovers `ofMetricFun`. -/
@[simp, grind =]
lemma ofMetricSpace_apply [MetricSpace X] (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T)
    (x y : X) (t : ℝ) : ofMetricSpace T hT x y t = ofMetricFun x y t := rfl

/-- The t-norm of `ofMetricSpace T hT` is $T$. -/
@[simp, grind =]
lemma ofMetricSpace_tNorm [MetricSpace X] (T : TNorm) (hT : PaperLib.TNorm.IsContinuous T) :
    (ofMetricSpace (X := X) T hT).tNorm = T := rfl

/-- The standard metric-induced fuzzy metric space on $\mathbb{R}$ with the product t-norm. -/
@[expose]
noncomputable def realProductSpace : FuzzyMetricSpace ℝ :=
  ofMetricSpace TNorm.product PaperLib.TNorm.isContinuous_product

/-- `realProductSpace` satisfies `HasAsymptoticOne`. -/
theorem hasAsymptoticOne_realProductSpace : HasAsymptoticOne realProductSpace :=
  hasAsymptoticOne_ofMetricFun

end InducedMetric

/-! ### Discrete-Threshold Fuzzy Metric -/

section DiscreteThreshold

/-- The discrete-threshold fuzzy metric on a type $X$ with decidable equality:
$1$ if $t > 0$ and $x = y$, $1/2$ if $t > 0$ and $x \neq y$, and $0$ if $t \le 0$. -/
@[expose]
noncomputable def discreteThresholdFun (X : Type*) [DecidableEq X]
    (x y : X) (t : ℝ) : unitInterval :=
  if 0 < t then if x = y then 1 else ⟨1 / 2, by norm_num⟩ else 0

/-- For $t \le 0$, `discreteThresholdFun` vanishes. -/
lemma discreteThresholdFun_of_nonpos {X : Type*} [DecidableEq X] (x y : X) {t : ℝ}
    (ht : t ≤ 0) : discreteThresholdFun X x y t = 0 := by
  have hnt : ¬ 0 < t := not_lt_of_ge ht
  dsimp only [discreteThresholdFun]; split_ifs; rfl

/-- At $t = 0$, `discreteThresholdFun` vanishes. -/
@[simp]
lemma discreteThresholdFun_zero {X : Type*} [DecidableEq X] (x y : X) :
    discreteThresholdFun X x y 0 = 0 := discreteThresholdFun_of_nonpos x y le_rfl

/-- At identical points and $t > 0$, `discreteThresholdFun` equals $1$. -/
@[simp]
lemma discreteThresholdFun_self_of_pos {X : Type*} [DecidableEq X] (x : X) {t : ℝ}
    (ht : 0 < t) : discreteThresholdFun X x x t = 1 := by
  dsimp only [discreteThresholdFun]; split_ifs with h
  exacts [rfl, absurd rfl h]

/-- At distinct points and $t > 0$, `discreteThresholdFun` equals $1/2$. -/
lemma discreteThresholdFun_of_pos_of_ne {X : Type*} [DecidableEq X] {x y : X} {t : ℝ}
    (ht : 0 < t) (hxy : x ≠ y) : discreteThresholdFun X x y t = ⟨1 / 2, by norm_num⟩ := by
  dsimp only [discreteThresholdFun]; split_ifs; rfl

/-- Real-valued coercion of `discreteThresholdFun` at distinct points and $t > 0$. -/
lemma coe_discreteThresholdFun_of_pos_of_ne {X : Type*} [DecidableEq X] {x y : X} {t : ℝ}
    (ht : 0 < t) (hxy : x ≠ y) : (discreteThresholdFun X x y t : ℝ) = 1 / 2 := by
  rw [discreteThresholdFun_of_pos_of_ne ht hxy]

/-- For any type $X$ with decidable equality and any triangular norm $T$, `discreteThresholdFun X`
satisfies `IsFuzzyMetricSpace (discreteThresholdFun X) T`. -/
theorem isFuzzyMetricSpace_discreteThresholdFun {X : Type*} [DecidableEq X] (T : TNorm) :
    IsFuzzyMetricSpace (discreteThresholdFun X) T := by
  refine ⟨discreteThresholdFun_zero, fun x y t ht ↦ ?_,
    fun x y t ht ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun x y t ↦ ?_,
    fun x y z t s ht hs ↦ ?_, fun x y ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; rw [discreteThresholdFun_self_of_pos x ht]; exact zero_lt_one
    · rw [← Subtype.coe_lt_coe, Set.Icc.coe_zero, coe_discreteThresholdFun_of_pos_of_ne ht hxy]
      norm_num
  · by_contra hxy
    have h1 := congrArg Subtype.val h
    rw [coe_discreteThresholdFun_of_pos_of_ne ht hxy] at h1
    norm_num at h1
  · subst h; exact discreteThresholdFun_self_of_pos x ht
  · by_cases ht : 0 < t
    · by_cases hxy : x = y
      · subst hxy; simp only [discreteThresholdFun_self_of_pos x ht]
      · rw [discreteThresholdFun_of_pos_of_ne ht hxy,
          discreteThresholdFun_of_pos_of_ne ht (Ne.symm hxy)]
    · have hle : t ≤ 0 := le_of_not_gt ht
      rw [discreteThresholdFun_of_nonpos x y hle, discreteThresholdFun_of_nonpos y x hle]
  · have hts : 0 < t + s := add_pos ht hs
    by_cases hxz : x = z
    · subst hxz; rw [discreteThresholdFun_self_of_pos x hts]; exact unitInterval.le_one _
    · have hmin : min (discreteThresholdFun X x y t) (discreteThresholdFun X y z s) ≤
          discreteThresholdFun X x z (t + s) := by
        rw [discreteThresholdFun_of_pos_of_ne hts hxz, min_le_iff]
        by_cases hxy : x = y
        · right; rw [discreteThresholdFun_of_pos_of_ne hs (hxy ▸ hxz)]
        · left; rw [discreteThresholdFun_of_pos_of_ne ht hxy]
      exact (T.le_min _ _).trans hmin
  · by_cases hxy : x = y
    · subst hxy
      refine (continuousOn_const (c := (1 : ℝ))).congr fun t ht ↦ ?_
      rw [discreteThresholdFun_self_of_pos x ht]; rfl
    · refine (continuousOn_const (c := (1 / 2 : ℝ))).congr fun t ht ↦ ?_
      exact coe_discreteThresholdFun_of_pos_of_ne ht hxy

/-- On any nontrivial type $X$, `discreteThresholdFun X` fails the asymptotic-one condition. -/
theorem not_hasAsymptoticOne_discreteThresholdFun {X : Type*} [DecidableEq X] [Nontrivial X] :
    ¬ HasAsymptoticOne (discreteThresholdFun X) := by
  intro h; rcases exists_pair_ne X with ⟨x, y, hxy⟩
  have hev : (fun t : ℝ ↦ (discreteThresholdFun X x y t : ℝ)) =ᶠ[Filter.atTop]
      fun _ ↦ (1 / 2 : ℝ) := by
    filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
    exact coe_discreteThresholdFun_of_pos_of_ne ht hxy
  have heq : (1 : ℝ) = 1 / 2 :=
    tendsto_nhds_unique ((h x y).congr' hev) (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  norm_num at heq

/-- Bundled discrete-threshold fuzzy metric space on `Bool` equipped with the Gödel t-norm. -/
@[expose]
noncomputable def discreteThresholdSpace : FuzzyMetricSpace Bool :=
  FuzzyMetricSpace.ofIsFuzzyMetricSpace (discreteThresholdFun Bool) TNorm.godel
    (isFuzzyMetricSpace_discreteThresholdFun TNorm.godel) PaperLib.TNorm.isContinuous_godel

/-- Evaluating `discreteThresholdSpace` recovers `discreteThresholdFun Bool`. -/
@[simp, grind =]
lemma discreteThresholdSpace_apply (x y : Bool) (t : ℝ) :
    discreteThresholdSpace x y t = discreteThresholdFun Bool x y t := rfl

/-- The t-norm of `discreteThresholdSpace` is `TNorm.godel`. -/
@[simp, grind =]
lemma discreteThresholdSpace_tNorm : discreteThresholdSpace.tNorm = TNorm.godel := rfl

/-- `discreteThresholdSpace` does not satisfy `HasAsymptoticOne`. -/
theorem not_hasAsymptoticOne_discreteThresholdSpace :
    ¬ HasAsymptoticOne discreteThresholdSpace := not_hasAsymptoticOne_discreteThresholdFun

end DiscreteThreshold

end PaperLib.FuzzyMetric
