module

public import PaperLib.Topology.BMetricSpace.Basic
public import PaperLib.Topology.MetricSpace.GMetricSpace.SymmetricGMetric

import Mathlib.Tactic

/-!
# Sedghi–Shobe–Aliouche $S$-Metric Spaces

This module develops the foundational theory of Sedghi–Shobe–Aliouche $S$-metric spaces $(X, S)$,
their induced two-point $b$-metric structure of constant $2$, bridges from metric spaces and
symmetric $G$-metrics/$g$-metrics, and separating witnesses:

1. **$S$-metrics and elementary properties**: `PaperLib.SMetric.IsSMetric`,
   `PaperLib.SMetric.isSMetric_def`, `PaperLib.SMetric.isSMetric_iff`, nonnegativity, diagonal
   vanishing and positivity, automatic two-point symmetry `PaperLib.SMetric.IsSMetric.symm_self`,
   asymmetric two-point triangle bounds `PaperLib.SMetric.IsSMetric.pair_triangle_le` and
   `PaperLib.SMetric.IsSMetric.pair_triangle_le'`, constant-$2$ $b$-metric embedding
   `PaperLib.SMetric.IsSMetric.isBMetric_two`, injective pullback
   `PaperLib.SMetric.IsSMetric.restrict`, positive scaling `PaperLib.SMetric.IsSMetric.const_mul`,
   and the zero obstruction `PaperLib.SMetric.not_isSMetric_const_zero`.
2. **Metric and $G$-metric/$g$-metric bridges**: `PaperLib.SMetric.fromMetricSum`,
   `PaperLib.SMetric.fromMetricMax`, and embeddings from symmetric Mustafa–Sims $G$-metrics
   (`PaperLib.SMetric.isSMetric_of_isMustafaSimsGMetric`) and symmetric order-$2$ Choi–Kim–Yang
   $g$-metrics (`PaperLib.SMetric.isSMetric_of_isGMetric_two`).
3. **Separating witnesses**: `PaperLib.SMetric.not_isMustafaSimsGMetric_fromMetricSum_real`,
   `PaperLib.SMetric.not_isSMetric_asymMustafaSims`, and the real hub $S$-metric
   `PaperLib.SMetric.hubSMetric` whose two-point function is a $b$-metric with constant $2$ failing
   the ordinary metric triangle inequality (`PaperLib.SMetric.not_isBMetric_one_hubSMetric`).

## Main definitions

- `PaperLib.SMetric.IsSMetric`: Sedghi–Shobe–Aliouche $S$-metric predicate on a carrier `X`.
- `PaperLib.SMetric.fromMetricSum`, `PaperLib.SMetric.fromMetricMax`: metric-sum and metric-max
  $S$-metric constructions.
- `PaperLib.SMetric.hubSMetric`: real hub $S$-metric whose induced two-point function fails the
  ordinary metric triangle inequality.

## Main results

- `PaperLib.SMetric.isSMetric_def`, `PaperLib.SMetric.isSMetric_iff`,
  `PaperLib.SMetric.IsSMetric.nonneg`, `PaperLib.SMetric.IsSMetric.eq_zero_iff`,
  `PaperLib.SMetric.IsSMetric.self`, `PaperLib.SMetric.IsSMetric.pos_of_ne`,
  `PaperLib.SMetric.IsSMetric.pos_of_pair_ne`, `PaperLib.SMetric.IsSMetric.pair_eq_zero_iff`,
  `PaperLib.SMetric.IsSMetric.triangle`, `PaperLib.SMetric.IsSMetric.symm_self`,
  `PaperLib.SMetric.IsSMetric.pair_triangle_le`, `PaperLib.SMetric.IsSMetric.pair_triangle_le'`,
  `PaperLib.SMetric.IsSMetric.isBMetric_two`, `PaperLib.SMetric.IsSMetric.restrict`,
  `PaperLib.SMetric.IsSMetric.const_mul`, `PaperLib.SMetric.not_isSMetric_const_zero`.
- `PaperLib.SMetric.fromMetricSum_def`, `PaperLib.SMetric.fromMetricSum_apply`,
  `PaperLib.SMetric.fromMetricSum_self_eq`, `PaperLib.SMetric.isSMetric_fromMetricSum`,
  `PaperLib.SMetric.fromMetricMax_def`, `PaperLib.SMetric.fromMetricMax_apply`,
  `PaperLib.SMetric.fromMetricMax_self_eq`, `PaperLib.SMetric.isSMetric_fromMetricMax`.
- `PaperLib.SMetric.isSMetric_of_isMustafaSimsGMetric`,
  `PaperLib.SMetric.isSMetric_of_isGMetric_two`.
- `PaperLib.SMetric.not_isMustafaSimsGMetric_fromMetricSum_real`,
  `PaperLib.SMetric.not_isSMetric_asymMustafaSims`, `PaperLib.SMetric.hubSMetric_def`,
  `PaperLib.SMetric.hubSMetric_self`, `PaperLib.SMetric.hubSMetric_zero_left`,
  `PaperLib.SMetric.hubSMetric_pair_ne_zero`, `PaperLib.SMetric.isSMetric_hubSMetric`,
  `PaperLib.SMetric.not_isBMetric_one_hubSMetric`.

## References

- I. A. Bakhtin, *Contracting mapping principle in an almost metric space*, Funktsional'nyi Analiz
  30 (1989), 26–37.
- S. Czerwik, *Contraction mappings in $b$-metric spaces*, Acta Mathematica et Informatica
  Universitatis Ostraviensis 1 (1993), 5–11.
- A. Granas and J. Dugundji, *Fixed Point Theory*, Springer, New York, 2003,
  DOI: 10.1007/978-0-387-21593-8.
- J. R. Munkres, *Topology*, Prentice Hall, 2000, ISBN 0-13-181629-2.
- Z. Mustafa and B. Sims, *A new approach to generalized metric spaces*, J. Nonlinear Convex Anal.
  7 (2006), no. 2, 289–297.
- K. Prudhvi, *Fixed Point Theorems in $S$-Metric Spaces*, Universal Journal of Computational
  Mathematics (2015), DOI: 10.13189/ujcmj.2015.030201.
- S. Sedghi and N. V. Dung, *Fixed point theorems on $S$-metric spaces*, Matematički Vesnik
  (2014), no. 255, 113–124.
- S. Sedghi, N. Shobe, and A. Aliouche, *A generalization of fixed point theorems in $S$-metric
  spaces*, Matematički Vesnik 64 (2012), no. 249, 258–266.

## Tags

S-metric space, generalized metric space, b-metric space, G-metric space, Sedghi–Shobe–Aliouche
-/

public section

namespace PaperLib.SMetric

/-! ### Definition and Elementary Properties -/

section Basic

variable {X : Type*}

/-- A function $S : X \times X \times X \to \mathbb{R}$ is a Sedghi–Shobe–Aliouche *$S$-metric*
on $X$ if $S(x, y, z) \ge 0$, $S(x, y, z) = 0 \iff x = y \land y = z$, and
$S(x, y, z) \le S(x, x, a) + S(y, y, a) + S(z, z, a)$ for all $x, y, z, a \in X$. -/
@[expose]
def IsSMetric {X : Type*} (S : X → X → X → ℝ) : Prop :=
  (∀ x y z, 0 ≤ S x y z) ∧
    (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
    ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a

/-- Definitional unfolding of `PaperLib.SMetric.IsSMetric`. -/
lemma isSMetric_def (S : X → X → X → ℝ) :
    IsSMetric S =
      ((∀ x y z, 0 ≤ S x y z) ∧
        (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a) := rfl

/-- Unfolding characterization of `PaperLib.SMetric.IsSMetric`. -/
@[grind =]
lemma isSMetric_iff {S : X → X → X → ℝ} :
    IsSMetric S ↔
      (∀ x y z, 0 ≤ S x y z) ∧
        (∀ x y z, S x y z = 0 ↔ x = y ∧ y = z) ∧
        ∀ x y z a, S x y z ≤ S x x a + S y y a + S z z a := Iff.rfl

/-- Every $S$-metric takes nonnegative values. -/
lemma IsSMetric.nonneg {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z : X) :
    0 ≤ S x y z :=
  hS.1 x y z

/-- An $S$-metric vanishes at $(x, y, z)$ if and only if $x = y$ and $y = z$. -/
lemma IsSMetric.eq_zero_iff {S : X → X → X → ℝ} (hS : IsSMetric S) {x y z : X} :
    S x y z = 0 ↔ x = y ∧ y = z :=
  hS.2.1 x y z

/-- Diagonal vanishing of an $S$-metric: $S(x, x, x) = 0$ for all $x \in X$. -/
lemma IsSMetric.self {S : X → X → X → ℝ} (hS : IsSMetric S) (x : X) :
    S x x x = 0 :=
  hS.eq_zero_iff.mpr ⟨rfl, rfl⟩

/-- Any triple $(x, y, z)$ with $\neg(x = y \land y = z)$ has strictly positive $S$-value. -/
lemma IsSMetric.pos_of_ne {S : X → X → X → ℝ} (hS : IsSMetric S) {x y z : X}
    (hne : ¬ (x = y ∧ y = z)) : 0 < S x y z :=
  lt_of_le_of_ne (hS.nonneg x y z) (Ne.symm (mt hS.eq_zero_iff.mp hne))

/-- Distinct points $x \ne y$ have strictly positive two-point $S$-value $S(x, x, y) > 0$. -/
lemma IsSMetric.pos_of_pair_ne {S : X → X → X → ℝ} (hS : IsSMetric S) {x y : X}
    (hxy : x ≠ y) : 0 < S x x y :=
  hS.pos_of_ne fun h ↦ hxy h.2

/-- Two-point zero characterization: $S(x, x, y) = 0$ if and only if $x = y$. -/
lemma IsSMetric.pair_eq_zero_iff {S : X → X → X → ℝ} (hS : IsSMetric S) {x y : X} :
    S x x y = 0 ↔ x = y :=
  hS.eq_zero_iff.trans ⟨fun h ↦ h.2, fun h ↦ ⟨rfl, h⟩⟩

/-- Anchor triangle inequality of an $S$-metric:
$S(x, y, z) \le S(x, x, a) + S(y, y, a) + S(z, z, a)$. -/
lemma IsSMetric.triangle {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z a : X) :
    S x y z ≤ S x x a + S y y a + S z z a :=
  hS.2.2 x y z a

/-- Automatic two-point symmetry of an $S$-metric: $S(x, x, y) = S(y, y, x)$ for all
$x, y \in X$. -/
theorem IsSMetric.symm_self {S : X → X → X → ℝ} (hS : IsSMetric S) (x y : X) :
    S x x y = S y y x := by
  refine le_antisymm ?_ ?_
  · have htri := hS.triangle x x y x
    rw [hS.self x] at htri
    linarith
  · have htri := hS.triangle y y x y
    rw [hS.self y] at htri
    linarith

/-- Two-point relaxed triangle inequality placing weight $2$ on the first step:
$S(x, x, z) \le 2\,S(x, x, y) + S(y, y, z)$. -/
theorem IsSMetric.pair_triangle_le {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z : X) :
    S x x z ≤ 2 * S x x y + S y y z := by
  have htri := hS.triangle x x z y
  rw [hS.symm_self z y] at htri
  linarith

/-- Asymmetric two-point relaxed triangle inequality placing unit weight on the first step:
$S(x, x, z) \le S(x, x, y) + 2\,S(y, y, z)$. -/
theorem IsSMetric.pair_triangle_le' {S : X → X → X → ℝ} (hS : IsSMetric S) (x y z : X) :
    S x x z ≤ S x x y + 2 * S y y z := by
  rw [hS.symm_self x z, hS.symm_self x y, hS.symm_self y z]
  linarith [hS.pair_triangle_le z y x]

/-- Every $S$-metric induces a Bakhtin–Czerwik $b$-metric of constant $s = 2$ via
$(x, y) \mapsto S(x, x, y)$. -/
theorem IsSMetric.isBMetric_two {S : X → X → X → ℝ} (hS : IsSMetric S) :
    BMetric.IsBMetric 2 (fun x y ↦ S x x y) := by
  refine ⟨by norm_num, fun x y ↦ hS.nonneg x x y, fun _ _ ↦ hS.pair_eq_zero_iff,
    hS.symm_self, fun x y z ↦ ?_⟩
  have h1 := hS.pair_triangle_le x z y
  have h2 := hS.nonneg z z y
  linarith

/-- Pulling back an $S$-metric along an injective map $f : Y \to X$ yields an $S$-metric on
$Y$. -/
theorem IsSMetric.restrict {Y : Type*} {S : X → X → X → ℝ} (hS : IsSMetric S)
    {f : Y → X} (hf : Function.Injective f) :
    IsSMetric (fun x y z ↦ S (f x) (f y) (f z)) := by
  refine ⟨fun x y z ↦ hS.nonneg _ _ _, fun x y z ↦ ?_, fun x y z a ↦ hS.triangle _ _ _ _⟩
  rw [hS.eq_zero_iff]
  exact ⟨fun ⟨hxy, hyz⟩ ↦ ⟨hf hxy, hf hyz⟩, fun ⟨hxy, hyz⟩ ↦ ⟨congrArg f hxy, congrArg f hyz⟩⟩

/-- Scaling an $S$-metric by a strictly positive real constant $c > 0$ preserves
`PaperLib.SMetric.IsSMetric`. -/
theorem IsSMetric.const_mul {S : X → X → X → ℝ} (hS : IsSMetric S) {c : ℝ} (hc : 0 < c) :
    IsSMetric (fun x y z ↦ c * S x y z) := by
  refine ⟨fun x y z ↦ mul_nonneg hc.le (hS.nonneg x y z), fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · rw [mul_eq_zero, or_iff_right hc.ne', hS.eq_zero_iff]
  · have htri := mul_le_mul_of_nonneg_left (hS.triangle x y z a) hc.le
    linarith

/-- On any nontrivial carrier, the identically zero function is not an $S$-metric. -/
theorem not_isSMetric_const_zero [Nontrivial X] :
    ¬ IsSMetric (fun _ _ _ : X ↦ (0 : ℝ)) := by
  intro hS
  rcases exists_pair_ne X with ⟨x, y, hxy⟩
  exact hxy (hS.pair_eq_zero_iff.mp rfl)

end Basic

/-! ### Metric, Mustafa–Sims $G$-Metric, and Order-$2$ $g$-Metric Bridges -/

section Bridges

variable {X : Type*}

/-- Metric-sum $S$-metric construction: $(x, y, z) \mapsto d(x, z) + d(y, z)$. -/
@[expose]
def fromMetricSum (d : X → X → ℝ) (x y z : X) : ℝ := d x z + d y z

/-- Definitional unfolding of `PaperLib.SMetric.fromMetricSum`. -/
lemma fromMetricSum_def (d : X → X → ℝ) (x y z : X) :
    fromMetricSum d x y z = d x z + d y z := rfl

/-- Pointwise evaluation formula for `PaperLib.SMetric.fromMetricSum`. -/
@[grind =]
lemma fromMetricSum_apply (d : X → X → ℝ) (x y z : X) :
    fromMetricSum d x y z = d x z + d y z := rfl

/-- Two-point evaluation of `PaperLib.SMetric.fromMetricSum`:
$S_{\mathrm{sum}}(x, x, y) = 2\,d(x, y)$. -/
lemma fromMetricSum_self_eq (d : X → X → ℝ) (x y : X) :
    fromMetricSum d x x y = 2 * d x y := by
  rw [fromMetricSum_apply, two_mul]

/-- On any metric space $(X, \mathrm{dist})$, `PaperLib.SMetric.fromMetricSum dist` is an
$S$-metric on $X$. -/
theorem isSMetric_fromMetricSum [MetricSpace X] :
    IsSMetric (fromMetricSum (dist : X → X → ℝ)) := by
  refine ⟨fun x y z ↦ add_nonneg dist_nonneg dist_nonneg, fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · simp only [fromMetricSum_apply]
    rw [add_eq_zero_iff_of_nonneg dist_nonneg dist_nonneg, dist_eq_zero, dist_eq_zero]
    exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx.trans hy.symm, hy⟩, fun ⟨hx, hy⟩ ↦ ⟨hx.trans hy, hy⟩⟩
  · simp only [fromMetricSum_apply]
    have h1 : dist x z ≤ dist x a + dist z a := by
      simpa [dist_comm a z] using dist_triangle x a z
    have h2 : dist y z ≤ dist y a + dist z a := by
      simpa [dist_comm a z] using dist_triangle y a z
    have hxa : 0 ≤ dist x a := dist_nonneg
    have hya : 0 ≤ dist y a := dist_nonneg
    linarith

/-- Metric-max $S$-metric construction: $(x, y, z) \mapsto \max\{d(x, z), d(y, z)\}$. -/
@[expose]
def fromMetricMax (d : X → X → ℝ) (x y z : X) : ℝ := max (d x z) (d y z)

/-- Definitional unfolding of `PaperLib.SMetric.fromMetricMax`. -/
lemma fromMetricMax_def (d : X → X → ℝ) (x y z : X) :
    fromMetricMax d x y z = max (d x z) (d y z) := rfl

/-- Pointwise evaluation formula for `PaperLib.SMetric.fromMetricMax`. -/
@[grind =]
lemma fromMetricMax_apply (d : X → X → ℝ) (x y z : X) :
    fromMetricMax d x y z = max (d x z) (d y z) := rfl

/-- Two-point evaluation of `PaperLib.SMetric.fromMetricMax`:
$S_{\max}(x, x, y) = d(x, y)$. -/
lemma fromMetricMax_self_eq (d : X → X → ℝ) (x y : X) :
    fromMetricMax d x x y = d x y := by
  rw [fromMetricMax_apply, max_self]

/-- On any metric space $(X, \mathrm{dist})$, `PaperLib.SMetric.fromMetricMax dist` is an
$S$-metric on $X$. -/
theorem isSMetric_fromMetricMax [MetricSpace X] :
    IsSMetric (fromMetricMax (dist : X → X → ℝ)) := by
  refine ⟨fun x y z ↦ le_max_of_le_left dist_nonneg, fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · simp only [fromMetricMax_apply]
    constructor
    · intro h
      have h1 : dist x z ≤ 0 := (le_max_left _ _).trans h.le
      have h2 : dist y z ≤ 0 := (le_max_right _ _).trans h.le
      have hxz : x = z := dist_le_zero.mp h1
      have hyz : y = z := dist_le_zero.mp h2
      exact ⟨hxz.trans hyz.symm, hyz⟩
    · rintro ⟨rfl, rfl⟩
      simp only [dist_self, max_self]
  · simp only [fromMetricMax_apply, max_self]
    have h1 : dist x z ≤ dist x a + dist z a := by
      simpa [dist_comm a z] using dist_triangle x a z
    have h2 : dist y z ≤ dist y a + dist z a := by
      simpa [dist_comm a z] using dist_triangle y a z
    have hxa : 0 ≤ dist x a := dist_nonneg
    have hya : 0 ≤ dist y a := dist_nonneg
    exact max_le (by linarith) (by linarith)

/-- Every symmetric Mustafa–Sims $G$-metric (satisfying $G(x, x, y) = G(y, y, x)$ for all
$x, y \in X$) is an $S$-metric on $X$. -/
theorem isSMetric_of_isMustafaSimsGMetric {G : X → X → X → ℝ}
    (hG : PaperLib.GMetric.IsMustafaSimsGMetric G) (hsym : ∀ x y, G x x y = G y y x) :
    IsSMetric G := by
  refine ⟨hG.nonneg, fun _ _ _ ↦ hG.eq_zero_iff, fun x y z a ↦ ?_⟩
  have h1 : G x y z ≤ G x a a + G a y z := hG.rect_ineq x y z a
  have h2 : G a y z ≤ G y a a + G a a z := by
    rw [hG.symm_yxz a y z]
    exact hG.rect_ineq y a z a
  have hx : G x a a = G x x a := (hG.symm_yzx x a a).trans (hsym a x)
  have hy : G y a a = G y y a := (hG.symm_yzx y a a).trans (hsym a y)
  have hz : G a a z = G z z a := hsym a z
  linarith

/-- Every symmetric Choi–Kim–Yang order-$2$ $g$-metric (satisfying
$g(x, x, y) = g(y, y, x)$ for all $x, y \in X$) induces an $S$-metric via
$(x, y, z) \mapsto g(x, y, z)$. -/
theorem isSMetric_of_isGMetric_two {g : (Fin 3 → X) → ℝ} (hg : PaperLib.GMetric.IsGMetric 2 g)
    (hsym : ∀ x y, g ![x, x, y] = g ![y, y, x]) :
    IsSMetric (fun x y z ↦ g ![x, y, z]) :=
  isSMetric_of_isMustafaSimsGMetric hg.isMustafaSimsGMetric hsym

end Bridges

/-! ### Separating Witnesses -/

section Witnesses

/-- On $\mathbb{R}$, `PaperLib.SMetric.fromMetricSum dist` is an $S$-metric that is not a
Mustafa–Sims $G$-metric, because
$S_{\mathrm{sum}}(0, 0, 1) = 2 \ne 1 = S_{\mathrm{sum}}(0, 1, 0)$. -/
theorem not_isMustafaSimsGMetric_fromMetricSum_real :
    ¬ PaperLib.GMetric.IsMustafaSimsGMetric (fromMetricSum (dist : ℝ → ℝ → ℝ)) := by
  intro hG
  have hsym := hG.symm_xzy (0 : ℝ) 0 1
  norm_num [fromMetricSum_apply, Real.dist_eq] at hsym

/-- The asymmetric Mustafa–Sims $G$-metric `PaperLib.GMetric.asymMustafaSims` on `Bool` is not
an $S$-metric, since it violates two-point symmetry $S(x, x, y) = S(y, y, x)$. -/
theorem not_isSMetric_asymMustafaSims :
    ¬ IsSMetric PaperLib.GMetric.asymMustafaSims := by
  intro hS
  have hsym := hS.symm_self false true
  simp only [PaperLib.GMetric.asymMustafaSims_false_false_true,
    PaperLib.GMetric.asymMustafaSims_true_true_false] at hsym
  norm_num at hsym

/-- Real hub $S$-metric on $\mathbb{R}$ assigning `0` when $x = y = z$, `3` when $x = y$ with
$x \ne 0$, $z \ne 0$, and $x \ne z$, and `1` otherwise. Its induced two-point function is a
$b$-metric with constant $2$ failing the ordinary metric triangle inequality. -/
@[expose]
noncomputable def hubSMetric (x y z : ℝ) : ℝ :=
  if x = y ∧ y = z then 0 else if x = y ∧ x ≠ 0 ∧ z ≠ 0 then 3 else 1

/-- Definitional unfolding of `PaperLib.SMetric.hubSMetric`. -/
lemma hubSMetric_def (x y z : ℝ) :
    hubSMetric x y z =
      if x = y ∧ y = z then 0 else if x = y ∧ x ≠ 0 ∧ z ≠ 0 then 3 else 1 := rfl

/-- Diagonal vanishing of `PaperLib.SMetric.hubSMetric`. -/
@[simp]
lemma hubSMetric_self (x : ℝ) : hubSMetric x x x = 0 := by
  simp [hubSMetric_def]

/-- Left-hub evaluation of `PaperLib.SMetric.hubSMetric`:
$S_{\mathrm{hub}}(0, 0, z) = 1$ whenever $z \ne 0$. -/
lemma hubSMetric_zero_left {z : ℝ} (hz : z ≠ 0) : hubSMetric 0 0 z = 1 := by
  simp [hubSMetric_def, hz.symm]

/-- Off-hub distinct pair evaluation of `PaperLib.SMetric.hubSMetric`:
$S_{\mathrm{hub}}(x, x, z) = 3$ whenever $x \ne 0$, $z \ne 0$, and $x \ne z$. -/
lemma hubSMetric_pair_ne_zero {x z : ℝ} (hx : x ≠ 0) (hz : z ≠ 0) (hxz : x ≠ z) :
    hubSMetric x x z = 3 := by
  simp [hubSMetric_def, hx, hz, hxz]

private lemma hubSMetric_nonneg (x y z : ℝ) : 0 ≤ hubSMetric x y z := by
  rw [hubSMetric_def]
  split_ifs <;> norm_num

private lemma one_le_hubSMetric_of_ne {u v : ℝ} (huv : u ≠ v) : 1 ≤ hubSMetric u u v := by
  rw [hubSMetric_def]
  split_ifs with h1 h2
  · exact absurd h1.2 huv
  · norm_num
  · norm_num

/-- `PaperLib.SMetric.hubSMetric` is an $S$-metric on $\mathbb{R}$. -/
theorem isSMetric_hubSMetric : IsSMetric hubSMetric := by
  refine ⟨hubSMetric_nonneg, fun x y z ↦ ?_, fun x y z a ↦ ?_⟩
  · rw [hubSMetric_def]
    split_ifs with h1 h2
    · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
    · exact ⟨fun h ↦ by norm_num at h, fun h ↦ absurd h h1⟩
  · by_cases hxyz : x = y ∧ y = z
    · rw [hxyz.1, hxyz.2, hubSMetric_self]
      exact add_nonneg (add_nonneg (hubSMetric_nonneg _ _ _) (hubSMetric_nonneg _ _ _))
        (hubSMetric_nonneg _ _ _)
    · by_cases h3 : x = y ∧ x ≠ 0 ∧ z ≠ 0
      · rcases h3 with ⟨rfl, hx0, hz0⟩
        have hxz : x ≠ z := fun h ↦ hxyz ⟨rfl, h⟩
        rw [hubSMetric_pair_ne_zero hx0 hz0 hxz]
        by_cases ha0 : a = 0
        · subst ha0
          have hx1 : 1 ≤ hubSMetric x x 0 := one_le_hubSMetric_of_ne hx0
          have hz1 : 1 ≤ hubSMetric z z 0 := one_le_hubSMetric_of_ne hz0
          linarith
        · by_cases hxa : x = a
          · have hza : z ≠ a := fun h ↦ hxz (hxa.trans h.symm)
            rw [hubSMetric_pair_ne_zero hz0 ha0 hza]
            linarith [hubSMetric_nonneg x x a]
          · rw [hubSMetric_pair_ne_zero hx0 ha0 hxa]
            linarith [hubSMetric_nonneg z z a]
      · have h1 : hubSMetric x y z = 1 := by simp [hubSMetric_def, hxyz, h3]
        rw [h1]
        have hne : x ≠ a ∨ y ≠ a ∨ z ≠ a := by
          by_contra hall
          push Not at hall
          exact hxyz ⟨hall.1.trans hall.2.1.symm, hall.2.1.trans hall.2.2.symm⟩
        rcases hne with hxa | hya | hza
        · linarith [one_le_hubSMetric_of_ne hxa, hubSMetric_nonneg y y a, hubSMetric_nonneg z z a]
        · linarith [one_le_hubSMetric_of_ne hya, hubSMetric_nonneg x x a, hubSMetric_nonneg z z a]
        · linarith [one_le_hubSMetric_of_ne hza, hubSMetric_nonneg x x a, hubSMetric_nonneg y y a]

/-- The two-point distance $(x, y) \mapsto S_{\mathrm{hub}}(x, x, y)$ fails to be a $b$-metric of
constant $1$ (that is, fails the ordinary metric triangle inequality), witnessing that $S$-metrics
need not induce ordinary metrics on the diagonal pair $(x, x, y)$. -/
theorem not_isBMetric_one_hubSMetric :
    ¬ BMetric.IsBMetric 1 (fun x y ↦ hubSMetric x x y) := by
  intro hd
  have htri := hd.triangle 1 2 0
  rw [hd.symm 1 0, hubSMetric_pair_ne_zero one_ne_zero two_ne_zero (by norm_num),
    hubSMetric_zero_left one_ne_zero, hubSMetric_zero_left two_ne_zero] at htri
  norm_num at htri

end Witnesses

end PaperLib.SMetric
