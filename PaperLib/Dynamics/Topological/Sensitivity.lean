module

public import PaperLib.Topology.Homeomorph.Conjugacy

import Mathlib.Topology.MetricSpace.PiNat

/-!
# Cofinite Sensitivity, Equicontinuous Points, and Compact Invariance

This module develops equicontinuous points, positive topological transitivity, metric sensitivity,
and cofinite sensitivity for discrete-time dynamical systems $T : X \to X$ on uniform and
pseudometric spaces, establishes the hierarchy from cofinite sensitivity to sensitivity and empty
equicontinuity loci, proves invariance under uniform equivalences, compact-space topological
conjugacies, and compatible metrics on compact spaces, and gives `[Nontrivial]` separation
witnesses on `Bool` and `ℕ → Bool`.

## Main declarations

- `Dynamics.equicontinuousPts`: the set of equicontinuous points of $(T^[n])_{n \in \mathbb{N}}$,
  together with `Dynamics.mem_equicontinuousPts_metric_iff` and
  `Dynamics.equicontinuous_iff_equicontinuousPts_eq_univ`.
- `Dynamics.IsPosTopologicallyTransitive`: positive-time topological transitivity, with
  `Dynamics.IsPosTopologicallyTransitive.isTopologicallyTransitive` and
  `Dynamics.IsTopologicallyMixing.isPosTopologicallyTransitive`.
- `Dynamics.IsOpenSetSensitiveWith`, `Dynamics.IsOpenSetSensitive`,
  `Dynamics.isOpenSetSensitive_iff_ball`:
  open-set metric sensitivity and its open-ball characterization.
- `Dynamics.smallDiamTimes`, `Dynamics.mem_smallDiamTimes_iff_diam_lt`,
  `Dynamics.IsCofinitelySensitiveWith`, `Dynamics.IsCofinitelySensitive`,
  `Dynamics.isCofinitelySensitiveWith_iff_eventually`:
  extended-diameter small-diameter time sets and cofinite sensitivity.
- `Dynamics.isometry_equicontinuous`: every isometry generates an equicontinuous iterate family.
- `Dynamics.IsCofinitelySensitiveWith.isOpenSetSensitiveWith_half`,
  `Dynamics.IsCofinitelySensitive.isOpenSetSensitive`,
  `Dynamics.IsOpenSetSensitive.equicontinuousPts_eq_empty`,
  `Dynamics.IsCofinitelySensitive.equicontinuousPts_eq_empty`,
  `Dynamics.IsOpenSetSensitive.not_equicontinuous`,
  `Dynamics.IsCofinitelySensitive.not_equicontinuous`:
  implications connecting cofinite sensitivity, open-set sensitivity, equicontinuous points, and
  equicontinuity.
- `Dynamics.equicontinuousPts_image_of_uniformEquiv`,
  `Dynamics.equicontinuous_iff_of_uniformEquiv`,
  `Dynamics.isOpenSetSensitive_iff_of_uniformEquiv`,
  `Dynamics.isCofinitelySensitive_iff_of_uniformEquiv`:
  unconditional invariance under uniform equivalences.
- `Homeomorph.IsTopologicalConjugacy.equicontinuous_iff_of_compactSpace`,
  `Homeomorph.IsTopologicalConjugacy.equicontinuousPts_image_of_compactSpace`,
  `Homeomorph.IsTopologicalConjugacy.equicontinuousPts_eq_empty_iff_of_compactSpace`,
  `Homeomorph.IsTopologicalConjugacy.isOpenSetSensitive_iff_of_compactSpace`,
  `Homeomorph.IsTopologicalConjugacy.isCofinitelySensitive_iff_of_compactSpace`,
  `Homeomorph.IsTopologicalConjugacy.isPosTopologicallyTransitive_iff`:
  compact-space topological conjugacy invariance (and unconditional conjugacy invariance of
  positive topological transitivity).
- `Dynamics.equicontinuous_iff_of_compactSpace_topology_eq`,
  `Dynamics.equicontinuousPts_eq_of_compactSpace_topology_eq`,
  `Dynamics.isOpenSetSensitive_iff_of_compactSpace_topology_eq`,
  `Dynamics.isCofinitelySensitive_iff_of_compactSpace_topology_eq`:
  compatible-metric invariance on compact spaces.
- `Dynamics.exists_nontrivial_isometry_equicontinuous_not_isOpenSetSensitive`,
  `Dynamics.exists_nontrivial_equicontinuous_not_isPosTopologicallyTransitive`,
  `Dynamics.exists_nontrivial_isCofinitelySensitive_and_isPosTopologicallyTransitive`,
  `Dynamics.isCofinitelySensitiveWith_mul_two_real`,
  `Dynamics.isCofinitelySensitive_mul_two_real`:
  concrete `[Nontrivial]` separation witnesses on `Bool`, `ℕ → Bool`, and the unbounded space `ℝ`.
-/

@[expose] public section

namespace Dynamics

section EquicontinuousPts

variable {X : Type*} [UniformSpace X]

/-- The set of equicontinuous points of $T : X \to X$: all $x \in X$ at which the iterate family
$(T^{[n]})_{n \in \mathbb{N}}$ is equicontinuous. -/
def equicontinuousPts (T : X → X) : Set X :=
  {x : X | EquicontinuousAt (fun n : ℕ ↦ T^[n]) x}

/-- Definitional unfolding of `Dynamics.equicontinuousPts`. -/
lemma equicontinuousPts_def (T : X → X) :
    equicontinuousPts T = {x : X | EquicontinuousAt (fun n : ℕ ↦ T^[n]) x} :=
  rfl

/-- Membership characterization of `Dynamics.equicontinuousPts`. -/
@[simp, grind =]
lemma mem_equicontinuousPts_iff {T : X → X} {x : X} :
    x ∈ equicontinuousPts T ↔ EquicontinuousAt (fun n : ℕ ↦ T^[n]) x :=
  Iff.rfl

/-- Global equicontinuity of the iterate family $(T^{[n]})_{n \in \mathbb{N}}$ holds if and only
if every point of $X$ is an equicontinuous point of $T$. -/
theorem equicontinuous_iff_equicontinuousPts_eq_univ {T : X → X} :
    Equicontinuous (fun n : ℕ ↦ T^[n]) ↔ equicontinuousPts T = Set.univ := by
  simp only [Equicontinuous, Set.eq_univ_iff_forall, mem_equicontinuousPts_iff]

end EquicontinuousPts

section EquicontinuousPtsMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Metric $\varepsilon$-$\delta$ characterization of membership in `Dynamics.equicontinuousPts` on
a pseudometric space. -/
theorem mem_equicontinuousPts_metric_iff {T : X → X} {x : X} :
    x ∈ equicontinuousPts T ↔
      ∀ ε > 0, ∃ δ > 0, ∀ y : X, dist y x < δ → ∀ n : ℕ, dist (T^[n] x) (T^[n] y) < ε := by
  rw [mem_equicontinuousPts_iff, Metric.equicontinuousAt_iff]

end EquicontinuousPtsMetric

section PosTopologicallyTransitive

variable {X : Type*} [TopologicalSpace X]

/-- A discrete dynamical system $T : X \to X$ is positively topologically transitive if for every
pair of nonempty open sets $U, V \subseteq X$, there exists $n > 0$ such that
$T^{[n]}(U) \cap V \neq \emptyset$. -/
def IsPosTopologicallyTransitive (T : X → X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
    ∃ n : ℕ, 0 < n ∧ (T^[n] '' U ∩ V).Nonempty

/-- Definitional unfolding of `Dynamics.IsPosTopologicallyTransitive`. -/
lemma isPosTopologicallyTransitive_def (T : X → X) :
    IsPosTopologicallyTransitive T =
      (∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 0 < n ∧ (T^[n] '' U ∩ V).Nonempty) :=
  rfl

/-- Logical characterization of `Dynamics.IsPosTopologicallyTransitive`. -/
@[simp, grind =]
lemma isPosTopologicallyTransitive_iff {T : X → X} :
    IsPosTopologicallyTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 0 < n ∧ (T^[n] '' U ∩ V).Nonempty :=
  Iff.rfl

/-- Preimage characterization of `Dynamics.IsPosTopologicallyTransitive`. -/
theorem isPosTopologicallyTransitive_iff_preimage {T : X → X} :
    IsPosTopologicallyTransitive T ↔
      ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
        ∃ n : ℕ, 0 < n ∧ (U ∩ T^[n] ⁻¹' V).Nonempty := by
  simp only [isPosTopologicallyTransitive_iff, Set.image_inter_nonempty_iff]

/-- Every positively topologically transitive map is topologically transitive. -/
theorem IsPosTopologicallyTransitive.isTopologicallyTransitive {T : X → X}
    (hT : IsPosTopologicallyTransitive T) : IsTopologicallyTransitive T := by
  intro U V hU hUne hV hVne
  obtain ⟨n, _, hn⟩ := hT U V hU hUne hV hVne
  exact ⟨n, hn⟩

/-- Every topologically mixing map is positively topologically transitive. -/
theorem IsTopologicallyMixing.isPosTopologicallyTransitive {T : X → X}
    (hT : IsTopologicallyMixing T) : IsPosTopologicallyTransitive T := by
  intro U V hU hUne hV hVne
  obtain ⟨N, hN⟩ := hT U V hU hUne hV hVne
  exact ⟨N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩

/-- Factor descent of positive topological transitivity along a topological semiconjugacy. -/
theorem IsTopologicalSemiconj.isPosTopologicallyTransitive {Y : Type*} [TopologicalSpace Y]
    {π : X → Y} {f : X → X} {g : Y → Y} (hπ : IsTopologicalSemiconj π f g)
    (hf : IsPosTopologicallyTransitive f) : IsPosTopologicallyTransitive g := by
  rw [isPosTopologicallyTransitive_iff] at hf ⊢
  intro U V hU hUne hV hVne
  obtain ⟨n, hn, _, ⟨x, hxU, rfl⟩, hxV⟩ :=
    hf (π ⁻¹' U) (π ⁻¹' V) (hU.preimage hπ.continuous) (hUne.preimage hπ.surjective)
      (hV.preimage hπ.continuous) (hVne.preimage hπ.surjective)
  exact ⟨n, hn, g^[n] (π x), ⟨π x, hxU, rfl⟩,
    by simpa only [Set.mem_preimage, (hπ.semiconj.iterate_right n).eq x] using hxV⟩

end PosTopologicallyTransitive

section SensitivityDefs

variable {X : Type*} [PseudoMetricSpace X]

/-- Open-set sensitivity with constant $\varepsilon > 0$ on a pseudometric space: every nonempty
open set $U \subseteq X$ contains points $x, y \in U$ separating strictly beyond $\varepsilon$ at
some positive iterate $n > 0$. -/
def IsOpenSetSensitiveWith (ε : ℝ) (T : X → X) : Prop :=
  0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ x ∈ U, ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ ε < dist (T^[n] x) (T^[n] y)

/-- Definitional unfolding of `Dynamics.IsOpenSetSensitiveWith`. -/
lemma isOpenSetSensitiveWith_def (ε : ℝ) (T : X → X) :
    IsOpenSetSensitiveWith ε T =
      (0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x ∈ U, ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ ε < dist (T^[n] x) (T^[n] y)) :=
  rfl

/-- Logical characterization of `Dynamics.IsOpenSetSensitiveWith`. -/
@[simp, grind =]
lemma isOpenSetSensitiveWith_iff {ε : ℝ} {T : X → X} :
    IsOpenSetSensitiveWith ε T ↔
      0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∃ x ∈ U, ∃ y ∈ U, ∃ n : ℕ, 0 < n ∧ ε < dist (T^[n] x) (T^[n] y) :=
  Iff.rfl

/-- The sensitivity constant $\varepsilon$ in `Dynamics.IsOpenSetSensitiveWith` is strictly
positive. -/
lemma IsOpenSetSensitiveWith.pos {ε : ℝ} {T : X → X} (h : IsOpenSetSensitiveWith ε T) : 0 < ε :=
  h.1

/-- Open-set sensitivity of $T : X \to X$ on a pseudometric space: existence of a sensitivity
constant $\varepsilon > 0$. -/
def IsOpenSetSensitive (T : X → X) : Prop :=
  ∃ ε : ℝ, IsOpenSetSensitiveWith ε T

/-- Definitional unfolding of `Dynamics.IsOpenSetSensitive`. -/
lemma isOpenSetSensitive_def (T : X → X) :
    IsOpenSetSensitive T = (∃ ε : ℝ, IsOpenSetSensitiveWith ε T) :=
  rfl

/-- Logical characterization of `Dynamics.IsOpenSetSensitive`. -/
@[simp, grind =]
lemma isOpenSetSensitive_iff {T : X → X} :
    IsOpenSetSensitive T ↔ ∃ ε : ℝ, IsOpenSetSensitiveWith ε T :=
  Iff.rfl

/-- Any `IsOpenSetSensitiveWith ε T` witness gives `IsOpenSetSensitive T`. -/
lemma IsOpenSetSensitiveWith.isOpenSetSensitive {ε : ℝ} {T : X → X}
    (h : IsOpenSetSensitiveWith ε T) : IsOpenSetSensitive T :=
  ⟨ε, h⟩

/-- Monotonicity of `Dynamics.IsOpenSetSensitiveWith` in the threshold constant $\varepsilon$. -/
lemma IsOpenSetSensitiveWith.mono {ε₁ ε₂ : ℝ} {T : X → X} (h : IsOpenSetSensitiveWith ε₂ T)
    (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂) : IsOpenSetSensitiveWith ε₁ T :=
  ⟨hpos, fun U hU hUne ↦
    let ⟨x, hx, y, hy, n, hn, hdist⟩ := h.2 U hU hUne
    ⟨x, hx, y, hy, n, hn, lt_of_le_of_lt hle hdist⟩⟩

/-- Open-ball characterization of `Dynamics.IsOpenSetSensitive`: $T$ is open-set sensitive if and
only if there exists $\delta > 0$ such that every open ball $B(x, r)$ ($r > 0$) contains a point
$y$ separating from $x$ beyond $\delta$ at some positive iterate $n > 0$. -/
theorem isOpenSetSensitive_iff_ball {T : X → X} :
    IsOpenSetSensitive T ↔
      ∃ δ > 0, ∀ x : X, ∀ r > 0,
        ∃ y ∈ Metric.ball x r, ∃ n : ℕ, 0 < n ∧ δ < dist (T^[n] x) (T^[n] y) := by
  constructor
  · rintro ⟨ε, hε, hsens⟩
    refine ⟨ε / 2, half_pos hε, fun x r hr ↦ ?_⟩
    obtain ⟨u, hu, v, hv, n, hn, hdist⟩ :=
      hsens (Metric.ball x r) Metric.isOpen_ball ⟨x, Metric.mem_ball_self hr⟩
    by_cases hxu : ε / 2 < dist (T^[n] x) (T^[n] u)
    · exact ⟨u, hu, n, hn, hxu⟩
    · refine ⟨v, hv, n, hn, ?_⟩
      have hxu_le : dist (T^[n] x) (T^[n] u) ≤ ε / 2 := not_lt.mp hxu
      have htri : dist (T^[n] u) (T^[n] v) ≤
          dist (T^[n] x) (T^[n] u) + dist (T^[n] x) (T^[n] v) :=
        dist_triangle_left _ _ _
      linarith
  · rintro ⟨δ, hδ, hball⟩
    refine ⟨δ, hδ, fun U hU ⟨x, hxU⟩ ↦ ?_⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x hxU
    obtain ⟨y, hy, n, hn, hdist⟩ := hball x r hr
    exact ⟨x, hxU, y, hsub hy, n, hn, hdist⟩

/-- The set of times $n \in \mathbb{N}$ at which the forward image $T^{[n]}(U)$ has extended
metric diameter strictly less than $\varepsilon$ (in $[0, \infty]$). -/
def smallDiamTimes (T : X → X) (U : Set X) (ε : ℝ) : Set ℕ :=
  {n : ℕ | Metric.ediam (T^[n] '' U) < ENNReal.ofReal ε}

/-- Definitional unfolding of `Dynamics.smallDiamTimes`. -/
lemma smallDiamTimes_def (T : X → X) (U : Set X) (ε : ℝ) :
    smallDiamTimes T U ε = {n : ℕ | Metric.ediam (T^[n] '' U) < ENNReal.ofReal ε} :=
  rfl

/-- Membership characterization of `Dynamics.smallDiamTimes`. -/
@[simp, grind =]
lemma mem_smallDiamTimes_iff {T : X → X} {U : Set X} {ε : ℝ} {n : ℕ} :
    n ∈ smallDiamTimes T U ε ↔ Metric.ediam (T^[n] '' U) < ENNReal.ofReal ε :=
  Iff.rfl

/-- On a bounded forward image $T^{[n]}(U)$, membership in `Dynamics.smallDiamTimes` agrees with
the finite real diameter inequality `Metric.diam (T^[n] '' U) < ε`. -/
theorem mem_smallDiamTimes_iff_diam_lt {T : X → X} {U : Set X} {ε : ℝ} {n : ℕ}
    (hbd : Bornology.IsBounded (T^[n] '' U)) :
    n ∈ smallDiamTimes T U ε ↔ Metric.diam (T^[n] '' U) < ε :=
  ENNReal.lt_ofReal_iff_toReal_lt hbd.ediam_ne_top

/-- Cofinite sensitivity with constant $\varepsilon > 0$: every nonempty open set $U \subseteq X$
has only finitely many times $n \in \mathbb{N}$ with extended diameter
$\mathrm{ediam}(T^{[n]}(U)) < \varepsilon$. -/
def IsCofinitelySensitiveWith (ε : ℝ) (T : X → X) : Prop :=
  0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty → (smallDiamTimes T U ε).Finite

/-- Definitional unfolding of `Dynamics.IsCofinitelySensitiveWith`. -/
lemma isCofinitelySensitiveWith_def (ε : ℝ) (T : X → X) :
    IsCofinitelySensitiveWith ε T =
      (0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty → (smallDiamTimes T U ε).Finite) :=
  rfl

/-- Logical characterization of `Dynamics.IsCofinitelySensitiveWith`. -/
@[simp, grind =]
lemma isCofinitelySensitiveWith_iff {ε : ℝ} {T : X → X} :
    IsCofinitelySensitiveWith ε T ↔
      0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty → (smallDiamTimes T U ε).Finite :=
  Iff.rfl

/-- The sensitivity constant $\varepsilon$ in `Dynamics.IsCofinitelySensitiveWith` is strictly
positive. -/
lemma IsCofinitelySensitiveWith.pos {ε : ℝ} {T : X → X}
    (h : IsCofinitelySensitiveWith ε T) : 0 < ε :=
  h.1

/-- Filter characterization of `Dynamics.IsCofinitelySensitiveWith`: $\varepsilon > 0$ and for
every nonempty open set $U \subseteq X$, eventually $\varepsilon \le \mathrm{ediam}(T^{[n]}(U))$
as $n \to \infty$. -/
theorem isCofinitelySensitiveWith_iff_eventually {ε : ℝ} {T : X → X} :
    IsCofinitelySensitiveWith ε T ↔
      0 < ε ∧ ∀ U : Set X, IsOpen U → U.Nonempty →
        ∀ᶠ n in Filter.atTop, ENNReal.ofReal ε ≤ Metric.ediam (T^[n] '' U) := by
  refine and_congr_right' (forall₂_congr fun U _ ↦ forall_congr' fun _ ↦ ?_)
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite, smallDiamTimes_def]
  simp only [not_le]

/-- Cofinite sensitivity of $T : X \to X$ on a pseudometric space: existence of a constant
$\varepsilon > 0$ satisfying `Dynamics.IsCofinitelySensitiveWith ε T`. -/
def IsCofinitelySensitive (T : X → X) : Prop :=
  ∃ ε : ℝ, IsCofinitelySensitiveWith ε T

/-- Definitional unfolding of `Dynamics.IsCofinitelySensitive`. -/
lemma isCofinitelySensitive_def (T : X → X) :
    IsCofinitelySensitive T = (∃ ε : ℝ, IsCofinitelySensitiveWith ε T) :=
  rfl

/-- Logical characterization of `Dynamics.IsCofinitelySensitive`. -/
@[simp, grind =]
lemma isCofinitelySensitive_iff {T : X → X} :
    IsCofinitelySensitive T ↔ ∃ ε : ℝ, IsCofinitelySensitiveWith ε T :=
  Iff.rfl

/-- Any `IsCofinitelySensitiveWith ε T` witness gives `IsCofinitelySensitive T`. -/
lemma IsCofinitelySensitiveWith.isCofinitelySensitive {ε : ℝ} {T : X → X}
    (h : IsCofinitelySensitiveWith ε T) : IsCofinitelySensitive T :=
  ⟨ε, h⟩

/-- Monotonicity of `Dynamics.IsCofinitelySensitiveWith` in the threshold constant $\varepsilon$. -/
lemma IsCofinitelySensitiveWith.mono {ε₁ ε₂ : ℝ} {T : X → X}
    (h : IsCofinitelySensitiveWith ε₂ T) (hpos : 0 < ε₁) (hle : ε₁ ≤ ε₂) :
    IsCofinitelySensitiveWith ε₁ T :=
  ⟨hpos, fun U hU hUne ↦ (h.2 U hU hUne).subset fun _ hn ↦
    lt_of_lt_of_le hn (ENNReal.ofReal_le_ofReal hle)⟩

end SensitivityDefs

section CoreImplications

/-- Every isometry $T : X \to X$ on a pseudo-emetric space generates an equicontinuous iterate
family $(T^{[n]})_{n \in \mathbb{N}}$. -/
theorem isometry_equicontinuous {X : Type*} [PseudoEMetricSpace X] {T : X → X}
    (hT : Isometry T) : Equicontinuous (fun n : ℕ ↦ T^[n]) := by
  have hiter : ∀ n : ℕ, Isometry (T^[n]) := fun n ↦ by
    induction n with
    | zero => exact isometry_id
    | succ n ih => rw [Function.iterate_succ']; exact hT.comp ih
  refine UniformEquicontinuous.equicontinuous fun U hU ↦ ?_
  obtain ⟨ε, hε, hsub⟩ := mem_uniformity_edist.mp hU
  refine Filter.mem_of_superset (edist_mem_uniformity hε) fun p hp n ↦ hsub ?_
  simpa only [Set.mem_ofPred_eq, (hiter n).edist_eq] using hp

variable {X : Type*} [PseudoMetricSpace X]

/-- Cofinite sensitivity with constant $\varepsilon$ implies open-set sensitivity with constant
$\varepsilon / 2$. -/
theorem IsCofinitelySensitiveWith.isOpenSetSensitiveWith_half {ε : ℝ} {T : X → X}
    (h : IsCofinitelySensitiveWith ε T) : IsOpenSetSensitiveWith (ε / 2) T := by
  refine ⟨half_pos h.1, fun U hU hUne ↦ ?_⟩
  have hev : ∀ᶠ n in Filter.atTop, ENNReal.ofReal ε ≤ Metric.ediam (T^[n] '' U) :=
    (isCofinitelySensitiveWith_iff_eventually.mp h).2 U hU hUne
  obtain ⟨n, hn_diam, hn_pos⟩ := (hev.and (Filter.eventually_gt_atTop 0)).exists
  by_contra! hle
  have hdiam_le : Metric.ediam (T^[n] '' U) ≤ ENNReal.ofReal (ε / 2) := by
    refine Metric.ediam_le_of_forall_dist_le ?_
    rintro _ ⟨x, hxU, rfl⟩ _ ⟨y, hyU, rfl⟩
    exact hle x hxU y hyU n hn_pos
  have hlt : ENNReal.ofReal (ε / 2) < ENNReal.ofReal ε :=
    (ENNReal.ofReal_lt_ofReal_iff h.1).mpr (half_lt_self h.1)
  exact not_lt_of_ge (le_trans hn_diam hdiam_le) hlt

/-- Every cofinitely sensitive map is open-set sensitive. -/
theorem IsCofinitelySensitive.isOpenSetSensitive {T : X → X} (h : IsCofinitelySensitive T) :
    IsOpenSetSensitive T :=
  let ⟨ε, hε⟩ := h; ⟨ε / 2, hε.isOpenSetSensitiveWith_half⟩

/-- Any open-set sensitive map has an empty set of equicontinuous points. -/
theorem IsOpenSetSensitive.equicontinuousPts_eq_empty {T : X → X} (h : IsOpenSetSensitive T) :
    equicontinuousPts T = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro x₀ hx₀
  obtain ⟨ε, hε, hsens⟩ := h
  rw [mem_equicontinuousPts_metric_iff] at hx₀
  obtain ⟨δ, hδ, hball⟩ := hx₀ (ε / 2) (half_pos hε)
  obtain ⟨x, hx, y, hy, n, _, hdist⟩ :=
    hsens (Metric.ball x₀ δ) Metric.isOpen_ball ⟨x₀, Metric.mem_ball_self hδ⟩
  have hdx : dist (T^[n] x₀) (T^[n] x) < ε / 2 := hball x hx n
  have hdy : dist (T^[n] x₀) (T^[n] y) < ε / 2 := hball y hy n
  have htri : dist (T^[n] x) (T^[n] y) ≤
      dist (T^[n] x₀) (T^[n] x) + dist (T^[n] x₀) (T^[n] y) :=
    dist_triangle_left _ _ _
  linarith

/-- Any cofinitely sensitive map has an empty set of equicontinuous points. -/
theorem IsCofinitelySensitive.equicontinuousPts_eq_empty {T : X → X}
    (h : IsCofinitelySensitive T) : equicontinuousPts T = ∅ :=
  h.isOpenSetSensitive.equicontinuousPts_eq_empty

/-- On a nonempty pseudometric space, an open-set sensitive map does not generate an
equicontinuous iterate family. -/
theorem IsOpenSetSensitive.not_equicontinuous [Nonempty X] {T : X → X} (h : IsOpenSetSensitive T) :
    ¬ Equicontinuous (fun n : ℕ ↦ T^[n]) := by
  intro heq
  rw [equicontinuous_iff_equicontinuousPts_eq_univ, h.equicontinuousPts_eq_empty] at heq
  exact Set.empty_ne_univ heq

/-- On a nonempty pseudometric space, a cofinitely sensitive map does not generate an
equicontinuous iterate family. -/
theorem IsCofinitelySensitive.not_equicontinuous [Nonempty X] {T : X → X}
    (h : IsCofinitelySensitive T) : ¬ Equicontinuous (fun n : ℕ ↦ T^[n]) :=
  h.isOpenSetSensitive.not_equicontinuous

end CoreImplications

section UniformEquivInvariance

private lemma uniformEquiv_semiconj_symm {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    Function.Semiconj e.symm g f := fun y ↦
  e.injective (by rw [e.apply_symm_apply, hconj, e.apply_symm_apply])

private lemma equicontinuousAt_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) {x₀ : X}
    (hx₀ : EquicontinuousAt (fun n : ℕ ↦ f^[n]) x₀) :
    EquicontinuousAt (fun n : ℕ ↦ g^[n]) (e x₀) := by
  intro U hU
  have hV : Prod.map e e ⁻¹' U ∈ uniformity X := e.uniformContinuous hU
  have hmem : ∀ᶠ x in nhds x₀, ∀ n : ℕ, (e (f^[n] x₀), e (f^[n] x)) ∈ U := hx₀ _ hV
  have htend : Filter.Tendsto e.symm (nhds (e x₀)) (nhds x₀) := by
    simpa only [e.symm_apply_apply] using e.symm.continuous.continuousAt (x := e x₀) |>.tendsto
  filter_upwards [htend hmem] with y hy n
  have h1 : e (f^[n] x₀) = g^[n] (e x₀) := (hconj.iterate_right n).eq x₀
  have h2 : e (f^[n] (e.symm y)) = g^[n] y := by
    rw [(hconj.iterate_right n).eq (e.symm y), e.apply_symm_apply]
  simpa only [h1, h2] using hy n

/-- Equicontinuous points are preserved under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`. -/
theorem equicontinuousPts_image_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    e '' equicontinuousPts f = equicontinuousPts g := by
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact equicontinuousAt_of_uniformEquiv hconj hx
  · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    exact equicontinuousAt_of_uniformEquiv (uniformEquiv_semiconj_symm hconj) hy

/-- Emptiness of the equicontinuity locus is preserved under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem equicontinuousPts_eq_empty_iff_of_uniformEquiv {X Y : Type*} [UniformSpace X]
    [UniformSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    equicontinuousPts f = ∅ ↔ equicontinuousPts g = ∅ := by
  rw [← equicontinuousPts_image_of_uniformEquiv hconj, Set.image_eq_empty]

/-- Equicontinuity of forward iterates is preserved under conjugacy by a uniform equivalence
`e : X ≃ᵤ Y`. -/
theorem equicontinuous_iff_of_uniformEquiv {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    Equicontinuous (fun n : ℕ ↦ f^[n]) ↔ Equicontinuous (fun n : ℕ ↦ g^[n]) := by
  rw [equicontinuous_iff_equicontinuousPts_eq_univ, equicontinuous_iff_equicontinuousPts_eq_univ,
    ← equicontinuousPts_image_of_uniformEquiv hconj]
  constructor <;> intro hs
  · rw [hs, Set.image_univ, e.surjective.range_eq]
  · ext x
    simp only [Set.mem_univ, iff_true]
    have hx : e x ∈ e '' equicontinuousPts f := hs ▸ Set.mem_univ (e x)
    rcases hx with ⟨x', hx', hxx'⟩
    exact e.injective hxx' ▸ hx'

private lemma isOpenSetSensitive_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) (hf : IsOpenSetSensitive f) : IsOpenSetSensitive g := by
  obtain ⟨ε, hε, hsens⟩ := hf
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuous_iff.mp e.symm.uniformContinuous ε hε
  refine ⟨δ / 2, half_pos hδ, fun V hV hVne ↦ ?_⟩
  obtain ⟨x₁, hx₁, x₂, hx₂, n, hn, hdist⟩ :=
    hsens (e ⁻¹' V) (hV.preimage e.continuous) (hVne.preimage e.surjective)
  refine ⟨e x₁, hx₁, e x₂, hx₂, n, hn, ?_⟩
  by_contra! hle
  have hlt : dist (g^[n] (e x₁)) (g^[n] (e x₂)) < δ := lt_of_le_of_lt hle (half_lt_self hδ)
  have hlt_x := huc hlt
  rw [← (hconj.iterate_right n).eq x₁, ← (hconj.iterate_right n).eq x₂,
    e.symm_apply_apply, e.symm_apply_apply] at hlt_x
  linarith

/-- Open-set sensitivity is preserved under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`
between pseudometric spaces. -/
theorem isOpenSetSensitive_iff_of_uniformEquiv {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y}
    (hconj : Function.Semiconj e f g) :
    IsOpenSetSensitive f ↔ IsOpenSetSensitive g :=
  ⟨isOpenSetSensitive_of_uniformEquiv hconj,
    isOpenSetSensitive_of_uniformEquiv (uniformEquiv_semiconj_symm hconj)⟩

private lemma isCofinitelySensitive_of_uniformEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g)
    (hf : IsCofinitelySensitive f) : IsCofinitelySensitive g := by
  obtain ⟨ε, hε, hcof⟩ := hf
  obtain ⟨δ, hδ, huc⟩ :=
    Metric.uniformContinuous_iff.mp e.symm.uniformContinuous (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun V hV hVne ↦ ?_⟩
  refine (hcof (e ⁻¹' V) (hV.preimage e.continuous) (hVne.preimage e.surjective)).subset ?_
  intro n hn
  rw [mem_smallDiamTimes_iff] at hn ⊢
  refine lt_of_le_of_lt (Metric.ediam_le_of_forall_dist_le ?_)
    ((ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε))
  rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
  have hed_y : edist (g^[n] (e x₁)) (g^[n] (e x₂)) < ENNReal.ofReal δ :=
    lt_of_le_of_lt
      (Metric.edist_le_ediam_of_mem (s := g^[n] '' V) ⟨e x₁, hx₁, rfl⟩ ⟨e x₂, hx₂, rfl⟩) hn
  have hlt_y : dist (g^[n] (e x₁)) (g^[n] (e x₂)) < δ := by
    rw [edist_dist] at hed_y
    exact (ENNReal.ofReal_lt_ofReal_iff hδ).mp hed_y
  have hlt_x := huc hlt_y
  rw [← (hconj.iterate_right n).eq x₁, ← (hconj.iterate_right n).eq x₂,
    e.symm_apply_apply, e.symm_apply_apply] at hlt_x
  exact hlt_x.le

/-- Cofinite sensitivity is preserved under conjugacy by a uniform equivalence `e : X ≃ᵤ Y`
between pseudometric spaces. -/
theorem isCofinitelySensitive_iff_of_uniformEquiv {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {e : X ≃ᵤ Y} {f : X → X} {g : Y → Y} (hconj : Function.Semiconj e f g) :
    IsCofinitelySensitive f ↔ IsCofinitelySensitive g :=
  ⟨isCofinitelySensitive_of_uniformEquiv hconj,
    isCofinitelySensitive_of_uniformEquiv (uniformEquiv_semiconj_symm hconj)⟩

end UniformEquivInvariance

end Dynamics

namespace Homeomorph

section ConjugacyInvariance

private def toUniformEquivOfCompact {X Y : Type*} [UniformSpace X] [UniformSpace Y]
    [CompactSpace X] (h : X ≃ₜ Y) : X ≃ᵤ Y where
  toEquiv := h.toEquiv
  uniformContinuous_toFun := CompactSpace.uniformContinuous_of_continuous h.continuous
  uniformContinuous_invFun := by
    have hcompY : CompactSpace Y := h.compactSpace
    exact CompactSpace.uniformContinuous_of_continuous h.symm.continuous

/-- Two-way invariance of positive topological transitivity under any topological conjugacy. -/
theorem IsTopologicalConjugacy.isPosTopologicallyTransitive_iff {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    Dynamics.IsPosTopologicallyTransitive f ↔ Dynamics.IsPosTopologicallyTransitive g :=
  ⟨hh.isTopologicalSemiconj.isPosTopologicallyTransitive,
    hh.symm.isTopologicalSemiconj.isPosTopologicallyTransitive⟩

/-- Compact-space topological conjugacy invariance of iterate equicontinuity. -/
theorem IsTopologicalConjugacy.equicontinuous_iff_of_compactSpace {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [CompactSpace X] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    Equicontinuous (fun n : ℕ ↦ f^[n]) ↔ Equicontinuous (fun n : ℕ ↦ g^[n]) :=
  Dynamics.equicontinuous_iff_of_uniformEquiv (e := toUniformEquivOfCompact h) hh

/-- Compact-space topological conjugacy preservation of the set of equicontinuous points. -/
theorem IsTopologicalConjugacy.equicontinuousPts_image_of_compactSpace {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [CompactSpace X] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    h '' Dynamics.equicontinuousPts f = Dynamics.equicontinuousPts g :=
  Dynamics.equicontinuousPts_image_of_uniformEquiv (e := toUniformEquivOfCompact h) hh

/-- Compact-space topological conjugacy invariance of having no equicontinuous points. -/
theorem IsTopologicalConjugacy.equicontinuousPts_eq_empty_iff_of_compactSpace {X Y : Type*}
    [UniformSpace X] [UniformSpace Y] [CompactSpace X] {h : X ≃ₜ Y} {f : X → X} {g : Y → Y}
    (hh : h.IsTopologicalConjugacy f g) :
    Dynamics.equicontinuousPts f = ∅ ↔ Dynamics.equicontinuousPts g = ∅ :=
  Dynamics.equicontinuousPts_eq_empty_iff_of_uniformEquiv (e := toUniformEquivOfCompact h) hh

/-- Compact-space topological conjugacy invariance of open-set sensitivity. -/
theorem IsTopologicalConjugacy.isOpenSetSensitive_iff_of_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace X] {h : X ≃ₜ Y}
    {f : X → X} {g : Y → Y} (hh : h.IsTopologicalConjugacy f g) :
    Dynamics.IsOpenSetSensitive f ↔ Dynamics.IsOpenSetSensitive g :=
  Dynamics.isOpenSetSensitive_iff_of_uniformEquiv (e := toUniformEquivOfCompact h) hh

/-- Compact-space topological conjugacy invariance of cofinite sensitivity. -/
theorem IsTopologicalConjugacy.isCofinitelySensitive_iff_of_compactSpace {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [CompactSpace X] {h : X ≃ₜ Y}
    {f : X → X} {g : Y → Y} (hh : h.IsTopologicalConjugacy f g) :
    Dynamics.IsCofinitelySensitive f ↔ Dynamics.IsCofinitelySensitive g :=
  Dynamics.isCofinitelySensitive_iff_of_uniformEquiv (e := toUniformEquivOfCompact h) hh

end ConjugacyInvariance

end Homeomorph

namespace Dynamics

section CompactMetricInvariance

private def uniformEquivIdOfCompact {X : Type*} {t : TopologicalSpace X} [@CompactSpace X t]
    (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) :
    @UniformEquiv X X m₁.toUniformSpace m₂.toUniformSpace :=
  @UniformEquiv.mk X X m₁.toUniformSpace m₂.toUniformSpace (Equiv.refl X)
    (@CompactSpace.uniformContinuous_of_continuous X X
      m₁.toUniformSpace m₂.toUniformSpace (hm₁ ▸ ‹@CompactSpace X t›) id
      (by
        rw [@continuous_def X X m₁.toUniformSpace.toTopologicalSpace
          m₂.toUniformSpace.toTopologicalSpace]
        intro s hs
        rwa [hm₁, ← hm₂]))
    (@CompactSpace.uniformContinuous_of_continuous X X
      m₂.toUniformSpace m₁.toUniformSpace (hm₂ ▸ ‹@CompactSpace X t›) id
      (by
        rw [@continuous_def X X m₂.toUniformSpace.toTopologicalSpace
          m₁.toUniformSpace.toTopologicalSpace]
        intro s hs
        rwa [hm₂, ← hm₁]))

private lemma uniformEquivIdOfCompact_apply {X : Type*} {t : TopologicalSpace X}
    [@CompactSpace X t] (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) (x : X) :
    uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂ x = x := rfl

/-- On a compact space $(X, t)$, equicontinuity of $(T^{[n]})_{n \in \mathbb{N}}$ is independent
of the choice of compatible pseudometric inducing $t$. -/
theorem equicontinuous_iff_of_compactSpace_topology_eq {X : Type*} {t : TopologicalSpace X}
    [@CompactSpace X t] (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) {T : X → X} :
    @Equicontinuous ℕ X X m₁.toUniformSpace.toTopologicalSpace m₁.toUniformSpace
        (fun n : ℕ ↦ T^[n]) ↔
      @Equicontinuous ℕ X X m₂.toUniformSpace.toTopologicalSpace m₂.toUniformSpace
        (fun n : ℕ ↦ T^[n]) :=
  @equicontinuous_iff_of_uniformEquiv X X m₁.toUniformSpace m₂.toUniformSpace
    (uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂) T T
    (fun x ↦ by simp only [uniformEquivIdOfCompact_apply])

/-- On a compact space $(X, t)$, the set of equicontinuous points of $T$ is independent of the
choice of compatible pseudometric inducing $t$. -/
theorem equicontinuousPts_eq_of_compactSpace_topology_eq {X : Type*} {t : TopologicalSpace X}
    [@CompactSpace X t] (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) {T : X → X} :
    @equicontinuousPts X m₁.toUniformSpace T = @equicontinuousPts X m₂.toUniformSpace T := by
  have h := @equicontinuousPts_image_of_uniformEquiv X X m₁.toUniformSpace m₂.toUniformSpace
    (uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂) T T
    (fun x ↦ by simp only [uniformEquivIdOfCompact_apply])
  have himg : ⇑(uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂) = id := funext fun x ↦
    uniformEquivIdOfCompact_apply m₁ m₂ hm₁ hm₂ x
  rwa [himg, Set.image_id] at h

/-- On a compact space $(X, t)$, open-set sensitivity of $T$ is independent of the choice of
compatible pseudometric inducing $t$. -/
theorem isOpenSetSensitive_iff_of_compactSpace_topology_eq {X : Type*} {t : TopologicalSpace X}
    [@CompactSpace X t] (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) {T : X → X} :
    @IsOpenSetSensitive X m₁ T ↔ @IsOpenSetSensitive X m₂ T :=
  @isOpenSetSensitive_iff_of_uniformEquiv X X m₁ m₂ (uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂) T T
    (fun x ↦ by simp only [uniformEquivIdOfCompact_apply])

/-- On a compact space $(X, t)$, cofinite sensitivity of $T$ is independent of the choice of
compatible pseudometric inducing $t$. -/
theorem isCofinitelySensitive_iff_of_compactSpace_topology_eq {X : Type*} {t : TopologicalSpace X}
    [@CompactSpace X t] (m₁ m₂ : PseudoMetricSpace X)
    (hm₁ : m₁.toUniformSpace.toTopologicalSpace = t)
    (hm₂ : m₂.toUniformSpace.toTopologicalSpace = t) {T : X → X} :
    @IsCofinitelySensitive X m₁ T ↔ @IsCofinitelySensitive X m₂ T :=
  @isCofinitelySensitive_iff_of_uniformEquiv X X m₁ m₂ (uniformEquivIdOfCompact m₁ m₂ hm₁ hm₂) T T
    (fun x ↦ by simp only [uniformEquivIdOfCompact_apply])

end CompactMetricInvariance

section Witnesses

@[instance_reducible]
private def rawBoolMetric : MetricSpace Bool :=
  MetricSpace.ofDistTopology (fun a b : Bool ↦ if a = b then 0 else 1)
    (fun _ ↦ ite_eq_left rfl)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> norm_num)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ isOpen_discrete s⟩
      have hxy : x = y := by
        by_contra hne
        rw [ite_eq_right hne] at hy
        linarith
      rwa [← hxy])
    (fun a b h ↦ by
      by_contra hne
      rw [ite_eq_right hne] at h
      norm_num at h)

@[instance_reducible]
private def boolZeroOneMetric : MetricSpace Bool :=
  MetricSpace.replaceUniformity rawBoolMetric <|
    congrArg (@UniformSpace.uniformity Bool)
      (@unique_uniformity_of_compact Bool instTopologicalSpaceBool inferInstance
        instUniformSpaceBool rawBoolMetric.toUniformSpace rfl rfl)

/-- `Bool.not` on `Bool` is positively topologically transitive. -/
theorem isPosTopologicallyTransitive_boolNot : IsPosTopologicallyTransitive Bool.not := by
  intro U V hU ⟨a, ha⟩ hV ⟨b, hb⟩
  rcases eq_or_ne a b with rfl | hne
  · refine ⟨2, by omega, a, ⟨a, ha, ?_⟩, hb⟩
    cases a <;> rfl
  · refine ⟨1, by omega, b, ⟨a, ha, ?_⟩, hb⟩
    cases a <;> cases b <;> simp_all

/-- `id : Bool → Bool` is not positively topologically transitive. -/
theorem not_isPosTopologicallyTransitive_id_bool :
    ¬ IsPosTopologicallyTransitive (id : Bool → Bool) := by
  intro h
  obtain ⟨n, _, y, ⟨x, hx, hxy⟩, hy⟩ :=
    h {false} {true} (isOpen_discrete _) ⟨false, rfl⟩ (isOpen_discrete _) ⟨true, rfl⟩
  rw [Set.mem_singleton_iff] at hx hy
  subst hx
  simp only [Function.iterate_id, id_eq] at hxy
  rw [← hxy] at hy
  exact Bool.false_ne_true hy

/-- Positive `[Nontrivial]` witness separating equicontinuity and positive topological transitivity
from open-set sensitivity: `Bool.not` on `Bool` with the discrete $0$-$1$ metric is an isometry,
generates an equicontinuous iterate family with `equicontinuousPts = Set.univ`, is positively
topologically transitive, and is neither open-set sensitive nor cofinitely sensitive. -/
theorem exists_nontrivial_isometry_equicontinuous_not_isOpenSetSensitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X) (T : X → X),
      Continuous T ∧ Isometry T ∧ Equicontinuous (fun n : ℕ ↦ T^[n]) ∧
        equicontinuousPts T = Set.univ ∧ ¬ IsOpenSetSensitive T ∧ ¬ IsCofinitelySensitive T ∧
        IsPosTopologicallyTransitive T := by
  let _ : MetricSpace Bool := boolZeroOneMetric
  have hisom : Isometry Bool.not := Isometry.of_dist_eq fun a b ↦ by
    cases a <;> cases b <;> rfl
  have heq : Equicontinuous (fun n : ℕ ↦ Bool.not^[n]) := isometry_equicontinuous hisom
  refine ⟨Bool, inferInstance, boolZeroOneMetric, inferInstance, Bool.not,
    continuous_of_discreteTopology, hisom, heq,
    equicontinuous_iff_equicontinuousPts_eq_univ.mp heq, ?_, ?_,
    isPosTopologicallyTransitive_boolNot⟩
  · intro hsens
    exact hsens.not_equicontinuous heq
  · intro hcof
    exact hcof.not_equicontinuous heq

/-- `[Nontrivial]` witness for non-transitivity among isometries: `id : Bool → Bool` is an
equicontinuous isometry that is neither positively topologically transitive nor open-set sensitive.
-/
theorem exists_nontrivial_equicontinuous_not_isPosTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X) (T : X → X),
      Continuous T ∧ Isometry T ∧ Equicontinuous (fun n : ℕ ↦ T^[n]) ∧
        ¬ IsPosTopologicallyTransitive T ∧ ¬ IsOpenSetSensitive T := by
  let _ : MetricSpace Bool := boolZeroOneMetric
  have heq : Equicontinuous (fun n : ℕ ↦ (id : Bool → Bool)^[n]) :=
    isometry_equicontinuous isometry_id
  exact ⟨Bool, inferInstance, boolZeroOneMetric, inferInstance, id, continuous_id, isometry_id,
    heq, not_isPosTopologicallyTransitive_id_bool, fun hs ↦ hs.not_equicontinuous heq⟩

private def boolShift (x : ℕ → Bool) : ℕ → Bool :=
  fun k ↦ x (k + 1)

private lemma boolShift_iterate_apply (n : ℕ) (x : ℕ → Bool) (k : ℕ) :
    boolShift^[n] x k = x (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', boolShift, ih]
    exact congrArg x (by omega)

/-- The one-sided full shift on `ℕ → Bool` is positively topologically transitive. -/
theorem isPosTopologicallyTransitive_boolShift :
    IsPosTopologicallyTransitive (fun (x : ℕ → Bool) k ↦ x (k + 1)) := by
  intro U V hU ⟨u, hu⟩ hV ⟨v, hv⟩
  obtain ⟨sU, tU, htU, hsubU⟩ := isOpen_pi_iff.mp hU u hu
  let N := sU.sup id + 1
  let w : ℕ → Bool := fun k ↦ if k < N then u k else v (k - N)
  have hwU : w ∈ U := hsubU fun i hi ↦ by
    have hin : i < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hwi : w i = u i := ite_eq_left hin
    rw [hwi]
    exact (htU i hi).2
  have hshift_w : (fun (x : ℕ → Bool) k ↦ x (k + 1))^[N] w = v := by
    funext k
    change boolShift^[N] w k = v k
    rw [boolShift_iterate_apply]
    have hge : ¬ k + N < N := by omega
    simp [w, hge]
  exact ⟨N, Nat.succ_pos _, v, ⟨w, hwU, hshift_w⟩, hv⟩

/-- Positive `[Nontrivial]` witness for cofinite sensitivity, open-set sensitivity, empty
equicontinuity locus, and positive topological transitivity: the one-sided full shift on `ℕ → Bool`
equipped with the `PiNat` metric. -/
theorem exists_nontrivial_isCofinitelySensitive_and_isPosTopologicallyTransitive :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MetricSpace X) (_ : CompactSpace X) (T : X → X),
      Continuous T ∧ IsCofinitelySensitive T ∧ IsOpenSetSensitive T ∧ equicontinuousPts T = ∅ ∧
        ¬ Equicontinuous (fun n : ℕ ↦ T^[n]) ∧ IsPosTopologicallyTransitive T := by
  let m : MetricSpace (ℕ → Bool) :=
    PiNat.metricSpaceOfDiscreteUniformity fun _ ↦ DiscreteUniformity.eq_principal_setRelId Bool
  let _ : MetricSpace (ℕ → Bool) := m
  have hcont : Continuous boolShift := continuous_pi fun k ↦ continuous_apply (k + 1)
  have hcof : IsCofinitelySensitive boolShift := by
    refine ⟨1 / 2, by norm_num, fun U hU ⟨u, hu⟩ ↦ ?_⟩
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u hu
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (1 / 2 : ℝ) < 1)
    refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ ?_
    rw [mem_smallDiamTimes_iff] at hn
    by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    let x : ℕ → Bool := fun k ↦ if k < n then u k else false
    let y : ℕ → Bool := fun k ↦ if k < n then u k else true
    have hball_pt : ∀ (z : ℕ → Bool), (∀ k < n, z k = u k) → z ∈ Metric.ball u r := fun z hz ↦ by
      rw [Metric.mem_ball]
      rcases eq_or_ne z u with rfl | hne
      · simpa only [dist_self] using hr
      · have hle : N ≤ PiNat.firstDiff z u := by
          rw [← PiNat.mem_cylinder_iff_le_firstDiff hne]
          intro k hk
          exact hz k (lt_of_lt_of_le hk hnot)
        rw [PiNat.dist_eq_of_ne hne]
        exact lt_of_le_of_lt
          (pow_le_pow_of_le_one (by positivity) (by norm_num) hle) hN
    have hxU : x ∈ U := hball (hball_pt x fun k hk ↦ ite_eq_left hk)
    have hyU : y ∈ U := hball (hball_pt y fun k hk ↦ ite_eq_left hk)
    have hneq0 : boolShift^[n] x 0 ≠ boolShift^[n] y 0 := by
      rw [boolShift_iterate_apply, boolShift_iterate_apply, zero_add]
      simp [x, y]
    have hne : boolShift^[n] x ≠ boolShift^[n] y := fun h ↦ hneq0 (congrFun h 0)
    have hfd0 : PiNat.firstDiff (boolShift^[n] x) (boolShift^[n] y) = 0 := by
      by_contra hpos
      exact hneq0 (PiNat.apply_eq_of_lt_firstDiff (Nat.pos_of_ne_zero hpos))
    have hdist1 : dist (boolShift^[n] x) (boolShift^[n] y) = 1 := by
      rw [PiNat.dist_eq_of_ne hne, hfd0, pow_zero]
    have hed1 : ENNReal.ofReal 1 ≤ Metric.ediam (boolShift^[n] '' U) := by
      rw [← hdist1, ← edist_dist]
      exact Metric.edist_le_ediam_of_mem ⟨x, hxU, rfl⟩ ⟨y, hyU, rfl⟩
    have hlt1 : ENNReal.ofReal (1 / 2) < ENNReal.ofReal 1 :=
      (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact not_lt_of_ge hed1 (lt_trans hn hlt1)
  exact ⟨ℕ → Bool, inferInstance, m, inferInstance, boolShift, hcont, hcof,
    hcof.isOpenSetSensitive, hcof.equicontinuousPts_eq_empty, hcof.not_equicontinuous,
    isPosTopologicallyTransitive_boolShift⟩

/-- On the unbounded metric space $\mathbb{R}$, the doubling map $x \mapsto 2x$ is cofinitely
sensitive with every constant $\varepsilon > 0$. -/
theorem isCofinitelySensitiveWith_mul_two_real {ε : ℝ} (hε : 0 < ε) :
    IsCofinitelySensitiveWith ε (fun x : ℝ ↦ 2 * x) := by
  refine ⟨hε, fun U hU ⟨u, hu⟩ ↦ ?_⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU u hu
  obtain ⟨N, hN⟩ := exists_nat_gt (ε / r)
  refine (Finset.finite_toSet (Finset.range N)).subset fun n hn ↦ ?_
  rw [mem_smallDiamTimes_iff] at hn
  by_contra hnot
  simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
  have hiter : ∀ k : ℕ, ∀ x : ℝ, (fun y : ℝ ↦ 2 * y)^[k] x = 2 ^ k * x := fun k x ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; ring
  have hxU : u + r / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |u + r / 2 - u| = r / 2 := by rw [add_sub_cancel_left, abs_of_pos (half_pos hr)]
    linarith)
  have hyU : u - r / 2 ∈ U := hball (by
    rw [Metric.mem_ball, Real.dist_eq]
    have : |u - r / 2 - u| = r / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
    linarith)
  have hdist : dist ((fun y : ℝ ↦ 2 * y)^[n] (u + r / 2)) ((fun y : ℝ ↦ 2 * y)^[n] (u - r / 2)) =
      2 ^ n * r := by
    rw [hiter, hiter, Real.dist_eq]
    have hsub : 2 ^ n * (u + r / 2) - 2 ^ n * (u - r / 2) = 2 ^ n * r := by ring
    rw [hsub, abs_of_pos (by positivity)]
  have hge : ε ≤ 2 ^ n * r := by
    have hpow : (N : ℝ) ≤ (2 : ℝ) ^ n := by
      have h1 : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnot
      have h2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      exact le_trans h1 h2
    have hεr : ε < (N : ℝ) * r := (div_lt_iff₀ hr).mp hN
    nlinarith
  have hed : ENNReal.ofReal ε ≤ Metric.ediam ((fun y : ℝ ↦ 2 * y)^[n] '' U) := by
    calc ENNReal.ofReal ε
        ≤ ENNReal.ofReal (2 ^ n * r) := ENNReal.ofReal_le_ofReal hge
      _ = edist ((fun y : ℝ ↦ 2 * y)^[n] (u + r / 2)) ((fun y : ℝ ↦ 2 * y)^[n] (u - r / 2)) := by
          rw [edist_dist, hdist]
      _ ≤ Metric.ediam ((fun y : ℝ ↦ 2 * y)^[n] '' U) :=
          Metric.edist_le_ediam_of_mem ⟨u + r / 2, hxU, rfl⟩ ⟨u - r / 2, hyU, rfl⟩
  exact not_le_of_gt hn hed

/-- On the unbounded metric space $\mathbb{R}$, the doubling map $x \mapsto 2x$ is cofinitely
sensitive. -/
theorem isCofinitelySensitive_mul_two_real :
    IsCofinitelySensitive (fun x : ℝ ↦ 2 * x) :=
  ⟨1, isCofinitelySensitiveWith_mul_two_real zero_lt_one⟩

end Witnesses

end Dynamics
