module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic
public import Mathlib.Topology.Semicontinuity.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Semicontinuity.Hemicontinuity

/-!
# Sequential Lower Hemicontinuity and Measurable Selection on Compact Metric Spaces and Intervals

This module establishes sequential characterizations of lower hemicontinuity and measurable
selection theorems for lower hemicontinuous correspondences on compact metric Borel spaces and
compact real intervals:

1. **Sequential lower hemicontinuity** (`SetValued.SeqLowerHemicontinuousAt`,
   `SetValued.SeqLowerHemicontinuous`): definitions, `_def` / `_iff` characterizations,
   equivalence bridges with Mathlib's `LowerHemicontinuousAt` and `LowerHemicontinuous` under
   first-countability (`SetValued.SeqLowerHemicontinuousAt.lowerHemicontinuousAt`,
   `SetValued.SeqLowerHemicontinuous.lowerHemicontinuous`,
   `LowerHemicontinuousAt.seqLowerHemicontinuousAt`,
   `LowerHemicontinuous.seqLowerHemicontinuous`), and preservation under correspondence
   composition (`SetValued.SeqLowerHemicontinuousAt.biUnion`,
   `SetValued.SeqLowerHemicontinuous.biUnion`).
2. **Measurable selection on compact metric spaces and intervals**
   (`SetValued.exists_stronglyMeasurable_mem_of_lowerHemicontinuous`,
   `SetValued.exists_stronglyMeasurable_mem_of_lowerHemicontinuousOn`): every lower hemicontinuous
   correspondence on a compact metric Borel space (in particular `[a, b]`) with nonempty closed
   values in a complete normed additive commutative group admits a strongly measurable selection.

## Main declarations

- `SetValued.SeqLowerHemicontinuousAt`, `SetValued.SeqLowerHemicontinuous`: pointwise and global
  sequential lower hemicontinuity for set-valued correspondences.
- `SetValued.SeqLowerHemicontinuousAt.lowerHemicontinuousAt`,
  `SetValued.SeqLowerHemicontinuous.lowerHemicontinuous`,
  `LowerHemicontinuousAt.seqLowerHemicontinuousAt`,
  `LowerHemicontinuousAt.seqLowerHemicontinuousAt_of_firstCountable`,
  `LowerHemicontinuous.seqLowerHemicontinuous`,
  `SetValued.SeqLowerHemicontinuousAt.biUnion`,
  `SetValued.SeqLowerHemicontinuous.biUnion`: first-countable bridges and composition closure.
- `SetValued.exists_stronglyMeasurable_mem_of_lowerHemicontinuous`: strongly measurable selection
  on compact metric Borel spaces.
- `SetValued.exists_stronglyMeasurable_mem_of_lowerHemicontinuousOn`: strongly measurable
  selection on compact real intervals `[a, b]`.
-/

public section

open Filter Function MeasureTheory Metric Set Topology

namespace SetValued

/-! ## Sequential Lower Hemicontinuity -/

section SequentialHemicontinuity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A set-valued correspondence `F : X → Set Y` is *sequentially lower hemicontinuous* at
`x₀ : X` if for every `y₀ ∈ F x₀` and every sequence `x : ℕ → X` converging to `x₀`, there exists
a sequence `y : ℕ → Y` converging to `y₀` with `y n ∈ F (x n)` for all sufficiently large `n`. -/
def SeqLowerHemicontinuousAt (F : X → Set Y) (x₀ : X) : Prop :=
  ∀ y₀ ∈ F x₀, ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
    ∃ y : ℕ → Y, Tendsto y atTop (𝓝 y₀) ∧ ∀ᶠ n in atTop, y n ∈ F (x n)

/-- Definitional characterization of `SetValued.SeqLowerHemicontinuousAt`. -/
theorem seqLowerHemicontinuousAt_def (F : X → Set Y) (x₀ : X) :
    SeqLowerHemicontinuousAt F x₀ ↔
      ∀ y₀ ∈ F x₀, ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∃ y : ℕ → Y, Tendsto y atTop (𝓝 y₀) ∧ ∀ᶠ n in atTop, y n ∈ F (x n) :=
  Iff.rfl

/-- Characterization of `SetValued.SeqLowerHemicontinuousAt`. -/
theorem seqLowerHemicontinuousAt_iff {F : X → Set Y} {x₀ : X} :
    SeqLowerHemicontinuousAt F x₀ ↔
      ∀ y₀ ∈ F x₀, ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∃ y : ℕ → Y, Tendsto y atTop (𝓝 y₀) ∧ ∀ᶠ n in atTop, y n ∈ F (x n) :=
  Iff.rfl

/-- A set-valued correspondence `F : X → Set Y` is *sequentially lower hemicontinuous* if it is
sequentially lower hemicontinuous at every point of `X`. -/
def SeqLowerHemicontinuous (F : X → Set Y) : Prop :=
  ∀ x₀ : X, SeqLowerHemicontinuousAt F x₀

/-- Definitional characterization of `SetValued.SeqLowerHemicontinuous`. -/
theorem seqLowerHemicontinuous_def (F : X → Set Y) :
    SeqLowerHemicontinuous F ↔ ∀ x₀ : X, SeqLowerHemicontinuousAt F x₀ :=
  Iff.rfl

/-- Characterization of `SetValued.SeqLowerHemicontinuous`. -/
theorem seqLowerHemicontinuous_iff {F : X → Set Y} :
    SeqLowerHemicontinuous F ↔
      ∀ x₀ : X, ∀ y₀ ∈ F x₀, ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
        ∃ y : ℕ → Y, Tendsto y atTop (𝓝 y₀) ∧ ∀ᶠ n in atTop, y n ∈ F (x n) :=
  Iff.rfl

/-- Pointwise specialization of `SetValued.SeqLowerHemicontinuous`. -/
theorem SeqLowerHemicontinuous.seqLowerHemicontinuousAt {F : X → Set Y}
    (hF : SeqLowerHemicontinuous F) (x₀ : X) : SeqLowerHemicontinuousAt F x₀ :=
  hF x₀

/-- If `𝓝 x₀` is countably generated, sequential lower hemicontinuity at `x₀` implies
`LowerHemicontinuousAt F x₀`. -/
theorem SeqLowerHemicontinuousAt.lowerHemicontinuousAt {F : X → Set Y} {x₀ : X}
    [(𝓝 x₀).IsCountablyGenerated] (hF : SeqLowerHemicontinuousAt F x₀) :
    LowerHemicontinuousAt F x₀ := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y₀, hy₀F, hy₀U⟩
  by_contra hc
  rw [Filter.not_eventually] at hc
  obtain ⟨x, hx, hxU⟩ := exists_seq_forall_of_frequently hc
  obtain ⟨y, hy_lim, hy_mem⟩ := hF y₀ hy₀F x hx
  obtain ⟨n, hnU, hnF⟩ := ((hy_lim.eventually (hU.mem_nhds hy₀U)).and hy_mem).exists
  exact hxU n ⟨y n, hnF, hnU⟩

/-- On a first-countable domain, sequential lower hemicontinuity implies `LowerHemicontinuous`. -/
theorem SeqLowerHemicontinuous.lowerHemicontinuous {F : X → Set Y}
    [FirstCountableTopology X] (hF : SeqLowerHemicontinuous F) :
    LowerHemicontinuous F :=
  fun x₀ ↦ (hF x₀).lowerHemicontinuousAt

/-- If `F` is lower hemicontinuous at `x₀` and `𝓝 y₀` is countably generated, then every
sequence `x n → x₀` admits a companion sequence `y n → y₀` with `y n ∈ F (x n)` eventually. -/
theorem _root_.LowerHemicontinuousAt.seqLowerHemicontinuousAt {F : X → Set Y} {x₀ : X}
    (hF : LowerHemicontinuousAt F x₀) {y₀ : Y} (hy₀ : y₀ ∈ F x₀)
    [(𝓝 y₀).IsCountablyGenerated] :
    ∀ x : ℕ → X, Tendsto x atTop (𝓝 x₀) →
      ∃ y : ℕ → Y, Tendsto y atTop (𝓝 y₀) ∧ ∀ᶠ n in atTop, y n ∈ F (x n) :=
  fun _ hx ↦
    let ⟨y, hy_mem, hy_lim⟩ := hF.exists_seq_tendsto hx hy₀
    ⟨y, hy_lim, hy_mem⟩

/-- On a first-countable codomain, `LowerHemicontinuousAt F x₀` implies sequential lower
hemicontinuity at `x₀`. -/
theorem _root_.LowerHemicontinuousAt.seqLowerHemicontinuousAt_of_firstCountable
    {F : X → Set Y} {x₀ : X} [FirstCountableTopology Y]
    (hF : LowerHemicontinuousAt F x₀) :
    SeqLowerHemicontinuousAt F x₀ :=
  fun _ hy₀ ↦ hF.seqLowerHemicontinuousAt hy₀

/-- On a first-countable codomain, `LowerHemicontinuous F` implies sequential lower
hemicontinuity. -/
theorem _root_.LowerHemicontinuous.seqLowerHemicontinuous {F : X → Set Y}
    [FirstCountableTopology Y] (hF : LowerHemicontinuous F) :
    SeqLowerHemicontinuous F :=
  fun x₀ _ hy₀ ↦ LowerHemicontinuousAt.seqLowerHemicontinuousAt (hF x₀) hy₀

/-- Pointwise composition of sequentially lower hemicontinuous correspondences is sequentially
lower hemicontinuous at `x₀`. -/
theorem SeqLowerHemicontinuousAt.biUnion {Z : Type*} [TopologicalSpace Z]
    {F : X → Set Y} {G : Y → Set Z} {x₀ : X}
    (hF : SeqLowerHemicontinuousAt F x₀)
    (hG : ∀ y₀ ∈ F x₀, SeqLowerHemicontinuousAt G y₀) :
    SeqLowerHemicontinuousAt (fun x ↦ ⋃ y ∈ F x, G y) x₀ := by
  intro z₀ hz₀ x hx
  rw [mem_iUnion₂] at hz₀
  obtain ⟨y₀, hy₀, hz₀G⟩ := hz₀
  obtain ⟨y, hy_lim, hy_mem⟩ := hF y₀ hy₀ x hx
  obtain ⟨z, hz_lim, hz_mem⟩ := hG y₀ hy₀ z₀ hz₀G y hy_lim
  refine ⟨z, hz_lim, ?_⟩
  filter_upwards [hy_mem, hz_mem] with n hyn hzn
  exact mem_iUnion₂.mpr ⟨y n, hyn, hzn⟩

/-- Composition of sequentially lower hemicontinuous correspondences is sequentially lower
hemicontinuous. -/
theorem SeqLowerHemicontinuous.biUnion {Z : Type*} [TopologicalSpace Z]
    {F : X → Set Y} {G : Y → Set Z}
    (hF : SeqLowerHemicontinuous F) (hG : SeqLowerHemicontinuous G) :
    SeqLowerHemicontinuous (fun x ↦ ⋃ y ∈ F x, G y) :=
  fun x₀ ↦ (hF x₀).biUnion fun y₀ _ ↦ hG y₀

end SequentialHemicontinuity

/-! ## Measurable Selection on Compact Metric Spaces and Intervals -/

section MeasurableSelection

private structure StepApprox (K F : Type*) [MeasurableSpace K] [TopologicalSpace K] where
  m : ℕ
  sets : Fin m → Set K
  compacts : Fin m → Set K
  vals : Fin m → F
  meas : ∀ i, MeasurableSet (sets i)
  disj : Pairwise (Disjoint on sets)
  cover : ⋃ i, sets i = Set.univ
  sub_compact : ∀ i, sets i ⊆ compacts i
  isCompact : ∀ i, IsCompact (compacts i)

private noncomputable def StepApprox.toFun {K F : Type*} [MeasurableSpace K] [TopologicalSpace K]
    [AddCommMonoid F] (S : StepApprox K F) (t : K) : F :=
  ∑ i : Fin S.m, (S.sets i).indicator (fun _ ↦ S.vals i) t

private lemma StepApprox.stronglyMeasurable {K F : Type*} [MeasurableSpace K] [TopologicalSpace K]
    [TopologicalSpace F] [AddCommMonoid F] [ContinuousAdd F] (S : StepApprox K F) :
    StronglyMeasurable S.toFun :=
  Finset.stronglyMeasurable_fun_sum _ fun i _ ↦ stronglyMeasurable_const.indicator (S.meas i)

private lemma StepApprox.toFun_eq_of_mem {K F : Type*} [MeasurableSpace K] [TopologicalSpace K]
    [AddCommMonoid F] (S : StepApprox K F) {t : K} {i : Fin S.m} (ht : t ∈ S.sets i) :
    S.toFun t = S.vals i := by
  classical
  dsimp only [StepApprox.toFun]
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem ht _
  · intro j _ hj
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (S.disj hj.symm) ht) _
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma exists_stepApprox_zero {K F : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup F]
    (Ψ : K → Set F) (hΨ_ne : ∀ t, (Ψ t).Nonempty) (hΨ_lhc : LowerHemicontinuous Ψ) :
    ∃ S : StepApprox K F, ∀ i, ∀ t ∈ S.compacts i, ∃ y ∈ Ψ t, dist (S.vals i) y < 1 := by
  classical
  have hball : ∀ t : K, ∃ y ∈ Ψ t, ∃ r > 0,
      ∀ t' ∈ Metric.closedBall t r, (Ψ t' ∩ Metric.ball y 1).Nonempty := by
    intro t
    obtain ⟨y, hy⟩ := hΨ_ne t
    have hnhds : {t' | (Ψ t' ∩ Metric.ball y 1).Nonempty} ∈ 𝓝 t :=
      (lowerHemicontinuousAt_iff.mp (hΨ_lhc t)) (Metric.ball y 1) Metric.isOpen_ball
        ⟨y, hy, Metric.mem_ball_self zero_lt_one⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
    exact ⟨y, hy, r, hr, hsub⟩
  choose y _ r hr hsub using hball
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun t : K ↦ Metric.ball t (r t)) (fun _ ↦ Metric.isOpen_ball)
    fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hr t)⟩
  let e := T.equivFin
  let m := T.card
  let pt : Fin m → K := fun i ↦ (e.symm i).1
  let B : Fin m → Set K := fun i ↦ Metric.ball (pt i) (r (pt i))
  let sets : Fin m → Set K := fun i ↦ B i \ ⋃ j ∈ Finset.univ.filter (· < i), B j
  have hmeas : ∀ i, MeasurableSet (sets i) := fun i ↦
    Metric.isOpen_ball.measurableSet.diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hdisj : Pairwise (Disjoint on sets) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro t hti htj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact htj.2 (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) hti.1)
    · exact hti.2 (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) htj.1)
  have hcover : ⋃ i, sets i = Set.univ := by
    ext t
    simp only [mem_iUnion, mem_univ, iff_true]
    have htT : ∃ c ∈ T, t ∈ Metric.ball c (r c) := by
      simpa using hT (mem_univ t)
    obtain ⟨c, hcT, htc⟩ := htT
    let S_t : Finset (Fin m) := Finset.univ.filter (fun i ↦ t ∈ B i)
    have hS_ne : S_t.Nonempty := ⟨e ⟨c, hcT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [B, pt] using htc⟩⟩
    let i₀ := S_t.min' hS_ne
    have hi₀ := Finset.mem_filter.mp (S_t.min'_mem hS_ne)
    refine ⟨i₀, hi₀.2, ?_⟩
    intro hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨j, hj, htj⟩ := hmem
    have hjlt : j < i₀ := (Finset.mem_filter.mp hj).2
    have hjS : j ∈ S_t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj⟩
    exact absurd (S_t.min'_le j hjS) (not_le_of_gt hjlt)
  refine ⟨⟨m, sets, fun i ↦ Metric.closedBall (pt i) (r (pt i)), fun i ↦ y (pt i),
    hmeas, hdisj, hcover, fun i ↦ Set.sdiff_subset.trans Metric.ball_subset_closedBall,
    fun i ↦ isCompact_closedBall _ _⟩, fun i t ht ↦ ?_⟩
  obtain ⟨z, hzΨ, hzball⟩ := hsub (pt i) t ht
  exact ⟨z, hzΨ, by simpa [dist_comm] using hzball⟩

private lemma exists_stepApprox_succ {K F : Type*} [MetricSpace K] [CompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [NormedAddCommGroup F]
    (Ψ : K → Set F) (hΨ_ne : ∀ t, (Ψ t).Nonempty) (hΨ_lhc : LowerHemicontinuous Ψ)
    {r : ℝ} (hr : 0 < r) (S : StepApprox K F)
    (hS : ∀ i, ∀ t ∈ S.compacts i, ∃ y ∈ Ψ t, dist (S.vals i) y < r) :
    ∃ S' : StepApprox K F,
      (∀ j, ∀ t ∈ S'.compacts j, ∃ y ∈ Ψ t, dist (S'.vals j) y < r / 2) ∧
      ∀ t : K, dist (S'.toFun t) (S.toFun t) < r := by
  classical
  have hlocal : ∀ i : Fin S.m, ∀ t : K, ∃ y ∈ Ψ t, ∃ ρ > 0,
      (t ∈ S.compacts i → dist (S.vals i) y < r) ∧
      ∀ t' ∈ Metric.closedBall t ρ, (Ψ t' ∩ Metric.ball y (r / 2)).Nonempty := by
    intro i t
    by_cases ht : t ∈ S.compacts i
    · obtain ⟨y, hyΨ, hdist⟩ := hS i t ht
      have hnhds : {t' | (Ψ t' ∩ Metric.ball y (r / 2)).Nonempty} ∈ 𝓝 t :=
        (lowerHemicontinuousAt_iff.mp (hΨ_lhc t)) (Metric.ball y (r / 2)) Metric.isOpen_ball
          ⟨y, hyΨ, Metric.mem_ball_self (half_pos hr)⟩
      obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
      exact ⟨y, hyΨ, ρ, hρ, fun _ ↦ hdist, hsub⟩
    · obtain ⟨y, hyΨ⟩ := hΨ_ne t
      have hnhds : {t' | (Ψ t' ∩ Metric.ball y (r / 2)).Nonempty} ∈ 𝓝 t :=
        (lowerHemicontinuousAt_iff.mp (hΨ_lhc t)) (Metric.ball y (r / 2)) Metric.isOpen_ball
          ⟨y, hyΨ, Metric.mem_ball_self (half_pos hr)⟩
      obtain ⟨ρ, hρ, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnhds
      exact ⟨y, hyΨ, ρ, hρ, fun h ↦ absurd h ht, hsub⟩
  choose y _ ρ hρ hdist_lt hsub using hlocal
  have hcov_i : ∀ i : Fin S.m, ∃ T : Finset (S.compacts i),
      S.compacts i ⊆ ⋃ t ∈ T, Metric.ball t.1 (ρ i t.1) := by
    intro i
    have : CompactSpace (S.compacts i) := isCompact_iff_compactSpace.mp (S.isCompact i)
    obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
      (fun t : S.compacts i ↦ Subtype.val ⁻¹' Metric.ball t.1 (ρ i t.1))
      (fun _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
      (fun t _ ↦ mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hρ i t.1)⟩)
    refine ⟨T, fun x hx ↦ ?_⟩
    obtain ⟨t, htT, hxt⟩ := mem_iUnion₂.mp (hT (mem_univ (⟨x, hx⟩ : S.compacts i)))
    exact mem_iUnion₂.mpr ⟨t, htT, hxt⟩
  choose T hT using hcov_i
  let Pair := Σ i : Fin S.m, T i
  let e := Fintype.equivFin Pair
  let m' := Fintype.card Pair
  let W : ∀ i : Fin S.m, T i → Set K := fun i k ↦ Metric.ball k.1.1 (ρ i k.1.1)
  let sets' : Fin m' → Set K := fun idx ↦
    let ⟨i, k⟩ := e.symm idx
    (S.sets i ∩ W i k) \
      ⋃ l ∈ Finset.univ.filter (· < (T i).equivFin k), W i ((T i).equivFin.symm l)
  let compacts' : Fin m' → Set K := fun idx ↦
    let ⟨i, k⟩ := e.symm idx
    Metric.closedBall k.1.1 (ρ i k.1.1)
  let vals' : Fin m' → F := fun idx ↦
    let ⟨i, k⟩ := e.symm idx
    y i k.1.1
  have hmeas' : ∀ idx, MeasurableSet (sets' idx) := by
    intro idx
    rcases hidx : e.symm idx with ⟨i, k⟩
    simp only [sets', hidx]
    exact (S.meas i |>.inter Metric.isOpen_ball.measurableSet).diff
      (Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet)
  have hdisj' : Pairwise (Disjoint on sets') := by
    intro idx₁ idx₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro t ht₁ ht₂
    rcases h1 : e.symm idx₁ with ⟨i₁, k₁⟩
    rcases h2 : e.symm idx₂ with ⟨i₂, k₂⟩
    simp only [sets', h1, h2] at ht₁ ht₂
    by_cases hi : i₁ = i₂
    · subst hi
      have hk_ne : (T i₁).equivFin k₁ ≠ (T i₁).equivFin k₂ := by
        intro heq
        apply hne
        apply e.symm.injective
        rw [h1, h2]
        congr 1
        exact (T i₁).equivFin.injective heq
      rcases lt_or_gt_of_ne hk_ne with hlt | hgt
      · refine ht₂.2 (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) ?_)
        simpa using ht₁.1.2
      · refine ht₁.2 (mem_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩) ?_)
        simpa using ht₂.1.2
    · exact Set.disjoint_left.mp (S.disj hi) ht₁.1.1 ht₂.1.1
  have hcover' : ⋃ idx, sets' idx = Set.univ := by
    ext t
    simp only [mem_iUnion, mem_univ, iff_true]
    have ht_cov : t ∈ ⋃ i, S.sets i := S.cover.symm ▸ mem_univ t
    obtain ⟨i, hti⟩ := mem_iUnion.mp ht_cov
    have htc : t ∈ ⋃ k ∈ T i, Metric.ball k.1 (ρ i k.1) := hT i (S.sub_compact i hti)
    obtain ⟨k, hkT, htk⟩ := mem_iUnion₂.mp htc
    let F_t : Finset (Fin (T i).card) :=
      Finset.univ.filter (fun l ↦ t ∈ W i ((T i).equivFin.symm l))
    have hF_ne : F_t.Nonempty := ⟨(T i).equivFin ⟨k, hkT⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [W] using htk⟩⟩
    let l₀ := F_t.min' hF_ne
    let k₀ := (T i).equivFin.symm l₀
    have hl₀ : t ∈ W i k₀ := (Finset.mem_filter.mp (F_t.min'_mem hF_ne)).2
    refine ⟨e ⟨i, k₀⟩, ?_⟩
    simp only [sets', Equiv.symm_apply_apply]
    refine ⟨⟨hti, hl₀⟩, ?_⟩
    intro hmem
    rw [mem_iUnion₂] at hmem
    obtain ⟨l, hl, htl⟩ := hmem
    have hllt : l < (T i).equivFin k₀ := (Finset.mem_filter.mp hl).2
    rw [Equiv.apply_symm_apply] at hllt
    have hlF : l ∈ F_t := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htl⟩
    exact absurd (F_t.min'_le l hlF) (not_le_of_gt hllt)
  let S' : StepApprox K F := ⟨m', sets', compacts', vals', hmeas', hdisj', hcover',
    fun idx ↦ by
      rcases hidx : e.symm idx with ⟨i, k⟩
      simp only [sets', compacts', hidx]
      exact Set.sdiff_subset.trans (inter_subset_right.trans Metric.ball_subset_closedBall),
    fun idx ↦ by
      rcases hidx : e.symm idx with ⟨i, k⟩
      simp only [compacts', hidx]
      exact isCompact_closedBall _ _⟩
  refine ⟨S', fun idx t ht ↦ ?_, fun t ↦ ?_⟩
  · rcases hidx : e.symm idx with ⟨i, k⟩
    simp only [S', compacts', vals', hidx] at ht ⊢
    obtain ⟨z, hzΨ, hzball⟩ := hsub i k.1.1 t ht
    exact ⟨z, hzΨ, by simpa [dist_comm] using hzball⟩
  · have ht_cov : t ∈ ⋃ idx, S'.sets idx := S'.cover.symm ▸ mem_univ t
    obtain ⟨idx, htidx⟩ := mem_iUnion.mp ht_cov
    rw [S'.toFun_eq_of_mem htidx]
    rcases hidx : e.symm idx with ⟨i, k⟩
    have hti : t ∈ S.sets i := by
      simp only [S', sets', hidx] at htidx
      exact htidx.1.1
    rw [S.toFun_eq_of_mem hti]
    simp only [S', vals', hidx]
    rw [dist_comm]
    exact hdist_lt i k.1.1 k.1.2

/-- **Measurable selection on compact metric spaces**: if `Ψ : K → Set F` is lower hemicontinuous
on a compact metric Borel space `K` with nonempty closed values in a complete normed additive
commutative group `F`, then there exists a strongly measurable function `u : K → F` such that
`u t ∈ Ψ t` for all `t : K`. -/
theorem exists_stronglyMeasurable_mem_of_lowerHemicontinuous
    {K F : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    [NormedAddCommGroup F] [CompleteSpace F]
    {Ψ : K → Set F}
    (hΨ : ∀ t : K, (Ψ t).Nonempty ∧ IsClosed (Ψ t))
    (hΨ_lhc : LowerHemicontinuous Ψ) :
    ∃ u : K → F, StronglyMeasurable u ∧ ∀ t : K, u t ∈ Ψ t := by
  classical
  have hΨ_ne : ∀ t, (Ψ t).Nonempty := fun t ↦ (hΨ t).1
  obtain ⟨S₀, hS₀⟩ := exists_stepApprox_zero Ψ hΨ_ne hΨ_lhc
  have hseq : ∃ S : ℕ → StepApprox K F,
      (∀ n i, ∀ t ∈ (S n).compacts i, ∃ y ∈ Ψ t, dist ((S n).vals i) y < (1 / 2 : ℝ) ^ n) ∧
      (∀ n (t : K), dist ((S (n + 1)).toFun t) ((S n).toFun t) < (1 / 2 : ℝ) ^ n) := by
    let P : ℕ → StepApprox K F → Prop := fun n S ↦
      ∀ i, ∀ t ∈ S.compacts i, ∃ y ∈ Ψ t, dist (S.vals i) y < (1 / 2 : ℝ) ^ n
    have hP0 : P 0 S₀ := by simpa [P] using hS₀
    have hPsucc : ∀ n S, P n S → ∃ S', P (n + 1) S' ∧
        ∀ t : K, dist (S'.toFun t) (S.toFun t) < (1 / 2 : ℝ) ^ n := by
      intro n S hS
      obtain ⟨S', hS', hdist⟩ :=
        exists_stepApprox_succ Ψ hΨ_ne hΨ_lhc (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n) S hS
      refine ⟨S', fun j t ht ↦ ?_, hdist⟩
      simpa [P, pow_succ, div_eq_mul_inv] using hS' j t ht
    choose next hnext_P hnext_dist using hPsucc
    let SPair : ∀ n : ℕ, {S : StepApprox K F // P n S} :=
      Nat.rec ⟨S₀, hP0⟩ fun n ⟨S, hS⟩ ↦ ⟨next n S hS, hnext_P n S hS⟩
    let S : ℕ → StepApprox K F := fun n ↦ (SPair n).1
    have hSP : ∀ n, P n (S n) := fun n ↦ (SPair n).2
    exact ⟨S, hSP, fun n t ↦ hnext_dist n (S n) (hSP n) t⟩
  obtain ⟨S, hSP, hSdist⟩ := hseq
  let uSeq : ℕ → K → F := fun n ↦ (S n).toFun
  have huSeq_meas : ∀ n, StronglyMeasurable (uSeq n) := fun n ↦ (S n).stronglyMeasurable
  have hcauchy : ∀ t : K, CauchySeq (fun n ↦ uSeq n t) := by
    intro t
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) fun n ↦ ?_
    rw [one_mul, dist_comm]
    exact (hSdist n t).le
  let u : K → F := fun t ↦ limUnder atTop (fun n ↦ uSeq n t)
  have hu_lim : ∀ t : K, Tendsto (fun n ↦ uSeq n t) atTop (𝓝 (u t)) :=
    fun t ↦ (hcauchy t).tendsto_limUnder
  refine ⟨u, stronglyMeasurable_of_tendsto atTop huSeq_meas (tendsto_pi_nhds.mpr hu_lim),
    fun t ↦ ?_⟩
  have hmem_approx : ∀ n : ℕ, ∃ y ∈ Ψ t, dist (uSeq n t) y < (1 / 2 : ℝ) ^ n := by
    intro n
    have hcov : t ∈ ⋃ i, (S n).sets i := (S n).cover.symm ▸ mem_univ _
    obtain ⟨i, hi⟩ := mem_iUnion.mp hcov
    simpa [uSeq, (S n).toFun_eq_of_mem hi] using hSP n i t ((S n).sub_compact i hi)
  choose y hyΨ hydist using hmem_approx
  have hy_lim : Tendsto y atTop (𝓝 (u t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ (1 / 2 : ℝ) ^ n + dist (uSeq n t) (u t))
      (fun _ ↦ dist_nonneg) (fun n ↦ ?_) ?_
    · exact (dist_triangle_left (y n) (u t) (uSeq n t)).trans
        (add_le_add (hydist n).le le_rfl)
    · have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      simpa using hpow.add (tendsto_iff_dist_tendsto_zero.mp (hu_lim t))
  exact (hΨ t).2.mem_of_tendsto hy_lim (Eventually.of_forall hyΨ)

/-- **Measurable selection on compact intervals**: if `Ψ : ℝ → Set F` is lower hemicontinuous on
`Set.Icc a b` with nonempty closed values in a complete normed additive commutative group `F`, then
there exists a strongly measurable function `u : ℝ → F` such that `u t ∈ Ψ t` for all
`t ∈ Set.Icc a b`. -/
theorem exists_stronglyMeasurable_mem_of_lowerHemicontinuousOn
    {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {a b : ℝ} {Ψ : ℝ → Set F}
    (hΨ : ∀ t ∈ Set.Icc a b, (Ψ t).Nonempty ∧ IsClosed (Ψ t))
    (hΨ_lhc : LowerHemicontinuous (fun t : Set.Icc a b ↦ Ψ t.1)) :
    ∃ u : ℝ → F, StronglyMeasurable u ∧ ∀ t ∈ Set.Icc a b, u t ∈ Ψ t := by
  have : CompactSpace (Set.Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨uK, huK_meas, huK_mem⟩ :=
    exists_stronglyMeasurable_mem_of_lowerHemicontinuous
      (K := Set.Icc a b) (Ψ := fun t : Set.Icc a b ↦ Ψ t.1) (fun t ↦ hΨ t.1 t.2) hΨ_lhc
  refine ⟨Function.extend Subtype.val uK (fun _ ↦ 0),
    (MeasurableEmbedding.subtype_coe measurableSet_Icc).stronglyMeasurable_extend
      huK_meas stronglyMeasurable_const,
    fun t ht ↦ ?_⟩
  rw [Subtype.val_injective.extend_apply uK (fun _ ↦ 0) ⟨t, ht⟩]
  exact huK_mem ⟨t, ht⟩

end MeasurableSelection

end SetValued
