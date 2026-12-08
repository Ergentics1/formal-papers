module

public import PaperLib.Topology.MetricSpace.AlmostHomogeneous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Internal Open-Ball Covering Numbers and Local Metric Entropy

This module develops internal open-ball covering numbers (`Metric.internalOpenCoveringNumber`) and
the local metric entropy integral (`Metric.localEntropyIntegral`, `Metric.localEntropyLinteg`,
`Metric.HasBoundedLocalEntropy`) on arbitrary pseudometric spaces $(X, d)$.

Internal open-ball covering numbers count the minimal cardinality of a finite subset $s \subseteq A$
whose open $\rho$-balls cover $A$. We establish half-radius set monotonicity
$N_{\mathrm{int}}(A, \rho) \le N_{\mathrm{int}}(B, \rho/2)$, two-sided comparisons with
`Metric.openCoveringNumber`, `Metric.coveringNumber`, `Metric.externalCoveringNumber`, and
`Metric.IsSeparatedBy`, exact evaluation on separated ball unions, isometry invariance, and total
boundedness characterizations. We then define the local entropy integrand
$\sqrt{1 + \log N_{\mathrm{int}}(A, r)}$, the local entropy integral `Metric.localEntropyIntegral`,
its extended-real counterpart `Metric.localEntropyLinteg` (mapping $\infty$ to $\top$),
`Metric.HasBoundedLocalEntropy`, separated-cover lower bounds, divergence obstructions, surjective
isometry transfer, and nontrivial witnesses on $\mathbb{R}$ and $\mathbb{N} \to_b \mathbb{R}$.

## Main declarations

* `Metric.internalOpenCoveringNumber`, `Metric.internalOpenCoveringNumber_def`,
  `Metric.internalOpenCoveringNumber_empty`, `Metric.internalOpenCoveringNumber_singleton`,
  `Metric.internalOpenCoveringNumber_singleton_of_nonpos`,
  `Metric.internalOpenCoveringNumber_eq_zero`, `Metric.internalOpenCoveringNumber_pos_iff`,
  `Metric.internalOpenCoveringNumber_le_card_of_cover`,
  `Metric.exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_le`,
  `Metric.exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top`,
  `Metric.internalOpenCoveringNumber_anti_radius`: internal open-ball covering numbers.
* `Metric.openCoveringNumber_le_internalOpenCoveringNumber`,
  `Metric.internalOpenCoveringNumber_le_openCoveringNumber_half`,
  `Metric.internalOpenCoveringNumber_mono_set_half`,
  `Metric.finset_card_le_internalOpenCoveringNumber_of_isSeparatedBy`,
  `Metric.internalOpenCoveringNumber_eq_card_of_ball_union`,
  `Metric.externalCoveringNumber_le_openCoveringNumber`,
  `Metric.openCoveringNumber_le_externalCoveringNumber_half`,
  `Metric.internalOpenCoveringNumber_le_externalCoveringNumber_third`,
  `Metric.coveringNumber_le_internalOpenCoveringNumber`,
  `Metric.internalOpenCoveringNumber_le_coveringNumber_third`,
  `Isometry.internalOpenCoveringNumber_image`, `Metric.internalOpenCoveringNumber_subtype_image`,
  `Metric.totallyBounded_iff_forall_openCoveringNumber_lt_top`,
  `Metric.totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top`: covering bridges,
  separation bounds, isometry invariance, and total boundedness.
* `Metric.localEntropyIntegrand`, `Metric.localEntropyIntegral`, `Metric.localEntropyLinteg`,
  `Metric.localEntropyIntegral_eq_half_integral_zero_two`, `Metric.one_le_localEntropyLinteg`,
  `Metric.localEntropyLinteg_eq_top_of_not_totallyBounded`,
  `Metric.totallyBounded_of_localEntropyLinteg_lt_top`,
  `Metric.intervalIntegrable_localEntropyIntegrand_of_localEntropyLinteg_lt_top`,
  `Metric.ofReal_localEntropyIntegral_eq_localEntropyLinteg`,
  `Metric.localEntropyLinteg_le_ofReal_iff`,
  `Metric.mul_sqrt_one_add_log_le_localEntropyIntegral`, `Metric.HasBoundedLocalEntropy`,
  `Metric.hasBoundedLocalEntropy_iff_exists`, `Metric.hasBoundedLocalEntropy_iff_limsup_lt_top`,
  `Metric.hasBoundedLocalEntropy_iff_exists_localEntropyIntegral`,
  `Metric.HasBoundedLocalEntropy.eventually_totallyBounded`,
  `Metric.HasBoundedLocalEntropy.isBigO_localEntropyIntegral`,
  `Metric.not_hasBoundedLocalEntropy_of_tendsto_atTop`,
  `Metric.not_hasBoundedLocalEntropy_of_localEntropyLinteg_tendsto_top`,
  `Isometry.localEntropyIntegral_eq`, `Isometry.localEntropyLinteg_eq`,
  `Isometry.hasBoundedLocalEntropy_iff`: local metric entropy integrals and boundedness API.
* `Metric.internalOpenCoveringNumber_ball_zero_real_le`,
  `Metric.intervalIntegrable_localEntropyIntegrand_ball_zero_real`,
  `Metric.localEntropyIntegral_zero_real_le`, `Metric.hasBoundedLocalEntropy_zero_real`,
  `Metric.internalOpenCoveringNumber_ball_boundedContinuousFunction_nat_real`,
  `Metric.not_totallyBounded_ball_boundedContinuousFunction_nat_real`,
  `Metric.localEntropyLinteg_ball_boundedContinuousFunction_nat_real`,
  `Metric.not_hasBoundedLocalEntropy_boundedContinuousFunction_nat_real`: concrete witnesses.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Metric

/-! ### Internal Open-Ball Covering Numbers -/

section InternalOpenCovering

variable {X : Type*} [PseudoMetricSpace X]

/-- The internal open-ball covering number of a subset `A` of a pseudometric space `X` at
radius `ρ`: the infimum in `ℕ∞` of the cardinalities of finite subsets `s ⊆ A` whose open
`ρ`-balls cover `A` (equal to `⊤` when no finite internal cover exists). -/
noncomputable def internalOpenCoveringNumber (A : Set X) (ρ : ℝ) : ℕ∞ :=
  ⨅ (s : Finset X) (_ : (s : Set X) ⊆ A) (_ : A ⊆ ⋃ x ∈ s, ball x ρ), (s.card : ℕ∞)

/-- Definitional unfolding of `Metric.internalOpenCoveringNumber`. -/
lemma internalOpenCoveringNumber_def (A : Set X) (ρ : ℝ) :
    internalOpenCoveringNumber A ρ =
      ⨅ (s : Finset X) (_ : (s : Set X) ⊆ A) (_ : A ⊆ ⋃ x ∈ s, ball x ρ), (s.card : ℕ∞) :=
  rfl

@[simp, grind =]
lemma internalOpenCoveringNumber_empty (ρ : ℝ) :
    internalOpenCoveringNumber (∅ : Set X) ρ = 0 :=
  le_antisymm (iInf₂_le (∅ : Finset X) (by simp) |>.trans (iInf_le _ (by simp))) zero_le

/-- If `s : Finset X` is contained in `A` and its open `ρ`-balls cover `A`, then
`internalOpenCoveringNumber A ρ ≤ s.card`. -/
lemma internalOpenCoveringNumber_le_card_of_cover {A : Set X} {ρ : ℝ} {s : Finset X}
    (hsub : (s : Set X) ⊆ A) (hcov : A ⊆ ⋃ x ∈ s, ball x ρ) :
    internalOpenCoveringNumber A ρ ≤ s.card :=
  (iInf₂_le s hsub).trans (iInf_le _ hcov)

/-- If `internalOpenCoveringNumber A ρ ≤ n` for `n : ℕ`, then `A` is covered by at most `n` open
`ρ`-balls centered in `A`. -/
theorem exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_le {A : Set X} {ρ : ℝ}
    {n : ℕ} (h : internalOpenCoveringNumber A ρ ≤ n) :
    ∃ s : Finset X, (s : Set X) ⊆ A ∧ s.card ≤ n ∧ A ⊆ ⋃ x ∈ s, ball x ρ := by
  have hlt : internalOpenCoveringNumber A ρ < (n : ℕ∞) + 1 :=
    lt_of_le_of_lt h ((ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr le_rfl)
  rw [internalOpenCoveringNumber_def] at hlt; simp only [iInf_lt_iff] at hlt
  obtain ⟨s, hsub, hcov, hcard⟩ := hlt
  exact ⟨s, hsub, Nat.cast_le.mp (Order.le_of_lt_add_one hcard), hcov⟩

/-- If `internalOpenCoveringNumber A ρ < ⊤`, then `A` admits a finite internal cover by open
`ρ`-balls attaining the internal covering number. -/
theorem exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top {A : Set X} {ρ : ℝ}
    (h : internalOpenCoveringNumber A ρ < ⊤) :
    ∃ s : Finset X,
      (s : Set X) ⊆ A ∧ (s.card : ℕ∞) = internalOpenCoveringNumber A ρ ∧
        A ⊆ ⋃ x ∈ s, ball x ρ := by
  lift internalOpenCoveringNumber A ρ to ℕ using h.ne with n hn
  obtain ⟨s, hs_sub, hs_card, hs_cov⟩ :=
    exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_le (le_of_eq hn.symm)
  exact ⟨s, hs_sub, le_antisymm (Nat.cast_le.mpr hs_card)
    (hn ▸ internalOpenCoveringNumber_le_card_of_cover hs_sub hs_cov), hs_cov⟩

@[simp, grind =]
lemma internalOpenCoveringNumber_eq_zero {A : Set X} {ρ : ℝ} :
    internalOpenCoveringNumber A ρ = 0 ↔ A = ∅ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ internalOpenCoveringNumber_empty ρ⟩
  obtain ⟨s, -, hs_card, hs_cov⟩ :=
    exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_le (n := 0) h.le
  rw [Nat.le_zero, Finset.card_eq_zero] at hs_card
  subst hs_card; simpa using hs_cov

@[simp, grind =]
lemma internalOpenCoveringNumber_pos_iff {A : Set X} {ρ : ℝ} :
    0 < internalOpenCoveringNumber A ρ ↔ A.Nonempty := by
  rw [← not_iff_not]; simp [not_nonempty_iff_eq_empty]

/-- For a nonempty set `A` and nonpositive radius `ρ ≤ 0`, `internalOpenCoveringNumber A ρ = ⊤`. -/
lemma internalOpenCoveringNumber_eq_top_of_nonpos {A : Set X} {ρ : ℝ} (hA : A.Nonempty)
    (hρ : ρ ≤ 0) : internalOpenCoveringNumber A ρ = ⊤ := by
  rw [internalOpenCoveringNumber_def, iInf_eq_top]
  intro s; rw [iInf_eq_top]; intro _; rw [iInf_eq_top]; intro hcov
  obtain ⟨x, hx⟩ := hA
  rcases mem_iUnion₂.mp (hcov hx) with ⟨y, -, hxy⟩
  exact False.elim (not_lt_of_ge hρ (dist_nonneg.trans_lt (mem_ball.mp hxy)))

/-- At positive radius `0 < ρ`, every singleton has internal open covering number `1`. -/
lemma internalOpenCoveringNumber_singleton (x : X) {ρ : ℝ} (hρ : 0 < ρ) :
    internalOpenCoveringNumber ({x} : Set X) ρ = 1 := by
  refine le_antisymm ?_
    (Order.one_le_iff_pos.mpr (internalOpenCoveringNumber_pos_iff.mpr (singleton_nonempty x)))
  simpa using internalOpenCoveringNumber_le_card_of_cover (s := ({x} : Finset X))
    (by simp) (by simp [mem_ball_self hρ])

/-- At nonpositive radius `ρ ≤ 0`, every singleton has internal open covering number `⊤`. -/
lemma internalOpenCoveringNumber_singleton_of_nonpos (x : X) {ρ : ℝ} (hρ : ρ ≤ 0) :
    internalOpenCoveringNumber ({x} : Set X) ρ = ⊤ :=
  internalOpenCoveringNumber_eq_top_of_nonpos (singleton_nonempty x) hρ

/-- Radius antitonicity of `Metric.internalOpenCoveringNumber`. -/
lemma internalOpenCoveringNumber_anti_radius {A : Set X} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    internalOpenCoveringNumber A ρ₂ ≤ internalOpenCoveringNumber A ρ₁ :=
  le_iInf₂ fun _ hs ↦ le_iInf fun hcov ↦
    internalOpenCoveringNumber_le_card_of_cover hs
      (hcov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_ball hρ))

end InternalOpenCovering

/-! ### Bridges Across Covering Numbers, Separation, Isometries, and Total Boundedness -/

section Bridges

variable {X : Type*} [PseudoMetricSpace X]

/-- External open-ball covering numbers never exceed internal open-ball covering numbers. -/
lemma openCoveringNumber_le_internalOpenCoveringNumber (A : Set X) (ρ : ℝ) :
    openCoveringNumber A ρ ≤ internalOpenCoveringNumber A ρ :=
  le_iInf₂ fun _ _ ↦ le_iInf fun hcov ↦ openCoveringNumber_le_card_of_cover hcov

/-- Replacing external `(ρ / 2)`-ball centers by points inside `A` doubles the radius:
`internalOpenCoveringNumber A ρ ≤ openCoveringNumber A (ρ / 2)`. -/
theorem internalOpenCoveringNumber_le_openCoveringNumber_half {A : Set X} {ρ : ℝ} :
    internalOpenCoveringNumber A ρ ≤ openCoveringNumber A (ρ / 2) := by
  classical
  rw [openCoveringNumber_def]
  refine le_iInf₂ fun s hs_cov ↦ ?_
  let s₀ : Finset X := s.filter fun y ↦ ∃ a : X, a ∈ A ∧ dist a y < ρ / 2
  choose f hfA hfd using fun y : s₀ ↦ (Finset.mem_filter.mp y.2).2
  let t : Finset X := s₀.attach.image f
  have ht_sub : (t : Set X) ⊆ A := by
    rw [Finset.coe_image]; rintro _ ⟨y, -, rfl⟩; exact hfA y
  have ht_cov : A ⊆ ⋃ x ∈ t, ball x ρ := fun a ha ↦ by
    rcases mem_iUnion₂.mp (hs_cov ha) with ⟨y, hy, hay⟩
    let y' : s₀ := ⟨y, Finset.mem_filter.mpr ⟨hy, a, ha, mem_ball.mp hay⟩⟩
    refine mem_iUnion₂.mpr ⟨f y', Finset.mem_image.mpr ⟨y', Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [mem_ball] at hay ⊢
    have htri : dist a (f y') ≤ dist a y + dist y (f y') := dist_triangle a y (f y')
    rw [dist_comm y (f y')] at htri; linarith [hfd y']
  exact (internalOpenCoveringNumber_le_card_of_cover ht_sub ht_cov).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans
      (Finset.card_attach.trans_le (Finset.card_filter_le _ _))))

/-- Half-radius set monotonicity for `Metric.internalOpenCoveringNumber`: if `A ⊆ B`, then
`internalOpenCoveringNumber A ρ ≤ internalOpenCoveringNumber B (ρ / 2)`. -/
theorem internalOpenCoveringNumber_mono_set_half {A B : Set X} {ρ : ℝ} (hAB : A ⊆ B) :
    internalOpenCoveringNumber A ρ ≤ internalOpenCoveringNumber B (ρ / 2) :=
  internalOpenCoveringNumber_le_openCoveringNumber_half.trans
    ((openCoveringNumber_mono_set hAB).trans (openCoveringNumber_le_internalOpenCoveringNumber B _))

/-- Pigeonhole lower bound from finite `ρ`-separated subsets of `A` to
`Metric.internalOpenCoveringNumber`. -/
theorem finset_card_le_internalOpenCoveringNumber_of_isSeparatedBy {A : Set X} {T : Finset X}
    {ρ r : ℝ} (hTA : (T : Set X) ⊆ A) (hsep : IsSeparatedBy ρ (T : Set X)) (hr : 2 * r ≤ ρ) :
    (T.card : ℕ∞) ≤ internalOpenCoveringNumber A r :=
  (finset_card_le_openCoveringNumber_of_isSeparatedBy hTA hsep hr).trans
    (openCoveringNumber_le_internalOpenCoveringNumber A r)

/-- Exact evaluation of `Metric.internalOpenCoveringNumber` when `A` is covered by open `ρ`-balls
around a finite `(2 * ρ)`-separated subset `T ⊆ A`. -/
theorem internalOpenCoveringNumber_eq_card_of_ball_union {A : Set X} {T : Finset X} {ρ : ℝ}
    (hTA : (T : Set X) ⊆ A) (hcov : A ⊆ ⋃ x ∈ T, ball x ρ)
    (hsep : IsSeparatedBy (2 * ρ) (T : Set X)) :
    internalOpenCoveringNumber A ρ = T.card :=
  le_antisymm (internalOpenCoveringNumber_le_card_of_cover hTA hcov)
    (finset_card_le_internalOpenCoveringNumber_of_isSeparatedBy hTA hsep le_rfl)

/-- External closed-ball covering numbers at nonnegative radius `ρ` never exceed
`Metric.openCoveringNumber A ρ`. -/
theorem externalCoveringNumber_le_openCoveringNumber {A : Set X} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    externalCoveringNumber (Real.toNNReal ρ) A ≤ openCoveringNumber A ρ := by
  rw [openCoveringNumber_def]
  refine le_iInf₂ fun s hs_cov ↦ ?_
  have hcov : IsCover (Real.toNNReal ρ) A (s : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal ρ hρ]
    exact hs_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
  exact hcov.externalCoveringNumber_le_encard.trans_eq (Set.encard_coe_eq_coe_finsetCard s)

private lemma exists_finset_isCover_of_externalCoveringNumber_lt_top {A : Set X} {r : ℝ≥0}
    (hlt : externalCoveringNumber r A < ⊤) :
    ∃ C : Finset X, (C.card : ℕ∞) ≤ externalCoveringNumber r A ∧ IsCover r A (C : Set X) := by
  classical
  lift externalCoveringNumber r A to ℕ using hlt.ne with n hn
  have hlt1 : externalCoveringNumber r A < (n : ℕ∞) + 1 :=
    hn ▸ (ENat.lt_add_one_iff (ENat.natCast_ne_top n)).mpr le_rfl
  rw [externalCoveringNumber] at hlt1; simp only [iInf_lt_iff] at hlt1
  obtain ⟨C, hC_cov, hC_card⟩ := hlt1
  have hC_le : C.encard ≤ n := Order.le_of_lt_add_one hC_card
  have hC_fin : C.Finite := Set.encard_lt_top_iff.mp (hC_le.trans_lt (ENat.natCast_lt_top n))
  exact ⟨hC_fin.toFinset, by simpa [Set.Finite.encard_eq_coe_toFinset_card hC_fin] using hC_le,
    by simpa using hC_cov⟩

/-- `Metric.openCoveringNumber A ρ` is at most the external closed-ball covering number at half
radius `ρ / 2` for `0 < ρ`. -/
theorem openCoveringNumber_le_externalCoveringNumber_half {A : Set X} {ρ : ℝ} (hρ : 0 < ρ) :
    openCoveringNumber A ρ ≤ externalCoveringNumber (Real.toNNReal (ρ / 2)) A := by
  rcases eq_or_lt_of_le (le_top : externalCoveringNumber (Real.toNNReal (ρ / 2)) A ≤ ⊤) with
    htop | hlt
  · exact htop ▸ le_top
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_isCover_of_externalCoveringNumber_lt_top hlt
  rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal (ρ / 2) (half_pos hρ).le] at hC_cov
  have hcov_ball : A ⊆ ⋃ x ∈ C, ball x ρ := hC_cov.trans fun z hz ↦ by
    rcases mem_iUnion₂.mp hz with ⟨c, hc, hzc⟩
    exact mem_iUnion₂.mpr ⟨c, hc, closedBall_subset_ball (half_lt_self hρ) hzc⟩
  exact (openCoveringNumber_le_card_of_cover hcov_ball).trans hC_card

/-- `Metric.internalOpenCoveringNumber A ρ` is at most the external closed-ball covering number at
radius `ρ / 3` for `0 < ρ`. -/
theorem internalOpenCoveringNumber_le_externalCoveringNumber_third {A : Set X} {ρ : ℝ}
    (hρ : 0 < ρ) :
    internalOpenCoveringNumber A ρ ≤ externalCoveringNumber (Real.toNNReal (ρ / 3)) A := by
  classical
  rcases eq_or_lt_of_le (le_top : externalCoveringNumber (Real.toNNReal (ρ / 3)) A ≤ ⊤) with
    htop | hlt
  · exact htop ▸ le_top
  obtain ⟨C, hC_card, hC_cov⟩ := exists_finset_isCover_of_externalCoveringNumber_lt_top hlt
  rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal (ρ / 3) (by positivity)] at hC_cov
  let s₀ : Finset X := C.filter fun c ↦ ∃ a : X, a ∈ A ∧ dist a c ≤ ρ / 3
  choose f hfA hfd using fun c : s₀ ↦ (Finset.mem_filter.mp c.2).2
  let t : Finset X := s₀.attach.image f
  have ht_sub : (t : Set X) ⊆ A := by
    rw [Finset.coe_image]; rintro _ ⟨c, -, rfl⟩; exact hfA c
  have ht_cov : A ⊆ ⋃ x ∈ t, ball x ρ := fun a ha ↦ by
    rcases mem_iUnion₂.mp (hC_cov ha) with ⟨c, hcC, hac⟩
    let c' : s₀ := ⟨c, Finset.mem_filter.mpr ⟨hcC, a, ha, mem_closedBall.mp hac⟩⟩
    refine mem_iUnion₂.mpr ⟨f c', Finset.mem_image.mpr ⟨c', Finset.mem_attach _ _, rfl⟩, ?_⟩
    rw [mem_ball]
    have htri : dist a (f c') ≤ dist a c + dist c (f c') := dist_triangle a c (f c')
    rw [dist_comm c (f c')] at htri; linarith [mem_closedBall.mp hac, hfd c']
  have ht_card : (t.card : ℕ∞) ≤ C.card := Nat.cast_le.mpr
    (Finset.card_image_le.trans (Finset.card_attach.trans_le (Finset.card_filter_le _ _)))
  exact (internalOpenCoveringNumber_le_card_of_cover ht_sub ht_cov).trans (ht_card.trans hC_card)

/-- Internal closed-ball covering numbers never exceed `Metric.internalOpenCoveringNumber` at
nonnegative radii. -/
theorem coveringNumber_le_internalOpenCoveringNumber {A : Set X} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    coveringNumber (Real.toNNReal ρ) A ≤ internalOpenCoveringNumber A ρ := by
  rw [internalOpenCoveringNumber_def]
  refine le_iInf₂ fun s hs_sub ↦ le_iInf fun hs_cov ↦ ?_
  have hcov : IsCover (Real.toNNReal ρ) A (s : Set X) := by
    rw [isCover_iff_subset_iUnion_closedBall, Real.coe_toNNReal ρ hρ]
    exact hs_cov.trans (iUnion₂_mono fun _ _ ↦ ball_subset_closedBall)
  exact (hcov.coveringNumber_le_encard hs_sub).trans_eq (Set.encard_coe_eq_coe_finsetCard s)

/-- `Metric.internalOpenCoveringNumber A ρ` is at most Mathlib's internal closed-ball covering
number `Metric.coveringNumber (Real.toNNReal (ρ / 3)) A` for `0 < ρ`. -/
theorem internalOpenCoveringNumber_le_coveringNumber_third {A : Set X} {ρ : ℝ} (hρ : 0 < ρ) :
    internalOpenCoveringNumber A ρ ≤ coveringNumber (Real.toNNReal (ρ / 3)) A :=
  (internalOpenCoveringNumber_le_externalCoveringNumber_third hρ).trans
    (externalCoveringNumber_le_coveringNumber _ A)

/-- Invariance of `Metric.internalOpenCoveringNumber` under arbitrary isometries of pseudometric
spaces. -/
theorem _root_.Isometry.internalOpenCoveringNumber_image {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (A : Set X) (ρ : ℝ) :
    internalOpenCoveringNumber (f '' A) ρ = internalOpenCoveringNumber A ρ := by
  classical
  refine le_antisymm ?_ ?_
  · rw [internalOpenCoveringNumber_def]
    refine le_iInf₂ fun s hs_sub ↦ le_iInf fun hs_cov ↦ ?_
    have himg_sub : ((s.image f : Finset Y) : Set Y) ⊆ f '' A := by
      rw [Finset.coe_image]; exact image_mono hs_sub
    have himg_cov : f '' A ⊆ ⋃ y ∈ s.image f, ball y ρ := by
      rintro _ ⟨a, ha, rfl⟩
      rcases mem_iUnion₂.mp (hs_cov ha) with ⟨x, hx, hax⟩
      exact mem_iUnion₂.mpr ⟨f x, Finset.mem_image_of_mem f hx, by
        simpa [mem_ball, hf.dist_eq] using hax⟩
    exact (internalOpenCoveringNumber_le_card_of_cover himg_sub himg_cov).trans
      (Nat.cast_le.mpr Finset.card_image_le)
  · rw [internalOpenCoveringNumber_def]
    refine le_iInf₂ fun t ht_sub ↦ le_iInf fun ht_cov ↦ ?_
    choose g hgA hgf using fun y : t ↦ ht_sub y.2
    let s : Finset X := t.attach.image g
    have hs_sub : (s : Set X) ⊆ A := by
      rw [Finset.coe_image]; rintro _ ⟨y, -, rfl⟩; exact hgA y
    have hs_cov : A ⊆ ⋃ x ∈ s, ball x ρ := fun a ha ↦ by
      rcases mem_iUnion₂.mp (ht_cov (mem_image_of_mem f ha)) with ⟨y, hy, hay⟩
      let y' : t := ⟨y, hy⟩
      refine mem_iUnion₂.mpr ⟨g y', Finset.mem_image.mpr ⟨y', Finset.mem_attach _ _, rfl⟩, ?_⟩
      rw [mem_ball, ← hf.dist_eq, hgf y']; exact mem_ball.mp hay
    exact (internalOpenCoveringNumber_le_card_of_cover hs_sub hs_cov).trans
      (Nat.cast_le.mpr (Finset.card_image_le.trans_eq Finset.card_attach))

/-- Invariance of `Metric.internalOpenCoveringNumber` under subspace inclusion `Subtype.val`. -/
theorem internalOpenCoveringNumber_subtype_image {S : Set X} (A : Set S) (ρ : ℝ) :
    internalOpenCoveringNumber ((Subtype.val '' A) : Set X) ρ = internalOpenCoveringNumber A ρ :=
  isometry_subtype_coe.internalOpenCoveringNumber_image A ρ

/-- Total boundedness of `A` is equivalent to finiteness of `Metric.openCoveringNumber A ρ` at
every positive radius `ρ > 0`. -/
theorem totallyBounded_iff_forall_openCoveringNumber_lt_top {A : Set X} :
    TotallyBounded A ↔ ∀ ρ : ℝ, 0 < ρ → openCoveringNumber A ρ < ⊤ := by
  refine ⟨fun htb ρ hρ ↦ ?_, fun h ↦ Metric.totallyBounded_iff.mpr fun ρ hρ ↦ ?_⟩
  · obtain ⟨s, hs_fin, hs_cov⟩ := Metric.totallyBounded_iff.mp htb ρ hρ
    exact (openCoveringNumber_le_card_of_cover (by simpa using hs_cov)).trans_lt
      (ENat.natCast_lt_top hs_fin.toFinset.card)
  · obtain ⟨s, -, hs_cov⟩ := exists_finset_ball_cover_of_openCoveringNumber_lt_top (h ρ hρ)
    exact ⟨(s : Set X), s.finite_toSet, hs_cov⟩

/-- Total boundedness of `A` is equivalent to finiteness of `Metric.internalOpenCoveringNumber A ρ`
at every positive radius `ρ > 0`. -/
theorem totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top {A : Set X} :
    TotallyBounded A ↔ ∀ ρ : ℝ, 0 < ρ → internalOpenCoveringNumber A ρ < ⊤ := by
  refine ⟨fun htb ρ hρ ↦ ?_, fun h ↦ Metric.totallyBounded_iff.mpr fun ρ hρ ↦ ?_⟩
  · exact internalOpenCoveringNumber_le_openCoveringNumber_half.trans_lt
      (totallyBounded_iff_forall_openCoveringNumber_lt_top.mp htb (ρ / 2) (half_pos hρ))
  · obtain ⟨s, -, -, hs_cov⟩ :=
      exists_finset_subset_ball_cover_of_internalOpenCoveringNumber_lt_top (h ρ hρ)
    exact ⟨(s : Set X), s.finite_toSet, hs_cov⟩

end Bridges

/-! ### Local Metric Entropy Integrals and Bounded Local Entropy -/

section LocalEntropy

variable {X : Type*} [PseudoMetricSpace X]

/-- The local metric entropy integrand $\sqrt{1 + \log N_{\mathrm{int}}(A, r)}$ on $\mathbb{R}$,
where $N_{\mathrm{int}}(A, r)$ is projected via `ENat.toNat`. -/
noncomputable def localEntropyIntegrand (A : Set X) (r : ℝ) : ℝ :=
  √(1 + Real.log ((internalOpenCoveringNumber A r).toNat : ℝ))

lemma localEntropyIntegrand_def (A : Set X) :
    localEntropyIntegrand A =
      fun r ↦ √(1 + Real.log ((internalOpenCoveringNumber A r).toNat : ℝ)) := rfl

@[simp, grind =]
lemma localEntropyIntegrand_apply (A : Set X) (r : ℝ) :
    localEntropyIntegrand A r =
      √(1 + Real.log ((internalOpenCoveringNumber A r).toNat : ℝ)) := rfl

/-- Nonnegativity of `Metric.localEntropyIntegrand`. -/
lemma localEntropyIntegrand_nonneg (A : Set X) (r : ℝ) : 0 ≤ localEntropyIntegrand A r :=
  Real.sqrt_nonneg _

/-- On any nonempty set `A` with finite internal covering number at radius `r`,
`1 ≤ localEntropyIntegrand A r`. -/
lemma one_le_localEntropyIntegrand_of_nonempty_of_lt_top {A : Set X} {r : ℝ} (hA : A.Nonempty)
    (hfin : internalOpenCoveringNumber A r < ⊤) : 1 ≤ localEntropyIntegrand A r := by
  rw [localEntropyIntegrand_apply]
  have hpos := ENat.toNat_pos (internalOpenCoveringNumber_pos_iff.mpr hA).ne' hfin.ne
  have h1 : (1 : ℝ) ≤ (internalOpenCoveringNumber A r).toNat := by exact_mod_cast hpos
  exact Real.one_le_sqrt.mpr (by linarith [Real.log_nonneg h1])

/-- Antitonicity of `Metric.localEntropyIntegrand` in the radius when the smaller-radius internal
covering number is finite. -/
lemma localEntropyIntegrand_anti {A : Set X} {r₁ r₂ : ℝ}
    (hfin : internalOpenCoveringNumber A r₁ < ⊤) (hr : r₁ ≤ r₂) :
    localEntropyIntegrand A r₂ ≤ localEntropyIntegrand A r₁ := by
  rw [localEntropyIntegrand_apply, localEntropyIntegrand_apply]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  rcases Set.eq_empty_or_nonempty A with rfl | hA
  · simp
  · have hle : internalOpenCoveringNumber A r₂ ≤ internalOpenCoveringNumber A r₁ :=
      internalOpenCoveringNumber_anti_radius hr
    have hpos₂ := ENat.toNat_pos (internalOpenCoveringNumber_pos_iff.mpr hA).ne'
      (hle.trans_lt hfin).ne
    have hnat : (internalOpenCoveringNumber A r₂).toNat ≤
        (internalOpenCoveringNumber A r₁).toNat :=
      ENat.toNat_le_of_le_natCast (by simpa [ENat.natCast_toNat hfin.ne] using hle)
    exact Real.log_le_log (Nat.cast_pos.mpr hpos₂) (Nat.cast_le.mpr hnat)

/-- On any totally bounded set `A`, `localEntropyIntegrand A` is antitone on `(0, ∞)`. -/
lemma localEntropyIntegrand_antiOn_Ioi {A : Set X} (hA : TotallyBounded A) :
    AntitoneOn (localEntropyIntegrand A) (Ioi (0 : ℝ)) := fun _ hr₁ _ _ hle ↦
  localEntropyIntegrand_anti
    (totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp hA _ hr₁) hle

/-- The local metric entropy integral around `m : X` at scale `δ : ℝ`:
$H(m, \delta) = \int_0^1 \sqrt{1 + \log N_{\mathrm{int}}(B(m, \delta), \delta \varepsilon)}\,
d\varepsilon$. -/
noncomputable def localEntropyIntegral (m : X) (δ : ℝ) : ℝ :=
  ∫ ε in (0 : ℝ)..1, localEntropyIntegrand (ball m δ) (δ * ε)

lemma localEntropyIntegral_def (m : X) (δ : ℝ) :
    localEntropyIntegral m δ =
      ∫ ε in (0 : ℝ)..1, localEntropyIntegrand (ball m δ) (δ * ε) := rfl

/-- Nonnegativity of `Metric.localEntropyIntegral`. -/
lemma localEntropyIntegral_nonneg (m : X) (δ : ℝ) : 0 ≤ localEntropyIntegral m δ :=
  intervalIntegral.integral_nonneg zero_le_one fun ε _ ↦
    localEntropyIntegrand_nonneg (ball m δ) (δ * ε)

/-- Scaling identity `localEntropyIntegral m δ = (1 / 2) * ∫ ε in 0..2, ... (δ * ε / 2)`. -/
theorem localEntropyIntegral_eq_half_integral_zero_two (m : X) (δ : ℝ) :
    localEntropyIntegral m δ =
      (1 / 2 : ℝ) * ∫ ε in (0 : ℝ)..2, localEntropyIntegrand (ball m δ) (δ * ε / 2) := by
  have hcomp := intervalIntegral.inv_mul_integral_comp_div
    (a := (0 : ℝ)) (b := 2) (c := 2) (f := fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε))
  simpa [localEntropyIntegral_def, fun ε ↦ mul_div_assoc' δ ε 2] using hcomp.symm

/-- Extended-real local metric entropy Lebesgue integral on `(0, 1]`, mapping infinite covering
numbers directly to `⊤` so non-totally-bounded balls are never masked by `ENat.toNat`. -/
noncomputable def localEntropyLinteg (m : X) (δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ ε in Ioc (0 : ℝ) 1,
    match internalOpenCoveringNumber (ball m δ) (δ * ε) with
    | ⊤ => ⊤
    | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ))

lemma localEntropyLinteg_def (m : X) (δ : ℝ) :
    localEntropyLinteg m δ =
      ∫⁻ ε in Ioc (0 : ℝ) 1,
        match internalOpenCoveringNumber (ball m δ) (δ * ε) with
        | ⊤ => ⊤
        | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ)) := rfl

/-- For every `m : X` and `δ : ℝ`, `1 ≤ localEntropyLinteg m δ`. -/
lemma one_le_localEntropyLinteg (m : X) (δ : ℝ) : (1 : ℝ≥0∞) ≤ localEntropyLinteg m δ := by
  rw [localEntropyLinteg_def]
  have h1 : (1 : ℝ≥0∞) = ∫⁻ _ in Ioc (0 : ℝ) 1, (1 : ℝ≥0∞) := by
    rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_one, one_mul]
  rw [h1]
  refine lintegral_mono fun ε ↦ ?_
  cases internalOpenCoveringNumber (ball m δ) (δ * ε) with
  | top => exact le_top
  | coe n =>
    exact ENNReal.ofReal_one ▸
      ENNReal.ofReal_le_ofReal (Real.one_le_sqrt.mpr (by linarith [Real.log_natCast_nonneg n]))

/-- If `0 < δ` and `ball m δ` is not totally bounded, then `localEntropyLinteg m δ = ⊤`. -/
theorem localEntropyLinteg_eq_top_of_not_totallyBounded {m : X} {δ : ℝ} (hδ : 0 < δ)
    (htb : ¬ TotallyBounded (ball m δ)) : localEntropyLinteg m δ = ⊤ := by
  have hnot : ¬ ∀ r : ℝ, 0 < r → internalOpenCoveringNumber (ball m δ) r < ⊤ := fun h ↦
    htb (totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mpr h)
  push Not at hnot; obtain ⟨r, hr, htop_le⟩ := hnot
  have htop : internalOpenCoveringNumber (ball m δ) r = ⊤ := top_le_iff.mp htop_le
  let ε₀ : ℝ := min (r / δ) 1
  have hε₀_pos : 0 < ε₀ := lt_min (div_pos hr hδ) zero_lt_one
  have hval : ∀ ε ∈ Ioc (0 : ℝ) ε₀,
      (match internalOpenCoveringNumber (ball m δ) (δ * ε) with
      | ⊤ => (⊤ : ℝ≥0∞)
      | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ))) = ⊤ := fun ε hε ↦ by
    have hcov_top : internalOpenCoveringNumber (ball m δ) (δ * ε) = ⊤ :=
      top_le_iff.mp (htop ▸ internalOpenCoveringNumber_anti_radius
        ((le_div_iff₀' hδ).mp (hε.2.trans (min_le_left _ _))))
    rw [hcov_top]; rfl
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
    _ = ⊤ * volume (Ioc (0 : ℝ) ε₀) := by
      rw [Real.volume_Ioc, sub_zero, ENNReal.top_mul (ENNReal.ofReal_pos.mpr hε₀_pos).ne']
    _ = ∫⁻ _ in Ioc (0 : ℝ) ε₀, (⊤ : ℝ≥0∞) := (setLIntegral_const _ _).symm
    _ = ∫⁻ ε in Ioc (0 : ℝ) ε₀,
        match internalOpenCoveringNumber (ball m δ) (δ * ε) with
        | ⊤ => ⊤
        | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ)) :=
      setLIntegral_congr_fun measurableSet_Ioc fun ε hε ↦ (hval ε hε).symm
    _ ≤ localEntropyLinteg m δ := lintegral_mono_set (Ioc_subset_Ioc_right (min_le_right _ _))

/-- Finiteness of `localEntropyLinteg m δ` at `0 < δ` implies total boundedness of `ball m δ`. -/
theorem totallyBounded_of_localEntropyLinteg_lt_top {m : X} {δ : ℝ} (hδ : 0 < δ)
    (hlt : localEntropyLinteg m δ < ⊤) : TotallyBounded (ball m δ) :=
  by_contra fun htb ↦ hlt.ne (localEntropyLinteg_eq_top_of_not_totallyBounded hδ htb)

/-- Finiteness of `localEntropyLinteg m δ` at `0 < δ` implies interval integrability of
`ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)` on `[0, 1]`. -/
theorem intervalIntegrable_localEntropyIntegrand_of_localEntropyLinteg_lt_top {m : X} {δ : ℝ}
    (hδ : 0 < δ) (hlt : localEntropyLinteg m δ < ⊤) :
    IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) volume 0 1 := by
  have htb : TotallyBounded (ball m δ) := totallyBounded_of_localEntropyLinteg_lt_top hδ hlt
  have hanti : AntitoneOn (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) (Ioc (0 : ℝ) 1) :=
    fun _ h₁ _ _ h₁₂ ↦ (localEntropyIntegrand_antiOn_Ioi htb) (mul_pos hδ h₁.1)
      (mul_pos hδ (h₁.1.trans_le h₁₂)) (mul_le_mul_of_nonneg_left h₁₂ hδ.le)
  have hmeas : AEStronglyMeasurable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε))
      (volume.restrict (Ioc (0 : ℝ) 1)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable
  have hcongr : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ‖localEntropyIntegrand (ball m δ) (δ * ε)‖ₑ =
        match internalOpenCoveringNumber (ball m δ) (δ * ε) with
        | ⊤ => ⊤
        | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ)) := fun ε hε ↦ by
    have hfin := totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp htb (δ * ε)
      (mul_pos hδ hε.1)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (localEntropyIntegrand_nonneg _ _)]
    cases hcov : internalOpenCoveringNumber (ball m δ) (δ * ε) with
    | top => exact False.elim (hfin.ne hcov)
    | coe n => simp [localEntropyIntegrand_apply, hcov]
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  refine ⟨hmeas, ?_⟩
  rw [HasFiniteIntegral, setLIntegral_congr_fun measurableSet_Ioc hcongr]
  exact hlt

/-- When `ball m δ` is totally bounded and the local entropy integrand is interval integrable on
`0..1`, `ENNReal.ofReal (localEntropyIntegral m δ) = localEntropyLinteg m δ`. -/
theorem ofReal_localEntropyIntegral_eq_localEntropyLinteg {m : X} {δ : ℝ}
    (htb : TotallyBounded (ball m δ))
    (hint : IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) volume 0 1) :
    ENNReal.ofReal (localEntropyIntegral m δ) = localEntropyLinteg m δ := by
  have hint_ioc := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint
  have hcongr : ∀ ε ∈ Ioc (0 : ℝ) 1,
      ENNReal.ofReal (localEntropyIntegrand (ball m δ) (δ * ε)) =
        match internalOpenCoveringNumber (ball m δ) (δ * ε) with
        | ⊤ => ⊤
        | (n : ℕ) => ENNReal.ofReal √(1 + Real.log (n : ℝ)) := fun ε hε ↦ by
    have hlt : internalOpenCoveringNumber (ball m δ) (δ * ε) < ⊤ := by
      rcases le_or_gt δ 0 with hδ0 | hδ0
      · rw [ball_eq_empty.mpr hδ0, internalOpenCoveringNumber_empty]; exact ENat.natCast_lt_top 0
      · exact totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp htb (δ * ε)
          (mul_pos hδ0 hε.1)
    cases hcov : internalOpenCoveringNumber (ball m δ) (δ * ε) with
    | top => exact False.elim (hlt.ne hcov)
    | coe n => simp [localEntropyIntegrand_apply, hcov]
  rw [localEntropyIntegral_def, intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hint_ioc
      (ae_of_all _ fun ε ↦ localEntropyIntegrand_nonneg _ _), localEntropyLinteg_def]
  exact setLIntegral_congr_fun measurableSet_Ioc hcongr

/-- For `0 < δ`, `localEntropyLinteg m δ ≤ ENNReal.ofReal C` is equivalent to total boundedness of
`ball m δ`, interval integrability of the local entropy integrand on `[0, 1]`, and
`localEntropyIntegral m δ ≤ C`. -/
theorem localEntropyLinteg_le_ofReal_iff {m : X} {δ C : ℝ} (hδ : 0 < δ) :
    localEntropyLinteg m δ ≤ ENNReal.ofReal C ↔
      TotallyBounded (ball m δ) ∧
        IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) volume 0 1 ∧
        localEntropyIntegral m δ ≤ C := by
  constructor
  · intro hle
    have hlt : localEntropyLinteg m δ < ⊤ := hle.trans_lt ENNReal.ofReal_lt_top
    have htb : TotallyBounded (ball m δ) := totallyBounded_of_localEntropyLinteg_lt_top hδ hlt
    have hint := intervalIntegrable_localEntropyIntegrand_of_localEntropyLinteg_lt_top hδ hlt
    have hC_pos : 0 < C := ENNReal.ofReal_pos.mp
      (zero_lt_one.trans_le ((one_le_localEntropyLinteg m δ).trans hle))
    rw [← ofReal_localEntropyIntegral_eq_localEntropyLinteg htb hint,
      ENNReal.ofReal_le_ofReal_iff hC_pos.le] at hle
    exact ⟨htb, hint, hle⟩
  · rintro ⟨htb, hint, hle⟩
    rw [← ofReal_localEntropyIntegral_eq_localEntropyLinteg htb hint]
    exact ENNReal.ofReal_le_ofReal hle

/-- Lower bound on `Metric.localEntropyIntegral` from a uniform separated-cover lower bound `L ≥ 1`
at all small relative scales `ε ∈ (0, ε₀)`. -/
theorem mul_sqrt_one_add_log_le_localEntropyIntegral {m : X} {δ ε₀ : ℝ} {L : ℕ}
    (hδ : 0 < δ) (hε₀_pos : 0 < ε₀) (hε₀_le : ε₀ ≤ 2) (htb : TotallyBounded (ball m δ))
    (hint : IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) volume 0 1)
    (hL : 1 ≤ L)
    (hcov : ∀ ε ∈ Ioo 0 ε₀, (L : ℕ∞) ≤ internalOpenCoveringNumber (ball m δ) (δ * ε / 2)) :
    (ε₀ / 2) * √(1 + Real.log (L : ℝ)) ≤ localEntropyIntegral m δ := by
  have hint2 : IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε / 2))
      volume 0 2 := by
    have hcomp := hint.comp_mul_left (c := (1 / 2 : ℝ))
    rw [show (0 : ℝ) / (1 / 2 : ℝ) = 0 by norm_num,
      show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] at hcomp
    have hfun : (fun ε : ℝ ↦ localEntropyIntegrand (ball m δ) (δ * ((1 / 2 : ℝ) * ε))) =
        (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε / 2)) := by ext ε; congr 1; ring
    exact hfun ▸ hcomp
  have hintε₀ : IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε / 2))
      volume 0 ε₀ := hint2.mono_set <| by
    rw [uIcc_of_le hε₀_pos.le, uIcc_of_le zero_le_two]; exact Icc_subset_Icc_right hε₀_le
  have hmono_int := intervalIntegral.integral_mono_interval le_rfl hε₀_pos.le hε₀_le
    (ae_of_all _ fun ε ↦ localEntropyIntegrand_nonneg (ball m δ) (δ * ε / 2)) hint2
  have hpt : ∀ ε ∈ Ioo (0 : ℝ) ε₀,
      √(1 + Real.log (L : ℝ)) ≤ localEntropyIntegrand (ball m δ) (δ * ε / 2) := fun ε hε ↦ by
    have hfin := totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp htb _
      (div_pos (mul_pos hδ hε.1) two_pos)
    have hL_le : L ≤ (internalOpenCoveringNumber (ball m δ) (δ * ε / 2)).toNat := by
      have h := hcov ε hε; rw [← ENat.natCast_toNat hfin.ne] at h; exact Nat.cast_le.mp h
    rw [localEntropyIntegrand_apply]
    exact Real.sqrt_le_sqrt (add_le_add le_rfl
      (Real.log_le_log (by exact_mod_cast hL) (by exact_mod_cast hL_le)))
  have hset_le :
      ε₀ * √(1 + Real.log (L : ℝ)) ≤
        ∫ ε in (0 : ℝ)..ε₀, localEntropyIntegrand (ball m δ) (δ * ε / 2) := by
    have hconst : ε₀ * √(1 + Real.log (L : ℝ)) =
        ∫ _ in (0 : ℝ)..ε₀, √(1 + Real.log (L : ℝ)) := by simp
    rw [hconst, intervalIntegral.integral_of_le hε₀_pos.le,
      intervalIntegral.integral_of_le hε₀_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
    exact MeasureTheory.setIntegral_mono_on (integrableOn_const (hs := measure_Ioo_lt_top.ne))
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le hε₀_pos.le).mp hintε₀).mono_set
        Ioo_subset_Ioc_self) measurableSet_Ioo hpt
  rw [localEntropyIntegral_eq_half_integral_zero_two]; linarith [hset_le.trans hmono_int]

/-- A point `m : X` has *bounded local entropy* if the extended-real local metric entropy integral
`localEntropyLinteg m δ` is bounded by a finite constant as `δ → 0⁺`. -/
def HasBoundedLocalEntropy (m : X) : Prop :=
  ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), localEntropyLinteg m δ ≤ ENNReal.ofReal C

lemma hasBoundedLocalEntropy_def (m : X) :
    HasBoundedLocalEntropy m =
      ∃ C : ℝ, ∀ᶠ δ in 𝓝[>] (0 : ℝ), localEntropyLinteg m δ ≤ ENNReal.ofReal C :=
  rfl

/-- Concrete `∃`-characterization of `Metric.HasBoundedLocalEntropy`. -/
theorem hasBoundedLocalEntropy_iff_exists {m : X} :
    HasBoundedLocalEntropy m ↔
      ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, localEntropyLinteg m δ ≤ ENNReal.ofReal C := by
  rw [hasBoundedLocalEntropy_def]
  constructor
  · rintro ⟨C, hC⟩
    rcases (nhdsGT_basis (0 : ℝ)).eventually_iff.mp hC with ⟨δ₀, hδ₀, hsub⟩
    exact ⟨C, δ₀, hδ₀, fun δ hδ ↦ hsub hδ⟩
  · rintro ⟨C, δ₀, hδ₀, hle⟩
    exact ⟨C, Eventually.mono (Ioo_mem_nhdsGT hδ₀) hle⟩

/-- Equivalent characterization of `Metric.HasBoundedLocalEntropy` as
`limsup (localEntropyLinteg m) (𝓝[>] 0) < ⊤`. -/
theorem hasBoundedLocalEntropy_iff_limsup_lt_top {m : X} :
    HasBoundedLocalEntropy m ↔ limsup (localEntropyLinteg m) (𝓝[>] (0 : ℝ)) < ⊤ := by
  rw [hasBoundedLocalEntropy_def, Filter.limsup_eq, sInf_lt_iff]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨ENNReal.ofReal C, hC, ENNReal.ofReal_lt_top⟩
  · rintro ⟨a, ha, ha_lt⟩
    exact ⟨a.toReal, by simpa [ENNReal.ofReal_toReal ha_lt.ne] using ha⟩

/-- Real-integral characterization of `Metric.HasBoundedLocalEntropy`: on some small scale interval
`(0, δ₀)`, every open ball `ball m δ` is totally bounded, its local entropy integrand is interval
integrable on `[0, 1]`, and `localEntropyIntegral m δ` is uniformly bounded. -/
theorem hasBoundedLocalEntropy_iff_exists_localEntropyIntegral {m : X} :
    HasBoundedLocalEntropy m ↔
      ∃ C δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀,
        TotallyBounded (ball m δ) ∧
          IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball m δ) (δ * ε)) volume 0 1 ∧
          localEntropyIntegral m δ ≤ C := by
  rw [hasBoundedLocalEntropy_iff_exists]
  exact exists₂_congr fun C δ₀ ↦ and_congr_right fun _ ↦
    forall₂_congr fun δ hδ ↦ localEntropyLinteg_le_ofReal_iff hδ.1

/-- If `m : X` has bounded local entropy, then `ball m δ` is eventually totally bounded as
`δ → 0⁺`. -/
theorem HasBoundedLocalEntropy.eventually_totallyBounded {m : X}
    (h : HasBoundedLocalEntropy m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), TotallyBounded (ball m δ) := by
  obtain ⟨C, δ₀, hδ₀, hle⟩ := hasBoundedLocalEntropy_iff_exists_localEntropyIntegral.mp h
  exact Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ (hle δ hδ).1

/-- If `m : X` has bounded local entropy, then `localEntropyIntegral m δ = O(1)` as `δ → 0⁺`. -/
theorem HasBoundedLocalEntropy.isBigO_localEntropyIntegral {m : X}
    (h : HasBoundedLocalEntropy m) :
    Asymptotics.IsBigO (𝓝[>] (0 : ℝ)) (localEntropyIntegral m) (fun _ ↦ (1 : ℝ)) := by
  obtain ⟨C, δ₀, hδ₀, hle⟩ := hasBoundedLocalEntropy_iff_exists_localEntropyIntegral.mp h
  rw [Asymptotics.isBigO_iff]
  refine ⟨max C 0, Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ ?_⟩
  simpa [Real.norm_of_nonneg (localEntropyIntegral_nonneg m δ)] using
    (hle δ hδ).2.2.trans (le_max_left C 0)

/-- If `localEntropyIntegral m δ → ∞` as `δ → 0⁺`, then `m` fails `Metric.HasBoundedLocalEntropy`.
-/
theorem not_hasBoundedLocalEntropy_of_tendsto_atTop {m : X}
    (htend : Tendsto (localEntropyIntegral m) (𝓝[>] (0 : ℝ)) atTop) :
    ¬ HasBoundedLocalEntropy m := by
  intro hble
  obtain ⟨C, δ₀, hδ₀, hle⟩ := hasBoundedLocalEntropy_iff_exists_localEntropyIntegral.mp hble
  obtain ⟨δ, hδ1, hδ2⟩ := ((Eventually.mono (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ (hle δ hδ).2.2).and
    (htend.eventually_gt_atTop C)).exists
  exact not_lt_of_ge hδ1 hδ2

/-- If `localEntropyLinteg m δ → ⊤` as `δ → 0⁺`, then `m` fails `Metric.HasBoundedLocalEntropy`. -/
theorem not_hasBoundedLocalEntropy_of_localEntropyLinteg_tendsto_top {m : X}
    (htend : Tendsto (localEntropyLinteg m) (𝓝[>] (0 : ℝ)) (𝓝 ⊤)) :
    ¬ HasBoundedLocalEntropy m := by
  intro hble
  obtain ⟨C, hC⟩ := hasBoundedLocalEntropy_def m ▸ hble
  obtain ⟨δ, hδ1, hδ2⟩ := (hC.and (htend.eventually (Ioi_mem_nhds ENNReal.ofReal_lt_top))).exists
  exact not_lt_of_ge hδ1 hδ2

private lemma isometry_image_ball_of_surjective {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (m : X) (δ : ℝ) :
    f '' ball m δ = ball (f m) δ := by
  ext y; constructor
  · rintro ⟨x, hx, rfl⟩; simpa [mem_ball, hf.dist_eq] using hx
  · intro hy; obtain ⟨x, rfl⟩ := hsurj y; exact ⟨x, by simpa [mem_ball, hf.dist_eq] using hy, rfl⟩

/-- Surjective isometries preserve the local entropy integrand on open balls. -/
theorem _root_.Isometry.localEntropyIntegrand_ball_eq {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (m : X) (δ r : ℝ) :
    localEntropyIntegrand (ball (f m) δ) r = localEntropyIntegrand (ball m δ) r := by
  simp only [localEntropyIntegrand_apply, ← isometry_image_ball_of_surjective hf hsurj,
    hf.internalOpenCoveringNumber_image]

/-- Surjective isometries preserve `Metric.localEntropyIntegral`. -/
theorem _root_.Isometry.localEntropyIntegral_eq {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (m : X) (δ : ℝ) :
    localEntropyIntegral (f m) δ = localEntropyIntegral m δ := by
  simp only [localEntropyIntegral_def, hf.localEntropyIntegrand_ball_eq hsurj]

/-- Surjective isometries preserve `Metric.localEntropyLinteg`. -/
theorem _root_.Isometry.localEntropyLinteg_eq {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (m : X) (δ : ℝ) :
    localEntropyLinteg (f m) δ = localEntropyLinteg m δ := by
  simp only [localEntropyLinteg_def, ← isometry_image_ball_of_surjective hf hsurj,
    hf.internalOpenCoveringNumber_image]

/-- Surjective isometries preserve `Metric.HasBoundedLocalEntropy`. -/
theorem _root_.Isometry.hasBoundedLocalEntropy_iff {Y : Type*} [PseudoMetricSpace Y]
    {f : X → Y} (hf : Isometry f) (hsurj : Function.Surjective f) (m : X) :
    HasBoundedLocalEntropy (f m) ↔ HasBoundedLocalEntropy m := by
  simp only [hasBoundedLocalEntropy_iff_exists, hf.localEntropyLinteg_eq hsurj]

end LocalEntropy

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- Quantitative internal open-ball covering bound on `ℝ`: for `0 < δ` and `0 < ε`,
`internalOpenCoveringNumber (ball (0 : ℝ) δ) (δ * ε) ≤ Nat.ceil (2 / ε)`. -/
theorem internalOpenCoveringNumber_ball_zero_real_le {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    internalOpenCoveringNumber (ball (0 : ℝ) δ) (δ * ε) ≤ (Nat.ceil (2 / ε) : ℕ∞) := by
  classical
  let N : ℕ := Nat.ceil (2 / ε)
  have hN_ge : 2 / ε ≤ (N : ℝ) := Nat.le_ceil (2 / ε)
  have hN_pos : (0 : ℝ) < N := (div_pos two_pos hε).trans_le hN_ge
  let center : ℕ → ℝ := fun k ↦ -δ + ((2 * (k : ℝ) + 1) / (N : ℝ)) * δ
  let s : Finset ℝ := (Finset.range N).image center
  have hs_sub : (s : Set ℝ) ⊆ ball (0 : ℝ) δ := by
    rw [Finset.coe_image]
    rintro _ ⟨k, hk, rfl⟩
    have hk_lt : (k : ℝ) + 1 ≤ N := by exact_mod_cast Finset.mem_range.mp hk
    have hlo : 0 < (2 * (k : ℝ) + 1) / (N : ℝ) := by positivity
    have hhi : (2 * (k : ℝ) + 1) / (N : ℝ) < 2 := (div_lt_iff₀ hN_pos).mpr (by linarith)
    rw [Real.ball_eq_Ioo, zero_sub, zero_add]
    exact ⟨by nlinarith, by nlinarith⟩
  have hs_cov : ball (0 : ℝ) δ ⊆ ⋃ x ∈ s, ball x (δ * ε) := fun y hy ↦ by
    rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hy
    let t : ℝ := ((y + δ) / (2 * δ)) * (N : ℝ)
    have ht_nonneg : 0 ≤ t := by dsimp only [t]; positivity [show 0 ≤ y + δ by linarith [hy.1]]
    have ht_lt : t < (N : ℝ) := by
      dsimp only [t]
      have hfrac : (y + δ) / (2 * δ) < 1 := (div_lt_one (by linarith)).mpr (by linarith [hy.2])
      nlinarith
    let k : ℕ := Nat.floor t
    have hk_lt : k < N := (Nat.floor_lt ht_nonneg).mpr (by exact_mod_cast ht_lt)
    refine mem_iUnion₂.mpr ⟨center k,
      Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk_lt, rfl⟩, ?_⟩
    have hstep_pos : 0 < 2 * δ / (N : ℝ) := by positivity
    have heq : t * (2 * δ / (N : ℝ)) = y + δ := by dsimp only [t]; field_simp [hδ.ne', hN_pos.ne']
    have hy_lo : (k : ℝ) * (2 * δ / (N : ℝ)) ≤ y + δ :=
      heq ▸ mul_le_mul_of_nonneg_right (Nat.floor_le ht_nonneg) hstep_pos.le
    have hy_hi : y + δ < ((k : ℝ) + 1) * (2 * δ / (N : ℝ)) :=
      heq ▸ mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) hstep_pos
    have hN_le_ε : δ / (N : ℝ) ≤ δ * ε / 2 := by
      have h1 : (N : ℝ)⁻¹ ≤ ε / 2 := (inv_le_iff_one_le_mul₀ hN_pos).mpr <| by
        have h := mul_le_mul_of_nonneg_right hN_ge hε.le
        rw [div_mul_cancel₀ _ hε.ne'] at h; linarith
      calc δ / (N : ℝ) = δ * (N : ℝ)⁻¹ := div_eq_mul_inv δ N
        _ ≤ δ * (ε / 2) := mul_le_mul_of_nonneg_left h1 hδ.le
        _ = δ * ε / 2 := by ring
    have h1 : y - center k = (y + δ) - ((2 * (k : ℝ) + 1) / (N : ℝ)) * δ := by
      dsimp only [center]; ring
    have h2 : (k : ℝ) * (2 * δ / (N : ℝ)) - ((2 * (k : ℝ) + 1) / (N : ℝ)) * δ = -(δ / N) := by ring
    have h3 : ((k : ℝ) + 1) * (2 * δ / (N : ℝ)) - ((2 * (k : ℝ) + 1) / (N : ℝ)) * δ = δ / N := by
      ring
    rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
  exact (internalOpenCoveringNumber_le_card_of_cover hs_sub hs_cov).trans
    (Nat.cast_le.mpr (Finset.card_image_le.trans_eq (Finset.card_range N)))

private lemma localEntropyIntegrand_ball_zero_real_le {δ ε : ℝ} (hδ : 0 < δ)
    (hε : ε ∈ Ioc (0 : ℝ) 1) :
    localEntropyIntegrand (ball (0 : ℝ) δ) (δ * ε) ≤ √3 * ε ^ (-(1 / 2 : ℝ)) := by
  have hcov := internalOpenCoveringNumber_ball_zero_real_le hδ hε.1
  have hfin := hcov.trans_lt (ENat.natCast_lt_top _)
  have htoNat : ((internalOpenCoveringNumber (ball (0 : ℝ) δ) (δ * ε)).toNat : ℝ) ≤
      (Nat.ceil (2 / ε) : ℝ) := by exact_mod_cast ENat.toNat_le_of_le_natCast (by simpa using hcov)
  have hceil_le : (Nat.ceil (2 / ε) : ℝ) ≤ 3 / ε := by
    have hlt := Nat.ceil_lt_add_one (div_pos two_pos hε.1).le
    have h1 : (1 : ℝ) ≤ 1 / ε := (one_le_div hε.1).mpr hε.2
    linarith [show 3 / ε = 2 / ε + 1 / ε by ring]
  have hpos_cov : (0 : ℝ) < (internalOpenCoveringNumber (ball (0 : ℝ) δ) (δ * ε)).toNat :=
    Nat.cast_pos.mpr
      (ENat.toNat_pos (internalOpenCoveringNumber_pos_iff.mpr ⟨0, mem_ball_self hδ⟩).ne' hfin.ne)
  have hlog : 1 + Real.log ((internalOpenCoveringNumber (ball (0 : ℝ) δ) (δ * ε)).toNat : ℝ) ≤
      3 / ε := by
    have h1 := Real.log_le_log hpos_cov (htoNat.trans hceil_le)
    have h2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 3) hε.1)
    linarith
  rw [localEntropyIntegrand_apply]
  exact (Real.sqrt_le_sqrt hlog).trans_eq (by
    rw [Real.sqrt_div (by norm_num), Real.rpow_neg hε.1.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv])

private lemma localEntropyIntegrand_ball_zero_real_of_nonpos {δ : ℝ} (hδ : δ ≤ 0) :
    (fun ε ↦ localEntropyIntegrand (ball (0 : ℝ) δ) (δ * ε)) = fun _ ↦ (1 : ℝ) := by
  ext ε; simp [ball_eq_empty.mpr hδ, localEntropyIntegrand_apply]

private lemma intervalIntegrable_sqrt3_rpow :
    IntervalIntegrable (fun ε : ℝ ↦ √3 * ε ^ (-(1 / 2 : ℝ))) volume 0 1 :=
  (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul √3

/-- On `ℝ`, the local entropy integrand is interval integrable on `[0, 1]` for every `δ : ℝ`. -/
theorem intervalIntegrable_localEntropyIntegrand_ball_zero_real (δ : ℝ) :
    IntervalIntegrable (fun ε ↦ localEntropyIntegrand (ball (0 : ℝ) δ) (δ * ε)) volume 0 1 := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [localEntropyIntegrand_ball_zero_real_of_nonpos hδ]; exact intervalIntegrable_const
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have htb : TotallyBounded (ball (0 : ℝ) δ) :=
      (isCompact_closedBall (0 : ℝ) δ).totallyBounded.subset ball_subset_closedBall
    have hanti : AntitoneOn (fun ε ↦ localEntropyIntegrand (ball (0 : ℝ) δ) (δ * ε))
        (Ioc (0 : ℝ) 1) := fun _ h₁ _ _ h₁₂ ↦
      (localEntropyIntegrand_antiOn_Ioi htb) (mul_pos hδ h₁.1) (mul_pos hδ (h₁.1.trans_le h₁₂))
        (mul_le_mul_of_nonneg_left h₁₂ hδ.le)
    refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegrable_sqrt3_rpow).mono'
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hanti).aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ioc).mono fun ε hε ↦ ?_)
    rw [Real.norm_of_nonneg (localEntropyIntegrand_nonneg _ _)]
    exact localEntropyIntegrand_ball_zero_real_le hδ hε

/-- Uniform upper bound `localEntropyIntegral (0 : ℝ) δ ≤ 2 * √3` for every `δ : ℝ`. -/
theorem localEntropyIntegral_zero_real_le (δ : ℝ) :
    localEntropyIntegral (0 : ℝ) δ ≤ 2 * √3 := by
  rcases le_or_gt δ 0 with hδ | hδ
  · rw [localEntropyIntegral_def, localEntropyIntegrand_ball_zero_real_of_nonpos hδ,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
    have h12 : (1 : ℝ) ≤ √(12 : ℝ) := Real.one_le_sqrt.mpr (by norm_num)
    have h12_eq : √(12 : ℝ) = 2 * √3 := by
      rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    linarith
  · have hle_int : localEntropyIntegral (0 : ℝ) δ ≤
        ∫ ε in (0 : ℝ)..1, √3 * ε ^ (-(1 / 2 : ℝ)) := by
      rw [localEntropyIntegral_def, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one]
      exact MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          (intervalIntegrable_localEntropyIntegrand_ball_zero_real δ))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          intervalIntegrable_sqrt3_rpow)
        measurableSet_Ioc fun ε hε ↦ localEntropyIntegrand_ball_zero_real_le hδ hε
    have heval : ∫ ε in (0 : ℝ)..1, √3 * ε ^ (-(1 / 2 : ℝ)) = 2 * √3 := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      norm_num [Real.zero_rpow (by norm_num : -(1 / 2 : ℝ) + 1 ≠ 0)]; ring
    exact hle_int.trans_eq heval

/-- Positive witness: `0 : ℝ` satisfies `Metric.HasBoundedLocalEntropy`. -/
theorem hasBoundedLocalEntropy_zero_real : HasBoundedLocalEntropy (0 : ℝ) :=
  hasBoundedLocalEntropy_iff_exists_localEntropyIntegral.mpr
    ⟨2 * √3, 1, zero_lt_one, fun δ _ ↦
      ⟨(isCompact_closedBall (0 : ℝ) δ).totallyBounded.subset ball_subset_closedBall,
        intervalIntegrable_localEntropyIntegrand_ball_zero_real δ,
        localEntropyIntegral_zero_real_le δ⟩⟩

/-- Negative witness on the Banach space `ℕ →ᵇ ℝ`: the open unit ball `ball (0 : ℕ →ᵇ ℝ) 1`
has infinite internal open-ball covering number at radius `1 / 2`. -/
theorem internalOpenCoveringNumber_ball_boundedContinuousFunction_nat_real :
    internalOpenCoveringNumber (ball (0 : ℕ →ᵇ ℝ) 1) (1 / 2) = ⊤ := by
  classical
  let e : ℕ → (ℕ →ᵇ ℝ) := fun n ↦
    BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = n then (3 / 4 : ℝ) else -(3 / 4 : ℝ))
      2 fun a b ↦ by
        by_cases ha : a = n <;> by_cases hb : b = n <;> simp [ha, hb, Real.dist_eq] <;> norm_num
  have he_apply : ∀ n k : ℕ, e n k = if k = n then (3 / 4 : ℝ) else -(3 / 4 : ℝ) :=
    fun _ _ ↦ rfl
  have he_mem : ∀ n : ℕ, e n ∈ ball (0 : ℕ →ᵇ ℝ) 1 := fun n ↦ mem_ball.mpr <| by
    have hle : dist (e n) 0 ≤ 3 / 4 :=
      (BoundedContinuousFunction.dist_le (by norm_num)).mpr fun k ↦ by
        rw [he_apply]; change dist (if k = n then (3 / 4 : ℝ) else -(3 / 4 : ℝ)) 0 ≤ 3 / 4
        by_cases hk : k = n <;> simp [hk]
    linarith
  have he_dist : ∀ {m n : ℕ}, m ≠ n → (1 : ℝ) ≤ dist (e m) (e n) := fun {m n} hmn ↦ by
    have hcoe := BoundedContinuousFunction.dist_coe_le_dist (f := e m) (g := e n) m
    simp only [he_apply, ↓reduceIte, hmn, Real.dist_eq] at hcoe
    linarith [show |(3 / 4 : ℝ) - -(3 / 4 : ℝ)| = 3 / 2 by norm_num]
  have he_inj : Function.Injective e := fun m n hmn ↦ by_contra fun hne ↦ by
    have h1 := he_dist hne; rw [hmn, dist_self] at h1; linarith
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
  lift a to ℕ using ha.ne
  let T : Finset (ℕ →ᵇ ℝ) := (Finset.range (a + 1)).image e
  have hT_sub : (T : Set (ℕ →ᵇ ℝ)) ⊆ ball (0 : ℕ →ᵇ ℝ) 1 := by
    rw [Finset.coe_image]; rintro _ ⟨n, -, rfl⟩; exact he_mem n
  have hT_sep : IsSeparatedBy (1 : ℝ) (T : Set (ℕ →ᵇ ℝ)) := by
    rw [Finset.coe_image]; rintro _ ⟨m, -, rfl⟩ _ ⟨n, -, rfl⟩ hne
    exact he_dist (fun h ↦ hne (congrArg e h))
  have hle := finset_card_le_internalOpenCoveringNumber_of_isSeparatedBy hT_sub hT_sep
    (by norm_num : 2 * (1 / 2 : ℝ) ≤ 1)
  rw [(Finset.card_image_of_injective _ he_inj).trans (Finset.card_range (a + 1))] at hle
  exact lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self a) hle

/-- Negative witness: `ball (0 : ℕ →ᵇ ℝ) 1` is not totally bounded. -/
theorem not_totallyBounded_ball_boundedContinuousFunction_nat_real :
    ¬ TotallyBounded (ball (0 : ℕ →ᵇ ℝ) 1) := by
  intro htb
  have hlt :=
    totallyBounded_iff_forall_internalOpenCoveringNumber_lt_top.mp htb (1 / 2) (by norm_num)
  rw [internalOpenCoveringNumber_ball_boundedContinuousFunction_nat_real] at hlt
  exact lt_irrefl ⊤ hlt

/-- Negative witness: the extended local entropy integral `localEntropyLinteg (0 : ℕ →ᵇ ℝ) 1`
diverges to `⊤`. -/
theorem localEntropyLinteg_ball_boundedContinuousFunction_nat_real :
    localEntropyLinteg (0 : ℕ →ᵇ ℝ) 1 = ⊤ :=
  localEntropyLinteg_eq_top_of_not_totallyBounded one_pos
    not_totallyBounded_ball_boundedContinuousFunction_nat_real

/-- Negative witness: `0 : ℕ →ᵇ ℝ` fails `Metric.HasBoundedLocalEntropy`, since no open ball
`ball (0 : ℕ →ᵇ ℝ) δ` (`0 < δ`) is totally bounded. -/
theorem not_hasBoundedLocalEntropy_boundedContinuousFunction_nat_real :
    ¬ HasBoundedLocalEntropy (0 : ℕ →ᵇ ℝ) := by
  intro hble
  obtain ⟨δ, htb, hδ_pos⟩ := (hble.eventually_totallyBounded.and self_mem_nhdsWithin).exists
  have hsub : ball (0 : ℕ →ᵇ ℝ) 1 ⊆ (fun f : ℕ →ᵇ ℝ ↦ δ⁻¹ • f) '' ball (0 : ℕ →ᵇ ℝ) δ := by
    intro f hf
    refine ⟨δ • f, ?_, inv_smul_smul₀ hδ_pos.ne' f⟩
    rw [mem_ball_zero_iff] at hf ⊢
    rw [norm_smul, Real.norm_of_nonneg hδ_pos.le]
    nlinarith
  exact not_totallyBounded_ball_boundedContinuousFunction_nat_real
    ((htb.image (uniformContinuous_const_smul (δ⁻¹ : ℝ))).subset hsub)

end Witnesses

end Metric
