module

public import PaperLib.Analysis.TranslationalTiling.UniformDensity
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import TauCeti.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Euclidean Upper Ball Density and Epsilon-Fattening Density Transfer

Euclidean upper ball Lebesgue density (`MeasureTheory.HasPositiveUpperBallDensity`), upper ball
counting density (`MeasureTheory.HasPositiveUpperBallCountingDensity`), density transfer from
uniform density (`MeasureTheory.HasUniformDensity`) and from uniformly discrete point sets under
open $\varepsilon$-ball fattening $\Lambda + B(0, \varepsilon)$, Euclidean distance sets
(`MeasureTheory.distanceSet`), large-distance realization
(`MeasureTheory.RealizesAllLargeDistances`), approximate-distance transfer, and positive/negative
non-vacuity witnesses on `EuclideanSpace ℝ (Fin d)`.

## Main declarations

- **Volumes & packing**: `MeasureTheory.volume_toReal_ball_pos`,
  `MeasureTheory.volume_toReal_ball_eq`, `MeasureTheory.volume_toReal_ball_eq_gamma`,
  `MeasureTheory.volume_ball_eq_of_nonneg`, `MeasureTheory.volume_toReal_ball_two_mul`,
  `MeasureTheory.isUniformlyDiscreteWith_vadd_iff`, `MeasureTheory.isUniformlyDiscrete_vadd_iff`,
  `MeasureTheory.isUniformlyDiscreteWith_neg_iff`, `MeasureTheory.isUniformlyDiscrete_neg_iff`,
  `MeasureTheory.finite_inter_closedBall_of_isUniformlyDiscreteWith`,
  `MeasureTheory.finite_inter_ball_of_isUniformlyDiscreteWith`,
  `MeasureTheory.finite_inter_closedBall_of_isUniformlyDiscrete`,
  `MeasureTheory.finite_inter_ball_of_isUniformlyDiscrete`.
- **Upper ball Lebesgue & counting densities**: `MeasureTheory.HasPositiveUpperBallDensity`
  (`_def`, `_iff`, `mono`, `empty`, `univ`, `vadd_iff`, `neg_iff`, `not_..._of_isBounded`),
  `MeasureTheory.HasPositiveUpperBallCountingDensity` (`_def`, `_iff`, `empty`, `mono_of_finite`,
  `mono_of_isUniformlyDiscrete`, `vadd_iff`, `neg_iff`, `not_..._of_finite`, `not_..._univ`).
- **Density transfer & $\varepsilon$-fattening**:
  `MeasureTheory.HasUniformDensity.finite_inter_closedBall`,
  `MeasureTheory.HasUniformDensity.finite_inter_ball`,
  `MeasureTheory.HasUniformDensity.hasPositiveUpperBallCountingDensity`,
  `MeasureTheory.mem_add_ball_zero_iff`, `MeasureTheory.add_ball_zero_eq_biUnion`,
  `MeasureTheory.isOpen_add_ball`, `MeasureTheory.measurableSet_add_ball`,
  `MeasureTheory.HasPositiveUpperBallCountingDensity.hasPositiveUpperBallDensity_add_ball`,
  `MeasureTheory.HasUniformDensity.hasPositiveUpperBallDensity_add_ball`.
- **Distance realization & witnesses**: `MeasureTheory.exists_mem_abs_dist_sub_lt_of_mem_add_ball`,
  `MeasureTheory.distanceSet`, `MeasureTheory.mem_distanceSet_add_ball_iff`,
  `MeasureTheory.notMem_distanceSet_add_ball_of_forall_le_abs_sub`,
  `MeasureTheory.RealizesAllLargeDistances`,
  `MeasureTheory.not_realizesAllLargeDistances_add_ball_of_gaps`,
  `MeasureTheory.isUniformlyDiscreteWith_range_zLatticeVec`,
  `MeasureTheory.hasPositiveUpperBallCountingDensity_range_zLatticeVec`,
  `MeasureTheory.hasPositiveUpperBallDensity_range_zLatticeVec_add_ball_one_fourth`,
  `MeasureTheory.not_hasPositiveUpperBallCountingDensity_singleton`,
  `MeasureTheory.not_hasPositiveUpperBallDensity_closedBall`,
  `MeasureTheory.not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth`,
  `MeasureTheory.realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth_two`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal Pointwise

namespace MeasureTheory

/-! ### 1. Euclidean Ball Volumes and Uniform Discreteness Packing -/

section BallVolumes

/-- Every Euclidean open ball of positive radius `R` has strictly positive finite real volume. -/
theorem volume_toReal_ball_pos {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.ball x R)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume x hR).ne' measure_ball_lt_top.ne

/-- For `0 < R`, the real volume of `Metric.ball x R` in `EuclideanSpace ℝ (Fin d)` is
`R ^ d * (volume (Metric.ball 0 1)).toReal`. -/
theorem volume_toReal_ball_eq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x R)).toReal =
      R ^ d * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal := by
  rw [Measure.addHaar_ball_of_pos volume x hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hR.le d)]

/-- For `0 < R`, the real volume of `Metric.ball x R` in `EuclideanSpace ℝ (Fin d)` equals
`R ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1))`. -/
theorem volume_toReal_ball_eq_gamma {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x R)).toReal =
      R ^ d * (Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)) := by
  rw [volume_toReal_ball_eq x hR, ← measureReal_def, TauCeti.volume_real_unitBall,
    finrank_euclideanSpace_fin]

/-- In positive dimension `d ≥ 1`, for any `0 ≤ R`,
`volume (Metric.ball x R) = ENNReal.ofReal (R ^ d) * volume (Metric.ball 0 1)`. -/
theorem volume_ball_eq_of_nonneg {d : ℕ} [NeZero d] (x : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball x R) =
      ENNReal.ofReal (R ^ d) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  rw [EuclideanSpace.volume_ball (Fin d) x R, EuclideanSpace.volume_ball (Fin d) 0 1,
    Fintype.card_fin, ENNReal.ofReal_one, one_pow, one_mul, ENNReal.ofReal_pow hR]

/-- Doubling a positive radius `R` multiplies the Euclidean ball volume by `2 ^ d`. -/
theorem volume_toReal_ball_two_mul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) :
    (volume (Metric.ball x (2 * R))).toReal = 2 ^ d * (volume (Metric.ball x R)).toReal := by
  rw [volume_toReal_ball_eq x (by positivity : 0 < 2 * R), volume_toReal_ball_eq x hR, mul_pow]
  ring

end BallVolumes

section UniformlyDiscretePacking

private lemma norm_le_mul_sqrt_of_coord_abs_le {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hr : 0 ≤ r) (hx : ∀ i : Fin d, |x i| ≤ r) : ‖x‖ ≤ r * Real.sqrt d := by
  have hsq : ‖x‖ ^ 2 ≤ (r * Real.sqrt d) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
    calc ∑ i : Fin d, ‖x i‖ ^ 2
        ≤ ∑ _i : Fin d, r ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_nonneg hr]
          exact hx i
      _ = r ^ 2 * d := by simp [mul_comm]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma isUniformlyDiscreteWith_vadd {d : ℕ} {δ : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsUniformlyDiscreteWith δ s)
    (a : EuclideanSpace ℝ (Fin d)) : IsUniformlyDiscreteWith δ (a +ᵥ s) := by
  rw [isUniformlyDiscreteWith_iff] at hs ⊢
  refine ⟨hs.1, fun x hx y hy hxy ↦ ?_⟩
  rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] at hx hy
  have hne : -a + x ≠ -a + y := fun h ↦ hxy (by simpa using congrArg (a + ·) h)
  simpa [dist_eq_norm, add_assoc] using hs.2 (-a + x) hx (-a + y) hy hne

/-- `Metric.IsUniformlyDiscreteWith δ` is invariant under translation in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isUniformlyDiscreteWith_vadd_iff {d : ℕ} (δ : ℝ) (a : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDiscreteWith δ (a +ᵥ s) ↔ IsUniformlyDiscreteWith δ s :=
  ⟨fun h ↦ by simpa [vadd_vadd] using isUniformlyDiscreteWith_vadd h (-a),
    fun h ↦ isUniformlyDiscreteWith_vadd h a⟩

/-- `Metric.IsUniformlyDiscrete` is invariant under translation in `EuclideanSpace ℝ (Fin d)`. -/
theorem isUniformlyDiscrete_vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDiscrete (a +ᵥ s) ↔ IsUniformlyDiscrete s :=
  exists_congr fun δ ↦ isUniformlyDiscreteWith_vadd_iff δ a s

private lemma isUniformlyDiscreteWith_neg {d : ℕ} {δ : ℝ}
    {s : Set (EuclideanSpace ℝ (Fin d))} (hs : IsUniformlyDiscreteWith δ s) :
    IsUniformlyDiscreteWith δ (-s) := by
  rw [isUniformlyDiscreteWith_iff] at hs ⊢
  refine ⟨hs.1, fun x hx y hy hxy ↦ ?_⟩; rw [Set.mem_neg] at hx hy
  simpa [dist_neg_neg] using hs.2 (-x) hx (-y) hy fun h ↦ hxy (neg_inj.mp h)

/-- `Metric.IsUniformlyDiscreteWith δ` is invariant under negation in `EuclideanSpace ℝ (Fin d)`. -/
theorem isUniformlyDiscreteWith_neg_iff {d : ℕ} (δ : ℝ) (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDiscreteWith δ (-s) ↔ IsUniformlyDiscreteWith δ s :=
  ⟨fun h ↦ by simpa using isUniformlyDiscreteWith_neg h, fun h ↦ isUniformlyDiscreteWith_neg h⟩

/-- `Metric.IsUniformlyDiscrete` is invariant under negation in `EuclideanSpace ℝ (Fin d)`. -/
theorem isUniformlyDiscrete_neg_iff {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) :
    IsUniformlyDiscrete (-s) ↔ IsUniformlyDiscrete s :=
  exists_congr fun δ ↦ isUniformlyDiscreteWith_neg_iff δ s

private lemma finset_card_mul_volume_ball_le_of_subset_closedBall {d : ℕ} {C ε R : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsUniformlyDiscreteWith C Λ)
    (hεC : ε ≤ C / 2) (x : EuclideanSpace ℝ (Fin d)) (F : Finset (EuclideanSpace ℝ (Fin d)))
    (hF : (F : Set _) ⊆ Λ ∩ Metric.closedBall x R) :
    (F.card : ℝ) * (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)).toReal ≤
      (volume (Metric.ball x (R + ε))).toReal := by
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun p ↦ Metric.ball p ε :=
    fun p hp q hq hpq ↦ Metric.ball_disjoint_ball
      (by linarith [hΛ.le_dist (hF hp).1 (hF hq).1 hpq])
  have hsub : (⋃ p ∈ F, Metric.ball p ε) ⊆ Metric.ball x (R + ε) := fun y hy ↦ by
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hy
    exact Metric.mem_ball.mpr ((dist_triangle y p x).trans_lt
      (by linarith [Metric.mem_ball.mp hyp, Metric.mem_closedBall.mp (hF hp).2]))
  have hvol : (∑ p ∈ F, volume (Metric.ball p ε)).toReal ≤
      (volume (Metric.ball x (R + ε))).toReal := by
    rw [← measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)]
    exact ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono hsub)
  rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ball_lt_top.ne)] at hvol
  have hcent : ∀ p ∈ F, (volume (Metric.ball p ε)).toReal =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)).toReal :=
    fun p _ ↦ by rw [Measure.addHaar_ball_center]
  rwa [Finset.sum_congr rfl hcent, Finset.sum_const, nsmul_eq_mul] at hvol

/-- Every closed ball meets a `C`-uniformly discrete subset of `ℝ^d` in finitely many points. -/
theorem finite_inter_closedBall_of_isUniformlyDiscreteWith {d : ℕ} {C : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsUniformlyDiscreteWith C Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.closedBall x R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  · by_contra hinf
    have hε : 0 < C / 2 := half_pos hΛ.pos
    have hvol_pos : 0 < (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (C / 2))).toReal :=
      volume_toReal_ball_pos 0 hε
    obtain ⟨N, hN⟩ := exists_nat_gt ((volume (Metric.ball x (R + C / 2))).toReal /
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (C / 2))).toReal)
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf N
    have hle : (F.card : ℝ) ≤ (volume (Metric.ball x (R + C / 2))).toReal /
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (C / 2))).toReal :=
      (le_div_iff₀ hvol_pos).mpr
        (finset_card_mul_volume_ball_le_of_subset_closedBall hΛ le_rfl x F hFsub)
    exact (hFcard ▸ hle).not_gt hN

/-- Every open ball meets a `C`-uniformly discrete subset of `ℝ^d` in finitely many points. -/
theorem finite_inter_ball_of_isUniformlyDiscreteWith {d : ℕ} {C : ℝ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsUniformlyDiscreteWith C Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.ball x R).Finite :=
  (finite_inter_closedBall_of_isUniformlyDiscreteWith hΛ x R).subset
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)

/-- Every closed ball meets a uniformly discrete subset of `ℝ^d` in finitely many points. -/
theorem finite_inter_closedBall_of_isUniformlyDiscrete {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsUniformlyDiscrete Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.closedBall x R).Finite :=
  let ⟨_, hC⟩ := hΛ; finite_inter_closedBall_of_isUniformlyDiscreteWith hC x R

/-- Every open ball meets a uniformly discrete subset of `ℝ^d` in finitely many points. -/
theorem finite_inter_ball_of_isUniformlyDiscrete {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : IsUniformlyDiscrete Λ)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.ball x R).Finite :=
  let ⟨_, hC⟩ := hΛ; finite_inter_ball_of_isUniformlyDiscreteWith hC x R

end UniformlyDiscretePacking

/-! ### 2. Positive Upper Ball Lebesgue Density -/

section UpperBallDensity

private lemma volume_neg_set {d : ℕ} (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (-s) = volume s := by
  have hneg : (-1 : ℝ) • s = -s := by ext y; simp
  rw [← hneg, Measure.addHaar_smul]; simp

private lemma inter_vadd_ball_add {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    (a +ᵥ s) ∩ Metric.ball (a + x) R = a +ᵥ (s ∩ Metric.ball x R) := by
  ext y
  simp only [Set.mem_inter_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, Metric.mem_ball,
    dist_eq_norm]
  exact ⟨fun ⟨hs, hb⟩ ↦ ⟨hs, by convert hb using 2; abel⟩,
    fun ⟨hs, hb⟩ ↦ ⟨hs, by convert hb using 2; abel⟩⟩

private lemma inter_neg_ball_neg {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    (-s) ∩ Metric.ball (-x) R = -(s ∩ Metric.ball x R) := by
  ext y; simp only [Set.mem_inter_iff, Set.mem_neg, Metric.mem_ball]
  exact and_congr_right fun _ ↦ by rw [← dist_neg_neg (-y) x, neg_neg]

/-- A subset `E ⊆ ℝ^d` has **positive upper ball density** if there exists `c > 0` such that
arbitrarily large balls `B(x, R)` satisfy `c * vol(B(x, R)) ≤ vol(E ∩ B(x, R))`. -/
def HasPositiveUpperBallDensity {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    c * (volume (Metric.ball x R)).toReal ≤ (volume (E ∩ Metric.ball x R)).toReal

/-- Definitional equation for `MeasureTheory.HasPositiveUpperBallDensity`. -/
lemma hasPositiveUpperBallDensity_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallDensity E =
      (∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        c * (volume (Metric.ball x R)).toReal ≤ (volume (E ∩ Metric.ball x R)).toReal) :=
  rfl

/-- Characterization of `MeasureTheory.HasPositiveUpperBallDensity`. -/
@[grind =] lemma hasPositiveUpperBallDensity_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    HasPositiveUpperBallDensity E ↔
      ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        c * (volume (Metric.ball x R)).toReal ≤ (volume (E ∩ Metric.ball x R)).toReal := Iff.rfl

/-- Monotonicity of `MeasureTheory.HasPositiveUpperBallDensity` under set inclusion. -/
theorem HasPositiveUpperBallDensity.mono {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperBallDensity E) (hEF : E ⊆ F) : HasPositiveUpperBallDensity F := by
  obtain ⟨c, hc, h⟩ := hE; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hvol⟩ := h R₀
  have hFtop : volume (F ∩ Metric.ball x R) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  exact ⟨R, hR₀, hR, x, hvol.trans
    (ENNReal.toReal_mono hFtop (measure_mono (Set.inter_subset_inter_left _ hEF)))⟩

/-- The empty set does not have positive upper ball density. -/
@[simp] theorem not_hasPositiveUpperBallDensity_empty (d : ℕ) :
    ¬ HasPositiveUpperBallDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨c, hc, h⟩; obtain ⟨R, _, hR, x, hvol⟩ := h 1
  simp only [Set.empty_inter, measure_empty, ENNReal.toReal_zero] at hvol
  exact (mul_pos hc (volume_toReal_ball_pos x hR)).not_ge hvol

/-- Every set with positive upper ball density is nonempty. -/
theorem HasPositiveUpperBallDensity.nonempty {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperBallDensity E) : E.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ not_hasPositiveUpperBallDensity_empty d (h ▸ hE)

/-- The whole space `EuclideanSpace ℝ (Fin d)` has positive upper ball density. -/
@[simp] theorem hasPositiveUpperBallDensity_univ (d : ℕ) :
    HasPositiveUpperBallDensity (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨1, zero_lt_one, fun R₀ ↦ ⟨max R₀ 1, le_max_left _ _, by positivity, 0, by simp⟩⟩

/-- Translation preserves `MeasureTheory.HasPositiveUpperBallDensity`. -/
theorem HasPositiveUpperBallDensity.vadd {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperBallDensity E) (a : EuclideanSpace ℝ (Fin d)) :
    HasPositiveUpperBallDensity (a +ᵥ E) := by
  obtain ⟨c, hc, h⟩ := hE; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hvol⟩ := h R₀
  refine ⟨R, hR₀, hR, a + x, ?_⟩
  rw [inter_vadd_ball_add, measure_vadd, Measure.addHaar_ball_center volume (a + x) R,
    ← Measure.addHaar_ball_center volume x R]
  exact hvol

/-- `MeasureTheory.HasPositiveUpperBallDensity` is invariant under translation. -/
@[simp] theorem hasPositiveUpperBallDensity_vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallDensity (a +ᵥ E) ↔ HasPositiveUpperBallDensity E :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Negation preserves `MeasureTheory.HasPositiveUpperBallDensity`. -/
theorem HasPositiveUpperBallDensity.neg {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))}
    (hE : HasPositiveUpperBallDensity E) : HasPositiveUpperBallDensity (-E) := by
  obtain ⟨c, hc, h⟩ := hE; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hvol⟩ := h R₀
  refine ⟨R, hR₀, hR, -x, ?_⟩
  rw [inter_neg_ball_neg, volume_neg_set, Measure.addHaar_ball_center volume (-x) R,
    ← Measure.addHaar_ball_center volume x R]
  exact hvol

/-- `MeasureTheory.HasPositiveUpperBallDensity` is invariant under negation. -/
@[simp] theorem hasPositiveUpperBallDensity_neg_iff {d : ℕ}
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallDensity (-E) ↔ HasPositiveUpperBallDensity E :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

private lemma false_of_forall_ball_volume_le {d : ℕ} [NeZero d] {c V : ℝ} (hc : 0 < c)
    (h : ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
      c * (volume (Metric.ball x R)).toReal ≤ V) : False := by
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω : 0 < ω := volume_toReal_ball_pos 0 zero_lt_one
  obtain ⟨R, hR₀, hR, x, hvol⟩ := h (max 1 ((V + 1) / (c * ω)))
  have hR_pow : R ≤ R ^ d := by
    simpa using pow_le_pow_right₀ ((le_max_left _ _).trans hR₀)
      (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hV_lt : V < c * R * ω := by
    nlinarith [(div_le_iff₀ (mul_pos hc hω)).mp ((le_max_right _ _).trans hR₀)]
  rw [volume_toReal_ball_eq x hR] at hvol
  nlinarith [mul_le_mul_of_nonneg_left hR_pow hc.le]

/-- In positive dimension `d ≥ 1`, no bounded subset of `EuclideanSpace ℝ (Fin d)` has positive
upper ball density. -/
theorem not_hasPositiveUpperBallDensity_of_isBounded {d : ℕ} [NeZero d]
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) :
    ¬ HasPositiveUpperBallDensity E := by
  rintro ⟨c, hc, h⟩
  obtain ⟨M, hM⟩ := hE.subset_closedBall 0
  have hE_top : volume E ≠ ⊤ := ((measure_mono (hM.trans
    (Metric.closedBall_subset_ball (lt_add_one M)))).trans_lt measure_ball_lt_top).ne
  refine false_of_forall_ball_volume_le (d := d) (V := (volume E).toReal) hc fun R₀ ↦ ?_
  obtain ⟨R, hR₀, hR, x, hvol⟩ := h R₀
  exact ⟨R, hR₀, hR, x,
    hvol.trans (ENNReal.toReal_mono hE_top (measure_mono Set.inter_subset_left))⟩

end UpperBallDensity

/-! ### 3. Positive Upper Ball Counting Density -/

section UpperBallCountingDensity

/-- A subset `Λ ⊆ ℝ^d` has **positive upper ball counting density** if there exists `c > 0` such
that arbitrarily large balls `B(x, R)` meet `Λ` finitely and satisfy
`c * vol(B(x, R)) ≤ #(Λ ∩ B(x, R))`. -/
def HasPositiveUpperBallCountingDensity {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
    (Λ ∩ Metric.ball x R).Finite ∧
      c * (volume (Metric.ball x R)).toReal ≤ ((Λ ∩ Metric.ball x R).ncard : ℝ)

/-- Definitional equation for `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
lemma hasPositiveUpperBallCountingDensity_def {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallCountingDensity Λ =
      (∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        (Λ ∩ Metric.ball x R).Finite ∧
          c * (volume (Metric.ball x R)).toReal ≤ ((Λ ∩ Metric.ball x R).ncard : ℝ)) :=
  rfl

/-- Characterization of `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
@[grind =] lemma hasPositiveUpperBallCountingDensity_iff {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} :
    HasPositiveUpperBallCountingDensity Λ ↔
      ∃ c > 0, ∀ R₀ : ℝ, ∃ R ≥ R₀, 0 < R ∧ ∃ x : EuclideanSpace ℝ (Fin d),
        (Λ ∩ Metric.ball x R).Finite ∧
          c * (volume (Metric.ball x R)).toReal ≤ ((Λ ∩ Metric.ball x R).ncard : ℝ) :=
  Iff.rfl

/-- The empty set does not have positive upper ball counting density. -/
@[simp] theorem not_hasPositiveUpperBallCountingDensity_empty (d : ℕ) :
    ¬ HasPositiveUpperBallCountingDensity (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨c, hc, h⟩; obtain ⟨R, _, hR, x, _, hcard⟩ := h 1
  simp only [Set.empty_inter, Set.ncard_empty, Nat.cast_zero] at hcard
  exact (mul_pos hc (volume_toReal_ball_pos x hR)).not_ge hcard

/-- Every set with positive upper ball counting density is nonempty. -/
theorem HasPositiveUpperBallCountingDensity.nonempty {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ) :
    Λ.Nonempty :=
  Set.nonempty_iff_ne_empty.mpr fun h ↦ not_hasPositiveUpperBallCountingDensity_empty d (h ▸ hΛ)

/-- Monotonicity of `MeasureTheory.HasPositiveUpperBallCountingDensity` into a locally finite
superset. -/
theorem HasPositiveUpperBallCountingDensity.mono_of_finite {d : ℕ}
    {Λ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ)
    (hsub : Λ ⊆ Γ)
    (hfin : ∀ x : EuclideanSpace ℝ (Fin d), ∀ R > 0, (Γ ∩ Metric.ball x R).Finite) :
    HasPositiveUpperBallCountingDensity Γ := by
  obtain ⟨c, hc, h⟩ := hΛ; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, _, hcard⟩ := h R₀
  exact ⟨R, hR₀, hR, x, hfin x R hR, hcard.trans
    (Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_left _ hsub) (hfin x R hR)))⟩

/-- Monotonicity of `MeasureTheory.HasPositiveUpperBallCountingDensity` into a uniformly discrete
superset. -/
theorem HasPositiveUpperBallCountingDensity.mono_of_isUniformlyDiscrete {d : ℕ}
    {Λ Γ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ)
    (hsub : Λ ⊆ Γ) (hΓ : IsUniformlyDiscrete Γ) :
    HasPositiveUpperBallCountingDensity Γ :=
  hΛ.mono_of_finite hsub fun x R _ ↦ finite_inter_ball_of_isUniformlyDiscrete hΓ x R

/-- Translation preserves `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
theorem HasPositiveUpperBallCountingDensity.vadd {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ)
    (a : EuclideanSpace ℝ (Fin d)) : HasPositiveUpperBallCountingDensity (a +ᵥ Λ) := by
  obtain ⟨c, hc, h⟩ := hΛ; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hfin, hcard⟩ := h R₀
  have himg : (a +ᵥ Λ) ∩ Metric.ball (a + x) R =
      (fun y ↦ a + y) '' (Λ ∩ Metric.ball x R) := by
    rw [inter_vadd_ball_add]; rfl
  refine ⟨R, hR₀, hR, a + x, himg ▸ hfin.image _, ?_⟩
  rw [himg, Set.ncard_image_of_injective _ (add_right_injective a),
    Measure.addHaar_ball_center volume (a + x) R, ← Measure.addHaar_ball_center volume x R]
  exact hcard

/-- `MeasureTheory.HasPositiveUpperBallCountingDensity` is invariant under translation. -/
@[simp] theorem hasPositiveUpperBallCountingDensity_vadd_iff {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d)) (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallCountingDensity (a +ᵥ Λ) ↔ HasPositiveUpperBallCountingDensity Λ :=
  ⟨fun h ↦ by simpa [vadd_vadd] using h.vadd (-a), fun h ↦ h.vadd a⟩

/-- Negation preserves `MeasureTheory.HasPositiveUpperBallCountingDensity`. -/
theorem HasPositiveUpperBallCountingDensity.neg {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ) :
    HasPositiveUpperBallCountingDensity (-Λ) := by
  obtain ⟨c, hc, h⟩ := hΛ; refine ⟨c, hc, fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hfin, hcard⟩ := h R₀
  have himg : (-Λ) ∩ Metric.ball (-x) R = Neg.neg '' (Λ ∩ Metric.ball x R) := by
    rw [inter_neg_ball_neg]; ext y; simp
  refine ⟨R, hR₀, hR, -x, himg ▸ hfin.image _, ?_⟩
  rw [himg, Set.ncard_image_of_injective _ neg_injective,
    Measure.addHaar_ball_center volume (-x) R, ← Measure.addHaar_ball_center volume x R]
  exact hcard

/-- `MeasureTheory.HasPositiveUpperBallCountingDensity` is invariant under negation. -/
@[simp] theorem hasPositiveUpperBallCountingDensity_neg_iff {d : ℕ}
    (Λ : Set (EuclideanSpace ℝ (Fin d))) :
    HasPositiveUpperBallCountingDensity (-Λ) ↔ HasPositiveUpperBallCountingDensity Λ :=
  ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩

/-- In positive dimension `d ≥ 1`, no finite set has positive upper ball counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_finite {d : ℕ} [NeZero d]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : Λ.Finite) :
    ¬ HasPositiveUpperBallCountingDensity Λ := by
  rintro ⟨c, hc, h⟩
  refine false_of_forall_ball_volume_le (d := d) (V := (Λ.ncard : ℝ)) hc fun R₀ ↦ ?_
  obtain ⟨R, hR₀, hR, x, _, hcard⟩ := h R₀
  exact ⟨R, hR₀, hR, x,
    hcard.trans (Nat.cast_le.mpr (Set.ncard_le_ncard Set.inter_subset_left hΛ))⟩

/-- In positive dimension `d ≥ 1`, `Set.univ` fails positive upper ball counting density because
balls are infinite. -/
theorem not_hasPositiveUpperBallCountingDensity_univ {d : ℕ} [NeZero d] :
    ¬ HasPositiveUpperBallCountingDensity (Set.univ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨_, _, h⟩
  obtain ⟨R, _, hR, x, hfin, _⟩ := h 1
  have hinf : (Set.univ ∩ Metric.ball x R).Infinite := by
    rw [Set.univ_inter]
    refine Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ ↦ x + EuclideanSpace.single (0 : Fin d) (R / (n + 2 : ℝ)))
      (fun m n hmn ↦ ?_) (fun n ↦ ?_)
    · have h0 := congrArg (fun y : EuclideanSpace ℝ (Fin d) ↦ y 0) hmn
      simp only [PiLp.add_apply, EuclideanSpace.single, PiLp.single_apply, ↓reduceIte,
        add_right_inj] at h0
      rw [div_eq_div_iff (by positivity) (by positivity)] at h0
      exact_mod_cast add_right_cancel (mul_left_cancel₀ hR.ne' h0).symm
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, PiLp.norm_single,
        Real.norm_of_nonneg (by positivity)]
      exact div_lt_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])
  exact hinf hfin

/-- In positive dimension `d ≥ 1`, no bounded uniformly discrete set has positive upper ball
counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_of_isBounded_of_isUniformlyDiscrete
    {d : ℕ} [NeZero d] {Λ : Set (EuclideanSpace ℝ (Fin d))}
    (hb : Bornology.IsBounded Λ) (hd : IsUniformlyDiscrete Λ) :
    ¬ HasPositiveUpperBallCountingDensity Λ := by
  obtain ⟨M, hM⟩ := hb.subset_closedBall 0
  exact not_hasPositiveUpperBallCountingDensity_of_finite
    ((finite_inter_closedBall_of_isUniformlyDiscrete hd 0 M).subset fun y hy ↦ ⟨hy, hM hy⟩)

end UpperBallCountingDensity

/-! ### 4. Density Transfer Theorems -/

section DensityTransfer

open PaperLib.Analysis.TranslationalTiling

/-- If `Λ` has uniform density `D`, then every closed Euclidean ball meets `Λ` finitely. -/
theorem HasUniformDensity.finite_inter_closedBall {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hΛ : HasUniformDensity Λ D)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.closedBall x R).Finite := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  · obtain ⟨R₁, _, hR₁⟩ := hΛ 1 zero_lt_one
    set s : ℝ := max (2 * R) R₁
    set x₀ : EuclideanSpace ℝ (Fin d) := x - WithLp.toLp 2 (fun _ : Fin d ↦ R)
    refine (hR₁ s (le_max_right _ _) x₀).1.subset fun y ⟨hyΛ, hyB⟩ ↦ ⟨hyΛ, ?_⟩
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_closedCube_iff]; intro i
    have hi : |y i - x i| ≤ R := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - x) i).trans
      (by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hyB)
    obtain ⟨hlo, hhi⟩ := abs_le.mp hi; have hs : 2 * R ≤ s := le_max_left _ _
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, x₀, Set.mem_Icc]
    exact ⟨by linarith, by linarith⟩

/-- If `Λ` has uniform density `D`, then every open Euclidean ball meets `Λ` finitely. -/
theorem HasUniformDensity.finite_inter_ball {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hΛ : HasUniformDensity Λ D)
    (x : EuclideanSpace ℝ (Fin d)) (R : ℝ) : (Λ ∩ Metric.ball x R).Finite :=
  (hΛ.finite_inter_closedBall x R).subset
    (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall)

/-- **Cube-to-ball counting density transfer**: if `Λ ⊆ ℝ^d` has uniform density `D > 0`, then
`Λ` has positive upper ball counting density. -/
theorem HasUniformDensity.hasPositiveUpperBallCountingDensity {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ}
    (hΛ : HasUniformDensity Λ D) (hD : 0 < D) :
    HasPositiveUpperBallCountingDensity Λ := by
  obtain ⟨R₁, _, hR₁⟩ := hΛ (D / 2) (half_pos hD)
  set ω : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)).toReal
  have hω : 0 < ω := volume_toReal_ball_pos 0 zero_lt_one
  have hK_pos : 0 < (Real.sqrt d + 1) ^ d * ω := by positivity
  set c : ℝ := (D / 2) / ((Real.sqrt d + 1) ^ d * ω)
  refine ⟨c, div_pos (half_pos hD) hK_pos, fun R₀ ↦ ?_⟩
  set r : ℝ := max R₀ (max R₁ 1)
  have hr_pos : 0 < r := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_right _ _))
  set R : ℝ := r * (Real.sqrt d + 1)
  have hr_le_R : r ≤ R := le_mul_of_one_le_right hr_pos.le (by linarith [Real.sqrt_nonneg d])
  have hR_pos : 0 < R := hr_pos.trans_le hr_le_R
  let x : EuclideanSpace ℝ (Fin d) := 0
  have hsub_cube : x +ᵥ closedCube d r ⊆ Metric.ball x R := fun y hy ↦ by
    rw [Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, mem_closedCube_iff] at hy
    have hnorm := norm_le_mul_sqrt_of_coord_abs_le (x := y - x) hr_pos.le fun i : Fin d ↦ by
      have hi := hy i
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.neg_apply, Set.mem_Icc] at hi ⊢
      exact abs_le.mpr ⟨by linarith [hi.1], by linarith [hi.2]⟩
    rw [Metric.mem_ball, dist_eq_norm]
    calc ‖y - x‖ ≤ r * Real.sqrt d := hnorm
      _ < r * Real.sqrt d + r := lt_add_of_pos_right _ hr_pos
      _ = R := by ring
  obtain ⟨_, hbound⟩ := hR₁ r ((le_max_left _ _).trans (le_max_right _ _)) x
  have hfin_ball : (Λ ∩ Metric.ball x R).Finite := hΛ.finite_inter_ball x R
  have hcard_cube : (D / 2) * r ^ d ≤ ((Λ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) :=
    ((lt_div_iff₀ (pow_pos hr_pos d)).mp (by linarith [(abs_lt.mp hbound).1])).le
  have hcard_le : ((Λ ∩ (x +ᵥ closedCube d r)).ncard : ℝ) ≤
      ((Λ ∩ Metric.ball x R).ncard : ℝ) :=
    Nat.cast_le.mpr (Set.ncard_le_ncard (Set.inter_subset_inter_right _ hsub_cube) hfin_ball)
  refine ⟨R, (le_max_left _ _).trans hr_le_R, hR_pos, x, hfin_ball, ?_⟩
  rw [volume_toReal_ball_eq x hR_pos]
  calc c * (R ^ d * ω) = (D / 2) / ((Real.sqrt d + 1) ^ d * ω) *
        (r ^ d * (Real.sqrt d + 1) ^ d * ω) := by simp [c, R, mul_pow]
    _ = (D / 2) * r ^ d := by field_simp [hK_pos.ne']
    _ ≤ ((Λ ∩ Metric.ball x R).ncard : ℝ) := hcard_cube.trans hcard_le

/-- Membership in the open $\varepsilon$-fattening `Λ + Metric.ball 0 ε`. -/
lemma mem_add_ball_zero_iff {d : ℕ} {Λ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε ↔ ∃ l ∈ Λ, dist x l < ε := by
  rw [add_ball_zero, Metric.mem_thickening_iff]

/-- The open $\varepsilon$-fattening `Λ + Metric.ball 0 ε` equals `⋃ l ∈ Λ, Metric.ball l ε`. -/
theorem add_ball_zero_eq_biUnion {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε = ⋃ l ∈ Λ, Metric.ball l ε := by
  rw [add_ball_zero, Metric.thickening_eq_biUnion_ball]

/-- The $\varepsilon$-fattening `Λ + Metric.ball 0 ε` is open in `EuclideanSpace ℝ (Fin d)`. -/
theorem isOpen_add_ball {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    IsOpen (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  rw [add_ball_zero]; exact Metric.isOpen_thickening

/-- The $\varepsilon$-fattening `Λ + Metric.ball 0 ε` is Borel measurable. -/
@[measurability]
theorem measurableSet_add_ball {d : ℕ} (Λ : Set (EuclideanSpace ℝ (Fin d))) (ε : ℝ) :
    MeasurableSet (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  (isOpen_add_ball Λ ε).measurableSet

/-- **Epsilon-fattening density transfer**: if `Λ` has positive upper ball counting density and is
`C`-uniformly discrete, then for any `0 < ε ≤ C / 2`, the open fattening
`Λ + Metric.ball 0 ε` has positive upper ball Lebesgue density. -/
theorem HasPositiveUpperBallCountingDensity.hasPositiveUpperBallDensity_add_ball {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} (hΛ : HasPositiveUpperBallCountingDensity Λ)
    {C ε : ℝ} (hC : IsUniformlyDiscreteWith C Λ) (hε : 0 < ε) (hεC : ε ≤ C / 2) :
    HasPositiveUpperBallDensity (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  obtain ⟨c, hc, h⟩ := hΛ
  set ω_ε : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)).toReal
  have hω_ε : 0 < ω_ε := volume_toReal_ball_pos 0 hε
  set c' : ℝ := c * ω_ε / 2 ^ d
  refine ⟨c', div_pos (mul_pos hc hω_ε) (by positivity), fun R₀ ↦ ?_⟩
  obtain ⟨R, hR₀, hR, x, hfin, hcard⟩ := h (max R₀ ε)
  have hR_ge_R₀ : R₀ ≤ R := (le_max_left _ _).trans hR₀
  have hε_le_R : ε ≤ R := (le_max_right _ _).trans hR₀
  refine ⟨2 * R, hR_ge_R₀.trans (by linarith), by positivity, x, ?_⟩
  let F : Finset (EuclideanSpace ℝ (Fin d)) := hfin.toFinset
  have hFsub : (F : Set (EuclideanSpace ℝ (Fin d))) ⊆ Λ ∩ Metric.closedBall x R := fun p hp ↦
    let hp' := hfin.mem_toFinset.mp hp; ⟨hp'.1, Metric.ball_subset_closedBall hp'.2⟩
  have hdisj : (F : Set (EuclideanSpace ℝ (Fin d))).PairwiseDisjoint fun p ↦ Metric.ball p ε :=
    fun p hp q hq hpq ↦ Metric.ball_disjoint_ball
      (by linarith [hC.le_dist (hFsub hp).1 (hFsub hq).1 hpq])
  have hsub_union : (⋃ p ∈ F, Metric.ball p ε) ⊆
      (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ∩ Metric.ball x (2 * R) := fun y hy ↦ by
    obtain ⟨p, hp, hyp⟩ := Set.mem_iUnion₂.mp hy; have hp' := hfin.mem_toFinset.mp hp
    exact ⟨mem_add_ball_zero_iff.mpr ⟨p, hp'.1, Metric.mem_ball.mp hyp⟩, Metric.mem_ball.mpr
      ((dist_triangle y p x).trans_lt
        (by linarith [Metric.mem_ball.mp hyp, Metric.mem_ball.mp hp'.2]))⟩
  have htop : volume ((Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ∩
      Metric.ball x (2 * R)) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top).ne
  have hvol_union : (F.card : ℝ) * ω_ε ≤ (volume
      ((Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ∩ Metric.ball x (2 * R))).toReal := by
    have hle := ENNReal.toReal_mono htop (measure_mono hsub_union)
    rw [measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball),
      ENNReal.toReal_sum (fun _ _ ↦ measure_ball_lt_top.ne)] at hle
    have hcent : ∀ p ∈ F, (volume (Metric.ball p ε)).toReal = ω_ε :=
      fun p _ ↦ by rw [Measure.addHaar_ball_center]
    rwa [Finset.sum_congr rfl hcent, Finset.sum_const, nsmul_eq_mul] at hle
  have hFcard : (F.card : ℝ) = ((Λ ∩ Metric.ball x R).ncard : ℝ) :=
    congrArg Nat.cast (Set.ncard_eq_toFinset_card _ hfin).symm
  rw [volume_toReal_ball_two_mul x hR]
  calc c' * (2 ^ d * (volume (Metric.ball x R)).toReal)
      = (c * ω_ε / 2 ^ d) * (2 ^ d * (volume (Metric.ball x R)).toReal) := rfl
    _ = (c * (volume (Metric.ball x R)).toReal) * ω_ε := by field_simp
    _ ≤ (F.card : ℝ) * ω_ε := by rw [hFcard]; exact mul_le_mul_of_nonneg_right hcard hω_ε.le
    _ ≤ (volume ((Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ∩
          Metric.ball x (2 * R))).toReal := hvol_union

/-- Combined density transfer: if `Λ ⊆ ℝ^d` has uniform density `D > 0` and is `C`-uniformly
discrete, then `Λ + Metric.ball 0 ε` has positive upper ball Lebesgue density for
`0 < ε ≤ C / 2`. -/
theorem HasUniformDensity.hasPositiveUpperBallDensity_add_ball {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {D : ℝ} (hΛ : HasUniformDensity Λ D) (hD : 0 < D)
    {C ε : ℝ} (hC : IsUniformlyDiscreteWith C Λ) (hε : 0 < ε) (hεC : ε ≤ C / 2) :
    HasPositiveUpperBallDensity (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  (hΛ.hasPositiveUpperBallCountingDensity hD).hasPositiveUpperBallDensity_add_ball hC hε hεC

end DensityTransfer

/-! ### 5. Distance Sets and Approximate-Distance Transfer -/

section DistanceSets

/-- If `x, y ∈ Λ + Metric.ball 0 ε`, then there exist `l, μ ∈ Λ` within `< ε` of `x, y`
respectively, so `|dist x y - dist l μ| < 2 * ε`. -/
theorem exists_mem_abs_dist_sub_lt_of_mem_add_ball {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ} {x y : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε)
    (hy : y ∈ Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :
    ∃ l ∈ Λ, ∃ μ ∈ Λ, dist x l < ε ∧ dist y μ < ε ∧ |dist x y - dist l μ| < 2 * ε := by
  obtain ⟨l, hl, hxl⟩ := mem_add_ball_zero_iff.mp hx
  obtain ⟨μ, hμ, hyμ⟩ := mem_add_ball_zero_iff.mp hy
  refine ⟨l, hl, μ, hμ, hxl, hyμ, abs_sub_lt_iff.mpr ⟨?_, ?_⟩⟩
  · linarith [dist_triangle x l y, dist_triangle l μ y, dist_comm μ y]
  · linarith [dist_triangle l x μ, dist_triangle x y μ, dist_comm l x]

/-- The set of pairwise Euclidean distances `{dist x y | x ∈ E, y ∈ E}` realized by `E ⊆ ℝ^d`. -/
def distanceSet {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Set ℝ :=
  {t : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = t}

/-- Definitional equation for `MeasureTheory.distanceSet`. -/
lemma distanceSet_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    distanceSet E = {t : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = t} := rfl

/-- Characterization of membership in `MeasureTheory.distanceSet`. -/
@[grind =] lemma mem_distanceSet_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ} :
    t ∈ distanceSet E ↔ ∃ x ∈ E, ∃ y ∈ E, dist x y = t := Iff.rfl

/-- Every realized distance is nonnegative. -/
theorem distanceSet_nonneg {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} {t : ℝ}
    (ht : t ∈ distanceSet E) : 0 ≤ t :=
  let ⟨_, _, _, _, h⟩ := ht; h ▸ dist_nonneg

/-- The distance set of the empty set is empty. -/
@[simp] theorem distanceSet_empty (d : ℕ) :
    distanceSet (∅ : Set (EuclideanSpace ℝ (Fin d))) = ∅ := by
  ext; simp [mem_distanceSet_iff]

/-- Monotonicity of `MeasureTheory.distanceSet`. -/
theorem distanceSet_mono {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))} (hEF : E ⊆ F) :
    distanceSet E ⊆ distanceSet F := fun _ ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, hEF hx, y, hEF hy, hxy⟩

/-- Translation invariance of `MeasureTheory.distanceSet`. -/
@[simp] theorem distanceSet_vadd {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    distanceSet (a +ᵥ E) = distanceSet E := by
  ext t; simp only [mem_distanceSet_iff, Set.mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨-a + x, hx, -a + y, hy, by simpa [dist_add_left] using hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨a + x, by simpa using hx, a + y, by simpa using hy,
      by simpa [dist_add_left] using hxy⟩⟩

/-- Negation invariance of `MeasureTheory.distanceSet`. -/
@[simp] theorem distanceSet_neg {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    distanceSet (-E) = distanceSet E := by
  ext t; simp only [mem_distanceSet_iff, Set.mem_neg]
  exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨-x, hx, -y, hy, by simpa [dist_neg_neg] using hxy⟩,
    fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨-x, by simpa using hx, -y, by simpa using hy,
      by simpa [dist_neg_neg] using hxy⟩⟩

/-- In positive dimension `d ≥ 1`, `distanceSet Set.univ = Set.Ici 0`. -/
@[simp] theorem distanceSet_univ (d : ℕ) [NeZero d] :
    distanceSet (Set.univ : Set (EuclideanSpace ℝ (Fin d))) = Set.Ici 0 := by
  ext t
  simp only [mem_distanceSet_iff, Set.mem_univ, true_and, Set.mem_Ici]
  refine ⟨fun ⟨_, _, hxy⟩ ↦ hxy ▸ dist_nonneg, fun ht ↦ ⟨EuclideanSpace.single 0 t, 0, ?_⟩⟩
  rw [dist_zero_right, PiLp.norm_single, Real.norm_of_nonneg ht]

/-- `0 ∈ distanceSet E` if and only if `E` is nonempty. -/
theorem zero_mem_distanceSet_iff {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    0 ∈ distanceSet E ↔ E.Nonempty :=
  ⟨fun ⟨x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx, x, hx, dist_self x⟩⟩

/-- Every set contained in a closed ball of radius `R ≥ 0` has distances in `[0, 2 * R]`. -/
theorem distanceSet_subset_Icc_of_subset_closedBall {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} {x₀ : EuclideanSpace ℝ (Fin d)} {R : ℝ}
    (hE : E ⊆ Metric.closedBall x₀ R) : distanceSet E ⊆ Set.Icc 0 (2 * R) := by
  rintro t ⟨x, hx, y, hy, rfl⟩
  refine ⟨dist_nonneg, (dist_triangle x x₀ y).trans ?_⟩
  rw [dist_comm x₀ y]
  linarith [Metric.mem_closedBall.mp (hE hx), Metric.mem_closedBall.mp (hE hy)]

/-- In positive dimension `d ≥ 1`, any `t ≥ 0` within `< 2 * ε` of a distance between two points
of `Λ` belongs to `distanceSet (Λ + Metric.ball 0 ε)`. -/
theorem mem_distanceSet_add_ball_of_abs_dist_sub_lt {d : ℕ} [NeZero d]
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ε t : ℝ} (ht : 0 ≤ t)
    {l μ : EuclideanSpace ℝ (Fin d)} (hl : l ∈ Λ) (hμ : μ ∈ Λ) (hdist : |t - dist l μ| < 2 * ε) :
    t ∈ distanceSet (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  obtain ⟨v, hv_norm, hv_eq⟩ :
      ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ l - μ = dist l μ • v := by
    by_cases hlm : l = μ
    · subst hlm
      exact ⟨EuclideanSpace.single 0 1, by simp [PiLp.norm_single], by simp⟩
    · have hdpos : 0 < dist l μ := dist_pos.mpr hlm
      refine ⟨(dist l μ)⁻¹ • (l - μ), ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le), ← dist_eq_norm,
          inv_mul_cancel₀ hdpos.ne']
      · rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
  set δ : ℝ := (t - dist l μ) / 2
  have hδ : |δ| < ε := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
  set x : EuclideanSpace ℝ (Fin d) := l + δ • v
  set y : EuclideanSpace ℝ (Fin d) := μ - δ • v
  have hx : x ∈ Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε :=
    mem_add_ball_zero_iff.mpr ⟨l, hl, by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hv_norm, mul_one]
      exact hδ⟩
  have hy : y ∈ Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε :=
    mem_add_ball_zero_iff.mpr ⟨μ, hμ, by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hv_norm,
        mul_one]
      exact hδ⟩
  refine ⟨x, hx, y, hy, ?_⟩
  have hxy : x - y = t • v := by
    calc x - y = (l - μ) + (δ + δ) • v := by simp only [x, y]; module
      _ = (dist l μ + (δ + δ)) • v := by rw [hv_eq]; module
      _ = t • v := by congr 1; simp [δ]
  rw [dist_eq_norm, hxy, norm_smul, Real.norm_of_nonneg ht, hv_norm, mul_one]

/-- In positive dimension `d ≥ 1`, `distanceSet (Λ + Metric.ball 0 ε)` consists precisely of the
nonnegative reals within `< 2 * ε` of `distanceSet Λ`. -/
theorem mem_distanceSet_add_ball_iff {d : ℕ} [NeZero d]
    (Λ : Set (EuclideanSpace ℝ (Fin d))) (ε t : ℝ) :
    t ∈ distanceSet (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) ↔
      0 ≤ t ∧ ∃ l ∈ Λ, ∃ μ ∈ Λ, |t - dist l μ| < 2 * ε := by
  refine ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ?_, fun ⟨ht, l, hl, μ, hμ, hdist⟩ ↦
    mem_distanceSet_add_ball_of_abs_dist_sub_lt ht hl hμ hdist⟩
  obtain ⟨l, hl, μ, hμ, _, _, hdist⟩ := exists_mem_abs_dist_sub_lt_of_mem_add_ball hx hy
  exact ⟨hxy ▸ dist_nonneg, l, hl, μ, hμ, hxy ▸ hdist⟩

/-- Any value `t` at distance `≥ 2 * ε` from all pairwise distances of `Λ` cannot occur as a
distance in `Λ + Metric.ball 0 ε`. -/
theorem notMem_distanceSet_add_ball_of_forall_le_abs_sub {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ε t : ℝ}
    (hgap : ∀ l ∈ Λ, ∀ μ ∈ Λ, 2 * ε ≤ |t - dist l μ|) :
    t ∉ distanceSet (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  rintro ⟨x, hx, y, hy, rfl⟩
  obtain ⟨l, hl, μ, hμ, _, _, hdist⟩ := exists_mem_abs_dist_sub_lt_of_mem_add_ball hx hy
  exact (hgap l hl μ hμ).not_gt hdist

/-- A subset `E ⊆ ℝ^d` **realizes all sufficiently large distances** if there exists `R₀ : ℝ`
such that every `t ≥ R₀` belongs to `distanceSet E`. -/
def RealizesAllLargeDistances {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ R₀ : ℝ, ∀ t ≥ R₀, t ∈ distanceSet E

/-- Definitional equation for `MeasureTheory.RealizesAllLargeDistances`. -/
lemma realizesAllLargeDistances_def {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    RealizesAllLargeDistances E = (∃ R₀ : ℝ, ∀ t ≥ R₀, t ∈ distanceSet E) := rfl

/-- Characterization of `MeasureTheory.RealizesAllLargeDistances`. -/
@[grind =] lemma realizesAllLargeDistances_iff {d : ℕ} {E : Set (EuclideanSpace ℝ (Fin d))} :
    RealizesAllLargeDistances E ↔ ∃ R₀ : ℝ, ∀ t ≥ R₀, t ∈ distanceSet E := Iff.rfl

/-- Monotonicity of `MeasureTheory.RealizesAllLargeDistances` under set inclusion. -/
theorem RealizesAllLargeDistances.mono {d : ℕ} {E F : Set (EuclideanSpace ℝ (Fin d))}
    (hE : RealizesAllLargeDistances E) (hEF : E ⊆ F) : RealizesAllLargeDistances F :=
  let ⟨R₀, hR₀⟩ := hE; ⟨R₀, fun t ht ↦ distanceSet_mono hEF (hR₀ t ht)⟩

/-- `MeasureTheory.RealizesAllLargeDistances` is invariant under translation. -/
@[simp] theorem realizesAllLargeDistances_vadd_iff {d : ℕ} (a : EuclideanSpace ℝ (Fin d))
    (E : Set (EuclideanSpace ℝ (Fin d))) :
    RealizesAllLargeDistances (a +ᵥ E) ↔ RealizesAllLargeDistances E := by
  simp only [realizesAllLargeDistances_def, distanceSet_vadd]

/-- `MeasureTheory.RealizesAllLargeDistances` is invariant under negation. -/
@[simp] theorem realizesAllLargeDistances_neg_iff {d : ℕ} (E : Set (EuclideanSpace ℝ (Fin d))) :
    RealizesAllLargeDistances (-E) ↔ RealizesAllLargeDistances E := by
  simp only [realizesAllLargeDistances_def, distanceSet_neg]

/-- The empty set does not realize all large distances. -/
@[simp] theorem not_realizesAllLargeDistances_empty (d : ℕ) :
    ¬ RealizesAllLargeDistances (∅ : Set (EuclideanSpace ℝ (Fin d))) := by
  rintro ⟨R₀, hR₀⟩; exact absurd (hR₀ R₀ le_rfl) (by simp)

/-- In positive dimension `d ≥ 1`, `Set.univ` realizes all large distances. -/
@[simp] theorem realizesAllLargeDistances_univ (d : ℕ) [NeZero d] :
    RealizesAllLargeDistances (Set.univ : Set (EuclideanSpace ℝ (Fin d))) :=
  ⟨0, fun _ ht ↦ by rw [distanceSet_univ]; exact ht⟩

/-- No bounded subset of `EuclideanSpace ℝ (Fin d)` realizes all sufficiently large distances. -/
theorem not_realizesAllLargeDistances_of_isBounded {d : ℕ}
    {E : Set (EuclideanSpace ℝ (Fin d))} (hE : Bornology.IsBounded E) :
    ¬ RealizesAllLargeDistances E := by
  rintro ⟨R₀, hR₀⟩; obtain ⟨M, hM⟩ := hE.subset_closedBall 0
  have hsub := distanceSet_subset_Icc_of_subset_closedBall hM (hR₀ _ (le_max_left R₀ (2 * M + 1)))
  linarith [hsub.2, le_max_right R₀ (2 * M + 1)]

/-- If arbitrarily large values `t` stay at distance `≥ 2 * ε` from all pairwise distances of `Λ`,
then `Λ + Metric.ball 0 ε` fails to realize all sufficiently large distances. -/
theorem not_realizesAllLargeDistances_add_ball_of_gaps {d : ℕ}
    {Λ : Set (EuclideanSpace ℝ (Fin d))} {ε : ℝ}
    (hgaps : ∀ R₀ : ℝ, ∃ t ≥ R₀, ∀ l ∈ Λ, ∀ μ ∈ Λ, 2 * ε ≤ |t - dist l μ|) :
    ¬ RealizesAllLargeDistances (Λ + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) := by
  rintro ⟨R₀, hR₀⟩; obtain ⟨t, ht, hgap⟩ := hgaps R₀
  exact notMem_distanceSet_add_ball_of_forall_le_abs_sub hgap (hR₀ t ht)

end DistanceSets

/-! ### 6. Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- Positive witness: the integer lattice `Set.range zLatticeVec` in `EuclideanSpace ℝ (Fin d)`
is `1`-uniformly discrete. -/
theorem isUniformlyDiscreteWith_range_zLatticeVec (d : ℕ) :
    IsUniformlyDiscreteWith 1 (Set.range (zLatticeVec (d := d))) := by
  refine ⟨zero_lt_one, ?_⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩ hne
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h ↦ hne (congrArg zLatticeVec h)
  have h1 : (1 : ℝ) ≤ |(k₁ i : ℝ) - (k₂ i : ℝ)| := by
    rw [← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hi)
  exact h1.trans (by
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    simpa [PiLp.sub_apply, zLatticeVec_apply] using
      PiLp.norm_apply_le (zLatticeVec k₁ - zLatticeVec k₂) i)

/-- Positive witness: `Set.range zLatticeVec` has positive upper ball counting density in every
dimension `d : ℕ`. -/
theorem hasPositiveUpperBallCountingDensity_range_zLatticeVec (d : ℕ) :
    HasPositiveUpperBallCountingDensity (Set.range (zLatticeVec (d := d))) :=
  (hasUniformDensity_range_zLatticeVec d).hasPositiveUpperBallCountingDensity zero_lt_one

/-- Positive witness: `(Set.range zLatticeVec) + Metric.ball 0 ε` has positive upper ball
Lebesgue density whenever `0 < ε ≤ 1 / 2`. -/
theorem hasPositiveUpperBallDensity_range_zLatticeVec_add_ball (d : ℕ) {ε : ℝ}
    (hε : 0 < ε) (hε' : ε ≤ 1 / 2) :
    HasPositiveUpperBallDensity
      (Set.range (zLatticeVec (d := d)) + Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ε) :=
  (hasPositiveUpperBallCountingDensity_range_zLatticeVec d).hasPositiveUpperBallDensity_add_ball
    (isUniformlyDiscreteWith_range_zLatticeVec d) hε hε'

/-- Positive witness: `(Set.range zLatticeVec) + Metric.ball 0 (1 / 4)` has positive upper ball
Lebesgue density in every dimension `d : ℕ`. -/
theorem hasPositiveUpperBallDensity_range_zLatticeVec_add_ball_one_fourth (d : ℕ) :
    HasPositiveUpperBallDensity
      (Set.range (zLatticeVec (d := d)) +
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) (1 / 4)) :=
  hasPositiveUpperBallDensity_range_zLatticeVec_add_ball d (by norm_num) (by norm_num)

/-- Negative witness: in positive dimension `d ≥ 1`, no singleton `{x}` has positive upper ball
counting density. -/
theorem not_hasPositiveUpperBallCountingDensity_singleton (d : ℕ) [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) :
    ¬ HasPositiveUpperBallCountingDensity ({x} : Set (EuclideanSpace ℝ (Fin d))) :=
  not_hasPositiveUpperBallCountingDensity_of_finite (Set.finite_singleton x)

/-- Negative witness: in positive dimension `d ≥ 1`, no closed ball `Metric.closedBall x r` has
positive upper ball Lebesgue density. -/
theorem not_hasPositiveUpperBallDensity_closedBall (d : ℕ) [NeZero d]
    (x : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ¬ HasPositiveUpperBallDensity (Metric.closedBall x r) :=
  not_hasPositiveUpperBallDensity_of_isBounded Metric.isBounded_closedBall

/-- Dimension-sharpness negative witness: in dimension `1`,
`(Set.range zLatticeVec) + Metric.ball 0 (1 / 4)` has positive upper ball density yet fails to
realize half-integer distances `(n : ℝ) + 1 / 2`. -/
theorem not_realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth :
    ¬ RealizesAllLargeDistances
      (Set.range (zLatticeVec (d := 1)) +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) (1 / 4)) := by
  refine not_realizesAllLargeDistances_add_ball_of_gaps fun R₀ ↦ ?_
  refine ⟨(⌈max R₀ 0⌉₊ : ℝ) + 1 / 2, by linarith [Nat.le_ceil (max R₀ 0), le_max_left R₀ 0], ?_⟩
  rintro _ ⟨k₁, rfl⟩ _ ⟨k₂, rfl⟩
  have hdist : dist (zLatticeVec k₁) (zLatticeVec k₂) = ((|k₁ 0 - k₂ 0| : ℤ) : ℝ) := by
    have h1 : ‖zLatticeVec k₁ - zLatticeVec k₂‖ ^ 2 = |(k₁ 0 : ℝ) - (k₂ 0 : ℝ)| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [zLatticeVec_apply, Real.norm_eq_abs]
    have hsq : ‖zLatticeVec k₁ - zLatticeVec k₂‖ = |(k₁ 0 : ℝ) - (k₂ 0 : ℝ)| := by
      have hrt := congrArg Real.sqrt h1
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (abs_nonneg _)] at hrt
    rw [dist_eq_norm, hsq, ← Int.cast_sub, ← Int.cast_abs]
  rw [hdist]
  have hhalf : (1 / 2 : ℝ) ≤ |((⌈max R₀ 0⌉₊ : ℤ) - |k₁ 0 - k₂ 0| : ℤ) + (1 / 2 : ℝ)| := by
    set m : ℤ := (⌈max R₀ 0⌉₊ : ℤ) - |k₁ 0 - k₂ 0|
    rcases le_or_gt 0 m with hm | hm
    · have hm0 : (0 : ℝ) ≤ m := by exact_mod_cast hm
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm
      rw [abs_of_nonpos (by linarith)]; linarith
  calc 2 * (1 / 4 : ℝ) = 1 / 2 := by norm_num
    _ ≤ |((⌈max R₀ 0⌉₊ : ℤ) - |k₁ 0 - k₂ 0| : ℤ) + (1 / 2 : ℝ)| := hhalf
    _ = |((⌈max R₀ 0⌉₊ : ℝ) + 1 / 2) - ((|k₁ 0 - k₂ 0| : ℤ) : ℝ)| := by push_cast; ring_nf

private lemma dist_zLatticeVec_single_zero {d : ℕ} [NeZero d] (m : ℤ) (hm : 0 ≤ m) :
    dist (zLatticeVec (Pi.single (0 : Fin d) m)) (zLatticeVec 0) = (m : ℝ) := by
  have heq : zLatticeVec (Pi.single (0 : Fin d) m) = EuclideanSpace.single 0 (m : ℝ) := by
    ext i
    by_cases hi : i = 0
    · subst hi; simp [EuclideanSpace.single]
    · simp [EuclideanSpace.single, hi]
  rw [zLatticeVec_zero, dist_zero_right, heq, PiLp.norm_single,
    Real.norm_of_nonneg (by exact_mod_cast hm)]

/-- Positive distance-realization witness: in dimension `2`,
`(Set.range zLatticeVec) + Metric.ball 0 (1 / 4)` realizes every distance `t ≥ 1`. -/
theorem realizesAllLargeDistances_zLatticeVec_add_ball_one_fourth_two :
    RealizesAllLargeDistances
      (Set.range (zLatticeVec (d := 2)) +
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 4)) := by
  refine ⟨1, fun t ht ↦ (mem_distanceSet_add_ball_iff _ _ t).mpr ⟨by linarith, ?_⟩⟩
  set m : ℤ := ⌊t⌋
  have hm1 : 1 ≤ m := Int.le_floor.mpr (by exact_mod_cast ht)
  have hm_le : (m : ℝ) ≤ t := Int.floor_le t
  have ht_lt : t < (m : ℝ) + 1 := Int.lt_floor_add_one t
  rcases lt_or_ge t ((m : ℝ) + 1 / 2) with hlt | hge
  · refine ⟨zLatticeVec (Pi.single 0 m), ⟨_, rfl⟩, zLatticeVec 0, ⟨_, rfl⟩, ?_⟩
    rw [dist_zLatticeVec_single_zero m (by omega), abs_of_nonneg (by linarith)]; linarith
  · rcases eq_or_lt_of_le hge with heq | hgt
    · refine ⟨zLatticeVec (Pi.single 0 m + Pi.single 1 1), ⟨_, rfl⟩, zLatticeVec 0, ⟨_, rfl⟩, ?_⟩
      have hd_sq : dist (zLatticeVec (Pi.single (0 : Fin 2) m + Pi.single 1 1))
          (zLatticeVec 0) ^ 2 = (m : ℝ) ^ 2 + 1 := by
        rw [zLatticeVec_zero, dist_zero_right, EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two, zLatticeVec_apply, Real.norm_eq_abs, sq_abs]
      set d₀ : ℝ := dist (zLatticeVec (Pi.single (0 : Fin 2) m + Pi.single 1 1)) (zLatticeVec 0)
      have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast hm1
      have hd_gt : (m : ℝ) < d₀ := lt_of_pow_lt_pow_left₀ 2 dist_nonneg (by linarith [hd_sq])
      have hd_lt : d₀ < (m : ℝ) + 1 / 2 :=
        lt_of_pow_lt_pow_left₀ 2 (by linarith) (by rw [hd_sq]; nlinarith)
      rw [← heq, abs_of_nonneg (by linarith)]; linarith
    · refine ⟨zLatticeVec (Pi.single 0 (m + 1)), ⟨_, rfl⟩, zLatticeVec 0, ⟨_, rfl⟩, ?_⟩
      rw [dist_zLatticeVec_single_zero (m + 1) (by omega), Int.cast_add, Int.cast_one,
        abs_of_neg (by linarith)]
      linarith

end Witnesses

end MeasureTheory
