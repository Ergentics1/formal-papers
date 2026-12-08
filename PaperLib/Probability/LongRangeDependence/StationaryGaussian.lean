module

public import PaperLib.Probability.LongRangeDependence.HermiteChaos
public import PaperLib.Probability.LongRangeDependence.HermiteRank
public import PaperLib.Probability.LongRangeDependence.KaramataToeplitz

import TauCeti.Probability.Distributions.Gaussian.Symmetry

/-!
# Stationary Centered Gaussian Sequences, Hermite Partial-Sum Scaling, and Rank-2 Non-Gaussianity

Canonical Layer 3 API for stationary centered unit-variance Gaussian sequences, long-range
dependent (LRD) stationary Gaussian sequences, canonical fractional Gaussian noise realizations,
degree-`m` Hermite partial-sum variance/scale asymptotics, and rank-2 non-Gaussianity (positive
third moment / skewness).

## Main declarations

* `ProbabilityTheory.IsStationaryCenteredGaussianSeq` (`_def`, `_iff`, `.isProbabilityMeasure`,
  `.hasGaussianLaw_fin`, `.hasGaussianLaw_eval`, `.hasLaw_eval`, `.hasGaussianLaw_pair`,
  `.hasGaussianLaw_triple`, `.hasGaussianLaw_quad`, `.integral_eq_zero`, `.integral_sq_eq_one`,
  `.integral_mul_eq`, `.r_zero`, `.abs_r_le_one`, `.shift`, `.memLp_two_comp`, `.integral_comp`,
  `.integral_hermite_eq_zero`, `.integral_hermite_mul_hermite`).
* `ProbabilityTheory.IsLRDStationaryGaussianSeq` (`_def`, `_iff`, `.stationary`, `.lrd`, `.shift`).
* `ProbabilityTheory.fbmIncrementLaw` (`_def`),
  `isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw`,
  `isLRDStationaryGaussianSeq_eval_fbmIncrementLaw`, `exists_isLRDStationaryGaussianSeq`,
  `exists_not_isStationaryCenteredGaussianSeq`.
* `ProbabilityTheory.hermitePartialSumVar` (`_def`, `_apply`, `_zero`),
  `ProbabilityTheory.hermitePartialSumScale` (`_def`, `_apply`, `_nonneg`, `_sq`),
  `IsStationaryCenteredGaussianSeq.integral_sum_hermite_sq`, `.integral_sum_hermite_shift_sq`,
  `.hermitePartialSumVar_nonneg`, `.integral_sum_hermite_pow_four_le`,
  `.integral_sum_hermite_shift_pow_four_le`, `IsLRDCovarianceSeq.tendsto_hermitePartialSumVar_div`,
  `.eventually_hermitePartialSumVar_pos`, `.eventually_hermitePartialSumScale_pos`,
  `IsLRDStationaryGaussianSeq.tendsto_hermitePartialSumScale_sq_div`,
  `.exists_hermitePartialSumScale_rpow_sandwich`,
  `.exists_hermitePartialSumVar_block_ratio_le_rpow`.
* `IsStationaryCenteredGaussianSeq.integral_sum_hermite_two_cube_pos`,
  `IsStationaryCenteredGaussianSeq.not_hasGaussianLaw_sum_hermite_two`,
  `not_hasGaussianLaw_sum_hermite_two_fbmIncrementLaw`.
-/

@[expose] public section

open Filter Finset MeasureTheory Polynomial
open scoped Asymptotics ENNReal NNReal Real Topology

namespace ProbabilityTheory

/-! ### 1. Stationary Centered Unit-Variance Gaussian Sequences -/

/-- A sequence `X : ℕ → Ω → ℝ` on `(Ω, P)` is a **stationary centered unit-variance Gaussian
sequence** with autocovariance sequence `r : ℕ → ℝ` if every finite tuple `(X (idx i))` is jointly
Gaussian under `P`, every coordinate has mean `0` and second moment `1`, and
`∫ ω, X i ω * X j ω ∂P = r |i - j|` for all `i, j : ℕ`. -/
def IsStationaryCenteredGaussianSeq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) : Prop :=
  (∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω i ↦ X (idx i) ω) P) ∧
    (∀ i, ∫ ω, X i ω ∂P = 0) ∧
    (∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) ∧
    (∀ i j, ∫ ω, X i ω * X j ω ∂P = r (Int.natAbs ((i : ℤ) - j)))

/-- Definitional expansion of `ProbabilityTheory.IsStationaryCenteredGaussianSeq`. -/
theorem isStationaryCenteredGaussianSeq_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) :
    IsStationaryCenteredGaussianSeq X P r =
      ((∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω i ↦ X (idx i) ω) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧
        (∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) ∧
        (∀ i j, ∫ ω, X i ω * X j ω ∂P = r (Int.natAbs ((i : ℤ) - j)))) := rfl

/-- Characterization of `ProbabilityTheory.IsStationaryCenteredGaussianSeq`. -/
@[simp, grind =]
theorem isStationaryCenteredGaussianSeq_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} :
    IsStationaryCenteredGaussianSeq X P r ↔
      (∀ (k : ℕ) (idx : Fin k → ℕ), HasGaussianLaw (fun ω i ↦ X (idx i) ω) P) ∧
        (∀ i, ∫ ω, X i ω ∂P = 0) ∧
        (∀ i, ∫ ω, (X i ω) ^ 2 ∂P = 1) ∧
        (∀ i j, ∫ ω, X i ω * X j ω ∂P = r (Int.natAbs ((i : ℤ) - j))) := Iff.rfl

namespace IsStationaryCenteredGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}

/-- Every finite indexed tuple `(X (idx i))` of a stationary centered Gaussian sequence is jointly
Gaussian. -/
theorem hasGaussianLaw_fin (h : IsStationaryCenteredGaussianSeq X P r) {k : ℕ}
    (idx : Fin k → ℕ) : HasGaussianLaw (fun ω i ↦ X (idx i) ω) P :=
  h.1 k idx

/-- The underlying measure `P` of a stationary centered Gaussian sequence is a probability
measure. -/
theorem isProbabilityMeasure (h : IsStationaryCenteredGaussianSeq X P r) :
    IsProbabilityMeasure P :=
  (h.hasGaussianLaw_fin (k := 0) Fin.elim0).isProbabilityMeasure

/-- Every coordinate `X i` of a stationary centered Gaussian sequence has a Gaussian law. -/
theorem hasGaussianLaw_eval (h : IsStationaryCenteredGaussianSeq X P r) (i : ℕ) :
    HasGaussianLaw (X i) P :=
  (h.hasGaussianLaw_fin (k := 1) (fun _ ↦ i)).eval 0

/-- Every coordinate `X i` has expectation `0`. -/
theorem integral_eq_zero (h : IsStationaryCenteredGaussianSeq X P r) (i : ℕ) :
    ∫ ω, X i ω ∂P = 0 := h.2.1 i

/-- Every coordinate `X i` has unit second moment. -/
theorem integral_sq_eq_one (h : IsStationaryCenteredGaussianSeq X P r) (i : ℕ) :
    ∫ ω, (X i ω) ^ 2 ∂P = 1 := h.2.2.1 i

/-- Every pair `(X i, X j)` has correlation `r |i - j|`. -/
theorem integral_mul_eq (h : IsStationaryCenteredGaussianSeq X P r) (i j : ℕ) :
    ∫ ω, X i ω * X j ω ∂P = r (Int.natAbs ((i : ℤ) - j)) := h.2.2.2 i j

/-- Every coordinate `X i` has the standard Gaussian law `gaussianReal 0 1`. -/
theorem hasLaw_eval (h : IsStationaryCenteredGaussianSeq X P r) (i : ℕ) :
    HasLaw (X i) (gaussianReal 0 1) P := by
  have hG := h.hasGaussianLaw_eval i
  have hvar : Var[X i; P] = 1 := by
    rw [variance_of_integral_eq_zero hG.aemeasurable (h.integral_eq_zero i), h.integral_sq_eq_one i]
  exact ⟨hG.aemeasurable, by simpa [h.integral_eq_zero i, hvar] using hG.map_eq_gaussianReal⟩

/-- Every pair `(X i, X j)` is jointly bivariate Gaussian. -/
theorem hasGaussianLaw_pair (h : IsStationaryCenteredGaussianSeq X P r) (i j : ℕ) :
    HasGaussianLaw (fun ω ↦ (X i ω, X j ω)) P :=
  (h.hasGaussianLaw_fin (k := 2) ![i, j]).prodMk 0 1

/-- Every triple `(X a, X b, X c)` is jointly Gaussian as a `Fin 3`-valued vector. -/
theorem hasGaussianLaw_triple (h : IsStationaryCenteredGaussianSeq X P r) (a b c : ℕ) :
    HasGaussianLaw (fun ω (t : Fin 3) ↦ ![X a, X b, X c] t ω) P := by
  convert h.hasGaussianLaw_fin (k := 3) ![a, b, c] using 1
  ext ω t; fin_cases t <;> rfl

/-- Every quadruple `(X a, X b, X c, X d)` is jointly Gaussian as a `Fin 4`-valued vector. -/
theorem hasGaussianLaw_quad (h : IsStationaryCenteredGaussianSeq X P r) (a b c d : ℕ) :
    HasGaussianLaw (fun ω (t : Fin 4) ↦ ![X a, X b, X c, X d] t ω) P := by
  convert h.hasGaussianLaw_fin (k := 4) ![a, b, c, d] using 1
  ext ω t; fin_cases t <;> rfl

/-- The lag-`0` autocovariance of a stationary centered unit-variance Gaussian sequence is `1`. -/
theorem r_zero (h : IsStationaryCenteredGaussianSeq X P r) : r 0 = 1 := by
  have h0 := h.integral_mul_eq 0 0
  simp only [sub_self, Int.natAbs_zero, ← sq, h.integral_sq_eq_one 0] at h0
  exact h0.symm

/-- Every lag autocovariance satisfies `|r k| ≤ 1`. -/
theorem abs_r_le_one (h : IsStationaryCenteredGaussianSeq X P r) (k : ℕ) : |r k| ≤ 1 := by
  have hcs := abs_integral_mul_le_one_of_bivariateGaussian (h.hasGaussianLaw_pair k 0)
    (h.integral_sq_eq_one k) (h.integral_sq_eq_one 0)
  rw [h.integral_mul_eq k 0, Nat.cast_zero, sub_zero, Int.natAbs_natCast] at hcs
  exact hcs

/-- Shifting a stationary centered Gaussian sequence by `s : ℕ` preserves the property with the
same autocovariance sequence `r`. -/
theorem shift (h : IsStationaryCenteredGaussianSeq X P r) (s : ℕ) :
    IsStationaryCenteredGaussianSeq (fun i ↦ X (s + i)) P r :=
  ⟨fun k idx ↦ h.hasGaussianLaw_fin (k := k) (fun t ↦ s + idx t),
    fun i ↦ h.integral_eq_zero (s + i),
    fun i ↦ h.integral_sq_eq_one (s + i),
    fun i j ↦ by
      rw [h.integral_mul_eq (s + i) (s + j)]
      congr 2; push_cast; ring⟩

/-- Composing a coordinate `X i` with `G ∈ L²(gaussianReal 0 1)` yields a function in `L²(P)`. -/
theorem memLp_two_comp (h : IsStationaryCenteredGaussianSeq X P r) {G : ℝ → ℝ}
    (hG : MemLp G 2 (gaussianReal 0 1)) (i : ℕ) : MemLp (fun ω ↦ G (X i ω)) 2 P :=
  (h.hasLaw_eval i).memLp_fun_comp hG

/-- Law-of-the-unconscious-statistician identity for `G (X i ω)` under `P`. -/
theorem integral_comp (h : IsStationaryCenteredGaussianSeq X P r) {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G (gaussianReal 0 1)) (i : ℕ) :
    ∫ ω, G (X i ω) ∂P = ∫ z, G z ∂gaussianReal 0 1 :=
  (h.hasLaw_eval i).integral_comp hG

/-- Every positive-degree probabilists' Hermite polynomial `H_m(X i)` has expectation `0`. -/
theorem integral_hermite_eq_zero (h : IsStationaryCenteredGaussianSeq X P r) {m : ℕ}
    (hm : 1 ≤ m) (i : ℕ) :
    ∫ ω, Polynomial.aeval (X i ω) (Polynomial.hermite m) ∂P = 0 := by
  have hcont : Continuous (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite m)) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      ((Polynomial.hermite m).map (algebraMap ℤ ℝ)).continuous
  rw [h.integral_comp hcont.aestronglyMeasurable i,
    ← PaperLib.Probability.LongRangeDependence.hermiteCoeff_zero,
    PaperLib.Probability.LongRangeDependence.hermiteCoeff_hermite, ite_eq_right (by omega)]

/-- Bivariate Mehler–Hermite covariance formula for coordinates of a stationary centered Gaussian
sequence: `∫ ω, H_m(X i ω) * H_q(X j ω) ∂P = if m = q then m! * r(|i - j|)^m else 0`. -/
theorem integral_hermite_mul_hermite (h : IsStationaryCenteredGaussianSeq X P r)
    (m q i j : ℕ) :
    ∫ ω, Polynomial.aeval (X i ω) (Polynomial.hermite m) *
        Polynomial.aeval (X j ω) (Polynomial.hermite q) ∂P =
      if m = q then (m.factorial : ℝ) * (r (Int.natAbs ((i : ℤ) - j))) ^ m else 0 := by
  rw [integral_hermite_mul_hermite_of_bivariateGaussian (h.hasGaussianLaw_pair i j)
    (h.integral_eq_zero i) (h.integral_eq_zero j) (h.integral_sq_eq_one i)
    (h.integral_sq_eq_one j) m q, h.integral_mul_eq i j]

end IsStationaryCenteredGaussianSeq

/-! ### 2. Long-Range Dependent Stationary Gaussian Sequences -/

/-- A sequence `X : ℕ → Ω → ℝ` on `(Ω, P)` is a **long-range dependent (LRD) stationary Gaussian
sequence** with autocovariance `r`, memory exponent `D ∈ (0, 1)`, and slowly varying modulation
`L` if `X` is a stationary centered unit-variance Gaussian sequence with autocovariance `r` and
`r` is an LRD covariance sequence with parameters `(D, L)`. -/
def IsLRDStationaryGaussianSeq {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ) : Prop :=
  IsStationaryCenteredGaussianSeq X P r ∧ IsLRDCovarianceSeq r D L

/-- Definitional expansion of `ProbabilityTheory.IsLRDStationaryGaussianSeq`. -/
theorem isLRDStationaryGaussianSeq_def {Ω : Type*} [MeasurableSpace Ω]
    (X : ℕ → Ω → ℝ) (P : Measure Ω) (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ) :
    IsLRDStationaryGaussianSeq X P r D L =
      (IsStationaryCenteredGaussianSeq X P r ∧ IsLRDCovarianceSeq r D L) := rfl

/-- Characterization of `ProbabilityTheory.IsLRDStationaryGaussianSeq`. -/
@[simp, grind =]
theorem isLRDStationaryGaussianSeq_iff {Ω : Type*} [MeasurableSpace Ω]
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ} :
    IsLRDStationaryGaussianSeq X P r D L ↔
      IsStationaryCenteredGaussianSeq X P r ∧ IsLRDCovarianceSeq r D L := Iff.rfl

namespace IsLRDStationaryGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
  {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- Extract the stationary centered Gaussian sequence property. -/
theorem stationary (h : IsLRDStationaryGaussianSeq X P r D L) :
    IsStationaryCenteredGaussianSeq X P r := h.1

/-- Extract the LRD covariance sequence property. -/
theorem lrd (h : IsLRDStationaryGaussianSeq X P r D L) : IsLRDCovarianceSeq r D L := h.2

/-- Shifting an LRD stationary Gaussian sequence by `s : ℕ` preserves the property. -/
theorem shift (h : IsLRDStationaryGaussianSeq X P r D L) (s : ℕ) :
    IsLRDStationaryGaussianSeq (fun i ↦ X (s + i)) P r D L :=
  ⟨h.stationary.shift s, h.lrd⟩

end IsLRDStationaryGaussianSeq

/-! ### 3. Canonical Fractional Gaussian Noise Realization and Witnesses -/

/-- The canonical law on `ℕ → ℝ` of stationary centered unit-variance fractional Gaussian noise
with Hurst exponent `H ∈ (0, 1]`, constructed via `gaussianProcessLaw` from
`isCovarianceKernel_fbmIncrementCorr`. -/
noncomputable def fbmIncrementLaw (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) : Measure (ℕ → ℝ) :=
  gaussianProcessLaw 0 (fun i j : ℕ ↦ fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)))
    (isCovarianceKernel_fbmIncrementCorr hH0 hH1)

/-- Definitional expansion of `ProbabilityTheory.fbmIncrementLaw`. -/
theorem fbmIncrementLaw_def (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) :
    fbmIncrementLaw H hH0 hH1 =
      gaussianProcessLaw 0 (fun i j : ℕ ↦ fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j)))
        (isCovarianceKernel_fbmIncrementCorr hH0 hH1) := rfl

/-- `fbmIncrementLaw H hH0 hH1` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureFbmIncrementLaw (H : ℝ) (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsProbabilityMeasure (fbmIncrementLaw H hH0 hH1) :=
  instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- The coordinate process `(i, ω) ↦ ω i` on `(ℕ → ℝ, fbmIncrementLaw H hH0 hH1)` is a stationary
centered unit-variance Gaussian sequence with autocovariance `fbmIncrementCorr H`. -/
theorem isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw {H : ℝ} (hH0 : 0 < H) (hH1 : H ≤ 1) :
    IsStationaryCenteredGaussianSeq (fun i (ω : ℕ → ℝ) ↦ ω i) (fbmIncrementLaw H hH0 hH1)
      (fbmIncrementCorr H) := by
  let K : ℕ → ℕ → ℝ := fun i j ↦ fbmIncrementCorr H (Int.natAbs ((i : ℤ) - j))
  have hK := isCovarianceKernel_fbmIncrementCorr hH0 hH1
  have hgp := isGaussianProcess_eval_gaussianProcessLaw (0 : ℕ → ℝ) K hK
  have hmean : ∀ i : ℕ, ∫ ω, ω i ∂fbmIncrementLaw H hH0 hH1 = 0 := fun i ↦
    integral_eval_gaussianProcessLaw 0 K hK i
  have hcov : ∀ i j : ℕ, ∫ ω, ω i * ω j ∂fbmIncrementLaw H hH0 hH1 = K i j := fun i j ↦ by
    have hc := covariance_eval_gaussianProcessLaw 0 K hK i j
    rw [covariance_eq_sub ((hgp.hasGaussianLaw_eval i).memLp_two)
      ((hgp.hasGaussianLaw_eval j).memLp_two), integral_eval_gaussianProcessLaw 0 K hK i,
      integral_eval_gaussianProcessLaw 0 K hK j, Pi.zero_apply, Pi.zero_apply, mul_zero,
      sub_zero] at hc
    exact hc
  refine ⟨fun k idx ↦ ?_, hmean, fun i ↦ ?_, hcov⟩
  · let I : Finset ℕ := Finset.univ.image idx
    let L : (I → ℝ) →L[ℝ] (Fin k → ℝ) :=
      ContinuousLinearMap.pi fun t : Fin k ↦
        ContinuousLinearMap.proj ⟨idx t, Finset.mem_image_of_mem idx (Finset.mem_univ t)⟩
    have hcomp : (L ∘ fun (ω : ℕ → ℝ) ↦ I.restrict ω) = fun ω t ↦ ω (idx t) := by
      ext ω t; rfl
    exact hcomp ▸ (hgp.hasGaussianLaw I).map L
  · simpa only [sq, K, sub_self, Int.natAbs_zero, fbmIncrementCorr_zero hH0.ne'] using hcov i i

/-- For Hurst exponent `1 / 2 < H < 1`, the coordinate process under `fbmIncrementLaw` is an LRD
stationary Gaussian sequence with memory exponent `2 - 2 * H` and constant slowly varying factor
`H * (2 * H - 1)`. -/
theorem isLRDStationaryGaussianSeq_eval_fbmIncrementLaw {H : ℝ} (hH_half : 1 / 2 < H)
    (hH_lt : H < 1) :
    IsLRDStationaryGaussianSeq (fun i (ω : ℕ → ℝ) ↦ ω i)
      (fbmIncrementLaw H (by linarith) hH_lt.le)
      (fbmIncrementCorr H) (2 - 2 * H) (fun _ ↦ H * (2 * H - 1)) :=
  ⟨isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw (by linarith) hH_lt.le,
    isLRDCovarianceSeq_fbmIncrementCorr hH_half hH_lt⟩

/-- Positive `[Nontrivial]` non-vacuity witness for `IsLRDStationaryGaussianSeq`, realized by
canonical fractional Gaussian noise at `H = 3 / 4`. -/
theorem exists_isLRDStationaryGaussianSeq :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (P : Measure Ω)
      (r : ℕ → ℝ) (D : ℝ) (L : ℝ → ℝ), IsLRDStationaryGaussianSeq X P r D L :=
  ⟨ℕ → ℝ, inferInstance, inferInstance, fun i ω ↦ ω i,
    fbmIncrementLaw (3 / 4) (by norm_num) (by norm_num), fbmIncrementCorr (3 / 4),
    2 - 2 * (3 / 4), fun _ ↦ (3 / 4) * (2 * (3 / 4) - 1),
    isLRDStationaryGaussianSeq_eval_fbmIncrementLaw (by norm_num) (by norm_num)⟩

/-- Negative `[Nontrivial]` non-tautology witness for `IsStationaryCenteredGaussianSeq`: the
identically zero sequence on `(ℝ, gaussianReal 0 1)` fails unit variance. -/
theorem exists_not_isStationaryCenteredGaussianSeq :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (_ : MeasurableSpace Ω) (X : ℕ → Ω → ℝ) (P : Measure Ω)
      (r : ℕ → ℝ), ¬ IsStationaryCenteredGaussianSeq X P r := by
  refine ⟨ℝ, inferInstance, inferInstance, fun _ _ ↦ 0, gaussianReal 0 1, fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := h.integral_sq_eq_one 0
  simp at h1

/-! ### 4. Hermite Partial-Sum Variance, Scale, and LRD Asymptotics -/

/-- The theoretical variance `m! * ∑_{i, j < n} r(|i - j|)^m` of the `n`-term degree-`m` Hermite
partial sum `∑_{i < n} H_m(X_i)` for a stationary sequence with autocovariance `r`. -/
def hermitePartialSumVar (r : ℕ → ℝ) (m n : ℕ) : ℝ :=
  (m.factorial : ℝ) *
    ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (r (Int.natAbs ((i : ℤ) - j))) ^ m

/-- Definitional expansion of `ProbabilityTheory.hermitePartialSumVar`. -/
theorem hermitePartialSumVar_def (r : ℕ → ℝ) (m : ℕ) :
    hermitePartialSumVar r m = fun n : ℕ ↦
      (m.factorial : ℝ) *
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (r (Int.natAbs ((i : ℤ) - j))) ^ m := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.hermitePartialSumVar`. -/
@[simp, grind =]
theorem hermitePartialSumVar_apply (r : ℕ → ℝ) (m n : ℕ) :
    hermitePartialSumVar r m n =
      (m.factorial : ℝ) *
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (r (Int.natAbs ((i : ℤ) - j))) ^ m := rfl

/-- At `n = 0`, `hermitePartialSumVar r m 0 = 0`. -/
theorem hermitePartialSumVar_zero (r : ℕ → ℝ) (m : ℕ) : hermitePartialSumVar r m 0 = 0 := by
  simp [hermitePartialSumVar_apply]

/-- The standard-deviation normalization `√(hermitePartialSumVar r m n)` for degree-`m` Hermite
partial sums. -/
noncomputable def hermitePartialSumScale (r : ℕ → ℝ) (m n : ℕ) : ℝ :=
  Real.sqrt (hermitePartialSumVar r m n)

/-- Definitional expansion of `ProbabilityTheory.hermitePartialSumScale`. -/
theorem hermitePartialSumScale_def (r : ℕ → ℝ) (m : ℕ) :
    hermitePartialSumScale r m = fun n : ℕ ↦ Real.sqrt (hermitePartialSumVar r m n) := rfl

/-- Pointwise evaluation formula for `ProbabilityTheory.hermitePartialSumScale`. -/
@[simp, grind =]
theorem hermitePartialSumScale_apply (r : ℕ → ℝ) (m n : ℕ) :
    hermitePartialSumScale r m n = Real.sqrt (hermitePartialSumVar r m n) := rfl

/-- `hermitePartialSumScale r m n` is always nonnegative. -/
theorem hermitePartialSumScale_nonneg (r : ℕ → ℝ) (m n : ℕ) :
    0 ≤ hermitePartialSumScale r m n :=
  Real.sqrt_nonneg _

/-- Whenever `0 ≤ hermitePartialSumVar r m n`, `(hermitePartialSumScale r m n) ^ 2` recovers
`hermitePartialSumVar r m n`. -/
theorem hermitePartialSumScale_sq {r : ℕ → ℝ} {m n : ℕ} (h : 0 ≤ hermitePartialSumVar r m n) :
    (hermitePartialSumScale r m n) ^ 2 = hermitePartialSumVar r m n :=
  Real.sq_sqrt h

namespace IsStationaryCenteredGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}

private lemma memLp_two_hermite (h : IsStationaryCenteredGaussianSeq X P r) (m i : ℕ) :
    MemLp (fun ω ↦ Polynomial.aeval (X i ω) (Polynomial.hermite m)) 2 P := by
  have hmem : MemLp (fun z : ℝ ↦ Polynomial.aeval z (Polynomial.hermite m)) 2 (gaussianReal 0 1) :=
    match m with
    | 0 => by simpa using (memLp_const (1 : ℝ) : MemLp (fun _ : ℝ ↦ (1 : ℝ)) 2 (gaussianReal 0 1))
    | k + 1 => (hasFunctionHermiteRank_hermite (Nat.succ_pos k)).memLp
  exact h.memLp_two_comp hmem i

/-- Exact second moment of the degree-`m` Hermite partial sum:
`∫ ω, (∑ i < n, H_m(X i ω)) ^ 2 ∂P = hermitePartialSumVar r m n`. -/
theorem integral_sum_hermite_sq (h : IsStationaryCenteredGaussianSeq X P r) (m n : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range n, Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 2 ∂P =
      hermitePartialSumVar r m n := by
  have hint : ∀ i j : ℕ, Integrable (fun ω ↦
      Polynomial.aeval (X i ω) (Polynomial.hermite m) *
        Polynomial.aeval (X j ω) (Polynomial.hermite m)) P := fun i j ↦
    (h.memLp_two_hermite m i).integrable_mul (h.memLp_two_hermite m j)
  have hexp : ∀ ω, (∑ i ∈ Finset.range n, Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 2 =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
        Polynomial.aeval (X i ω) (Polynomial.hermite m) *
          Polynomial.aeval (X j ω) (Polynomial.hermite m) := fun ω ↦ by
    rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum ..
  simp_rw [hexp]
  rw [integral_finsetSum (Finset.range n) fun i _ ↦
    integrable_finsetSum (Finset.range n) fun j _ ↦ hint i j]
  simp_rw [integral_finsetSum (Finset.range n) fun j _ ↦ hint _ j,
    h.integral_hermite_mul_hermite m m]
  simp only [↓reduceIte, ← Finset.mul_sum, hermitePartialSumVar_apply]

/-- Shifted-block second moment of degree-`m` Hermite partial sums:
`∫ ω, (∑ i < l, H_m(X (s + i) ω)) ^ 2 ∂P = hermitePartialSumVar r m l`. -/
theorem integral_sum_hermite_shift_sq (h : IsStationaryCenteredGaussianSeq X P r)
    (m s l : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range l, Polynomial.aeval (X (s + i) ω) (Polynomial.hermite m)) ^ 2 ∂P =
      hermitePartialSumVar r m l :=
  (h.shift s).integral_sum_hermite_sq m l

/-- For the autocovariance `r` of a stationary centered Gaussian sequence,
`hermitePartialSumVar r m n` is always nonnegative. -/
theorem hermitePartialSumVar_nonneg (h : IsStationaryCenteredGaussianSeq X P r) (m n : ℕ) :
    0 ≤ hermitePartialSumVar r m n := by
  rw [← h.integral_sum_hermite_sq m n]
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Fourth-moment bound for degree-`m` Hermite partial sums of a stationary centered Gaussian
sequence. -/
theorem integral_sum_hermite_pow_four_le (h : IsStationaryCenteredGaussianSeq X P r) (m l : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range l, Polynomial.aeval (X i ω) (Polynomial.hermite m)) ^ 4 ∂P ≤
      hermiteFourMomentConst m *
        (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |r (Int.natAbs ((i : ℤ) - j))| ^ m) ^ 2 := by
  simpa only [h.integral_mul_eq] using
    ProbabilityTheory.integral_sum_hermite_pow_four_le (fun a b c d ↦ h.hasGaussianLaw_quad a b c d)
      h.integral_eq_zero h.integral_sq_eq_one m l

/-- Shifted-block fourth-moment bound for degree-`m` Hermite partial sums of a stationary centered
Gaussian sequence. -/
theorem integral_sum_hermite_shift_pow_four_le (h : IsStationaryCenteredGaussianSeq X P r)
    (m s l : ℕ) :
    ∫ ω, (∑ i ∈ Finset.range l, Polynomial.aeval (X (s + i) ω) (Polynomial.hermite m)) ^ 4 ∂P ≤
      hermiteFourMomentConst m *
        (∑ i ∈ Finset.range l, ∑ j ∈ Finset.range l, |r (Int.natAbs ((i : ℤ) - j))| ^ m) ^ 2 :=
  (h.shift s).integral_sum_hermite_pow_four_le m l

end IsStationaryCenteredGaussianSeq

namespace IsLRDCovarianceSeq

variable {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- **LRD Hermite partial-sum variance asymptotics**: for `m * D < 1`,
`hermitePartialSumVar r m n / (n^(2 - m D) * L(n)^m) → 2 * m! / ((1 - m D) * (2 - m D))`. -/
theorem tendsto_hermitePartialSumVar_div (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    Tendsto (fun n : ℕ ↦
      hermitePartialSumVar r m n / ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m))
      atTop (𝓝 (2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)))) := by
  have hlim := (h.tendsto_sum_toeplitz_pow_div hmD).const_mul (m.factorial : ℝ)
  rw [show (m.factorial : ℝ) * (2 / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))) =
      2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) by ring] at hlim
  exact hlim.congr fun n ↦ by rw [hermitePartialSumVar_apply, mul_div_assoc]

/-- Under `m * D < 1`, the Hermite partial-sum variance `hermitePartialSumVar r m n` is eventually
strictly positive. -/
theorem eventually_hermitePartialSumVar_pos (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < hermitePartialSumVar r m n := by
  have hc_pos : 0 < 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)) :=
    div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith))
  filter_upwards [eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (h.isSlowlyVarying_pow m).eventually_pos,
    (h.tendsto_hermitePartialSumVar_div hmD).eventually (lt_mem_nhds hc_pos)] with n hn hLn hrat
  exact (div_pos_iff_of_pos_right
    (mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) hLn)).mp hrat

/-- Under `m * D < 1`, the Hermite partial-sum scale `hermitePartialSumScale r m n` is eventually
strictly positive. -/
theorem eventually_hermitePartialSumScale_pos (h : IsLRDCovarianceSeq r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    ∀ᶠ n : ℕ in atTop, 0 < hermitePartialSumScale r m n :=
  (h.eventually_hermitePartialSumVar_pos hmD).mono fun _ hn ↦ Real.sqrt_pos.mpr hn

end IsLRDCovarianceSeq

namespace IsLRDStationaryGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω}
  {r : ℕ → ℝ} {D : ℝ} {L : ℝ → ℝ}

/-- Squared Hermite partial-sum scale asymptotics for an LRD stationary Gaussian sequence. -/
theorem tendsto_hermitePartialSumScale_sq_div (h : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ}
    (hmD : (m : ℝ) * D < 1) :
    Tendsto (fun n : ℕ ↦
      (hermitePartialSumScale r m n) ^ 2 / ((n : ℝ) ^ (2 - (m : ℝ) * D) * L n ^ m))
      atTop (𝓝 (2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D)))) :=
  (h.lrd.tendsto_hermitePartialSumVar_div hmD).congr fun n ↦ by
    rw [hermitePartialSumScale_sq (h.stationary.hermitePartialSumVar_nonneg m n)]

/-- **Polynomial sandwich bounds for `hermitePartialSumScale`**: for an LRD stationary Gaussian
sequence with `m * D < 1` and any `δ > 0`, there exist `c₁, c₂ > 0` such that eventually
`c₁ * k^(1 - m * D / 2 - δ) ≤ hermitePartialSumScale r m k ≤ c₂ * k^(1 - m * D / 2 + δ)`. -/
theorem exists_hermitePartialSumScale_rpow_sandwich (h : IsLRDStationaryGaussianSeq X P r D L)
    {m : ℕ} (hmD : (m : ℝ) * D < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
      c₁ * (k : ℝ) ^ (1 - (m : ℝ) * D / 2 - δ) ≤ hermitePartialSumScale r m k ∧
      hermitePartialSumScale r m k ≤ c₂ * (k : ℝ) ^ (1 - (m : ℝ) * D / 2 + δ) := by
  let c_v : ℝ := 2 * (m.factorial : ℝ) / ((1 - (m : ℝ) * D) * (2 - (m : ℝ) * D))
  have hc_v : 0 < c_v :=
    div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith))
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (h.lrd.eventually_hermitePartialSumVar_pos hmD)
  let v : ℕ → ℝ := fun k ↦ if k < K₀ then 1 else hermitePartialSumVar r m k
  have hv_pos : ∀ k : ℕ, 1 ≤ k → 0 < v k := fun k _ ↦ by
    dsimp only [v]; split_ifs with hk
    · exact zero_lt_one
    · exact hK₀ k (not_lt.mp hk)
  have hv_lim : Tendsto (fun k : ℕ ↦ v k / ((k : ℝ) ^ (2 - (m : ℝ) * D) * L k ^ m))
      atTop (𝓝 c_v) :=
    (h.lrd.tendsto_hermitePartialSumVar_div hmD).congr'
      (eventually_atTop.mpr ⟨K₀, fun k hk ↦ by dsimp only [v]; rw [ite_eq_right (not_lt.mpr hk)]⟩)
  obtain ⟨a₁, ha₁, a₂, ha₂, hsand⟩ :=
    h.lrd.exists_rpow_sandwich_of_tendsto hv_pos hc_v hv_lim (mul_pos two_pos hδ)
  refine ⟨Real.sqrt a₁, Real.sqrt_pos.mpr ha₁, Real.sqrt a₂, Real.sqrt_pos.mpr ha₂, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 K₀)] with k hk
  have hk1 : 1 ≤ k := (le_max_left 1 K₀).trans hk
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
  have ⟨hlo, hhi⟩ := hsand k hk1
  simp only [v, ite_eq_right (not_lt.mpr ((le_max_right 1 K₀).trans hk))] at hlo hhi
  have hpow : ∀ s : ℝ, Real.sqrt ((k : ℝ) ^ (2 - (m : ℝ) * D + 2 * s)) =
      (k : ℝ) ^ (1 - (m : ℝ) * D / 2 + s) := fun s ↦ by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hk_pos.le]; congr 1; ring
  have hpow_lo : Real.sqrt ((k : ℝ) ^ (2 - (m : ℝ) * D - 2 * δ)) =
      (k : ℝ) ^ (1 - (m : ℝ) * D / 2 - δ) := by
    simpa [sub_eq_add_neg] using hpow (-δ)
  exact ⟨by rw [← hpow_lo, ← Real.sqrt_mul ha₁.le]; exact Real.sqrt_le_sqrt hlo,
    (Real.sqrt_le_sqrt hhi).trans_eq (by rw [Real.sqrt_mul ha₂.le, hpow δ])⟩

/-- **Block variance ratio decay for `hermitePartialSumVar`**: under `1 ≤ m`, `m * D < 1`,
`l n → ∞`, `0 < ε < 1`, and `l n = O(n^(1 - ε))`, there exist `lam > 0` and `C > 0` such that
eventually `((l n : ℝ) / n) ^ 2 * (hermitePartialSumVar r m n / hermitePartialSumVar r m (l n)) ≤
C * (l n) ^ (-lam)`. -/
theorem exists_hermitePartialSumVar_block_ratio_le_rpow
    (h : IsLRDStationaryGaussianSeq X P r D L) {m : ℕ} (hm : 1 ≤ m) (hmD : (m : ℝ) * D < 1)
    {l : ℕ → ℕ} (hl_top : Tendsto l atTop atTop) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hl_O : (fun n : ℕ ↦ (l n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - ε))) :
    ∃ lam > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ n in atTop,
      ((l n : ℝ) / n) ^ 2 * (hermitePartialSumVar r m n / hermitePartialSumVar r m (l n)) ≤
        C * (l n : ℝ) ^ (-lam) :=
  h.lrd.exists_block_variance_ratio_le_rpow hm hl_top hε0 hε1 hl_O
    (div_pos (mul_pos two_pos (Nat.cast_pos.mpr m.factorial_pos))
      (mul_pos (sub_pos.mpr hmD) (by linarith)))
    (h.lrd.tendsto_hermitePartialSumVar_div hmD)

end IsLRDStationaryGaussianSeq

/-! ### 5. Rank-2 Non-Gaussianity (Positive Third Moment / Skewness) -/

namespace IsStationaryCenteredGaussianSeq

variable {Ω : Type*} [MeasurableSpace Ω] {X : ℕ → Ω → ℝ} {P : Measure Ω} {r : ℕ → ℝ}

private lemma holderTriple_double (q : ℝ≥0∞) (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    ENNReal.HolderTriple (q * 2) (q * 2) q :=
  ⟨by rw [ENNReal.mul_inv (Or.inl hq0) (Or.inl hqt), ← two_mul, mul_comm (2 : ℝ≥0∞), mul_assoc,
        ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]⟩

/-- **Positive third moment of degree-2 Hermite partial sums**: if a stationary centered Gaussian
sequence has strictly positive autocovariances `r k > 0` for all `k : ℕ`, then for every `n ≥ 1`,
`∫ ω, (∑ i < n, H_2(X i ω)) ^ 3 ∂P > 0`. -/
theorem integral_sum_hermite_two_cube_pos (h : IsStationaryCenteredGaussianSeq X P r)
    (hr_pos : ∀ k : ℕ, 0 < r k) {n : ℕ} (hn : 1 ≤ n) :
    0 < ∫ ω, (∑ i ∈ Finset.range n, Polynomial.aeval (X i ω) (Polynomial.hermite 2)) ^ 3 ∂P := by
  have := h.isProbabilityMeasure
  have hint3 : ∀ a b c : ℕ, Integrable (fun ω ↦
      Polynomial.aeval (X a ω) (Polynomial.hermite 2) *
        Polynomial.aeval (X b ω) (Polynomial.hermite 2) *
        Polynomial.aeval (X c ω) (Polynomial.hermite 2)) P := fun a b c ↦ by
    have hmem : ∀ i : ℕ,
        MemLp (fun ω ↦ Polynomial.aeval (X i ω) (Polynomial.hermite 2)) (2 * 2) P := fun i ↦ by
      have hX8 : MemLp (X i) (4 * 2) P :=
        (h.hasGaussianLaw_eval i).memLp (ENNReal.mul_ne_top (by simp) (by simp))
      have := holderTriple_double 4 (by simp) (by simp)
      have hX2 : MemLp (fun ω ↦ (X i ω) ^ 2) (2 * 2) P := by
        rw [show (2 * 2 : ℝ≥0∞) = 4 by norm_num]
        exact (hX8.mul (r := 4) hX8).ae_eq (Filter.Eventually.of_forall fun ω ↦ (sq (X i ω)).symm)
      exact (hX2.sub (memLp_const (1 : ℝ))).ae_eq
        (Filter.Eventually.of_forall fun ω ↦ by simp [Polynomial.hermite_succ]; ring)
    have := holderTriple_double 2 (by simp) (by simp)
    exact ((hmem a).mul (r := 2) (hmem b)).integrable_mul (h.memLp_two_hermite 2 c)
  simp_rw [pow_three, Finset.sum_mul, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum (Finset.range n) fun a _ ↦
    integrable_finsetSum (Finset.range n) fun b _ ↦
      integrable_finsetSum (Finset.range n) fun c _ ↦ hint3 a b c]
  have hne : (Finset.range n).Nonempty := ⟨0, Finset.mem_range.mpr hn⟩
  refine Finset.sum_pos (fun a _ ↦ ?_) hne
  rw [integral_finsetSum (Finset.range n) fun b _ ↦
    integrable_finsetSum (Finset.range n) fun c _ ↦ hint3 a b c]
  refine Finset.sum_pos (fun b _ ↦ ?_) hne
  rw [integral_finsetSum (Finset.range n) fun c _ ↦ hint3 a b c]
  refine Finset.sum_pos (fun c _ ↦ ?_) hne
  have ht := integral_hermite_two_mul_three (h.hasGaussianLaw_triple a b c)
    (fun t ↦ by fin_cases t <;> exact h.integral_eq_zero _)
    (fun t ↦ by fin_cases t <;> exact h.integral_sq_eq_one _)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, h.integral_mul_eq] at ht
  rw [ht]
  exact mul_pos (mul_pos (mul_pos (by norm_num) (hr_pos _)) (hr_pos _)) (hr_pos _)

/-- **Rank-2 non-Gaussianity**: under strictly positive autocovariances `r k > 0`, no nonempty
partial sum `∑ i < n, H_2(X i)` (`1 ≤ n`) has a Gaussian law, because it is centered yet has
strictly positive third moment while every centered Gaussian variable has zero third moment by
negation symmetry. -/
theorem not_hasGaussianLaw_sum_hermite_two (h : IsStationaryCenteredGaussianSeq X P r)
    (hr_pos : ∀ k : ℕ, 0 < r k) {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasGaussianLaw
      (fun ω ↦ ∑ i ∈ Finset.range n, Polynomial.aeval (X i ω) (Polynomial.hermite 2)) P := by
  have := h.isProbabilityMeasure
  intro hG
  set S : Ω → ℝ := fun ω ↦ ∑ i ∈ Finset.range n, Polynomial.aeval (X i ω) (Polynomial.hermite 2)
  have hS0 : ∫ ω, S ω ∂P = 0 := by
    dsimp only [S]
    rw [integral_finsetSum (Finset.range n) fun i _ ↦
      (h.memLp_two_hermite 2 i).integrable one_le_two]
    exact Finset.sum_eq_zero fun i _ ↦ h.integral_hermite_eq_zero (by omega) i
  have hmean_map : ∫ x : ℝ, x ∂(P.map S) = 0 := by
    rw [integral_map hG.aemeasurable (f := fun x : ℝ ↦ x) aestronglyMeasurable_id, hS0]
  have hodd : Function.Odd (fun x : ℝ ↦ x ^ 3) := fun x ↦ by ring
  have hcube0 : ∫ ω, (S ω) ^ 3 ∂P = 0 := by
    have := hG.isGaussian_map
    have hsym := IsGaussian.integral_comp_sub_eq_zero_of_odd (P.map S) hodd
    simp only [id_eq, hmean_map, sub_zero] at hsym
    rwa [integral_map hG.aemeasurable (continuous_pow 3).aestronglyMeasurable] at hsym
  exact (h.integral_sum_hermite_two_cube_pos hr_pos hn).ne' hcube0

end IsStationaryCenteredGaussianSeq

/-- Concrete canonical witness of rank-2 non-Gaussianity: for every Hurst exponent
`1 / 2 < H < 1` and `n ≥ 1`, the partial sum `∑ i < n, H_2(ω i)` under `fbmIncrementLaw` does not
have a Gaussian law. -/
theorem not_hasGaussianLaw_sum_hermite_two_fbmIncrementLaw {H : ℝ} (hH_half : 1 / 2 < H)
    (hH_lt : H < 1) {n : ℕ} (hn : 1 ≤ n) :
    ¬ HasGaussianLaw
      (fun ω : ℕ → ℝ ↦ ∑ i ∈ Finset.range n, Polynomial.aeval (ω i) (Polynomial.hermite 2))
      (fbmIncrementLaw H (by linarith) hH_lt.le) :=
  (isStationaryCenteredGaussianSeq_eval_fbmIncrementLaw (by linarith)
    hH_lt.le).not_hasGaussianLaw_sum_hermite_two (fbmIncrementCorr_pos hH_half) hn

end ProbabilityTheory
