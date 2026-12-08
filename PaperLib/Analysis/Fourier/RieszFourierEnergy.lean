module

public import PaperLib.MeasureTheory.Geometric.RieszEnergy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Riesz s-Energy, Mattila Fourier Identity, and Gradient Moment Bound on ℝ²

Under standard Lean axioms, this module develops properties of the Riesz $s$-energy `rieszEnergy`
of a Borel measure, the measure Fourier transform `measureFourierTransform` and weighted Fourier
transform `weightedFourierTransform`, a planar Gaussian Plancherel identity on
`EuclideanSpace ℝ (Fin 2)`, Mattila's Fourier representation of the Riesz $s$-energy for
`0 < s < 2`, and a sharp coordinate gradient Fourier moment bound for compactly supported
finite-energy measures on `ℝ²`.

## Main declarations

* `MeasureTheory.rieszEnergy_dirac_eq_top`, `MeasureTheory.rieszEnergy_lt_top_of_ball_bound`:
  divergence of Dirac point masses and finiteness under Frostman ball-growth bounds.
* `MeasureTheory.measureFourierTransform`, `MeasureTheory.weightedFourierTransform`,
  `MeasureTheory.partialFourierTransform`: Fourier transforms of finite and weighted measures.
* `MeasureTheory.integral_norm_sq_weightedFourierTransform_gaussian`,
  `MeasureTheory.integral_norm_sq_measureFourierTransform_gaussian`,
  `MeasureTheory.integral_norm_sq_sub_measureFourierTransform_gaussian`: planar Gaussian Plancherel
  identities.
* `MeasureTheory.planarRieszFourierConst`, `MeasureTheory.rieszEnergy_eq_fourier_integral`,
  `MeasureTheory.integral_rpow_mul_norm_sq_measureFourierTransform`: Mattila's Fourier energy
  identity on `EuclideanSpace ℝ (Fin 2)` for `0 < s < 2`.
* `MeasureTheory.integral_rpow_mul_sum_norm_sq_partialFourierTransform_le`: sharp gradient Fourier
  moment bound `4 * π ^ 2 * planarRieszFourierConst s * D ^ 2 * (rieszEnergy s μ).toReal`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace MeasureTheory

/-! ### 1. Riesz s-Energy on Pseudo-Extended Metric Spaces -/

section RieszEnergy

private lemma ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {s : ℝ} (hs : s ≤ 0) (hab : a ≤ b) :
    b ^ s ≤ a ^ s := by
  have hb : b ^ s = (b ^ (-s))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  have ha : a ^ s = (a ^ (-s))⁻¹ := by rw [← ENNReal.rpow_neg, neg_neg]
  rw [hb, ha, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hs)

private lemma ennreal_ofReal_mul_rpow_eq {r : ℝ} (hr : 0 < r) (d : ℝ≥0∞) (t : ℝ) :
    (ENNReal.ofReal r * d) ^ t = (ENNReal.ofReal r) ^ t * d ^ t := by
  rcases eq_or_ne d ⊤ with rfl | hdtop
  · rw [ENNReal.mul_top (ENNReal.ofReal_pos.mpr hr).ne']
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · simp [ENNReal.top_rpow_of_neg ht]
    · simp
    · rw [ENNReal.top_rpow_of_pos ht, ENNReal.mul_top
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne']
  · exact ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top hdtop t

/-- The Riesz $s$-energy of the zero measure is zero. -/
theorem rieszEnergy_zero {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X] (s : ℝ) :
    rieszEnergy s (0 : Measure X) = 0 :=
  rieszEnergy_zero_measure s

/-- Monotonicity of `rieszEnergy` in the measure. -/
theorem rieszEnergy_mono {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    (s : ℝ) {μ ν : Measure X} (hμν : μ ≤ ν) : rieszEnergy s μ ≤ rieszEnergy s ν :=
  rieszEnergy_mono_measure hμν

/-- Scaling of `rieszEnergy` under a similarity pushforward on `edist`. -/
theorem rieszEnergy_map_similarity_edist {X Y : Type*}
    [PseudoEMetricSpace X] [MeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) [SFinite μ] {S : X → Y} (hS : Measurable S) {r : ℝ} (hr : 0 < r)
    (hsim : ∀ x y, edist (S x) (S y) = ENNReal.ofReal r * edist x y) (s : ℝ) :
    rieszEnergy s (μ.map S) = ENNReal.ofReal (r ^ (-s)) * rieszEnergy s μ := by
  rw [rieszEnergy_eq_lintegral_lintegral, rieszEnergy_eq_lintegral_lintegral]
  have hpow : ENNReal.ofReal (r ^ (-s)) = (ENNReal.ofReal r) ^ (-s) :=
    (ENNReal.ofReal_rpow_of_pos hr).symm
  have hmeas_xy : Measurable (fun p : Y × Y ↦ (edist p.1 p.2) ^ (-s)) :=
    (continuous_edist (α := Y)).measurable.pow_const (-s)
  have hinner_map (x : Y) : (∫⁻ y, (edist x y) ^ (-s) ∂μ.map S) =
      ∫⁻ y, (edist x (S y)) ^ (-s) ∂μ :=
    lintegral_map (hmeas_xy.comp ((measurable_const (a := x)).prodMk measurable_id)) hS
  simp_rw [hinner_map]
  have houter : Measurable (fun x : Y ↦ ∫⁻ y : X, (edist x (S y)) ^ (-s) ∂μ) :=
    Measurable.lintegral_prod_right'
      (hmeas_xy.comp (measurable_fst.prodMk (hS.comp measurable_snd)))
  rw [lintegral_map houter hS,
    show (fun x : X ↦ ∫⁻ y, (edist (S x) (S y)) ^ (-s) ∂μ) =
      fun x : X ↦ ENNReal.ofReal (r ^ (-s)) * ∫⁻ y, (edist x y) ^ (-s) ∂μ by
      ext x; rw [show (fun y : X ↦ (edist (S x) (S y)) ^ (-s)) =
        fun y : X ↦ ENNReal.ofReal (r ^ (-s)) * (edist x y) ^ (-s) by
        ext y; rw [hsim x y, ennreal_ofReal_mul_rpow_eq hr, ← hpow],
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Scaling of `rieszEnergy` under a similarity pushforward on a `PseudoMetricSpace`. -/
theorem rieszEnergy_map_similarity {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) [SFinite μ] {S : X → Y} (hS : Measurable S) {r : ℝ} (hr : 0 < r)
    (hsim : ∀ x y, dist (S x) (S y) = r * dist x y) (s : ℝ) :
    rieszEnergy s (μ.map S) = ENNReal.ofReal (r ^ (-s)) * rieszEnergy s μ :=
  rieszEnergy_map_similarity_edist μ hS hr (fun x y ↦ by
    rw [edist_dist, edist_dist, hsim x y, ENNReal.ofReal_mul hr.le]) s

/-- Upper bound on `rieszEnergy` under an expansive map `c * dist x y ≤ dist (S x) (S y)`. -/
theorem rieszEnergy_map_le_of_le_dist {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    (μ : Measure X) {S : X → Y} (hS : AEMeasurable S μ) {c : ℝ} (hc : 0 < c)
    (hexp : ∀ x y, c * dist x y ≤ dist (S x) (S y)) {s : ℝ} (hs : 0 ≤ s) :
    rieszEnergy s (μ.map S) ≤ ENNReal.ofReal (c ^ (-s)) * rieszEnergy s μ := by
  rw [rieszEnergy_eq_lintegral_lintegral, rieszEnergy_eq_lintegral_lintegral]
  have hpow : ENNReal.ofReal (c ^ (-s)) = (ENNReal.ofReal c) ^ (-s) :=
    (ENNReal.ofReal_rpow_of_pos hc).symm
  calc ∫⁻ x, ∫⁻ y, (edist x y) ^ (-s) ∂(μ.map S) ∂(μ.map S)
      ≤ ∫⁻ x, ∫⁻ y, (edist (S x) y) ^ (-s) ∂(μ.map S) ∂μ := lintegral_map_le _ hS
    _ ≤ ∫⁻ x, ∫⁻ y, (edist (S x) (S y)) ^ (-s) ∂μ ∂μ := lintegral_mono fun _ ↦ lintegral_map_le _ hS
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (c ^ (-s)) * (edist x y) ^ (-s) ∂μ ∂μ :=
        lintegral_mono fun x ↦ lintegral_mono fun y ↦ by
          rw [hpow, ← ennreal_ofReal_mul_rpow_eq hc]
          exact ennreal_rpow_le_rpow_of_nonpos (neg_nonpos.mpr hs) (by
            rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul hc.le]
            exact ENNReal.ofReal_le_ofReal (hexp x y))
    _ = ENNReal.ofReal (c ^ (-s)) * ∫⁻ x, ∫⁻ y, (edist x y) ^ (-s) ∂μ ∂μ := by
        simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Any nonzero measure on a `PseudoMetricSpace` has strictly positive Riesz $s$-energy for
`0 ≤ s`. -/
theorem rieszEnergy_pos {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {s : ℝ} (hs : 0 ≤ s) {μ : Measure X} (hμ : μ Set.univ ≠ 0) :
    0 < rieszEnergy s μ := by
  obtain ⟨x₀, -⟩ : (Set.univ : Set X).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty] at h; exact hμ (by simp [h])
  have huniv : (Set.univ : Set X) = ⋃ n : ℕ, Metric.closedBall x₀ ((n : ℝ) + 1) := by
    ext x; simp only [Set.mem_univ, Set.mem_iUnion, Metric.mem_closedBall, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt (dist x x₀); exact ⟨n, hn.le.trans (by linarith)⟩
  obtain ⟨n, hn⟩ : ∃ n : ℕ, 0 < μ (Metric.closedBall x₀ ((n : ℝ) + 1)) := by
    by_contra h; push Not at h
    have hz := measure_iUnion_null fun n ↦ le_antisymm (h n) bot_le
    rw [← huniv] at hz; exact hμ hz
  let R : ℝ := (n : ℝ) + 1; let B : Set X := Metric.closedBall x₀ R
  let c : ℝ≥0∞ := ENNReal.ofReal ((2 * R) ^ (-s))
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (rpow_pos_of_pos (by positivity) (-s))
  have hle : ∀ x ∈ B, ∀ y ∈ B, c ≤ (edist x y) ^ (-s) := fun x hx y hy ↦ by
    have hx' := Metric.mem_closedBall.mp hx; have hy' := Metric.mem_closedBall.mp hy
    rw [show c = (ENNReal.ofReal (2 * R)) ^ (-s) from
      (ENNReal.ofReal_rpow_of_pos (by positivity)).symm]
    exact ennreal_rpow_le_rpow_of_nonpos (neg_nonpos.mpr hs) (by
      rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (by linarith [dist_triangle_right x y x₀]))
  have hinner (x : X) (hx : x ∈ B) : c * μ B ≤ ∫⁻ y, (edist x y) ^ (-s) ∂μ :=
    ((by rw [setLIntegral_const, mul_comm] : c * μ B = ∫⁻ _ in B, c ∂μ).trans_le
      (setLIntegral_mono_ae' measurableSet_closedBall (ae_of_all _ fun y hy ↦
        hle x hx y hy))).trans (setLIntegral_le_lintegral _ _)
  have houter : c * μ B * μ B ≤ rieszEnergy s μ := by
    rw [rieszEnergy_eq_lintegral_lintegral]
    exact ((by rw [setLIntegral_const, mul_comm] : c * μ B * μ B = ∫⁻ _ in B, (c * μ B) ∂μ).trans_le
      (lintegral_mono_ae ((ae_restrict_mem measurableSet_closedBall).mono hinner))).trans
      (setLIntegral_le_lintegral _ _)
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.mul_pos hc.ne' hn.ne').ne' hn.ne') houter

/-- A Dirac point mass has infinite Riesz $s$-energy whenever `0 < s`. -/
theorem rieszEnergy_dirac_eq_top {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [MeasurableSingletonClass X] {s : ℝ} (hs : 0 < s) (x : X) :
    rieszEnergy s (Measure.dirac x) = ⊤ := by
  rw [rieszEnergy_eq_lintegral_lintegral]
  have hinner : ⊤ ≤ ∫⁻ y, (edist x y) ^ (-s) ∂Measure.dirac x :=
    ((by rw [setLIntegral_const]; simp : (⊤ : ℝ≥0∞) =
      ∫⁻ _ in ({x} : Set X), (⊤ : ℝ≥0∞) ∂Measure.dirac x).trans_le
      (setLIntegral_mono_ae' (measurableSet_singleton x) (ae_of_all _ fun y hy ↦ by
        rw [Set.mem_singleton_iff.mp hy, edist_self,
          ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs)]))).trans (setLIntegral_le_lintegral _ _)
  exact top_unique (((by rw [setLIntegral_const]; simp : (⊤ : ℝ≥0∞) =
    ∫⁻ _ in ({x} : Set X), (⊤ : ℝ≥0∞) ∂Measure.dirac x).trans_le
    (setLIntegral_mono_ae' (measurableSet_singleton x) (ae_of_all _ fun u hu ↦ by
      rwa [Set.mem_singleton_iff.mp hu]))).trans (setLIntegral_le_lintegral _ _))

/-- Finiteness of the Riesz $s$-energy (`0 ≤ s < t`) under a Frostman ball-growth bound
`μ (closedBall x r) ≤ C * r ^ t`. -/
theorem rieszEnergy_lt_top_of_ball_bound {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {s t C : ℝ}
    (hs : 0 ≤ s) (hst : s < t) (hC : 0 < C)
    (hball : ∀ x : X, ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C * r ^ t)) :
    rieszEnergy s μ < ⊤ := by
  have ht : 0 < t := hs.trans_lt hst
  let q : ℝ := 2 ^ (s - t)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (sub_neg.mpr hst)
  let M : ℝ≥0∞ := μ Set.univ + ENNReal.ofReal (C * 2 ^ s * (1 - q)⁻¹)
  have hM : M < ⊤ := ENNReal.add_lt_top.mpr ⟨measure_lt_top μ Set.univ, ENNReal.ofReal_lt_top⟩
  have hpoint (x : X) : ∫⁻ y, (edist x y) ^ (-s) ∂μ ≤ M := by
    let S₀ : Set X := {y | dist x y = 0}
    let A : Set X := {y | 1 ≤ dist x y}
    let B : ℕ → Set X := fun k ↦
      {y | (1 / 2 : ℝ) ^ (k + 1) ≤ dist x y ∧ dist x y < (1 / 2 : ℝ) ^ k}
    have hA_meas : MeasurableSet A := by
      rw [show A = (Metric.ball x 1)ᶜ by ext y; simp [A, Metric.mem_ball, dist_comm]]
      exact measurableSet_ball.compl
    have hB_meas (k : ℕ) : MeasurableSet (B k) := by
      rw [show B k = Metric.ball x ((1 / 2 : ℝ) ^ k) \ Metric.ball x ((1 / 2 : ℝ) ^ (k + 1)) by
        ext y; simp only [B, Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, dist_comm x y,
          not_lt]; tauto]
      exact measurableSet_ball.diff measurableSet_ball
    have hcov : (Set.univ : Set X) = S₀ ∪ A ∪ ⋃ k : ℕ, B k := by
      ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_iUnion, true_iff, S₀, A, B,
        Set.mem_ofPred_eq]
      rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
      · exact Or.inl (Or.inl h0.symm)
      · rcases le_or_gt 1 (dist x y) with h1 | hlt1
        · exact Or.inl (Or.inr h1)
        · refine Or.inr ?_
          have hex : ∃ m : ℕ, (1 / 2 : ℝ) ^ m ≤ dist x y :=
            ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).eventually
              (eventually_le_nhds hpos)).exists
          let m := Nat.find hex
          have hm_pos : 0 < m := by
            by_contra hm0; have hm_le := Nat.find_spec hex
            change (1 / 2 : ℝ) ^ m ≤ dist x y at hm_le
            rw [Nat.eq_zero_of_not_pos hm0, pow_zero] at hm_le; linarith
          exact ⟨m - 1, by rw [Nat.sub_add_cancel hm_pos]; exact Nat.find_spec hex,
            lt_of_not_ge (Nat.find_min hex (Nat.sub_lt hm_pos Nat.one_pos))⟩
    have hS₀_zero : μ S₀ = 0 := by
      refine le_antisymm ?_ bot_le
      have hr : Tendsto (fun k : ℕ ↦ C * ((1 / 2 : ℝ) ^ k) ^ t) atTop (𝓝 (C * 0 ^ t)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).rpow_const
          (Or.inr ht.le)).const_mul C
      rw [Real.zero_rpow ht.ne', mul_zero] at hr
      refine le_of_tendsto_of_tendsto' tendsto_const_nhds (by simpa using ENNReal.tendsto_ofReal hr)
        (fun k ↦ (measure_mono fun y hy ↦ ?_).trans (hball x ((1 / 2 : ℝ) ^ k) (by positivity)))
      rw [Metric.mem_closedBall, dist_comm, show dist x y = 0 from hy]; positivity
    have hterm_A : ∫⁻ y in A, (edist x y) ^ (-s) ∂μ ≤ μ Set.univ :=
      (setLIntegral_mono_ae' hA_meas (ae_of_all _ fun y hy ↦ by
        have h1 : (1 : ℝ≥0∞) ≤ edist x y := by
          rw [edist_dist]; simpa using ENNReal.ofReal_le_ofReal hy
        simpa using ennreal_rpow_le_rpow_of_nonpos (neg_nonpos.mpr hs) h1)).trans
        (by simpa using measure_mono (Set.subset_univ A))
    have hterm_B (k : ℕ) :
        ∫⁻ y in B k, (edist x y) ^ (-s) ∂μ ≤ ENNReal.ofReal (C * 2 ^ s * q ^ k) := by
      have hbd (y : X) (hy : y ∈ B k) :
          (edist x y) ^ (-s) ≤ ENNReal.ofReal (2 ^ s * (2 ^ s) ^ k) := by
        have hle : ENNReal.ofReal ((1 / 2 : ℝ) ^ (k + 1)) ≤ edist x y := by
          rw [edist_dist]; exact ENNReal.ofReal_le_ofReal hy.1
        refine (ennreal_rpow_le_rpow_of_nonpos (neg_nonpos.mpr hs) hle).trans_eq ?_
        rw [ENNReal.ofReal_rpow_of_pos (pow_pos (by norm_num) (k + 1))]; congr 1
        rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
          neg_neg, ← Real.rpow_natCast (2 : ℝ) (k + 1), ← Real.rpow_mul (by positivity),
          Nat.cast_add, Nat.cast_one, add_mul, one_mul, Real.rpow_add zero_lt_two,
          mul_comm (k : ℝ) s, Real.rpow_mul (by positivity), Real.rpow_natCast]; ring
      calc ∫⁻ y in B k, (edist x y) ^ (-s) ∂μ
          ≤ ∫⁻ _ in B k, ENNReal.ofReal (2 ^ s * (2 ^ s) ^ k) ∂μ :=
            setLIntegral_mono_ae' (hB_meas k) (ae_of_all _ hbd)
        _ = ENNReal.ofReal (2 ^ s * (2 ^ s) ^ k) * μ (B k) := by rw [setLIntegral_const, mul_comm]
        _ ≤ ENNReal.ofReal (2 ^ s * (2 ^ s) ^ k) * ENNReal.ofReal (C * ((1 / 2 : ℝ) ^ k) ^ t) :=
            mul_le_mul_right ((measure_mono fun y hy ↦ by
              rw [Metric.mem_closedBall, dist_comm]; exact hy.2.le).trans
              (hball x ((1 / 2 : ℝ) ^ k) (by positivity))) _
        _ = ENNReal.ofReal (C * 2 ^ s * q ^ k) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
            rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
              ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by positivity),
              ← Real.rpow_natCast (2 ^ s) k, ← Real.rpow_mul (by positivity)]
            dsimp only [q]
            rw [← Real.rpow_natCast (2 ^ (s - t)) k, ← Real.rpow_mul (by positivity), mul_neg,
              show (2 ^ s * 2 ^ (s * (k : ℝ))) * (C * 2 ^ (-((k : ℝ) * t))) =
                C * 2 ^ s * (2 ^ (s * (k : ℝ)) * 2 ^ (-((k : ℝ) * t))) by ring,
              ← Real.rpow_add zero_lt_two]; congr 2; ring
    have hsum_B : (∑' k : ℕ, ∫⁻ y in B k, (edist x y) ^ (-s) ∂μ) ≤
        ENNReal.ofReal (C * 2 ^ s * (1 - q)⁻¹) :=
      (tsum_le_tsum hterm_B).trans_eq (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left _), tsum_mul_left,
          tsum_geometric_of_lt_one hq0 hq1])
    calc ∫⁻ y, (edist x y) ^ (-s) ∂μ
        = ∫⁻ y in (S₀ ∪ A ∪ ⋃ k : ℕ, B k), (edist x y) ^ (-s) ∂μ := by
            rw [← hcov, setLIntegral_univ]
      _ ≤ (∫⁻ y in S₀, (edist x y) ^ (-s) ∂μ) + (∫⁻ y in A, (edist x y) ^ (-s) ∂μ) +
            ∑' k : ℕ, ∫⁻ y in B k, (edist x y) ^ (-s) ∂μ :=
          (lintegral_union_le _ _ _).trans (add_le_add (lintegral_union_le _ _ _)
            (lintegral_iUnion_le _ _))
      _ ≤ 0 + μ Set.univ + ENNReal.ofReal (C * 2 ^ s * (1 - q)⁻¹) := by
          rw [show ∫⁻ y in S₀, (edist x y) ^ (-s) ∂μ = 0 by
            simp [Measure.restrict_eq_zero.mpr hS₀_zero]]
          exact add_le_add (add_le_add le_rfl hterm_A) hsum_B
      _ = M := by simp [M]
  rw [rieszEnergy_eq_lintegral_lintegral]
  exact ((lintegral_mono hpoint).trans_eq (by simp)).trans_lt
    (ENNReal.mul_lt_top hM (measure_lt_top μ Set.univ))

end RieszEnergy

/-! ### 2. Measure Fourier Transform and Planar Gaussian Plancherel -/

section MeasureFourier

private lemma norm_cexp_fourier_arg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (x ξ : V) : ‖Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ)‖ = 1 := by
  rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) =
    ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Fourier transform of a Borel measure `μ` on a real inner product space `V`:
`μ̂(ξ) = ∫ x, exp (-2π i ⟪x, ξ⟫) ∂μ`. -/
@[pp_nodot]
def measureFourierTransform {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (ξ : V) : ℂ :=
  ∫ x, Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ

/-- Definitional unfolding for `measureFourierTransform`. -/
theorem measureFourierTransform_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (ξ : V) :
    measureFourierTransform μ ξ =
      ∫ x, Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ := by rfl

/-- `measureFourierTransform` of the zero measure vanishes. -/
@[simp, grind =]
theorem measureFourierTransform_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (ξ : V) : measureFourierTransform (0 : Measure V) ξ = 0 := by
  simp [measureFourierTransform_def]

/-- Evaluation at `0`: `measureFourierTransform μ 0 = μ.real Set.univ`. -/
@[simp, grind =]
theorem measureFourierTransform_eval_zero {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] (μ : Measure V) :
    measureFourierTransform μ 0 = (μ.real Set.univ : ℂ) := by
  simp [measureFourierTransform_def, Measure.real]

/-- Norm bound `‖measureFourierTransform μ ξ‖ ≤ μ.real Set.univ`. -/
theorem norm_measureFourierTransform_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (ξ : V) :
    ‖measureFourierTransform μ ξ‖ ≤ μ.real Set.univ := by
  rw [measureFourierTransform_def]
  calc ‖∫ x, Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ‖
      ≤ ∫ x, ‖Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ _, (1 : ℝ) ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ norm_cexp_fourier_arg x ξ)
    _ = μ.real Set.univ := by rw [integral_const, smul_eq_mul, mul_one, Measure.real_def]

/-- Continuity of `measureFourierTransform μ` for any finite Borel measure `μ`. -/
theorem continuous_measureFourierTransform {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) [IsFiniteMeasure μ] : Continuous (measureFourierTransform μ) := by
  change Continuous fun ξ ↦ measureFourierTransform μ ξ; simp_rw [measureFourierTransform_def]
  exact continuous_of_dominated (bound := fun _ ↦ (1 : ℝ))
    (fun ξ ↦ Continuous.aestronglyMeasurable (by fun_prop))
    (fun ξ ↦ ae_of_all _ fun x ↦ (norm_cexp_fourier_arg x ξ).le) (integrable_const 1)
    (ae_of_all _ fun x ↦ by fun_prop)

/-- Weighted Fourier transform of a real-valued function `f` against a measure `μ`:
`∫ x, (f x : ℂ) * exp (-2π i ⟪x, ξ⟫) ∂μ`. -/
@[pp_nodot]
def weightedFourierTransform {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (f : V → ℝ) (ξ : V) : ℂ :=
  ∫ x, (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ

/-- Definitional unfolding for `weightedFourierTransform`. -/
theorem weightedFourierTransform_def {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (f : V → ℝ) (ξ : V) :
    weightedFourierTransform μ f ξ =
      ∫ x, (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ := by rfl

/-- `weightedFourierTransform μ (fun _ ↦ 1)` agrees with `measureFourierTransform μ`. -/
@[simp, grind =]
theorem weightedFourierTransform_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (ξ : V) :
    weightedFourierTransform μ (fun _ ↦ 1) ξ = measureFourierTransform μ ξ := by
  simp [weightedFourierTransform_def, measureFourierTransform_def]

/-- Norm bound for `weightedFourierTransform`. -/
theorem norm_weightedFourierTransform_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] (μ : Measure V) (f : V → ℝ) (ξ : V) :
    ‖weightedFourierTransform μ f ξ‖ ≤ ∫ x, |f x| ∂μ := by
  rw [weightedFourierTransform_def]
  calc ‖∫ x, (f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ‖
      ≤ ∫ x, ‖(f x : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ = ∫ x, |f x| ∂μ := integral_congr_ae (ae_of_all _ fun x ↦ by
        dsimp only
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_fourier_arg, mul_one])

/-- Continuity of `weightedFourierTransform μ f` for any `μ`-integrable `f`. -/
theorem continuous_weightedFourierTransform {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [OpensMeasurableSpace V]
    (μ : Measure V) {f : V → ℝ} (hf : Integrable f μ) :
    Continuous (weightedFourierTransform μ f) := by
  change Continuous fun ξ ↦ weightedFourierTransform μ f ξ; simp_rw [weightedFourierTransform_def]
  refine continuous_of_dominated (bound := fun x ↦ |f x|)
    (fun ξ ↦ (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable).mul
      (by fun_prop : Continuous fun x : V ↦
        Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ)).aestronglyMeasurable)
    (fun ξ ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_fourier_arg, mul_one])
    hf.abs (ae_of_all _ fun x ↦ by fun_prop)

/-! #### Planar Gaussian Kernel Smoothing and Plancherel Identity -/

private def gaussianKernel2D (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-‖u‖ ^ 2 / (2 * h ^ 2))

private lemma gaussianKernel2D_nonneg (h : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ gaussianKernel2D h u := by dsimp only [gaussianKernel2D]; positivity

private lemma gaussianKernel2D_le {h : ℝ} (hh : 0 < h) (u : EuclideanSpace ℝ (Fin 2)) :
    gaussianKernel2D h u ≤ (2 * Real.pi * h ^ 2)⁻¹ := by
  dsimp only [gaussianKernel2D]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

private lemma continuous_gaussianKernel2D (h : ℝ) : Continuous (gaussianKernel2D h) := by
  change Continuous fun u ↦ gaussianKernel2D h u; dsimp only [gaussianKernel2D]; fun_prop

private lemma integrable_gaussianKernel2D {h : ℝ} (hh : 0 < h) :
    Integrable (gaussianKernel2D h) (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hb : 0 < (((2 * h ^ 2)⁻¹ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; positivity
  have hint := Complex.reCLM.integrable_comp
    (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := EuclideanSpace ℝ (Fin 2)) hb 0 0)
  rw [show (fun v : EuclideanSpace ℝ (Fin 2) ↦ Complex.reCLM (Complex.exp
      (-(((2 * h ^ 2)⁻¹ : ℝ) : ℂ) * ↑‖v‖ ^ 2 + 0 * ↑⟪(0 : EuclideanSpace ℝ (Fin 2)), v⟫_ℝ))) =
      fun v ↦ Real.exp (-‖v‖ ^ 2 / (2 * h ^ 2)) by
    ext v; simp only [Complex.reCLM_apply, zero_mul, add_zero, neg_mul, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp, Complex.ofReal_re]
    congr 1; ring] at hint
  exact hint.const_mul _

private lemma integral_gaussianKernel2D {h : ℝ} (hh : 0 < h) :
    ∫ u : EuclideanSpace ℝ (Fin 2), gaussianKernel2D h u = 1 := by
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 2))
    (b := (2 * h ^ 2)⁻¹) (by positivity)
  rw [finrank_euclideanSpace_fin] at hint
  rw [show (fun u : EuclideanSpace ℝ (Fin 2) ↦ gaussianKernel2D h u) =
      fun u ↦ (2 * Real.pi * h ^ 2)⁻¹ * Real.exp (-(2 * h ^ 2)⁻¹ * ‖u‖ ^ 2) by
    ext u; dsimp only [gaussianKernel2D]; congr 2; ring, integral_const_mul, hint]
  norm_num; field_simp [Real.pi_ne_zero, hh.ne']

private lemma fourier_gaussianKernel2D {h : ℝ} (hh : 0 < h) (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun u : EuclideanSpace ℝ (Fin 2) ↦ (gaussianKernel2D h u : ℂ)) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) := by
  let b : ℂ := (((2 * h ^ 2)⁻¹ : ℝ) : ℂ)
  have hb : 0 < b.re := by dsimp only [b]; rw [Complex.ofReal_re]; positivity
  have hfg := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2)) hb ξ
  rw [finrank_euclideanSpace_fin, Real.fourier_eq'] at hfg
  rw [Real.fourier_eq', show (fun u : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I) • (gaussianKernel2D h u : ℂ)) =
      fun u ↦ ((2 * Real.pi * h ^ 2)⁻¹ : ℂ) *
        (Complex.exp (↑(-2 * Real.pi * ⟪u, ξ⟫_ℝ) * Complex.I) • Complex.exp (-b * ↑‖u‖ ^ 2)) by
    ext u; dsimp only [gaussianKernel2D, b]
    rw [smul_eq_mul, smul_eq_mul, Complex.ofReal_mul (2 * Real.pi * h ^ 2)⁻¹, Complex.ofReal_exp]
    push_cast; rw [mul_left_comm]; congr 2; field_simp [Complex.ofReal_ne_zero.mpr hh.ne'],
    integral_const_mul, hfg]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hh_c : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  dsimp only [b]; push_cast
  rw [show ((2 : ℂ) / 2 : ℂ) = 1 by norm_num, Complex.cpow_one, ← mul_assoc,
    show ((2 * (Real.pi : ℂ) * (h : ℂ) ^ 2)⁻¹) * ((Real.pi : ℂ) / (2 * (h : ℂ) ^ 2)⁻¹) = 1 by
      field_simp [hpi, hh_c], one_mul]
  congr 1; field_simp [hpi, hh_c]

private lemma integral_gaussianKernel2D_mul {h : ℝ} (hh : 0 < h)
    (y z : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), gaussianKernel2D h (x - y) * gaussianKernel2D h (x - z) =
      (4 * Real.pi * h ^ 2)⁻¹ * Real.exp (-dist y z ^ 2 / (4 * h ^ 2)) := by
  let m : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (y + z)
  let w : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • (y - z)
  rw [show ∫ x : EuclideanSpace ℝ (Fin 2),
        gaussianKernel2D h (x - y) * gaussianKernel2D h (x - z) =
      ∫ u : EuclideanSpace ℝ (Fin 2),
        gaussianKernel2D h (u + m - y) * gaussianKernel2D h (u + m - z) by
    simpa [sub_eq_add_neg, add_assoc] using (integral_add_right_eq_self
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2))))
      (fun u ↦ gaussianKernel2D h (u - y) * gaussianKernel2D h (u - z)) m).symm,
    show (fun u : EuclideanSpace ℝ (Fin 2) ↦
      gaussianKernel2D h (u + m - y) * gaussianKernel2D h (u + m - z)) =
      fun u ↦ ((2 * Real.pi * h ^ 2)⁻¹ ^ 2 * Real.exp (-dist y z ^ 2 / (4 * h ^ 2))) *
        Real.exp (-(h ^ 2)⁻¹ * ‖u‖ ^ 2) by
    ext u
    have hpara : ‖u - w‖ ^ 2 + ‖u + w‖ ^ 2 = 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real]; ring
    have hw_sq : ‖w‖ ^ 2 = dist y z ^ 2 / 4 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), dist_eq_norm]; ring
    dsimp only [gaussianKernel2D]
    rw [show u + m - y = u - w by dsimp only [m, w]; module,
      show u + m - z = u + w by dsimp only [m, w]; module,
      mul_mul_mul_comm, ← sq, ← Real.exp_add, show -‖u - w‖ ^ 2 / (2 * h ^ 2) +
        -‖u + w‖ ^ 2 / (2 * h ^ 2) = -dist y z ^ 2 / (4 * h ^ 2) + -(h ^ 2)⁻¹ * ‖u‖ ^ 2 by
      rw [show -‖u - w‖ ^ 2 / (2 * h ^ 2) + -‖u + w‖ ^ 2 / (2 * h ^ 2) =
        -(‖u - w‖ ^ 2 + ‖u + w‖ ^ 2) / (2 * h ^ 2) by ring, hpara, hw_sq]
      field_simp [hh.ne']; ring, Real.exp_add]; ring,
    integral_const_mul]
  have hint := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 2))
    (b := (h ^ 2)⁻¹) (by positivity)
  rw [finrank_euclideanSpace_fin] at hint
  rw [hint]; norm_num; field_simp [Real.pi_ne_zero, hh.ne']; ring

private def gaussianSmooth2D (μ : Measure (EuclideanSpace ℝ (Fin 2)))
    (f : EuclideanSpace ℝ (Fin 2) → ℝ) (h : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∫ y, gaussianKernel2D h (x - y) * f y ∂μ

private lemma integrable_gaussianKernel2D_mul {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun y ↦ gaussianKernel2D h (x - y) * f y) μ :=
  (hf.norm.const_mul (2 * Real.pi * h ^ 2)⁻¹).mono'
    (((continuous_gaussianKernel2D h).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun y ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel2D_nonneg h _)]
      exact mul_le_mul_of_nonneg_right (gaussianKernel2D_le hh _) (abs_nonneg _))

private lemma abs_gaussianSmooth2D_le {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h)
    (x : EuclideanSpace ℝ (Fin 2)) :
    |gaussianSmooth2D μ f h x| ≤ (2 * Real.pi * h ^ 2)⁻¹ * ∫ y, |f y| ∂μ := by
  dsimp only [gaussianSmooth2D]
  calc |∫ y, gaussianKernel2D h (x - y) * f y ∂μ|
      ≤ ∫ y, |gaussianKernel2D h (x - y) * f y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y, (2 * Real.pi * h ^ 2)⁻¹ * |f y| ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) (hf.abs.const_mul _)
          (ae_of_all _ fun y ↦ by
            dsimp only; rw [abs_mul, abs_of_nonneg (gaussianKernel2D_nonneg h _)]
            exact mul_le_mul_of_nonneg_right (gaussianKernel2D_le hh _) (abs_nonneg _))
    _ = (2 * Real.pi * h ^ 2)⁻¹ * ∫ y, |f y| ∂μ := integral_const_mul _ _

private lemma integrable_prod_gaussianKernel2D {μ : Measure (EuclideanSpace ℝ (Fin 2))}
    [SFinite μ] {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ)
    {h : ℝ} (hh : 0 < h) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      gaussianKernel2D h (p.1 - p.2) * f p.2) (volume.prod μ) := by
  have hmeas : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        gaussianKernel2D h (p.1 - p.2) * f p.2) (volume.prod μ) :=
    ((continuous_gaussianKernel2D h).comp
      (continuous_fst.sub continuous_snd)).aestronglyMeasurable.mul
      hf.aestronglyMeasurable.comp_snd
  rw [integrable_prod_iff' hmeas]
  refine ⟨ae_of_all _ fun y ↦ by
    simpa using ((integrable_gaussianKernel2D hh).comp_sub_right y).mul_const (f y), ?_⟩
  rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ∫ x : EuclideanSpace ℝ (Fin 2), ‖gaussianKernel2D h (x - y) * f y‖) = fun y ↦ |f y| by
    ext y
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖gaussianKernel2D h (x - y) * f y‖) =
        fun x ↦ |f y| * gaussianKernel2D h (x - y) by
      ext x; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel2D_nonneg h _), mul_comm],
      integral_const_mul, integral_sub_right_eq_self (gaussianKernel2D h) y,
      integral_gaussianKernel2D hh, mul_one]]
  exact hf.abs

private lemma integrable_gaussianSmooth2D {μ : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    Integrable (gaussianSmooth2D μ f h) (volume : Measure (EuclideanSpace ℝ (Fin 2))) :=
  (integrable_prod_gaussianKernel2D hf hh).integral_prod_left

private lemma memLp_gaussianSmooth2D_two {μ : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    MemLp (gaussianSmooth2D μ f h) 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := by
  have hg := integrable_gaussianSmooth2D hf hh
  let M : ℝ := (2 * Real.pi * h ^ 2)⁻¹ * ∫ y, |f y| ∂μ
  refine (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).mpr
    ((hg.norm.const_mul M).mono' (hg.aestronglyMeasurable.pow 2) (ae_of_all _ fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq, ← abs_mul_abs_self, ← Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (abs_gaussianSmooth2D_le hf hh x) (abs_nonneg _)

private lemma fourier_gaussianSmooth2D {μ : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (fun x : EuclideanSpace ℝ (Fin 2) ↦ (gaussianSmooth2D μ f h x : ℂ)) ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) *
        weightedFourierTransform μ f ξ := by
  rw [Real.fourier_eq']
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ := fun x y ↦
    Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) *
      ((gaussianKernel2D h (x - y) * f y : ℝ) : ℂ)
  have hint_prod : Integrable (Function.uncurry g) (volume.prod μ) :=
    (integrable_prod_gaussianKernel2D hf hh).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        (Complex.continuous_ofReal.aestronglyMeasurable.comp_aemeasurable
          (integrable_prod_gaussianKernel2D hf hh).aestronglyMeasurable.aemeasurable))
      (ae_of_all _ fun p ↦ by
        dsimp only [Function.uncurry, g]
        rw [norm_mul, norm_cexp_fourier_arg, one_mul, Complex.norm_real])
  have hfx : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I) •
        (gaussianSmooth2D μ f h x : ℂ)) = fun x ↦ ∫ y, g x y ∂μ := by
    ext x; simp only [smul_eq_mul, gaussianSmooth2D]
    rw [← Complex.ofRealCLM_apply (∫ y, gaussianKernel2D h (x - y) * f y ∂μ),
      ← Complex.ofRealCLM.integral_comp_comm (integrable_gaussianKernel2D_mul hf hh x),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    simp only [Complex.ofRealCLM_apply, g]
    rw [show ((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I =
      -2 * (Real.pi : ℂ) * Complex.I * (⟪x, ξ⟫_ℝ : ℂ) by push_cast; ring]
  rw [hfx, integral_integral_swap hint_prod]
  simp_rw [fun y : EuclideanSpace ℝ (Fin 2) ↦ show (∫ x : EuclideanSpace ℝ (Fin 2), g x y) =
      ((f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ)) *
        Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) by
    have hshift : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g x y) = fun x ↦
        ((f y : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * ⟪y, ξ⟫_ℝ)) *
          (Complex.exp (-2 * Real.pi * Complex.I * ⟪x - y, ξ⟫_ℝ) *
            (gaussianKernel2D h (x - y) : ℂ)) := by
      ext x; dsimp only [g]
      have hadd : ⟪x, ξ⟫_ℝ = ⟪x - y, ξ⟫_ℝ + ⟪y, ξ⟫_ℝ := by rw [← inner_add_left, sub_add_cancel]
      rw [Complex.ofReal_mul, hadd]; push_cast; rw [mul_add, Complex.exp_add]; ring
    rw [hshift, integral_const_mul]; congr 1
    rw [integral_sub_right_eq_self (fun u : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-2 * Real.pi * Complex.I * ⟪u, ξ⟫_ℝ) * (gaussianKernel2D h u : ℂ)) y,
      ← fourier_gaussianKernel2D hh ξ, Real.fourier_eq']
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      simp only [smul_eq_mul]
      rw [show ((-2 * Real.pi * ⟪u, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I =
        -2 * (Real.pi : ℂ) * Complex.I * (⟪u, ξ⟫_ℝ : ℂ) by push_cast; ring]),
    integral_mul_const, weightedFourierTransform_def, mul_comm]

private lemma exp_neg_dist_sq_le_one (h : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
    (by positivity))

private lemma integrable_exp_neg_dist_sq (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2)))
    [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂] (h : ℝ) :
    Integrable (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) (μ₁.prod μ₂) :=
  (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_neg_dist_sq_le_one h p.1 p.2)

private lemma integral_mul_gaussianSmooth2D
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [SFinite μ₁] [SFinite μ₂]
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ} (hf₁ : Integrable f₁ μ₁) (hf₂ : Integrable f₂ μ₂)
    {h : ℝ} (hh : 0 < h) :
    ∫ x : EuclideanSpace ℝ (Fin 2), gaussianSmooth2D μ₁ f₁ h x * gaussianSmooth2D μ₂ f₂ h x =
      (4 * Real.pi * h ^ 2)⁻¹ *
        ∫ y, ∫ z, f₁ y * f₂ z * Real.exp (-dist y z ^ 2 / (4 * h ^ 2)) ∂μ₂ ∂μ₁ := by
  let K : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) → ℝ := fun x p ↦
    gaussianKernel2D h (x - p.1) * gaussianKernel2D h (x - p.2) * (f₁ p.1 * f₂ p.2)
  have hf2 : AEStronglyMeasurable
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ f₁ p.1 * f₂ p.2)
      (μ₁.prod μ₂) := hf₁.aestronglyMeasurable.comp_fst.mul hf₂.aestronglyMeasurable.comp_snd
  have hint_prod : Integrable (Function.uncurry K) (volume.prod (μ₁.prod μ₂)) := by
    have hmeas : AEStronglyMeasurable (Function.uncurry K) (volume.prod (μ₁.prod μ₂)) :=
      (((continuous_gaussianKernel2D h).comp
        (continuous_fst.sub (continuous_fst.comp continuous_snd))).mul
        ((continuous_gaussianKernel2D h).comp
          (continuous_fst.sub (continuous_snd.comp continuous_snd)))).aestronglyMeasurable.mul
        hf2.comp_snd
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_of_all _ fun p ↦ ?_, ?_⟩
    · dsimp only [Function.uncurry, K]
      have hker : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
          gaussianKernel2D h (x - p.1) * gaussianKernel2D h (x - p.2)) :=
        (((integrable_gaussianKernel2D hh).comp_sub_right p.1).const_mul
          (2 * Real.pi * h ^ 2)⁻¹).mono'
          (((continuous_gaussianKernel2D h).comp
              (continuous_id.sub (continuous_const (y := p.1)))).mul
            ((continuous_gaussianKernel2D h).comp
              (continuous_id.sub (continuous_const (y := p.2))))).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianKernel2D_nonneg h _),
              abs_of_nonneg (gaussianKernel2D_nonneg h _), mul_comm (gaussianKernel2D h (x - p.1))]
            exact mul_le_mul_of_nonneg_right (gaussianKernel2D_le hh _)
              (gaussianKernel2D_nonneg h _))
      exact hker.mul_const (f₁ p.1 * f₂ p.2)
    · have hmeas_swap : AEStronglyMeasurable
          (fun q : (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ×
            EuclideanSpace ℝ (Fin 2) ↦ K q.2 q.1) ((μ₁.prod μ₂).prod volume) :=
        (((continuous_gaussianKernel2D h).comp
          (continuous_snd.sub (continuous_fst.comp continuous_fst))).mul
          ((continuous_gaussianKernel2D h).comp
            (continuous_snd.sub (continuous_snd.comp continuous_fst)))).aestronglyMeasurable.mul
          hf2.comp_fst
      refine ((hf₁.abs.mul_prod hf₂.abs).const_mul (4 * Real.pi * h ^ 2)⁻¹).mono'
        hmeas_swap.norm.integral_prod_right' (ae_of_all _ fun p ↦ ?_)
      have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖K x p‖) =
          fun x ↦ |f₁ p.1 * f₂ p.2| *
            (gaussianKernel2D h (x - p.1) * gaussianKernel2D h (x - p.2)) := by
        ext x; dsimp only [K]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianKernel2D_nonneg h _),
          abs_of_nonneg (gaussianKernel2D_nonneg h _), mul_comm]
      dsimp only [Function.uncurry]
      rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), hnorm_eq,
        integral_const_mul, integral_gaussianKernel2D_mul hh p.1 p.2, abs_mul]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (exp_neg_dist_sq_le_one h p.1 p.2) (by positivity)) (by positivity)).trans_eq (by ring)
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦
      gaussianSmooth2D μ₁ f₁ h x * gaussianSmooth2D μ₂ f₂ h x) =
      fun x ↦ ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), K x p ∂(μ₁.prod μ₂) by
    ext x; dsimp only [gaussianSmooth2D, K]
    rw [← integral_prod_mul (μ := μ₁) (ν := μ₂)
      (f := fun y ↦ gaussianKernel2D h (x - y) * f₁ y)
      (g := fun z ↦ gaussianKernel2D h (x - z) * f₂ z)]
    exact integral_congr_ae (ae_of_all _ fun p ↦ by dsimp only; ring),
    integral_integral_swap hint_prod]
  simp_rw [fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    show (∫ x : EuclideanSpace ℝ (Fin 2), K x p) = (4 * Real.pi * h ^ 2)⁻¹ *
        (f₁ p.1 * f₂ p.2 * Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) by
      dsimp only [K]; rw [integral_mul_const, integral_gaussianKernel2D_mul hh p.1 p.2]; ring,
    integral_const_mul]
  congr 1; exact integral_prod _ ((hf₁.abs.mul_prod hf₂.abs).mono'
    (hf2.mul (Continuous.aestronglyMeasurable (by fun_prop)))
    (ae_of_all _ fun p ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (by positivity) (exp_neg_dist_sq_le_one h p.1 p.2)))

private lemma integral_norm_sq_fourier_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {g : E → ℂ} (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
  have hnorm_sq_eq (u : Lp (α := E) ℂ 2 volume) : ‖u‖ ^ 2 = ∫ x : E, ‖u x‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) u).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner u u)]
    exact integral_congr_ae (ae_of_all _ fun x ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (u x))
  have heq : ‖(𝓕 (hg₂.toLp g) : Lp (α := E) ℂ 2 volume)‖ ^ 2 = ‖hg₂.toLp g‖ ^ 2 := by
    rw [Lp.norm_fourier_eq]
  have h1 : ‖(𝓕 (hg₂.toLp g) : Lp (α := E) ℂ 2 volume)‖ ^ 2 = ∫ ξ : E, ‖𝓕 g ξ‖ ^ 2 := by
    rw [hnorm_sq_eq]; exact integral_congr_ae
      ((hg.coeFn_fourier_toLp hg₂).mono fun _ hξ ↦ congrArg (‖·‖ ^ 2) hξ)
  have h2 : ‖hg₂.toLp g‖ ^ 2 = ∫ x : E, ‖g x‖ ^ 2 := by
    rw [hnorm_sq_eq]; exact integral_congr_ae (hg₂.coeFn_toLp.mono fun _ hx ↦ congrArg (‖·‖ ^ 2) hx)
  linarith

private lemma norm_sq_cexp_gaussian (h : ℝ) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ))‖ ^ 2 =
      Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) := by
  rw [show (-2 * (Real.pi : ℂ) ^ 2 * (h : ℂ) ^ 2 * (‖ξ‖ ^ 2 : ℂ)) =
    ((-2 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal, ← Real.exp_nat_mul]; congr 1; ring

/-- **Planar Weighted Gaussian Plancherel Identity**: for any finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin 2)`, `μ`-integrable real function `f`, and `h > 0`,
`∫ ξ, ‖weightedFourierTransform μ f ξ‖ ^ 2 * exp (-4π² h² ‖ξ‖²) =
(4π h²)⁻¹ * ∫ x, ∫ y, f x * f y * exp (-dist x y ^ 2 / (4h²)) ∂μ ∂μ`. -/
theorem integral_norm_sq_weightedFourierTransform_gaussian
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖weightedFourierTransform μ f ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) =
      (4 * Real.pi * h ^ 2)⁻¹ *
        ∫ x, ∫ y, f x * f y * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (gaussianSmooth2D μ f h x : ℂ)
  have hpl := integral_norm_sq_fourier_eq
    (by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp (integrable_gaussianSmooth2D hf hh) : Integrable g)
    (by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.comp_memLp' (memLp_gaussianSmooth2D_two hf hh) : MemLp g 2)
  have hL : ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 g ξ‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖weightedFourierTransform μ f ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only [g]
      rw [fourier_gaussianSmooth2D hf hh ξ, norm_mul, mul_pow, norm_sq_cexp_gaussian, mul_comm])
  have hR : ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 =
      ∫ x : EuclideanSpace ℝ (Fin 2), (gaussianSmooth2D μ f h x) ^ 2 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs])
  rw [← hL, hpl, hR, ← integral_mul_gaussianSmooth2D μ μ hf hf hh]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

private lemma integrable_norm_sq_weightedFourierTransform_gaussian
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : Integrable f μ) {h : ℝ} (hh : 0 < h) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖weightedFourierTransform μ f ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) := by
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ (gaussianSmooth2D μ f h x : ℂ)
  have hfour_two := Integrable.memLp_fourier_two
    (by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.integrable_comp (integrable_gaussianSmooth2D hf hh) : Integrable g)
    (by simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
      Complex.ofRealCLM.comp_memLp' (memLp_gaussianSmooth2D_two hf hh) : MemLp g 2)
  rw [show (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖weightedFourierTransform μ f ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) =
      fun ξ ↦ ‖𝓕 g ξ‖ ^ 2 by
    ext ξ; dsimp only [g]
    rw [fourier_gaussianSmooth2D hf hh ξ, norm_mul, mul_pow, norm_sq_cexp_gaussian, mul_comm]]
  exact (memLp_two_iff_integrable_sq hfour_two.norm.aestronglyMeasurable).mp hfour_two.norm

/-- **Planar Gaussian Plancherel Identity**: for any finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin 2)` and `h > 0`,
`∫ ξ, ‖measureFourierTransform μ ξ‖ ^ 2 * exp (-4π² h² ‖ξ‖²) =
(4π h²)⁻¹ * ∫ x, ∫ y, exp (-dist x y ^ 2 / (4h²)) ∂μ ∂μ`. -/
theorem integral_norm_sq_measureFourierTransform_gaussian
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] {h : ℝ} (hh : 0 < h) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖measureFourierTransform μ ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) =
      (4 * Real.pi * h ^ 2)⁻¹ *
        ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ := by
  simpa [weightedFourierTransform_one] using
    integral_norm_sq_weightedFourierTransform_gaussian μ (integrable_const (1 : ℝ)) hh

/-- **Signed Difference Planar Gaussian Plancherel Identity**: for two finite Borel measures
`μ₁, μ₂` on `EuclideanSpace ℝ (Fin 2)` and `h > 0`,
`∫ ξ, ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 *
exp (-4π² h² ‖ξ‖²) = (4π h²)⁻¹ * (∫∫ exp (-d(x,y)²/(4h²)) dμ₁ dμ₁ -
2 ∫∫ exp (-d(x,y)²/(4h²)) dμ₁ dμ₂ + ∫∫ exp (-d(x,y)²/(4h²)) dμ₂ dμ₂)`. -/
theorem integral_norm_sq_sub_measureFourierTransform_gaussian
    (μ₁ μ₂ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    {h : ℝ} (hh : 0 < h) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 *
          Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) =
      (4 * Real.pi * h ^ 2)⁻¹ *
        ((∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₁ ∂μ₁) -
          2 * (∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₂ ∂μ₁) +
          (∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ₂ ∂μ₂)) := by
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) μ₁ := integrable_const 1
  have h2 : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) μ₂ := integrable_const 1
  let w₁ := gaussianSmooth2D μ₁ (fun _ ↦ 1) h; let w₂ := gaussianSmooth2D μ₂ (fun _ ↦ 1) h
  let g : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ ((w₁ x - w₂ x : ℝ) : ℂ)
  have hw₁_int := integrable_gaussianSmooth2D h1 hh
  have hw₂_int := integrable_gaussianSmooth2D h2 hh
  have hw₁_two := memLp_gaussianSmooth2D_two h1 hh; have hw₂_two := memLp_gaussianSmooth2D_two h2 hh
  have hg_int : Integrable g := by
    dsimp only [g]
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Pi.sub_apply] using
      Complex.ofRealCLM.integrable_comp (hw₁_int.sub hw₂_int)
  have hg_two : MemLp g 2 := by
    dsimp only [g]
    simpa only [Function.comp_def, Complex.ofRealCLM_apply, Pi.sub_apply] using
      Complex.ofRealCLM.comp_memLp' (hw₁_two.sub hw₂_two)
  have hpl := integral_norm_sq_fourier_eq hg_int hg_two
  have hf_sub (ξ : EuclideanSpace ℝ (Fin 2)) : 𝓕 g ξ =
      Complex.exp (-2 * Real.pi ^ 2 * h ^ 2 * (‖ξ‖ ^ 2 : ℂ)) *
        (measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ) := by
    have hc1 : Integrable (fun x ↦ (w₁ x : ℂ)) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hw₁_int
    have hc2 : Integrable (fun x ↦ (w₂ x : ℂ)) := by
      simpa only [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integrable_comp hw₂_int
    have hce : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I)) := by fun_prop
    have hfour_sub : 𝓕 (fun x ↦ (w₁ x : ℂ) - (w₂ x : ℂ)) ξ =
        𝓕 (fun x ↦ (w₁ x : ℂ)) ξ - 𝓕 (fun x ↦ (w₂ x : ℂ)) ξ := by
      simp only [Real.fourier_eq', smul_sub]
      exact integral_sub
        (hc1.norm.mono' (hce.aestronglyMeasurable.smul hc1.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
        (hc2.norm.mono' (hce.aestronglyMeasurable.smul hc2.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul]))
    rw [show g = fun x ↦ (w₁ x : ℂ) - (w₂ x : ℂ) by ext x; simp [g], hfour_sub,
      fourier_gaussianSmooth2D h1 hh ξ, fourier_gaussianSmooth2D h2 hh ξ,
      weightedFourierTransform_one, weightedFourierTransform_one]; ring
  have hi1 : Integrable (fun x ↦ w₁ x * w₁ x) := by simpa [sq] using hw₁_two.integrable_sq
  have hi12 : Integrable (fun x ↦ w₁ x * w₂ x) := hw₁_two.integrable_mul hw₂_two
  have hi2 : Integrable (fun x ↦ w₂ x * w₂ x) := by simpa [sq] using hw₂_two.integrable_sq
  have hL : ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖𝓕 g ξ‖ ^ 2 = ∫ ξ : EuclideanSpace ℝ (Fin 2),
      ‖measureFourierTransform μ₁ ξ - measureFourierTransform μ₂ ξ‖ ^ 2 *
        Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2) :=
    integral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [hf_sub ξ, norm_mul, mul_pow, norm_sq_cexp_gaussian, mul_comm])
  have hR : ∫ x : EuclideanSpace ℝ (Fin 2), ‖g x‖ ^ 2 =
      (∫ x, w₁ x * w₁ x) - 2 * (∫ x, w₁ x * w₂ x) + (∫ x, w₂ x * w₂ x) := by
    rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖g x‖ ^ 2) =
      fun x ↦ w₁ x * w₁ x - 2 * (w₁ x * w₂ x) + w₂ x * w₂ x by
      ext x; dsimp only [g]; rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]; ring]
    have hadd := integral_add (hi1.sub (hi12.const_mul 2)) hi2; simp only [Pi.sub_apply] at hadd
    rw [hadd, integral_sub hi1 (hi12.const_mul 2), integral_const_mul]
  rw [← hL, hpl, hR, integral_mul_gaussianSmooth2D μ₁ μ₁ h1 h1 hh,
    integral_mul_gaussianSmooth2D μ₁ μ₂ h1 h2 hh,
    integral_mul_gaussianSmooth2D μ₂ μ₂ h2 h2 hh]
  simp only [one_mul]; ring

end MeasureFourier

/-! ### 3. Mattila's Fourier Energy Identity on ℝ² -/

section MattilaIdentity

/-- Constant appearing in Mattila's Fourier representation of the planar Riesz $s$-energy
for `0 < s < 2`: `planarRieszFourierConst s = π ^ (1 - s) * Γ(s / 2) / Γ(1 - s / 2)`. -/
@[pp_nodot]
def planarRieszFourierConst (s : ℝ) : ℝ :=
  Real.pi ^ (1 - s) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2)

/-- Definitional unfolding for `planarRieszFourierConst`. -/
theorem planarRieszFourierConst_def (s : ℝ) :
    planarRieszFourierConst s =
      Real.pi ^ (1 - s) * Real.Gamma (s / 2) / Real.Gamma (1 - s / 2) := by rfl

/-- `planarRieszFourierConst s` is strictly positive for `0 < s < 2`. -/
theorem planarRieszFourierConst_pos {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    0 < planarRieszFourierConst s := by
  rw [planarRieszFourierConst_def]
  exact div_pos (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith)))
    (Real.Gamma_pos_of_pos (by linarith))

/-- At `s = 1`, `planarRieszFourierConst 1 = 1`. -/
@[simp]
theorem planarRieszFourierConst_one : planarRieszFourierConst 1 = 1 := by
  have hne : Real.Gamma (1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
  rw [planarRieszFourierConst_def]; norm_num [hne]

private lemma planarRieszFourierConst_eq_ratio {s : ℝ} (hs2 : s < 2) :
    planarRieszFourierConst s =
      (2 ^ (s - 1) * Real.Gamma (s / 2)) / ((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2)) := by
  rw [planarRieszFourierConst_def, Real.mul_rpow (by positivity) Real.pi_pos.le,
    Real.rpow_sub Real.pi_pos, Real.rpow_one]
  have h2 : (2 : ℝ) ^ (s - 1) ≠ 0 := by positivity
  have hgam : Real.Gamma (1 - s / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [Real.pi_ne_zero, h2, hgam]; rw [Real.rpow_sub Real.pi_pos, Real.rpow_one]
  field_simp [Real.pi_ne_zero]

private lemma lintegral_Ioi_freq_weight {s : ℝ} (_hs0 : 0 < s) (hs2 : s < 2)
    {r : ℝ} (hr : 0 < r) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * r ^ 2)) =
      ENNReal.ofReal ((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2) * r ^ (s - 2)) := by
  let b : ℝ := 4 * Real.pi ^ 2 * r ^ 2
  have hb : 0 < b := by positivity
  have hq : (-1 : ℝ) < 1 - s := by linarith
  have hpull : (fun h : ℝ ↦ 4 * Real.pi * h ^ (1 - s) *
      Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * r ^ 2)) =
      fun h ↦ (4 * Real.pi) * (h ^ (1 - s) * Real.exp (-b * h ^ 2)) := by
    ext h; dsimp only [b]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal (by
      rw [hpull]; exact (integrableOn_rpow_mul_exp_neg_mul_sq hb hq).const_mul _)
    ((ae_restrict_mem measurableSet_Ioi).mono fun h hh ↦ by have : 0 < h := hh; positivity)]
  congr 1
  have hgam := integral_rpow_mul_exp_neg_mul_rpow two_pos hq hb
  simp_rw [show ∀ h : ℝ, h ^ (2 : ℝ) = h ^ (2 : ℕ) from fun h ↦ rpow_two h] at hgam
  rw [hpull, integral_const_mul, hgam, show b = (2 * Real.pi * r) ^ 2 by dsimp only [b]; ring,
    show (1 - s + 1) / 2 = 1 - s / 2 by ring,
    show ((2 * Real.pi * r) ^ 2) ^ (-(1 - s + 1) / 2) = (2 * Real.pi * r) ^ (s - 2) by
      rw [← Real.rpow_natCast (2 * Real.pi * r) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring,
    Real.mul_rpow (by positivity) hr.le]
  have hpi2 : 4 * Real.pi * ((2 * Real.pi) ^ (s - 2) * (1 / 2)) = (2 * Real.pi) ^ (s - 1) := by
    rw [show 4 * Real.pi * ((2 * Real.pi) ^ (s - 2) * (1 / 2)) =
      (2 * Real.pi) ^ (1 : ℝ) * (2 * Real.pi) ^ (s - 2) by rw [Real.rpow_one]; ring,
      ← Real.rpow_add (by positivity)]; congr 1; ring
  rw [show 4 * Real.pi * ((2 * Real.pi) ^ (s - 2) * r ^ (s - 2) * (1 / 2) *
      Real.Gamma (1 - s / 2)) =
    (4 * Real.pi * ((2 * Real.pi) ^ (s - 2) * (1 / 2))) * Real.Gamma (1 - s / 2) *
      r ^ (s - 2) by ring, hpi2]

private lemma lintegral_Ioi_space_weight_pos {s : ℝ} (hs0 : 0 < s) {r : ℝ} (hr : 0 < r) :
    ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-r ^ 2 / (4 * h ^ 2))) =
      ENNReal.ofReal (2 ^ (s - 1) * Real.Gamma (s / 2) * r ^ (-s)) := by
  let b : ℝ := r ^ 2 / 4
  have hb : 0 < b := by positivity
  have hq : (-1 : ℝ) < s - 1 := by linarith
  have hp : (-1 : ℝ) ≠ 0 := by norm_num
  have hint_h : IntegrableOn
      (fun h : ℝ ↦ h ^ (-1 - s) * Real.exp (-r ^ 2 / (4 * h ^ 2))) (Set.Ioi 0) :=
    ((integrableOn_Ioi_comp_rpow_iff'
      (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-b * u ^ 2)) hp).mpr
      (integrableOn_rpow_mul_exp_neg_mul_sq hb hq)).congr_fun (fun h hh ↦ by
        have hh0 : 0 < h := hh; dsimp only [smul_eq_mul, b]
        rw [Real.rpow_neg_one, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le, ← mul_assoc,
          ← Real.rpow_add hh0]; congr 2; · ring
        · field_simp [hh0.ne']) measurableSet_Ioi
  rw [← ofReal_integral_eq_lintegral_ofReal hint_h
    ((ae_restrict_mem measurableSet_Ioi).mono fun h hh ↦ by have : 0 < h := hh; positivity)]
  congr 1
  have hswap : ∫ h in Set.Ioi (0 : ℝ), h ^ (-1 - s) * Real.exp (-r ^ 2 / (4 * h ^ 2)) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (s - 1) * Real.exp (-b * u ^ 2) := by
    rw [← integral_comp_rpow_Ioi (fun u : ℝ ↦ u ^ (s - 1) * Real.exp (-b * u ^ 2)) hp]
    refine setIntegral_congr_fun measurableSet_Ioi fun h hh ↦ ?_
    have hh0 : 0 < h := hh; dsimp only [smul_eq_mul, b]; norm_num
    rw [show -r ^ 2 / (4 * h ^ 2) = -(r ^ 2 / 4 * h⁻¹ ^ 2) by field_simp [hh0.ne'],
      Real.rpow_neg_one, Real.inv_rpow hh0.le, ← Real.rpow_neg hh0.le,
      ← Real.rpow_natCast h 2, ← Real.rpow_neg hh0.le, ← mul_assoc, ← Real.rpow_add hh0]
    congr 2; ring
  have hgam := integral_rpow_mul_exp_neg_mul_rpow two_pos hq hb
  simp_rw [show ∀ u : ℝ, u ^ (2 : ℝ) = u ^ (2 : ℕ) from fun u ↦ rpow_two u] at hgam
  rw [hswap, hgam, show b = (r / 2) ^ 2 by dsimp only [b]; ring,
    show (s - 1 + 1) / 2 = s / 2 by ring,
    show ((r / 2) ^ 2) ^ (-(s - 1 + 1) / 2) = (r / 2) ^ (-s) by
      rw [← Real.rpow_natCast (r / 2) 2, ← Real.rpow_mul (by positivity)]; congr 1; ring,
    Real.div_rpow hr.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two, neg_neg,
    show r ^ (-s) * 2 ^ s * (1 / 2) * Real.Gamma (s / 2) =
      (2 ^ s * (2 ^ (-1 : ℝ))) * Real.Gamma (s / 2) * r ^ (-s) by norm_num; ring,
    ← Real.rpow_add zero_lt_two, ← sub_eq_add_neg]

private lemma lintegral_Ioi_space_weight_zero {s : ℝ} (hs0 : 0 < s) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-0 ^ 2 / (4 * h ^ 2))) = ⊤ := by
  rw [show (fun h : ℝ ↦ ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-0 ^ 2 / (4 * h ^ 2)))) =
    fun h ↦ ENNReal.ofReal (h ^ (-1 - s)) by ext h; simp]
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt ((c : ℝ) * s + 1)
  let ε : ℝ := ((N : ℝ) + 1) ^ (-1 / s); have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (div_nonpos_of_nonpos_of_nonneg (by norm_num) hs0.le)
  have hint_on : IntegrableOn (fun h : ℝ ↦ h ^ (-1 - s)) (Set.Ioc ε 1) :=
    (ContinuousOn.rpow_const continuousOn_id (fun h hh ↦ Or.inl (hε0.trans_le hh.1).ne') :
      ContinuousOn (fun h : ℝ ↦ h ^ (-1 - s)) (Set.Icc ε 1)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self
  have hint_val : ∫ h in Set.Ioc ε 1, h ^ (-1 - s) = (N : ℝ) / s := by
    rw [← intervalIntegral.integral_of_le hε1, integral_rpow (Or.inr ⟨by linarith, by
      rw [Set.uIcc_of_le hε1]; exact fun h0 ↦ hε0.not_ge h0.1⟩),
      show (-1 - s + 1 : ℝ) = -s by ring, Real.one_rpow, show ε ^ (-s) = (N : ℝ) + 1 by
        dsimp only [ε]; rw [← Real.rpow_mul (by positivity),
          show (-1 / s) * (-s) = 1 by field_simp [hs0.ne'], Real.rpow_one]]
    field_simp [hs0.ne']; ring
  calc (c : ℝ≥0∞) ≤ ENNReal.ofReal ((N : ℝ) / s) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ hs0]; linarith)
    _ = ∫⁻ h in Set.Ioc ε 1, ENNReal.ofReal (h ^ (-1 - s)) := by
        rw [← hint_val]; exact ofReal_integral_eq_lintegral_ofReal hint_on
          ((ae_restrict_mem measurableSet_Ioc).mono fun h hh ↦
            Real.rpow_nonneg (hε0.trans_le hh.1.le).le _)
    _ ≤ ∫⁻ h in Set.Ioi (0 : ℝ), ENNReal.ofReal (h ^ (-1 - s)) :=
        lintegral_mono_set fun h hh ↦ hε0.trans_le hh.1.le

private lemma lintegral_Ioi_space_weight {s : ℝ} (hs0 : 0 < s)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ∫⁻ h in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) =
      ENNReal.ofReal (2 ^ (s - 1) * Real.Gamma (s / 2)) * (edist x y) ^ (-s) := by
  rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
  · rw [← h0, lintegral_Ioi_space_weight_zero hs0, edist_dist, ← h0, ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_neg (neg_lt_zero.mpr hs0), ENNReal.mul_top]
    exact (ENNReal.ofReal_pos.mpr
      (mul_pos (by positivity) (Real.Gamma_pos_of_pos (by positivity)))).ne'
  · rw [lintegral_Ioi_space_weight_pos hs0 hpos, edist_dist,
      ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by positivity)).le),
      ENNReal.ofReal_rpow_of_pos hpos]

private lemma lintegral_freq_gaussian_tonelli
    {G : EuclideanSpace ℝ (Fin 2) → ℝ} (hGc : Continuous G) (hG0 : ∀ ξ, 0 ≤ G ξ)
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    (∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
          (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =
      ENNReal.ofReal ((2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2)) *
        ∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (‖ξ‖ ^ (s - 2) * G ξ) := by
  let A : ℝ := (2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2)
  have hmeas_L : Measurable (Function.uncurry fun h (ξ : EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
        (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) :=
    Measurable.ennreal_ofReal ((measurable_const.mul (measurable_fst.pow_const (1 - s))).mul
      ((hGc.comp continuous_snd).measurable.mul (Measurable.exp
        ((measurable_const.mul (measurable_fst.pow_const 2)).mul
          ((continuous_norm.measurable.comp measurable_snd).pow_const 2)))))
  have hae : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ ∫⁻ h in Set.Ioi (0 : ℝ),
      ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
        (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =ᵐ[volume]
      fun ξ ↦ ENNReal.ofReal A * ENNReal.ofReal (‖ξ‖ ^ (s - 2) * G ξ) :=
    (by simp [ae_iff] : ∀ᵐ ξ : EuclideanSpace ℝ (Fin 2), ξ ≠ 0).mono fun ξ hξ ↦ by
      dsimp only
      rw [show (fun h : ℝ ↦ ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
            (G ξ * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =
          fun h ↦ ENNReal.ofReal (G ξ) * ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) by
          ext h; rw [← ENNReal.ofReal_mul (hG0 ξ)]; congr 1; ring,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_Ioi_freq_weight hs0 hs2 (norm_pos_iff.mpr hξ), ← ENNReal.ofReal_mul (hG0 ξ),
        ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos (by linarith)).le)]
      congr 1; ring
  rw [lintegral_lintegral_swap hmeas_L.aemeasurable, lintegral_congr_ae hae,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

private lemma lintegral_space_gaussian_tonelli
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] {s : ℝ} (hs0 : 0 < s) :
    (∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ) =
      ENNReal.ofReal (2 ^ (s - 1) * Real.Gamma (s / 2)) * rieszEnergy s μ := by
  have hprod_eq (h : ℝ) : (∫⁻ x, ∫⁻ y, ENNReal.ofReal (h ^ (-1 - s) *
        Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ) =
      ∫⁻ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) ∂(μ.prod μ) :=
    (lintegral_prod _ (Measurable.ennreal_ofReal (Measurable.const_mul (Measurable.exp
      (((continuous_dist.measurable.pow_const 2).neg).div_const _)) _)).aemeasurable).symm
  have hmeas_R : Measurable (Function.uncurry fun h
      (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) ↦
      ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)))) :=
    Measurable.ennreal_ofReal ((measurable_fst.pow_const (-1 - s)).mul (Measurable.exp
      (((continuous_dist.comp continuous_snd).measurable.pow_const 2).neg.div
        (measurable_const.mul (measurable_fst.pow_const 2)))))
  simp_rw [hprod_eq]; rw [lintegral_lintegral_swap hmeas_R.aemeasurable]
  simp_rw [fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
    lintegral_Ioi_space_weight hs0 p.1 p.2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [rieszEnergy_eq_lintegral_prod]

private lemma lintegral_space_gaussian_ofReal
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ] {s h : ℝ} (hh : 0 < h) :
    ENNReal.ofReal (h ^ (-1 - s) * ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ := by
  have hint_xy := integrable_exp_neg_dist_sq μ μ h
  have hinner (x : EuclideanSpace ℝ (Fin 2)) :
      (∫⁻ y, ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ) =
      ENNReal.ofReal (h ^ (-1 - s)) *
        ENNReal.ofReal (∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ) := by
    have hint_y : Integrable (fun y ↦ Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) μ :=
      (integrable_const (1 : ℝ)).mono' (Continuous.aestronglyMeasurable (by fun_prop))
        (ae_of_all _ fun y ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact exp_neg_dist_sq_le_one h x y)
    rw [show (fun y ↦ ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)))) =
        fun y ↦ ENNReal.ofReal (h ^ (-1 - s)) *
          ENNReal.ofReal (Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) by
      ext y; rw [ENNReal.ofReal_mul (by positivity)],
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← ofReal_integral_eq_lintegral_ofReal hint_y (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  simp_rw [hinner, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_xy.integral_prod_left
    (ae_of_all _ fun x ↦ integral_nonneg fun y ↦ (Real.exp_pos _).le),
    ← ENNReal.ofReal_mul (by positivity)]

/-- **Mattila Lemma 12.12**: for any finite Borel measure `μ` on `EuclideanSpace ℝ (Fin 2)` and
`0 < s < 2`,
`∫⁻ ξ, ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2) =
ENNReal.ofReal (planarRieszFourierConst s) * rieszEnergy s μ`. -/
theorem rieszEnergy_eq_fourier_integral
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2) =
      ENNReal.ofReal (planarRieszFourierConst s) * rieszEnergy s μ := by
  let A : ℝ := (2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2)
  let B : ℝ := 2 ^ (s - 1) * Real.Gamma (s / 2)
  have hA_pos : 0 < A := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) μ := integrable_const 1
  have hpl_enn (h : ℝ) (hh : 0 < h) :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
          (‖measureFourierTransform μ ξ‖ ^ 2 *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ := by
    have hint_ξ := integrable_norm_sq_weightedFourierTransform_gaussian μ h1 hh
    simp only [weightedFourierTransform_one] at hint_ξ
    rw [← ofReal_integral_eq_lintegral_ofReal (hint_ξ.const_mul _)
        (ae_of_all _ fun _ ↦ by positivity), integral_const_mul,
      integral_norm_sq_measureFourierTransform_gaussian μ hh,
      ← lintegral_space_gaussian_ofReal μ hh]
    congr 1; rw [show 4 * Real.pi * h ^ (1 - s) * ((4 * Real.pi * h ^ 2)⁻¹ *
          ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) =
        (4 * Real.pi * (4 * Real.pi)⁻¹) * (h ^ (1 - s) * (h ^ 2)⁻¹) *
          ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ by ring,
      mul_inv_cancel₀ (by positivity), one_mul, show h ^ (1 - s) * (h ^ 2)⁻¹ = h ^ (-1 - s) by
        rw [← Real.rpow_natCast h 2, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]; congr 1; ring]
  have htonelli := setLIntegral_congr_fun (μ := (volume : Measure ℝ)) measurableSet_Ioi hpl_enn
  have hL := lintegral_freq_gaussian_tonelli ((continuous_measureFourierTransform μ).norm.pow 2)
    (fun _ ↦ sq_nonneg _) hs0 hs2
  dsimp only [Pi.pow_apply] at hL; rw [hL, lintegral_space_gaussian_tonelli μ hs0] at htonelli
  calc ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2)
      = (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ = ((ENNReal.ofReal A)⁻¹ * ENNReal.ofReal B) * rieszEnergy s μ := by rw [htonelli, mul_assoc]
    _ = ENNReal.ofReal (planarRieszFourierConst s) * rieszEnergy s μ := by
        congr 1; rw [planarRieszFourierConst_eq_ratio hs2, div_eq_mul_inv, mul_comm B A⁻¹,
          ENNReal.ofReal_mul (inv_nonneg.mpr hA_pos.le), ENNReal.ofReal_inv_of_pos hA_pos]

/-- When `rieszEnergy s μ < ⊤` (`0 < s < 2`), the weighted Fourier integrand
`ξ ↦ ‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2` is integrable on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem integrable_rpow_mul_norm_sq_measureFourierTransform
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hE : rieszEnergy s μ < ⊤) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2) := by
  refine ⟨((continuous_norm.measurable.pow_const (s - 2)).mul
    ((continuous_measureFourierTransform μ).norm.pow 2).measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
      ‖‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2‖ₑ) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2) from
    lintegral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]),
    rieszEnergy_eq_fourier_integral μ hs0 hs2]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE

/-- Finite real-valued version of Mattila Lemma 12.12 when `rieszEnergy s μ < ⊤`. -/
theorem integral_rpow_mul_norm_sq_measureFourierTransform
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s : ℝ} (hs0 : 0 < s) (hs2 : s < 2) (hE : rieszEnergy s μ < ⊤) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖ξ‖ ^ (s - 2) * ‖measureFourierTransform μ ξ‖ ^ 2 =
      planarRieszFourierConst s * (rieszEnergy s μ).toReal := by
  have heq := ofReal_integral_eq_lintegral_ofReal
    (integrable_rpow_mul_norm_sq_measureFourierTransform μ hs0 hs2 hE)
    (ae_of_all _ fun _ ↦ by positivity)
  rw [rieszEnergy_eq_fourier_integral μ hs0 hs2] at heq
  have hC0 : 0 ≤ planarRieszFourierConst s := (planarRieszFourierConst_pos hs0 hs2).le
  rw [← ENNReal.ofReal_toReal hE.ne, ← ENNReal.ofReal_mul hC0] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ by positivity)
    (mul_nonneg hC0 ENNReal.toReal_nonneg)).mp heq

end MattilaIdentity

/-! ### 4. Coordinate Gradient Fourier Energy Bound on ℝ² -/

section PartialFourier

/-- Coordinate derivative Fourier transform of a Borel measure `μ` on `EuclideanSpace ℝ ι`:
`(∂_j μ)^∧(ξ) = ∫ x, (-2π i x_j) * exp (-2π i ⟪x, ξ⟫) ∂μ`. -/
@[pp_nodot]
def partialFourierTransform {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    (j : ι) (ξ : EuclideanSpace ℝ ι) : ℂ :=
  ∫ x, (-2 * Real.pi * Complex.I * (x j : ℂ)) *
    Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ

/-- Definitional unfolding for `partialFourierTransform`. -/
theorem partialFourierTransform_def {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι))
    (j : ι) (ξ : EuclideanSpace ℝ ι) :
    partialFourierTransform μ j ξ =
      ∫ x, (-2 * Real.pi * Complex.I * (x j : ℂ)) *
        Complex.exp (-2 * Real.pi * Complex.I * ⟪x, ξ⟫_ℝ) ∂μ := by rfl

/-- Relating `partialFourierTransform μ j ξ` to `weightedFourierTransform μ (fun x ↦ x j) ξ`. -/
theorem partialFourierTransform_eq_mul_weightedFourierTransform {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (j : ι) (ξ : EuclideanSpace ℝ ι) :
    partialFourierTransform μ j ξ =
      (-2 * Real.pi * Complex.I) * weightedFourierTransform μ (fun x ↦ x j) ξ := by
  rw [partialFourierTransform_def, weightedFourierTransform_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)

/-- Squared norm identity `‖partialFourierTransform μ j ξ‖ ^ 2 =
4π² * ‖weightedFourierTransform μ (fun x ↦ x j) ξ‖ ^ 2`. -/
theorem norm_sq_partialFourierTransform {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) (j : ι) (ξ : EuclideanSpace ℝ ι) :
    ‖partialFourierTransform μ j ξ‖ ^ 2 =
      4 * Real.pi ^ 2 * ‖weightedFourierTransform μ (fun x ↦ x j) ξ‖ ^ 2 := by
  rw [partialFourierTransform_eq_mul_weightedFourierTransform, norm_mul, mul_pow,
    show ‖-2 * (Real.pi : ℂ) * Complex.I‖ ^ 2 = 4 * Real.pi ^ 2 by
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, abs_of_pos Real.pi_pos, mul_one, mul_pow]; norm_num]

private lemma integrable_coord_of_ball_supp {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {D : ℝ}
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ ι) D)ᶜ = 0) (j : ι) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦ x j) μ :=
  (integrable_const (max D 0)).mono'
    (PiLp.continuous_apply 2 (fun _ : ι ↦ ℝ) j).aestronglyMeasurable
    ((ae_iff.mpr hsupp).mono fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hx; rw [Real.norm_eq_abs]
      exact (PiLp.norm_apply_le x j).trans (hx.trans (le_max_left D 0)))

/-- Continuity of `partialFourierTransform μ j` when `μ` is finite and supported in a closed
ball. -/
theorem continuous_partialFourierTransform {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure μ] {D : ℝ}
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ ι) D)ᶜ = 0) (j : ι) :
    Continuous (partialFourierTransform μ j) := by
  rw [show partialFourierTransform μ j = fun ξ ↦
      (-2 * Real.pi * Complex.I) * weightedFourierTransform μ (fun x ↦ x j) ξ from
    funext fun ξ ↦ partialFourierTransform_eq_mul_weightedFourierTransform μ j ξ]
  exact continuous_const.mul
    (continuous_weightedFourierTransform μ (integrable_coord_of_ball_supp μ hsupp j))

/-- Extended-real coordinate gradient Fourier energy bound on `EuclideanSpace ℝ (Fin 2)` for
`0 < s < 2` and `μ` supported in `closedBall 0 D`. -/
theorem lintegral_rpow_mul_sum_norm_sq_partialFourierTransform_le
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s D : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D)ᶜ = 0) :
    ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * planarRieszFourierConst s * D ^ 2) * rieszEnergy s μ := by
  let A : ℝ := (2 * Real.pi) ^ (s - 1) * Real.Gamma (1 - s / 2)
  let B : ℝ := 2 ^ (s - 1) * Real.Gamma (s / 2)
  have hA_pos : 0 < A := mul_pos (by positivity) (Real.Gamma_pos_of_pos (by linarith))
  have hcoord_int := integrable_coord_of_ball_supp μ hsupp
  have hscale (h : ℝ) (hh : 0 < h) :
      (∫⁻ ξ : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
          ((∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) * ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ := by
    have heq (j : Fin 2) : (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 4 * Real.pi * h ^ (1 - s) *
          (‖partialFourierTransform μ j ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) =
        fun ξ ↦ (4 * Real.pi * h ^ (1 - s) * (4 * Real.pi ^ 2)) *
          (‖weightedFourierTransform μ (fun x ↦ x j) ξ‖ ^ 2 *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)) := by
      ext ξ; rw [norm_sq_partialFourierTransform]; ring
    have hint_j (j : Fin 2) : Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦ 4 * Real.pi *
        h ^ (1 - s) * (‖partialFourierTransform μ j ξ‖ ^ 2 *
          Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) := by
      rw [heq j]
      exact (integrable_norm_sq_weightedFourierTransform_gaussian μ (hcoord_int j) hh).const_mul _
    have hsplit (j : Fin 2) : (∫ ξ : EuclideanSpace ℝ (Fin 2), 4 * Real.pi * h ^ (1 - s) *
          (‖partialFourierTransform μ j ξ‖ ^ 2 * Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) =
        4 * Real.pi ^ 2 * (h ^ (-1 - s) *
          ∫ x, ∫ y, x j * y j * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) := by
      rw [heq j, integral_const_mul,
        integral_norm_sq_weightedFourierTransform_gaussian μ (hcoord_int j) hh,
        show 4 * Real.pi * h ^ (1 - s) * (4 * Real.pi ^ 2) * ((4 * Real.pi * h ^ 2)⁻¹ *
              ∫ x, ∫ y, x j * y j * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) =
          4 * Real.pi ^ 2 * ((4 * Real.pi * (4 * Real.pi)⁻¹) * (h ^ (1 - s) * (h ^ 2)⁻¹) *
            ∫ x, ∫ y, x j * y j * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) by ring,
        mul_inv_cancel₀ (by positivity), one_mul, show h ^ (1 - s) * (h ^ 2)⁻¹ = h ^ (-1 - s) by
          rw [← Real.rpow_natCast h 2, ← Real.rpow_neg hh.le, ← Real.rpow_add hh]; congr 1; ring]
    rw [← ofReal_integral_eq_lintegral_ofReal
        (by simp_rw [Fin.sum_univ_two, add_mul, mul_add]; exact (hint_j 0).add (hint_j 1))
        (ae_of_all _ fun _ ↦ by positivity),
      show (∫ ξ : EuclideanSpace ℝ (Fin 2), 4 * Real.pi * h ^ (1 - s) *
          ((∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2))) =
        ∑ j : Fin 2, 4 * Real.pi ^ 2 * (h ^ (-1 - s) *
          ∫ x, ∫ y, x j * y j * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) by
      simp_rw [Fin.sum_univ_two, add_mul, mul_add, integral_add (hint_j 0) (hint_j 1), hsplit]]
    have h1 : ∀ᵐ x ∂μ, ‖x‖ ≤ D := (ae_iff.mpr hsupp).mono fun x hx ↦ by
      rwa [Metric.mem_closedBall, dist_zero_right] at hx
    have hint_j_prod (j : Fin 2) : Integrable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          p.1 j * p.2 j * Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2))) (μ.prod μ) :=
      ((hcoord_int j).abs.mul_prod (hcoord_int j).abs).mono' (by
        refine ((((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp continuous_fst).mul
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j).comp continuous_snd)).mul
          (by fun_prop)).aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (by positivity) (exp_neg_dist_sq_le_one h p.1 p.2))
    have hint_xy := integrable_exp_neg_dist_sq μ μ h
    have hint_sum_prod : Integrable
        (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          (∑ j : Fin 2, p.1 j * p.2 j) * Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)))
        (μ.prod μ) := by
      simp_rw [Fin.sum_univ_two, add_mul]; exact (hint_j_prod 0).add (hint_j_prod 1)
    have hle_prod := integral_mono_ae hint_sum_prod (hint_xy.const_mul (D ^ 2)) (by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
        Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [show ∑ j : Fin 2, p.1 j * p.2 j = ⟪p.1, p.2⟫_ℝ by
        rw [PiLp.inner_apply]; simp [RCLike.inner_apply, mul_comm]]
      exact (real_inner_le_norm p.1 p.2).trans (by nlinarith [norm_nonneg p.1, norm_nonneg p.2]))
    rw [integral_const_mul, integral_prod _ hint_xy] at hle_prod
    have hRHS : ENNReal.ofReal ((4 * Real.pi ^ 2 * D ^ 2) * (h ^ (-1 - s) *
        ∫ x, ∫ y, Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ)) =
        ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) * ∫⁻ x, ∫⁻ y,
          ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ := by
      rw [ENNReal.ofReal_mul (by positivity), lintegral_space_gaussian_ofReal μ hh]
    refine (ENNReal.ofReal_le_ofReal ?_).trans_eq hRHS
    rw [← Finset.mul_sum, ← Finset.mul_sum, show (∑ j : Fin 2,
        ∫ x, ∫ y, x j * y j * Real.exp (-dist x y ^ 2 / (4 * h ^ 2)) ∂μ ∂μ) =
        ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
          (∑ j : Fin 2, p.1 j * p.2 j) *
            Real.exp (-dist p.1 p.2 ^ 2 / (4 * h ^ 2)) ∂(μ.prod μ) by
      simp_rw [Fin.sum_univ_two, ← integral_prod _ (hint_j_prod _), add_mul,
        ← integral_add (hint_j_prod 0) (hint_j_prod 1)]]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hle_prod (by positivity))
      (by positivity)).trans_eq (by ring)
  have htonelli : (∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (4 * Real.pi * h ^ (1 - s) *
          ((∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) *
            Real.exp (-4 * Real.pi ^ 2 * h ^ 2 * ‖ξ‖ ^ 2)))) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) * ∫⁻ h in Set.Ioi (0 : ℝ), ∫⁻ x, ∫⁻ y,
        ENNReal.ofReal (h ^ (-1 - s) * Real.exp (-dist x y ^ 2 / (4 * h ^ 2))) ∂μ ∂μ := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hscale)
  have hcont_G : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) := by
    simp_rw [Fin.sum_univ_two]
    exact ((continuous_partialFourierTransform μ hsupp 0).norm.pow 2).add
      ((continuous_partialFourierTransform μ hsupp 1).norm.pow 2)
  rw [lintegral_freq_gaussian_tonelli hcont_G (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hs0 hs2, lintegral_space_gaussian_tonelli μ hs0] at htonelli
  calc ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2)
      = (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal A * ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
          ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2)) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hA_pos).ne'
          ENNReal.ofReal_ne_top, one_mul]
    _ ≤ (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) *
          (ENNReal.ofReal B * rieszEnergy s μ)) := mul_le_mul_right htonelli _
    _ = ENNReal.ofReal (4 * Real.pi ^ 2 * planarRieszFourierConst s * D ^ 2) * rieszEnergy s μ := by
        rw [show (ENNReal.ofReal A)⁻¹ * (ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) *
            (ENNReal.ofReal B * rieszEnergy s μ)) = (ENNReal.ofReal (4 * Real.pi ^ 2 * D ^ 2) *
              ((ENNReal.ofReal A)⁻¹ * ENNReal.ofReal B)) * rieszEnergy s μ by ring]
        congr 1; rw [planarRieszFourierConst_eq_ratio hs2, div_eq_mul_inv, mul_comm B A⁻¹,
          ← ENNReal.ofReal_inv_of_pos hA_pos, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- Integrability of `ξ ↦ ‖ξ‖ ^ (s - 2) * ∑ j, ‖partialFourierTransform μ j ξ‖ ^ 2` for a finite
Borel measure `μ` supported in `closedBall 0 D` with `rieszEnergy s μ < ⊤`. -/
theorem integrable_rpow_mul_sum_norm_sq_partialFourierTransform
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s D : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D)ᶜ = 0)
    (hE : rieszEnergy s μ < ⊤) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) := by
  have hcont : Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) := by
    simp_rw [Fin.sum_univ_two]
    exact ((continuous_partialFourierTransform μ hsupp 0).norm.pow 2).add
      ((continuous_partialFourierTransform μ hsupp 1).norm.pow 2)
  refine ⟨((continuous_norm.measurable.pow_const (s - 2)).mul
    hcont.measurable).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, show (∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
      ‖‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2‖ₑ) =
      ∫⁻ ξ : EuclideanSpace ℝ (Fin 2),
        ENNReal.ofReal (‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2) from
    lintegral_congr_ae (ae_of_all _ fun ξ ↦ by
      dsimp only; rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))])]
  exact (lintegral_rpow_mul_sum_norm_sq_partialFourierTransform_le μ hs0 hs2 hsupp).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hE)

/-- **Coordinate Gradient Fourier Energy Bound**: for any finite Borel measure `μ` on
`EuclideanSpace ℝ (Fin 2)` supported in `Metric.closedBall 0 D` with `rieszEnergy s μ < ⊤` and
`0 < s < 2`,
`∫ ξ, ‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2 ≤
4 * π ^ 2 * planarRieszFourierConst s * D ^ 2 * (rieszEnergy s μ).toReal`. -/
theorem integral_rpow_mul_sum_norm_sq_partialFourierTransform_le
    (μ : Measure (EuclideanSpace ℝ (Fin 2))) [IsFiniteMeasure μ]
    {s D : ℝ} (hs0 : 0 < s) (hs2 : s < 2)
    (hsupp : μ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) D)ᶜ = 0)
    (hE : rieszEnergy s μ < ⊤) :
    ∫ ξ : EuclideanSpace ℝ (Fin 2),
        ‖ξ‖ ^ (s - 2) * ∑ j : Fin 2, ‖partialFourierTransform μ j ξ‖ ^ 2 ≤
      4 * Real.pi ^ 2 * planarRieszFourierConst s * D ^ 2 * (rieszEnergy s μ).toReal := by
  have hle := lintegral_rpow_mul_sum_norm_sq_partialFourierTransform_le μ hs0 hs2 hsupp
  rw [← ofReal_integral_eq_lintegral_ofReal
    (integrable_rpow_mul_sum_norm_sq_partialFourierTransform μ hs0 hs2 hsupp hE)
    (ae_of_all _ fun _ ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)),
    ← ENNReal.ofReal_toReal hE.ne] at hle
  have hC0 : 0 ≤ 4 * Real.pi ^ 2 * planarRieszFourierConst s * D ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (planarRieszFourierConst_pos hs0 hs2).le) (sq_nonneg D)
  rw [← ENNReal.ofReal_mul hC0] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC0 ENNReal.toReal_nonneg)).mp hle

end PartialFourier

/-! ### 5. Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete positivity witness for `planarRieszFourierConst` at `s = 1 / 2`. -/
theorem planarRieszFourierConst_pos_witness : 0 < planarRieszFourierConst (1 / 2) :=
  planarRieszFourierConst_pos (by norm_num) (by norm_num)

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`: Lebesgue measure restricted to
the closed unit ball has finite, strictly positive Riesz $s$-energy for every `0 ≤ s < 2`. -/
theorem rieszEnergy_volume_closedBall_pos_and_lt_top {s : ℝ} (hs0 : 0 ≤ s) (hs2 : s < 2) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)
    0 < rieszEnergy s μ ∧ rieszEnergy s μ < ⊤ := by
  intro μ
  have hfin : IsFiniteMeasure μ := by
    rw [isFiniteMeasure_iff, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact measure_closedBall_lt_top
  let C : ℝ := (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1)).toReal
  have hC : 0 < C := ENNReal.toReal_pos
    (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne' measure_closedBall_lt_top.ne
  refine ⟨rieszEnergy_pos hs0 (by
      rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
      exact (Metric.measure_closedBall_pos volume 0 zero_lt_one).ne'),
    rieszEnergy_lt_top_of_ball_bound μ hs0 hs2 hC fun x r hr ↦ (Measure.restrict_le_self _).trans_eq
      (by rw [Measure.addHaar_closedBall' volume x hr.le, finrank_euclideanSpace_fin, Real.rpow_two,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal measure_closedBall_lt_top.ne, mul_comm])⟩

end Witnesses

end MeasureTheory
