module

public import PaperLib.Probability.AntiConcentration.LeastCommonDenom
public import PaperLib.Probability.AntiConcentration.KolmogorovRogozin

import PaperLib.Order.Chain.SymmetricChain
import TauCeti.Probability.Quantile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Kesten's Point-Concentration Inequality

Pointwise anti-concentration bounds for sums of independent real-valued random variables under
standard Lean axioms:
1. **Point concentration `levyConc X P 0`**: characterization as `⨆ x, P.real {ω | X ω = x}`,
   invariance under almost everywhere equality, pushforward laws, and nonzero scaling, plus the
   tightness-and-compactness interval reduction `exists_pos_levyConcInterval_le_single` and
   `exists_pos_levyConcInterval_le`.
2. **Fourier point-probability bound for uniform discrete sums**: explicit bound
   `card_filter_sum_fin_eq_le` for the cardinality of solutions in `Fin m → Fin N` to
   `∑ i, (k i : ℕ) = s` with constant `kestenFourierConst = √2 * π + 2`.
3. **Kesten's point-concentration theorem**: the bound
   `levyConc (∑ i, X i) P 0 ≤ kestenPointConst * (p / √((1 - p) * m))` for `1 ≤ m` and
   `0 < p < 1`, together with the existential universal-constant form and the atomless case
   `p = 0`.
4. **Non-vacuity and sharpness witnesses**: uniform Rademacher witness (`m = 2`), boundary
   witnesses (`p = 1`, `m = 0`), and interior `p → 1⁻` Bernoulli sharpness of `(1 - p)^{-1/2}`.

## Main declarations

* `ProbabilityTheory.levyConc_zero_eq_iSup`,
  `ProbabilityTheory.measureReal_eq_le_levyConc_zero`,
  `ProbabilityTheory.levyConc_zero_le_of_forall`,
  `ProbabilityTheory.levyConc_zero_congr_ae`,
  `ProbabilityTheory.levyConc_zero_id_map`,
  `ProbabilityTheory.levyConc_zero_congr_map`,
  `ProbabilityTheory.IdentDistrib.levyConc_zero_eq`,
  `ProbabilityTheory.levyConc_zero_const_mul`,
  `ProbabilityTheory.exists_pos_levyConcInterval_le_single`,
  `ProbabilityTheory.exists_pos_levyConcInterval_le`.
* `ProbabilityTheory.kestenFourierConst`,
  `ProbabilityTheory.kestenFourierConst_pos`,
  `ProbabilityTheory.card_filter_sum_fin_eq_le`.
* `ProbabilityTheory.kestenPointConst`,
  `ProbabilityTheory.kestenPointConst_pos`,
  `ProbabilityTheory.iIndepFun.levyConc_zero_sum_le`,
  `ProbabilityTheory.exists_kesten_point_anticoncentration`,
  `ProbabilityTheory.iIndepFun.levyConc_zero_sum_eq_zero`.
* `ProbabilityTheory.kestenPoint_rademacher_fin2_witness`,
  `ProbabilityTheory.kestenPoint_sharpness_witnesses`.
-/

public section
noncomputable section

open Filter Finset Function MeasureTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Point concentration `levyConc X P 0` API -/

section LevyConcZero

variable {Ω : Type*} [MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma setOf_abs_sub_le_zero_eq (X : Ω → ℝ) (x : ℝ) :
    {ω | |X ω - x| ≤ 0} = {ω | X ω = x} := by
  ext ω; simp [abs_nonpos_iff, sub_eq_zero]

/-- Characterization of point concentration `levyConc X P 0` as the supremum of point masses
`P.real {ω | X ω = x}`. -/
theorem levyConc_zero_eq_iSup (X : Ω → ℝ) (P : Measure Ω) :
    levyConc X P 0 = ⨆ x : ℝ, P.real {ω | X ω = x} := by
  simp_rw [levyConc_def, setOf_abs_sub_le_zero_eq]

/-- Every point mass `P.real {ω | X ω = x}` is bounded by `levyConc X P 0`. -/
theorem measureReal_eq_le_levyConc_zero (X : Ω → ℝ) (P : Measure Ω) [IsFiniteMeasure P] (x : ℝ) :
    P.real {ω | X ω = x} ≤ levyConc X P 0 := by
  simpa only [setOf_abs_sub_le_zero_eq] using measureReal_abs_sub_le_levyConc X P 0 x

/-- Pointwise upper bound criterion for `levyConc X P 0`. -/
theorem levyConc_zero_le_of_forall {X : Ω → ℝ} {P : Measure Ω} {b : ℝ}
    (h : ∀ x : ℝ, P.real {ω | X ω = x} ≤ b) : levyConc X P 0 ≤ b := by
  refine levyConc_le_of_forall fun x ↦ ?_
  rw [setOf_abs_sub_le_zero_eq]; exact h x

/-- If `X =ᵐ[P] Y`, then `levyConc X P 0 = levyConc Y P 0`. -/
theorem levyConc_zero_congr_ae {X Y : Ω → ℝ} {P : Measure Ω} (hXY : X =ᵐ[P] Y) :
    levyConc X P 0 = levyConc Y P 0 := by
  rw [levyConc_eq_levyConcInterval, levyConc_eq_levyConcInterval, mul_zero]
  exact levyConcInterval_congr_ae hXY 0

/-- Pushforward-law representation: `levyConc id (P.map X) 0 = levyConc X P 0`. -/
theorem levyConc_zero_id_map {X : Ω → ℝ} {P : Measure Ω} (hX : AEMeasurable X P) :
    levyConc id (P.map X) 0 = levyConc X P 0 := by
  rw [levyConc_eq_levyConcInterval, levyConc_eq_levyConcInterval, mul_zero]
  exact levyConcInterval_id_map hX 0

/-- Nonzero scalar multiplication leaves point concentration `levyConc X P 0` unchanged. -/
theorem levyConc_zero_const_mul (X : Ω → ℝ) (P : Measure Ω) {c : ℝ} (hc : c ≠ 0) :
    levyConc (fun ω ↦ c * X ω) P 0 = levyConc X P 0 := by
  rw [levyConc_const_mul X P hc 0, zero_div]

end LevyConcZero

section LevyConcZeroLaw

/-- Distribution invariance for point concentration: almost everywhere measurable random variables
with identical pushforward laws have equal `levyConc · · 0`. -/
theorem levyConc_zero_congr_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y Q) (hmap : P.map X = Q.map Y) :
    levyConc X P 0 = levyConc Y Q 0 := by
  rw [← levyConc_zero_id_map hX, hmap, levyConc_zero_id_map hY]

/-- Identically distributed random variables have equal point concentration `levyConc · · 0`. -/
theorem IdentDistrib.levyConc_zero_eq {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {X : Ω → ℝ} {Y : Ω' → ℝ} {P : Measure Ω} {Q : Measure Ω'}
    (h : IdentDistrib X Y P Q) : levyConc X P 0 = levyConc Y Q 0 :=
  levyConc_zero_congr_map h.aemeasurable_fst h.aemeasurable_snd h.map_eq

/-- For a single almost everywhere measurable real random variable on a probability space, any
strict upper bound `levyConc X P 0 < b` persists for `levyConcInterval X P L ≤ b` at a
sufficiently small positive interval length `L > 0`. -/
theorem exists_pos_levyConcInterval_le_single {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {b : ℝ}
    (hb : levyConc X P 0 < b) : ∃ L > 0, levyConcInterval X P L ≤ b := by
  let μ : Measure ℝ := P.map X
  have hμ : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hb_pos : 0 < b := (levyConc_nonneg X P 0).trans_lt hb
  by_contra hnot
  push Not at hnot
  let A : ℕ → Set ℝ := fun n ↦ (Set.Icc (-(n : ℝ)) (n : ℝ))ᶜ
  have hA_anti : Antitone A := fun m n hmn x hx hmem ↦ hx (Set.Icc_subset_Icc
    (neg_le_neg (Nat.cast_le.mpr hmn)) (Nat.cast_le.mpr hmn) hmem)
  have hA_meas : ∀ n, NullMeasurableSet (A n) μ := fun _ ↦
    measurableSet_Icc.compl.nullMeasurableSet
  have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
    ext x; simp only [Set.mem_iInter, A, Set.mem_compl_iff, Set.mem_Icc, Set.mem_empty_iff_false,
      iff_false, not_forall, not_not]
    obtain ⟨n, hn⟩ := exists_nat_ge |x|
    exact ⟨n, neg_le_of_abs_le hn, le_of_abs_le hn⟩
  have hA_tend : Tendsto (fun n : ℕ ↦ μ.real (A n)) atTop (𝓝 0) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hA_meas hA_anti ⟨0, measure_ne_top μ _⟩
    rw [hA_inter, measure_empty] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  obtain ⟨R, hR⟩ := (hA_tend.eventually_lt_const hb_pos).exists
  let L : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hL_pos : ∀ n, 0 < L n := fun n ↦ by dsimp [L]; positivity
  have hL_le_one : ∀ n, L n ≤ 1 := fun n ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have h_gt : ∀ n : ℕ, ∃ a : ℝ, b < μ.real (Set.Icc a (a + L n)) := fun n ↦ by
    have h1 := hnot (L n) (hL_pos n)
    rw [← levyConcInterval_id_map hX, levyConcInterval_def] at h1
    obtain ⟨a, ha⟩ := exists_lt_of_lt_ciSup h1
    dsimp only [id] at ha; rw [Set.ofPred_mem_eq] at ha; exact ⟨a, ha⟩
  choose a ha using h_gt
  have ha_mem : ∀ n : ℕ, a n ∈ Set.Icc (-(R : ℝ) - 1) ((R : ℝ) + 1) := fun n ↦ by
    by_contra hmem
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hmem
    have hsub : Set.Icc (a n) (a n + L n) ⊆ A R := fun y hy ↦ by
      simp only [A, Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
      rcases hmem with hlt | hgt
      · left; linarith [hy.2, hL_le_one n]
      · right; linarith [hy.1]
    have hle := (ha n).trans_le (measureReal_mono hsub)
    linarith [hle, hR]
  obtain ⟨x₀, -, φ, hφ_mono, hφ_lim⟩ :=
    (isCompact_Icc : IsCompact (Set.Icc (-(R : ℝ) - 1) ((R : ℝ) + 1))).tendsto_subseq ha_mem
  have hL_lim : Tendsto (fun n ↦ L (φ n)) atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add
      tendsto_const_nhds)).comp hφ_mono.tendsto_atTop
  let S : ℕ → Set ℝ := fun k ↦ Set.Icc (x₀ - ((k : ℝ) + 1)⁻¹) (x₀ + ((k : ℝ) + 1)⁻¹)
  have hS_ge : ∀ k : ℕ, b ≤ μ.real (S k) := fun k ↦ by
    have hδ : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ / 2 := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hφ_lim _ hδ
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp (hL_lim.eventually_lt_const hδ)
    let n := max N₁ N₂
    have hn1 : |a (φ n) - x₀| < ((k : ℝ) + 1)⁻¹ / 2 := by
      simpa [Real.dist_eq] using hN₁ n (le_max_left _ _)
    have hn2 : L (φ n) < ((k : ℝ) + 1)⁻¹ / 2 := hN₂ n (le_max_right _ _)
    have hsub : Set.Icc (a (φ n)) (a (φ n) + L (φ n)) ⊆ S k := fun y hy ↦
      ⟨by linarith [(abs_lt.mp hn1).1, hy.1], by linarith [(abs_lt.mp hn1).2, hy.2]⟩
    exact ((ha (φ n)).trans_le (measureReal_mono hsub)).le
  have hS_anti : Antitone S := fun j k hjk ↦
    have hinv : ((k : ℝ) + 1)⁻¹ ≤ ((j : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hjk])
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hS_meas : ∀ k, NullMeasurableSet (S k) μ := fun _ ↦ measurableSet_Icc.nullMeasurableSet
  have hS_inter : (⋂ k : ℕ, S k) = {x₀} := by
    ext y; simp only [Set.mem_iInter, S, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · intro hy; refine eq_of_abs_sub_le_all fun ε hε ↦ ?_
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      have hk' : ((k : ℝ) + 1)⁻¹ < ε := by simpa [one_div] using hk
      exact abs_sub_le_iff.mpr ⟨by linarith [(hy k).2], by linarith [(hy k).1]⟩
    · rintro rfl k; have hk : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
      exact ⟨by linarith, by linarith⟩
  have hS_tend : Tendsto (fun k : ℕ ↦ μ.real (S k)) atTop (𝓝 (μ.real {x₀})) := by
    have ht := MeasureTheory.tendsto_measure_iInter_atTop hS_meas hS_anti ⟨0, measure_ne_top μ _⟩
    rw [hS_inter] at ht
    simpa [measureReal_def, Function.comp_def] using
      (ENNReal.tendsto_toReal (measure_ne_top μ {x₀})).comp ht
  have hb_le_pt : b ≤ μ.real {x₀} := ge_of_tendsto hS_tend (Eventually.of_forall hS_ge)
  have hpt_le : μ.real {x₀} ≤ levyConc X P 0 := by
    rw [← levyConc_zero_id_map hX]; exact measureReal_eq_le_levyConc_zero id μ x₀
  linarith

/-- Uniform interval reduction for finitely many almost everywhere measurable random variables on a
probability space: if `levyConc (X i) P 0 < b` for all `i : Fin m`, there exists a single
positive interval length `L > 0` with `levyConcInterval (X i) P L ≤ b` for all `i`. -/
theorem exists_pos_levyConcInterval_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {m : ℕ} {X : Fin m → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P)
    {b : ℝ} (hb : ∀ i, levyConc (X i) P 0 < b) :
    ∃ L > 0, ∀ i, levyConcInterval (X i) P L ≤ b := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨1, one_pos, fun i ↦ Fin.elim0 i⟩
  · have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    choose L hL_pos hL_le using fun i ↦ exists_pos_levyConcInterval_le_single P (hX i) (hb i)
    let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
    refine ⟨Lmin, ?_, fun i ↦ ?_⟩
    · change 0 < Finset.univ.inf' Finset.univ_nonempty L
      rw [Finset.lt_inf'_iff]; exact fun i _ ↦ hL_pos i
    · exact (levyConcInterval_mono (X i) P (Finset.inf'_le L (Finset.mem_univ i))).trans (hL_le i)

end LevyConcZeroLaw

/-! ### 2. Fourier point-probability bound for uniform discrete sums -/

section DiscreteFourierBound

/-- Explicit constant `√2 * π + 2` in the Fourier point-probability bound for uniform sums on
`(Fin m → Fin N)`. -/
def kestenFourierConst : ℝ := Real.sqrt 2 * Real.pi + 2

/-- Definitional expansion of `ProbabilityTheory.kestenFourierConst`. -/
theorem kestenFourierConst_def : kestenFourierConst = Real.sqrt 2 * Real.pi + 2 := by rfl

/-- `kestenFourierConst` is strictly positive. -/
theorem kestenFourierConst_pos : 0 < kestenFourierConst := by
  rw [kestenFourierConst_def]; positivity

private lemma intervalIntegral_cexp_int_mul_I (n : ℤ) :
    ∫ t in (-Real.pi)..Real.pi, Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      ↓reduceIte, Complex.real_smul, mul_one]
    push_cast; ring
  · simp only [hn, ↓reduceIte]
    let c : ℂ := (n : ℂ) * Complex.I
    have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
    let F : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * (t : ℂ))
    have hderiv : ∀ t ∈ Set.uIcc (-Real.pi) Real.pi,
        HasDerivAt F (Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) t := by
      intro t _
      have ht : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have hct : HasDerivAt (fun x : ℝ ↦ c * (x : ℂ)) c t := by
        simpa using ht.const_mul c
      have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (c * (x : ℂ)))
          (Complex.exp (c * (t : ℂ)) * c) t := (Complex.hasDerivAt_exp (c * (t : ℂ))).comp t hct
      have hF : HasDerivAt F (c⁻¹ * (Complex.exp (c * (t : ℂ)) * c)) t := hexp.const_mul c⁻¹
      convert hF using 1
      rw [mul_comm (Complex.exp (c * (t : ℂ))) c, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
      congr 1; dsimp [c]; ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
        volume (-Real.pi) Real.pi :=
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp_eq : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [c]; push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp [F, hexp_eq]

private lemma sum_fin_cast (N : ℕ) :
    ∑ j : Fin N, (j : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma sum_fin_cast_sq (N : ℕ) :
    ∑ j : Fin N, (j : ℝ) ^ 2 = (N : ℝ) * ((N : ℝ) - 1) * (2 * (N : ℝ) - 1) / 6 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]; push_cast; ring

private lemma sum_fin_cast_sub_sq (N : ℕ) :
    ∑ j : Fin N, ∑ k : Fin N, ((j : ℝ) - (k : ℝ)) ^ 2 =
      (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 6 := by
  have hexp (j k : Fin N) :
      ((j : ℝ) - (k : ℝ)) ^ 2 = (j : ℝ) ^ 2 - 2 * ((j : ℝ) * (k : ℝ)) + (k : ℝ) ^ 2 := by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_fin_cast, sum_fin_cast_sq]
  ring

private lemma uniformCharFun_norm_sq {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)‖ ^ 2 =
      1 - (2 / (N : ℝ) ^ 2) *
        ∑ j : Fin N, ∑ k : Fin N, Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : ℂ := ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)
  have hS_re : S.re = ∑ k : Fin N, Real.cos ((k : ℝ) * t) := by
    dsimp [S]; rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : ((k : ℕ) : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_ofReal_mul_I_re]
  have hS_im : S.im = ∑ k : Fin N, Real.sin ((k : ℝ) * t) := by
    dsimp [S]; rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hz : ((k : ℕ) : ℂ) * (t : ℂ) * Complex.I = (((k : ℝ) * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hz, Complex.exp_ofReal_mul_I_im]
  have hS_sq : ‖S‖ ^ 2 = ∑ j : Fin N, ∑ k : Fin N, Real.cos (((j : ℝ) - (k : ℝ)) * t) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hS_re, hS_im,
      sq, Finset.sum_mul_sum, sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [sub_mul, Real.cos_sub]
  have hcos_sin (j k : Fin N) :
      Real.cos (((j : ℝ) - (k : ℝ)) * t) = 1 - 2 * Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 := by
    have h1 := Real.cos_two_mul (((j : ℝ) - (k : ℝ)) * t / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at h1
    linarith [Real.sin_sq_add_cos_sq (((j : ℝ) - (k : ℝ)) * t / 2)]
  have hS_sq' : ‖S‖ ^ 2 = (N : ℝ) ^ 2 -
      2 * ∑ j : Fin N, ∑ k : Fin N, Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 := by
    rw [hS_sq]; simp_rw [hcos_sin, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  have hnorm_inv : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by
    rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm_inv, mul_pow, hS_sq', inv_pow, mul_sub,
    inv_mul_cancel₀ (pow_ne_zero 2 hN0), ← mul_assoc, div_eq_mul_inv,
    mul_comm ((N : ℝ) ^ 2)⁻¹ 2]

private lemma uniformCharFun_norm_neg {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * ((-t : ℝ) : ℂ) * Complex.I)‖ =
      ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)‖ := by
  have hsq :
      ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * ((-t : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
        ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [uniformCharFun_norm_sq hN (-t), uniformCharFun_norm_sq hN t]
    congr 2; refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show ((j : ℝ) - (k : ℝ)) * (-t) / 2 = -(((j : ℝ) - (k : ℝ)) * t / 2) by ring,
      Real.sin_neg, neg_sq]
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.ge (norm_nonneg _))

private lemma uniformCharFun_norm_tail_le {N : ℕ} (hN : 2 ≤ N) {t : ℝ}
    (ht_lo : Real.pi / N ≤ t) (ht_hi : t ≤ Real.pi) :
    ‖(N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)‖ ≤
      Real.pi / ((N : ℝ) * t) := by
  have hN_pos : (0 : ℝ) < N := by positivity
  have ht_pos : 0 < t := lt_of_lt_of_le (div_pos Real.pi_pos hN_pos) ht_lo
  let z : ℂ := Complex.exp ((t : ℂ) * Complex.I)
  let S : ℂ := ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)
  have hS_geom : (z - 1) * S = z ^ N - 1 := by
    have hpow : S = ∑ k ∈ Finset.range N, z ^ k := by
      dsimp [S, z]
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ Complex.exp ((k : ℂ) * (t : ℂ) * Complex.I))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Complex.exp_nat_mul]; congr 1; ring
    rw [hpow, mul_geom_sum]
  have hnorm_num : ‖z ^ N - 1‖ ≤ 2 := by
    have hz_norm : ‖z ^ N‖ = 1 := by
      dsimp [z]; rw [← Complex.exp_nat_mul]
      have hz' : (N : ℂ) * ((t : ℂ) * Complex.I) = (((N : ℝ) * t : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hz', Complex.norm_exp_ofReal_mul_I]
    calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hz_norm, norm_one]; norm_num
  have hnorm_den : ‖z - 1‖ = 2 * |Real.sin (t / 2)| := by
    have hsq : ‖z - 1‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
      have hz_re : (z - 1).re = Real.cos t - 1 := by
        dsimp [z]; simp [Complex.exp_ofReal_mul_I_re]
      have hz_im : (z - 1).im = Real.sin t := by
        dsimp [z]; simp [Complex.exp_ofReal_mul_I_im]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, hz_re, hz_im, mul_pow,
        sq_abs]
      have hcos_t : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
        have h1 := Real.cos_two_mul (t / 2)
        rw [mul_div_cancel₀ _ two_ne_zero] at h1
        linarith [Real.sin_sq_add_cos_sq (t / 2)]
      have h2 := Real.sin_sq_add_cos_sq t
      linarith [hcos_t, h2]
    exact le_antisymm (le_of_sq_le_sq hsq.le (by positivity))
      (le_of_sq_le_sq hsq.ge (norm_nonneg _))
  have hsin_lb : t / Real.pi ≤ |Real.sin (t / 2)| := by
    have ht2_nonneg : 0 ≤ t / 2 := by positivity
    have ht2_le : t / 2 ≤ Real.pi / 2 := by linarith
    have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi ht2_nonneg (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hsin_nonneg]
    have hj := Real.mul_le_sin ht2_nonneg ht2_le
    refine le_trans (le_of_eq ?_) hj
    ring
  have hden_lb : 2 * t / Real.pi ≤ ‖z - 1‖ := by
    rw [hnorm_den, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hsin_lb zero_le_two
  have hS_le : ‖S‖ ≤ Real.pi / t := by
    have hprod : (2 * t / Real.pi) * ‖S‖ ≤ 2 :=
      (mul_le_mul_of_nonneg_right hden_lb (norm_nonneg _)).trans
        (by rw [← norm_mul, hS_geom]; exact hnorm_num)
    rw [le_div_iff₀ ht_pos]
    have hpi : (2 * t / Real.pi) * (Real.pi / 2) = t := by field_simp [Real.pi_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_right hprod
      (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 2))]
  have hnorm_inv : ‖((N : ℂ)⁻¹)‖ = (N : ℝ)⁻¹ := by rw [norm_inv, Complex.norm_natCast]
  rw [norm_mul, hnorm_inv]
  calc (N : ℝ)⁻¹ * ‖S‖ ≤ (N : ℝ)⁻¹ * (Real.pi / t) :=
        mul_le_mul_of_nonneg_left hS_le (inv_nonneg.mpr hN_pos.le)
    _ = Real.pi / ((N : ℝ) * t) := by ring

private lemma intervalIntegral_inv_pow_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {m : ℕ} (hm : 2 ≤ m) :
    ∫ t in a..b, (t ^ m)⁻¹ ≤ ((m - 1 : ℝ) * a ^ (m - 1))⁻¹ := by
  let k : ℕ := m - 1
  have hk_pos : 1 ≤ k := by omega
  have hk_real : (k : ℝ) = (m : ℝ) - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
  have hk_ne : (k : ℝ) ≠ 0 := by positivity
  let F : ℝ → ℝ := fun t ↦ -((k : ℝ) * t ^ k)⁻¹
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F ((t ^ m)⁻¹) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ ht).1
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ k) ((k : ℝ) * t ^ (k - 1)) t := hasDerivAt_pow k t
    have hmul : HasDerivAt (fun x : ℝ ↦ (k : ℝ) * x ^ k) ((k : ℝ) * ((k : ℝ) * t ^ (k - 1))) t :=
      hpow.const_mul (k : ℝ)
    have hden_ne : (k : ℝ) * t ^ k ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero k ht_ne)
    have hinv := (hmul.inv hden_ne).neg
    convert hinv using 1
    have hm_eq : m = k + 1 := by omega
    rw [hm_eq, neg_div, neg_neg]
    have hpow_eq : (t ^ k) ^ 2 = t ^ (k - 1) * t ^ (k + 1) := by
      rw [← pow_add, show k - 1 + (k + 1) = 2 * k by omega, two_mul, pow_add, sq]
    rw [mul_pow, hpow_eq]
    field_simp [hk_ne, ht_ne, pow_ne_zero (k - 1) ht_ne]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ m)⁻¹) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuous_pow m).continuousOn fun t ht ↦ ?_
    have ht_pos : 0 < t := lt_of_lt_of_le ha (Set.uIcc_of_le hab ▸ ht).1
    exact pow_ne_zero m ht_pos.ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]
  have hb_pos : 0 < b := ha.trans_le hab
  have hnonneg : 0 ≤ ((k : ℝ) * b ^ k)⁻¹ := by positivity
  rw [← hk_real]; linarith

/-- **Fourier point-probability bound for uniform discrete sums.** For `N ≥ 2`, `m ≥ 2`, and any
target sum `s : ℕ`, the fraction of tuples `k : Fin m → Fin N` with `∑ i, (k i : ℕ) = s` is at
most `kestenFourierConst / (N * √m)`. -/
theorem card_filter_sum_fin_eq_le {N m : ℕ} (hN : 2 ≤ N) (hm : 2 ≤ m) (s : ℕ) :
    ((Finset.univ.filter fun k : Fin m → Fin N ↦ ∑ i, (k i : ℕ) = s).card : ℝ) /
        (N : ℝ) ^ m ≤
      kestenFourierConst / ((N : ℝ) * Real.sqrt m) := by
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < N := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  let φ : ℝ → ℂ := fun t ↦
    (N : ℂ)⁻¹ * ∑ k : Fin N, Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)
  let A : Finset (Fin m → Fin N) := Finset.univ.filter fun k : Fin m → Fin N ↦ ∑ i, (k i : ℕ) = s
  have hinv_id :
      ∫ t in (-Real.pi)..Real.pi, (φ t) ^ m * Complex.exp (-((s : ℂ) * (t : ℂ) * Complex.I)) =
        ((N : ℂ)⁻¹ ^ m * ((A.card : ℂ) * (2 * Real.pi : ℂ))) := by
    have hexpand (t : ℝ) :
        (φ t) ^ m * Complex.exp (-((s : ℂ) * (t : ℂ) * Complex.I)) =
          ∑ k : Fin m → Fin N, (N : ℂ)⁻¹ ^ m *
            Complex.exp (((((∑ i : Fin m, (k i : ℕ) : ℕ) : ℤ) - (s : ℤ) : ℤ) : ℂ) *
              (t : ℂ) * Complex.I) := by
      dsimp [φ]
      rw [mul_pow, Finset.sum_pow' (Finset.univ : Finset (Fin N))
        (fun k ↦ Complex.exp (((k : ℕ) : ℂ) * (t : ℂ) * Complex.I)) m]
      have hcard : Fintype.piFinset (fun _ : Fin m ↦ (Finset.univ : Finset (Fin N))) =
          (Finset.univ : Finset (Fin m → Fin N)) := by
        ext k; simp
      rw [hcard, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [mul_assoc, ← Complex.exp_sum, ← Complex.exp_add]
      congr 1; apply congrArg Complex.exp
      push_cast; rw [← Finset.sum_mul, ← Finset.sum_mul]; ring
    simp_rw [hexpand]
    have hint_k (k : Fin m → Fin N) :
        IntervalIntegrable (fun t : ℝ ↦ (N : ℂ)⁻¹ ^ m *
            Complex.exp (((((∑ i : Fin m, (k i : ℕ) : ℕ) : ℤ) - (s : ℤ) : ℤ) : ℂ) *
              (t : ℂ) * Complex.I))
          volume (-Real.pi) Real.pi :=
      Continuous.intervalIntegrable (by fun_prop) _ _
    rw [intervalIntegral.integral_finsetSum (fun k _ ↦ hint_k k)]
    have hterm (k : Fin m → Fin N) :
        ∫ t in (-Real.pi)..Real.pi, (N : ℂ)⁻¹ ^ m *
            Complex.exp (((((∑ i : Fin m, (k i : ℕ) : ℕ) : ℤ) - (s : ℤ) : ℤ) : ℂ) *
              (t : ℂ) * Complex.I) =
          if k ∈ A then (N : ℂ)⁻¹ ^ m * (2 * Real.pi : ℂ) else 0 := by
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral_cexp_int_mul_I (((∑ i : Fin m, (k i : ℕ) : ℕ) : ℤ) - (s : ℤ))]
      have hiff : (((∑ i : Fin m, (k i : ℕ) : ℕ) : ℤ) - (s : ℤ) = 0) ↔ k ∈ A := by
        simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero, Nat.cast_inj]
      simp only [hiff]; split_ifs <;> simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    ring
  have hnorm_lhs :
      ((A.card : ℝ) / (N : ℝ) ^ m) * (2 * Real.pi) ≤
        ∫ t in (-Real.pi)..Real.pi, ‖φ t‖ ^ m := by
    have hrhs_norm :
        ‖((N : ℂ)⁻¹ ^ m * ((A.card : ℂ) * (2 * Real.pi : ℂ)))‖ =
          ((A.card : ℝ) / (N : ℝ) ^ m) * (2 * Real.pi) := by
      have hcast : ((N : ℂ)⁻¹ ^ m * ((A.card : ℂ) * (2 * Real.pi : ℂ))) =
          ((((A.card : ℝ) / (N : ℝ) ^ m) * (2 * Real.pi) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hint_eq :
        ∫ t in (-Real.pi)..Real.pi, ‖(φ t) ^ m * Complex.exp (-((s : ℂ) * (t : ℂ) * Complex.I))‖ =
          ∫ t in (-Real.pi)..Real.pi, ‖φ t‖ ^ m := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hcexp : Complex.exp (-((s : ℂ) * (t : ℂ) * Complex.I)) =
          Complex.exp (((-(s : ℝ) * t : ℝ) : ℂ) * Complex.I) := by
        apply congrArg Complex.exp; push_cast; ring
      rw [norm_mul, norm_pow, hcexp, Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [← hrhs_norm, ← hinv_id, ← hint_eq]
    exact intervalIntegral.norm_integral_le_integral_norm (by linarith [Real.pi_pos])
  have hφ_cont : Continuous (fun t : ℝ ↦ ‖φ t‖ ^ m) := by
    dsimp [φ]; fun_prop
  have hint_φ : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ ‖φ t‖ ^ m) volume a b :=
    fun a b ↦ hφ_cont.intervalIntegrable a b
  have hsplit :
      ∫ t in (-Real.pi)..Real.pi, ‖φ t‖ ^ m =
        (∫ t in (-Real.pi)..(-Real.pi / N), ‖φ t‖ ^ m) +
          (∫ t in (-Real.pi / N)..(Real.pi / N), ‖φ t‖ ^ m) +
          (∫ t in (Real.pi / N)..Real.pi, ‖φ t‖ ^ m) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_φ (-Real.pi) (Real.pi / N)) (hint_φ (Real.pi / N) Real.pi),
      ← intervalIntegral.integral_add_adjacent_intervals
          (hint_φ (-Real.pi) (-Real.pi / N)) (hint_φ (-Real.pi / N) (Real.pi / N))]
  have hsymm_tail :
      ∫ t in (-Real.pi)..(-Real.pi / N), ‖φ t‖ ^ m =
        ∫ t in (Real.pi / N)..Real.pi, ‖φ t‖ ^ m := by
    have hcomp := intervalIntegral.integral_comp_neg (fun t ↦ ‖φ t‖ ^ m)
      (a := -Real.pi) (b := -Real.pi / N)
    rw [neg_neg, show -(-Real.pi / (N : ℝ)) = Real.pi / N by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [φ]; rw [uniformCharFun_norm_neg hN1 t]
  have hmid_bound :
      ∫ t in (-Real.pi / N)..(Real.pi / N), ‖φ t‖ ^ m ≤
        2 * Real.sqrt 2 * Real.pi ^ 2 / ((N : ℝ) * Real.sqrt m) := by
    let c : ℝ := Real.sqrt m * (N : ℝ) / (2 * Real.sqrt 2 * Real.pi)
    have hc : 0 < c := by positivity
    have hle_mid : -Real.pi / (N : ℝ) ≤ Real.pi / N :=
      div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) hN_pos.le
    have hpt : ∀ t ∈ Set.Icc (-Real.pi / N) (Real.pi / N),
        ‖φ t‖ ^ m ≤ (1 + (c * t) ^ 2)⁻¹ := by
      intro t ht
      have habs_t : |t| ≤ Real.pi / N :=
        abs_le.mpr ⟨by linarith [ht.1, show -Real.pi / (N : ℝ) = -(Real.pi / N) by ring], ht.2⟩
      have hsum_sin :
          (N : ℝ) ^ 4 / 8 * t ^ 2 / Real.pi ^ 2 ≤
            ∑ j : Fin N, ∑ k : Fin N, Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 := by
        have hterm_sin (j k : Fin N) :
            ((j : ℝ) - (k : ℝ)) ^ 2 * t ^ 2 / Real.pi ^ 2 ≤
              Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 := by
          let u : ℝ := ((j : ℝ) - (k : ℝ)) * t / 2
          have hj_lt : (j : ℝ) < N := Nat.cast_lt.mpr j.isLt
          have hk_lt : (k : ℝ) < N := Nat.cast_lt.mpr k.isLt
          have hdiff_le : |(j : ℝ) - (k : ℝ)| ≤ N := by
            rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) j,
              Nat.cast_nonneg (α := ℝ) k]
          have hu_le : |u| ≤ Real.pi / 2 := by
            dsimp [u]
            rw [abs_div, abs_mul, abs_two]
            have h1 := mul_le_mul hdiff_le habs_t (abs_nonneg _) hN_pos.le
            rw [mul_div_cancel₀ Real.pi hN_pos.ne'] at h1
            linarith
          have hjordan := Real.mul_le_sin (abs_nonneg u) hu_le
          have hsq := pow_le_pow_left₀ (by positivity) hjordan 2
          have hsin_sq : Real.sin |u| ^ 2 = Real.sin u ^ 2 := by
            rcases le_total 0 u with hu0 | hu0 <;> simp [abs_of_nonneg, abs_of_nonpos, hu0]
          rw [hsin_sq, mul_pow, sq_abs] at hsq
          refine le_trans (le_of_eq ?_) hsq
          dsimp [u]; ring
        have hsum1 :
            (∑ j : Fin N, ∑ k : Fin N, ((j : ℝ) - (k : ℝ)) ^ 2 * t ^ 2 / Real.pi ^ 2) ≤
              ∑ j : Fin N, ∑ k : Fin N, Real.sin (((j : ℝ) - (k : ℝ)) * t / 2) ^ 2 :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ hterm_sin j k
        have hfactor :
            (∑ j : Fin N, ∑ k : Fin N, ((j : ℝ) - (k : ℝ)) ^ 2 * t ^ 2 / Real.pi ^ 2) =
              (∑ j : Fin N, ∑ k : Fin N, ((j : ℝ) - (k : ℝ)) ^ 2) * (t ^ 2 / Real.pi ^ 2) := by
          simp_rw [mul_div_assoc, ← Finset.sum_mul]
        rw [hfactor, sum_fin_cast_sub_sq] at hsum1
        have hN2 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
          have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN; nlinarith
        have hN4 : (N : ℝ) ^ 4 / 8 ≤ (N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 6 := by nlinarith
        have hfac_nonneg : 0 ≤ t ^ 2 / Real.pi ^ 2 := by positivity
        refine le_trans ?_ hsum1
        calc (N : ℝ) ^ 4 / 8 * t ^ 2 / Real.pi ^ 2
            = ((N : ℝ) ^ 4 / 8) * (t ^ 2 / Real.pi ^ 2) := by ring
          _ ≤ ((N : ℝ) ^ 2 * ((N : ℝ) ^ 2 - 1) / 6) * (t ^ 2 / Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_right hN4 hfac_nonneg
      let u : ℝ := (N : ℝ) ^ 2 * t ^ 2 / (4 * Real.pi ^ 2)
      have hu_nonneg : 0 ≤ u := by positivity
      have hφ_sq : ‖φ t‖ ^ 2 ≤ 1 - u := by
        dsimp [φ]; rw [uniformCharFun_norm_sq hN1 t]
        have h2 := mul_le_mul_of_nonneg_left hsum_sin (by positivity : 0 ≤ 2 / (N : ℝ) ^ 2)
        have hsimp : 2 / (N : ℝ) ^ 2 * ((N : ℝ) ^ 4 / 8 * t ^ 2 / Real.pi ^ 2) = u := by
          dsimp [u]; field_simp [hN_pos.ne']; ring
        rw [hsimp] at h2; linarith
      have h1u_nonneg : 0 ≤ 1 - u := (sq_nonneg ‖φ t‖).trans hφ_sq
      have hpow_m : ‖φ t‖ ^ (2 * m) ≤ Real.exp (-(m : ℝ) * u) := by
        calc ‖φ t‖ ^ (2 * m) = (‖φ t‖ ^ 2) ^ m := by rw [pow_mul]
          _ ≤ (1 - u) ^ m := pow_le_pow_left₀ (sq_nonneg _) hφ_sq m
          _ ≤ (Real.exp (-u)) ^ m :=
            pow_le_pow_left₀ h1u_nonneg (by linarith [Real.add_one_le_exp (-u)]) m
          _ = Real.exp (-(m : ℝ) * u) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      have hpow_half : ‖φ t‖ ^ m ≤ Real.exp (-(m : ℝ) * u / 2) := by
        have hsq : (‖φ t‖ ^ m) ^ 2 ≤ (Real.exp (-(m : ℝ) * u / 2)) ^ 2 := by
          rw [← pow_mul, mul_comm m 2, ← Real.exp_nat_mul]
          refine hpow_m.trans_eq ?_
          congr 1; push_cast; ring
        exact le_of_sq_le_sq hsq (Real.exp_nonneg _)
      have hct_eq : (c * t) ^ 2 = (m : ℝ) * u / 2 := by
        dsimp [c, u]; field_simp [Real.pi_pos.ne']
        rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt zero_le_two]; ring
      calc ‖φ t‖ ^ m ≤ Real.exp (-(m : ℝ) * u / 2) := hpow_half
        _ = (Real.exp ((c * t) ^ 2))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; linarith [hct_eq]
        _ ≤ (1 + (c * t) ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp ((c * t) ^ 2)])
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (1 + (c * t) ^ 2)⁻¹) volume
        (-Real.pi / N) (Real.pi / N) :=
      Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity) _ _
    have hmono := intervalIntegral.integral_mono_on hle_mid (hint_φ _ _) hint_rhs hpt
    have hchg := intervalIntegral.integral_comp_mul_left (a := -Real.pi / N) (b := Real.pi / N)
      (c := c) (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) hc.ne'
    simp only [smul_eq_mul] at hchg
    rw [show c * (-Real.pi / N) = -(c * (Real.pi / N)) by ring] at hchg
    rw [hchg, integral_inv_one_add_sq, Real.arctan_neg, sub_neg_eq_add, ← two_mul] at hmono
    refine hmono.trans ?_
    have harctan : 2 * Real.arctan (c * (Real.pi / N)) ≤ Real.pi := by
      linarith [Real.arctan_lt_pi_div_two (c * (Real.pi / N))]
    have hpi_c : c⁻¹ * (2 * Real.arctan (c * (Real.pi / N))) ≤ Real.pi / c :=
      (mul_le_mul_of_nonneg_left harctan (inv_nonneg.mpr hc.le)).trans_eq (by ring)
    refine hpi_c.trans_eq ?_
    dsimp [c]; field_simp [(Real.sqrt_pos.mpr hm_pos).ne', Real.pi_pos.ne', hN_pos.ne']
  have htail_bound :
      ∫ t in (Real.pi / N)..Real.pi, ‖φ t‖ ^ m ≤
        Real.pi / ((N : ℝ) * ((m : ℝ) - 1)) := by
    have hab : Real.pi / (N : ℝ) ≤ Real.pi :=
      div_le_self Real.pi_pos.le (Nat.one_le_cast.mpr hN1)
    have hpt : ∀ t ∈ Set.Icc (Real.pi / N) Real.pi,
        ‖φ t‖ ^ m ≤ (Real.pi / (N : ℝ)) ^ m * (t ^ m)⁻¹ := by
      intro t ht
      have h1 := uniformCharFun_norm_tail_le hN ht.1 ht.2
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 m
      refine h2.trans_eq ?_; ring
    have hint_rhs : IntervalIntegrable (fun t : ℝ ↦ (Real.pi / (N : ℝ)) ^ m * (t ^ m)⁻¹)
        volume (Real.pi / N) Real.pi := by
      refine (ContinuousOn.intervalIntegrable ?_).const_mul _
      refine ContinuousOn.inv₀ (continuous_pow m).continuousOn fun t ht ↦ ?_
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos Real.pi_pos hN_pos)
        ((Set.uIcc_of_le hab) ▸ ht).1
      exact pow_ne_zero m ht_pos.ne'
    have hmono := intervalIntegral.integral_mono_on hab (hint_φ _ _) hint_rhs hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have hint_t := intervalIntegral_inv_pow_le (div_pos Real.pi_pos hN_pos) hab hm
    have hmul_t := mul_le_mul_of_nonneg_left hint_t (by positivity : 0 ≤ (Real.pi / (N : ℝ)) ^ m)
    refine (hmono.trans hmul_t).trans_eq ?_
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
    have hm_eq : m = (m - 1) + 1 := by omega
    conv_lhs => lhs; rw [hm_eq, pow_succ']
    field_simp [hN_pos.ne', Real.pi_pos.ne', hm1_ne]
  have hm_cmp : (1 : ℝ) / ((m : ℝ) - 1) ≤ 2 / Real.sqrt m := by
    have hm2 : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm
    have hsq : Real.sqrt m ≤ 2 * ((m : ℝ) - 1) := by
      have hsq2 : Real.sqrt m ^ 2 ≤ (2 * ((m : ℝ) - 1)) ^ 2 := by
        rw [Real.sq_sqrt hm_pos.le]; nlinarith
      exact le_of_sq_le_sq hsq2 (by linarith)
    rw [div_le_div_iff₀ (by linarith) (Real.sqrt_pos.mpr hm_pos)]
    linarith
  have htotal :
      ∫ t in (-Real.pi)..Real.pi, ‖φ t‖ ^ m ≤
        (kestenFourierConst / ((N : ℝ) * Real.sqrt m)) * (2 * Real.pi) := by
    rw [hsplit, hsymm_tail]
    have h1 := add_le_add (add_le_add htail_bound hmid_bound) htail_bound
    have hm1_ne : (m : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
    have htail_cmp : 2 * (Real.pi / ((N : ℝ) * ((m : ℝ) - 1))) ≤
        2 * Real.pi * (2 / ((N : ℝ) * Real.sqrt m)) := by
      have hmul := mul_le_mul_of_nonneg_left hm_cmp (by positivity : 0 ≤ 2 * Real.pi / (N : ℝ))
      calc 2 * (Real.pi / ((N : ℝ) * ((m : ℝ) - 1)))
          = 2 * Real.pi / (N : ℝ) * (1 / ((m : ℝ) - 1)) := by
            field_simp [hN_pos.ne', hm1_ne]
        _ ≤ 2 * Real.pi / (N : ℝ) * (2 / Real.sqrt m) := hmul
        _ = 2 * Real.pi * (2 / ((N : ℝ) * Real.sqrt m)) := by ring
    refine h1.trans ?_
    have hrhs_eq :
        2 * Real.sqrt 2 * Real.pi ^ 2 / ((N : ℝ) * Real.sqrt m) +
            2 * Real.pi * (2 / ((N : ℝ) * Real.sqrt m)) =
          (kestenFourierConst / ((N : ℝ) * Real.sqrt m)) * (2 * Real.pi) := by
      rw [kestenFourierConst_def]; ring
    linarith [htail_cmp, hrhs_eq]
  exact le_of_mul_le_mul_right (hnorm_lhs.trans htotal) Real.two_pi_pos

end DiscreteFourierBound

/-! ### 3. Kesten's point-concentration theorem -/

section KestenPointTheorem

/-- Explicit universal constant in Kesten's point-concentration inequality. -/
def kestenPointConst : ℝ :=
  max 1 (max (4 * Real.sqrt 2 * kolmogorovRogozinConst) (4 * kestenFourierConst))

/-- Definitional expansion of `ProbabilityTheory.kestenPointConst`. -/
theorem kestenPointConst_def :
    kestenPointConst =
      max 1 (max (4 * Real.sqrt 2 * kolmogorovRogozinConst) (4 * kestenFourierConst)) := by rfl

/-- `kestenPointConst` is strictly positive. -/
theorem kestenPointConst_pos : 0 < kestenPointConst := by
  rw [kestenPointConst_def]; exact lt_of_lt_of_le one_pos (le_max_left _ _)

private lemma one_le_kestenPointConst : 1 ≤ kestenPointConst := by
  rw [kestenPointConst_def]; exact le_max_left _ _

private lemma four_sqrt_two_kr_le_kestenPointConst :
    4 * Real.sqrt 2 * kolmogorovRogozinConst ≤ kestenPointConst := by
  rw [kestenPointConst_def]; exact le_max_of_le_right (le_max_left _ _)

private lemma four_kestenFourier_le_kestenPointConst :
    4 * kestenFourierConst ≤ kestenPointConst := by
  rw [kestenPointConst_def]; exact le_max_of_le_right (le_max_right _ _)

private lemma prod_uniformFin_Ioo_map_mix {N : ℕ} (hN : 2 ≤ N) :
    (((N : ℝ≥0∞)⁻¹ • (Measure.count : Measure (Fin N))).prod
        (volume.restrict (Set.Ioo (0 : ℝ) 1))).map
      (fun p : Fin N × ℝ ↦ ((p.1 : ℝ) + p.2) / (N : ℝ)) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hN_pos : (0 : ℝ) < N := by positivity
  have hN_enn0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  let νN : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hνN_prob : IsProbabilityMeasure νN := by
    refine ⟨?_⟩
    simp [νN, Measure.count_univ, ENNReal.inv_mul_cancel hN_enn0 hN_top]
  have hμ₀_prob : IsProbabilityMeasure μ₀ := by
    refine ⟨?_⟩
    simp [μ₀, Real.volume_Ioo]
  let mix : Fin N × ℝ → ℝ := fun p ↦ ((p.1 : ℝ) + p.2) / (N : ℝ)
  have hmix_meas : Measurable mix :=
    (((measurable_of_countable (fun k : Fin N ↦ (k : ℝ))).comp measurable_fst).add
      measurable_snd).div_const (N : ℝ)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply hmix_meas hs, Measure.prod_apply (hmix_meas hs)]
  have hlhs :
      (∫⁻ k : Fin N, μ₀ (Prod.mk k ⁻¹' (mix ⁻¹' s)) ∂νN) =
        (N : ℝ≥0∞)⁻¹ * ∑ k : Fin N, μ₀ {v : ℝ | ((k : ℝ) + v) / (N : ℝ) ∈ s} := by
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype]
    rfl
  let B : Fin N → Set ℝ := fun k ↦ s ∩ Set.Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)
  have hB_meas : ∀ k : Fin N, MeasurableSet (B k) := fun k ↦ hs.inter measurableSet_Ioo
  have hterm (k : Fin N) :
      μ₀ {v : ℝ | ((k : ℝ) + v) / (N : ℝ) ∈ s} = (N : ℝ≥0∞) * volume (B k) := by
    let fk : ℝ → ℝ := fun v ↦ ((k : ℝ) + v) / (N : ℝ)
    have hfk_meas : Measurable fk := (measurable_const.add measurable_id).div_const (N : ℝ)
    change μ₀ (fk ⁻¹' s) = _
    rw [Measure.restrict_apply (hs.preimage hfk_meas)]
    have hset :
        fk ⁻¹' s ∩ Set.Ioo (0 : ℝ) 1 =
          (fun v : ℝ ↦ (k : ℝ) + v) ⁻¹' ((fun u : ℝ ↦ (N : ℝ)⁻¹ * u) ⁻¹' B k) := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo, B, fk]
      rw [div_eq_inv_mul ((k : ℝ) + v) (N : ℝ)]
      constructor
      · rintro ⟨hmem, hv0, hv1⟩
        refine ⟨hmem, ?_, ?_⟩
        · rw [div_lt_iff₀ hN_pos, ← div_eq_inv_mul, div_mul_cancel₀ _ hN0]; linarith
        · rw [lt_div_iff₀ hN_pos, ← div_eq_inv_mul, div_mul_cancel₀ _ hN0]; linarith
      · rintro ⟨hmem, h1, h2⟩
        refine ⟨hmem, ?_, ?_⟩
        · rw [div_lt_iff₀ hN_pos, ← div_eq_inv_mul, div_mul_cancel₀ _ hN0] at h1; linarith
        · rw [lt_div_iff₀ hN_pos, ← div_eq_inv_mul, div_mul_cancel₀ _ hN0] at h2; linarith
    rw [hset]
    have hpre_meas : MeasurableSet ((fun u : ℝ ↦ (N : ℝ)⁻¹ * u) ⁻¹' B k) :=
      (hB_meas k).preimage (measurable_const_mul _)
    rw [(measurePreserving_add_left volume (k : ℝ)).measure_preimage hpre_meas.nullMeasurableSet,
      Real.volume_preimage_mul_left (inv_ne_zero hN0) (B k), inv_inv, abs_of_pos hN_pos,
      ENNReal.ofReal_natCast]
  rw [hlhs]
  simp_rw [hterm, ← Finset.mul_sum, ← mul_assoc, ENNReal.inv_mul_cancel hN_enn0 hN_top, one_mul]
  have hB_disj : ((Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint B := by
    intro j _ k _ hjk
    refine Set.disjoint_left.mpr fun y hyj hyk ↦ ?_
    have hne : j.val ≠ k.val := Fin.val_ne_of_ne hjk
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk_ge : (j : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmid : ((j : ℝ) + 1) / (N : ℝ) ≤ (k : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hk_ge hN_pos.le
      linarith [hyj.2.2, hyk.2.1]
    · have hj_ge : (k : ℝ) + 1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmid : ((k : ℝ) + 1) / (N : ℝ) ≤ (j : ℝ) / (N : ℝ) :=
        div_le_div_of_nonneg_right hj_ge hN_pos.le
      linarith [hyk.2.2, hyj.2.1]
  rw [← measure_biUnion_finset (μ := volume) hB_disj (fun k _ ↦ hB_meas k)]
  let U : Set ℝ := ⋃ k : Fin N, Set.Ioo ((k : ℝ) / N) (((k : ℝ) + 1) / N)
  have hU_eq : (⋃ k ∈ (Finset.univ : Finset (Fin N)), B k) = s ∩ U := by
    ext y; simp [B, U]
  rw [hU_eq, Measure.restrict_apply hs]
  have hU_sub : U ⊆ Set.Ioo (0 : ℝ) 1 := by
    intro y hy
    rcases Set.mem_iUnion.mp hy with ⟨k, hky⟩
    have hk0 : (0 : ℝ) ≤ (k : ℝ) / N := by positivity
    have hk1 : ((k : ℝ) + 1) / N ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast Nat.succ_le_of_lt k.isLt
    exact ⟨lt_of_le_of_lt hk0 hky.1, lt_of_lt_of_le hky.2 hk1⟩
  have hdiff_null : volume ((s ∩ Set.Ioo (0 : ℝ) 1) \ (s ∩ U)) = 0 := by
    let F : Finset ℝ := Finset.univ.image fun k : Fin N ↦ (k : ℝ) / N
    have hdiff_sub : (s ∩ Set.Ioo (0 : ℝ) 1) \ (s ∩ U) ⊆ (F : Set ℝ) := by
      intro y hy
      obtain ⟨⟨hys, hy0, hy1⟩, hnot⟩ := hy
      have hyU : y ∉ U := fun h ↦ hnot ⟨hys, h⟩
      let k0 : ℕ := Nat.floor ((N : ℝ) * y)
      have hk0_lt : k0 < N := by
        dsimp [k0]
        rw [Nat.floor_lt (by positivity)]
        exact (mul_lt_iff_lt_one_right hN_pos).mpr hy1
      let k : Fin N := ⟨k0, hk0_lt⟩
      have hk_le : (k : ℝ) / N ≤ y := by
        rw [div_le_iff₀ hN_pos, mul_comm]
        exact Nat.floor_le (by positivity)
      have hy_lt : y < ((k : ℝ) + 1) / N := by
        rw [lt_div_iff₀ hN_pos, mul_comm]
        exact Nat.lt_floor_add_one ((N : ℝ) * y)
      rcases eq_or_lt_of_le hk_le with heq | hlt
      · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, heq⟩)
      · exact False.elim (hyU (Set.mem_iUnion.mpr ⟨k, hlt, hy_lt⟩))
    exact measure_mono_null hdiff_sub (F.finite_toSet.measure_zero volume)
  refine le_antisymm (measure_mono (Set.inter_subset_inter_right s hU_sub)) ?_
  have hsub_union : s ∩ Set.Ioo (0 : ℝ) 1 ⊆ (s ∩ U) ∪ ((s ∩ Set.Ioo (0 : ℝ) 1) \ (s ∩ U)) :=
    fun y hy ↦ by by_cases h : y ∈ s ∩ U <;> simp [h, hy]
  exact (measure_mono hsub_union).trans
    ((measure_union_le _ _).trans_eq (by rw [hdiff_null, add_zero]))

private lemma prod_count_pi_map_quantile_mix_eq_pi {N m : ℕ} (hN : 2 ≤ N)
    (μ : Fin m → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    ((((N : ℝ≥0∞) ^ m)⁻¹ • (Measure.count : Measure (Fin m → Fin N))).prod
        (Measure.pi fun _ : Fin m ↦ volume.restrict (Set.Ioo (0 : ℝ) 1))).map
      (fun q : (Fin m → Fin N) × (Fin m → ℝ) ↦ fun i : Fin m ↦
        (μ i).quantile (((q.1 i : ℝ) + q.2 i) / (N : ℝ))) =
      Measure.pi μ := by
  have hN_enn0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hNm_enn0 : (N : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m hN_enn0
  have hNm_top : (N : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top hN_top
  let νN : Measure (Fin N) := (N : ℝ≥0∞)⁻¹ • Measure.count
  let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hνN_prob : IsProbabilityMeasure νN :=
    ⟨by simp [νN, Measure.count_univ, ENNReal.inv_mul_cancel hN_enn0 hN_top]⟩
  have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Ioo]⟩
  let P_K : Measure (Fin m → Fin N) := ((N : ℝ≥0∞) ^ m)⁻¹ • Measure.count
  have hP_K_prob : IsProbabilityMeasure P_K := by
    refine ⟨?_⟩
    simp [P_K, Measure.count_univ, ENNReal.inv_mul_cancel hNm_enn0 hNm_top]
  let P_V : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ₀
  let mix : Fin N × ℝ → ℝ := fun p ↦ ((p.1 : ℝ) + p.2) / (N : ℝ)
  have hmix_meas : Measurable mix :=
    (((measurable_of_countable (fun k : Fin N ↦ (k : ℝ))).comp measurable_fst).add
      measurable_snd).div_const (N : ℝ)
  let Φ : (Fin m → Fin N) × (Fin m → ℝ) → (Fin m → ℝ) := fun q i ↦
    (μ i).quantile (mix (q.1 i, q.2 i))
  have hΦ_meas : Measurable Φ := by
    refine measurable_pi_iff.mpr fun i ↦ (Measure.measurable_quantile (μ i)).comp ?_
    exact hmix_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
      ((measurable_pi_apply i).comp measurable_snd))
  refine (Measure.pi_eq fun A hA ↦ ?_).symm
  rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hA)]
  let s : Fin m → Set (Fin N × ℝ) := fun i ↦ {p | (μ i).quantile (mix p) ∈ A i}
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦
    (hA i).preimage ((Measure.measurable_quantile (μ i)).comp hmix_meas)
  have hpre_eq :
      Φ ⁻¹' Set.univ.pi A =
        {q : (Fin m → Fin N) × (Fin m → ℝ) | ∀ i, (q.1 i, q.2 i) ∈ s i} := by
    ext q; simp [Φ, s]
  have hpre_meas :
      MeasurableSet {q : (Fin m → Fin N) × (Fin m → ℝ) | ∀ i, (q.1 i, q.2 i) ∈ s i} :=
    hpre_eq ▸ (MeasurableSet.univ_pi hA).preimage hΦ_meas
  rw [hpre_eq, Measure.prod_apply hpre_meas]
  have hsec (k : Fin m → Fin N) :
      Prod.mk k ⁻¹' {q : (Fin m → Fin N) × (Fin m → ℝ) | ∀ i, (q.1 i, q.2 i) ∈ s i} =
        Set.univ.pi fun i ↦ {v : ℝ | (k i, v) ∈ s i} := by
    ext v; simp
  simp_rw [hsec, Measure.pi_pi]
  change (∫⁻ k : Fin m → Fin N, ∏ i : Fin m, μ₀ {v : ℝ | (k i, v) ∈ s i} ∂P_K) =
    ∏ i, μ i (A i)
  rw [lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
    ← Fintype.prod_sum (fun i k₀ ↦ μ₀ {v : ℝ | (k₀, v) ∈ s i})]
  have hinv_pow : ((N : ℝ≥0∞) ^ m)⁻¹ = ∏ _ : Fin m, (N : ℝ≥0∞)⁻¹ := by
    let p_pow : ∀ k : ℕ, ((N : ℝ≥0∞) ^ k)⁻¹ = ∏ _ : Fin k, (N : ℝ≥0∞)⁻¹ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have hk_enn0 : (N : ℝ≥0∞) ^ k ≠ 0 := pow_ne_zero k hN_enn0
        have hk_top : (N : ℝ≥0∞) ^ k ≠ ⊤ := ENNReal.pow_ne_top hN_top
        rw [Fin.prod_univ_succ, pow_succ, ENNReal.mul_inv (Or.inl hk_enn0) (Or.inl hk_top), ih,
          mul_comm]
    exact p_pow m
  rw [hinv_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hfactor :
      (N : ℝ≥0∞)⁻¹ * ∑ k₀ : Fin N, μ₀ {v : ℝ | (k₀, v) ∈ s i} = (νN.prod μ₀) (s i) := by
    rw [Measure.prod_apply (hs_meas i)]
    rw [lintegral_smul_measure, lintegral_count, tsum_fintype]
    rfl
  rw [hfactor]
  have hmap_i : (νN.prod μ₀).map ((μ i).quantile ∘ mix) = μ i := by
    rw [← Measure.map_map (Measure.measurable_quantile (μ i)) hmix_meas,
      prod_uniformFin_Ioo_map_mix hN, Measure.map_quantile_volume_Ioo (μ i)]
  rw [← hmap_i, Measure.map_apply ((Measure.measurable_quantile (μ i)).comp hmix_meas) (hA i)]
  rfl

private lemma quantile_mix_strictMono {N : ℕ} (hN : 2 ≤ N) {p : ℝ}
    (hpN : p < 1 / (N : ℝ)) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_pt : levyConc id μ 0 ≤ p) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMono (fun k : Fin N ↦ μ.quantile (((k : ℝ) + v) / (N : ℝ))) := by
  intro k₁ k₂ hk
  have hN_pos : (0 : ℝ) < N := by positivity
  let t₁ : ℝ := ((k₁ : ℝ) + v) / (N : ℝ)
  let t₂ : ℝ := ((k₂ : ℝ) + v) / (N : ℝ)
  have ht₁_pos : 0 < t₁ := by
    dsimp [t₁]; exact div_pos (by linarith [hv.1, Nat.cast_nonneg (α := ℝ) k₁]) hN_pos
  have ht₂_lt : t₂ < 1 := by
    dsimp [t₂]; rw [div_lt_one hN_pos]
    have hk₂_le : (k₂ : ℝ) + 1 ≤ N := by exact_mod_cast Nat.succ_le_of_lt k₂.isLt
    linarith [hv.2]
  have hgap : 1 / (N : ℝ) ≤ t₂ - t₁ := by
    dsimp [t₁, t₂]
    have hk_le : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast Nat.succ_le_of_lt hk
    rw [← sub_div, div_le_div_iff_of_pos_right hN_pos]
    linarith
  by_contra hnot
  have hq_le : μ.quantile t₂ ≤ μ.quantile t₁ := le_of_not_gt hnot
  have h1 : t₂ ≤ cdf μ (μ.quantile t₂) := Measure.le_cdf_quantile μ ht₂_lt
  have h2 : cdf μ (μ.quantile t₂) ≤ cdf μ (μ.quantile t₁) := monotone_cdf μ hq_le
  have h3 : cdf μ (μ.quantile t₁) = μ.real (Set.Iio (μ.quantile t₁)) + μ.real {μ.quantile t₁} := by
    rw [cdf_eq_real, ← Set.Iio_union_right,
      measureReal_union (Set.disjoint_left.mpr fun x hx hxt ↦ by simp_all)
        (measurableSet_singleton _)]
  have h4 : μ.real (Set.Iio (μ.quantile t₁)) ≤ t₁ := Measure.measureReal_Iio_quantile_le μ ht₁_pos
  have h5 : μ.real {μ.quantile t₁} ≤ p := by
    have heq : {y : ℝ | id y = μ.quantile t₁} = {μ.quantile t₁} := by ext y; simp
    exact (heq ▸ measureReal_eq_le_levyConc_zero id μ (μ.quantile t₁)).trans hμ_pt
  linarith

universe u

/-- **Kesten's point-concentration theorem** (`Kes69`, Theorem 2). For `m ≥ 1` mutually
independent measurable real random variables `X_1, ..., X_m` on a probability space with point
concentrations `levyConc (X i) P 0 ≤ p` (`0 < p < 1`),
`levyConc (∑ i, X i) P 0 ≤ kestenPointConst * (p / √((1 - p) * m))`. -/
theorem iIndepFun.levyConc_zero_sum_le {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    {X : Fin m → Ω → ℝ} (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hQ : ∀ i, levyConc (X i) P 0 ≤ p) :
    levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤ kestenPointConst * (p / Real.sqrt ((1 - p) * m)) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1p_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hden_pos : 0 < Real.sqrt ((1 - p) * m) := Real.sqrt_pos.mpr (mul_pos h1p_pos hm_pos)
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · have hsum : (fun ω ↦ ∑ i : Fin 1, X i ω) = X 0 := by ext ω; simp
    have hsqrt_le : Real.sqrt ((1 - p) * ((1 : ℕ) : ℝ)) ≤ 1 := by
      rw [Nat.cast_one, mul_one]; exact Real.sqrt_le_one.mpr (by linarith)
    have hle1 : p ≤ p / Real.sqrt ((1 - p) * ((1 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ hden_pos]; exact mul_le_of_le_one_right hp₀.le hsqrt_le
    have hle2 : p / Real.sqrt ((1 - p) * ((1 : ℕ) : ℝ)) ≤
        kestenPointConst * (p / Real.sqrt ((1 - p) * ((1 : ℕ) : ℝ))) :=
      le_mul_of_one_le_left (div_nonneg hp₀.le hden_pos.le) one_le_kestenPointConst
    rw [hsum]; exact (hQ 0).trans (hle1.trans hle2)
  · by_cases hp14 : 1 / 4 ≤ p
    · let b : ℝ := (1 + p) / 2
      have hb_gt : ∀ i, levyConc (X i) P 0 < b := fun i ↦
        (hQ i).trans_lt (by dsimp [b]; linarith)
      obtain ⟨L, hL_pos, hL_le⟩ :=
        exists_pos_levyConcInterval_le P (fun i ↦ (hX i).aemeasurable) hb_gt
      have hdisp_ge : ((1 - p) * m) / 2 ≤ ∑ i : Fin m, (1 - levyConcInterval (X i) P L) := by
        have hterm (i : Fin m) : (1 - p) / 2 ≤ 1 - levyConcInterval (X i) P L := by
          have hi := hL_le i
          dsimp [b] at hi
          linarith
        have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
        linarith
      have hdisp_pos : 0 < ∑ i : Fin m, (1 - levyConcInterval (X i) P L) :=
        lt_of_lt_of_le (by positivity) hdisp_ge
      have hkr := h_indep.levyConcInterval_sum_le_one_sub_rpow_neg_half Finset.univ
        (fun i _ ↦ hX i) hL_pos hdisp_pos
      have hconc_le : levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
          levyConcInterval (fun ω ↦ ∑ i, X i ω) P L := by
        rw [levyConc_eq_levyConcInterval, mul_zero]
        exact levyConcInterval_mono _ P hL_pos.le
      have hsqrt_ge : Real.sqrt ((1 - p) * m) / Real.sqrt 2 ≤
          Real.sqrt (∑ i : Fin m, (1 - levyConcInterval (X i) P L)) := by
        rw [← Real.sqrt_div (by positivity)]
        exact Real.sqrt_le_sqrt hdisp_ge
      have hrpow_eq :
          (∑ i : Fin m, (1 - levyConcInterval (X i) P L)) ^ (-(1 / 2 : ℝ)) =
            (Real.sqrt (∑ i : Fin m, (1 - levyConcInterval (X i) P L)))⁻¹ := by
        rw [Real.rpow_neg hdisp_pos.le, Real.sqrt_eq_rpow]
      have hinv_le :
          (Real.sqrt (∑ i : Fin m, (1 - levyConcInterval (X i) P L)))⁻¹ ≤
            Real.sqrt 2 / Real.sqrt ((1 - p) * m) := by
        calc (Real.sqrt (∑ i : Fin m, (1 - levyConcInterval (X i) P L)))⁻¹
            ≤ (Real.sqrt ((1 - p) * m) / Real.sqrt 2)⁻¹ :=
              inv_anti₀ (by positivity) hsqrt_ge
          _ = Real.sqrt 2 / Real.sqrt ((1 - p) * m) := by rw [inv_div]
      have hkr' : levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤
          kolmogorovRogozinConst * Real.sqrt 2 / Real.sqrt ((1 - p) * m) := by
        refine hconc_le.trans (hkr.trans ?_)
        rw [hrpow_eq]
        calc kolmogorovRogozinConst *
              (Real.sqrt (∑ i : Fin m, (1 - levyConcInterval (X i) P L)))⁻¹
            ≤ kolmogorovRogozinConst * (Real.sqrt 2 / Real.sqrt ((1 - p) * m)) :=
              mul_le_mul_of_nonneg_left hinv_le kolmogorovRogozinConst_pos.le
          _ = kolmogorovRogozinConst * Real.sqrt 2 / Real.sqrt ((1 - p) * m) := by ring
      have hp4 : 1 ≤ 4 * p := by linarith
      have hkr'' : kolmogorovRogozinConst * Real.sqrt 2 / Real.sqrt ((1 - p) * m) ≤
          (4 * Real.sqrt 2 * kolmogorovRogozinConst) * (p / Real.sqrt ((1 - p) * m)) := by
        calc kolmogorovRogozinConst * Real.sqrt 2 / Real.sqrt ((1 - p) * m)
            = 1 * (Real.sqrt 2 * kolmogorovRogozinConst / Real.sqrt ((1 - p) * m)) := by ring
          _ ≤ (4 * p) * (Real.sqrt 2 * kolmogorovRogozinConst / Real.sqrt ((1 - p) * m)) :=
              mul_le_mul_of_nonneg_right hp4
                (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) kolmogorovRogozinConst_pos.le)
                  hden_pos.le)
          _ = (4 * Real.sqrt 2 * kolmogorovRogozinConst) * (p / Real.sqrt ((1 - p) * m)) := by ring
      exact hkr'.trans (hkr''.trans (mul_le_mul_of_nonneg_right four_sqrt_two_kr_le_kestenPointConst
        (div_nonneg hp₀.le hden_pos.le)))
    · push Not at hp14
      let N : ℕ := Nat.floor (1 / (2 * p))
      have hN_ge : 2 ≤ N := by
        dsimp [N]
        refine Nat.le_floor ?_
        rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
        linarith
      have hN_pos : (0 : ℝ) < N := by positivity
      have hN_le_inv : (N : ℝ) ≤ 1 / (2 * p) := Nat.floor_le (by positivity)
      have hp_lt_invN : p < 1 / (N : ℝ) := by
        have h1 : 2 * p ≤ 1 / (N : ℝ) := by
          rw [le_div_iff₀ hN_pos, mul_comm]
          have h2 := mul_le_mul_of_nonneg_right hN_le_inv (by positivity : 0 ≤ 2 * p)
          refine h2.trans_eq ?_
          field_simp [hp₀.ne']
        linarith
      have hinvN_lt_4p : (N : ℝ)⁻¹ < 4 * p := by
        have hlt1 : 1 / (2 * p) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have hN_le : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
          have : (2 : ℝ) ≤ N := Nat.cast_le.mpr hN_ge; linarith
        have h1 : 1 / (2 * p) < 2 * (N : ℝ) := hlt1.trans_le hN_le
        have h2 : 1 < 4 * p * (N : ℝ) := by
          have hmul := (div_lt_iff₀ (by positivity : 0 < 2 * p)).mp h1
          linarith
        rw [inv_lt_iff_one_lt_mul₀ hN_pos]
        linarith
      have hN_enn0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
      have hNm_enn0 : (N : ℝ≥0∞) ^ m ≠ 0 := pow_ne_zero m hN_enn0
      have hNm_top : (N : ℝ≥0∞) ^ m ≠ ⊤ := ENNReal.pow_ne_top hN_top
      let μ : Fin m → Measure ℝ := fun i ↦ P.map (X i)
      have hμ_prob : ∀ i, IsProbabilityMeasure (μ i) := fun i ↦
        (Measure.isProbabilityMeasure_map_iff (hX i).aemeasurable).mpr inferInstance
      let μ₀ : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
      have hμ₀_prob : IsProbabilityMeasure μ₀ := ⟨by simp [μ₀, Real.volume_Ioo]⟩
      let P_K : Measure (Fin m → Fin N) := ((N : ℝ≥0∞) ^ m)⁻¹ • Measure.count
      have hP_K_prob : IsProbabilityMeasure P_K :=
        ⟨by simp [P_K, Measure.count_univ, ENNReal.inv_mul_cancel hNm_enn0 hNm_top]⟩
      let P_V : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m ↦ μ₀
      let mix : Fin N × ℝ → ℝ := fun q ↦ ((q.1 : ℝ) + q.2) / (N : ℝ)
      have hmix_meas : Measurable mix :=
        (((measurable_of_countable (fun k : Fin N ↦ (k : ℝ))).comp measurable_fst).add
          measurable_snd).div_const (N : ℝ)
      let Φ : (Fin m → Fin N) × (Fin m → ℝ) → (Fin m → ℝ) := fun q i ↦
        (μ i).quantile (mix (q.1 i, q.2 i))
      have hΦ_meas : Measurable Φ := by
        refine measurable_pi_iff.mpr fun i ↦ (Measure.measurable_quantile (μ i)).comp ?_
        exact hmix_meas.comp (((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd))
      have hΦ_map : (P_K.prod P_V).map Φ = Measure.pi μ :=
        prod_count_pi_map_quantile_mix_eq_pi hN_ge μ
      have hX_map : P.map (fun ω i ↦ X i ω) = Measure.pi μ :=
        (iIndepFun_iff_map_fun_eq_pi_map (fun i ↦ (hX i).aemeasurable)).mp h_indep
      have hX_vec_meas : Measurable (fun ω i ↦ X i ω) := measurable_pi_iff.mpr hX
      let B : ℝ := kestenFourierConst / ((N : ℝ) * Real.sqrt m)
      have hB_nonneg : 0 ≤ B := by positivity [kestenFourierConst_pos]
      have hpt_bound : ∀ x : ℝ, P.real {ω | ∑ i, X i ω = x} ≤ B := by
        intro x
        let Sx : Set (Fin m → ℝ) := {y : Fin m → ℝ | ∑ i, y i = x}
        have hSx_meas : MeasurableSet Sx :=
          (Finset.measurable_sum Finset.univ fun i _ ↦ measurable_pi_apply i)
            (MeasurableSet.singleton x)
        let E : Set ((Fin m → Fin N) × (Fin m → ℝ)) := Φ ⁻¹' Sx
        have hE_meas : MeasurableSet E := hSx_meas.preimage hΦ_meas
        have hprob_eq : P {ω | ∑ i, X i ω = x} = (P_K.prod P_V) E := by
          have hpre1 : {ω | ∑ i, X i ω = x} = (fun ω i ↦ X i ω) ⁻¹' Sx := rfl
          rw [hpre1, ← Measure.map_apply hX_vec_meas hSx_meas, hX_map, ← hΦ_map,
            Measure.map_apply hΦ_meas hSx_meas]
        let U : Set (Fin m → ℝ) := Set.univ.pi fun _ : Fin m ↦ Set.Ioo (0 : ℝ) 1
        have hU_meas : MeasurableSet U := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
        have hU_ae : ∀ᵐ v ∂P_V, v ∈ U := by
          have hc : {a : Fin m → ℝ | a ∉ U} = Uᶜ := rfl
          rw [ae_iff, hc, measure_compl hU_meas (measure_ne_top P_V U), measure_univ]
          have hPU : P_V U = 1 := by
            dsimp [P_V]
            rw [Measure.pi_pi]
            simp [μ₀, Real.volume_Ioo]
          rw [hPU]
          simp
        have hsection_ae :
            ∀ᵐ v ∂P_V, P_K ((fun k : Fin m → Fin N ↦ (k, v)) ⁻¹' E) ≤ ENNReal.ofReal B := by
          filter_upwards [hU_ae] with v hv
          have hv' : ∀ i : Fin m, v i ∈ Set.Ioo (0 : ℝ) 1 := by simpa [U] using hv
          let Av : Finset (Fin m → Fin N) :=
            Finset.univ.filter fun k ↦ ∑ i, (μ i).quantile (mix (k i, v i)) = x
          have hpre_Av : (fun k : Fin m → Fin N ↦ (k, v)) ⁻¹' E = (Av : Set (Fin m → Fin N)) := by
            ext k; simp [E, Sx, Φ, Av]
          have hmono_i (i : Fin m) :
              StrictMono (fun k : Fin N ↦ (μ i).quantile (mix (k, v i))) := by
            have hμ_pt : levyConc id (μ i) 0 ≤ p := by
              rw [show μ i = P.map (X i) by rfl, levyConc_zero_id_map (hX i).aemeasurable]
              exact hQ i
            exact quantile_mix_strictMono hN_ge hp_lt_invN hμ_pt (hv' i)
          have hAv_anti : IsAntichain (· ≤ ·) (Av : Set (Fin m → Fin N)) := by
            intro k₁ hk₁ k₂ hk₂ hne hle
            rw [Finset.mem_coe, Finset.mem_filter] at hk₁ hk₂
            have hlt : k₁ < k₂ := lt_of_le_of_ne hle hne
            rcases Pi.lt_def.mp hlt with ⟨hle_coord, i₀, hi₀⟩
            have hsum_lt :
                ∑ i : Fin m, (μ i).quantile (mix (k₁ i, v i)) <
                  ∑ i : Fin m, (μ i).quantile (mix (k₂ i, v i)) :=
              Finset.sum_lt_sum (fun i _ ↦ (hmono_i i).monotone (hle_coord i))
                ⟨i₀, Finset.mem_univ i₀, hmono_i i₀ hi₀⟩
            linarith [hk₁.2, hk₂.2]
          have hN1 : 1 ≤ N := by omega
          have hN_sub : N - 1 + 1 = N := Nat.sub_add_cancel hN1
          let e : (Fin m → Fin N) ≃o (Fin m → Fin ((N - 1) + 1)) :=
            { toFun := fun k i ↦ (k i).cast hN_sub.symm
              invFun := fun k i ↦ (k i).cast hN_sub
              left_inv := fun k ↦ by ext i; rfl
              right_inv := fun k ↦ by ext i; rfl
              map_rel_iff' := by
                intro a b
                rfl }
          let Av' : Finset (Fin m → Fin ((N - 1) + 1)) := Av.map e.toEquiv.toEmbedding
          have hAv'_anti : IsAntichain (· ≤ ·) (Av' : Set (Fin m → Fin ((N - 1) + 1))) := by
            intro y₁ hy₁ y₂ hy₂ hne hle
            rw [Finset.mem_coe, Finset.mem_map] at hy₁ hy₂
            rcases hy₁ with ⟨k₁, hk₁, rfl⟩
            rcases hy₂ with ⟨k₂, hk₂, rfl⟩
            have hne' : k₁ ≠ k₂ := fun h ↦ hne (congrArg e h)
            have hle' : k₁ ≤ k₂ := e.map_rel_iff.mp hle
            exact hAv_anti hk₁ hk₂ hne' hle'
          have hcard_chain := Order.card_antichain_le_chainProd (fun _ : Fin m ↦ N - 1) hAv'_anti
          have hcard_layer :
              #(Order.rankLayer (Order.chainProdRank (fun _ : Fin m ↦ N - 1))
                  ((∑ _ : Fin m, (N - 1)) / 2)) =
                #(Finset.univ.filter fun k : Fin m → Fin N ↦
                  ∑ i, (k i : ℕ) = (m * (N - 1)) / 2) := by
            let L1 : Finset (Fin m → Fin ((N - 1) + 1)) :=
              Order.rankLayer (Order.chainProdRank (fun _ : Fin m ↦ N - 1))
                ((∑ _ : Fin m, (N - 1)) / 2)
            let L2 : Finset (Fin m → Fin N) :=
              Finset.univ.filter fun k : Fin m → Fin N ↦ ∑ i, (k i : ℕ) = (m * (N - 1)) / 2
            change #L1 = #L2
            refine Finset.card_bij (fun k _ ↦ e.symm k) ?_ ?_ ?_
            · intro k hk
              simp only [L1, Order.mem_rankLayer_iff, Order.chainProdRank_def, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hk
              simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and]
              simpa [e] using hk
            · intro k₁ _ k₂ _ heq; exact e.symm.injective heq
            · intro k hk
              refine ⟨e k, ?_, e.symm_apply_apply k⟩
              simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and] at hk
              simp only [L1, Order.mem_rankLayer_iff, Order.chainProdRank_def, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, smul_eq_mul]
              simpa [e] using hk
          have hcard_le :
              (Av.card : ℝ) / (N : ℝ) ^ m ≤ B := by
            have h1 : Av.card ≤ #(Finset.univ.filter fun k : Fin m → Fin N ↦
                ∑ i, (k i : ℕ) = (m * (N - 1)) / 2) := by
              rw [← Finset.card_map e.toEquiv.toEmbedding]
              exact hcard_chain.trans_eq hcard_layer
            have h2 : (Av.card : ℝ) / (N : ℝ) ^ m ≤
                ((Finset.univ.filter fun k : Fin m → Fin N ↦
                  ∑ i, (k i : ℕ) = (m * (N - 1)) / 2).card : ℝ) / (N : ℝ) ^ m :=
              div_le_div_of_nonneg_right (Nat.cast_le.mpr h1) (by positivity)
            exact h2.trans (card_filter_sum_fin_eq_le hN_ge hm2 ((m * (N - 1)) / 2))
          rw [hpre_Av]
          have hPK_val :
              P_K (Av : Set (Fin m → Fin N)) = ENNReal.ofReal ((Av.card : ℝ) / (N : ℝ) ^ m) := by
            simp only [P_K, smul_apply, smul_eq_mul, Measure.count_apply_finset]
            rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow hN_pos.le,
              ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
          rw [hPK_val]
          exact ENNReal.ofReal_le_ofReal hcard_le
        have hE_le : (P_K.prod P_V) E ≤ ENNReal.ofReal B := by
          rw [Measure.prod_apply_symm hE_meas]
          have hlint := lintegral_mono_ae hsection_ae
          simpa using hlint
        rw [measureReal_def, hprob_eq]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hE_le).trans_eq
          (ENNReal.toReal_ofReal hB_nonneg)
      have hconc_le : levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤ B :=
        levyConc_zero_le_of_forall hpt_bound
      have hsqrt_le : Real.sqrt ((1 - p) * m) ≤ Real.sqrt m :=
        Real.sqrt_le_sqrt (mul_le_of_le_one_left hm_pos.le (by linarith))
      have hB_le : B ≤ (4 * kestenFourierConst) * (p / Real.sqrt ((1 - p) * m)) := by
        have h1 : B ≤ kestenFourierConst / ((N : ℝ) * Real.sqrt ((1 - p) * m)) := by
          dsimp [B]
          exact div_le_div_of_nonneg_left kestenFourierConst_pos.le (by positivity)
            (mul_le_mul_of_nonneg_left hsqrt_le hN_pos.le)
        have h2 : kestenFourierConst / ((N : ℝ) * Real.sqrt ((1 - p) * m)) ≤
            (4 * kestenFourierConst) * (p / Real.sqrt ((1 - p) * m)) := by
          have hmul := mul_le_mul_of_nonneg_left hinvN_lt_4p.le
            (div_nonneg kestenFourierConst_pos.le hden_pos.le)
          refine le_trans (le_of_eq ?_) (hmul.trans_eq ?_)
          · ring
          · ring
        exact h1.trans h2
      exact hconc_le.trans (hB_le.trans (mul_le_mul_of_nonneg_right
        four_kestenFourier_le_kestenPointConst (div_nonneg hp₀.le hden_pos.le)))

/-- **Existential universal-constant Kesten point-concentration theorem.** There exists an
absolute constant `C > 0` uniformly bounding `levyConc (∑ i, X i) P 0` across all probability
spaces, `m ≥ 1`, `0 < p < 1`, and mutually independent measurable random variables with point
concentrations at most `p`. -/
theorem exists_kesten_point_anticoncentration :
    ∃ C > (0 : ℝ), ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] {m : ℕ}, 1 ≤ m → ∀ {p : ℝ}, 0 < p → p < 1 →
      ∀ (X : Fin m → Ω → ℝ), iIndepFun X P → (∀ i, Measurable (X i)) →
      (∀ i, levyConc (X i) P 0 ≤ p) →
      levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤ C * (p / Real.sqrt ((1 - p) * m)) :=
  ⟨kestenPointConst, kestenPointConst_pos,
    fun _ _ _ hm _ hp₀ hp₁ _ h_indep hX hQ ↦ h_indep.levyConc_zero_sum_le hm hp₀ hp₁ hX hQ⟩

/-- **Atomless boundary case (`p = 0`) of Kesten's point-concentration theorem.** If `m ≥ 1` and
each independent summand has zero point concentration, then their sum also has zero point
concentration. -/
theorem iIndepFun.levyConc_zero_sum_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (hm : 1 ≤ m) {X : Fin m → Ω → ℝ}
    (h_indep : iIndepFun X P) (hX : ∀ i, Measurable (X i))
    (hQ : ∀ i, levyConc (X i) P 0 = 0) :
    levyConc (fun ω ↦ ∑ i, X i ω) P 0 = 0 := by
  let i₀ : Fin m := ⟨0, hm⟩
  have hsub := h_indep.levyConcInterval_sum_subset_le (t := {i₀}) (s := Finset.univ)
    (Finset.subset_univ _) (fun i _ ↦ hX i) 0
  have hle : levyConc (fun ω ↦ ∑ i, X i ω) P 0 ≤ levyConc (X i₀) P 0 := by
    rw [levyConc_eq_levyConcInterval, levyConc_eq_levyConcInterval, mul_zero]
    simpa only [Finset.sum_singleton] using hsub
  exact le_antisymm (hle.trans_eq (hQ i₀)) (levyConc_nonneg _ P 0)

end KestenPointTheorem

/-! ### 4. Intended-domain non-vacuity and sharpness witnesses -/

section KestenWitnesses

private def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac false + ENNReal.ofReal (1 - p) • Measure.dirac true

private lemma isProb_bernoulli {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) := ⟨by
  simp only [bernoulliMeasure, FunLike.coe_add, Pi.add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
  rw [← ENNReal.ofReal_add hp₀ (sub_nonneg.mpr hp₁), add_sub_cancel, ENNReal.ofReal_one]⟩

private lemma bernoulliMeasure_false (p : ℝ) :
    bernoulliMeasure p {false} = ENNReal.ofReal p := by simp [bernoulliMeasure]

private lemma levyConc_zero_bernoulli {p : ℝ} (hp : 1 / 2 ≤ p) (hp₁ : p ≤ 1)
    {f : Bool → ℝ} (hne : f false ≠ f true) : levyConc f (bernoulliMeasure p) 0 = p := by
  have hp₀ : 0 ≤ p := by linarith
  have : IsProbabilityMeasure (bernoulliMeasure p) := isProb_bernoulli hp₀ hp₁
  refine le_antisymm (levyConc_zero_le_of_forall fun x ↦ ?_) ?_
  · by_cases h0 : x = f false
    · exact (measureReal_mono (show {b : Bool | f b = x} ⊆ {false} from fun b hb ↦ by
        cases b <;> simp_all [Ne.symm hne])).trans_eq
        (by rw [measureReal_def, bernoulliMeasure_false, ENNReal.toReal_ofReal hp₀])
    · by_cases h1 : x = f true
      · refine (measureReal_mono (show {b : Bool | f b = x} ⊆ {true} from fun b hb ↦ by
          cases b <;> simp_all)).trans ?_
        have ht : bernoulliMeasure p {true} = ENNReal.ofReal (1 - p) := by simp [bernoulliMeasure]
        rw [measureReal_def, ht, ENNReal.toReal_ofReal (sub_nonneg.mpr hp₁)]; linarith
      · rw [show {b : Bool | f b = x} = ∅ by ext b; cases b <;> simp [Ne.symm h0, Ne.symm h1],
          measureReal_empty]; exact hp₀
  · have hle := measureReal_eq_le_levyConc_zero f (bernoulliMeasure p) (f false)
    rwa [show {b : Bool | f b = f false} = {false} by ext b; cases b <;> simp [Ne.symm hne],
      measureReal_def, bernoulliMeasure_false, ENNReal.toReal_ofReal hp₀] at hle

/-- **Intended-domain non-vacuity witness on `Bool × Bool`.** Two independent uniform Rademacher
random variables `X 0, X 1 : Bool × Bool → ℝ` (`p = 1 / 2`, `m = 2`) verify all hypotheses and
conclusion of `iIndepFun.levyConc_zero_sum_le` simultaneously. -/
theorem kestenPoint_rademacher_fin2_witness :
    ∃ (P : Measure (Bool × Bool)) (_ : IsProbabilityMeasure P)
      (X : Fin 2 → Bool × Bool → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, levyConc (X j) P 0 = 1 / 2) ∧
      levyConc (fun ω ↦ ∑ j : Fin 2, X j ω) P 0 = 1 / 2 ∧
      levyConc (fun ω ↦ ∑ j : Fin 2, X j ω) P 0 ≤
        kestenPointConst * ((1 / 2 : ℝ) / Real.sqrt ((1 - 1 / 2) * (2 : ℕ))) := by
  let μ : Measure Bool := bernoulliMeasure (1 / 2); let P : Measure (Bool × Bool) := μ.prod μ
  have : IsProbabilityMeasure μ := isProb_bernoulli (by norm_num) (by norm_num)
  let r : Bool → ℝ := fun b ↦ if b then 1 else -1
  let X : Fin 2 → Bool × Bool → ℝ := ![fun ω ↦ r ω.1, fun ω ↦ r ω.2]
  have hr_meas : Measurable r := measurable_of_countable r
  have hX_meas : ∀ j, Measurable (X j) :=
    Fin.forall_fin_two.mpr ⟨hr_meas.comp measurable_fst, hr_meas.comp measurable_snd⟩
  have h_indep : iIndepFun X P := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]; intro S sets hsets
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · rw [show S = insert 0 {1} by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1],
        Finset.set_biInter_insert, Finset.set_biInter_singleton, Finset.prod_insert (by decide),
        Finset.prod_singleton]
      exact (indepFun_prod hr_meas hr_meas).measure_inter_preimage_eq_mul _ _ (hsets 0 h0)
        (hsets 1 h1)
    · simp [show S = {0} by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]]
    · simp [show S = {1} by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]]
    · simp [show S = ∅ by ext i; revert i; rw [Fin.forall_fin_two]; simp [h0, h1]]
  have hr_conc := levyConc_zero_bernoulli le_rfl (by norm_num) (f := r) (by norm_num [r])
  have hlevy_j : ∀ j : Fin 2, levyConc (X j) P 0 = 1 / 2 := Fin.forall_fin_two.mpr
    ⟨(levyConc_zero_congr_map (hX_meas 0).aemeasurable hr_meas.aemeasurable <| by
        change (μ.prod μ).map (r ∘ Prod.fst) = μ.map r
        rw [← Measure.map_map hr_meas measurable_fst, Measure.map_fst_prod, measure_univ,
          one_smul]).trans hr_conc,
     (levyConc_zero_congr_map (hX_meas 1).aemeasurable hr_meas.aemeasurable <| by
        change (μ.prod μ).map (r ∘ Prod.snd) = μ.map r
        rw [← Measure.map_map hr_meas measurable_snd, Measure.map_snd_prod, measure_univ,
          one_smul]).trans hr_conc⟩
  have hpair (b1 b2 : Bool) : P.real {(b1, b2)} = 1 / 4 := by
    rw [show ({(b1, b2)} : Set _) = ({b1} : Set Bool) ×ˢ {b2} by ext ⟨a, b⟩; simp,
      measureReal_def, Measure.prod_prod]
    cases b1 <;> cases b2 <;> simp [μ, bernoulliMeasure, ENNReal.toReal_mul] <;> norm_num
  have hW : levyConc (fun ω ↦ ∑ j : Fin 2, X j ω) P 0 = 1 / 2 := le_antisymm (by
    rw [levyConc_eq_levyConcInterval, mul_zero]
    simpa only [Finset.sum_singleton, levyConcInterval_eq_levyConc, zero_div, hlevy_j 0] using
      h_indep.levyConcInterval_sum_subset_le (t := {0}) (s := Finset.univ)
        (Finset.subset_univ _) (fun j _ ↦ hX_meas j) 0) <| by
    have hle := measureReal_eq_le_levyConc_zero (fun ω ↦ ∑ j : Fin 2, X j ω) P 0
    rw [show {ω | (∑ j : Fin 2, X j ω) = 0} = {(true, false)} ∪ {(false, true)} by
        ext ⟨b1, b2⟩; cases b1 <;> cases b2 <;> simp [X, r, Fin.sum_univ_two],
      measureReal_union (by simp) (MeasurableSet.singleton _),
      hpair true false, hpair false true] at hle
    linarith
  exact ⟨P, inferInstance, X, h_indep, hX_meas, hlevy_j, hW,
    h_indep.levyConc_zero_sum_le (by omega) (by norm_num) (by norm_num) hX_meas
      fun j ↦ (hlevy_j j).le⟩

/-- **Sharpness and essential-hypothesis witnesses for Kesten's point-concentration theorem.**
(a) *Boundary `p = 1`*: for every `C`, constant variables (`m ≥ 1`) give `C * (1 / √m) < 1`.
(b) *Interior `p → 1⁻`*: for every `C`, i.i.d. Bernoulli variables (`m ≥ 1`, `p ∈ (0, 1)`)
with `levyConc (X j) P 0 = p` satisfy `C * (p / √m) < levyConc (∑ X) P 0` and
`(1 / 4) * (p / √((1 - p) * m)) ≤ levyConc (∑ X) P 0`.
(c) *Boundary `m = 0`*: for every `C`, some `p ∈ (0, 1)` gives `C * (p / √(1 - p)) < 1` for the
empty sum. -/
theorem kestenPoint_sharpness_witnesses :
    (∀ C : ℝ, ∃ (m : ℕ) (_ : 1 ≤ m) (P : Measure (Fin m → Bool)),
        ∃ (_ : IsProbabilityMeasure P) (X : Fin m → (Fin m → Bool) → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, levyConc (X j) P 0 = 1) ∧
      levyConc (fun ω ↦ ∑ j : Fin m, X j ω) P 0 = 1 ∧
      C * ((1 : ℝ) / Real.sqrt m) < levyConc (fun ω ↦ ∑ j : Fin m, X j ω) P 0) ∧
    (∀ C : ℝ, ∃ (m : ℕ) (_ : 1 ≤ m) (p : ℝ) (_ : 0 < p) (_ : p < 1),
        ∃ (P : Measure (Fin m → Bool)) (_ : IsProbabilityMeasure P)
          (X : Fin m → (Fin m → Bool) → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, levyConc (X j) P 0 = p) ∧
      C * (p / Real.sqrt m) < levyConc (fun ω ↦ ∑ j : Fin m, X j ω) P 0 ∧
      (1 / 4 : ℝ) * (p / Real.sqrt ((1 - p) * m)) ≤
        levyConc (fun ω ↦ ∑ j : Fin m, X j ω) P 0) ∧
    (∀ C : ℝ, ∃ (p : ℝ) (_ : 0 < p) (_ : p < 1) (P : Measure (Fin 0 → Bool)),
        ∃ (_ : IsProbabilityMeasure P) (X : Fin 0 → (Fin 0 → Bool) → ℝ),
      iIndepFun X P ∧ (∀ j, Measurable (X j)) ∧ (∀ j, levyConc (X j) P 0 ≤ p) ∧
      levyConc (fun ω ↦ ∑ j : Fin 0, X j ω) P 0 = 1 ∧
      C * (p / Real.sqrt (1 - p)) < levyConc (fun ω ↦ ∑ j : Fin 0, X j ω) P 0) := by
  have hlevy_zero : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (Y : Ω → ℝ), (∀ ω, Y ω = 0) → levyConc Y P 0 = 1 := fun P _ Y hY ↦
    le_antisymm (levyConc_le_one Y P 0) <| by
      have hle := measureReal_eq_le_levyConc_zero Y P 0
      rwa [show {ω | Y ω = 0} = Set.univ by ext ω; simp [hY ω], probReal_univ] at hle
  have hhalf_sqrt {x : ℝ} (hx : 1 / 2 ≤ x) : (1 / 2 : ℝ) ≤ Real.sqrt x :=
    (Real.sqrt_sq (x := 1 / 2) (by norm_num)).symm.trans_le (Real.sqrt_le_sqrt (by linarith))
  refine ⟨?_, ?_, ?_⟩
  · intro C
    let K : ℕ := Nat.ceil (max C 0) + 1; let m : ℕ := K ^ 2
    let P : Measure (Fin m → Bool) := Measure.pi fun _ ↦ Measure.dirac false
    have hW := hlevy_zero P (fun _ : Fin m → Bool ↦ ∑ _ : Fin m, (0 : ℝ)) fun _ ↦ by simp
    refine ⟨m, Nat.one_le_pow 2 K (Nat.succ_pos _), P, inferInstance, fun _ _ ↦ 0,
      iIndepFun_pi (X := fun (_ : Fin m) _ ↦ (0 : ℝ)) fun _ ↦ measurable_const.aemeasurable,
      fun _ ↦ measurable_const, fun _ ↦ hlevy_zero P _ fun _ ↦ rfl, hW, ?_⟩
    rw [hW, show Real.sqrt (m : ℝ) = (K : ℝ) by dsimp [m]; rw [Nat.cast_pow, Real.sqrt_sq
      (Nat.cast_nonneg K)], mul_one_div, div_lt_one (by positivity)]
    have hK_cast : (K : ℝ) = (Nat.ceil (max C 0) : ℝ) + 1 := by dsimp [K]; push_cast; ring
    linarith [Nat.le_ceil (max C 0), le_max_left C 0]
  · intro C
    let K : ℕ := 2 * Nat.ceil (max C 0) + 1; let m : ℕ := K ^ 2
    have hm1 : 1 ≤ m := Nat.one_le_pow 2 K (Nat.succ_pos _)
    have hm_pos : (0 : ℝ) < m := by positivity
    let p : ℝ := 1 - 1 / (2 * (m : ℝ))
    have hp_half : (1 / 2 : ℝ) ≤ p := by
      dsimp [p]; linarith [one_div_le_one_div_of_le two_pos
        (show (2 : ℝ) ≤ 2 * m by linarith [Nat.one_le_cast (α := ℝ).mpr hm1])]
    have hp₀ : 0 < p := by linarith
    have hp₁ : p < 1 := by dsimp [p]; linarith [show (0 : ℝ) < 1 / (2 * m) by positivity]
    let μ := bernoulliMeasure p; let P := Measure.pi fun _ : Fin m ↦ μ
    have : IsProbabilityMeasure μ := isProb_bernoulli hp₀.le hp₁.le
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0; have hf_meas := measurable_of_countable f
    have hX_meas (j : Fin m) : Measurable (fun ω : Fin m → Bool ↦ f (ω j)) :=
      hf_meas.comp (measurable_pi_apply j)
    have hQ (j : Fin m) : levyConc (fun ω : Fin m → Bool ↦ f (ω j)) P 0 = p :=
      (levyConc_zero_congr_map (hX_meas j).aemeasurable hf_meas.aemeasurable <| by
        change P.map (f ∘ Function.eval j) = μ.map f
        rw [← Measure.map_map hf_meas (measurable_pi_apply j),
          (measurePreserving_eval _ j).map_eq]
      ).trans (levyConc_zero_bernoulli hp_half hp₁.le (by norm_num [f]))
    have hW_ge : (1 / 2 : ℝ) ≤ levyConc (fun ω ↦ ∑ j : Fin m, f (ω j)) P 0 := by
      have hbern : (1 / 2 : ℝ) ≤ p ^ m := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) by linarith) m
        rwa [show 1 + (m : ℝ) * (-(1 / (2 * (m : ℝ)))) = 1 / 2 by field_simp [hm_pos.ne']; ring,
          show 1 + -(1 / (2 * (m : ℝ))) = p by dsimp [p]; ring] at h
      refine hbern.trans ((?_ : P.real {ω | (∑ j : Fin m, f (ω j)) = 0} = p ^ m) ▸
        measureReal_eq_le_levyConc_zero _ P 0)
      rw [show {ω : Fin m → Bool | (∑ j : Fin m, f (ω j)) = 0} =
          Set.univ.pi (fun _ : Fin m ↦ ({false} : Set Bool)) by
          ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_singleton_iff]
          rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ by dsimp [f]; cases ω j <;> norm_num]
          exact ⟨fun h j ↦ by
              have hj := h j (Finset.mem_univ j); cases hω : ω j <;> simp_all [f],
            fun h j _ ↦ by simp [f, h j]⟩,
        measureReal_def, show P = Measure.pi fun _ : Fin m ↦ μ from rfl, Measure.pi_pi]
      simp only [μ, bernoulliMeasure_false, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ENNReal.ofReal_pow hp₀.le, ENNReal.toReal_ofReal (pow_nonneg hp₀.le m)]
    refine ⟨m, hm1, p, hp₀, hp₁, P, inferInstance, fun j ω ↦ f (ω j),
      iIndepFun_pi fun _ ↦ hf_meas.aemeasurable, hX_meas, hQ, ?_, ?_⟩
    · rw [show Real.sqrt (m : ℝ) = (K : ℝ) by dsimp [m]; rw [Nat.cast_pow, Real.sqrt_sq
        (Nat.cast_nonneg K)]]
      have hK_pos : (0 : ℝ) < K := by positivity
      have hK_cast : (K : ℝ) = 2 * (Nat.ceil (max C 0) : ℝ) + 1 := by dsimp [K]; push_cast; ring
      refine lt_of_lt_of_le ?_ hW_ge
      by_cases hC : C ≤ 0
      · linarith [mul_nonpos_of_nonpos_of_nonneg hC (div_nonneg hp₀.le hK_pos.le)]
      · push Not at hC
        have h1 : C * (p / (K : ℝ)) ≤ C / (K : ℝ) :=
          (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp₁.le hK_pos.le)
            hC.le).trans_eq (mul_one_div C _)
        exact h1.trans_lt ((div_lt_div_iff₀ hK_pos two_pos).mpr
          (by linarith [Nat.le_ceil (max C 0), le_max_left C 0]))
    · rw [show (1 - p) * (m : ℝ) = 1 / 2 by dsimp [p]; field_simp [hm_pos.ne']; ring]
      have := div_le_div_of_nonneg_left hp₀.le (by norm_num) (hhalf_sqrt le_rfl)
      exact (by linarith : (1 / 4 : ℝ) * (p / Real.sqrt (1 / 2)) ≤ 1 / 2).trans hW_ge
  · intro C
    let p : ℝ := 1 / (2 * max C 0 + 2)
    have hden_pos : 0 < 2 * max C 0 + 2 := by linarith [le_max_right C 0]
    have hp₀ : 0 < p := by dsimp [p]; positivity
    have hp_half : p ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith [le_max_right C 0])
    let P : Measure (Fin 0 → Bool) := Measure.pi fun _ ↦ Measure.dirac false
    have hW := hlevy_zero P (fun _ : Fin 0 → Bool ↦ ∑ _ : Fin 0, (0 : ℝ)) fun _ ↦ by simp
    refine ⟨p, hp₀, by linarith, P, inferInstance, fun _ _ ↦ 0,
      iIndepFun_pi (X := fun (_ : Fin 0) _ ↦ (0 : ℝ)) fun j ↦ Fin.elim0 j,
      fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, hW, ?_⟩
    rw [hW]; by_cases hC : C ≤ 0
    · linarith [mul_nonpos_of_nonpos_of_nonneg hC (div_nonneg hp₀.le (Real.sqrt_nonneg (1 - p)))]
    · push Not at hC
      have hdiv := div_le_div_of_nonneg_left hp₀.le (by norm_num)
        (hhalf_sqrt (x := 1 - p) (by linarith))
      have h1 : C * (p / Real.sqrt (1 - p)) ≤ (2 * C) / (2 * max C 0 + 2) :=
        (mul_le_mul_of_nonneg_left (by linarith : p / Real.sqrt (1 - p) ≤ 2 * p) hC.le).trans_eq
          (by dsimp [p]; ring)
      exact h1.trans_lt ((div_lt_one hden_pos).mpr (by linarith [le_max_left C 0]))

end KestenWitnesses

end ProbabilityTheory
