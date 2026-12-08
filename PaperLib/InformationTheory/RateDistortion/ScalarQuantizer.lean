module

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.RateDistortion.BasicExt
public import PaperLib.InformationTheory.RateDistortion.ComplexGaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Dithered Scalar Quantization Entropy and Gaussian Excess-Rate Bounds

This module defines integer quantization indices and reconstruction maps for uniform real and
complex scalar quantizers, establishes Ziv's conditional quantized entropy identity under
subtractive uniform dithering, and derives closed-form Gaussian conditional entropy bounds and
reverse water-filling excess-rate guarantees.

## Main declarations

- `InformationTheory.quantIndex`, `InformationTheory.uniformScalarQuantizer_eq_quantIndex_mul`,
  `InformationTheory.complexQuantIndex`, `InformationTheory.complexQuantRecon`,
  `InformationTheory.complexScalarQuantizer_eq_complexQuantRecon`.
- `InformationTheory.condQuantizedEntropy`, `InformationTheory.condQuantizedEntropyBits`,
  `InformationTheory.condComplexQuantizedEntropy`,
  `InformationTheory.condComplexQuantizedEntropyBits`.
- `InformationTheory.condQuantizedEntropyBits_eq_diffEntropy_sub`: Ziv's conditional quantized
  entropy identity `H_bits(Q_Δ(X + Z) | Z) =
  ((diffEntropy (P ∗ zivDitherMeasure Δ)).toReal - Real.log Δ) / Real.log 2`.
- `InformationTheory.condQuantizedEntropyBits_gaussianReal_le`: for `X ~ N(0, v)` and `0 < Δ`,
  `condQuantizedEntropyBits (gaussianReal 0 v) Δ ≤
    2⁻¹ * Real.logb 2 (2 * π * e * (v / Δ^2 + 1/12))`.
- `InformationTheory.condComplexQuantizedEntropyBits_properComplexGaussian_le`: for a proper
  complex Gaussian coordinate `CN(0, lam)`,
  `condComplexQuantizedEntropyBits P Δ ≤ Real.logb 2 (π * e / 6 + π * e * lam / Δ^2)`.
- `InformationTheory.sum_condComplexQuantizedEntropyBits_le` and
  `InformationTheory.sum_condComplexQuantizedEntropyBits_le_smallDist`: reverse water-filling
  excess-rate bounds for dithered uniform complex scalar quantization (`logb 2 (2 * π * e / 6)`
  globally, and `1508 / 1000` bits per active coordinate in the small-distortion regime).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

section QuantizerIndices

/-- Integer quantization bin index $\lfloor x / \Delta + 1/2 \rfloor$ of the uniform mid-riser
scalar quantizer with step size $\Delta$. -/
def quantIndex (Δ x : ℝ) : ℤ := ⌊x / Δ + 1 / 2⌋

/-- Definitional unfolding of `InformationTheory.quantIndex`. -/
lemma quantIndex_def (Δ x : ℝ) : quantIndex Δ x = ⌊x / Δ + 1 / 2⌋ := rfl

/-- Zero step size maps every input to quantization index `0`. -/
@[simp] theorem quantIndex_zero_step (x : ℝ) : quantIndex 0 x = 0 := by
  rw [quantIndex_def, div_zero, zero_add]
  exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Input `0` maps to quantization index `0` for every step size. -/
@[simp] theorem quantIndex_zero (Δ : ℝ) : quantIndex Δ 0 = 0 := by
  rw [quantIndex_def, zero_div, zero_add]
  exact Int.floor_eq_zero_iff.mpr ⟨by norm_num, by norm_num⟩

/-- `quantIndex Δ` is Borel measurable for every `Δ : ℝ`. -/
@[fun_prop] theorem measurable_quantIndex (Δ : ℝ) : Measurable (quantIndex Δ) := by
  unfold quantIndex
  exact (Monotone.measurable fun _ _ h ↦ Int.floor_mono h).comp
    ((measurable_id.div_const Δ).add measurable_const)

/-- `uniformScalarQuantizer Δ x` equals `Δ * quantIndex Δ x`. -/
theorem uniformScalarQuantizer_eq_quantIndex_mul (Δ x : ℝ) :
    uniformScalarQuantizer Δ x = Δ * (quantIndex Δ x : ℝ) := rfl

/-- Characterization of the quantization cell `quantIndex Δ x = k` for `0 < Δ`. -/
theorem quantIndex_eq_iff {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) (k : ℤ) :
    quantIndex Δ x = k ↔ (k : ℝ) * Δ - Δ / 2 ≤ x ∧ x < (k : ℝ) * Δ + Δ / 2 := by
  rw [quantIndex_def, Int.floor_eq_iff]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' := (mul_le_mul_iff_of_pos_right hΔ).mpr h1
    have h2' := (mul_lt_mul_iff_of_pos_right hΔ).mpr h2
    rw [add_mul, div_mul_cancel₀ _ hΔ.ne'] at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · rw [← sub_le_iff_le_add, le_div_iff₀ hΔ]; linarith
    · rw [← lt_sub_iff_add_lt, div_lt_iff₀ hΔ]; linarith

/-- Pair of integer quantization indices `(quantIndex Δ z.re, quantIndex Δ z.im)` for a complex
scalar `z : ℂ`. -/
def complexQuantIndex (Δ : ℝ) (z : ℂ) : ℤ × ℤ :=
  (quantIndex Δ z.re, quantIndex Δ z.im)

/-- Definitional unfolding of `InformationTheory.complexQuantIndex`. -/
lemma complexQuantIndex_def (Δ : ℝ) (z : ℂ) :
    complexQuantIndex Δ z = (quantIndex Δ z.re, quantIndex Δ z.im) := rfl

/-- Complex reconstruction point `Δ * k.1 + i * (Δ * k.2)` for integer index pair `k : ℤ × ℤ`. -/
def complexQuantRecon (Δ : ℝ) (k : ℤ × ℤ) : ℂ :=
  ⟨Δ * (k.1 : ℝ), Δ * (k.2 : ℝ)⟩

/-- Definitional unfolding of `InformationTheory.complexQuantRecon`. -/
lemma complexQuantRecon_def (Δ : ℝ) (k : ℤ × ℤ) :
    complexQuantRecon Δ k = ⟨Δ * (k.1 : ℝ), Δ * (k.2 : ℝ)⟩ := rfl

/-- `complexQuantIndex Δ` is Borel measurable for every `Δ : ℝ`. -/
@[fun_prop] theorem measurable_complexQuantIndex (Δ : ℝ) : Measurable (complexQuantIndex Δ) :=
  ((measurable_quantIndex Δ).comp Complex.continuous_re.measurable).prodMk
    ((measurable_quantIndex Δ).comp Complex.continuous_im.measurable)

/-- `complexScalarQuantizer Δ z` factors as `complexQuantRecon Δ (complexQuantIndex Δ z)`. -/
theorem complexScalarQuantizer_eq_complexQuantRecon (Δ : ℝ) (z : ℂ) :
    complexScalarQuantizer Δ z = complexQuantRecon Δ (complexQuantIndex Δ z) := rfl

/-- Conditional discrete Shannon entropy $H(Q_\Delta(X + Z) \mid Z)$ (in nats) of a real random
variable $X \sim P$ quantized with step size $\Delta$ and independent uniform dither
$Z \sim \mathrm{Unif}(-\Delta/2, \Delta/2)$. -/
def condQuantizedEntropy (P : Measure ℝ) (Δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) P ∂(zivDitherMeasure Δ)

/-- Definitional unfolding of `InformationTheory.condQuantizedEntropy`. -/
lemma condQuantizedEntropy_def (P : Measure ℝ) (Δ : ℝ) :
    condQuantizedEntropy P Δ =
      ∫⁻ z : ℝ, shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) P ∂(zivDitherMeasure Δ) := rfl

/-- Conditional discrete Shannon entropy $H_{\mathrm{bits}}(Q_\Delta(X + Z) \mid Z)$ in bits. -/
def condQuantizedEntropyBits (P : Measure ℝ) (Δ : ℝ) : ℝ :=
  (condQuantizedEntropy P Δ).toReal / Real.log 2

/-- Definitional unfolding of `InformationTheory.condQuantizedEntropyBits`. -/
lemma condQuantizedEntropyBits_def (P : Measure ℝ) (Δ : ℝ) :
    condQuantizedEntropyBits P Δ = (condQuantizedEntropy P Δ).toReal / Real.log 2 := rfl

/-- Conditional discrete Shannon entropy $H(Q_\Delta^{\mathbb{C}}(W + (1+i)Z) \mid Z)$ (in nats)
of a complex random variable $W \sim P$ quantized with step size $\Delta$ and independent diagonal
uniform dither $(1 + i) Z$, $Z \sim \mathrm{Unif}(-\Delta/2, \Delta/2)$. -/
def condComplexQuantizedEntropy (P : Measure ℂ) (Δ : ℝ) : ℝ≥0∞ :=
  ∫⁻ z : ℝ, shannonEntropyRV
    (fun w : ℂ ↦ complexQuantIndex Δ (w + (1 + Complex.I) * (z : ℂ))) P ∂(zivDitherMeasure Δ)

/-- Definitional unfolding of `InformationTheory.condComplexQuantizedEntropy`. -/
lemma condComplexQuantizedEntropy_def (P : Measure ℂ) (Δ : ℝ) :
    condComplexQuantizedEntropy P Δ =
      ∫⁻ z : ℝ, shannonEntropyRV
        (fun w : ℂ ↦ complexQuantIndex Δ (w + (1 + Complex.I) * (z : ℂ))) P
        ∂(zivDitherMeasure Δ) := rfl

/-- Conditional discrete Shannon entropy in bits for complex dithered scalar quantization. -/
def condComplexQuantizedEntropyBits (P : Measure ℂ) (Δ : ℝ) : ℝ :=
  (condComplexQuantizedEntropy P Δ).toReal / Real.log 2

/-- Definitional unfolding of `InformationTheory.condComplexQuantizedEntropyBits`. -/
lemma condComplexQuantizedEntropyBits_def (P : Measure ℂ) (Δ : ℝ) :
    condComplexQuantizedEntropyBits P Δ =
      (condComplexQuantizedEntropy P Δ).toReal / Real.log 2 := rfl

end QuantizerIndices

section ZivConditionalEntropy

private lemma negMulLog_le_four_rpow {t : ℝ} (ht : 0 ≤ t) :
    Real.negMulLog t ≤ 4 * t ^ (3 / 4 : ℝ) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp [Real.negMulLog]
  · rcases le_or_gt 1 t with ht1 | ht1
    · have hle : Real.negMulLog t ≤ 0 := by
        rw [Real.negMulLog, neg_mul, neg_nonpos]
        exact mul_nonneg ht_pos.le (Real.log_nonneg ht1)
      exact hle.trans (by positivity)
    · let u : ℝ := t ^ (1 / 4 : ℝ)
      have hu_pos : 0 < u := Real.rpow_pos_of_pos ht_pos _
      have hu4 : u ^ 4 = t := by
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        norm_num
      have hu3 : u ^ 3 = t ^ (3 / 4 : ℝ) := by
        dsimp only [u]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
        norm_num
      have hu_bound : -u * Real.log u ≤ 1 := by
        have h1 : Real.log u⁻¹ ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
        have h2 : u * Real.log u⁻¹ ≤ u * (u⁻¹ - 1) :=
          mul_le_mul_of_nonneg_left h1 hu_pos.le
        rw [Real.log_inv, mul_neg, ← neg_mul, mul_sub, mul_inv_cancel₀ hu_pos.ne', mul_one] at h2
        linarith
      calc
        Real.negMulLog t
            = -t * Real.log t := congrFun Real.negMulLog_def t
        _ = -(u ^ 4) * Real.log (u ^ 4) := by rw [hu4]
        _ = 4 * u ^ 3 * (-u * Real.log u) := by
            rw [Real.log_pow, Nat.cast_ofNat]; ring
        _ ≤ 4 * u ^ 3 * 1 := mul_le_mul_of_nonneg_left hu_bound (by positivity)
        _ = 4 * t ^ (3 / 4 : ℝ) := by rw [mul_one, hu3]

private lemma negMulLog_mul_eq {Δ p : ℝ} (hΔ : 0 < Δ) (hp : 0 ≤ p) :
    Real.negMulLog (Δ * p) = Δ * Real.negMulLog p - (Δ * Real.log Δ) * p := by
  rcases eq_or_lt_of_le hp with rfl | hp_pos
  · simp [Real.negMulLog]
  · simp only [Real.negMulLog_def]
    rw [Real.log_mul hΔ.ne' hp_pos.ne']
    ring

private lemma finite_of_finset_card_le {S : Set ℝ} :
    ∀ N : ℕ, (∀ s : Finset ℝ, (s : Set ℝ) ⊆ S → s.card ≤ N) → S.Finite
  | 0, h => by
    have hempty : S = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have h1 := h {x} (Finset.singleton_subset_set_iff.mpr hx)
      simp at h1
    rw [hempty]
    exact Set.finite_empty
  | N + 1, h => by
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact Set.finite_empty
    · have hsub_fin : (S \ {x₀}).Finite := by
        refine finite_of_finset_card_le N fun s hs ↦ ?_
        have hx₀_not : x₀ ∉ s := fun hmem ↦ (hs hmem).2 (Set.mem_singleton x₀)
        have hsub' : ((insert x₀ s : Finset ℝ) : Set ℝ) ⊆ S := by
          rw [Finset.coe_insert]
          exact Set.insert_subset hx₀ (hs.trans Set.sdiff_subset)
        have hcard := h (insert x₀ s) hsub'
        rw [Finset.card_insert_of_notMem hx₀_not] at hcard
        omega
      refine (hsub_fin.insert x₀).subset fun x hx ↦ ?_
      by_cases hxx : x = x₀
      · exact Or.inl hxx
      · exact Or.inr ⟨hx, hxx⟩

private lemma countable_atoms_real (P : Measure ℝ) [IsFiniteMeasure P] :
    { x : ℝ | P {x} ≠ 0 }.Countable := by
  have heq : { x : ℝ | P {x} ≠ 0 } =
      ⋃ n : ℕ, { x : ℝ | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ P {x} } := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, ne_eq]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hx
      refine ⟨n, le_trans ?_ hn.le⟩
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr (Nat.le_succ n))
    · rintro ⟨n, hn⟩ h0
      rw [h0] at hn
      have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
      exact not_lt_of_ge hn hpos
  rw [heq]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  let c : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hc_pos : 0 < c := ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top (n + 1))
  have hc_top : c ≠ ∞ := ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))
  have hdiv_top : P Set.univ / c ≠ ∞ :=
    ENNReal.div_ne_top (measure_ne_top P Set.univ) hc_pos.ne'
  refine finite_of_finset_card_le ⌊(P Set.univ / c).toReal⌋₊ fun s hs ↦ ?_
  have hsum : (s.card : ℝ≥0∞) * c ≤ P Set.univ := by
    calc
      (s.card : ℝ≥0∞) * c
          = ∑ _ ∈ s, c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x ∈ s, P {x} := Finset.sum_le_sum fun x hx ↦ hs hx
      _ = P (s : Set ℝ) := by
          have hunion : (s : Set ℝ) = ⋃ x ∈ s, ({x} : Set ℝ) := by ext y; simp
          rw [hunion]
          exact (measure_biUnion_finset (fun x _ y _ hxy ↦ disjoint_singleton.mpr hxy)
            fun _ _ ↦ measurableSet_singleton _).symm
      _ ≤ P Set.univ := measure_mono (Set.subset_univ _)
  have hle_div : (s.card : ℝ≥0∞) ≤ P Set.univ / c :=
    (ENNReal.le_div_iff_mul_le (Or.inl hc_pos.ne') (Or.inl hc_top)).mpr hsum
  have hle_real : (s.card : ℝ) ≤ (P Set.univ / c).toReal := by
    have h := ENNReal.toReal_mono hdiv_top hle_div
    simpa using h
  exact Nat.le_floor hle_real

private def ditherSmoothedDensity (P : Measure ℝ) (Δ y : ℝ) : ℝ :=
  Δ⁻¹ * P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2))

private lemma ditherSmoothedDensity_nonneg (P : Measure ℝ) {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    0 ≤ ditherSmoothedDensity P Δ y :=
  mul_nonneg (inv_nonneg.mpr hΔ.le) measureReal_nonneg

private lemma ditherSmoothedDensity_le_inv (P : Measure ℝ) [IsProbabilityMeasure P]
    {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    ditherSmoothedDensity P Δ y ≤ Δ⁻¹ := by
  dsimp only [ditherSmoothedDensity]
  have hle : P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2)) ≤ 1 := by
    have h := measureReal_mono (μ := P) (Set.subset_univ (Set.Ioo (y - Δ / 2) (y + Δ / 2)))
    rwa [probReal_univ] at h
  exact mul_le_of_le_one_right (inv_nonneg.mpr hΔ.le) hle

private lemma measurable_ditherSmoothedDensity (P : Measure ℝ) [IsProbabilityMeasure P] (Δ : ℝ) :
    Measurable (ditherSmoothedDensity P Δ) := by
  unfold ditherSmoothedDensity
  have h1 : Measurable fun y : ℝ ↦ P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2)) := by
    have h_eq : (fun y : ℝ ↦ P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2))) =
        fun y : ℝ ↦ ∫ x : ℝ,
          (Set.Ioo (y - Δ / 2) (y + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) x ∂P := by
      ext y
      rw [show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one measurableSet_Ioo]
    rw [h_eq]
    refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left ?_)
    have hset : { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) } =
        { p : ℝ × ℝ | p.2 - Δ / 2 < p.1 } ∩ { p : ℝ × ℝ | p.1 < p.2 + Δ / 2 } := rfl
    have hm : MeasurableSet { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) } := by
      rw [hset]
      exact (measurableSet_lt (measurable_snd.sub measurable_const) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.add measurable_const))
    have hind_eq : (Function.uncurry fun (x y : ℝ) ↦
        (Set.Ioo (y - Δ / 2) (y + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) x) =
        { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) }.indicator
          (fun _ ↦ (1 : ℝ)) := by
      ext ⟨x, y⟩
      simp only [Function.uncurry_apply_pair, Set.mem_ofPred_eq, Set.indicator_apply]
    rw [hind_eq]
    exact stronglyMeasurable_const.indicator hm
  exact measurable_const.mul h1

private lemma ditherSmoothedDensity_tail_bound (P : Measure ℝ) [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {Δ : ℝ} (hΔ : 0 < Δ) {y : ℝ} (hy : Δ ≤ |y|) :
    ditherSmoothedDensity P Δ y ≤ 4 * (∫ x : ℝ, x ^ 2 ∂P) / (Δ * y ^ 2) := by
  let M₂ : ℝ := ∫ x : ℝ, x ^ 2 ∂P
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) P := h2.integrable_sq
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hy_pos : 0 < |y| := lt_of_lt_of_le hΔ hy
  have hsub : Set.Ioo (y - Δ / 2) (y + Δ / 2) ⊆ { x : ℝ | (|y| / 2) ^ 2 ≤ x ^ 2 } := by
    intro x ⟨hx1, hx2⟩
    simp only [Set.mem_ofPred_eq]
    have habs : |y| / 2 ≤ |x| := by
      rcases le_or_gt 0 y with hy0 | hy0
      · rw [abs_of_nonneg hy0] at hy ⊢
        have hx_pos : 0 < x := by linarith
        rw [abs_of_pos hx_pos]
        linarith
      · rw [abs_of_neg hy0] at hy ⊢
        have hx_neg : x < 0 := by linarith
        rw [abs_of_neg hx_neg]
        linarith
    calc
      (|y| / 2) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) habs 2
      _ = x ^ 2 := sq_abs x
  have hmarkov : P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2)) ≤ M₂ / (|y| / 2) ^ 2 := by
    have h1 := measureReal_mono (μ := P) hsub
    have h2' := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
      hsq_int ((|y| / 2) ^ 2)
    have hpos_sq : 0 < (|y| / 2) ^ 2 := by positivity
    exact h1.trans ((le_div_iff₀' hpos_sq).mpr h2')
  dsimp only [ditherSmoothedDensity]
  have hysq : |y| ^ 2 = y ^ 2 := sq_abs y
  calc
    Δ⁻¹ * P.real (Set.Ioo (y - Δ / 2) (y + Δ / 2))
        ≤ Δ⁻¹ * (M₂ / (|y| / 2) ^ 2) := mul_le_mul_of_nonneg_left hmarkov (inv_nonneg.mpr hΔ.le)
    _ = 4 * M₂ / (Δ * y ^ 2) := by
        rw [div_pow, hysq]
        field_simp [hΔ.ne', hy_pos.ne']
        ring

private lemma integrable_ditherSmoothedDensity_and_negMulLog
    (P : Measure ℝ) [IsProbabilityMeasure P] (h2 : MemLp id 2 P) {Δ : ℝ} (hΔ : 0 < Δ) :
    Integrable (ditherSmoothedDensity P Δ) volume ∧
      Integrable (fun y : ℝ ↦ Real.negMulLog (ditherSmoothedDensity P Δ y)) volume := by
  let f := ditherSmoothedDensity P Δ
  have hf_meas : Measurable f := measurable_ditherSmoothedDensity P Δ
  let M₂ : ℝ := ∫ x : ℝ, x ^ 2 ∂P
  have hM₂_nn : 0 ≤ M₂ := integral_nonneg fun _ ↦ sq_nonneg _
  let C_tail : ℝ := 4 * M₂ / Δ
  have hC_nn : 0 ≤ C_tail := div_nonneg (mul_nonneg (by norm_num) hM₂_nn) hΔ.le
  have hf_bound : ∀ y : ℝ, ‖f y‖ ≤
      (Set.Icc (-Δ) Δ).indicator (fun _ ↦ Δ⁻¹) y +
        (Set.Ioi Δ).indicator (fun t ↦ C_tail * t ^ (-2 : ℝ)) y +
        (Set.Iio (-Δ)).indicator (fun t ↦ C_tail * (-t) ^ (-2 : ℝ)) y := by
    intro y
    rw [Real.norm_of_nonneg (ditherSmoothedDensity_nonneg P hΔ y)]
    rcases lt_or_ge y (-Δ) with hy_lo | hy_ge_lo
    · have habs : Δ ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
      have htail := ditherSmoothedDensity_tail_bound P h2 hΔ habs
      have hnot1 : y ∉ Set.Icc (-Δ) Δ := fun h ↦ by linarith [h.1]
      have hnot2 : y ∉ Set.Ioi Δ := fun h ↦ by linarith [Set.mem_Ioi.mp h]
      simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
        Set.indicator_of_mem (Set.mem_Iio.mpr hy_lo), zero_add]
      refine htail.trans_eq ?_
      dsimp only [C_tail]
      rw [Real.rpow_neg (by linarith : 0 ≤ -y),
        show (-y) ^ (2 : ℝ) = (-y) ^ (2 : ℕ) from Real.rpow_natCast (-y) 2, neg_sq]
      ring
    · rcases lt_or_ge Δ y with hy_gt | hy_le_hi
      · have habs : Δ ≤ |y| := by rw [abs_of_nonneg (by linarith)]; linarith
        have htail := ditherSmoothedDensity_tail_bound P h2 hΔ habs
        have hnot1 : y ∉ Set.Icc (-Δ) Δ := fun h ↦ by linarith [h.2]
        have hnot3 : y ∉ Set.Iio (-Δ) := fun h ↦ by linarith [Set.mem_Iio.mp h]
        simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot3,
          Set.indicator_of_mem (Set.mem_Ioi.mpr hy_gt), zero_add, add_zero]
        refine htail.trans_eq ?_
        dsimp only [C_tail]
        rw [Real.rpow_neg (by linarith : 0 ≤ y),
          show y ^ (2 : ℝ) = y ^ (2 : ℕ) from Real.rpow_natCast y 2]
        ring
      · have hmem : y ∈ Set.Icc (-Δ) Δ := ⟨hy_ge_lo, hy_le_hi⟩
        have hnot2 : y ∉ Set.Ioi Δ := fun h ↦ by linarith [Set.mem_Ioi.mp h]
        have hnot3 : y ∉ Set.Iio (-Δ) := fun h ↦ by linarith [Set.mem_Iio.mp h]
        simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot2,
          Set.indicator_of_notMem hnot3, add_zero]
        exact ditherSmoothedDensity_le_inv P hΔ y
  have hint_Ioi : IntegrableOn (fun t : ℝ ↦ t ^ (-2 : ℝ)) (Set.Ioi Δ) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hΔ
  have hint_Iio : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-2 : ℝ)) (Set.Iio (-Δ)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ t ^ (-2 : ℝ)) (s := Set.Ioi Δ)
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Ioi Δ = Set.Iio (-Δ) := by ext t; simp
    rw [hpre] at hcomp
    exact hcomp.mpr hint_Ioi
  have hint_dom : Integrable (fun y : ℝ ↦
      (Set.Icc (-Δ) Δ).indicator (fun _ ↦ Δ⁻¹) y +
        (Set.Ioi Δ).indicator (fun t ↦ C_tail * t ^ (-2 : ℝ)) y +
        (Set.Iio (-Δ)).indicator (fun t ↦ C_tail * (-t) ^ (-2 : ℝ)) y) volume :=
    ((IntegrableOn.integrable_indicator
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc).add
      (IntegrableOn.integrable_indicator (hint_Ioi.const_mul C_tail) measurableSet_Ioi)).add
      (IntegrableOn.integrable_indicator (hint_Iio.const_mul C_tail) measurableSet_Iio)
  have hf_int : Integrable f volume :=
    hint_dom.mono' hf_meas.aestronglyMeasurable (ae_of_all _ hf_bound)
  refine ⟨hf_int, ?_⟩
  let C_nml : ℝ := 4 * C_tail ^ (3 / 4 : ℝ)
  have hC_nml_nn : 0 ≤ C_nml := by positivity
  have hnml_bound : ∀ y : ℝ, ‖Real.negMulLog (f y)‖ ≤
      (Set.Icc (-Δ) Δ).indicator (fun _ ↦ 4 * Δ⁻¹ ^ (3 / 4 : ℝ)) y +
        (Set.Ioi Δ).indicator (fun t ↦ C_nml * t ^ (-3 / 2 : ℝ)) y +
        (Set.Iio (-Δ)).indicator (fun t ↦ C_nml * (-t) ^ (-3 / 2 : ℝ)) y +
        Δ⁻¹ * f y := by
    intro y
    have hf_nn : 0 ≤ f y := ditherSmoothedDensity_nonneg P hΔ y
    have hf_le_inv : f y ≤ Δ⁻¹ := ditherSmoothedDensity_le_inv P hΔ y
    have hstep1 : ‖Real.negMulLog (f y)‖ ≤ 4 * (f y) ^ (3 / 4 : ℝ) + Δ⁻¹ * f y := by
      have habs : |Real.negMulLog (f y)| ≤ 4 * (f y) ^ (3 / 4 : ℝ) + Δ⁻¹ * f y := by
        rw [abs_le]
        refine ⟨?_, (negMulLog_le_four_rpow hf_nn).trans
          (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hΔ.le) hf_nn))⟩
        rcases le_or_gt 1 (f y) with hf1 | hf1
        · have hlog_le : Real.log (f y) ≤ f y - 1 := Real.log_le_sub_one_of_pos (by linarith)
          have hmul : f y * Real.log (f y) ≤ f y * (f y - 1) :=
            mul_le_mul_of_nonneg_left hlog_le hf_nn
          have hsub_le : f y * (f y - 1) ≤ Δ⁻¹ * f y := by
            nlinarith
          have hrpow_nn : 0 ≤ 4 * (f y) ^ (3 / 4 : ℝ) := by positivity
          change -(4 * (f y) ^ (3 / 4 : ℝ) + Δ⁻¹ * f y) ≤ -f y * Real.log (f y)
          linarith
        · have hnml_nn : 0 ≤ Real.negMulLog (f y) := Real.negMulLog_nonneg hf_nn hf1.le
          have hrhs_nn : 0 ≤ 4 * (f y) ^ (3 / 4 : ℝ) + Δ⁻¹ * f y := by positivity
          linarith
      rwa [Real.norm_eq_abs]
    have htail_rpow : 4 * (f y) ^ (3 / 4 : ℝ) ≤
        (Set.Icc (-Δ) Δ).indicator (fun _ ↦ 4 * Δ⁻¹ ^ (3 / 4 : ℝ)) y +
          (Set.Ioi Δ).indicator (fun t ↦ C_nml * t ^ (-3 / 2 : ℝ)) y +
          (Set.Iio (-Δ)).indicator (fun t ↦ C_nml * (-t) ^ (-3 / 2 : ℝ)) y := by
      rcases lt_or_ge y (-Δ) with hy_lo | hy_ge_lo
      · have habs : Δ ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
        have htail : f y ≤ C_tail * (-y) ^ (-2 : ℝ) := by
          refine (ditherSmoothedDensity_tail_bound P h2 hΔ habs).trans_eq ?_
          dsimp only [C_tail]
          rw [Real.rpow_neg (by linarith : 0 ≤ -y),
            show (-y) ^ (2 : ℝ) = (-y) ^ (2 : ℕ) from Real.rpow_natCast (-y) 2, neg_sq]
          ring
        have hnot1 : y ∉ Set.Icc (-Δ) Δ := fun h ↦ by linarith [h.1]
        have hnot2 : y ∉ Set.Ioi Δ := fun h ↦ by linarith [Set.mem_Ioi.mp h]
        simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot2,
          Set.indicator_of_mem (Set.mem_Iio.mpr hy_lo), zero_add]
        refine (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hf_nn htail (by norm_num)) (by norm_num)).trans_eq ?_
        rw [Real.mul_rpow hC_nn (Real.rpow_nonneg (by linarith) _),
          ← Real.rpow_mul (by linarith : 0 ≤ -y)]
        dsimp only [C_nml]
        norm_num
        ring
      · rcases lt_or_ge Δ y with hy_gt | hy_le_hi
        · have habs : Δ ≤ |y| := by rw [abs_of_nonneg (by linarith)]; linarith
          have htail : f y ≤ C_tail * y ^ (-2 : ℝ) := by
            refine (ditherSmoothedDensity_tail_bound P h2 hΔ habs).trans_eq ?_
            dsimp only [C_tail]
            rw [Real.rpow_neg (by linarith : 0 ≤ y),
              show y ^ (2 : ℝ) = y ^ (2 : ℕ) from Real.rpow_natCast y 2]
            ring
          have hnot1 : y ∉ Set.Icc (-Δ) Δ := fun h ↦ by linarith [h.2]
          have hnot3 : y ∉ Set.Iio (-Δ) := fun h ↦ by linarith [Set.mem_Iio.mp h]
          simp only [Set.indicator_of_notMem hnot1, Set.indicator_of_notMem hnot3,
            Set.indicator_of_mem (Set.mem_Ioi.mpr hy_gt), zero_add, add_zero]
          refine (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hf_nn htail (by norm_num)) (by norm_num)).trans_eq ?_
          rw [Real.mul_rpow hC_nn (Real.rpow_nonneg (by linarith) _),
            ← Real.rpow_mul (by linarith : 0 ≤ y)]
          dsimp only [C_nml]
          norm_num
          ring
        · have hmem : y ∈ Set.Icc (-Δ) Δ := ⟨hy_ge_lo, hy_le_hi⟩
          have hnot2 : y ∉ Set.Ioi Δ := fun h ↦ by linarith [Set.mem_Ioi.mp h]
          have hnot3 : y ∉ Set.Iio (-Δ) := fun h ↦ by linarith [Set.mem_Iio.mp h]
          simp only [Set.indicator_of_mem hmem, Set.indicator_of_notMem hnot2,
            Set.indicator_of_notMem hnot3, add_zero]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hf_nn hf_le_inv (by norm_num)) (by norm_num)
    linarith
  have hint_Ioi32 : IntegrableOn (fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) (Set.Ioi Δ) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hΔ
  have hint_Iio32 : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-3 / 2 : ℝ)) (Set.Iio (-Δ)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun t : ℝ ↦ t ^ (-3 / 2 : ℝ)) (s := Set.Ioi Δ)
      (MeasurableEquiv.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Ioi Δ = Set.Iio (-Δ) := by ext t; simp
    rw [hpre] at hcomp
    exact hcomp.mpr hint_Ioi32
  have hint_nml_dom : Integrable (fun y : ℝ ↦
      (Set.Icc (-Δ) Δ).indicator (fun _ ↦ 4 * Δ⁻¹ ^ (3 / 4 : ℝ)) y +
        (Set.Ioi Δ).indicator (fun t ↦ C_nml * t ^ (-3 / 2 : ℝ)) y +
        (Set.Iio (-Δ)).indicator (fun t ↦ C_nml * (-t) ^ (-3 / 2 : ℝ)) y +
        Δ⁻¹ * f y) volume :=
    (((IntegrableOn.integrable_indicator
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc).add
      (IntegrableOn.integrable_indicator (hint_Ioi32.const_mul C_nml) measurableSet_Ioi)).add
      (IntegrableOn.integrable_indicator (hint_Iio32.const_mul C_nml) measurableSet_Iio)).add
      (hf_int.const_mul Δ⁻¹)
  exact hint_nml_dom.mono' (Real.continuous_negMulLog.measurable.comp hf_meas).aestronglyMeasurable
    (ae_of_all _ hnml_bound)

private lemma conv_zivDitherMeasure_eq_withDensity (P : Measure ℝ) [IsProbabilityMeasure P]
    {Δ : ℝ} (hΔ : 0 < Δ) :
    P ∗ zivDitherMeasure Δ =
      volume.withDensity fun y ↦ ENNReal.ofReal (ditherSmoothedDensity P Δ y) := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  have hadd_meas : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  ext s hs
  rw [Measure.conv, Measure.map_apply hadd_meas hs, Measure.prod_apply (hadd_meas hs),
    withDensity_apply _ hs]
  have hinner : ∀ x : ℝ, (zivDitherMeasure Δ) (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) =
      ∫⁻ y in s,
        ENNReal.ofReal (Δ⁻¹ * (Set.Ioo (y - Δ / 2) (y + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) x)
        ∂volume := fun x ↦ by
    rw [zivDitherMeasure_eq_uniformMeasure, TauCeti.Probability.uniformMeasure_apply]
    have hpre : (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) ∩ Set.Ioo (-Δ / 2) (Δ / 2) =
        (fun z : ℝ ↦ z + x) ⁻¹' (s ∩ Set.Ioo (x - Δ / 2) (x + Δ / 2)) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by rwa [add_comm], by linarith, by linarith⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨by rwa [add_comm], by linarith, by linarith⟩
    have hmp := measurePreserving_add_right (volume : Measure ℝ) x
    have hvol : volume ((Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) ∩
        Set.Ioc (-Δ / 2) (Δ / 2)) =
        volume (s ∩ Set.Ioo (x - Δ / 2) (x + Δ / 2)) := by
      calc
        volume ((Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) ∩ Set.Ioc (-Δ / 2) (Δ / 2))
            = volume ((Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) ∩
                Set.Ioo (-Δ / 2) (Δ / 2)) :=
              measure_congr (Filter.EventuallyEqSet.rfl.inter Ioo_ae_eq_Ioc.symm)
        _ = volume ((fun z : ℝ ↦ z + x) ⁻¹' (s ∩ Set.Ioo (x - Δ / 2) (x + Δ / 2))) := by
              rw [hpre]
        _ = volume (s ∩ Set.Ioo (x - Δ / 2) (x + Δ / 2)) :=
              hmp.measure_preimage (hs.inter measurableSet_Ioo).nullMeasurableSet
    rw [hvol, show Δ / 2 - (-Δ / 2) = Δ by ring, ← ENNReal.ofReal_inv_of_pos hΔ,
      ← lintegral_indicator hs, ← lintegral_indicator_one (hs.inter measurableSet_Ioo),
      show (1 : ℝ → ℝ≥0∞) = fun _ ↦ (1 : ℝ≥0∞) from rfl,
      ← lintegral_const_mul _ (measurable_const.indicator (hs.inter measurableSet_Ioo))]
    refine lintegral_congr fun y ↦ ?_
    by_cases hys : y ∈ s
    · by_cases hy : x ∈ Set.Ioo (y - Δ / 2) (y + Δ / 2)
      · have hy' : y ∈ Set.Ioo (x - Δ / 2) (x + Δ / 2) :=
          ⟨by linarith [hy.2], by linarith [hy.1]⟩
        simp [hys, hy, hy']
      · have hy' : y ∉ Set.Ioo (x - Δ / 2) (x + Δ / 2) := fun h ↦
          hy ⟨by linarith [h.2], by linarith [h.1]⟩
        simp [hys, hy, hy']
    · simp [hys]
  simp_rw [hinner]
  have hmeas_F : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal
      (Δ⁻¹ * (Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) p.1) := by
    have hset : { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) } =
        { p : ℝ × ℝ | p.2 - Δ / 2 < p.1 } ∩ { p : ℝ × ℝ | p.1 < p.2 + Δ / 2 } := rfl
    have hm : MeasurableSet { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) } := by
      rw [hset]
      exact (measurableSet_lt (measurable_snd.sub measurable_const) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_snd.add measurable_const))
    have heq : (fun p : ℝ × ℝ ↦ ENNReal.ofReal
        (Δ⁻¹ * (Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) p.1)) =
        { p : ℝ × ℝ | p.1 ∈ Set.Ioo (p.2 - Δ / 2) (p.2 + Δ / 2) }.indicator
          (fun _ ↦ ENNReal.ofReal Δ⁻¹) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.indicator_apply]
      split_ifs <;> simp
    rw [heq]
    exact measurable_const.indicator hm
  rw [MeasureTheory.lintegral_lintegral_swap hmeas_F.aemeasurable]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  dsimp only [ditherSmoothedDensity]
  simp_rw [ENNReal.ofReal_mul (inv_nonneg.mpr hΔ.le)]
  have hind_enn : (fun a : ℝ ↦
      ENNReal.ofReal ((Set.Ioo (y - Δ / 2) (y + Δ / 2)).indicator (fun _ ↦ (1 : ℝ)) a)) =
      (Set.Ioo (y - Δ / 2) (y + Δ / 2)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext a
    by_cases ha : a ∈ Set.Ioo (y - Δ / 2) (y + Δ / 2) <;> simp [ha]
  rw [lintegral_const_mul _ (measurable_const.indicator measurableSet_Ioo).ennreal_ofReal,
    hind_enn, lintegral_indicator measurableSet_Ioo]
  simp [Measure.real]

private lemma sum_intervalIntegral_eq_integral {g : ℝ → ℝ} (hg : Integrable g volume)
    {Δ : ℝ} (hΔ : 0 < Δ) :
    HasSum (fun k : ℤ ↦ ∫ y in ((k : ℝ) * Δ - Δ / 2)..((k : ℝ) * Δ + Δ / 2), g y)
      (∫ y : ℝ, g y) := by
  let I : ℤ → Set ℝ := fun k ↦ Set.Ioc ((k : ℝ) * Δ - Δ / 2) ((k : ℝ) * Δ + Δ / 2)
  have hdisj : Pairwise fun k₁ k₂ : ℤ ↦ Disjoint (I k₁) (I k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro y hy1 hy2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
      have hmul : ((k₁ : ℝ) + 1) * Δ ≤ (k₂ : ℝ) * Δ := mul_le_mul_of_nonneg_right hk hΔ.le
      linarith [hy1.2, hy2.1]
    · have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
      have hmul : ((k₂ : ℝ) + 1) * Δ ≤ (k₁ : ℝ) * Δ := mul_le_mul_of_nonneg_right hk hΔ.le
      linarith [hy2.2, hy1.1]
  have hcover : ∀ y : ℝ, ∃! k : ℤ, y ∈ I k := by
    intro y
    refine ⟨⌈y / Δ - 1 / 2⌉, ?_, fun k hk ↦ ?_⟩
    · simp only [I, Set.mem_Ioc]
      have h1 := Int.le_ceil (y / Δ - 1 / 2)
      have h2 := Int.ceil_lt_add_one (y / Δ - 1 / 2)
      have h1' := (mul_le_mul_iff_of_pos_right hΔ).mpr h1
      have h2' := (mul_lt_mul_iff_of_pos_right hΔ).mpr h2
      rw [sub_mul, div_mul_cancel₀ _ hΔ.ne'] at h1'
      rw [add_mul, sub_mul] at h2'
      rw [div_mul_cancel₀ _ hΔ.ne', one_mul] at h2'
      have hhalf : (1 / 2 : ℝ) * Δ = Δ / 2 := by ring
      rw [hhalf] at h1' h2'
      constructor <;> linarith
    · by_contra hne
      have h1 : y ∈ I ⌈y / Δ - 1 / 2⌉ := by
        simp only [I, Set.mem_Ioc]
        have ha := Int.le_ceil (y / Δ - 1 / 2)
        have hb := Int.ceil_lt_add_one (y / Δ - 1 / 2)
        have ha' := (mul_le_mul_iff_of_pos_right hΔ).mpr ha
        have hb' := (mul_lt_mul_iff_of_pos_right hΔ).mpr hb
        rw [sub_mul, div_mul_cancel₀ _ hΔ.ne'] at ha'
        rw [add_mul, sub_mul] at hb'
        rw [div_mul_cancel₀ _ hΔ.ne', one_mul] at hb'
        have hhalf : (1 / 2 : ℝ) * Δ = Δ / 2 := by ring
        rw [hhalf] at ha' hb'
        constructor <;> linarith
      exact Set.disjoint_left.mp (hdisj hne) hk h1
  rw [HasSum]
  have hfin_int : ∀ s : Finset ℤ,
      Integrable (fun y : ℝ ↦ ∑ k ∈ s, (I k).indicator g y) volume ∧
        (∫ y : ℝ, ∑ k ∈ s, (I k).indicator g y) = ∑ k ∈ s, ∫ y : ℝ, (I k).indicator g y := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
      have ha_int : Integrable ((I a).indicator g) volume :=
        hg.integrableOn.integrable_indicator measurableSet_Ioc
      have hsum_eq : (fun y : ℝ ↦ ∑ k ∈ insert a s', (I k).indicator g y) =
          fun y : ℝ ↦ (I a).indicator g y + ∑ k ∈ s', (I k).indicator g y :=
        funext fun y ↦ Finset.sum_insert ha
      refine ⟨?_, ?_⟩
      · rw [hsum_eq]; exact ha_int.add ih.1
      · rw [hsum_eq, integral_add ha_int ih.1, Finset.sum_insert ha, ih.2]
  have hpart : (fun s : Finset ℤ ↦
      ∑ k ∈ s, ∫ y in ((k : ℝ) * Δ - Δ / 2)..((k : ℝ) * Δ + Δ / 2), g y) =
      fun s : Finset ℤ ↦ ∫ y : ℝ, ∑ k ∈ s, (I k).indicator g y := by
    ext s
    rw [(hfin_int s).2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_of_le (by linarith), integral_indicator measurableSet_Ioc]
  rw [hpart]
  refine tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖g y‖)
    (Eventually.of_forall fun s ↦ (hfin_int s).1.aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ae_of_all _ fun y ↦ ?_) hg.norm (ae_of_all _ fun y ↦ ?_)
  · obtain ⟨k₀, hk₀, huniq⟩ := hcover y
    by_cases hmem : k₀ ∈ s
    · rw [Finset.sum_eq_single k₀
        (fun k _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (huniq k h)) _)
        (fun h ↦ absurd hmem h), Set.indicator_of_mem hk₀]
    · rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem
        (fun h ↦ hmem (huniq k h ▸ hk)) _, norm_zero]
      exact norm_nonneg _
  · obtain ⟨k₀, hk₀, huniq⟩ := hcover y
    refine tendsto_atTop_of_eventually_const (i₀ := {k₀}) fun s hs ↦ ?_
    have hmem : k₀ ∈ s := hs (Finset.mem_singleton_self k₀)
    rw [Finset.sum_eq_single k₀
      (fun k _ hne ↦ Set.indicator_of_notMem (fun h ↦ hne (huniq k h)) _)
      (fun h ↦ absurd hmem h), Set.indicator_of_mem hk₀]

private lemma diffEntropy_withDensity_ofReal {f : ℝ → ℝ} (hf_meas : Measurable f)
    (hf_nn : ∀ y, 0 ≤ f y) (hnml : Integrable (fun y ↦ Real.negMulLog (f y)) volume) :
    diffEntropy (volume.withDensity fun y ↦ ENNReal.ofReal (f y)) =
      ((∫ y : ℝ, Real.negMulLog (f y) : ℝ) : EReal) := by
  let g : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal (f y)
  have hg_meas : Measurable g := hf_meas.ennreal_ofReal
  have hrn : ((volume.withDensity g).rnDeriv volume) =ᵐ[volume] g :=
    Measure.rnDeriv_withDensity volume hg_meas
  have hae : ∀ᵐ y ∂volume,
      ((volume.withDensity g).rnDeriv volume y).toReal *
        Real.log (((volume.withDensity g).rnDeriv volume y).toReal) = -Real.negMulLog (f y) := by
    refine hrn.mono fun y hy ↦ ?_
    rw [hy]
    dsimp only [g]
    rw [ENNReal.toReal_ofReal (hf_nn y), Real.negMulLog_def]
    ring
  have hint : Integrable (fun y : ℝ ↦
      ((volume.withDensity g).rnDeriv volume y).toReal *
        Real.log (((volume.withDensity g).rnDeriv volume y).toReal)) volume :=
    hnml.neg.congr (hae.mono fun _ h ↦ h.symm)
  rw [diffEntropy_def, relDiffEntropy_of_integrable (withDensity_absolutelyContinuous _ _) hint]
  congr 1
  rw [← integral_neg]
  refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
  linarith

private lemma condQuantizedEntropy_eq_ofReal {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {Δ : ℝ} (hΔ : 0 < Δ) :
    condQuantizedEntropy P Δ =
      ENNReal.ofReal (Δ⁻¹ * ∫ y : ℝ, Real.negMulLog (Δ * ditherSmoothedDensity P Δ y)) := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  let f := ditherSmoothedDensity P Δ
  obtain ⟨hf_int, hnml_int⟩ := integrable_ditherSmoothedDensity_and_negMulLog P h2 hΔ
  have hf_nn : ∀ y, 0 ≤ f y := ditherSmoothedDensity_nonneg P hΔ
  let atoms : Set ℝ := { x : ℝ | P {x} ≠ 0 }
  have hatoms_ct : atoms.Countable := countable_atoms_real P
  let badZ : Set ℝ := ⋃ k : ℤ,
    ((fun x ↦ (k : ℝ) * Δ - Δ / 2 - x) '' atoms) ∪ ((fun x ↦ (k : ℝ) * Δ + Δ / 2 - x) '' atoms)
  have hbadZ_ct : badZ.Countable :=
    Set.countable_iUnion fun _ ↦ (hatoms_ct.image _).union (hatoms_ct.image _)
  have hbadZ_null : zivDitherMeasure Δ badZ = 0 := by
    rw [zivDitherMeasure_def, ProbabilityTheory.cond, smul_apply, smul_eq_mul,
      Measure.restrict_apply hbadZ_ct.measurableSet]
    have hvol0 : volume (badZ ∩ Set.Ioo (-Δ / 2) (Δ / 2)) = 0 :=
      measure_mono_null Set.inter_subset_left (hbadZ_ct.measure_zero volume)
    simp [hvol0]
  let g : ℝ → ℝ := fun y ↦ Real.negMulLog (Δ * f y)
  have hae_good : ∀ᵐ z ∂(zivDitherMeasure Δ), z ∉ badZ :=
    ae_iff.mpr (by simpa using hbadZ_null)
  have hae_ent : ∀ᵐ z ∂(zivDitherMeasure Δ),
      shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) P =
        ∑' k : ℤ, ENNReal.ofReal (g ((k : ℝ) * Δ - z)) := by
    refine hae_good.mono fun z hz_good ↦ ?_
    rw [shannonEntropyRV_def, shannonEntropy_def]
    refine tsum_congr fun k ↦ ?_
    congr 2
    let gq : ℝ → ℤ := fun x ↦ quantIndex Δ (x + z)
    have hgq_meas : Measurable gq := (measurable_quantIndex Δ).comp (measurable_add_const z)
    change (P.map gq).real {k} = Δ * f ((k : ℝ) * Δ - z)
    rw [Measure.real, Measure.map_apply hgq_meas (measurableSet_singleton k)]
    have hpre : gq ⁻¹' {k} =
        Set.Ico ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z) := by
      ext x
      simp only [gq, Set.mem_preimage, Set.mem_singleton_iff, quantIndex_eq_iff hΔ, Set.mem_Ico]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hno_atom : P {(k : ℝ) * Δ - Δ / 2 - z} = 0 := by
      by_contra hne
      exact hz_good (Set.mem_iUnion.mpr ⟨k, Or.inl ⟨_, hne, by ring⟩⟩)
    have hIco_eq : P (Set.Ico ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z)) =
        P (Set.Ioo ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z)) := by
      rw [← Set.Ioo_union_left (by linarith),
        measure_union (Set.disjoint_singleton_right.mpr Set.left_notMem_Ioo)
          (measurableSet_singleton _),
        hno_atom, add_zero]
    rw [hpre, hIco_eq]
    dsimp only [f, ditherSmoothedDensity, Measure.real]
    have hbounds : ((k : ℝ) * Δ - z - Δ / 2 = (k : ℝ) * Δ - Δ / 2 - z) ∧
        ((k : ℝ) * Δ - z + Δ / 2 = (k : ℝ) * Δ + Δ / 2 - z) := ⟨by ring, by ring⟩
    rw [hbounds.1, hbounds.2, ← mul_assoc, mul_inv_cancel₀ hΔ.ne', one_mul]
  have hg_int : Integrable g volume := by
    have heq : g = fun y ↦ Δ * Real.negMulLog (f y) - (Δ * Real.log Δ) * f y := funext fun y ↦
      negMulLog_mul_eq hΔ (hf_nn y)
    rw [heq]
    exact (hnml_int.const_mul Δ).sub (hf_int.const_mul (Δ * Real.log Δ))
  have hg_nn : ∀ y : ℝ, 0 ≤ g y := fun y ↦
    Real.negMulLog_nonneg (mul_nonneg hΔ.le (hf_nn y))
      ((mul_le_mul_of_nonneg_left (ditherSmoothedDensity_le_inv P hΔ y) hΔ.le).trans_eq
        (mul_inv_cancel₀ hΔ.ne'))
  have hg_meas : Measurable g := Real.continuous_negMulLog.measurable.comp
    (measurable_const.mul (measurable_ditherSmoothedDensity P Δ))
  have hterm_lint : ∀ k : ℤ,
      (∫⁻ z : ℝ, ENNReal.ofReal (g ((k : ℝ) * Δ - z)) ∂(zivDitherMeasure Δ)) =
        ENNReal.ofReal (Δ⁻¹ * ∫ y in ((k : ℝ) * Δ - Δ / 2)..((k : ℝ) * Δ + Δ / 2), g y) := by
    intro k
    rw [zivDitherMeasure_def, ProbabilityTheory.cond, lintegral_smul_measure, Real.volume_Ioo,
      show Δ / 2 - (-Δ / 2) = Δ by ring, ← ENNReal.ofReal_inv_of_pos hΔ, smul_eq_mul]
    let subK : ℝ → ℝ := fun z ↦ (k : ℝ) * Δ - z
    have hsubK_meas : Measurable subK := measurable_const.sub measurable_id
    have hmp : MeasurePreserving subK volume volume :=
      Measure.measurePreserving_sub_left (volume : Measure ℝ) ((k : ℝ) * Δ)
    have hpre_Ioo : subK ⁻¹'
        Set.Ioo ((k : ℝ) * Δ - Δ / 2) ((k : ℝ) * Δ + Δ / 2) = Set.Ioo (-Δ / 2) (Δ / 2) := by
      ext z
      simp only [subK, Set.mem_preimage, Set.mem_Ioo]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have hset_eq : (∫⁻ z in Set.Ioo (-Δ / 2) (Δ / 2), ENNReal.ofReal (g (subK z)) ∂volume) =
        ∫⁻ y in Set.Ioo ((k : ℝ) * Δ - Δ / 2) ((k : ℝ) * Δ + Δ / 2),
          ENNReal.ofReal (g y) ∂volume := by
      rw [← hpre_Ioo, ← setLIntegral_map measurableSet_Ioo hg_meas.ennreal_ofReal hsubK_meas,
        hmp.map_eq]
    change (ENNReal.ofReal Δ⁻¹ * ∫⁻ z in Set.Ioo (-Δ / 2) (Δ / 2), ENNReal.ofReal (g (subK z))) = _
    rw [hset_eq, ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (ae_of_all _ hg_nn),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hΔ.le)]
    congr 2
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
  have hhasSum : HasSum (fun k : ℤ ↦ ∫ y in ((k : ℝ) * Δ - Δ / 2)..((k : ℝ) * Δ + Δ / 2), g y)
      (∫ y : ℝ, g y) := sum_intervalIntegral_eq_integral hg_int hΔ
  have hmeas_term : ∀ k : ℤ,
      AEMeasurable (fun z : ℝ ↦ ENNReal.ofReal (g ((k : ℝ) * Δ - z))) (zivDitherMeasure Δ) :=
    fun k ↦ (hg_meas.comp (measurable_const.sub measurable_id)).ennreal_ofReal.aemeasurable
  rw [condQuantizedEntropy_def, lintegral_congr_ae hae_ent]
  change ∫⁻ z : ℝ, ∑' k : ℤ, ENNReal.ofReal (g ((k : ℝ) * Δ - z)) ∂(zivDitherMeasure Δ) = _
  rw [lintegral_tsum hmeas_term]
  simp_rw [hterm_lint]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun k ↦ mul_nonneg (inv_nonneg.mpr hΔ.le)
      (intervalIntegral.integral_nonneg (by linarith) fun y _ ↦ hg_nn y))
    (hhasSum.summable.mul_left Δ⁻¹),
    (hhasSum.mul_left Δ⁻¹).tsum_eq]

/-- **Ziv's Conditional Quantized Entropy Identity**: for any square-integrable probability measure
`P` on `ℝ` (`MemLp id 2 P`) and step size `0 < Δ`, the conditional discrete Shannon entropy (in
bits) of `quantIndex Δ (X + Z)` given independent uniform dither `Z ~ zivDitherMeasure Δ` equals
`((diffEntropy (P ∗ zivDitherMeasure Δ)).toReal - Real.log Δ) / Real.log 2`. -/
theorem condQuantizedEntropyBits_eq_diffEntropy_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {Δ : ℝ} (hΔ : 0 < Δ) :
    condQuantizedEntropyBits P Δ =
      ((diffEntropy (P ∗ zivDitherMeasure Δ)).toReal - Real.log Δ) / Real.log 2 := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  let f := ditherSmoothedDensity P Δ
  obtain ⟨hf_int, hnml_int⟩ := integrable_ditherSmoothedDensity_and_negMulLog P h2 hΔ
  have hf_nn : ∀ y, 0 ≤ f y := ditherSmoothedDensity_nonneg P hΔ
  have hf_conv := conv_zivDitherMeasure_eq_withDensity P hΔ
  have hdiff_eq :
      (diffEntropy (P ∗ zivDitherMeasure Δ)).toReal = ∫ y : ℝ, Real.negMulLog (f y) := by
    rw [hf_conv,
      diffEntropy_withDensity_ofReal (measurable_ditherSmoothedDensity P Δ) hf_nn hnml_int,
      EReal.toReal_coe]
  have hf_int_one : (∫ y : ℝ, f y) = 1 := by
    have hprob : (P ∗ zivDitherMeasure Δ) Set.univ = 1 := measure_univ
    rw [hf_conv, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)] at hprob
    exact (ENNReal.ofReal_eq_one.mp hprob)
  have hg_nn : ∀ y : ℝ, 0 ≤ Real.negMulLog (Δ * f y) := fun y ↦
    Real.negMulLog_nonneg (mul_nonneg hΔ.le (hf_nn y))
      ((mul_le_mul_of_nonneg_left (ditherSmoothedDensity_le_inv P hΔ y) hΔ.le).trans_eq
        (mul_inv_cancel₀ hΔ.ne'))
  have hg_integral : (∫ y : ℝ, Real.negMulLog (Δ * f y)) =
      Δ * (∫ y : ℝ, Real.negMulLog (f y)) - Δ * Real.log Δ := by
    have heq : (fun y : ℝ ↦ Real.negMulLog (Δ * f y)) =
        fun y ↦ Δ * Real.negMulLog (f y) - (Δ * Real.log Δ) * f y := funext fun y ↦
      negMulLog_mul_eq hΔ (hf_nn y)
    rw [heq, integral_sub (hnml_int.const_mul Δ) (hf_int.const_mul (Δ * Real.log Δ)),
      integral_const_mul, integral_const_mul, hf_int_one, mul_one]
  rw [condQuantizedEntropyBits_def, condQuantizedEntropy_eq_ofReal h2 hΔ,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hΔ.le) (integral_nonneg hg_nn)),
    hg_integral, hdiff_eq]
  congr 1
  field_simp [hΔ.ne']

private lemma condQuantizedEntropy_ne_top {P : Measure ℝ} [IsProbabilityMeasure P]
    (h2 : MemLp id 2 P) {Δ : ℝ} (hΔ : 0 < Δ) :
    condQuantizedEntropy P Δ ≠ ⊤ := by
  rw [condQuantizedEntropy_eq_ofReal h2 hΔ]
  exact ENNReal.ofReal_ne_top

/-- **Real Gaussian dithered quantization entropy upper bound**: for a centered real Gaussian
`gaussianReal 0 v` and step size `0 < Δ`, `condQuantizedEntropyBits (gaussianReal 0 v) Δ ≤
(1 / 2) * Real.logb 2 (2 * π * e * (v / Δ^2 + 1/12))`. -/
theorem condQuantizedEntropyBits_gaussianReal_le (v : ℝ≥0) {Δ : ℝ} (hΔ : 0 < Δ) :
    condQuantizedEntropyBits (gaussianReal 0 v) Δ ≤
      (1 / 2 : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 * ((v : ℝ) / Δ ^ 2 + 1 / 12)) := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  let μ : Measure ℝ := gaussianReal 0 v ∗ zivDitherMeasure Δ
  have hmem_ziv : MemLp id 2 (zivDitherMeasure Δ) := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, zivDitherMeasure_eq_uniformMeasure]
    exact TauCeti.Probability.integrable_uniformMeasure (continuous_pow 2).integrableOn_Ioc
  have hziv_mean : ∫ z : ℝ, z ∂(zivDitherMeasure Δ) = 0 := by
    rw [zivDitherMeasure_eq_uniformMeasure,
      TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul, integral_id]
    ring
  have hziv_sq : ∫ z : ℝ, z ^ 2 ∂(zivDitherMeasure Δ) = Δ ^ 2 / 12 := by
    rw [zivDitherMeasure_eq_uniformMeasure,
      TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul, integral_pow,
      show Δ / 2 - (-Δ / 2) = Δ by ring]
    field_simp [hΔ.ne']; ring
  have hgauss_sq : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
    have h := integral_sub_sq_eq_variance_add_sq (P := gaussianReal 0 v)
      (memLp_id_gaussianReal 2) 0
    simpa using h
  have hprod_sq_int : Integrable (fun p : ℝ × ℝ ↦ (p.1 + p.2) ^ 2)
      ((gaussianReal 0 v).prod (zivDitherMeasure Δ)) := by
    have h1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) ((gaussianReal 0 v).prod (zivDitherMeasure Δ)) :=
      (memLp_id_gaussianReal 2).integrable_sq.comp_fst (ν := zivDitherMeasure Δ)
    have h2 : Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) ((gaussianReal 0 v).prod (zivDitherMeasure Δ)) :=
      hmem_ziv.integrable_sq.comp_snd (μ := gaussianReal 0 v)
    refine ((h1.add h2).const_mul 2).mono'
      (((measurable_fst.add measurable_snd).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ ?_)
    change ‖(p.1 + p.2) ^ 2‖ ≤ 2 * (p.1 ^ 2 + p.2 ^ 2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (p.1 - p.2)]
  have hadd_meas : Measurable fun p : ℝ × ℝ ↦ p.1 + p.2 := measurable_fst.add measurable_snd
  have hconv_eq : μ = ((gaussianReal 0 v).prod (zivDitherMeasure Δ)).map
      (fun p : ℝ × ℝ ↦ p.1 + p.2) := rfl
  have hμ_mem : MemLp id 2 μ := by
    rw [memLp_two_iff_integrable_sq aestronglyMeasurable_id, hconv_eq]
    exact (integrable_map_measure (f := fun p : ℝ × ℝ ↦ p.1 + p.2) (g := fun y : ℝ ↦ y ^ 2)
      (continuous_pow 2).aestronglyMeasurable hadd_meas.aemeasurable).mpr hprod_sq_int
  have hμ_sq : ∫ y : ℝ, y ^ 2 ∂μ = (v : ℝ) + Δ ^ 2 / 12 := by
    rw [hconv_eq, integral_map hadd_meas.aemeasurable
      (continuous_pow 2).aestronglyMeasurable, integral_prod _ hprod_sq_int]
    have hinner : ∀ x : ℝ, (∫ z : ℝ, (x + z) ^ 2 ∂(zivDitherMeasure Δ)) = x ^ 2 + Δ ^ 2 / 12 := by
      intro x
      have hsub : (fun z : ℝ ↦ (x + z) ^ 2) = fun z ↦ (x ^ 2 + 2 * x * z) + z ^ 2 := by
        ext z; ring
      have hlin : Integrable (fun z : ℝ ↦ 2 * x * z) (zivDitherMeasure Δ) :=
        (hmem_ziv.integrable (by norm_num)).const_mul (2 * x)
      have hsq : Integrable (fun z : ℝ ↦ z ^ 2) (zivDitherMeasure Δ) :=
        hmem_ziv.integrable_sq
      have hquad : Integrable (fun z : ℝ ↦ x ^ 2 + 2 * x * z) (zivDitherMeasure Δ) :=
        (integrable_const (x ^ 2)).add hlin
      rw [hsub, integral_add hquad hsq,
        integral_add (integrable_const (x ^ 2)) hlin,
        integral_const, probReal_univ, one_smul, integral_const_mul, hziv_mean, mul_zero, add_zero,
        hziv_sq]
    simp_rw [hinner]
    have hgauss_sq' : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 v) :=
      (memLp_id_gaussianReal 2).integrable_sq
    rw [integral_add hgauss_sq' (integrable_const _),
      hgauss_sq, integral_const, probReal_univ, one_smul]
  have hvar_le : Var[id; μ] ≤ (v : ℝ) + Δ ^ 2 / 12 := by
    have h := integral_sub_sq_eq_variance_add_sq (P := μ) hμ_mem 0
    simp only [sub_zero] at h
    nlinarith [sq_nonneg (∫ y : ℝ, y ∂μ)]
  have hv₀_pos : 0 < (v : ℝ) + Δ ^ 2 / 12 := by positivity
  have hdiff_le := diffEntropy_le_of_variance_le hμ_mem hv₀_pos hvar_le
  obtain ⟨hf_int, hnml_int⟩ :=
    integrable_ditherSmoothedDensity_and_negMulLog (gaussianReal 0 v) (memLp_id_gaussianReal 2) hΔ
  have hdiff_val : diffEntropy μ =
      ((∫ y : ℝ, Real.negMulLog (ditherSmoothedDensity (gaussianReal 0 v) Δ y) : ℝ) : EReal) := by
    rw [show μ = volume.withDensity
        (fun y ↦ ENNReal.ofReal (ditherSmoothedDensity (gaussianReal 0 v) Δ y)) from
        conv_zivDitherMeasure_eq_withDensity (gaussianReal 0 v) hΔ]
    exact diffEntropy_withDensity_ofReal
      (measurable_ditherSmoothedDensity (gaussianReal 0 v) Δ)
      (ditherSmoothedDensity_nonneg (gaussianReal 0 v) hΔ) hnml_int
  rw [hdiff_val, EReal.coe_le_coe_iff] at hdiff_le
  have hbits := condQuantizedEntropyBits_eq_diffEntropy_sub
    (P := gaussianReal 0 v) (memLp_id_gaussianReal 2) hΔ
  rw [hdiff_val, EReal.toReal_coe] at hbits
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [hbits, div_le_iff₀ hlog2]
  have hlogΔ : Real.log Δ = (1 / 2 : ℝ) * Real.log (Δ ^ 2) := by
    rw [Real.log_pow, Nat.cast_ofNat]; ring
  have hlogb : (1 / 2 : ℝ) * Real.logb 2
      (2 * Real.pi * Real.exp 1 * ((v : ℝ) / Δ ^ 2 + 1 / 12)) * Real.log 2 =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * ((v : ℝ) + Δ ^ 2 / 12)) - Real.log Δ := by
    rw [Real.logb, mul_assoc, div_mul_cancel₀ _ hlog2.ne', hlogΔ, ← mul_sub,
      ← Real.log_div (by positivity) (sq_pos_of_pos hΔ).ne']
    congr 2
    field_simp [hΔ.ne']
  linarith

private lemma shannonEntropy_prod_le_add {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [Countable X] [Countable Y] [MeasurableSingletonClass X] [MeasurableSingletonClass Y]
    (μ : Measure (X × Y)) [IsProbabilityMeasure μ] :
    shannonEntropy μ ≤ shannonEntropy μ.fst + shannonEntropy μ.snd := by
  let p : X × Y → ℝ := fun z ↦ μ.real {z}
  let p₁ : X → ℝ := fun x ↦ μ.fst.real {x}
  let p₂ : Y → ℝ := fun y ↦ μ.snd.real {y}
  have hp_nn : ∀ z, 0 ≤ p z := fun _ ↦ measureReal_nonneg
  have hp₁_nn : ∀ x, 0 ≤ p₁ x := fun _ ↦ measureReal_nonneg
  have hp₂_nn : ∀ y, 0 ≤ p₂ y := fun _ ↦ measureReal_nonneg
  have hp_le_one : ∀ z, p z ≤ 1 := fun z ↦ by
    have h := measureReal_mono (μ := μ) (Set.subset_univ ({z} : Set (X × Y)))
    rwa [probReal_univ] at h
  have hp₁_le_one : ∀ x, p₁ x ≤ 1 := fun x ↦ by
    have h := measureReal_mono (μ := μ.fst) (Set.subset_univ ({x} : Set X))
    rwa [probReal_univ] at h
  have hp₂_le_one : ∀ y, p₂ y ≤ 1 := fun y ↦ by
    have h := measureReal_mono (μ := μ.snd) (Set.subset_univ ({y} : Set Y))
    rwa [probReal_univ] at h
  have hp_le_fst : ∀ z : X × Y, p z ≤ p₁ z.1 := fun z ↦ by
    dsimp only [p, p₁]
    rw [Measure.real, Measure.real, Measure.fst_apply (measurableSet_singleton z.1)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw; rfl)
  have hp_le_snd : ∀ z : X × Y, p z ≤ p₂ z.2 := fun z ↦ by
    dsimp only [p, p₂]
    rw [Measure.real, Measure.real, Measure.snd_apply (measurableSet_singleton z.2)]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun w hw ↦ by
      rw [Set.mem_singleton_iff] at hw; subst hw; rfl)
  have hofReal_p : ∀ z : X × Y, ENNReal.ofReal (p z) = μ {z} := fun z ↦
    ENNReal.ofReal_toReal (measure_ne_top μ {z})
  have hofReal_p₁ : ∀ x : X, ENNReal.ofReal (p₁ x) = μ.fst {x} := fun x ↦
    ENNReal.ofReal_toReal (measure_ne_top μ.fst {x})
  have hofReal_p₂ : ∀ y : Y, ENNReal.ofReal (p₂ y) = μ.snd {y} := fun y ↦
    ENNReal.ofReal_toReal (measure_ne_top μ.snd {y})
  have hsum_p_enn : (∑' z : X × Y, ENNReal.ofReal (p z)) = 1 := by
    simp_rw [hofReal_p]
    have hdisj : Pairwise fun z₁ z₂ : X × Y ↦ Disjoint ({z₁} : Set (X × Y)) {z₂} :=
      fun _ _ h ↦ disjoint_singleton.mpr h
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, Set.iUnion_of_singleton,
      measure_univ]
  have hsum_p₁_enn : (∑' x : X, ENNReal.ofReal (p₁ x)) = 1 := by
    simp_rw [hofReal_p₁]
    have hdisj : Pairwise fun x₁ x₂ : X ↦ Disjoint ({x₁} : Set X) {x₂} :=
      fun _ _ h ↦ disjoint_singleton.mpr h
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, Set.iUnion_of_singleton,
      measure_univ]
  have hsum_p₂_enn : (∑' y : Y, ENNReal.ofReal (p₂ y)) = 1 := by
    simp_rw [hofReal_p₂]
    have hdisj : Pairwise fun y₁ y₂ : Y ↦ Disjoint ({y₁} : Set Y) {y₂} :=
      fun _ _ h ↦ disjoint_singleton.mpr h
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, Set.iUnion_of_singleton,
      measure_univ]
  have hpair : ∀ z : X × Y,
      ENNReal.ofReal (Real.negMulLog (p z)) + ENNReal.ofReal (p z) ≤
        ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₁ z.1)) +
          ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₂ z.2)) +
          ENNReal.ofReal (p₁ z.1) * ENNReal.ofReal (p₂ z.2) := by
    intro z
    have hnml_p : 0 ≤ Real.negMulLog (p z) := Real.negMulLog_nonneg (hp_nn z) (hp_le_one z)
    have hneglog₁ : 0 ≤ -Real.log (p₁ z.1) :=
      neg_nonneg.mpr (Real.log_nonpos (hp₁_nn z.1) (hp₁_le_one z.1))
    have hneglog₂ : 0 ≤ -Real.log (p₂ z.2) :=
      neg_nonneg.mpr (Real.log_nonpos (hp₂_nn z.2) (hp₂_le_one z.2))
    rw [← ENNReal.ofReal_add hnml_p (hp_nn z),
      ← ENNReal.ofReal_mul (hp_nn z),
      ← ENNReal.ofReal_mul (hp_nn z),
      ← ENNReal.ofReal_mul (hp₁_nn z.1),
      ← ENNReal.ofReal_add (mul_nonneg (hp_nn z) hneglog₁) (mul_nonneg (hp_nn z) hneglog₂),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg (hp_nn z) hneglog₁) (mul_nonneg (hp_nn z) hneglog₂))
        (mul_nonneg (hp₁_nn z.1) (hp₂_nn z.2))]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases eq_or_lt_of_le (hp_nn z) with hp0 | hp_pos
    · rw [← hp0, Real.negMulLog_zero]
      have hc := mul_nonneg (hp₁_nn z.1) (hp₂_nn z.2)
      linarith
    · have hp₁_pos : 0 < p₁ z.1 := lt_of_lt_of_le hp_pos (hp_le_fst z)
      have hp₂_pos : 0 < p₂ z.2 := lt_of_lt_of_le hp_pos (hp_le_snd z)
      have hlog_le : Real.log ((p₁ z.1 * p₂ z.2) / p z) ≤ (p₁ z.1 * p₂ z.2) / p z - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (mul_pos hp₁_pos hp₂_pos) hp_pos)
      have hmul : p z * Real.log ((p₁ z.1 * p₂ z.2) / p z) ≤ p₁ z.1 * p₂ z.2 - p z := by
        have h := mul_le_mul_of_nonneg_left hlog_le hp_pos.le
        rw [mul_sub, mul_div_cancel₀ _ hp_pos.ne', mul_one] at h
        exact h
      rw [Real.log_div (mul_pos hp₁_pos hp₂_pos).ne' hp_pos.ne',
        Real.log_mul hp₁_pos.ne' hp₂_pos.ne'] at hmul
      simp only [Real.negMulLog_def]
      nlinarith
  have hmarg₁ : ∀ x : X, (∑' y : Y, ENNReal.ofReal (p (x, y))) = ENNReal.ofReal (p₁ x) := by
    intro x
    simp_rw [hofReal_p, hofReal_p₁]
    have hdisj : Pairwise fun y₁ y₂ : Y ↦ Disjoint ({(x, y₁)} : Set (X × Y)) {(x, y₂)} :=
      fun _ _ h ↦ disjoint_singleton.mpr (by simpa using h)
    have hunion : (⋃ y : Y, ({(x, y)} : Set (X × Y))) = Prod.fst ⁻¹' {x} := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, hunion,
      ← Measure.fst_apply (measurableSet_singleton x)]
  have hmarg₂ : ∀ y : Y, (∑' x : X, ENNReal.ofReal (p (x, y))) = ENNReal.ofReal (p₂ y) := by
    intro y
    simp_rw [hofReal_p, hofReal_p₂]
    have hdisj : Pairwise fun x₁ x₂ : X ↦ Disjoint ({(x₁, y)} : Set (X × Y)) {(x₂, y)} :=
      fun _ _ h ↦ disjoint_singleton.mpr (by simpa using h)
    have hunion : (⋃ x : X, ({(x, y)} : Set (X × Y))) = Prod.snd ⁻¹' {y} := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [← measure_iUnion hdisj fun _ ↦ measurableSet_singleton _, hunion,
      ← Measure.snd_apply (measurableSet_singleton y)]
  have hterm1 : (∑' z : X × Y, ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₁ z.1))) =
      ∑' x : X, ENNReal.ofReal (Real.negMulLog (p₁ x)) := by
    rw [tsum_prod']
    refine tsum_congr fun x ↦ ?_
    dsimp only
    rw [ENNReal.tsum_mul_right, hmarg₁ x, ← ENNReal.ofReal_mul (hp₁_nn x)]
    congr 1
    rw [Real.negMulLog_def]
    ring
  have hterm2 : (∑' z : X × Y, ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₂ z.2))) =
      ∑' y : Y, ENNReal.ofReal (Real.negMulLog (p₂ y)) := by
    rw [tsum_prod', tsum_comm]
    refine tsum_congr fun y ↦ ?_
    dsimp only
    rw [ENNReal.tsum_mul_right, hmarg₂ y, ← ENNReal.ofReal_mul (hp₂_nn y)]
    congr 1
    rw [Real.negMulLog_def]
    ring
  have hterm3 : (∑' z : X × Y, ENNReal.ofReal (p₁ z.1) * ENNReal.ofReal (p₂ z.2)) = 1 := by
    rw [tsum_prod']
    simp_rw [ENNReal.tsum_mul_left, hsum_p₂_enn, mul_one]
    exact hsum_p₁_enn
  have hsum_le :
      (∑' z : X × Y, ENNReal.ofReal (Real.negMulLog (p z))) + 1 ≤
        (∑' x : X, ENNReal.ofReal (Real.negMulLog (p₁ x))) +
          (∑' y : Y, ENNReal.ofReal (Real.negMulLog (p₂ y))) + 1 := by
    calc
      (∑' z : X × Y, ENNReal.ofReal (Real.negMulLog (p z))) + 1
          = (∑' z : X × Y, ENNReal.ofReal (Real.negMulLog (p z))) +
              (∑' z : X × Y, ENNReal.ofReal (p z)) := by rw [hsum_p_enn]
      _ = ∑' z : X × Y, (ENNReal.ofReal (Real.negMulLog (p z)) + ENNReal.ofReal (p z)) :=
            tsum_add.symm
      _ ≤ ∑' z : X × Y, (ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₁ z.1)) +
            ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₂ z.2)) +
            ENNReal.ofReal (p₁ z.1) * ENNReal.ofReal (p₂ z.2)) := tsum_le_tsum hpair
      _ = (∑' z : X × Y, ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₁ z.1))) +
            (∑' z : X × Y, ENNReal.ofReal (p z) * ENNReal.ofReal (-Real.log (p₂ z.2))) +
            (∑' z : X × Y, ENNReal.ofReal (p₁ z.1) * ENNReal.ofReal (p₂ z.2)) := by
            rw [tsum_add, tsum_add]
      _ = (∑' x : X, ENNReal.ofReal (Real.negMulLog (p₁ x))) +
            (∑' y : Y, ENNReal.ofReal (Real.negMulLog (p₂ y))) + 1 := by
            rw [hterm1, hterm2, hterm3]
  rw [shannonEntropy_def, shannonEntropy_def, shannonEntropy_def]
  exact (ENNReal.add_le_add_iff_right ENNReal.one_ne_top).mp hsum_le

/-- **Proper complex Gaussian dithered quantization entropy upper bound**: for any probability
measure `P` on `ℂ` whose `(re, im)` pushforward equals
`(gaussianReal 0 (lam / 2).toNNReal).prod (gaussianReal 0 (lam / 2).toNNReal)` with `0 ≤ lam`
and `0 < Δ`,
`condComplexQuantizedEntropyBits P Δ ≤ Real.logb 2 (π * e / 6 + π * e * lam / Δ ^ 2)`. -/
theorem condComplexQuantizedEntropyBits_properComplexGaussian_le
    {P : Measure ℂ} [IsProbabilityMeasure P] {lam : ℝ} (hlam : 0 ≤ lam)
    (hP : P.map Complex.equivRealProdCLM =
      (gaussianReal 0 (lam / 2).toNNReal).prod (gaussianReal 0 (lam / 2).toNNReal))
    {Δ : ℝ} (hΔ : 0 < Δ) :
    condComplexQuantizedEntropyBits P Δ ≤
      Real.logb 2 (Real.pi * Real.exp 1 / 6 + Real.pi * Real.exp 1 * lam / Δ ^ 2) := by
  let v : ℝ≥0 := (lam / 2).toNNReal
  have hv : (v : ℝ) = lam / 2 := Real.coe_toNNReal _ (by positivity)
  have hpoint : ∀ z : ℝ,
      shannonEntropyRV (fun w : ℂ ↦ complexQuantIndex Δ (w + (1 + Complex.I) * (z : ℂ))) P ≤
        shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) (gaussianReal 0 v) +
          shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) (gaussianReal 0 v) := by
    intro z
    let q : ℂ → ℤ × ℤ := fun w ↦ complexQuantIndex Δ (w + (1 + Complex.I) * (z : ℂ))
    let g : ℝ → ℤ := fun x ↦ quantIndex Δ (x + z)
    have hq_meas : Measurable q :=
      (measurable_complexQuantIndex Δ).comp (measurable_id.add measurable_const)
    have hg_meas : Measurable g := (measurable_quantIndex Δ).comp (measurable_add_const z)
    have : IsProbabilityMeasure (P.map q) := inferInstance
    have hfst : (P.map q).fst = (gaussianReal 0 v).map g := by
      have hcomp : Prod.fst ∘ q = g ∘ (Prod.fst ∘ Complex.equivRealProdCLM) := by
        ext w; simp [q, g, complexQuantIndex_def, Complex.add_re, Complex.mul_re]
      rw [Measure.fst, Measure.map_map measurable_fst hq_meas, hcomp,
        ← Measure.map_map hg_meas
          (measurable_fst.comp Complex.equivRealProdCLM.continuous.measurable),
        ← Measure.map_map measurable_fst Complex.equivRealProdCLM.continuous.measurable,
        hP, ← Measure.fst, Measure.fst_prod]
    have hsnd : (P.map q).snd = (gaussianReal 0 v).map g := by
      have hcomp : Prod.snd ∘ q = g ∘ (Prod.snd ∘ Complex.equivRealProdCLM) := by
        ext w; simp [q, g, complexQuantIndex_def, Complex.add_im, Complex.mul_im]
      rw [Measure.snd, Measure.map_map measurable_snd hq_meas, hcomp,
        ← Measure.map_map hg_meas
          (measurable_snd.comp Complex.equivRealProdCLM.continuous.measurable),
        ← Measure.map_map measurable_snd Complex.equivRealProdCLM.continuous.measurable,
        hP, ← Measure.snd, Measure.snd_prod]
    rw [shannonEntropyRV_def, shannonEntropyRV_def]
    exact (shannonEntropy_prod_le_add (P.map q)).trans_eq (by rw [hfst, hsnd])
  have hmeas_ent : Measurable fun z : ℝ ↦
      shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) (gaussianReal 0 v) := by
    rw [show (fun z : ℝ ↦ shannonEntropyRV (fun x : ℝ ↦ quantIndex Δ (x + z)) (gaussianReal 0 v)) =
        fun z : ℝ ↦ ∑' k : ℤ, ENNReal.ofReal (Real.negMulLog
          (((gaussianReal 0 v).map (fun x : ℝ ↦ quantIndex Δ (x + z))).real {k})) from
        funext fun _ ↦ rfl]
    refine Measurable.tsum fun k ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_negMulLog.measurable.comp ?_)
    have h_eq : (fun z : ℝ ↦ ((gaussianReal 0 v).map (fun x : ℝ ↦ quantIndex Δ (x + z))).real {k}) =
        fun z : ℝ ↦ ∫ x : ℝ,
          (Set.Ico ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z)).indicator
            (fun _ ↦ (1 : ℝ)) x ∂(gaussianReal 0 v) := by
      ext z
      let g : ℝ → ℤ := fun x ↦ quantIndex Δ (x + z)
      have hg_meas : Measurable g := (measurable_quantIndex Δ).comp (measurable_add_const z)
      have hpre : g ⁻¹' {k} = Set.Ico ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z) := by
        ext x
        simp only [g, Set.mem_preimage, Set.mem_singleton_iff, quantIndex_eq_iff hΔ, Set.mem_Ico]
        constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
      change ((gaussianReal 0 v).map g).real {k} = _
      rw [Measure.real, Measure.map_apply hg_meas (measurableSet_singleton k), hpre,
        show (fun _ : ℝ ↦ (1 : ℝ)) = 1 from rfl, integral_indicator_one measurableSet_Ico]
      rfl
    rw [h_eq]
    refine StronglyMeasurable.measurable (StronglyMeasurable.integral_prod_left ?_)
    have hset :
        { p : ℝ × ℝ | p.1 ∈ Set.Ico ((k : ℝ) * Δ - Δ / 2 - p.2) ((k : ℝ) * Δ + Δ / 2 - p.2) } =
        { p : ℝ × ℝ | (k : ℝ) * Δ - Δ / 2 - p.2 ≤ p.1 } ∩
          { p : ℝ × ℝ | p.1 < (k : ℝ) * Δ + Δ / 2 - p.2 } := rfl
    have hm : MeasurableSet
        { p : ℝ × ℝ | p.1 ∈ Set.Ico ((k : ℝ) * Δ - Δ / 2 - p.2) ((k : ℝ) * Δ + Δ / 2 - p.2) } := by
      rw [hset]
      exact (measurableSet_le (measurable_const.sub measurable_snd) measurable_fst).inter
        (measurableSet_lt measurable_fst (measurable_const.sub measurable_snd))
    have hind_eq : (Function.uncurry fun (x z : ℝ) ↦
        (Set.Ico ((k : ℝ) * Δ - Δ / 2 - z) ((k : ℝ) * Δ + Δ / 2 - z)).indicator
          (fun _ ↦ (1 : ℝ)) x) =
        ({ p : ℝ × ℝ |
          p.1 ∈ Set.Ico ((k : ℝ) * Δ - Δ / 2 - p.2) ((k : ℝ) * Δ + Δ / 2 - p.2) }.indicator
          (fun _ ↦ (1 : ℝ))) := by
      ext ⟨x, z⟩
      simp only [Function.uncurry_apply_pair, Set.mem_ofPred_eq, Set.indicator_apply]
    rw [hind_eq]
    exact stronglyMeasurable_const.indicator hm
  have hlint : condComplexQuantizedEntropy P Δ ≤
      condQuantizedEntropy (gaussianReal 0 v) Δ + condQuantizedEntropy (gaussianReal 0 v) Δ := by
    rw [condComplexQuantizedEntropy_def, condQuantizedEntropy_def]
    exact (lintegral_mono hpoint).trans_eq (lintegral_add_left hmeas_ent _)
  have hne_top := condQuantizedEntropy_ne_top (P := gaussianReal 0 v) (memLp_id_gaussianReal 2) hΔ
  have htoReal : (condComplexQuantizedEntropy P Δ).toReal ≤
      2 * (condQuantizedEntropy (gaussianReal 0 v) Δ).toReal := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne_top, hne_top⟩) hlint
    rw [ENNReal.toReal_add hne_top hne_top] at h1
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbits : condComplexQuantizedEntropyBits P Δ ≤
      2 * condQuantizedEntropyBits (gaussianReal 0 v) Δ := by
    rw [condComplexQuantizedEntropyBits_def, condQuantizedEntropyBits_def,
      show 2 * ((condQuantizedEntropy (gaussianReal 0 v) Δ).toReal / Real.log 2) =
        (2 * (condQuantizedEntropy (gaussianReal 0 v) Δ).toReal) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right htoReal hlog2.le
  refine hbits.trans ((mul_le_mul_of_nonneg_left
    (condQuantizedEntropyBits_gaussianReal_le v hΔ) (by norm_num)).trans_eq ?_)
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_mul, hv]
  congr 1
  field_simp [hΔ.ne']
  ring

/-- **Reverse water-filling excess-rate bound for dithered complex scalar quantization**:
under reverse water-filling at distortion `0 < Dq < ∑ i, lam i` across proper complex Gaussian
coordinates with variances `lam : ι → ℝ` (`∀ i, 0 ≤ lam i`), quantizing each active coordinate
`i ∈ Finset.univ.filter fun i ↦ reverseWaterfillLevel lam Dq < lam i` with step size
`Δ = Real.sqrt (6 * reverseWaterfillLevel lam Dq)` incurs an excess rate of at most
`Real.logb 2 (2 * π * e / 6)` bits per active coordinate above `gaussianRateDistortion lam Dq`. -/
theorem sum_condComplexQuantizedEntropyBits_le {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq) (hDq_lt : Dq < ∑ i, lam i)
    (P : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, (P i).map Complex.equivRealProdCLM =
      (gaussianReal 0 (lam i / 2).toNNReal).prod (gaussianReal 0 (lam i / 2).toNNReal)) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ reverseWaterfillLevel lam Dq < lam i),
      condComplexQuantizedEntropyBits (P i) (Real.sqrt (6 * reverseWaterfillLevel lam Dq)) ≤
      gaussianRateDistortion lam Dq +
        ((Finset.univ.filter (fun i ↦ reverseWaterfillLevel lam Dq < lam i)).card : ℝ) *
          Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
  let ξ : ℝ := reverseWaterfillLevel lam Dq
  let S : Finset ι := Finset.univ.filter (fun i ↦ ξ < lam i)
  change ∑ i ∈ S, condComplexQuantizedEntropyBits (P i) (Real.sqrt (6 * ξ)) ≤
    gaussianRateDistortion lam Dq + (S.card : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6)
  classical
  let ιPos := { i : ι // 0 < lam i }
  have hιPos : Nonempty ιPos := by
    by_contra hempty
    have hzero : ∀ i, lam i = 0 := fun i ↦
      le_antisymm (not_lt.mp fun hlt ↦ hempty ⟨⟨i, hlt⟩⟩) (hlam i)
    simp [hzero] at hDq_lt
    linarith
  let lamPos : ιPos → ℝ := fun i ↦ lam i.1
  have hlamPos : ∀ i : ιPos, 0 < lamPos i := fun i ↦ i.2
  have hsum_pos : (∑ i : ιPos, lamPos i) = ∑ i : ι, lam i := by
    rw [← Finset.sum_subtype (Finset.univ.filter fun i ↦ 0 < lam i)
      (fun i ↦ by simp) lam, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hi
    · rfl
    · exact (le_antisymm (not_lt.mp hi) (hlam i)).symm
  have hDq_pos_lt : Dq < ∑ i : ιPos, lamPos i := hsum_pos ▸ hDq_lt
  have hξ_pos : 0 < ξ := by
    dsimp only [ξ]
    rw [← reverseWaterfillLevel_subtype_pos hlam Dq]
    exact reverseWaterfillLevel_pos hlamPos hDq hDq_pos_lt
  let Δ : ℝ := Real.sqrt (6 * ξ)
  have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
  have hΔ_sq : Δ ^ 2 = 6 * ξ := Real.sq_sqrt (by positivity)
  have hterm : ∀ i ∈ S,
      condComplexQuantizedEntropyBits (P i) Δ ≤
        max 0 (Real.logb 2 (lam i / ξ)) + Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
    intro i hi
    have hi_lt : ξ < lam i := (Finset.mem_filter.mp hi).2
    have hlam_pos : 0 < lam i := hξ_pos.trans hi_lt
    have hbound := condComplexQuantizedEntropyBits_properComplexGaussian_le (hlam i) (hP i) hΔ_pos
    have harg_eq : Real.pi * Real.exp 1 / 6 + Real.pi * Real.exp 1 * lam i / Δ ^ 2 =
        (lam i / ξ) * (Real.pi * Real.exp 1 / 6 * (1 + ξ / lam i)) := by
      rw [hΔ_sq]
      field_simp [hξ_pos.ne', hlam_pos.ne']
      ring
    have harg_le : (lam i / ξ) * (Real.pi * Real.exp 1 / 6 * (1 + ξ / lam i)) ≤
        (lam i / ξ) * (2 * Real.pi * Real.exp 1 / 6) := by
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hlam_pos.le hξ_pos.le)
      have hratio : ξ / lam i ≤ 1 := (div_le_one hlam_pos).mpr hi_lt.le
      have hc_pos : 0 < Real.pi * Real.exp 1 / 6 := by positivity
      nlinarith
    have hlog_le : Real.logb 2 (Real.pi * Real.exp 1 / 6 + Real.pi * Real.exp 1 * lam i / Δ ^ 2) ≤
        Real.logb 2 (lam i / ξ) + Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
      rw [harg_eq]
      have hpos1 : 0 < (lam i / ξ) * (Real.pi * Real.exp 1 / 6 * (1 + ξ / lam i)) :=
        mul_pos (div_pos hlam_pos hξ_pos)
          (mul_pos (by positivity) (by linarith [div_pos hξ_pos hlam_pos]))
      have hpos2 : 0 < (lam i / ξ) * (2 * Real.pi * Real.exp 1 / 6) :=
        mul_pos (div_pos hlam_pos hξ_pos) (by positivity)
      refine ((Real.logb_le_logb (by norm_num) hpos1 hpos2).mpr harg_le).trans_eq ?_
      rw [Real.logb_mul (div_ne_zero hlam_pos.ne' hξ_pos.ne') (by positivity)]
    have hmax := le_max_right (0 : ℝ) (Real.logb 2 (lam i / ξ))
    linarith
  have hsub_le : (∑ i ∈ S, max 0 (Real.logb 2 (lam i / ξ))) ≤
      ∑ i : ι, max 0 (Real.logb 2 (lam i / ξ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ ↦ le_max_left 0 _
  calc
    ∑ i ∈ S, condComplexQuantizedEntropyBits (P i) Δ
        ≤ ∑ i ∈ S,
            (max 0 (Real.logb 2 (lam i / ξ)) + Real.logb 2 (2 * Real.pi * Real.exp 1 / 6)) :=
          Finset.sum_le_sum hterm
    _ = (∑ i ∈ S, max 0 (Real.logb 2 (lam i / ξ))) +
          (S.card : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
    _ ≤ gaussianRateDistortion lam Dq +
          (S.card : ℝ) * Real.logb 2 (2 * Real.pi * Real.exp 1 / 6) := by
          change (∑ i ∈ S, max 0 (Real.logb 2 (lam i / ξ))) + _ ≤
            (∑ i : ι, max 0 (Real.logb 2 (lam i / ξ))) + _
          linarith

private lemma logb_two_pi_exp_small_le :
    Real.logb 2 ((1998 / 1000 : ℝ) * (Real.pi * Real.exp 1 / 6)) ≤ 1508 / 1000 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog2_pos, Real.log_le_iff_le_exp (by positivity)]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hexp : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hlog2 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hlhs : (1998 / 1000 : ℝ) * (Real.pi * Real.exp 1 / 6) < 2.8438 := by
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hsqrt2 : (1.41421 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.41421)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hexp_split : Real.exp (1508 / 1000 * Real.log 2) =
      2 * Real.sqrt 2 * Real.exp ((8 / 1000 : ℝ) * Real.log 2) := by
    have h1 : (1508 / 1000 : ℝ) * Real.log 2 =
        Real.log 2 + Real.log 2 * (1 / 2 : ℝ) + (8 / 1000 : ℝ) * Real.log 2 := by ring
    rw [h1, Real.exp_add, Real.exp_add, Real.exp_log (by norm_num),
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.sqrt_eq_rpow]
  have hexp_tail : (1 : ℝ) + (8 / 1000 : ℝ) * 0.6931471803 ≤
      Real.exp ((8 / 1000 : ℝ) * Real.log 2) := by
    have h1 := Real.add_one_le_exp ((8 / 1000 : ℝ) * Real.log 2)
    linarith
  have hrhs : (2.8438 : ℝ) < Real.exp (1508 / 1000 * Real.log 2) := by
    rw [hexp_split]
    nlinarith [Real.sqrt_nonneg 2, Real.exp_pos ((8 / 1000 : ℝ) * Real.log 2)]
  linarith

/-- **Small-distortion reverse water-filling excess-rate bound (`1.508` bits per dimension)**:
when `0 < Dq` and `Dq ≤ (998 / 1000) * (Fintype.card ι : ℝ) * lam i` for every `i : ι`, all
coordinates are active with water-filling level `ξ = Dq / Fintype.card ι` and the total dithered
complex scalar quantization entropy is at most
`gaussianRateDistortion lam Dq + (Fintype.card ι : ℝ) * (1508 / 1000)`. -/
theorem sum_condComplexQuantizedEntropyBits_le_smallDist {ι : Type*} [Fintype ι]
    {lam : ι → ℝ} (hlam : ∀ i, 0 ≤ lam i) {Dq : ℝ} (hDq : 0 < Dq)
    (hsmall : ∀ i : ι, Dq ≤ (998 / 1000 : ℝ) * (Fintype.card ι : ℝ) * lam i)
    (P : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (P i)]
    (hP : ∀ i, (P i).map Complex.equivRealProdCLM =
      (gaussianReal 0 (lam i / 2).toNNReal).prod (gaussianReal 0 (lam i / 2).toNNReal)) :
    ∑ i : ι,
      condComplexQuantizedEntropyBits (P i) (Real.sqrt (6 * reverseWaterfillLevel lam Dq)) ≤
      gaussianRateDistortion lam Dq + (Fintype.card ι : ℝ) * (1508 / 1000 : ℝ) := by
  rcases isEmpty_or_nonempty ι with hempty | hne
  · simp
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    let γ₀ : ℝ := Dq / (Fintype.card ι : ℝ)
    have hγ₀_pos : 0 < γ₀ := div_pos hDq hcard_pos
    have hγ₀_le : ∀ i : ι, γ₀ ≤ (998 / 1000 : ℝ) * lam i := fun i ↦ by
      dsimp only [γ₀]
      rw [div_le_iff₀ hcard_pos]
      linarith [hsmall i]
    have hlam_pos : ∀ i : ι, 0 < lam i := fun i ↦ by
      have h := hγ₀_le i
      linarith [hlam i]
    have hγ₀_lt_lam : ∀ i : ι, γ₀ < lam i := fun i ↦ by
      have h := hγ₀_le i
      linarith [hlam_pos i]
    have hdist_γ₀ : reverseWaterfillDist lam γ₀ = Dq := by
      rw [reverseWaterfillDist_def]
      have hmin : ∀ i : ι, min γ₀ (lam i) = γ₀ := fun i ↦ min_eq_left (hγ₀_lt_lam i).le
      simp_rw [hmin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_div_cancel₀ _ hcard_pos.ne'
    have hDq_lt_sum : Dq < ∑ i : ι, lam i := by
      rw [← hdist_γ₀, reverseWaterfillDist_def]
      refine Finset.sum_lt_sum (fun i _ ↦ min_le_right _ _) ?_
      obtain ⟨i₀⟩ := hne
      exact ⟨i₀, Finset.mem_univ i₀, min_lt_of_left_lt (hγ₀_lt_lam i₀)⟩
    have hξ_eq : reverseWaterfillLevel lam Dq = γ₀ :=
      reverseWaterfillLevel_eq_of_eq hγ₀_pos hdist_γ₀ hDq_lt_sum
    let Δ : ℝ := Real.sqrt (6 * γ₀)
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr (by positivity)
    have hΔ_sq : Δ ^ 2 = 6 * γ₀ := Real.sq_sqrt (by positivity)
    rw [hξ_eq]
    have hterm : ∀ i : ι,
        condComplexQuantizedEntropyBits (P i) Δ ≤
          max 0 (Real.logb 2 (lam i / γ₀)) + (1508 / 1000 : ℝ) := fun i ↦ by
      have hbound := condComplexQuantizedEntropyBits_properComplexGaussian_le (hlam i) (hP i) hΔ_pos
      have harg_eq : Real.pi * Real.exp 1 / 6 + Real.pi * Real.exp 1 * lam i / Δ ^ 2 =
          (lam i / γ₀) * ((1 + γ₀ / lam i) * (Real.pi * Real.exp 1 / 6)) := by
        rw [hΔ_sq]
        field_simp [hγ₀_pos.ne', (hlam_pos i).ne']
        ring
      have harg_le : (lam i / γ₀) * ((1 + γ₀ / lam i) * (Real.pi * Real.exp 1 / 6)) ≤
          (lam i / γ₀) * ((1998 / 1000 : ℝ) * (Real.pi * Real.exp 1 / 6)) := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hlam i) hγ₀_pos.le)
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hratio : γ₀ / lam i ≤ 998 / 1000 := (div_le_iff₀ (hlam_pos i)).mpr (hγ₀_le i)
        linarith
      have hlog_le : Real.logb 2 (Real.pi * Real.exp 1 / 6 + Real.pi * Real.exp 1 * lam i / Δ ^ 2) ≤
          Real.logb 2 (lam i / γ₀) + (1508 / 1000 : ℝ) := by
        rw [harg_eq]
        have hpos1 : 0 < (lam i / γ₀) * ((1 + γ₀ / lam i) * (Real.pi * Real.exp 1 / 6)) :=
          mul_pos (div_pos (hlam_pos i) hγ₀_pos)
            (mul_pos (by linarith [div_pos hγ₀_pos (hlam_pos i)]) (by positivity))
        have hpos2 : 0 < (lam i / γ₀) * ((1998 / 1000 : ℝ) * (Real.pi * Real.exp 1 / 6)) :=
          mul_pos (div_pos (hlam_pos i) hγ₀_pos) (by positivity)
        refine ((Real.logb_le_logb (by norm_num) hpos1 hpos2).mpr harg_le).trans ?_
        rw [Real.logb_mul (div_ne_zero (hlam_pos i).ne' hγ₀_pos.ne') (by positivity)]
        linarith [logb_two_pi_exp_small_le]
      have hmax := le_max_right (0 : ℝ) (Real.logb 2 (lam i / γ₀))
      linarith
    calc
      ∑ i : ι, condComplexQuantizedEntropyBits (P i) Δ
          ≤ ∑ i : ι, (max 0 (Real.logb 2 (lam i / γ₀)) + (1508 / 1000 : ℝ)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
      _ = gaussianRateDistortion lam Dq + (Fintype.card ι : ℝ) * (1508 / 1000 : ℝ) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              gaussianRateDistortion_def, reverseWaterfillRate_def, hξ_eq]

end ZivConditionalEntropy

end InformationTheory

end

