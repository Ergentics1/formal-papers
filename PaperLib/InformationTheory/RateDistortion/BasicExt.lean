module

public import PaperLib.InformationTheory.RateDistortion.Remote
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.InformationTheory.ChannelCapacity.Defs
import PaperLib.InformationTheory.KullbackLeibler.JointConvexity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.Disintegration.Unique
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProbabilityMassFunction.Basic
import TauCeti.InformationTheory.KullbackLeibler.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# Rate-Distortion Coding Theorems, Scalar Quantizer Entropy, and Ziv Dither MSE

Operational achievability, scalar quantizer entropy bounds, and Ziv's universal dithered scalar
quantization mean-squared error identities:

1. **Ziv's universal dithered scalar quantization MSE identity**: `zivDitherMeasure`, uniform
   probability normalization on `Set.Ioo (-Δ / 2) (Δ / 2)`, and exact $\Delta^2 / 12$ real and
   $\Delta^2 / 6$ complex dithered quantization MSE identities independent of the source law.
2. **Typical-set operational block-coding achievability**: `isAchievableRemoteRD_of_typicalSet`,
   turning any $L^2$-integrable countable single-letter quantizer with sub-normalized code weights
   into an operational remote block-coding achievability proof via typical-set cardinality
   counting, Chebyshev overflow control, and sublinear time-sharing.

## Main declarations

- `InformationTheory.zivDitherMeasure`, `InformationTheory.zivDitherMeasure_eq_uniformMeasure`,
  `InformationTheory.isProbabilityMeasure_zivDitherMeasure`,
  `InformationTheory.integral_uniformScalarQuantizer_sub_sq`,
  `InformationTheory.integral_complexScalarQuantizer_sub_sq`,
  `InformationTheory.integral_prod_sum_complexScalarQuantizer_sub_sq`.
- `InformationTheory.isAchievableRemoteRD_of_typicalSet`.
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal Topology InnerProductSpace
open Filter MeasureTheory ProbabilityTheory Set

noncomputable section

namespace InformationTheory

private lemma integral_comp_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {φ : α → β} (hφ : MeasurePreserving φ μ ν)
    {f : β → ℝ} (hf : AEStronglyMeasurable f ν) :
    ∫ a, f (φ a) ∂μ = ∫ b, f b ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.measurable.aemeasurable (hφ.map_eq ▸ hf)]

/-! ### Ziv's universal dithered scalar quantization MSE identity -/

section ZivDitherMSE

/-- Uniform probability measure on `Set.Ioo (-Δ / 2) (Δ / 2)` used for Ziv subtractive dithered
quantization. -/
def zivDitherMeasure (Δ : ℝ) : Measure ℝ :=
  ProbabilityTheory.cond volume (Set.Ioo (-Δ / 2) (Δ / 2))

/-- Definitional unfolding of `InformationTheory.zivDitherMeasure`. -/
lemma zivDitherMeasure_def (Δ : ℝ) :
    zivDitherMeasure Δ = ProbabilityTheory.cond volume (Set.Ioo (-Δ / 2) (Δ / 2)) := rfl

/-- `zivDitherMeasure Δ` coincides with `TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2)`. -/
theorem zivDitherMeasure_eq_uniformMeasure (Δ : ℝ) :
    zivDitherMeasure Δ = TauCeti.Probability.uniformMeasure (-Δ / 2) (Δ / 2) := by
  rw [zivDitherMeasure_def, TauCeti.Probability.uniformMeasure_eq_smul, ProbabilityTheory.cond,
    Real.volume_Ioo]
  congr 1; exact Measure.restrict_congr_set Ioo_ae_eq_Ioc

/-- For `0 < Δ`, `zivDitherMeasure Δ` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_zivDitherMeasure {Δ : ℝ} (hΔ : 0 < Δ) :
    IsProbabilityMeasure (zivDitherMeasure Δ) := by
  rw [zivDitherMeasure_eq_uniformMeasure]
  exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by linarith : -Δ / 2 < Δ / 2)

/-- **Ziv's universal dithered real scalar quantization MSE identity**: for every `0 < Δ` and
every deterministic offset `x : ℝ`, the mean-squared subtractive-dither quantization error equals
`Δ ^ 2 / 12`. -/
theorem integral_uniformScalarQuantizer_sub_sq {Δ : ℝ} (hΔ : 0 < Δ) (x : ℝ) :
    ∫ z, (uniformScalarQuantizer Δ (x + z) - z - x) ^ 2 ∂(zivDitherMeasure Δ) = Δ ^ 2 / 12 := by
  let err : ℝ → ℝ := fun u ↦ uniformScalarQuantizer Δ u - u
  have herr_per : Function.Periodic (fun u ↦ (err u) ^ 2) Δ := fun u ↦ by
    dsimp only [err]; rw [uniformScalarQuantizer_def, uniformScalarQuantizer_def]
    rw [show (u + Δ) / Δ + 1 / 2 = (u / Δ + 1 / 2) + 1 by field_simp [hΔ.ne']; ring,
      Int.floor_add_one, Int.cast_add, Int.cast_one]; ring_nf
  have hshift : (∫ z in (-Δ / 2)..(Δ / 2), (err (x + z)) ^ 2) =
      ∫ u in (-Δ / 2)..(Δ / 2), (err u) ^ 2 := by
    have h1 : (∫ z in (-Δ / 2)..(Δ / 2), (err (x + z)) ^ 2) =
        ∫ u in (-Δ / 2 + x)..(Δ / 2 + x), (err u) ^ 2 := by
      simpa only [add_comm] using (intervalIntegral.integral_comp_add_right
        (fun u ↦ (err u) ^ 2) x (a := -Δ / 2) (b := Δ / 2))
    have h2 := herr_per.intervalIntegral_add_eq (-Δ / 2 + x) (-Δ / 2)
    rw [show (-Δ / 2 + x) + Δ = Δ / 2 + x by ring, show (-Δ / 2) + Δ = Δ / 2 by ring] at h2
    exact h1.trans h2
  have hcongr : (∫ u in (-Δ / 2)..(Δ / 2), (err u) ^ 2) = ∫ u in (-Δ / 2)..(Δ / 2), u ^ 2 := by
    rw [intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_of_le (by linarith), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun u ⟨hlo, hhi⟩ ↦ ?_
    have hq0 : uniformScalarQuantizer Δ u = 0 := by
      rw [uniformScalarQuantizer_def]
      have h1 : -1 / 2 < u / Δ := (lt_div_iff₀ hΔ).mpr (by linarith)
      have h2 : u / Δ < 1 / 2 := (div_lt_iff₀ hΔ).mpr (by linarith)
      rw [Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, Int.cast_zero, mul_zero]
    dsimp only [err]; rw [hq0, zero_sub, neg_sq]
  rw [zivDitherMeasure_eq_uniformMeasure,
    TauCeti.Probability.integral_uniformMeasure (by linarith), smul_eq_mul,
    show (fun z ↦ (uniformScalarQuantizer Δ (x + z) - z - x) ^ 2) =
      fun z ↦ (err (x + z)) ^ 2 by ext z; dsimp only [err]; ring_nf,
    hshift, hcongr, integral_pow, show Δ / 2 - (-Δ / 2) = Δ by ring]
  field_simp [hΔ.ne']; ring

/-- **Ziv's universal dithered complex scalar quantization MSE identity**: for every `0 < Δ` and
every `w : ℂ`, applying `complexScalarQuantizer Δ` with diagonal real dither `(1 + I) * z`
achieves exact mean-squared error `Δ ^ 2 / 6`. -/
theorem integral_complexScalarQuantizer_sub_sq {Δ : ℝ} (hΔ : 0 < Δ) (w : ℂ) :
    ∫ z, ‖complexScalarQuantizer Δ (w + (1 + Complex.I) * (z : ℂ)) -
      (1 + Complex.I) * (z : ℂ) - w‖ ^ 2 ∂(zivDitherMeasure Δ) = Δ ^ 2 / 6 := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  have hsplit : (fun z : ℝ ↦ ‖complexScalarQuantizer Δ (w + (1 + Complex.I) * (z : ℂ)) -
      (1 + Complex.I) * (z : ℂ) - w‖ ^ 2) = fun z : ℝ ↦
      (uniformScalarQuantizer Δ (w.re + z) - z - w.re) ^ 2 +
        (uniformScalarQuantizer Δ (w.im + z) - z - w.im) ^ 2 := by
    ext z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]; ring
  have hint_comp : ∀ r : ℝ,
      Integrable (fun z : ℝ ↦ (uniformScalarQuantizer Δ (r + z) - z - r) ^ 2)
        (zivDitherMeasure Δ) := fun r ↦ by
    refine Integrable.of_bound
      ((((measurable_uniformScalarQuantizer Δ).comp (measurable_const.add measurable_id)).sub
        measurable_id |>.sub measurable_const).pow_const 2).aestronglyMeasurable
      ((Δ / 2) ^ 2) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have hle := abs_uniformScalarQuantizer_sub_le hΔ (r + z)
    rw [show uniformScalarQuantizer Δ (r + z) - (r + z) =
      uniformScalarQuantizer Δ (r + z) - z - r by ring] at hle
    exact pow_le_pow_left₀ (abs_nonneg _) hle 2
  rw [hsplit, integral_add (hint_comp w.re) (hint_comp w.im),
    integral_uniformScalarQuantizer_sub_sq hΔ w.re,
    integral_uniformScalarQuantizer_sub_sq hΔ w.im]; ring

/-- **Product-law sum identity for Ziv's complex dithered scalar quantizer**: for any probability
measure `P` on `ι → ℂ`, finite subset `S : Finset ι`, and `0 < Δ`, the expected squared error
summed over `S` under `P.prod (zivDitherMeasure Δ)` equals `(S.card : ℝ) * Δ ^ 2 / 6`. -/
theorem integral_prod_sum_complexScalarQuantizer_sub_sq {ι : Type*}
    (P : Measure (ι → ℂ)) [IsProbabilityMeasure P] (S : Finset ι) {Δ : ℝ} (hΔ : 0 < Δ) :
    ∫ q : (ι → ℂ) × ℝ, ∑ l ∈ S,
      ‖complexScalarQuantizer Δ (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) -
        (1 + Complex.I) * (q.2 : ℂ) - q.1 l‖ ^ 2 ∂(P.prod (zivDitherMeasure Δ)) =
      (S.card : ℝ) * Δ ^ 2 / 6 := by
  have : IsProbabilityMeasure (zivDitherMeasure Δ) := isProbabilityMeasure_zivDitherMeasure hΔ
  let f : (ι → ℂ) → ℝ → ℝ := fun x z ↦ ∑ l ∈ S,
    ‖complexScalarQuantizer Δ (x l + (1 + Complex.I) * (z : ℂ)) -
      (1 + Complex.I) * (z : ℂ) - x l‖ ^ 2
  have hterm_meas : ∀ l : ι, Measurable fun q : (ι → ℂ) × ℝ ↦
      ‖complexScalarQuantizer Δ (q.1 l + (1 + Complex.I) * (q.2 : ℂ)) -
        (1 + Complex.I) * (q.2 : ℂ) - q.1 l‖ ^ 2 := fun l ↦ by
    have h1 : Measurable fun q : (ι → ℂ) × ℝ ↦ q.1 l := (measurable_pi_apply l).comp measurable_fst
    have h2 : Measurable fun q : (ι → ℂ) × ℝ ↦ (1 + Complex.I) * (q.2 : ℂ) :=
      measurable_const.mul (Complex.continuous_ofReal.measurable.comp measurable_snd)
    exact (((measurable_complexScalarQuantizer Δ).comp
      (h1.add h2)).sub h2 |>.sub h1).norm.pow_const 2
  have hterm_le : ∀ (w : ℂ) (z : ℝ),
      ‖‖complexScalarQuantizer Δ (w + (1 + Complex.I) * (z : ℂ)) -
        (1 + Complex.I) * (z : ℂ) - w‖ ^ 2‖ ≤ Δ ^ 2 / 2 := fun w z ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hle := norm_complexScalarQuantizer_sub_sq_le hΔ (w + (1 + Complex.I) * (z : ℂ))
    rwa [show complexScalarQuantizer Δ (w + (1 + Complex.I) * (z : ℂ)) -
      (w + (1 + Complex.I) * (z : ℂ)) = complexScalarQuantizer Δ
        (w + (1 + Complex.I) * (z : ℂ)) - (1 + Complex.I) * (z : ℂ) - w by ring] at hle
  have hf_int : Integrable (Function.uncurry f) (P.prod (zivDitherMeasure Δ)) := by
    refine Integrable.of_bound (Finset.measurable_sum S fun l _ ↦ hterm_meas l).aestronglyMeasurable
      ((S.card : ℝ) * (Δ ^ 2 / 2)) (ae_of_all _ fun ⟨x, z⟩ ↦ ?_)
    rw [Function.uncurry_apply_pair, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (Finset.sum_le_sum fun l _ ↦ by simpa using hterm_le (x l) z).trans_eq
      ((Finset.sum_const _).trans (nsmul_eq_mul _ _))
  change ∫ q : (ι → ℂ) × ℝ, Function.uncurry f q ∂(P.prod (zivDitherMeasure Δ)) = _
  rw [MeasureTheory.integral_prod _ hf_int]
  have hinner : ∀ x : ι → ℂ, (∫ z : ℝ, f x z ∂(zivDitherMeasure Δ)) = (S.card : ℝ) * Δ ^ 2 / 6 :=
    fun x ↦ by
      dsimp only [f]
      have hint_l : ∀ l : ι, Integrable (fun z : ℝ ↦
          ‖complexScalarQuantizer Δ (x l + (1 + Complex.I) * (z : ℂ)) -
            (1 + Complex.I) * (z : ℂ) - x l‖ ^ 2) (zivDitherMeasure Δ) := fun l ↦
        Integrable.of_bound
          ((hterm_meas l).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Δ ^ 2 / 2) (ae_of_all _ (hterm_le (x l)))
      rw [integral_finsetSum S fun l _ ↦ hint_l l]
      simp_rw [integral_complexScalarQuantizer_sub_sq hΔ (x _)]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_div_assoc]
  simp_rw [Function.uncurry_apply_pair, hinner]; simp

end ZivDitherMSE

/-! ### Typical-set operational block-coding achievability -/

section TypicalSetAchievability

private lemma typicalSet_card_le {κ : Type*} (w : κ → ℝ) (hw_pos : ∀ k, 0 < w k)
    (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1) (m : ℕ) (L : ℝ) :
    ∃ hfin : ({ a : Fin m → κ | ∑ s : Fin m, -Real.logb 2 (w (a s)) ≤ L }).Finite,
      (hfin.toFinset.card : ℝ) ≤ (2 : ℝ) ^ L := by
  classical
  let T : Set (Fin m → κ) := { a | ∑ s : Fin m, -Real.logb 2 (w (a s)) ≤ L }
  have hfin_bound : ∀ F : Finset (Fin m → κ), (F : Set (Fin m → κ)) ⊆ T →
      (F.card : ℝ) ≤ (2 : ℝ) ^ L := by
    intro F hFT
    let U : Finset κ := F.biUnion fun a ↦ Finset.univ.image a
    have hFsub : F ⊆ Fintype.piFinset fun _ : Fin m ↦ U := fun a ha ↦
      Fintype.mem_piFinset.mpr fun s ↦
        Finset.mem_biUnion.mpr ⟨a, ha, Finset.mem_image_of_mem _ (Finset.mem_univ s)⟩
    have hterm : ∀ a ∈ F, (2 : ℝ) ^ (-L) ≤ ∏ s : Fin m, w (a s) := by
      intro a ha
      have haT : ∑ s : Fin m, -Real.logb 2 (w (a s)) ≤ L := hFT ha
      have hsum_ge : -L ≤ ∑ s : Fin m, Real.logb 2 (w (a s)) := by
        rw [Finset.sum_neg_distrib] at haT; linarith
      have hprod : ∏ s : Fin m, w (a s) = (2 : ℝ) ^ (∑ s : Fin m, Real.logb 2 (w (a s))) := by
        rw [Real.rpow_sum_of_pos zero_lt_two]
        exact Finset.prod_congr rfl fun s _ ↦
          (Real.rpow_logb zero_lt_two (by norm_num) (hw_pos (a s))).symm
      rw [hprod]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hsum_ge
    have hsum1 : (F.card : ℝ) * (2 : ℝ) ^ (-L) ≤ ∑ a ∈ F, ∏ s : Fin m, w (a s) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hterm
    have hsum2 : ∑ a ∈ F, ∏ s : Fin m, w (a s) ≤
        ∑ a ∈ Fintype.piFinset (fun _ : Fin m ↦ U), ∏ s : Fin m, w (a s) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFsub fun a _ _ ↦
        Finset.prod_nonneg fun s _ ↦ (hw_pos (a s)).le
    have hsum3 : ∑ a ∈ Fintype.piFinset (fun _ : Fin m ↦ U), ∏ s : Fin m, w (a s) =
        (∑ k ∈ U, w k) ^ m :=
      (Finset.sum_pow' U w m).symm
    have hU_nonneg : 0 ≤ ∑ k ∈ U, w k := Finset.sum_nonneg fun k _ ↦ (hw_pos k).le
    have hU_le : ∑ k ∈ U, w k ≤ 1 :=
      (hw_sum.sum_le_tsum U fun k _ ↦ (hw_pos k).le).trans hw_le
    have hpow_le : (∑ k ∈ U, w k) ^ m ≤ 1 := pow_le_one₀ hU_nonneg hU_le
    have hmul : (F.card : ℝ) * (2 : ℝ) ^ (-L) ≤ 1 := hsum1.trans (hsum2.trans (hsum3 ▸ hpow_le))
    rw [Real.rpow_neg zero_le_two, ← div_eq_mul_inv,
      div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two L), one_mul] at hmul
    exact hmul
  have hTfin : T.Finite := by
    by_contra hinf
    obtain ⟨F, hFT, hFcard⟩ :=
      (Set.not_finite.mp hinf).exists_subset_card_eq (Nat.ceil ((2 : ℝ) ^ L) + 1)
    have h1 := hfin_bound F hFT
    have h2 : (2 : ℝ) ^ L < (F.card : ℝ) := by
      rw [hFcard, Nat.cast_add, Nat.cast_one]
      linarith [Nat.le_ceil ((2 : ℝ) ^ L)]
    linarith
  exact ⟨hTfin, hfin_bound hTfin.toFinset (by simp)⟩

private lemma typicalSet_overflow_prob_le {α γ κ : Type*} [MeasurableSpace α]
    [MeasurableSpace γ] [Countable κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]
    (P : Measure (α × γ)) [IsProbabilityMeasure P] (q : γ → κ) (hq : Measurable q)
    (w : κ → ℝ) (hmem_rate : MemLp (fun y ↦ -Real.logb 2 (w (q y))) 2 P.snd)
    {R₀ ε : ℝ} (hε : 0 < ε) (hR : ∫ y, -Real.logb 2 (w (q y)) ∂P.snd ≤ R₀)
    {S m : ℕ} (hm_pos : 0 < m) (hm_le : m ≤ S) :
    let μS : Measure (Fin S → α × γ) := Measure.pi fun _ : Fin S ↦ P
    let G : Set (Fin S → α × γ) :=
      { z | ∑ s : Fin m, -Real.logb 2 (w (q (z (Fin.castLE hm_le s)).2)) ≤
        (m : ℝ) * (R₀ + ε / 2) }
    MeasurableSet G ∧
      μS.real Gᶜ ≤ 4 * variance (fun y ↦ -Real.logb 2 (w (q y))) P.snd / ((m : ℝ) * ε ^ 2) := by
  intro μS G
  let X : γ → ℝ := fun y ↦ -Real.logb 2 (w (q y))
  have hX_meas : Measurable X := (measurable_of_countable fun k ↦ -Real.logb 2 (w k)).comp hq
  let emb : Fin m ↪ Fin S := ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
  have hG_meas : MeasurableSet G := by
    have hsum_meas : Measurable fun z : Fin S → α × γ ↦ ∑ s : Fin m, X (z (emb s)).2 :=
      Finset.measurable_sum Finset.univ fun s _ ↦
        hX_meas.comp (measurable_snd.comp (measurable_pi_apply (emb s)))
    exact measurableSet_Iic.preimage hsum_meas
  refine ⟨hG_meas, ?_⟩
  let Y : Fin S → (Fin S → α × γ) → ℝ := fun s z ↦ X (z s).2
  have hY_indep : iIndepFun Y μS :=
    iIndepFun_pi fun (_ : Fin S) ↦ (hX_meas.comp measurable_snd).aemeasurable
  have hmp_snd : MeasurePreserving (Prod.snd : α × γ → γ) P P.snd :=
    ⟨measurable_snd, rfl⟩
  have hmp : ∀ s : Fin S, MeasurePreserving (fun z : Fin S → α × γ ↦ (z s).2) μS P.snd :=
    fun s ↦ hmp_snd.comp (measurePreserving_eval (fun _ : Fin S ↦ P) s)
  have hY_mem : ∀ s : Fin S, MemLp (Y s) 2 μS :=
    fun s ↦ hmem_rate.comp_measurePreserving (hmp s)
  have hY_int : ∀ s : Fin S, ∫ z, Y s z ∂μS = ∫ y, X y ∂P.snd :=
    fun s ↦ integral_comp_measurePreserving (hmp s) hX_meas.aestronglyMeasurable
  have hY_var : ∀ s : Fin S, variance (Y s) μS = variance X P.snd := fun s ↦ by
    have hmap_s := (hmp s).map_eq
    change variance (X ∘ fun z : Fin S → α × γ ↦ (z s).2) μS = variance X P.snd
    rw [← hmap_s]
    exact (ProbabilityTheory.variance_map (hmap_s ▸ hX_meas.aemeasurable)
      (hmp s).measurable.aemeasurable).symm
  let J : Finset (Fin S) := Finset.univ.map emb
  have hJ_card : J.card = m := by simp [J]
  let SJ : (Fin S → α × γ) → ℝ := ∑ s ∈ J, Y s
  have hSJ_eq : SJ = fun z ↦ ∑ s ∈ J, Y s z := by ext z; simp [SJ]
  have hSJ_mem : MemLp SJ 2 μS := by
    rw [hSJ_eq]
    exact memLp_finsetSum J fun s _ ↦ hY_mem s
  have hSJ_int : ∫ z, SJ z ∂μS ≤ (m : ℝ) * R₀ := by
    rw [hSJ_eq, integral_finsetSum J fun s _ ↦ (hY_mem s).integrable one_le_two]
    simp_rw [hY_int, Finset.sum_const, hJ_card, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg m)
  have hSJ_var : variance SJ μS = (m : ℝ) * variance X P.snd := by
    rw [IndepFun.variance_sum (fun s _ ↦ hY_mem s) (fun i _ j _ hij ↦ hY_indep.indepFun hij)]
    simp_rw [hY_var, Finset.sum_const, hJ_card, nsmul_eq_mul]
  have hm_pos' : (0 : ℝ) < m := Nat.cast_pos.mpr hm_pos
  have hc_pos : 0 < (m : ℝ) * (ε / 2) := by positivity
  have hsub : Gᶜ ⊆ { z | (m : ℝ) * (ε / 2) ≤ |SJ z - μS[SJ]| } := by
    intro z hz
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le, G] at hz
    have hSJ_z : SJ z = ∑ s : Fin m, X (z (Fin.castLE hm_le s)).2 := by
      simp only [SJ, Finset.sum_apply, J, Finset.sum_map, Y, emb, Function.Embedding.coeFn_mk]
    have hdiff : (m : ℝ) * (ε / 2) ≤ SJ z - μS[SJ] := by linarith
    exact hdiff.trans (le_abs_self _)
  have hcheb := (measure_mono hsub).trans (meas_ge_le_variance_div_sq hSJ_mem hc_pos)
  have hvar_eq : variance SJ μS / ((m : ℝ) * (ε / 2)) ^ 2 =
      4 * variance X P.snd / ((m : ℝ) * ε ^ 2) := by
    rw [hSJ_var]; field_simp [hm_pos'.ne', hε.ne']; norm_num
  rw [hvar_eq] at hcheb
  exact ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (mul_nonneg (by norm_num) (variance_nonneg X P.snd)) (by positivity)) hcheb

private lemma isAchievableRemoteRD_of_typicalSet_pos {α β γ κ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (P : Measure (α × γ)) [IsProbabilityMeasure P]
    (d : α → β → ℝ) (hd_meas : Measurable (Function.uncurry d))
    (hd_nonneg : ∀ x z, 0 ≤ d x z) (q : γ → κ) (hq : Measurable q) (g : κ → β)
    (w : κ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1)
    (z₀ : β) (hz₀ : MemLp (fun p : α × γ ↦ d p.1 z₀) 2 P) {R₀ D₀ : ℝ} (hR₀_pos : 0 < R₀)
    (hmem_rate : MemLp (fun y ↦ -Real.logb 2 (w (q y))) 2 P.snd)
    (hmem_dist : MemLp (fun p : α × γ ↦ d p.1 (g (q p.2))) 2 P)
    (hR : ∫ y, -Real.logb 2 (w (q y)) ∂P.snd ≤ R₀)
    (hD : ∫ p : α × γ, d p.1 (g (q p.2)) ∂P ≤ D₀) :
    IsAchievableRemoteRD P d R₀ D₀ := by
  classical
  refine isAchievableRemoteRD_of_forall_pos hR₀_pos.le fun δ hδ ↦ ?_
  let D_z0 : ℝ := ∫ p : α × γ, d p.1 z₀ ∂P
  have hD_z0_nn : 0 ≤ D_z0 := integral_nonneg fun p ↦ hd_nonneg p.1 z₀
  let D_z0_sq : ℝ := ∫ p : α × γ, (d p.1 z₀) ^ 2 ∂P
  have hD_z0_sq_nn : 0 ≤ D_z0_sq := integral_nonneg fun p ↦ sq_nonneg _
  let θ : ℝ := min (1 / 2) (δ / (3 * (D_z0 + 1)))
  have hθ_pos : 0 < θ := lt_min (by norm_num) (div_pos hδ (by positivity))
  have hθ_le : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_dist : θ * D_z0 ≤ δ / 3 := by
    have h1 : θ ≤ δ / (3 * (D_z0 + 1)) := min_le_right _ _
    calc θ * D_z0 ≤ (δ / (3 * (D_z0 + 1))) * D_z0 := mul_le_mul_of_nonneg_right h1 hD_z0_nn
      _ = (δ / 3) * (D_z0 / (D_z0 + 1)) := by field_simp
      _ ≤ (δ / 3) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = δ / 3 := mul_one _
  let ε : ℝ := θ * R₀ / 2
  have hε_pos : 0 < ε := by positivity
  have hrate_slack : (1 - θ) * (R₀ + ε) ≤ R₀ - ε := by
    dsimp only [ε]
    nlinarith [sq_nonneg θ]
  let t : ℝ := δ / (3 * (D_z0_sq + 1))
  have ht_pos : 0 < t := div_pos hδ (by positivity)
  have ht_dist : (t / 2) * D_z0_sq ≤ δ / 6 := by
    calc (t / 2) * D_z0_sq = (δ / 6) * (D_z0_sq / (D_z0_sq + 1)) := by
          dsimp only [t]; field_simp; ring
      _ ≤ (δ / 6) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = δ / 6 := mul_one _
  let σSq : ℝ := variance (fun y ↦ -Real.logb 2 (w (q y))) P.snd
  have hσSq_nn : 0 ≤ σSq := variance_nonneg _ _
  let S₀ : ℕ := max 4 (max (Nat.ceil (1 / ε))
    (max (Nat.ceil (96 * σSq / (t * δ * ε ^ 2))) (Nat.ceil (3 * D_z0 / δ))))
  let build : ∀ S : ℕ, Σ M : ℕ, RateDistortionCode γ β S M := fun S ↦
    if hS : S < S₀ then
      ⟨1, ⟨fun _ ↦ 0, fun _ _ ↦ z₀, measurable_const⟩⟩
    else
      let m : ℕ := Nat.floor ((1 - θ) * (S : ℝ))
      have hm_le : m ≤ S := Nat.floor_le_of_le (by nlinarith)
      let L : ℝ := (m : ℝ) * (R₀ + ε / 2)
      let F : Finset (Fin m → κ) :=
        (typicalSet_card_le w hw_pos hw_sum hw_le m L).choose.toFinset
      let e := F.equivFin
      let emb : Fin m → Fin S := Fin.castLE hm_le
      let encFun : (Fin m → κ) → Fin (F.card + 1) := fun u ↦
        if h : u ∈ F then ⟨(e ⟨u, h⟩).1, Nat.lt_succ_of_lt (e ⟨u, h⟩).2⟩
        else ⟨F.card, Nat.lt_succ_self F.card⟩
      let enc : (Fin S → γ) → Fin (F.card + 1) := fun y ↦ encFun (fun s : Fin m ↦ q (y (emb s)))
      have henc : Measurable enc := by
        have hproj : Measurable fun (y : Fin S → γ) (s : Fin m) ↦ q (y (emb s)) :=
          measurable_pi_iff.mpr fun s ↦ hq.comp (measurable_pi_apply (emb s))
        exact (measurable_of_countable encFun).comp hproj
      let dec : Fin (F.card + 1) → Fin S → β := fun idx i ↦
        if h1 : idx.1 < F.card then
          if h2 : i.1 < m then g ((e.symm ⟨idx.1, h1⟩).1 ⟨i.1, h2⟩) else z₀
        else z₀
      ⟨F.card + 1, ⟨enc, dec, henc⟩⟩
  refine ⟨fun S ↦ (build S).1, fun S ↦ (build S).2, fun S hS1 ↦ ?_, ?_⟩
  · by_cases hS : S < S₀
    · simp only [build, dite_eq_left hS, le_rfl, Nat.cast_one, Real.logb_one, zero_div,
        hR₀_pos.le, and_self]
    · simp only [build, dite_eq_right hS]
      set m : ℕ := Nat.floor ((1 - θ) * (S : ℝ))
      set L : ℝ := (m : ℝ) * (R₀ + ε / 2)
      have hspec := (typicalSet_card_le w hw_pos hw_sum hw_le m L).choose_spec
      set F := (typicalSet_card_le w hw_pos hw_sum hw_le m L).choose.toFinset
      refine ⟨Nat.le_add_left 1 F.card, ?_⟩
      have hL_nn : 0 ≤ L := mul_nonneg (Nat.cast_nonneg m) (by positivity)
      have hcard_le : ((F.card + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by
        rw [Nat.cast_add, Nat.cast_one, Real.rpow_add zero_lt_two, Real.rpow_one]
        rcases Nat.eq_zero_or_pos F.card with h0 | hpos
        · rw [h0, Nat.cast_zero, zero_add]
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ L := Real.one_le_rpow one_le_two hL_nn
          linarith
        · have h1 : (1 : ℝ) ≤ F.card := Nat.one_le_cast.mpr hpos
          linarith
      have hlog_le : Real.logb 2 ((F.card + 1 : ℕ) : ℝ) ≤ L + 1 :=
        (Real.logb_le_iff_le_rpow one_lt_two (by positivity)).mpr hcard_le
      have hS_ge : S₀ ≤ S := not_lt.mp hS
      have hS_eps : 1 / ε ≤ (S : ℝ) :=
        (Nat.le_ceil (1 / ε)).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
          ((le_max_right 4 _).trans hS_ge)))
      have h1_le_Seps : 1 ≤ (S : ℝ) * ε := (div_le_iff₀ hε_pos).mp hS_eps
      have hm_le_real : (m : ℝ) ≤ (1 - θ) * (S : ℝ) := Nat.floor_le (by nlinarith)
      have hL_le : L + 1 ≤ R₀ * (S : ℝ) := by
        calc L + 1 = (m : ℝ) * (R₀ + ε / 2) + 1 := rfl
          _ ≤ (m : ℝ) * (R₀ + ε) + 1 := by gcongr; linarith
          _ ≤ ((1 - θ) * (S : ℝ)) * (R₀ + ε) + 1 := by gcongr
          _ = (S : ℝ) * ((1 - θ) * (R₀ + ε)) + 1 := by ring
          _ ≤ (S : ℝ) * (R₀ - ε) + 1 := by gcongr
          _ = R₀ * (S : ℝ) + (1 - (S : ℝ) * ε) := by ring
          _ ≤ R₀ * (S : ℝ) := by linarith
      exact (div_le_iff₀ (Nat.cast_pos.mpr hS1)).mpr (hlog_le.trans hL_le)
  · refine Filter.eventually_atTop.mpr ⟨S₀, fun S hS_ge ↦ ?_⟩
    have hS : ¬ S < S₀ := not_lt.mpr hS_ge
    dsimp only [build]
    rw [dite_eq_right hS]
    set m : ℕ := Nat.floor ((1 - θ) * (S : ℝ))
    have hm_le : m ≤ S := Nat.floor_le_of_le (by nlinarith)
    have hS4 : (4 : ℝ) ≤ (S : ℝ) :=
      Nat.cast_le.mpr ((le_max_left 4 _).trans hS_ge)
    have hm_gt : (1 / 4 : ℝ) * (S : ℝ) < (m : ℝ) := by
      have h1 : (1 - θ) * (S : ℝ) - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
      nlinarith
    have hm_pos : 0 < m := by
      rw [← @Nat.cast_pos ℝ]; linarith
    let μS : Measure (Fin S → α × γ) := Measure.pi fun _ : Fin S ↦ P
    let L : ℝ := (m : ℝ) * (R₀ + ε / 2)
    let F : Finset (Fin m → κ) :=
      (typicalSet_card_le w hw_pos hw_sum hw_le m L).choose.toFinset
    let e := F.equivFin
    let emb : Fin m → Fin S := Fin.castLE hm_le
    let encFun : (Fin m → κ) → Fin (F.card + 1) := fun u ↦
      if h : u ∈ F then ⟨(e ⟨u, h⟩).1, Nat.lt_succ_of_lt (e ⟨u, h⟩).2⟩
      else ⟨F.card, Nat.lt_succ_self F.card⟩
    let enc : (Fin S → γ) → Fin (F.card + 1) := fun y ↦ encFun (fun s : Fin m ↦ q (y (emb s)))
    let dec : Fin (F.card + 1) → Fin S → β := fun idx i ↦
      if h1 : idx.1 < F.card then
        if h2 : i.1 < m then g ((e.symm ⟨idx.1, h1⟩).1 ⟨i.1, h2⟩) else z₀
      else z₀
    have hG := typicalSet_overflow_prob_le P q hq w hmem_rate hε_pos hR hm_pos hm_le
    set G : Set (Fin S → α × γ) :=
      { z | ∑ s : Fin m, -Real.logb 2 (w (q (z (Fin.castLE hm_le s)).2)) ≤ L }
    have hG_meas : MeasurableSet G := hG.1
    have hG_prob : μS.real Gᶜ ≤ 4 * σSq / ((m : ℝ) * ε ^ 2) := hG.2
    have hprob_tail : (1 / (2 * t)) * μS.real Gᶜ ≤ δ / 6 := by
      have hS_ceil : 96 * σSq / (t * δ * ε ^ 2) ≤ (S : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans
          ((le_max_right _ _).trans ((le_max_right 4 _).trans hS_ge))))
      have h_num : 96 * σSq ≤ (S : ℝ) * (t * δ * ε ^ 2) :=
        (div_le_iff₀ (by positivity)).mp hS_ceil
      have hm_ge : (1 / 4 : ℝ) * (S : ℝ) ≤ (m : ℝ) := hm_gt.le
      calc (1 / (2 * t)) * μS.real Gᶜ
          ≤ (1 / (2 * t)) * (4 * σSq / ((m : ℝ) * ε ^ 2)) :=
              mul_le_mul_of_nonneg_left hG_prob (by positivity)
        _ ≤ (1 / (2 * t)) * (4 * σSq / (((1 / 4 : ℝ) * (S : ℝ)) * ε ^ 2)) := by
              gcongr
        _ = (8 * σSq) / (t * ((S : ℝ) * ε ^ 2)) := by ring
        _ ≤ (δ / 12) := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith
        _ ≤ δ / 6 := by linarith
    have hmem_F_iff : ∀ z : Fin S → α × γ,
        (fun s : Fin m ↦ q (z (emb s)).2) ∈ F ↔ z ∈ G := by
      intro z
      simp only [F, Set.Finite.mem_toFinset]
      rfl
    have hdec_good : ∀ (z : Fin S → α × γ) (i : Fin S) (hi : i.1 < m),
        z ∈ G → dec (enc fun j ↦ (z j).2) i = g (q (z i).2) := by
      intro z i hi hz
      have hzF : (fun s : Fin m ↦ q (z (emb s)).2) ∈ F := (hmem_F_iff z).mpr hz
      have henc_eq : enc (fun j ↦ (z j).2) =
          ⟨(e ⟨fun s : Fin m ↦ q (z (emb s)).2, hzF⟩).1,
            Nat.lt_succ_of_lt (e ⟨fun s : Fin m ↦ q (z (emb s)).2, hzF⟩).2⟩ :=
        dite_eq_left hzF
      have hlt : (enc fun j ↦ (z j).2).1 < F.card := by
        rw [henc_eq]; exact (e ⟨_, hzF⟩).2
      simp only [dec, dite_eq_left hlt, dite_eq_left hi]
      have heq_idx : (⟨(enc fun j ↦ (z j).2).1, hlt⟩ : Fin F.card) =
          e ⟨fun s : Fin m ↦ q (z (emb s)).2, hzF⟩ := by
        ext; simp [henc_eq]
      rw [heq_idx, e.symm_apply_apply]
      have hemb_eq : emb ⟨i.1, hi⟩ = i := Fin.ext rfl
      dsimp only
      rw [hemb_eq]
    have hdec_bad : ∀ (z : Fin S → α × γ) (i : Fin S),
        z ∉ G → dec (enc fun j ↦ (z j).2) i = z₀ := by
      intro z i hz
      have hzF : (fun s : Fin m ↦ q (z (emb s)).2) ∉ F := by rwa [hmem_F_iff]
      have henc_eq : enc (fun j ↦ (z j).2) = ⟨F.card, Nat.lt_succ_self F.card⟩ :=
        dite_eq_right hzF
      have hnot : ¬ (enc fun j ↦ (z j).2).1 < F.card := by rw [henc_eq]; simp
      simp [dec, dite_eq_right hnot]
    have hdec_tail : ∀ (z : Fin S → α × γ) (i : Fin S),
        ¬ i.1 < m → dec (enc fun j ↦ (z j).2) i = z₀ := by
      intro z i hi
      by_cases h1 : (enc fun j ↦ (z j).2).1 < F.card
      · simp [dec, dite_eq_left h1, dite_eq_right hi]
      · simp [dec, dite_eq_right h1]
    have hmeas_d_gq : Measurable fun p : α × γ ↦ d p.1 (g (q p.2)) :=
      hd_meas.comp
        (measurable_fst.prodMk ((measurable_of_countable g).comp (hq.comp measurable_snd)))
    have hmeas_d_z0 : Measurable fun p : α × γ ↦ d p.1 z₀ :=
      hd_meas.comp (measurable_fst.prodMk measurable_const)
    have hint_coord : ∀ i : Fin S, Integrable
        (fun z : Fin S → α × γ ↦ d (z i).1 (dec (enc fun j ↦ (z j).2) i)) μS := by
      intro i
      have hmeas_i : Measurable fun z : Fin S → α × γ ↦
          d (z i).1 (dec (enc fun j ↦ (z j).2) i) := by
        have h1 : Measurable fun z : Fin S → α × γ ↦ (z i).1 :=
          measurable_fst.comp (measurable_pi_apply i)
        have h2 : Measurable fun z : Fin S → α × γ ↦ dec (enc fun j ↦ (z j).2) i := by
          have h_enc : Measurable fun z : Fin S → α × γ ↦ enc (fun j ↦ (z j).2) := by
            have hproj : Measurable fun (z : Fin S → α × γ) (s : Fin m) ↦ q (z (emb s)).2 :=
              measurable_pi_iff.mpr fun s ↦ hq.comp (measurable_snd.comp (measurable_pi_apply _))
            exact (measurable_of_countable encFun).comp hproj
          exact (measurable_of_countable fun idx ↦ dec idx i).comp h_enc
        exact hd_meas.comp (h1.prodMk h2)
      have hmp_i : MeasurePreserving (fun z : Fin S → α × γ ↦ z i) μS P :=
        measurePreserving_eval (fun _ : Fin S ↦ P) i
      have hint_gq : Integrable (fun z : Fin S → α × γ ↦ d (z i).1 (g (q (z i).2))) μS :=
        (hmem_dist.comp_measurePreserving hmp_i).integrable one_le_two
      have hint_z0 : Integrable (fun z : Fin S → α × γ ↦ d (z i).1 z₀) μS :=
        (hz₀.comp_measurePreserving hmp_i).integrable one_le_two
      refine (hint_gq.add hint_z0).mono' hmeas_i.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (hd_nonneg _ _), Pi.add_apply]
      by_cases hzG : z ∈ G
      · by_cases hi : i.1 < m
        · rw [hdec_good z i hi hzG]
          exact le_add_of_nonneg_right (hd_nonneg _ _)
        · rw [hdec_tail z i hi]
          exact le_add_of_nonneg_left (hd_nonneg _ _)
      · rw [hdec_bad z i hzG]
        exact le_add_of_nonneg_left (hd_nonneg _ _)
    have hcoord_le : ∀ i : Fin S,
        (∫ z : Fin S → α × γ, d (z i).1 (dec (enc fun j ↦ (z j).2) i) ∂μS) ≤
          if i.1 < m then D₀ + δ / 3 else D_z0 := by
      intro i
      have hmp_i : MeasurePreserving (fun z : Fin S → α × γ ↦ z i) μS P :=
        measurePreserving_eval (fun _ : Fin S ↦ P) i
      by_cases hi : i.1 < m
      · rw [ite_eq_left hi]
        have hint_gq : Integrable (fun z : Fin S → α × γ ↦ d (z i).1 (g (q (z i).2))) μS :=
          (hmem_dist.comp_measurePreserving hmp_i).integrable one_le_two
        have hint_sq : Integrable (fun z : Fin S → α × γ ↦ (t / 2) * (d (z i).1 z₀) ^ 2) μS :=
          (hz₀.comp_measurePreserving hmp_i).integrable_sq.const_mul (t / 2)
        have hint_ind : Integrable
            (fun z : Fin S → α × γ ↦ (1 / (2 * t)) * (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z) μS :=
          ((integrable_const (1 : ℝ)).indicator hG_meas.compl).const_mul (1 / (2 * t))
        have hpt : ∀ z : Fin S → α × γ,
            d (z i).1 (dec (enc fun j ↦ (z j).2) i) ≤
              d (z i).1 (g (q (z i).2)) + (t / 2) * (d (z i).1 z₀) ^ 2 +
                (1 / (2 * t)) * (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z := by
          intro z
          by_cases hzG : z ∈ G
          · rw [hdec_good z i hi hzG, Set.indicator_of_notMem (notMem_compl_iff.mpr hzG),
              mul_zero, add_zero]
            exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))
          · rw [hdec_bad z i hzG, Set.indicator_of_mem hzG, mul_one]
            have h01 : 0 ≤ (t * d (z i).1 z₀ - 1) ^ 2 := sq_nonneg _
            have hquad : d (z i).1 z₀ ≤ (t / 2) * (d (z i).1 z₀) ^ 2 + 1 / (2 * t) := by
              rw [← sub_nonneg]
              have hid : (t / 2) * (d (z i).1 z₀) ^ 2 + 1 / (2 * t) - d (z i).1 z₀ =
                  (t * d (z i).1 z₀ - 1) ^ 2 / (2 * t) := by
                field_simp [ht_pos.ne']; ring
              rw [hid]
              exact div_nonneg h01 (by positivity)
            linarith [hd_nonneg (z i).1 (g (q (z i).2))]
        let f1 : (Fin S → α × γ) → ℝ := fun z ↦ d (z i).1 (g (q (z i).2))
        let f2 : (Fin S → α × γ) → ℝ := fun z ↦ (t / 2) * (d (z i).1 z₀) ^ 2
        let f3 : (Fin S → α × γ) → ℝ := fun z ↦ (1 / (2 * t)) * (Gᶜ).indicator (fun _ ↦ (1 : ℝ)) z
        have hf12 : Integrable (f1 + f2) μS := hint_gq.add hint_sq
        have hpt' : ∀ z : Fin S → α × γ,
            d (z i).1 (dec (enc fun j ↦ (z j).2) i) ≤ ((f1 + f2) + f3) z :=
          fun z ↦ hpt z
        have hint_mono := integral_mono (hint_coord i) (hf12.add hint_ind) hpt'
        have h1 : ∫ z : Fin S → α × γ, f1 z ∂μS ≤ D₀ := by
          dsimp only [f1]
          rw [integral_comp_measurePreserving hmp_i hmeas_d_gq.aestronglyMeasurable]
          exact hD
        have h2 : ∫ z : Fin S → α × γ, f2 z ∂μS = (t / 2) * D_z0_sq := by
          dsimp only [f2]
          rw [integral_const_mul, integral_comp_measurePreserving hmp_i
            (hmeas_d_z0.pow_const 2).aestronglyMeasurable]
        have h3 : ∫ z : Fin S → α × γ, f3 z ∂μS = (1 / (2 * t)) * μS.real Gᶜ := by
          dsimp only [f3]
          rw [integral_const_mul, integral_indicator hG_meas.compl, setIntegral_one_eq_measureReal]
        simp only [Pi.add_apply] at hint_mono
        have hf12' : Integrable (fun z ↦ f1 z + f2 z) μS := hint_gq.add hint_sq
        rw [integral_add hf12' hint_ind, integral_add hint_gq hint_sq] at hint_mono
        change (∫ z, d (z i).1 (dec (enc fun j ↦ (z j).2) i) ∂μS) ≤
          (∫ z, f1 z ∂μS) + (∫ z, f2 z ∂μS) + (∫ z, f3 z ∂μS) at hint_mono
        rw [h2, h3] at hint_mono
        linarith
      · rw [ite_eq_right hi]
        have hcongr : (fun z : Fin S → α × γ ↦ d (z i).1 (dec (enc fun j ↦ (z j).2) i)) =
            fun z : Fin S → α × γ ↦ d (z i).1 z₀ := by
          ext z; rw [hdec_tail z i hi]
        rw [hcongr, integral_comp_measurePreserving hmp_i hmeas_d_z0.aestronglyMeasurable]
    have hint_avg : Integrable (fun z : Fin S → α × γ ↦
        (∑ i : Fin S, d (z i).1 (dec (enc fun j ↦ (z j).2) i)) / (S : ℝ)) μS :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_coord i).div_const (S : ℝ)
    refine ⟨hint_avg, ?_⟩
    rw [remoteAvgBlockDistortion_def, integral_div,
      integral_finsetSum Finset.univ fun i _ ↦ hint_coord i]
    have hsum_le : (∑ i : Fin S,
        ∫ z : Fin S → α × γ, d (z i).1 (dec (enc fun j ↦ (z j).2) i) ∂μS) ≤
        (m : ℝ) * (D₀ + δ / 3) + ((S - m : ℕ) : ℝ) * D_z0 := by
      refine (Finset.sum_le_sum fun i _ ↦ hcoord_le i).trans_eq ?_
      let J : Finset (Fin S) := Finset.univ.map ⟨Fin.castLE hm_le, Fin.castLE_injective hm_le⟩
      have hJ_mem : ∀ i : Fin S, i ∈ J ↔ i.1 < m := fun i ↦ by
        simp only [J, Finset.mem_map, Finset.mem_univ, Function.Embedding.coeFn_mk, true_and]
        exact ⟨fun ⟨s, hs⟩ ↦ hs ▸ s.2, fun hi ↦ ⟨⟨i.1, hi⟩, by ext; rfl⟩⟩
      have hJ_card : J.card = m := by simp [J]
      have hJc_card : Jᶜ.card = S - m := by
        rw [Finset.card_compl, Fintype.card_fin, hJ_card]
      rw [← Finset.sum_add_sum_compl J]
      have h1 : ∑ i ∈ J, (if i.1 < m then D₀ + δ / 3 else D_z0) = (m : ℝ) * (D₀ + δ / 3) := by
        rw [Finset.sum_congr rfl fun i hi ↦ ite_eq_left ((hJ_mem i).mp hi),
          Finset.sum_const, hJ_card, nsmul_eq_mul]
      have h2 : ∑ i ∈ Jᶜ, (if i.1 < m then D₀ + δ / 3 else D_z0) =
          ((S - m : ℕ) : ℝ) * D_z0 := by
        rw [Finset.sum_congr rfl fun i hi ↦
          ite_eq_right (fun h ↦ (Finset.mem_compl.mp hi) ((hJ_mem i).mpr h)),
          Finset.sum_const, hJc_card, nsmul_eq_mul]
      rw [h1, h2]
    have hD₀_nn : 0 ≤ D₀ := (integral_nonneg fun p ↦ hd_nonneg p.1 (g (q p.2))).trans hD
    have hS_pos : (0 : ℝ) < S := by linarith
    have hm_div_le : (m : ℝ) / (S : ℝ) ≤ 1 := (div_le_one hS_pos).mpr (Nat.cast_le.mpr hm_le)
    have hSm_le : ((S - m : ℕ) : ℝ) ≤ θ * (S : ℝ) + 1 := by
      have h1 : (1 - θ) * (S : ℝ) - 1 ≤ (m : ℝ) := (Nat.sub_one_lt_floor _).le
      rw [Nat.cast_sub hm_le]
      linarith
    have hS_dz0 : D_z0 / (S : ℝ) ≤ δ / 3 := by
      have hS_ceil : 3 * D_z0 / δ ≤ (S : ℝ) :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right 4 _).trans hS_ge))))
      rw [div_le_iff₀ hS_pos]
      have h1 := (div_le_iff₀ hδ).mp hS_ceil
      linarith
    calc (∑ i : Fin S,
          ∫ z : Fin S → α × γ, d (z i).1 (dec (enc fun j ↦ (z j).2) i) ∂μS) / (S : ℝ)
        ≤ ((m : ℝ) * (D₀ + δ / 3) + ((S - m : ℕ) : ℝ) * D_z0) / (S : ℝ) :=
            div_le_div_of_nonneg_right hsum_le hS_pos.le
      _ = ((m : ℝ) / (S : ℝ)) * (D₀ + δ / 3) + (((S - m : ℕ) : ℝ) / (S : ℝ)) * D_z0 := by
            ring
      _ ≤ 1 * (D₀ + δ / 3) + ((θ * (S : ℝ) + 1) / (S : ℝ)) * D_z0 := by
            gcongr
      _ = D₀ + δ / 3 + θ * D_z0 + D_z0 / (S : ℝ) := by field_simp [hS_pos.ne']; ring
      _ ≤ D₀ + δ / 3 + δ / 3 + δ / 3 := by linarith
      _ = D₀ + δ := by ring

/-- **Typical-set operational block-coding achievability**: any countable single-letter quantizer
`(q, g)` with sub-normalized positive code weights `w` (`∑' k, w k ≤ 1`), finite `L²` rate and
distortion moments, and finite `L²` fallback distortion at `z₀` operationally achieves
`(R₀, D₀)` whenever `𝔼[-log₂ w(q(Y))] ≤ R₀` and `𝔼[d(X, g(q(Y)))] ≤ D₀`. -/
theorem isAchievableRemoteRD_of_typicalSet {α β γ κ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [Countable κ] [MeasurableSpace κ]
    [MeasurableSingletonClass κ] (P : Measure (α × γ)) [IsProbabilityMeasure P]
    (d : α → β → ℝ) (hd_meas : Measurable (Function.uncurry d))
    (hd_nonneg : ∀ x z, 0 ≤ d x z) (q : γ → κ) (hq : Measurable q) (g : κ → β)
    (w : κ → ℝ) (hw_pos : ∀ k, 0 < w k) (hw_sum : Summable w) (hw_le : ∑' k, w k ≤ 1)
    (z₀ : β) (hz₀ : MemLp (fun p : α × γ ↦ d p.1 z₀) 2 P) {R₀ D₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hmem_rate : MemLp (fun y ↦ -Real.logb 2 (w (q y))) 2 P.snd)
    (hmem_dist : MemLp (fun p : α × γ ↦ d p.1 (g (q p.2))) 2 P)
    (hR : ∫ y, -Real.logb 2 (w (q y)) ∂P.snd ≤ R₀)
    (hD : ∫ p : α × γ, d p.1 (g (q p.2)) ∂P ≤ D₀) :
    IsAchievableRemoteRD P d R₀ D₀ := by
  classical
  rcases eq_or_lt_of_le hR₀ with rfl | hR₀_pos
  · have hw_le1 : ∀ k, w k ≤ 1 :=
      fun k ↦ (hw_sum.le_tsum k fun j _ ↦ (hw_pos j).le).trans hw_le
    have hnonneg : ∀ y, 0 ≤ -Real.logb 2 (w (q y)) := fun y ↦ by
      rw [neg_nonneg]
      exact Real.logb_nonpos one_lt_two (hw_pos (q y)).le (hw_le1 (q y))
    have hint_zero : ∫ y, -Real.logb 2 (w (q y)) ∂P.snd = 0 :=
      le_antisymm hR (integral_nonneg hnonneg)
    have hae_zero : (fun y ↦ -Real.logb 2 (w (q y))) =ᵐ[P.snd] 0 :=
      (integral_eq_zero_iff_of_nonneg hnonneg (hmem_rate.integrable one_le_two)).mp hint_zero
    have hex : ∃ y₀ : γ, -Real.logb 2 (w (q y₀)) = 0 := by
      by_contra hnone
      push Not at hnone
      have huniv : (Set.univ : Set γ) = { y | -Real.logb 2 (w (q y)) ≠ 0 } :=
        (Set.eq_univ_iff_forall.mpr hnone).symm
      have h0 : P.snd Set.univ = 0 := by rw [huniv]; exact ae_iff.mp hae_zero
      simp at h0
    obtain ⟨y₀, hy₀⟩ := hex
    set k₀ : κ := q y₀
    have hw_k₀ : w k₀ = 1 := by
      have hlog0 : Real.log (w k₀) = 0 := by
        have h1 : Real.log (w k₀) / Real.log 2 = 0 := by
          have := neg_eq_zero.mp hy₀
          rwa [Real.logb] at this
        exact (div_eq_zero_iff.mp h1).resolve_right (Real.log_pos one_lt_two).ne'
      rw [← Real.exp_log (hw_pos k₀), hlog0, Real.exp_zero]
    have hq_const : ∀ y : γ, q y = k₀ := fun y ↦ by
      by_contra hne
      have hsum2 : w k₀ + w (q y) ≤ ∑' k, w k := by
        have hpair : ∑ k ∈ ({k₀, q y} : Finset κ), w k ≤ ∑' k, w k :=
          hw_sum.sum_le_tsum {k₀, q y} (fun k _ ↦ (hw_pos k).le)
        rwa [Finset.sum_pair (Ne.symm hne)] at hpair
      linarith [hw_pos (q y)]
    refine ⟨le_rfl, fun _ ↦ 1, fun S ↦ ⟨fun _ ↦ 0, fun _ _ ↦ g k₀, measurable_const⟩,
      fun S _ ↦ ⟨le_rfl, by simp⟩, fun ε hε ↦ Filter.eventually_atTop.mpr ⟨1, fun S hS1 ↦ ?_⟩⟩
    let μS : Measure (Fin S → α × γ) := Measure.pi fun _ : Fin S ↦ P
    have hmeas_d_gq : Measurable fun p : α × γ ↦ d p.1 (g (q p.2)) :=
      hd_meas.comp
        (measurable_fst.prodMk ((measurable_of_countable g).comp (hq.comp measurable_snd)))
    have hint_i : ∀ i : Fin S, Integrable (fun z : Fin S → α × γ ↦ d (z i).1 (g k₀)) μS := by
      intro i
      have hcongr : (fun z : Fin S → α × γ ↦ d (z i).1 (g k₀)) =
          fun z : Fin S → α × γ ↦ d (z i).1 (g (q (z i).2)) := by
        ext z; rw [hq_const (z i).2]
      rw [hcongr]
      exact (hmem_dist.comp_measurePreserving
        (measurePreserving_eval (fun _ : Fin S ↦ P) i)).integrable one_le_two
    have hint_avg : Integrable (fun z : Fin S → α × γ ↦
        (∑ i : Fin S, d (z i).1 (g k₀)) / (S : ℝ)) μS :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i).div_const (S : ℝ)
    refine ⟨hint_avg, ?_⟩
    rw [remoteAvgBlockDistortion_def, integral_div,
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    have hterm : ∀ i : Fin S, (∫ z : Fin S → α × γ, d (z i).1 (g k₀) ∂μS) ≤ D₀ := fun i ↦ by
      have hcongr : (fun z : Fin S → α × γ ↦ d (z i).1 (g k₀)) =
          fun z : Fin S → α × γ ↦ d (z i).1 (g (q (z i).2)) := by
        ext z; rw [hq_const (z i).2]
      rw [hcongr, integral_comp_measurePreserving (measurePreserving_eval (fun _ : Fin S ↦ P) i)
        hmeas_d_gq.aestronglyMeasurable]
      exact hD
    have hS_pos : (0 : ℝ) < S := Nat.cast_pos.mpr hS1
    calc (∑ i : Fin S, ∫ z : Fin S → α × γ, d (z i).1 (g k₀) ∂μS) / (S : ℝ)
        ≤ (∑ _ : Fin S, D₀) / (S : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ ↦ hterm i) hS_pos.le
      _ = D₀ := by simp [hS_pos.ne']
      _ ≤ D₀ + ε := by linarith
  · exact isAchievableRemoteRD_of_typicalSet_pos P d hd_meas hd_nonneg q hq g w hw_pos hw_sum
      hw_le z₀ hz₀ hR₀_pos hmem_rate hmem_dist hR hD

end TypicalSetAchievability

end InformationTheory

end
