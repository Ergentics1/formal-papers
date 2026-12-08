module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Topology.Algebra.Module.Cardinality
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.LogNormal.MomentIndeterminacy
import TauCeti.Probability.Moments.WeakConvergence

/-!
# Laplace-Transform Continuity Theorem for Nonnegative Random Variables

This module establishes the Laplace-transform continuity theorem for Borel probability measures
concentrated on `[0, ∞)` and for nonnegative real random variables along an arbitrary countably
generated filter, together with weak convergence of exponential distributions and counterexamples
showing that nonnegativity cannot be omitted.

## Main declarations

- `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_laplace_natCast`: weak convergence of
  nonnegative real probability measures from pointwise convergence of their Laplace transforms at
  positive natural parameters.
- `MeasureTheory.ProbabilityMeasure.tendsto_of_tendsto_laplace`: **Laplace-transform continuity
  theorem** for probability measures concentrated on `[0, ∞)` from pointwise convergence of
  `∫ x, Real.exp (-θ * x) ∂μᵢ` for all `θ > 0`.
- `MeasureTheory.tendstoInDistribution_of_tendsto_laplace_natCast`,
  `MeasureTheory.tendstoInDistribution_of_tendsto_laplace`: convergence in distribution of
  nonnegative real random variables from convergence of their Laplace transforms.
- `ProbabilityTheory.integral_exp_neg_mul_expMeasure`: exact Laplace transform `r / (r + θ)` of
  `ProbabilityTheory.expMeasure r` for `r > 0` and `-r < θ`.
- `ProbabilityTheory.tendstoInDistribution_expMeasure_of_tendsto_laplace`,
  `ProbabilityTheory.tendstoInDistribution_expMeasure_one_of_tendsto_laplace`: specialization of
  Laplace continuity to exponential limits `expMeasure r` and `expMeasure 1`.
- `ProbabilityTheory.tendsto_expMeasure`, `ProbabilityTheory.tendsto_expMeasure_dirac_zero`: weak
  continuity of `r ↦ expMeasure r` on `(0, ∞)` and weak convergence of `expMeasure (r i)` to
  `Measure.dirac 0` as `r i → +∞`.
- `ProbabilityTheory.exists_ne_laplace_natCast_eq_of_not_nonneg`,
  `ProbabilityTheory.exists_ne_integral_exp_neg_mul_eq_of_not_nonneg`: counterexamples showing
  that nonnegativity cannot be omitted in the Laplace-transform continuity theorem.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

private def expNegMax (x : ℝ) : ℝ := Real.exp (-max x 0)

private lemma continuous_expNegMax : Continuous expNegMax :=
  Real.continuous_exp.comp (continuous_id.max continuous_const).neg

private lemma measurable_expNegMax : Measurable expNegMax :=
  continuous_expNegMax.measurable

private lemma expNegMax_mem_Icc (x : ℝ) : expNegMax x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr ?_⟩
  exact neg_nonpos.mpr (le_max_right x 0)

private lemma expNegMax_pow_eq_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    expNegMax x ^ n = Real.exp (-(n : ℝ) * x) := by
  simp only [expNegMax, max_eq_left hx, ← Real.exp_nat_mul]
  congr 1
  ring

private lemma preimage_expNegMax_Iio_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    expNegMax ⁻¹' Iio (Real.exp (-x)) = Ioi x := by
  ext u
  simp only [mem_preimage, mem_Iio, mem_Ioi, expNegMax, Real.exp_lt_exp, neg_lt_neg_iff,
    lt_max_iff]
  exact ⟨fun h ↦ h.resolve_right hx.not_gt, Or.inl⟩

private lemma preimage_expNegMax_singleton_subset_of_nonneg (x : ℝ) :
    expNegMax ⁻¹' {Real.exp (-x)} ⊆ Iio 0 ∪ {x} := by
  intro u hu
  simp only [mem_preimage, mem_singleton_iff, expNegMax] at hu
  have hmax : max u 0 = x := neg_injective (Real.exp_injective hu)
  rcases lt_or_ge u 0 with hu0 | hu0
  · exact Or.inl hu0
  · exact Or.inr (by simp [← hmax, hu0])

private lemma integrable_pow_map_expNegMax (ρ : ProbabilityMeasure ℝ) (n : ℕ) :
    Integrable (fun y : ℝ ↦ y ^ n) ((ρ.map expNegMax : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integrable_map_measure (continuous_pow n).aestronglyMeasurable
      measurable_expNegMax.aemeasurable]
  refine Integrable.of_bound (continuous_expNegMax.pow n).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  have hx := expNegMax_mem_Icc x
  rw [Function.comp_apply, Real.norm_eq_abs, abs_pow, abs_of_nonneg hx.1]
  exact pow_le_one₀ hx.1 hx.2

private lemma integral_pow_map_expNegMax_eq_laplace {ρ : ProbabilityMeasure ℝ}
    (hρ : (ρ : Measure ℝ) (Iio 0) = 0) (n : ℕ) :
    ∫ y : ℝ, y ^ n ∂((ρ.map expNegMax : ProbabilityMeasure ℝ) : Measure ℝ) =
      ∫ x : ℝ, Real.exp (-(n : ℝ) * x) ∂(ρ : Measure ℝ) := by
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map measurable_expNegMax.aemeasurable (continuous_pow n).aestronglyMeasurable]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x := by
    rw [ae_iff]
    simpa only [not_le, ← Iio_def] using hρ
  filter_upwards [hae] with x hx
  exact expNegMax_pow_eq_of_nonneg hx n

private lemma tendsto_map_expNegMax {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_nonneg : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hμ_nonneg : (μ : Measure ℝ) (Iio 0) = 0)
    (h : ∀ n : ℕ, 0 < n →
      Tendsto (fun i ↦ ∫ x, Real.exp (-(n : ℝ) * x) ∂(μs i : Measure ℝ)) l
        (𝓝 (∫ x, Real.exp (-(n : ℝ) * x) ∂(μ : Measure ℝ)))) :
    Tendsto (fun i ↦ (μs i).map expNegMax) l (𝓝 (μ.map expNegMax)) := by
  have hcomp : ((μ.map expNegMax : ProbabilityMeasure ℝ) : Measure ℝ) (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_expNegMax
      measurableSet_Icc.compl]
    have hpre : expNegMax ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ hx (expNegMax_mem_Icc x)
    rw [hpre, measure_empty]
  refine ProbabilityMeasure.tendsto_of_tendsto_integral_pow isCompact_Icc hcomp
    (fun n ↦ Eventually.of_forall fun i ↦ integrable_pow_map_expNegMax (μs i) n) fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [pow_zero, integral_const, probReal_univ, smul_eq_mul, mul_one,
      tendsto_const_nhds]
  · rw [integral_pow_map_expNegMax_eq_laplace hμ_nonneg n]
    refine (h n hn).congr' ?_
    filter_upwards [hμs_nonneg] with i hi
    exact (integral_pow_map_expNegMax_eq_laplace hi n).symm

private lemma tendsto_cdf_of_tendsto_map_expNegMax {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    (hμs_nonneg : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hμ_nonneg : (μ : Measure ℝ) (Iio 0) = 0)
    (hν : Tendsto (fun i ↦ (μs i).map expNegMax) l (𝓝 (μ.map expNegMax)))
    {x : ℝ} (hx : ContinuousAt (cdf (μ : Measure ℝ)) x) :
    Tendsto (fun i ↦ cdf (μs i : Measure ℝ) x) l (𝓝 (cdf (μ : Measure ℝ) x)) := by
  rcases lt_or_ge x 0 with hx0 | hx0
  · have hμx : cdf (μ : Measure ℝ) x = 0 :=
      Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (μ : Measure ℝ) hμ_nonneg hx0
    rw [hμx]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hμs_nonneg] with i hi
    exact (Measure.cdf_eq_zero_of_lt_of_measure_Iio_eq_zero (μs i : Measure ℝ) hi hx0).symm
  · set ν : ProbabilityMeasure ℝ := μ.map expNegMax
    set y : ℝ := Real.exp (-x)
    have hμ_sing : (μ : Measure ℝ) {x} = 0 :=
      (Measure.continuousAt_cdf_iff (μ : Measure ℝ) x).1 hx
    have hν_sing : (ν : Measure ℝ) {y} = 0 := by
      rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply measurable_expNegMax
        (measurableSet_singleton y)]
      exact measure_mono_null (preimage_expNegMax_singleton_subset_of_nonneg x)
        (measure_union_null hμ_nonneg hμ_sing)
    have hy_cont : ContinuousAt (cdf (ν : Measure ℝ)) y :=
      (Measure.continuousAt_cdf_iff (ν : Measure ℝ) y).2 hν_sing
    have hsurv_eq (ρ : ProbabilityMeasure ℝ) :
        1 - cdf (ρ : Measure ℝ) x =
          ((ρ.map expNegMax : ProbabilityMeasure ℝ) : Measure ℝ).real (Iio y) := by
      rw [← Measure.measureReal_Ioi_eq_one_sub_cdf, ← preimage_expNegMax_Iio_of_nonneg hx0,
        ProbabilityMeasure.toMeasure_map,
        map_measureReal_apply measurable_expNegMax measurableSet_Iio]
    have hμ_surv : 1 - cdf (μ : Measure ℝ) x = cdf (ν : Measure ℝ) y := by
      rw [hsurv_eq μ, cdf_eq_real]
      exact measureReal_congr (Iio_ae_eq_Iic' hν_sing)
    have hsurv_tend : Tendsto (fun i ↦ 1 - cdf (μs i : Measure ℝ) x) l
        (𝓝 (1 - cdf (μ : Measure ℝ) x)) := by
      rw [hμ_surv]
      refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
      · obtain ⟨a', b', ⟨ha'y, hyb'⟩, hsub⟩ :=
          mem_nhds_iff_exists_Ioo_subset.1 (hy_cont.eventually (lt_mem_nhds ha))
        have hD : Dense {z : ℝ | ¬ ContinuousAt (cdf (ν : Measure ℝ)) z}ᶜ :=
          (cdf (ν : Measure ℝ)).mono.countable_not_continuousAt.dense_compl ℝ
        obtain ⟨z, hz_int, hz_cont⟩ :=
          hD.inter_open_nonempty (Ioo a' y) isOpen_Ioo (nonempty_Ioo.2 ha'y)
        have hz_cont' : ContinuousAt (cdf (ν : Measure ℝ)) z := not_not.1 hz_cont
        have hzcdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hν hz_cont'
        have haz : a < cdf (ν : Measure ℝ) z := hsub ⟨hz_int.1, hz_int.2.trans hyb'⟩
        filter_upwards [(tendsto_order.1 hzcdf).1 a haz] with i hi
        refine hi.trans_le ?_
        rw [hsurv_eq (μs i), cdf_eq_real]
        exact measureReal_mono (Iic_subset_Iio.mpr hz_int.2)
      · have hycdf := ProbabilityMeasure.tendsto_cdf_of_tendsto_of_continuousAt hν hy_cont
        filter_upwards [(tendsto_order.1 hycdf).2 b hb] with i hi
        refine lt_of_le_of_lt ?_ hi
        rw [hsurv_eq (μs i), cdf_eq_real]
        exact measureReal_mono Iio_subset_Iic_self
    simpa only [sub_sub_cancel] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsurv_tend

/-- **Laplace-transform continuity theorem (positive-integer parameter form)** for probability
measures concentrated on `[0, ∞)`: along a countably generated filter `l`, if `(μs i)` and `μ`
assign zero mass to `(-∞, 0)` (eventually for `μs`) and `∫ x, Real.exp (-n * x) ∂(μs i)`
converges to `∫ x, Real.exp (-n * x) ∂μ` for every positive integer `n`, then `μs` converges weakly
to `μ`. -/
theorem tendsto_of_tendsto_laplace_natCast {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    [l.IsCountablyGenerated]
    (hμs_nonneg : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hμ_nonneg : (μ : Measure ℝ) (Iio 0) = 0)
    (h : ∀ n : ℕ, 0 < n →
      Tendsto (fun i ↦ ∫ x, Real.exp (-(n : ℝ) * x) ∂(μs i : Measure ℝ)) l
        (𝓝 (∫ x, Real.exp (-(n : ℝ) * x) ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) := by
  have hν := tendsto_map_expNegMax hμs_nonneg hμ_nonneg h
  exact ProbabilityMeasure.tendsto_iff_forall_continuousAt_tendsto_cdf.2 fun x hx ↦
    tendsto_cdf_of_tendsto_map_expNegMax hμs_nonneg hμ_nonneg hν hx

/-- **Laplace-transform continuity theorem** for probability measures concentrated on `[0, ∞)`:
along a countably generated filter `l`, if `(μs i)` and `μ` assign zero mass to `(-∞, 0)`
(eventually for `μs`) and `∫ x, Real.exp (-θ * x) ∂(μs i)` converges to
`∫ x, Real.exp (-θ * x) ∂μ` for every `θ > 0`, then `μs` converges weakly to `μ`. -/
theorem tendsto_of_tendsto_laplace {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure ℝ} {μ : ProbabilityMeasure ℝ}
    [l.IsCountablyGenerated]
    (hμs_nonneg : ∀ᶠ i in l, (μs i : Measure ℝ) (Iio 0) = 0)
    (hμ_nonneg : (μ : Measure ℝ) (Iio 0) = 0)
    (h : ∀ θ : ℝ, 0 < θ →
      Tendsto (fun i ↦ ∫ x, Real.exp (-θ * x) ∂(μs i : Measure ℝ)) l
        (𝓝 (∫ x, Real.exp (-θ * x) ∂(μ : Measure ℝ)))) :
    Tendsto μs l (𝓝 μ) :=
  tendsto_of_tendsto_laplace_natCast hμs_nonneg hμ_nonneg fun n hn ↦
    h (n : ℝ) (Nat.cast_pos.mpr hn)

end MeasureTheory.ProbabilityMeasure

namespace MeasureTheory

private lemma measure_map_Iio_zero_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX : AEMeasurable X P) (hX_nonneg : ∀ᵐ ω ∂P, 0 ≤ X ω) :
    (P.map X) (Iio 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hX measurableSet_Iio]
  exact measure_mono_null (fun ω hω ↦ not_le.mpr hω) (ae_iff.1 hX_nonneg)

/-- **Laplace-transform convergence in distribution (positive-integer parameter form)** for
nonnegative real random variables: if `X i` is a.e. measurable and eventually a.e. nonnegative along
the countably generated filter `l`, `Z` is a.e. measurable and a.e. nonnegative, and
`∫ ω, Real.exp (-n * X i ω) ∂(P i)` converges to `∫ ω', Real.exp (-n * Z ω') ∂P'` for every
positive natural number `n`, then `X` converges in distribution to `Z`. -/
theorem tendstoInDistribution_of_tendsto_laplace_natCast {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : AEMeasurable Z P')
    (hX_nonneg : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), 0 ≤ X i ω)
    (hZ_nonneg : ∀ᵐ ω' ∂P', 0 ≤ Z ω')
    (h : ∀ n : ℕ, 0 < n →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂(P i)) l
        (𝓝 (∫ ω', Real.exp (-(n : ℝ) * Z ω') ∂P'))) :
    TendstoInDistribution X l Z P P' where
  forall_aemeasurable := hX
  aemeasurable_limit := hZ
  tendsto := by
    refine ProbabilityMeasure.tendsto_of_tendsto_laplace_natCast ?_ ?_ fun n hn ↦ ?_
    · filter_upwards [hX_nonneg] with i hi
      exact measure_map_Iio_zero_eq_zero (hX i) hi
    · exact measure_map_Iio_zero_eq_zero hZ hZ_nonneg
    · have hmap (i : ι) :
          ∫ x, Real.exp (-(n : ℝ) * x) ∂((P i).map (X i)) =
            ∫ ω, Real.exp (-(n : ℝ) * X i ω) ∂(P i) :=
        integral_map (hX i) (by fun_prop)
      have hmap' :
          ∫ x, Real.exp (-(n : ℝ) * x) ∂(P'.map Z) =
            ∫ ω', Real.exp (-(n : ℝ) * Z ω') ∂P' :=
        integral_map hZ (by fun_prop)
      simpa only [ProbabilityMeasure.coe_mk, hmap, hmap'] using h n hn

/-- **Laplace-transform convergence in distribution** for nonnegative real random variables: if
`X i` is a.e. measurable and eventually a.e. nonnegative along the countably generated filter `l`,
`Z` is a.e. measurable and a.e. nonnegative, and `∫ ω, Real.exp (-θ * X i ω) ∂(P i)` converges
to `∫ ω', Real.exp (-θ * Z ω') ∂P'` for every `θ > 0`, then `X` converges in distribution to `Z`.
-/
theorem tendstoInDistribution_of_tendsto_laplace {ι Ω' : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {m' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {X : (i : ι) → Ω i → ℝ} {Z : Ω' → ℝ} {l : Filter ι}
    [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hZ : AEMeasurable Z P')
    (hX_nonneg : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), 0 ≤ X i ω)
    (hZ_nonneg : ∀ᵐ ω' ∂P', 0 ≤ Z ω')
    (h : ∀ θ : ℝ, 0 < θ →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-θ * X i ω) ∂(P i)) l
        (𝓝 (∫ ω', Real.exp (-θ * Z ω') ∂P'))) :
    TendstoInDistribution X l Z P P' :=
  tendstoInDistribution_of_tendsto_laplace_natCast hX hZ hX_nonneg hZ_nonneg fun n hn ↦
    h (n : ℝ) (Nat.cast_pos.mpr hn)

end MeasureTheory

namespace ProbabilityTheory

/-- Exact Laplace transform of the exponential distribution `expMeasure r` for `r > 0` and
`-r < θ`. -/
theorem integral_exp_neg_mul_expMeasure {r θ : ℝ} (hr : 0 < r) (hθ : -r < θ) :
    ∫ x, Real.exp (-θ * x) ∂(expMeasure r) = r / (r + θ) := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure hr (t := -θ) (by linarith)
  simpa only [mgf, id_eq, sub_neg_eq_add] using hmgf

private lemma ae_nonneg_expMeasure (r : ℝ) : ∀ᵐ x ∂(expMeasure r), 0 ≤ x :=
  (TauCeti.Probability.ae_pos_expMeasure r).mono fun _ hx ↦ hx.le

private lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [← ae_iff.1 (ae_nonneg_expMeasure r)]
  congr 1
  ext x
  simp [not_le]

/-- **Laplace-transform convergence in distribution to `expMeasure r`**: if `X i` is a.e.
measurable and eventually a.e. nonnegative along a countably generated filter `l`, and
`∫ ω, Real.exp (-θ * X i ω) ∂(P i)` converges to `r / (r + θ)` for every `θ > 0`, then `X`
converges in distribution to `expMeasure r`. -/
theorem tendstoInDistribution_expMeasure_of_tendsto_laplace {ι : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    {r : ℝ} (hr : 0 < r)
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hX_nonneg : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), 0 ≤ X i ω)
    (h : ∀ θ : ℝ, 0 < θ →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-θ * X i ω) ∂(P i)) l (𝓝 (r / (r + θ)))) :
    @TendstoInDistribution ι ℝ ℝ Ω m _ _ _ _
      X l id P _ (expMeasure r) (isProbabilityMeasure_expMeasure hr) := by
  let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  refine tendstoInDistribution_of_tendsto_laplace hX aemeasurable_id hX_nonneg
    (ae_nonneg_expMeasure r) fun θ hθ ↦ ?_
  simpa only [id_eq, integral_exp_neg_mul_expMeasure hr (by linarith)] using h θ hθ

/-- **Laplace-transform convergence in distribution to `expMeasure 1`**: if `X i` is a.e.
measurable and eventually a.e. nonnegative along a countably generated filter `l`, and
`∫ ω, Real.exp (-θ * X i ω) ∂(P i)` converges to `1 / (1 + θ)` for every `θ > 0`, then `X`
converges in distribution to `expMeasure 1`. -/
theorem tendstoInDistribution_expMeasure_one_of_tendsto_laplace {ι : Type*} {Ω : ι → Type*}
    {m : ∀ i, MeasurableSpace (Ω i)} {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)]
    {X : (i : ι) → Ω i → ℝ} {l : Filter ι} [l.IsCountablyGenerated]
    (hX : ∀ i, AEMeasurable (X i) (P i))
    (hX_nonneg : ∀ᶠ i in l, ∀ᵐ ω ∂(P i), 0 ≤ X i ω)
    (h : ∀ θ : ℝ, 0 < θ →
      Tendsto (fun i ↦ ∫ ω, Real.exp (-θ * X i ω) ∂(P i)) l (𝓝 (1 / (1 + θ)))) :
    @TendstoInDistribution ι ℝ ℝ Ω m _ _ _ _
      X l id P _ (expMeasure 1) (isProbabilityMeasure_expMeasure one_pos) :=
  tendstoInDistribution_expMeasure_of_tendsto_laplace one_pos hX hX_nonneg h

/-- **Weak continuity of the exponential family on `(0, ∞)`**: if `r i > 0` for all `i` and
`r i → r₀` with `r₀ > 0` along any filter `l`, then `expMeasure (r i)` converges weakly to
`expMeasure r₀`. -/
theorem tendsto_expMeasure {ι : Type*} {l : Filter ι} {r : ι → ℝ} {r₀ : ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr₀ : 0 < r₀) (hr : Tendsto r l (𝓝 r₀)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨expMeasure (r i), isProbabilityMeasure_expMeasure (hr_pos i)⟩)
      l
      (𝓝 ⟨expMeasure r₀, isProbabilityMeasure_expMeasure hr₀⟩) := by
  have hcont :
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun s : Ioi (0 : ℝ) ↦ ⟨expMeasure s.1, isProbabilityMeasure_expMeasure s.2⟩)
        (𝓝 ⟨r₀, hr₀⟩)
        (𝓝 ⟨expMeasure r₀, isProbabilityMeasure_expMeasure hr₀⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_laplace
      (Eventually.of_forall fun s ↦ expMeasure_Iio_zero s.1) (expMeasure_Iio_zero r₀)
      fun θ hθ ↦ ?_
    have hval : Tendsto (fun s : Ioi (0 : ℝ) ↦ s.1) (𝓝 ⟨r₀, hr₀⟩) (𝓝 r₀) :=
      continuous_subtype_val.continuousAt
    have hdiv : Tendsto (fun s : Ioi (0 : ℝ) ↦ s.1 / (s.1 + θ)) (𝓝 ⟨r₀, hr₀⟩)
        (𝓝 (r₀ / (r₀ + θ))) :=
      hval.div (hval.add tendsto_const_nhds) (by linarith)
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_exp_neg_mul_expMeasure hr₀ (by linarith)]
    refine hdiv.congr' (Eventually.of_forall fun s ↦ ?_)
    exact (integral_exp_neg_mul_expMeasure s.2 ((neg_lt_zero.mpr s.2).trans hθ)).symm
  have hsub : Tendsto (fun i ↦ (⟨r i, hr_pos i⟩ : Ioi (0 : ℝ))) l (𝓝 ⟨r₀, hr₀⟩) :=
    tendsto_subtype_rng.mpr hr
  have hcomp := hcont.comp hsub
  exact hcomp

/-- **Weak convergence of exponential distributions to `Measure.dirac 0`**: if `r i > 0` for all
`i` and `r i → +∞` along any filter `l`, then `expMeasure (r i)` converges weakly to
`Measure.dirac 0`. -/
theorem tendsto_expMeasure_dirac_zero {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr_pos : ∀ i, 0 < r i) (hr : Tendsto r l atTop) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun i ↦ ⟨expMeasure (r i), isProbabilityMeasure_expMeasure (hr_pos i)⟩)
      l
      (𝓝 ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩) := by
  have hdirac_nonneg : (Measure.dirac (0 : ℝ)) (Iio 0) = 0 := by
    simp [Measure.dirac_apply' _ measurableSet_Iio]
  have htop :
      Tendsto (β := ProbabilityMeasure ℝ)
        (fun s : Ioi (0 : ℝ) ↦ ⟨expMeasure s.1, isProbabilityMeasure_expMeasure s.2⟩)
        (comap Subtype.val atTop)
        (𝓝 ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩) := by
    refine ProbabilityMeasure.tendsto_of_tendsto_laplace
      (Eventually.of_forall fun s ↦ expMeasure_Iio_zero s.1) hdirac_nonneg fun θ hθ ↦ ?_
    have hval : Tendsto (fun s : Ioi (0 : ℝ) ↦ s.1) (comap Subtype.val atTop) atTop :=
      tendsto_comap
    have hinv : Tendsto (fun s : Ioi (0 : ℝ) ↦ θ / (s.1 + θ)) (comap Subtype.val atTop) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (hval.atTop_add tendsto_const_nhds)
    have hsub : Tendsto (fun s : Ioi (0 : ℝ) ↦ 1 - θ / (s.1 + θ))
        (comap Subtype.val atTop) (𝓝 1) := by
      simpa using tendsto_const_nhds.sub hinv
    have hdiv : Tendsto (fun s : Ioi (0 : ℝ) ↦ s.1 / (s.1 + θ))
        (comap Subtype.val atTop) (𝓝 1) := by
      refine hsub.congr fun s ↦ ?_
      have hpos : (0 : ℝ) < s.1 + θ := add_pos s.2 hθ
      field_simp [hpos.ne']
      ring
    simp only [ProbabilityMeasure.coe_mk]
    have hdirac_int : ∫ x, Real.exp (-θ * x) ∂(Measure.dirac (0 : ℝ)) = 1 := by simp
    rw [hdirac_int]
    refine hdiv.congr' (Eventually.of_forall fun s ↦ ?_)
    exact (integral_exp_neg_mul_expMeasure s.2 ((neg_lt_zero.mpr s.2).trans hθ)).symm
  have hsub : Tendsto (fun i ↦ (⟨r i, hr_pos i⟩ : Ioi (0 : ℝ))) l (comap Subtype.val atTop) :=
    tendsto_comap_iff.mpr hr
  have hcomp := htop.comp hsub
  exact hcomp

section Witnesses

/-- **Positive witness**: `expMeasure (1 + 1 / (n + 1))` converges weakly to `expMeasure 1` via
the Laplace-transform continuity theorem. -/
theorem tendsto_expMeasure_one_add_inv :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        ⟨expMeasure (1 + 1 / (n + 1 : ℝ)),
          isProbabilityMeasure_expMeasure (by positivity)⟩)
      atTop
      (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  have hr_tend : Tendsto (fun n : ℕ ↦ 1 + 1 / (n + 1 : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hr_tend
  exact tendsto_expMeasure (fun n ↦ by positivity) one_pos hr_tend

/-- **Positive boundary witness**: `expMeasure (n + 1)` converges weakly to `Measure.dirac 0`
as `n → ∞` via the Laplace-transform continuity theorem. -/
theorem tendsto_expMeasure_nat_succ_dirac_zero :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n : ℕ ↦
        ⟨expMeasure (n + 1 : ℝ),
          isProbabilityMeasure_expMeasure (by positivity)⟩)
      atTop
      (𝓝 ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩) :=
  tendsto_expMeasure_dirac_zero (fun n ↦ by positivity)
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- **Separation witness**: `Measure.dirac 0` and `expMeasure 1` are separated by their Laplace
transforms at `θ = 1` (`1 ≠ 1 / 2`), so the constant sequence at `Measure.dirac 0` does not
converge weakly to `expMeasure 1`. -/
theorem not_tendsto_diracProba_zero_expMeasure_one :
    ∫ x, Real.exp (-(1 : ℝ) * x) ∂(Measure.dirac (0 : ℝ)) = 1 ∧
      ∫ x, Real.exp (-(1 : ℝ) * x) ∂(expMeasure 1) = 1 / 2 ∧
      ¬ Tendsto (β := ProbabilityMeasure ℝ)
        (fun _ : ℕ ↦ ⟨Measure.dirac (0 : ℝ), Measure.dirac.isProbabilityMeasure⟩)
        atTop
        (𝓝 ⟨expMeasure 1, isProbabilityMeasure_expMeasure one_pos⟩) := by
  have hdirac : ∫ x, Real.exp (-(1 : ℝ) * x) ∂(Measure.dirac (0 : ℝ)) = 1 := by simp
  have hexp : ∫ x, Real.exp (-(1 : ℝ) * x) ∂(expMeasure 1) = 1 / 2 := by
    simpa [one_add_one_eq_two] using
      integral_exp_neg_mul_expMeasure one_pos (show -(1 : ℝ) < 1 by norm_num)
  refine ⟨hdirac, hexp, fun h ↦ ?_⟩
  have heq := tendsto_nhds_unique tendsto_const_nhds h
  have hmass := congrArg (fun ρ : ProbabilityMeasure ℝ ↦ (ρ : Measure ℝ) {0}) heq
  have hnull : (expMeasure 1) {0} = 0 := by
    let _ : NullSingletonClass (expMeasure 1) :=
      TauCeti.Probability.nullSingletonClass_expMeasure 1
    exact measure_singleton 0
  simp [hnull] at hmass

private lemma ae_pos_logNormalMomentPerturbation (ε : ℝ) :
    ∀ᵐ x ∂(TauCeti.Probability.logNormalMomentPerturbation ε), 0 < x := by
  rw [TauCeti.Probability.logNormalMomentPerturbation_eq_withDensity_logNormal, ae_iff]
  refine (withDensity_absolutelyContinuous _ _) ?_
  rw [← ae_iff]
  exact TauCeti.Probability.ae_pos_logNormalMeasure 0 1

/-- **Sharpness witness for nonnegativity (positive-integer Laplace form)**: without
nonnegativity (`μ (Iio 0) = 0`), two distinct probability measures `μ₁ ≠ μ₂` can have every
integer-order Laplace integrand `Real.exp (-n * x)` genuinely integrable with identical Laplace
transforms at every `n : ℕ`. Constructed from Heyde's log-normal moment perturbations pushed
forward by `x ↦ -Real.log x`. -/
theorem exists_ne_laplace_natCast_eq_of_not_nonneg :
    ∃ μ₁ μ₂ : ProbabilityMeasure ℝ,
      (μ₁ : Measure ℝ) (Iio 0) ≠ 0 ∧
      (μ₂ : Measure ℝ) (Iio 0) ≠ 0 ∧
      (∀ n : ℕ,
        Integrable (fun x ↦ Real.exp (-(n : ℝ) * x)) (μ₁ : Measure ℝ) ∧
        Integrable (fun x ↦ Real.exp (-(n : ℝ) * x)) (μ₂ : Measure ℝ) ∧
        ∫ x, Real.exp (-(n : ℝ) * x) ∂(μ₁ : Measure ℝ) =
          ∫ x, Real.exp (-(n : ℝ) * x) ∂(μ₂ : Measure ℝ)) ∧
      μ₁ ≠ μ₂ ∧
      ¬ Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
  let ρ₁ := TauCeti.Probability.logNormalMomentPerturbation 0
  let ρ₂ := TauCeti.Probability.logNormalMomentPerturbation (1 / 2)
  have h0_abs : |(0 : ℝ)| ≤ 1 := by norm_num
  have hhalf_abs : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure ρ₁ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation h0_abs
  let _ : IsProbabilityMeasure ρ₂ :=
    TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation hhalf_abs
  let g : ℝ → ℝ := fun x ↦ -Real.log x
  have hg_meas : Measurable g := Real.measurable_log.neg
  let μ₁ : ProbabilityMeasure ℝ := ⟨ρ₁.map g, inferInstance⟩
  let μ₂ : ProbabilityMeasure ℝ := ⟨ρ₂.map g, inferInstance⟩
  have hback {ε : ℝ} (hε : |ε| ≤ 1) :
      ((TauCeti.Probability.logNormalMomentPerturbation ε).map g).map
          (fun y : ℝ ↦ Real.exp (-y)) =
        TauCeti.Probability.logNormalMomentPerturbation ε := by
    let _ : IsProbabilityMeasure (TauCeti.Probability.logNormalMomentPerturbation ε) :=
      TauCeti.Probability.isProbabilityMeasure_logNormalMomentPerturbation hε
    rw [Measure.map_map (by fun_prop) hg_meas]
    have hid : ((fun y : ℝ ↦ Real.exp (-y)) ∘ g) =ᵐ[
        TauCeti.Probability.logNormalMomentPerturbation ε] id := by
      filter_upwards [ae_pos_logNormalMomentPerturbation ε] with x hx
      simp [g, Real.exp_log hx]
    rw [Measure.map_congr hid, Measure.map_id]
  have hne_meas : (μ₁ : Measure ℝ) ≠ (μ₂ : Measure ℝ) := by
    intro heq
    have hinj := TauCeti.Probability.injOn_logNormalMomentPerturbation
      (by norm_num : (0 : ℝ) ∈ Icc (-1) 1) (by norm_num : (1 / 2 : ℝ) ∈ Icc (-1) 1)
    have hmap_eq : ρ₁ = ρ₂ := by
      have h1 := hback h0_abs
      have h2 := hback hhalf_abs
      change (μ₁ : Measure ℝ).map (fun y ↦ Real.exp (-y)) = ρ₁ at h1
      change (μ₂ : Measure ℝ).map (fun y ↦ Real.exp (-y)) = ρ₂ at h2
      rw [← h1, ← h2, heq]
    have h0eq := hinj hmap_eq
    norm_num at h0eq
  have hne : μ₁ ≠ μ₂ := fun h ↦ hne_meas (congrArg Subtype.val h)
  have hlap (n : ℕ) :
      Integrable (fun x ↦ Real.exp (-(n : ℝ) * x)) (μ₁ : Measure ℝ) ∧
      Integrable (fun x ↦ Real.exp (-(n : ℝ) * x)) (μ₂ : Measure ℝ) ∧
      ∫ x, Real.exp (-(n : ℝ) * x) ∂(μ₁ : Measure ℝ) =
        ∫ x, Real.exp (-(n : ℝ) * x) ∂(μ₂ : Measure ℝ) := by
    have hint_map {ε : ℝ} (hε : |ε| ≤ 1) :
        Integrable (fun y ↦ Real.exp (-(n : ℝ) * y))
          ((TauCeti.Probability.logNormalMomentPerturbation ε).map g) ∧
        ∫ y, Real.exp (-(n : ℝ) * y)
            ∂((TauCeti.Probability.logNormalMomentPerturbation ε).map g) =
          Real.exp ((n : ℝ) ^ 2 / 2) := by
      have hae : (fun x ↦ Real.exp (-(n : ℝ) * g x)) =ᵐ[
          TauCeti.Probability.logNormalMomentPerturbation ε] fun x : ℝ ↦ x ^ n := by
        filter_upwards [ae_pos_logNormalMomentPerturbation ε] with x hx
        dsimp only [g]
        rw [neg_mul_neg, Real.exp_nat_mul, Real.exp_log hx]
      have hint_g : Integrable (fun x ↦ Real.exp (-(n : ℝ) * g x))
          (TauCeti.Probability.logNormalMomentPerturbation ε) :=
        (TauCeti.Probability.integrable_pow_logNormalMomentPerturbation hε n).congr hae.symm
      refine ⟨(integrable_map_measure (by fun_prop) hg_meas.aemeasurable).2 hint_g, ?_⟩
      rw [integral_map hg_meas.aemeasurable (by fun_prop), integral_congr_ae hae]
      exact TauCeti.Probability.integral_pow_logNormalMomentPerturbation hε n
    obtain ⟨hi1, he1⟩ := hint_map h0_abs
    obtain ⟨hi2, he2⟩ := hint_map hhalf_abs
    exact ⟨hi1, hi2, he1.trans he2.symm⟩
  have hIio_pos : ∀ {ε : ℝ}, |ε| ≤ 1 / 2 →
      ((TauCeti.Probability.logNormalMomentPerturbation ε).map g) (Iio 0) ≠ 0 := by
    intro ε hε
    rw [Measure.map_apply hg_meas measurableSet_Iio,
      TauCeti.Probability.logNormalMomentPerturbation_eq_withDensity_logNormal]
    have hsub : Ioi (1 : ℝ) ⊆ g ⁻¹' Iio 0 := fun x hx ↦ by
      simp only [mem_preimage, mem_Iio, g, neg_lt_zero]
      exact Real.log_pos hx
    intro hzero
    have hwd : ((TauCeti.Probability.logNormalMeasure 0 1).withDensity fun x ↦
        ENNReal.ofReal (1 + ε * Real.sin (2 * Real.pi * Real.log x))) (Ioi 1) = 0 :=
      measure_mono_null hsub hzero
    have hhalf_le : ∀ x ∈ Ioi (1 : ℝ),
        (1 / 2 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ε * Real.sin (2 * Real.pi * Real.log x)) := by
      intro x _
      have hsin : |ε * Real.sin (2 * Real.pi * Real.log x)| ≤ 1 / 2 := by
        rw [abs_mul]
        calc |ε| * |Real.sin (2 * Real.pi * Real.log x)|
          _ ≤ (1 / 2) * 1 :=
              mul_le_mul hε (Real.abs_sin_le_one _) (abs_nonneg _) (by norm_num)
          _ = 1 / 2 := mul_one _
      have h12 : (1 / 2 : ℝ) ≤ 1 + ε * Real.sin (2 * Real.pi * Real.log x) := by
        linarith [neg_abs_le (ε * Real.sin (2 * Real.pi * Real.log x))]
      have hof : ENNReal.ofReal (1 / 2 : ℝ) ≤
          ENNReal.ofReal (1 + ε * Real.sin (2 * Real.pi * Real.log x)) :=
        ENNReal.ofReal_le_ofReal h12
      simpa [ENNReal.ofReal_div_of_pos] using hof
    have hlhs : (1 / 2 : ℝ≥0∞) * TauCeti.Probability.logNormalMeasure 0 1 (Ioi 1) ≤ 0 := by
      calc (1 / 2 : ℝ≥0∞) * TauCeti.Probability.logNormalMeasure 0 1 (Ioi 1)
        _ = ∫⁻ _ in Ioi (1 : ℝ), (1 / 2 : ℝ≥0∞) ∂(TauCeti.Probability.logNormalMeasure 0 1) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ x in Ioi (1 : ℝ), ENNReal.ofReal (1 + ε * Real.sin (2 * Real.pi * Real.log x))
              ∂(TauCeti.Probability.logNormalMeasure 0 1) :=
            setLIntegral_mono' measurableSet_Ioi hhalf_le
        _ = ((TauCeti.Probability.logNormalMeasure 0 1).withDensity fun x ↦
              ENNReal.ofReal (1 + ε * Real.sin (2 * Real.pi * Real.log x))) (Ioi 1) := by
            rw [withDensity_apply _ measurableSet_Ioi]
        _ = 0 := hwd
    have hln_pos : (0 : ℝ≥0∞) < TauCeti.Probability.logNormalMeasure 0 1 (Ioi 1) := by
      have h2_mem : (2 : ℝ) ∈ (TauCeti.Probability.logNormalMeasure 0 1).support := by
        rw [TauCeti.Probability.support_logNormalMeasure 0 one_ne_zero]
        norm_num
      exact (Measure.mem_support_iff_forall 2).1 h2_mem (Ioi 1) (Ioi_mem_nhds (by norm_num))
    have hprod_pos :
        (0 : ℝ≥0∞) < (1 / 2 : ℝ≥0∞) * TauCeti.Probability.logNormalMeasure 0 1 (Ioi 1) :=
      ENNReal.mul_pos (by norm_num) hln_pos.ne'
    exact (hprod_pos.trans_le hlhs).false
  refine ⟨μ₁, μ₂, hIio_pos (by norm_num), hIio_pos (by norm_num), hlap, hne, fun ht ↦ ?_⟩
  exact hne (tendsto_nhds_unique tendsto_const_nhds ht)

/-- **Sharpness witness for nonnegativity (arbitrary positive real parameter form)**: without
nonnegativity (`μ (Iio 0) = 0`) and integrability, two distinct probability measures `μ₁ ≠ μ₂`
supported on `(-∞, 0)` can share `∫ x, Real.exp (-θ * x) ∂μ₁ = ∫ x, Real.exp (-θ * x) ∂μ₂` for
every `θ > 0` (since both integrands are non-integrable), while `μ₁` does not converge weakly to
`μ₂`. -/
theorem exists_ne_integral_exp_neg_mul_eq_of_not_nonneg :
    ∃ μ₁ μ₂ : ProbabilityMeasure ℝ,
      (μ₁ : Measure ℝ) (Iio 0) ≠ 0 ∧
      (μ₂ : Measure ℝ) (Iio 0) ≠ 0 ∧
      (∀ θ : ℝ, 0 < θ →
        Tendsto (fun _ : ℕ ↦ ∫ x, Real.exp (-θ * x) ∂(μ₁ : Measure ℝ)) atTop
          (𝓝 (∫ x, Real.exp (-θ * x) ∂(μ₂ : Measure ℝ)))) ∧
      μ₁ ≠ μ₂ ∧
      ¬ Tendsto (fun _ : ℕ ↦ μ₁) atTop (𝓝 μ₂) := by
  let g : ℝ → ℝ := fun x ↦ -(x ^ 2)
  have hg_meas : Measurable g := by fun_prop
  let _ : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  let _ : IsProbabilityMeasure (expMeasure 2) := isProbabilityMeasure_expMeasure two_pos
  let μ₁ : ProbabilityMeasure ℝ := ⟨(expMeasure 1).map g, inferInstance⟩
  let μ₂ : ProbabilityMeasure ℝ := ⟨(expMeasure 2).map g, inferInstance⟩
  have h_not_int {r θ : ℝ} (hr : 0 < r) (hθ : 0 < θ) :
      ¬ Integrable (fun y ↦ Real.exp (-θ * y)) ((expMeasure r).map g) := by
    rw [integrable_map_measure (by fun_prop) hg_meas.aemeasurable]
    intro hint
    have hnot : ¬ Integrable (fun x : ℝ ↦ Real.exp (r * x)) (expMeasure r) := by
      rw [TauCeti.Probability.integrable_exp_mul_expMeasure_iff hr]
      exact lt_irrefl r
    apply hnot
    refine (hint.const_mul (Real.exp (r ^ 2 / (4 * θ)))).mono' (by fun_prop)
      (ae_of_all _ fun x ↦ ?_)
    have hsq : r * x ≤ r ^ 2 / (4 * θ) + θ * x ^ 2 := by
      have hquad : 0 ≤ (2 * θ * x - r) ^ 2 / (4 * θ) := by positivity
      linarith [show (2 * θ * x - r) ^ 2 / (4 * θ) =
        r ^ 2 / (4 * θ) + θ * x ^ 2 - r * x by field_simp [hθ.ne']; ring]
    simp only [Function.comp_apply]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    calc Real.exp (r * x)
      _ ≤ Real.exp (r ^ 2 / (4 * θ) + θ * x ^ 2) := Real.exp_le_exp.mpr hsq
      _ = Real.exp (r ^ 2 / (4 * θ)) * Real.exp (-θ * g x) := by
          rw [Real.exp_add]
          congr 2
          simp [g]
  have hIio_val {r : ℝ} (hr : 0 < r) :
      ((expMeasure r).map g) (Iio (-1)) = ENNReal.ofReal (Real.exp (-r)) := by
    let _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
    rw [Measure.map_apply hg_meas measurableSet_Iio]
    have hae : g ⁻¹' Iio (-1) =ᵐ[expMeasure r] Ioi (1 : ℝ) := by
      filter_upwards [TauCeti.Probability.ae_pos_expMeasure r] with x hx
      simp only [mem_preimage, mem_Iio, mem_Ioi, g, neg_lt_neg_iff]
      constructor <;> intro h <;> nlinarith
    rw [measure_congr hae, TauCeti.Probability.measure_Ioi_expMeasure hr 1,
      ite_eq_left zero_le_one, mul_one]
  have hIio_zero_ne {r : ℝ} (hr : 0 < r) : ((expMeasure r).map g) (Iio 0) ≠ 0 := by
    intro h0
    have hpos : (0 : ℝ≥0∞) < ((expMeasure r).map g) (Iio (-1)) := by
      rw [hIio_val hr]
      exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
    exact hpos.not_ge (le_of_le_of_eq (measure_mono (Iio_subset_Iio (by norm_num))) h0)
  have hne : μ₁ ≠ μ₂ := by
    intro heq
    have hval := congrArg (fun ρ : ProbabilityMeasure ℝ ↦ (ρ : Measure ℝ) (Iio (-1))) heq
    simp only [μ₁, μ₂, ProbabilityMeasure.coe_mk] at hval
    rw [hIio_val one_pos, hIio_val two_pos] at hval
    have hinj := (ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hval
    have hexp := Real.exp_injective hinj
    linarith
  refine ⟨μ₁, μ₂, hIio_zero_ne one_pos, hIio_zero_ne two_pos, fun θ hθ ↦ ?_, hne, fun ht ↦ ?_⟩
  · have h1 : ∫ x, Real.exp (-θ * x) ∂(μ₁ : Measure ℝ) = 0 :=
      integral_undef (h_not_int one_pos hθ)
    have h2 : ∫ x, Real.exp (-θ * x) ∂(μ₂ : Measure ℝ) = 0 :=
      integral_undef (h_not_int two_pos hθ)
    rw [h1, h2]
    exact tendsto_const_nhds
  · exact hne (tendsto_nhds_unique tendsto_const_nhds ht)

end Witnesses

end ProbabilityTheory
