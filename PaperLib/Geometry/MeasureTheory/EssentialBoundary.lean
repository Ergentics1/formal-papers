module

public import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Basic
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Basic
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

import PaperLib.Geometry.MeasureTheory.ApproximateTangent.Uniqueness
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.Rectifiability
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
import TauCeti.Analysis.BoundedVariation.Ball
import TauCeti.Analysis.BoundedVariation.LowerDensityEstimates
import TauCeti.Analysis.BoundedVariation.RelativeIsoperimetric
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Approximate Tangent Hyperplanes, Federer's Essential-Boundary Theorem, and Euclidean Balls

This module completes De Giorgi's structure theorem with strict countable `(n - 1)`-rectifiability
and the approximate tangent hyperplane of `TauCeti.reducedBoundary`, proves Federer's
essential-boundary theorem in dimensions `n ≥ 2`, and computes the exact reduced boundary and
measure-theoretic outer unit normal of open and closed Euclidean balls:

1. **Strict countable `(n - 1)`-rectifiability and approximate tangent `(n - 1)`-plane
   (`TauCeti.isCountableLipschitzImage_reducedBoundary`,
   `TauCeti.isApproximateTangentPlaneAt_reducedBoundary`,
   `TauCeti.ae_approxTangentPlane_reducedBoundary`,
   `TauCeti.approxTangentPlane_reducedBoundary_of_finrank_le_two`)**:
   `TauCeti.reducedBoundary μ Ω s` is strictly countably `(n - 1)`-rectifiable for every additive
   Haar measure `μ`, and whenever `1 ≤ Module.finrank ℝ E`,
   `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ`
   is an approximate tangent `(n - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at *every*
   `x ∈ TauCeti.reducedBoundary volume Ω s` and is the unique approximate tangent `(n - 1)`-plane at
   `μHE[n - 1]`-almost every point (and at every point when `Module.finrank ℝ E ≤ 2`).
2. **Federer's essential-boundary theorem (`2 ≤ Module.finrank ℝ E`)**: containment
   `TauCeti.reducedBoundary μ Ω s ⊆ TauCeti.essentialBoundary μ s ∩ Ω`, vanishing
   `μHE[Module.finrank ℝ E - 1]`-measure of `(∂ᵉs ∩ Ω) \ ∂*(s; Ω)`, countable `(n - 1)`-
   rectifiability of `∂ᵉs ∩ Ω`, and `P(s; Ω) = μHE[n - 1](∂ᵉs ∩ Ω)`.
3. **Euclidean balls (`1 ≤ Module.finrank ℝ E`, `0 < R`)**:
   `TauCeti.essentialInterior volume (Metric.ball c R) = Metric.ball c R`,
   `∂*(B(c, R); E) = ∂*(B̄(c, R); E) = ∂B(c, R)`, and `ν_{B(c, R)}(x) = R⁻¹ • (x - c)` at every
   `x ∈ sphere c R`.

## Main declarations

- `TauCeti.isCountableLipschitzImage_reducedBoundary`,
  `TauCeti.isApproximateTangentPlaneAt_reducedBoundary`,
  `TauCeti.ae_approxTangentPlane_reducedBoundary`,
  `TauCeti.approxTangentPlane_reducedBoundary_of_finrank_le_two`
- `TauCeti.reducedBoundary_subset_essentialBoundary_inter`,
  `PaperLib.Geometry.MeasureTheory.HasLocallyFinitePerimeterOn` theorems:
  `euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary`,
  `essentialBoundary_inter_ae_eq_reducedBoundary`,
  `countablyRectifiable_essentialBoundary_inter`,
  `perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter`
- `PaperLib.Geometry.MeasureTheory.essentialInterior_ball`, `TauCeti.reducedBoundary_ball`,
  `TauCeti.reducedBoundary_closedBall`, `TauCeti.outerNormal_ball_eq_of_mem_sphere`

## References

- H. Federer, *Geometric Measure Theory*, Classics in Mathematics, Springer-Verlag, Berlin, 1996,
  doi:10.1007/978-3-642-62010-2.
- F. Maggi, *Sets of Finite Perimeter and Geometric Variational Problems*, Cambridge Studies in
  Advanced Mathematics **135**, Cambridge University Press, 2012,
  doi:10.1017/CBO9781139108133.
- L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised Edition,
  Chapman and Hall/CRC, Boca Raton, FL, 2015, doi:10.1201/b18333.
-/

@[expose] public section

open Set Filter Metric Module MeasureTheory TopologicalSpace TestFunction
open scoped ENNReal NNReal Topology RealInnerProductSpace Distributions

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 1. Approximate Tangent Hyperplane of the Reduced Boundary -/

section ApproximateTangentPlane

private lemma infDist_orthogonal_span_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {ν : E} (hν : ‖ν‖ = 1) (w : E) :
    infDist w ((ℝ ∙ ν)ᗮ : Set E) = |⟪w, ν⟫| := by
  have hp : w - ⟪w, ν⟫ • ν ∈ (ℝ ∙ ν)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
      real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
    ring
  refine le_antisymm ((infDist_le_dist_of_mem hp).trans_eq <| by
      rw [dist_self_sub_right, norm_smul, Real.norm_eq_abs, hν, mul_one]) <|
    (le_infDist ⟨0, Submodule.zero_mem _⟩).mpr fun p hp' ↦ ?_
  calc |⟪w, ν⟫| = |⟪w - p, ν⟫| := by
        rw [inner_sub_left, Submodule.mem_orthogonal_singleton_iff_inner_left.mp hp', sub_zero]
    _ ≤ ‖w - p‖ * ‖ν‖ := abs_real_inner_le_norm _ _
    _ = dist w p := by rw [hν, mul_one, dist_eq_norm]

private lemma euclidean_closedBall_scale_div {α : Type*} [MeasurableSpace α] (k : ℕ)
    {μ : Measure α} {S : ℝ → Set α} {δ r : ℝ}
    (hδ0 : 0 < δ) (hr_pos : 0 < r) :
    ENNReal.ofReal (δ ^ k) *
        (μ (S (δ * r)) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r))) =
      μ (S (δ * r)) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := by
  let ωk : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hvol_r : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
      ENNReal.ofReal (r ^ k) * ωk := by
    rw [Measure.addHaar_closedBall volume _ hr_pos.le, finrank_euclideanSpace_fin]
  have hvol_δr : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r)) =
      ENNReal.ofReal (δ ^ k) * volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := by
    rw [Measure.addHaar_closedBall volume _ (mul_pos hδ0 hr_pos).le, finrank_euclideanSpace_fin,
      hvol_r, mul_pow, ENNReal.ofReal_mul (pow_nonneg hδ0.le k), mul_assoc]
  have hδk0 : ENNReal.ofReal (δ ^ k) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hδ0 k)).ne'
  set d := ENNReal.ofReal (δ ^ k)
  set vc := volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
  calc d * (μ (S (δ * r)) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r)))
      = d * (μ (S (δ * r)) * (d⁻¹ * vc⁻¹)) := by
        rw [hvol_δr, div_eq_mul_inv, ENNReal.mul_inv (Or.inl hδk0) (Or.inl ENNReal.ofReal_ne_top)]
    _ = μ (S (δ * r)) * (d * d⁻¹) * vc⁻¹ := by ring
    _ = μ (S (δ * r)) / vc := by
        rw [ENNReal.mul_inv_cancel hδk0 ENNReal.ofReal_ne_top, mul_one, ← div_eq_mul_inv]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma isApproximateTangentPlaneAt_of_finrank_eq_one (h1 : finrank ℝ E = 1)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hk0 : finrank ℝ E - 1 = 0 := by omega
  set R := reducedBoundary volume Ω s
  set ν := outerNormal volume Ω s x
  have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (by rw [norm_outerNormal hx]; exact one_ne_zero)
  have : Fact (finrank ℝ E = 0 + 1) := ⟨h1⟩
  have hdim0 : finrank ℝ (ℝ ∙ ν)ᗮ = 0 := Submodule.finrank_orthogonal_span_singleton hν0
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  have hfin_r0 : ((R ∩ closedBall x r₀) \ {x}).Finite := by
    have hlt := euclideanHausdorffMeasure_reducedBoundary_inter_lt_top s
      (isCompact_closedBall x r₀) hr₀Ω
    rw [hk0, Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      Measure.count_apply_lt_top] at hlt
    exact hlt.sdiff
  have hev_iso : ∀ᶠ r in 𝓝[>] (0 : ℝ), R ∩ closedBall x r = {x} := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (eventually_closedBall_subset (hfin_r0.isClosed.isOpen_compl.mem_nhds fun h ↦ h.2 rfl)),
      Ioo_mem_nhdsGT hr₀] with r hr_miss hr_lt
    ext z; simp only [mem_inter_iff, mem_singleton_iff]
    refine ⟨fun ⟨hzR, hzcb⟩ ↦ of_not_not fun hzx ↦
      hr_miss hzcb ⟨⟨hzR, closedBall_subset_closedBall hr_lt.2.le hzcb⟩, hzx⟩,
      fun hzx ↦ ⟨hzx ▸ hx, hzx ▸ mem_closedBall_self hr_lt.1.le⟩⟩
  rw [hk0, MeasureTheory.isApproximateTangentPlaneAt_iff]
  have hvol0 {r : ℝ} (hr : 0 < r) :
      volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r) = 1 := by
    rw [← EuclideanSpace.euclideanHausdorffMeasure_eq_volume 0,
      Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
      show closedBall (0 : EuclideanSpace ℝ (Fin 0)) r = {0} by
        ext y; simp [Subsingleton.elim y 0, hr.le],
      Measure.count_singleton]
  refine ⟨hdim0, ?_, fun ε _ ↦ ?_⟩
  · have ht1 : Tendsto (fun r ↦ μHE[0] (R ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin 0)) r)) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev_iso, self_mem_nhdsWithin] with r hr_eq (hr : 0 < r)
      rw [hr_eq, Measure.euclideanHausdorffMeasure_zero, hausdorffMeasure_zero_eq_count,
        Measure.count_singleton, hvol0 hr, div_one]
    rw [ht1.limsup_eq]; exact zero_lt_one
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev_iso] with r hr_eq
    have hempty : {z ∈ R ∩ closedBall x r |
        ε * dist z x < infDist (z - x) ((ℝ ∙ ν)ᗮ : Set E)} = ∅ := by
      rw [hr_eq]; ext z
      simp only [mem_ofPred_eq, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and, not_lt]
      rintro rfl
      rw [dist_self, mul_zero, sub_self, infDist_orthogonal_span_singleton (norm_outerNormal hx),
        inner_zero_left, abs_zero]
    rw [hempty, measure_empty, ENNReal.zero_div]

private lemma limsup_exteriorCone_div_le_ofReal_pow (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s)
    {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) :
    limsup (fun r ↦ μHE[finrank ℝ E - 1]
        {z ∈ reducedBoundary volume Ω s ∩ closedBall x r |
          ε * dist z x < infDist (z - x) ((ℝ ∙ outerNormal volume Ω s x)ᗮ : Set E)} /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) ≤
      ENNReal.ofReal (δ ^ (finrank ℝ E - 1)) := by
  have := Ω.isOpen.locallyCompactSpace
  set lam := variationMeasure volume Ω (s.indicator 1); set ν := outerNormal volume Ω s x
  set k := finrank ℝ E - 1; set R := reducedBoundary volume Ω s
  have h1 : 1 ≤ finrank ℝ E := by omega
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  have hν1 : ‖ν‖ = 1 := norm_outerNormal hx
  have hμR {A : Set E} (hAm : MeasurableSet A) :
      μHE[k] (R ∩ A) = lam (((↑) : Ω → E) ⁻¹' A) := by
    have hm := congrArg (fun ρ : Measure E ↦ ρ A)
      (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
    simpa only [Measure.map_apply measurable_subtype_coe hAm, Measure.restrict_apply hAm,
      inter_comm] using hm.symm
  have hdens_H : Tendsto (fun r ↦ μHE[k] (R ∩ closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) :=
    (tendsto_variationMeasure_closedBall_div_volume h1 hx).congr fun _ ↦ by
      rw [hμR isClosed_closedBall.measurableSet]
  let ωk : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hωktop : ωk ≠ ∞ := measure_ball_lt_top.ne
  have hωk_pos : 0 < ωk.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' hωktop
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := nhds_basis_closedBall.mem_iff.mp
    (Ω.isOpen.mem_nhds (reducedBoundary_subset hx))
  let C_set (r : ℝ) : Set E :=
    {z ∈ R ∩ closedBall x r | ε * dist z x < infDist (z - x) ((ℝ ∙ ν)ᗮ : Set E)}
  let K_ann : Set E := {w | δ ≤ ‖w‖} ∩ ({w | ‖w‖ ≤ 1} ∩ {w | ε * δ ≤ |⟪w, ν⟫|})
  have hK_closed : IsClosed K_ann :=
    (isClosed_le continuous_const continuous_norm).inter <|
      (isClosed_le continuous_norm continuous_const).inter <|
        isClosed_le continuous_const
          (continuous_abs.comp (continuous_id.inner continuous_const))
  have hK_comp : IsCompact K_ann :=
    (isCompact_closedBall (0 : E) 1).of_isClosed_subset hK_closed
      fun _ hw ↦ mem_closedBall_zero_iff.mpr hw.2.1
  let W_open : Set E := ball 0 2 ∩ {w : E | ⟪w, ν⟫ ≠ 0}
  have hW_open : IsOpen W_open :=
    isOpen_ball.inter (isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const)
  have hKW : K_ann ⊆ W_open := fun _ hw ↦
    ⟨mem_ball_zero_iff.mpr (hw.2.1.trans_lt one_lt_two),
      fun h0 ↦ not_le_of_gt (mul_pos hε hδ0) (by simpa [h0] using hw.2.2)⟩
  obtain ⟨ψ, hψ01, hψ1, hψ_supp⟩ := exists_cutoff_tsupport_subset (n := (⊤ : ℕ∞))
    (Ω := (⊤ : Opens E)) hK_comp hW_open hKW (subset_univ _)
  have hψ_P0 : (∫ w in {w : E | ⟪w, ν⟫ = 0}, ψ w ∂μHE[k]) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun _ hw ↦
      image_eq_zero_of_notMem_tsupport fun hmem ↦ (hψ_supp hmem).2 hw
  have hann_lim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal
      (((r / r ^ finrank ℝ E) * ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) / ωk.toReal))
      (𝓝[>] 0) (𝓝 0) := by
    have ht := (tendsto_blowup_integral_variationMeasure hn hx ψ).div_const ωk.toReal
    rw [hψ_P0, zero_div] at ht; simpa using ENNReal.tendsto_ofReal ht
  have hδr_tends : Tendsto (fun r : ℝ ↦ δ * r) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨((continuous_const.mul continuous_id).tendsto' 0 0
      (mul_zero δ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun r (hr : 0 < r) ↦ mul_pos hδ0 hr⟩
  have hsmall_lim : Tendsto (fun r : ℝ ↦ ENNReal.ofReal (δ ^ k) *
      (μHE[k] (R ∩ closedBall x (δ * r)) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r)))) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (δ ^ k))) := by
    simpa using ENNReal.Tendsto.const_mul (hdens_H.comp hδr_tends)
      (Or.inr ENNReal.ofReal_ne_top)
  have hsum_lim : Tendsto (fun r : ℝ ↦
      ENNReal.ofReal (δ ^ k) * (μHE[k] (R ∩ closedBall x (δ * r)) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r))) +
      ENNReal.ofReal (((r / r ^ finrank ℝ E) *
        ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) / ωk.toReal))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (δ ^ k))) := by
    simpa using hsmall_lim.add hann_lim
  rw [← hsum_lim.limsup_eq]
  refine limsup_le_limsup ?_
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr₀)] with r hr_mem
  have hr_pos : 0 < r := hr_mem.1
  have h2r_Ω : closedBall x (2 * r) ⊆ Ω :=
    (closedBall_subset_closedBall (by linarith [hr_mem.2])).trans hr₀Ω
  let A_r : Set E :=
    {z | δ * r ≤ dist z x} ∩ ({z | dist z x ≤ r} ∩ {z | ε * (δ * r) ≤ |⟪z - x, ν⟫|})
  have hA_meas : MeasurableSet A_r :=
    (isClosed_le continuous_const (continuous_id.dist continuous_const)).measurableSet.inter <|
      ((isClosed_le (continuous_id.dist continuous_const)
        continuous_const).measurableSet).inter <|
        (isClosed_le continuous_const (continuous_abs.comp
          ((continuous_id.sub continuous_const).inner continuous_const))).measurableSet
  have hC_sub : C_set r ⊆ (R ∩ closedBall x (δ * r)) ∪ (R ∩ A_r) := by
    intro z ⟨⟨hzR, hzcb⟩, hzcone⟩
    rw [infDist_orthogonal_span_singleton hν1] at hzcone
    rcases le_or_gt (dist z x) (δ * r) with hle | hgt
    · exact Or.inl ⟨hzR, hle⟩
    · exact Or.inr ⟨hzR, hgt.le, hzcb, (mul_le_mul_of_nonneg_left hgt.le hε.le).trans hzcone.le⟩
  have hAr_le : μHE[k] (R ∩ A_r) ≤ ENNReal.ofReal (∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) := by
    rw [hμR hA_meas]
    set S2 := ((↑) : Ω → E) ⁻¹' closedBall x (2 * r)
    have hS2_comp : IsCompact S2 :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_closedBall x (2 * r))
        (by rwa [Subtype.range_coe])
    have hS2_fin : lam S2 ≠ ∞ := hS2_comp.measure_lt_top.ne
    have hpreA_fin : lam (((↑) : Ω → E) ⁻¹' A_r) ≠ ∞ :=
      ne_top_of_le_ne_top hS2_fin (measure_mono (preimage_mono fun _ hz ↦
        mem_closedBall.mpr (hz.2.1.trans (by linarith))))
    have hint_ψ : Integrable (fun y : Ω ↦ ψ (r⁻¹ • ((y : E) - x))) lam := by
      refine (integrableOn_iff_integrable_of_support_subset (s := S2) ?_).mp ?_
      · intro y hy; by_contra hyS
        refine hy (image_eq_zero_of_notMem_tsupport fun hmem ↦ hyS ?_)
        have hlt := mem_ball_zero_iff.mp (hψ_supp hmem).1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
          inv_mul_lt_iff₀ hr_pos] at hlt
        rw [mem_preimage, mem_closedBall, dist_eq_norm]; linarith
      · obtain ⟨M, hM⟩ := ψ.hasCompactSupport.exists_bound_of_continuous ψ.continuous
        exact Measure.integrableOn_of_bounded hS2_fin
          (ψ.continuous.comp (continuous_const.smul
            (continuous_subtype_val.sub continuous_const))).aestronglyMeasurable
          (M := M) (Eventually.of_forall fun _ ↦ hM _)
    rw [← ofReal_measureReal hpreA_fin,
      ← integral_indicator_one (hA_meas.preimage measurable_subtype_coe)]
    refine ENNReal.ofReal_le_ofReal (integral_mono
      ((integrable_indicator_iff (hA_meas.preimage measurable_subtype_coe)).mpr
        (integrableOn_const hpreA_fin)) hint_ψ fun y ↦ ?_)
    by_cases hy : y ∈ ((↑) : Ω → E) ⁻¹' A_r
    · rw [indicator_of_mem hy, Pi.one_apply]
      obtain ⟨h1', h2', h3'⟩ := hy
      rw [mem_ofPred_eq, dist_eq_norm] at h1' h2'; rw [mem_ofPred_eq] at h3'
      have hwK : r⁻¹ • ((y : E) - x) ∈ K_ann :=
        ⟨by rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
              le_inv_mul_iff₀ hr_pos, mul_comm]; exact h1',
         by rw [mem_ofPred_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
              inv_mul_le_iff₀ hr_pos, mul_one]; exact h2',
         by rw [mem_ofPred_eq, real_inner_smul_left, abs_mul, abs_of_pos (inv_pos.mpr hr_pos),
              le_inv_mul_iff₀ hr_pos]; linarith⟩
      rw [hψ1.self_of_nhdsSet _ hwK]
    · rw [indicator_of_notMem hy]; exact (hψ01 _).1
  have hvol_r : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
      ENNReal.ofReal (r ^ k) * ωk := by
    rw [Measure.addHaar_closedBall volume _ hr_pos.le, finrank_euclideanSpace_fin]
  have hscale1 := euclidean_closedBall_scale_div k (μ := μHE[k])
    (S := fun ρ ↦ R ∩ closedBall x ρ) hδ0 hr_pos
  have hn1 : finrank ℝ E = k + 1 := (Nat.sub_add_cancel h1).symm
  have hr_eq : r / r ^ finrank ℝ E = (r ^ k)⁻¹ := by rw [hn1, pow_succ]; field_simp
  have hscale2 : ENNReal.ofReal (∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
      ENNReal.ofReal (((r / r ^ finrank ℝ E) *
        ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) / ωk.toReal) := by
    rw [hvol_r, hr_eq, inv_mul_eq_div, div_div,
      ENNReal.ofReal_div_of_pos (mul_pos (pow_pos hr_pos k) hωk_pos),
      ENNReal.ofReal_mul (pow_nonneg hr_pos.le k), ENNReal.ofReal_toReal hωktop]
  calc μHE[k] (C_set r) / volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)
      ≤ (μHE[k] (R ∩ closedBall x (δ * r)) + μHE[k] (R ∩ A_r)) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := by
        gcongr; exact (measure_mono hC_sub).trans (measure_union_le _ _)
    _ = μHE[k] (R ∩ closedBall x (δ * r)) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) +
        μHE[k] (R ∩ A_r) /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) := ENNReal.add_div
    _ ≤ ENNReal.ofReal (δ ^ k) *
          (μHE[k] (R ∩ closedBall x (δ * r)) /
            volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) (δ * r))) +
        ENNReal.ofReal (((r / r ^ finrank ℝ E) *
          ∫ y : Ω, ψ (r⁻¹ • ((y : E) - x)) ∂lam) / ωk.toReal) := by
        rw [hscale1, ← hscale2]; gcongr

/-- **Approximate tangent `(n - 1)`-plane of the reduced boundary.** Whenever
`1 ≤ Module.finrank ℝ E`, at *every* point `x ∈ TauCeti.reducedBoundary volume Ω s`, the orthogonal
complement `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is an approximate tangent
`(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at `x`. -/
theorem isApproximateTangentPlaneAt_reducedBoundary (h1 : 1 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} {x : E} (hx : x ∈ reducedBoundary volume Ω s) :
    MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  rcases eq_or_lt_of_le h1 with h_eq1 | hn2
  · exact isApproximateTangentPlaneAt_of_finrank_eq_one h_eq1.symm hx
  · set ν := outerNormal volume Ω s x
    set k := finrank ℝ E - 1
    set R := reducedBoundary volume Ω s
    have hk_pos : 0 < k := by omega
    have hν0 : ν ≠ 0 := norm_ne_zero_iff.mp (norm_outerNormal hx ▸ one_ne_zero)
    have : Fact (finrank ℝ E = k + 1) := ⟨(Nat.sub_add_cancel h1).symm⟩
    rw [MeasureTheory.isApproximateTangentPlaneAt_iff]
    have hdens_H : Tendsto (fun r ↦ μHE[k] (R ∩ closedBall x r) /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 1) :=
      (tendsto_variationMeasure_closedBall_div_volume h1 hx).congr fun r ↦ by
        congr 1
        have hm := congrArg (fun ρ : Measure E ↦ ρ (closedBall x r))
          (map_variationMeasure_eq_restrict_reducedBoundary Ω s)
        simpa only [Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet,
          Measure.restrict_apply isClosed_closedBall.measurableSet, inter_comm] using hm
    refine ⟨Submodule.finrank_orthogonal_span_singleton (n := k) hν0, ?_, fun ε hε ↦ ?_⟩
    · rw [hdens_H.limsup_eq]; exact zero_lt_one
    have hlimsup0 : limsup (fun r ↦ μHE[k]
        {z ∈ R ∩ closedBall x r | ε * dist z x < infDist (z - x) ((ℝ ∙ ν)ᗮ : Set E)} /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) = 0 := by
      refine nonpos_iff_eq_zero.mp ?_
      have hseq_lim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((((m : ℝ) + 2)⁻¹) ^ k))
          atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have h0 : Tendsto (fun m : ℕ ↦ (((m : ℝ) + 2)⁻¹)) atTop (𝓝 0) := by
          have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            (tendsto_add_atTop_nat 1)
          simpa [Function.comp_def, add_assoc, one_add_one_eq_two, one_div] using ht
        simpa [zero_pow hk_pos.ne'] using h0.pow k
      exact ge_of_tendsto' hseq_lim fun (m : ℕ) ↦
        limsup_exteriorCone_div_le_ofReal_pow hn2 hx hε (inv_pos.mpr (by positivity))
    exact tendsto_of_le_liminf_of_limsup_le
      (le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun _ ↦ le_top)
        (Eventually.of_forall fun _ ↦ zero_le))
      hlimsup0.le

end ApproximateTangentPlane

/-! ### 2. Federer's Essential-Boundary Theorem -/

section FedererEssentialBoundary

private lemma tendsto_zero_or_one_of_tendsto_min {θ : ℝ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcont : ContinuousOn θ (Ioi 0))
    (hmin : Tendsto (fun r ↦ min (θ r) (1 - θ r)) (𝓝[>] 0) (𝓝 0)) :
    Tendsto θ (𝓝[>] 0) (𝓝 0) ∨ Tendsto θ (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ₁, hδ₁, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hmin.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 3)))
  let δ := min δ₁ r₀
  have hδ : 0 < δ := lt_min hδ₁ hr₀
  have hgap : ∀ r ∈ Ioo 0 δ, θ r < 1 / 3 ∨ 2 / 3 < θ r := fun r hr ↦ by
    have hm : min (θ r) (1 - θ r) < 1 / 3 := hsub ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    rcases min_cases (θ r) (1 - θ r) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (h ▸ hm)
    · exact Or.inr (by linarith [h ▸ hm])
  by_cases hex : ∃ r₁ ∈ Ioo 0 δ, θ r₁ < 1 / 3
  · obtain ⟨r₁, hr₁, hθ₁⟩ := hex
    have hall : ∀ r ∈ Ioo 0 δ, θ r < 1 / 3 := fun r hr ↦
      (hgap r hr).resolve_right fun hgt ↦ by
        obtain ⟨z, hz, hθz⟩ := isPreconnected_Ioo.intermediate_value hr₁ hr
          (hcont.mono Ioo_subset_Ioi_self)
          (show (1 / 2 : ℝ) ∈ Icc (θ r₁) (θ r) from ⟨by linarith, by linarith⟩)
        rcases hgap z hz with h1 | h2 <;> linarith
    refine Or.inl (hmin.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    exact min_eq_left (by linarith [hall r hr])
  · push Not at hex
    have hall : ∀ r ∈ Ioo 0 δ, 2 / 3 < θ r := fun r hr ↦
      (hgap r hr).resolve_left (not_lt.mpr (hex r hr))
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub hmin
    rw [sub_zero] at h1
    refine Or.inr (h1.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [min_eq_right (by linarith [hall r hr])]; ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma continuousOn_volumeReal_inter_ball (s : Set E) (x : E) :
    ContinuousOn (fun r : ℝ ↦ (volume : Measure E).real (s ∩ ball x r)) (Ioi 0) := by
  classical
  intro r₀ (hr₀ : 0 < r₀)
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp
    ((Measure.hasDerivAt_measureReal_ball (volume : Measure E) x hr₀).continuousAt) (ε / 2)
    (half_pos hε)
  refine ⟨min δ (r₀ / 2), lt_min hδ_pos (half_pos hr₀), fun r hr ↦ ?_⟩
  have hd_ball : |(volume : Measure E).real (ball x r) - (volume : Measure E).real (ball x r₀)| <
      ε / 2 := by simpa [Real.dist_eq] using hδ (hr.trans_le (min_le_left _ _))
  have hmono_diff {a b : ℝ} (hab : a ≤ b) :
      0 ≤ (volume : Measure E).real (s ∩ ball x b) - (volume : Measure E).real (s ∩ ball x a) ∧
      (volume : Measure E).real (s ∩ ball x b) - (volume : Measure E).real (s ∩ ball x a) ≤
        (volume : Measure E).real (ball x b) - (volume : Measure E).real (ball x a) := by
    have hfin_a : volume (s ∩ ball x a) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have hfin_b : volume (s ∩ ball x b) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
    have h1' : (volume : Measure E).real (s ∩ ball x a) ≤
        (volume : Measure E).real (s ∩ ball x b) :=
      ENNReal.toReal_mono hfin_b (measure_mono (inter_subset_inter_right s (ball_subset_ball hab)))
    have hsub : s ∩ ball x b ⊆ (s ∩ ball x a) ∪ (ball x b \ ball x a) := fun z ⟨hzs, hzb⟩ ↦
      if hza : z ∈ ball x a then Or.inl ⟨hzs, hza⟩ else Or.inr ⟨hzb, hza⟩
    have hle_enn : volume (s ∩ ball x b) ≤
        volume (s ∩ ball x a) + volume (ball x b \ ball x a) :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have hsdiff_fin : volume (ball x b \ ball x a) ≠ ∞ :=
      ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
    have hle_real := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin_a, hsdiff_fin⟩) hle_enn
    rw [ENNReal.toReal_add hfin_a hsdiff_fin, ← measureReal_def, ← measureReal_def,
      ← measureReal_def, measureReal_sdiff (ball_subset_ball hab) measurableSet_ball
        measure_ball_lt_top.ne] at hle_real
    exact ⟨by linarith, by linarith⟩
  rcases le_total r r₀ with hle | hge
  · have ⟨h0, h1'⟩ := hmono_diff hle
    have hb_mono : (volume : Measure E).real (ball x r) ≤ (volume : Measure E).real (ball x r₀) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hle))
    rw [Real.dist_eq, abs_of_nonpos (by linarith)]
    rw [abs_of_nonpos (by linarith)] at hd_ball; linarith
  · have ⟨h0, h1'⟩ := hmono_diff hge
    have hb_mono : (volume : Measure E).real (ball x r₀) ≤ (volume : Measure E).real (ball x r) :=
      ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (ball_subset_ball hge))
    rw [Real.dist_eq, abs_of_nonneg h0]
    rw [abs_of_nonneg (by linarith)] at hd_ball; linarith

/-- **Containment of the reduced boundary in the localized essential boundary.** When
`2 ≤ Module.finrank ℝ E` and `μ` is an additive Haar measure,
`TauCeti.reducedBoundary μ Ω s ⊆ TauCeti.essentialBoundary μ s ∩ Ω`. -/
theorem reducedBoundary_subset_essentialBoundary_inter {μ : Measure E} [μ.IsAddHaarMeasure]
    (hn : 2 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    reducedBoundary μ Ω s ⊆ essentialBoundary μ s ∩ Ω :=
  subset_inter (reducedBoundary_subset_essentialBoundary hn) reducedBoundary_subset

private lemma ofReal_volumeReal_inter_ball_div_eq [Nontrivial E] (s : Set E) (x : E) {r : ℝ}
    (hr : 0 < r) :
    ENNReal.ofReal ((volume : Measure E).real (s ∩ ball x r) /
      (volume : Measure E).real (ball x r)) =
      volume (s ∩ closedBall x r) / volume (closedBall x r) := by
  have hsp : volume (sphere x r) = 0 := Measure.addHaar_sphere volume x r
  have hscb : volume (s ∩ closedBall x r) = volume (s ∩ ball x r) := by
    refine le_antisymm ?_ (measure_mono (inter_subset_inter_right s ball_subset_closedBall))
    have hsub : s ∩ closedBall x r ⊆ (s ∩ ball x r) ∪ sphere x r := fun z ⟨hzs, hz⟩ ↦ by
      rcases eq_or_lt_of_le (mem_closedBall.mp hz) with heq | hlt
      · exact Or.inr heq
      · exact Or.inl ⟨hzs, hlt⟩
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hsp, add_zero])
  have hbcb : volume (closedBall x r) = volume (ball x r) :=
    Measure.addHaar_closedBall_eq_addHaar_ball volume x r
  have hB_pos : 0 < (volume : Measure E).real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne
  have hf1 : volume (s ∩ ball x r) ≠ ∞ :=
    ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
  rw [hscb, hbcb, ENNReal.ofReal_div_of_pos hB_pos, ofReal_measureReal hf1,
    ofReal_measureReal measure_ball_lt_top.ne]

private lemma notMem_essentialBoundary_of_tendsto_perimeter_div_zero (hn : 2 ≤ finrank ℝ E)
    {Ω : Opens E} {s : Set E} (hs : HasLocallyFinitePerimeterOn volume Ω s) {x : E} (hxΩ : x ∈ Ω)
    (hP0 : Tendsto (fun r ↦ perimeter volume ⟨ball x r, isOpen_ball⟩ s /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - 1))) r)) (𝓝[>] 0) (𝓝 0)) :
    x ∉ essentialBoundary volume s := by
  intro hx_eb
  set n := finrank ℝ E
  set k := n - 1
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < n)
  have : Nontrivial (EuclideanSpace ℝ (Fin k)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  let ωn : ℝ := (volume : Measure E).real (ball 0 1)
  have hωn_pos : 0 < ωn :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) one_pos).ne' measure_ball_lt_top.ne
  let ωk : ℝ≥0∞ := volume (ball (0 : EuclideanSpace ℝ (Fin k)) 1)
  have hωk_pos : 0 < ωk.toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  let θ (r : ℝ) : ℝ :=
    (volume : Measure E).real (s ∩ ball x r) / (volume : Measure E).real (ball x r)
  have hθ_cont : ContinuousOn θ (Ioi 0) :=
    (continuousOn_volumeReal_inter_ball s x).div
      (fun r (hr : 0 < r) ↦ (Measure.hasDerivAt_measureReal_ball (volume : Measure E) x hr)
        |>.continuousAt.continuousWithinAt)
      fun r (hr : 0 < r) ↦
        (ENNReal.toReal_pos (measure_ball_pos volume x hr).ne' measure_ball_lt_top.ne).ne'
  have hexp_pos : 0 < 1 - (n : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hn))
  let C_iso : ℝ := 2 ^ (n + 1) / ωn ^ (n : ℝ)⁻¹
  have hC_nn : 0 ≤ C_iso := by positivity
  have hP_real : Tendsto (fun r : ℝ ↦
      (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal) (𝓝[>] 0) (𝓝 0) := by
    have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP0
    simpa [Function.comp_def] using ht
  have hmin_rpow : Tendsto (fun r : ℝ ↦ min (θ r) (1 - θ r) ^ (1 - (n : ℝ)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
    set fac : ℝ := C_iso * ωk.toReal / ωn ^ (1 - (n : ℝ)⁻¹)
    have hfac_lim : Tendsto (fun r : ℝ ↦ fac *
        (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal) (𝓝[>] 0) (𝓝 0) := by
      simpa using hP_real.const_mul fac
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfac_lim ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hr₀] with r _
      have hθ0 : 0 ≤ θ r := div_nonneg measureReal_nonneg measureReal_nonneg
      have hθ1 : θ r ≤ 1 := div_le_one_of_le₀
        (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right))
        measureReal_nonneg
      exact Real.rpow_nonneg (le_min hθ0 (sub_nonneg.mpr hθ1)) _
    · filter_upwards [Ioo_mem_nhdsGT hr₀, hP0.eventually (Iio_mem_nhds one_pos)] with r hr hP_lt1
      have hr_pos : 0 < r := hr.1
      have hb_sub : ball x r ⊆ Ω := (ball_subset_ball hr.2.le).trans hr₀Ω
      have hs_ball : NullMeasurableSet s (volume.restrict (ball x r)) :=
        hs.nullMeasurableSet_restrict.mono (Measure.restrict_mono hb_sub le_rfl)
      have hiso := min_measure_inter_measure_sdiff_rpow_le_perimeter (μ := volume) hn hs_ball
        (Ω := ⟨ball x r, isOpen_ball⟩) subset_rfl
      have hvol_k : volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) =
          ENNReal.ofReal (r ^ k) * ωk := by
        rw [Measure.addHaar_closedBall volume _ hr_pos.le, finrank_euclideanSpace_fin]
      have hP_fin : perimeter volume ⟨ball x r, isOpen_ball⟩ s ≠ ∞ := fun htop ↦ by
        rw [htop, ENNReal.top_div_of_lt_top measure_closedBall_lt_top] at hP_lt1
        exact not_top_lt hP_lt1
      have hB_pos : 0 < (volume : Measure E).real (ball x r) :=
        ENNReal.toReal_pos (measure_ball_pos volume x hr_pos).ne' measure_ball_lt_top.ne
      have hB_eq : (volume : Measure E).real (ball x r) = r ^ n * ωn :=
        Measure.addHaar_real_ball_of_pos _ _ hr_pos
      have hsdiff_eq : (volume : Measure E).real (ball x r \ s) =
          (volume : Measure E).real (ball x r) - (volume : Measure E).real (s ∩ ball x r) := by
        have h1 := measure_add_measure_compl₀ (μ := volume.restrict (ball x r)) hs_ball
        rw [Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet,
          Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet,
          Measure.restrict_apply_univ, inter_comm sᶜ, ← Set.sdiff_eq] at h1
        have hf1 : volume (s ∩ ball x r) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
        have hf2 : volume (ball x r \ s) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
        have htr := congrArg ENNReal.toReal h1
        rw [ENNReal.toReal_add hf1 hf2] at htr
        simp only [measureReal_def] at htr ⊢; linarith
      have h1_sub_θ : 1 - θ r =
          (volume : Measure E).real (ball x r \ s) / (volume : Measure E).real (ball x r) := by
        dsimp only [θ]; rw [hsdiff_eq, sub_div, div_self hB_pos.ne']
      have hiso_real := ENNReal.toReal_mono
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hP_fin) hiso
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC_nn, ← ENNReal.toReal_rpow] at hiso_real
      have hmin_tr : (min (volume (s ∩ ball x r)) (volume (ball x r \ s))).toReal =
          min ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) := by
        have hf_int : volume (s ∩ ball x r) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono inter_subset_right)
        have hf_sd : volume (ball x r \ s) ≠ ∞ :=
          ne_top_of_le_ne_top measure_ball_lt_top.ne (measure_mono sdiff_subset)
        rcases min_choice (volume (s ∩ ball x r)) (volume (ball x r \ s)) with hm | hm
        · have hle := min_le_right (volume (s ∩ ball x r)) (volume (ball x r \ s))
          rw [hm] at hle ⊢; exact (min_eq_left (ENNReal.toReal_mono hf_sd hle)).symm
        · have hle := min_le_left (volume (s ∩ ball x r)) (volume (ball x r \ s))
          rw [hm] at hle ⊢; exact (min_eq_right (ENNReal.toReal_mono hf_int hle)).symm
      rw [hmin_tr] at hiso_real
      have hBrpow : (volume : Measure E).real (ball x r) ^ (1 - (n : ℝ)⁻¹) =
          r ^ k * ωn ^ (1 - (n : ℝ)⁻¹) := by
        rw [hB_eq, Real.mul_rpow (pow_nonneg hr_pos.le n) hωn_pos.le,
          ← Real.rpow_natCast r n, ← Real.rpow_mul hr_pos.le]
        have hexp_eq : (n : ℝ) * (1 - (n : ℝ)⁻¹) = (k : ℝ) := by
          have hn_pos : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp
        rw [hexp_eq, Real.rpow_natCast]
      have hdiv_min : min (θ r) (1 - θ r) =
          min ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) /
          (volume : Measure E).real (ball x r) := by
        rw [h1_sub_θ]; dsimp only [θ]
        rcases le_total ((volume : Measure E).real (s ∩ ball x r))
            ((volume : Measure E).real (ball x r \ s)) with hle | hge
        · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle hB_pos.le)]
        · rw [min_eq_right hge, min_eq_right (div_le_div_of_nonneg_right hge hB_pos.le)]
      have hPratio_tr : (perimeter volume ⟨ball x r, isOpen_ball⟩ s /
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)).toReal =
          (perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal / (r ^ k * ωk.toReal) := by
        rw [ENNReal.toReal_div, hvol_k, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (pow_nonneg hr_pos.le k)]
      rw [hdiv_min, Real.div_rpow (le_min measureReal_nonneg measureReal_nonneg) hB_pos.le,
        hBrpow, hPratio_tr]
      calc min ((volume : Measure E).real (s ∩ ball x r))
              ((volume : Measure E).real (ball x r \ s)) ^ (1 - (n : ℝ)⁻¹) /
            (r ^ k * ωn ^ (1 - (n : ℝ)⁻¹))
          ≤ (C_iso * (perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal) /
              (r ^ k * ωn ^ (1 - (n : ℝ)⁻¹)) := by gcongr
        _ = fac * ((perimeter volume ⟨ball x r, isOpen_ball⟩ s).toReal /
              (r ^ k * ωk.toReal)) := by
            dsimp only [fac]
            field_simp [hωk_pos.ne', (pow_pos hr_pos k).ne',
              (Real.rpow_pos_of_pos hωn_pos (1 - (n : ℝ)⁻¹)).ne']
  have hmin0 : Tendsto (fun r : ℝ ↦ min (θ r) (1 - θ r)) (𝓝[>] 0) (𝓝 0) := by
    have hpow_inv := ((Real.continuous_rpow_const (inv_nonneg.mpr hexp_pos.le)).tendsto 0).comp
      hmin_rpow
    rw [Real.zero_rpow (inv_pos.mpr hexp_pos).ne'] at hpow_inv
    refine hpow_inv.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r _
    have hθ0 : 0 ≤ θ r := div_nonneg measureReal_nonneg measureReal_nonneg
    have hθ1 : θ r ≤ 1 := div_le_one_of_le₀
      (ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono inter_subset_right))
      measureReal_nonneg
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (le_min hθ0 (sub_nonneg.mpr hθ1)), mul_inv_cancel₀ hexp_pos.ne',
      Real.rpow_one]
  have hθ_eq_cb {r : ℝ} (hr : 0 < r) := ofReal_volumeReal_inter_ball_div_eq s x hr
  rcases tendsto_zero_or_one_of_tendsto_min hr₀ hθ_cont hmin0 with h0 | h1
  · refine (mem_essentialBoundary.mp hx_eb).2 ?_
    rw [mem_essentialExterior, hasDensityAt_iff]
    have he := ENNReal.tendsto_ofReal h0; rw [ENNReal.ofReal_zero] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr; exact hθ_eq_cb hr
  · refine (mem_essentialBoundary.mp hx_eb).1 ?_
    rw [mem_essentialInterior, hasDensityAt_iff]
    have he := ENNReal.tendsto_ofReal h1; rw [ENNReal.ofReal_one] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr; exact hθ_eq_cb hr

end FedererEssentialBoundary

end TauCeti

namespace PaperLib.Geometry.MeasureTheory

open TauCeti

section FedererEssentialBoundary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

namespace HasLocallyFinitePerimeterOn

/-- **Federer's essential-boundary theorem (null difference).** When `2 ≤ Module.finrank ℝ E` and
`s` has locally finite perimeter in `Ω` with respect to Lebesgue measure, the set
`(TauCeti.essentialBoundary volume s ∩ Ω) \ TauCeti.reducedBoundary volume Ω s` has vanishing
`(Module.finrank ℝ E - 1)`-dimensional Euclidean Hausdorff measure. -/
theorem euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    μHE[finrank ℝ E - 1]
      ((essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s) = 0 := by
  have := Ω.isOpen.locallyCompactSpace
  set k := finrank ℝ E - 1
  set lam := variationMeasure volume Ω (s.indicator 1)
  set μ := Measure.map ((↑) : Ω → E) lam
  set R := reducedBoundary volume Ω s
  let Z_m (m : ℕ) : Set E :=
    {x ∈ (Ω : Set E) \ R | ∃ᶠ r in 𝓝[>] 0,
      ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) *
        volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r)}
  have hZm_null (m : ℕ) : μHE[k] (Z_m m) = 0 := by
    let KΩ := CompactExhaustion.choice Ω
    let U_j (j : ℕ) : Set E := ((↑) : Ω → E) '' interior (KΩ (j + 1))
    have hZ_sub : Z_m m ⊆ ⋃ j : ℕ, Z_m m ∩ U_j j := fun x hx ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.mp (KΩ.iUnion_eq ▸ mem_univ (⟨x, hx.1.1⟩ : Ω))
      exact mem_iUnion.mpr ⟨j, hx, ⟨x, hx.1.1⟩, KΩ.subset_interior_succ j hj, rfl⟩
    refine measure_mono_null hZ_sub (measure_iUnion_null_iff.mpr fun j ↦ ?_)
    have hUj_open : IsOpen (U_j j) := Ω.isOpen.isOpenMap_subtype_val _ isOpen_interior
    set ν := μ.restrict (U_j j)
    have hν_fin : ν Set.univ < ∞ := by
      rw [Measure.restrict_apply_univ,
        Measure.map_apply measurable_subtype_coe hUj_open.measurableSet,
        preimage_image_eq _ Subtype.val_injective]
      exact (measure_mono interior_subset).trans_lt (KΩ.isCompact (j + 1)).measure_lt_top
    have : IsFiniteMeasure ν := ⟨hν_fin⟩
    have hle := Measure.mul_euclideanHausdorffMeasure_le_measure ν k
      (c := ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞)) (A := Z_m m ∩ U_j j) fun x ⟨hxZ, hxU⟩ ↦ by
        have hev_sub : ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall x r ⊆ U_j j :=
          eventually_nhdsWithin_of_eventually_nhds
            (eventually_closedBall_subset (hUj_open.mem_nhds hxU))
        refine (hxZ.2.and_eventually hev_sub).mono fun r ⟨hr_ge, hrU⟩ ↦ ?_
        rwa [Measure.restrict_apply isClosed_closedBall.measurableSet, inter_eq_left.mpr hrU]
    have hνZ0 : ν (Z_m m ∩ U_j j) = 0 := by
      refine measure_mono_null (t := Rᶜ) (fun _ hx ↦ hx.1.1.2) ?_
      rw [Measure.restrict_apply measurableSet_reducedBoundary_measurability.compl]
      refine measure_mono_null inter_subset_left ?_
      rw [Measure.map_apply measurable_subtype_coe
        measurableSet_reducedBoundary_measurability.compl]
      exact ae_iff.mp ae_mem_reducedBoundary
    rw [hνZ0, nonpos_iff_eq_zero, mul_eq_zero] at hle
    exact hle.resolve_left (ENNReal.inv_ne_zero.mpr ENNReal.coe_ne_top)
  let Z : Set E := ⋃ m : ℕ, Z_m m
  have hZ_null : μHE[k] Z = 0 := measure_iUnion_null_iff.mpr hZm_null
  refine measure_mono_null (fun x ⟨⟨hx_eb, hxΩ⟩, hxR⟩ ↦ ?_) hZ_null
  by_contra hxZ
  have hμ_zero : Tendsto (fun r ↦ μ (closedBall x r) /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    obtain ⟨m, hm⟩ := exists_nat_gt ε.toReal⁻¹
    have hm_le : ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) ≤ ε := by
      rcases eq_or_ne ε ∞ with rfl | hε_top
      · exact le_top
      have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
      rw [← ENNReal.ofReal_toReal hε_top]
      have h1 : (((m : ℝ) + 1)⁻¹) < ε.toReal := inv_lt_of_inv_lt₀ hε_pos (by linarith)
      have h2 : (((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞)) = ENNReal.ofReal (((m : ℝ) + 1)⁻¹) := by
        rw [← ENNReal.coe_inv (Nat.cast_add_one_ne_zero m), ← ENNReal.ofReal_coe_nnreal]
        simp
      exact h2 ▸ ENNReal.ofReal_le_ofReal h1.le
    have hnot_freq : ¬ ∃ᶠ r in 𝓝[>] 0,
        ((m + 1 : ℝ≥0)⁻¹ : ℝ≥0∞) *
          volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r) ≤ μ (closedBall x r) :=
      fun hf ↦ hxZ (mem_iUnion.mpr ⟨m, ⟨hxΩ, hxR⟩, hf⟩)
    rw [Filter.not_frequently] at hnot_freq
    filter_upwards [hnot_freq] with r hr_lt
    exact (ENNReal.div_le_of_le_mul (not_le.mp hr_lt).le).trans hm_le
  obtain ⟨r₀, hr₀, hr₀Ω⟩ := Metric.mem_nhds_iff.mp (Ω.isOpen.mem_nhds hxΩ)
  have hP0 : Tendsto (fun r ↦ perimeter volume ⟨ball x r, isOpen_ball⟩ s /
      volume (closedBall (0 : EuclideanSpace ℝ (Fin k)) r)) (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hμ_zero
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr
    gcongr
    have hb_sub : ball x r ⊆ Ω := (ball_subset_ball hr.2.le).trans hr₀Ω
    rw [perimeter_def, ← variationMeasure_preimage_coe hs.locallyIntegrableOn
      (fun _ ↦ hs.exists_opens_totalVariationOn_ne_top)
      (U := ⟨ball x r, isOpen_ball⟩) hb_sub, Opens.coe_mk,
      Measure.map_apply measurable_subtype_coe isClosed_closedBall.measurableSet]
    exact measure_mono (preimage_mono ball_subset_closedBall)
  exact notMem_essentialBoundary_of_tendsto_perimeter_div_zero hn hs hxΩ hP0 hx_eb

/-- **Almost-everywhere equality of the essential and reduced boundaries.** When
`2 ≤ Module.finrank ℝ E` and `s` has locally finite perimeter in `Ω`,
`TauCeti.essentialBoundary volume s ∩ Ω =ᵐ[μHE[Module.finrank ℝ E - 1]]
TauCeti.reducedBoundary volume Ω s`. -/
theorem essentialBoundary_inter_ae_eq_reducedBoundary
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    (essentialBoundary volume s ∩ Ω : Set E) =ᵐ[μHE[finrank ℝ E - 1]]
      reducedBoundary volume Ω s := by
  rw [Filter.eventuallyEqSet_iff]
  have hsub := reducedBoundary_subset_essentialBoundary_inter (μ := volume) hn Ω s
  have hnull := hs.euclideanHausdorffMeasure_essentialBoundary_sdiff_reducedBoundary hn
  have hset : {x : E | ¬ (x ∉ (essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s)} =
      (essentialBoundary volume s ∩ Ω) \ reducedBoundary volume Ω s := by
    ext x; exact not_not
  filter_upwards [ae_iff.mpr (hset ▸ hnull)] with x hx
  exact ⟨fun hxE ↦ of_not_not fun hxR ↦ hx ⟨hxE, hxR⟩, fun hxR ↦ hsub hxR⟩

/-- **Countable `(n - 1)`-rectifiability of the localized essential boundary.** When
`2 ≤ Module.finrank ℝ E` and `s` has locally finite perimeter in `Ω`,
`TauCeti.essentialBoundary volume s ∩ Ω` is countably `(Module.finrank ℝ E - 1)`-rectifiable. -/
theorem countablyRectifiable_essentialBoundary_inter
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    CountablyRectifiable (finrank ℝ E - 1) (essentialBoundary volume s ∩ Ω) :=
  (countablyRectifiable_reducedBoundary (μ := volume) (Ω := Ω) (s := s)).congr
    (hs.essentialBoundary_inter_ae_eq_reducedBoundary hn).symm

/-- **Perimeter via the essential boundary.** When `2 ≤ Module.finrank ℝ E` and `s` has locally
finite perimeter in `Ω`, `P(s; Ω) = μHE[n - 1](∂ᵉs ∩ Ω)`. -/
theorem perimeter_eq_euclideanHausdorffMeasure_essentialBoundary_inter
    (hn : 2 ≤ finrank ℝ E) {Ω : Opens E} {s : Set E}
    (hs : HasLocallyFinitePerimeterOn volume Ω s) :
    perimeter volume Ω s = μHE[finrank ℝ E - 1] (essentialBoundary volume s ∩ Ω) := by
  rw [hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary]
  exact measure_congr (hs.essentialBoundary_inter_ae_eq_reducedBoundary hn).symm

end HasLocallyFinitePerimeterOn

end FedererEssentialBoundary

section BallEssentialInterior

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The measure-theoretic essential interior of an open Euclidean ball `ball c r` (`r > 0`) in
dimension `n ≥ 1` equals `ball c r`. -/
theorem essentialInterior_ball (h1 : 1 ≤ finrank ℝ E) (c : E) {r : ℝ} (hr : 0 < r) :
    essentialInterior volume (ball c r) = ball c r := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  refine Subset.antisymm (fun x hx ↦ ?_) fun x hx ↦
    interior_subset_essentialInterior
      ((isOpen_ball (α := E) (x := c) (ε := r)).interior_eq.symm ▸ hx)
  have hcl : x ∈ closedBall c r := closure_ball c hr.ne' ▸ essentialInterior_subset_closure hx
  by_contra hnot
  have hxs : ‖x - c‖ = r := le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hcl)
    (not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hnot))
  set u := r⁻¹ • (x - c)
  have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, abs_of_pos hr, hxs, inv_mul_cancel₀ hr.ne']
  have hdens : Tendsto (fun ρ : ℝ ↦ volume (ball c r ∩ closedBall x ρ) / volume (closedBall x ρ))
      (𝓝[>] 0) (𝓝 1) := hasDensityAt_iff.mp (mem_essentialInterior.mp hx)
  have hbd : ∀ᶠ ρ : ℝ in 𝓝[>] 0,
      volume (ball c r ∩ closedBall x ρ) / volume (closedBall x ρ) ≤
        1 - ENNReal.ofReal ((1 / 2 : ℝ) ^ finrank ℝ E) := by
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
    set z := x + (ρ / 2) • u
    have hsub : ball z (ρ / 2) ⊆ closedBall x ρ := fun y hy ↦ by
      rw [mem_closedBall]
      calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
        _ ≤ ρ / 2 + ρ / 2 := add_le_add (mem_ball.mp hy).le <| by
            simp [z, dist_eq_norm, norm_smul, abs_of_pos hρ, hu1]
        _ = ρ := add_halves ρ
    have hdisj : Disjoint (ball c r ∩ closedBall x ρ) (ball z (ρ / 2)) :=
      disjoint_left.mpr fun y hy1 hy2 ↦ by
        have hzc : z - c = (r + ρ / 2) • u := by
          simp [z, u, add_smul, smul_inv_smul₀ hr.ne', add_sub_right_comm]
        have hlt : ‖y - z‖ < ρ / 2 := by simpa [mem_ball, dist_eq_norm] using hy2
        have hnorm : r < ‖y - c‖ := by
          have h1' := norm_sub_norm_le (z - c) (z - y)
          rw [show (z - c) - (z - y) = y - c by abel, hzc, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by linarith), hu1, mul_one, norm_sub_rev] at h1'
          linarith
        exact (not_le.mpr (by simpa [mem_ball, dist_eq_norm] using hy1.left)) hnorm.le
    have hsum : volume (ball c r ∩ closedBall x ρ) + volume (ball z (ρ / 2)) ≤
        volume (closedBall x ρ) := by
      rw [← measure_union hdisj measurableSet_ball]
      exact measure_mono (union_subset inter_subset_right hsub)
    have hvol_eq : volume (ball z (ρ / 2)) =
        ENNReal.ofReal ((1 / 2 : ℝ) ^ finrank ℝ E) * volume (closedBall x ρ) := by
      rw [Measure.addHaar_ball volume z (half_pos hρ).le,
        Measure.addHaar_closedBall volume x hρ.le,
        show (ρ / 2) ^ finrank ℝ E =
          (1 / 2 : ℝ) ^ finrank ℝ E * ρ ^ finrank ℝ E by rw [← mul_pow]; ring,
        ENNReal.ofReal_mul (pow_nonneg (by norm_num) _), mul_assoc]
    have hpos_cb : volume (closedBall x ρ) ≠ 0 := (measure_closedBall_pos volume x hρ).ne'
    have hfin_cb : volume (closedBall x ρ) ≠ ∞ := measure_closedBall_lt_top.ne
    have hdiv_sum : volume (ball c r ∩ closedBall x ρ) / volume (closedBall x ρ) +
        ENNReal.ofReal ((1 / 2 : ℝ) ^ finrank ℝ E) ≤ 1 := by
      rw [← ENNReal.div_self hpos_cb hfin_cb,
        ← ENNReal.mul_div_cancel_right (a := ENNReal.ofReal ((1 / 2 : ℝ) ^ finrank ℝ E))
          hpos_cb hfin_cb, ← ENNReal.add_div, ← hvol_eq]
      exact ENNReal.div_le_div_right hsum _
    exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top hdiv_sum
  have hle := le_of_tendsto hdens hbd
  have hlt : (1 : ℝ≥0∞) - ENNReal.ofReal ((1 / 2 : ℝ) ^ finrank ℝ E) < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.ofReal_pos.mpr (pow_pos (by norm_num) _)).ne'
  exact not_lt.mpr hle hlt

end BallEssentialInterior

end PaperLib.Geometry.MeasureTheory

namespace TauCeti

open PaperLib.Geometry.MeasureTheory

/-! ### 3. Exact Reduced Boundary and Outer Normal of Euclidean Balls -/

section BallReducedBoundary

private lemma exists_linearIsometryEquiv_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : ℝ} {x₀ x : E}
    (hx₀ : x₀ ∈ sphere (0 : E) R) (hx : x ∈ sphere (0 : E) R) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, Q x₀ = x := by
  by_cases hxx : x = x₀
  · exact ⟨LinearIsometryEquiv.refl ℝ E, hxx.symm⟩
  let v : E := x - x₀
  let K : Submodule ℝ E := (ℝ ∙ v)ᗮ
  refine ⟨K.reflection, ?_⟩
  have hnorm_x : ‖x‖ = R := by simpa using hx
  have hnorm_x0 : ‖x₀‖ = R := by simpa using hx₀
  have hsum_mem : x + x₀ ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    calc ⟪x + x₀, x - x₀⟫ = ⟪x, x⟫ - ⟪x, x₀⟫ + ⟪x₀, x⟫ - ⟪x₀, x₀⟫ := by
          rw [inner_add_left, inner_sub_right, inner_sub_right]; ring
      _ = ‖x‖ ^ 2 - ‖x₀‖ ^ 2 := by
          rw [real_inner_comm x₀ x, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]; ring
      _ = 0 := by rw [hnorm_x, hnorm_x0, sub_self]
  have hv_mem : v ∈ Kᗮ := Submodule.orthogonal_orthogonal (ℝ ∙ v) ▸
    Submodule.mem_span_singleton_self v
  have hdecomp : x₀ = (2⁻¹ : ℝ) • (x + x₀) - (2⁻¹ : ℝ) • v := by dsimp [v]; module
  rw [hdecomp, map_sub, map_smul, map_smul,
    Submodule.reflection_mem_subspace_eq_self hsum_mem,
    Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hv_mem,
    smul_neg, sub_neg_eq_add]
  dsimp [v]; module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma hasLocallyFinitePerimeterOn_ball (c : E) {R : ℝ} (hR : 0 < R) :
    HasLocallyFinitePerimeterOn volume (⊤ : Opens E) (ball c R) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top measurableSet_ball.nullMeasurableSet <| by
    rw [perimeter_ball hR]
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)
      measure_ball_lt_top.ne

private lemma reducedBoundary_ball_zero (h1 : 1 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R) :
    reducedBoundary volume (⊤ : Opens E) (ball (0 : E) R) = sphere 0 R := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hsub : reducedBoundary volume (⊤ : Opens E) (ball (0 : E) R) ⊆ sphere 0 R :=
    reducedBoundary_subset_frontier.trans (by rw [frontier_ball (0 : E) hR.ne'])
  refine Subset.antisymm hsub ?_
  have hs := hasLocallyFinitePerimeterOn_ball (0 : E) hR
  have hP_pos :
      μHE[finrank ℝ E - 1] (reducedBoundary volume (⊤ : Opens E) (ball (0 : E) R)) ≠ 0 := by
    rw [← hs.perimeter_eq_euclideanHausdorffMeasure_reducedBoundary, perimeter_ball hR]
    exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (ENNReal.ofReal_pos.mpr (pow_pos hR _)).ne')
      (measure_ball_pos volume (0 : E) one_pos).ne'
  obtain ⟨x₀, hx₀⟩ := nonempty_of_measure_ne_zero hP_pos
  intro x hx
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_sphere (hsub hx₀) hx
  have hpre_ball : Q.symm ⁻¹' ball (0 : E) R = ball 0 R := by ext z; simp
  have htop : Opens.comap (Q.symm : C(E, E)) (⊤ : Opens E) = ⊤ := by ext; simp
  have hmem := (mem_reducedBoundary_preimage_lie Q.symm Q.symm.measurePreserving
    (Ω := (⊤ : Opens E)) (s := ball 0 R) (x := x)).mpr
    (by simpa [← hQ] using hx₀)
  rwa [hpre_ball, htop] at hmem

/-- **Exact reduced boundary of an open Euclidean ball.** In any finite-dimensional real inner
product space `E` with `1 ≤ Module.finrank ℝ E`, for every `c : E` and `0 < R`,
`TauCeti.reducedBoundary volume ⊤ (Metric.ball c R) = Metric.sphere c R`. -/
theorem reducedBoundary_ball (h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) :
    reducedBoundary volume (⊤ : Opens E) (ball c R) = sphere c R := by
  ext x
  have hpre : (· + c) ⁻¹' ball c R = ball (0 : E) R := by ext z; simp [dist_eq_norm]
  have htop : Opens.comap (ContinuousMap.addRight c) (⊤ : Opens E) = ⊤ := by ext; simp
  have hmem := (mem_reducedBoundary_preimage_addRight (μ := volume) c
    (Ω := (⊤ : Opens E)) (s := ball c R) (x := x - c)).symm
  rw [sub_add_cancel, hpre, htop, reducedBoundary_ball_zero h1 hR] at hmem
  rw [hmem, mem_sphere_zero_iff_norm, mem_sphere, dist_eq_norm]

/-- **Exact reduced boundary of a closed Euclidean ball.** In any finite-dimensional real inner
product space `E` with `1 ≤ Module.finrank ℝ E`, for every `c : E` and `0 < R`,
`TauCeti.reducedBoundary volume ⊤ (Metric.closedBall c R) = Metric.sphere c R`. -/
theorem reducedBoundary_closedBall (h1 : 1 ≤ finrank ℝ E) (c : E) {R : ℝ} (hR : 0 < R) :
    reducedBoundary volume (⊤ : Opens E) (closedBall c R) = sphere c R := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  rw [reducedBoundary_congr_ae (ae_restrict_of_ae
    (Measure.addHaar_closedBall_ae_eq_ball_of_ne_zero volume c R hR.ne')),
    reducedBoundary_ball h1 c hR]

private lemma outerNormal_ball_zero_eq_of_mem_sphere (h1 : 1 ≤ finrank ℝ E) {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∈ sphere (0 : E) R) :
    outerNormal volume (⊤ : Opens E) (ball (0 : E) R) x = R⁻¹ • x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by omega : 0 < finrank ℝ E)
  have hRB := reducedBoundary_ball_zero h1 hR
  have hspan (z : E) (hz : z ∈ sphere (0 : E) R) :
      ∃ a : ℝ, (a = 1 ∨ a = -1) ∧
        outerNormal volume (⊤ : Opens E) (ball (0 : E) R) z = a • (R⁻¹ • z) := by
    let S : E ≃ₗᵢ[ℝ] E := (ℝ ∙ z).reflection
    have hz_mem : z ∈ ℝ ∙ z := Submodule.mem_span_singleton_self z
    have hSz : S z = z := Submodule.reflection_mem_subspace_eq_self hz_mem
    have hpre_ball : S ⁻¹' ball (0 : E) R = ball 0 R := by ext w; simp
    have htop : Opens.comap (S : C(E, E)) (⊤ : Opens E) = ⊤ := by ext; simp
    have hzR : z ∈ reducedBoundary volume (⊤ : Opens E) (ball 0 R) := hRB.symm ▸ hz
    have hnorm_eq := outerNormal_preimage_lie S S.measurePreserving
      (Ω := (⊤ : Opens E)) (s := ball 0 R) (x := z) (by rwa [hSz])
    rw [hpre_ball, htop, hSz] at hnorm_eq
    have hfix : S (outerNormal volume (⊤ : Opens E) (ball 0 R) z) =
        outerNormal volume (⊤ : Opens E) (ball 0 R) z := by
      have h1 := congrArg S hnorm_eq
      rwa [LinearIsometryEquiv.apply_symm_apply] at h1
    set ν := outerNormal volume (⊤ : Opens E) (ball 0 R) z
    have hν1 : ‖ν‖ = 1 := norm_outerNormal hzR
    have hnz : ‖z‖ = R := by simpa using hz
    let u : E := R⁻¹ • z
    have hu1 : ‖u‖ = 1 := by simp [u, norm_smul, abs_of_pos hR, inv_mul_cancel₀ hR.ne', hnz]
    have horth : ν - ⟪ν, u⟫ • u ∈ (ℝ ∙ z)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hzu : z = R • u := by simp [u, smul_inv_smul₀ hR.ne']
      have h1 := real_inner_smul_right ν u R
      have h2 := real_inner_smul_left u (R • u) ⟪ν, u⟫
      have h3 := real_inner_smul_right u u R
      have h4 : ⟪u, u⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hu1, one_pow]
      rw [hzu, inner_sub_left, h1, h2, h3, h4]
      ring
    have hS_orth : S (ν - ⟪ν, u⟫ • u) = -(ν - ⟪ν, u⟫ • u) :=
      Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg horth
    have hu_mem : ⟪ν, u⟫ • u ∈ ℝ ∙ z :=
      Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hz_mem)
    have hS_par : S (⟪ν, u⟫ • u) = ⟪ν, u⟫ • u :=
      Submodule.reflection_mem_subspace_eq_self hu_mem
    have hzero_orth : ν - ⟪ν, u⟫ • u = 0 := by
      have hdecomp : ν = ⟪ν, u⟫ • u + (ν - ⟪ν, u⟫ • u) := by abel
      have h2 : (2 : ℝ) • (ν - ⟪ν, u⟫ • u) = 0 := by
        have hSν : S ν = ⟪ν, u⟫ • u - (ν - ⟪ν, u⟫ • u) := by
          conv_lhs => rw [hdecomp]
          rw [map_add, hS_par, hS_orth]; abel
        calc (2 : ℝ) • (ν - ⟪ν, u⟫ • u)
            = (⟪ν, u⟫ • u + (ν - ⟪ν, u⟫ • u)) - (⟪ν, u⟫ • u - (ν - ⟪ν, u⟫ • u)) := by module
          _ = ν - S ν := by rw [← hdecomp, ← hSν]
          _ = 0 := by rw [hfix, sub_self]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    have hν_eq : ν = ⟪ν, u⟫ • u := sub_eq_zero.mp hzero_orth
    have ha_abs : |⟪ν, u⟫| = 1 := by
      have hn1 := congrArg norm hν_eq
      rwa [hν1, norm_smul, Real.norm_eq_abs, hu1, mul_one, eq_comm] at hn1
    exact ⟨⟪ν, u⟫, abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp ha_abs, hν_eq⟩
  obtain ⟨σ₀, hσ₀_pm, hσ₀_x⟩ := hspan x hx
  have hall (y : E) (hy : y ∈ sphere (0 : E) R) :
      outerNormal volume (⊤ : Opens E) (ball (0 : E) R) y = σ₀ • (R⁻¹ • y) := by
    obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_sphere hx hy
    have hpre_ball : Q.symm ⁻¹' ball (0 : E) R = ball 0 R := by ext w; simp
    have htop : Opens.comap (Q.symm : C(E, E)) (⊤ : Opens E) = ⊤ := by ext; simp
    have hxR : x ∈ reducedBoundary volume (⊤ : Opens E) (ball 0 R) := hRB.symm ▸ hx
    have hQy : Q.symm y = x := by rw [← hQ, Q.symm_apply_apply]
    have hnorm_eq := outerNormal_preimage_lie Q.symm Q.symm.measurePreserving
      (Ω := (⊤ : Opens E)) (s := ball 0 R) (x := y) (by rwa [hQy])
    rw [hpre_ball, htop, show Q.symm y = x by rw [← hQ, Q.symm_apply_apply],
      LinearIsometryEquiv.symm_symm, hσ₀_x, map_smul, map_smul, hQ] at hnorm_eq
    exact hnorm_eq
  let θ : ContDiffBump (0 : E) := ⟨R, R + 1, hR, by linarith⟩
  let φ : E → E := fun z ↦ θ z • z
  have hφ_diff : ContDiff ℝ 1 φ := (θ.contDiff (n := 1)).smul contDiff_id
  have hφ_supp : HasCompactSupport φ := θ.hasCompactSupport.smul_right
  have hGG :=
    (hasLocallyFinitePerimeterOn_ball (0 : E)
      hR).integral_trace_fderiv_eq_integral_inner_outerNormal hφ_diff hφ_supp (subset_univ _)
  rw [hRB] at hGG
  have hdiv_on : ∀ z ∈ ball (0 : E) R,
      LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) = (finrank ℝ E : ℝ) := fun z hz ↦ by
    have hloc : φ =ᶠ[𝓝 z] id := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [φ, θ.one_of_mem_closedBall (ball_subset_closedBall hw)]
    rw [hloc.fderiv_eq]
    have hid : fderiv ℝ (id : E → E) z = ContinuousLinearMap.id ℝ E := fderiv_id
    rw [hid]; simp
  have hlhs : ∫ z in ball (0 : E) R, LinearMap.trace ℝ E (fderiv ℝ φ z : E →ₗ[ℝ] E) =
      (finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 R) := by
    rw [setIntegral_congr_fun measurableSet_ball hdiv_on, setIntegral_const, smul_eq_mul, mul_comm]
  have hrhs : (∫ y in sphere (0 : E) R,
      ⟪φ y, outerNormal volume (⊤ : Opens E) (ball (0 : E) R) y⟫ ∂μHE[finrank ℝ E - 1]) =
      σ₀ * R * (μHE[finrank ℝ E - 1]).real (sphere (0 : E) R) := by
    have hcongr : EqOn (fun y : E ↦
        ⟪φ y, outerNormal volume (⊤ : Opens E) (ball (0 : E) R) y⟫)
        (fun _ ↦ σ₀ * R) (sphere (0 : E) R) := fun y hy ↦ by
      have hθ1 : θ y = 1 := θ.one_of_mem_closedBall (sphere_subset_closedBall hy)
      have hny : ‖y‖ = R := by simpa using hy
      dsimp only
      rw [hall y hy]
      simp only [φ, hθ1, one_smul, real_inner_smul_right, real_inner_self_eq_norm_sq, hny]
      field_simp [hR.ne']
    rw [setIntegral_congr_fun isClosed_sphere.measurableSet hcongr, setIntegral_const,
      smul_eq_mul, mul_comm]
  have heq := hlhs.symm.trans (hGG.trans hrhs)
  have hlhs_pos : 0 < (finrank ℝ E : ℝ) * (volume : Measure E).real (ball 0 R) :=
    mul_pos (by exact_mod_cast (by omega : 0 < finrank ℝ E))
      (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hR).ne' measure_ball_lt_top.ne)
  have hsp_pos : 0 < (μHE[finrank ℝ E - 1]).real (sphere (0 : E) R) := by
    rw [measureReal_def, euclideanHausdorffMeasure_sphere (0 : E) hR]
    exact ENNReal.toReal_pos
      (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
        (measure_ball_pos volume (0 : E) one_pos).ne')
        (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hR).ne'))
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        measure_ball_lt_top.ne) (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  rcases hσ₀_pm with rfl | rfl
  · simpa using hσ₀_x
  · exfalso; nlinarith

/-- **Exact measure-theoretic outer unit normal of an open Euclidean ball.** In any
finite-dimensional real inner product space `E` with `1 ≤ Module.finrank ℝ E`, for every `c : E`,
`0 < R`, and `x ∈ Metric.sphere c R`,
`TauCeti.outerNormal volume ⊤ (Metric.ball c R) x = R⁻¹ • (x - c)`. -/
theorem outerNormal_ball_eq_of_mem_sphere (h1 : 1 ≤ finrank ℝ E) {c : E} {R : ℝ} (hR : 0 < R)
    {x : E} (hx : x ∈ sphere c R) :
    outerNormal volume (⊤ : Opens E) (ball c R) x = R⁻¹ • (x - c) := by
  have hxR : x ∈ reducedBoundary volume (⊤ : Opens E) (ball c R) :=
    reducedBoundary_ball h1 c hR ▸ hx
  have hpre : (· + c) ⁻¹' ball c R = ball (0 : E) R := by ext z; simp [dist_eq_norm]
  have htop : Opens.comap (ContinuousMap.addRight c) (⊤ : Opens E) = ⊤ := by ext; simp
  have htr := outerNormal_preimage_addRight (μ := volume) c
    (Ω := (⊤ : Opens E)) (s := ball c R) (x := x - c) (by simpa using hxR)
  rw [sub_add_cancel, hpre, htop] at htr
  have hx0 : x - c ∈ sphere (0 : E) R := by
    rw [mem_sphere_zero_iff_norm, ← dist_eq_norm]; exact hx
  rw [← htr, outerNormal_ball_zero_eq_of_mem_sphere h1 hR hx0]

end BallReducedBoundary

/-! ### 4. Strict Countable Rectifiability and Canonical Approximate Tangent Bridges -/

section CanonicalApproxTangentBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Strict countable `(n - 1)`-rectifiability of the reduced boundary.** For every additive Haar
measure `μ` on `E`, open set `Ω ⊆ E`, and subset `s ⊆ E`, `TauCeti.reducedBoundary μ Ω s` is
strictly countably `(Module.finrank ℝ E - 1)`-rectifiable
(`MeasureTheory.IsCountableLipschitzImage`). -/
theorem isCountableLipschitzImage_reducedBoundary {μ : Measure E} [μ.IsAddHaarMeasure]
    (Ω : Opens E) (s : Set E) :
    MeasureTheory.IsCountableLipschitzImage (finrank ℝ E - 1) (reducedBoundary μ Ω s) :=
  MeasureTheory.isCountableLipschitzImage_iff.mpr (exists_lipschitzWith_cover_reducedBoundary Ω s)

/-- **Almost-everywhere uniqueness and canonical approximate tangent hyperplane of the reduced
boundary.** Whenever `1 ≤ Module.finrank ℝ E`, for `μHE[Module.finrank ℝ E - 1]`-almost every
`x ∈ TauCeti.reducedBoundary volume Ω s`, `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is the unique
approximate tangent `(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s` at `x`
and coincides with `MeasureTheory.approxTangentPlane (Module.finrank ℝ E - 1)
(TauCeti.reducedBoundary volume Ω s) x`. -/
theorem ae_approxTangentPlane_reducedBoundary (h1 : 1 ≤ finrank ℝ E) (Ω : Opens E) (s : Set E) :
    ∀ᵐ x ∂μHE[finrank ℝ E - 1], x ∈ reducedBoundary volume Ω s →
      (∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
          (reducedBoundary volume Ω s) x P →
          P = (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
        MeasureTheory.approxTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x =
          (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have hrect : CountablyRectifiable (finrank ℝ E - 1) (reducedBoundary volume Ω s) :=
    countablyRectifiable_reducedBoundary
  filter_upwards [hrect.ae_unique_isApproximateTangentPlaneAt] with x huniq hx
  have htan := isApproximateTangentPlaneAt_reducedBoundary h1 hx
  have hP : ∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x P → P = (ℝ ∙ outerNormal volume Ω s x)ᗮ :=
    fun P hP ↦ huniq hx P _ hP htan
  exact ⟨hP, MeasureTheory.approxTangentPlane_eq_of_unique htan hP⟩

/-- **Pointwise uniqueness and canonical approximate tangent hyperplane of the reduced boundary in
dimensions `1` and `2`.** Whenever `1 ≤ Module.finrank ℝ E` and `Module.finrank ℝ E ≤ 2`, at *every*
point `x ∈ TauCeti.reducedBoundary volume Ω s`, `(ℝ ∙ TauCeti.outerNormal volume Ω s x)ᗮ` is the
unique approximate tangent `(Module.finrank ℝ E - 1)`-plane of `TauCeti.reducedBoundary volume Ω s`
at `x` and coincides with `MeasureTheory.approxTangentPlane (Module.finrank ℝ E - 1)
(TauCeti.reducedBoundary volume Ω s) x`. -/
theorem approxTangentPlane_reducedBoundary_of_finrank_le_two (h1 : 1 ≤ finrank ℝ E)
    (h2 : finrank ℝ E ≤ 2) {Ω : Opens E} {s : Set E} {x : E}
    (hx : x ∈ reducedBoundary volume Ω s) :
    (∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
        (reducedBoundary volume Ω s) x P →
        P = (ℝ ∙ outerNormal volume Ω s x)ᗮ) ∧
      MeasureTheory.approxTangentPlane (finrank ℝ E - 1) (reducedBoundary volume Ω s) x =
        (ℝ ∙ outerNormal volume Ω s x)ᗮ := by
  have htan := isApproximateTangentPlaneAt_reducedBoundary h1 hx
  have hP : ∀ P, MeasureTheory.IsApproximateTangentPlaneAt (finrank ℝ E - 1)
      (reducedBoundary volume Ω s) x P → P = (ℝ ∙ outerNormal volume Ω s x)ᗮ :=
    fun P hP ↦ hP.unique_of_le_one (by omega) htan
  exact ⟨hP, MeasureTheory.approxTangentPlane_eq_of_unique htan hP⟩

end CanonicalApproxTangentBridges

end TauCeti
