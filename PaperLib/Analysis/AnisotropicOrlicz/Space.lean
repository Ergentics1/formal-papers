module

public import PaperLib.Analysis.AnisotropicOrlicz.GFunction
public import Mathlib.MeasureTheory.Function.AEEqFun

import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Anisotropic Orlicz–Luxemburg Banach Spaces, Hölder Duality, and $L^1$ Embedding

Anisotropic Orlicz modulars `anisoModular φ u μ`, Luxemburg seminorms and norms
`anisoELuxemburgNorm φ u μ` and `anisoLuxemburgNorm φ u μ` associated with a finite-valued
Trudinger $G$-function `φ : E → ℝ` on a real inner product space `E`, the quotient Banach space
`AnisoOrliczSpace E φ μ` over `α →ₘ[μ] E` with unconditional Riesz–Fischer completeness,
anisotropic Orlicz–Hölder duality, continuous embedding into $L^1$ on finite-measure sets, and
bounded finite-measure-support membership and indicator constructors.

## Main declarations

* `MeasureTheory.anisoModular`, `MeasureTheory.anisoELuxemburgNorm`,
  `MeasureTheory.anisoLuxemburgNorm`, `MeasureTheory.MemAnisoOrlicz`,
  `MeasureTheory.anisoLuxemburgNorm_smul`, `MeasureTheory.anisoLuxemburgNorm_add_le`,
  `MeasureTheory.anisoLuxemburgNorm_eq_zero_iff_ae_eq_zero`,
  `MeasureTheory.anisoLuxemburgNorm_le_one_iff`,
  `MeasureTheory.anisoModular_div_anisoLuxemburgNorm_le_one`,
  `MeasureTheory.anisoLuxemburgNorm_le_integral_add_one`,
  `MeasureTheory.anisoLuxemburgNorm_le_of_ae_le_add`.
* `MeasureTheory.AnisoOrliczSpace`, `MeasureTheory.MemAnisoOrlicz.toAnisoOrliczSpace`,
  `MeasureTheory.AnisoOrliczSpace.instNormedAddCommGroup`,
  `MeasureTheory.AnisoOrliczSpace.instNormedSpace`,
  `MeasureTheory.AnisoOrliczSpace.instCompleteSpace`,
  `MeasureTheory.AnisoOrliczSpace.integrable_inner`,
  `MeasureTheory.AnisoOrliczSpace.abs_integral_inner_le`,
  `MeasureTheory.AnisoOrliczSpace.integrableOn_of_measure_ne_top`,
  `MeasureTheory.AnisoOrliczSpace.setIntegral_norm_le`,
  `MeasureTheory.memAnisoOrlicz_of_bdd_support`,
  `MeasureTheory.memAnisoOrlicz_indicatorConst`,
  `MeasureTheory.AnisoOrliczSpace.indicatorConst`,
  `MeasureTheory.nontrivial_anisoOrliczSpace_quadratic`,
  `MeasureTheory.not_memAnisoOrlicz_const_one_volume`.
-/

open Bornology Filter Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace MeasureTheory

public noncomputable section

section AnisoModularAndNorm

variable {α E : Type*} [MeasurableSpace α]

/-- The anisotropic Orlicz modular `∫⁻ x, ENNReal.ofReal (φ (u x)) ∂μ` of `u : α → E` with respect
to `φ : E → ℝ`. -/
def anisoModular (φ : E → ℝ) (u : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (φ (u x)) ∂μ

theorem anisoModular_def (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoModular φ u μ = ∫⁻ x, ENNReal.ofReal (φ (u x)) ∂μ := by rfl

theorem anisoModular_apply (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoModular φ u μ = ∫⁻ x, ENNReal.ofReal (φ (u x)) ∂μ := by rfl

/-- Almost-everywhere equal functions have identical anisotropic Orlicz modulars. -/
theorem anisoModular_congr_ae {φ : E → ℝ} {u v : α → E} {μ : Measure α} (huv : u =ᵐ[μ] v) :
    anisoModular φ u μ = anisoModular φ v μ :=
  lintegral_congr_ae (huv.mono fun _ h ↦ by simp [h])

/-- The anisotropic Orlicz modular of `0` vanishes whenever `φ 0 = 0`. -/
theorem anisoModular_zero [Zero E] {φ : E → ℝ} (hφ0 : φ 0 = 0) (μ : Measure α) :
    anisoModular φ (0 : α → E) μ = 0 := by
  simp [anisoModular_apply, hφ0]

/-- Evenness of `φ` yields negation invariance of `anisoModular`. -/
theorem anisoModular_neg [Neg E] {φ : E → ℝ} (hφ_neg : ∀ x, φ (-x) = φ x) (u : α → E)
    (μ : Measure α) : anisoModular φ (-u) μ = anisoModular φ u μ :=
  lintegral_congr fun x ↦ by simp [hφ_neg (u x)]

section GFunctionModular

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Star-shaped scaling bound for `anisoModular`: if `0 ≤ t ≤ 1`, then
`anisoModular φ (fun x ↦ t • u x) μ ≤ ENNReal.ofReal t * anisoModular φ u μ`. -/
theorem anisoModular_smul_le_of_le_one {φ : E → ℝ} (hφ : IsRealGFunction φ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (u : α → E) (μ : Measure α) :
    anisoModular φ (fun x ↦ t • u x) μ ≤ ENNReal.ofReal t * anisoModular φ u μ := by
  rw [anisoModular_apply, anisoModular_apply, ← lintegral_const_mul']
  · refine lintegral_mono fun x ↦ ?_
    rw [← ENNReal.ofReal_mul ht0]
    exact ENNReal.ofReal_le_ofReal (hφ.smul_le_of_le_one ht0 ht1 (u x))
  · exact ENNReal.ofReal_ne_top

/-- Monotonicity of `anisoModular` along nonnegative scalar dilations `0 ≤ s ≤ t`. -/
theorem anisoModular_monotone_smul {φ : E → ℝ} (hφ : IsRealGFunction φ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (u : α → E) (μ : Measure α) :
    anisoModular φ (fun x ↦ s • u x) μ ≤ anisoModular φ (fun x ↦ t • u x) μ := by
  rcases eq_or_lt_of_le (hs.trans hst) with rfl | ht_pos
  · have hs0 : s = 0 := le_antisymm hst hs
    simp [hs0]
  have hdiv0 : 0 ≤ s / t := div_nonneg hs ht_pos.le
  have hdiv1 : s / t ≤ 1 := (div_le_one ht_pos).2 hst
  have hrew : (fun x ↦ s • u x) = (fun x ↦ (s / t) • (t • u x)) := by
    ext x; rw [smul_smul, div_mul_cancel₀ _ ht_pos.ne']
  rw [hrew]
  refine (anisoModular_smul_le_of_le_one hφ hdiv0 hdiv1 (fun x ↦ t • u x) μ).trans ?_
  exact mul_le_of_le_one_left zero_le (ENNReal.ofReal_le_one.2 hdiv1)

/-- Convexity of `anisoModular`: for `a, b ≥ 0` with `a + b = 1` and `AEStronglyMeasurable u μ`,
`anisoModular φ (a • u + b • v) μ ≤ ENNReal.ofReal a * anisoModular φ u μ +
ENNReal.ofReal b * anisoModular φ v μ`. -/
theorem anisoModular_convex {φ : E → ℝ} (hφ : IsRealGFunction φ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) {u v : α → E} {μ : Measure α}
    (hu : AEStronglyMeasurable u μ) :
    anisoModular φ (fun x ↦ a • u x + b • v x) μ ≤
      ENNReal.ofReal a * anisoModular φ u μ + ENNReal.ofReal b * anisoModular φ v μ := by
  have hu_am : AEMeasurable (fun x ↦ ENNReal.ofReal a * ENNReal.ofReal (φ (u x))) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.continuous.comp_aestronglyMeasurable hu).aemeasurable).const_mul _
  calc
    anisoModular φ (fun x ↦ a • u x + b • v x) μ
      ≤ ∫⁻ x, (ENNReal.ofReal a * ENNReal.ofReal (φ (u x)) +
          ENNReal.ofReal b * ENNReal.ofReal (φ (v x))) ∂μ := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ENNReal.ofReal_mul ha, ← ENNReal.ofReal_mul hb,
          ← ENNReal.ofReal_add (mul_nonneg ha (hφ.nonneg _)) (mul_nonneg hb (hφ.nonneg _))]
        exact ENNReal.ofReal_le_ofReal (hφ.convexOn.2 (mem_univ _) (mem_univ _) ha hb hab)
    _ = ENNReal.ofReal a * anisoModular φ u μ + ENNReal.ofReal b * anisoModular φ v μ := by
        rw [lintegral_add_left' hu_am,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        rfl

/-- The extended-real anisotropic Luxemburg seminorm `‖u‖_{φ, ∞} ∈ [0, ∞]`. -/
def anisoELuxemburgNorm (φ : E → ℝ) (u : α → E) (μ : Measure α) : ℝ≥0∞ :=
  ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ ≤ 1), (r : ℝ≥0∞)

theorem anisoELuxemburgNorm_def (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoELuxemburgNorm φ u μ =
      ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ ≤ 1), (r : ℝ≥0∞) :=
  by rfl

theorem anisoELuxemburgNorm_apply (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoELuxemburgNorm φ u μ =
      ⨅ (r : ℝ≥0) (_ : 0 < r) (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ ≤ 1), (r : ℝ≥0∞) :=
  by rfl

/-- Almost-everywhere equal functions have identical extended Luxemburg seminorms. -/
theorem anisoELuxemburgNorm_congr_ae {φ : E → ℝ} {u v : α → E} {μ : Measure α} (huv : u =ᵐ[μ] v) :
    anisoELuxemburgNorm φ u μ = anisoELuxemburgNorm φ v μ := by
  simp only [anisoELuxemburgNorm_apply]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  have hmod : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ =
      anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • v x) μ :=
    anisoModular_congr_ae (huv.mono fun _ h ↦ by simp [h])
  rw [hmod]

/-- The extended Luxemburg seminorm of `0` is `0`. -/
theorem anisoELuxemburgNorm_zero {φ : E → ℝ} (hφ0 : φ 0 = 0) (μ : Measure α) :
    anisoELuxemburgNorm φ (0 : α → E) μ = 0 := by
  refine le_antisymm ?_ zero_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add, anisoELuxemburgNorm_apply]
  refine (iInf_le _ ε).trans ((iInf_le _ hε).trans (iInf_le _ ?_))
  simp [anisoModular_apply, hφ0]

/-- Negation invariance of `anisoELuxemburgNorm` for even `φ`. -/
theorem anisoELuxemburgNorm_neg {φ : E → ℝ} (hφ_neg : ∀ x, φ (-x) = φ x) (u : α → E)
    (μ : Measure α) : anisoELuxemburgNorm φ (-u) μ = anisoELuxemburgNorm φ u μ := by
  simp only [anisoELuxemburgNorm_apply]
  refine iInf_congr fun r ↦ iInf_congr fun _ ↦ ?_
  have hmod : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • (-u) x) μ =
      anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ := by
    refine lintegral_congr fun x ↦ ?_
    simp [smul_neg, hφ_neg]
  rw [hmod]

/-- Characterization of `anisoELuxemburgNorm φ u μ ≤ r` for positive `r : ℝ≥0` via Fatou's lemma. -/
theorem anisoELuxemburgNorm_le_coe_iff {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E}
    {μ : Measure α} (hu : AEStronglyMeasurable u μ) {r : ℝ≥0} (hr : 0 < r) :
    anisoELuxemburgNorm φ u μ ≤ (r : ℝ≥0∞) ↔
      anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • u x) μ ≤ 1 := by
  refine ⟨fun hle ↦ ?_, fun hmod ↦ ?_⟩
  · have hstep : ∀ k : ℕ,
        anisoModular φ (fun x ↦ ((r + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ)⁻¹ • u x) μ ≤ 1 := by
      intro k
      set rk : ℝ≥0 := r + 1 / ((k : ℝ≥0) + 1)
      have hlt : anisoELuxemburgNorm φ u μ < (rk : ℝ≥0∞) := by
        refine hle.trans_lt (ENNReal.coe_lt_coe.2 ?_)
        exact lt_add_of_pos_right r (by positivity)
      rw [anisoELuxemburgNorm_apply] at hlt
      obtain ⟨r', hr'⟩ := iInf_lt_iff.1 hlt
      obtain ⟨hr'_pos, hr'⟩ := iInf_lt_iff.1 hr'
      obtain ⟨hmod', hr'_lt⟩ := iInf_lt_iff.1 hr'
      have hinv_le : ((rk : ℝ))⁻¹ ≤ (r' : ℝ)⁻¹ :=
        inv_anti₀ (NNReal.coe_pos.2 hr'_pos) (NNReal.coe_le_coe.2 (ENNReal.coe_lt_coe.1 hr'_lt).le)
      exact (anisoModular_monotone_smul hφ (by positivity) hinv_le u μ).trans hmod'
    let fn : ℕ → α → ℝ≥0∞ := fun k x ↦
      ENNReal.ofReal (φ (((r + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ)⁻¹ • u x))
    have hmeas : ∀ k, AEMeasurable (fn k) μ := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ.continuous.comp_aestronglyMeasurable (hu.const_smul _)).aemeasurable
    have hlim : ∀ x, Tendsto (fun k ↦ fn k x) atTop
        (𝓝 (ENNReal.ofReal (φ ((r : ℝ)⁻¹ • u x)))) := fun x ↦ by
      have hseq : Tendsto (fun k : ℕ ↦ (r : ℝ) + (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 (r : ℝ)) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hinv : Tendsto (fun k : ℕ ↦ ((r + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ)⁻¹) atTop
          (𝓝 (r : ℝ)⁻¹) := by
        have hseq' : Tendsto (fun k : ℕ ↦ ((r + 1 / ((k : ℝ≥0) + 1) : ℝ≥0) : ℝ)) atTop
            (𝓝 (r : ℝ)) := by
          simpa only [NNReal.coe_add, NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast] using hseq
        exact hseq'.inv₀ (NNReal.coe_pos.2 hr).ne'
      exact (ENNReal.continuous_ofReal.tendsto _).comp
        ((hφ.continuous.tendsto _).comp (Tendsto.smul_const hinv (u x)))
    rw [anisoModular_apply]
    have hpt : (fun x ↦ ENNReal.ofReal (φ ((r : ℝ)⁻¹ • u x))) =
        fun x ↦ Filter.liminf (fun k ↦ fn k x) atTop :=
      funext fun x ↦ (hlim x).liminf_eq.symm
    rw [hpt]
    exact (lintegral_liminf_le' hmeas).trans
      (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hstep).frequently)
  · rw [anisoELuxemburgNorm_apply]
    exact (iInf_le _ r).trans ((iInf_le _ hr).trans (iInf_le _ hmod))

/-- Real-scalar version of `anisoELuxemburgNorm_le_coe_iff` for `0 < R`. -/
theorem anisoELuxemburgNorm_le_ofReal_iff {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E}
    {μ : Measure α} (hu : AEStronglyMeasurable u μ) {R : ℝ} (hR : 0 < R) :
    anisoELuxemburgNorm φ u μ ≤ ENNReal.ofReal R ↔
      anisoModular φ (fun x ↦ R⁻¹ • u x) μ ≤ 1 := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hr : 0 < r := hR
  rw [ENNReal.ofReal_eq_coe_nnreal hR.le]
  exact anisoELuxemburgNorm_le_coe_iff hφ hu hr

/-- Positive homogeneity of `anisoELuxemburgNorm`:
`‖c • u‖_{φ, ∞} = ENNReal.ofReal |c| * ‖u‖_{φ, ∞}`. -/
theorem anisoELuxemburgNorm_smul {φ : E → ℝ} (hφ : IsRealGFunction φ) (c : ℝ) (u : α → E)
    (μ : Measure α) :
    anisoELuxemburgNorm φ (c • u) μ = ENNReal.ofReal |c| * anisoELuxemburgNorm φ u μ := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [abs_zero, ENNReal.ofReal_zero, zero_mul, zero_smul]
    exact anisoELuxemburgNorm_zero hφ.map_zero μ
  have hc_pos : 0 < |c| := abs_pos.2 hc
  let ac : ℝ≥0 := ⟨|c|, hc_pos.le⟩
  have hac_pos : 0 < ac := hc_pos
  have hac_ne0 : (ac : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.2 hac_pos.ne'
  have hmod_eq : ∀ r : ℝ≥0,
      anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • (c • u) x) μ =
        anisoModular φ (fun x ↦ ((r / ac : ℝ≥0) : ℝ)⁻¹ • u x) μ := fun r ↦ by
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.smul_apply, smul_smul, NNReal.coe_div]
    rcases le_total 0 c with hcp | hcn
    · have hac_val : (ac : ℝ) = c := abs_of_nonneg hcp
      rw [hac_val]; congr 2; field_simp [hc]
    · have hac_val : (ac : ℝ) = -c := abs_of_nonpos hcn
      have hneg : ((r : ℝ)⁻¹ * c) • u x = -((((r : ℝ) / (-c))⁻¹) • u x) := by
        rw [← neg_smul]; congr 1; field_simp [hc]
      rw [hac_val, hneg, hφ.map_neg]
  rw [ENNReal.ofReal_eq_coe_nnreal hc_pos.le]
  change anisoELuxemburgNorm φ (c • u) μ = (ac : ℝ≥0∞) * anisoELuxemburgNorm φ u μ
  refine le_antisymm ?_ ?_
  · rw [← ENNReal.inv_mul_le_iff hac_ne0 ENNReal.coe_ne_top]
    have hmul_inf : (ac : ℝ≥0∞)⁻¹ * anisoELuxemburgNorm φ (c • u) μ =
        ⨅ (r : ℝ≥0), (ac : ℝ≥0∞)⁻¹ * ⨅ (_ : 0 < r),
          ⨅ (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • (c • u) x) μ ≤ 1), (r : ℝ≥0∞) := by
      rw [anisoELuxemburgNorm_apply,
        ENNReal.mul_iInf_of_ne (ENNReal.inv_ne_zero.2 ENNReal.coe_ne_top)
          (ENNReal.inv_ne_top.2 hac_ne0)]
    rw [hmul_inf, anisoELuxemburgNorm_apply]
    refine le_iInf fun r ↦ le_iInf fun hr ↦ le_iInf fun hmod ↦ ?_
    have hmul_pos : 0 < ac * r := mul_pos hac_pos hr
    have hmod' : anisoModular φ (fun x ↦ ((ac * r : ℝ≥0) : ℝ)⁻¹ • (c • u) x) μ ≤ 1 := by
      rwa [hmod_eq, mul_div_cancel_left₀ _ hac_pos.ne']
    have hle := (iInf_le (fun r : ℝ≥0 ↦ (ac : ℝ≥0∞)⁻¹ * ⨅ (_ : 0 < r),
        ⨅ (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • (c • u) x) μ ≤ 1), (r : ℝ≥0∞)) (ac * r)).trans
      (mul_le_mul_of_nonneg_left ((iInf_le _ hmul_pos).trans (iInf_le _ hmod')) zero_le)
    refine hle.trans_eq ?_
    rw [ENNReal.coe_mul, ← mul_assoc, ENNReal.inv_mul_cancel hac_ne0 ENNReal.coe_ne_top, one_mul]
  · rw [anisoELuxemburgNorm_apply, ENNReal.mul_iInf_of_ne hac_ne0 ENNReal.coe_ne_top]
    refine le_iInf fun r ↦ ?_
    have hmul : (ac : ℝ≥0∞) * anisoELuxemburgNorm φ u μ ≤
        ⨅ (_ : 0 < r), ⨅ (_ : anisoModular φ (fun x ↦ (r : ℝ)⁻¹ • (c • u) x) μ ≤ 1),
          (r : ℝ≥0∞) := by
      refine le_iInf fun hr ↦ le_iInf fun hmod ↦ ?_
      have hdiv_pos : 0 < r / ac := div_pos hr hac_pos
      have hmod' : anisoModular φ (fun x ↦ ((r / ac : ℝ≥0) : ℝ)⁻¹ • u x) μ ≤ 1 := by
        rwa [← hmod_eq]
      have hle : anisoELuxemburgNorm φ u μ ≤ ((r / ac : ℝ≥0) : ℝ≥0∞) := by
        rw [anisoELuxemburgNorm_apply]
        exact iInf_le_of_le (r / ac) (iInf_le_of_le hdiv_pos (iInf_le_of_le hmod' le_rfl))
      have hmul' := mul_le_mul_of_nonneg_left hle (zero_le (a := (ac : ℝ≥0∞)))
      rwa [← ENNReal.coe_mul, mul_div_cancel₀ _ hac_pos.ne'] at hmul'
    simpa only [anisoELuxemburgNorm_apply, ENNReal.mul_iInf_of_ne hac_ne0 ENNReal.coe_ne_top] using
      hmul

/-- Subadditivity of `anisoELuxemburgNorm` for `AEStronglyMeasurable` functions. -/
theorem anisoELuxemburgNorm_add_le {φ : E → ℝ} (hφ : IsRealGFunction φ) {u v : α → E}
    {μ : Measure α} (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    anisoELuxemburgNorm φ (u + v) μ ≤ anisoELuxemburgNorm φ u μ + anisoELuxemburgNorm φ v μ := by
  rcases eq_or_ne (anisoELuxemburgNorm φ u μ) ⊤ with hut | hut
  · rw [hut, top_add]; exact le_top
  rcases eq_or_ne (anisoELuxemburgNorm φ v μ) ⊤ with hvt | hvt
  · rw [hvt, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set ε₂ : ℝ≥0 := ε / 2
  have hε₂ : 0 < ε₂ := half_pos hε
  let ru : ℝ≥0 := (anisoELuxemburgNorm φ u μ).toNNReal + ε₂
  let rv : ℝ≥0 := (anisoELuxemburgNorm φ v μ).toNNReal + ε₂
  have hru_pos : 0 < ru := add_pos_of_nonneg_of_pos zero_le hε₂
  have hrv_pos : 0 < rv := add_pos_of_nonneg_of_pos zero_le hε₂
  have hru_ge : anisoELuxemburgNorm φ u μ ≤ (ru : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hut, ENNReal.coe_le_coe]; exact le_add_of_nonneg_right zero_le
  have hrv_ge : anisoELuxemburgNorm φ v μ ≤ (rv : ℝ≥0∞) := by
    rw [← ENNReal.coe_toNNReal hvt, ENNReal.coe_le_coe]; exact le_add_of_nonneg_right zero_le
  have hmod_u := (anisoELuxemburgNorm_le_coe_iff hφ hu hru_pos).1 hru_ge
  have hmod_v := (anisoELuxemburgNorm_le_coe_iff hφ hv hrv_pos).1 hrv_ge
  have hsum_pos : 0 < (ru : ℝ) + (rv : ℝ) := add_pos (NNReal.coe_pos.2 hru_pos)
    (NNReal.coe_pos.2 hrv_pos)
  let a : ℝ := (ru : ℝ) / ((ru : ℝ) + (rv : ℝ))
  let b : ℝ := (rv : ℝ) / ((ru : ℝ) + (rv : ℝ))
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  have hab : a + b = 1 := by dsimp [a, b]; field_simp [hsum_pos.ne']
  have hcomb : (fun x ↦ ((ru + rv : ℝ≥0) : ℝ)⁻¹ • (u + v) x) =
      (fun x ↦ a • ((ru : ℝ)⁻¹ • u x) + b • ((rv : ℝ)⁻¹ • v x)) := by
    ext x
    simp only [Pi.add_apply, NNReal.coe_add, smul_add, smul_smul]
    congr 1
    · congr 1; dsimp [a]; field_simp [hsum_pos.ne', (NNReal.coe_pos.2 hru_pos).ne']
    · congr 1; dsimp [b]; field_simp [hsum_pos.ne', (NNReal.coe_pos.2 hrv_pos).ne']
  have hmod_sum : anisoModular φ (fun x ↦ ((ru + rv : ℝ≥0) : ℝ)⁻¹ • (u + v) x) μ ≤ 1 := by
    rw [hcomb]
    refine (anisoModular_convex hφ ha hb hab (hu.const_smul _)).trans ?_
    calc
      ENNReal.ofReal a * anisoModular φ (fun x ↦ (ru : ℝ)⁻¹ • u x) μ +
          ENNReal.ofReal b * anisoModular φ (fun x ↦ (rv : ℝ)⁻¹ • v x) μ
        ≤ ENNReal.ofReal a * 1 + ENNReal.ofReal b * 1 := by gcongr
      _ = 1 := by
          rw [mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hle_sum := (anisoELuxemburgNorm_le_coe_iff hφ (hu.add hv)
    (add_pos hru_pos hrv_pos)).2 hmod_sum
  refine hle_sum.trans_eq ?_
  rw [ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_toNNReal hut,
    ENNReal.coe_toNNReal hvt]
  have hε_eq : (ε₂ : ℝ≥0∞) + (ε₂ : ℝ≥0∞) = (ε : ℝ≥0∞) := by
    rw [← ENNReal.coe_add, add_halves]
  calc
    anisoELuxemburgNorm φ u μ + (ε₂ : ℝ≥0∞) + (anisoELuxemburgNorm φ v μ + (ε₂ : ℝ≥0∞))
      = anisoELuxemburgNorm φ u μ + anisoELuxemburgNorm φ v μ +
          ((ε₂ : ℝ≥0∞) + (ε₂ : ℝ≥0∞)) := by ac_rfl
    _ = anisoELuxemburgNorm φ u μ + anisoELuxemburgNorm φ v μ + (ε : ℝ≥0∞) := by rw [hε_eq]

/-- Definiteness of `anisoELuxemburgNorm`: `‖u‖_{φ, ∞} = 0` if and only if `u =ᵐ[μ] 0`. -/
theorem anisoELuxemburgNorm_eq_zero_iff_ae_eq_zero {φ : E → ℝ} (hφ : IsRealGFunction φ)
    {u : α → E} {μ : Measure α} (hu : AEStronglyMeasurable u μ) :
    anisoELuxemburgNorm φ u μ = 0 ↔ u =ᵐ[μ] 0 := by
  refine ⟨fun h0 ↦ ?_, fun hae ↦ ?_⟩
  · have hmod_k : ∀ k : ℕ, anisoModular φ (fun x ↦ ((k : ℝ) + 1) • u x) μ ≤ 1 := by
      intro k
      let rk : ℝ≥0 := 1 / ((k : ℝ≥0) + 1)
      have hrk_pos : 0 < rk := by positivity
      have hle : anisoELuxemburgNorm φ u μ ≤ (rk : ℝ≥0∞) := by rw [h0]; exact zero_le
      have h1 := (anisoELuxemburgNorm_le_coe_iff hφ hu hrk_pos).1 hle
      simpa [rk] using h1
    let fn : ℕ → α → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (φ (((k : ℝ) + 1) • u x))
    have hmeas : ∀ k, AEMeasurable (fn k) μ := fun k ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ.continuous.comp_aestronglyMeasurable (hu.const_smul _)).aemeasurable
    have hliminf_le : ∫⁻ x, Filter.liminf (fun k ↦ fn k x) atTop ∂μ ≤ 1 :=
      (lintegral_liminf_le' hmeas).trans
        (Filter.liminf_le_of_frequently_le' (Eventually.of_forall hmod_k).frequently)
    filter_upwards [ae_lt_top' (AEMeasurable.liminf hmeas)
      (hliminf_le.trans_lt ENNReal.one_lt_top).ne] with x hx
    by_contra hux
    have hux_pos : 0 < ‖u x‖ := norm_pos_iff.2 hux
    have hcob : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) • u x) atTop (cobounded E) := by
      rw [← comap_norm_atTop (E := E), Filter.tendsto_comap_iff]
      have ht1 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ‖u x‖) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hux_pos
      refine ht1.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (k : ℝ) + 1)]
    have hlim_top : Tendsto (fun k ↦ fn k x) atTop (𝓝 ⊤) := by
      rw [ENNReal.tendsto_nhds_top_iff_nnreal]
      intro M
      filter_upwards [(hφ.tendsto_cobounded.comp hcob).eventually_gt_atTop (M : ℝ)] with k hk
      exact ENNReal.coe_lt_ofReal.2 hk
    rw [hlim_top.liminf_eq] at hx
    exact lt_irrefl ⊤ hx
  · rw [anisoELuxemburgNorm_congr_ae hae, anisoELuxemburgNorm_zero hφ.map_zero]

/-- The real-valued anisotropic Luxemburg seminorm `‖u‖_φ = (‖u‖_{φ, ∞}).toReal`. -/
def anisoLuxemburgNorm (φ : E → ℝ) (u : α → E) (μ : Measure α) : ℝ :=
  (anisoELuxemburgNorm φ u μ).toReal

theorem anisoLuxemburgNorm_def (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoLuxemburgNorm φ u μ = (anisoELuxemburgNorm φ u μ).toReal := by rfl

theorem anisoLuxemburgNorm_apply (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    anisoLuxemburgNorm φ u μ = (anisoELuxemburgNorm φ u μ).toReal := by rfl

/-- Membership predicate `MemAnisoOrlicz φ u μ`: `u` is `μ`-a.e. strongly measurable and has
finite extended Luxemburg seminorm. -/
def MemAnisoOrlicz (φ : E → ℝ) (u : α → E) (μ : Measure α) : Prop :=
  AEStronglyMeasurable u μ ∧ anisoELuxemburgNorm φ u μ < ⊤

theorem memAnisoOrlicz_def (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    MemAnisoOrlicz φ u μ = (AEStronglyMeasurable u μ ∧ anisoELuxemburgNorm φ u μ < ⊤) := by rfl

theorem memAnisoOrlicz_iff {φ : E → ℝ} {u : α → E} {μ : Measure α} :
    MemAnisoOrlicz φ u μ ↔ AEStronglyMeasurable u μ ∧ anisoELuxemburgNorm φ u μ < ⊤ := by rfl

theorem MemAnisoOrlicz.aestronglyMeasurable {φ : E → ℝ} {u : α → E} {μ : Measure α}
    (hu : MemAnisoOrlicz φ u μ) : AEStronglyMeasurable u μ := hu.1

theorem MemAnisoOrlicz.anisoELuxemburgNorm_lt_top {φ : E → ℝ} {u : α → E} {μ : Measure α}
    (hu : MemAnisoOrlicz φ u μ) : anisoELuxemburgNorm φ u μ < ⊤ := hu.2

theorem MemAnisoOrlicz.anisoELuxemburgNorm_ne_top {φ : E → ℝ} {u : α → E} {μ : Measure α}
    (hu : MemAnisoOrlicz φ u μ) : anisoELuxemburgNorm φ u μ ≠ ⊤ := hu.2.ne

/-- Equivalence between finite Luxemburg norm and existence of a rescaling with finite modular. -/
theorem memAnisoOrlicz_iff_exists_anisoModular_lt_top {φ : E → ℝ} (hφ : IsRealGFunction φ)
    {u : α → E} {μ : Measure α} :
    MemAnisoOrlicz φ u μ ↔
      AEStronglyMeasurable u μ ∧ ∃ r > (0 : ℝ), anisoModular φ (fun x ↦ r⁻¹ • u x) μ < ⊤ := by
  refine ⟨fun ⟨hm, hlt⟩ ↦ ⟨hm, ?_⟩, fun ⟨hm, r, hr, hmod⟩ ↦ ⟨hm, ?_⟩⟩
  · rw [anisoELuxemburgNorm_apply] at hlt
    obtain ⟨r, hr⟩ := iInf_lt_iff.1 hlt
    obtain ⟨hr_pos, hr⟩ := iInf_lt_iff.1 hr
    obtain ⟨hmod, _⟩ := iInf_lt_iff.1 hr
    exact ⟨r, NNReal.coe_pos.2 hr_pos, hmod.trans_lt ENNReal.one_lt_top⟩
  · set M : ℝ≥0∞ := anisoModular φ (fun x ↦ r⁻¹ • u x) μ
    rcases le_or_gt M 1 with hM1 | hM1
    · exact ((anisoELuxemburgNorm_le_ofReal_iff hφ hm hr).2 hM1).trans_lt ENNReal.ofReal_lt_top
    · have hM_pos : 0 < M.toReal := ENNReal.toReal_pos (zero_lt_one.trans hM1).ne' hmod.ne
      let t : ℝ := M.toReal⁻¹
      have ht_pos : 0 < t := inv_pos.2 hM_pos
      have ht_le : t ≤ 1 := (inv_le_one₀ hM_pos).2
        (ENNReal.toReal_one.symm.trans_le (ENNReal.toReal_mono hmod.ne hM1.le))
      have hrew : (fun x ↦ (r / t)⁻¹ • u x) = (fun x ↦ t • (r⁻¹ • u x)) := by
        ext x; rw [smul_smul]; congr 1; field_simp [hr.ne', ht_pos.ne']
      have hmod' : anisoModular φ (fun x ↦ (r / t)⁻¹ • u x) μ ≤ 1 := by
        rw [hrew]
        refine (anisoModular_smul_le_of_le_one hφ ht_pos.le ht_le _ μ).trans ?_
        have hM_eq : anisoModular φ (fun x ↦ r⁻¹ • u x) μ = ENNReal.ofReal M.toReal :=
          (ENNReal.ofReal_toReal hmod.ne).symm
        rw [hM_eq, ← ENNReal.ofReal_mul ht_pos.le,
          inv_mul_cancel₀ hM_pos.ne', ENNReal.ofReal_one]
      exact ((anisoELuxemburgNorm_le_ofReal_iff hφ hm (div_pos hr ht_pos)).2 hmod').trans_lt
        ENNReal.ofReal_lt_top

/-- Nonnegativity of `anisoLuxemburgNorm`. -/
theorem anisoLuxemburgNorm_nonneg (φ : E → ℝ) (u : α → E) (μ : Measure α) :
    0 ≤ anisoLuxemburgNorm φ u μ := ENNReal.toReal_nonneg

/-- Almost-everywhere equal functions have identical Luxemburg norms. -/
theorem anisoLuxemburgNorm_congr_ae {φ : E → ℝ} {u v : α → E} {μ : Measure α} (huv : u =ᵐ[μ] v) :
    anisoLuxemburgNorm φ u μ = anisoLuxemburgNorm φ v μ := by
  simp only [anisoLuxemburgNorm_apply, anisoELuxemburgNorm_congr_ae huv]

/-- The Luxemburg norm of `0` is `0`. -/
theorem anisoLuxemburgNorm_zero {φ : E → ℝ} (hφ0 : φ 0 = 0) (μ : Measure α) :
    anisoLuxemburgNorm φ (0 : α → E) μ = 0 := by
  rw [anisoLuxemburgNorm_apply, anisoELuxemburgNorm_zero hφ0, ENNReal.toReal_zero]

/-- Negation invariance of `anisoLuxemburgNorm` for even `φ`. -/
theorem anisoLuxemburgNorm_neg {φ : E → ℝ} (hφ_neg : ∀ x, φ (-x) = φ x) (u : α → E)
    (μ : Measure α) : anisoLuxemburgNorm φ (-u) μ = anisoLuxemburgNorm φ u μ := by
  simp only [anisoLuxemburgNorm_apply, anisoELuxemburgNorm_neg hφ_neg]

/-- Positive homogeneity of `anisoLuxemburgNorm`: `‖c • u‖_φ = |c| * ‖u‖_φ`. -/
theorem anisoLuxemburgNorm_smul {φ : E → ℝ} (hφ : IsRealGFunction φ) (c : ℝ) (u : α → E)
    (μ : Measure α) : anisoLuxemburgNorm φ (c • u) μ = |c| * anisoLuxemburgNorm φ u μ := by
  simp only [anisoLuxemburgNorm_apply, anisoELuxemburgNorm_smul hφ, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Triangle inequality for `anisoLuxemburgNorm` on `MemAnisoOrlicz` functions. -/
theorem anisoLuxemburgNorm_add_le {φ : E → ℝ} (hφ : IsRealGFunction φ) {u v : α → E}
    {μ : Measure α} (hu : MemAnisoOrlicz φ u μ) (hv : MemAnisoOrlicz φ v μ) :
    anisoLuxemburgNorm φ (u + v) μ ≤ anisoLuxemburgNorm φ u μ + anisoLuxemburgNorm φ v μ := by
  simp only [anisoLuxemburgNorm_apply]
  refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hu.anisoELuxemburgNorm_ne_top,
    hv.anisoELuxemburgNorm_ne_top⟩)
    (anisoELuxemburgNorm_add_le hφ hu.aestronglyMeasurable hv.aestronglyMeasurable)).trans_eq ?_
  exact ENNReal.toReal_add hu.anisoELuxemburgNorm_ne_top hv.anisoELuxemburgNorm_ne_top

theorem MemAnisoOrlicz.add {φ : E → ℝ} (hφ : IsRealGFunction φ) {u v : α → E} {μ : Measure α}
    (hu : MemAnisoOrlicz φ u μ) (hv : MemAnisoOrlicz φ v μ) : MemAnisoOrlicz φ (u + v) μ :=
  ⟨hu.1.add hv.1, (anisoELuxemburgNorm_add_le hφ hu.1 hv.1).trans_lt
    (ENNReal.add_lt_top.2 ⟨hu.2, hv.2⟩)⟩

theorem MemAnisoOrlicz.neg {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E} {μ : Measure α}
    (hu : MemAnisoOrlicz φ u μ) : MemAnisoOrlicz φ (-u) μ :=
  ⟨hu.aestronglyMeasurable.neg, by
    rw [anisoELuxemburgNorm_neg hφ.map_neg]
    exact hu.anisoELuxemburgNorm_lt_top⟩

theorem MemAnisoOrlicz.smul {φ : E → ℝ} (hφ : IsRealGFunction φ) (c : ℝ) {u : α → E}
    {μ : Measure α} (hu : MemAnisoOrlicz φ u μ) : MemAnisoOrlicz φ (c • u) μ :=
  ⟨hu.1.const_smul c, by
    rw [anisoELuxemburgNorm_smul hφ]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.2⟩

/-- Definiteness of `anisoLuxemburgNorm` on `MemAnisoOrlicz` functions. -/
theorem anisoLuxemburgNorm_eq_zero_iff_ae_eq_zero {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E}
    {μ : Measure α} (hu : MemAnisoOrlicz φ u μ) :
    anisoLuxemburgNorm φ u μ = 0 ↔ u =ᵐ[μ] 0 := by
  rw [anisoLuxemburgNorm_apply, ENNReal.toReal_eq_zero_iff,
    or_iff_left hu.anisoELuxemburgNorm_ne_top]
  exact anisoELuxemburgNorm_eq_zero_iff_ae_eq_zero hφ hu.aestronglyMeasurable

/-- Unit-ball characterization: `‖u‖_φ ≤ 1 ↔ anisoModular φ u μ ≤ 1` for `MemAnisoOrlicz φ u μ`. -/
theorem anisoLuxemburgNorm_le_one_iff {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E}
    {μ : Measure α} (hu : MemAnisoOrlicz φ u μ) :
    anisoLuxemburgNorm φ u μ ≤ 1 ↔ anisoModular φ u μ ≤ 1 := by
  have h1 : anisoELuxemburgNorm φ u μ ≤ (1 : ℝ≥0) ↔ anisoModular φ u μ ≤ 1 := by
    simpa using anisoELuxemburgNorm_le_coe_iff hφ hu.aestronglyMeasurable zero_lt_one
  rw [← h1, anisoLuxemburgNorm_apply, ← ENNReal.ofReal_le_ofReal_iff zero_le_one,
    ENNReal.ofReal_toReal hu.anisoELuxemburgNorm_ne_top, ENNReal.ofReal_one, ENNReal.coe_one]

/-- Normalization bound: if `u ∈ MemAnisoOrlicz φ` and `‖u‖_φ ≠ 0`, then
`anisoModular φ (fun x ↦ ‖u‖_φ⁻¹ • u x) μ ≤ 1`. -/
theorem anisoModular_div_anisoLuxemburgNorm_le_one {φ : E → ℝ} (hφ : IsRealGFunction φ)
    {u : α → E} {μ : Measure α} (hu : MemAnisoOrlicz φ u μ)
    (hne : anisoLuxemburgNorm φ u μ ≠ 0) :
    anisoModular φ (fun x ↦ (anisoLuxemburgNorm φ u μ)⁻¹ • u x) μ ≤ 1 := by
  have hpos : 0 < anisoLuxemburgNorm φ u μ :=
    lt_of_le_of_ne (anisoLuxemburgNorm_nonneg φ u μ) hne.symm
  refine (anisoELuxemburgNorm_le_ofReal_iff hφ hu.aestronglyMeasurable hpos).1 ?_
  rw [anisoLuxemburgNorm_apply, ENNReal.ofReal_toReal hu.anisoELuxemburgNorm_ne_top]

/-- **Modular-to-norm inequality**: if `u` is `μ`-a.e. strongly measurable and `x ↦ φ (u x)` is
Bochner integrable, then `MemAnisoOrlicz φ u μ` and `‖u‖_φ ≤ ∫ x, φ (u x) ∂μ + 1`. -/
theorem anisoLuxemburgNorm_le_integral_add_one {φ : E → ℝ} (hφ : IsRealGFunction φ) {u : α → E}
    {μ : Measure α} (hu : AEStronglyMeasurable u μ) (hint : Integrable (fun x ↦ φ (u x)) μ) :
    MemAnisoOrlicz φ u μ ∧ anisoLuxemburgNorm φ u μ ≤ ∫ x, φ (u x) ∂μ + 1 := by
  have hint_nn : 0 ≤ ∫ x, φ (u x) ∂μ := integral_nonneg fun x ↦ hφ.nonneg (u x)
  set r : ℝ := ∫ x, φ (u x) ∂μ + 1
  have hr_pos : 0 < r := by linarith
  have hr_ge : 1 ≤ r := by linarith
  have hmod_eq : anisoModular φ u μ = ENNReal.ofReal (∫ x, φ (u x) ∂μ) := by
    rw [anisoModular_apply, ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun x ↦ hφ.nonneg (u x))]
  have hmod_le : anisoModular φ (fun x ↦ r⁻¹ • u x) μ ≤ 1 := by
    refine (anisoModular_smul_le_of_le_one hφ (inv_nonneg.2 hr_pos.le)
      ((inv_le_one₀ hr_pos).2 hr_ge) u μ).trans ?_
    rw [hmod_eq, ← ENNReal.ofReal_mul (inv_nonneg.2 hr_pos.le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      rw [inv_mul_eq_div, div_le_one hr_pos]; dsimp [r]; linarith)
  have he_le : anisoELuxemburgNorm φ u μ ≤ ENNReal.ofReal r :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ hu hr_pos).2 hmod_le
  refine ⟨⟨hu, he_le.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [anisoLuxemburgNorm_apply]
  simpa [hr_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he_le

/-- **Comparison under scaling (`G₁ ≺ G₂`)**: if `φ₁ y ≤ φ₂ (K • y) + C` for all `y : E` with
`K > 0` and `C ≥ 0` on a finite measure space, then `MemAnisoOrlicz φ₂ u μ → MemAnisoOrlicz φ₁ u μ`
and `‖u‖_{φ₁} ≤ K * (C * μ.real Set.univ + 1) * ‖u‖_{φ₂}`. -/
theorem anisoLuxemburgNorm_le_of_ae_le_add {μ : Measure α} [IsFiniteMeasure μ] {φ₁ φ₂ : E → ℝ}
    (hφ₁ : IsRealGFunction φ₁) (hφ₂ : IsRealGFunction φ₂) {K C : ℝ} (hK : 0 < K) (hC : 0 ≤ C)
    (hdom : ∀ y : E, φ₁ y ≤ φ₂ (K • y) + C) {u : α → E} (hu₂ : MemAnisoOrlicz φ₂ u μ) :
    MemAnisoOrlicz φ₁ u μ ∧
      anisoLuxemburgNorm φ₁ u μ ≤ K * (C * μ.real Set.univ + 1) * anisoLuxemburgNorm φ₂ u μ := by
  have hμ_nn : 0 ≤ μ.real Set.univ := ENNReal.toReal_nonneg
  have hscale_pos : 0 < C * μ.real Set.univ + 1 := by positivity
  rcases eq_or_ne (anisoLuxemburgNorm φ₂ u μ) 0 with h0 | hne
  · have hae : u =ᵐ[μ] 0 := (anisoLuxemburgNorm_eq_zero_iff_ae_eq_zero hφ₂ hu₂).1 h0
    have h1_zero : anisoELuxemburgNorm φ₁ u μ = 0 := by
      rw [anisoELuxemburgNorm_congr_ae hae, anisoELuxemburgNorm_zero hφ₁.map_zero]
    refine ⟨⟨hu₂.aestronglyMeasurable, by rw [h1_zero]; exact ENNReal.zero_lt_top⟩, ?_⟩
    rw [anisoLuxemburgNorm_apply, h1_zero, ENNReal.toReal_zero, h0, mul_zero]
  set N₂ : ℝ := anisoLuxemburgNorm φ₂ u μ
  have hN₂_pos : 0 < N₂ := lt_of_le_of_ne (anisoLuxemburgNorm_nonneg φ₂ u μ) hne.symm
  have hmod₂ : anisoModular φ₂ (fun x ↦ N₂⁻¹ • u x) μ ≤ 1 :=
    anisoModular_div_anisoLuxemburgNorm_le_one hφ₂ hu₂ hne
  set R : ℝ := K * (C * μ.real Set.univ + 1) * N₂
  have hR_pos : 0 < R := by positivity
  let t : ℝ := (C * μ.real Set.univ + 1)⁻¹
  have ht_pos : 0 < t := inv_pos.2 hscale_pos
  have ht_le : t ≤ 1 := (inv_le_one₀ hscale_pos).2 (by nlinarith)
  have hrew : (fun x ↦ R⁻¹ • u x) = (fun x ↦ t • ((K * N₂)⁻¹ • u x)) := by
    ext x; rw [smul_smul]; congr 1; dsimp [R, t]; field_simp [hK.ne', hscale_pos.ne', hN₂_pos.ne']
  have hK_cancel : ∀ x, K • ((K * N₂)⁻¹ • u x) = N₂⁻¹ • u x := fun x ↦ by
    rw [smul_smul]; congr 1; field_simp [hK.ne', hN₂_pos.ne']
  have hmod₁_base : anisoModular φ₁ (fun x ↦ (K * N₂)⁻¹ • u x) μ ≤
      ENNReal.ofReal (C * μ.real Set.univ + 1) := by
    calc
      anisoModular φ₁ (fun x ↦ (K * N₂)⁻¹ • u x) μ
        ≤ ∫⁻ x, (ENNReal.ofReal (φ₂ (N₂⁻¹ • u x)) + ENNReal.ofReal C) ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          rw [← ENNReal.ofReal_add (hφ₂.nonneg _) hC]
          refine ENNReal.ofReal_le_ofReal ?_
          simpa only [hK_cancel x] using hdom ((K * N₂)⁻¹ • u x)
      _ = anisoModular φ₂ (fun x ↦ N₂⁻¹ • u x) μ + ENNReal.ofReal C * μ Set.univ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const]; rfl
      _ ≤ 1 + ENNReal.ofReal C * ENNReal.ofReal (μ.real Set.univ) := by
          gcongr
          rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)]
      _ = ENNReal.ofReal (C * μ.real Set.univ + 1) := by
          rw [add_comm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_one,
            ← ENNReal.ofReal_add (mul_nonneg hC hμ_nn) zero_le_one]
  have hmod₁ : anisoModular φ₁ (fun x ↦ R⁻¹ • u x) μ ≤ 1 := by
    rw [hrew]
    refine (anisoModular_smul_le_of_le_one hφ₁ ht_pos.le ht_le _ μ).trans ?_
    refine (mul_le_mul_of_nonneg_left hmod₁_base zero_le).trans ?_
    rw [← ENNReal.ofReal_mul ht_pos.le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by
      dsimp [t]; rw [inv_mul_cancel₀ hscale_pos.ne'])
  have he₁ : anisoELuxemburgNorm φ₁ u μ ≤ ENNReal.ofReal R :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ₁ hu₂.aestronglyMeasurable hR_pos).2 hmod₁
  refine ⟨⟨hu₂.aestronglyMeasurable, he₁.trans_lt ENNReal.ofReal_lt_top⟩, ?_⟩
  rw [anisoLuxemburgNorm_apply]
  simpa [R, hR_pos.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he₁

end GFunctionModular

end AnisoModularAndNorm

section AnisoOrliczBanachSpace

variable {α : Type*} [MeasurableSpace α]

/-- The quotient **anisotropic Orlicz–Luxemburg space** `AnisoOrliczSpace E φ μ` of `μ`-a.e.
equivalence classes in `α →ₘ[μ] E` with finite extended Luxemburg norm `‖f‖_{φ, ∞} < ∞`. -/
def AnisoOrliczSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (φ : E → ℝ) [hφ : Fact (IsRealGFunction φ)] (μ : Measure α := by volume_tac) :
    AddSubgroup (α →ₘ[μ] E) where
  carrier := {f | anisoELuxemburgNorm φ f μ < ∞}
  zero_mem' := by
    rw [Set.mem_ofPred_eq, anisoELuxemburgNorm_congr_ae AEEqFun.coeFn_zero,
      anisoELuxemburgNorm_zero hφ.out.map_zero]
    exact ENNReal.zero_lt_top
  add_mem' {f g} hf hg := by
    rw [Set.mem_ofPred_eq, anisoELuxemburgNorm_congr_ae (AEEqFun.coeFn_add f g)]
    exact (anisoELuxemburgNorm_add_le hφ.out f.aestronglyMeasurable
      g.aestronglyMeasurable).trans_lt (ENNReal.add_lt_top.2 ⟨hf, hg⟩)
  neg_mem' {f} hf := by
    rwa [Set.mem_ofPred_eq, anisoELuxemburgNorm_congr_ae (AEEqFun.coeFn_neg f),
      anisoELuxemburgNorm_neg hφ.out.map_neg]

section QuotientAnisoOrliczSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure α}

/-- Construct an element of `AnisoOrliczSpace E φ μ` from a function satisfying `MemAnisoOrlicz`. -/
def MemAnisoOrlicz.toAnisoOrliczSpace (f : α → E) (hf : MemAnisoOrlicz φ f μ) :
    AnisoOrliczSpace E φ μ :=
  ⟨AEEqFun.mk f hf.aestronglyMeasurable, by
    change anisoELuxemburgNorm φ (AEEqFun.mk f hf.aestronglyMeasurable) μ < ∞
    rw [anisoELuxemburgNorm_congr_ae (AEEqFun.coeFn_mk f hf.aestronglyMeasurable)]
    exact hf.anisoELuxemburgNorm_lt_top⟩

namespace AnisoOrliczSpace

/-- Coercion of an element of `AnisoOrliczSpace E φ μ` to its canonical `AEEqFun` representative. -/
instance instCoeFun : CoeFun (AnisoOrliczSpace E φ μ) (fun _ ↦ α → E) :=
  ⟨fun f ↦ ((f : α →ₘ[μ] E) : α → E)⟩

@[ext high] theorem ext {f g : AnisoOrliczSpace E φ μ} (h : (f : α → E) =ᵐ[μ] g) : f = g := by
  ext; exact h

@[simp, grind =] theorem mem_iff {f : α →ₘ[μ] E} :
    f ∈ AnisoOrliczSpace E φ μ ↔ anisoELuxemburgNorm φ f μ < ∞ := by rfl

theorem eLuxemburgNorm_lt_top (f : AnisoOrliczSpace E φ μ) :
    anisoELuxemburgNorm φ f μ < ∞ := f.prop

theorem eLuxemburgNorm_ne_top (f : AnisoOrliczSpace E φ μ) :
    anisoELuxemburgNorm φ f μ ≠ ∞ := (eLuxemburgNorm_lt_top f).ne

@[fun_prop] protected theorem stronglyMeasurable (f : AnisoOrliczSpace E φ μ) :
    StronglyMeasurable f := f.val.stronglyMeasurable

@[fun_prop] protected theorem aestronglyMeasurable (f : AnisoOrliczSpace E φ μ) :
    AEStronglyMeasurable f μ := f.val.aestronglyMeasurable

protected theorem memAnisoOrlicz (f : AnisoOrliczSpace E φ μ) : MemAnisoOrlicz φ f μ :=
  memAnisoOrlicz_iff.2 ⟨AnisoOrliczSpace.aestronglyMeasurable f, eLuxemburgNorm_lt_top f⟩

theorem coeFn_zero : ⇑(0 : AnisoOrliczSpace E φ μ) =ᵐ[μ] 0 := AEEqFun.coeFn_zero

theorem coeFn_neg (f : AnisoOrliczSpace E φ μ) : ⇑(-f) =ᵐ[μ] -f := AEEqFun.coeFn_neg _

theorem coeFn_add (f g : AnisoOrliczSpace E φ μ) : ⇑(f + g) =ᵐ[μ] f + g := AEEqFun.coeFn_add _ _

theorem coeFn_sub (f g : AnisoOrliczSpace E φ μ) : ⇑(f - g) =ᵐ[μ] f - g := AEEqFun.coeFn_sub _ _

theorem coeFn_finsetSum {ι : Type*} (s : Finset ι) (f : ι → AnisoOrliczSpace E φ μ) :
    ⇑(∑ i ∈ s, f i) =ᵐ[μ] ∑ i ∈ s, ⇑(f i) := by
  simpa using AEEqFun.coeFn_finsetSum s (fun i ↦ (f i : α →ₘ[μ] E))

theorem coeFn_toAnisoOrliczSpace {f : α → E} (hf : MemAnisoOrlicz φ f μ) :
    ⇑(hf.toAnisoOrliczSpace f) =ᵐ[μ] f := AEEqFun.coeFn_mk f hf.aestronglyMeasurable

theorem toAnisoOrliczSpace_congr {f g : α → E} (hf : MemAnisoOrlicz φ f μ)
    (hg : MemAnisoOrlicz φ g μ) (hfg : f =ᵐ[μ] g) :
    hf.toAnisoOrliczSpace f = hg.toAnisoOrliczSpace g :=
  ext <| (coeFn_toAnisoOrliczSpace hf).trans (hfg.trans (coeFn_toAnisoOrliczSpace hg).symm)

@[simp] theorem toAnisoOrliczSpace_eq_iff {f g : α → E} (hf : MemAnisoOrlicz φ f μ)
    (hg : MemAnisoOrlicz φ g μ) :
    hf.toAnisoOrliczSpace f = hg.toAnisoOrliczSpace g ↔ f =ᵐ[μ] g :=
  ⟨fun h ↦ (coeFn_toAnisoOrliczSpace hf).symm.trans
      ((AnisoOrliczSpace.ext_iff.1 h).trans (coeFn_toAnisoOrliczSpace hg)),
    toAnisoOrliczSpace_congr hf hg⟩

@[simp] theorem toAnisoOrliczSpace_coeFn (f : AnisoOrliczSpace E φ μ) :
    (AnisoOrliczSpace.memAnisoOrlicz f).toAnisoOrliczSpace f = f :=
  ext (coeFn_toAnisoOrliczSpace _)

/-- Luxemburg norm on `AnisoOrliczSpace E φ μ`. -/
instance instNorm : Norm (AnisoOrliczSpace E φ μ) where norm f := anisoLuxemburgNorm φ f μ

/-- Nonnegative Luxemburg norm on `AnisoOrliczSpace E φ μ`. -/
instance instNNNorm : NNNorm (AnisoOrliczSpace E φ μ) where
  nnNorm f := ⟨‖f‖, anisoLuxemburgNorm_nonneg φ f μ⟩

/-- Metric distance induced by `anisoLuxemburgNorm` on `AnisoOrliczSpace E φ μ`. -/
instance instDist : Dist (AnisoOrliczSpace E φ μ) where dist f g := ‖-f + g‖

/-- Extended metric distance induced by `anisoELuxemburgNorm` on `AnisoOrliczSpace E φ μ`. -/
instance instEDist : EDist (AnisoOrliczSpace E φ μ) where
  edist f g := anisoELuxemburgNorm φ (-⇑f + ⇑g) μ

theorem norm_def (f : AnisoOrliczSpace E φ μ) : ‖f‖ = anisoLuxemburgNorm φ f μ := by rfl

@[simp] theorem norm_toAnisoOrliczSpace {f : α → E} (hf : MemAnisoOrlicz φ f μ) :
    ‖hf.toAnisoOrliczSpace f‖ = anisoLuxemburgNorm φ f μ := by
  rw [norm_def, anisoLuxemburgNorm_apply, anisoLuxemburgNorm_apply,
    anisoELuxemburgNorm_congr_ae (coeFn_toAnisoOrliczSpace hf)]

theorem eq_zero_iff_ae_eq_zero {f : AnisoOrliczSpace E φ μ} : f = 0 ↔ (f : α → E) =ᵐ[μ] 0 := by
  rw [AnisoOrliczSpace.ext_iff]; exact EventuallyEq.congr_right coeFn_zero

protected theorem edist_dist (f g : AnisoOrliczSpace E φ μ) :
    edist f g = .ofReal (dist f g) := by
  change anisoELuxemburgNorm φ (-⇑f + ⇑g) μ = .ofReal (anisoLuxemburgNorm φ ⇑(-f + g) μ)
  rw [anisoLuxemburgNorm_apply, ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top (-f + g))]
  exact anisoELuxemburgNorm_congr_ae ((coeFn_add (-f) g).trans ((coeFn_neg f).add .rfl)).symm

/-- `AnisoOrliczSpace E φ μ` is a normed abelian group under `anisoLuxemburgNorm`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AnisoOrliczSpace E φ μ) :=
  fast_instance%
  { AddGroupNorm.toNormedAddCommGroup
      { toFun := (norm : AnisoOrliczSpace E φ μ → ℝ)
        map_zero' := by
          rw [norm_def, anisoLuxemburgNorm_apply, anisoELuxemburgNorm_congr_ae coeFn_zero,
            anisoELuxemburgNorm_zero hφ.out.map_zero, ENNReal.toReal_zero]
        neg' := fun f ↦ by
          rw [norm_def, norm_def, anisoLuxemburgNorm_apply, anisoLuxemburgNorm_apply,
            anisoELuxemburgNorm_congr_ae (coeFn_neg f), anisoELuxemburgNorm_neg hφ.out.map_neg]
        add_le' := fun f g ↦ by
          rw [norm_def, norm_def, norm_def, anisoLuxemburgNorm_apply,
            anisoELuxemburgNorm_congr_ae (coeFn_add f g), ← anisoLuxemburgNorm_apply]
          exact anisoLuxemburgNorm_add_le hφ.out
            (AnisoOrliczSpace.memAnisoOrlicz f) (AnisoOrliczSpace.memAnisoOrlicz g)
        eq_zero_of_map_eq_zero' := fun f hf ↦ eq_zero_iff_ae_eq_zero.2
          ((anisoLuxemburgNorm_eq_zero_iff_ae_eq_zero hφ.out
            (AnisoOrliczSpace.memAnisoOrlicz f)).1 hf) } with
    edist := edist, edist_dist := AnisoOrliczSpace.edist_dist }

theorem enorm_def (f : AnisoOrliczSpace E φ μ) : ‖f‖ₑ = anisoELuxemburgNorm φ f μ := by
  rw [← ofReal_norm, norm_def, anisoLuxemburgNorm_apply,
    ENNReal.ofReal_toReal (eLuxemburgNorm_ne_top f)]

end AnisoOrliczSpace

/-- Real scalar multiplication on `AnisoOrliczSpace E φ μ` inherited from `α →ₘ[μ] E`. -/
instance AnisoOrliczSpace.instSMul : SMul ℝ (AnisoOrliczSpace E φ μ) where
  smul k f := ⟨k • (f : α →ₘ[μ] E), by
    change anisoELuxemburgNorm φ ⇑(k • (f : α →ₘ[μ] E)) μ < ∞
    rw [anisoELuxemburgNorm_congr_ae (AEEqFun.coeFn_smul k (f : α →ₘ[μ] E)),
      anisoELuxemburgNorm_smul hφ.out]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (AnisoOrliczSpace.eLuxemburgNorm_lt_top f)⟩

namespace AnisoOrliczSpace

theorem coeFn_smul (k : ℝ) (f : AnisoOrliczSpace E φ μ) : ⇑(k • f) =ᵐ[μ] k • ⇑f :=
  AEEqFun.coeFn_smul k (f : α →ₘ[μ] E)

/-- Real vector space structure on `AnisoOrliczSpace E φ μ`. -/
instance instModule : Module ℝ (AnisoOrliczSpace E φ μ) where
  one_smul f := Subtype.ext (one_smul ℝ (f : α →ₘ[μ] E))
  mul_smul a b f := Subtype.ext (mul_smul a b (f : α →ₘ[μ] E))
  smul_zero a := Subtype.ext (smul_zero a)
  smul_add a f g := Subtype.ext (smul_add a (f : α →ₘ[μ] E) (g : α →ₘ[μ] E))
  add_smul a b f := Subtype.ext (add_smul a b (f : α →ₘ[μ] E))
  zero_smul f := Subtype.ext (zero_smul ℝ (f : α →ₘ[μ] E))

/-- `AnisoOrliczSpace E φ μ` is a normed real vector space. -/
instance instNormedSpace : NormedSpace ℝ (AnisoOrliczSpace E φ μ) where
  norm_smul_le k f := by
    rw [norm_def, norm_def, anisoLuxemburgNorm_apply,
      anisoELuxemburgNorm_congr_ae (coeFn_smul k f), ← anisoLuxemburgNorm_apply]
    exact (anisoLuxemburgNorm_smul hφ.out k (⇑f) μ).le

end AnisoOrliczSpace

end QuotientAnisoOrliczSpace

section Completeness

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure α}

omit [CompleteSpace E] in
private lemma anisoGFunction_sum_div_le {N : ℕ} {v : ℕ → E} {r : ℕ → ℝ} {R : ℝ}
    (hr : ∀ k, 0 < r k) (hR : 0 < R) (hsum : ∑ k ∈ Finset.range N, r k ≤ R) :
    φ (R⁻¹ • ∑ k ∈ Finset.range N, v k) ≤
      ∑ k ∈ Finset.range N, (r k / R) * φ ((r k)⁻¹ • v k) := by
  let w : Option (Fin N) → ℝ := fun
    | none => 1 - (∑ k ∈ Finset.range N, r k) / R
    | some i => r i / R
  let p : Option (Fin N) → E := fun
    | none => 0
    | some i => (r i)⁻¹ • v i
  have hw_nn : ∀ o ∈ (Finset.univ : Finset (Option (Fin N))), 0 ≤ w o := by
    rintro (_ | i) _
    · exact sub_nonneg.2 ((div_le_one hR).2 hsum)
    · exact div_nonneg (hr i).le hR.le
  have hw_sum : ∑ o ∈ (Finset.univ : Finset (Option (Fin N))), w o = 1 := by
    rw [Fintype.sum_option, ← Finset.sum_div, Fin.sum_univ_eq_sum_range]
    exact sub_add_cancel 1 _
  have hc := hφ.out.convexOn.map_sum_le (p := p) hw_nn hw_sum (fun _ _ ↦ Set.mem_univ _)
  simp only [Fintype.sum_option, w, p, smul_zero, mul_zero, hφ.out.map_zero, zero_add,
    smul_eq_mul] at hc
  have harg : (∑ i : Fin N, (r i / R) • ((r i)⁻¹ • v i)) = R⁻¹ • ∑ k ∈ Finset.range N, v k := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (r k / R) • ((r k)⁻¹ • v k)), Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul]; congr 1; field_simp [(hr k).ne', hR.ne']
  rwa [harg, Fin.sum_univ_eq_sum_range (fun k ↦ r k / R * φ ((r k)⁻¹ • v k)) N] at hc

/-- **Riesz–Fischer completeness of anisotropic Orlicz–Luxemburg spaces** (unconditional, without
$\Delta_2$). -/
instance AnisoOrliczSpace.instCompleteSpace : CompleteSpace (AnisoOrliczSpace E φ μ) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n ↦ (1 / 4 : ℝ) ^ n)
    (fun _ ↦ by positivity) fun x hx ↦ ?_
  let u : ℕ → AnisoOrliczSpace E φ μ := fun n ↦ x (n + 1) - x n
  let r : ℕ → ℝ≥0 := fun n ↦ (1 / 4 : ℝ≥0) ^ n
  have hr_pos : ∀ n, 0 < r n := fun n ↦ by positivity
  have hu_le : ∀ n, anisoModular φ (fun a ↦ (r n : ℝ)⁻¹ • u n a) μ ≤ 1 := fun n ↦ by
    refine (anisoELuxemburgNorm_le_coe_iff hφ.out (AnisoOrliczSpace.aestronglyMeasurable (u n))
      (hr_pos n)).1 ?_
    have h := hx n (n + 1) n (Nat.le_succ n) le_rfl
    rw [dist_eq_norm] at h
    rw [← AnisoOrliczSpace.enorm_def (u n), eNorm_eq_nnNorm, ENNReal.coe_le_coe]
    exact NNReal.coe_le_coe.1 (by simpa [u, r] using h.le)
  have hsum_r : ∀ m N, ∑ k ∈ Finset.range N, (r (m + k) : ℝ) ≤ 2 * (r m : ℝ) := fun m N ↦ by
    have hgeom : ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ k) ≤ 2 := by
      rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1)]
      linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) ^ N by positivity,
        show ((1 / 4 : ℝ) ^ N - 1) / (1 / 4 - 1) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ N) by ring]
    calc ∑ k ∈ Finset.range N, (r (m + k) : ℝ)
        = (r m : ℝ) * ∑ k ∈ Finset.range N, ((1 / 4 : ℝ) ^ k) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp [r, pow_add, mul_comm]
      _ ≤ 2 * (r m : ℝ) := by nlinarith [(r m).coe_nonneg]
  have hpart : ∀ m N, anisoModular φ
      (fun a ↦ ((2 * r m : ℝ≥0) : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (m + k) a) μ ≤ 1 := by
    intro m N
    let fterm : ℕ → α → ℝ≥0∞ := fun k a ↦
      ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
        ENNReal.ofReal (φ (((r (m + k) : ℝ)⁻¹) • u (m + k) a))
    have hpt : ∀ a, ENNReal.ofReal (φ (((2 * r m : ℝ≥0) : ℝ)⁻¹ •
        ∑ k ∈ Finset.range N, u (m + k) a)) ≤ ∑ k ∈ Finset.range N, fterm k a := fun a ↦ by
      have hc := anisoGFunction_sum_div_le (φ := φ) (N := N) (v := fun k ↦ u (m + k) a)
        (r := fun k ↦ (r (m + k) : ℝ)) (R := 2 * (r m : ℝ))
        (fun k ↦ NNReal.coe_pos.2 (hr_pos _)) (by positivity) (hsum_r m N)
      refine (ENNReal.ofReal_le_ofReal (by simpa using hc)).trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ mul_nonneg (by positivity) (hφ.out.nonneg _)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp [fterm]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_eq_coe_nnreal (by positivity)]
      rfl
    have hm_term : ∀ k ∈ Finset.range N, AEMeasurable (fterm k) μ := fun k _ ↦
      (ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ.out.continuous.comp_aestronglyMeasurable
          ((AnisoOrliczSpace.aestronglyMeasurable (u (m + k))).const_smul
            _)).aemeasurable).const_mul _
    calc anisoModular φ
          (fun a ↦ ((2 * r m : ℝ≥0) : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (m + k) a) μ
        ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) *
            anisoModular φ (fun a ↦ (r (m + k) : ℝ)⁻¹ • u (m + k) a) μ := by
          rw [anisoModular_apply]
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_finsetSum' _ hm_term]
          exact Finset.sum_congr rfl fun k _ ↦ by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, anisoModular_apply]
      _ ≤ ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) * 1 := by
          gcongr with k _; exact hu_le (m + k)
      _ ≤ 1 := by
          simp only [mul_one, show ∑ k ∈ Finset.range N, ((r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) =
            ((∑ k ∈ Finset.range N, r (m + k) / (2 * r m) : ℝ≥0) : ℝ≥0∞) by push_cast; rfl,
            ENNReal.coe_le_one_iff, ← NNReal.coe_le_coe, NNReal.coe_sum, NNReal.coe_one,
            NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat, ← Finset.sum_div]
          exact (div_le_one (by positivity)).2 (by simpa using hsum_r m N)
  let s : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ n
  have hs_mod : ∀ n, anisoModular φ (fun a ↦ s n • u n a) μ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := by
    intro n
    have hrew : (fun a ↦ s n • u n a) =
        (fun a ↦ ((1 / 2 : ℝ) ^ n) • ((r n : ℝ)⁻¹ • u n a)) := by
      ext a; rw [smul_smul]; congr 1
      dsimp [s, r]; rw [← inv_pow, ← mul_pow]; norm_num
    rw [hrew]
    refine (anisoModular_smul_le_of_le_one hφ.out (by positivity)
      (pow_le_one₀ (by positivity) (by norm_num)) _ μ).trans ?_
    exact mul_le_of_le_one_right zero_le (hu_le n)
  let g : ℕ → α → ℝ≥0∞ := fun n a ↦ ENNReal.ofReal (φ (s n • u n a))
  have hg_meas : ∀ n, AEMeasurable (g n) μ := fun n ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable (u n)).const_smul _)).aemeasurable
  have htsum_le : ∫⁻ a, ∑' n, g n a ∂μ ≤ 2 := by
    rw [lintegral_tsum hg_meas]
    calc ∑' n, ∫⁻ a, g n a ∂μ
        = ∑' n, anisoModular φ (fun a ↦ s n • u n a) μ := by simp [g, anisoModular_apply]
      _ ≤ ∑' n, ENNReal.ofReal ((1 / 2 : ℝ) ^ n) := tsum_le_tsum hs_mod
      _ = 2 := by
          have hs2 : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
            summable_geometric_of_lt_one (by positivity) (by norm_num)
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hs2, tsum_geometric_of_lt_one
            (by positivity) (by norm_num)]
          norm_num
  obtain ⟨R₀, -, hR₀⟩ := (Metric.hasBasis_cobounded_compl_closedBall (0 : E)).eventually_iff.mp
    (hφ.out.tendsto_cobounded.eventually (eventually_gt_atTop (1 : ℝ)))
  have hae_summable : ∀ᵐ a ∂μ, Summable (fun k ↦ u k a) := by
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hg_meas)
      (htsum_le.trans_lt (by norm_num : (2 : ℝ≥0∞) < ∞)).ne] with a ha
    have hgn_tend : Tendsto (fun n ↦ g n a) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top ha.ne
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hgn_tend.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ≥0∞) < 1)))
    have hnorm_le : ∀ n ≥ N, ‖u n a‖ ≤ max R₀ 0 * (1 / 2 : ℝ) ^ n := fun n hn ↦ by
      have hφ_le : φ (s n • u n a) ≤ 1 := by
        have hlt : ENNReal.ofReal (φ (s n • u n a)) < ENNReal.ofReal 1 := by
          simpa [g] using hN n hn
        exact ((ENNReal.ofReal_lt_ofReal_iff zero_lt_one).1 hlt).le
      have hsn_norm : ‖s n • u n a‖ ≤ max R₀ 0 := by
        by_contra! hgt
        have hnot : s n • u n a ∉ Metric.closedBall (0 : E) R₀ := by
          rw [Metric.mem_closedBall, dist_zero_right, not_le]
          exact lt_of_le_of_lt (le_max_left R₀ 0) hgt
        linarith [hR₀ hnot]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by dsimp [s]; positivity)] at hsn_norm
      have hs_pos : (0 : ℝ) < s n := by dsimp [s]; positivity
      have hdiv : ‖u n a‖ ≤ max R₀ 0 / s n := (le_div_iff₀' hs_pos).2 hsn_norm
      refine hdiv.trans_eq ?_
      dsimp [s]; rw [div_eq_mul_inv, ← inv_pow, one_div]
    have hshift_summ : Summable (fun k ↦ ‖u (k + N) a‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
        (fun k ↦ hnorm_le (k + N) (Nat.le_add_left N k)) ?_
      exact ((summable_geometric_of_lt_one (by positivity) (by norm_num)).comp_injective
        (add_left_injective N)).mul_left (max R₀ 0)
    exact ((summable_nat_add_iff N).1 hshift_summ).of_norm
  let v : α → E := fun a ↦ x 0 a + ∑' k, u k a
  have hv_meas : AEStronglyMeasurable v μ :=
    (AnisoOrliczSpace.aestronglyMeasurable (x 0)).add <|
      aestronglyMeasurable_of_tendsto_ae (μ := μ) atTop
        (fun N ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
          AnisoOrliczSpace.aestronglyMeasurable (u k))
        (hae_summable.mono fun a ha ↦ ha.hasSum.tendsto_sum_nat)
  have hae_diff : ∀ m, ∀ᵐ a ∂μ, v a - x m a = ∑' k, u (m + k) a := fun m ↦ by
    have hsum : x m - x 0 = ∑ k ∈ Finset.range m, u k := by
      induction m with | zero => simp | succ m ih => rw [Finset.sum_range_succ, ← ih]; simp [u]
    have hsum_ae : (⇑(x m - x 0) : α → E) =ᵐ[μ] ⇑(∑ k ∈ Finset.range m, u k) := by rw [hsum]
    filter_upwards [AnisoOrliczSpace.coeFn_sub (x m) (x 0),
      AnisoOrliczSpace.coeFn_finsetSum (Finset.range m) u, hsum_ae, hae_summable] with a h1 h2 h3 h4
    simp only [Pi.sub_apply, Finset.sum_apply] at h1 h2
    rw [show v a - x m a = (∑' k, u k a) - (x m a - x 0 a) by dsimp [v]; abel, ← h1, h3, h2,
      ← h4.sum_add_tsum_nat_add m, add_sub_cancel_left]
    simp_rw [add_comm _ m]
  have htail_le : ∀ m, anisoELuxemburgNorm φ (v - ⇑(x m)) μ ≤ (2 * r m : ℝ≥0) := fun m ↦ by
    rw [anisoELuxemburgNorm_le_coe_iff hφ.out
      (hv_meas.sub (AnisoOrliczSpace.aestronglyMeasurable (x m))) (by positivity)]
    let fn : ℕ → α → ℝ≥0∞ := fun N a ↦
      ENNReal.ofReal (φ (((2 * r m : ℝ≥0) : ℝ)⁻¹ • ∑ k ∈ Finset.range N, u (m + k) a))
    have hfn_meas : ∀ N, AEMeasurable (fn N) μ := fun N ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ.out.continuous.comp_aestronglyMeasurable
          ((Finset.aestronglyMeasurable_fun_sum (Finset.range N) fun k _ ↦
            AnisoOrliczSpace.aestronglyMeasurable (u (m + k))).const_smul _)).aemeasurable
    have hae_lim : ∀ᵐ a ∂μ, Tendsto (fun N ↦ fn N a) atTop
        (𝓝 (ENNReal.ofReal (φ (((2 * r m : ℝ≥0) : ℝ)⁻¹ • (v - ⇑(x m)) a)))) := by
      filter_upwards [hae_diff m, hae_summable] with a hdiff hsum
      have hshift : Summable (fun k ↦ u (m + k) a) := by
        simpa only [add_comm m] using (summable_nat_add_iff m).2 hsum
      have hsum_tend : Tendsto (fun N ↦ ∑ k ∈ Finset.range N, u (m + k) a) atTop
          (𝓝 ((v - ⇑(x m)) a)) := by
        simpa [Pi.sub_apply, hdiff] using hshift.hasSum.tendsto_sum_nat
      exact ((ENNReal.continuous_ofReal.comp hφ.out.continuous).tendsto _).comp
        (tendsto_const_nhds.smul hsum_tend)
    calc anisoModular φ (fun a ↦ ((2 * r m : ℝ≥0) : ℝ)⁻¹ • (v - ⇑(x m)) a) μ
        = ∫⁻ a, Filter.liminf (fun N ↦ fn N a) atTop ∂μ :=
          lintegral_congr_ae (hae_lim.mono fun _ h ↦ h.liminf_eq.symm)
      _ ≤ Filter.liminf (fun N ↦ ∫⁻ a, fn N a ∂μ) atTop := lintegral_liminf_le' hfn_meas
      _ ≤ 1 := Filter.liminf_le_of_frequently_le' (Eventually.of_forall (hpart m)).frequently
  have hv_mem : MemAnisoOrlicz φ v μ := by
    have h1 : MemAnisoOrlicz φ (v - ⇑(x 0)) μ :=
      memAnisoOrlicz_iff.2 ⟨hv_meas.sub (AnisoOrliczSpace.aestronglyMeasurable (x 0)),
        (htail_le 0).trans_lt ENNReal.coe_lt_top⟩
    simpa [sub_add_cancel] using h1.add hφ.out (AnisoOrliczSpace.memAnisoOrlicz (x 0))
  refine ⟨hv_mem.toAnisoOrliczSpace v, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  have htend : Tendsto (fun m : ℕ ↦ 2 * ((1 / 4 : ℝ) ^ m)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (htend.eventually (Iio_mem_nhds hε))
  refine ⟨N, fun m hm ↦ lt_of_le_of_lt ?_ (hN m hm)⟩
  rw [dist_comm, dist_eq_norm, AnisoOrliczSpace.norm_def, anisoLuxemburgNorm_apply,
    anisoELuxemburgNorm_congr_ae ((AnisoOrliczSpace.coeFn_sub _ _).trans
      ((AnisoOrliczSpace.coeFn_toAnisoOrliczSpace hv_mem).sub .rfl))]
  simpa [r] using ENNReal.toReal_mono ENNReal.coe_ne_top (htail_le m)

end Completeness

section AnisoHolderAndL1Embedding

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {φ : E → ℝ} [hφ : Fact (IsRealGFunction φ)] {μ : Measure α}

/-- Pointwise inner products of functions in dual anisotropic Orlicz spaces are Bochner integrable
whenever `realGConj φ` is a finite-valued $G$-function and `gConj φ` is everywhere finite. -/
theorem AnisoOrliczSpace.integrable_inner
    (hfin : ∀ y : E, gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤)
    [Fact (IsRealGFunction (realGConj φ))]
    (u : AnisoOrliczSpace E φ μ) (v : AnisoOrliczSpace E (realGConj φ) μ) :
    Integrable (fun x ↦ ⟪u x, v x⟫_ℝ) μ := by
  refine ⟨(AnisoOrliczSpace.aestronglyMeasurable u).inner
    (AnisoOrliczSpace.aestronglyMeasurable v), ?_⟩
  set N₁ : ℝ := ‖u‖ + 1
  set N₂ : ℝ := ‖v‖ + 1
  have hN₁ : 0 < N₁ := by linarith [norm_nonneg u]
  have hN₂ : 0 < N₂ := by linarith [norm_nonneg v]
  have hu_mod : anisoModular φ (fun x ↦ N₁⁻¹ • u x) μ ≤ 1 :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ.out (AnisoOrliczSpace.aestronglyMeasurable u) hN₁).1
      (by
        rw [← AnisoOrliczSpace.enorm_def u, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_add_one _)))
  have hv_mod : anisoModular (realGConj φ) (fun x ↦ N₂⁻¹ • v x) μ ≤ 1 :=
    (anisoELuxemburgNorm_le_ofReal_iff (Fact.out : IsRealGFunction (realGConj φ))
      (AnisoOrliczSpace.aestronglyMeasurable v) hN₂).1
      (by
        rw [← AnisoOrliczSpace.enorm_def v, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_add_one _)))
  have hpt : ∀ x, ‖⟪u x, v x⟫_ℝ‖ₑ ≤ ENNReal.ofReal (N₁ * N₂) *
      (ENNReal.ofReal (φ (N₁⁻¹ • u x)) + ENNReal.ofReal (realGConj φ (N₂⁻¹ • v x))) := by
    intro x
    have hpos_le : ⟪N₁⁻¹ • u x, N₂⁻¹ • v x⟫_ℝ ≤
        φ (N₁⁻¹ • u x) + realGConj φ (N₂⁻¹ • v x) :=
      hφ.out.inner_le_add_gConj _ (hfin _)
    have hneg_le : -⟪N₁⁻¹ • u x, N₂⁻¹ • v x⟫_ℝ ≤
        φ (N₁⁻¹ • u x) + realGConj φ (N₂⁻¹ • v x) := by
      have h1 := hφ.out.inner_le_add_gConj (N₁⁻¹ • u x) (hfin (-(N₂⁻¹ • v x)))
      rw [inner_neg_right, (Fact.out : IsRealGFunction (realGConj φ)).map_neg] at h1
      exact h1
    have habs : |⟪u x, v x⟫_ℝ| ≤
        (N₁ * N₂) * (φ (N₁⁻¹ • u x) + realGConj φ (N₂⁻¹ • v x)) := by
      have hscal : ⟪N₁⁻¹ • u x, N₂⁻¹ • v x⟫_ℝ = (N₁ * N₂)⁻¹ * ⟪u x, v x⟫_ℝ := by
        rw [real_inner_smul_left, real_inner_smul_right, mul_inv]; ring
      have habs0 : |⟪N₁⁻¹ • u x, N₂⁻¹ • v x⟫_ℝ| ≤
          φ (N₁⁻¹ • u x) + realGConj φ (N₂⁻¹ • v x) := abs_le.2 ⟨by linarith, hpos_le⟩
      rw [hscal, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hN₁ hN₂))] at habs0
      exact (inv_mul_le_iff₀ (mul_pos hN₁ hN₂)).1 habs0
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hφ.out.nonneg _)
      ((Fact.out : IsRealGFunction (realGConj φ)).nonneg _),
      ← ENNReal.ofReal_mul (mul_pos hN₁ hN₂).le]
    exact ENNReal.ofReal_le_ofReal habs
  have hmeas_sum : AEMeasurable
      (fun x ↦ ENNReal.ofReal (φ (N₁⁻¹ • u x)) + ENNReal.ofReal (realGConj φ (N₂⁻¹ • v x))) μ :=
    (ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable u).const_smul _)).aemeasurable).add
      (ENNReal.measurable_ofReal.comp_aemeasurable
        ((Fact.out : IsRealGFunction (realGConj φ)).continuous.comp_aestronglyMeasurable
          ((AnisoOrliczSpace.aestronglyMeasurable v).const_smul _)).aemeasurable)
  have hu_am : AEMeasurable (fun x ↦ ENNReal.ofReal (φ (N₁⁻¹ • u x))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable u).const_smul _)).aemeasurable
  calc ∫⁻ x, ‖⟪u x, v x⟫_ℝ‖ₑ ∂μ
      ≤ ENNReal.ofReal (N₁ * N₂) * (anisoModular φ (fun x ↦ N₁⁻¹ • u x) μ +
          anisoModular (realGConj φ) (fun x ↦ N₂⁻¹ • v x) μ) := by
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_const_mul'' _ hmeas_sum, lintegral_add_left' hu_am]
        rfl
    _ ≤ ENNReal.ofReal (N₁ * N₂) * (1 + 1) := by gcongr
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (by norm_num)

/-- **Anisotropic Orlicz–Hölder inequality**:
`|∫ x, ⟪u x, v x⟫_ℝ ∂μ| ≤ 2 * ‖u‖ * ‖v‖`. -/
theorem AnisoOrliczSpace.abs_integral_inner_le
    (hfin : ∀ y : E, gConj (fun z ↦ (φ z : EReal)) y ≠ ⊤)
    [Fact (IsRealGFunction (realGConj φ))]
    (u : AnisoOrliczSpace E φ μ) (v : AnisoOrliczSpace E (realGConj φ) μ) :
    |∫ x, ⟪u x, v x⟫_ℝ ∂μ| ≤ 2 * ‖u‖ * ‖v‖ := by
  rcases eq_or_ne ‖u‖ 0 with hu0 | hu_ne
  · have hu_eq : u = 0 := norm_eq_zero.1 hu0
    subst hu_eq
    have hi : ∫ x, ⟪(0 : AnisoOrliczSpace E φ μ) x, v x⟫_ℝ ∂μ = 0 :=
      integral_eq_zero_of_ae (AnisoOrliczSpace.coeFn_zero.mono fun x hx ↦ by
        change ⟪(0 : AnisoOrliczSpace E φ μ) x, v x⟫_ℝ = 0
        rw [hx, Pi.zero_apply, inner_zero_left])
    rw [hi, abs_zero, norm_zero, mul_zero, zero_mul]
  rcases eq_or_ne ‖v‖ 0 with hv0 | hv_ne
  · have hv_eq : v = 0 := norm_eq_zero.1 hv0
    subst hv_eq
    have hi : ∫ x, ⟪u x, (0 : AnisoOrliczSpace E (realGConj φ) μ) x⟫_ℝ ∂μ = 0 :=
      integral_eq_zero_of_ae (AnisoOrliczSpace.coeFn_zero.mono fun x hx ↦ by
        change ⟪u x, (0 : AnisoOrliczSpace E (realGConj φ) μ) x⟫_ℝ = 0
        rw [hx, Pi.zero_apply, inner_zero_right])
    rw [hi, abs_zero, norm_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) hu_ne.symm
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) hv_ne.symm
  have hu_mod : anisoModular φ (fun x ↦ ‖u‖⁻¹ • u x) μ ≤ 1 :=
    anisoModular_div_anisoLuxemburgNorm_le_one hφ.out (AnisoOrliczSpace.memAnisoOrlicz u) hu_ne
  have hv_mod : anisoModular (realGConj φ) (fun x ↦ ‖v‖⁻¹ • v x) μ ≤ 1 :=
    anisoModular_div_anisoLuxemburgNorm_le_one (Fact.out : IsRealGFunction (realGConj φ))
      (AnisoOrliczSpace.memAnisoOrlicz v) hv_ne
  have hint_norm : ∫⁻ x, ‖⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ‖ₑ ∂μ ≤ 2 := by
    have hpt : ∀ x, ‖⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ‖ₑ ≤
        ENNReal.ofReal (φ (‖u‖⁻¹ • u x)) + ENNReal.ofReal (realGConj φ (‖v‖⁻¹ • v x)) := by
      intro x
      have hpos_le : ⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ ≤
          φ (‖u‖⁻¹ • u x) + realGConj φ (‖v‖⁻¹ • v x) :=
        hφ.out.inner_le_add_gConj _ (hfin _)
      have hneg_le : -⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ ≤
          φ (‖u‖⁻¹ • u x) + realGConj φ (‖v‖⁻¹ • v x) := by
        have h1 := hφ.out.inner_le_add_gConj (‖u‖⁻¹ • u x) (hfin (-(‖v‖⁻¹ • v x)))
        rw [inner_neg_right, (Fact.out : IsRealGFunction (realGConj φ)).map_neg] at h1
        exact h1
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_add (hφ.out.nonneg _)
        ((Fact.out : IsRealGFunction (realGConj φ)).nonneg _)]
      exact ENNReal.ofReal_le_ofReal (abs_le.2 ⟨by linarith, hpos_le⟩)
    have hu_am : AEMeasurable (fun x ↦ ENNReal.ofReal (φ (‖u‖⁻¹ • u x))) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable
        (hφ.out.continuous.comp_aestronglyMeasurable
          ((AnisoOrliczSpace.aestronglyMeasurable u).const_smul _)).aemeasurable
    calc ∫⁻ x, ‖⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ‖ₑ ∂μ
        ≤ anisoModular φ (fun x ↦ ‖u‖⁻¹ • u x) μ +
            anisoModular (realGConj φ) (fun x ↦ ‖v‖⁻¹ • v x) μ := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_add_left' hu_am]; rfl
      _ ≤ 1 + 1 := add_le_add hu_mod hv_mod
      _ = 2 := by norm_num
  have hscaled_enorm : ‖∫ x, ⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ ∂μ‖ₑ ≤ 2 :=
    (eNorm_integral_le_lintegral_eNorm _).trans hint_norm
  have hscaled_abs : |∫ x, ⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ ∂μ| ≤ 2 := by
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_two, ← Real.eNorm_eq_ofReal_abs]
    exact hscaled_enorm.trans_eq (by norm_num)
  have hfac : ∫ x, ⟪‖u‖⁻¹ • u x, ‖v‖⁻¹ • v x⟫_ℝ ∂μ =
      (‖u‖ * ‖v‖)⁻¹ * ∫ x, ⟪u x, v x⟫_ℝ ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      dsimp only; rw [real_inner_smul_left, real_inner_smul_right]; ring)
  rw [hfac, abs_mul, abs_of_pos (inv_pos.2 (mul_pos hu_pos hv_pos)),
    inv_mul_le_iff₀ (mul_pos hu_pos hv_pos)] at hscaled_abs
  linarith

/-- Every element of `AnisoOrliczSpace E φ μ` is Bochner integrable on any set `s` of finite
measure. -/
theorem AnisoOrliczSpace.integrableOn_of_measure_ne_top (u : AnisoOrliczSpace E φ μ)
    {s : Set α} (hμs : μ s ≠ (∞ : ℝ≥0∞)) : IntegrableOn u s μ := by
  refine ⟨(AnisoOrliczSpace.aestronglyMeasurable u).restrict, ?_⟩
  obtain ⟨C, hC_pos, hP5⟩ := hφ.out.exists_pos_mul_norm_le_add_one
  set N : ℝ := ‖u‖ + 1
  have hN_pos : 0 < N := by linarith [norm_nonneg u]
  have hu_mod : anisoModular φ (fun x ↦ N⁻¹ • u x) μ ≤ 1 :=
    (anisoELuxemburgNorm_le_ofReal_iff hφ.out (AnisoOrliczSpace.aestronglyMeasurable u) hN_pos).1
      (by
        rw [← AnisoOrliczSpace.enorm_def u, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (le_of_lt (lt_add_one _)))
  have hpt : ∀ x, ‖u x‖ₑ ≤ ENNReal.ofReal (N / C) * (ENNReal.ofReal (φ (N⁻¹ • u x)) + 1) := by
    intro x
    have h1 := hP5 (N⁻¹ • u x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN_pos)] at h1
    have hnorm : ‖u x‖ ≤ (N / C) * (φ (N⁻¹ • u x) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]
      have := mul_le_mul_of_nonneg_left h1 hN_pos.le
      have hmul : N * (C * (N⁻¹ * ‖u x‖)) = C * ‖u x‖ := by field_simp [hN_pos.ne']
      linarith
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hφ.out.nonneg _) zero_le_one,
      ← ENNReal.ofReal_mul (div_nonneg hN_pos.le hC_pos.le)]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hmeas_mod : AEMeasurable (fun x ↦ ENNReal.ofReal (φ (N⁻¹ • u x))) (μ.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable u).restrict.const_smul _)).aemeasurable
  calc ∫⁻ x in s, ‖u x‖ₑ ∂μ
      ≤ ENNReal.ofReal (N / C) * (∫⁻ x in s, ENNReal.ofReal (φ (N⁻¹ • u x)) ∂μ + μ s) := by
        refine (lintegral_mono hpt).trans_eq ?_
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_right _ measurable_const, lintegral_const, one_mul,
          Measure.restrict_apply_univ]
    _ ≤ ENNReal.ofReal (N / C) * (1 + μ s) := by
        gcongr
        exact (setLIntegral_le_lintegral _ _).trans hu_mod
    _ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2 ⟨by norm_num, hμs.lt_top⟩)

/-- Quantitative `L¹(s)` norm bound for `AnisoOrliczSpace E φ μ` on finite-measure sets:
there exists a constant `K > 0` depending only on `φ` such that for every measure space `(α, μ)`,
every `u : AnisoOrliczSpace E φ μ`, and every finite-measure set `s : Set α`,
`∫ x in s, ‖u x‖ ∂μ ≤ K * (1 + μ.real s) * ‖u‖`. -/
theorem AnisoOrliczSpace.setIntegral_norm_le :
    ∃ K > (0 : ℝ), ∀ {α : Type*} [MeasurableSpace α] {μ : Measure α}
      (u : AnisoOrliczSpace E φ μ) {s : Set α}, μ s ≠ (∞ : ℝ≥0∞) →
      ∫ x in s, ‖u x‖ ∂μ ≤ K * (1 + μ.real s) * ‖u‖ := by
  obtain ⟨C, hC_pos, hP5⟩ := hφ.out.exists_pos_mul_norm_le_add_one
  refine ⟨C⁻¹, inv_pos.2 hC_pos, fun {α} _ {μ} u {s} hμs ↦ ?_⟩
  rcases eq_or_ne ‖u‖ 0 with hu0 | hu_ne
  · have hu_eq : u = 0 := norm_eq_zero.1 hu0
    subst hu_eq
    have hi : ∫ x in s, ‖(0 : AnisoOrliczSpace E φ μ) x‖ ∂μ = 0 :=
      integral_eq_zero_of_ae (ae_restrict_of_ae (AnisoOrliczSpace.coeFn_zero.mono fun x hx ↦ by
        change ‖(0 : AnisoOrliczSpace E φ μ) x‖ = 0; rw [hx, Pi.zero_apply, norm_zero]))
    rw [hi, norm_zero, mul_zero]
  have hu_pos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) hu_ne.symm
  have hu_mod : anisoModular φ (fun x ↦ ‖u‖⁻¹ • u x) μ ≤ 1 :=
    anisoModular_div_anisoLuxemburgNorm_le_one hφ.out (AnisoOrliczSpace.memAnisoOrlicz u) hu_ne
  have hpt : ∀ x, ‖u x‖ₑ ≤ ENNReal.ofReal (‖u‖ / C) * (ENNReal.ofReal (φ (‖u‖⁻¹ • u x)) + 1) := by
    intro x
    have h1 := hP5 (‖u‖⁻¹ • u x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hu_pos)] at h1
    have hnorm : ‖u x‖ ≤ (‖u‖ / C) * (φ (‖u‖⁻¹ • u x) + 1) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hC_pos]
      have := mul_le_mul_of_nonneg_left h1 hu_pos.le
      have hmul : ‖u‖ * (C * (‖u‖⁻¹ * ‖u x‖)) = C * ‖u x‖ := by field_simp [hu_pos.ne']
      linarith
    rw [← ofReal_norm, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hφ.out.nonneg _) zero_le_one,
      ← ENNReal.ofReal_mul (div_nonneg hu_pos.le hC_pos.le)]
    exact ENNReal.ofReal_le_ofReal hnorm
  have hmeas_mod : AEMeasurable (fun x ↦ ENNReal.ofReal (φ (‖u‖⁻¹ • u x))) (μ.restrict s) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (hφ.out.continuous.comp_aestronglyMeasurable
        ((AnisoOrliczSpace.aestronglyMeasurable u).restrict.const_smul _)).aemeasurable
  have hl_le : ∫⁻ x in s, ‖u x‖ₑ ∂μ ≤ ENNReal.ofReal (C⁻¹ * (1 + μ.real s) * ‖u‖) := by
    calc ∫⁻ x in s, ‖u x‖ₑ ∂μ
        ≤ ENNReal.ofReal (‖u‖ / C) * (∫⁻ x in s, ENNReal.ofReal (φ (‖u‖⁻¹ • u x)) ∂μ + μ s) := by
          refine (lintegral_mono hpt).trans_eq ?_
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_add_right _ measurable_const, lintegral_const, one_mul,
            Measure.restrict_apply_univ]
      _ ≤ ENNReal.ofReal (‖u‖ / C) * (1 + ENNReal.ofReal (μ.real s)) := by
          gcongr
          · exact (setLIntegral_le_lintegral _ _).trans hu_mod
          · rw [measureReal_def, ENNReal.ofReal_toReal hμs]
      _ = ENNReal.ofReal (C⁻¹ * (1 + μ.real s) * ‖u‖) := by
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one measureReal_nonneg,
            ← ENNReal.ofReal_mul (div_nonneg hu_pos.le hC_pos.le)]
          congr 1; ring
  have hint_norm : IntegrableOn (fun x ↦ ‖u x‖) s μ :=
    (AnisoOrliczSpace.integrableOn_of_measure_ne_top u hμs).norm
  have heq_ofReal : ENNReal.ofReal (∫ x in s, ‖u x‖ ∂μ) = ∫⁻ x in s, ‖u x‖ₑ ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun x ↦ by rw [← ofReal_norm]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), heq_ofReal]
  exact hl_le

/-- Every bounded `AEStronglyMeasurable` function supported on a finite-measure set belongs to
`MemAnisoOrlicz φ f μ` when `φ` is bounded on the range ball (in finite dimensions / proper `E`). -/
theorem memAnisoOrlicz_of_bdd_support [ProperSpace E] {f : α → E}
    (hf : AEStronglyMeasurable f μ) {A : Set α} (hA : MeasurableSet A) (hμA : μ A ≠ ∞)
    {M : ℝ} (hbd : ∀ x, ‖f x‖ ≤ M) (hsupp : ∀ x, x ∉ A → f x = 0) :
    MemAnisoOrlicz φ f μ := by
  obtain ⟨B, hB⟩ := hφ.out.bddAbove_closedBall (0 : E) M
  refine (memAnisoOrlicz_iff_exists_anisoModular_lt_top hφ.out).2 ⟨hf, 1, zero_lt_one, ?_⟩
  simp only [inv_one, one_smul]
  calc anisoModular φ f μ
      ≤ ∫⁻ x, A.indicator (fun _ ↦ ENNReal.ofReal B) x ∂μ := by
        rw [anisoModular_apply]
        refine lintegral_mono fun x ↦ ?_
        by_cases hx : x ∈ A
        · rw [indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (hB ⟨f x, by simpa [dist_zero_right] using hbd x, rfl⟩)
        · simp [hx, hsupp x hx, hφ.out.map_zero]
    _ < ∞ := by
        rw [lintegral_indicator hA, setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA.lt_top

/-- A finite-measure indicator `s.indicator (fun _ ↦ c)` lies in `MemAnisoOrlicz φ` (even in
infinite-dimensional `E`). -/
theorem memAnisoOrlicz_indicatorConst {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (c : E) : MemAnisoOrlicz φ (s.indicator fun _ ↦ c) μ := by
  refine (memAnisoOrlicz_iff_exists_anisoModular_lt_top hφ.out).2
    ⟨aestronglyMeasurable_const.indicator hs, 1, zero_lt_one, ?_⟩
  simp only [inv_one, one_smul]
  calc anisoModular φ (s.indicator fun _ ↦ c) μ
      = ∫⁻ x, s.indicator (fun _ ↦ ENNReal.ofReal (φ c)) x ∂μ := by
        rw [anisoModular_apply]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ s <;> simp [hx, hφ.out.map_zero]
    _ < ∞ := by
        rw [lintegral_indicator hs, setLIntegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμs.lt_top

/-- Constant indicator element `c • 1_s` in `AnisoOrliczSpace E φ μ` for a finite-measure
measurable set `s`. -/
def AnisoOrliczSpace.indicatorConst {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    AnisoOrliczSpace E φ μ :=
  (memAnisoOrlicz_indicatorConst (φ := φ) hs hμs c).toAnisoOrliczSpace _

theorem AnisoOrliczSpace.coeFn_indicatorConst {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : E) :
    ⇑(AnisoOrliczSpace.indicatorConst (φ := φ) hs hμs c) =ᵐ[μ] s.indicator fun _ ↦ c :=
  AnisoOrliczSpace.coeFn_toAnisoOrliczSpace _

end AnisoHolderAndL1Embedding

end AnisoOrliczBanachSpace

section NonVacuityWitnesses

/-- The canonical quadratic $G$-function `x ↦ (1 / 2) * ‖x‖ ^ 2` satisfies
`Fact (IsRealGFunction _)`. -/
instance fact_isRealGFunction_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : Fact (IsRealGFunction (fun x : E ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)) :=
  ⟨isRealGFunction_half_norm_sq⟩

/-- Positive non-vacuity witness: `AnisoOrliczSpace ℝ (fun x ↦ (1 / 2) * ‖x‖ ^ 2) volume` is
nontrivial (`1_{[0, 1]} ≠ 0`). -/
instance nontrivial_anisoOrliczSpace_quadratic :
    Nontrivial (AnisoOrliczSpace ℝ (fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (volume : Measure ℝ)) := by
  have hvol_ne : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := by simp
  let ind := AnisoOrliczSpace.indicatorConst (E := ℝ)
    (φ := fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (μ := (volume : Measure ℝ))
    measurableSet_Icc hvol_ne (1 : ℝ)
  refine ⟨⟨ind, 0, fun h ↦ ?_⟩⟩
  have hae : (ind : ℝ → ℝ) =ᵐ[(volume : Measure ℝ)] (0 : ℝ → ℝ) :=
    (AnisoOrliczSpace.eq_zero_iff_ae_eq_zero).1 h
  have hind : (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[(volume : Measure ℝ)] 0 :=
    (AnisoOrliczSpace.coeFn_indicatorConst (φ := fun x : ℝ ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      measurableSet_Icc hvol_ne (1 : ℝ)).symm.trans hae
  have hzero : ∫ x in Set.Icc (0 : ℝ) 1, (1 : ℝ) ∂(volume : Measure ℝ) = 0 := by
    rw [← integral_indicator measurableSet_Icc]
    exact integral_eq_zero_of_ae hind
  simp at hzero

/-- Negative non-vacuity witness: on `(ℝ, volume)`, the constant function `1` fails
`MemAnisoOrlicz φ` whenever `φ r > 0` for all `r > 0` (e.g., for `φ(x) = (1 / 2) * ‖x‖ ^ 2`). -/
theorem not_memAnisoOrlicz_const_one_volume {φ : ℝ → ℝ} (hφ : IsRealGFunction φ)
    (hpos : ∀ r : ℝ, 0 < r → 0 < φ r) :
    ¬ MemAnisoOrlicz φ (fun _ : ℝ ↦ (1 : ℝ)) (volume : Measure ℝ) := by
  intro hmem
  obtain ⟨_, r, hr, hmod⟩ := (memAnisoOrlicz_iff_exists_anisoModular_lt_top hφ).1 hmem
  have hφ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (φ (r⁻¹ • (1 : ℝ))) := by
    simpa using ENNReal.ofReal_pos.2 (hpos r⁻¹ (inv_pos.2 hr))
  have htop : anisoModular φ (fun _ : ℝ ↦ r⁻¹ • (1 : ℝ)) (volume : Measure ℝ) = ⊤ := by
    rw [anisoModular_apply, lintegral_const, Real.volume_univ, ENNReal.mul_top hφ_pos.ne']
  rw [htop] at hmod
  exact lt_irrefl ⊤ hmod

end NonVacuityWitnesses

end

end MeasureTheory
