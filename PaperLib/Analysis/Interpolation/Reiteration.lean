module

public import PaperLib.Analysis.Interpolation.Holmstedt
public import PaperLib.MeasureTheory.Function.CalderonNormability

import TauCeti.MeasureTheory.Integral.Hardy
import TauCeti.MeasureTheory.Integral.SchurTest

/-!
# Lions–Peetre Reiteration and Real Interpolation of `L^p` and Lorentz Spaces

Building on `TauCeti.multHaar`, Peetre's discrete `J`-method (`JMethod`), Lions–Peetre classes
`𝒞_K(θ)`, `𝒞_J(θ)`, `𝒞(θ)` (`Holmstedt`), and Calderón's maximal Lorentz norm
(`CalderonNormability`), this module proves power-law scaling and Hardy inequalities on
`((0, ∞), dt / t)`, couple symmetry, `𝒞_K`/`𝒞_J`/`𝒞` reiteration and stability of the real
interpolation scale, and Peetre–Lions `(L^1, L^∞)` Lorentz/`L^p` identification.

## Main declarations

- `TauCeti.map_multHaar_rpow`, `TauCeti.lintegral_rpow_multHaar`, `TauCeti.eLpNorm_rpow_multHaar`,
  `TauCeti.eLpNorm_rpow_neg_mul_setLIntegral_Iic_le`
- `KMethodSpace.symmEquiv`, `reiterateCK`, `reiterateOfClassCK`, `exists_reiterateCJ_lift`,
  `reiterateCJ`, `reiterateOfClassCJ`, `reiterateEquiv`, `reiterateEquivOfClassC`,
  `kMethodReiterateEquiv`
- `MeasureTheory.kFunctionalOneTop`,
  `MeasureTheory.eLpNorm_rpow_neg_mul_kFunctionalOneTop_eq_eMaximalLorentzNorm`,
  `MeasureTheory.memLorentz_iff_eLpNorm_rpow_neg_mul_kFunctionalOneTop_lt_top`

## Source correspondence

- `subsec:interpolation-symmetry`, `def:interpolation-swapped-ordered-couple`,
  `prop:interpolation-swap-inter-sum`, `thm:interpolation-real-complex-symmetry`: `symm`,
  `sumSpaceSymm`, `kFunctional_eq_mul_symm`, `kMethodENorm_symm`, `KMethodSpace.symmEquiv`.
- `subsec:interpolation-lorentz`, `thm:interpolation-peetre-kree-function`,
  `thm:interpolation-peetre-kree-couple`, `thm:interpolation-lorentz-identification`:
  `kFunctionalOneTop`, `kFunctionalOneTop_eq_lintegral_decreasingRearrangement`,
  `eLpNorm_rpow_neg_mul_kFunctionalOneTop_eq_eMaximalLorentzNorm`,
  `eLorentzNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop`,
  `eLpNorm_rpow_neg_mul_kFunctionalOneTop_le_eLorentzNorm`,
  `memLorentz_iff_eLpNorm_rpow_neg_mul_kFunctionalOneTop_lt_top`.
- `subsec:interpolation-reiteration`, `lem:interpolation-multhaar-power-scaling`:
  `map_multHaar_rpow`, `lintegral_rpow_multHaar`, `eLpNorm_rpow_multHaar` (plus Lean-only
  multiplicative Haar Hardy inequality `eLpNorm_rpow_neg_mul_setLIntegral_Iic_le`).
- `thm:interpolation-class-k-reiteration`: `kMethodENorm_reiterateCK_le`, `reiterateCK`,
  `reiterateOfClassCK`.
- `thm:interpolation-lions-peetre-reiteration`: `exists_reiterateCJ_lift`, `reiterateCJ`,
  `reiterateOfClassCJ`, `reiterateEquiv`, `reiterateEquivOfClassC`, `kMethodReiterateEquiv`.
-/

public noncomputable section
open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal
namespace TauCeti
/-! ### 1. Multiplicative Haar Power Reparameterization and Hardy Inequalities -/

/-- Pushforward of `TauCeti.multHaar` under `t ↦ t ^ lam` (`lam ≠ 0`) scales by `|lam|⁻¹`. -/
theorem map_multHaar_rpow {lam : ℝ} (hlam : lam ≠ 0) :
    multHaar.map (fun t : ℝ ↦ t ^ lam) = ENNReal.ofReal |lam|⁻¹ • multHaar := by
  have hcomp : (fun t : ℝ ↦ t ^ lam) ∘ Real.exp = Real.exp ∘ (lam * ·) := by
    ext u; simp [← Real.exp_mul, mul_comm]
  rw [← map_volume_exp, Measure.map_map (measurable_id'.pow_const lam) Real.measurable_exp, hcomp,
    ← Measure.map_map Real.measurable_exp (measurable_const_mul lam),
    Real.map_volume_mul_left hlam, Measure.map_smul, abs_inv]
  exact Real.measurable_exp.aemeasurable

/-- Power-law change of variables in `lintegral` against `TauCeti.multHaar` (`lam ≠ 0`). -/
theorem lintegral_rpow_multHaar {lam : ℝ} (hlam : lam ≠ 0) {f : ℝ → ℝ≥0∞}
    (hf : AEMeasurable f multHaar) :
    ∫⁻ t, f (t ^ lam) ∂multHaar = ENNReal.ofReal |lam|⁻¹ * ∫⁻ s, f s ∂multHaar := by
  have hfm : AEMeasurable f (multHaar.map fun t : ℝ ↦ t ^ lam) := by
    rw [map_multHaar_rpow hlam]; exact hf.smul_measure _
  rw [← lintegral_map' hfm (measurable_id'.pow_const lam).aemeasurable, map_multHaar_rpow hlam,
    lintegral_smul_measure, smul_eq_mul]

/-- Power-law change of variables in `eLpNorm` against `TauCeti.multHaar` (`lam ≠ 0`, `q ≠ 0`). -/
theorem eLpNorm_rpow_multHaar {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε] {lam : ℝ}
    (hlam : lam ≠ 0) {q : ℝ≥0∞} (hq : q ≠ 0) {f : ℝ → ε} (hf : AEStronglyMeasurable f multHaar) :
    eLpNorm (fun t : ℝ ↦ f (t ^ lam)) q multHaar =
      ENNReal.ofReal (|lam| ^ (-q.toReal⁻¹)) * eLpNorm f q multHaar := by
  have hc0 : ENNReal.ofReal |lam|⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 (abs_pos.2 hlam))).ne'
  have hfm : AEStronglyMeasurable f (multHaar.map fun t : ℝ ↦ t ^ lam) := by
    rw [map_multHaar_rpow hlam]; exact hf.smul_measure _
  rw [← Function.comp_def f (fun t : ℝ ↦ t ^ lam),
    ← eLpNorm_map_measure hfm (measurable_id'.pow_const lam).aemeasurable,
    map_multHaar_rpow hlam, eLpNorm_smul_measure_of_ne_zero hc0, smul_eq_mul]
  congr 1; rcases eq_or_ne q ∞ with rfl | _; · simp
  rw [one_div, ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_pos (inv_pos.2 (abs_pos.2 hlam)),
    Real.inv_rpow (abs_nonneg lam), ← Real.rpow_neg (abs_nonneg lam)]

/-- **First multiplicative Hardy inequality (`Iic` form).** -/
theorem eLpNorm_rpow_neg_mul_setLIntegral_Iic_le {q : ℝ≥0∞} (hq : 1 ≤ q) {α : ℝ} (hα : 0 < α)
    {f : ℝ → ℝ≥0∞} (hf : AEMeasurable f multHaar) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-α)) * ∫⁻ s in Iic t, f s ∂multHaar) q multHaar ≤
      ENNReal.ofReal α⁻¹ * eLpNorm (fun s : ℝ ↦ ENNReal.ofReal (s ^ (-α)) * f s) q multHaar := by
  have heq (t : ℝ) : ∫⁻ s in Iic t, f s ∂multHaar = ∫⁻ s in Ioc 0 t, f s ∂multHaar := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr_ae ?_; filter_upwards [ae_pos_multHaar] with s hs
    by_cases hst : s ≤ t <;> simp [hs, hst]
  simp_rw [heq]; exact eLpNorm_rpow_neg_mul_setLIntegral_Ioc_multHaar_le hα hq hf
end TauCeti
namespace TauCeti.CompatibleCouple
/-! ### 2. Symmetry and the Lions–Peetre Reiteration Theorem -/
section SymmDef
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V)
/-- Swapped compatible couple `(X₁, X₀)` in `V`. -/
def symm : CompatibleCouple 𝕜 X₁ X₀ V :=
  ⟨C.embed₁, C.embed₀, C.embed₁_injective, C.embed₀_injective⟩

/-- Definitional unfolding of `TauCeti.CompatibleCouple.symm`. -/
theorem symm_def : C.symm = ⟨C.embed₁, C.embed₀, C.embed₁_injective, C.embed₀_injective⟩ := (rfl)

@[simp, grind =] theorem symm_embed₀ : C.symm.embed₀ = C.embed₁ := (rfl)

@[simp, grind =] theorem symm_embed₁ : C.symm.embed₁ = C.embed₀ := (rfl)

@[simp, grind =] theorem symm_symm : C.symm.symm = C := (rfl)
end SymmDef
section SumSymm
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜] [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [AddCommGroup V] [Module 𝕜 V]
  [TopologicalSpace V] [ContinuousAdd V]
private def sumToSymm (C : CompatibleCouple 𝕜 X₀ X₁ V) : C.SumSpace →L[𝕜] C.symm.SumSpace :=
  C.sumLift C.symm.sndToSum C.symm.fstToSum fun x ↦
    C.symm.sumSpace_ext <| by simpa using C.embed₀_interFst x

private def sumFromSymm (C : CompatibleCouple 𝕜 X₀ X₁ V) : C.symm.SumSpace →L[𝕜] C.SumSpace :=
  C.symm.sumLift C.sndToSum C.fstToSum fun x ↦
    C.sumSpace_ext <| by simpa using C.symm.embed₀_interFst x

private theorem norm_sumToSymm_le (C : CompatibleCouple 𝕜 X₀ X₁ V) (u : C.SumSpace) :
    ‖sumToSymm C u‖ ≤ ‖u‖ := by
  refine le_of_forall_gt fun r hr ↦ ?_; obtain ⟨x₀, x₁, rfl, hxr⟩ := C.norm_sumSpace_lt_iff.1 hr
  rw [map_add, sumToSymm, C.sumLift_fstToSum, C.sumLift_sndToSum, add_comm]
  exact (C.symm.norm_fstToSum_add_sndToSum_le x₁ x₀).trans_lt (by linarith)

/-- Canonical linear isometry equivalence `X₀ + X₁ ≃ₗᵢ[𝕜] X₁ + X₀`. -/
def sumSpaceSymm (C : CompatibleCouple 𝕜 X₀ X₁ V) : C.SumSpace ≃ₗᵢ[𝕜] C.symm.SumSpace :=
  LinearIsometryEquiv.ofBounds
    { toFun := sumToSymm C, map_add' := map_add _, map_smul' := map_smul _, invFun := sumFromSymm C
      left_inv u := by
        obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u; simp [sumToSymm, sumFromSymm]
      right_inv v := by
        obtain ⟨x₁, x₀, rfl⟩ := C.symm.exists_fstToSum_add_sndToSum_eq v
        simp [sumToSymm, sumFromSymm] } (norm_sumToSymm_le C) (norm_sumToSymm_le C.symm)
variable (C : CompatibleCouple 𝕜 X₀ X₁ V)
@[simp, grind =] theorem sumSpaceSymm_fstToSum (x₀ : X₀) :
    C.sumSpaceSymm (C.fstToSum x₀) = C.symm.sndToSum x₀ := C.sumLift_fstToSum _ _ _ x₀

@[simp, grind =] theorem sumSpaceSymm_sndToSum (x₁ : X₁) :
    C.sumSpaceSymm (C.sndToSum x₁) = C.symm.fstToSum x₁ := C.sumLift_sndToSum _ _ _ x₁

@[simp, grind =] theorem sumSpaceSymm_symm_fstToSum (x₁ : X₁) :
    C.sumSpaceSymm.symm (C.symm.fstToSum x₁) = C.sndToSum x₁ := C.symm.sumLift_fstToSum _ _ _ x₁

@[simp, grind =] theorem sumSpaceSymm_symm_sndToSum (x₀ : X₀) :
    C.sumSpaceSymm.symm (C.symm.sndToSum x₀) = C.fstToSum x₀ := C.symm.sumLift_sndToSum _ _ _ x₀

@[simp, grind =] theorem sumSpaceEmbed_sumSpaceSymm (u : C.SumSpace) :
    C.symm.sumSpaceEmbed (C.sumSpaceSymm u) = C.sumSpaceEmbed u := by
  obtain ⟨x₀, x₁, rfl⟩ := C.exists_fstToSum_add_sndToSum_eq u; simp

@[simp, grind =] theorem sumSpaceEmbed_sumSpaceSymm_symm (v : C.symm.SumSpace) :
    C.sumSpaceEmbed (C.sumSpaceSymm.symm v) = C.symm.sumSpaceEmbed v := by
  rw [← C.sumSpaceEmbed_sumSpaceSymm (C.sumSpaceSymm.symm v), C.sumSpaceSymm.apply_symm_apply]

/-- Symmetry identity `K(t, u; X₀, X₁) = t * K(t⁻¹, u^swap; X₁, X₀)` for `t > 0`. -/
theorem kFunctional_eq_mul_symm {t : ℝ} (ht : 0 < t) (u : C.SumSpace) :
    C.kFunctional t u = t * C.symm.kFunctional t⁻¹ (C.sumSpaceSymm u) := by
  refine le_antisymm ?_ ((le_kFunctional_iff ht.le).2 fun x₀ x₁ h ↦ ?_)
  · refine (inv_mul_le_iff₀ ht).1 ((le_kFunctional_iff (inv_nonneg.2 ht.le)).2 fun x₁ x₀ h ↦ ?_)
    have hback : C.fstToSum x₀ + C.sndToSum x₁ = u := by
      simpa [add_comm] using congrArg C.sumSpaceSymm.symm h
    exact (mul_le_mul_of_nonneg_left (kFunctional_le ht.le hback) (inv_nonneg.2 ht.le)).trans_eq
      (by rw [mul_add, ← mul_assoc, inv_mul_cancel₀ ht.ne', one_mul, add_comm])
  · have hswap : C.symm.fstToSum x₁ + C.symm.sndToSum x₀ = C.sumSpaceSymm u := by
      rw [← h, map_add, sumSpaceSymm_fstToSum, sumSpaceSymm_sndToSum, add_comm]
    exact (mul_le_mul_of_nonneg_left (kFunctional_le (inv_nonneg.2 ht.le) hswap) ht.le).trans_eq
      (by rw [mul_add, ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul, add_comm])

/-- Symmetry identity `‖u^swap‖_{(X₁, X₀)_{1 - θ, q}} = ‖u‖_{(X₀, X₁)_{θ, q}}`. -/
theorem kMethodENorm_symm (θ : ℝ) (q : ℝ≥0∞) (u : C.SumSpace) :
    C.symm.kMethodENorm (1 - θ) q (C.sumSpaceSymm u) = C.kMethodENorm θ q u := by
  have hmp : MeasurePreserving Inv.inv TauCeti.multHaar TauCeti.multHaar :=
    ⟨measurable_inv, TauCeti.map_multHaar_inv⟩
  have hcongr : (fun t : ℝ ↦ t ^ (-θ) * C.kFunctional t u) =ᵐ[TauCeti.multHaar]
      (fun s : ℝ ↦ s ^ (-(1 - θ)) * C.symm.kFunctional s (C.sumSpaceSymm u)) ∘ Inv.inv := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht; dsimp only [Function.comp_apply]
    rw [C.kFunctional_eq_mul_symm ht u, Real.inv_rpow ht.le, ← Real.rpow_neg ht.le, neg_neg,
      ← mul_assoc, show -θ = 1 - θ - 1 by ring, Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']
  rw [kMethodENorm_def, kMethodENorm_def, eLpNorm_congr_ae hcongr, eLpNorm_comp_measurePreserving
    (aestronglyMeasurable_rpow_neg_mul_kFunctional (1 - θ) (C.sumSpaceSymm u)) hmp]

@[simp, grind =] theorem kMethodENorm_symm_symm (θ : ℝ) (q : ℝ≥0∞) (v : C.symm.SumSpace) :
    C.kMethodENorm θ q (C.sumSpaceSymm.symm v) = C.symm.kMethodENorm (1 - θ) q v := by
  rw [← C.kMethodENorm_symm θ q (C.sumSpaceSymm.symm v), C.sumSpaceSymm.apply_symm_apply]

@[simp, grind =] theorem mem_kMethod_symm_iff {θ : ℝ} {q : ℝ≥0∞} {u : C.SumSpace} :
    C.sumSpaceSymm u ∈ C.symm.kMethod (1 - θ) q ↔ u ∈ C.kMethod θ q := by
  rw [mem_kMethod_iff, mem_kMethod_iff, kMethodENorm_symm]
namespace KMethodSpace
variable [T1Space V] {θ : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
/-- **Symmetry of the real method (`(X₀, X₁)_{θ, q} ≃ₗᵢ[𝕜] (X₁, X₀)_{1 - θ, q}`).** -/
def symmEquiv : C.KMethodSpace θ q ≃ₗᵢ[𝕜] C.symm.KMethodSpace (1 - θ) q :=
  LinearIsometryEquiv.ofBounds
    { toFun u := mk (C.sumSpaceSymm (toSumₗ u)) (C.mem_kMethod_symm_iff.2 (toSumₗ_mem u))
      map_add' u₁ u₂ := by ext; simp
      map_smul' c u := by ext; simp
      invFun w := mk (C.sumSpaceSymm.symm (toSumₗ w))
        (mem_kMethod_iff.2 ((C.kMethodENorm_symm_symm _ _ _).trans_lt
          (mem_kMethod_iff.1 (toSumₗ_mem w))))
      left_inv u := by ext; simp
      right_inv w := by ext; simp }
    (fun u ↦ by change ‖mk _ _‖ ≤ ‖u‖; rw [norm_mk, norm_def, C.kMethodENorm_symm])
    (fun w ↦ by change ‖mk _ _‖ ≤ ‖w‖; rw [norm_mk, norm_def, C.kMethodENorm_symm_symm])

@[simp, grind =] theorem toSumₗ_symmEquiv (u : C.KMethodSpace θ q) :
    toSumₗ (symmEquiv C u) = C.sumSpaceSymm (toSumₗ u) := toSumₗ_mk _ _

@[simp, grind =] theorem toSumₗ_symmEquiv_symm (w : C.symm.KMethodSpace (1 - θ) q) :
    toSumₗ ((symmEquiv C).symm w) = C.sumSpaceSymm.symm (toSumₗ w) := toSumₗ_mk _ _

/-- `symmEquiv` commutes with `toSum` and `sumSpaceSymm`. -/
theorem toSum_symmEquiv (u : C.KMethodSpace θ q) :
    toSum (symmEquiv C u) = C.sumSpaceSymm (toSum u) := by simp

/-- `symmEquiv.symm` commutes with `toSum` and `sumSpaceSymm.symm`. -/
theorem toSum_symmEquiv_symm (w : C.symm.KMethodSpace (1 - θ) q) :
    toSum ((symmEquiv C).symm w) = C.sumSpaceSymm.symm (toSum w) := by simp
end KMethodSpace
end SumSymm
private def KMethodSpace.mkContinuousOfENorm {𝕜 X₀ X₁ V E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : CompatibleCouple 𝕜 X₀ X₁ V) {θ c : ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hc : 0 ≤ c) (f : E → A.SumSpace)
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (a : 𝕜) x, f (a • x) = a • f x)
    (hf_le : ∀ x, A.kMethodENorm θ q (f x) ≤ ENNReal.ofReal (c * ‖x‖)) :
    E →L[𝕜] A.KMethodSpace θ q := LinearMap.mkContinuous
  { toFun x := KMethodSpace.mk (f x)
      (mem_kMethod_iff.2 ((hf_le x).trans_lt ENNReal.ofReal_lt_top))
    map_add' x y := KMethodSpace.ext <| by simp [hf_add]
    map_smul' a x := KMethodSpace.ext <| by simp [hf_smul] } c fun x ↦ by
    change ‖KMethodSpace.mk (f x) _‖ ≤ c * ‖x‖; rw [KMethodSpace.norm_mk]
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hc (norm_nonneg x)) (hf_le x)

private theorem KMethodSpace.toSumₗ_mkContinuousOfENorm {𝕜 X₀ X₁ V E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
    [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (A : CompatibleCouple 𝕜 X₀ X₁ V) {θ c : ℝ}
    {q : ℝ≥0∞} [Fact (1 ≤ q)] (hc : 0 ≤ c) (f : E → A.SumSpace)
    (hf_add : ∀ x y, f (x + y) = f x + f y) (hf_smul : ∀ (a : 𝕜) x, f (a • x) = a • f x)
    (hf_le : ∀ x, A.kMethodENorm θ q (f x) ≤ ENNReal.ofReal (c * ‖x‖)) (x : E) :
    KMethodSpace.toSumₗ (KMethodSpace.mkContinuousOfENorm A hc f hf_add hf_smul hf_le x) = f x :=
  KMethodSpace.toSumₗ_mk _ _
section ReiterateCK
variable {𝕜 X₀ X₁ V Y₀ Y₁ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ C.SumSpace)
private theorem kMethodENorm_reiterateCK_le_of_lt {θ₀ θ₁ η : ℝ} (hθlt : θ₀ < θ₁)
    {M₀ M₁ : ℝ} (h₀ : ∀ t > 0, ∀ y₀ : Y₀, t ^ (-θ₀) * C.kFunctional t (D.embed₀ y₀) ≤ M₀ * ‖y₀‖)
    (h₁ : ∀ t > 0, ∀ y₁ : Y₁, t ^ (-θ₁) * C.kFunctional t (D.embed₁ y₁) ≤ M₁ * ‖y₁‖)
    {q : ℝ≥0∞} (hq : q ≠ 0) (w : D.SumSpace) :
    C.kMethodENorm ((1 - η) * θ₀ + η * θ₁) q (D.sumSpaceEmbed w) ≤
      ENNReal.ofReal (max 0 (max M₀ M₁) * |θ₁ - θ₀| ^ (-q.toReal⁻¹)) * D.kMethodENorm η q w := by
  set lam := θ₁ - θ₀; have hlam : 0 < lam := sub_pos.2 hθlt
  set M := max 0 (max M₀ M₁); have hM0 : 0 ≤ M := le_max_left _ _
  have hpt (t : ℝ) (ht : 0 < t) : t ^ (-((1 - η) * θ₀ + η * θ₁)) *
      C.kFunctional t (D.sumSpaceEmbed w) ≤ M * ((t ^ lam) ^ (-η) * D.kFunctional (t ^ lam) w) := by
    have hM₀ : M₀ ≤ M := (le_max_left M₀ M₁).trans (le_max_right 0 _)
    have hM₁ : M₁ ≤ M := (le_max_right M₀ M₁).trans (le_max_right 0 _)
    have htlam : 0 < t ^ lam := Real.rpow_pos_of_pos ht lam
    have hK : C.kFunctional t (D.sumSpaceEmbed w) ≤ M * (t ^ θ₀ * D.kFunctional (t ^ lam) w) := by
      refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hpos_f : 0 < 1 + M * t ^ θ₀ := add_pos_of_pos_of_nonneg one_pos (by positivity)
      obtain ⟨y₀, y₁, rfl, hy⟩ := (kFunctional_lt_iff htlam.le).1
        (lt_add_of_pos_right (D.kFunctional (t ^ lam) w) (div_pos hε hpos_f))
      have hb₀ : C.kFunctional t (D.embed₀ y₀) ≤ t ^ θ₀ * (M * ‖y₀‖) := by
        have h := mul_le_mul_of_nonneg_left ((h₀ t ht y₀).trans
          (mul_le_mul_of_nonneg_right hM₀ (norm_nonneg y₀))) (Real.rpow_nonneg ht.le θ₀)
        rwa [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul] at h
      have hb₁ : C.kFunctional t (D.embed₁ y₁) ≤ t ^ θ₀ * (M * (t ^ lam * ‖y₁‖)) := by
        have h := mul_le_mul_of_nonneg_left ((h₁ t ht y₁).trans
          (mul_le_mul_of_nonneg_right hM₁ (norm_nonneg y₁))) (Real.rpow_nonneg ht.le θ₁)
        rw [← mul_assoc, ← Real.rpow_add ht, add_neg_cancel, Real.rpow_zero, one_mul,
          show θ₁ = θ₀ + lam by dsimp [lam]; ring, Real.rpow_add ht] at h
        exact h.trans_eq (by ring)
      have hm := mul_le_mul_of_nonneg_left hy.le (mul_nonneg hM0 (Real.rpow_nonneg ht.le θ₀))
      have hlt_ε : M * t ^ θ₀ * (ε / (1 + M * t ^ θ₀)) < ε :=
        (mul_div_assoc' _ _ _).trans_lt ((div_lt_iff₀ hpos_f).2 (by linarith))
      have hadd : C.kFunctional t (D.sumSpaceEmbed (D.fstToSum y₀ + D.sndToSum y₁)) ≤
          C.kFunctional t (D.embed₀ y₀) + C.kFunctional t (D.embed₁ y₁) := by
        simpa using kFunctional_add_le ht.le (D.embed₀ y₀) (D.embed₁ y₁)
      linarith
    exact (mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg ht.le _)).trans_eq <| by
      rw [mul_left_comm _ M, ← mul_assoc _ (t ^ θ₀), ← Real.rpow_add ht, ← Real.rpow_mul ht.le,
        show (-((1 - η) * θ₀ + η * θ₁) + θ₀ : ℝ) = lam * -η by dsimp [lam]; ring]
  refine (kMethodENorm_le_eLpNorm_of_le (g := M • fun t : ℝ ↦
    (t ^ lam) ^ (-η) * D.kFunctional (t ^ lam) w) hpt).trans_eq ?_
  rw [eLpNorm_const_smul, Real.eNorm_of_nonneg hM0, TauCeti.eLpNorm_rpow_multHaar hlam.ne' hq
    (aestronglyMeasurable_rpow_neg_mul_kFunctional η w), kMethodENorm_def, ← mul_assoc,
    ENNReal.ofReal_mul hM0]

/-- **`C_K`-reiteration extended-norm inequality** (`θ₀ ≠ θ₁`, `q ≠ 0`). -/
theorem kMethodENorm_reiterateCK_le {θ₀ θ₁ η : ℝ} (hθne : θ₀ ≠ θ₁)
    {M₀ M₁ : ℝ} (h₀ : ∀ t > 0, ∀ y₀ : Y₀, t ^ (-θ₀) * C.kFunctional t (D.embed₀ y₀) ≤ M₀ * ‖y₀‖)
    (h₁ : ∀ t > 0, ∀ y₁ : Y₁, t ^ (-θ₁) * C.kFunctional t (D.embed₁ y₁) ≤ M₁ * ‖y₁‖)
    {q : ℝ≥0∞} (hq : q ≠ 0) (w : D.SumSpace) :
    C.kMethodENorm ((1 - η) * θ₀ + η * θ₁) q (D.sumSpaceEmbed w) ≤
      ENNReal.ofReal (max 0 (max M₀ M₁) * |θ₁ - θ₀| ^ (-q.toReal⁻¹)) * D.kMethodENorm η q w := by
  rcases lt_or_gt_of_ne hθne with hlt | hgt
  · exact kMethodENorm_reiterateCK_le_of_lt C D hlt h₀ h₁ hq w
  · have hgt' := kMethodENorm_reiterateCK_le_of_lt C D.symm (η := 1 - η) hgt h₁ h₀ hq
      (D.sumSpaceSymm w)
    rwa [D.sumSpaceEmbed_sumSpaceSymm, D.kMethodENorm_symm,
      show (1 - (1 - η)) * θ₁ + (1 - η) * θ₀ = (1 - η) * θ₀ + η * θ₁ by ring,
      max_comm M₁ M₀, abs_sub_comm] at hgt'
variable [T1Space V] {θ₀ θ₁ η : ℝ} {q : ℝ≥0∞} [hq : Fact (1 ≤ q)] (hθne : θ₀ ≠ θ₁)
  {M₀ M₁ : ℝ} (h₀ : ∀ t > 0, ∀ y₀ : Y₀, t ^ (-θ₀) * C.kFunctional t (D.embed₀ y₀) ≤ M₀ * ‖y₀‖)
  (h₁ : ∀ t > 0, ∀ y₁ : Y₁, t ^ (-θ₁) * C.kFunctional t (D.embed₁ y₁) ≤ M₁ * ‖y₁‖)
/-- **`C_K`-reiteration continuous linear inclusion `(Y₀, Y₁)_{η, q} →L[𝕜] (X₀, X₁)_{θ, q}`.** -/
def reiterateCK : D.KMethodSpace η q →L[𝕜] C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  have hc : 0 ≤ max 0 (max M₀ M₁) * |θ₁ - θ₀| ^ (-q.toReal⁻¹) :=
    mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  KMethodSpace.mkContinuousOfENorm C hc (fun w ↦ D.sumSpaceEmbed (KMethodSpace.toSumₗ w))
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) fun w ↦
      (kMethodENorm_reiterateCK_le C D hθne h₀ h₁ (zero_lt_one.trans_le hq.out).ne' _).trans_eq <|
        by rw [ENNReal.ofReal_mul hc, KMethodSpace.norm_def,
          ENNReal.ofReal_toReal (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem w)).ne]

@[simp, grind =] theorem toSumₗ_reiterateCK (w : D.KMethodSpace η q) :
    KMethodSpace.toSumₗ (reiterateCK C D hθne h₀ h₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSumₗ w) := KMethodSpace.toSumₗ_mk _ _

/-- `reiterateCK` commutes with `toSum` and `sumSpaceEmbed`. -/
theorem toSum_reiterateCK (w : D.KMethodSpace η q) :
    KMethodSpace.toSum (reiterateCK C D hθne h₀ h₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSum w) := by simp

/-- Injectivity of `reiterateCK`. -/
theorem reiterateCK_injective :
    Function.Injective (reiterateCK (η := η) (q := q) C D hθne h₀ h₁) := fun u₁ u₂ h ↦
  KMethodSpace.ext <| D.sumSpaceEmbed_injective <| by simpa using congrArg KMethodSpace.toSumₗ h
end ReiterateCK
section ReiterateOfClassCK
variable {𝕜 X₀ X₁ V Y₀ Y₁ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ C.SumSpace)
  {θ₀ θ₁ η : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
/-- **`𝒞_K`-reiteration inclusion** from `IsClassCK` hypotheses. -/
def reiterateOfClassCK (hθne : θ₀ ≠ θ₁)
    (h₀ : C.IsClassCK θ₀ D.embed₀) (h₁ : C.IsClassCK θ₁ D.embed₁) :
    D.KMethodSpace η q →L[𝕜] C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  reiterateCK C D hθne (C.isClassCK_iff.1 h₀).2.choose_spec.2
    (C.isClassCK_iff.1 h₁).2.choose_spec.2

@[simp, grind =] theorem toSumₗ_reiterateOfClassCK (hθne : θ₀ ≠ θ₁)
    (h₀ : C.IsClassCK θ₀ D.embed₀) (h₁ : C.IsClassCK θ₁ D.embed₁) (w : D.KMethodSpace η q) :
    KMethodSpace.toSumₗ (reiterateOfClassCK C D hθne h₀ h₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSumₗ w) := by
  rw [reiterateOfClassCK]; exact toSumₗ_reiterateCK C D hθne _ _ w

/-- `reiterateOfClassCK` commutes with `toSum` and `sumSpaceEmbed`. -/
theorem toSum_reiterateOfClassCK (hθne : θ₀ ≠ θ₁)
    (h₀ : C.IsClassCK θ₀ D.embed₀) (h₁ : C.IsClassCK θ₁ D.embed₁) (w : D.KMethodSpace η q) :
    KMethodSpace.toSum (reiterateOfClassCK C D hθne h₀ h₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSum w) := by simp

/-- Injectivity of `reiterateOfClassCK`. -/
theorem reiterateOfClassCK_injective (hθne : θ₀ ≠ θ₁)
    (h₀ : C.IsClassCK θ₀ D.embed₀) (h₁ : C.IsClassCK θ₁ D.embed₁) :
    Function.Injective (reiterateOfClassCK (η := η) (q := q) C D hθne h₀ h₁) :=
  reiterateCK_injective C D hθne _ _
end ReiterateOfClassCK
/-- Explicit couple-independent constant in the `C_J`-reiteration estimate. -/
def reiterateCJConst (θ₀ θ₁ η : ℝ) (q : ℝ≥0∞) : ℝ :=
  64 * (Real.log 2) ^ q.toReal⁻¹ * (jKernelSum η + jKernelSum (1 - η)) *
    (1 + |θ₁ - θ₀|⁻¹) * (Real.log 2) ^ (-q.toReal⁻¹)

/-- Definitional unfolding of `reiterateCJConst`. -/
theorem reiterateCJConst_def (θ₀ θ₁ η : ℝ) (q : ℝ≥0∞) : reiterateCJConst θ₀ θ₁ η q =
    64 * (Real.log 2) ^ q.toReal⁻¹ * (jKernelSum η + jKernelSum (1 - η)) *
      (1 + |θ₁ - θ₀|⁻¹) * (Real.log 2) ^ (-q.toReal⁻¹) := (rfl)

private theorem reiterateCJConst_symm (θ₀ θ₁ η : ℝ) (q : ℝ≥0∞) :
    reiterateCJConst θ₁ θ₀ (1 - η) q = reiterateCJConst θ₀ θ₁ η q := by
  rw [reiterateCJConst_def, reiterateCJConst_def, sub_sub_cancel, abs_sub_comm,
    add_comm (jKernelSum (1 - η))]

private theorem reiterateCJConst_nonneg {θ₀ θ₁ η : ℝ} (hη : η ∈ Ioo 0 1) (q : ℝ≥0∞) :
    0 ≤ reiterateCJConst θ₀ θ₁ η q := by
  have := (jKernelSum_pos hη).le; have := (Real.log_pos one_lt_two).le
  have := (jKernelSum_pos ⟨sub_pos.2 hη.2, sub_lt_self 1 hη.1⟩).le; rw [reiterateCJConst_def]
  positivity
section ReiterateCJBase
variable {𝕜 X₀ X₁ V Y₀ Y₁ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ C.SumSpace)
private theorem hasSum_fiber_eq {E : Type*} [AddCommGroup E] [TopologicalSpace E] [T2Space E]
    {f : ℤ → E} {u w : E} {F : ℤ → Finset ℤ} {idx : ℤ → ℤ} (hmem : ∀ n m, m ∈ F n ↔ idx m = n)
    (hf : HasSum f u) (hg : HasSum (fun n ↦ ∑ m ∈ F n, f m) w) : w = u := by
  set U : ℕ → Finset ℤ := fun k ↦ Finset.Icc (-(k : ℤ)) k
  have hU : Tendsto U atTop atTop := tendsto_atTop_atTop.2 fun s ↦ ⟨s.sup Int.natAbs,
    fun k hk n hn ↦ Finset.mem_Icc.2 ⟨by have := (Finset.le_sup hn).trans hk; omega,
      by have := (Finset.le_sup hn).trans hk; omega⟩⟩
  have hS : Tendsto (fun k ↦ (U k).biUnion F) atTop atTop := tendsto_atTop_atTop.2 fun s ↦ by
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hU (s.image idx)
    exact ⟨K, fun k hk m hm ↦ Finset.mem_biUnion.2
      ⟨idx m, hK k hk (Finset.mem_image_of_mem idx hm), (hmem _ _).2 rfl⟩⟩
  exact tendsto_nhds_unique ((hg.comp hU).congr fun k ↦ (Finset.sum_biUnion fun n₁ _ n₂ _ hne ↦
    Finset.disjoint_left.2 fun m h₁ h₂ ↦
      hne (((hmem _ _).1 h₁).symm.trans ((hmem _ _).1 h₂))).symm) (hf.comp hS)

private def fiberFinset (lam : ℝ) (n : ℤ) : Finset ℤ :=
  (Finset.Icc ⌈(n : ℝ) / lam⌉ ⌊((n : ℝ) + 1) / lam⌋).filter fun m ↦ ⌊lam * (m : ℝ)⌋ = n

private theorem mem_fiberFinset {lam : ℝ} (hlam : 0 < lam) (n m : ℤ) :
    m ∈ fiberFinset lam n ↔ ⌊lam * (m : ℝ)⌋ = n := by
  simp only [fiberFinset, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨⟨Int.ceil_le.2 ((div_le_iff₀ hlam).2
      (by simpa only [h, mul_comm] using Int.floor_le (lam * (m : ℝ)))),
    Int.le_floor.2 ((le_div_iff₀ hlam).2
      (by simpa only [h, mul_comm] using (Int.lt_floor_add_one (lam * (m : ℝ))).le))⟩, h⟩⟩

private theorem eLpNorm_fiber_sum_le {lam c : ℝ} (hlam : 0 < lam) (hc : 0 ≤ c) {q : ℝ≥0∞}
    (hq : 1 ≤ q) {a b : ℤ → ℝ} (ha : ∀ m, 0 ≤ a m) (hb0 : ∀ n, 0 ≤ b n)
    (hpt : ∀ n, b n ≤ ∑ m ∈ fiberFinset lam n, c * a m) :
    eLpNorm b q Measure.count ≤ ENNReal.ofReal ((1 + lam⁻¹) * c) * eLpNorm a q Measure.count := by
  set K : ℤ → ℤ → ℝ≥0∞ := fun n m ↦ if m ∈ fiberFinset lam n then 1 else 0
  have hcard (n : ℤ) : ((fiberFinset lam n).card : ℝ) ≤ 1 + lam⁻¹ := by
    by_cases hne : (fiberFinset lam n).Nonempty
    · obtain ⟨m₀, hm₀⟩ := hne
      have hsub : fiberFinset lam n ⊆ Finset.Icc ⌈(n : ℝ) / lam⌉ ⌊((n : ℝ) + 1) / lam⌋ :=
        Finset.filter_subset _ _
      have hm₀_mem := Finset.mem_Icc.1 (hsub hm₀)
      have hci := Int.ofNat_le.2 (Finset.card_le_card hsub)
      rw [Int.card_Icc, Int.toNat_of_nonneg (by linarith [hm₀_mem.1.trans hm₀_mem.2])] at hci
      have hcr : ((fiberFinset lam n).card : ℝ) ≤
          (⌊((n : ℝ) + 1) / lam⌋ : ℝ) + 1 - (⌈(n : ℝ) / lam⌉ : ℝ) := by exact_mod_cast hci
      have hd : ((n : ℝ) + 1) / lam - (n : ℝ) / lam = lam⁻¹ := by
        rw [add_div, add_sub_cancel_left, one_div]
      linarith [Int.le_ceil ((n : ℝ) / lam), Int.floor_le (((n : ℝ) + 1) / lam)]
    · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty, Nat.cast_zero]; positivity
  have hrow (n : ℤ) : ∫⁻ m : ℤ, K n m ∂Measure.count ≤ ENNReal.ofReal (1 + lam⁻¹) := by
    rw [lintegral_count, tsum_eq_sum fun m hm ↦ ite_eq_right_iff.2 fun h ↦ (hm h).elim]
    simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul, mul_one,
      ← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal (hcard n)
  have hcol (m : ℤ) : ∫⁻ n : ℤ, K n m ∂Measure.count ≤ ENNReal.ofReal (1 + lam⁻¹) := by
    rw [lintegral_count, tsum_eq_single ⌊lam * (m : ℝ)⌋ fun n hn ↦
      ite_eq_right_iff.2 fun h ↦ (hn ((mem_fiberFinset hlam _ _).1 h).symm).elim]
    simp only [(mem_fiberFinset hlam _ _).2 rfl, ↓reduceIte, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [inv_pos.2 hlam])
  have hpt_e (n : ℤ) : ‖b n‖ₑ ≤ ‖∫⁻ m : ℤ, K n m * ENNReal.ofReal (c * a m) ∂Measure.count‖ₑ := by
    have hsum : (∑' m : ℤ, K n m * ENNReal.ofReal (c * a m)) =
        ∑ m ∈ fiberFinset lam n, ENNReal.ofReal (c * a m) :=
      (tsum_eq_sum fun m hm ↦ by simp [K, show m ∉ fiberFinset lam n from hm]).trans
        (Finset.sum_congr rfl fun m hm ↦ by simp [K, hm])
    rw [eNorm_eq_self, lintegral_count, Real.eNorm_of_nonneg (hb0 n), hsum,
      ← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ mul_nonneg hc (ha m)]
    exact ENNReal.ofReal_le_ofReal (hpt n)
  have hC_pos : 0 < 1 + lam⁻¹ := by positivity
  refine (eLpNorm_mono_eNorm_ae .of_discrete (Eventually.of_forall hpt_e)).trans <|
    (TauCeti.eLpNorm_lintegral_mul_le Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hq (Eventually.of_forall hrow)
      (Eventually.of_forall hcol)).trans ?_
  rw [← ENNReal.rpow_add _ _ (ENNReal.ofReal_pos.2 hC_pos).ne' ENNReal.ofReal_ne_top,
    sub_add_cancel, ENNReal.rpow_one, ENNReal.ofReal_mul hC_pos.le, mul_assoc]
  refine mul_le_mul_right ?_ _
  have heq_f : (fun m : ℤ ↦ ENNReal.ofReal (c * a m)) = fun m : ℤ ↦ ‖c • a m‖ₑ := by
    ext m; rw [smul_eq_mul, Real.eNorm_of_nonneg (mul_nonneg hc (ha m))]
  rw [heq_f, eLpNorm_eNorm _ .of_discrete, show (fun x ↦ c • a x) = c • a from rfl,
    eLpNorm_const_smul, Real.eNorm_of_nonneg hc]

private theorem exists_reiterateCJ_lift_of_lt {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Icc 0 1)
    (hθ₁ : θ₁ ∈ Icc 0 1) (hθlt : θ₀ < θ₁) (hη : η ∈ Ioo 0 1)
    {j₀ : C.inter →ₗ[𝕜] Y₀} {j₁ : C.inter →ₗ[𝕜] Y₁}
    (hj₀ : ∀ v, D.embed₀ (j₀ v) = C.fstToSum (C.interFst v))
    (hj₁ : ∀ v, D.embed₁ (j₁ v) = C.fstToSum (C.interFst v))
    {N₀ N₁ : ℝ} (hb₀ : ∀ s > 0, ∀ v : C.inter, ‖j₀ v‖ ≤ N₀ * (s ^ (-θ₀) * C.jFunctional s v))
    (hb₁ : ∀ s > 0, ∀ v : C.inter, ‖j₁ v‖ ≤ N₁ * (s ^ (-θ₁) * C.jFunctional s v))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C.SumSpace} (hu : u ∈ C.kMethod ((1 - η) * θ₀ + η * θ₁) q) :
    ∃ w : D.SumSpace, D.sumSpaceEmbed w = u ∧
      D.kMethodENorm η q w ≤ ENNReal.ofReal (max 0 (max N₀ N₁) * reiterateCJConst θ₀ θ₁ η q) *
        C.kMethodENorm ((1 - η) * θ₀ + η * θ₁) q u := by
  let _ : CompleteSpace D.SumSpace := inferInstance
  set lam := θ₁ - θ₀; have hlam : 0 < lam := sub_pos.2 hθlt; set θ := (1 - η) * θ₀ + η * θ₁
  have hθ_mem : θ ∈ Ioo 0 1 := ⟨by nlinarith [hθ₀.1, hθ₁.1, hη.1, hη.2],
    by nlinarith [hθ₀.2, hθ₁.2, hη.1, hη.2]⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  set N := max 0 (max N₀ N₁); have hN0 : 0 ≤ N := le_max_left _ _
  obtain ⟨v, hrep, hJ4⟩ := exists_isJRep_jFunctional_le hθ_mem hq0 hu
  set jInter : C.inter →ₗ[𝕜] D.inter :=
    { toFun x := ⟨(j₀ x, j₁ x), D.mem_inter_iff.2 ((hj₀ x).trans (hj₁ x).symm)⟩
      map_add' _ _ := by ext <;> simp
      map_smul' _ _ := by ext <;> simp }
  have hj_bound (s : ℝ) (hs : 0 < s) (x : C.inter) :
      D.jFunctional (s ^ lam) (jInter x) ≤ N * (s ^ (-θ₀) * C.jFunctional s x) := by
    have hN₀ : N₀ ≤ N := (le_max_left N₀ N₁).trans (le_max_right 0 _)
    have hN₁ : N₁ ≤ N := (le_max_right N₀ N₁).trans (le_max_right 0 _)
    rw [jFunctional_def, D.interFst_apply, D.interSnd_apply]; refine max_le
      ((hb₀ s hs x).trans (mul_le_mul_of_nonneg_right hN₀
        (mul_nonneg (Real.rpow_nonneg hs.le _) (jFunctional_nonneg x)))) ?_
    have hb := mul_le_mul_of_nonneg_left ((hb₁ s hs x).trans
      (mul_le_mul_of_nonneg_right hN₁
        (mul_nonneg (Real.rpow_nonneg hs.le _) (jFunctional_nonneg x))))
      (Real.rpow_nonneg hs.le lam)
    exact hb.trans_eq (by rw [mul_left_comm (s ^ lam) N, ← mul_assoc (s ^ lam),
      ← Real.rpow_add hs, show lam + -θ₁ = -θ₀ by dsimp [lam]; ring])
  set g : ℤ → D.inter := fun n ↦ ∑ m ∈ fiberFinset lam n, jInter (v m)
  set a : ℤ → ℝ := fun m ↦ (2 : ℝ) ^ (-θ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u
  have hg_pt (n : ℤ) : (2 : ℝ) ^ (-η * (n : ℝ)) * D.jFunctional ((2 : ℝ) ^ (n : ℝ)) (g n) ≤
      ∑ m ∈ fiberFinset lam n, 8 * N * a m := by
    have hj_sum : D.jFunctional ((2 : ℝ) ^ (n : ℝ)) (g n) ≤
        ∑ m ∈ fiberFinset lam n, D.jFunctional ((2 : ℝ) ^ (n : ℝ)) (jInter (v m)) := by
      dsimp only [g]; classical induction (fiberFinset lam n) using Finset.induction_on with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx, Finset.sum_insert hx]
        exact (jFunctional_add_le (by positivity) _ _).trans (add_le_add_right ih _)
    refine (mul_le_mul_of_nonneg_left hj_sum (by positivity)).trans ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun m hm ↦ ?_
    have hfl : ⌊lam * (m : ℝ)⌋ = n := (mem_fiberFinset hlam _ _).1 hm
    have hlo : (n : ℝ) ≤ lam * (m : ℝ) := by simpa only [hfl] using Int.floor_le (lam * (m : ℝ))
    have hhi : lam * (m : ℝ) ≤ (n : ℝ) + 1 := by
      simpa only [hfl] using (Int.lt_floor_add_one (lam * (m : ℝ))).le
    have hrat : (2 : ℝ) ^ (n : ℝ) / ((2 : ℝ) ^ (m : ℝ)) ^ lam ≤ 1 := by
      rw [← Real.rpow_mul two_pos.le, mul_comm (m : ℝ), div_le_one (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hlo
    have hj_m : D.jFunctional ((2 : ℝ) ^ (n : ℝ)) (jInter (v m)) ≤
        4 * N * ((2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u) := by
      refine (jFunctional_le_max_mul (s := ((2 : ℝ) ^ (m : ℝ)) ^ lam) (by positivity) _ _).trans <|
        (mul_le_mul (max_le le_rfl hrat) (hj_bound _ (by positivity) (v m))
          (jFunctional_nonneg _) zero_le_one).trans ?_
      rw [one_mul, ← Real.rpow_mul two_pos.le, mul_comm (m : ℝ)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hJ4 m) (by positivity))
        hN0).trans_eq (by ring)
    have hexp_le : (2 : ℝ) ^ (-η * (n : ℝ)) * (2 : ℝ) ^ (-θ₀ * (m : ℝ)) ≤
        2 * (2 : ℝ) ^ (-θ * (m : ℝ)) := by
      rw [← Real.rpow_add two_pos, show (2 : ℝ) * (2 : ℝ) ^ (-θ * (m : ℝ)) =
        (2 : ℝ) ^ (1 + -θ * (m : ℝ)) by rw [Real.rpow_add two_pos, Real.rpow_one]]
      refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
      have hid : -η * (n : ℝ) + -θ₀ * (m : ℝ) - (-θ * (m : ℝ)) =
          η * (lam * (m : ℝ) - (n : ℝ)) := by dsimp [θ, lam]; ring
      nlinarith [hη.1, hη.2, hhi, hid]
    exact (mul_le_mul_of_nonneg_left hj_m (by positivity)).trans <| by
      rw [show (2 : ℝ) ^ (-η * (n : ℝ)) *
        (4 * N * ((2 : ℝ) ^ (-θ₀ * (m : ℝ)) * C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u)) =
        4 * N * ((2 : ℝ) ^ (-η * (n : ℝ)) * (2 : ℝ) ^ (-θ₀ * (m : ℝ))) *
          C.kFunctional ((2 : ℝ) ^ (m : ℝ)) u by ring]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
        (kFunctional_nonneg (by positivity))).trans_eq (by dsimp [a]; ring)
  have hjseq_le : D.jSeqENorm η q g ≤
      ENNReal.ofReal ((1 + lam⁻¹) * (8 * N)) * eLpNorm a q Measure.count := by
    rw [D.jSeqENorm_def]; exact eLpNorm_fiber_sum_le hlam (by positivity) hq
      (fun _ ↦ mul_nonneg (by positivity) (kFunctional_nonneg (by positivity)))
      (fun _ ↦ mul_nonneg (by positivity) (jFunctional_nonneg _)) hg_pt
  have hg_lt : D.jSeqENorm η q g < ∞ := hjseq_le.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((mem_kMethod_iff_eLpNorm_dyadic_lt_top hq0).1 hu))
  have hw_hasSum := (D.summable_norm_fstToSum_of_jSeqENorm_lt_top hη hq0 hg_lt).1.of_norm.hasSum
  set w : D.SumSpace := ∑' n : ℤ, D.fstToSum (D.interFst (g n))
  refine ⟨w, hasSum_fiber_eq (mem_fiberFinset hlam) (C.isJRep_iff.1 hrep)
    ((hw_hasSum.map D.sumSpaceEmbed D.sumSpaceEmbed.continuous).congr_fun
      fun n ↦ by simp [g, map_sum, jInter, hj₀]), ?_⟩
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < (Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|) :=
    mul_pos (Real.rpow_pos_of_pos hlog2 _) (by positivity)
  have hm := mul_le_mul_right (ofReal_mul_eLpNorm_dyadic_le_kMethodENorm θ hq0 u)
    (ENNReal.ofReal ((Real.log 2) ^ q.toReal⁻¹ * (2 : ℝ) ^ (-|θ|)))⁻¹
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 hc_pos).ne' ENNReal.ofReal_ne_top,
    one_mul, ← ENNReal.ofReal_inv_of_pos hc_pos, mul_inv, ← Real.rpow_neg hlog2.le,
    ← Real.rpow_neg two_pos.le, neg_neg] at hm
  have h2θ : (2 : ℝ) ^ |θ| ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (abs_le.2 ⟨by linarith [hθ_mem.1], hθ_mem.2.le⟩)).trans_eq (Real.rpow_one 2)
  have hdyad' : eLpNorm a q Measure.count ≤
      ENNReal.ofReal (2 * (Real.log 2) ^ (-q.toReal⁻¹)) * C.kMethodENorm θ q u :=
    hm.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal
      ((mul_le_mul_of_nonneg_left h2θ (Real.rpow_nonneg hlog2.le _)).trans_eq (mul_comm _ _))) _)
  have h2η_le : (2 : ℝ) ^ |η| ≤ 2 := (Real.rpow_le_rpow_of_exponent_le one_le_two
    (abs_le.2 ⟨by linarith [hη.1], hη.2.le⟩)).trans_eq (Real.rpow_one 2)
  have hjS0 := (jKernelSum_pos hη).le
  have hjS1 := (jKernelSum_pos ⟨sub_pos.2 hη.2, sub_lt_self 1 hη.1⟩).le
  refine (D.kMethodENorm_le_mul_jMethodENorm hη hq w).trans <|
    (mul_le_mul (ENNReal.ofReal_le_ofReal (mul_le_mul
      (mul_le_mul_of_nonneg_left h2η_le (by positivity)) (le_add_of_nonneg_right hjS1) hjS0
      (by positivity))) ((D.jMethodENorm_le_of_isJRep (D.isJRep_iff.2 hw_hasSum)).trans
      (hjseq_le.trans (mul_le_mul_right hdyad' _))) zero_le zero_le).trans_eq ?_
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), reiterateCJConst_def,
    show |θ₁ - θ₀| = lam from abs_of_pos hlam]
  exact congrArg (· * C.kMethodENorm θ q u) (congrArg ENNReal.ofReal (by ring))
end ReiterateCJBase
section ReiterateCJ
variable {𝕜 X₀ X₁ V Y₀ Y₁ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ C.SumSpace)
/-- **`C_J`-reiteration lift theorem** for Banach couples `D` in `X₀ + X₁`. -/
theorem exists_reiterateCJ_lift {θ₀ θ₁ η : ℝ} (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1)
    (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) {j₀ : C.inter →ₗ[𝕜] Y₀} {j₁ : C.inter →ₗ[𝕜] Y₁}
    (hj₀ : ∀ v, D.embed₀ (j₀ v) = C.fstToSum (C.interFst v))
    (hj₁ : ∀ v, D.embed₁ (j₁ v) = C.fstToSum (C.interFst v))
    {N₀ N₁ : ℝ} (hb₀ : ∀ s > 0, ∀ v : C.inter, ‖j₀ v‖ ≤ N₀ * (s ^ (-θ₀) * C.jFunctional s v))
    (hb₁ : ∀ s > 0, ∀ v : C.inter, ‖j₁ v‖ ≤ N₁ * (s ^ (-θ₁) * C.jFunctional s v))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {u : C.SumSpace} (hu : u ∈ C.kMethod ((1 - η) * θ₀ + η * θ₁) q) :
    ∃ w : D.SumSpace, D.sumSpaceEmbed w = u ∧
      D.kMethodENorm η q w ≤ ENNReal.ofReal (max 0 (max N₀ N₁) * reiterateCJConst θ₀ θ₁ η q) *
        C.kMethodENorm ((1 - η) * θ₀ + η * θ₁) q u := by
  rcases lt_or_gt_of_ne hθne with hlt | hgt
  · exact exists_reiterateCJ_lift_of_lt C D hθ₀ hθ₁ hlt hη hj₀ hj₁ hb₀ hb₁ hq hu
  · have h1η : 1 - η ∈ Ioo 0 1 := ⟨sub_pos.2 hη.2, sub_lt_self 1 hη.1⟩
    have hθ_eq : (1 - (1 - η)) * θ₁ + (1 - η) * θ₀ = (1 - η) * θ₀ + η * θ₁ := by ring
    obtain ⟨w', hw'_emb, hw'_le⟩ := exists_reiterateCJ_lift_of_lt C D.symm hθ₁ hθ₀ hgt h1η
      hj₁ hj₀ hb₁ hb₀ hq (hθ_eq.symm ▸ hu)
    refine ⟨D.sumSpaceSymm.symm w', by rw [D.sumSpaceEmbed_sumSpaceSymm_symm, hw'_emb], ?_⟩
    rw [D.kMethodENorm_symm_symm]; rwa [hθ_eq, max_comm N₁ N₀, reiterateCJConst_symm] at hw'_le
section ReiterateCJMap
variable {θ₀ θ₁ η : ℝ} {q : ℝ≥0∞} [hq : Fact (1 ≤ q)]
  (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
  {j₀ : C.inter →ₗ[𝕜] Y₀} {j₁ : C.inter →ₗ[𝕜] Y₁}
  (hj₀ : ∀ v, D.embed₀ (j₀ v) = C.fstToSum (C.interFst v))
  (hj₁ : ∀ v, D.embed₁ (j₁ v) = C.fstToSum (C.interFst v))
  {N₀ N₁ : ℝ} (hb₀ : ∀ s > 0, ∀ v : C.inter, ‖j₀ v‖ ≤ N₀ * (s ^ (-θ₀) * C.jFunctional s v))
  (hb₁ : ∀ s > 0, ∀ v : C.inter, ‖j₁ v‖ ≤ N₁ * (s ^ (-θ₁) * C.jFunctional s v))
/-- **`C_J`-reiteration continuous inverse lift `(X₀, X₁)_{θ, q} →L[𝕜] (Y₀, Y₁)_{η, q}`.** -/
def reiterateCJ : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q →L[𝕜] D.KMethodSpace η q :=
  let lift u := exists_reiterateCJ_lift C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁ hq.out
    (KMethodSpace.toSumₗ_mem u)
  let w : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q → D.SumSpace := fun u ↦ (lift u).choose
  have hw_eq (u) : D.sumSpaceEmbed (w u) = KMethodSpace.toSumₗ u := (lift u).choose_spec.1
  have hc : 0 ≤ max 0 (max N₀ N₁) * reiterateCJConst θ₀ θ₁ η q :=
    mul_nonneg (le_max_left _ _) (reiterateCJConst_nonneg hη q)
  KMethodSpace.mkContinuousOfENorm D hc w
    (fun u₁ u₂ ↦ D.sumSpaceEmbed_injective <| by rw [map_add, hw_eq, hw_eq, hw_eq, map_add])
    (fun c u ↦ D.sumSpaceEmbed_injective <| by rw [map_smul, hw_eq, hw_eq, map_smul])
    fun u ↦ (lift u).choose_spec.2.trans_eq <| by
      rw [ENNReal.ofReal_mul hc, KMethodSpace.norm_def,
        ENNReal.ofReal_toReal (mem_kMethod_iff.1 (KMethodSpace.toSumₗ_mem u)).ne]

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_reiterateCJ
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    D.sumSpaceEmbed (KMethodSpace.toSumₗ (reiterateCJ C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁ u)) =
      KMethodSpace.toSumₗ u := by
  rw [reiterateCJ, KMethodSpace.toSumₗ_mkContinuousOfENorm]
  exact (exists_reiterateCJ_lift C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁ hq.out
    (KMethodSpace.toSumₗ_mem u)).choose_spec.1

/-- `reiterateCJ` lifts `KMethodSpace.toSum` across `D.sumSpaceEmbed`. -/
theorem sumSpaceEmbed_toSum_reiterateCJ (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    D.sumSpaceEmbed (KMethodSpace.toSum (reiterateCJ C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁ u)) =
      KMethodSpace.toSum u := by simp
end ReiterateCJMap
section ReiterateEquiv
variable {θ₀ θ₁ η : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
  (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
  {M₀ M₁ : ℝ} (hk₀ : ∀ t > 0, ∀ y₀ : Y₀, t ^ (-θ₀) * C.kFunctional t (D.embed₀ y₀) ≤ M₀ * ‖y₀‖)
  (hk₁ : ∀ t > 0, ∀ y₁ : Y₁, t ^ (-θ₁) * C.kFunctional t (D.embed₁ y₁) ≤ M₁ * ‖y₁‖)
  {j₀ : C.inter →ₗ[𝕜] Y₀} {j₁ : C.inter →ₗ[𝕜] Y₁}
  (hj₀ : ∀ v, D.embed₀ (j₀ v) = C.fstToSum (C.interFst v))
  (hj₁ : ∀ v, D.embed₁ (j₁ v) = C.fstToSum (C.interFst v))
  {N₀ N₁ : ℝ} (hb₀ : ∀ s > 0, ∀ v : C.inter, ‖j₀ v‖ ≤ N₀ * (s ^ (-θ₀) * C.jFunctional s v))
  (hb₁ : ∀ s > 0, ∀ v : C.inter, ‖j₁ v‖ ≤ N₁ * (s ^ (-θ₁) * C.jFunctional s v))
/-- **Lions–Peetre reiteration isomorphism `(Y₀, Y₁)_{η, q} ≃L[𝕜] (X₀, X₁)_{θ, q}`**. -/
def reiterateEquiv : D.KMethodSpace η q ≃L[𝕜] C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  ContinuousLinearEquiv.equivOfInverse
    (reiterateCK C D hθne hk₀ hk₁) (reiterateCJ C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁)
    (fun w ↦ KMethodSpace.ext <| D.sumSpaceEmbed_injective <| by simp)
    (fun u ↦ KMethodSpace.ext <| by simp)

@[simp, grind =] theorem toSumₗ_reiterateEquiv (w : D.KMethodSpace η q) :
    KMethodSpace.toSumₗ (reiterateEquiv C D hθ₀ hθ₁ hθne hη hk₀ hk₁ hj₀ hj₁ hb₀ hb₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSumₗ w) := toSumₗ_reiterateCK C D hθne hk₀ hk₁ w

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_reiterateEquiv_symm
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) : D.sumSpaceEmbed (KMethodSpace.toSumₗ
      ((reiterateEquiv C D hθ₀ hθ₁ hθne hη hk₀ hk₁ hj₀ hj₁ hb₀ hb₁).symm u)) =
      KMethodSpace.toSumₗ u :=
  sumSpaceEmbed_toSumₗ_reiterateCJ C D hθ₀ hθ₁ hθne hη hj₀ hj₁ hb₀ hb₁ u
end ReiterateEquiv
end ReiterateCJ
section ClassReiterate
variable {𝕜 X₀ X₁ V Y₀ Y₁ : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [CompleteSpace Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [CompleteSpace Y₁]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) (D : CompatibleCouple 𝕜 Y₀ Y₁ C.SumSpace)
  {θ₀ θ₁ η : ℝ} {q : ℝ≥0∞} [Fact (1 ≤ q)]
/-- **`𝒞_J`-reiteration continuous inverse lift** from `IsClassCJ` hypotheses. -/
def reiterateOfClassCJ (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (h₀ : C.IsClassCJ θ₀ D.embed₀) (h₁ : C.IsClassCJ θ₁ D.embed₁) :
    C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q →L[𝕜] D.KMethodSpace η q :=
  reiterateCJ C D hθ₀ hθ₁ hθne hη
    (C.isClassCJ_iff.1 h₀).2.choose_spec.choose_spec.1
    (C.isClassCJ_iff.1 h₁).2.choose_spec.choose_spec.1
    (C.isClassCJ_iff.1 h₀).2.choose_spec.choose_spec.2.2
    (C.isClassCJ_iff.1 h₁).2.choose_spec.choose_spec.2.2

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_reiterateOfClassCJ
    (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
    (h₀ : C.IsClassCJ θ₀ D.embed₀) (h₁ : C.IsClassCJ θ₁ D.embed₁)
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    D.sumSpaceEmbed (KMethodSpace.toSumₗ (reiterateOfClassCJ C D hθ₀ hθ₁ hθne hη h₀ h₁ u)) =
      KMethodSpace.toSumₗ u := by
  rw [reiterateOfClassCJ]; exact sumSpaceEmbed_toSumₗ_reiterateCJ C D hθ₀ hθ₁ hθne hη _ _ _ _ u

/-- `reiterateOfClassCJ` lifts `KMethodSpace.toSum` across `D.sumSpaceEmbed`. -/
theorem sumSpaceEmbed_toSum_reiterateOfClassCJ
    (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
    (h₀ : C.IsClassCJ θ₀ D.embed₀) (h₁ : C.IsClassCJ θ₁ D.embed₁)
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    D.sumSpaceEmbed (KMethodSpace.toSum (reiterateOfClassCJ C D hθ₀ hθ₁ hθne hη h₀ h₁ u)) =
      KMethodSpace.toSum u := by simp

/-- **Lions–Peetre reiteration isomorphism** for Banach spaces of class `𝒞(θ₀)` and `𝒞(θ₁)`. -/
def reiterateEquivOfClassC (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (h₀ : C.IsClassC θ₀ D.embed₀) (h₁ : C.IsClassC θ₁ D.embed₁) :
    D.KMethodSpace η q ≃L[𝕜] C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  ContinuousLinearEquiv.equivOfInverse
    (reiterateOfClassCK C D hθne h₀.isClassCK h₁.isClassCK)
    (reiterateOfClassCJ C D hθ₀ hθ₁ hθne hη h₀.isClassCJ h₁.isClassCJ)
    (fun w ↦ KMethodSpace.ext <| D.sumSpaceEmbed_injective <| by simp)
    (fun u ↦ KMethodSpace.ext <| by simp)

@[simp, grind =] theorem toSumₗ_reiterateEquivOfClassC
    (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
    (h₀ : C.IsClassC θ₀ D.embed₀) (h₁ : C.IsClassC θ₁ D.embed₁) (w : D.KMethodSpace η q) :
    KMethodSpace.toSumₗ (reiterateEquivOfClassC C D hθ₀ hθ₁ hθne hη h₀ h₁ w) =
      D.sumSpaceEmbed (KMethodSpace.toSumₗ w) :=
  toSumₗ_reiterateOfClassCK C D hθne h₀.isClassCK h₁.isClassCK w

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_reiterateEquivOfClassC_symm
    (hθ₀ : θ₀ ∈ Icc 0 1) (hθ₁ : θ₁ ∈ Icc 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1)
    (h₀ : C.IsClassC θ₀ D.embed₀) (h₁ : C.IsClassC θ₁ D.embed₁)
    (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    D.sumSpaceEmbed (KMethodSpace.toSumₗ
      ((reiterateEquivOfClassC C D hθ₀ hθ₁ hθne hη h₀ h₁).symm u)) = KMethodSpace.toSumₗ u :=
  sumSpaceEmbed_toSumₗ_reiterateOfClassCJ C D hθ₀ hθ₁ hθne hη h₀.isClassCJ h₁.isClassCJ u
end ClassReiterate
section RealScale
variable {𝕜 X₀ X₁ V : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {θ₀ θ₁ η : ℝ}
/-- **Lions–Peetre reiteration isomorphism for the real interpolation scale**
`((X₀, X₁)_{θ₀, q₀}, (X₀, X₁)_{θ₁, q₁})_{η, q} ≃L[𝕜] (X₀, X₁)_{(1 - η)θ₀ + ηθ₁, q}`. -/
def kMethodReiterateEquiv (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁)
    (hη : η ∈ Ioo 0 1) (q₀ q₁ q : ℝ≥0∞) [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] :
    (C.kMethodCouple θ₀ θ₁ q₀ q₁).KMethodSpace η q ≃L[𝕜]
      C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q :=
  reiterateEquivOfClassC C (C.kMethodCouple θ₀ θ₁ q₀ q₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη
    ((C.kMethodCouple_embed₀ θ₀ θ₁ q₀ q₁).symm ▸ KMethodSpace.isClassC hθ₀)
    ((C.kMethodCouple_embed₁ θ₀ θ₁ q₀ q₁).symm ▸ KMethodSpace.isClassC hθ₁)

@[simp, grind =] theorem toSumₗ_kMethodReiterateEquiv (hθ₀ : θ₀ ∈ Ioo 0 1) (hθ₁ : θ₁ ∈ Ioo 0 1)
    (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (q₀ q₁ q : ℝ≥0∞) [Fact (1 ≤ q₀)] [Fact (1 ≤ q₁)]
    [Fact (1 ≤ q)] (w : (C.kMethodCouple θ₀ θ₁ q₀ q₁).KMethodSpace η q) :
    KMethodSpace.toSumₗ (C.kMethodReiterateEquiv hθ₀ hθ₁ hθne hη q₀ q₁ q w) =
      (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed (KMethodSpace.toSumₗ w) :=
  toSumₗ_reiterateEquivOfClassC C (C.kMethodCouple θ₀ θ₁ q₀ q₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη _ _ w

@[simp, grind =] theorem sumSpaceEmbed_toSumₗ_kMethodReiterateEquiv_symm (hθ₀ : θ₀ ∈ Ioo 0 1)
    (hθ₁ : θ₁ ∈ Ioo 0 1) (hθne : θ₀ ≠ θ₁) (hη : η ∈ Ioo 0 1) (q₀ q₁ q : ℝ≥0∞) [Fact (1 ≤ q₀)]
    [Fact (1 ≤ q₁)] [Fact (1 ≤ q)] (u : C.KMethodSpace ((1 - η) * θ₀ + η * θ₁) q) :
    (C.kMethodCouple θ₀ θ₁ q₀ q₁).sumSpaceEmbed
      (KMethodSpace.toSumₗ ((C.kMethodReiterateEquiv hθ₀ hθ₁ hθne hη q₀ q₁ q).symm u)) =
      KMethodSpace.toSumₗ u :=
  sumSpaceEmbed_toSumₗ_reiterateEquivOfClassC_symm C (C.kMethodCouple θ₀ θ₁ q₀ q₁)
    (Ioo_subset_Icc_self hθ₀) (Ioo_subset_Icc_self hθ₁) hθne hη _ _ u
end RealScale
end TauCeti.CompatibleCouple
namespace MeasureTheory
/-! ### 3. Peetre–Lions Identification of Real Interpolation of `(L^1, L^∞)` with Lorentz Spaces -/

/-- Peetre's `(L^1(μ), L^∞(μ))` `K`-functional `inf {‖f₀‖_{L^1} + t ‖f₁‖_{L^∞} : f₀ + f₁ = f}`. -/
def kFunctionalOneTop {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E] [Add E]
    (f : α → E) (μ : Measure α) (t : ℝ) : ℝ≥0∞ :=
  ⨅ (f₀ : α → E) (f₁ : α → E) (_ : f₀ + f₁ = f), eLpNorm f₀ 1 μ + ENNReal.ofReal t * eLpNorm f₁ ∞ μ

/-- Definitional unfolding of `MeasureTheory.kFunctionalOneTop`. -/
theorem kFunctionalOneTop_def {α E : Type*} [MeasurableSpace α] [TopologicalSpace E] [ENorm E]
    [Add E] (f : α → E) (μ : Measure α) (t : ℝ) : kFunctionalOneTop f μ t =
      ⨅ (f₀ : α → E) (f₁ : α → E) (_ : f₀ + f₁ = f),
        eLpNorm f₀ 1 μ + ENNReal.ofReal t * eLpNorm f₁ ∞ μ := (rfl)

@[simp, grind =] theorem kFunctionalOneTop_zero {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] (μ : Measure α) (t : ℝ) :
    kFunctionalOneTop (0 : α → E) μ t = 0 :=
  le_antisymm (iInf_le_of_le 0 (iInf_le_of_le 0 (iInf_le_of_le (zero_add 0) (by simp)))) bot_le

@[simp, grind =] theorem kFunctionalOneTop_of_nonpos {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] (f : α → E) (μ : Measure α) {t : ℝ} (ht : t ≤ 0) :
    kFunctionalOneTop f μ t = 0 := le_antisymm (iInf_le_of_le 0 (iInf_le_of_le f
      (iInf_le_of_le (zero_add f) (by simp [ENNReal.ofReal_of_nonpos ht])))) bot_le

@[simp, grind =] theorem kFunctionalOneTop_zero_measure {α E : Type*} [MeasurableSpace α]
    [TopologicalSpace E] [ESeminormedAddMonoid E] (f : α → E) (t : ℝ) :
    kFunctionalOneTop f (0 : Measure α) t = 0 :=
  le_antisymm (iInf_le_of_le f (iInf_le_of_le 0 (iInf_le_of_le (add_zero f) (by simp)))) bot_le

private theorem essSup_rpow_mul_maximalRearrangement {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (g : α → ℝ≥0∞) {γ : ℝ} (hγ : 0 < γ) :
    essSup (fun t : ℝ ↦ ENNReal.ofReal t ^ γ * μ.maximalRearrangement g t) TauCeti.multHaar =
      ⨆ s ∈ Ioi (0 : ℝ), ENNReal.ofReal s ^ γ * μ.maximalRearrangement g s := by
  set φ : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal t ^ γ * μ.maximalRearrangement g t
  refine le_antisymm (essSup_le_of_ae_le _ ?_) (iSup₂_le fun s (hs : 0 < s) ↦ ?_)
  · filter_upwards [TauCeti.ae_pos_multHaar] with t ht; exact le_biSup φ ht
  · have hsup : φ s = ⨆ δ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ γ) * φ s := by
      have hnb : (𝓝[Ioo (0 : ℝ) 1] 1).NeBot := mem_closure_iff_nhdsWithin_neBot.1
        (by rw [closure_Ioo zero_ne_one]; exact right_mem_Icc.2 zero_le_one)
      let _ := hnb
      have htend : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ γ)) (𝓝[Ioo (0 : ℝ) 1] 1) (𝓝 1) := by
        have hc : ContinuousAt (fun δ : ℝ ↦ ENNReal.ofReal (δ ^ γ)) 1 :=
          ENNReal.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_rpow_const 1 γ (Or.inl one_ne_zero))
        simpa only [Function.comp_def, Real.one_rpow, ENNReal.ofReal_one] using
          hc.tendsto.mono_left nhdsWithin_le_nhds
      have hsub : ⨆ δ ∈ Ioo (0 : ℝ) 1, ENNReal.ofReal (δ ^ γ) = 1 :=
        le_antisymm (iSup₂_le fun δ hδ ↦ ENNReal.ofReal_le_one.2
          (Real.rpow_le_one hδ.1.le hδ.2.le hγ.le))
          (le_of_tendsto htend (eventually_mem_nhdsWithin.mono fun δ hδ ↦
            le_biSup (fun x ↦ ENNReal.ofReal (x ^ γ)) hδ))
      simp_rw [← ENNReal.iSup_mul, hsub, one_mul]
    change φ s ≤ essSup φ TauCeti.multHaar; rw [hsup]; refine iSup₂_le fun δ ⟨hδ0, hδ1⟩ ↦ ?_
    have hδs : 0 < δ * s := mul_pos hδ0 hs; have hlt : δ * s < s := mul_lt_of_lt_one_left hs hδ1
    have hpos : TauCeti.multHaar (Ico (δ * s) s) ≠ 0 := (TauCeti.multHaar_Ico hδs hlt.le).symm ▸
      (ENNReal.ofReal_pos.2 (sub_pos.2 (Real.log_lt_log hδs hlt))).ne'
    obtain ⟨r, hr, hle⟩ : ∃ r ∈ Ico (δ * s) s, φ r ≤ essSup φ TauCeti.multHaar := by
      by_contra! h; exact hpos (measure_mono_null (fun r hr ↦ (h r hr).not_ge)
        (ae_iff.1 (ae_le_essSup (f := φ))))
    refine le_trans ?_ hle; dsimp only [φ]; rw [← mul_assoc, ENNReal.ofReal_rpow_of_pos hs,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hδ0.le γ), ← Real.mul_rpow hδ0.le hs.le,
      ← ENNReal.ofReal_rpow_of_pos hδs]
    exact mul_le_mul (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hr.1) hγ.le)
      (μ.antitone_maximalRearrangement g hr.2.le) zero_le zero_le
section PeetreLorentz
variable {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α}
/-- Peetre's rearrangement formula `K_{1, ∞}(t, f) = ∫_{(0, t]} f*(s) ds`. -/
theorem kFunctionalOneTop_eq_lintegral_decreasingRearrangement {f : α → E}
    (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    kFunctionalOneTop f μ t = ∫⁻ s in Ioc 0 t, μ.decreasingRearrangement (‖f ·‖ₑ) s :=
  (μ.lintegral_decreasingRearrangement_enorm_eq_iInf_eLpNorm hf t).symm

/-- Maximal-rearrangement identity `K_{1, ∞}(t, f) = t * f**(t)`. -/
theorem kFunctionalOneTop_eq_ofReal_mul_maximalRearrangement {f : α → E}
    (hf : AEStronglyMeasurable f μ) (t : ℝ) :
    kFunctionalOneTop f μ t = ENNReal.ofReal t * μ.maximalRearrangement (‖f ·‖ₑ) t := by
  rw [kFunctionalOneTop_eq_lintegral_decreasingRearrangement hf t,
    μ.ofReal_mul_maximalRearrangement]

/-- **Exact Calderón–Peetre identity** with `eMaximalLorentzNorm` (`p = (1 - θ)⁻¹`). -/
theorem eLpNorm_rpow_neg_mul_kFunctionalOneTop_eq_eMaximalLorentzNorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {q : ℝ≥0∞} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * kFunctionalOneTop f μ t)
        q TauCeti.multHaar = eMaximalLorentzNorm f (ENNReal.ofReal (1 - θ)⁻¹) q μ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2; set p := ENNReal.ofReal (1 - θ)⁻¹
  have hp0 : p ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 h1θ)).ne'
  have hpinv : (p⁻¹).toReal = 1 - θ := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (inv_nonneg.2 h1θ.le), inv_inv]
  have hmeas_max : AEStronglyMeasurable (fun t : ℝ ↦
      ENNReal.ofReal t ^ (1 - θ) * μ.maximalRearrangement (‖f ·‖ₑ) t) TauCeti.multHaar :=
    ((ENNReal.measurable_ofReal.pow_const _).mul
      (μ.measurable_maximalRearrangement _)).aestronglyMeasurable
  have hcongr : (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * kFunctionalOneTop f μ t) =ᵐ[
      TauCeti.multHaar] fun t ↦ ENNReal.ofReal t ^ (1 - θ) * μ.maximalRearrangement (‖f ·‖ₑ) t := by
    filter_upwards [TauCeti.ae_pos_multHaar] with t ht
    rw [kFunctionalOneTop_eq_ofReal_mul_maximalRearrangement hf t, ← mul_assoc,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg ht.le _), ENNReal.ofReal_rpow_of_pos ht,
      ← Real.rpow_add_one ht.ne', show -θ + 1 = 1 - θ by ring]
  rw [eLpNorm_congr_ae hcongr]; rcases eq_or_ne q 0 with rfl | hq0
  · rw [eLpNorm_exponent_zero hmeas_max, eMaximalLorentzNorm_exponent_zero_right]
  rcases eq_or_ne q ∞ with rfl | hqtop
  · rw [eLpNorm_exponent_top hmeas_max, eMaximalLorentzNorm_top_right f hp0 μ, hpinv, eLpNormEssSup]
    simp only [eNorm_eq_self]; exact essSup_rpow_mul_maximalRearrangement μ _ h1θ
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hqtop hmeas_max,
      eMaximalLorentzNorm_eq_lintegral_rpow f hp0 hq0 hqtop μ, hpinv, one_div,
      ENNReal.toReal_inv, TauCeti.multHaar_def,
      lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    congr 1; refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    dsimp only [Pi.mul_apply]; rw [eNorm_eq_self, ENNReal.ofReal_inv_of_pos hs, mul_comm]

/-- **Lower Peetre–Lions Lorentz bound** (`p = (1 - θ)⁻¹`). -/
theorem eLorentzNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {q : ℝ≥0∞} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLorentzNorm f (ENNReal.ofReal (1 - θ)⁻¹) q μ ≤
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * kFunctionalOneTop f μ t)
        q TauCeti.multHaar := by
  rw [eLpNorm_rpow_neg_mul_kFunctionalOneTop_eq_eMaximalLorentzNorm hθ hf]
  exact eLorentzNorm_le_eMaximalLorentzNorm f _ q μ

/-- **Upper Peetre–Lions Lorentz bound** (`θ ∈ (0, 1)`, `p = (1 - θ)⁻¹`, `1 ≤ q`). -/
theorem eLpNorm_rpow_neg_mul_kFunctionalOneTop_le_eLorentzNorm {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * kFunctionalOneTop f μ t) q TauCeti.multHaar ≤
      ENNReal.ofReal θ⁻¹ * eLorentzNorm f (ENNReal.ofReal (1 - θ)⁻¹) q μ := by
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2; set p := ENNReal.ofReal (1 - θ)⁻¹
  have hp1 : 1 < p := ENNReal.ofReal_one ▸
    (ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h1θ)).2 ((one_lt_inv₀ h1θ).2 (sub_lt_self 1 hθ.1))
  have hratio : p.toReal / (p.toReal - 1) = θ⁻¹ := by
    rw [ENNReal.toReal_ofReal (inv_nonneg.2 h1θ.le)]
    have h1 := h1θ.ne'; have h0 := hθ.1.ne'; field_simp; rw [sub_sub_cancel, div_self h0]
  rw [eLpNorm_rpow_neg_mul_kFunctionalOneTop_eq_eMaximalLorentzNorm hθ hf]
  refine (eMaximalLorentzNorm_le_const_mul_eLorentzNorm hp1 hq f μ).trans_eq ?_
  rw [ite_eq_right_iff.2 fun h ↦ (ENNReal.ofReal_ne_top h).elim, hratio]

private theorem one_sub_toReal_inv_mem_Ioo {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞) :
    1 - p.toReal⁻¹ ∈ Ioo 0 1 ∧ ENNReal.ofReal (1 - (1 - p.toReal⁻¹))⁻¹ = p := by
  have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  exact ⟨⟨sub_pos.2 (inv_lt_one_of_one_lt₀ hp_real),
    sub_lt_self 1 (inv_pos.2 (zero_lt_one.trans hp_real))⟩,
    by rw [sub_sub_cancel, inv_inv, ENNReal.ofReal_toReal hptop]⟩

/-- **Diagonal lower `L^p` bound** (`1 < p < ∞`). -/
theorem eLpNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    {f : α → E} (hf : AEStronglyMeasurable f μ) : eLpNorm f p μ ≤
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 - p.toReal⁻¹))) * kFunctionalOneTop f μ t)
        p TauCeti.multHaar := by
  obtain ⟨hθ, hp_eq⟩ := one_sub_toReal_inv_mem_Ioo hp1 hptop
  rw [← eLorentzNorm_same_eq_eLpNorm hf p]; nth_rw 1 [← hp_eq]
  exact eLorentzNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop hθ hf

/-- **Diagonal upper `L^p` bound** (`1 < p < ∞`). -/
theorem eLpNorm_rpow_neg_mul_kFunctionalOneTop_le_eLpNorm {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ∞)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 - p.toReal⁻¹))) * kFunctionalOneTop f μ t)
        p TauCeti.multHaar ≤ ENNReal.ofReal (p.toReal / (p.toReal - 1)) * eLpNorm f p μ := by
  obtain ⟨hθ, hp_eq⟩ := one_sub_toReal_inv_mem_Ioo hp1 hptop; have hp_real : 1 < p.toReal :=
    ENNReal.toReal_one ▸ (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).2 hp1
  have hconst : (1 - p.toReal⁻¹)⁻¹ = p.toReal / (p.toReal - 1) := by
    have := (zero_lt_one.trans hp_real).ne'; have := (sub_pos.2 hp_real).ne'; field_simp
  refine (eLpNorm_rpow_neg_mul_kFunctionalOneTop_le_eLorentzNorm hθ hp1.le hf).trans_eq ?_
  rw [hp_eq, hconst, eLorentzNorm_same_eq_eLpNorm hf p]

/-- **Lorentz-space membership equivalence via `(L^1, L^∞)` real interpolation**. -/
theorem memLorentz_iff_eLpNorm_rpow_neg_mul_kFunctionalOneTop_lt_top {θ : ℝ} (hθ : θ ∈ Ioo 0 1)
    {q : ℝ≥0∞} (hq : 1 ≤ q) {f : α → E} (hf : AEStronglyMeasurable f μ) :
    MemLorentz f (ENNReal.ofReal (1 - θ)⁻¹) q μ ↔
      eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-θ)) * kFunctionalOneTop f μ t)
        q TauCeti.multHaar < ∞ := by
  rw [memLorentz_iff, and_iff_right hf]
  exact ⟨fun h ↦ (eLpNorm_rpow_neg_mul_kFunctionalOneTop_le_eLorentzNorm hθ hq hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h),
    fun h ↦ (eLorentzNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop hθ hf).trans_lt h⟩
end PeetreLorentz
/-- Non-vacuity witness on `(ℝ, volume)` via `1_{(0, 1)}` at `(θ, q) = (1 / 2, 2)`. -/
theorem exists_ne_zero_kFunctionalOneTop_witness : ∃ f : ℝ → ℝ, AEStronglyMeasurable f volume ∧
    0 < eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
      kFunctionalOneTop f volume t) 2 TauCeti.multHaar ∧
    eLpNorm (fun t : ℝ ↦ ENNReal.ofReal (t ^ (-(1 / 2 : ℝ))) *
      kFunctionalOneTop f volume t) 2 TauCeti.multHaar < ∞ := by
  set f : ℝ → ℝ := (Ioo (0 : ℝ) 1).indicator fun _ ↦ (1 : ℝ)
  have hf : AEStronglyMeasurable f volume := aestronglyMeasurable_const.indicator measurableSet_Ioo
  have hθ : (1 / 2 : ℝ) ∈ Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hp : ENNReal.ofReal (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
  have hlor : eLorentzNorm f 2 2 volume = 1 := by
    rw [eLorentzNorm_indicator (Ioo (0 : ℝ) 1) (1 : ℝ) two_ne_zero ENNReal.ofNat_ne_top
      two_ne_zero ENNReal.ofNat_ne_top volume]; simp [Real.volume_Ioo]
  refine ⟨f, hf, ?_, ?_⟩
  · have hlo := eLorentzNorm_le_eLpNorm_rpow_neg_mul_kFunctionalOneTop hθ (q := 2) hf
    rw [hp, hlor] at hlo; exact zero_lt_one.trans_le hlo
  · exact (memLorentz_iff_eLpNorm_rpow_neg_mul_kFunctionalOneTop_lt_top hθ one_le_two hf).1
      (memLorentz_iff.2 ⟨hf, by rw [hp, hlor]; exact ENNReal.one_lt_top⟩)
end MeasureTheory
