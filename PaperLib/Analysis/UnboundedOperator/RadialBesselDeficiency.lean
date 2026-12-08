/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.ComplexBesselK
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.HankelRay
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ImaginaryOrderBasis
public import PaperLib.Analysis.UnboundedOperator.Deficiency
public import PaperLib.Analysis.UnboundedOperator.RadialBessel
public import PaperLib.Analysis.UnboundedOperator.RadialBesselRegularity

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Bounds
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Deficiency Indices and Self-Adjoint Extensions of Minimal Radial Bessel Operators

Weyl limit-point / limit-circle classification, deficiency spaces and indices, and explicit
von Neumann one-parameter self-adjoint extensions for the minimal radial Bessel operator
`h_0(σ) f(r) = -f''(r) - r⁻¹ f'(r) + (σ / r²) f(r)` on `C_c^∞((0, ∞), ℂ) ⊂ L²((0, ∞), r dr; ℂ)`
for all real couplings `σ : ℝ`.

## Main declarations

* `Complex.besselK_star`, `Complex.exists_pos_besselK_mul_ne_zero`,
  `Complex.integrableOn_mul_norm_besselI_add_besselK_sq_iff`: Schwarz reflection, ray
  non-vanishing, and exact weighted `L²((0, ∞), r dr)` threshold for real-order modified Bessel
  combinations `c I_ν(β r) + d K_ν(β r)`.
* `LinearPMap.isEssentiallySelfAdjoint_iff_deficiency_eq_bot`, `LinearPMap.neumannExtension`,
  `LinearPMap.isSelfAdjoint_neumannExtension`, `LinearPMap.neumannExtension_eq_iff`,
  `LinearPMap.eq_neumannExtension_of_isSelfAdjoint`: abstract `(1, 1)` von Neumann self-adjoint
  extension parametrization.
* `MeasureTheory.radialBesselMode`, `MeasureTheory.radialBesselImagMode`: deficiency modes
  `r ↦ K_ν(β r)` (`|ν| < 1`) and `r ↦ K_{i τ}(β r)` in `L²((0, ∞), r dr; ℂ)` (with equal norms
  on conjugate rays via `norm_radialBesselMode_conj` and `norm_radialBesselImagMode_conj`).
* `MeasureTheory.deficiencySubspace_radialBesselPreOp_sq`,
  `MeasureTheory.deficiencySubspace_radialBesselPreOp_sq_eq_bot`,
  `MeasureTheory.deficiencySubspace_radialBesselPreOp_neg_sq`,
  `MeasureTheory.deficiencyIndexPlus_radialBesselPreOp_sq`,
  `MeasureTheory.deficiencyIndexMinus_radialBesselPreOp_sq`,
  `MeasureTheory.deficiencyIndexPlus_radialBesselPreOp_neg_sq`,
  `MeasureTheory.deficiencyIndexMinus_radialBesselPreOp_neg_sq`,
  `MeasureTheory.isEssentiallySelfAdjoint_radialBesselPreOp_iff`: exact Weyl dichotomy showing
  `h_0(σ)` is essentially self-adjoint iff `1 ≤ σ` and has deficiency indices `(1, 1)` for
  `σ < 1`.
* `MeasureTheory.radialBesselSelfAdjointExt`, `MeasureTheory.radialBesselImagSelfAdjointExt`:
  explicit `ρ ∈ ℝ`-parametrized self-adjoint extensions
  `f_m + C (u_+ + e^{i ρ} u_-)` for `0 ≤ σ < 1` and `σ < 0`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped InnerProductSpace LinearPMap ComplexConjugate Topology Real ContDiff

/-! ### 1. Real-order modified Bessel Schwarz reflection, non-vanishing, and weighted `L²` -/

namespace Complex

/-- Schwarz reflection symmetry `besselK ν (star z) = star (besselK ν z)` for `ν : ℝ` and `z : ℂ`.
On the open right half-plane `0 < z.re` this reflects the convergent Schläfli integral; elsewhere
it holds via the Bochner integral convention. -/
theorem besselK_star (ν : ℝ) (z : ℂ) :
    besselK ν (star z) = star (besselK ν z) := by
  rw [besselK_def, besselK_def]
  simp only [← starRingEnd_apply, ← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  change exp (-starRingEnd ℂ z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ) =
    starRingEnd ℂ (exp (-z * (Real.cosh t : ℂ)) * (Real.cosh (ν * t) : ℂ))
  rw [map_mul, ← exp_conj, map_mul, map_neg, conj_ofReal, conj_ofReal]

/-- Non-vanishing witness along any right-half-plane ray: for `ν : ℝ` and `0 < β.re`, there
exists `r > 0` with `Complex.besselK ν (β * r) ≠ 0`. -/
theorem exists_pos_besselK_mul_ne_zero (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    ∃ r : ℝ, 0 < r ∧ besselK ν (β * (r : ℂ)) ≠ 0 := by
  by_contra hzero
  push Not at hzero
  have han : AnalyticOnNhd ℂ (besselK ν) {z : ℂ | 0 < z.re} := analyticOnNhd_besselK ν
  have hβ0 : β ≠ 0 := fun h0 ↦ by simp [h0] at hβ
  let seq : ℕ → ℂ := fun n ↦ β * (((1 + ((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ)
  have htend : Tendsto seq atTop (𝓝[≠] β) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n heq ↦ ?_⟩
    · have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 1) := by
        simpa [one_div] using
          (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [seq, Function.comp_def] using ((continuous_ofReal.tendsto 1).comp h1).const_mul β
    · have h1 : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ = 1 :=
        ofReal_injective (mul_left_cancel₀ hβ0 (by simpa [seq] using heq :
          β * (((1 + ((n : ℝ) + 1)⁻¹ : ℝ)) : ℂ) = β * 1))
      linarith [(by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹)]
  have heq_zero : EqOn (besselK ν) 0 {z : ℂ | 0 < z.re} :=
    han.eqOn_of_preconnected_of_frequently_eq analyticOnNhd_const
      (convex_halfSpace_re_gt 0).isPreconnected hβ
      (htend.frequently (Frequently.of_forall fun n ↦ hzero _ (by positivity)))
  have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have h0 := heq_zero h1
  rw [← ofReal_one, besselK_ofReal ν 1] at h0
  exact (Real.besselK_pos ν one_pos).ne' (ofReal_eq_zero.mp h0)

private lemma integrableOn_mul_norm_besselK_sq_Ioi_one (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    IntegrableOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 1) := by
  have hcont : ContinuousOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 1) :=
    continuousOn_id.mul (ContinuousOn.pow (((differentiableOn_besselK ν).continuousOn.comp
      (continuous_const.mul continuous_ofReal).continuousOn
        fun _ hr ↦ by simpa [mul_re] using mul_pos hβ (zero_lt_one.trans hr)).norm) 2)
  set C : ℝ := (2 * Real.pi / β.re) * Real.exp (ν ^ 2 / β.re)
  have hexp : IntegrableOn (fun r : ℝ ↦ C * Real.exp ((-2 * β.re) * r)) (Ioi 1) :=
    (integrableOn_exp_mul_Ioi (by linarith) 1).const_mul C
  refine hexp.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
  have hr : 0 < r := zero_lt_one.trans hr1
  have hx : 0 < β.re * r := mul_pos hβ hr
  have hle1 : ‖besselK ν (β * (r : ℂ))‖ ≤ Real.besselK ν (β.re * r) := by
    simpa [mul_re] using norm_besselK_le ν (β * (r : ℂ))
  have hle2 : Real.besselK ν (β.re * r) ≤
      Real.sqrt (2 * Real.pi / (β.re * r)) *
        Real.exp (-(β.re * r) + ν ^ 2 / (2 * (β.re * r))) :=
    Real.besselK_le_sqrt_two_mul_pi_div_mul_exp ν hx
  have hle : ‖besselK ν (β * (r : ℂ))‖ ≤
      Real.sqrt (2 * Real.pi / (β.re * r)) *
        Real.exp (-(β.re * r) + ν ^ 2 / (2 * (β.re * r))) :=
    hle1.trans hle2
  have hsq : r * ‖besselK ν (β * (r : ℂ))‖ ^ 2 ≤
      r * (Real.sqrt (2 * Real.pi / (β.re * r)) *
        Real.exp (-(β.re * r) + ν ^ 2 / (2 * (β.re * r)))) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hle 2) hr.le
  have hsimp : r * (Real.sqrt (2 * Real.pi / (β.re * r)) *
        Real.exp (-(β.re * r) + ν ^ 2 / (2 * (β.re * r)))) ^ 2 =
      (2 * Real.pi / β.re) * Real.exp (ν ^ 2 / (β.re * r)) * Real.exp ((-2 * β.re) * r) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    have hmul : (2 : ℕ) * (-(β.re * r) + ν ^ 2 / (2 * (β.re * r))) =
        ν ^ 2 / (β.re * r) + (-2 * β.re) * r := by
      push_cast; field_simp [hβ.ne', hr.ne']; ring
    rw [hmul, Real.exp_add]
    field_simp [hβ.ne', hr.ne']
  have hexp_le : Real.exp (ν ^ 2 / (β.re * r)) ≤ Real.exp (ν ^ 2 / β.re) := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_left (sq_nonneg ν) hβ ?_)
    exact le_mul_of_one_le_right hβ.le hr1.le
  rw [Real.norm_of_nonneg (by positivity)]
  calc r * ‖besselK ν (β * (r : ℂ))‖ ^ 2
      ≤ (2 * Real.pi / β.re) * Real.exp (ν ^ 2 / (β.re * r)) * Real.exp ((-2 * β.re) * r) :=
        hsq.trans_eq hsimp
    _ ≤ C * Real.exp ((-2 * β.re) * r) := by
        dsimp only [C]
        gcongr

/-- Weighted `L²((0, ∞), r dr)` criterion for real-order radial modified Bessel combinations
`r ↦ c * I_ν(β * r) + d * K_ν(β * r)` when `0 < β.re`:
integrability on `(0, ∞)` holds if and only if `c = 0` and either `|ν| < 1` or `d = 0`. -/
theorem integrableOn_mul_norm_besselI_add_besselK_sq_iff (ν : ℝ) {β : ℂ} (hβ : 0 < β.re)
    (c d : ℂ) :
    IntegrableOn (fun r : ℝ ↦ r * ‖c * besselI (ν : ℂ) (β * (r : ℂ)) +
      d * besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 0) ↔ c = 0 ∧ (|ν| < 1 ∨ d = 0) := by
  constructor
  · intro hint
    have hc0 : c = 0 := by
      by_contra hc
      have hK_int : IntegrableOn
          (fun r : ℝ ↦ r * ‖d * besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 1) :=
        IntegrableOn.congr_fun
          ((integrableOn_mul_norm_besselK_sq_Ioi_one ν hβ).const_mul (‖d‖ ^ 2))
          (fun r _ ↦ by simp only [norm_mul, mul_pow]; ring) measurableSet_Ioi
      have hcI_int : IntegrableOn
          (fun r : ℝ ↦ r * ‖c * besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2) (Ioi 1) := by
        have hcont : ContinuousOn
            (fun r : ℝ ↦ r * ‖c * besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2) (Ioi 1) :=
          continuousOn_id.mul (ContinuousOn.pow ((continuousOn_const.mul
            ((analyticOnNhd_besselI (ν : ℂ)).continuousOn.comp
              (continuous_const.mul continuous_ofReal).continuousOn
              fun _ hr ↦ mem_slitPlane_iff.mpr
                (Or.inl (by simpa [mul_re] using mul_pos hβ (zero_lt_one.trans hr))))).norm) 2)
        have hint1 : IntegrableOn (fun r : ℝ ↦ r * ‖c * besselI (ν : ℂ) (β * (r : ℂ)) +
            d * besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 1) :=
          hint.mono_set (Ioi_subset_Ioi zero_le_one)
        refine ((hint1.add hK_int).const_mul 2).mono'
          (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
        have hr : 0 < r := zero_lt_one.trans hr1
        have htri : ‖c * besselI (ν : ℂ) (β * (r : ℂ))‖ ≤
            ‖c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ))‖ +
            ‖d * besselK ν (β * (r : ℂ))‖ := by
          simpa using norm_sub_le
            (c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ)))
            (d * besselK ν (β * (r : ℂ)))
        have hsq : ‖c * besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2 ≤
            2 * (‖c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ))‖ ^ 2 +
              ‖d * besselK ν (β * (r : ℂ))‖ ^ 2) := by
          nlinarith [sq_nonneg (‖c * besselI (ν : ℂ) (β * (r : ℂ)) +
                d * besselK ν (β * (r : ℂ))‖ -
              ‖d * besselK ν (β * (r : ℂ))‖),
            norm_nonneg (c * besselI (ν : ℂ) (β * (r : ℂ)))]
        rw [Real.norm_of_nonneg (by positivity)]; simp only [Pi.add_apply]; nlinarith
      have hI_int : IntegrableOn (fun r : ℝ ↦ r * ‖besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2)
          (Ioi 1) := by
        have hc2 : 0 < ‖c‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hc)
        refine IntegrableOn.congr_fun (hcI_int.const_mul (‖c‖ ^ 2)⁻¹) (fun r _ ↦ ?_)
          measurableSet_Ioi
        rw [norm_mul, mul_pow]; field_simp [hc2.ne']
      have hray : Tendsto (fun r : ℝ ↦ ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * β)) ^ ((1 / 2 : ℝ) : ℂ)) *
          exp (-((r : ℂ) * β)) * besselI (ν : ℂ) ((r : ℂ) * β)‖) atTop (𝓝 1) := by
        simpa using (tendsto_cpow_half_mul_cexp_neg_mul_besselI (ν := ν) hβ).norm
      obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
        (hray.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
      set R : ℝ := max R₁ 1
      have hβ_pos : 0 < ‖β‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hβ
      set m : ℝ := 1 / (8 * Real.pi * ‖β‖)
      have hconst : IntegrableOn (fun _ : ℝ ↦ m) (Ioi R) := by
        refine (hI_int.mono_set (Ioi_subset_Ioi (le_max_right R₁ 1))).mono'
          aestronglyMeasurable_const ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hrR : R < r)
        have hr : 0 < r := lt_of_le_of_lt (by positivity) hrR
        have hgt := hR₁ r ((le_max_left R₁ 1).trans hrR.le)
        have hnorm : ‖((2 * (Real.pi : ℂ) * ((r : ℂ) * β)) ^ ((1 / 2 : ℝ) : ℂ)) *
              exp (-((r : ℂ) * β)) * besselI (ν : ℂ) ((r : ℂ) * β)‖ =
            Real.sqrt (2 * Real.pi * r * ‖β‖) * Real.exp (-β.re * r) *
              ‖besselI (ν : ℂ) (β * (r : ℂ))‖ := by
          rw [norm_mul, norm_mul, norm_cpow_real, Complex.norm_exp,
            show (-((r : ℂ) * β)).re = -β.re * r by simp [mul_re]; ring,
            norm_mul, norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real, Real.norm_of_nonneg hr.le,
            ← Real.sqrt_eq_rpow, mul_comm (r : ℂ) β,
            show 2 * Real.pi * (r * ‖β‖) = 2 * Real.pi * r * ‖β‖ by ring]
        rw [hnorm] at hgt
        have hsq1 : (1 / 2 : ℝ) ^ 2 ≤ (Real.sqrt (2 * Real.pi * r * ‖β‖) * Real.exp (-β.re * r) *
            ‖besselI (ν : ℂ) (β * (r : ℂ))‖) ^ 2 := by gcongr
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq1
        have hexp_le : (Real.exp (-β.re * r)) ^ 2 ≤ 1 := by
          rw [sq, ← Real.exp_add, Real.exp_le_one_iff]; nlinarith
        have hle_prod : (1 / 4 : ℝ) ≤
            2 * Real.pi * ‖β‖ * (r * ‖besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2) :=
          (by linarith : (1 / 4 : ℝ) ≤ 2 * Real.pi * r * ‖β‖ * (Real.exp (-β.re * r)) ^ 2 *
            ‖besselI (ν : ℂ) (β * (r : ℂ))‖ ^ 2).trans (by
            nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi * r * ‖β‖)
              (sq_nonneg ‖besselI (ν : ℂ) (β * (r : ℂ))‖)])
        rw [Real.norm_of_nonneg (by positivity : 0 ≤ m)]
        dsimp only [m]; rw [div_le_iff₀ (by positivity : 0 < 8 * Real.pi * ‖β‖)]; linarith
      have hm_pos : 0 < m :=
        div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hβ_pos)
      have hfin : volume (Ioi R) < ⊤ :=
        (integrableOn_const_iff (C := m)).mp hconst |>.resolve_left (eNorm_ne_zero.mpr hm_pos.ne')
      simp at hfin
    refine ⟨hc0, ?_⟩
    subst hc0
    by_cases hd0 : d = 0
    · exact Or.inr hd0
    · left
      have hd2 : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
      have hK_int : IntegrableOn (fun r : ℝ ↦ r * ‖besselK ν (β * (r : ℂ))‖ ^ 2) (Ioi 0) := by
        refine IntegrableOn.congr_fun (hint.const_mul (‖d‖ ^ 2)⁻¹) (fun r _ ↦ ?_) measurableSet_Ioi
        simp only [zero_mul, zero_add, norm_mul, mul_pow]
        field_simp [hd2.ne']
      exact (integrableOn_mul_norm_besselK_sq_iff hβ).mp hK_int
  · rintro ⟨rfl, hcond⟩
    rcases hcond with hν | rfl
    · refine IntegrableOn.congr_fun
        (((integrableOn_mul_norm_besselK_sq_iff hβ).mpr hν).const_mul (‖d‖ ^ 2))
        (fun r _ ↦ ?_) measurableSet_Ioi
      simp only [zero_mul, zero_add, norm_mul, mul_pow]; ring
    · simp

end Complex

/-! ### 2. Abstract `(1, 1)` von Neumann self-adjoint extensions -/

namespace LinearPMap

section VonNeumannOneOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma deficiencySubspace_eq_of_adjoint_eq {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (z : ℂ) :
    T.closure.deficiencySubspace z = T.deficiencySubspace z := by
  have hadj : T.closure† = T† := (hsym.isClosable hd).adjoint_closure hd
  have helper : ∀ A B : H →ₗ.[ℂ] H, A = B →
      ∀ u : H, (∃ h : u ∈ A.domain, A ⟨u, h⟩ = z • u) ↔
        (∃ h : u ∈ B.domain, B ⟨u, h⟩ = z • u) := fun A B h u ↦ by subst h; rfl
  ext u
  rw [mem_deficiencySubspace_iff, mem_deficiencySubspace_iff]
  exact helper _ _ hadj u

/-- Essential self-adjointness criterion via deficiency subspaces for a densely defined symmetric
operator: `T` is essentially self-adjoint iff `K_+(T) = ⊥` and `K_-(T) = ⊥`. -/
theorem isEssentiallySelfAdjoint_iff_deficiency_eq_bot {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    T.IsEssentiallySelfAdjoint ↔ T.deficiencyPlus = ⊥ ∧ T.deficiencyMinus = ⊥ := by
  have hc : T.IsClosable := hsym.isClosable hd
  have hcl_plus : T.closure.deficiencyPlus = T.deficiencyPlus := by
    simpa only [deficiencyPlus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym I
  have hcl_minus : T.closure.deficiencyMinus = T.deficiencyMinus := by
    simpa only [deficiencyMinus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)
  rw [isEssentiallySelfAdjoint_def]
  refine ⟨fun ⟨_, _, hSA⟩ ↦ ?_, fun ⟨hp, hm⟩ ↦ ⟨hd, hc, ?_⟩⟩
  · have hbot := (isSelfAdjoint_iff_deficiency_eq_bot (dense_closure_domain hd) hsym.closure
      hc.closure_isClosed).mp hSA
    exact ⟨hcl_plus ▸ hbot.1, hcl_minus ▸ hbot.2⟩
  · refine (isSelfAdjoint_iff_deficiency_eq_bot (dense_closure_domain hd) hsym.closure
      hc.closure_isClosed).mpr ⟨hcl_plus.symm ▸ hp, hcl_minus.symm ▸ hm⟩

/-- The von Neumann rank-one extension of a densely defined symmetric operator `T` determined by
vectors `uPlus`, `uMinus` and unit-circle parameter `ζ : ℂ`, obtained by restricting `T†` to
`dom(T.closure) ⊔ span {uPlus + ζ • uMinus}`. -/
def neumannExtension (T : H →ₗ.[ℂ] H) (uPlus uMinus : H) (ζ : ℂ) : H →ₗ.[ℂ] H :=
  T†.domRestrict (T.closure.domain ⊔ Submodule.span ℂ {uPlus + ζ • uMinus})

/-- Definitional expansion of `LinearPMap.neumannExtension`. -/
theorem neumannExtension_def (T : H →ₗ.[ℂ] H) (uPlus uMinus : H) (ζ : ℂ) :
    T.neumannExtension uPlus uMinus ζ =
      T†.domRestrict (T.closure.domain ⊔ Submodule.span ℂ {uPlus + ζ • uMinus}) := by rfl

/-- `LinearPMap.neumannExtension` is a restriction of the adjoint `T†`. -/
theorem neumannExtension_le_adjoint (T : H →ₗ.[ℂ] H) (uPlus uMinus : H) (ζ : ℂ) :
    T.neumannExtension uPlus uMinus ζ ≤ T† := by
  rw [neumannExtension_def]
  exact T†.domRestrict_le

private lemma closure_domain_le_adjoint_domain {T : H →ₗ.[ℂ] H}
    (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T) :
    T.closure.domain ≤ T†.domain := by
  have hc : T.IsClosable := hsym.isClosable hd
  have hle : T.closure ≤ T† := by
    rw [← hc.adjoint_closure hd]
    exact hsym.closure.le_adjoint (dense_closure_domain hd)
  exact hle.1

/-- Domain of `LinearPMap.neumannExtension` when `uPlus ∈ K_+(T)` and `uMinus ∈ K_-(T)`. -/
theorem neumannExtension_domain {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {uPlus uMinus : H} (huP : uPlus ∈ T.deficiencyPlus)
    (huM : uMinus ∈ T.deficiencyMinus) (ζ : ℂ) :
    (T.neumannExtension uPlus uMinus ζ).domain =
      T.closure.domain ⊔ Submodule.span ℂ {uPlus + ζ • uMinus} := by
  rw [neumannExtension_def, domRestrict_domain, inf_eq_left]
  refine sup_le (closure_domain_le_adjoint_domain hd hsym) (Submodule.span_le.mpr ?_)
  rintro x rfl
  exact T†.domain.add_mem (T.deficiencyPlus_le_adjoint_domain huP)
    (T†.domain.smul_mem ζ (T.deficiencyMinus_le_adjoint_domain huM))

/-- Every `T` with `Dense (T.domain : Set H)` and `T.IsFormalAdjoint T` is extended by
`T.neumannExtension uPlus uMinus ζ`. -/
theorem le_neumannExtension {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) (uPlus uMinus : H) (ζ : ℂ) :
    T ≤ T.neumannExtension uPlus uMinus ζ := by
  have hdom : T.domain ≤ (T.neumannExtension uPlus uMinus ζ).domain := by
    rw [neumannExtension_def, domRestrict_domain]
    exact le_inf (le_trans T.le_closure.1 le_sup_left) (hsym.le_adjoint hd).1
  refine ⟨hdom, ?_⟩
  intro x y hxy
  have hy_adj : (y : H) ∈ T†.domain := (neumannExtension_le_adjoint T uPlus uMinus ζ).1 y.2
  have hTx : T† ⟨(y : H), hy_adj⟩ = T x :=
    ((hsym.le_adjoint hd).2 (x := x) (y := ⟨(y : H), hy_adj⟩) hxy).symm
  exact hTx.symm.trans ((neumannExtension_le_adjoint T uPlus uMinus ζ).2 rfl).symm

/-- Action of `LinearPMap.neumannExtension` agrees with `T†`. -/
@[simp]
theorem neumannExtension_apply (T : H →ₗ.[ℂ] H) (uPlus uMinus : H) (ζ : ℂ)
    (x : (T.neumannExtension uPlus uMinus ζ).domain) :
    T.neumannExtension uPlus uMinus ζ x =
      T† ⟨(x : H), (neumannExtension_le_adjoint T uPlus uMinus ζ).1 x.2⟩ :=
  (neumannExtension_le_adjoint T uPlus uMinus ζ).2 rfl

/-- Domain decomposition `f_m + c • (u_+ + ζ • u_-)` for `LinearPMap.neumannExtension`. -/
theorem mem_neumannExtension_domain_iff {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {uPlus uMinus : H} (huP : uPlus ∈ T.deficiencyPlus)
    (huM : uMinus ∈ T.deficiencyMinus) (ζ : ℂ) (x : H) :
    x ∈ (T.neumannExtension uPlus uMinus ζ).domain ↔
      ∃ f₀ ∈ T.closure.domain, ∃ c : ℂ, x = f₀ + c • (uPlus + ζ • uMinus) := by
  rw [neumannExtension_domain hd hsym huP huM, Submodule.mem_sup]
  constructor
  · rintro ⟨f₀, hf₀, v, hv, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    exact ⟨f₀, hf₀, c, rfl⟩
  · rintro ⟨f₀, hf₀, c, rfl⟩
    exact ⟨f₀, hf₀, c • (uPlus + ζ • uMinus), Submodule.mem_span_singleton.mpr ⟨c, rfl⟩, rfl⟩

omit [CompleteSpace H] in
private lemma sym_calc_boundary {uPlus uMinus : H} (hnorm : ‖uPlus‖ = ‖uMinus‖) {a₁ b₁ a₂ b₂ : ℂ}
    (ha₁ : conj a₁ * a₂ = conj b₁ * b₂) :
    ⟪I • (a₁ • uPlus) - I • (b₁ • uMinus), a₂ • uPlus + b₂ • uMinus⟫_ℂ =
      ⟪a₁ • uPlus + b₁ • uMinus, I • (a₂ • uPlus) - I • (b₂ • uMinus)⟫_ℂ := by
  have hn : ⟪uPlus, uPlus⟫_ℂ = ⟪uMinus, uMinus⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, Complex.conj_I, hn]
  have hdiag : -I * (conj a₁ * a₂ * ⟪uMinus, uMinus⟫_ℂ) +
      I * (conj b₁ * b₂ * ⟪uMinus, uMinus⟫_ℂ) =
      I * (conj a₁ * a₂ * ⟪uMinus, uMinus⟫_ℂ) -
      I * (conj b₁ * b₂ * ⟪uMinus, uMinus⟫_ℂ) := by
    rw [ha₁]; ring
  linear_combination hdiag

omit [CompleteSpace H] in
private lemma adjoint_apply_transport {A B : H →ₗ.[ℂ] H} (hAB : A = B) {x : H}
    (hxA : x ∈ A.domain) (hxB : x ∈ B.domain) : A ⟨x, hxA⟩ = B ⟨x, hxB⟩ := by
  subst hAB; rfl

/-- **Self-adjointness of `LinearPMap.neumannExtension`**: when `K_+(T) = span {uPlus}` and
`K_-(T) = span {uMinus}` with `uPlus ≠ 0`, `‖uPlus‖ = ‖uMinus‖`, and `‖ζ‖ = 1`, the rank-one
extension `T.neumannExtension uPlus uMinus ζ` is self-adjoint. -/
theorem isSelfAdjoint_neumannExtension {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {uPlus uMinus : H}
    (hplus : T.deficiencyPlus = Submodule.span ℂ {uPlus})
    (hminus : T.deficiencyMinus = Submodule.span ℂ {uMinus}) (hne : uPlus ≠ 0)
    (hnorm : ‖uPlus‖ = ‖uMinus‖) {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    IsSelfAdjoint (T.neumannExtension uPlus uMinus ζ) := by
  have hc : T.IsClosable := hsym.isClosable hd
  have huP : uPlus ∈ T.deficiencyPlus := hplus ▸ Submodule.subset_span rfl
  have huM : uMinus ∈ T.deficiencyMinus := hminus ▸ Submodule.subset_span rfl
  have hcl_adj : T.closure† = T† := hc.adjoint_closure hd
  have hcl_plus : uPlus ∈ T.closure.deficiencyPlus := by
    rwa [show T.closure.deficiencyPlus = T.deficiencyPlus from
      by simpa only [deficiencyPlus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym I]
  have hcl_minus : uMinus ∈ T.closure.deficiencyMinus := by
    rwa [show T.closure.deficiencyMinus = T.deficiencyMinus from
      by simpa only [deficiencyMinus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)]
  let A := T.neumannExtension uPlus uMinus ζ
  have hTA : T ≤ A := le_neumannExtension hd hsym uPlus uMinus ζ
  have hAdense : Dense (A.domain : Set H) := hd.mono hTA.1
  have hconj_ζ : conj ζ * ζ = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ, one_pow, ofReal_one]
  have hAsym : A.IsFormalAdjoint A := by
    intro x y
    obtain ⟨f₁, hf₁, c₁, hx⟩ :=
      (mem_neumannExtension_domain_iff hd hsym huP huM ζ (x : H)).mp x.2
    obtain ⟨f₂, hf₂, c₂, hy⟩ :=
      (mem_neumannExtension_domain_iff hd hsym huP huM ζ (y : H)).mp y.2
    have hx_adj : (x : H) ∈ T†.domain :=
      (neumannExtension_le_adjoint T uPlus uMinus ζ).1 x.2
    have hy_adj : (y : H) ∈ T†.domain :=
      (neumannExtension_le_adjoint T uPlus uMinus ζ).1 y.2
    have hx_cl : (x : H) ∈ T.closure†.domain := by rw [hcl_adj]; exact hx_adj
    have hy_cl : (y : H) ∈ T.closure†.domain := by rw [hcl_adj]; exact hy_adj
    have hAx : A x = T.closure ⟨f₁, hf₁⟩ + (I • (c₁ • uPlus) - I • ((c₁ * ζ) • uMinus)) := by
      have had := adjoint_apply_of_decomp (dense_closure_domain hd) hsym.closure
        ⟨(x : H), hx_cl⟩ ⟨f₁, hf₁⟩ ⟨c₁ • uPlus, Submodule.smul_mem _ c₁ hcl_plus⟩
        ⟨(c₁ * ζ) • uMinus, Submodule.smul_mem _ _ hcl_minus⟩
        (by dsimp only; rw [hx, smul_add, smul_smul, add_assoc])
      have hT : A x = T.closure† ⟨(x : H), hx_cl⟩ :=
        (neumannExtension_apply T uPlus uMinus ζ x).trans
          (adjoint_apply_transport hcl_adj.symm hx_adj hx_cl)
      rw [hT, had]; abel
    have hAy : A y = T.closure ⟨f₂, hf₂⟩ + (I • (c₂ • uPlus) - I • ((c₂ * ζ) • uMinus)) := by
      have had := adjoint_apply_of_decomp (dense_closure_domain hd) hsym.closure
        ⟨(y : H), hy_cl⟩ ⟨f₂, hf₂⟩ ⟨c₂ • uPlus, Submodule.smul_mem _ c₂ hcl_plus⟩
        ⟨(c₂ * ζ) • uMinus, Submodule.smul_mem _ _ hcl_minus⟩
        (by dsimp only; rw [hy, smul_add, smul_smul, add_assoc])
      have hT : A y = T.closure† ⟨(y : H), hy_cl⟩ :=
        (neumannExtension_apply T uPlus uMinus ζ y).trans
          (adjoint_apply_transport hcl_adj.symm hy_adj hy_cl)
      rw [hT, had]; abel
    rw [hAx, hAy, hx, hy]
    have hf12 : ⟪T.closure ⟨f₁, hf₁⟩, f₂⟫_ℂ = ⟪f₁, T.closure ⟨f₂, hf₂⟩⟫_ℂ :=
      hsym.closure ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
    have hcross1 : ⟪T.closure ⟨f₁, hf₁⟩, c₂ • (uPlus + ζ • uMinus)⟫_ℂ =
        ⟪f₁, I • (c₂ • uPlus) - I • ((c₂ * ζ) • uMinus)⟫_ℂ := by
      obtain ⟨hmemP, hvalP⟩ :=
        (mem_deficiencyPlus_iff T.closure _).mp (Submodule.smul_mem _ c₂ hcl_plus)
      obtain ⟨hmemM, hvalM⟩ :=
        (mem_deficiencyMinus_iff T.closure _).mp (Submodule.smul_mem _ (c₂ * ζ) hcl_minus)
      have hP_adj :=
        (adjoint_isFormalAdjoint (dense_closure_domain hd)) ⟨c₂ • uPlus, hmemP⟩ ⟨f₁, hf₁⟩
      have hM_adj :=
        (adjoint_isFormalAdjoint (dense_closure_domain hd)) ⟨(c₂ * ζ) • uMinus, hmemM⟩ ⟨f₁, hf₁⟩
      have h1 : ⟪T.closure ⟨f₁, hf₁⟩, c₂ • uPlus⟫_ℂ = ⟪f₁, I • (c₂ • uPlus)⟫_ℂ := by
        rw [← inner_conj_symm (T.closure ⟨f₁, hf₁⟩), ← hP_adj, hvalP, inner_conj_symm]
      have h2 : ⟪T.closure ⟨f₁, hf₁⟩, (c₂ * ζ) • uMinus⟫_ℂ =
          ⟪f₁, (-I) • ((c₂ * ζ) • uMinus)⟫_ℂ := by
        rw [← inner_conj_symm (T.closure ⟨f₁, hf₁⟩), ← hM_adj, hvalM, inner_conj_symm]
      rw [smul_add, smul_smul, inner_add_right, h1, h2, inner_sub_right, neg_smul, inner_neg_right,
        sub_eq_add_neg]
    have hcross2 : ⟪I • (c₁ • uPlus) - I • ((c₁ * ζ) • uMinus), f₂⟫_ℂ =
        ⟪c₁ • (uPlus + ζ • uMinus), T.closure ⟨f₂, hf₂⟩⟫_ℂ := by
      obtain ⟨hmemP, hvalP⟩ :=
        (mem_deficiencyPlus_iff T.closure _).mp (Submodule.smul_mem _ c₁ hcl_plus)
      obtain ⟨hmemM, hvalM⟩ :=
        (mem_deficiencyMinus_iff T.closure _).mp (Submodule.smul_mem _ (c₁ * ζ) hcl_minus)
      have h1 :=
        (adjoint_isFormalAdjoint (dense_closure_domain hd)) ⟨c₁ • uPlus, hmemP⟩ ⟨f₂, hf₂⟩
      have h2 := (adjoint_isFormalAdjoint (dense_closure_domain hd))
        ⟨(c₁ * ζ) • uMinus, hmemM⟩ ⟨f₂, hf₂⟩
      rw [hvalP] at h1; rw [hvalM] at h2
      have h2' : ⟪I • ((c₁ * ζ) • uMinus), f₂⟫_ℂ = -⟪(c₁ * ζ) • uMinus, T.closure ⟨f₂, hf₂⟩⟫_ℂ := by
        rw [neg_smul, inner_neg_left] at h2
        exact neg_eq_iff_eq_neg.mp h2
      rw [smul_add, inner_sub_left, inner_add_left, smul_smul c₁ ζ uMinus, h1, h2']
      ring
    have hbd : ⟪I • (c₁ • uPlus) - I • ((c₁ * ζ) • uMinus),
          c₂ • (uPlus + ζ • uMinus)⟫_ℂ =
        ⟪c₁ • (uPlus + ζ • uMinus),
          I • (c₂ • uPlus) - I • ((c₂ * ζ) • uMinus)⟫_ℂ := by
      have ha : conj c₁ * c₂ = conj (c₁ * ζ) * (c₂ * ζ) := by
        rw [_root_.map_mul]
        calc conj c₁ * c₂ = conj c₁ * c₂ * (conj ζ * ζ) := by rw [hconj_ζ, mul_one]
          _ = conj c₁ * conj ζ * (c₂ * ζ) := by ring
      simpa only [smul_add, smul_smul] using sym_calc_boundary hnorm ha
    rw [inner_add_left, inner_add_right, inner_add_right, inner_add_left, inner_add_right,
      inner_add_right]
    linear_combination hf12 + hcross1 + hcross2 + hbd
  have hdom_le : A†.domain ≤ A.domain := by
    intro v hv
    have hadj_le : A† ≤ T† := adjoint_antitone hd hTA
    have hvT : v ∈ T†.domain := hadj_le.1 hv
    have hvT_cl : v ∈ T.closure†.domain := by rw [hcl_adj]; exact hvT
    obtain ⟨⟨v₀, vP, vM⟩, hv_eq, _⟩ := existsUnique_decomp_adjoint_domain (dense_closure_domain hd)
      hsym.closure hc.closure_isClosed ⟨v, hvT_cl⟩
    have hvP' : (vP : H) ∈ T.deficiencyPlus := by
      rw [deficiencyPlus_def, ← deficiencySubspace_eq_of_adjoint_eq hd hsym I]
      exact vP.2
    have hvM' : (vM : H) ∈ T.deficiencyMinus := by
      rw [deficiencyMinus_def, ← deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)]
      exact vM.2
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hplus ▸ hvP')
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hminus ▸ hvM')
    have hv_decomp : v = (v₀ : H) + a • uPlus + b • uMinus := by
      have h0 : v = (v₀ : H) + (vP : H) + (vM : H) := hv_eq
      rw [h0, ← ha, ← hb]
    have hw_mem : (v₀ : H) + a • (uPlus + ζ • uMinus) ∈ A.domain :=
      (mem_neumannExtension_domain_iff hd hsym huP huM ζ _).mpr ⟨(v₀ : H), v₀.2, a, rfl⟩
    have hw_adj : (v₀ : H) + a • (uPlus + ζ • uMinus) ∈ A†.domain :=
      (hAsym.le_adjoint hAdense).1 hw_mem
    have hrem : (b - a * ζ) • uMinus = v - ((v₀ : H) + a • (uPlus + ζ • uMinus)) := by
      rw [hv_decomp, smul_add, smul_smul]; module
    have hrem_adj : (b - a * ζ) • uMinus ∈ A†.domain := hrem ▸ A†.domain.sub_mem hv hw_adj
    have hgen_mem : uPlus + ζ • uMinus ∈ A.domain :=
      (mem_neumannExtension_domain_iff hd hsym huP huM ζ _).mpr ⟨0, T.closure.domain.zero_mem, 1,
        by simp⟩
    have hpair := (adjoint_isFormalAdjoint hAdense) ⟨_, hrem_adj⟩ ⟨_, hgen_mem⟩
    have hLHS : A† ⟨_, hrem_adj⟩ = (-I) • ((b - a * ζ) • uMinus) := by
      have h1 : A† ⟨_, hrem_adj⟩ = T† ⟨_, hadj_le.1 hrem_adj⟩ := hadj_le.2 rfl
      have h2 := (mem_deficiencyMinus_iff T _).mp (T.deficiencyMinus.smul_mem (b - a * ζ) huM)
      obtain ⟨hTmem, hTval⟩ := h2
      have heqv : (⟨_, hadj_le.1 hrem_adj⟩ : T†.domain) = ⟨_, hTmem⟩ := rfl
      rw [h1, heqv, hTval]
    have hRHS : A ⟨_, hgen_mem⟩ = I • uPlus - I • (ζ • uMinus) := by
      have hgen_adj : uPlus + ζ • uMinus ∈ T†.domain :=
        (neumannExtension_le_adjoint T uPlus uMinus ζ).1 hgen_mem
      have hgen_cl : uPlus + ζ • uMinus ∈ T.closure†.domain := by rw [hcl_adj]; exact hgen_adj
      have had := adjoint_apply_of_decomp (dense_closure_domain hd) hsym.closure
        ⟨uPlus + ζ • uMinus, hgen_cl⟩ 0 ⟨uPlus, hcl_plus⟩
        ⟨ζ • uMinus, Submodule.smul_mem _ ζ hcl_minus⟩ (by simp [add_comm])
      have hT : A ⟨_, hgen_mem⟩ = T.closure† ⟨uPlus + ζ • uMinus, hgen_cl⟩ :=
        (neumannExtension_apply T uPlus uMinus ζ ⟨_, hgen_mem⟩).trans
          (adjoint_apply_transport hcl_adj.symm hgen_adj hgen_cl)
      simpa only [Submodule.coe_zero, map_zero, zero_add] using hT.trans had
    rw [hLHS, hRHS] at hpair
    have hconj_negI : conj (-I) = I := by rw [_root_.map_neg, Complex.conj_I, neg_neg]
    have hd_zero : 2 * I * conj (b - a * ζ) * ζ * ⟪uMinus, uMinus⟫_ℂ = 0 := by
      simp only [inner_smul_left, inner_sub_right, inner_smul_right, inner_add_right,
        hconj_negI] at hpair
      linear_combination hpair
    have huM_ne : uMinus ≠ 0 := fun h0 ↦ hne (norm_eq_zero.mp (by rw [hnorm, h0, norm_zero]))
    have hζ0 : ζ ≠ 0 := norm_ne_zero_iff.mp (by rw [hζ]; exact one_ne_zero)
    have hinner_ne : ⟪uMinus, uMinus⟫_ℂ ≠ 0 := by
      rw [inner_self_eq_norm_sq_to_K]
      exact pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huM_ne))
    have hbc0 : conj (b - a * ζ) = 0 := by
      rcases mul_eq_zero.mp hd_zero with h1 | h1
      · rcases mul_eq_zero.mp h1 with h2 | h2
        · rcases mul_eq_zero.mp h2 with h3 | h3
          · exact absurd h3 (mul_ne_zero two_ne_zero I_ne_zero)
          · exact h3
        · exact absurd h2 hζ0
      · exact absurd h1 hinner_ne
    have hba : b = a * ζ := sub_eq_zero.mp (star_eq_zero.mp hbc0)
    rw [hv_decomp, hba]
    exact (mem_neumannExtension_domain_iff hd hsym huP huM ζ _).mpr
      ⟨(v₀ : H), v₀.2, a, by rw [smul_add, smul_smul, add_assoc]⟩
  have hadj_le : A† ≤ A := by
    refine ⟨hdom_le, fun x y hxy ↦ ?_⟩
    have hadj_T : A† ≤ T† := adjoint_antitone hd hTA
    have h1 : A† x = T† ⟨(x : H), hadj_T.1 x.2⟩ := hadj_T.2 rfl
    have h2 : A y = T† ⟨(y : H), (neumannExtension_le_adjoint T uPlus uMinus ζ).1 y.2⟩ :=
      neumannExtension_apply T uPlus uMinus ζ y
    have hxy_sub : (⟨(x : H), hadj_T.1 x.2⟩ : T†.domain) =
        ⟨(y : H), (neumannExtension_le_adjoint T uPlus uMinus ζ).1 y.2⟩ := Subtype.ext hxy
    rw [h1, h2, hxy_sub]
  rw [isSelfAdjoint_def]
  exact le_antisymm hadj_le (hAsym.le_adjoint hAdense)

/-- Injectivity of `LinearPMap.neumannExtension` in the parameter `ζ`. -/
theorem neumannExtension_eq_iff {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {uPlus uMinus : H} (huP : uPlus ∈ T.deficiencyPlus)
    (huM : uMinus ∈ T.deficiencyMinus) (hneP : uPlus ≠ 0) (hneM : uMinus ≠ 0) (ζ₁ ζ₂ : ℂ) :
    T.neumannExtension uPlus uMinus ζ₁ = T.neumannExtension uPlus uMinus ζ₂ ↔ ζ₁ = ζ₂ := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hc : T.IsClosable := hsym.isClosable hd
  have hcl_adj : T.closure† = T† := hc.adjoint_closure hd
  have hcl_plus : uPlus ∈ T.closure.deficiencyPlus := by
    rwa [show T.closure.deficiencyPlus = T.deficiencyPlus from
      by simpa only [deficiencyPlus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym I]
  have hcl_minus : uMinus ∈ T.closure.deficiencyMinus := by
    rwa [show T.closure.deficiencyMinus = T.deficiencyMinus from
      by simpa only [deficiencyMinus_def] using deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)]
  have hmem : uPlus + ζ₁ • uMinus ∈ (T.neumannExtension uPlus uMinus ζ₂).domain := by
    rw [← hEq]
    exact (mem_neumannExtension_domain_iff hd hsym huP huM ζ₁ _).mpr
      ⟨0, T.closure.domain.zero_mem, 1, by simp⟩
  obtain ⟨f₀, hf₀, c, hc_eq⟩ :=
    (mem_neumannExtension_domain_iff hd hsym huP huM ζ₂ _).mp hmem
  have hu_adj : uPlus + ζ₁ • uMinus ∈ T†.domain :=
    T†.domain.add_mem (T.deficiencyPlus_le_adjoint_domain huP)
      (T†.domain.smul_mem ζ₁ (T.deficiencyMinus_le_adjoint_domain huM))
  have hu_cl : uPlus + ζ₁ • uMinus ∈ T.closure†.domain := by rw [hcl_adj]; exact hu_adj
  let u : T.closure†.domain := ⟨uPlus + ζ₁ • uMinus, hu_cl⟩
  have huniq := existsUnique_decomp_adjoint_domain (dense_closure_domain hd) hsym.closure
    hc.closure_isClosed u
  have hp1 : ((0 : T.closure.domain), (⟨uPlus, hcl_plus⟩ : T.closure.deficiencyPlus),
      (⟨ζ₁ • uMinus, Submodule.smul_mem _ ζ₁ hcl_minus⟩ : T.closure.deficiencyMinus)) =
      (⟨f₀, hf₀⟩, ⟨c • uPlus, Submodule.smul_mem _ c hcl_plus⟩,
        ⟨(c * ζ₂) • uMinus, Submodule.smul_mem _ _ hcl_minus⟩) :=
    huniq.unique (by simp [u]) (by dsimp only [u]; rw [hc_eq, smul_add, smul_smul, add_assoc])
  have hc1 : uPlus = c • uPlus := congrArg (fun p ↦ (p.2.1 : H)) hp1
  have hc_eq_1 : c = 1 := by
    have h0 : (1 - c) • uPlus = 0 := by rw [sub_smul, one_smul, ← hc1, sub_self]
    exact (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hneP)).symm
  have hz_eq : ζ₁ • uMinus = (c * ζ₂) • uMinus := congrArg (fun p ↦ (p.2.2 : H)) hp1
  rw [hc_eq_1, one_mul] at hz_eq
  have h0 : (ζ₁ - ζ₂) • uMinus = 0 := by rw [sub_smul, hz_eq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hneM)

/-- **Exhaustiveness of `LinearPMap.neumannExtension`**: every self-adjoint extension `A` of `T`
(when `K_+(T) = span {uPlus}`, `K_-(T) = span {uMinus}`, `uPlus ≠ 0`, `‖uPlus‖ = ‖uMinus‖`) equals
`T.neumannExtension uPlus uMinus ζ` for a unique `ζ : ℂ` with `‖ζ‖ = 1`. -/
theorem eq_neumannExtension_of_isSelfAdjoint {T A : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H))
    (hsym : T.IsFormalAdjoint T) {uPlus uMinus : H}
    (hplus : T.deficiencyPlus = Submodule.span ℂ {uPlus})
    (hminus : T.deficiencyMinus = Submodule.span ℂ {uMinus}) (hne : uPlus ≠ 0)
    (hnorm : ‖uPlus‖ = ‖uMinus‖) (hTA : T ≤ A) (hA : IsSelfAdjoint A) :
    ∃! ζ : ℂ, ‖ζ‖ = 1 ∧ T.neumannExtension uPlus uMinus ζ = A := by
  have hc : T.IsClosable := hsym.isClosable hd
  have huP : uPlus ∈ T.deficiencyPlus := hplus ▸ Submodule.subset_span rfl
  have huM : uMinus ∈ T.deficiencyMinus := hminus ▸ Submodule.subset_span rfl
  have hcl_adj : T.closure† = T† := hc.adjoint_closure hd
  have hAdense : Dense (A.domain : Set H) := hd.mono hTA.1
  have hAcl : A.IsClosed := (isSelfAdjoint_def.mp hA) ▸ adjoint_isClosed hAdense
  have hTbar_A : T.closure ≤ A := by
    simpa only [hAcl.closure_eq] using hAcl.isClosable.closure_mono hTA
  have hA_adj : A ≤ T† := by
    calc A = A† := (isSelfAdjoint_def.mp hA).symm
      _ ≤ T† := adjoint_antitone hd hTA
  have hnot_sub : ¬ A.domain ≤ T.closure.domain := by
    intro hdom
    have hA_eq_cl : T.closure = A := eq_of_le_of_domain_eq hTbar_A (le_antisymm hTbar_A.1 hdom)
    have hTbar_SA : IsSelfAdjoint T.closure := hA_eq_cl.symm ▸ hA
    have hbot := (isSelfAdjoint_iff_deficiency_eq_bot
      (dense_closure_domain hd) hsym.closure hc.closure_isClosed).mp hTbar_SA
    have hPbot : T.deficiencyPlus = ⊥ := by
      rw [deficiencyPlus_def, ← deficiencySubspace_eq_of_adjoint_eq hd hsym I]
      exact hbot.1
    exact hne (by simpa [hPbot] using huP)
  obtain ⟨w, hwA, hw_not⟩ := Set.not_subset.mp hnot_sub
  have hw_cl : w ∈ T.closure†.domain := by rw [hcl_adj]; exact hA_adj.1 hwA
  obtain ⟨⟨w₀, wP, wM⟩, hw_eq, _⟩ := existsUnique_decomp_adjoint_domain (dense_closure_domain hd)
    hsym.closure hc.closure_isClosed ⟨w, hw_cl⟩
  have hwP' : (wP : H) ∈ T.deficiencyPlus := by
    rw [deficiencyPlus_def, ← deficiencySubspace_eq_of_adjoint_eq hd hsym I]
    exact wP.2
  have hwM' : (wM : H) ∈ T.deficiencyMinus := by
    rw [deficiencyMinus_def, ← deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)]
    exact wM.2
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp (hplus ▸ hwP')
  obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp (hminus ▸ hwM')
  have hrem_mem : a • uPlus + b • uMinus ∈ A.domain := by
    have heq : a • uPlus + b • uMinus = w - (w₀ : H) := by
      have h0 : w = (w₀ : H) + (wP : H) + (wM : H) := hw_eq
      rw [h0, ← ha, ← hb]; abel
    rw [heq]
    exact A.domain.sub_mem hwA (hTbar_A.1 w₀.2)
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h0
    rcases h0 with ⟨rfl, rfl⟩
    have : w = (w₀ : H) := by
      have h1 : w = (w₀ : H) + (wP : H) + (wM : H) := hw_eq
      rw [h1, ← ha, ← hb, zero_smul, zero_smul, add_zero, add_zero]
    exact hw_not (this ▸ w₀.2)
  have hsym_rem := hA.isFormalAdjoint ⟨_, hrem_mem⟩ ⟨_, hrem_mem⟩
  have hT_rem : A ⟨_, hrem_mem⟩ = I • (a • uPlus) - I • (b • uMinus) := by
    have h1 : A ⟨_, hrem_mem⟩ = T† ⟨_, hA_adj.1 hrem_mem⟩ := hA_adj.2 rfl
    have hrem_cl : a • uPlus + b • uMinus ∈ T.closure†.domain := by
      rw [hcl_adj]; exact hA_adj.1 hrem_mem
    have hcl_plus' : a • uPlus ∈ T.closure.deficiencyPlus := by
      rw [deficiencyPlus_def, deficiencySubspace_eq_of_adjoint_eq hd hsym I]
      exact T.deficiencyPlus.smul_mem a huP
    have hcl_minus' : b • uMinus ∈ T.closure.deficiencyMinus := by
      rw [deficiencyMinus_def, deficiencySubspace_eq_of_adjoint_eq hd hsym (-I)]
      exact T.deficiencyMinus.smul_mem b huM
    have had := adjoint_apply_of_decomp (dense_closure_domain hd) hsym.closure
      ⟨a • uPlus + b • uMinus, hrem_cl⟩ 0 ⟨a • uPlus, hcl_plus'⟩ ⟨b • uMinus, hcl_minus'⟩
      (by simp)
    have h2 : T† ⟨_, hA_adj.1 hrem_mem⟩ = T.closure† ⟨_, hrem_cl⟩ :=
      adjoint_apply_transport hcl_adj.symm (hA_adj.1 hrem_mem) hrem_cl
    simpa only [Submodule.coe_zero, map_zero, zero_add] using (h1.trans h2).trans had
  rw [hT_rem] at hsym_rem
  have hn : ⟪uPlus, uPlus⟫_ℂ = ⟪uMinus, uMinus⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, hnorm]
  have hdiff_norm : (-2 * I) * (((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) * ⟪uMinus, uMinus⟫_ℂ) = 0 := by
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, Complex.conj_I, hn] at hsym_rem
    have ha_norm : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
    have hb_norm : conj b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ofReal_pow]
    rw [ofReal_sub, ← ha_norm, ← hb_norm]
    linear_combination hsym_rem
  have huM_ne : uMinus ≠ 0 := fun h0 ↦ hne (norm_eq_zero.mp (by rw [hnorm, h0, norm_zero]))
  have hinner_ne : ⟪uMinus, uMinus⟫_ℂ ≠ 0 := by
    rw [inner_self_eq_norm_sq_to_K]
    exact pow_ne_zero 2 (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr huM_ne))
  have hnorm_eq : ‖a‖ = ‖b‖ := by
    have h0 : ((‖a‖ ^ 2 - ‖b‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rcases mul_eq_zero.mp hdiff_norm with h1 | h1
      · exact absurd h1 (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) I_ne_zero)
      · exact (mul_eq_zero.mp h1).resolve_right hinner_ne
    have hsq : ‖a‖ ^ 2 = ‖b‖ ^ 2 := sub_eq_zero.mp (ofReal_eq_zero.mp h0)
    exact (sq_eq_sq₀ (norm_nonneg a) (norm_nonneg b)).mp hsq
  have ha_ne : a ≠ 0 := by
    rcases hab_ne with ha0 | hb0
    · exact ha0
    · exact norm_ne_zero_iff.mp (hnorm_eq ▸ norm_ne_zero_iff.mpr hb0)
  let ζ : ℂ := b / a
  have hζ : ‖ζ‖ = 1 := by
    rw [norm_div, hnorm_eq, div_self (hnorm_eq ▸ norm_ne_zero_iff.mpr ha_ne)]
  have hgen_mem : uPlus + ζ • uMinus ∈ A.domain := by
    have heq : uPlus + ζ • uMinus = a⁻¹ • (a • uPlus + b • uMinus) := by
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ ha_ne, one_smul]
      congr 2; dsimp only [ζ]; field_simp [ha_ne]
    rw [heq]
    exact A.domain.smul_mem a⁻¹ hrem_mem
  have hdom_le : (T.neumannExtension uPlus uMinus ζ).domain ≤ A.domain := by
    rw [neumannExtension_domain hd hsym huP huM]
    exact sup_le hTbar_A.1 (Submodule.span_le.mpr (by rintro _ rfl; exact hgen_mem))
  have hSA_ext : IsSelfAdjoint (T.neumannExtension uPlus uMinus ζ) :=
    isSelfAdjoint_neumannExtension hd hsym hplus hminus hne hnorm hζ
  have hle_ext : T.neumannExtension uPlus uMinus ζ ≤ A := by
    refine ⟨hdom_le, fun x y hxy ↦ ?_⟩
    rw [neumannExtension_apply]
    have h1 : A y = T† ⟨(y : H), hA_adj.1 y.2⟩ := hA_adj.2 rfl
    rw [h1]
    exact congrArg T† (Subtype.ext hxy)
  have heq_ext : T.neumannExtension uPlus uMinus ζ = A := hSA_ext.eq_of_le hA hle_ext
  refine ⟨ζ, ⟨hζ, heq_ext⟩, fun ζ' ⟨_, hEq'⟩ ↦ ?_⟩
  exact (neumannExtension_eq_iff hd hsym huP huM hne huM_ne ζ' ζ).mp (hEq'.trans heq_ext.symm)

end VonNeumannOneOne

end LinearPMap

/-! ### 3. Radial Bessel deficiency modes, Weyl threshold, and self-adjoint extensions -/

namespace MeasureTheory

open PaperLib.Complex

private lemma aeMeasurable_besselK_ray (ν : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    AEStronglyMeasurable (fun r : ℝ ↦ besselK ν (β * (r : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  (((differentiableOn_besselK ν).continuousOn.comp
    (continuous_const.mul continuous_ofReal).continuousOn
      fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr).aestronglyMeasurable
    measurableSet_Ioi)

private lemma aeMeasurable_besselKComplex_ray (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    AEStronglyMeasurable (fun r : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) :=
  (((differentiableOn_besselKComplex_right (I * (τ : ℂ))).continuousOn.comp
    (continuous_const.mul continuous_ofReal).continuousOn
      fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr).aestronglyMeasurable
    measurableSet_Ioi)

/-- The `L²((0, ∞), r dr; ℂ)` deficiency mode `r ↦ K_ν(β r)` for `|ν| < 1` and `0 < β.re`. -/
def radialBesselMode (ν : ℝ) (hν : |ν| < 1) {β : ℂ} (hβ : 0 < β.re) :
    Lp ℂ 2 radialWeightMeasure :=
  ((memLp_radialWeightMeasure_iff (aeMeasurable_besselK_ray ν hβ)).mpr
    ((integrableOn_mul_norm_besselK_sq_iff hβ).mpr hν)).toLp
    (fun r : ℝ ↦ besselK ν (β * (r : ℂ)))

/-- Almost-everywhere evaluation of `MeasureTheory.radialBesselMode`. -/
theorem coeFn_radialBesselMode (ν : ℝ) (hν : |ν| < 1) {β : ℂ} (hβ : 0 < β.re) :
    (radialBesselMode ν hν hβ : ℝ → ℂ) =ᵐ[radialWeightMeasure]
      fun r : ℝ ↦ besselK ν (β * (r : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Non-vanishing of `MeasureTheory.radialBesselMode`. -/
@[simp]
theorem radialBesselMode_ne_zero (ν : ℝ) (hν : |ν| < 1) {β : ℂ} (hβ : 0 < β.re) :
    radialBesselMode ν hν hβ ≠ 0 := by
  intro h0
  have h1 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselMode ν hν hβ)
  have h2 : (radialBesselMode ν hν hβ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      ((0 : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) := by
    rw [h0]
  have h3 := ae_radialWeightMeasure_iff.mp (Lp.coeFn_zero ℂ 2 radialWeightMeasure)
  have hae : (fun r : ℝ ↦ besselK ν (β * (r : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
    rw [← hr1, hr2, hr3]; rfl
  have heq : EqOn (fun r : ℝ ↦ besselK ν (β * (r : ℂ))) (fun _ : ℝ ↦ (0 : ℂ)) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
      ((differentiableOn_besselK ν).continuousOn.comp
        (continuous_const.mul continuous_ofReal).continuousOn
          fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr)
      continuousOn_const
  obtain ⟨r, hr, hne⟩ := Complex.exists_pos_besselK_mul_ne_zero ν hβ
  exact hne (heq hr)

private lemma radialL2_norm_sq_eq (u : Lp ℂ 2 radialWeightMeasure) :
    ‖u‖ ^ 2 = ∫ r : ℝ, ‖u r‖ ^ 2 ∂radialWeightMeasure := by
  have h := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u)
  rw [L2.inner_def] at h
  have hre : (∫ a : ℝ, ⟪u a, u a⟫_ℂ ∂radialWeightMeasure).re =
      ∫ a : ℝ, (⟪u a, u a⟫_ℂ).re ∂radialWeightMeasure := by
    simpa using (Complex.reCLM.integral_comp_comm (L2.integrable_inner u u)).symm
  rw [hre] at h
  have hpt : (fun a : ℝ ↦ (⟪u a, u a⟫_ℂ).re) = fun a : ℝ ↦ ‖u a‖ ^ 2 := by
    funext a
    have ha := congrArg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u a))
    simp [← ofReal_pow]
  rw [hpt] at h
  simpa [← ofReal_pow] using h.symm

/-- Equal-norm property for conjugate rays:
`‖radialBesselMode ν hν (conj β)‖ = ‖radialBesselMode ν hν β‖`. -/
theorem norm_radialBesselMode_conj (ν : ℝ) (hν : |ν| < 1) {β : ℂ} (hβ : 0 < β.re) :
    ‖radialBesselMode ν hν (show 0 < (starRingEnd ℂ β).re by simpa using hβ)‖ =
      ‖radialBesselMode ν hν hβ‖ := by
  have h1 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselMode ν hν
    (show 0 < (starRingEnd ℂ β).re by simpa using hβ))
  have h2 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselMode ν hν hβ)
  have hnorm_ae : (fun r : ℝ ↦ ‖radialBesselMode ν hν
        (show 0 < (starRingEnd ℂ β).re by simpa using hβ) r‖ ^ 2)
      =ᵐ[volume.restrict (Ioi 0)] fun r : ℝ ↦ ‖radialBesselMode ν hν hβ r‖ ^ 2 := by
    filter_upwards [h1, h2] with r hr1 hr2
    rw [hr1, hr2]
    have hs : starRingEnd ℂ β * (r : ℂ) = star (β * (r : ℂ)) := by
      rw [← starRingEnd_apply, _root_.map_mul, Complex.conj_ofReal]
    rw [hs, Complex.besselK_star, norm_star]
  have hnorm_rw : (fun r : ℝ ↦ ‖radialBesselMode ν hν
        (show 0 < (starRingEnd ℂ β).re by simpa using hβ) r‖ ^ 2)
      =ᵐ[radialWeightMeasure] fun r : ℝ ↦ ‖radialBesselMode ν hν hβ r‖ ^ 2 :=
    ae_radialWeightMeasure_iff.mpr hnorm_ae
  have hsq : ‖radialBesselMode ν hν
      (show 0 < (starRingEnd ℂ β).re by simpa using hβ)‖ ^ 2 =
      ‖radialBesselMode ν hν hβ‖ ^ 2 := by
    rw [radialL2_norm_sq_eq, radialL2_norm_sq_eq]
    exact integral_congr_ae hnorm_rw
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The `L²((0, ∞), r dr; ℂ)` imaginary-order deficiency mode `r ↦ K_{i τ}(β r)` for `τ : ℝ` and
`0 < β.re`. -/
def radialBesselImagMode (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    Lp ℂ 2 radialWeightMeasure :=
  ((memLp_radialWeightMeasure_iff (aeMeasurable_besselKComplex_ray τ hβ)).mpr
    (integrableOn_mul_norm_besselKComplex_I_mul_sq hβ)).toLp
    (fun r : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))

/-- Almost-everywhere evaluation of `MeasureTheory.radialBesselImagMode`. -/
theorem coeFn_radialBesselImagMode (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    (radialBesselImagMode τ hβ : ℝ → ℂ) =ᵐ[radialWeightMeasure]
      fun r : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) :=
  MemLp.coeFn_toLp _

/-- Non-vanishing of `MeasureTheory.radialBesselImagMode`. -/
@[simp]
theorem radialBesselImagMode_ne_zero (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    radialBesselImagMode τ hβ ≠ 0 := by
  intro h0
  have h1 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselImagMode τ hβ)
  have h2 : (radialBesselImagMode τ hβ : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)]
      ((0 : Lp ℂ 2 radialWeightMeasure) : ℝ → ℂ) := by
    rw [h0]
  have h3 := ae_radialWeightMeasure_iff.mp (Lp.coeFn_zero ℂ 2 radialWeightMeasure)
  have hae : (fun r : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))) =ᵐ[volume.restrict (Ioi 0)]
      fun _ : ℝ ↦ (0 : ℂ) := by
    filter_upwards [h1, h2, h3] with r hr1 hr2 hr3
    rw [← hr1, hr2, hr3]; rfl
  have heq : EqOn (fun r : ℝ ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)))
      (fun _ : ℝ ↦ (0 : ℂ)) (Ioi 0) :=
    Measure.eqOn_open_of_ae_eq hae isOpen_Ioi
      ((differentiableOn_besselKComplex_right (I * (τ : ℂ))).continuousOn.comp
        (continuous_const.mul continuous_ofReal).continuousOn
          fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr)
      continuousOn_const
  obtain ⟨r, hr, hne⟩ := exists_pos_besselKComplex_I_mul_ne_zero τ hβ
  exact hne (heq hr)

/-- Equal-norm property for conjugate rays in the imaginary-order case. -/
theorem norm_radialBesselImagMode_conj (τ : ℝ) {β : ℂ} (hβ : 0 < β.re) :
    ‖radialBesselImagMode τ (show 0 < (starRingEnd ℂ β).re by simpa using hβ)‖ =
      ‖radialBesselImagMode τ hβ‖ := by
  have h1 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselImagMode τ
    (show 0 < (starRingEnd ℂ β).re by simpa using hβ))
  have h2 := ae_radialWeightMeasure_iff.mp (coeFn_radialBesselImagMode τ hβ)
  have hnorm_ae : (fun r : ℝ ↦ ‖radialBesselImagMode τ
        (show 0 < (starRingEnd ℂ β).re by simpa using hβ) r‖ ^ 2)
      =ᵐ[volume.restrict (Ioi 0)] fun r : ℝ ↦ ‖radialBesselImagMode τ hβ r‖ ^ 2 := by
    filter_upwards [h1, h2] with r hr1 hr2
    rw [hr1, hr2]
    have hnu : I * (τ : ℂ) = -(star (I * (τ : ℂ))) := by
      apply Complex.ext <;> simp
    have hst : starRingEnd ℂ β * (r : ℂ) = star (β * (r : ℂ)) := by
      rw [← starRingEnd_apply, _root_.map_mul, Complex.conj_ofReal]
    rw [hst]
    nth_rw 1 [hnu, besselKComplex_neg_left]
    rw [besselKComplex_star, norm_star]
  have hnorm_rw : (fun r : ℝ ↦ ‖radialBesselImagMode τ
        (show 0 < (starRingEnd ℂ β).re by simpa using hβ) r‖ ^ 2)
      =ᵐ[radialWeightMeasure] fun r : ℝ ↦ ‖radialBesselImagMode τ hβ r‖ ^ 2 :=
    ae_radialWeightMeasure_iff.mpr hnorm_ae
  have hsq : ‖radialBesselImagMode τ
      (show 0 < (starRingEnd ℂ β).re by simpa using hβ)‖ ^ 2 =
      ‖radialBesselImagMode τ hβ‖ ^ 2 := by
    rw [radialL2_norm_sq_eq, radialL2_norm_sq_eq]
    exact integral_congr_ae hnorm_rw
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma radialBesselMode_mem_deficiencySubspace (ν : ℝ) (hν : |ν| < 1) {β : ℂ}
    (hβ : 0 < β.re) :
    radialBesselMode ν hν hβ ∈ (radialBesselPreOp (ν ^ 2)).deficiencySubspace (-(β ^ 2)) := by
  rw [deficiencySubspace_radialBesselPreOp_iff]
  refine ⟨fun r ↦ besselK ν (β * (r : ℂ)), ?_, coeFn_radialBesselMode ν hν hβ, fun r hr ↦ ?_⟩
  · have hlin : ContDiff ℝ 2 (fun r : ℝ ↦ β * (r : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have hK_cd : ContDiffOn ℝ 2 (besselK ν) {z : ℂ | 0 < z.re} :=
      ((contDiffOn_besselK ν).restrict_scalars ℝ).of_le le_top
    exact hK_cd.comp hlin.contDiffOn (fun r (hr : 0 < r) ↦ by
      simpa [mul_re] using mul_pos hβ hr)
  · simpa [radialBesselDiffExpr_apply, ofReal_pow] using radialBesselOp_besselK_mul ν hβ hr

private lemma radialBesselImagMode_mem_deficiencySubspace {τ : ℝ} (hτ : τ ≠ 0) {β : ℂ}
    (hβ : 0 < β.re) :
    radialBesselImagMode τ hβ ∈ (radialBesselPreOp (-(τ ^ 2))).deficiencySubspace (-(β ^ 2)) := by
  rw [deficiencySubspace_radialBesselPreOp_iff]
  refine ⟨fun r ↦ besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)), ?_,
    coeFn_radialBesselImagMode τ hβ, fun r hr ↦ ?_⟩
  · have hlin : ContDiff ℝ 2 (fun r : ℝ ↦ β * (r : ℂ)) :=
      contDiff_const.mul Complex.ofRealCLM.contDiff
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
    have hK_cd : ContDiffOn ℝ 2 (besselKComplex (I * (τ : ℂ))) {z : ℂ | 0 < z.re} :=
      (((differentiableOn_besselKComplex_right (I * (τ : ℂ))).contDiffOn
        hopen).restrict_scalars ℝ).of_le le_top
    exact hK_cd.comp hlin.contDiffOn (fun r (hr : 0 < r) ↦ by
      simpa [mul_re] using mul_pos hβ hr)
  · simpa [radialBesselDiffExpr_apply, ofReal_neg, ofReal_pow, neg_div, sub_eq_add_neg] using
      radialBesselOp_besselKComplex_I_mul hτ hβ hr

private lemma eq_of_deficiencySubspace_radialBesselPreOp_sq (ν : ℝ) {β : ℂ} (hβ : 0 < β.re)
    {u : Lp ℂ 2 radialWeightMeasure}
    (hu : u ∈ (radialBesselPreOp (ν ^ 2)).deficiencySubspace (-(β ^ 2))) :
    ∃ c d : ℂ, c = 0 ∧ (|ν| < 1 ∨ d = 0) ∧
      (u : ℝ → ℂ) =ᵐ[radialWeightMeasure]
        fun r : ℝ ↦ c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ)) := by
  obtain ⟨f, hf_cd2, huf_ae, hf_ode⟩ := (deficiencySubspace_radialBesselPreOp_iff _ _ _).mp hu
  have hode_Ioi : ∀ n : ℕ, ∀ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1),
      (r : ℂ) ^ 2 * deriv (deriv f) r + (r : ℂ) * deriv f r -
        (β ^ 2 * (r : ℂ) ^ 2 + (ν : ℂ) ^ 2) * f r = 0 := fun n r hr ↦ by
    have h := hf_ode r hr.1
    rw [radialBesselDiffExpr_apply] at h
    have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
    push_cast at h
    field_simp [hr0] at h
    linear_combination -h
  have hcd_all : ∀ n : ℕ, ∃ c d : ℂ, ∀ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1),
      f r = c * besselI (ν : ℂ) (β * (r : ℂ)) + d * besselK ν (β * (r : ℂ)) := fun n ↦ by
    have hf_cd2' : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) f (Ioi 0) := hf_cd2
    have hf1 : DifferentiableOn ℝ f (Ioo 0 ((n : ℝ) + 1)) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').1.mono fun _ hr ↦ hr.1
    have hcd1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv f) (Ioi 0) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').2.2
    have hf2 : DifferentiableOn ℝ (deriv f) (Ioo 0 ((n : ℝ) + 1)) :=
      ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hcd1).1.mono fun _ hr ↦ hr.1
    exact (radialModifiedBesselODE_iff_eq_linearComb ν hβ (by positivity) hf1 hf2).mp
      (hode_Ioi n)
  choose cn dn hcdn using hcd_all
  have hglobal : ∀ r : ℝ, 0 < r →
      f r = cn 0 * besselI (ν : ℂ) (β * (r : ℂ)) + dn 0 * besselK ν (β * (r : ℂ)) := by
    intro r hr
    obtain ⟨n, hn⟩ := exists_nat_gt r
    have hmem : r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) := ⟨hr, by linarith⟩
    have hagree : cn 0 = cn n ∧ dn 0 = dn n :=
      eq_and_eq_of_eqOn_besselI_add_besselK ν hβ zero_lt_one fun s hs ↦
        (hcdn 0 s (by simpa using hs)).symm.trans
          (hcdn n s ⟨hs.1, hs.2.trans_le (by linarith)⟩)
    rw [hagree.1, hagree.2]
    exact hcdn n r hmem
  let g : ℝ → ℂ := fun r ↦ cn 0 * besselI (ν : ℂ) (β * (r : ℂ)) + dn 0 * besselK ν (β * (r : ℂ))
  have hf_ae_Ioi : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] g := by
    filter_upwards [ae_radialWeightMeasure_iff.mp huf_ae, ae_restrict_mem measurableSet_Ioi]
      with r hru (hr : 0 < r)
    exact hru.trans (hglobal r hr)
  have hg_memLp : MemLp g 2 radialWeightMeasure :=
    (Lp.memLp u).ae_eq (ae_radialWeightMeasure_iff.mpr hf_ae_Ioi)
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
    ((continuousOn_const.mul ((analyticOnNhd_besselI (ν : ℂ)).continuousOn.comp
      (continuous_const.mul continuous_ofReal).continuousOn
        fun _ hr ↦ mem_slitPlane_iff.mpr
          (Or.inl (by simpa [mul_re] using mul_pos hβ hr)))).add
      (continuousOn_const.mul ((differentiableOn_besselK ν).continuousOn.comp
        (continuous_const.mul continuous_ofReal).continuousOn
          fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr))).aestronglyMeasurable
      measurableSet_Ioi
  have hint : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Ioi 0) :=
    (memLp_radialWeightMeasure_iff hg_meas).mp hg_memLp
  obtain ⟨hc0, hcond⟩ := (integrableOn_mul_norm_besselI_add_besselK_sq_iff ν hβ (cn 0) (dn 0)).mp
    hint
  exact ⟨cn 0, dn 0, hc0, hcond, ae_radialWeightMeasure_iff.mpr hf_ae_Ioi⟩

/-- **Exact deficiency subspace for `0 ≤ σ < 1`**: when `|ν| < 1` and `0 < β.re`,
`ker((radialBesselPreOp (ν^2))† + β^2 I) = span {radialBesselMode ν hν hβ}`. -/
theorem deficiencySubspace_radialBesselPreOp_sq {ν : ℝ} (hν : |ν| < 1) {β : ℂ} (hβ : 0 < β.re) :
    (radialBesselPreOp (ν ^ 2)).deficiencySubspace (-(β ^ 2)) =
      Submodule.span ℂ {radialBesselMode ν hν hβ} := by
  apply le_antisymm
  · intro u hu
    obtain ⟨c, d, rfl, _, hae⟩ := eq_of_deficiencySubspace_radialBesselPreOp_sq ν hβ hu
    have hu_eq : u = d • radialBesselMode ν hν hβ := by
      apply Lp.ext
      filter_upwards [hae, Lp.coeFn_smul d (radialBesselMode ν hν hβ),
        coeFn_radialBesselMode ν hν hβ] with r h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]; simp [smul_eq_mul]
    rw [hu_eq]
    exact Submodule.smul_mem _ d (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro _ rfl
    exact radialBesselMode_mem_deficiencySubspace ν hν hβ

/-- **Trivial deficiency subspace for `σ ≥ 1`**: when `1 ≤ |ν|` and `0 < β.re`,
`ker((radialBesselPreOp (ν^2))† + β^2 I) = ⊥`. -/
theorem deficiencySubspace_radialBesselPreOp_sq_eq_bot {ν : ℝ} (hν : 1 ≤ |ν|) {β : ℂ}
    (hβ : 0 < β.re) :
    (radialBesselPreOp (ν ^ 2)).deficiencySubspace (-(β ^ 2)) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro u hu
  obtain ⟨c, d, rfl, hcond, hae⟩ := eq_of_deficiencySubspace_radialBesselPreOp_sq ν hβ hu
  have hd0 : d = 0 := hcond.resolve_left (not_lt.mpr hν)
  subst hd0
  apply Lp.ext
  filter_upwards [hae, Lp.coeFn_zero ℂ 2 radialWeightMeasure] with r h1 h2
  rw [h1, h2]; simp

private lemma neg_exp_neg_I_pi_div_four_sq :
    -(exp (-I * (Real.pi : ℂ) / 4)) ^ 2 = I := by
  rw [re_exp_neg_I_mul_pi_div_four_pos.2, neg_neg]

private lemma neg_exp_I_pi_div_four_sq :
    -(exp (I * (Real.pi : ℂ) / 4)) ^ 2 = -I := by
  rw [re_exp_I_mul_pi_div_four_pos.2]

/-- Positive deficiency subspace `K_+(h_0(ν^2))` for `|ν| < 1`. -/
theorem deficiencyPlus_radialBesselPreOp_sq {ν : ℝ} (hν : |ν| < 1) :
    (radialBesselPreOp (ν ^ 2)).deficiencyPlus =
      Submodule.span ℂ {radialBesselMode ν hν re_exp_neg_I_mul_pi_div_four_pos.1} := by
  have hsub := deficiencySubspace_radialBesselPreOp_sq hν re_exp_neg_I_mul_pi_div_four_pos.1
  rwa [neg_exp_neg_I_pi_div_four_sq, ← LinearPMap.deficiencyPlus_def] at hsub

/-- Negative deficiency subspace `K_-(h_0(ν^2))` for `|ν| < 1`. -/
theorem deficiencyMinus_radialBesselPreOp_sq {ν : ℝ} (hν : |ν| < 1) :
    (radialBesselPreOp (ν ^ 2)).deficiencyMinus =
      Submodule.span ℂ {radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1} := by
  have hsub := deficiencySubspace_radialBesselPreOp_sq hν re_exp_I_mul_pi_div_four_pos.1
  rwa [neg_exp_I_pi_div_four_sq, ← LinearPMap.deficiencyMinus_def] at hsub

/-- Positive deficiency index `n_+(h_0(ν^2)) = 1` for `|ν| < 1`. -/
theorem deficiencyIndexPlus_radialBesselPreOp_sq {ν : ℝ} (hν : |ν| < 1) :
    (radialBesselPreOp (ν ^ 2)).deficiencyIndexPlus = 1 := by
  have hsp := deficiencyPlus_radialBesselPreOp_sq hν
  have _ : FiniteDimensional ℂ (radialBesselPreOp (ν ^ 2)).deficiencyPlus := by
    rw [hsp]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [LinearPMap.deficiencyIndexPlus_eq_finrank, hsp,
    finrank_span_singleton (radialBesselMode_ne_zero ν hν re_exp_neg_I_mul_pi_div_four_pos.1),
    Nat.cast_one]

/-- Negative deficiency index `n_-(h_0(ν^2)) = 1` for `|ν| < 1`. -/
theorem deficiencyIndexMinus_radialBesselPreOp_sq {ν : ℝ} (hν : |ν| < 1) :
    (radialBesselPreOp (ν ^ 2)).deficiencyIndexMinus = 1 := by
  have hsp := deficiencyMinus_radialBesselPreOp_sq hν
  have _ : FiniteDimensional ℂ (radialBesselPreOp (ν ^ 2)).deficiencyMinus := by
    rw [hsp]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [LinearPMap.deficiencyIndexMinus_eq_finrank, hsp,
    finrank_span_singleton (radialBesselMode_ne_zero ν hν re_exp_I_mul_pi_div_four_pos.1),
    Nat.cast_one]

/-- **Exact deficiency subspace for negative coupling `σ = -τ²` (`τ ≠ 0`)**:
`ker((radialBesselPreOp (-τ²))† + β² I) = span {radialBesselImagMode τ hβ}`. -/
theorem deficiencySubspace_radialBesselPreOp_neg_sq {τ : ℝ} (hτ : τ ≠ 0) {β : ℂ}
    (hβ : 0 < β.re) :
    (radialBesselPreOp (-(τ ^ 2))).deficiencySubspace (-(β ^ 2)) =
      Submodule.span ℂ {radialBesselImagMode τ hβ} := by
  apply le_antisymm
  · intro u hu
    obtain ⟨f, hf_cd2, huf_ae, hf_ode⟩ := (deficiencySubspace_radialBesselPreOp_iff _ _ _).mp hu
    have hode_Ioi : ∀ n : ℕ, ∀ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1),
        (r : ℂ) ^ 2 * deriv (deriv f) r + (r : ℂ) * deriv f r -
          (β ^ 2 * (r : ℂ) ^ 2 - (τ : ℂ) ^ 2) * f r = 0 := fun n r hr ↦ by
      have h := hf_ode r hr.1
      rw [radialBesselDiffExpr_apply] at h
      have hr0 : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr.1.ne'
      push_cast at h
      field_simp [hr0] at h
      linear_combination -h
    have hcd_all : ∀ n : ℕ, ∃ c d : ℂ, ∀ r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1),
        f r = c * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
          d * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) := fun n ↦ by
      have hf_cd2' : ContDiffOn ℝ ((1 : ℕ∞ω) + 1) f (Ioi 0) := hf_cd2
      have hf1 : DifferentiableOn ℝ f (Ioo 0 ((n : ℝ) + 1)) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').1.mono fun _ hr ↦ hr.1
      have hcd1 : ContDiffOn ℝ ((0 : ℕ∞ω) + 1) (deriv f) (Ioi 0) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hf_cd2').2.2
      have hf2 : DifferentiableOn ℝ (deriv f) (Ioo 0 ((n : ℝ) + 1)) :=
        ((contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mp hcd1).1.mono fun _ hr ↦ hr.1
      exact (radialImagBesselODE_iff_eq_linearComb hτ hβ (by positivity) hf1 hf2).mp
        (hode_Ioi n)
    choose cn dn hcdn using hcd_all
    have hglobal : ∀ r : ℝ, 0 < r →
        f r = cn 0 * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
          dn 0 * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ)) := by
      intro r hr
      obtain ⟨n, hn⟩ := exists_nat_gt r
      have hmem : r ∈ Ioo (0 : ℝ) ((n : ℝ) + 1) := ⟨hr, by linarith⟩
      have hagree : cn 0 = cn n ∧ dn 0 = dn n :=
        eq_and_eq_of_eqOn_besselI_add_besselKComplex hτ hβ zero_lt_one fun s hs ↦
          (hcdn 0 s (by simpa using hs)).symm.trans
            (hcdn n s ⟨hs.1, hs.2.trans_le (by linarith)⟩)
      rw [hagree.1, hagree.2]
      exact hcdn n r hmem
    let g : ℝ → ℂ := fun r ↦ cn 0 * besselI (I * (τ : ℂ)) (β * (r : ℂ)) +
      dn 0 * besselKComplex (I * (τ : ℂ)) (β * (r : ℂ))
    have hf_ae_Ioi : (u : ℝ → ℂ) =ᵐ[volume.restrict (Ioi 0)] g := by
      filter_upwards [ae_radialWeightMeasure_iff.mp huf_ae, ae_restrict_mem measurableSet_Ioi]
        with r hru (hr : 0 < r)
      exact hru.trans (hglobal r hr)
    have hg_memLp : MemLp g 2 radialWeightMeasure :=
      (Lp.memLp u).ae_eq (ae_radialWeightMeasure_iff.mpr hf_ae_Ioi)
    have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuousOn_const.mul ((analyticOnNhd_besselI (I * (τ : ℂ))).continuousOn.comp
        (continuous_const.mul continuous_ofReal).continuousOn
          fun _ hr ↦ mem_slitPlane_iff.mpr
            (Or.inl (by simpa [mul_re] using mul_pos hβ hr)))).add
        (continuousOn_const.mul
          ((differentiableOn_besselKComplex_right (I * (τ : ℂ))).continuousOn.comp
            (continuous_const.mul continuous_ofReal).continuousOn
              fun _ hr ↦ by simpa [mul_re] using mul_pos hβ hr))).aestronglyMeasurable
        measurableSet_Ioi
    have hint : IntegrableOn (fun r : ℝ ↦ r * ‖g r‖ ^ 2) (Ioi 0) :=
      (memLp_radialWeightMeasure_iff hg_meas).mp hg_memLp
    have hc0 : cn 0 = 0 :=
      (integrableOn_mul_norm_besselI_add_besselKComplex_sq_iff τ hβ (cn 0) (dn 0)).mp hint
    have hu_eq : u = dn 0 • radialBesselImagMode τ hβ := by
      apply Lp.ext
      filter_upwards [ae_radialWeightMeasure_iff.mpr hf_ae_Ioi,
        Lp.coeFn_smul (dn 0) (radialBesselImagMode τ hβ),
        coeFn_radialBesselImagMode τ hβ] with r h1 h2 h3
      rw [h1, h2, Pi.smul_apply, h3]; simp [g, hc0, smul_eq_mul]
    rw [hu_eq]
    exact Submodule.smul_mem _ (dn 0) (Submodule.subset_span rfl)
  · rw [Submodule.span_le]
    rintro _ rfl
    exact radialBesselImagMode_mem_deficiencySubspace hτ hβ

/-- Positive deficiency subspace `K_+(h_0(-τ²))` for `τ ≠ 0`. -/
theorem deficiencyPlus_radialBesselPreOp_neg_sq {τ : ℝ} (hτ : τ ≠ 0) :
    (radialBesselPreOp (-(τ ^ 2))).deficiencyPlus =
      Submodule.span ℂ {radialBesselImagMode τ re_exp_neg_I_mul_pi_div_four_pos.1} := by
  have hsub := deficiencySubspace_radialBesselPreOp_neg_sq hτ re_exp_neg_I_mul_pi_div_four_pos.1
  rwa [neg_exp_neg_I_pi_div_four_sq, ← LinearPMap.deficiencyPlus_def] at hsub

/-- Negative deficiency subspace `K_-(h_0(-τ²))` for `τ ≠ 0`. -/
theorem deficiencyMinus_radialBesselPreOp_neg_sq {τ : ℝ} (hτ : τ ≠ 0) :
    (radialBesselPreOp (-(τ ^ 2))).deficiencyMinus =
      Submodule.span ℂ {radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1} := by
  have hsub := deficiencySubspace_radialBesselPreOp_neg_sq hτ re_exp_I_mul_pi_div_four_pos.1
  rwa [neg_exp_I_pi_div_four_sq, ← LinearPMap.deficiencyMinus_def] at hsub

/-- Positive deficiency index `n_+(h_0(-τ²)) = 1` for `τ ≠ 0`. -/
theorem deficiencyIndexPlus_radialBesselPreOp_neg_sq {τ : ℝ} (hτ : τ ≠ 0) :
    (radialBesselPreOp (-(τ ^ 2))).deficiencyIndexPlus = 1 := by
  have hsp := deficiencyPlus_radialBesselPreOp_neg_sq hτ
  have _ : FiniteDimensional ℂ (radialBesselPreOp (-(τ ^ 2))).deficiencyPlus := by
    rw [hsp]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [LinearPMap.deficiencyIndexPlus_eq_finrank, hsp,
    finrank_span_singleton (radialBesselImagMode_ne_zero τ re_exp_neg_I_mul_pi_div_four_pos.1),
    Nat.cast_one]

/-- Negative deficiency index `n_-(h_0(-τ²)) = 1` for `τ ≠ 0`. -/
theorem deficiencyIndexMinus_radialBesselPreOp_neg_sq {τ : ℝ} (hτ : τ ≠ 0) :
    (radialBesselPreOp (-(τ ^ 2))).deficiencyIndexMinus = 1 := by
  have hsp := deficiencyMinus_radialBesselPreOp_neg_sq hτ
  have _ : FiniteDimensional ℂ (radialBesselPreOp (-(τ ^ 2))).deficiencyMinus := by
    rw [hsp]
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  rw [LinearPMap.deficiencyIndexMinus_eq_finrank, hsp,
    finrank_span_singleton (radialBesselImagMode_ne_zero τ re_exp_I_mul_pi_div_four_pos.1),
    Nat.cast_one]

/-- **Weyl limit-point / limit-circle threshold**: the minimal radial Bessel operator
`MeasureTheory.radialBesselPreOp σ` is essentially self-adjoint on `L²((0, ∞), r dr; ℂ)` if and
only if `1 ≤ σ`. -/
theorem isEssentiallySelfAdjoint_radialBesselPreOp_iff (σ : ℝ) :
    (radialBesselPreOp σ).IsEssentiallySelfAdjoint ↔ 1 ≤ σ := by
  rw [LinearPMap.isEssentiallySelfAdjoint_iff_deficiency_eq_bot (radialBesselPreOp_denseDomain σ)
    (radialBesselPreOp_isFormalAdjoint σ)]
  constructor
  · rintro ⟨hplus, hminus⟩
    by_contra hlt
    rw [not_le] at hlt
    rcases le_or_gt 0 σ with h0 | h0
    · set ν : ℝ := √σ
      have hν2 : ν ^ 2 = σ := Real.sq_sqrt h0
      have hν1 : |ν| < 1 := by
        rw [abs_of_nonneg (Real.sqrt_nonneg σ)]
        simpa [Real.sqrt_one] using Real.sqrt_lt_sqrt h0 hlt
      have hpos := deficiencyIndexPlus_radialBesselPreOp_sq hν1
      rw [hν2, (LinearPMap.deficiencyIndexPlus_eq_zero_iff _).mpr hplus] at hpos
      exact zero_ne_one hpos
    · set τ : ℝ := √(-σ)
      have hτ0 : τ ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr h0)).ne'
      have hτ2 : -(τ ^ 2) = σ := by rw [Real.sq_sqrt (neg_pos.mpr h0).le, neg_neg]
      have hpos := deficiencyIndexPlus_radialBesselPreOp_neg_sq hτ0
      rw [hτ2, (LinearPMap.deficiencyIndexPlus_eq_zero_iff _).mpr hplus] at hpos
      exact zero_ne_one hpos
  · intro h1
    set ν : ℝ := √σ
    have hν2 : ν ^ 2 = σ := Real.sq_sqrt (zero_le_one.trans h1)
    have hν1 : 1 ≤ |ν| := by
      rw [abs_of_nonneg (Real.sqrt_nonneg σ)]
      simpa [Real.sqrt_one] using Real.sqrt_le_sqrt h1
    rw [← hν2]
    have hp := deficiencySubspace_radialBesselPreOp_sq_eq_bot hν1 re_exp_neg_I_mul_pi_div_four_pos.1
    have hm := deficiencySubspace_radialBesselPreOp_sq_eq_bot hν1 re_exp_I_mul_pi_div_four_pos.1
    rw [neg_exp_neg_I_pi_div_four_sq, ← LinearPMap.deficiencyPlus_def] at hp
    rw [neg_exp_I_pi_div_four_sq, ← LinearPMap.deficiencyMinus_def] at hm
    exact ⟨hp, hm⟩

/-- Failure of essential self-adjointness for `σ < 1`. -/
theorem not_isEssentiallySelfAdjoint_radialBesselPreOp_of_lt_one {σ : ℝ} (hσ : σ < 1) :
    ¬ (radialBesselPreOp σ).IsEssentiallySelfAdjoint :=
  (isEssentiallySelfAdjoint_radialBesselPreOp_iff σ).not.mpr (not_le.mpr hσ)

/-- Explicit one-parameter self-adjoint extension of `radialBesselPreOp (ν^2)` for `|ν| < 1`
parametrized by `ρ : ℝ`, with boundary condition `u_+ + e^{i ρ} u_-`. -/
def radialBesselSelfAdjointExt (ν : ℝ) (hν : |ν| < 1) (ρ : ℝ) :
    Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure :=
  (radialBesselPreOp (ν ^ 2)).neumannExtension
    (radialBesselMode ν hν re_exp_neg_I_mul_pi_div_four_pos.1)
    (radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1)
    (exp (I * (ρ : ℂ)))

/-- Definitional expansion of `MeasureTheory.radialBesselSelfAdjointExt`. -/
theorem radialBesselSelfAdjointExt_def (ν : ℝ) (hν : |ν| < 1) (ρ : ℝ) :
    radialBesselSelfAdjointExt ν hν ρ =
      (radialBesselPreOp (ν ^ 2)).neumannExtension
        (radialBesselMode ν hν re_exp_neg_I_mul_pi_div_four_pos.1)
        (radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1)
        (exp (I * (ρ : ℂ))) := by rfl

private lemma norm_exp_I_mul_ofReal (ρ : ℝ) : ‖exp (I * (ρ : ℂ))‖ = 1 := by
  rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

private lemma exp_I_pi_div_four_eq_conj :
    exp (I * (Real.pi : ℂ) / 4) = starRingEnd ℂ (exp (-I * (Real.pi : ℂ) / 4)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
  ring

/-- `MeasureTheory.radialBesselSelfAdjointExt` extends `MeasureTheory.radialBesselPreOp`. -/
theorem radialBesselPreOp_le_radialBesselSelfAdjointExt (ν : ℝ) (hν : |ν| < 1) (ρ : ℝ) :
    radialBesselPreOp (ν ^ 2) ≤ radialBesselSelfAdjointExt ν hν ρ :=
  LinearPMap.le_neumannExtension (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _) _ _ _

/-- Self-adjointness of `MeasureTheory.radialBesselSelfAdjointExt`. -/
theorem isSelfAdjoint_radialBesselSelfAdjointExt (ν : ℝ) (hν : |ν| < 1) (ρ : ℝ) :
    IsSelfAdjoint (radialBesselSelfAdjointExt ν hν ρ) := by
  have hnorm : ‖radialBesselMode ν hν re_exp_neg_I_mul_pi_div_four_pos.1‖ =
      ‖radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1‖ := by
    have h := (norm_radialBesselMode_conj ν hν re_exp_neg_I_mul_pi_div_four_pos.1).symm
    have heq : radialBesselMode ν hν
          (show 0 < (starRingEnd ℂ (exp (-I * (Real.pi : ℂ) / 4))).re by
            simpa using re_exp_neg_I_mul_pi_div_four_pos.1) =
        radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1 := by
      simp_rw [← exp_I_pi_div_four_eq_conj]
    rw [heq] at h
    exact h
  exact LinearPMap.isSelfAdjoint_neumannExtension (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _) (deficiencyPlus_radialBesselPreOp_sq hν)
    (deficiencyMinus_radialBesselPreOp_sq hν)
    (radialBesselMode_ne_zero ν hν re_exp_neg_I_mul_pi_div_four_pos.1) hnorm
    (norm_exp_I_mul_ofReal ρ)

/-- Domain decomposition `f_m + C • (u_+ + e^{i ρ} u_-)` for
`MeasureTheory.radialBesselSelfAdjointExt`. -/
theorem mem_radialBesselSelfAdjointExt_domain_iff (ν : ℝ) (hν : |ν| < 1) (ρ : ℝ)
    (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ (radialBesselSelfAdjointExt ν hν ρ).domain ↔
      ∃ f₀ ∈ (radialBesselPreOp (ν ^ 2)).closure.domain, ∃ c : ℂ,
        u = f₀ + c • (radialBesselMode ν hν re_exp_neg_I_mul_pi_div_four_pos.1 +
          exp (I * (ρ : ℂ)) • radialBesselMode ν hν re_exp_I_mul_pi_div_four_pos.1) :=
  LinearPMap.mem_neumannExtension_domain_iff (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _)
    ((deficiencyPlus_radialBesselPreOp_sq hν) ▸ Submodule.subset_span rfl)
    ((deficiencyMinus_radialBesselPreOp_sq hν) ▸ Submodule.subset_span rfl)
    (exp (I * (ρ : ℂ))) u

/-- Explicit one-parameter self-adjoint extension of `radialBesselPreOp (-τ²)` for `τ ≠ 0`
parametrized by `ρ : ℝ`, with boundary condition `u_+ + e^{i ρ} u_-`. -/
def radialBesselImagSelfAdjointExt (τ : ℝ) (ρ : ℝ) :
    Lp ℂ 2 radialWeightMeasure →ₗ.[ℂ] Lp ℂ 2 radialWeightMeasure :=
  (radialBesselPreOp (-(τ ^ 2))).neumannExtension
    (radialBesselImagMode τ re_exp_neg_I_mul_pi_div_four_pos.1)
    (radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1)
    (exp (I * (ρ : ℂ)))

/-- Definitional expansion of `MeasureTheory.radialBesselImagSelfAdjointExt`. -/
theorem radialBesselImagSelfAdjointExt_def (τ : ℝ) (ρ : ℝ) :
    radialBesselImagSelfAdjointExt τ ρ =
      (radialBesselPreOp (-(τ ^ 2))).neumannExtension
        (radialBesselImagMode τ re_exp_neg_I_mul_pi_div_four_pos.1)
        (radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1)
        (exp (I * (ρ : ℂ))) := by rfl

/-- `MeasureTheory.radialBesselImagSelfAdjointExt` extends `MeasureTheory.radialBesselPreOp`. -/
theorem radialBesselPreOp_le_radialBesselImagSelfAdjointExt (τ : ℝ) (ρ : ℝ) :
    radialBesselPreOp (-(τ ^ 2)) ≤ radialBesselImagSelfAdjointExt τ ρ :=
  LinearPMap.le_neumannExtension (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _) _ _ _

/-- Self-adjointness of `MeasureTheory.radialBesselImagSelfAdjointExt`. -/
theorem isSelfAdjoint_radialBesselImagSelfAdjointExt {τ : ℝ} (hτ : τ ≠ 0) (ρ : ℝ) :
    IsSelfAdjoint (radialBesselImagSelfAdjointExt τ ρ) := by
  have hnorm : ‖radialBesselImagMode τ re_exp_neg_I_mul_pi_div_four_pos.1‖ =
      ‖radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1‖ := by
    have h := (norm_radialBesselImagMode_conj τ re_exp_neg_I_mul_pi_div_four_pos.1).symm
    have heq : radialBesselImagMode τ
          (show 0 < (starRingEnd ℂ (exp (-I * (Real.pi : ℂ) / 4))).re by
            simpa using re_exp_neg_I_mul_pi_div_four_pos.1) =
        radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1 := by
      simp_rw [← exp_I_pi_div_four_eq_conj]
    rw [heq] at h
    exact h
  exact LinearPMap.isSelfAdjoint_neumannExtension (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _) (deficiencyPlus_radialBesselPreOp_neg_sq hτ)
    (deficiencyMinus_radialBesselPreOp_neg_sq hτ)
    (radialBesselImagMode_ne_zero τ re_exp_neg_I_mul_pi_div_four_pos.1) hnorm
    (norm_exp_I_mul_ofReal ρ)

/-- Domain decomposition `f_m + C • (u_+ + e^{i ρ} u_-)` for
`MeasureTheory.radialBesselImagSelfAdjointExt`. -/
theorem mem_radialBesselImagSelfAdjointExt_domain_iff {τ : ℝ} (hτ : τ ≠ 0) (ρ : ℝ)
    (u : Lp ℂ 2 radialWeightMeasure) :
    u ∈ (radialBesselImagSelfAdjointExt τ ρ).domain ↔
      ∃ f₀ ∈ (radialBesselPreOp (-(τ ^ 2))).closure.domain, ∃ c : ℂ,
        u = f₀ + c • (radialBesselImagMode τ re_exp_neg_I_mul_pi_div_four_pos.1 +
          exp (I * (ρ : ℂ)) • radialBesselImagMode τ re_exp_I_mul_pi_div_four_pos.1) :=
  LinearPMap.mem_neumannExtension_domain_iff (radialBesselPreOp_denseDomain _)
    (radialBesselPreOp_isFormalAdjoint _)
    ((deficiencyPlus_radialBesselPreOp_neg_sq hτ) ▸ Submodule.subset_span rfl)
    ((deficiencyMinus_radialBesselPreOp_neg_sq hτ) ▸ Submodule.subset_span rfl)
    (exp (I * (ρ : ℂ))) u

end MeasureTheory

end
