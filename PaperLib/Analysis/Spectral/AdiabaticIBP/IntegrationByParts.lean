/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.AdiabaticIBP.KatoTransport

/-!
# Banach-Space Adiabatic Integration by Parts and Non-Stationary Phase

Banach- and Hilbert-space infrastructure for the Avron–Seiler–Yaffe–Joye adiabatic IBP identity,
quantitative tracking bounds, single-propagator norm bootstrap on compact time triangles,
oscillatory commutator and vector-valued non-stationary-phase IBP, and 2D witnesses.

## Main declarations

* Commutator & adiabatic IBP: `ContinuousLinearMap.integral_oscillatory_commutator_eq`,
  `ContinuousLinearMap.adiabatic_ibp_identity`.
* Tracking & bootstrap: `ContinuousLinearMap.norm_adiabatic_ibp_le`,
  `ContinuousLinearMap.norm_adiabatic_ibp_initial_flat_le`,
  `ContinuousLinearMap.norm_adiabatic_bootstrap_right`,
  `ContinuousLinearMap.norm_adiabatic_bootstrap_left`.
* Non-stationary phase & witnesses: `intervalIntegral.integral_nonstationary_phase_eq`,
  `intervalIntegral.norm_integral_nonstationary_phase_le`, `PaperLib.AdiabaticIBP.skewRotFinTwo`,
  `ContinuousLinearMap.adiabatic_ibp_offDiagonal_witness`,
  `ContinuousLinearMap.adiabatic_ibp_diagonal_counterexample_witness`.
-/

public section

noncomputable section

open Complex Filter intervalIntegral MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Interval Real

private lemma integral_eq_sub_of_hasDerivWithinAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b r t : ℝ} (hr : r ∈ Icc a b) (ht : t ∈ Icc a b)
    {f f' : ℝ → E} (hf : ∀ s ∈ Icc a b, HasDerivWithinAt f (f' s) (Icc a b) s)
    (hf' : ContinuousOn f' (Icc a b)) : ∫ s in r..t, f' s = f t - f r := by
  have hsub : uIcc r t ⊆ Icc a b := ordConnected_Icc.uIcc_subset hr ht
  refine integral_eq_sub_of_hasDeriv_right
    ((show ContinuousOn f (Icc a b) from fun s hs ↦ (hf s hs).continuousWithinAt).mono hsub)
    (fun s hs ↦ ?_) (hf'.mono hsub).intervalIntegrable
  have hsa : a < s := lt_of_le_of_lt (le_min hr.1 ht.1) hs.1
  have hsb : s < b := lt_of_lt_of_le hs.2 (max_le hr.2 ht.2)
  exact ((hf s ⟨hsa.le, hsb.le⟩).hasDerivAt (Icc_mem_nhds hsa hsb)).hasDerivWithinAt

private lemma norm_mul3_le {R : Type*} [NormedRing R] {x y z : R} {a c : ℝ}
    (hx : ‖x‖ ≤ a) (hz : ‖z‖ ≤ c) (ha : 0 ≤ a) : ‖x * y * z‖ ≤ a * ‖y‖ * c :=
  (norm_mul_le (x * y) z).trans <| mul_le_mul
    ((norm_mul_le x y).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg y)))
    hz (norm_nonneg z) (mul_nonneg ha (norm_nonneg y))

private lemma nonneg_of_sum_norm_le_two_mul {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    {f : ι → E} {C₀ : ℝ} (h : ∑ j, ‖f j‖ ≤ 2 * C₀) : 0 ≤ C₀ := by
  linarith [h, Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) ↦ norm_nonneg (f j)]

namespace ContinuousLinearMap
section AdiabaticIBP

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℂ Z]

private lemma norm_triangle_bootstrap {a b ε C₀ C : ℝ} (hab : a < b) (hε : 0 < ε) (hC₀ : 0 ≤ C₀)
    (hsmall : ε * C₀ * (1 + 2 * (b - a) * C) ≤ 1 / 2) {U V : ℝ → ℝ → Z →L[ℂ] Z}
    (hV_cont : Continuous (fun p : ℝ × ℝ ↦ V p.1 p.2))
    (hU : ∀ u v, a ≤ v → v ≤ u → u ≤ b → ‖U u v‖ ≤ C)
    (hdiff : ∀ u v, a ≤ v → v ≤ u → u ≤ b → ∀ M,
      (∀ u' v', a ≤ v' → v' ≤ u' → u' ≤ b → ‖V u' v'‖ ≤ M) →
      ‖U u v - V u v‖ ≤ C₀ * (C + M + 2 * (u - v) * C * M) * ε)
    {r t : ℝ} (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) :
    ‖V t r‖ ≤ 2 * C * (1 + ε * C₀) ∧ ‖V t r‖ ≤ 3 * C := by
  have hC : 0 ≤ C := (norm_nonneg (U a a)).trans (hU a a le_rfl le_rfl hab.le)
  obtain ⟨p₀, hp₀_mem, hp₀_max⟩ :=
    ((isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_snd
      continuous_fst)).exists_isMaxOn ⟨(a, a), ⟨⟨left_mem_Icc.mpr hab.le, left_mem_Icc.mpr hab.le⟩,
        (le_rfl : (a, a).2 ≤ (a, a).1)⟩⟩ hV_cont.norm.continuousOn
  set M : ℝ := ‖V p₀.1 p₀.2‖
  have hM_ub : ∀ u' v', a ≤ v' → v' ≤ u' → u' ≤ b → ‖V u' v'‖ ≤ M := fun u' v' h1 h2 h3 ↦
    isMaxOn_iff.mp hp₀_max (u', v') ⟨⟨⟨h1.trans h2, h3⟩, ⟨h1, h2.trans h3⟩⟩, h2⟩
  have htri : M ≤ C + C₀ * (C + M + 2 * (p₀.1 - p₀.2) * C * M) * ε := by
    have hsub := norm_sub_le (U p₀.1 p₀.2) (U p₀.1 p₀.2 - V p₀.1 p₀.2); rw [sub_sub_cancel] at hsub
    linarith [hU p₀.1 p₀.2 hp₀_mem.1.2.1 hp₀_mem.2 hp₀_mem.1.1.2,
      hdiff p₀.1 p₀.2 hp₀_mem.1.2.1 hp₀_mem.2 hp₀_mem.1.1.2 M hM_ub]
  have hM_bound : M ≤ 2 * C * (1 + ε * C₀) := by
    have : p₀.1 - p₀.2 ≤ b - a := by linarith [hp₀_mem.1.2.1, hp₀_mem.1.1.2]
    have hM_nn : 0 ≤ M := norm_nonneg _
    have : C₀ * (C + M + 2 * (p₀.1 - p₀.2) * C * M) * ε ≤
      C₀ * (C + M + 2 * (b - a) * C * M) * ε := by gcongr
    linarith [mul_le_mul_of_nonneg_right hsmall hM_nn]
  have : 0 ≤ b - a := sub_nonneg.mpr hab.le
  have hεC₀ : ε * C₀ ≤ 1 / 2 := by linarith [show 0 ≤ ε * C₀ * (2 * (b - a) * C) by positivity]
  exact ⟨(hM_ub t r har hrt htb).trans hM_bound,
    (hM_ub t r har hrt htb).trans (hM_bound.trans (by nlinarith))⟩

variable [CompleteSpace Z]

/-- **Oscillatory operator-commutator integration by parts.** If `Z₁' = -Z₁ (ε⁻¹ G₁ + K₁)` and
`Z₂' = (ε⁻¹ G₂ + K₂) Z₂` within `[a, b]` (`a < b`, `ε ≠ 0` in `ℂ`), `G₁, K₁, G₂, K₂` are continuous,
and `M` is `C^1` on `[a, b]`, then `∫_r^t Z₁ (G₁ M - M G₂) Z₂` expands into `O(ε)` terms. -/
theorem integral_oscillatory_commutator_eq {a b r t : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    (ht : t ∈ Icc a b) {ε : ℂ} (hε : ε ≠ 0) {G₁ K₁ G₂ K₂ M Z₁ Z₂ : ℝ → Z →L[ℂ] Z}
    (hG₁ : ContinuousOn G₁ (Icc a b)) (hK₁ : ContinuousOn K₁ (Icc a b))
    (hG₂ : ContinuousOn G₂ (Icc a b)) (hK₂ : ContinuousOn K₂ (Icc a b))
    (hM : ContDiffOn ℝ 1 M (Icc a b))
    (hZ₁ : ∀ s ∈ Icc a b, HasDerivWithinAt Z₁ (-Z₁ s * (ε⁻¹ • G₁ s + K₁ s)) (Icc a b) s)
    (hZ₂ : ∀ s ∈ Icc a b, HasDerivWithinAt Z₂ ((ε⁻¹ • G₂ s + K₂ s) * Z₂ s) (Icc a b) s) :
    ∫ s in r..t, Z₁ s * (G₁ s * M s - M s * G₂ s) * Z₂ s =
      -ε • (Z₁ t * M t * Z₂ t - Z₁ r * M r * Z₂ r) +
        ε • ∫ s in r..t, Z₁ s * (derivWithin M (Icc a b) s - K₁ s * M s + M s * K₂ s) * Z₂ s := by
  let f₁ := fun s ↦ Z₁ s * (G₁ s * M s - M s * G₂ s) * Z₂ s
  let f₂ := fun s ↦ Z₁ s * (derivWithin M (Icc a b) s - K₁ s * M s + M s * K₂ s) * Z₂ s
  let F := fun s ↦ ε • (Z₁ s * M s * Z₂ s)
  have hZ₁_c : ContinuousOn Z₁ (Icc a b) := fun s hs ↦ (hZ₁ s hs).continuousWithinAt
  have hZ₂_c : ContinuousOn Z₂ (Icc a b) := fun s hs ↦ (hZ₂ s hs).continuousWithinAt
  have hf₁_c : ContinuousOn f₁ (Icc a b) :=
    (hZ₁_c.mul ((hG₁.mul hM.continuousOn).sub (hM.continuousOn.mul hG₂))).mul hZ₂_c
  have hf₂_c : ContinuousOn f₂ (Icc a b) :=
    (hZ₁_c.mul (((hM.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).sub
      (hK₁.mul hM.continuousOn)).add (hM.continuousOn.mul hK₂))).mul hZ₂_c
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt F (-f₁ s + ε • f₂ s) (Icc a b) s := fun s hs ↦ by
    refine (((hZ₁ s hs).mul ((hM.differentiableOn one_ne_zero s hs).hasDerivWithinAt) |>.mul
      (hZ₂ s hs)).const_smul ε).congr_deriv ?_
    dsimp only [f₁, f₂]; simp only [mul_add, add_mul, sub_mul, mul_sub, neg_mul, smul_add, smul_sub,
      smul_neg, mul_smul_comm, smul_mul_assoc, smul_smul, mul_inv_cancel₀ hε, one_smul, mul_assoc]
    abel
  have hsub := ordConnected_Icc.uIcc_subset hr ht
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hr ht hderiv
    (hf₁_c.neg.add (hf₂_c.const_smul ε))
  change ∫ s in r..t, (-f₁) s + (ε • f₂) s = F t - F r at hftc
  rw [intervalIntegral.integral_add ((hf₁_c.mono hsub).intervalIntegrable (μ := volume)).neg
    (((hf₂_c.mono hsub).intervalIntegrable (μ := volume)).smul ε), Pi.neg_def, Pi.smul_def,
    intervalIntegral.integral_neg, intervalIntegral.integral_smul,
    show F t - F r = _ from (smul_sub _ _ _).symm] at hftc
  rw [neg_smul]; exact eq_neg_add_of_add_eq (by rw [← hftc]; abel)

variable {ι : Type*} [Fintype ι] {a b : ℝ} {G K : ℝ → Z →L[ℂ] Z} {P R : ι → ℝ → Z →L[ℂ] Z}

private lemma contOn_prop_extendIcc {f : ℝ → Z →L[ℂ] Z} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (t r : ℝ) :
    ContinuousOn (fun s ↦ linearPropagator (extendIcc a b hab f) t s) (Icc a b) ∧
      ContinuousOn (fun s ↦ linearPropagator (extendIcc a b hab f) s r) (Icc a b) := by
  have hc := continuous_linearPropagator (continuous_extendIcc_of_continuousOn hab hf)
  exact ⟨(hc.comp (continuous_const.prodMk continuous_id)).continuousOn,
    (hc.comp (continuous_id.prodMk continuous_const)).continuousOn⟩

/-- **Banach-space adiabatic integration-by-parts identity** (Avron–Seiler–Yaffe–Joye). For
continuous `G, K` on `[a, b]` (`a < b`), a projection partition `P` with `K` off-diagonal, and `C^1`
paths `R j` solving `[G, R_j] = [[K, P_j], P_j]`, `X(t, r) - Y(t, r)` expands into `O(ε)` terms. -/
theorem adiabatic_ibp_identity {r t ε : ℝ} (hab : a < b) (hr : r ∈ Icc a b) (ht : t ∈ Icc a b)
    (hε : ε ≠ 0) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hK_off : ∀ s ∈ Icc a b, IsOffDiagonal (fun j ↦ P j s) (K s))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hR_comm : ∀ s ∈ Icc a b, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s)) :
    let X := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u))
    let Y := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u + K u))
    X t r - Y t r = (ε / 2) • ∑ j, (R j t * X t r - Y t r * R j r) +
      (ε / 2) • ∑ j, ∫ s in r..t,
        (Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r) := by
  intro X Y
  have hGX : ContinuousOn (fun u ↦ ε⁻¹ • G u) (Icc a b) := hG.const_smul ε⁻¹
  have hGY : ContinuousOn (fun u ↦ ε⁻¹ • G u + K u) (Icc a b) := hGX.add hK
  have hp := continuous_extendIcc_of_continuousOn hab.le hGY
  have hq := continuous_extendIcc_of_continuousOn hab.le hGX
  have hsub := ordConnected_Icc.uIcc_subset hr ht
  have hduhamel : X t r - Y t r =
      -(2⁻¹ : ℝ) • ∑ j, ∫ s in r..t, Y t s * (G s * R j s - R j s * G s) * X s r := by
    rw [show X t r - Y t r = linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u)) t r -
      linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u + K u)) t r from rfl,
      linearPropagator_sub_linearPropagator hp hq t r, neg_smul,
      ← intervalIntegral.integral_finsetSum fun j _ ↦
        ((show ContinuousOn (fun s ↦ Y t s * (G s * R j s - R j s * G s) * X s r) (Icc a b) from
          (((contOn_prop_extendIcc hab.le hGY t r).1.mul ((hG.mul (hR_reg j).continuousOn).sub
            ((hR_reg j).continuousOn.mul hG))).mul (contOn_prop_extendIcc hab.le hGX t r).2)).mono
              hsub).intervalIntegrable (μ := volume),
      ← intervalIntegral.integral_smul, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have h1 := half_sum_doubleCommutator_eq (hP s (hsub hs)) (hK_off s (hsub hs))
    simp_rw [← hR_comm s (hsub hs)] at h1
    rw [extendIcc_of_mem hab.le _ (hsub hs), extendIcc_of_mem hab.le _ (hsub hs),
      show ε⁻¹ • G s - (ε⁻¹ • G s + K s) = -K s by abel, mul_neg, neg_mul, neg_inj,
      show K s = (2⁻¹ : ℝ) • ∑ j, (G s * R j s - R j s * G s) by
        rw [← h1, ← Complex.coe_smul]; norm_num, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
      Finset.sum_mul]
  have hdY := fun s (hs : s ∈ Icc a b) ↦ (hasDerivWithinAt_linearPropagator_extendIcc_right
    hab.le hGY t hs).congr_deriv (by rw [← Complex.ofReal_inv, Complex.coe_smul, neg_mul] :
      _ = -(Y t s) * ((ε : ℂ)⁻¹ • G s + K s))
  have hdX := fun s (hs : s ∈ Icc a b) ↦ (hasDerivWithinAt_linearPropagator_extendIcc_left
    hab.le hGX hs r).congr_deriv (by rw [← Complex.ofReal_inv, Complex.coe_smul, add_zero] :
      _ = ((ε : ℂ)⁻¹ • G s + (0 : Z →L[ℂ] Z)) * X s r)
  have hibp (j : ι) : ∫ s in r..t, Y t s * (G s * R j s - R j s * G s) * X s r =
      -(ε • (R j t * X t r - Y t r * R j r) + ε • ∫ s in r..t,
        (Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r)) := by
    have h0 := integral_oscillatory_commutator_eq hab hr ht (Complex.ofReal_ne_zero.mpr hε)
      hG hK hG continuousOn_const (hR_reg j) hdY hdX
    rw [linearPropagator_self hp t, linearPropagator_self hq r, one_mul, mul_one] at h0
    simp only [mul_zero, add_zero, neg_smul, Complex.coe_smul] at h0
    rw [h0, show ∫ s in r..t, Y t s * (derivWithin (R j) (Icc a b) s - K s * R j s) * X s r =
      -∫ s in r..t, (Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r) by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s _ ↦ by
          simp only [mul_sub, sub_mul, mul_assoc]; abel, smul_neg, ← neg_add]
  rw [hduhamel, neg_smul]; simp_rw [hibp, Finset.sum_neg_distrib, Finset.sum_add_distrib,
    ← Finset.smul_sum, smul_neg, neg_neg, smul_add, smul_smul, show (2⁻¹ : ℝ) * ε = ε / 2 by ring]

private lemma norm_adiabatic_ibp_integral_sum_le {r t ε C₀ C₁ C₂ : ℝ} (hab : a < b) (har : a ≤ r)
    (hrt : r ≤ t) (htb : t ≤ b) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hKR : ∀ s ∈ Icc a b, ∑ j, ‖K s * R j s‖ ≤ 2 * C₀)
    (hR' : ∀ s ∈ Icc a b, ∑ j, ‖derivWithin (R j) (Icc a b) s‖ ≤ 2 * C₀)
    (hX : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (ε⁻¹ • G)) u v‖ ≤ C₁)
    (hY : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (ε⁻¹ • G + K)) u v‖ ≤ C₂) :
    let X := linearPropagator (extendIcc a b hab.le (ε⁻¹ • G))
    let Y := linearPropagator (extendIcc a b hab.le (ε⁻¹ • G + K))
    ‖∑ j, ∫ s in r..t,
        (Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r)‖ ≤
      4 * C₀ * C₁ * C₂ * (t - r) := by
  intro X Y
  have ⟨hC₁, hC₂⟩ : 0 ≤ C₁ ∧ 0 ≤ C₂ := ⟨(norm_nonneg (X a a)).trans (hX a a le_rfl le_rfl hab.le),
    (norm_nonneg (Y a a)).trans (hY a a le_rfl le_rfl hab.le)⟩
  have hY_c := (contOn_prop_extendIcc hab.le ((hG.const_smul ε⁻¹).add hK) t r).1
  have hX_c := (contOn_prop_extendIcc hab.le (hG.const_smul ε⁻¹) t r).2
  have hsub := ordConnected_Icc.uIcc_subset ⟨har, hrt.trans htb⟩ ⟨har.trans hrt, htb⟩
  rw [← intervalIntegral.integral_finsetSum fun j _ ↦
    ((show ContinuousOn (fun s ↦ Y t s * K s * R j s * X s r -
      Y t s * derivWithin (R j) (Icc a b) s * X s r) (Icc a b) from
        (((hY_c.mul hK).mul (hR_reg j).continuousOn).mul hX_c).sub ((hY_c.mul
          ((hR_reg j).continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).mul hX_c)).mono
            hsub).intervalIntegrable (μ := volume)]
  have hbd : ∀ s ∈ Ι r t,
      ‖∑ j, (Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r)‖ ≤
        4 * C₀ * C₁ * C₂ := fun s hs ↦ by
    rw [Set.uIoc_of_le hrt] at hs
    have hs_mem : s ∈ Icc a b := ⟨har.trans hs.1.le, hs.2.trans htb⟩
    have hterm : ∀ j ∈ (Finset.univ : Finset ι),
        ‖Y t s * K s * R j s * X s r - Y t s * derivWithin (R j) (Icc a b) s * X s r‖ ≤
          C₂ * ‖K s * R j s‖ * C₁ + C₂ * ‖derivWithin (R j) (Icc a b) s‖ * C₁ := fun j _ ↦ by
      rw [mul_assoc (Y t s) (K s) (R j s)]
      exact (norm_sub_le _ _).trans (add_le_add
        (norm_mul3_le (hY t s hs_mem.1 hs.2 htb) (hX s r har hs.1.le hs_mem.2) hC₂)
        (norm_mul3_le (hY t s hs_mem.1 hs.2 htb) (hX s r har hs.1.le hs_mem.2) hC₂))
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul,
      ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hKR s hs_mem) hC₂) hC₁,
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hR' s hs_mem) hC₂) hC₁]
  exact (norm_integral_le_of_norm_le_const hbd).trans_eq (by rw [abs_of_nonneg (sub_nonneg.2 hrt)])

/-- **Quantitative adiabatic tracking bound.** Under `∑ j, ‖R_j‖ ≤ 2 C₀`, `∑ j, ‖R_j'‖ ≤ 2 C₀`,
`∑ j, ‖K R_j‖ ≤ 2 C₀` on `[a, b]` and `‖X(u, v)‖ ≤ C₁`, `‖Y(u, v)‖ ≤ C₂` for `a ≤ v ≤ u ≤ b`,
`‖X(t, r) - Y(t, r)‖ ≤ C₀ * (C₁ + C₂ + 2 * (t - r) * C₁ * C₂) * ε` (`0 < ε`, `a ≤ r ≤ t ≤ b`). -/
theorem norm_adiabatic_ibp_le {r t ε C₀ C₁ C₂ : ℝ} (hab : a < b) (har : a ≤ r) (hrt : r ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hK_off : ∀ s ∈ Icc a b, IsOffDiagonal (fun j ↦ P j s) (K s))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hR_comm : ∀ s ∈ Icc a b, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s))
    (hR : ∀ s ∈ Icc a b, ∑ j, ‖R j s‖ ≤ 2 * C₀) (hKR : ∀ s ∈ Icc a b, ∑ j, ‖K s * R j s‖ ≤ 2 * C₀)
    (hR' : ∀ s ∈ Icc a b, ∑ j, ‖derivWithin (R j) (Icc a b) s‖ ≤ 2 * C₀)
    (hX : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w)) u v‖ ≤ C₁)
    (hY : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w + K w)) u v‖ ≤ C₂) :
    let X := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u))
    let Y := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u + K u))
    ‖X t r - Y t r‖ ≤ C₀ * (C₁ + C₂ + 2 * (t - r) * C₁ * C₂) * ε := by
  intro X Y
  have ⟨hr, ht⟩ : r ∈ Icc a b ∧ t ∈ Icc a b := ⟨⟨har, hrt.trans htb⟩, ⟨har.trans hrt, htb⟩⟩
  have hC₁ : 0 ≤ C₁ := (norm_nonneg (X a a)).trans (hX a a le_rfl le_rfl hab.le)
  have hC₂ : 0 ≤ C₂ := (norm_nonneg (Y a a)).trans (hY a a le_rfl le_rfl hab.le)
  rw [(adiabatic_ibp_identity hab hr ht hε.ne' hG hK hP hK_off hR_reg hR_comm : X t r - Y t r = _)]
  have hbdy : ‖∑ j, (R j t * X t r - Y t r * R j r)‖ ≤ 2 * C₀ * (C₁ + C₂) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦ (norm_sub_le _ _).trans <|
      add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hX t r har hrt htb)
        (norm_nonneg _))) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        (hY t r har hrt htb) (norm_nonneg _)))).trans ?_)
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_right (hR t ht) hC₁, mul_le_mul_of_nonneg_left (hR r hr) hC₂]
  have hε2 : 0 ≤ ε / 2 := by positivity
  refine (norm_add_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hε2]
  exact (add_le_add (mul_le_mul_of_nonneg_left hbdy hε2) (mul_le_mul_of_nonneg_left
    (norm_adiabatic_ibp_integral_sum_le hab har hrt htb hG hK hR_reg hKR hR' hX hY)
    hε2)).trans_eq (by ring)

/-- **Initial-flatness adiabatic tracking bound.** If `∀ j, R j a = 0`, `‖2⁻¹ • ∑ j, R j t‖ ≤`
`C₀ * (t - a)` and `‖X(t, a) - Y(t, a)‖ ≤ C₀ * C₁ * (1 + 2 * C₂) * (t - a) * ε`. -/
theorem norm_adiabatic_ibp_initial_flat_le {t ε C₀ C₁ C₂ : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    (hε : 0 < ε) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hK_off : ∀ s ∈ Icc a b, IsOffDiagonal (fun j ↦ P j s) (K s))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hR_comm : ∀ s ∈ Icc a b, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s))
    (hKR : ∀ s ∈ Icc a b, ∑ j, ‖K s * R j s‖ ≤ 2 * C₀)
    (hR' : ∀ s ∈ Icc a b, ∑ j, ‖derivWithin (R j) (Icc a b) s‖ ≤ 2 * C₀) (hRa : ∀ j, R j a = 0)
    (hX : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w)) u v‖ ≤ C₁)
    (hY : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w + K w)) u v‖ ≤ C₂) :
    let X := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u))
    let Y := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u + K u))
    ‖(2 : ℝ)⁻¹ • ∑ j, R j t‖ ≤ C₀ * (t - a) ∧
      ‖X t a - Y t a‖ ≤ C₀ * C₁ * (1 + 2 * C₂) * (t - a) * ε := by
  intro X Y
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hC₀ : 0 ≤ C₀ := nonneg_of_sum_norm_le_two_mul (hR' a ha)
  have hR_half : ‖(2 : ℝ)⁻¹ • ∑ j, R j t‖ ≤ C₀ * (t - a) := by
    have hmvt := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ HasDerivWithinAt.fun_sum fun j _ ↦
        ((hR_reg j).differentiableOn one_ne_zero s hs).hasDerivWithinAt)
      (fun s hs ↦ (norm_sum_le _ _).trans (hR' s hs)) ha ht
    simp only [hRa, Finset.sum_const_zero, sub_zero] at hmvt
    rw [Real.norm_of_nonneg (sub_nonneg.2 ht.1)] at hmvt; rw [norm_smul, norm_inv, Real.norm_ofNat]
    linarith
  refine ⟨hR_half, ?_⟩
  rw [(adiabatic_ibp_identity hab ha ht hε.ne' hG hK hP hK_off hR_reg hR_comm : X t a - Y t a = _)]
  have hbdy : ‖(ε / 2) • ∑ j, (R j t * X t a - Y t a * R j a)‖ ≤ ε * ((C₀ * (t - a)) * C₁) := by
    rw [show (ε / 2) • ∑ j, (R j t * X t a - Y t a * R j a) =
        ε • (((2 : ℝ)⁻¹ • ∑ j, R j t) * X t a) by
      simp_rw [hRa, mul_zero, sub_zero, ← Finset.sum_mul, smul_mul_assoc, smul_smul,
        show ε * (2 : ℝ)⁻¹ = ε / 2 by ring], norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans <| mul_le_mul hR_half
      (hX t a le_rfl ht.1 ht.2) (norm_nonneg _) (mul_nonneg hC₀ (sub_nonneg.mpr ht.1))) hε.le
  refine (norm_add_le _ _).trans ((add_le_add hbdy ?_).trans (le_of_eq (by ring :
    ε * ((C₀ * (t - a)) * C₁) + (ε / 2) * (4 * C₀ * C₁ * C₂ * (t - a)) = _)))
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (norm_adiabatic_ibp_integral_sum_le hab le_rfl ht.1 ht.2 hG hK hR_reg hKR hR' hX hY)
    (by positivity)

/-- **Single-propagator norm bootstrap (`X` to `Y`).** If `‖X(u, v)‖ ≤ C₁` for `a ≤ v ≤ u ≤ b` and
`ε * C₀ * (1 + 2 * (b - a) * C₁) ≤ 1 / 2`, then `‖Y(t, r)‖ ≤ 2 * C₁ * (1 + ε * C₀) ≤ 3 * C₁`. -/
theorem norm_adiabatic_bootstrap_right {r t ε C₀ C₁ : ℝ} (hab : a < b) (har : a ≤ r) (hrt : r ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hK_off : ∀ s ∈ Icc a b, IsOffDiagonal (fun j ↦ P j s) (K s))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hR_comm : ∀ s ∈ Icc a b, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s))
    (hR : ∀ s ∈ Icc a b, ∑ j, ‖R j s‖ ≤ 2 * C₀) (hKR : ∀ s ∈ Icc a b, ∑ j, ‖K s * R j s‖ ≤ 2 * C₀)
    (hR' : ∀ s ∈ Icc a b, ∑ j, ‖derivWithin (R j) (Icc a b) s‖ ≤ 2 * C₀)
    (hX : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w)) u v‖ ≤ C₁)
    (hsmall : ε * C₀ * (1 + 2 * (b - a) * C₁) ≤ 1 / 2) :
    let Y := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u + K u))
    ‖Y t r‖ ≤ 2 * C₁ * (1 + ε * C₀) ∧ ‖Y t r‖ ≤ 3 * C₁ := by
  intro Y
  exact norm_triangle_bootstrap hab hε
    (nonneg_of_sum_norm_le_two_mul (hR a (left_mem_Icc.mpr hab.le))) hsmall
    (continuous_linearPropagator (continuous_extendIcc_of_continuousOn hab.le
      ((hG.const_smul ε⁻¹).add hK))) hX (fun u v h1 h2 h3 _ hM ↦ norm_adiabatic_ibp_le hab
      h1 h2 h3 hε hG hK hP hK_off hR_reg hR_comm hR hKR hR' hX hM) har hrt htb

/-- **Symmetric single-propagator norm bootstrap (`Y` to `X`).** If `‖Y(u, v)‖ ≤ C₂` for
`a ≤ v ≤ u ≤ b` and `ε * C₀ * (1 + 2 * (b - a) * C₂) ≤ 1 / 2`, then
`‖X(t, r)‖ ≤ 2 * C₂ * (1 + ε * C₀) ≤ 3 * C₂`. -/
theorem norm_adiabatic_bootstrap_left {r t ε C₀ C₂ : ℝ} (hab : a < b) (har : a ≤ r) (hrt : r ≤ t)
    (htb : t ≤ b) (hε : 0 < ε) (hG : ContinuousOn G (Icc a b)) (hK : ContinuousOn K (Icc a b))
    (hP : ∀ s ∈ Icc a b, IsProjectionPartition (fun j ↦ P j s))
    (hK_off : ∀ s ∈ Icc a b, IsOffDiagonal (fun j ↦ P j s) (K s))
    (hR_reg : ∀ j, ContDiffOn ℝ 1 (R j) (Icc a b))
    (hR_comm : ∀ s ∈ Icc a b, ∀ j, G s * R j s - R j s * G s =
      (K s * P j s - P j s * K s) * P j s - P j s * (K s * P j s - P j s * K s))
    (hR : ∀ s ∈ Icc a b, ∑ j, ‖R j s‖ ≤ 2 * C₀) (hKR : ∀ s ∈ Icc a b, ∑ j, ‖K s * R j s‖ ≤ 2 * C₀)
    (hR' : ∀ s ∈ Icc a b, ∑ j, ‖derivWithin (R j) (Icc a b) s‖ ≤ 2 * C₀)
    (hY : ∀ u v, a ≤ v → v ≤ u → u ≤ b →
      ‖linearPropagator (extendIcc a b hab.le (fun w ↦ ε⁻¹ • G w + K w)) u v‖ ≤ C₂)
    (hsmall : ε * C₀ * (1 + 2 * (b - a) * C₂) ≤ 1 / 2) :
    let X := linearPropagator (extendIcc a b hab.le (fun u ↦ ε⁻¹ • G u))
    ‖X t r‖ ≤ 2 * C₂ * (1 + ε * C₀) ∧ ‖X t r‖ ≤ 3 * C₂ := by
  intro X
  refine norm_triangle_bootstrap hab hε
    (nonneg_of_sum_norm_le_two_mul (hR a (left_mem_Icc.mpr hab.le))) hsmall
    (continuous_linearPropagator (continuous_extendIcc_of_continuousOn hab.le
      (hG.const_smul ε⁻¹))) hY (fun u v h1 h2 h3 _ hM ↦ ?_) har hrt htb
  rw [norm_sub_rev]; exact (norm_adiabatic_ibp_le hab h1 h2 h3 hε hG hK hP hK_off hR_reg hR_comm
    hR hKR hR' hM hY).trans_eq (by ring)

end AdiabaticIBP
end ContinuousLinearMap

namespace intervalIntegral
section NonStationaryPhase

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Vector-valued non-stationary phase integration-by-parts identity.** For `a < b`,
`r, t ∈ [a, b]`, `ε ≠ 0` in `ℝ`, and `C^1` maps `w : ℝ → ℂ`, `A : ℝ → E` with `w(s) ≠ 0` on
`[a, b]`, `∫_r^t exp(ε⁻¹ φ(s)) • A(s) ds` (`φ(s) = ∫_a^s w`) expands into `O(ε)` terms. -/
theorem integral_nonstationary_phase_eq {a b r t ε : ℝ} (hab : a < b) (hr : r ∈ Icc a b)
    (ht : t ∈ Icc a b) (hε : ε ≠ 0) {w : ℝ → ℂ} {A : ℝ → E} (hw : ContDiffOn ℝ 1 w (Icc a b))
    (hA : ContDiffOn ℝ 1 A (Icc a b)) (hw_ne : ∀ s ∈ Icc a b, w s ≠ 0) :
    let φ : ℝ → ℂ := fun s ↦ ∫ u in a..s, w u
    ∫ s in r..t, Complex.exp ((ε : ℂ)⁻¹ * φ s) • A s =
      ε • ((Complex.exp ((ε : ℂ)⁻¹ * φ t) / w t) • A t -
          (Complex.exp ((ε : ℂ)⁻¹ * φ r) / w r) • A r) -
        ε • ∫ s in r..t, Complex.exp ((ε : ℂ)⁻¹ * φ s) •
          ((w s)⁻¹ • derivWithin A (Icc a b) s - (derivWithin w (Icc a b) s / w s ^ 2) • A s) := by
  intro φ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  have hφ_eq : ∀ s ∈ Icc a b, φ s = ∫ u in a..s, extendIcc a b hab.le w u := fun s hs ↦
    intervalIntegral.integral_congr fun u hu ↦
      (extendIcc_of_mem hab.le w ((ordConnected_Icc.uIcc_subset ha hs) hu)).symm
  have hdφ : ∀ s ∈ Icc a b, HasDerivWithinAt φ (w s) (Icc a b) s := fun s hs ↦
    (show HasDerivWithinAt (fun u ↦ ∫ τ in a..u, extendIcc a b hab.le w τ) (w s) (Icc a b) s by
      simpa only [extendIcc_of_mem hab.le w hs] using ((continuous_extendIcc_of_continuousOn hab.le
        hw.continuousOn).integral_hasStrictDerivAt a s).hasDerivAt.hasDerivWithinAt).congr
      (fun u hu ↦ hφ_eq u hu) (hφ_eq s hs)
  have hexp_c : ContinuousOn (fun s ↦ Complex.exp ((ε : ℂ)⁻¹ * φ s)) (Icc a b) :=
    Complex.continuous_exp.comp_continuousOn
      (continuousOn_const.mul fun s hs ↦ (hdφ s hs).continuousWithinAt)
  let f₁ : ℝ → E := fun s ↦ Complex.exp ((ε : ℂ)⁻¹ * φ s) • A s
  let f₂ : ℝ → E := fun s ↦ Complex.exp ((ε : ℂ)⁻¹ * φ s) •
    ((w s)⁻¹ • derivWithin A (Icc a b) s - (derivWithin w (Icc a b) s / w s ^ 2) • A s)
  let F : ℝ → E := fun s ↦ ε • ((Complex.exp ((ε : ℂ)⁻¹ * φ s) / w s) • A s)
  have hf₁_c : ContinuousOn f₁ (Icc a b) := hexp_c.smul hA.continuousOn
  have hf₂_c : ContinuousOn f₂ (Icc a b) := hexp_c.smul (((hw.continuousOn.inv₀ hw_ne).smul
    (hA.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).sub
      (((hw.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).div (hw.continuousOn.pow 2)
        fun s hs ↦ pow_ne_zero 2 (hw_ne s hs)).smul hA.continuousOn))
  have hlin : ∀ (c₁ c₂ c₃ : ℂ) (x y : E), c₁ • x + (c₂ • y - c₃ • x) = c₂ • y + (c₁ - c₃) • x :=
    fun c₁ c₂ c₃ x y ↦ by rw [sub_smul]; abel
  have hderiv : ∀ s ∈ Icc a b, HasDerivWithinAt F (f₁ s + ε • f₂ s) (Icc a b) s := fun s hs ↦ by
    have hne : w s ≠ 0 := hw_ne s hs
    have hdF := (((((hdφ s hs).const_mul (ε : ℂ)⁻¹).cexp).mul
      (((hw.differentiableOn one_ne_zero s hs).hasDerivWithinAt).inv hne)).smul
        ((hA.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).const_smul ε
    refine (hdF.congr (fun u _ ↦ by simp only [F, div_eq_mul_inv]; rfl)
      (by simp only [F, div_eq_mul_inv]; rfl)).congr_deriv ?_
    dsimp only [f₁, f₂, Pi.inv_apply]
    rw [← Complex.coe_smul ε, ← Complex.coe_smul ε, smul_add, smul_smul, smul_smul,
      smul_sub, smul_smul, smul_smul, smul_sub, smul_smul, smul_smul, hlin]
    congr 1; congr 1; field_simp; ring
  have hsub := ordConnected_Icc.uIcc_subset hr ht
  have hftc := integral_eq_sub_of_hasDerivWithinAt_Icc hr ht hderiv (hf₁_c.add (hf₂_c.const_smul ε))
  change ∫ s in r..t, f₁ s + (ε • f₂) s = F t - F r at hftc
  rw [integral_add (hf₁_c.mono hsub).intervalIntegrable ((hf₂_c.mono hsub).intervalIntegrable.smul
    ε), Pi.smul_def, integral_smul, show F t - F r = _ from (smul_sub _ _ _).symm] at hftc
  exact eq_sub_of_add_eq hftc

/-- **Quantitative vector-valued non-stationary phase bound.** When `(w s).re = 0` and `Δ ≤ ‖w s‖`
(`0 < Δ`) with `‖A s‖ ≤ M₀`, `‖A'(s)‖ ≤ M₁`, `‖w'(s)‖ ≤ Ω₁` on `[a, b]`, `‖∫_r^t exp(ε⁻¹ φ) • A‖`
is bounded by `ε * (2 M₀ / Δ + (t - r) M₁ / Δ + (t - r) Ω₁ M₀ / Δ²)` (`0 < ε`, `a ≤ r ≤ t ≤ b`). -/
theorem norm_integral_nonstationary_phase_le {a b r t ε Δ M₀ M₁ Ω₁ : ℝ}
    (hab : a < b) (har : a ≤ r) (hrt : r ≤ t) (htb : t ≤ b) (hε : 0 < ε) (hΔ : 0 < Δ)
    {w : ℝ → ℂ} {A : ℝ → E} (hw : ContDiffOn ℝ 1 w (Icc a b)) (hA : ContDiffOn ℝ 1 A (Icc a b))
    (hw_re : ∀ s ∈ Icc a b, (w s).re = 0) (hw_lb : ∀ s ∈ Icc a b, Δ ≤ ‖w s‖)
    (hA₀ : ∀ s ∈ Icc a b, ‖A s‖ ≤ M₀) (hA₁ : ∀ s ∈ Icc a b, ‖derivWithin A (Icc a b) s‖ ≤ M₁)
    (hw₁ : ∀ s ∈ Icc a b, ‖derivWithin w (Icc a b) s‖ ≤ Ω₁) :
    let φ : ℝ → ℂ := fun s ↦ ∫ u in a..s, w u
    ‖∫ s in r..t, Complex.exp ((ε : ℂ)⁻¹ * φ s) • A s‖ ≤
      ε * (2 * M₀ / Δ + (t - r) * M₁ / Δ + (t - r) * Ω₁ * M₀ / Δ ^ 2) := by
  intro φ
  have ha : a ∈ Icc a b := left_mem_Icc.mpr hab.le
  have ⟨hr, ht⟩ : r ∈ Icc a b ∧ t ∈ Icc a b := ⟨⟨har, hrt.trans htb⟩, ⟨har.trans hrt, htb⟩⟩
  have ⟨hM₀, hM₁, hΩ₁⟩ : 0 ≤ M₀ ∧ 0 ≤ M₁ ∧ 0 ≤ Ω₁ := ⟨(norm_nonneg _).trans (hA₀ a ha),
    (norm_nonneg _).trans (hA₁ a ha), (norm_nonneg _).trans (hw₁ a ha)⟩
  have hw_ne : ∀ s ∈ Icc a b, w s ≠ 0 := fun s hs ↦ norm_pos_iff.mp (hΔ.trans_le (hw_lb s hs))
  have hexp_norm : ∀ s ∈ Icc a b, ‖Complex.exp ((ε : ℂ)⁻¹ * φ s)‖ = 1 := fun s hs ↦ by
    have hsub_as := ordConnected_Icc.uIcc_subset ha hs
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm
      ((hw.continuousOn.mono hsub_as).intervalIntegrable (μ := volume))
    change ∫ u in a..s, (w u).re = (φ s).re at hcomm
    rw [Complex.norm_exp, ← Complex.ofReal_inv, Complex.re_ofReal_mul, ← hcomm,
      integral_congr fun u hu ↦ hw_re u (hsub_as hu),
      integral_zero (μ := volume), mul_zero, Real.exp_zero]
  rw [(integral_nonstationary_phase_eq hab hr ht hε.ne' hw hA hw_ne : ∫ s in r..t, _ = _)]
  have hdiv_le : ∀ {s : ℝ} {v : E} {M : ℝ}, s ∈ Icc a b → 0 ≤ M → ‖v‖ ≤ M →
      ‖(w s)⁻¹ • v‖ ≤ M / Δ := fun hs hM hv ↦ by
    rw [norm_smul, norm_inv]; exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr
      (norm_nonneg _))).trans ((inv_mul_eq_div _ _).trans_le
      (div_le_div_of_nonneg_left hM hΔ (hw_lb _ hs)))
  have hbdy_pt (s) (hs : s ∈ Icc a b) : ‖(Complex.exp ((ε : ℂ)⁻¹ * φ s) / w s) • A s‖ ≤ M₀ / Δ := by
    rw [div_eq_mul_inv, ← smul_smul, norm_smul, hexp_norm s hs, one_mul]
    exact hdiv_le hs hM₀ (hA₀ s hs)
  have hbdy := (norm_sub_le ((Complex.exp ((ε : ℂ)⁻¹ * φ t) / w t) • A t)
    ((Complex.exp ((ε : ℂ)⁻¹ * φ r) / w r) • A r)).trans ((add_le_add (hbdy_pt t ht)
      (hbdy_pt r hr)).trans_eq (by ring : M₀ / Δ + M₀ / Δ = 2 * M₀ / Δ))
  have hbd_int : ∀ s ∈ Ι r t,
      ‖Complex.exp ((ε : ℂ)⁻¹ * φ s) • ((w s)⁻¹ • derivWithin A (Icc a b) s -
        (derivWithin w (Icc a b) s / w s ^ 2) • A s)‖ ≤ M₁ / Δ + Ω₁ * M₀ / Δ ^ 2 := fun s hs ↦ by
    rw [Set.uIoc_of_le hrt] at hs
    have hs_mem : s ∈ Icc a b := ⟨har.trans hs.1.le, hs.2.trans htb⟩
    rw [norm_smul, hexp_norm s hs_mem, one_mul]
    refine (norm_sub_le _ _).trans (add_le_add (hdiv_le hs_mem hM₁ (hA₁ s hs_mem)) ?_)
    rw [norm_smul, norm_div, norm_pow]
    exact (mul_le_mul (div_le_div_of_nonneg_right (hw₁ s hs_mem) (sq_nonneg _)) (hA₀ s hs_mem)
      (norm_nonneg _) (div_nonneg hΩ₁ (sq_nonneg _))).trans ((div_mul_eq_mul_div _ _ _).trans_le
        (div_le_div_of_nonneg_left (mul_nonneg hΩ₁ hM₀) (pow_pos hΔ 2)
          (pow_le_pow_left₀ hΔ.le (hw_lb s hs_mem) 2)))
  refine (norm_sub_le _ _).trans ?_; rw [norm_smul, norm_smul, Real.norm_of_nonneg hε.le]
  exact (add_le_add (mul_le_mul_of_nonneg_left hbdy hε.le) (mul_le_mul_of_nonneg_left
    ((norm_integral_le_of_norm_le_const hbd_int).trans_eq
      (by rw [abs_of_nonneg (sub_nonneg.2 hrt)])) hε.le)).trans_eq (by ring)

end NonStationaryPhase
end intervalIntegral

namespace PaperLib.AdiabaticIBP
section
open ContinuousLinearMap

/-- Off-diagonal skew-adjoint rotation generator `K(v_0, v_1) = (v_1, -v_0)` on `ℂ²`. -/
def skewRotFinTwo : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (coordProjFinTwo 0 - coordProjFinTwo 1) * swapFinTwo

/-- Unfolding lemma for `PaperLib.AdiabaticIBP.skewRotFinTwo`. -/
theorem skewRotFinTwo_def :
    skewRotFinTwo = (coordProjFinTwo 0 - coordProjFinTwo 1) * swapFinTwo := by rfl

@[simp, grind =] theorem skewRotFinTwo_apply_zero (v : EuclideanSpace ℂ (Fin 2)) :
    skewRotFinTwo v 0 = v 1 := by simp [skewRotFinTwo_def]

@[simp, grind =] theorem skewRotFinTwo_apply_one (v : EuclideanSpace ℂ (Fin 2)) :
    skewRotFinTwo v 1 = -v 0 := by simp [skewRotFinTwo_def]

end
end PaperLib.AdiabaticIBP

namespace ContinuousLinearMap
section FinTwoWitnesses

open PaperLib.AdiabaticIBP

private lemma linearPropagator_mem_unitary_of_skew {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {p : ℝ → H →L[ℂ] H} (hp : Continuous p)
    (hskew : ∀ s, star (p s) = -p s) (t r : ℝ) :
    linearPropagator p t r ∈ unitary (H →L[ℂ] H) := by
  have hmem := fun u ↦ dysonSeries_mem_unitary hp.neg (fun s ↦ by simp [hskew s]) u
  have hstar : star (dysonSeries (-p) t) = dysonSeriesLeft p t := by
    rw [← mul_one (star (dysonSeries (-p) t)), ← dysonSeries_neg_mul_dysonSeriesLeft hp t,
      ← mul_assoc, Unitary.star_mul_self_of_mem (hmem t), one_mul]
  rw [linearPropagator_def]; exact Submonoid.mul_mem _ (hstar ▸ Unitary.star_mem (hmem t)) (hmem r)

private lemma opNorm_le_one_of_mem_unitary {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {U : H →L[ℂ] H} (hU : U ∈ unitary (H →L[ℂ] H)) :
    ‖U‖ ≤ 1 := opNorm_le_bound _ zero_le_one fun x ↦ by rw [one_mul, norm_map_of_mem_unitary hU x]

private lemma star_coordProjFinTwo (i : Fin 2) : star (coordProjFinTwo i) = coordProjFinTwo i := by
  change adjoint (coordProjFinTwo i) = _
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
  rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  fin_cases i <;> simp [mul_comm]

private lemma star_skewRotFinTwo : star skewRotFinTwo = -skewRotFinTwo := by
  change adjoint skewRotFinTwo = _
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun w ↦ ?_
  rw [adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [skewRotFinTwo_apply_zero, skewRotFinTwo_apply_one, neg_apply, PiLp.neg_apply,
    inner_neg_left, inner_neg_right]; ring

private lemma opNorm_finTwo_le_one (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hsq : ∀ v, ‖T v 0‖ ^ 2 + ‖T v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) : ‖T‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun v ↦ by
    have h : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] using hsq v
    rw [one_mul]; nlinarith [norm_nonneg (T v), norm_nonneg v]

/-- **Two-dimensional off-diagonal tracking witness.** For `P = coordProjFinTwo`,
`G = (-I) • P 0 + I • P 1`, and `K = skewRotFinTwo`, `K` is off-diagonal, `X_ε, Y_ε` are unitary
exponentials, and `‖X_ε(t, r) - Y_ε(t, r)‖ ≤ 4 * ε` (`0 < ε`, `0 ≤ r ≤ t ≤ 1`). -/
theorem adiabatic_ibp_offDiagonal_witness {ε r t : ℝ} (hε : 0 < ε) (hr : 0 ≤ r) (hrt : r ≤ t)
    (ht : t ≤ 1) :
    let P := coordProjFinTwo; let G := (-Complex.I) • P 0 + Complex.I • P 1; let K := skewRotFinTwo
    let X := linearPropagator (fun _ ↦ ε⁻¹ • G); let Y := linearPropagator (fun _ ↦ ε⁻¹ • G + K)
    IsOffDiagonal P K ∧ X t r = NormedSpace.exp ((t - r) • (ε⁻¹ • G)) ∧
      Y t r = NormedSpace.exp ((t - r) • (ε⁻¹ • G + K)) ∧
      X t r ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      Y t r ∈ unitary (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∧
      ‖X t r - Y t r‖ ≤ 4 * ε := by
  intro P G K X Y
  have hK_off : IsOffDiagonal P K :=
    isOffDiagonal_iff.2 fun j ↦ by ext v m; fin_cases j <;> fin_cases m <;> simp [P, K]
  have hG_skew : star G = -G := by simp [G, P, star_coordProjFinTwo, neg_smul]; abel
  have hX_unit := linearPropagator_mem_unitary_of_skew (p := fun _ ↦ ε⁻¹ • G) continuous_const
    fun _ ↦ by simp [star_smul, hG_skew]
  have hY_unit := linearPropagator_mem_unitary_of_skew (p := fun _ ↦ ε⁻¹ • G + K) continuous_const
    fun _ ↦ by rw [star_add, star_smul, star_trivial, hG_skew, smul_neg, star_skewRotFinTwo,
      neg_add]
  refine ⟨hK_off, linearPropagator_const _ t r, linearPropagator_const _ t r,
    hX_unit t r, hY_unit t r, ?_⟩
  let R : Fin 2 → ℝ → _ := fun _ _ ↦ (Complex.I / 2) • swapFinTwo
  have hI2 : ‖Complex.I / 2‖ = (1 / 2 : ℝ) := by norm_num [norm_div, Complex.norm_I]
  have hR_norm : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j, ‖R j s‖ ≤ 2 * (1 / 2 : ℝ) := fun _ _ ↦ by
    dsimp only [R]; rw [Fin.sum_univ_two, norm_smul, hI2]
    linarith [opNorm_finTwo_le_one swapFinTwo (fun v ↦ by simp [add_comm])]
  have hKR_norm : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j, ‖K * R j s‖ ≤ 2 * (1 / 2 : ℝ) := fun _ _ ↦ by
    dsimp only [R]; rw [Fin.sum_univ_two, mul_smul_comm, norm_smul, hI2]
    linarith [opNorm_finTwo_le_one (K * swapFinTwo) (fun v ↦ by simp [K])]
  have hR'_norm : ∀ s ∈ Icc (0 : ℝ) 1, ∑ j, ‖derivWithin (R j) (Icc 0 1) s‖ ≤ 2 * (1 / 2 : ℝ) :=
    fun s hs ↦ by simp [R, (hasDerivWithinAt_const s (Icc (0 : ℝ) 1) _).derivWithin
      (uniqueDiffOn_Icc zero_lt_one s hs)]
  have hext (A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :
      extendIcc 0 1 zero_lt_one.le (fun _ ↦ A) = fun _ ↦ A := funext (extendIcc_apply _ _ _ _)
  have hcomm : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, G * R j s - R j s * G =
      (K * P j - P j * K) * P j - P j * (K * P j - P j * K) := fun _ _ j ↦ by
    ext v m; fin_cases j <;> fin_cases m <;>
      simp only [Fin.isValue, neg_smul, Fin.zero_eta, Fin.mk_one, Algebra.mul_smul_comm,
        Algebra.smul_mul_assoc, sub_apply, smul_apply, mul_apply_eq_comp, add_apply, neg_apply,
        smul_add, smul_neg, map_add, map_neg, map_smul, map_sub, PiLp.sub_apply, PiLp.add_apply,
        PiLp.neg_apply, PiLp.smul_apply, coordProjFinTwo_apply, ↓reduceIte, swapFinTwo_apply_zero,
        swapFinTwo_apply_one, skewRotFinTwo_apply_zero, skewRotFinTwo_apply_one, smul_eq_mul,
        zero_ne_one, one_ne_zero, mul_zero, add_zero, zero_add, neg_zero, sub_zero, sub_self,
        zero_sub, sub_neg_eq_add, G, P, R, K] <;> (ring_nf; rw [Complex.I_sq]; ring)
  have hbound := norm_adiabatic_ibp_le (a := 0) (b := 1) (C₀ := 1 / 2) (C₁ := 1) (C₂ := 1)
    (G := fun _ ↦ G) (K := fun _ ↦ K) (P := fun j _ ↦ P j) (R := R) zero_lt_one hr hrt ht hε
    continuousOn_const continuousOn_const (fun _ _ ↦ isProjectionPartition_coordProjFinTwo.1)
    (fun _ _ ↦ hK_off) (fun _ ↦ contDiffOn_const) hcomm hR_norm hKR_norm hR'_norm
    (fun u v _ _ _ ↦ by rw [hext]; exact opNorm_le_one_of_mem_unitary (hX_unit u v))
    (fun u v _ _ _ ↦ by rw [hext]; exact opNorm_le_one_of_mem_unitary (hY_unit u v))
  dsimp only at hbound; rw [hext, hext] at hbound; change ‖X t r - Y t r‖ ≤ _ at hbound; nlinarith

private lemma linearPropagator_diag_finTwo (c d : ℂ) :
    linearPropagator (fun _ : ℝ ↦ c • coordProjFinTwo 0 + d • coordProjFinTwo 1) 1 0 =
      Complex.exp c • coordProjFinTwo 0 + Complex.exp d • coordProjFinTwo 1 := by
  let P := coordProjFinTwo; have hP := isProjectionPartition_coordProjFinTwo.1
  let U : ℝ → _ := fun t ↦ Complex.exp (c * t) • P 0 + Complex.exp (d * t) • P 1
  have hdz (z : ℂ) (t : ℝ) :
      HasDerivAt (fun s : ℝ ↦ Complex.exp (z * s)) (Complex.exp (z * t) * z) t := by
    simpa using (((hasDerivAt_id t).ofReal_comp).const_mul z).cexp
  have hU_deriv : ∀ t : ℝ, HasDerivAt U ((c • P 0 + d • P 1) * U t) t := fun t ↦ by
    refine (((hdz c t).smul_const (P 0)).add ((hdz d t).smul_const (P 1))).congr_deriv ?_
    dsimp only [U, P]; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm]
    rw [hP.mul_self 0, hP.mul_self 1, hP.mul_eq_zero_of_ne (by decide : (0 : Fin 2) ≠ 1),
      hP.mul_eq_zero_of_ne (by decide : (1 : Fin 2) ≠ 0)]
    simp only [smul_zero, add_zero, zero_add, smul_smul, mul_comm (Complex.exp _) c,
      mul_comm (Complex.exp _) d]
  have heq := eq_linearPropagator_mul (p := fun _ ↦ c • P 0 + d • P 1) continuous_const hU_deriv 1 0
  rw [show U 0 = 1 by dsimp only [U]; rw [Complex.ofReal_zero, mul_zero, mul_zero,
    Complex.exp_zero, one_smul, one_smul, ← Fin.sum_univ_two, hP.sum_eq_one], mul_one] at heq
  dsimp only [U, P] at heq; rw [Complex.ofReal_one, mul_one, mul_one] at heq; exact heq.symm

private lemma opNorm_finTwo_eq_one (T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
    (hsq : ∀ v, ‖T v 0‖ ^ 2 + ‖T v 1‖ ^ 2 ≤ ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2)
    (he0 : ‖T (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0‖ = 1) : ‖T‖ = 1 := by
  refine le_antisymm (opNorm_finTwo_le_one T hsq) ?_
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have he₀ : ‖e₀‖ ^ 2 = 1 := by simp [e₀, EuclideanSpace.single]
  have hTe₀ : 1 ≤ ‖T e₀‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, he0]; linarith [sq_nonneg ‖T e₀ 1‖]
  have hle := T.le_opNorm e₀; rw [show ‖e₀‖ = 1 by nlinarith [norm_nonneg e₀], mul_one] at hle
  nlinarith [norm_nonneg (T e₀)]

/-- **Diagonal-perturbation counterexample (sharpness of `IsOffDiagonal`).** For
`P = coordProjFinTwo`, `G = (-I) • P 0 + I • P 1`, and `Kdiag = (I * π) • P 0`,
`P 0 * Kdiag * P 0 ≠ 0`, and for **every** `0 < ε`, `ε * ‖ε⁻¹ • G‖ = 1` while
`‖X_ε(1, 0) - Y_ε(1, 0)‖ = 2`, refuting `O(ε)` adiabatic tracking without off-diagonality. -/
theorem adiabatic_ibp_diagonal_counterexample_witness {ε : ℝ} (hε : 0 < ε) :
    let P := coordProjFinTwo; let G := (-Complex.I) • P 0 + Complex.I • P 1
    let Kdiag := (Complex.I * Real.pi) • P 0
    let X := linearPropagator (fun _ ↦ ε⁻¹ • G); let Y := linearPropagator (fun _ ↦ ε⁻¹ • G + Kdiag)
    P 0 * Kdiag * P 0 ≠ 0 ∧ ¬ IsOffDiagonal P Kdiag ∧ ε * ‖ε⁻¹ • G‖ = 1 ∧
      X 1 0 = NormedSpace.exp (ε⁻¹ • G) ∧ Y 1 0 = NormedSpace.exp (ε⁻¹ • G + Kdiag) ∧
      ‖X 1 0 - Y 1 0‖ = 2 := by
  intro P G Kdiag X Y
  have hP := isProjectionPartition_coordProjFinTwo.1
  have hdiag_ne : P 0 * Kdiag * P 0 ≠ 0 := by
    dsimp only [Kdiag, P]; rw [mul_smul_comm, smul_mul_assoc, hP.mul_self 0, hP.mul_self 0]
    exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      (coordProjFinTwo_ne_zero 0)
  have hG_norm : ‖G‖ = 1 := opNorm_finTwo_eq_one G
    (fun v ↦ by simp [G, P, Complex.norm_I]) (by simp [G, P, EuclideanSpace.single, Complex.norm_I])
  have hP0_norm : ‖P 0‖ = 1 :=
    opNorm_finTwo_eq_one (P 0) (fun v ↦ by simp [P]) (by simp [P, EuclideanSpace.single])
  have hfast : ε * ‖ε⁻¹ • G‖ = 1 := by simp [norm_smul, abs_of_pos hε, hG_norm, hε.ne']
  refine ⟨hdiag_ne, fun h ↦ hdiag_ne (isOffDiagonal_iff.mp h 0), hfast,
    by simpa only [sub_zero, one_smul] using linearPropagator_const (ε⁻¹ • G) 1 0,
    by simpa only [sub_zero, one_smul] using linearPropagator_const (ε⁻¹ • G + Kdiag) 1 0, ?_⟩
  have hX_gen : ε⁻¹ • G = (-(ε : ℂ)⁻¹ * Complex.I) • P 0 + ((ε : ℂ)⁻¹ * Complex.I) • P 1 := by
    dsimp only [G]; rw [← Complex.coe_smul, smul_add, smul_smul, smul_smul, Complex.ofReal_inv,
      mul_neg, ← neg_mul]
  have hY_gen : ε⁻¹ • G + Kdiag =
      (-(ε : ℂ)⁻¹ * Complex.I + Complex.I * Real.pi) • P 0 + ((ε : ℂ)⁻¹ * Complex.I) • P 1 := by
    dsimp only [Kdiag]; rw [hX_gen, add_right_comm, ← add_smul]
  have hdiff : X 1 0 - Y 1 0 = (2 * Complex.exp (-(ε : ℂ)⁻¹ * Complex.I)) • P 0 := by
    dsimp only [X, Y]; rw [show (fun _ : ℝ ↦ ε⁻¹ • G) = _ from funext fun _ ↦ hX_gen,
      show (fun _ : ℝ ↦ ε⁻¹ • G + Kdiag) = _ from funext fun _ ↦ hY_gen,
      linearPropagator_diag_finTwo, linearPropagator_diag_finTwo, Complex.exp_add,
      mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I, mul_neg_one,
      add_sub_add_right_eq_sub, ← sub_smul]; congr 1; ring
  rw [hdiff, norm_smul, norm_mul, show ‖Complex.exp (-(ε : ℂ)⁻¹ * Complex.I)‖ = 1 by
    simp [Complex.norm_exp, ← Complex.ofReal_inv, neg_mul], hP0_norm]; norm_num

end FinTwoWitnesses
end ContinuousLinearMap
end
