/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SpectralPowers
public import PaperLib.Analysis.UnboundedOperator.SpectralTheorem
public import PaperLib.Analysis.UnboundedOperator.TimeDependentPropagator.Bounded
public import PaperLib.Analysis.UnboundedOperator.WeylSpectrum
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralSeparation

import TauCeti.Analysis.InnerProductSpace.LinearPMap.SpectralGap

/-!
# Ground-State Energy, Spectral Gap, and Reduced Resolvent

Variational and spectral-projection theory for `LinearPMap.groundEnergy`, isolated simple ground
states (`LinearPMap.IsSimpleGroundState`), spectral gaps (`LinearPMap.spectralGap`,
`LinearPMap.HasSpectralGapAt`), and reduced resolvents (`LinearPMap.reducedResolvent`) with
unweighted, `D(A^{1/2})`, `D(A^{1/2}) → D(A^{1/2})`, and `D(A)` bounds.

## Main declarations

* `LinearPMap.spectralPVM_proj_isOpen_eq_zero_iff`, `LinearPMap.nonempty_realSpectrum`,
  `LinearPMap.hasLowerBound_iff_forall_realSpectrum`,
  `LinearPMap.hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero`.
* `LinearPMap.groundEnergy`, `LinearPMap.le_groundEnergy_of_hasLowerBound`,
  `LinearPMap.groundEnergy_mul_norm_sq_le`, `LinearPMap.shiftSub`,
  `LinearPMap.groundEnergy_mul_norm_sq_le_rpow_half`, `LinearPMap.groundEnergy_eq_sInf_rpow_half`,
  `LinearPMap.groundEnergy_eq_sInf_realSpectrum`, `LinearPMap.abs_groundEnergy_addBounded_sub_le`,
  `LinearPMap.groundEnergy_le_of_relative_form`.
* `LinearPMap.IsSimpleGroundState`, `LinearPMap.isSimpleGroundState_iff_proj_singleton`,
  `LinearPMap.spectralGap`, `LinearPMap.HasSpectralGapAt`,
  `LinearPMap.hasSpectralGapAt_iff_realSpectrum_subset`, `LinearPMap.hasSpectralGapAt_iff_rayleigh`,
  `LinearPMap.hasSpectralGapAt_of_le_spectralGap`, `LinearPMap.le_spectralGap_of_hasSpectralGapAt`.
* `LinearPMap.reducedResolvent`, `LinearPMap.isSelfAdjoint_reducedResolvent`,
  `LinearPMap.reducedResolvent_nonneg`, `LinearPMap.reducedResolvent_comp_proj_singleton`,
  `LinearPMap.proj_singleton_comp_reducedResolvent`, `LinearPMap.norm_reducedResolvent_le`,
  `LinearPMap.norm_rpow_half_reducedResolvent_le`,
  `LinearPMap.reducedResolvent_sub_smul_of_support`, `LinearPMap.apply_reducedResolvent_sub_smul`,
  `LinearPMap.reducedResolvent_apply_sub_smul`,
  `LinearPMap.rpow_half_reducedResolvent_mem_rpow_half_domain`,
  `LinearPMap.reducedResolvent_mem_rpow_half_domain`,
  `LinearPMap.reducedResolvent_rpow_half_mem_rpow_half_domain`,
  `LinearPMap.norm_apply_reducedResolvent_le_of_op_bound`.
-/

public section
noncomputable section

open Complex MeasureTheory Filter Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal

namespace LinearPMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section GroundEnergy

private lemma neg_I_im_ne_zero : (-Complex.I).im ≠ 0 := by simp

private lemma clm_inner_symm {B : H →L[ℂ] H} (hB : IsSelfAdjoint B) (x y : H) :
    ⟪B x, y⟫_ℂ = ⟪x, B y⟫_ℂ := hB.isSymmetric x y

omit [CompleteSpace H] in
private lemma re_inner_smul_self (c : ℝ) (x : H) : (⟪x, (c : ℂ) • x⟫_ℂ).re = c * ‖x‖ ^ 2 := by
  rw [inner_smul_right, Complex.re_ofReal_mul, ← RCLike.re_to_complex,
    ← InnerProductSpace.norm_sq_eq_re_inner]

private lemma ae_of_proj_compl_eq_zero (P : ProjValMeasure ℝ H) {S : Set ℝ}
    (hS : MeasurableSet S) (h0 : P.proj Sᶜ hS.compl = 0) : ∀ᶠ r in P.ae, r ∈ S := by
  have h := (P.proj_eq_zero_iff_compl_mem_ae Sᶜ hS.compl).mp h0; rwa [compl_compl] at h

private lemma integrable_id_diag {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (u : T.domain) :
    Integrable (fun r : ℝ ↦ r) ((T.spectralPVM hT).diag (u : H)) :=
  ((integrable_const (1 : ℝ)).add ((mem_domain_iff_integrable_sq hT (u : H)).mp u.2)).mono'
    measurable_id.aestronglyMeasurable (Eventually.of_forall fun r ↦ by
      rw [Real.norm_eq_abs, Pi.add_apply]; nlinarith [sq_nonneg (|r| - 1), sq_abs r])

/-- Diagonal spectral measure of `P.proj B hB x` equals `(P.diag x).restrict B`. -/
theorem pvm_diag_proj_restrict (P : ProjValMeasure ℝ H) {B : Set ℝ} (hB : MeasurableSet B)
    (x : H) : P.diag (P.proj B hB x) = (P.diag x).restrict B :=
  Measure.ext fun C hC ↦ by
    rw [← P.enorm_sq_proj_apply C hC, ← mul_apply_eq_comp, P.proj_inter C B hC hB,
      P.enorm_sq_proj_apply, Measure.restrict_apply hC]

/-- Bounded spectral cutoffs `(T.spectralPVM hT).proj B hB x` (`B ⊆ [-N, N]`) lie in `T.domain`.
-/
theorem proj_mem_domain_of_subset_Icc {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {B : Set ℝ}
    (hB : MeasurableSet B) {N : ℝ} (hBN : B ⊆ Set.Icc (-N) N) (x : H) :
    (T.spectralPVM hT).proj B hB x ∈ T.domain := by
  set P := T.spectralPVM hT
  rw [show P.proj B hB x = P.proj (Set.Icc (-N) N) measurableSet_Icc (P.proj B hB x) by
    rw [← mul_apply_eq_comp, P.proj_mul_eq_right_of_subset hBN hB measurableSet_Icc]]
  exact spectralProj_Icc_mem_domain hT N _

/-- For open `U ⊆ ℝ`, `(T.spectralPVM hT).proj U _ = 0` iff `Disjoint U T.realSpectrum`. -/
theorem spectralPVM_proj_isOpen_eq_zero_iff {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {U : Set ℝ}
    (hU : IsOpen U) :
    (T.spectralPVM hT).proj U hU.measurableSet = 0 ↔ Disjoint U T.realSpectrum := by
  rw [spectralPVM_eq_realSpectralPVM hT,
    show T.realSpectrum = Complex.ofReal ⁻¹' T.spectrum from Set.ext fun _ ↦ mem_realSpectrum_iff]
  exact ⟨fun h0 ↦ Set.disjoint_left.mpr fun r hrU hrS ↦
      realSpectralPVM_proj_ne_zero_of_isOpen hT hU ⟨r, hrU, hrS⟩ h0,
    realSpectralPVM_proj_eq_zero_of_disjoint_spectrum hT hU.measurableSet⟩

/-- On a nontrivial Hilbert space, `T.realSpectrum` is nonempty for self-adjoint `T`. -/
theorem nonempty_realSpectrum [Nontrivial H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) :
    T.realSpectrum.Nonempty := by
  by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
  have h0 := (spectralPVM_proj_isOpen_eq_zero_iff hT isOpen_univ).mpr (by simp [hemp])
  rw [(T.spectralPVM hT).proj_univ] at h0
  obtain ⟨x, hx⟩ := exists_ne (0 : H); exact hx (by simpa using DFunLike.congr_fun h0 x)

/-- Real-spectrum characterization of lower bounds for self-adjoint operators. -/
theorem hasLowerBound_iff_forall_realSpectrum {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (c : ℝ) :
    T.HasLowerBound c ↔ ∀ r ∈ T.realSpectrum, c ≤ r := by
  refine ⟨fun hc r hr ↦
    hT.hasLowerBound_imp_bddBelow_realSpectrum hc r (mem_realSpectrum_iff.mp hr), fun h u ↦ ?_⟩
  have h0 : (T.spectralPVM hT).proj (Set.Ici c)ᶜ measurableSet_Ici.compl = 0 := by
    rw [(T.spectralPVM hT).proj_congr Set.compl_Ici measurableSet_Ici.compl measurableSet_Iio]
    exact (spectralPVM_proj_isOpen_eq_zero_iff hT isOpen_Iio).mpr
      (Set.disjoint_left.mpr fun r hlt hr ↦ (not_lt.mpr (h r hr)) hlt)
  rw [inner_self_apply_eq_integral hT, RCLike.re_to_complex, integral_complex_ofReal,
    Complex.ofReal_re]
  simpa [integral_const, smul_eq_mul, (T.spectralPVM hT).diag_real_univ, mul_comm] using
    integral_mono_ae (integrable_const c) (integrable_id_diag hT u)
      ((T.spectralPVM hT).ae_diag_of_ae (u : H)
        (ae_of_proj_compl_eq_zero (T.spectralPVM hT) measurableSet_Ici h0))

/-- Spectral-projection characterization of lower bounds for self-adjoint operators. -/
theorem hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (c : ℝ) :
    T.HasLowerBound c ↔ (T.spectralPVM hT).proj (Set.Iio c) measurableSet_Iio = 0 := by
  rw [hasLowerBound_iff_forall_realSpectrum hT c, spectralPVM_proj_isOpen_eq_zero_iff hT isOpen_Iio]
  exact ⟨fun h ↦ Set.disjoint_left.mpr fun r hlt hr ↦ (not_lt.mpr (h r hr)) hlt,
    fun hd r hr ↦ not_lt.mp fun hlt ↦ Set.disjoint_left.mp hd hlt hr⟩

/-- The **ground-state energy** of `T : H →ₗ.[ℂ] H`: Rayleigh–Ritz infimum over unit vectors. -/
def groundEnergy (T : H →ₗ.[ℂ] H) : ℝ :=
  sInf {r : ℝ | ∃ u : T.domain, ‖(u : H)‖ = 1 ∧ (⟪(u : H), T u⟫_ℂ).re = r}

omit [CompleteSpace H] in
theorem groundEnergy_def (T : H →ₗ.[ℂ] H) : T.groundEnergy =
    sInf {r : ℝ | ∃ u : T.domain, ‖(u : H)‖ = 1 ∧ (⟪(u : H), T u⟫_ℂ).re = r} := (rfl)

omit [CompleteSpace H] in
private lemma bddBelow_rayleighSet {T : H →ₗ.[ℂ] H} {c : ℝ} (hc : T.HasLowerBound c) :
    BddBelow {r : ℝ | ∃ u : T.domain, ‖(u : H)‖ = 1 ∧ (⟪(u : H), T u⟫_ℂ).re = r} :=
  ⟨c, by rintro r ⟨u, hu1, rfl⟩; simpa [hu1] using hc u⟩

private lemma exists_norm_eq_one_mem_domain [Nontrivial H] {T : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) : ∃ u : T.domain, ‖(u : H)‖ = 1 := by
  have hex : ∃ v : T.domain, (v : H) ≠ 0 := by
    by_contra! hall
    have hcl := closure_minimal (fun x hx ↦ Set.mem_singleton_iff.mpr (hall ⟨x, hx⟩))
      isClosed_singleton
    rw [hT.dense_domain.closure_eq] at hcl
    obtain ⟨x, hx⟩ := exists_ne (0 : H); exact hx (Set.mem_singleton_iff.mp (hcl (Set.mem_univ x)))
  obtain ⟨v, hv⟩ := hex; refine ⟨((‖(v : H)‖⁻¹ : ℝ) : ℂ) • v, ?_⟩
  rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

/-- Every lower bound `c` of a self-adjoint operator satisfies `c ≤ T.groundEnergy`. -/
theorem le_groundEnergy_of_hasLowerBound [Nontrivial H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℝ} (hc : T.HasLowerBound c) : c ≤ T.groundEnergy := by
  obtain ⟨u, hu1⟩ := exists_norm_eq_one_mem_domain hT
  exact le_csInf ⟨_, u, hu1, rfl⟩ (by rintro r ⟨v, hv1, rfl⟩; simpa [hv1] using hc v)

omit [CompleteSpace H] in
/-- **Operator-domain variational inequality:** `T.groundEnergy * ‖u‖ ^ 2 ≤ (⟪u, T u⟫_ℂ).re`. -/
theorem groundEnergy_mul_norm_sq_le {T : H →ₗ.[ℂ] H} {c : ℝ} (hc : T.HasLowerBound c)
    (u : T.domain) : T.groundEnergy * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), T u⟫_ℂ).re := by
  by_cases hu0 : (u : H) = 0
  · rw [show u = 0 from Subtype.ext hu0]; simp
  · have hn : ‖(u : H)‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
    set v : T.domain := ((‖(u : H)‖⁻¹ : ℝ) : ℂ) • u
    have hv1 : ‖(v : H)‖ = 1 := by
      rw [Submodule.coe_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    have hle := csInf_le (bddBelow_rayleighSet hc) ⟨v, hv1, rfl⟩
    have hi : ⟪(v : H), T v⟫_ℂ = (((‖(u : H)‖⁻¹ : ℝ) ^ 2 : ℝ) : ℂ) * ⟪(u : H), T u⟫_ℂ := by
      simp only [v, map_smul, Submodule.coe_smul, inner_smul_left, inner_smul_right,
        Complex.conj_ofReal, Complex.ofReal_pow]; ring
    rwa [show (⟪(v : H), T v⟫_ℂ).re = (⟪(u : H), T u⟫_ℂ).re / ‖(u : H)‖ ^ 2 by
      rw [hi, Complex.re_ofReal_mul, inv_pow, div_eq_inv_mul],
      le_div_iff₀ (sq_pos_of_ne_zero hn)] at hle

/-- Real scalar shift `T - c I := T.addBounded ((-c : ℝ) • 1)`. -/
abbrev shiftSub (T : H →ₗ.[ℂ] H) (c : ℝ) : H →ₗ.[ℂ] H := T.addBounded ((-c : ℝ) • (1 : H →L[ℂ] H))

omit [CompleteSpace H] in
private lemma re_inner_shiftSub_apply (T : H →ₗ.[ℂ] H) (c : ℝ) (u : (T.shiftSub c).domain) :
    (⟪(u : H), T.shiftSub c u⟫_ℂ).re =
      (⟪(u : H), T ⟨(u : H), (addBounded_domain T _) ▸ u.2⟩⟫_ℂ).re - c * ‖(u : H)‖ ^ 2 := by
  have h1 : ((-c : ℝ) • (1 : H →L[ℂ] H)) (u : H) = -((c : ℂ) • (u : H)) := by
    rw [_root_.smul_apply, one_apply_eq_self, ← Complex.coe_smul, Complex.ofReal_neg, neg_smul]
  rw [addBounded_apply, h1, inner_add_right, inner_neg_right, Complex.add_re, Complex.neg_re,
    re_inner_smul_self]; ring

/-- Shifting a self-adjoint operator by a real scalar preserves self-adjointness. -/
theorem isSelfAdjoint_shiftSub {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (c : ℝ) :
    IsSelfAdjoint (T.shiftSub c) := isSelfAdjoint_addBounded hT <| by
  change star ((-c : ℝ) • (1 : H →L[ℂ] H)) = _; rw [← Complex.coe_smul, star_smul]; simp

omit [CompleteSpace H] in
/-- If `T` has lower bound `c`, then `T.shiftSub c` is nonnegative. -/
theorem isNonnegative_shiftSub {T : H →ₗ.[ℂ] H} {c : ℝ} (hc : T.HasLowerBound c) :
    (T.shiftSub c).IsNonnegative := by
  rw [isNonnegative_iff]; intro u; rw [RCLike.re_to_complex, re_inner_shiftSub_apply]
  have hcu := hc ⟨(u : H), (addBounded_domain T _) ▸ u.2⟩; dsimp at hcu; linarith

/-- **Form-domain variational inequality** on `D((T - c)^{1/2})`. -/
theorem groundEnergy_mul_norm_sq_le_rpow_half {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {c : ℝ}
    (hc : T.HasLowerBound c)
    (u : ((T.shiftSub c).rpow (isSelfAdjoint_shiftSub hT c) (isNonnegative_shiftSub hc)
      (1 / 2)).domain) :
    T.groundEnergy * ‖(u : H)‖ ^ 2 ≤ ‖(T.shiftSub c).rpow (isSelfAdjoint_shiftSub hT c)
      (isNonnegative_shiftSub hc) (1 / 2) u‖ ^ 2 + c * ‖(u : H)‖ ^ 2 := by
  let hTc := isSelfAdjoint_shiftSub hT c; let P := (T.shiftSub c).spectralPVM hTc
  have hlb : (T.shiftSub c).HasLowerBound (T.groundEnergy - c) := fun v ↦ by
    rw [RCLike.re_to_complex, re_inner_shiftSub_apply]
    linarith [groundEnergy_mul_norm_sq_le hc ⟨(v : H), (addBounded_domain T _) ▸ v.2⟩]
  have h0 : P.proj (Set.Ici (T.groundEnergy - c))ᶜ measurableSet_Ici.compl = 0 := by
    rw [P.proj_congr Set.compl_Ici _ measurableSet_Iio]
    exact (hasLowerBound_iff_spectralPVM_proj_Iio_eq_zero hTc _).mp hlb
  rw [norm_sq_rpow_apply]
  have hle := integral_mono_ae (integrable_const (T.groundEnergy - c))
    ((mem_rpow_domain_iff hTc (isNonnegative_shiftSub hc) (1 / 2) (u : H)).mp u.2)
    ((P.ae_diag_of_ae (u : H) (ae_of_proj_compl_eq_zero P measurableSet_Ici h0)).mono
      fun r (hr : T.groundEnergy - c ≤ r) ↦ by
        dsimp only; rw [← Real.rpow_natCast (max r 0 ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (le_max_right r 0), show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num,
          Real.rpow_one]; exact hr.trans (le_max_left r 0))
  rw [integral_const, smul_eq_mul, P.diag_real_univ] at hle; linarith

/-- **Form-domain Rayleigh–Ritz identity** for `T.groundEnergy` on `D((T - c)^{1/2})`. -/
theorem groundEnergy_eq_sInf_rpow_half [Nontrivial H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℝ} (hc : T.HasLowerBound c) :
    let Tc := T.shiftSub c; let hTc := isSelfAdjoint_shiftSub hT c
    let hTc_nn := isNonnegative_shiftSub hc
    T.groundEnergy = sInf {r : ℝ | ∃ u : (Tc.rpow hTc hTc_nn (1 / 2)).domain,
      ‖(u : H)‖ = 1 ∧ ‖Tc.rpow hTc hTc_nn (1 / 2) u‖ ^ 2 + c = r} := by
  intro Tc hTc hTc_nn
  set S_op := {r : ℝ | ∃ u : T.domain, ‖(u : H)‖ = 1 ∧ (⟪(u : H), T u⟫_ℂ).re = r}
  set S_form := {r : ℝ | ∃ u : (Tc.rpow hTc hTc_nn (1 / 2)).domain,
    ‖(u : H)‖ = 1 ∧ ‖Tc.rpow hTc hTc_nn (1 / 2) u‖ ^ 2 + c = r}
  have hsub : S_op ⊆ S_form := by
    rintro r ⟨u, hu1, rfl⟩
    have huTc : (u : H) ∈ Tc.domain := (addBounded_domain T _).symm ▸ u.2
    have hdom1 : (u : H) ∈ (Tc.rpow hTc hTc_nn 1).domain := (rpow_one hTc hTc_nn) ▸ huTc
    have hdh :=
      rpow_domain_le_of_le hTc hTc_nn (p := 1) (q := 1 / 2) (by norm_num) (by norm_num) hdom1
    refine ⟨⟨(u : H), hdh⟩, hu1, ?_⟩
    have hsq : ‖Tc.rpow hTc hTc_nn (1 / 2) ⟨(u : H), hdh⟩‖ ^ 2 =
        (⟪(u : H), Tc.rpow hTc hTc_nn 1 ⟨(u : H), hdom1⟩⟫_ℂ).re := by
      simpa using norm_sq_rpow_half_eq_re_inner hTc hTc_nn zero_lt_one ⟨(u : H), hdom1⟩
    have hval := (LinearPMap.ext_iff.mp (rpow_one hTc hTc_nn)).2 (hf := hdom1) (hg := huTc)
    have hre := re_inner_shiftSub_apply T c ⟨(u : H), huTc⟩
    rw [hsq, hval]; dsimp only [Tc] at hre ⊢
    rw [hre, congrArg T (Subtype.ext rfl : ⟨(u : H), _⟩ = u), hu1]; ring
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq_one_mem_domain hT
  have hlb_form : ∀ r ∈ S_form, T.groundEnergy ≤ r := by
    rintro r ⟨u, hu1, rfl⟩; simpa [hu1] using groundEnergy_mul_norm_sq_le_rpow_half hT hc u
  exact le_antisymm (le_csInf (Set.Nonempty.mono hsub ⟨_, u₀, hu₀, rfl⟩) hlb_form)
    (csInf_le_csInf ⟨T.groundEnergy, hlb_form⟩ ⟨_, u₀, hu₀, rfl⟩ hsub)

/-- **Spectral characterization of `groundEnergy`:** `T.groundEnergy = sInf T.realSpectrum`. -/
theorem groundEnergy_eq_sInf_realSpectrum [Nontrivial H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℝ} (hc : T.HasLowerBound c) : T.groundEnergy = sInf T.realSpectrum := by
  have hbdd : BddBelow T.realSpectrum :=
    ⟨c, fun r hr ↦ (hasLowerBound_iff_forall_realSpectrum hT c).mp hc r hr⟩
  exact le_antisymm (le_csInf (nonempty_realSpectrum hT) fun r hr ↦
      (hasLowerBound_iff_forall_realSpectrum hT _).mp (groundEnergy_mul_norm_sq_le hc) r hr)
    (le_groundEnergy_of_hasLowerBound hT
      ((hasLowerBound_iff_forall_realSpectrum hT _).mpr fun _ hr ↦ csInf_le hbdd hr))

/-- **Bounded perturbation Lipschitz bound** on `groundEnergy`. -/
theorem abs_groundEnergy_addBounded_sub_le [Nontrivial H] {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c : ℝ} (hc : T.HasLowerBound c) {V : H →L[ℂ] H} (hV : IsSelfAdjoint V) :
    |(T.addBounded V).groundEnergy - T.groundEnergy| ≤ ‖V‖ := by
  have hV_bd (W : H →L[ℂ] H) (x : H) : -‖W‖ * ‖x‖ ^ 2 ≤ (⟪x, W x⟫_ℂ).re := by
    have h1 : |(⟪x, W x⟫_ℂ).re| ≤ ‖W‖ * ‖x‖ ^ 2 := (Complex.abs_re_le_norm _).trans <|
      (norm_inner_le_norm _ _).trans <| (mul_le_mul_of_nonneg_left (W.le_opNorm x)
        (norm_nonneg x)).trans_eq (by ring)
    linarith [(abs_le.mp h1).1]
  have hTV_lb : (T.addBounded V).HasLowerBound (T.groundEnergy - ‖V‖) := fun u ↦ by
    rw [addBounded_apply, inner_add_right, RCLike.re_to_complex, Complex.add_re]
    linarith [groundEnergy_mul_norm_sq_le hc ⟨(u : H), (addBounded_domain T V) ▸ u.2⟩, hV_bd V u]
  have h1 := le_groundEnergy_of_hasLowerBound (isSelfAdjoint_addBounded hT hV) hTV_lb
  have hT_lb2 : T.HasLowerBound ((T.addBounded V).groundEnergy - ‖V‖) := fun u ↦ by
    have hu := groundEnergy_mul_norm_sq_le hTV_lb ⟨(u : H), (addBounded_domain T V).symm ▸ u.2⟩
    rw [addBounded_apply, inner_add_right, Complex.add_re] at hu; dsimp only at hu
    rw [congrArg T (Subtype.ext rfl : ⟨(u : H), _⟩ = u)] at hu; have hnb := hV_bd (-V) (u : H)
    simp only [_root_.neg_apply, inner_neg_right, Complex.neg_re, norm_neg] at hnb
    rw [RCLike.re_to_complex]; linarith
  exact abs_sub_le_iff.mpr ⟨by linarith [le_groundEnergy_of_hasLowerBound hT hT_lb2], by linarith⟩

/-- **Relative-form perturbation upper bound on `groundEnergy`.** -/
theorem groundEnergy_le_of_relative_form [Nontrivial H] {T₁ T₂ A : H →ₗ.[ℂ] H}
    (hT₁ : IsSelfAdjoint T₁) {c₀ : ℝ} (hc₀ : T₁.HasLowerBound c₀)
    (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom₁ : T₁.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain) {c₁ C₁ δ : ℝ} (hc₁ : 0 < c₁)
    (hδ : 0 ≤ δ) (hcoer₁ : ∀ u : T₁.domain,
      c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
        (⟪(u : H), T₁ u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    {q₂ : (A.rpow hA hA_nn (1 / 2)).domain → ℝ}
    (hq₂_lb : ∀ v : (A.rpow hA hA_nn (1 / 2)).domain, ‖(v : H)‖ = 1 → T₂.groundEnergy ≤ q₂ v)
    (hdiff : ∀ u : T₁.domain, q₂ ⟨(u : H), hdom₁ u.2⟩ ≤
        (⟪(u : H), T₁ u⟫_ℂ).re + δ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2) :
    T₂.groundEnergy ≤ T₁.groundEnergy + (δ / c₁) * max (T₁.groundEnergy + C₁) 0 := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_; set η : ℝ := ε / (2 * (1 + δ / c₁))
  obtain ⟨u₀, hu₀⟩ := exists_norm_eq_one_mem_domain hT₁
  obtain ⟨r, ⟨u, hu1, rfl⟩, hlt⟩ := (csInf_lt_iff (bddBelow_rayleighSet hc₀)
    ⟨_, u₀, hu₀, rfl⟩).mp (lt_add_of_pos_right T₁.groundEnergy (div_pos hε (by positivity) : 0 < η))
  have hA_sq : ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom₁ u.2⟩‖ ^ 2 ≤
      c₁⁻¹ * (max (T₁.groundEnergy + C₁) 0 + η) := (le_inv_mul_iff₀ hc₁).mpr <| by
    have := hcoer₁ u; rw [hu1, one_pow, mul_one] at this
    linarith [le_max_left (T₁.groundEnergy + C₁) 0]
  have hstep := (hq₂_lb ⟨(u : H), hdom₁ u.2⟩ hu1).trans <| (hdiff u).trans <|
    (add_le_add hlt.le (mul_le_mul_of_nonneg_left hA_sq hδ)).trans_eq
      (show T₁.groundEnergy + η + δ * (c₁⁻¹ * (max (T₁.groundEnergy + C₁) 0 + η)) =
        T₁.groundEnergy + (δ / c₁) * max (T₁.groundEnergy + C₁) 0 + (1 + δ / c₁) * η by ring)
  have hη_eq : (1 + δ / c₁) * η = ε / 2 := by
    simp only [η]; field_simp [show (1 : ℝ) + δ / c₁ ≠ 0 by positivity]
  linarith

end GroundEnergy

section ReducedResolvent

/-- Spectral-integral representation of `‖T u - e₀ • u‖ ^ 2` for self-adjoint `T`. -/
theorem norm_sub_smul_sq_eq_integral {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ : ℝ)
    (u : T.domain) : ‖T u - (e₀ : ℂ) • (u : H)‖ ^ 2 =
      ∫ r : ℝ, (r - e₀) ^ 2 ∂((T.spectralPVM hT).diag (u : H)) := by
  set P := T.spectralPVM hT; have hint2 := (mem_domain_iff_integrable_sq hT (u : H)).mp u.2
  have hnorm : ‖T u - (e₀ : ℂ) • (u : H)‖ ^ 2 =
      ‖T u‖ ^ 2 - 2 * e₀ * (⟪(u : H), T u⟫_ℂ).re + e₀ ^ 2 * ‖(u : H)‖ ^ 2 := by
    rw [norm_sub_rev, @norm_sub_sq ℂ, hT.isFormalAdjoint.re_inner_smul_self_apply (e₀ : ℂ) u,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, RCLike.re_to_complex,
      Complex.ofReal_re, RCLike.re_to_complex]; ring
  rw [hnorm, norm_sq_apply_eq_integral hT u, inner_self_apply_eq_integral hT u,
    integral_complex_ofReal, Complex.ofReal_re, ← integral_const_mul,
    ← integral_sub hint2 ((integrable_id_diag hT u).const_mul (2 * e₀)),
    show e₀ ^ 2 * ‖(u : H)‖ ^ 2 = ∫ _ : ℝ, e₀ ^ 2 ∂(P.diag (u : H)) by
      rw [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm],
    ← integral_add (f := fun r ↦ r ^ 2 - 2 * e₀ * r) (g := fun _ ↦ e₀ ^ 2)
      (hint2.sub ((integrable_id_diag hT u).const_mul (2 * e₀))) (integrable_const _)]
  exact integral_congr_ae (Eventually.of_forall fun r ↦ by dsimp only; ring)

/-- `(T.spectralPVM hT).proj {e₀} _ x = x` iff `x ∈ T.domain` and `T x = e₀ • x`. -/
theorem spectralPVM_proj_singleton_eq_self_iff {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ : ℝ)
    (x : H) : (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) x = x ↔
      ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = (e₀ : ℂ) • x := by
  set P := T.spectralPVM hT; have hm0 := measurableSet_singleton e₀; constructor
  · intro hPx
    have hx : x ∈ T.domain := hPx ▸ proj_mem_domain_of_subset_Icc hT hm0 (N := |e₀|)
      (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; exact ⟨neg_abs_le e₀, le_abs_self e₀⟩) x
    refine ⟨hx, sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp ?_⟩
    rw [norm_sub_smul_sq_eq_integral hT e₀ ⟨x, hx⟩,
      show P.diag x = (P.diag x).restrict {e₀} by
        conv_lhs => rw [← hPx]; exact pvm_diag_proj_restrict P hm0 x]
    exact (setIntegral_congr_fun hm0 (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
      dsimp only; rw [Set.mem_singleton_iff.mp hr]; ring).trans (by simp)
  · rintro ⟨hx, hTx⟩
    have hint : Integrable (fun r : ℝ ↦ (r - e₀) ^ 2) (P.diag x) := by
      rw [show (fun r : ℝ ↦ (r - e₀) ^ 2) = fun r ↦ (r ^ 2 - 2 * e₀ * r) + e₀ ^ 2 from
        funext fun r ↦ by ring]
      exact (((mem_domain_iff_integrable_sq hT x).mp hx).sub
        ((integrable_id_diag hT ⟨x, hx⟩).const_mul (2 * e₀))).add (integrable_const _)
    have hc0 : P.diag x ({e₀}ᶜ) = 0 := by
      have hae : ∀ᶠ r in ae (P.diag x), r = e₀ := ((integral_eq_zero_iff_of_nonneg
        (fun _ ↦ sq_nonneg _) hint).mp (by
          rw [← norm_sub_smul_sq_eq_integral hT e₀ ⟨x, hx⟩, hTx, sub_self, norm_zero, sq, zero_mul]
          )).mono fun r hr ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hr)
      rwa [ae_iff, show {r : ℝ | ¬ r = e₀} = {e₀}ᶜ by rfl] at hae
    have hcompl : P.proj ({e₀}ᶜ) hm0.compl x = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      rw [P.norm_sq_proj_apply, hc0, ENNReal.toReal_zero]
    have hc_eq := DFunLike.congr_fun (P.proj_compl {e₀} hm0) x
    rw [hcompl, _root_.sub_apply, ContinuousLinearMap.id_apply] at hc_eq
    exact (sub_eq_zero.mp hc_eq.symm).symm

/-- `ψ ∈ T.domain` is a **simple unit ground state** of `T`. -/
def IsSimpleGroundState (T : H →ₗ.[ℂ] H) (ψ : T.domain) : Prop :=
  ‖(ψ : H)‖ = 1 ∧ T ψ = (T.groundEnergy : ℂ) • (ψ : H) ∧
    ∀ v : T.domain, T v = (T.groundEnergy : ℂ) • (v : H) → ∃ c : ℂ, (v : H) = c • (ψ : H)

omit [CompleteSpace H] in
theorem isSimpleGroundState_def (T : H →ₗ.[ℂ] H) (ψ : T.domain) :
    T.IsSimpleGroundState ψ ↔ ‖(ψ : H)‖ = 1 ∧ T ψ = (T.groundEnergy : ℂ) • (ψ : H) ∧
      ∀ v : T.domain, T v = (T.groundEnergy : ℂ) • (v : H) → ∃ c : ℂ, (v : H) = c • (ψ : H) :=
  Iff.rfl

omit [CompleteSpace H] in
theorem IsSimpleGroundState.norm_eq {T : H →ₗ.[ℂ] H} {ψ : T.domain}
    (hψ : T.IsSimpleGroundState ψ) : ‖(ψ : H)‖ = 1 := hψ.1

omit [CompleteSpace H] in
theorem IsSimpleGroundState.apply_eq {T : H →ₗ.[ℂ] H} {ψ : T.domain}
    (hψ : T.IsSimpleGroundState ψ) : T ψ = (T.groundEnergy : ℂ) • (ψ : H) := hψ.2.1

omit [CompleteSpace H] in
theorem IsSimpleGroundState.eq_smul_of_apply_eq {T : H →ₗ.[ℂ] H} {ψ : T.domain}
    (hψ : T.IsSimpleGroundState ψ) {v : T.domain} (hv : T v = (T.groundEnergy : ℂ) • (v : H)) :
    ∃ c : ℂ, (v : H) = c • (ψ : H) := hψ.2.2 v hv

/-- `ψ` is a simple unit ground state iff `‖ψ‖ = 1` and `P_T({T.groundEnergy}) x = ⟪ψ, x⟫_ℂ • ψ`.
-/
theorem isSimpleGroundState_iff_proj_singleton {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (ψ : T.domain) : T.IsSimpleGroundState ψ ↔ ‖(ψ : H)‖ = 1 ∧
      ∀ x : H, (T.spectralPVM hT).proj {T.groundEnergy} (measurableSet_singleton _) x =
        ⟪(ψ : H), x⟫_ℂ • (ψ : H) := by
  set P₀ := (T.spectralPVM hT).proj {T.groundEnergy} (measurableSet_singleton _); constructor
  · rintro ⟨hψ1, hTψ, hsimp⟩; refine ⟨hψ1, fun x ↦ ?_⟩
    obtain ⟨hx, hTPx⟩ := (spectralPVM_proj_singleton_eq_self_iff hT T.groundEnergy (P₀ x)).mp
      ((T.spectralPVM hT).proj_apply_proj _ _ x)
    obtain ⟨c, hc⟩ := hsimp ⟨P₀ x, hx⟩ hTPx; dsimp only at hc
    have hPψ := (spectralPVM_proj_singleton_eq_self_iff hT T.groundEnergy (ψ : H)).mpr ⟨ψ.2, hTψ⟩
    have h1 : ⟪(ψ : H), P₀ x⟫_ℂ = c := by
      rw [hc, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ1]; simp
    exact hc.trans (by
      rw [← h1, ← clm_inner_symm ((T.spectralPVM hT).isSelfAdjoint_proj _ _) (ψ : H) x, hPψ])
  · rintro ⟨hψ1, hproj⟩
    have hPψ : P₀ (ψ : H) = (ψ : H) := by rw [hproj (ψ : H), inner_self_eq_norm_sq_to_K, hψ1]; simp
    obtain ⟨hdom, hTψ⟩ := (spectralPVM_proj_singleton_eq_self_iff hT _ (ψ : H)).mp hPψ
    rw [show (⟨(ψ : H), hdom⟩ : T.domain) = ψ from Subtype.ext rfl] at hTψ
    exact ⟨hψ1, hTψ, fun v hv ↦ ⟨⟪(ψ : H), (v : H)⟫_ℂ,
      ((spectralPVM_proj_singleton_eq_self_iff hT _ (v : H)).mpr ⟨v.2, hv⟩).symm.trans (hproj _)⟩⟩

/-- The **spectral gap** `T.spectralGap` above `T.groundEnergy`. -/
def spectralGap (T : H →ₗ.[ℂ] H) : ℝ :=
  sInf ((fun r : ℝ ↦ |T.groundEnergy - r|) '' (T.realSpectrum \ {T.groundEnergy}))

omit [CompleteSpace H] in
theorem spectralGap_def (T : H →ₗ.[ℂ] H) : T.spectralGap =
    sInf ((fun r : ℝ ↦ |T.groundEnergy - r|) '' (T.realSpectrum \ {T.groundEnergy})) := (rfl)

omit [CompleteSpace H] in
theorem spectralGap_nonneg (T : H →ₗ.[ℂ] H) : 0 ≤ T.spectralGap :=
  Real.sInf_nonneg <| by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _

/-- Spectral-measure gap support predicate: `T.spectralPVM hT` is supported inside
`{e₀} ∪ [e₀ + Δ₀, ∞)`. -/
def HasSpectralGapAt (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) : Prop :=
  (T.spectralPVM hT).proj ({e₀} ∪ Set.Ici (e₀ + Δ₀))ᶜ
    (((measurableSet_singleton e₀).union measurableSet_Ici).compl) = 0

theorem hasSpectralGapAt_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    T.HasSpectralGapAt hT e₀ Δ₀ ↔ (T.spectralPVM hT).proj ({e₀} ∪ Set.Ici (e₀ + Δ₀))ᶜ
      (((measurableSet_singleton e₀).union measurableSet_Ici).compl) = 0 := Iff.rfl

@[simp]
theorem hasSpectralGapAt_iff_realSpectrum_subset {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ Δ₀ : ℝ) : T.HasSpectralGapAt hT e₀ Δ₀ ↔ T.realSpectrum ⊆ {e₀} ∪ Set.Ici (e₀ + Δ₀) := by
  have hopen : IsOpen (({e₀} ∪ Set.Ici (e₀ + Δ₀))ᶜ : Set ℝ) :=
    (isClosed_singleton.union isClosed_Ici).isOpen_compl
  rw [hasSpectralGapAt_def, (T.spectralPVM hT).proj_congr rfl _ hopen.measurableSet,
    spectralPVM_proj_isOpen_eq_zero_iff hT hopen, Set.disjoint_compl_left_iff_subset]

theorem HasSpectralGapAt.mono {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T} {e₀ Δ₁ Δ₂ : ℝ}
    (h : T.HasSpectralGapAt hT e₀ Δ₁) (hle : Δ₂ ≤ Δ₁) : T.HasSpectralGapAt hT e₀ Δ₂ := by
  rw [hasSpectralGapAt_iff_realSpectrum_subset] at h ⊢
  exact h.trans (Set.union_subset_union_right _ fun r hr ↦ le_trans (by linarith) hr)

private lemma HasSpectralGapAt.ae_mem {T : H →ₗ.[ℂ] H} {hT : IsSelfAdjoint T} {e₀ Δ₀ : ℝ}
    (hgap : T.HasSpectralGapAt hT e₀ Δ₀) : ∀ᶠ r in (T.spectralPVM hT).ae, r = e₀ ∨ e₀ + Δ₀ ≤ r :=
  ae_of_proj_compl_eq_zero (T.spectralPVM hT)
    ((measurableSet_singleton e₀).union measurableSet_Ici) hgap

/-- **Variational Rayleigh characterization of `HasSpectralGapAt` (`Δ₀ > 0`).** -/
theorem hasSpectralGapAt_iff_rayleigh {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) : T.HasSpectralGapAt hT e₀ Δ₀ ↔ T.HasLowerBound e₀ ∧
      ∀ u : T.domain, (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) (u : H) = 0 →
        (e₀ + Δ₀) * ‖(u : H)‖ ^ 2 ≤ (⟪(u : H), T u⟫_ℂ).re := by
  set P := T.spectralPVM hT; have hm0 := measurableSet_singleton e₀; constructor
  · intro hgap
    refine ⟨(hasLowerBound_iff_forall_realSpectrum hT e₀).mpr fun r hr ↦ ?_, fun u hu0 ↦ ?_⟩
    · rcases (hasSpectralGapAt_iff_realSpectrum_subset hT e₀ Δ₀).mp hgap hr with rfl | hge
      · exact le_rfl
      · change e₀ + Δ₀ ≤ r at hge; linarith
    · have hdiag0 : P.diag (u : H) {e₀} = 0 := by
        have hsq := P.norm_sq_proj_apply {e₀} hm0 (u : H); rw [hu0, norm_zero, sq, zero_mul] at hsq
        exact ((ENNReal.toReal_eq_zero_iff _).mp hsq.symm).resolve_right (measure_ne_top _ _)
      have hae_sing : ∀ᶠ r in ae (P.diag (u : H)), r ≠ e₀ := by
        rwa [ae_iff, show {r : ℝ | ¬ r ≠ e₀} = {e₀} by ext r; simp]
      rw [inner_self_apply_eq_integral hT, integral_complex_ofReal, Complex.ofReal_re]
      simpa [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm] using
        integral_mono_ae (integrable_const (e₀ + Δ₀)) (integrable_id_diag hT u)
          ((P.ae_diag_of_ae (u : H) hgap.ae_mem).mp
            (hae_sing.mono fun r hne hr ↦ hr.resolve_left hne))
  · rintro ⟨hlb, hray⟩; rw [hasSpectralGapAt_iff_realSpectrum_subset]; intro r hr
    have hge := (hasLowerBound_iff_forall_realSpectrum hT e₀).mp hlb r hr
    rcases eq_or_ne r e₀ with rfl | hre
    · exact Or.inl rfl
    · refine Or.inr (by_contra fun hlt ↦ ?_); have hlt' := not_le.mp hlt
      let ε : ℝ := min (r - e₀) (e₀ + Δ₀ - r) / 2
      have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr (lt_of_le_of_ne hge hre.symm))
        (sub_pos.mpr hlt')) two_pos
      have hε1 : 2 * ε ≤ r - e₀ := by dsimp [ε]; linarith [min_le_left (r - e₀) (e₀ + Δ₀ - r)]
      have hε2 : 2 * ε ≤ e₀ + Δ₀ - r := by
        dsimp [ε]; linarith [min_le_right (r - e₀) (e₀ + Δ₀ - r)]
      let J : Set ℝ := Set.Ioo (r - ε) (r + ε)
      have hJ_sub : J ⊆ Set.Icc (e₀ + ε / 2) (e₀ + Δ₀ - ε / 2) :=
        fun _ ⟨s1, s2⟩ ↦ ⟨by linarith, by linarith⟩
      obtain ⟨x, hx⟩ : ∃ x : H, P.proj J isOpen_Ioo.measurableSet x ≠ 0 := by
        by_contra! hall
        exact Set.disjoint_left.mp ((spectralPVM_proj_isOpen_eq_zero_iff hT isOpen_Ioo).mp
          (ContinuousLinearMap.ext hall)) ⟨by linarith, by linarith⟩ hr
      have hJR : J ⊆ Set.Icc (-(|e₀| + Δ₀ + 1)) (|e₀| + Δ₀ + 1) := fun s hs ↦
        ⟨by linarith [(hJ_sub hs).1, neg_abs_le e₀], by linarith [(hJ_sub hs).2, le_abs_self e₀]⟩
      let w : H := P.proj J isOpen_Ioo.measurableSet x
      have hw_dom : w ∈ T.domain := proj_mem_domain_of_subset_Icc hT isOpen_Ioo.measurableSet hJR x
      have hw_P0 : P.proj {e₀} hm0 w = 0 := by
        dsimp [w]; rw [← mul_apply_eq_comp, P.proj_inter _ _ hm0 isOpen_Ioo.measurableSet]
        have hd : ({e₀} ∩ J : Set ℝ) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun s ⟨h1, h2⟩ ↦
          by rw [Set.mem_singleton_iff.mp h1] at h2; linarith [(hJ_sub h2).1]
        rw [P.proj_congr hd _ MeasurableSet.empty, P.proj_empty, _root_.zero_apply]
      have hlow := hray ⟨w, hw_dom⟩ hw_P0; dsimp only at hlow
      rw [inner_self_apply_eq_integral hT ⟨w, hw_dom⟩, integral_complex_ofReal, Complex.ofReal_re,
        pvm_diag_proj_restrict P isOpen_Ioo.measurableSet x] at hlow
      have hup := integral_mono_ae ((continuous_id.integrableOn_Icc (μ := P.diag x)).mono_set hJR)
        (integrable_const (e₀ + Δ₀ - ε / 2))
        ((ae_restrict_mem isOpen_Ioo.measurableSet).mono fun s hs ↦ (hJ_sub hs).2)
      rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
        ← P.norm_sq_proj_apply J isOpen_Ioo.measurableSet x,
        show ∫ s : ℝ in J, id s ∂(P.diag x) = ∫ s : ℝ in J, s ∂(P.diag x) from rfl] at hup
      have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)
      dsimp only [w] at hlow hw_pos; nlinarith

/-- If `0 < Δ₀ ≤ T.spectralGap`, then `(T.realSpectrum \ {T.groundEnergy}).Nonempty` and
`T.HasSpectralGapAt hT T.groundEnergy Δ₀`. -/
theorem hasSpectralGapAt_of_le_spectralGap {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    {c Δ₀ : ℝ} (hc : T.HasLowerBound c) (hΔ₀ : 0 < Δ₀) (hle : Δ₀ ≤ T.spectralGap) :
    (T.realSpectrum \ {T.groundEnergy}).Nonempty ∧ T.HasSpectralGapAt hT T.groundEnergy Δ₀ := by
  have hne : (T.realSpectrum \ {T.groundEnergy}).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have h0 : T.spectralGap = 0 := by simp [spectralGap_def, hemp]
    linarith
  refine ⟨hne, (hasSpectralGapAt_iff_realSpectrum_subset hT T.groundEnergy Δ₀).mpr fun r hr ↦ ?_⟩
  rcases eq_or_ne r T.groundEnergy with rfl | hre
  · exact Or.inl rfl
  · refine Or.inr (show T.groundEnergy + Δ₀ ≤ r from ?_)
    have hge :=
      (hasLowerBound_iff_forall_realSpectrum hT _).mp (groundEnergy_mul_norm_sq_le hc) r hr
    have hgap : T.spectralGap ≤ |T.groundEnergy - r| :=
      csInf_le ⟨0, by rintro _ ⟨_, -, rfl⟩; exact abs_nonneg _⟩ ⟨r, ⟨hr, hre⟩, rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)] at hgap; linarith

/-- Conversely, `HasSpectralGapAt` and nonempty excited real spectrum imply `Δ₀ ≤ T.spectralGap`. -/
theorem le_spectralGap_of_hasSpectralGapAt {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {Δ₀ : ℝ}
    (hgap : T.HasSpectralGapAt hT T.groundEnergy Δ₀)
    (hne : (T.realSpectrum \ {T.groundEnergy}).Nonempty) : Δ₀ ≤ T.spectralGap := by
  refine le_csInf (hne.image _) ?_; rintro _ ⟨r, ⟨hr, hre⟩, rfl⟩; dsimp only
  rcases (hasSpectralGapAt_iff_realSpectrum_subset hT T.groundEnergy Δ₀).mp hgap hr with h | hge
  · exact False.elim (hre h)
  · change T.groundEnergy + Δ₀ ≤ r at hge
    by_cases hΔ : 0 ≤ Δ₀
    · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    · exact le_trans (le_of_lt (not_le.mp hΔ)) (abs_nonneg _)

/-- Bounded Borel symbol `λ ↦ if λ ≤ e₀ + Δ₀ / 2 then 0 else (((λ - e₀)⁻¹ : ℝ) : ℂ)`. -/
def reducedResolventSymbol (e₀ Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if r ≤ e₀ + Δ₀ / 2 then (0 : ℂ) else (((r - e₀)⁻¹ : ℝ) : ℂ))
    (measurable_const.ite measurableSet_Iic
      (Complex.continuous_ofReal.measurable.comp (measurable_id.sub measurable_const).inv))
    ⟨2 * Δ₀⁻¹, by positivity, fun r ↦ by
      split_ifs with hr
      · rw [norm_zero]; positivity
      · push Not at hr; rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos (by linarith)]
        linarith [inv_anti₀ (half_pos hΔ₀) (show Δ₀ / 2 ≤ r - e₀ by linarith),
          show (Δ₀ / 2)⁻¹ = 2 * Δ₀⁻¹ by ring]⟩

@[simp]
theorem reducedResolventSymbol_apply (e₀ Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) (r : ℝ) :
    reducedResolventSymbol e₀ Δ₀ hΔ₀ r =
      if r ≤ e₀ + Δ₀ / 2 then (0 : ℂ) else (((r - e₀)⁻¹ : ℝ) : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

private def reducedResolventSqrtSymbol (e₀ Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) : BoundedBorelFunction ℝ :=
  BoundedBorelFunction.ofFunction
    (fun r : ℝ ↦ if r ≤ e₀ + Δ₀ / 2 then (0 : ℂ) else (Real.sqrt (r - e₀)⁻¹ : ℂ))
    (measurable_const.ite measurableSet_Iic (Complex.continuous_ofReal.measurable.comp
      (Real.continuous_sqrt.measurable.comp (measurable_id.sub measurable_const).inv)))
    ⟨Real.sqrt (2 * Δ₀⁻¹), Real.sqrt_nonneg _, fun r ↦ by
      split_ifs with hr
      · simp
      · push Not at hr; rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact Real.sqrt_le_sqrt (by
          linarith [inv_anti₀ (half_pos hΔ₀) (show Δ₀ / 2 ≤ r - e₀ by linarith),
            show (Δ₀ / 2)⁻¹ = 2 * Δ₀⁻¹ by ring])⟩

private lemma reducedResolventSqrtSymbol_apply (e₀ Δ₀ : ℝ) (hΔ₀ : 0 < Δ₀) (r : ℝ) :
    reducedResolventSqrtSymbol e₀ Δ₀ hΔ₀ r =
      if r ≤ e₀ + Δ₀ / 2 then (0 : ℂ) else (Real.sqrt (r - e₀)⁻¹ : ℂ) :=
  BoundedBorelFunction.ofFunction_apply ..

/-- The **reduced resolvent** `T.reducedResolvent hT e₀ Δ₀ : H →L[ℂ] H`. -/
def reducedResolvent (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) : H →L[ℂ] H :=
  if hΔ₀ : 0 < Δ₀ then (T.spectralPVM hT).integral (reducedResolventSymbol e₀ Δ₀ hΔ₀) else 0

theorem reducedResolvent_def (T : H →ₗ.[ℂ] H) (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    T.reducedResolvent hT e₀ Δ₀ = if hΔ₀ : 0 < Δ₀ then
      (T.spectralPVM hT).integral (reducedResolventSymbol e₀ Δ₀ hΔ₀) else 0 := (rfl)

theorem reducedResolvent_of_pos {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) : T.reducedResolvent hT e₀ Δ₀ =
      (T.spectralPVM hT).integral (reducedResolventSymbol e₀ Δ₀ hΔ₀) := by
  rw [reducedResolvent_def]; split_ifs; rfl

@[simp]
theorem reducedResolvent_of_le_zero {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : Δ₀ ≤ 0) : T.reducedResolvent hT e₀ Δ₀ = 0 := by
  rw [reducedResolvent_def]; split_ifs with h; · linarith
  · rfl

private lemma pvm_integral_nonneg_of_ae (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    (hf : ∀ᶠ r in P.ae, ∃ c : ℝ, 0 ≤ c ∧ f r = (c : ℂ)) : 0 ≤ P.integral f := by
  have hsa : IsSelfAdjoint (P.integral f) := by
    change star (P.integral f) = P.integral f
    rw [← map_star]; exact P.integral_congr_ae (hf.mono fun r ⟨c, _, hc⟩ ↦ by simp [hc])
  rw [ContinuousLinearMap.nonneg_iff_isPositive]; refine ⟨hsa.isSymmetric, fun x ↦ ?_⟩
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_complex, clm_inner_symm hsa x x,
    ← P.integral_diag_eq_inner_integral f x, ← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM
      (Integrable.of_bound f.measurable.aestronglyMeasurable ‖f‖
        (Eventually.of_forall f.norm_coe_le_norm))]
  exact integral_nonneg_of_ae
    ((P.ae_diag_of_ae x hf).mono fun r ⟨c, hc, hfc⟩ ↦ by simpa [hfc] using hc)

private lemma norm_pvm_integral_le_of_ae (P : ProjValMeasure ℝ H) (f : BoundedBorelFunction ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ᶠ r in P.ae, ‖f r‖ ^ 2 ≤ B ^ 2) : ‖P.integral f‖ ≤ B := by
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun x ↦
    (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hB (norm_nonneg x))).mp ?_
  rw [P.norm_sq_integral_apply]
  have hint : Integrable (fun r : ℝ ↦ ‖f r‖ ^ 2) (P.diag x) :=
    Integrable.of_bound (f.measurable.norm.pow_const 2).aestronglyMeasurable (‖f‖ ^ 2)
      (Eventually.of_forall fun r ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm r) 2)
  simpa [integral_const, smul_eq_mul, P.diag_real_univ, mul_comm, mul_pow] using
    integral_mono_ae hint (integrable_const (B ^ 2)) (P.ae_diag_of_ae x hbd)

/-- `T.reducedResolvent hT e₀ Δ₀` is self-adjoint and nonnegative (`0 ≤ R`). -/
theorem isSelfAdjoint_reducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    IsSelfAdjoint (T.reducedResolvent hT e₀ Δ₀) := by
  by_cases hΔ₀ : 0 < Δ₀
  · rw [reducedResolvent_of_pos hT hΔ₀]; change star ((T.spectralPVM hT).integral _) = _
    rw [← map_star]; congr 1; ext r
    rw [BoundedBorelFunction.star_apply, reducedResolventSymbol_apply]; split_ifs <;> simp
  · simp [reducedResolvent_def, hΔ₀, IsSelfAdjoint.zero]

theorem reducedResolvent_nonneg {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    0 ≤ T.reducedResolvent hT e₀ Δ₀ := by
  by_cases hΔ₀ : 0 < Δ₀
  · rw [reducedResolvent_of_pos hT hΔ₀]
    refine pvm_integral_nonneg_of_ae _ _ (Eventually.of_forall fun r ↦ ?_)
    rw [reducedResolventSymbol_apply]; split_ifs with hr
    · exact ⟨0, le_rfl, rfl⟩
    · push Not at hr; exact ⟨(r - e₀)⁻¹, inv_nonneg.mpr (by linarith), rfl⟩
  · simp [reducedResolvent_def, hΔ₀]

theorem re_inner_reducedResolvent_nonneg {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ)
    (x : H) : 0 ≤ (⟪x, T.reducedResolvent hT e₀ Δ₀ x⟫_ℂ).re := by
  rw [← clm_inner_symm (isSelfAdjoint_reducedResolvent hT e₀ Δ₀) x x]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp (reducedResolvent_nonneg hT e₀ Δ₀)).2 x

@[simp]
theorem reducedResolvent_comp_proj_singleton {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    (T.reducedResolvent hT e₀ Δ₀).comp
      ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) = 0 := by
  by_cases hΔ₀ : 0 < Δ₀
  · rw [reducedResolvent_of_pos hT hΔ₀, ← (T.spectralPVM hT).integral_indicator
      (measurableSet_singleton e₀)]
    change (T.spectralPVM hT).integral _ * (T.spectralPVM hT).integral _ = 0
    rw [← map_mul, show reducedResolventSymbol e₀ Δ₀ hΔ₀ *
        BoundedBorelFunction.indicator {e₀} (measurableSet_singleton e₀) 1 = 0 by
      ext r; rcases eq_or_ne r e₀ with rfl | hr
      · simp [reducedResolventSymbol_apply, show r ≤ r + Δ₀ / 2 by linarith]
      · simp [hr]]; simp
  · simp [reducedResolvent_def, hΔ₀]

@[simp]
theorem proj_singleton_comp_reducedResolvent {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) (e₀ Δ₀ : ℝ) :
    ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)).comp
      (T.reducedResolvent hT e₀ Δ₀) = 0 := by
  ext x; apply ext_inner_left ℂ; intro y
  rw [ContinuousLinearMap.comp_apply, _root_.zero_apply, inner_zero_right,
    ← clm_inner_symm ((T.spectralPVM hT).isSelfAdjoint_proj _ _),
    ← clm_inner_symm (isSelfAdjoint_reducedResolvent hT e₀ Δ₀), ← ContinuousLinearMap.comp_apply,
    reducedResolvent_comp_proj_singleton, _root_.zero_apply, inner_zero_left]

@[simp]
theorem reducedResolvent_proj_singleton_apply {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ Δ₀ : ℝ) (x : H) : T.reducedResolvent hT e₀ Δ₀
      ((T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀) x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun (reducedResolvent_comp_proj_singleton hT e₀ Δ₀) x

@[simp]
theorem proj_singleton_reducedResolvent_apply {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (e₀ Δ₀ : ℝ) (x : H) : (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
      (T.reducedResolvent hT e₀ Δ₀ x) = 0 := by
  simpa only [ContinuousLinearMap.comp_apply, _root_.zero_apply] using
    DFunLike.congr_fun (proj_singleton_comp_reducedResolvent hT e₀ Δ₀) x

/-- Operator-norm bounds `‖R‖ ≤ 2 * Δ₀⁻¹` and (under `HasSpectralGapAt`) `‖R‖ ≤ Δ₀⁻¹`. -/
theorem norm_reducedResolvent_le_two_mul_inv {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) : ‖T.reducedResolvent hT e₀ Δ₀‖ ≤ 2 * Δ₀⁻¹ := by
  rw [reducedResolvent_of_pos hT hΔ₀]
  refine norm_pvm_integral_le_of_ae _ _ (by positivity) (Eventually.of_forall fun r ↦ ?_)
  rw [reducedResolventSymbol_apply]; split_ifs with hle
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · push Not at hle; have hpos : 0 < r - e₀ := by linarith
    rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (by
      linarith [inv_anti₀ (half_pos hΔ₀) (show Δ₀ / 2 ≤ r - e₀ by linarith),
        show (Δ₀ / 2)⁻¹ = 2 * Δ₀⁻¹ by ring]) 2

theorem norm_reducedResolvent_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hgap : T.HasSpectralGapAt hT e₀ Δ₀) :
    ‖T.reducedResolvent hT e₀ Δ₀‖ ≤ Δ₀⁻¹ := by
  rw [reducedResolvent_of_pos hT hΔ₀]
  refine norm_pvm_integral_le_of_ae _ _ (inv_nonneg.mpr hΔ₀.le) (hgap.ae_mem.mono fun r hr ↦ ?_)
  rw [reducedResolventSymbol_apply]; split_ifs with hle
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · rcases hr with rfl | hge; · linarith
    · have hpos : 0 < r - e₀ := by linarith
      rw [Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hpos]
      exact pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) (inv_anti₀ hΔ₀ (by linarith)) 2

private lemma rpow_half_reducedResolvent_eq {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) : (T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ) =
      (T.spectralPVM hT).integral (reducedResolventSqrtSymbol e₀ Δ₀ hΔ₀) := by
  set S := (T.spectralPVM hT).integral (reducedResolventSqrtSymbol e₀ Δ₀ hΔ₀)
  have hS_nn : 0 ≤ S := pvm_integral_nonneg_of_ae _ _ (Eventually.of_forall fun r ↦ by
    rw [reducedResolventSqrtSymbol_apply]; split_ifs
    · exact ⟨0, le_rfl, rfl⟩
    · exact ⟨Real.sqrt (r - e₀)⁻¹, Real.sqrt_nonneg _, rfl⟩)
  have hsq : S * S = T.reducedResolvent hT e₀ Δ₀ := by
    rw [reducedResolvent_of_pos hT hΔ₀, ← map_mul]; congr 1; ext r
    rw [BoundedBorelFunction.mul_apply, reducedResolventSqrtSymbol_apply,
      reducedResolventSymbol_apply]; split_ifs with hr
    · simp
    · push Not at hr; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (inv_nonneg.mpr (by linarith))]
  exact (CFC.sqrt_eq_rpow (a := T.reducedResolvent hT e₀ Δ₀)).symm.trans (CFC.sqrt_unique hsq hS_nn)

/-- Under `T.HasSpectralGapAt hT e₀ Δ₀` (`0 < Δ₀`),
`‖(T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ)‖ ≤ Δ₀ ^ (-(1 / 2 : ℝ))`. -/
theorem norm_rpow_half_reducedResolvent_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hgap : T.HasSpectralGapAt hT e₀ Δ₀) :
    ‖(T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ)‖ ≤ Δ₀ ^ (-(1 / 2 : ℝ)) := by
  rw [rpow_half_reducedResolvent_eq hT hΔ₀]
  have hpow : (Δ₀ ^ (-(1 / 2 : ℝ))) ^ 2 = Δ₀⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hΔ₀.le]; norm_num; exact Real.rpow_neg_one Δ₀
  refine norm_pvm_integral_le_of_ae _ _ (Real.rpow_nonneg hΔ₀.le _)
    (hgap.ae_mem.mono fun r hr ↦ ?_)
  rw [hpow, reducedResolventSqrtSymbol_apply]; split_ifs with hle
  · rw [norm_zero, zero_pow two_ne_zero]; positivity
  · rcases hr with rfl | hge; · linarith
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (inv_nonneg.mpr (by linarith))]
      exact inv_anti₀ hΔ₀ (by linarith)

/-- General support-based right inverse identity: when `T.spectralPVM hT` is supported in
`K ∪ [e₀ + Δ₀, ∞)` with `K ⊆ (-∞, e₀ + Δ₀ / 2]`, `T (R x) - e₀ • R x = (1 - P_T(K)) x`. -/
theorem reducedResolvent_sub_smul_of_support {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) {K : Set ℝ} (hK : MeasurableSet K) (hK_le : ∀ r ∈ K, r ≤ e₀ + Δ₀ / 2)
    (hsupp : (T.spectralPVM hT).proj (K ∪ Set.Ici (e₀ + Δ₀))ᶜ
      ((hK.union measurableSet_Ici).compl) = 0) (x : H) :
    ∃ hdom : T.reducedResolvent hT e₀ Δ₀ x ∈ T.domain,
      T ⟨T.reducedResolvent hT e₀ Δ₀ x, hdom⟩ - (e₀ : ℂ) • T.reducedResolvent hT e₀ Δ₀ x =
        (1 - (T.spectralPVM hT).proj K hK) x := by
  set P := T.spectralPVM hT; set PK := P.proj K hK
  have hfactor : T.reducedResolvent hT e₀ Δ₀ = T.resolvent (-Complex.I) *
      (((-Complex.I - (e₀ : ℂ)) • T.reducedResolvent hT e₀ Δ₀) - (1 - PK)) := by
    rw [reducedResolvent_of_pos hT hΔ₀, ← spectralPVM_resolvent hT neg_I_im_ne_zero]
    change P.integral _ = P.integral (LinearPMap.resolventSymbol (-Complex.I) neg_I_im_ne_zero) * _
    rw [show ((-Complex.I - (e₀ : ℂ)) • P.integral (reducedResolventSymbol e₀ Δ₀ hΔ₀)) - (1 - PK) =
        P.integral (((-Complex.I - (e₀ : ℂ)) • reducedResolventSymbol e₀ Δ₀ hΔ₀) -
          (1 - BoundedBorelFunction.indicator K hK 1)) by simp [PK, P.integral_indicator],
      ← map_mul]
    refine P.integral_congr_ae ((ae_of_proj_compl_eq_zero P (hK.union measurableSet_Ici) hsupp).mono
      fun r hr ↦ ?_)
    have hne : -Complex.I - (r : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
    rcases hr with hrK | hge
    · simp [reducedResolventSymbol_apply, hK_le r hrK, hrK]
    · change e₀ + Δ₀ ≤ r at hge; have hnotK : r ∉ K := fun hrK ↦ by linarith [hK_le r hrK]
      have hgt : ¬ r ≤ e₀ + Δ₀ / 2 := by linarith
      have hr_ne : (r : ℂ) - (e₀ : ℂ) ≠ 0 := by exact_mod_cast (show r - e₀ ≠ 0 by linarith)
      simp only [BoundedBorelFunction.mul_apply, BoundedBorelFunction.sub_apply,
        BoundedBorelFunction.smul_apply, BoundedBorelFunction.one_apply,
        BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hnotK,
        LinearPMap.resolventSymbol_apply, reducedResolventSymbol_apply, hgt, ↓reduceIte, sub_zero,
        Complex.ofReal_inv, Complex.ofReal_sub]; field_simp [hne, hr_ne]; ring
  set R := T.reducedResolvent hT e₀ Δ₀; set w : H := ((-Complex.I - (e₀ : ℂ)) • R - (1 - PK)) x
  have hRx : R x = T.resolvent (-Complex.I) w := by simpa [R, w] using DFunLike.congr_fun hfactor x
  refine ⟨hRx ▸ resolvent_mem_domain hT.neg_I_mem_resolventSet w, ?_⟩
  rw [show (⟨R x, _⟩ : T.domain) = ⟨T.resolvent (-Complex.I) w,
    resolvent_mem_domain hT.neg_I_mem_resolventSet w⟩ from Subtype.ext hRx,
    apply_resolvent hT.neg_I_mem_resolventSet w, ← hRx]
  simp only [w, _root_.sub_apply, _root_.smul_apply]; module

/-- **Right and left inverse identities for `reducedResolvent` on `ran (1 - P_T({e₀}))`.** -/
theorem reducedResolvent_mem_domain {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hgap : T.HasSpectralGapAt hT e₀ Δ₀) (x : H) :
    T.reducedResolvent hT e₀ Δ₀ x ∈ T.domain :=
  (reducedResolvent_sub_smul_of_support hT hΔ₀ (measurableSet_singleton e₀)
    (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; linarith) hgap x).1

theorem apply_reducedResolvent_sub_smul {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hgap : T.HasSpectralGapAt hT e₀ Δ₀) (x : H) :
    T ⟨T.reducedResolvent hT e₀ Δ₀ x, reducedResolvent_mem_domain hT hΔ₀ hgap x⟩ -
      (e₀ : ℂ) • T.reducedResolvent hT e₀ Δ₀ x =
        (1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) x :=
  (reducedResolvent_sub_smul_of_support hT hΔ₀ (measurableSet_singleton e₀)
    (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; linarith) hgap x).2

theorem reducedResolvent_apply_sub_smul {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T) {e₀ Δ₀ : ℝ}
    (hΔ₀ : 0 < Δ₀) (hgap : T.HasSpectralGapAt hT e₀ Δ₀) (u : T.domain) :
    T.reducedResolvent hT e₀ Δ₀ (T u - (e₀ : ℂ) • (u : H)) =
      (1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)) (u : H) := by
  set R := T.reducedResolvent hT e₀ Δ₀
  set Q₀ : H →L[ℂ] H := 1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
  refine ext_inner_left ℂ fun x ↦ ?_
  calc ⟪x, R (T u - (e₀ : ℂ) • (u : H))⟫_ℂ
      = ⟪R x, T u - (e₀ : ℂ) • (u : H)⟫_ℂ :=
        (clm_inner_symm (isSelfAdjoint_reducedResolvent hT e₀ Δ₀) x _).symm
    _ = ⟪T ⟨R x, reducedResolvent_mem_domain hT hΔ₀ hgap x⟩ - (e₀ : ℂ) • R x, (u : H)⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left, inner_smul_right, inner_smul_left,
          hT.isFormalAdjoint ⟨R x, _⟩ u, Complex.conj_ofReal]
    _ = ⟪x, Q₀ (u : H)⟫_ℂ := by
        rw [apply_reducedResolvent_sub_smul hT hΔ₀ hgap x, ← clm_inner_symm
          ((IsSelfAdjoint.one (R := H →L[ℂ] H)).sub ((T.spectralPVM hT).isSelfAdjoint_proj _ _))]

/-- **Weighted `D(A^{1/2})` bound for `R ^ (1 / 2 : ℝ)`.** -/
theorem rpow_half_reducedResolvent_mem_rpow_half_domain {T A : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom : T.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {e₀ Δ₀ c₁ C₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hc₁ : 0 < c₁) (hgap : T.HasSpectralGapAt hT e₀ Δ₀)
    (hcoer : ∀ u : T.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2) (x : H) :
    ∃ hx : ((T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ)) x ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨((T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ)) x, hx⟩‖ ≤
        Real.sqrt (c₁⁻¹ * (1 + max (e₀ + C₁) 0 * Δ₀⁻¹)) * ‖x‖ := by
  set P := T.spectralPVM hT; set Ah := A.rpow hA hA_nn (1 / 2)
  set sqSym := reducedResolventSqrtSymbol e₀ Δ₀ hΔ₀
  set y : H := ((T.reducedResolvent hT e₀ Δ₀) ^ (1 / 2 : ℝ)) x
  have hy_eq : y = P.integral sqSym x := by dsimp [y]; rw [rpow_half_reducedResolvent_eq hT hΔ₀]
  set M₀ : ℝ := 1 + max (e₀ + C₁) 0 * Δ₀⁻¹; have hM₀ : 0 < M₀ := by positivity
  have hB_est (N : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (hBN : B ⊆ Set.Icc (-N) N) :
      ∃ hBw : P.proj B hB y ∈ T.domain,
        c₁ * ‖Ah ⟨P.proj B hB y, hdom hBw⟩‖ ^ 2 ≤ M₀ * (P.diag x).real B := by
    have hBw := proj_mem_domain_of_subset_Icc hT hB hBN y
    refine ⟨hBw, (hcoer ⟨P.proj B hB y, hBw⟩).trans ?_⟩
    have h1 := congrArg Complex.re (inner_self_apply_eq_integral hT ⟨P.proj B hB y, hBw⟩)
    dsimp only at h1; rw [integral_complex_ofReal, Complex.ofReal_re,
      pvm_diag_proj_restrict P hB y] at h1
    have hadd := integral_add (f := fun r : ℝ ↦ r) (g := fun _ : ℝ ↦ C₁)
      ((continuous_id.integrableOn_Icc (μ := P.diag y)).mono_set hBN) (integrable_const C₁)
    rw [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm _ C₁] at hadd
    have hre : (⟪P.proj B hB y, T ⟨P.proj B hB y, hBw⟩⟫_ℂ).re + C₁ * ‖P.proj B hB y‖ ^ 2 =
        ∫ r : ℝ in B, ‖sqSym r‖ ^ 2 * (r + C₁) ∂(P.diag x) := by
      rw [h1, P.norm_sq_proj_apply B hB y, ← hadd, ← integral_indicator hB,
        show P.diag y = _ from hy_eq ▸ P.diag_integral_apply sqSym x,
        integral_withDensity_eq_integral_toReal_smul
          (sqSym.measurable.norm.pow_const 2).ennreal_ofReal
          (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), ← integral_indicator hB]
      exact integral_congr_ae (Eventually.of_forall fun r ↦ by by_cases h : r ∈ B <;> simp [h])
    rw [hre]
    have hpt : ∀ᶠ r in ae ((P.diag x).restrict B), ‖sqSym r‖ ^ 2 * (r + C₁) ≤ M₀ := by
      filter_upwards [ae_restrict_of_ae (P.ae_diag_of_ae x hgap.ae_mem)] with r hr
      rw [reducedResolventSqrtSymbol_apply]; split_ifs with hle
      · simp [hM₀.le]
      · rcases hr with rfl | hge; · linarith
        · have hpos : 0 < r - e₀ := by linarith
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
            Real.sq_sqrt (inv_nonneg.mpr hpos.le),
            show (r - e₀)⁻¹ * (r + C₁) = 1 + (e₀ + C₁) * (r - e₀)⁻¹ by field_simp [hpos.ne']; ring]
          linarith [mul_le_mul_of_nonneg_right (le_max_left (e₀ + C₁) 0) (inv_nonneg.mpr hpos.le),
            mul_le_mul_of_nonneg_left (inv_anti₀ hΔ₀ (by linarith : Δ₀ ≤ r - e₀))
              (le_max_right (e₀ + C₁) 0)]
    have hint : IntegrableOn (fun r : ℝ ↦ ‖sqSym r‖ ^ 2 * (r + C₁)) B (P.diag x) :=
      Integrable.of_bound ((sqSym.measurable.norm.pow_const 2).mul
        (measurable_id.add measurable_const)).aestronglyMeasurable (‖sqSym‖ ^ 2 * (|N| + |C₁|))
        ((ae_restrict_mem hB).mono fun r hrB ↦ by
          have hrN := hBN hrB; have hr_abs : |r| ≤ |N| :=
            (abs_of_nonneg (by linarith [hrN.1, hrN.2] : 0 ≤ N)).symm ▸ abs_le.mpr hrN
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (sqSym.norm_coe_le_norm r) 2)
            ((abs_add_le r C₁).trans (add_le_add hr_abs le_rfl)) (abs_nonneg _) (sq_nonneg _))
    simpa [integral_const, smul_eq_mul, measureReal_def, Measure.restrict_apply_univ,
      mul_comm M₀] using integral_mono_ae hint (integrable_const M₀) hpt
  let In : ℕ → Set ℝ := fun n ↦ Set.Icc (-(n : ℝ)) n
  have hu_dom (n : ℕ) : P.proj (In n) measurableSet_Icc y ∈ T.domain :=
    spectralProj_Icc_mem_domain hT n y
  let vseq : ℕ → H := fun n ↦ Ah ⟨P.proj (In n) measurableSet_Icc y, hdom (hu_dom n)⟩
  have hcauchy : CauchySeq vseq := by
    have htail : Tendsto (fun n : ℕ ↦ (P.diag x).real ((In n)ᶜ)) atTop (𝓝 0) := by
      have hsub := tendsto_const_nhds (x := x) |>.sub (tendsto_spectralProj_Icc hT x)
      rw [sub_self] at hsub
      refine (by simpa using hsub.norm.pow 2 :
          Tendsto (fun n : ℕ ↦ ‖x - P.proj (In n) measurableSet_Icc x‖ ^ 2) atTop (𝓝 0)).congr
        fun n ↦ ?_
      have hc_eq := DFunLike.congr_fun (P.proj_compl (In n) measurableSet_Icc) x
      rw [_root_.sub_apply, ContinuousLinearMap.id_apply] at hc_eq
      rw [← hc_eq, P.norm_sq_proj_apply, measureReal_def]
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htail (c₁ * ε ^ 2 / M₀) (by positivity)
    refine ⟨N₀, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    have hstep {j k : ℕ} (hjk : j ≤ k) (hjN : N₀ ≤ j) : ‖vseq k - vseq j‖ < ε := by
      have hsub_jk : In j ⊆ In k := fun r hr ↦
        ⟨by linarith [hr.1, Nat.cast_le (α := ℝ).mpr hjk],
         by linarith [hr.2, Nat.cast_le (α := ℝ).mpr hjk]⟩
      set B : Set ℝ := In k \ In j
      have hB : MeasurableSet B := measurableSet_Icc.diff measurableSet_Icc
      have hBN₀ : B ⊆ (In N₀)ᶜ := fun r hr hr0 ↦ hr.2
        ⟨by linarith [hr0.1, Nat.cast_le (α := ℝ).mpr hjN],
         by linarith [hr0.2, Nat.cast_le (α := ℝ).mpr hjN]⟩
      obtain ⟨hBw, hBbd⟩ := hB_est k hB Set.sdiff_subset
      have hc := DFunLike.congr_fun (P.proj_union
        (hB₁ := measurableSet_Icc (a := -(j : ℝ)) (b := j)) hB disjoint_sdiff_self_right) y
      rw [P.proj_congr (Set.union_sdiff_cancel hsub_jk) _ measurableSet_Icc, _root_.add_apply] at hc
      have hv_eq : vseq k - vseq j = Ah ⟨P.proj B hB y, hdom hBw⟩ := by
        simpa [vseq, map_sub] using congrArg Ah (Subtype.ext (eq_sub_of_add_eq' hc.symm).symm :
          (⟨P.proj (In k) _ y, hdom (hu_dom k)⟩ : Ah.domain) -
            ⟨P.proj (In j) _ y, hdom (hu_dom j)⟩ = ⟨P.proj B hB y, hdom hBw⟩)
      have hlt_N₀ := hN₀ N₀ le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hlt_N₀
      refine (sq_lt_sq₀ (norm_nonneg _) hε.le).mp ?_; rw [hv_eq, ← mul_lt_mul_iff_right₀ hc₁]
      exact (hBbd.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono hBN₀)) hM₀.le)).trans_lt
        ((mul_lt_mul_of_pos_left hlt_N₀ hM₀).trans_eq (mul_div_cancel₀ _ hM₀.ne'))
    rcases le_total m n with hmn | hnm
    · rw [norm_sub_rev]; exact hstep hmn hm
    · exact hstep hnm hn
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  obtain ⟨⟨y', hy'⟩, hy_eq', hz_eq⟩ := Ah.mem_graph_iff.mp <|
    (isSelfAdjoint_rpow hA hA_nn (1 / 2)).isClosed.mem_of_tendsto
      ((tendsto_spectralProj_Icc hT y).prodMk_nhds hz)
      (Eventually.of_forall fun _ ↦ Ah.mem_graph_iff.mpr ⟨_, rfl, rfl⟩)
  dsimp only at hy_eq' hz_eq; have hy_dom : y ∈ Ah.domain := hy_eq' ▸ hy'
  refine ⟨hy_dom, ?_⟩
  rw [show Ah ⟨y, hy_dom⟩ = z from
    (congrArg Ah (Subtype.ext hy_eq'.symm : (⟨y, hy_dom⟩ : Ah.domain) = ⟨y', hy'⟩)).trans hz_eq]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  refine le_of_tendsto (hz.norm.pow 2) (Eventually.of_forall fun n ↦ ?_)
  have hmeas_le : (P.diag x).real (In n) ≤ ‖x‖ ^ 2 := by
    rw [← P.diag_real_univ]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Set.subset_univ _))
  exact ((le_inv_mul_iff₀ hc₁).mpr ((hB_est n measurableSet_Icc Subset.rfl).2.trans
    (mul_le_mul_of_nonneg_left hmeas_le hM₀.le))).trans_eq (by ring)

/-- **Weighted `D(A^{1/2})` bound for `R`:** `R` maps `H` into `D(A^{1/2})`. -/
theorem reducedResolvent_mem_rpow_half_domain {T A : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom : T.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {e₀ Δ₀ c₁ C₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hc₁ : 0 < c₁) (hgap : T.HasSpectralGapAt hT e₀ Δ₀)
    (hcoer : ∀ u : T.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2) (x : H) :
    ∃ hx : T.reducedResolvent hT e₀ Δ₀ x ∈ (A.rpow hA hA_nn (1 / 2)).domain,
      ‖A.rpow hA hA_nn (1 / 2) ⟨T.reducedResolvent hT e₀ Δ₀ x, hx⟩‖ ≤
        Real.sqrt (c₁⁻¹ * (1 + max (e₀ + C₁) 0 * Δ₀⁻¹)) * Δ₀ ^ (-(1 / 2 : ℝ)) * ‖x‖ := by
  set R := T.reducedResolvent hT e₀ Δ₀; set S := R ^ (1 / 2 : ℝ)
  have hSR : S (S x) = R x := by
    have hmul : S * S = R := by
      dsimp [S]; rw [← CFC.sqrt_eq_rpow (a := R)]
      exact CFC.sqrt_mul_sqrt_self R (reducedResolvent_nonneg hT e₀ Δ₀)
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul x
  obtain ⟨hxS, hbdS⟩ := rpow_half_reducedResolvent_mem_rpow_half_domain hT hA hA_nn hdom hΔ₀ hc₁
    hgap hcoer (S x)
  refine ⟨hSR ▸ hxS, ?_⟩
  rw [show (⟨R x, hSR ▸ hxS⟩ : (A.rpow hA hA_nn (1 / 2)).domain) = ⟨S (S x), hxS⟩ from
    Subtype.ext hSR.symm]
  exact hbdS.trans ((mul_le_mul_of_nonneg_left ((S.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_rpow_half_reducedResolvent_le hT hΔ₀ hgap) (norm_nonneg x)))
    (Real.sqrt_nonneg _)).trans_eq (by ring))

/-- **Weighted `D(A^{1/2}) → D(A^{1/2})` and `A^{1/2} R A^{1/2}` bounds.** -/
theorem reducedResolvent_rpow_half_mem_rpow_half_domain {T A : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hA : IsSelfAdjoint A) (hA_nn : A.IsNonnegative)
    (hdom : T.domain ≤ (A.rpow hA hA_nn (1 / 2)).domain)
    {e₀ Δ₀ c₁ C₁ : ℝ} (hΔ₀ : 0 < Δ₀) (hc₁ : 0 < c₁) (hgap : T.HasSpectralGapAt hT e₀ Δ₀)
    (hcoer : ∀ u : T.domain, c₁ * ‖A.rpow hA hA_nn (1 / 2) ⟨(u : H), hdom u.2⟩‖ ^ 2 ≤
      (⟪(u : H), T u⟫_ℂ).re + C₁ * ‖(u : H)‖ ^ 2)
    (u : (A.rpow hA hA_nn (1 / 2)).domain) :
    let R := T.reducedResolvent hT e₀ Δ₀; let Ah := A.rpow hA hA_nn (1 / 2)
    let M := c₁⁻¹ * (1 + max (e₀ + C₁) 0 * Δ₀⁻¹)
    ‖(R ^ (1 / 2 : ℝ)) (Ah u)‖ ≤ Real.sqrt M * ‖(u : H)‖ ∧
      ∃ hx : R (Ah u) ∈ Ah.domain, ‖Ah ⟨R (Ah u), hx⟩‖ ≤ M * ‖(u : H)‖ := by
  intro R Ah M; set S := R ^ (1 / 2 : ℝ)
  have hS_sa : IsSelfAdjoint S := by
    dsimp [S]; rw [rpow_half_reducedResolvent_eq hT hΔ₀]
    change star ((T.spectralPVM hT).integral _) = _; rw [← map_star]; congr 1; ext r
    rw [BoundedBorelFunction.star_apply, reducedResolventSqrtSymbol_apply]; split_ifs <;> simp
  have hS_bd : ‖S (Ah u)‖ ≤ Real.sqrt M * ‖(u : H)‖ := by
    by_cases hz : S (Ah u) = 0
    · rw [hz, norm_zero]; positivity
    · obtain ⟨hSz, hbdz⟩ := rpow_half_reducedResolvent_mem_rpow_half_domain hT hA hA_nn hdom hΔ₀
        hc₁ hgap hcoer (S (Ah u))
      have hsq : ‖S (Ah u)‖ ^ 2 ≤ Real.sqrt M * ‖S (Ah u)‖ * ‖(u : H)‖ := by
        rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), RCLike.re_to_complex,
          ← clm_inner_symm hS_sa (S (Ah u)) (Ah u)]
        rw [← (isSelfAdjoint_rpow hA hA_nn (1 / 2)).isFormalAdjoint ⟨S (S (Ah u)), hSz⟩ u]
        exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans
          ((norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hbdz (norm_nonneg _))))
      exact le_of_mul_le_mul_left (by nlinarith : ‖S (Ah u)‖ * ‖S (Ah u)‖ ≤
        ‖S (Ah u)‖ * (Real.sqrt M * ‖(u : H)‖)) (norm_pos_iff.mpr hz)
  have hSR : S (S (Ah u)) = R (Ah u) := by
    have hmul : S * S = R := by
      dsimp [S]; rw [← CFC.sqrt_eq_rpow (a := R)]
      exact CFC.sqrt_mul_sqrt_self R (reducedResolvent_nonneg hT e₀ Δ₀)
    simpa [mul_apply_eq_comp] using DFunLike.congr_fun hmul (Ah u)
  obtain ⟨hSz, hbdz⟩ := rpow_half_reducedResolvent_mem_rpow_half_domain hT hA hA_nn hdom hΔ₀ hc₁
    hgap hcoer (S (Ah u))
  refine ⟨hS_bd, hSR ▸ hSz, ?_⟩
  rw [show (⟨R (Ah u), hSR ▸ hSz⟩ : Ah.domain) = ⟨S (S (Ah u)), hSz⟩ from Subtype.ext hSR.symm]
  exact hbdz.trans ((mul_le_mul_of_nonneg_left hS_bd (Real.sqrt_nonneg _)).trans_eq
    (by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]))

/-- **Weighted `D(A)` operator-domain bound for `R`.** -/
theorem norm_apply_reducedResolvent_le_of_op_bound {T A : H →ₗ.[ℂ] H}
    (hT : IsSelfAdjoint T) (hdom : T.domain ≤ A.domain)
    {e₀ Δ₀ C₂ : ℝ} (hΔ₀ : 0 < Δ₀) (hC₂ : 0 ≤ C₂) (hgap : T.HasSpectralGapAt hT e₀ Δ₀)
    (hop : ∀ u : T.domain, ‖A ⟨(u : H), hdom u.2⟩‖ ≤ C₂ * (‖T u‖ + ‖(u : H)‖)) (x : H) :
    ∃ hx : T.reducedResolvent hT e₀ Δ₀ x ∈ A.domain,
      ‖A ⟨T.reducedResolvent hT e₀ Δ₀ x, hx⟩‖ ≤ C₂ * (1 + (|e₀| + 1) * Δ₀⁻¹) * ‖x‖ := by
  set R := T.reducedResolvent hT e₀ Δ₀
  set Q₀ : H →L[ℂ] H := 1 - (T.spectralPVM hT).proj {e₀} (measurableSet_singleton e₀)
  have hRx_T : R x ∈ T.domain := reducedResolvent_mem_domain hT hΔ₀ hgap x
  refine ⟨hdom hRx_T, (hop ⟨R x, hRx_T⟩).trans ?_⟩
  have hQ₀_le : ‖Q₀ x‖ ≤ ‖x‖ := by
    rw [show Q₀ = (T.spectralPVM hT).proj ({e₀}ᶜ) (measurableSet_singleton e₀).compl from
      ((T.spectralPVM hT).proj_compl {e₀} (measurableSet_singleton e₀)).symm]
    exact (T.spectralPVM hT).norm_proj_apply_le _ _ x
  have hR_le : ‖R x‖ ≤ Δ₀⁻¹ * ‖x‖ := (R.le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (norm_reducedResolvent_le hT hΔ₀ hgap) (norm_nonneg x))
  have hTR_le : ‖T ⟨R x, hRx_T⟩‖ ≤ ‖x‖ + |e₀| * Δ₀⁻¹ * ‖x‖ := by
    rw [eq_add_of_sub_eq (apply_reducedResolvent_sub_smul hT hΔ₀ hgap x)]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact (add_le_add hQ₀_le (mul_le_mul_of_nonneg_left hR_le (abs_nonneg e₀))).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left (add_le_add hTR_le hR_le) hC₂).trans_eq (by ring)

end ReducedResolvent

end LinearPMap

end
