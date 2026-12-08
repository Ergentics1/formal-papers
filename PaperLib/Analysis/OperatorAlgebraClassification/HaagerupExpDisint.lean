/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupModDisint

/-!
# Haagerup Generator and Exponential Disintegration

This module extends `haagerupDisint` to continuous functional calculus (`unitaryRep`), operator
exponentials (`NormedSpace.exp`), and the Haagerup generators (`haagerupB`, `haagerupA`,
`haagerupH`, `haagerupV`) on fibers `fiberSubspace sk x`. It also provides Riemann-sum convergence
and commutativity results for `haagerupExp` with central projections (`lpDiagConst`).
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section HaagerupGenDisint

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

private lemma unitCircle_norm' (z : UnitCircle) : ‖z.1‖ = 1 := by
  simp

private noncomputable def cutoffArgCircle (m : ℕ) : C(UnitCircle, ℂ) :=
  ⟨fun z ↦ ((min (1 : ℝ) (((m : ℝ) + 1) * ‖z.1 - 1‖) : ℝ) : ℂ) *
      ((Real.pi + Complex.arg (-z.1) : ℝ) : ℂ), by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hz : z.1 = 1
    · rw [Metric.continuousAt_iff]; intro ε hε
      refine ⟨ε / (2 * Real.pi * ((m : ℝ) + 1) + 1), by positivity, fun w hw ↦ ?_⟩
      rw [hz, sub_self, norm_zero, mul_zero, min_eq_right zero_le_one, Complex.ofReal_zero,
        zero_mul, dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (le_min zero_le_one (by positivity))]
      have harg_bd : |Real.pi + Complex.arg (-w.1)| ≤ 2 * Real.pi := by
        have hlo := Complex.neg_pi_lt_arg (-w.1)
        have hhi := Complex.arg_le_pi (-w.1)
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hdw : ‖w.1 - 1‖ < ε / (2 * Real.pi * ((m : ℝ) + 1) + 1) := by
        simpa [Subtype.dist_eq, dist_eq_norm, hz] using hw
      calc min 1 (((m : ℝ) + 1) * ‖w.1 - 1‖) * |Real.pi + Complex.arg (-w.1)|
          ≤ (((m : ℝ) + 1) * ‖w.1 - 1‖) * (2 * Real.pi) :=
            mul_le_mul (min_le_right _ _) harg_bd (abs_nonneg _) (by positivity)
        _ = (2 * Real.pi * ((m : ℝ) + 1)) * ‖w.1 - 1‖ := by ring
        _ ≤ (2 * Real.pi * ((m : ℝ) + 1) + 1) * ‖w.1 - 1‖ := by
            gcongr; linarith
        _ < (2 * Real.pi * ((m : ℝ) + 1) + 1) * (ε / (2 * Real.pi * ((m : ℝ) + 1) + 1)) :=
            mul_lt_mul_of_pos_left hdw (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    · have hslit : -z.1 ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        by_cases him : (-z.1).im = 0
        · left
          have hre_sq : (-z.1).re ^ 2 = 1 := by
            have hn := unitCircle_norm' z
            rw [← norm_neg, Complex.norm_def, Real.sqrt_eq_iff_eq_sq (Complex.normSq_nonneg _)
              zero_le_one, one_pow, Complex.normSq_apply, him, mul_zero, add_zero, ← sq] at hn
            exact hn
          have hre_ne : (-z.1).re ≠ -1 := fun h1 ↦ hz <| by
            apply neg_inj.mp; apply Complex.ext <;> simp [h1, him]
          rcases sq_eq_one_iff.mp hre_sq with h1 | h1
          · linarith
          · exact absurd h1 hre_ne
        · right; exact him
      have harg : ContinuousAt (fun w : UnitCircle ↦ Complex.arg (-w.1)) z :=
        (Complex.continuousAt_arg hslit).comp (f := fun w : UnitCircle ↦ -w.1)
          (continuous_neg.comp continuous_subtype_val).continuousAt
      have hamp : Continuous (fun w : UnitCircle ↦
          ((min (1 : ℝ) (((m : ℝ) + 1) * ‖w.1 - 1‖) : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          (continuous_const.min
            (continuous_const.mul (continuous_subtype_val.sub continuous_const).norm))
      exact hamp.continuousAt.mul (Complex.continuous_ofReal.continuousAt.comp
        (continuousAt_const.add harg))⟩

private lemma tendsto_l2_cutoffArgCircle :
    Tendsto (fun m : ℕ ↦
        ∫ z, ‖circleArgSym z - cutoffArgCircle m z‖ ^ 2 ∂circleHaar) atTop (𝓝 0) := by
  have h1_zero : circleHaar ({⟨(1 : ℂ), by simp⟩} : Set UnitCircle) = 0 := by
    change (((ENNReal.ofReal (2 * Real.pi)⁻¹) •
      (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi)))).map
      circleParam) ({⟨(1 : ℂ), by simp⟩} : Set UnitCircle) = 0
    rw [Measure.map_apply continuous_circleParam.measurable (measurableSet_singleton _),
      smul_apply, smul_eq_mul, Measure.restrict_apply
        (continuous_circleParam.measurable (measurableSet_singleton _))]
    have hsub :
        circleParam ⁻¹' {⟨(1 : ℂ), by simp⟩} ∩ Set.Ioc (0 : ℝ) (2 * Real.pi) ⊆
          {2 * Real.pi} := by
      rintro θ ⟨hθ, hlo, hhi⟩
      have hexp : Complex.exp ((θ : ℂ) * Complex.I) = 1 := congrArg Subtype.val hθ
      rw [Complex.exp_eq_one_iff] at hexp
      rcases hexp with ⟨k, hk⟩
      have hreal : θ = k * (2 * Real.pi) := by
        have := congrArg (fun c : ℂ ↦ (c / Complex.I).re) hk
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        simp only [mul_div_cancel_right₀ _ hI, Complex.ofReal_re] at this
        have hR : ((k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) / Complex.I).re =
            (k : ℝ) * (2 * Real.pi) := by
          rw [mul_div_assoc, mul_div_cancel_right₀ _ hI]; norm_cast
        linarith
      have hk1 : k = 1 := by
        have hpi : 0 < 2 * Real.pi := by positivity
        have hk_gt : (0 : ℤ) < k := by exact_mod_cast (by nlinarith : (0 : ℝ) < k)
        have hk_le : k ≤ 1 := by exact_mod_cast (by nlinarith : (k : ℝ) ≤ 1)
        omega
      simp [hreal, hk1]
    rw [measure_mono_null hsub Real.volume_singleton, mul_zero]
  have hae : ∀ᵐ z ∂circleHaar, z ≠ (⟨(1 : ℂ), by simp⟩ : UnitCircle) := by
    rw [ae_iff]; simpa [Set.ofPred_eq_eq_singleton] using h1_zero
  have hconv := tendsto_integral_of_dominated_convergence (μ := circleHaar)
    (bound := fun _ ↦ (16 * Real.pi ^ 2 : ℝ))
    (F := fun m z ↦ ‖circleArgSym z - cutoffArgCircle m z‖ ^ 2)
    (f := fun _ ↦ (0 : ℝ))
    (fun m ↦ ((circleArgSym.measurable.sub
      (cutoffArgCircle m).continuous.measurable).norm.pow_const 2).aestronglyMeasurable)
    (integrable_const _)
    (fun m ↦ ae_of_all _ fun z ↦ by
      have hlo := Complex.neg_pi_lt_arg (-z.1)
      have hhi := Complex.arg_le_pi (-z.1)
      have harg_nn : 0 ≤ Real.pi + Complex.arg (-z.1) := by linarith
      have harg_le : Real.pi + Complex.arg (-z.1) ≤ 2 * Real.pi := by linarith
      have hc1 : ‖circleArgSym z‖ ≤ 2 * Real.pi := by
        rw [circleArgSym_apply, Complex.norm_real, Real.norm_of_nonneg harg_nn]
        exact harg_le
      have hc2 : ‖cutoffArgCircle m z‖ ≤ 2 * Real.pi := by
        dsimp only [cutoffArgCircle, ContinuousMap.coe_mk]
        rw [norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (le_min zero_le_one (by positivity)),
          Real.norm_of_nonneg harg_nn]
        exact (mul_le_mul (min_le_left _ _) harg_le harg_nn zero_le_one).trans_eq (one_mul _)
      have hsub : ‖circleArgSym z - cutoffArgCircle m z‖ ≤ 4 * Real.pi := by
        linarith [norm_sub_le (circleArgSym z) (cutoffArgCircle m z)]
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [norm_nonneg (circleArgSym z - cutoffArgCircle m z), Real.pi_pos])
    (hae.mono fun z hz ↦ by
      have hpos : 0 < ‖z.1 - 1‖ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr fun h1 ↦ hz (Subtype.ext h1))
      obtain ⟨N, hN⟩ := exists_nat_gt (‖z.1 - 1‖⁻¹)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun m hm ↦ ?_
      have hge : 1 ≤ ((m : ℝ) + 1) * ‖z.1 - 1‖ := by
        have h1 : ‖z.1 - 1‖⁻¹ ≤ (m : ℝ) + 1 := by
          have : (N : ℝ) ≤ m := Nat.cast_le.mpr hm; linarith
        simpa [inv_mul_cancel₀ hpos.ne'] using mul_le_mul_of_nonneg_right h1 hpos.le
      simp [cutoffArgCircle, circleArgSym_apply, min_eq_left hge])
  simpa only [integral_zero] using hconv

lemma haagerupDisint_zero (sk : CountableSkeleton K N) (x : CantorSpace) :
    haagerupDisint sk 0 x = 0 :=
  norm_le_zero_iff.mp (by simpa using norm_haagerupDisint_le sk 0 x)

private lemma haagerupDisint_unitaryRep_span (sk : CountableSkeleton K N) (n : ℕ)
    (p : C(UnitCircle, ℂ))
    (hp : p ∈ Submodule.span ℂ (Set.range zpowCircle)) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk
          (unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) p) x =
        unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
          (lpShift_mem_unitary _) p := by
  let uK := lpShift (K := K) (dyadicUnit n)
  have huK : uK ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  have hzpow : ∀ k : ℤ, ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (unitaryRep uK huK (zpowCircle k)) x =
        unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
          (lpShift_mem_unitary _) (zpowCircle k) := fun k ↦ by
    rw [unitaryRep_lpShift_zpow]
    filter_upwards [haagerupDisint_lpShift sk (k • dyadicUnit n)] with x hx
    rw [hx, unitaryRep_lpShift_zpow]
  have hcomm_uK : ∀ (q : C(UnitCircle, ℂ)) (m : ℕ),
      unitaryRep uK huK q * lpDiagConst (sk.z m) =
        lpDiagConst (sk.z m) * unitaryRep uK huK q := by
    intro q m
    let S : Submodule ℂ C(UnitCircle, ℂ) := Submodule.span ℂ (Set.range zpowCircle)
    have hS : ∀ r ∈ S, unitaryRep uK huK r * lpDiagConst (sk.z m) =
        lpDiagConst (sk.z m) * unitaryRep uK huK r := fun r hr ↦ by
      refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_)
        (fun c a _ ha ↦ ?_) hr
      · rintro _ ⟨k, rfl⟩
        rw [unitaryRep_lpShift_zpow]
        exact (lpShift_commute_lpDiagConst _ _).eq
      · rw [map_add, add_mul, mul_add, ha, hb]
      · rw [map_smul, smul_mul_assoc, mul_smul_comm, ha]
    have hcont : Continuous (unitaryRep uK huK) :=
      AddMonoidHomClass.continuous_of_bound (unitaryRep uK huK) 1 fun r ↦ by
        rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ r
    have hL : Continuous (fun r : C(UnitCircle, ℂ) ↦
        unitaryRep uK huK r * lpDiagConst (sk.z m)) := hcont.mul continuous_const
    have hR : Continuous (fun r : C(UnitCircle, ℂ) ↦
        lpDiagConst (sk.z m) * unitaryRep uK huK r) := continuous_const.mul hcont
    exact congrFun (hL.ext_on dense_span_zpowCircle hR hS) q
  induction hp using Submodule.span_induction with
  | mem _ hx =>
      rcases hx with ⟨k, rfl⟩
      exact hzpow k
  | zero =>
      simp_rw [map_zero]
      exact ae_of_all _ fun x ↦ haagerupDisint_zero sk x
  | add a b _ _ ha hb =>
      simp_rw [map_add]
      filter_upwards [ha, hb,
        haagerupDisint_add sk (unitaryRep uK huK a) (unitaryRep uK huK b)
          (hcomm_uK a) (hcomm_uK b)] with x hxa hxb hxadd
      rw [hxadd, hxa, hxb]
  | smul c a _ ha =>
      simp_rw [map_smul]
      filter_upwards [ha, haagerupDisint_smul sk c (unitaryRep uK huK a) (hcomm_uK a)]
        with x hxa hxsm
      rw [hxsm, hxa]

private lemma unitaryRep_lpShift_comm_lpDiagConst (sk : CountableSkeleton K N) (n : ℕ)
    (q : C(UnitCircle, ℂ)) (m : ℕ) :
    unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) q * lpDiagConst (sk.z m) =
      lpDiagConst (sk.z m) *
        unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) q := by
  let uK := lpShift (K := K) (dyadicUnit n)
  have huK : uK ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  let S : Submodule ℂ C(UnitCircle, ℂ) := Submodule.span ℂ (Set.range zpowCircle)
  have hS : ∀ r ∈ S, unitaryRep uK huK r * lpDiagConst (sk.z m) =
      lpDiagConst (sk.z m) * unitaryRep uK huK r := fun r hr ↦ by
    refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_)
      (fun c a _ ha ↦ ?_) hr
    · rintro _ ⟨k, rfl⟩
      rw [unitaryRep_lpShift_zpow]
      exact (lpShift_commute_lpDiagConst _ _).eq
    · rw [map_add, add_mul, mul_add, ha, hb]
    · rw [map_smul, smul_mul_assoc, mul_smul_comm, ha]
  have hcont : Continuous (unitaryRep uK huK) :=
    AddMonoidHomClass.continuous_of_bound (unitaryRep uK huK) 1 fun r ↦ by
      rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le _ r
  have hL : Continuous (fun r : C(UnitCircle, ℂ) ↦
      unitaryRep uK huK r * lpDiagConst (sk.z m)) := hcont.mul continuous_const
  have hR : Continuous (fun r : C(UnitCircle, ℂ) ↦
      lpDiagConst (sk.z m) * unitaryRep uK huK r) := continuous_const.mul hcont
  exact congrFun (hL.ext_on dense_span_zpowCircle hR hS) q

lemma continuous_lpSingle' {E : Type*} [NormedAddCommGroup E]
    (g : DyadicG) : Continuous (lp.single (E := fun _ : DyadicG ↦ E) 2 g) :=
  continuous_iff_continuousAt.mpr fun v₀ ↦ Metric.continuousAt_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun v hv ↦ by
      rw [dist_eq_norm, ← lp.single_sub, lp.norm_single (by norm_num)]
      simpa [dist_eq_norm] using hv⟩

lemma haagerupSpace_ext_single_basis' {sk : CountableSkeleton K N} {x : CantorSpace}
    {L₁ L₂ : HaagerupSpace (fiberSubspace sk x) →L[ℂ] HaagerupSpace (fiberSubspace sk x)}
    (h : ∀ (g : DyadicG) (m : ℕ),
      L₁ (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
        (fiberSpanVec sk x (Finsupp.single m 1))) =
      L₂ (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
        (fiberSpanVec sk x (Finsupp.single m 1)))) :
    L₁ = L₂ := by
  have hrat : ∀ (g : DyadicG) (f : ℕ →₀ ℚ × ℚ),
      L₁ (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) =
      L₂ (lp.single 2 g (fiberSpanVec sk x (ratToComplexFinsupp f))) := fun g f ↦ by
    rw [fiberSpanVec_eq_sum (ratToComplexFinsupp f)]
    induction (ratToComplexFinsupp f).support using Finset.induction_on with
    | empty => simp
    | @insert m s hms ih =>
        rw [Finset.sum_insert hms, lp.single_add, map_add, map_add,
          lp.single_smul, map_smul, map_smul, h g m, ih]
  have hw : ∀ (g : DyadicG) (w : fiberSubspace sk x),
      L₁ (lp.single 2 g w) = L₂ (lp.single 2 g w) := fun g w ↦
    DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w
      (isClosed_eq (L₁.continuous.comp (continuous_lpSingle' g))
        (L₂.continuous.comp (continuous_lpSingle' g)))
      (hrat g)
  ext1 ξ
  have h1 : HasSum (fun g : DyadicG ↦ L₁ (lp.single 2 g (ξ g))) (L₁ ξ) :=
    (lp.hasSum_single (p := 2) (by norm_num) ξ).map L₁ L₁.continuous
  have h2 : HasSum (fun g : DyadicG ↦ L₂ (lp.single 2 g (ξ g))) (L₂ ξ) :=
    (lp.hasSum_single (p := 2) (by norm_num) ξ).map L₂ L₂.continuous
  exact h1.unique (h2.congr_fun fun g ↦ hw g (ξ g))

lemma haagerupDisint_unitaryRep (sk : CountableSkeleton K N) (n : ℕ) (f : C(UnitCircle, ℂ)) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk
          (unitaryRep (lpShift (K := K) (dyadicUnit n)) (lpShift_mem_unitary _) f) x =
        unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
          (lpShift_mem_unitary _) f := by
  let uK := lpShift (K := K) (dyadicUnit n)
  have huK : uK ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  have hex : ∀ j : ℕ, ∃ p : C(UnitCircle, ℂ),
      p ∈ Submodule.span ℂ (Set.range zpowCircle) ∧
        ‖p - f‖ < (1 / 4 : ℝ) ^ j := fun j ↦ by
    obtain ⟨p, hp_mem, hp_dist⟩ := Metric.mem_closure_iff.mp
      (dense_span_zpowCircle.closure_eq ▸ Set.mem_univ f) ((1 / 4 : ℝ) ^ j) (by positivity)
    exact ⟨p, hp_mem, by simpa [dist_eq_norm, norm_sub_rev] using hp_dist⟩
  let p : ℕ → C(UnitCircle, ℂ) := fun j ↦ Classical.choose (hex j)
  have hp_mem : ∀ j, p j ∈ Submodule.span ℂ (Set.range zpowCircle) := fun j ↦
    (Classical.choose_spec (hex j)).1
  have hp_bd : ∀ j, ‖p j - f‖ < (1 / 4 : ℝ) ^ j := fun j ↦
    (Classical.choose_spec (hex j)).2
  let T : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K := fun j ↦ unitaryRep uK huK (p j)
  let L : HaagerupSpace K →L[ℂ] HaagerupSpace K := unitaryRep uK huK f
  have hT_bd : ∀ j, ‖T j‖ ≤ ‖f‖ + 1 := fun j ↦ by
    have h1 : ‖T j‖ ≤ ‖p j‖ := NonUnitalStarAlgHom.norm_apply_le _ _
    have h2 : ‖p j‖ ≤ ‖p j - f‖ + ‖f‖ := norm_le_norm_sub_add _ _
    have h3 : (1 / 4 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    linarith [hp_bd j]
  have hfast : ∀ (g : DyadicG) (m j : ℕ),
      ‖(T j - L) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
        ‖sk.v₀ m‖ ^ 2 * (1 / 16 : ℝ) ^ j := fun g m j ↦ by
    have hsub : T j - L = unitaryRep uK huK (p j - f) := (map_sub (unitaryRep uK huK) (p j) f).symm
    have hnorm : ‖T j - L‖ ≤ (1 / 4 : ℝ) ^ j := by
      rw [hsub]; exact (NonUnitalStarAlgHom.norm_apply_le _ _).trans (hp_bd j).le
    have hv : ‖lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m)‖ = ‖sk.v₀ m‖ := by
      rw [lp.norm_single (by norm_num)]
    calc ‖(T j - L) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2
        ≤ (‖T j - L‖ * ‖lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m)‖) ^ 2 := by
          gcongr; exact ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((1 / 4 : ℝ) ^ j * ‖sk.v₀ m‖) ^ 2 := by
          rw [hv]; gcongr
      _ = ‖sk.v₀ m‖ ^ 2 * (1 / 16 : ℝ) ^ j := by
          rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, mul_comm]
          congr 1; norm_num
  have hsot := ae_haagerupDisint_sot_tendsto sk T L
    (fun j m ↦ unitaryRep_lpShift_comm_lpDiagConst sk n (p j) m)
    (fun m ↦ unitaryRep_lpShift_comm_lpDiagConst sk n f m)
    (‖f‖ + 1) (by positivity) hT_bd
    (fun _ m ↦ ‖sk.v₀ m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hfast
  have hsp := ae_all_iff.mpr fun j ↦ haagerupDisint_unitaryRep_span sk n (p j) (hp_mem j)
  filter_upwards [hsot, hsp] with x hxsot hxsp
  ext1 u
  have h1 : Tendsto (fun j ↦ haagerupDisint sk (T j) x u) atTop
      (𝓝 (haagerupDisint sk L x u)) := hxsot u
  have h2 : Tendsto (fun j ↦
      unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
        (lpShift_mem_unitary _) (p j) u) atTop
      (𝓝 (unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
        (lpShift_mem_unitary _) f u)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ))
        (by norm_num) (by norm_num)).mul_const ‖u‖)
      (fun _ ↦ norm_nonneg _) fun j ↦ ?_
    rw [← sub_apply, ← map_sub]
    calc ‖unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
            (lpShift_mem_unitary _) (p j - f) u‖
        ≤ ‖unitaryRep (lpShift (K := fiberSubspace sk x) (dyadicUnit n))
            (lpShift_mem_unitary _) (p j - f)‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖p j - f‖ * ‖u‖ := by gcongr; exact NonUnitalStarAlgHom.norm_apply_le _ _
      _ ≤ (1 / 4 : ℝ) ^ j * ‖u‖ := by gcongr; exact (hp_bd j).le
      _ = (4 ^ j)⁻¹ * ‖u‖ := by rw [one_div, inv_pow]
  exact tendsto_nhds_unique (h1.congr fun j ↦ by rw [hxsp j]) h2

private lemma projValMeasure_norm_integral_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E]
    (u : E →L[ℂ] E) (hu : u ∈ unitary (E →L[ℂ] E))
    (f g : BoundedBorelFunction UnitCircle) (ξ : E) :
    ‖(unitaryBorel u hu f - unitaryBorel u hu g) ξ‖ ^ 2 =
      ∫ z, ‖f z - g z‖ ^ 2
        ∂((ProjValMeasure.ofRepresentation (unitaryRep u hu)).diag ξ) := by
  set P := ProjValMeasure.ofRepresentation (unitaryRep u hu)
  have hsub : (unitaryBorel u hu f - unitaryBorel u hu g) ξ =
      (unitaryBorel u hu (f - g)) ξ := by rw [map_sub]
  rw [hsub]
  have hin : ⟪(unitaryBorel u hu (f - g)) ξ, (unitaryBorel u hu (f - g)) ξ⟫_ℂ =
      ∫ z, ((‖f z - g z‖ ^ 2 : ℝ) : ℂ) ∂(P.diag ξ) := by
    calc ⟪(unitaryBorel u hu (f - g)) ξ, (unitaryBorel u hu (f - g)) ξ⟫_ℂ
        = ⟪ξ, (ContinuousLinearMap.adjoint (unitaryBorel u hu (f - g)) *
            unitaryBorel u hu (f - g)) ξ⟫_ℂ := by
          rw [mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪ξ, (star (unitaryBorel u hu (f - g)) * unitaryBorel u hu (f - g)) ξ⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint]
      _ = ⟪ξ, unitaryBorel u hu (star (f - g) * (f - g)) ξ⟫_ℂ := by
          rw [← map_star, ← map_mul]
      _ = ⟪ξ, P.integral (star (f - g) * (f - g)) ξ⟫_ℂ := by
          dsimp only [P]
          rw [ProjValMeasure.integral_ofRepresentation]; rfl
      _ = ∫ z, (star (f - g) * (f - g)) z ∂(P.diag ξ) :=
          (ProjValMeasure.integral_diag_eq_inner_integral P _ ξ).symm
      _ = ∫ z, ((‖f z - g z‖ ^ 2 : ℝ) : ℂ) ∂(P.diag ξ) := by
          congr 1; ext z
          change ((starRingEnd ℂ) (f z - g z)) * (f z - g z) = ((‖f z - g z‖ ^ 2 : ℝ) : ℂ)
          rw [Complex.conj_mul']; push_cast; rfl
  have hre := congrArg Complex.re hin
  have hL : ‖(unitaryBorel u hu (f - g)) ξ‖ ^ 2 =
      (⟪(unitaryBorel u hu (f - g)) ξ, (unitaryBorel u hu (f - g)) ξ⟫_ℂ).re := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hR : (∫ z, ((‖f z - g z‖ ^ 2 : ℝ) : ℂ) ∂(P.diag ξ)).re =
      ∫ z, ‖f z - g z‖ ^ 2 ∂(P.diag ξ) := by
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hL, hre, hR]

lemma haagerupDisint_haagerupB (sk : CountableSkeleton K N) (n : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (haagerupB (K := K) n) x = haagerupB (K := fiberSubspace sk x) n := by
  let uK := lpShift (K := K) (dyadicUnit n)
  have huK : uK ∈ unitary (HaagerupSpace K →L[ℂ] HaagerupSpace K) := lpShift_mem_unitary _
  have hex : ∀ j : ℕ, ∃ m : ℕ,
      ∫ z, ‖circleArgSym z - cutoffArgCircle m z‖ ^ 2 ∂circleHaar ≤
        (1 / 16 : ℝ) ^ j := fun j ↦ by
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp tendsto_l2_cutoffArgCircle
      ((1 / 16 : ℝ) ^ j) (by positivity)
    have h1 := hN₀ N₀ le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)] at h1
    exact ⟨N₀, h1.le⟩
  let M : ℕ → ℕ := fun j ↦ Classical.choose (hex j)
  have hM : ∀ j,
      ∫ z, ‖circleArgSym z - cutoffArgCircle (M j) z‖ ^ 2 ∂circleHaar ≤
        (1 / 16 : ℝ) ^ j :=
    fun j ↦ Classical.choose_spec (hex j)
  let T : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K :=
    fun j ↦ unitaryRep uK huK (cutoffArgCircle (M j))
  have hT_bd : ∀ j, ‖T j‖ ≤ 2 * Real.pi := fun j ↦ by
    refine (NonUnitalStarAlgHom.norm_apply_le (unitaryRep uK huK) _).trans ?_
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun z ↦ ?_
    dsimp only [cutoffArgCircle, ContinuousMap.coe_mk]
    have hlo := Complex.neg_pi_lt_arg (-z.1)
    have hhi := Complex.arg_le_pi (-z.1)
    have harg_nn : 0 ≤ Real.pi + Complex.arg (-z.1) := by linarith
    have harg_le : Real.pi + Complex.arg (-z.1) ≤ 2 * Real.pi := by linarith
    rw [norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (le_min zero_le_one (by positivity)), Real.norm_of_nonneg harg_nn]
    exact (mul_le_mul (min_le_left _ _) harg_le harg_nn zero_le_one).trans_eq (one_mul _)
  have hfast : ∀ (g : DyadicG) (m j : ℕ),
      ‖(T j - haagerupB (K := K) n)
          (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
        ‖sk.v₀ m‖ ^ 2 * (1 / 16 : ℝ) ^ j := fun g m j ↦ by
    have hT_eq : T j = unitaryBorel uK huK (BoundedBorelFunction.ofContinuousMap
        (cutoffArgCircle (M j))) := by
      change (unitaryRep uK huK (cutoffArgCircle (M j))) =
        (unitaryRep uK huK).representationBorelOperator (BoundedBorelFunction.ofContinuousMap
          (cutoffArgCircle (M j)))
      rw [StarAlgHom.representationBorelOperator_ofContinuousMap]
    rw [hT_eq, haagerupB_def, unitaryLog_def, projValMeasure_norm_integral_sub_sq,
      projValMeasure_diag_lpShift_single, integral_smul_measure,
      ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    have hsym : ∀ z : UnitCircle,
        ‖BoundedBorelFunction.ofContinuousMap (cutoffArgCircle (M j)) z - circleArgSym z‖ ^ 2 =
          ‖circleArgSym z - cutoffArgCircle (M j) z‖ ^ 2 := fun z ↦ by
      rw [BoundedBorelFunction.ofContinuousMap_apply, norm_sub_rev]
    simp_rw [hsym]
    exact mul_le_mul_of_nonneg_left (hM j) (sq_nonneg _)
  have hsot := ae_haagerupDisint_sot_tendsto sk T (haagerupB (K := K) n)
    (fun j m ↦ unitaryRep_lpShift_comm_lpDiagConst sk n (cutoffArgCircle (M j)) m)
    (fun m ↦ (haagerupB_comm_lpDiagConst n (sk.z m)).symm)
    (2 * Real.pi) (by positivity) hT_bd
    (fun _ m ↦ ‖sk.v₀ m‖ ^ 2) (fun _ _ ↦ sq_nonneg _) hfast
  have hrep := ae_all_iff.mpr fun j ↦ haagerupDisint_unitaryRep sk n (cutoffArgCircle (M j))
  filter_upwards [hsot, hrep] with x hxsot hxrep
  refine haagerupSpace_ext_single_basis' fun g m ↦ ?_
  let ux := lpShift (K := fiberSubspace sk x) (dyadicUnit n)
  have hux : ux ∈ unitary (HaagerupSpace (fiberSubspace sk x) →L[ℂ]
      HaagerupSpace (fiberSubspace sk x)) := lpShift_mem_unitary _
  let v := fiberSpanVec sk x (Finsupp.single m 1)
  have h1 : Tendsto (fun j ↦ haagerupDisint sk (T j) x (lp.single 2 g v)) atTop
      (𝓝 (haagerupDisint sk (haagerupB (K := K) n) x (lp.single 2 g v))) :=
    hxsot (lp.single 2 g v)
  have h2 : Tendsto (fun j ↦
      unitaryRep ux hux (cutoffArgCircle (M j)) (lp.single 2 g v)) atTop
      (𝓝 (haagerupB (K := fiberSubspace sk x) n (lp.single 2 g v))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsq_tend : Tendsto (fun j ↦
        ‖(unitaryRep ux hux (cutoffArgCircle (M j)) -
          haagerupB (K := fiberSubspace sk x) n) (lp.single 2 g v)‖ ^ 2) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 16 : ℝ))
          (by norm_num) (by norm_num)).const_mul (‖v‖ ^ 2)) (fun _ ↦ sq_nonneg _) fun j ↦ ?_
      have hT_eq : unitaryRep ux hux (cutoffArgCircle (M j)) =
          unitaryBorel ux hux (BoundedBorelFunction.ofContinuousMap (cutoffArgCircle (M j))) := by
        change unitaryRep ux hux (cutoffArgCircle (M j)) =
          (unitaryRep ux hux).representationBorelOperator (BoundedBorelFunction.ofContinuousMap
            (cutoffArgCircle (M j)))
        rw [StarAlgHom.representationBorelOperator_ofContinuousMap]
      rw [hT_eq, haagerupB_def, unitaryLog_def, projValMeasure_norm_integral_sub_sq,
        projValMeasure_diag_lpShift_single, integral_smul_measure,
        ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
      have hsym : ∀ z : UnitCircle,
          ‖BoundedBorelFunction.ofContinuousMap (cutoffArgCircle (M j)) z -
            circleArgSym z‖ ^ 2 =
            ‖circleArgSym z - cutoffArgCircle (M j) z‖ ^ 2 := fun z ↦ by
        rw [BoundedBorelFunction.ofContinuousMap_apply, norm_sub_rev]
      simp_rw [hsym]
      have hle := mul_le_mul_of_nonneg_left (hM j) (sq_nonneg ‖v‖)
      simp only [one_div, inv_pow] at hle
      exact hle
    have hsqrt := (Continuous.continuousAt Real.continuous_sqrt).tendsto.comp hsq_tend
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr (fun j ↦ by
      dsimp only [Function.comp_apply]
      rw [Real.sqrt_sq (norm_nonneg _), sub_apply])
  exact tendsto_nhds_unique (h1.congr fun j ↦ by rw [hxrep j]) h2

lemma haagerupDisint_haagerupA (sk : CountableSkeleton K N) (n : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (haagerupA (K := K) n) x = haagerupA (K := fiberSubspace sk x) n := by
  have hsm := haagerupDisint_smul sk (((2 : ℝ) ^ n : ℝ) : ℂ) (haagerupB (K := K) n)
    (fun m ↦ (haagerupB_comm_lpDiagConst n (sk.z m)).symm)
  filter_upwards [hsm, haagerupDisint_haagerupB sk n] with x hxsm hxb
  rw [haagerupA_def, hxsm, hxb, haagerupA_def]

lemma haagerupDisint_exp (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA_comm : ∀ m, A * lpDiagConst (sk.z m) = lpDiagConst (sk.z m) * A) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (NormedSpace.exp A) x =
        NormedSpace.exp (haagerupDisint sk A x) := by
  let S : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K := fun M ↦
    ∑ k ∈ Finset.range M, ((Nat.factorial k : ℂ)⁻¹) • (A ^ k)
  have hpow_comm : ∀ k m, (A ^ k) * lpDiagConst (sk.z m) = lpDiagConst (sk.z m) * (A ^ k) :=
    fun k m ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, mul_assoc, hA_comm m, ← mul_assoc, ih, mul_assoc]
  have hS_comm : ∀ M m, S M * lpDiagConst (sk.z m) = lpDiagConst (sk.z m) * S M := fun M m ↦ by
    induction M with
    | zero => simp [S]
    | succ M ih =>
        rw [show S (M + 1) = S M + ((Nat.factorial M : ℂ)⁻¹) • (A ^ M) from
          Finset.sum_range_succ _ M,
          add_mul, mul_add, ih, smul_mul_assoc, mul_smul_comm, hpow_comm M m]
  have hexp_comm : ∀ m,
      NormedSpace.exp A * lpDiagConst (sk.z m) = lpDiagConst (sk.z m) * NormedSpace.exp A :=
    fun m ↦ by
    have hL : Tendsto (fun M ↦ S M * lpDiagConst (sk.z m)) atTop
        (𝓝 (NormedSpace.exp A * lpDiagConst (sk.z m))) := by
      have ht : Tendsto S atTop (𝓝 (NormedSpace.exp A)) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        simpa only [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
      exact ht.mul tendsto_const_nhds
    have hR : Tendsto (fun M ↦ lpDiagConst (sk.z m) * S M) atTop
        (𝓝 (lpDiagConst (sk.z m) * NormedSpace.exp A)) := by
      have ht : Tendsto S atTop (𝓝 (NormedSpace.exp A)) := by
        rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
        simpa only [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
      exact tendsto_const_nhds.mul ht
    exact tendsto_nhds_unique (hL.congr fun M ↦ hS_comm M m) hR
  have hpow_ae : ∀ k : ℕ, ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (A ^ k) x = (haagerupDisint sk A x) ^ k := fun k ↦ by
    induction k with
    | zero => simpa using haagerupDisint_one sk
    | succ k ih =>
        filter_upwards [ih, haagerupDisint_mul sk A (A ^ k) hA_comm (hpow_comm k)] with x hx1 hx2
        rw [pow_succ', pow_succ', hx2, hx1]
  have hS_ae : ∀ M : ℕ, ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (S M) x =
        ∑ k ∈ Finset.range M,
          ((Nat.factorial k : ℂ)⁻¹) • ((haagerupDisint sk A x) ^ k) :=
    fun M ↦ by
    induction M with
    | zero =>
        simp only [S, Finset.range_zero, Finset.sum_empty]
        exact ae_of_all _ fun x ↦ haagerupDisint_zero sk x
    | succ M ih =>
        have hterm_comm : ∀ m,
            (((Nat.factorial M : ℂ)⁻¹) • (A ^ M)) * lpDiagConst (sk.z m) =
            lpDiagConst (sk.z m) * (((Nat.factorial M : ℂ)⁻¹) • (A ^ M)) := fun m ↦ by
          rw [smul_mul_assoc, mul_smul_comm, hpow_comm M m]
        filter_upwards [ih, hpow_ae M,
          haagerupDisint_add sk (S M) (((Nat.factorial M : ℂ)⁻¹) • (A ^ M))
            (hS_comm M) hterm_comm,
          haagerupDisint_smul sk ((Nat.factorial M : ℂ)⁻¹) (A ^ M) (hpow_comm M)]
          with x hx_ih hx_pow hx_add hx_sm
        have hSM1 : S (M + 1) = S M + ((Nat.factorial M : ℂ)⁻¹) • (A ^ M) :=
          Finset.sum_range_succ _ M
        rw [hSM1, hx_add, hx_ih, hx_sm, hx_pow, Finset.sum_range_succ]
  have hdiff_norm : ∀ M : ℕ, ∀ᵐ x ∂skMeasure sk,
      ‖haagerupDisint sk (NormedSpace.exp A) x - haagerupDisint sk (S M) x‖ ≤
        ‖NormedSpace.exp A - S M‖ := fun M ↦ by
    filter_upwards [haagerupDisint_sub sk (NormedSpace.exp A) (S M) hexp_comm (hS_comm M)]
      with x hsub
    rw [← hsub]
    exact norm_haagerupDisint_le sk _ x
  filter_upwards [ae_all_iff.mpr hS_ae, ae_all_iff.mpr hdiff_norm] with x hxS hxdiff
  have hlim_global : Tendsto (fun M ↦ ‖NormedSpace.exp A - S M‖) atTop (𝓝 0) := by
    have ht : Tendsto S atTop (𝓝 (NormedSpace.exp A)) := by
      rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
      simpa only [NormedSpace.expSeries_apply_eq] using
        (NormedSpace.expSeries_summable (𝕂 := ℂ) A).hasSum.tendsto_sum_nat
    simpa [norm_sub_rev] using tendsto_iff_norm_sub_tendsto_zero.mp ht
  have hlim_LHS : Tendsto (fun M ↦ haagerupDisint sk (S M) x) atTop
      (𝓝 (haagerupDisint sk (NormedSpace.exp A) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_global
      (fun _ ↦ norm_nonneg _) fun M ↦ ?_
    rw [norm_sub_rev]; exact hxdiff M
  have hlim_RHS : Tendsto (fun M ↦ haagerupDisint sk (S M) x) atTop
      (𝓝 (NormedSpace.exp (haagerupDisint sk A x))) := by
    simp_rw [hxS]
    rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
    simpa only [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_summable (𝕂 := ℂ) (haagerupDisint sk A x)).hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hlim_LHS hlim_RHS

lemma haagerupDisint_haagerupH (sk : CountableSkeleton K N) (n : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (haagerupH (K := K) n) x = haagerupH (K := fiberSubspace sk x) n := by
  have hexp := haagerupDisint_exp sk (((-(2⁻¹ : ℝ) : ℝ) : ℂ) • haagerupA (K := K) n)
    (fun m ↦ by
      rw [smul_mul_assoc, mul_smul_comm, (haagerupA_comm_lpDiagConst n (sk.z m)).symm.eq])
  have hsm := haagerupDisint_smul sk (((-(2⁻¹ : ℝ) : ℝ) : ℂ)) (haagerupA (K := K) n)
    (fun m ↦ (haagerupA_comm_lpDiagConst n (sk.z m)).symm)
  filter_upwards [hexp, hsm, haagerupDisint_haagerupA sk n] with x hxe hxsm hxa
  rw [haagerupH_def, hxe, hxsm, hxa, haagerupH_def]

lemma ae_disintOp_U_mod_real (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω) (t : ℝ) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        disintOp sk (U_mod t) x = fiberDelta (disintOp sk H_mod x) hx_sa t := by
  intro H_mod U_mod
  have hU_comm : ∀ s n, U_mod s * sk.z n = sk.z n * U_mod s := fun s n ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem n)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent n a ha).symm)
      (sk.hz_proj n).isSelfAdjoint s).symm
  have hex : ∀ j : ℕ, ∃ q : ℚ, |(q : ℝ) - t| < (1 / 4 : ℝ) ^ j ∧
      ∀ m ≤ j, ‖U_mod (q : ℝ) (sk.v₀ m) - U_mod t (sk.v₀ m)‖ < (1 / 4 : ℝ) ^ j :=
    fun j ↦ by
    let Φ : ℝ → ℝ × (Fin (j + 1) → K) := fun s ↦ (s, fun m ↦ U_mod s (sk.v₀ m.1))
    have hΦ_cont : Continuous Φ := continuous_id.prodMk
      (continuous_pi fun m ↦ tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep (sk.v₀ m.1))
    have hopen : IsOpen (Φ ⁻¹' Metric.ball (Φ t) ((1 / 4 : ℝ) ^ j)) :=
      Metric.isOpen_ball.preimage hΦ_cont
    have ht_mem : t ∈ Φ ⁻¹' Metric.ball (Φ t) ((1 / 4 : ℝ) ^ j) :=
      Metric.mem_ball_self (by positivity)
    obtain ⟨q, hqt⟩ := Rat.denseRange_cast.exists_mem_open hopen ⟨t, ht_mem⟩
    have hdist : dist (Φ (q : ℝ)) (Φ t) < (1 / 4 : ℝ) ^ j := hqt
    rw [Prod.dist_eq] at hdist
    refine ⟨q, lt_of_le_of_lt (le_max_left _ _) hdist, fun m hm ↦ ?_⟩
    have h2 := (dist_pi_lt_iff (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ j)).mp
      (lt_of_le_of_lt (le_max_right _ _) hdist) ⟨m, Nat.lt_succ_of_le hm⟩
    simpa [Φ, dist_eq_norm] using h2
  let q : ℕ → ℚ := fun j ↦ Classical.choose (hex j)
  have hqt : ∀ j, |(q j : ℝ) - t| < (1 / 4 : ℝ) ^ j :=
    fun j ↦ (Classical.choose_spec (hex j)).1
  have hqv : ∀ j m, m ≤ j →
      ‖U_mod (q j : ℝ) (sk.v₀ m) - U_mod t (sk.v₀ m)‖ < (1 / 4 : ℝ) ^ j :=
    fun j m hm ↦ (Classical.choose_spec (hex j)).2 m hm
  have hqt_lim : Tendsto (fun j ↦ (q j : ℝ)) atTop (𝓝 t) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 4 : ℝ)) (by norm_num) (by norm_num))
      (fun _ ↦ norm_nonneg _) fun j ↦ (hqt j).le
  have hsot := ae_disintOp_sot_tendsto sk (fun j ↦ U_mod (q j : ℝ)) (U_mod t)
    (fun j n ↦ hU_comm (q j : ℝ) n) (fun n ↦ hU_comm t n) 1
    (fun j ↦ tomitaDeltaPow_norm_le N Ω hΩ_cyc hΩ_sep (q j : ℝ))
    (fun _ ↦ 1) (fun _ ↦ zero_le_one) (fun m j hmj ↦ by
      have h1 : ‖(U_mod (q j : ℝ) - U_mod t) (sk.v₀ m)‖ ≤ (1 / 4 : ℝ) ^ j :=
        (hqv j m hmj).le
      calc ‖(U_mod (q j : ℝ) - U_mod t) (sk.v₀ m)‖ ^ 2
          ≤ ((1 / 4 : ℝ) ^ j) ^ 2 := by gcongr
        _ = 1 * (1 / 16 : ℝ) ^ j := by
            rw [one_mul, ← pow_mul, mul_comm j 2, pow_mul]; norm_num)
  filter_upwards [hsot, ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep]
    with x hxsot ⟨hx_sa, hxq⟩
  refine ⟨hx_sa, ?_⟩
  ext1 w
  have h1 : Tendsto (fun j ↦ disintOp sk (U_mod (q j : ℝ)) x w) atTop
      (𝓝 (disintOp sk (U_mod t) x w)) := hxsot w
  have h2 : Tendsto (fun j ↦ fiberDelta (disintOp sk H_mod x) hx_sa (q j : ℝ) w) atTop
      (𝓝 (fiberDelta (disintOp sk H_mod x) hx_sa t w)) :=
    (fiberDelta_continuous_apply hx_sa w).continuousAt.tendsto.comp hqt_lim
  exact tendsto_nhds_unique h1 (h2.congr fun j ↦
    congrArg (fun T : fiberSubspace sk x →L[ℂ] fiberSubspace sk x ↦ T w) (hxq (q j)))

lemma haagerupDisint_haagerupV (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (n : ℕ) (t : ℝ) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        haagerupDisint sk (haagerupV U_mod n t) x =
          haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n t := by
  intro H_mod U_mod
  let A_exp : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
    (-Complex.I * (t : ℂ)) • haagerupA (K := K) n
  have hA_comm : ∀ m, A_exp * lpDiagConst (sk.z m) = lpDiagConst (sk.z m) * A_exp := fun m ↦ by
    dsimp only [A_exp]
    rw [smul_mul_assoc, mul_smul_comm, (haagerupA_comm_lpDiagConst n (sk.z m)).symm.eq]
  have hU_comm : ∀ m, U_mod t * sk.z m = sk.z m * U_mod t := fun m ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem m)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent m a ha).symm)
      (sk.hz_proj m).isSelfAdjoint t).symm
  have hexp_comm : ∀ m,
      NormedSpace.exp A_exp * lpDiagConst (sk.z m) =
        lpDiagConst (sk.z m) * NormedSpace.exp A_exp := fun m ↦
    (exp_smul_comm (haagerupA_comm_lpDiagConst n (sk.z m)) (-Complex.I * (t : ℂ))).eq.symm
  have hdiag_comm : ∀ m,
      lpDiagConst (U_mod t) * lpDiagConst (sk.z m) =
        lpDiagConst (sk.z m) * lpDiagConst (U_mod t) := fun m ↦ by
    change lpDiagConstHom K (U_mod t) * lpDiagConstHom K (sk.z m) =
      lpDiagConstHom K (sk.z m) * lpDiagConstHom K (U_mod t)
    rw [← map_mul, ← map_mul, hU_comm m]
  have hmul := haagerupDisint_mul sk (NormedSpace.exp A_exp) (lpDiagConst (U_mod t))
    hexp_comm hdiag_comm
  have hexp := haagerupDisint_exp sk A_exp hA_comm
  have hsm := haagerupDisint_smul sk (-Complex.I * (t : ℂ)) (haagerupA (K := K) n)
    (fun m ↦ (haagerupA_comm_lpDiagConst n (sk.z m)).symm)
  filter_upwards [hmul, hexp, hsm, haagerupDisint_haagerupA sk n,
    haagerupDisint_lpDiagConst sk (U_mod t) hU_comm,
    ae_disintOp_U_mod_real sk Ω hΩ_cyc hΩ_sep t]
    with x hxmul hxexp hxsm hxa hxdiag ⟨hx_sa, hxU⟩
  refine ⟨hx_sa, ?_⟩
  rw [haagerupV_def, hxmul, hxexp, hxsm, hxa, hxdiag, hxU, haagerupV_def]

lemma riemannSum_tendsto_intervalIntegral {a : ℝ} (ha : 0 < a) {g : ℝ → ℂ}
    (hg : Continuous g) :
    Tendsto (fun k : ℕ ↦ ((2 : ℂ)⁻¹ ^ k) *
        ∑ r ∈ Finset.range (2 ^ k), g ((r : ℝ) * a * (2 : ℝ)⁻¹ ^ k))
      atTop (𝓝 (((a⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..a, g t)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have huc : UniformContinuousOn g (Set.Icc 0 a) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg.continuousOn
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by positivity)
  obtain ⟨K₀, hK₀⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < δ / a) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨K₀, fun k hk ↦ ?_⟩
  let N : ℕ := 2 ^ k
  have hN_pos : (0 : ℝ) < N := by positivity
  let step : ℝ := a * (2 : ℝ)⁻¹ ^ k
  have hstep_pos : 0 < step := by positivity
  have hstep_lt : step < δ := by
    have hpow : (2 : ℝ)⁻¹ ^ k ≤ (1 / 2 : ℝ) ^ K₀ := by
      rw [one_div]; exact pow_le_pow_of_le_one (by positivity) (by norm_num) hk
    calc step = a * (2 : ℝ)⁻¹ ^ k := rfl
      _ ≤ a * (1 / 2 : ℝ) ^ K₀ := by gcongr
      _ < a * (δ / a) := mul_lt_mul_of_pos_left hK₀ ha
      _ = δ := mul_div_cancel₀ δ ha.ne'
  let f : ℕ → ℝ := fun r ↦ (r : ℝ) * step
  have hf0 : f 0 = 0 := by simp [f]
  have hfN : f N = a := by
    dsimp only [f, N, step]
    push_cast
    calc (2 : ℝ) ^ k * (a * (2 : ℝ)⁻¹ ^ k)
        = a * ((2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
      _ = a * 1 := by rw [← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]
      _ = a := mul_one a
  have hsum_int : ∫ t in (0 : ℝ)..a, g t =
      ∑ r ∈ Finset.range N, ∫ t in f r..f (r + 1), g t := by
    rw [← hf0, ← hfN]
    exact (intervalIntegral.sum_integral_adjacent_intervals (fun r _ ↦
      hg.intervalIntegrable (f r) (f (r + 1)))).symm
  have hsum_riem : ((2 : ℂ)⁻¹ ^ k) * ∑ r ∈ Finset.range N, g (f r) =
      ((a⁻¹ : ℝ) : ℂ) * ∑ r ∈ Finset.range N, ∫ _t in f r..f (r + 1), g (f r) := by
    have hterm : ∀ r : ℕ,
        ∫ _t in f r..f (r + 1), g (f r) = (step : ℂ) • g (f r) := fun r ↦ by
      rw [intervalIntegral.integral_const, Complex.real_smul]
      congr 1
      dsimp only [f]; push_cast; ring_nf
    simp_rw [hterm, smul_eq_mul, ← Finset.mul_sum, ← mul_assoc]
    congr 1
    dsimp only [step]
    push_cast
    rw [← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ha.ne'), one_mul]
  have hdiff_eq : ((2 : ℂ)⁻¹ ^ k) * ∑ r ∈ Finset.range N, g (f r) -
      ((a⁻¹ : ℝ) : ℂ) * ∫ t in (0 : ℝ)..a, g t =
      ((a⁻¹ : ℝ) : ℂ) * ∑ r ∈ Finset.range N,
        ∫ t in f r..f (r + 1), (g (f r) - g t) := by
    rw [hsum_riem, hsum_int, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact (intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _)).symm
  have hriem_eq : ∑ r ∈ Finset.range (2 ^ k), g ((r : ℝ) * a * (2 : ℝ)⁻¹ ^ k) =
      ∑ r ∈ Finset.range N, g (f r) :=
    Finset.sum_congr rfl fun r _ ↦ by dsimp only [f, step]; rw [mul_assoc]
  rw [dist_eq_norm, hriem_eq, hdiff_eq, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
  have hle_sum : ‖∑ r ∈ Finset.range N, ∫ t in f r..f (r + 1), (g (f r) - g t)‖ ≤
      ∑ r ∈ Finset.range N, ∫ t in f r..f (r + 1), ‖g (f r) - g t‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have hfr : f r ≤ f (r + 1) := by dsimp only [f]; gcongr; exact Nat.le_succ r
    exact intervalIntegral.norm_integral_le_integral_norm hfr
  have hterm_bd : ∀ r ∈ Finset.range N,
      ∫ t in f r..f (r + 1), ‖g (f r) - g t‖ ≤ step * (ε / 2) := fun r hr ↦ by
    rw [Finset.mem_range] at hr
    have hfr : f r ≤ f (r + 1) := by dsimp only [f]; gcongr; exact Nat.le_succ r
    have hfr_mem : f r ∈ Set.Icc 0 a := by
      refine ⟨by dsimp only [f]; positivity, ?_⟩
      calc f r ≤ f N := by dsimp only [f]; gcongr
        _ = a := hfN
    have hfr1_le : f (r + 1) ≤ a := by
      calc f (r + 1) ≤ f N := by dsimp only [f]; gcongr; exact Nat.succ_le_of_lt hr
        _ = a := hfN
    have hint_le : ∫ t in f r..f (r + 1), ‖g (f r) - g t‖ ≤
        ∫ _t in f r..f (r + 1), (ε / 2 : ℝ) := by
      refine intervalIntegral.integral_mono_on hfr
        ((continuous_const.sub hg).norm.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _) fun t ht ↦ ?_
      have ht_mem : t ∈ Set.Icc 0 a := ⟨(hfr_mem.1).trans ht.1, ht.2.trans hfr1_le⟩
      have hdist : dist (f r) t < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht.1), neg_sub]
        have hlen : f (r + 1) - f r = step := by dsimp only [f]; push_cast; ring
        linarith [ht.2]
      simpa only [dist_eq_norm] using (hδ (f r) hfr_mem t ht_mem hdist).le
    refine hint_le.trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hlen : f (r + 1) - f r = step := by dsimp only [f]; push_cast; ring
    rw [hlen]
  calc a⁻¹ * ‖∑ r ∈ Finset.range N, ∫ t in f r..f (r + 1), (g (f r) - g t)‖
      ≤ a⁻¹ * ∑ r ∈ Finset.range N, ∫ t in f r..f (r + 1), ‖g (f r) - g t‖ := by
        gcongr
    _ ≤ a⁻¹ * ∑ _r ∈ Finset.range N, (step * (ε / 2)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_bd) (inv_nonneg.mpr ha.le)
    _ = a⁻¹ * ((N : ℝ) * (step * (ε / 2))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = ε / 2 := by
        have hNstep : (N : ℝ) * step = a := by simpa [f] using hfN
        rw [← mul_assoc ((N : ℝ)) step (ε / 2), hNstep, ← mul_assoc,
          inv_mul_cancel₀ ha.ne', one_mul]
    _ < ε := by linarith

lemma lpDiagConst_cylProj_comm (sk : CountableSkeleton K N)
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K}
    (hA : ∀ i, A * lpDiagConst (sk.z i) = lpDiagConst (sk.z i) * A) :
    ∀ (m : ℕ) (b : Fin m → Bool),
      A * lpDiagConst (cylProj sk.z m b) = lpDiagConst (cylProj sk.z m b) * A := by
  intro m
  induction m with
  | zero =>
      intro b
      rw [cylProj_zero]
      have h1 : lpDiagConst (1 : K →L[ℂ] K) = 1 := map_one (lpDiagConstHom K)
      rw [h1, mul_one, one_mul]
  | succ m ih =>
      intro b
      rw [← Fin.snoc_init_self b, cylProj_succ]
      change A * lpDiagConstHom K _ = lpDiagConstHom K _ * A
      rw [map_mul]
      change A * (lpDiagConst (cylProj sk.z m (Fin.init b)) *
        lpDiagConst (if b (Fin.last m) then sk.z m else 1 - sk.z m)) =
        (lpDiagConst (cylProj sk.z m (Fin.init b)) *
          lpDiagConst (if b (Fin.last m) then sk.z m else 1 - sk.z m)) * A
      have hlast : A * lpDiagConst (if b (Fin.last m) then sk.z m else 1 - sk.z m) =
          lpDiagConst (if b (Fin.last m) then sk.z m else 1 - sk.z m) * A := by
        split_ifs
        · exact hA m
        · have hsub : lpDiagConst (1 - sk.z m) = 1 - lpDiagConst (sk.z m) := by
            change lpDiagConstHom K (1 - sk.z m) = 1 - lpDiagConstHom K (sk.z m)
            rw [map_sub, map_one]
          rw [hsub, mul_sub, sub_mul, mul_one, one_mul, hA m]
      rw [← mul_assoc, ih (Fin.init b), mul_assoc, hlast, ← mul_assoc]

lemma lpDiagConst_cylProj_adjoint (sk : CountableSkeleton K N) (m : ℕ) (b : Fin m → Bool) :
    ContinuousLinearMap.adjoint (lpDiagConst (cylProj sk.z m b)) =
      lpDiagConst (cylProj sk.z m b) := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  change star (lpDiagConstHom K (cylProj sk.z m b)) = lpDiagConstHom K (cylProj sk.z m b)
  rw [← map_star]
  congr 1
  rw [ContinuousLinearMap.star_eq_adjoint]
  exact (cylProj_isStarProjection sk.z sk.hz_proj sk.hz_comm m b).isSelfAdjoint

lemma haagerupExp_comm_lpDiagConst (sk : CountableSkeleton K N)
    (U_mod : ℝ → (K →L[ℂ] K))
    (hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1)
    (hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t))
    (hU_zero : U_mod 0 = 1) (hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t)
    (hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v))
    (hU_comm : ∀ t i, U_mod t * sk.z i = sk.z i * U_mod t)
    (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy_comm : ∀ i, y * lpDiagConst (sk.z i) = lpDiagConst (sk.z i) * y) (i : ℕ) :
    haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y * lpDiagConst (sk.z i) =
      lpDiagConst (sk.z i) *
        haagerupExp U_mod hU_unitary hU_star hU_zero hU_add hU_cont n y := by
  have hV_comm : ∀ t,
      haagerupV U_mod n t * lpDiagConst (sk.z i) = lpDiagConst (sk.z i) * haagerupV U_mod n t :=
    fun t ↦ by
    have hUdiag : lpDiagConst (U_mod t) * lpDiagConst (sk.z i) =
        lpDiagConst (sk.z i) * lpDiagConst (U_mod t) := by
      change lpDiagConstHom K (U_mod t) * lpDiagConstHom K (sk.z i) =
        lpDiagConstHom K (sk.z i) * lpDiagConstHom K (U_mod t)
      rw [← map_mul, ← map_mul, hU_comm t i]
    rw [haagerupV_def, mul_assoc, hUdiag, ← mul_assoc,
      (exp_smul_comm (haagerupA_comm_lpDiagConst n (sk.z i)) (-Complex.I * (t : ℂ))).eq.symm,
      mul_assoc]
  have hz_adj : ContinuousLinearMap.adjoint (lpDiagConst (K := K) (sk.z i)) =
      lpDiagConst (K := K) (sk.z i) := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    change star (lpDiagConstHom K (sk.z i)) = lpDiagConstHom K (sk.z i)
    rw [← map_star]
    congr 1
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (sk.hz_proj i).isSelfAdjoint
  ext1 η; apply ext_inner_left ℂ; intro ξ
  rw [mul_apply_eq_comp, mul_apply_eq_comp, haagerupExp_inner]
  conv_rhs => rw [← ContinuousLinearMap.adjoint_inner_left, hz_adj, haagerupExp_inner]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  conv_rhs => rw [← hz_adj, ContinuousLinearMap.adjoint_inner_left]
  simp only [← mul_apply_eq_comp]
  have hconj : (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) * lpDiagConst (sk.z i) =
      lpDiagConst (sk.z i) * (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) := by
    rw [mul_assoc, hV_comm (-t), ← mul_assoc, mul_assoc (haagerupV U_mod n t), hy_comm i,
      ← mul_assoc, ← mul_assoc, hV_comm t, mul_assoc]
    simp only [mul_assoc]
  exact congrArg (fun T : HaagerupSpace K →L[ℂ] HaagerupSpace K ↦ ⟪ξ, T η⟫_ℂ) hconj


end HaagerupGenDisint

end VonNeumannAlgebra
