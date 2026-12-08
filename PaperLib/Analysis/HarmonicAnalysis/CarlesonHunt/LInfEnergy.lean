module

public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.TreeEstimate
public import PaperLib.Analysis.HarmonicAnalysis.CarlesonHunt.MassSelection

/-!
# `L^∞` Energy Bound and Maximal Function Estimates for Tile Collections

This module establishes the `L^∞` energy bound for finite collections of time-frequency tiles,
together with maximal-function shell estimates and finite Calderón–Zygmund dyadic splitting:

* `hasEnergyBound_of_norm_le`: if `‖f x‖ ≤ C` everywhere with `0 ≤ C`, then
  `HasEnergyBound P f (lInfEnergyConst * C)`.
* `integral_indicator_bumpWeight_outside_le`: exterior shell estimate for `1_F * bumpWeight 4`
  around a point outside the maximal superlevel set `maxSuperlevel F lam`.
* `czSplit`: finite Calderón–Zygmund dyadic splitting down `fuel` levels, stopping whenever a
  dyadic interval is contained in `Ω`.
* `not_subset_maximal_superlevel_of_ball_not_subset`: translates non-containment of a dilated ball
  `ball P.spatialCenter (2^d * 2^P.k)` in `{M(1_F) > λ}` into non-containment of `P.spatialInt`
  in `{M(1_F) > 2^(d + 6) * λ}`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff ENNReal Finset FourierTransform NNReal SchwartzMap Topology

namespace CarlesonHunt

/-! ### 1. Triple Dyadic Intervals and the `L^∞` Energy Bound -/

/-- The tripled dyadic interval `[(n - 1) 2^k, (n + 2) 2^k)` of length `3 * 2^k`. -/
def threeDyadic (k n : ℤ) : Set ℝ :=
  Set.Ico (((n - 1 : ℤ) : ℝ) * (2 : ℝ) ^ k) (((n + 2 : ℤ) : ℝ) * (2 : ℝ) ^ k)

lemma threeDyadic_def (k n : ℤ) :
    threeDyadic k n = Set.Ico (((n - 1 : ℤ) : ℝ) * (2 : ℝ) ^ k) (((n + 2 : ℤ) : ℝ) * (2 : ℝ) ^ k) :=
  by unfold threeDyadic; rfl

@[simp]
lemma measurableSet_threeDyadic (k n : ℤ) : MeasurableSet (threeDyadic k n) :=
  measurableSet_Ico

lemma volume_threeDyadic (k n : ℤ) :
    volume (threeDyadic k n) = ENNReal.ofReal (3 * (2 : ℝ) ^ k) := by
  rw [threeDyadic_def, Real.volume_Ico]
  congr 1; push_cast; ring

lemma dyadicInt_subset_threeDyadic (k n : ℤ) : dyadicInt k n ⊆ threeDyadic k n := by
  intro x hx
  rw [dyadicInt_def, Set.mem_Ico] at hx
  rw [threeDyadic_def, Set.mem_Ico]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  push_cast
  exact ⟨by linarith, by linarith⟩

lemma abs_sub_ge_of_not_mem_threeDyadic {k n : ℤ} {x y : ℝ}
    (hx : x ∉ threeDyadic k n) (hy : y ∈ dyadicInt k n) :
    (2 : ℝ) ^ k ≤ |x - y| := by
  rw [dyadicInt_def, Set.mem_Ico] at hy
  rw [threeDyadic_def, Set.mem_Ico, not_and_or, not_le, not_lt] at hx
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  push_cast at hx
  rcases hx with hlt | hge
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_nonneg (by linarith)]; linarith

lemma threeDyadic_subset_ball {k n : ℤ} {y : ℝ} (hy : y ∈ dyadicInt k n) :
    threeDyadic k n ⊆ ball y (2 * (2 : ℝ) ^ k) := by
  intro x hx
  rw [dyadicInt_def, Set.mem_Ico] at hy
  rw [threeDyadic_def, Set.mem_Ico] at hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  push_cast at hx
  exact ⟨by linarith, by linarith⟩

lemma threeDyadic_subset_ball_of_ball {k n : ℤ} {d : ℕ} {y : ℝ}
    (hy : y ∈ ball (dyadicCenter k n) ((2 : ℝ) ^ d * (2 : ℝ) ^ k)) :
    threeDyadic k n ⊆ ball y ((2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ k) := by
  intro x hx
  rw [threeDyadic_def, Set.mem_Ico] at hx
  rw [Metric.mem_ball, Real.dist_eq] at hy ⊢
  rw [dyadicCenter_def] at hy
  have hpos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hxc : |x - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k| ≤ (3 / 2 : ℝ) * (2 : ℝ) ^ k := by
    rw [abs_le]; push_cast at hx; exact ⟨by linarith, by linarith⟩
  have htri : |x - y| ≤ |x - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k| +
      |y - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k| := by
    calc |x - y| = |(x - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k) -
          (y - ((n : ℝ) + 1 / 2) * (2 : ℝ) ^ k)| := by ring_nf
      _ ≤ _ := abs_sub _ _
  have hpow : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by ring
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
  nlinarith

lemma tileCoeff_add_of_bounded {f₁ f₂ : ℝ → ℂ} {C₁ C₂ : ℝ}
    (h1m : Measurable f₁) (h2m : Measurable f₂)
    (h1b : ∀ x, ‖f₁ x‖ ≤ C₁) (h2b : ∀ x, ‖f₂ x‖ ≤ C₂) (Q : Tile) :
    tileCoeff (fun x => f₁ x + f₂ x) Q = tileCoeff f₁ Q + tileCoeff f₂ Q := by
  have hint1 : Integrable (fun x => f₁ x * star (wavePacket Q x)) volume := by
    refine (integrable_wavePacket Q).norm.const_mul (max C₁ 0) |>.mono'
      (h1m.aestronglyMeasurable.mul (continuous_wavePacket Q).aestronglyMeasurable.star)
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right ((h1b x).trans (le_max_left _ _)) (norm_nonneg _)
  have hint2 : Integrable (fun x => f₂ x * star (wavePacket Q x)) volume := by
    refine (integrable_wavePacket Q).norm.const_mul (max C₂ 0) |>.mono'
      (h2m.aestronglyMeasurable.mul (continuous_wavePacket Q).aestronglyMeasurable.star)
      (.of_forall fun x => ?_)
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_right ((h2b x).trans (le_max_left _ _)) (norm_nonneg _)
  simp only [tileCoeff_def, add_mul]
  exact integral_add hint1 hint2

/-- Single-tree Bessel bound via `TT*`: for `f ∈ L^2(ℝ)` and any `2`-tree `T`,
`∑ Q ∈ T, ‖tileCoeff f Q‖^2 ≤ twoTreeBesselConst * ∫ x, ‖f x‖^2`. -/
lemma sum_twoTree_tileCoeff_sq_le_l2 {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ} (hT : IsTwoTree T kTop nTop ξTop) :
    ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 ≤ twoTreeBesselConst * ∫ x, ‖f x‖ ^ 2 := by
  let F : ℝ → ℂ := fun x => ∑ Q ∈ T, tileCoeff f Q * wavePacket Q x
  have hF_mem : MemLp F 2 volume := by
    have hgen : ∀ S : Finset Tile,
        MemLp (fun x => ∑ Q ∈ S, tileCoeff f Q * wavePacket Q x) 2 volume := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert Q S hQS ih =>
        simp_rw [Finset.sum_insert hQS]
        exact ((memLp_two_wavePacket Q).const_mul (tileCoeff f Q)).add ih
    exact hgen T
  have hF_sq : Integrable (fun x => ‖F x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hF_mem.integrable_norm_rpow (by norm_num) (by norm_num)
  have hf_sq : Integrable (fun x => ‖f x‖ ^ 2) volume := by
    simpa [Real.rpow_two] using hf.integrable_norm_rpow (by norm_num) (by norm_num)
  have hprod : ∀ Q ∈ T, Integrable (fun x => f x * star (wavePacket Q x)) volume := fun Q _ =>
    hf.integrable_mul (memLp_two_wavePacket Q).star
  have hpair : ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 = (∫ x, f x * star (F x)).re := by
    have h1 : ∀ Q ∈ T, (‖tileCoeff f Q‖ ^ 2 : ℝ) =
        (star (tileCoeff f Q) * tileCoeff f Q).re := fun Q _ => by
      rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [Finset.sum_congr rfl h1]
    have h2 : ∑ Q ∈ T, (star (tileCoeff f Q) * tileCoeff f Q).re =
        (∑ Q ∈ T, star (tileCoeff f Q) * tileCoeff f Q).re := by
      simp [Complex.re_sum]
    rw [h2]
    congr 1
    have h3 : ∀ Q ∈ T, star (tileCoeff f Q) * tileCoeff f Q =
        ∫ x, f x * star (tileCoeff f Q * wavePacket Q x) := fun Q _ => by
      rw [tileCoeff_def, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp [star_mul]; ring
    rw [Finset.sum_congr rfl h3, ← MeasureTheory.integral_finsetSum T fun Q hQ => by
      simpa [star_mul, mul_left_comm, mul_comm] using (hprod Q hQ).const_mul (star (tileCoeff f Q))]
    refine integral_congr_ae (.of_forall fun x => ?_)
    simp only [F, star_sum, Finset.mul_sum]
  have hCS : ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 ≤
      Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (∫ x, ‖F x‖ ^ 2) := by
    rw [hpair]
    refine (Complex.re_le_norm _).trans ((norm_integral_le_integral_norm _).trans ?_)
    have hfn : ∀ x, ‖f x * star (F x)‖ = ‖f x‖ * ‖F x‖ := fun x => by rw [norm_mul, norm_star]
    simp_rw [hfn]
    have hCS_int := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
      Real.HolderConjugate.two_two
      (.of_forall fun _ => norm_nonneg _) (.of_forall fun _ => norm_nonneg _)
      (by simpa using hf.norm) (by simpa using hF_mem.norm)
    simpa [Real.rpow_two, Real.sqrt_eq_rpow] using hCS_int
  have hBess : ∫ x, ‖F x‖ ^ 2 ≤ twoTreeBesselConst * ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 :=
    integral_norm_sq_sum_twoTree_le hT (tileCoeff f)
  set Sval := ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2
  have hS0 : 0 ≤ Sval := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hf0 : 0 ≤ ∫ x, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have htb : 0 < twoTreeBesselConst := twoTreeBesselConst_pos
  have hle : Sval ≤ Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (twoTreeBesselConst * Sval) :=
    hCS.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hBess) (Real.sqrt_nonneg _))
  have hsq : Sval ^ 2 ≤ (twoTreeBesselConst * ∫ x, ‖f x‖ ^ 2) * Sval := by
    have hsq1 : Sval ^ 2 ≤
        (Real.sqrt (∫ x, ‖f x‖ ^ 2) * Real.sqrt (twoTreeBesselConst * Sval)) ^ 2 :=
      pow_le_pow_left₀ hS0 hle 2
    rw [mul_pow, Real.sq_sqrt hf0, Real.sq_sqrt (by positivity)] at hsq1
    linarith
  rcases eq_or_lt_of_le hS0 with hSzero | hSpos
  · rw [← hSzero]; positivity
  · exact le_of_mul_le_mul_right (by linarith) hSpos

/-- Scale-decay sum over any tree: for `r ≥ 1`,
`∑ Q ∈ T, (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k))) ≤ 2 * (2 : ℝ) ^ kTop`. -/
lemma sum_tree_scale_decay_le {T : Finset Tile} {kTop nTop : ℤ} {ξTop : ℝ}
    (hT : IsTree T kTop nTop ξTop) {r : ℕ} (hr : 1 ≤ r) :
    ∑ Q ∈ T, (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k))) ≤ 2 * (2 : ℝ) ^ kTop := by
  classical
  let dOf : Tile → ℕ := fun Q => (kTop - Q.k).toNat
  let D : Finset ℕ := T.image dOf
  rw [← Finset.sum_fiberwise_of_maps_to (g := dOf) (t := D)
    (fun Q hQ => Finset.mem_image_of_mem _ hQ)]
  have hfib : ∀ d ∈ D,
      ∑ Q ∈ T.filter (fun Q => dOf Q = d),
          (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k))) ≤
        (2 : ℝ) ^ kTop * (2 : ℝ)⁻¹ ^ d := fun d _ => by
    let F := T.filter (fun Q => dOf Q = d)
    have hF_sub : F ⊆ T.filter (fun Q => Q.k = kTop - (d : ℤ) ∧
        dyadicAncestorIdx Q.k kTop Q.n = nTop) := by
      intro Q hQ
      have hQT : Q ∈ T := (Finset.mem_filter.mp hQ).1
      have hd : (kTop - Q.k).toNat = d := (Finset.mem_filter.mp hQ).2
      have hkle : Q.k ≤ kTop := tree_scale_le hT hQT
      have hk_eq : Q.k = kTop - (d : ℤ) := by omega
      have hanc : dyadicAncestorIdx Q.k kTop Q.n = nTop := by
        have h1 : Q.spatialCenter ∈ dyadicInt kTop nTop :=
          (hT Q hQT).1 (by rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
                           exact dyadicCenter_mem_dyadicInt _ _)
        have h2 : Q.spatialCenter ∈ dyadicInt kTop (dyadicAncestorIdx Q.k kTop Q.n) := by
          rw [Tile.spatialCenter_eq]
          exact dyadicInt_subset_ancestor hkle (dyadicCenter_mem_dyadicInt _ _)
        exact (existsUnique_mem_dyadicInt kTop Q.spatialCenter).unique h2 h1
      exact Finset.mem_filter.mpr ⟨hQT, hk_eq, hanc⟩
    have hcard : F.card ≤ 2 ^ d :=
      (Finset.card_le_card hF_sub).trans (card_tree_fiber_le hT kTop nTop d)
    have hterm : ∀ Q ∈ F,
        (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k))) ≤
          (2 : ℝ) ^ (kTop - (d : ℤ)) * (2 : ℝ)⁻¹ ^ d := fun Q hQ => by
      have hQT : Q ∈ T := (Finset.mem_filter.mp hQ).1
      have hd : (kTop - Q.k).toNat = d := (Finset.mem_filter.mp hQ).2
      have hkle : Q.k ≤ kTop := tree_scale_le hT hQT
      have hk_eq : Q.k = kTop - (d : ℤ) := by omega
      rw [hk_eq]
      refine mul_le_mul_of_nonneg_left ?_ (two_zpow_pos _).le
      have hexp : -(r : ℤ) * (kTop - (kTop - (d : ℤ))) ≤ -(d : ℤ) := by
        have : kTop - (kTop - (d : ℤ)) = (d : ℤ) := by ring
        rw [this]; nlinarith
      calc (2 : ℝ) ^ (-((r : ℤ) * (kTop - (kTop - (d : ℤ)))))
          ≤ (2 : ℝ) ^ (-(d : ℤ)) := zpow_le_zpow_right₀ (by norm_num) (by linarith)
        _ = (2 : ℝ)⁻¹ ^ d := by rw [zpow_neg, zpow_natCast, inv_pow]
    calc ∑ Q ∈ F, (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k)))
        ≤ ∑ _Q ∈ F, (2 : ℝ) ^ (kTop - (d : ℤ)) * (2 : ℝ)⁻¹ ^ d := Finset.sum_le_sum hterm
      _ = (F.card : ℝ) * ((2 : ℝ) ^ (kTop - (d : ℤ)) * (2 : ℝ)⁻¹ ^ d) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((2 : ℝ) ^ d) * ((2 : ℝ) ^ (kTop - (d : ℤ)) * (2 : ℝ)⁻¹ ^ d) := by
          gcongr; exact_mod_cast hcard
      _ = (2 : ℝ) ^ kTop * (2 : ℝ)⁻¹ ^ d := by
          have hpow : (2 : ℝ) ^ d * (2 : ℝ) ^ (kTop - (d : ℤ)) = (2 : ℝ) ^ kTop := by
            rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
          rw [← mul_assoc, hpow]
  calc ∑ d ∈ D, ∑ Q ∈ T.filter (fun Q => dOf Q = d),
          (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((r : ℤ) * (kTop - Q.k)))
      ≤ ∑ d ∈ D, (2 : ℝ) ^ kTop * (2 : ℝ)⁻¹ ^ d := Finset.sum_le_sum hfib
    _ = (2 : ℝ) ^ kTop * ∑ d ∈ D, (2 : ℝ)⁻¹ ^ d := by rw [Finset.mul_sum]
    _ ≤ (2 : ℝ) ^ kTop * 2 := mul_le_mul_of_nonneg_left (sum_inv_two_pow_le D) (two_zpow_pos _).le
    _ = 2 * (2 : ℝ) ^ kTop := by ring

/-- The universal constant in the `L^∞` energy bound. -/
def lInfEnergyConst : ℝ :=
  Real.sqrt (6 * twoTreeBesselConst + 64 * (phiDecayConst 4) ^ 2)

lemma lInfEnergyConst_pos : 0 < lInfEnergyConst := by
  rw [lInfEnergyConst]
  exact Real.sqrt_pos.mpr (by positivity [twoTreeBesselConst_pos, phiDecayConst_pos 4])

/-- **`L^∞` Energy Bound**: any measurable function `f` bounded pointwise by `C ≥ 0` satisfies
`HasEnergyBound P f (lInfEnergyConst * C)` for every finite tile collection `P`. -/
theorem hasEnergyBound_of_norm_le {P : Finset Tile} {f : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : Measurable f) (hf_norm : ∀ x, ‖f x‖ ≤ C) :
    HasEnergyBound P f (lInfEnergyConst * C) := by
  refine ⟨by positivity [lInfEnergyConst_pos], ?_⟩
  intro T kTop nTop ξTop _ hT
  let f₁ : ℝ → ℂ := (threeDyadic kTop nTop).indicator f
  let f₂ : ℝ → ℂ := (threeDyadic kTop nTop)ᶜ.indicator f
  have hf1_m : Measurable f₁ := hf_meas.indicator (measurableSet_threeDyadic kTop nTop)
  have hf2_m : Measurable f₂ := hf_meas.indicator (measurableSet_threeDyadic kTop nTop).compl
  have hf1_b : ∀ x, ‖f₁ x‖ ≤ C := fun x => by
    by_cases hx : x ∈ threeDyadic kTop nTop
    · simp only [f₁, Set.indicator_of_mem hx]; exact hf_norm x
    · simp only [f₁, Set.indicator_of_notMem hx, norm_zero]; exact hC
  have hf2_b : ∀ x, ‖f₂ x‖ ≤ C := fun x => by
    by_cases hx : x ∈ (threeDyadic kTop nTop)ᶜ
    · simp only [f₂, Set.indicator_of_mem hx]; exact hf_norm x
    · simp only [f₂, Set.indicator_of_notMem hx, norm_zero]; exact hC
  have hf_eq : f = fun x => f₁ x + f₂ x := by
    ext x; simp only [f₁, f₂]
    exact (congr_fun (Set.indicator_self_add_compl (threeDyadic kTop nTop) f) x).symm
  have hsplit : ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2 ≤
      2 * (∑ Q ∈ T, ‖tileCoeff f₁ Q‖ ^ 2) + 2 * (∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun Q _ => ?_
    rw [hf_eq, tileCoeff_add_of_bounded hf1_m hf2_m hf1_b hf2_b Q]
    have htri : ‖tileCoeff f₁ Q + tileCoeff f₂ Q‖ ≤ ‖tileCoeff f₁ Q‖ + ‖tileCoeff f₂ Q‖ :=
      norm_add_le _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖tileCoeff f₁ Q‖ - ‖tileCoeff f₂ Q‖)]
  have h1 : ∑ Q ∈ T, ‖tileCoeff f₁ Q‖ ^ 2 ≤ 3 * twoTreeBesselConst * C ^ 2 * (2 : ℝ) ^ kTop := by
    have hf1_mem : MemLp f₁ 2 volume := by
      refine MemLp.mono' (g := (threeDyadic kTop nTop).indicator (fun _ : ℝ => C)) ?_
        hf1_m.aestronglyMeasurable (.of_forall fun x => ?_)
      · exact memLp_indicator_const 2 (measurableSet_threeDyadic kTop nTop).nullMeasurableSet C
          (Or.inr (by rw [volume_threeDyadic]; exact ENNReal.ofReal_ne_top))
      · by_cases hx : x ∈ threeDyadic kTop nTop
        · simp only [f₁, Set.indicator_of_mem hx]; exact hf_norm x
        · simp only [f₁, Set.indicator_of_notMem hx, norm_zero, le_refl]
    have hbess := sum_twoTree_tileCoeff_sq_le_l2 hf1_mem hT
    have hint1 : ∫ x, ‖f₁ x‖ ^ 2 ≤ C ^ 2 * (3 * (2 : ℝ) ^ kTop) := by
      have hint_c : Integrable
          (fun x => (threeDyadic kTop nTop).indicator (fun _ => C ^ 2) x) volume :=
        integrable_indicator_iff (measurableSet_threeDyadic kTop nTop) |>.mpr
          (integrableOn_const (by rw [volume_threeDyadic]; exact ENNReal.ofReal_ne_top))
      have hint_f1 : Integrable (fun x => ‖f₁ x‖ ^ 2) volume := by
        simpa [Real.rpow_two] using hf1_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      calc ∫ x, ‖f₁ x‖ ^ 2
          ≤ ∫ x, (threeDyadic kTop nTop).indicator (fun _ => C ^ 2) x := by
            refine integral_mono hint_f1 hint_c fun x => ?_
            by_cases hx : x ∈ threeDyadic kTop nTop
            · simp only [f₁, Set.indicator_of_mem hx]
              exact pow_le_pow_left₀ (norm_nonneg _) (hf_norm x) 2
            · simp [f₁, hx]
        _ = volume.real (threeDyadic kTop nTop) * C ^ 2 := by
            rw [integral_indicator_const _ (measurableSet_threeDyadic kTop nTop), smul_eq_mul]
        _ = C ^ 2 * (3 * (2 : ℝ) ^ kTop) := by
            rw [Measure.real_def, volume_threeDyadic, ENNReal.toReal_ofReal (by positivity)]; ring
    calc ∑ Q ∈ T, ‖tileCoeff f₁ Q‖ ^ 2
        ≤ twoTreeBesselConst * ∫ x, ‖f₁ x‖ ^ 2 := hbess
      _ ≤ twoTreeBesselConst * (C ^ 2 * (3 * (2 : ℝ) ^ kTop)) :=
          mul_le_mul_of_nonneg_left hint1 twoTreeBesselConst_pos.le
      _ = 3 * twoTreeBesselConst * C ^ 2 * (2 : ℝ) ^ kTop := by ring
  have h2 : ∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2 ≤
      32 * (phiDecayConst 4) ^ 2 * C ^ 2 * (2 : ℝ) ^ kTop := by
    have hQ : ∀ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2 ≤
        (4 * phiDecayConst 4 * C) ^ 2 *
          ((2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((4 : ℤ) * (kTop - Q.k)))) := fun Q hQT => by
      have hkle : Q.k ≤ kTop := tree_scale_le hT.1 hQT
      have hcQ_mem : Q.spatialCenter ∈ dyadicInt kTop nTop :=
        (hT.1 Q hQT).1 (by rw [Tile.spatialCenter_eq, Tile.spatialInt_eq]
                           exact dyadicCenter_mem_dyadicInt _ _)
      have hcoef : ‖tileCoeff f₂ Q‖ ≤
          4 * phiDecayConst 4 * C * (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) *
            (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
        rw [tileCoeff_def]
        refine (norm_integral_le_integral_norm _).trans ?_
        have hdom_int : Integrable (fun x =>
            (C * phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
              (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) * Q.weight 2 x) volume := by
          have hw : Integrable (fun x => Q.weight 2 x) volume := by
            simp_rw [Tile.weight_eq]; exact integrable_bumpWeight (le_refl 2) Q.k Q.spatialCenter
          exact hw.const_mul _
        have hnorm_int : Integrable (fun x => ‖f₂ x * star (wavePacket Q x)‖) volume := by
          refine ((integrable_wavePacket Q).norm.const_mul C).mono'
            (hf2_m.aestronglyMeasurable.mul
              (continuous_wavePacket Q).aestronglyMeasurable.star).norm
            (.of_forall fun x => ?_)
          rw [norm_norm, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (hf2_b x) (norm_nonneg _)
        have hpt : ∀ x, ‖f₂ x * star (wavePacket Q x)‖ ≤
            (C * phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
              (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) * Q.weight 2 x := fun x => by
          by_cases hx : x ∈ threeDyadic kTop nTop
          · simp only [f₂, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
              zero_mul, norm_zero]
            have hw0 : 0 < Q.weight 2 x := by rw [Tile.weight_eq]; exact bumpWeight_pos _ _ _ _
            positivity [phiDecayConst_pos 4]
          · have hdist : (2 : ℝ) ^ kTop ≤ |x - Q.spatialCenter| :=
              abs_sub_ge_of_not_mem_threeDyadic hx hcQ_mem
            have hbase : (2 : ℝ) ^ (kTop - Q.k) ≤ 1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k := by
              have hdiv : (2 : ℝ) ^ (kTop - Q.k) ≤ |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k := by
                rw [le_div_iff₀ (two_zpow_pos Q.k), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
                have : kTop - Q.k + Q.k = kTop := by ring
                rw [this]; exact hdist
              linarith
            have hw4 : Q.weight 4 x ≤ (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) * Q.weight 2 x := by
              rw [Tile.weight_eq, Tile.weight_eq, bumpWeight_mul_add 2 2]
              refine mul_le_mul_of_nonneg_right ?_ (bumpWeight_pos _ _ _ _).le
              rw [bumpWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast]
              have hsq : ((2 : ℝ) ^ (kTop - Q.k)) ^ 2 ≤
                  (1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 2 :=
                pow_le_pow_left₀ (two_zpow_pos _).le hbase 2
              calc ((1 + |x - Q.spatialCenter| / (2 : ℝ) ^ Q.k) ^ 2)⁻¹
                  ≤ (((2 : ℝ) ^ (kTop - Q.k)) ^ 2)⁻¹ := inv_anti₀ (by positivity) hsq
                _ = (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) := by
                    rw [← zpow_natCast ((2 : ℝ) ^ (kTop - Q.k)) 2, ← zpow_mul, ← zpow_neg]
                    congr 1; ring
            calc ‖f₂ x * star (wavePacket Q x)‖
                = ‖f₂ x‖ * ‖wavePacket Q x‖ := by rw [norm_mul, norm_star]
              _ ≤ C * (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * Q.weight 4 x) :=
                  mul_le_mul (hf2_b x) (norm_wavePacket_le 4 Q x) (norm_nonneg _) hC
              _ ≤ C * (phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                    ((2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) * Q.weight 2 x)) := by
                  gcongr; positivity [phiDecayConst_pos 4]
              _ = _ := by ring
        calc ∫ x, ‖f₂ x * star (wavePacket Q x)‖
            ≤ ∫ x, (C * phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) * Q.weight 2 x :=
              integral_mono hnorm_int hdom_int hpt
          _ = (C * phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) * ∫ x, Q.weight 2 x :=
              integral_const_mul _ _
          _ ≤ (C * phiDecayConst 4 * (2 : ℝ) ^ (-(Q.k : ℝ) / 2) *
                (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) * (4 * (2 : ℝ) ^ Q.k) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity [phiDecayConst_pos 4])
              simp_rw [Tile.weight_eq]
              exact (integral_bumpWeight_le (le_refl 2) Q.k Q.spatialCenter).trans
                (by linarith [two_zpow_pos Q.k])
          _ = 4 * phiDecayConst 4 * C * (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) *
                (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
              have hrp : (2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k =
                  (2 : ℝ) ^ ((Q.k : ℝ) / 2) := by
                rw [← Real.rpow_intCast (2 : ℝ) Q.k, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
                congr 1; ring
              calc _ = 4 * phiDecayConst 4 * C * (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) *
                    ((2 : ℝ) ^ (-(Q.k : ℝ) / 2) * (2 : ℝ) ^ Q.k) := by ring
                _ = _ := by rw [hrp]
      calc ‖tileCoeff f₂ Q‖ ^ 2
          ≤ (4 * phiDecayConst 4 * C * (2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k)) *
              (2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hcoef 2
        _ = (4 * phiDecayConst 4 * C) ^ 2 *
              (((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 *
                ((2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) ^ 2) := by ring
        _ = (4 * phiDecayConst 4 * C) ^ 2 *
              ((2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((4 : ℤ) * (kTop - Q.k)))) := by
            have h1 : ((2 : ℝ) ^ ((Q.k : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ Q.k := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
                show ((Q.k : ℝ) / 2) * ((2 : ℕ) : ℝ) = (Q.k : ℝ) by push_cast; ring,
                Real.rpow_intCast]
            have h2 : ((2 : ℝ) ^ (-(2 : ℤ) * (kTop - Q.k))) ^ 2 =
                (2 : ℝ) ^ (-((4 : ℤ) * (kTop - Q.k))) := by
              rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring
            rw [h1, h2]
    calc ∑ Q ∈ T, ‖tileCoeff f₂ Q‖ ^ 2
        ≤ ∑ Q ∈ T, (4 * phiDecayConst 4 * C) ^ 2 *
            ((2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((4 : ℤ) * (kTop - Q.k)))) := Finset.sum_le_sum hQ
      _ = (4 * phiDecayConst 4 * C) ^ 2 *
            ∑ Q ∈ T, (2 : ℝ) ^ Q.k * (2 : ℝ) ^ (-((4 : ℤ) * (kTop - Q.k))) := by
          rw [Finset.mul_sum]
      _ ≤ (4 * phiDecayConst 4 * C) ^ 2 * (2 * (2 : ℝ) ^ kTop) :=
          mul_le_mul_of_nonneg_left (sum_tree_scale_decay_le (r := 4) hT.1 (by norm_num))
            (sq_nonneg _)
      _ = 32 * (phiDecayConst 4) ^ 2 * C ^ 2 * (2 : ℝ) ^ kTop := by ring
  have hlInf_sq : lInfEnergyConst ^ 2 = 6 * twoTreeBesselConst + 64 * (phiDecayConst 4) ^ 2 := by
    rw [lInfEnergyConst, Real.sq_sqrt (by positivity [twoTreeBesselConst_pos, phiDecayConst_pos 4])]
  calc ∑ Q ∈ T, ‖tileCoeff f Q‖ ^ 2
      ≤ 2 * (3 * twoTreeBesselConst * C ^ 2 * (2 : ℝ) ^ kTop) +
          2 * (32 * (phiDecayConst 4) ^ 2 * C ^ 2 * (2 : ℝ) ^ kTop) := by linarith
    _ = (lInfEnergyConst * C) ^ 2 * (2 : ℝ) ^ kTop := by rw [mul_pow, hlInf_sq]; ring

/-! ### 2. Maximal Function Shell Estimates and Finite Calderón–Zygmund Splitting -/

/-- Superlevel set `{x | λ' < M(1_F)(x)}` of the Hardy–Littlewood maximal function. -/
def maxSuperlevel (F : Set ℝ) (lam : ℝ) : Set ℝ :=
  {x : ℝ | ENNReal.ofReal lam < TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) x}

lemma mem_maxSuperlevel_iff (F : Set ℝ) (lam x : ℝ) :
    x ∈ maxSuperlevel F lam ↔
      ENNReal.ofReal lam < TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) x :=
  Iff.rfl

lemma measurableSet_maxSuperlevel (F : Set ℝ) (lam : ℝ) :
    MeasurableSet (maxSuperlevel F lam) :=
  measurableSet_lt measurable_const (TauCeti.measurable_maximalFunction volume _)

lemma volume_inter_ball_le_of_not_mem_maxSuperlevel {F : Set ℝ} (hF : MeasurableSet F)
    {lam : ℝ} (_hlam : 0 < lam) {y : ℝ} (hy : y ∉ maxSuperlevel F lam) {r : ℝ} (hr : 0 < r) :
    volume (F ∩ ball y r) ≤ ENNReal.ofReal (lam * (2 * r)) := by
  have hle : TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) y ≤ ENNReal.ofReal lam :=
    not_lt.mp hy
  have hball_fin : volume (ball y r) ≠ ⊤ := by
    rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top
  have hlint := TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction
    (μ := volume) (f := F.indicator (1 : ℝ → ℝ)) hr hball_fin
  have hlhs : ∫⁻ x in ball y r, ‖F.indicator (1 : ℝ → ℝ) x‖ₑ = volume (F ∩ ball y r) := by
    have hfun : (fun x => ‖F.indicator (1 : ℝ → ℝ) x‖ₑ) =
        F.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext x; by_cases hx : x ∈ F <;> simp [hx]
    rw [hfun, lintegral_indicator hF, setLIntegral_const, one_mul,
      Measure.restrict_apply hF]
  rw [hlhs, Real.volume_ball] at hlint
  calc volume (F ∩ ball y r)
      ≤ ENNReal.ofReal (2 * r) * TauCeti.maximalFunction volume (F.indicator (1 : ℝ → ℝ)) y := hlint
    _ ≤ ENNReal.ofReal (2 * r) * ENNReal.ofReal lam := by gcongr
    _ = ENNReal.ofReal (lam * (2 * r)) := by rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf

lemma integral_indicator_bumpWeight_outside_le {F : Set ℝ} (hF : MeasurableSet F)
    {lam : ℝ} (hlam : 0 < lam) {y : ℝ} (hy : y ∉ maxSuperlevel F lam)
    {k : ℤ} {c r₀ : ℝ} (hr₀ : (2 : ℝ) ^ k / 2 ≤ r₀) (hyc : |y - c| ≤ 2 * r₀)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_dist : ∀ x ∈ A, r₀ ≤ |x - c|) :
    ∫ x in A, F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 k c x ≤
      1296 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) := by
  have hr₀_pos : 0 < r₀ := lt_of_lt_of_le (by positivity) hr₀
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := two_zpow_pos k
  have hu_ge : (1 / 2 : ℝ) ≤ r₀ / (2 : ℝ) ^ k := by
    rw [le_div_iff₀ h2k_pos]; linarith
  let shell : ℕ → Set ℝ := fun j =>
    {x : ℝ | (2 : ℝ) ^ j * r₀ ≤ |x - c| ∧ |x - c| < (2 : ℝ) ^ (j + 1) * r₀}
  have hshell_m : ∀ j, MeasurableSet (shell j) := fun j =>
    (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable).inter
      (measurableSet_lt
        (continuous_abs.comp (continuous_id.sub continuous_const)).measurable measurable_const)
  have hpt : ∀ x ∈ A,
      ENNReal.ofReal (F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 k c x) ≤
        ∑' j : ℕ, ENNReal.ofReal (81 * (2 : ℝ)⁻¹ ^ (4 * j) *
          (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
          (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) x := fun x hx => by
    by_cases hxF : x ∈ F
    · have hex : ∃ j : ℕ, x ∈ shell j := by
        obtain ⟨N, hN⟩ := exists_nat_gt (|x - c| / r₀)
        have hex' : ∃ j : ℕ, |x - c| < (2 : ℝ) ^ (j + 1) * r₀ := by
          refine ⟨N, ?_⟩
          have h1 : (N : ℝ) < (2 : ℝ) ^ (N + 1) := by
            have : (N : ℝ) < (2 : ℝ) ^ N := by exact_mod_cast Nat.lt_two_pow_self
            rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
          have h2 : |x - c| / r₀ < (2 : ℝ) ^ (N + 1) := hN.trans h1
          exact (div_lt_iff₀ hr₀_pos).mp h2
        let j₀ := Nat.find hex'
        refine ⟨j₀, ?_, Nat.find_spec hex'⟩
        cases hj : j₀ with
        | zero => simpa using hA_dist x hx
        | succ m =>
          have hnot := Nat.find_min hex' (m := m) (by omega)
          push Not at hnot
          exact hnot
      rcases hex with ⟨j, hj_lo, hj_hi⟩
      have hx_ball : x ∈ ball y ((2 : ℝ) ^ (j + 2) * r₀) := by
        rw [Metric.mem_ball, Real.dist_eq]
        have htri : |x - y| ≤ |x - c| + |y - c| := by
          calc |x - y| = |(x - c) - (y - c)| := by ring_nf
            _ ≤ |x - c| + |y - c| := abs_sub _ _
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        have hpow : (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ) ^ j := by ring
        have hpow1 : (2 : ℝ) ^ (j + 1) = 2 * (2 : ℝ) ^ j := by ring
        nlinarith
      have hterm : ENNReal.ofReal (F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 k c x) ≤
          ENNReal.ofReal (81 * (2 : ℝ)⁻¹ ^ (4 * j) * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
            (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        rw [Set.indicator_of_mem hxF,
          Set.indicator_of_mem (show x ∈ F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀) from ⟨hxF, hx_ball⟩),
          Pi.one_apply, one_mul, mul_one]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [bumpWeight_def, Real.rpow_neg (by positivity), Real.rpow_natCast,
          Real.rpow_neg (by positivity)]
        have h4 : ((1 + r₀ / (2 : ℝ) ^ k) ^ (4 : ℝ)) = (1 + r₀ / (2 : ℝ) ^ k) ^ (4 : ℕ) := by
          exact_mod_cast Real.rpow_natCast _ 4
        rw [h4]
        have hbase : (2 : ℝ) ^ j * (1 + r₀ / (2 : ℝ) ^ k) ≤
            3 * (1 + |x - c| / (2 : ℝ) ^ k) := by
          have hdiv : (2 : ℝ) ^ j * (r₀ / (2 : ℝ) ^ k) ≤ |x - c| / (2 : ℝ) ^ k := by
            rw [le_div_iff₀ h2k_pos, mul_div_assoc', div_mul_cancel₀ _ h2k_pos.ne']; exact hj_lo
          have h2j : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
          nlinarith
        have hbase' : ((2 : ℝ) ^ j / 3) * (1 + r₀ / (2 : ℝ) ^ k) ≤
            1 + |x - c| / (2 : ℝ) ^ k := by linarith
        have hpow_le := pow_le_pow_left₀ (by positivity) hbase' 4
        calc ((1 + |x - c| / (2 : ℝ) ^ k) ^ 4)⁻¹
            ≤ ((((2 : ℝ) ^ j / 3) * (1 + r₀ / (2 : ℝ) ^ k)) ^ 4)⁻¹ :=
              inv_anti₀ (by positivity) hpow_le
          _ = 81 * (2 : ℝ)⁻¹ ^ (4 * j) * ((1 + r₀ / (2 : ℝ) ^ k) ^ 4)⁻¹ := by
              rw [mul_pow, div_pow, mul_inv, inv_div, ← pow_mul, mul_comm j 4, inv_pow]
              ring
      exact hterm.trans (le_tsum (fun j =>
        ENNReal.ofReal (81 * (2 : ℝ)⁻¹ ^ (4 * j) * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
          (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) x) j)
    · simp [hxF]
  have hbw_meas : Measurable (bumpWeight 4 k c) := by
    have hcont : Continuous (bumpWeight 4 k c) := by
      have heq : bumpWeight 4 k c = fun x =>
          (1 + |x - c| / (2 : ℝ) ^ k) ^ (-(4 : ℝ)) := by ext x; simp [bumpWeight_def]
      rw [heq]
      refine Continuous.rpow_const ?_ fun x => Or.inl (by positivity)
      exact continuous_const.add
        ((continuous_abs.comp (continuous_id.sub continuous_const)).div_const _)
    exact hcont.measurable
  have hint : IntegrableOn (fun x => F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 k c x) A volume := by
    refine ((integrable_bumpWeight (N := 4) (by norm_num) k c).integrableOn).mono'
      (((measurable_const.indicator hF).mul hbw_meas).aestronglyMeasurable)
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (bumpWeight_pos 4 k c x)]
    have h1 : |F.indicator (1 : ℝ → ℝ) x| ≤ 1 := by
      by_cases hx : x ∈ F <;> simp [hx]
    nlinarith [bumpWeight_pos 4 k c x]
  have hofReal : ENNReal.ofReal (∫ x in A, F.indicator (1 : ℝ → ℝ) x * bumpWeight 4 k c x) ≤
      ENNReal.ofReal (1296 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun x =>
      mul_nonneg (Set.indicator_nonneg (fun _ _ => by norm_num) x) (bumpWeight_pos _ _ _ _).le)]
    refine (setLIntegral_mono' hA hpt).trans ?_
    rw [lintegral_tsum (f := fun j x =>
      ENNReal.ofReal (81 * (2 : ℝ)⁻¹ ^ (4 * j) * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
        (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) x) fun j =>
      (measurable_const.mul
        (measurable_const.indicator (hF.inter measurableSet_ball))).aemeasurable]
    have hterm_int : ∀ j : ℕ,
        ∫⁻ x in A, ENNReal.ofReal (81 * (2 : ℝ)⁻¹ ^ (4 * j) *
            (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) *
            (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀)).indicator (fun _ => (1 : ℝ≥0∞)) x ≤
          ENNReal.ofReal ((648 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) *
            (2 : ℝ)⁻¹ ^ j) := fun j => by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_indicator (hF.inter measurableSet_ball), setLIntegral_const, one_mul,
        Measure.restrict_apply (hF.inter measurableSet_ball)]
      have hm : volume (F ∩ ball y ((2 : ℝ) ^ (j + 2) * r₀) ∩ A) ≤
          ENNReal.ofReal (lam * (2 * ((2 : ℝ) ^ (j + 2) * r₀))) :=
        (measure_mono Set.inter_subset_left).trans
          (volume_inter_ball_le_of_not_mem_maxSuperlevel hF hlam hy (by positivity))
      refine (mul_le_mul_of_nonneg_left hm zero_le).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hpow4 : (2 : ℝ)⁻¹ ^ (4 * j) * (2 : ℝ) ^ (j + 2) = 4 * (2 : ℝ)⁻¹ ^ (3 * j) := by
        rw [pow_add, pow_mul, pow_mul]
        have : ((2 : ℝ)⁻¹ ^ 4) ^ j * (2 : ℝ) ^ j = ((2 : ℝ)⁻¹ ^ 3) ^ j := by
          rw [← mul_pow]; congr 1; norm_num
        calc ((2 : ℝ)⁻¹ ^ 4) ^ j * ((2 : ℝ) ^ j * (2 : ℝ) ^ 2)
            = (((2 : ℝ)⁻¹ ^ 4) ^ j * (2 : ℝ) ^ j) * 4 := by ring
          _ = ((2 : ℝ)⁻¹ ^ 3) ^ j * 4 := by rw [this]
          _ = 4 * ((2 : ℝ)⁻¹ ^ 3) ^ j := by ring
      have h3j : (2 : ℝ)⁻¹ ^ (3 * j) ≤ (2 : ℝ)⁻¹ ^ j :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega)
      have hr_bound : r₀ * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ)) ≤
          (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) := by
        have h1 : (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ)) =
            (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (1 + r₀ / (2 : ℝ) ^ k)⁻¹ := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add (by positivity)]; congr 1; norm_num
        rw [h1]
        have h2 : r₀ * (1 + r₀ / (2 : ℝ) ^ k)⁻¹ ≤ (2 : ℝ) ^ k := by
          rw [mul_inv_le_iff₀ (by positivity)]
          have : (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) = (2 : ℝ) ^ k + r₀ := by
            rw [mul_add, mul_one, mul_div_cancel₀ _ h2k_pos.ne']
          linarith
        calc r₀ * ((1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) * (1 + r₀ / (2 : ℝ) ^ k)⁻¹)
            = (r₀ * (1 + r₀ / (2 : ℝ) ^ k)⁻¹) * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) := by ring
          _ ≤ (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) :=
              mul_le_mul_of_nonneg_right h2 (by positivity)
      calc 81 * (2 : ℝ)⁻¹ ^ (4 * j) * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ)) *
              (lam * (2 * ((2 : ℝ) ^ (j + 2) * r₀)))
          = 162 * lam * ((2 : ℝ)⁻¹ ^ (4 * j) * (2 : ℝ) ^ (j + 2)) *
              (r₀ * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) := by ring
        _ = 648 * lam * (2 : ℝ)⁻¹ ^ (3 * j) *
              (r₀ * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(4 : ℝ))) := by rw [hpow4]; ring
        _ ≤ 648 * lam * (2 : ℝ)⁻¹ ^ j *
              ((2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) := by
            gcongr
        _ = (648 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j := by
            ring
    refine (tsum_le_tsum hterm_int).trans_eq ?_
    have hgeom : HasSum (fun j : ℕ =>
        (648 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) * (2 : ℝ)⁻¹ ^ j)
        ((648 * lam * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ))) * (1 - (2 : ℝ)⁻¹)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hgeom.summable, hgeom.tsum_eq]
    congr 1; ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hofReal

/-- Exterior `bumpWeight 4` integral without an indicator factor: shell estimate for `F = univ`. -/
lemma integral_bumpWeight_outside_le {k : ℤ} {c r₀ : ℝ} (hr₀ : (2 : ℝ) ^ k / 2 ≤ r₀)
    {A : Set ℝ} (hA : MeasurableSet A) (hA_dist : ∀ x ∈ A, r₀ ≤ |x - c|) :
    ∫ x in A, bumpWeight 4 k c x ≤
      1296 * (2 : ℝ) ^ k * (1 + r₀ / (2 : ℝ) ^ k) ^ (-(3 : ℝ)) := by
  have hnot : c ∉ maxSuperlevel Set.univ 1 := by
    simp only [maxSuperlevel, Set.mem_ofPred, not_lt, Set.indicator_univ]
    refine TauCeti.maximalFunction_le fun r hr => ?_
    rw [setLAverage_eq]
    have h1 : ∫⁻ x in ball c r, ‖(1 : ℝ → ℝ) x‖ₑ = volume (ball c r) := by
      simp
    rw [h1, ENNReal.div_self (measure_ball_pos volume c hr).ne'
      (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)]
    simp
  have h := integral_indicator_bumpWeight_outside_le MeasurableSet.univ one_pos hnot hr₀
    (by simp; linarith [two_zpow_pos k]) hA hA_dist
  simpa using h

/-- Finite Calderón–Zygmund dyadic splitting down `fuel` levels, stopping whenever a dyadic
interval is contained in `Ω`. -/
def czSplit (Ω : Set ℝ) : ℕ → ℤ → ℤ → Finset (ℤ × ℤ)
  | 0, k, n => {(k, n)}
  | fuel + 1, k, n =>
      @ite _ (dyadicInt k n ⊆ Ω) (Classical.propDecidable _)
        {(k, n)}
        (czSplit Ω fuel (k - 1) (2 * n) ∪ czSplit Ω fuel (k - 1) (2 * n + 1))

@[simp]
lemma czSplit_zero (Ω : Set ℝ) (k n : ℤ) : czSplit Ω 0 k n = {(k, n)} := by
  unfold czSplit; rfl

lemma czSplit_biUnion (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ), ⋃ q ∈ czSplit Ω fuel k n, dyadicInt q.1 q.2 = dyadicInt k n
  | 0, k, n => by simp [czSplit]
  | fuel + 1, k, n => by
    simp only [czSplit]
    split_ifs with h
    · simp
    · rw [Finset.set_biUnion_union, czSplit_biUnion Ω fuel (k - 1) (2 * n),
        czSplit_biUnion Ω fuel (k - 1) (2 * n + 1)]
      exact (dyadicInt_split k n).symm

lemma czSplit_disjoint (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ),
      ((czSplit Ω fuel k n : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).PairwiseDisjoint
        (fun q => dyadicInt q.1 q.2)
  | 0, k, n => by simp [czSplit]
  | fuel + 1, k, n => by
    simp only [czSplit]
    split_ifs with h
    · simp
    · rw [Finset.coe_union]
      refine Set.PairwiseDisjoint.union (czSplit_disjoint Ω fuel _ _)
        (czSplit_disjoint Ω fuel _ _) fun q₁ hq₁ q₂ hq₂ _ => ?_
      have hsub1 : dyadicInt q₁.1 q₁.2 ⊆ dyadicInt (k - 1) (2 * n) := by
        rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n)]
        exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2)
          (Finset.mem_coe.mp hq₁)
      have hsub2 : dyadicInt q₂.1 q₂.2 ⊆ dyadicInt (k - 1) (2 * n + 1) := by
        rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n + 1)]
        exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2)
          (Finset.mem_coe.mp hq₂)
      exact (dyadicInt_left_disjoint_right k n).mono hsub1 hsub2

lemma czSplit_scale_bounds (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ) (q : ℤ × ℤ),
      q ∈ czSplit Ω fuel k n → k - (fuel : ℤ) ≤ q.1 ∧ q.1 ≤ k
  | 0, k, n, q, hq => by
    simp only [czSplit, Finset.mem_singleton] at hq
    subst hq; simp
  | fuel + 1, k, n, q, hq => by
    simp only [czSplit] at hq
    split_ifs at hq with h
    · simp only [Finset.mem_singleton] at hq
      subst hq; omega
    · rcases Finset.mem_union.mp hq with h1 | h2
      · have := czSplit_scale_bounds Ω fuel (k - 1) (2 * n) q h1; omega
      · have := czSplit_scale_bounds Ω fuel (k - 1) (2 * n + 1) q h2; omega

lemma czSplit_stopped (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ) (q : ℤ × ℤ),
      q ∈ czSplit Ω fuel k n → k - (fuel : ℤ) < q.1 → dyadicInt q.1 q.2 ⊆ Ω
  | 0, k, n, q, hq, hlt => by
    simp only [czSplit, Finset.mem_singleton] at hq; subst hq; omega
  | fuel + 1, k, n, q, hq, hlt => by
    simp only [czSplit] at hq
    split_ifs at hq with h
    · simp only [Finset.mem_singleton] at hq; subst hq; exact h
    · rcases Finset.mem_union.mp hq with h1 | h2
      · exact czSplit_stopped Ω fuel (k - 1) (2 * n) q h1 (by omega)
      · exact czSplit_stopped Ω fuel (k - 1) (2 * n + 1) q h2 (by omega)

lemma czSplit_parent_not_sub (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ) (q : ℤ × ℤ),
      q ∈ czSplit Ω fuel k n → q.1 < k → ¬ (dyadicInt (q.1 + 1) (q.2 / 2) ⊆ Ω)
  | 0, k, n, q, hq, hlt => by
    simp only [czSplit, Finset.mem_singleton] at hq; subst hq; omega
  | fuel + 1, k, n, q, hq, hlt => by
    simp only [czSplit] at hq
    split_ifs at hq with h
    · simp only [Finset.mem_singleton] at hq; subst hq; omega
    · rcases Finset.mem_union.mp hq with h1 | h2
      · by_cases hlt' : q.1 < k - 1
        · exact czSplit_parent_not_sub Ω fuel (k - 1) (2 * n) q h1 hlt'
        · have hb := czSplit_scale_bounds Ω fuel (k - 1) (2 * n) q h1
          have hq1 : q.1 = k - 1 := by omega
          have hsub : dyadicInt q.1 q.2 ⊆ dyadicInt (k - 1) (2 * n) := by
            rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n)]
            exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2) h1
          have hq2 : q.2 = 2 * n := by
            have heq := (dyadicInt_eq_iff.mp (Set.Subset.antisymm hsub (by
              have : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) (2 * n) :=
                hsub (dyadicCenter_mem_dyadicInt _ _)
              have h1' : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) q.2 := by
                rw [hq1]; exact dyadicCenter_mem_dyadicInt _ _
              have hn := (existsUnique_mem_dyadicInt (k - 1) (dyadicCenter q.1 q.2)).unique h1' this
              rw [hq1, hn]))).2
            exact heq
          have hdiv : q.2 / 2 = n := by omega
          have hk1 : q.1 + 1 = k := by omega
          rw [hk1, hdiv]; exact h
      · by_cases hlt' : q.1 < k - 1
        · exact czSplit_parent_not_sub Ω fuel (k - 1) (2 * n + 1) q h2 hlt'
        · have hb := czSplit_scale_bounds Ω fuel (k - 1) (2 * n + 1) q h2
          have hq1 : q.1 = k - 1 := by omega
          have hsub : dyadicInt q.1 q.2 ⊆ dyadicInt (k - 1) (2 * n + 1) := by
            rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n + 1)]
            exact Set.subset_biUnion_of_mem (u := fun q : ℤ × ℤ => dyadicInt q.1 q.2) h2
          have hq2 : q.2 = 2 * n + 1 := by
            have h1' : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) q.2 := by
              rw [hq1]; exact dyadicCenter_mem_dyadicInt _ _
            have h2' : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) (2 * n + 1) :=
              hsub (dyadicCenter_mem_dyadicInt _ _)
            exact (existsUnique_mem_dyadicInt (k - 1) (dyadicCenter q.1 q.2)).unique h1' h2'
          have hdiv : q.2 / 2 = n := by omega
          have hk1 : q.1 + 1 = k := by omega
          rw [hk1, hdiv]; exact h

lemma czSplit_sum_lengths (Ω : Set ℝ) :
    ∀ (fuel : ℕ) (k n : ℤ), ∑ q ∈ czSplit Ω fuel k n, (2 : ℝ) ^ q.1 = (2 : ℝ) ^ k
  | 0, k, n => by simp [czSplit]
  | fuel + 1, k, n => by
    simp only [czSplit]
    split_ifs with h
    · simp
    · have hdisj : Disjoint (czSplit Ω fuel (k - 1) (2 * n))
          (czSplit Ω fuel (k - 1) (2 * n + 1)) := by
        rw [Finset.disjoint_left]
        intro q hq1 hq2
        have hc1 : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) (2 * n) := by
          rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n)]
          exact Set.mem_biUnion hq1 (dyadicCenter_mem_dyadicInt _ _)
        have hc2 : dyadicCenter q.1 q.2 ∈ dyadicInt (k - 1) (2 * n + 1) := by
          rw [← czSplit_biUnion Ω fuel (k - 1) (2 * n + 1)]
          exact Set.mem_biUnion hq2 (dyadicCenter_mem_dyadicInt _ _)
        exact Set.disjoint_left.mp (dyadicInt_left_disjoint_right k n) hc1 hc2
      rw [Finset.sum_union hdisj, czSplit_sum_lengths Ω fuel (k - 1) (2 * n),
        czSplit_sum_lengths Ω fuel (k - 1) (2 * n + 1)]
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by
        rw [← zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring
      linarith


/-- **Dilated-Ball Reduction**: if `ball P.spatialCenter (2^d * 2^P.k)` is not contained in
`{M(1_F) > λ}`, then `P.spatialInt` is not contained in `{M(1_F) > 2^(d + 6) * λ}`. -/
theorem not_subset_maximal_superlevel_of_ball_not_subset {F : Set ℝ} (hF : MeasurableSet F)
    {lam : ℝ} (hlam : 0 < lam) (d : ℕ) {P : Tile}
    (hball : ¬ (ball P.spatialCenter ((2 : ℝ) ^ d * (2 : ℝ) ^ P.k) ⊆ maxSuperlevel F lam)) :
    ¬ (P.spatialInt ⊆ maxSuperlevel F ((2 : ℝ) ^ (d + 6) * lam)) := by
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.mp hball
  let lam_d : ℝ := (2 : ℝ) ^ (d + 6) * lam
  have hlam_d : 0 < lam_d := by positivity
  let F_loc : Set ℝ := F ∩ threeDyadic P.k P.n
  have hFloc_m : MeasurableSet F_loc := hF.inter (measurableSet_threeDyadic P.k P.n)
  have hsub_loc : P.spatialInt ∩ maxSuperlevel F lam_d ⊆ maxSuperlevel F_loc lam_d := by
    rintro x ⟨hxP, hxΩ⟩
    rw [maxSuperlevel, Set.mem_ofPred, TauCeti.lt_maximalFunction_iff] at hxΩ ⊢
    rcases hxΩ with ⟨r, hr, hlt⟩
    have hr_lt : r < (2 : ℝ) ^ P.k := by
      by_contra hge
      push Not at hge
      have hball_sub : ball x r ⊆ ball y ((2 : ℝ) ^ (d + 2) * r) := by
        intro z hz
        rw [Metric.mem_ball, Real.dist_eq] at hz hy_ball ⊢
        have hx_c : |x - P.spatialCenter| ≤ (2 : ℝ) ^ P.k / 2 := by
          rw [Tile.spatialCenter_eq]
          rw [Tile.spatialInt_eq] at hxP
          exact abs_sub_dyadicCenter_le hxP
        have htri : |z - y| ≤ |z - x| + |x - P.spatialCenter| + |y - P.spatialCenter| := by
          calc |z - y| = |(z - x) + (x - P.spatialCenter) - (y - P.spatialCenter)| := by ring_nf
            _ ≤ |(z - x) + (x - P.spatialCenter)| + |y - P.spatialCenter| := abs_sub _ _
            _ ≤ |z - x| + |x - P.spatialCenter| + |y - P.spatialCenter| := by
                linarith [abs_add_le (z - x) (x - P.spatialCenter)]
        have hpow : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by ring
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        have h2k := two_zpow_pos P.k
        nlinarith
      have hlint : ∫⁻ z in ball x r, ‖F.indicator (1 : ℝ → ℝ) z‖ₑ ≤
          ENNReal.ofReal (lam * (2 * ((2 : ℝ) ^ (d + 2) * r))) := by
        have hfun : (fun z => ‖F.indicator (1 : ℝ → ℝ) z‖ₑ) =
            F.indicator (fun _ => (1 : ℝ≥0∞)) := by
          ext z; by_cases hz : z ∈ F <;> simp [hz]
        rw [hfun, lintegral_indicator hF, setLIntegral_const, one_mul, Measure.restrict_apply hF]
        exact (measure_mono (Set.inter_subset_inter_right F hball_sub)).trans
          (volume_inter_ball_le_of_not_mem_maxSuperlevel hF hlam hy_not (by positivity))
      rw [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (measure_ball_pos volume x hr).ne')
        (Or.inl (by rw [Real.volume_ball]; exact ENNReal.ofReal_ne_top)), Real.volume_ball,
        ← ENNReal.ofReal_mul hlam_d.le] at hlt
      have hcontr := hlt.trans_le hlint
      rw [ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hcontr
      have hpow6 : (2 : ℝ) ^ (d + 6) = 64 * (2 : ℝ) ^ d := by ring
      have hpow2 : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by ring
      have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
      dsimp only [lam_d] at hcontr
      rw [hpow6, hpow2] at hcontr
      have hpos : 0 < lam * (2 : ℝ) ^ d * r := by positivity
      linarith
    have hball_in3 : ball x r ⊆ threeDyadic P.k P.n := by
      intro z hz
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
      rw [Tile.spatialInt_eq, dyadicInt_def, Set.mem_Ico] at hxP
      rw [threeDyadic_def, Set.mem_Ico]
      push_cast
      exact ⟨by linarith, by linarith⟩
    refine ⟨r, hr, hlt.trans_eq ?_⟩
    rw [setLAverage_eq, setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun measurableSet_ball fun z hz => ?_
    have hz3 : z ∈ threeDyadic P.k P.n := hball_in3 hz
    by_cases hzF : z ∈ F
    · simp [F_loc, hzF, hz3]
    · simp [F_loc, hzF]
  have hwk := TauCeti.mul_measure_lt_maximalFunction_le volume
    (F_loc.indicator (1 : ℝ → ℝ)) (ENNReal.ofReal lam_d)
  have hfin : Module.finrank ℝ ℝ = 1 := Module.finrank_self ℝ
  rw [hfin, pow_one] at hwk
  have hFloc_int : ∫⁻ z, ‖F_loc.indicator (1 : ℝ → ℝ) z‖ₑ = volume F_loc := by
    have hfun : (fun z => ‖F_loc.indicator (1 : ℝ → ℝ) z‖ₑ) =
        F_loc.indicator (fun _ => (1 : ℝ≥0∞)) := by
      ext z; by_cases hz : z ∈ F_loc <;> simp [hz]
    rw [hfun, lintegral_indicator hFloc_m, setLIntegral_const, one_mul]
  rw [hFloc_int] at hwk
  have hFloc_vol : volume F_loc ≤
      ENNReal.ofReal (lam * (2 * ((2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ P.k))) := by
    have hy_ball' : y ∈ ball (dyadicCenter P.k P.n) ((2 : ℝ) ^ d * (2 : ℝ) ^ P.k) := by
      simpa [Tile.spatialCenter_eq] using hy_ball
    exact (measure_mono (Set.inter_subset_inter_right F
      (threeDyadic_subset_ball_of_ball hy_ball'))).trans
      (volume_inter_ball_le_of_not_mem_maxSuperlevel hF hlam hy_not (by positivity))
  intro hsub_all
  have heq_inter : P.spatialInt ∩ maxSuperlevel F lam_d = P.spatialInt :=
    Set.inter_eq_left.mpr hsub_all
  have hle_vol : ENNReal.ofReal lam_d * volume P.spatialInt ≤
      4 * ENNReal.ofReal (lam * (2 * ((2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ P.k))) := by
    calc ENNReal.ofReal lam_d * volume P.spatialInt
        = ENNReal.ofReal lam_d * volume (P.spatialInt ∩ maxSuperlevel F lam_d) := by rw [heq_inter]
      _ ≤ ENNReal.ofReal lam_d * volume (maxSuperlevel F_loc lam_d) := by gcongr
      _ ≤ 4 * volume F_loc := hwk
      _ ≤ 4 * ENNReal.ofReal (lam * (2 * ((2 : ℝ) ^ (d + 2) * (2 : ℝ) ^ P.k))) := by gcongr
  rw [Tile.spatialInt_eq, volume_dyadicInt, ← ENNReal.ofReal_mul hlam_d.le,
    show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)] at hle_vol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_vol
  have hpow6 : (2 : ℝ) ^ (d + 6) = 64 * (2 : ℝ) ^ d := by ring
  have hpow2 : (2 : ℝ) ^ (d + 2) = 4 * (2 : ℝ) ^ d := by ring
  have h2d : (0 : ℝ) < (2 : ℝ) ^ d := by positivity
  have h2k : (0 : ℝ) < (2 : ℝ) ^ P.k := two_zpow_pos P.k
  dsimp only [lam_d] at hreal
  rw [hpow6, hpow2] at hreal
  have hpos : 0 < lam * (2 : ℝ) ^ d * (2 : ℝ) ^ P.k := by positivity
  linarith

end CarlesonHunt

end
