module

public import PaperLib.Probability.ReversibleDiffusion.Basic

import PaperLib.Probability.Martingale.ConvexComposition

/-!
# Lyons–Zheng Dirichlet-Energy Exit Estimates and Critical Non-Explosion

Standard Lean axioms forward–backward martingale exit estimates and critical non-explosion criteria
for
symmetric divergence-form diffusions `IsLocalDivFormDiffusion π a ℱ P X` on
`EuclideanSpace ℝ (Fin d)`:

1. **Lyons–Zheng $14 T$ Dirichlet-energy ball-exit bound**: localized $\pi$-weighted ball-exit
   probability bound via the reflected Lyons–Zheng forward–backward martingale decomposition and
   Doob's $L^2$ maximal inequality along dyadic grids
   (`IsLocalDivFormDiffusion.lintegral_ballExitTime_le_dirichlet_energy`,
   `IsLocalDivFormDiffusion.lintegral_ballExitTime_le_lintegral_dirichlet_energy`).
2. **Critical non-explosion from vanishing cutoff Dirichlet energy**: upgrading vanishing cutoff
   Dirichlet energy and pre-explosion transition densities (`HasPreExplosionTransitionDensity`) to
   global non-explosion (`IsLocalDivFormDiffusion.isNonExplosive_of_dirichlet_decay`).

## Main declarations

* `ProbabilityTheory.IsLocalDivFormDiffusion.lintegral_ballExitTime_le_dirichlet_energy`,
  `ProbabilityTheory.IsLocalDivFormDiffusion.lintegral_ballExitTime_le_lintegral_dirichlet_energy`.
* `ProbabilityTheory.IsLocalDivFormDiffusion.isNonExplosive_of_dirichlet_decay`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ProbabilityTheory

section LyonsZhengExit

variable {d : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {π a : EuclideanSpace ℝ (Fin d) → ℝ}
  {ℱ : Filtration ℝ≥0 mΩ}
  {P : EuclideanSpace ℝ (Fin d) → Measure Ω}
  {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}

/-- **Lyons–Zheng $14 T$ Dirichlet-energy ball-exit bound**: for any $0 < R_0 < R$, $T > 0$, and
$u \in C^2(\mathbb{R}^d)$ with $u \equiv 1$ on $B_{R_0}(0)$ and $u \equiv 0$ on
$\{\|x\| \ge R\}$,
$\int_{B_{R_0}} P_x(\zeta_R \le T) \pi(x)\,\mathrm{d}x \le
14 T \int_{B_{2 R}} \pi(x) a(x) \|\nabla u(x)\|^2\,\mathrm{d}x$. -/
theorem IsLocalDivFormDiffusion.lintegral_ballExitTime_le_dirichlet_energy
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x)
    {R₀ R T : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu1 : ∀ x ∈ Metric.ball 0 R₀, u x = 1)
    (hu0 : ∀ x, R ≤ ‖x‖ → u x = 0) :
    ∫⁻ x in Metric.ball 0 R₀,
      P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x) ≤
    ENNReal.ofReal (14 * T * ∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) := by
  obtain ⟨Ω', mΩ', P_R, 𝒢_F, 𝒢_B, Y, M, N, hPR_prob, hcont, hmeas, hmart,
    hMT_Lp, hNT_Lp, hMT_sq, hNT_sq, hLZ_ae, hexit_le⟩ :=
    h.reflected_lyons_zheng hR₀ hR hT hu hu1 hu0
  let instmΩ' : MeasurableSpace Ω' := mΩ'
  have hR_pos : 0 < R := hR₀.trans hR
  have hπ_int : IntegrableOn π (Metric.ball 0 (2 * R)) volume :=
    (hπ_cont.continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
  have hsub_R : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R ⊆ Metric.ball 0 (2 * R) :=
    fun y hy ↦ by
      rw [mem_closedBall, dist_zero_right] at hy
      rw [mem_ball, dist_zero_right]; linarith
  obtain ⟨x₀, _, hx₀⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
    ⟨0, mem_closedBall_self hR_pos.le⟩ hπ_cont.continuousOn
  have hvol_R_pos :
      (0 : ℝ) < (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal :=
    ENNReal.toReal_pos
      ((Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) hR_pos).trans_le
        (measure_mono Metric.ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  set I_π : ℝ := ∫ x in Metric.ball 0 (2 * R), π x
  have hI_π_pos : 0 < I_π :=
    calc 0 < π x₀ * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R)).toReal :=
          mul_pos (hπ_pos x₀) hvol_R_pos
      _ = ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, π x₀ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
      _ ≤ ∫ x in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R, π x :=
          setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
            (hπ_int.mono_set hsub_R) measurableSet_closedBall hx₀
      _ ≤ I_π := setIntegral_mono_set hπ_int
          (Eventually.of_forall fun x ↦ (hπ_pos x).le) (Eventually.of_forall hsub_R)
  have hlint_π : ∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (π x) = ENNReal.ofReal I_π :=
    (ofReal_integral_eq_lintegral_ofReal hπ_int
      (Eventually.of_forall fun x ↦ (hπ_pos x).le)).symm
  set E_dir : ℝ := ∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2
  have hE_dir_nn : 0 ≤ E_dir := by
    have hnn : 0 ≤ ∫ ω', (M T ω') ^ 2 ∂P_R := integral_nonneg fun _ ↦ sq_nonneg _
    rw [hMT_sq] at hnn
    have hpos : 0 < 2 * T * I_π⁻¹ := mul_pos (mul_pos zero_lt_two hT) (inv_pos.mpr hI_π_pos)
    nlinarith
  let s : ℕ → ℕ → ℝ≥0 := fun m k ↦ (min T ((k : ℝ) * T / (2 : ℝ) ^ m)).toNNReal
  have hs_coe : ∀ m k, ((s m k : ℝ≥0) : ℝ) = min T ((k : ℝ) * T / (2 : ℝ) ^ m) :=
    fun m k ↦ Real.coe_toNNReal _ (le_min hT.le (by positivity))
  have hs_mem : ∀ m k, ((s m k : ℝ≥0) : ℝ) ∈ Icc 0 T := fun m k ↦
    ⟨NNReal.coe_nonneg _, (hs_coe m k).trans_le (min_le_left _ _)⟩
  have hs_mono : ∀ m, Monotone (s m) := fun m i j hij ↦ by
    refine Real.toNNReal_mono (min_le_min_left T ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hT.le) (by positivity)
  have hs_top : ∀ m, ((s m (2 ^ m) : ℝ≥0) : ℝ) = T := fun m ↦ by
    rw [hs_coe, Nat.cast_pow, Nat.cast_ofNat,
      mul_div_cancel_left₀ T (pow_ne_zero m two_ne_zero), min_self]
  have hs_double : ∀ m k, s m k = s (m + 1) (2 * k) := fun m k ↦ by
    dsimp only [s]; congr 2
    push_cast; rw [pow_succ']; field_simp
  let M_sup : ℕ → Ω' → ℝ := fun m ↦ partialSups (fun k ω' ↦ ‖M (s m k) ω'‖) (2 ^ m)
  let N_sup : ℕ → Ω' → ℝ := fun m ↦ partialSups (fun k ω' ↦ ‖N (s m k) ω'‖) (2 ^ m)
  have hMsup_nn : ∀ m ω', 0 ≤ M_sup m ω' := fun m ω' ↦
    (norm_nonneg (M (s m 0) ω')).trans
      (Pi.le_def.mp (le_partialSups_of_le (fun k ω' ↦ ‖M (s m k) ω'‖) (Nat.zero_le _)) ω')
  have hNsup_nn : ∀ m ω', 0 ≤ N_sup m ω' := fun m ω' ↦
    (norm_nonneg (N (s m 0) ω')).trans
      (Pi.le_def.mp (le_partialSups_of_le (fun k ω' ↦ ‖N (s m k) ω'‖) (Nat.zero_le _)) ω')
  have hMsup_meas : ∀ m, Measurable (M_sup m) := fun m ↦ by
    dsimp only [M_sup]; rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
      fun j _ ↦ (hmeas (s m j) (hs_mem m j)).2.1.norm
  have hNsup_meas : ∀ m, Measurable (N_sup m) := fun m ↦ by
    dsimp only [N_sup]; rw [partialSups_apply]
    exact Finset.sup'_induction _ _ (fun _ hf _ hg ↦ hf.sup hg)
      fun j _ ↦ (hmeas (s m j) (hs_mem m j)).2.2.norm
  have hMsup_mono : Monotone M_sup := monotone_nat_of_le_succ fun m ω' ↦ by
    dsimp only [M_sup]
    rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [hs_double m k]
    have hk2 : 2 * k ≤ 2 ^ (m + 1) := by
      have hk' : k ≤ 2 ^ m := Finset.mem_Iic.mp hk
      rw [pow_succ']; omega
    exact Finset.le_sup' (fun j ↦ ‖M (s (m + 1) j) ω'‖) (Finset.mem_Iic.mpr hk2)
  have hNsup_mono : Monotone N_sup := monotone_nat_of_le_succ fun m ω' ↦ by
    dsimp only [N_sup]
    rw [Pi.partialSups_apply, Pi.partialSups_apply, partialSups_apply, partialSups_apply]
    refine Finset.sup'_le _ _ fun k hk ↦ ?_
    rw [hs_double m k]
    have hk2 : 2 * k ≤ 2 ^ (m + 1) := by
      have hk' : k ≤ 2 ^ m := Finset.mem_Iic.mp hk
      rw [pow_succ']; omega
    exact Finset.le_sup' (fun j ↦ ‖N (s (m + 1) j) ω'‖) (Finset.mem_Iic.mpr hk2)
  let Z : ℕ → Ω' → ℝ := fun m ω' ↦ (1 / 2 : ℝ) * (M_sup m ω' + |N T ω'| + N_sup m ω')
  have hZ_nn : ∀ m ω', 0 ≤ Z m ω' := fun m ω' ↦
    mul_nonneg (by norm_num)
      (add_nonneg (add_nonneg (hMsup_nn m ω') (abs_nonneg _)) (hNsup_nn m ω'))
  have hZ_meas : ∀ m, Measurable (Z m) := fun m ↦
    measurable_const.mul (((hMsup_meas m).add
      (continuous_abs.measurable.comp (hmeas T ⟨hT.le, le_rfl⟩).2.2)).add (hNsup_meas m))
  have hZ_mono : Monotone Z := fun m₁ m₂ hm ω' ↦ by
    dsimp only [Z]; linarith [hMsup_mono hm ω', hNsup_mono hm ω']
  have hZ_sq_le : ∀ m,
      ∫⁻ ω', ENNReal.ofReal ((Z m ω') ^ 2) ∂P_R ≤
        ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) := by
    intro m
    obtain ⟨hMm, hNm⟩ := hmart (s m) (hs_mono m) (fun k ↦ (hs_mem m k).2)
    have hMT_eq : (fun ω' ↦ M (s m (2 ^ m)) ω') = M T := by ext ω'; rw [hs_top m]
    have hNT_eq : (fun ω' ↦ N (s m (2 ^ m)) ω') = N T := by ext ω'; rw [hs_top m]
    have h2_eq : (ENNReal.ofReal (2 : ℝ)) = 2 := by norm_num
    have hMT_Lp' : MemLp (fun ω' ↦ M (s m (2 ^ m)) ω') (ENNReal.ofReal 2) P_R := by
      rwa [hMT_eq, h2_eq]
    have hNT_Lp' : MemLp (fun ω' ↦ N (s m (2 ^ m)) ω') (ENNReal.ofReal 2) P_R := by
      rwa [hNT_eq, h2_eq]
    have hMsup_int : Integrable (fun ω' ↦ (M_sup m ω') ^ 2) P_R := by
      have hlp := hMm.memLp_partialSups_norm (by rw [h2_eq]; norm_num) hMT_Lp'
      rw [h2_eq] at hlp; exact hlp.integrable_sq
    have hNsup_int : Integrable (fun ω' ↦ (N_sup m ω') ^ 2) P_R := by
      have hlp := hNm.memLp_partialSups_norm (by rw [h2_eq]; norm_num) hNT_Lp'
      rw [h2_eq] at hlp; exact hlp.integrable_sq
    have hNT_int : Integrable (fun ω' ↦ (N T ω') ^ 2) P_R := hNT_Lp.integrable_sq
    have hDoob_M : ∫ ω', (M_sup m ω') ^ 2 ∂P_R ≤ 4 * ∫ ω', (M T ω') ^ 2 ∂P_R := by
      have hd := hMm.integral_rpow_partialSups_norm_le (2 ^ m) one_lt_two hMT_Lp'
      simpa only [M_sup, Real.rpow_two, show ((2 : ℝ) / (2 - 1)) ^ 2 = 4 by norm_num,
        hMT_eq, Real.norm_eq_abs, sq_abs] using hd
    have hDoob_N : ∫ ω', (N_sup m ω') ^ 2 ∂P_R ≤ 4 * ∫ ω', (N T ω') ^ 2 ∂P_R := by
      have hd := hNm.integral_rpow_partialSups_norm_le (2 ^ m) one_lt_two hNT_Lp'
      simpa only [N_sup, Real.rpow_two, show ((2 : ℝ) / (2 - 1)) ^ 2 = 4 by norm_num,
        hNT_eq, Real.norm_eq_abs, sq_abs] using hd
    have hcs : ∀ ω', (Z m ω') ^ 2 ≤
        (3 / 4 : ℝ) * (((M_sup m ω') ^ 2 + (N T ω') ^ 2) + (N_sup m ω') ^ 2) := fun ω' ↦ by
      dsimp only [Z]
      have h1 : ((1 / 2 : ℝ) * (M_sup m ω' + |N T ω'| + N_sup m ω')) ^ 2 ≤
          (3 / 4 : ℝ) * ((M_sup m ω') ^ 2 + |N T ω'| ^ 2 + (N_sup m ω') ^ 2) := by
        nlinarith [sq_nonneg (M_sup m ω' - |N T ω'|), sq_nonneg (M_sup m ω' - N_sup m ω'),
          sq_nonneg (|N T ω'| - N_sup m ω')]
      rwa [sq_abs] at h1
    have hZ_int : Integrable (fun ω' ↦ (Z m ω') ^ 2) P_R :=
      (((hMsup_int.add hNT_int).add hNsup_int).const_mul (3 / 4)).mono'
        ((hZ_meas m).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hcs ω')
    have hint_le : ∫ ω', (Z m ω') ^ 2 ∂P_R ≤ 14 * T * I_π⁻¹ * E_dir := by
      have h1 := integral_mono hZ_int
        (((hMsup_int.add hNT_int).add hNsup_int).const_mul (3 / 4)) hcs
      have hsum : ∫ ω', ((M_sup m ω') ^ 2 + (N T ω') ^ 2) + (N_sup m ω') ^ 2 ∂P_R =
          (∫ ω', (M_sup m ω') ^ 2 ∂P_R + ∫ ω', (N T ω') ^ 2 ∂P_R) +
            ∫ ω', (N_sup m ω') ^ 2 ∂P_R :=
        (integral_add (hMsup_int.add hNT_int) hNsup_int).trans
          (congrArg (· + _) (integral_add hMsup_int hNT_int))
      dsimp only [Pi.add_apply] at h1
      rw [integral_const_mul, hsum] at h1
      have hTE_nn : 0 ≤ T * I_π⁻¹ * E_dir :=
        mul_nonneg (mul_nonneg hT.le (inv_nonneg.mpr hI_π_pos.le)) hE_dir_nn
      linarith [hMT_sq, hNT_sq]
    rw [← ofReal_integral_eq_lintegral_ofReal hZ_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hint_le
  let g : ℕ → Ω' → ℝ≥0∞ := fun m ω' ↦ ENNReal.ofReal ((Z m ω') ^ 2)
  have hg_meas : ∀ m, Measurable (g m) := fun m ↦ ((hZ_meas m).pow_const 2).ennreal_ofReal
  have hg_mono : Monotone g := fun m₁ m₂ hm ω' ↦
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hZ_nn m₁ ω') (hZ_mono hm ω') 2)
  have hsup_int_le :
      ∫⁻ ω', (⨆ m : ℕ, g m ω') ∂P_R ≤ ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) := by
    rw [lintegral_iSup hg_meas hg_mono]; exact iSup_le hZ_sq_le
  let A_sup : Set Ω' := {ω' | (1 : ℝ≥0∞) ≤ ⨆ m : ℕ, g m ω'}
  have hAsup_le : P_R A_sup ≤ ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) := by
    have hmarkov :=
      mul_meas_ge_le_lintegral₀ (μ := P_R) (Measurable.iSup hg_meas).aemeasurable (1 : ℝ≥0∞)
    rw [one_mul] at hmarkov
    exact hmarkov.trans hsup_int_le
  let G_bad : Set Ω' := {ω' | ¬ ∀ t ∈ Icc 0 T,
    u (Y t ω') - u (Y 0 ω') = (1 / 2) * M t ω' - (1 / 2) * (N T ω' - N (T - t) ω')}
  have hGbad_null : P_R G_bad = 0 := ae_iff.mp hLZ_ae
  have hE_sub : {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖} ⊆
      A_sup ∪ G_bad := by
    rintro ω' ⟨hY0, t₀, ht₀_mem, ht₀_norm⟩
    by_cases hLZ : ∀ t ∈ Icc 0 T,
        u (Y t ω') - u (Y 0 ω') = (1 / 2) * M t ω' - (1 / 2) * (N T ω' - N (T - t) ω')
    · left
      have hdiff_t₀ := hLZ t₀ ht₀_mem
      rw [hu0 (Y t₀ ω') ht₀_norm, hu1 (Y 0 ω') hY0] at hdiff_t₀
      have h1_le : 1 ≤ (1 / 2 : ℝ) * (|M t₀ ω'| + |N T ω'| + |N (T - t₀) ω'|) := by
        linarith [neg_le_abs (M t₀ ω'), le_abs_self (N T ω'), neg_le_abs (N (T - t₀) ω')]
      let k : ℕ → ℕ := fun m ↦ ⌊t₀ / T * (2 : ℝ) ^ m⌋₊
      have hk_le : ∀ m, k m ≤ 2 ^ m := fun m ↦ by
        have h1 : t₀ / T * (2 : ℝ) ^ m ≤ ((2 ^ m : ℕ) : ℝ) := by
          rw [Nat.cast_pow, Nat.cast_ofNat]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one hT).mpr ht₀_mem.2)
        exact Nat.cast_le.mp ((Nat.floor_le (div_nonneg ht₀_mem.1 hT.le |>
          fun h0 ↦ mul_nonneg h0 (by positivity))).trans h1)
      have hsk_val : ∀ m, ((s m (k m) : ℝ≥0) : ℝ) = (k m : ℝ) * T / (2 : ℝ) ^ m := fun m ↦ by
        rw [hs_coe, min_eq_right]
        have hk' : (k m : ℝ) ≤ (2 : ℝ) ^ m := by
          simpa only [Nat.cast_pow, Nat.cast_ofNat] using
            (Nat.cast_le.mpr (hk_le m) : (k m : ℝ) ≤ _)
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
      have hsk_rev : ∀ m, ((s m (2 ^ m - k m) : ℝ≥0) : ℝ) = T - ((s m (k m) : ℝ≥0) : ℝ) :=
        fun m ↦ by
          have hsub_val : ((2 ^ m - k m : ℕ) : ℝ) * T / (2 : ℝ) ^ m =
              T - (k m : ℝ) * T / (2 : ℝ) ^ m := by
            rw [Nat.cast_sub (hk_le m), Nat.cast_pow, Nat.cast_ofNat]; field_simp
          have hnn : 0 ≤ (k m : ℝ) * T / (2 : ℝ) ^ m := by positivity
          rw [hsk_val, hs_coe, hsub_val, min_eq_right (by linarith)]
      have hsk_tend : Tendsto (fun m : ℕ ↦ ((s m (k m) : ℝ≥0) : ℝ)) atTop (𝓝 t₀) := by
        have hlo : ∀ m : ℕ, t₀ - T * (1 / 2 : ℝ) ^ m ≤ ((s m (k m) : ℝ≥0) : ℝ) := fun m ↦ by
          rw [hsk_val]
          have hfl : t₀ / T * (2 : ℝ) ^ m - 1 ≤ (k m : ℝ) := by
            linarith [Nat.lt_floor_add_one (t₀ / T * (2 : ℝ) ^ m)]
          have hmul := mul_le_mul_of_nonneg_right hfl
            (div_nonneg hT.le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ m))
          have hsimp1 : (t₀ / T * (2 : ℝ) ^ m - 1) * (T / (2 : ℝ) ^ m) =
              t₀ - T * (1 / 2 : ℝ) ^ m := by
            rw [one_div_pow]; field_simp [hT.ne']
          have hsimp2 : (k m : ℝ) * (T / (2 : ℝ) ^ m) = (k m : ℝ) * T / (2 : ℝ) ^ m :=
            (mul_div_assoc _ _ _).symm
          rwa [hsimp1, hsimp2] at hmul
        have hhi : ∀ m : ℕ, ((s m (k m) : ℝ≥0) : ℝ) ≤ t₀ := fun m ↦ by
          rw [hsk_val, div_le_iff₀ (by positivity)]
          have hfl : (k m : ℝ) ≤ t₀ / T * (2 : ℝ) ^ m :=
            Nat.floor_le (mul_nonneg (div_nonneg ht₀_mem.1 hT.le) (by positivity))
          have hmul := mul_le_mul_of_nonneg_right hfl hT.le
          have hsimp : t₀ / T * (2 : ℝ) ^ m * T = t₀ * (2 : ℝ) ^ m := by
            field_simp [hT.ne']
          rwa [hsimp] at hmul
        have hlim_lo : Tendsto (fun m : ℕ ↦ t₀ - T * (1 / 2 : ℝ) ^ m) atTop (𝓝 t₀) := by
          simpa using tendsto_const_nhds.sub
            ((tendsto_pow_atTop_nhds_zero_of_lt_one
              (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T)
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo tendsto_const_nhds hlo hhi
      have hsk_nhds : Tendsto (fun m : ℕ ↦ ((s m (k m) : ℝ≥0) : ℝ)) atTop (𝓝[Icc 0 T] t₀) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsk_tend
          (Eventually.of_forall fun m ↦ hs_mem m (k m))
      have hrev_nhds : Tendsto (fun m : ℕ ↦ T - ((s m (k m) : ℝ≥0) : ℝ))
          atTop (𝓝[Icc 0 T] (T - t₀)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_const_nhds.sub hsk_tend)
          (Eventually.of_forall fun m ↦ by
            have hm := hs_mem m (k m); exact ⟨by linarith [hm.2], by linarith [hm.1]⟩)
      let w : ℕ → ℝ := fun m ↦
        (1 / 2 : ℝ) * (|M (s m (k m)) ω'| + |N T ω'| + |N (T - s m (k m)) ω'|)
      have hw_tend : Tendsto (fun m ↦ ENNReal.ofReal ((w m) ^ 2)) atTop
          (𝓝 (ENNReal.ofReal
            (((1 / 2 : ℝ) * (|M t₀ ω'| + |N T ω'| + |N (T - t₀) ω'|)) ^ 2))) := by
        have hM_lim : Tendsto (fun m ↦ |M (s m (k m)) ω'|) atTop (𝓝 |M t₀ ω'|) :=
          continuous_abs.continuousAt.tendsto.comp
            (((hcont ω').2.1 t₀ ht₀_mem).tendsto.comp hsk_nhds)
        have hN_lim : Tendsto (fun m ↦ |N (T - s m (k m)) ω'|) atTop (𝓝 |N (T - t₀) ω'|) :=
          continuous_abs.continuousAt.tendsto.comp
            (((hcont ω').2.2 (T - t₀)
              ⟨by linarith [ht₀_mem.2], by linarith [ht₀_mem.1]⟩).tendsto.comp hrev_nhds)
        have hw_lim : Tendsto w atTop
            (𝓝 ((1 / 2 : ℝ) * (|M t₀ ω'| + |N T ω'| + |N (T - t₀) ω'|))) :=
          ((hM_lim.add tendsto_const_nhds).add hN_lim).const_mul (1 / 2)
        exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hw_lim.pow 2)
      have hw_le_sup : ∀ m : ℕ, ENNReal.ofReal ((w m) ^ 2) ≤ ⨆ j : ℕ, g j ω' := fun m ↦ by
        have hw_nn : 0 ≤ w m := by dsimp only [w]; positivity
        have hM_le : |M (s m (k m)) ω'| ≤ M_sup m ω' := by
          rw [← Real.norm_eq_abs]
          exact Pi.le_def.mp (le_partialSups_of_le (fun j ω' ↦ ‖M (s m j) ω'‖) (hk_le m)) ω'
        have hN_le : |N (T - s m (k m)) ω'| ≤ N_sup m ω' := by
          rw [← hsk_rev m, ← Real.norm_eq_abs]
          exact Pi.le_def.mp
            (le_partialSups_of_le (fun j ω' ↦ ‖N (s m j) ω'‖) (Nat.sub_le _ _)) ω'
        have hw_le_Z : w m ≤ Z m ω' := by
          dsimp only [w, Z]; linarith [hM_le, hN_le]
        exact (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hw_nn hw_le_Z 2)).trans
          (le_iSup (fun j : ℕ ↦ g j ω') m)
      have hge1 : (1 : ℝ≥0∞) ≤
          ENNReal.ofReal (((1 / 2 : ℝ) * (|M t₀ ω'| + |N T ω'| + |N (T - t₀) ω'|)) ^ 2) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by nlinarith)
      exact hge1.trans (le_of_tendsto' hw_tend hw_le_sup)
    · exact Or.inr hLZ
  have hPR_le : P_R {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖} ≤
      ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) :=
    calc P_R {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖}
        ≤ P_R (A_sup ∪ G_bad) := measure_mono hE_sub
      _ ≤ P_R A_sup + P_R G_bad := measure_union_le _ _
      _ = P_R A_sup := by rw [hGbad_null, add_zero]
      _ ≤ ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) := hAsup_le
  calc ∫⁻ x in Metric.ball 0 R₀,
          P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x)
      ≤ (∫⁻ x in Metric.ball 0 (2 * R), ENNReal.ofReal (π x)) *
          P_R {ω' | Y 0 ω' ∈ Metric.ball 0 R₀ ∧ ∃ t ∈ Icc 0 T, R ≤ ‖Y t ω'‖} := hexit_le
    _ ≤ ENNReal.ofReal I_π * ENNReal.ofReal (14 * T * I_π⁻¹ * E_dir) := by
        rw [hlint_π]; exact mul_le_mul_of_nonneg_left hPR_le zero_le
    _ = ENNReal.ofReal (14 * T * E_dir) := by
        rw [← ENNReal.ofReal_mul hI_π_pos.le]; congr 1; field_simp [hI_π_pos.ne']

/-- **Lyons–Zheng $14 T$ Dirichlet-energy ball-exit bound (`lintegral` RHS form)**: when $a$ is
continuous and strictly positive, the right-hand side of
`lintegral_ballExitTime_le_dirichlet_energy` equals
$\mathrm{ofReal}(14 T) \int^-_{B_{2 R}} \mathrm{ofReal}(\pi(x) a(x) \|\nabla u(x)\|^2)\,
\mathrm{d}x$. -/
theorem IsLocalDivFormDiffusion.lintegral_ballExitTime_le_lintegral_dirichlet_energy
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x)
    (ha_cont : Continuous a) (ha_pos : ∀ x, 0 < a x)
    {R₀ R T : ℝ} (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 < T)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 2 u)
    (hu1 : ∀ x ∈ Metric.ball 0 R₀, u x = 1)
    (hu0 : ∀ x, R ≤ ‖x‖ → u x = 0) :
    ∫⁻ x in Metric.ball 0 R₀,
      P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x) ≤
    ENNReal.ofReal (14 * T) * ∫⁻ x in Metric.ball 0 (2 * R),
      ENNReal.ofReal (π x * a x * ‖eucGrad u x‖ ^ 2) := by
  have hgrad_cont : Continuous (fun x ↦ ‖eucGrad u x‖ ^ 2) := by
    have heq : (fun x ↦ ‖eucGrad u x‖ ^ 2) = fun x ↦ ‖fderiv ℝ u x‖ ^ 2 := by
      ext x; rw [norm_eucGrad]
    rw [heq]
    exact ((hu.continuous_fderiv (by norm_num)).norm).pow 2
  have hint :
      IntegrableOn (fun x ↦ π x * a x * ‖eucGrad u x‖ ^ 2) (Metric.ball 0 (2 * R)) volume :=
    (((hπ_cont.mul ha_cont).mul hgrad_cont).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 (2 * R))).mono_set Metric.ball_subset_closedBall
  have hnn : ∀ x, 0 ≤ π x * a x * ‖eucGrad u x‖ ^ 2 := fun x ↦
    mul_nonneg (mul_nonneg (hπ_pos x).le (ha_pos x).le) (sq_nonneg _)
  calc ∫⁻ x in Metric.ball 0 R₀,
          P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x)
      ≤ ENNReal.ofReal
          (14 * T * ∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) :=
        h.lintegral_ballExitTime_le_dirichlet_energy hπ_cont hπ_pos hR₀ hR hT hu hu1 hu0
    _ = ENNReal.ofReal (14 * T) * ∫⁻ x in Metric.ball 0 (2 * R),
          ENNReal.ofReal (π x * a x * ‖eucGrad u x‖ ^ 2) := by
        rw [ENNReal.ofReal_mul (by positivity),
          ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)]

/-- **Critical non-explosion from vanishing cutoff Dirichlet energy**: if $(P, X)$ admits a
pre-explosion transition density (`HasPreExplosionTransitionDensity`) and for every $R_0 > 0$ and
$\varepsilon > 0$ there exist $R > R_0$ and a $C^2$ cutoff $u$ ($u \equiv 1$ on $B_{R_0}$,
$u \equiv 0$ outside $B_R$) with $\int_{B_{2 R}} \pi a \|\nabla u\|^2 \le \varepsilon$, then
$(P, X)$ is globally non-explosive (`IsNonExplosiveProcess P (ballExplosionTime X)`). -/
theorem IsLocalDivFormDiffusion.isNonExplosive_of_dirichlet_decay
    (h : IsLocalDivFormDiffusion π a ℱ P X)
    {tdens : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hpre : HasPreExplosionTransitionDensity π P X tdens)
    (hπ_cont : Continuous π) (hπ_pos : ∀ x, 0 < π x)
    (hdecay : ∀ R₀ : ℝ, 0 < R₀ → ∀ ε : ℝ, 0 < ε →
      ∃ R : ℝ, R₀ < R ∧ ∃ u : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ 2 u ∧ (∀ x ∈ Metric.ball 0 R₀, u x = 1) ∧ (∀ x, R ≤ ‖x‖ → u x = 0) ∧
        ∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2 ≤ ε) :
    IsNonExplosiveProcess P (ballExplosionTime X) := by
  have hball_zero : ∀ k m : ℕ,
      ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1),
        P x {ω | ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} *
          ENNReal.ofReal (π x) = 0 := by
    intro k m
    set R₀ : ℝ := (k : ℝ) + 1
    set T : ℝ := (m : ℝ) + 1
    have hR₀ : 0 < R₀ := by positivity
    have hT : 0 < T := by positivity
    set I_km : ℝ≥0∞ := ∫⁻ x in Metric.ball (0 : EuclideanSpace ℝ (Fin d)) R₀,
      P x {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x)
    by_contra hne
    obtain ⟨δ, hδ_pos, hδ_lt⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < I_km := by
      by_cases htop : I_km = ∞
      · exact ⟨1, zero_lt_one, htop ▸ ENNReal.ofReal_lt_top⟩
      · have hp : 0 < I_km.toReal := ENNReal.toReal_pos hne htop
        refine ⟨I_km.toReal / 2, half_pos hp, ?_⟩
        conv_rhs => rw [← ENNReal.ofReal_toReal htop]
        exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr (half_lt_self hp)
    obtain ⟨R, hR, u, hu_cd, hu1, hu0, hu_le⟩ :=
      hdecay R₀ hR₀ (δ / (14 * T)) (div_pos hδ_pos (by positivity))
    obtain ⟨n, hn⟩ := exists_nat_gt R
    have hsub_exit : {ω | ballExplosionTime X ω ≤ ENNReal.ofReal T} ⊆
        {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} := fun ω hω ↦
      (ballExitTime_mono X hn.le ω).trans
        ((le_iSup (fun j : ℕ ↦ ballExitTime X (j : ℝ) ω) n).trans hω)
    have hI_le : I_km ≤ ENNReal.ofReal δ :=
      calc I_km
          ≤ ∫⁻ x in Metric.ball 0 R₀,
              P x {ω | ballExitTime X R ω ≤ ENNReal.ofReal T} * ENNReal.ofReal (π x) :=
            lintegral_mono fun x ↦ mul_le_mul_of_nonneg_right (measure_mono hsub_exit) zero_le
        _ ≤ ENNReal.ofReal
              (14 * T * ∫ x in Metric.ball 0 (2 * R), π x * a x * ‖eucGrad u x‖ ^ 2) :=
            h.lintegral_ballExitTime_le_dirichlet_energy hπ_cont hπ_pos hR₀ hR hT hu_cd hu1 hu0
        _ ≤ ENNReal.ofReal (14 * T * (δ / (14 * T))) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hu_le (by positivity))
        _ = ENNReal.ofReal δ := by congr 1; field_simp [hT.ne']
    exact hI_le.not_gt hδ_lt
  have hae_vol : ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
      P y {ω | ballExplosionTime X ω < ∞} = 0 := by
    have hae_pair : ∀ q : ℕ × ℕ, ∀ᵐ y : EuclideanSpace ℝ (Fin d) ∂volume,
        y ∈ Metric.ball 0 ((q.1 : ℝ) + 1) →
          P y {ω | ballExplosionTime X ω ≤ ENNReal.ofReal ((q.2 : ℝ) + 1)} = 0 := by
      rintro ⟨k, m⟩
      have hm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
          P y {ω | ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} *
            ENNReal.ofReal (π y)) :=
        (h.measurable_prob (measurableSet_le h.measurable_explosion measurable_const)).mul
          hπ_cont.measurable.ennreal_ofReal
      have hae := (ae_restrict_iff' measurableSet_ball).mp
        ((lintegral_eq_zero_iff hm).mp (hball_zero k m))
      filter_upwards [hae] with y hy hmem
      exact (mul_eq_zero.mp (hy hmem)).resolve_right (ENNReal.ofReal_pos.mpr (hπ_pos y)).ne'
    filter_upwards [ae_all_iff.mpr hae_pair] with y hy
    obtain ⟨k, hk⟩ := exists_nat_gt ‖y‖
    have hmem : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) ((k : ℝ) + 1) := by
      rw [mem_ball, dist_zero_right]; linarith
    have hcov : {ω : Ω | ballExplosionTime X ω < ∞} ⊆
        ⋃ m : ℕ, {ω : Ω | ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} := by
      intro ω (hω : ballExplosionTime X ω < ∞)
      obtain ⟨m, hm⟩ := exists_nat_gt (ballExplosionTime X ω).toReal
      refine mem_iUnion.mpr ⟨m, ?_⟩
      change ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)
      rw [← ENNReal.ofReal_toReal hω.ne]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact measure_mono_null hcov (measure_iUnion_null fun m ↦ hy (k, m) hmem)
  rw [isNonExplosiveProcess_iff]
  intro x
  have hslice : ∀ (ε T : ℝ), 0 < ε → ε < T →
      P x {ω | ENNReal.ofReal ε < ballExplosionTime X ω ∧
        ballExplosionTime X ω ≤ ENNReal.ofReal T} = 0 := by
    intro ε T hε hεT
    rw [h.preExplosion_markov_explosionTime x hε hεT,
      hpre.2.2.1 ε hε x (fun y ↦ P y {ω' | ballExplosionTime X ω' ≤ ENNReal.ofReal (T - ε)})
        (h.measurable_prob (measurableSet_le h.measurable_explosion measurable_const))]
    refine lintegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [hae_vol] with y hy
    have h0 : P y {ω' | ballExplosionTime X ω' ≤ ENNReal.ofReal (T - ε)} = 0 :=
      measure_mono_null (fun _ hω ↦ lt_of_le_of_lt hω ENNReal.ofReal_lt_top) hy
    simp [h0]
  have hle_T : ∀ m : ℕ,
      P x {ω | 0 < ballExplosionTime X ω ∧
        ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} = 0 := by
    intro m
    have hcov : {ω : Ω | 0 < ballExplosionTime X ω ∧
          ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} ⊆
        ⋃ n : ℕ, {ω : Ω | ENNReal.ofReal (1 / ((n : ℝ) + 2)) < ballExplosionTime X ω ∧
          ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} := by
      rintro ω ⟨hω_pos, hω_le⟩
      have hfin : ballExplosionTime X ω ≠ ∞ := (lt_of_le_of_lt hω_le ENNReal.ofReal_lt_top).ne
      have ht_pos : 0 < (ballExplosionTime X ω).toReal := ENNReal.toReal_pos hω_pos.ne' hfin
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (ballExplosionTime X ω).toReal)
      refine mem_iUnion.mpr ⟨n, ?_, hω_le⟩
      rw [← ENNReal.ofReal_toReal hfin]
      refine (ENNReal.ofReal_lt_ofReal_iff ht_pos).mpr ?_
      have hn2 : 1 / (ballExplosionTime X ω).toReal < (n : ℝ) + 2 := by linarith
      exact (div_lt_iff₀ (by positivity)).mpr
        ((div_lt_iff₀ ht_pos).mp hn2 |>.trans_eq (mul_comm _ _))
    refine measure_mono_null hcov (measure_iUnion_null fun n ↦ hslice _ _ (by positivity) ?_)
    have hlt1 : 1 / ((n : ℝ) + 2) < 1 :=
      (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hsub0 : {ω : Ω | ballExplosionTime X ω = 0} ⊆ {ω : Ω | ¬ 0 < ballExplosionTime X ω} :=
    fun _ (h0 : ballExplosionTime X _ = 0) hgt ↦ hgt.ne' h0
  have h0_null : P x {ω | ballExplosionTime X ω = 0} = 0 :=
    measure_mono_null hsub0 (ae_iff.mp (h.pos_explosion_ae x))
  have hlt_top : P x {ω | ballExplosionTime X ω < ∞} = 0 := by
    have hcov : {ω : Ω | ballExplosionTime X ω < ∞} ⊆ {ω : Ω | ballExplosionTime X ω = 0} ∪
        ⋃ m : ℕ, {ω : Ω | 0 < ballExplosionTime X ω ∧
          ballExplosionTime X ω ≤ ENNReal.ofReal ((m : ℝ) + 1)} := by
      intro ω (hω : ballExplosionTime X ω < ∞)
      rcases eq_zero_or_pos (ballExplosionTime X ω) with h0 | hgt
      · exact Or.inl h0
      · obtain ⟨m, hm⟩ := exists_nat_gt (ballExplosionTime X ω).toReal
        refine Or.inr (mem_iUnion.mpr ⟨m, hgt, ?_⟩)
        rw [← ENNReal.ofReal_toReal hω.ne]
        exact ENNReal.ofReal_le_ofReal (by linarith)
    exact measure_mono_null hcov (measure_union_null h0_null (measure_iUnion_null hle_T))
  rw [ae_iff]
  exact measure_mono_null (fun _ hω ↦ lt_top_iff_ne_top.mpr hω) hlt_top

end LyonsZhengExit

end ProbabilityTheory

end
