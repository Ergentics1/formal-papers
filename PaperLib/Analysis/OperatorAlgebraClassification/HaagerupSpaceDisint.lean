/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.FiberModularDisint

/-!
# Vector and Operator Block Disintegration on `HaagerupSpace K`

This module disintegrates vectors in a Hilbert space (`disintVec`) and in `HaagerupSpace K`
(`disintHaagerupVec`), establishing linearity, inner-product and norm formulas, compatibility
with `disintOp`, and almost-everywhere convergence under geometric norm decay. It also defines
coordinate blocks (`haagerupBlock`) for operators on `HaagerupSpace K` commuting with
`lpDiagConst (sk.z n)` and establishes the almost-everywhere finite-sum disintegration norm
bound (`HasHaagerupDisint`, `ae_hasHaagerupDisint`, and `hasHaagerupDisint_finset_general`).
-/

@[expose] public section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section VectorDisint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] {N : VonNeumannAlgebra H}

lemma ae_tendsto_zero_of_geom_cantorRealDensity
    (sk : CountableSkeleton H N) (w : ℕ → H) (C r : ℝ)
    (hC : 0 ≤ C) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hw : ∀ j, ‖w j‖ ^ 2 ≤ C * r ^ j) :
    ∀ᵐ x ∂skMeasure sk, Tendsto (fun j ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (skMeasure sk) (w j) x) atTop (𝓝 0) := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hint : ∀ j,
      ∫⁻ x, ENNReal.ofReal (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x) ∂μ ≤
        ENNReal.ofReal (C * r ^ j) := fun j ↦ by
    have hnn : 0 ≤ᵐ[μ] cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) :=
      ae_of_all _ (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (w j))
    have hi := integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (w j)
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (w j))
    dsimp only [μ]; rw [skMeasure_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    refine ENNReal.ofReal_le_ofReal ?_
    have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
      (cantorCyl_zero Fin.elim0).symm
    rw [← setIntegral_univ, huniv,
      setIntegral_cantorRealDensity_cyl sk.z sk.hz_proj sk.hz_comm (w j)
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (w j)) 0 Fin.elim0, cylProj_zero]
    exact hw j
  have htsum_lt : ∫⁻ x, ∑' j, ENNReal.ofReal
      (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x) ∂μ < ⊤ := by
    rw [lintegral_tsum (fun j ↦ (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      μ (w j)).aemeasurable.ennreal_ofReal)]
    refine lt_of_le_of_lt (tsum_le_tsum hint) ?_
    have hsumm : Summable (fun j ↦ C * r ^ j) :=
      (summable_geometric_of_lt_one hr0 hr1).mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum fun j ↦
    (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      μ (w j)).ennreal_ofReal).aemeasurable htsum_lt.ne] with x hx
  have hzero : Tendsto (fun j ↦ ENNReal.ofReal
      (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (w j) x)) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  simp only [ENNReal.toReal_zero] at hreal
  refine hreal.congr' (Eventually.of_forall fun j ↦ ?_)
  exact ENNReal.toReal_ofReal (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ (w j) x)

/-- Dense index approx of `w`. -/ noncomputable def skApproxIdx (sk : CountableSkeleton H N) (w : H)
    (j : ℕ) : ℕ :=
  let hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
  sk.denseIdx (Classical.choose ((TopologicalSpace.denseRange_denseSeq H).exists_dist_lt w hpos))

private lemma skApproxIdx_norm_sq_le (sk : CountableSkeleton H N) (w : H) (j : ℕ) :
    ‖w - sk.v₀ (skApproxIdx sk w j)‖ ^ 2 ≤ (1 / 16 : ℝ) ^ j := by
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ j := by positivity
  have hd := Classical.choose_spec
    ((TopologicalSpace.denseRange_denseSeq H).exists_dist_lt w hpos)
  dsimp only [skApproxIdx]
  rw [dist_eq_norm] at hd; rw [sk.hdenseIdx]
  have hsq : ‖w - TopologicalSpace.denseSeq H (Classical.choose
      ((TopologicalSpace.denseRange_denseSeq H).exists_dist_lt w hpos))‖ ^ 2 ≤
      ((1 / 4 : ℝ) ^ j) ^ 2 :=
    sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hd.le
  refine hsq.trans_eq ?_
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

/-- Fiber disintegration of a vector `w : H` into `fiberSubspace sk x`. -/
noncomputable def disintVec (sk : CountableSkeleton H N) (w : H) (x : CantorSpace) :
    fiberSubspace sk x := by
  classical
  exact if h : CauchySeq (fun j : ℕ ↦
      fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1))
    then Classical.choose (cauchySeq_tendsto_of_complete h)
    else 0

lemma ae_cauchySeq_fiberSpanVec_approx (sk : CountableSkeleton H N)
    (u : ℕ → ℕ) (w : H) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ j, ‖w - sk.v₀ (u j)‖ ^ 2 ≤ C * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk,
      CauchySeq (fun j : ℕ ↦ fiberSpanVec sk x (Finsupp.single (u j) 1)) := by
  let μ := skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let wv : ℕ → H := fun j ↦ ((2 : ℂ) ^ j) • (sk.v₀ (u j) - sk.v₀ (u (j + 1)))
  have hw_bd : ∀ j : ℕ, ‖wv j‖ ^ 2 ≤ (4 * C) * (1 / 4 : ℝ) ^ j := fun j ↦ by
    have htri : ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ≤
        ‖w - sk.v₀ (u j)‖ + ‖w - sk.v₀ (u (j + 1))‖ := by
      rw [show sk.v₀ (u j) - sk.v₀ (u (j + 1)) =
        (w - sk.v₀ (u (j + 1))) - (w - sk.v₀ (u j)) by abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    have hsq : ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ^ 2 ≤
        4 * C * (1 / 16 : ℝ) ^ j := by
      have h2 : ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ^ 2 ≤
          2 * (‖w - sk.v₀ (u j)‖ ^ 2 + ‖w - sk.v₀ (u (j + 1))‖ ^ 2) := by
        calc ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ^ 2
            ≤ (‖w - sk.v₀ (u j)‖ + ‖w - sk.v₀ (u (j + 1))‖) ^ 2 :=
              sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
          _ ≤ 2 * (‖w - sk.v₀ (u j)‖ ^ 2 + ‖w - sk.v₀ (u (j + 1))‖ ^ 2) := by
              nlinarith [sq_nonneg (‖w - sk.v₀ (u j)‖ - ‖w - sk.v₀ (u (j + 1))‖)]
      have hj1 : C * (1 / 16 : ℝ) ^ (j + 1) ≤ C * (1 / 16 : ℝ) ^ j := by
        rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16) j]
      linarith [hu j, hu (j + 1)]
    have hnorm :
        ‖wv j‖ ^ 2 = (4 : ℝ) ^ j * ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ^ 2 := by
      dsimp only [wv]
      rw [norm_smul, norm_pow, Complex.norm_ofNat, mul_pow, ← pow_mul, mul_comm j 2, pow_mul]
      norm_num
    rw [hnorm]
    calc (4 : ℝ) ^ j * ‖sk.v₀ (u j) - sk.v₀ (u (j + 1))‖ ^ 2
        ≤ (4 : ℝ) ^ j * (4 * C * (1 / 16 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (4 * C) * (1 / 4 : ℝ) ^ j := by rw [mul_left_comm, ← mul_pow]; norm_num
  have hae0 := ae_tendsto_zero_of_geom_cantorRealDensity sk wv (4 * C) (1 / 4)
    (by positivity) (by norm_num) (by norm_num) hw_bd
  have hnorm_ae : ∀ j : ℕ, ∀ᵐ x ∂μ,
      (4 : ℝ) ^ j * ‖fiberSpanVec sk x (Finsupp.single (u j) 1) -
        fiberSpanVec sk x (Finsupp.single (u (j + 1)) 1)‖ ^ 2 =
      cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (wv j) x := by
    intro j
    classical
    let rf : ℕ →₀ ℂ :=
      ((2 : ℂ) ^ j) • (Finsupp.single (u j) 1 - Finsupp.single (u (j + 1)) 1)
    have hsk := cantorRealDensity_skSpanVec sk rf
    have hrf : skSpanVec sk rf = wv j := by
      have hsub_rf : rf = Finsupp.single (u j) ((2 : ℂ) ^ j) -
          Finsupp.single (u (j + 1)) ((2 : ℂ) ^ j) := by
        dsimp only [rf]; rw [smul_sub, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
          mul_one]
      rw [hsub_rf, skSpanVec_def, map_sub, Finsupp.linearCombination_single,
        Finsupp.linearCombination_single]
      dsimp only [wv]
      rw [smul_sub]
    filter_upwards [ae_goodFiber sk, hsk] with x hk hreal
    have h2 := congrArg Complex.re hreal
    rw [Complex.ofReal_re, hrf] at h2
    have h3 : (gramForm (fiberKernel sk x) rf rf).re = ‖fiberSpanMap sk x rf‖ ^ 2 :=
      (norm_sq_fiberSpanMap hk rf).symm
    have hsub : fiberSpanMap sk x rf = ((2 : ℂ) ^ j) •
        (fiberSpanMap sk x (Finsupp.single (u j) 1) -
          fiberSpanMap sk x (Finsupp.single (u (j + 1)) 1)) := by
      dsimp only [rf]
      rw [map_smul, map_sub]
    have hnorm4 : ‖fiberSpanMap sk x rf‖ ^ 2 = (4 : ℝ) ^ j *
        ‖fiberSpanVec sk x (Finsupp.single (u j) 1) -
          fiberSpanVec sk x (Finsupp.single (u (j + 1)) 1)‖ ^ 2 := by
      rw [hsub, norm_smul, norm_pow, Complex.norm_ofNat, mul_pow, ← pow_mul, mul_comm j 2,
        pow_mul]
      norm_num
      rfl
    rw [← hnorm4, ← h3, ← h2]
  filter_upwards [hae0, ae_all_iff.mpr hnorm_ae] with x hx0 hnx
  have hev : ∀ᶠ j in atTop,
      (4 : ℝ) ^ j * ‖fiberSpanVec sk x (Finsupp.single (u j) 1) -
        fiberSpanVec sk x (Finsupp.single (u (j + 1)) 1)‖ ^ 2 < 1 :=
    hx0.congr (fun j ↦ (hnx j).symm) |>.eventually (Iio_mem_nhds zero_lt_one)
  rw [eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  have hshift : CauchySeq (fun k : ℕ ↦
      fiberSpanVec sk x (Finsupp.single (u (k + N₀)) 1)) := by
    refine cauchySeq_of_le_geometric (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ N₀) (by norm_num) fun k ↦ ?_
    have hk := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
    have hpow : (4 : ℝ) ^ (k + N₀) = ((2 : ℝ) ^ (k + N₀)) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow, ← mul_pow] at hk
    have hle1 : (2 : ℝ) ^ (k + N₀) *
        ‖fiberSpanVec sk x (Finsupp.single (u (k + N₀)) 1) -
          fiberSpanVec sk x (Finsupp.single (u (k + N₀ + 1)) 1)‖ ≤ 1 := by
      nlinarith [norm_nonneg (fiberSpanVec sk x (Finsupp.single (u (k + N₀)) 1) -
        fiberSpanVec sk x (Finsupp.single (u (k + N₀ + 1)) 1)),
        pow_pos (by norm_num : (0 : ℝ) < 2) (k + N₀)]
    have hle_div : ‖fiberSpanVec sk x (Finsupp.single (u (k + N₀)) 1) -
        fiberSpanVec sk x (Finsupp.single (u (k + N₀ + 1)) 1)‖ ≤
        (1 / 2 : ℝ) ^ (k + N₀) := by
      have hinv : (2 : ℝ) ^ (k + N₀) * (1 / 2 : ℝ) ^ (k + N₀) = 1 := by
        rw [← mul_pow]; norm_num
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (k + N₀)]
    rw [dist_eq_norm, show k + 1 + N₀ = k + N₀ + 1 by omega]
    refine hle_div.trans_eq ?_
    rw [add_comm k N₀, pow_add, mul_comm ((1 / 2 : ℝ) ^ N₀)]
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.mp hshift ε hε
  refine ⟨M + N₀, fun m hm n hn ↦ ?_⟩
  have hm' := hM (m - N₀) (Nat.le_sub_of_add_le hm) (n - N₀) (Nat.le_sub_of_add_le hn)
  rwa [Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N₀ M) hm),
    Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left N₀ M) hn)] at hm'

lemma disintVec_tendsto_of_approx (sk : CountableSkeleton H N)
    (u : ℕ → ℕ) (w : H) (C : ℝ) (hC : 0 ≤ C)
    (hu : ∀ j, ‖w - sk.v₀ (u j)‖ ^ 2 ≤ C * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk,
      Tendsto (fun j : ℕ ↦ fiberSpanVec sk x (Finsupp.single (u j) 1))
        atTop (𝓝 (disintVec sk w x)) := by
  let μ := skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hcauchy_w := ae_cauchySeq_fiberSpanVec_approx sk
    (skApproxIdx sk w) w 1 zero_le_one (fun j ↦ by simpa using skApproxIdx_norm_sq_le sk w j)
  let d : ℕ → H := fun j ↦ sk.v₀ (skApproxIdx sk w j) - sk.v₀ (u j)
  have hd_bd : ∀ j : ℕ, ‖d j‖ ^ 2 ≤ (2 * (1 + C)) * (1 / 16 : ℝ) ^ j := fun j ↦ by
    have htri : ‖d j‖ ≤ ‖w - sk.v₀ (skApproxIdx sk w j)‖ + ‖w - sk.v₀ (u j)‖ := by
      rw [show d j = (w - sk.v₀ (u j)) - (w - sk.v₀ (skApproxIdx sk w j)) by dsimp [d]; abel]
      exact (norm_sub_le _ _).trans (by rw [add_comm])
    have hsq : ‖d j‖ ^ 2 ≤
        2 * (‖w - sk.v₀ (skApproxIdx sk w j)‖ ^ 2 + ‖w - sk.v₀ (u j)‖ ^ 2) := by
      calc ‖d j‖ ^ 2
          ≤ (‖w - sk.v₀ (skApproxIdx sk w j)‖ + ‖w - sk.v₀ (u j)‖) ^ 2 :=
            sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr htri
        _ ≤ 2 * (‖w - sk.v₀ (skApproxIdx sk w j)‖ ^ 2 + ‖w - sk.v₀ (u j)‖ ^ 2) := by
            nlinarith [sq_nonneg (‖w - sk.v₀ (skApproxIdx sk w j)‖ - ‖w - sk.v₀ (u j)‖)]
    have h1 := skApproxIdx_norm_sq_le sk w j
    have h2 := hu j
    nlinarith
  have hae0 := ae_tendsto_zero_of_geom_cantorRealDensity sk d (2 * (1 + C)) (1 / 16)
    (by positivity) (by norm_num) (by norm_num) hd_bd
  have hnorm_ae : ∀ j : ℕ, ∀ᵐ x ∂μ,
      ‖fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1) -
        fiberSpanVec sk x (Finsupp.single (u j) 1)‖ ^ 2 =
      cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (d j) x := by
    intro j
    classical
    let rf : ℕ →₀ ℂ := Finsupp.single (skApproxIdx sk w j) 1 - Finsupp.single (u j) 1
    have hrf : skSpanVec sk rf = d j := by
      dsimp only [rf, d]; rw [skSpanVec_def]
      rw [map_sub, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
      simp
    filter_upwards [ae_goodFiber sk, cantorRealDensity_skSpanVec sk rf] with x hk hreal
    have h2 := congrArg Complex.re hreal
    rw [Complex.ofReal_re, hrf] at h2
    have h3 : (gramForm (fiberKernel sk x) rf rf).re = ‖fiberSpanMap sk x rf‖ ^ 2 :=
      (norm_sq_fiberSpanMap hk rf).symm
    have hsub : ↑(fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1) -
          fiberSpanVec sk x (Finsupp.single (u j) 1)) = fiberSpanMap sk x rf :=
      (map_sub (fiberSpanMap sk x) _ _).symm
    have hnorm_eq : ‖fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1) -
        fiberSpanVec sk x (Finsupp.single (u j) 1)‖ = ‖fiberSpanMap sk x rf‖ :=
      congrArg norm hsub
    rw [hnorm_eq, ← h3, ← h2]
  filter_upwards [hcauchy_w, hae0, ae_all_iff.mpr hnorm_ae] with x hcauchy hx0 hnx
  have hlim : Tendsto (fun j ↦ fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1))
      atTop (𝓝 (disintVec sk w x)) := by
    dsimp only [disintVec]
    rw [dite_eq_left hcauchy]
    exact Classical.choose_spec (cauchySeq_tendsto_of_complete hcauchy)
  have hdiff_sq : Tendsto (fun j ↦
      ‖fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1) -
        fiberSpanVec sk x (Finsupp.single (u j) 1)‖ ^ 2) atTop (𝓝 0) :=
    hx0.congr fun j ↦ (hnx j).symm
  have hdiff0 : Tendsto (fun j ↦
      fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1) -
        fiberSpanVec sk x (Finsupp.single (u j) 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hdiff_sq).congr
      fun j ↦ Real.sqrt_sq (norm_nonneg _)
  simpa using hlim.sub hdiff0

lemma disintVec_tendsto (sk : CountableSkeleton H N) (w : H) :
    ∀ᵐ x ∂skMeasure sk,
      Tendsto (fun j : ℕ ↦ fiberSpanVec sk x (Finsupp.single (skApproxIdx sk w j) 1))
        atTop (𝓝 (disintVec sk w x)) :=
  disintVec_tendsto_of_approx sk (skApproxIdx sk w) w 1 zero_le_one
    (fun j ↦ by simpa using skApproxIdx_norm_sq_le sk w j)

lemma disintVec_v₀ (sk : CountableSkeleton H N) (m : ℕ) :
    ∀ᵐ x ∂skMeasure sk,
      disintVec sk (sk.v₀ m) x = fiberSpanVec sk x (Finsupp.single m 1) := by
  have ht := disintVec_tendsto_of_approx sk (fun _ ↦ m) (sk.v₀ m) 0 le_rfl (fun j ↦ by simp)
  filter_upwards [ht] with x hx
  exact tendsto_nhds_unique tendsto_const_nhds hx |>.symm

lemma disintVec_inner (sk : CountableSkeleton H N) (u v : H) :
    ∀ᵐ x ∂skMeasure sk,
      ⟪disintVec sk u x, disintVec sk v x⟫_ℂ =
        fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u v x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hu_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv_ac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have herr : ∀ᵐ x ∂μ,
      Tendsto (fun j : ℕ ↦ fiberDensity sk.z sk.hz_proj sk.hz_comm μ
        (sk.v₀ (skApproxIdx sk u j)) (sk.v₀ (skApproxIdx sk v j)) x)
      atTop (𝓝 (fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x)) := by
    let err₁ : ℕ → H := fun j ↦ sk.v₀ (skApproxIdx sk u j) - u
    let err₂ : ℕ → H := fun j ↦ sk.v₀ (skApproxIdx sk v j) - v
    have h1 := ae_tendsto_zero_of_geom_cantorRealDensity sk err₁ 1 (1 / 16)
      zero_le_one (by norm_num) (by norm_num) fun j ↦ by
        simpa [err₁, norm_sub_rev] using skApproxIdx_norm_sq_le sk u j
    have h2 := ae_tendsto_zero_of_geom_cantorRealDensity sk err₂ 1 (1 / 16)
      zero_le_one (by norm_num) (by norm_num) fun j ↦ by
        simpa [err₂, norm_sub_rev] using skApproxIdx_norm_sq_le sk v j
    have hcs1 : ∀ j, ∀ᵐ x ∂μ,
        ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ
            (err₁ j) (sk.v₀ (skApproxIdx sk v j)) x‖ ^ 2 ≤
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₁ j) x *
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ (skApproxIdx sk v j)) x :=
      fun j ↦ fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ _) (cantorMeasure_ac_domMeasure _ _ _ _)
    have hcs2 : ∀ j, ∀ᵐ x ∂μ,
        ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (err₂ j) x‖ ^ 2 ≤
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x *
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x :=
      fun j ↦ fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm hu_ac
        (cantorMeasure_ac_domMeasure _ _ _ _)
    have hcs_v : ∀ j, ∀ᵐ x ∂μ,
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ (skApproxIdx sk v j)) x ≤
          2 * (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x +
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v x) := fun j ↦ by
      have hvv := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (sk.v₀ (skApproxIdx sk v j)))
      have heq1 : sk.v₀ (skApproxIdx sk v j) = err₂ j + v := by dsimp [err₂]; abel
      have hadd := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
        (cantorMeasure_ac_domMeasure _ _ _ (sk.v₀ (skApproxIdx sk v j)))
      have hcs_ev := fiberDensity_norm_sq_le sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
      have h_e2 := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j))
      have h_v := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hv_ac
      have h_e2_r := fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j))
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
      have h_v_r := fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm hv_ac
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
      have h_conj := fiberDensity_conj sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
      filter_upwards [hvv, hadd, hcs_ev, h_e2, h_v, h_e2_r, h_v_r, h_conj]
        with x hxvv hxadd hxcs hxe2 hxv hxe2r hxvr hconj
      dsimp only [μ]; rw [skMeasure_def]
      rw [← heq1] at hxadd hxe2r hxvr
      have hre : (fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
          (sk.v₀ (skApproxIdx sk v j)) (sk.v₀ (skApproxIdx sk v j)) x).re =
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            (err₂ j) x +
          2 * (fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            (err₂ j) v x).re +
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            v x := by
        rw [hxadd, hxe2r, hxvr, hxe2, hxv]
        simp only [Complex.add_re, Complex.ofReal_re]
        have hcr : (fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) v (err₂ j) x).re =
            (fiberDensity sk.z sk.hz_proj sk.hz_comm
              (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) v x).re := by
          rw [hconj]; exact Complex.conj_re _
        linarith
      rw [hxvv, Complex.ofReal_re] at hre
      have hre2 : (fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) v x).re ^ 2 ≤
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            (err₂ j) x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            v x := by
        have hre_sq : (fiberDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) v x).re ^ 2 ≤
            ‖fiberDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
              (err₂ j) v x‖ ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
        exact hre_sq.trans hxcs
      have h2ab : 2 * (fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) v x).re ≤
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            (err₂ j) x +
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm (domMeasure sk.z sk.hz_proj sk.hz_comm)
            v x := by
        have ha : 0 ≤ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) x :=
          cantorRealDensity_nonneg _ _ _ _ _ _
        have hb : 0 ≤ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) v x :=
          cantorRealDensity_nonneg _ _ _ _ _ _
        by_contra hlt
        push Not at hlt
        nlinarith [sq_nonneg (cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) (err₂ j) x -
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) v x)]
      linarith
    have hsplit : ∀ j, ∀ᵐ x ∂μ,
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ
            (sk.v₀ (skApproxIdx sk u j)) (sk.v₀ (skApproxIdx sk v j)) x -
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ
            (err₁ j) (sk.v₀ (skApproxIdx sk v j)) x +
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u (err₂ j) x := fun j ↦ by
      have h1_eq : sk.v₀ (skApproxIdx sk u j) = err₁ j + u := by dsimp [err₁]; abel
      have h2_eq : sk.v₀ (skApproxIdx sk v j) = err₂ j + v := by dsimp [err₂]; abel
      have ha1 := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ (err₁ j)) hu_ac
        (cantorMeasure_ac_domMeasure _ _ _ (sk.v₀ (skApproxIdx sk v j)))
      have ha2 := fiberDensity_add_right sk.z sk.hz_proj sk.hz_comm hu_ac
        (cantorMeasure_ac_domMeasure _ _ _ (err₂ j)) hv_ac
      filter_upwards [ha1, ha2] with x hxa1 hxa2
      dsimp only [μ]; rw [skMeasure_def]
      rw [← h1_eq] at hxa1
      rw [← h2_eq] at hxa2
      rw [hxa1, hxa2]
      ring
    filter_upwards [h1, h2, ae_all_iff.mpr hcs1, ae_all_iff.mpr hcs2,
      ae_all_iff.mpr hcs_v, ae_all_iff.mpr hsplit] with x hx1 hx2 hxc1 hxc2 hxcv hxsp
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_le : ∀ j,
        ‖fiberDensity sk.z sk.hz_proj sk.hz_comm μ
            (sk.v₀ (skApproxIdx sk u j)) (sk.v₀ (skApproxIdx sk v j)) x -
          fiberDensity sk.z sk.hz_proj sk.hz_comm μ u v x‖ ≤
        Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₁ j) x *
          (2 * (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x +
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v x))) +
        Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x) := fun j ↦ by
      rw [hxsp j]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [← Real.sqrt_sq (norm_nonneg _)]
        refine Real.sqrt_le_sqrt ((hxc1 j).trans ?_)
        exact mul_le_mul_of_nonneg_left (hxcv j)
          (cantorRealDensity_nonneg _ _ _ _ _ _)
      · rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt (hxc2 j)
    have hrhs : Tendsto (fun j ↦
        Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₁ j) x *
          (2 * (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x +
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v x))) +
        Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x)) atTop (𝓝 0) := by
      have ht1 : Tendsto (fun j ↦ Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ
          (err₁ j) x * (2 * (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x +
            cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v x)))) atTop (𝓝 0) := by
        have hmul0 : (0 : ℝ) * (2 * (0 + cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v x)) =
            0 := by ring
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp
          ((hx1.mul (tendsto_const_nhds.mul (hx2.add tendsto_const_nhds))).trans_eq
            (congrArg 𝓝 hmul0))
        simpa only [Function.comp_def, Real.sqrt_zero, μ] using hcomp
      have ht2 : Tendsto (fun j ↦ Real.sqrt (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x *
          cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err₂ j) x)) atTop (𝓝 0) := by
        have hmul0 : cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x * (0 : ℝ) = 0 := by ring
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp
          ((tendsto_const_nhds.mul hx2).trans_eq (congrArg 𝓝 hmul0))
        simpa only [Function.comp_def, Real.sqrt_zero, μ] using hcomp
      simpa using ht1.add ht2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hrhs
      (fun _ ↦ norm_nonneg _) hnorm_le
  have hker : ∀ j, ∀ᵐ x ∂μ,
      ⟪fiberSpanVec sk x (Finsupp.single (skApproxIdx sk u j) 1),
        fiberSpanVec sk x (Finsupp.single (skApproxIdx sk v j) 1)⟫_ℂ =
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ
        (sk.v₀ (skApproxIdx sk u j)) (sk.v₀ (skApproxIdx sk v j)) x := fun j ↦ by
    filter_upwards [ae_goodFiber sk] with x hgood
    dsimp only [μ]
    exact inner_fiberSpanVec_eq_kernel hgood _ _
  filter_upwards [disintVec_tendsto sk u, disintVec_tendsto sk v, herr,
    ae_all_iff.mpr hker] with x htu htv hxerr hxker
  have hin : Tendsto (fun j ↦
      ⟪fiberSpanVec sk x (Finsupp.single (skApproxIdx sk u j) 1),
        fiberSpanVec sk x (Finsupp.single (skApproxIdx sk v j) 1)⟫_ℂ)
      atTop (𝓝 ⟪disintVec sk u x, disintVec sk v x⟫_ℂ) := htu.inner htv
  exact tendsto_nhds_unique hin (hxerr.congr fun j ↦ (hxker j).symm)

lemma disintVec_norm_sq (sk : CountableSkeleton H N) (u : H) :
    ∀ᵐ x ∂skMeasure sk,
      ‖disintVec sk u x‖ ^ 2 =
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) u x := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hdiag := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u)
  filter_upwards [disintVec_inner sk u u, hdiag] with x hin hd
  have hre := congrArg Complex.re hin
  have hre1 : (⟪disintVec sk u x, disintVec sk u x⟫_ℂ).re = ‖disintVec sk u x‖ ^ 2 := by
    simp only [inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
  rw [hre1] at hre
  rw [skMeasure_def] at hre ⊢
  rw [hd, Complex.ofReal_re] at hre
  exact hre

private lemma ae_eq_of_forall_inner_fiberSpanVec (sk : CountableSkeleton H N)
    (f g : (x : CantorSpace) → fiberSubspace sk x)
    (hall : ∀ m : ℕ, ∀ᵐ x ∂skMeasure sk,
      ⟪f x - g x, fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ = 0) :
    ∀ᵐ x ∂skMeasure sk, f x = g x := by
  filter_upwards [ae_all_iff.mpr hall] with x hx
  rw [← sub_eq_zero]; refine ext_inner_right ℂ fun w ↦ ?_
  rw [inner_zero_left]
  refine DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w
    (isClosed_eq (continuous_const.inner continuous_id) continuous_const) fun q ↦ ?_
  rw [fiberSpanVec_eq_sum (ratToComplexFinsupp q), inner_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by rw [inner_smul_right, hx m, mul_zero]

lemma disintVec_add (sk : CountableSkeleton H N) (u v : H) :
    ∀ᵐ x ∂skMeasure sk,
      disintVec sk (u + v) x = disintVec sk u x + disintVec sk v x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hv := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
  have hall : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ⟪disintVec sk (u + v) x - (disintVec sk u x + disintVec sk v x),
        fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ = 0 := fun m ↦ by
    have hm := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m)
    have hadd := fiberDensity_add_left sk.z sk.hz_proj sk.hz_comm hu hv hm
    filter_upwards [disintVec_v₀ sk m, disintVec_inner sk (u + v) (sk.v₀ m),
      disintVec_inner sk u (sk.v₀ m), disintVec_inner sk v (sk.v₀ m), hadd]
      with x hvm hi1 hi2 hi3 hxadd
    rw [inner_sub_left, inner_add_left, ← hvm, hi1, hi2, hi3]
    rw [skMeasure_def]
    rw [hxadd, sub_self]
  exact ae_eq_of_forall_inner_fiberSpanVec sk _ _ hall

lemma disintVec_smul (sk : CountableSkeleton H N) (c : ℂ) (u : H) :
    ∀ᵐ x ∂skMeasure sk,
      disintVec sk (c • u) x = c • disintVec sk u x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hu := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u
  have hall : ∀ m : ℕ, ∀ᵐ x ∂μ,
      ⟪disintVec sk (c • u) x - c • disintVec sk u x,
        fiberSpanVec sk x (Finsupp.single m 1)⟫_ℂ = 0 := fun m ↦ by
    have hm := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ m)
    have hsm := fiberDensity_smul_left sk.z sk.hz_proj sk.hz_comm c hu hm
    filter_upwards [disintVec_v₀ sk m, disintVec_inner sk (c • u) (sk.v₀ m),
      disintVec_inner sk u (sk.v₀ m), hsm]
      with x hvm hi1 hi2 hxsm
    rw [inner_sub_left, inner_smul_left, ← hvm, hi1, hi2]
    rw [skMeasure_def]
    rw [hxsm, RCLike.star_def, sub_self]
  exact ae_eq_of_forall_inner_fiberSpanVec sk _ _ hall

lemma disintOp_disintVec (sk : CountableSkeleton H N) (T : H →L[ℂ] H)
    (hT : ∀ n, T * sk.z n = sk.z n * T) (u : H) :
    ∀ᵐ x ∂skMeasure sk,
      disintOp sk T x (disintVec sk u x) = disintVec sk (T u) x := by
  let μ := skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let err : ℕ → H := fun j ↦ T (sk.v₀ (skApproxIdx sk u j)) - T u
  have herr_bd : ∀ j, ‖err j‖ ^ 2 ≤ ‖T‖ ^ 2 * (1 / 16 : ℝ) ^ j := fun j ↦ by
    have hle : ‖err j‖ ≤ ‖T‖ * ‖sk.v₀ (skApproxIdx sk u j) - u‖ := by
      rw [show err j = T (sk.v₀ (skApproxIdx sk u j) - u) by dsimp [err]; rw [map_sub]]
      exact T.le_opNorm _
    calc ‖err j‖ ^ 2
        ≤ (‖T‖ * ‖sk.v₀ (skApproxIdx sk u j) - u‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr hle
      _ = ‖T‖ ^ 2 * ‖u - sk.v₀ (skApproxIdx sk u j)‖ ^ 2 := by rw [mul_pow, norm_sub_rev]
      _ ≤ ‖T‖ ^ 2 * (1 / 16 : ℝ) ^ j := by gcongr; exact skApproxIdx_norm_sq_le sk u j
  have hae0 := ae_tendsto_zero_of_geom_cantorRealDensity sk err (‖T‖ ^ 2) (1 / 16)
    (by positivity) (by norm_num) (by norm_num) herr_bd
  have hsingle : ∀ j : ℕ, ∀ᵐ x ∂μ,
      disintOp sk T x (fiberSpanVec sk x (Finsupp.single (skApproxIdx sk u j) 1)) =
        disintVec sk (T (sk.v₀ (skApproxIdx sk u j))) x := fun j ↦ by
    have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
    have hall : ∀ n : ℕ, ∀ᵐ x ∂μ,
        ⟪disintOp sk T x (fiberSpanVec sk x (Finsupp.single (skApproxIdx sk u j) 1)) -
            disintVec sk (T (sk.v₀ (skApproxIdx sk u j))) x,
          fiberSpanVec sk x (Finsupp.single n 1)⟫_ℂ = 0 := fun n ↦ by
      filter_upwards [ae_hasFiberOpMatrix sk T hT, disintVec_v₀ sk n,
        disintVec_inner sk (T (sk.v₀ (skApproxIdx sk u j))) (sk.v₀ n)] with x hx hvn hin
      rw [inner_sub_left, inner_disintOp_single hx, ← hvn, hin, sub_self]
    exact ae_eq_of_forall_inner_fiberSpanVec sk _ _ hall
  have hsub_j : ∀ j, ∀ᵐ x ∂μ,
      disintVec sk (T (sk.v₀ (skApproxIdx sk u j))) x - disintVec sk (T u) x =
        disintVec sk (err j) x := fun j ↦ by
    have hsm := disintVec_smul sk (-1) (T u)
    filter_upwards [disintVec_add sk (T (sk.v₀ (skApproxIdx sk u j))) ((-1 : ℂ) • T u),
      hsm] with x ha hs
    have heq : err j = T (sk.v₀ (skApproxIdx sk u j)) + (-1 : ℂ) • T u := by
      dsimp [err]; simp [sub_eq_add_neg]
    rw [heq, ha, hs]
    simp [sub_eq_add_neg]
  have hnsq_j : ∀ j, ∀ᵐ x ∂μ,
      ‖disintVec sk (err j) x‖ ^ 2 =
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (err j) x :=
    fun j ↦ disintVec_norm_sq sk (err j)
  filter_upwards [disintVec_tendsto sk u, hae0, ae_all_iff.mpr hsingle,
    ae_all_iff.mpr hsub_j, ae_all_iff.mpr hnsq_j] with x htu hx0 hxs hxsub hxnsq
  have hlhs : Tendsto (fun j ↦
      disintOp sk T x (fiberSpanVec sk x (Finsupp.single (skApproxIdx sk u j) 1)))
      atTop (𝓝 (disintOp sk T x (disintVec sk u x))) :=
    (disintOp sk T x).continuous.tendsto _ |>.comp htu
  have hdiff_sq : Tendsto (fun j ↦
      ‖disintVec sk (T (sk.v₀ (skApproxIdx sk u j))) x - disintVec sk (T u) x‖ ^ 2)
      atTop (𝓝 0) :=
    hx0.congr fun j ↦ by rw [← hxnsq j, ← hxsub j]
  have hrhs : Tendsto (fun j ↦ disintVec sk (T (sk.v₀ (skApproxIdx sk u j))) x)
      atTop (𝓝 (disintVec sk (T u) x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hdiff_sq).congr
      fun j ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_nhds_unique (hlhs.congr fun j ↦ hxs j) hrhs

omit [SeparableSpace H] in
private lemma cantorMeasure_toReal_eq_setIntegral
    (z : ℕ → H →L[ℂ] H) (hz : ∀ n, IsStarProjection (z n))
    (hcomm : ∀ i j, z i * z j = z j * z i)
    {μ : Measure CantorSpace} [IsFiniteMeasure μ]
    (w : H) (hw : cantorMeasure z hz hcomm w ≪ μ)
    (E : Set CantorSpace) :
    (cantorMeasure z hz hcomm w E).toReal =
      ∫ x in E, cantorRealDensity z hz hcomm μ w x ∂μ := by
  have : IsFiniteMeasure (cantorMeasure z hz hcomm w) :=
    isFiniteMeasure_cantorMeasure z hz hcomm w
  have hint := setIntegral_toReal_rnDeriv_mul' hw (fun _ ↦ (1 : ℝ)) E
  simp only [mul_one, setIntegral_const, smul_eq_mul, measureReal_def] at hint
  exact hint.symm

private lemma cantorMeasure_eq_zero_of_cantorProj_zero (sk : CountableSkeleton H N)
    {E : Set CantorSpace} (hE : MeasurableSet E) (hP0 : cantorProj sk hE = 0) (n : ℕ) :
    cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n) E = 0 := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n)
  have hinner : ⟪cantorProj sk hE (domWeightVec (H := H) n),
      domWeightVec (H := H) n⟫_ℂ = 0 := by
    rw [hP0]; simp
  rw [inner_cantorProj_eq sk hE] at hinner
  have hdiag := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm hac
  have hre := Complex.reCLM.integral_comp_comm
    ((integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm hac hac).integrableOn (s := E))
  have h2 : (∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm)
      (domWeightVec (H := H) n) (domWeightVec (H := H) n) x
      ∂domMeasure sk.z sk.hz_proj sk.hz_comm).re = 0 := by
    have hr := congrArg Complex.re hinner
    simpa [skMeasure_def] using hr
  have hre' : ∫ x in E, (fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm)
        (domWeightVec (H := H) n) (domWeightVec (H := H) n) x).re
        ∂domMeasure sk.z sk.hz_proj sk.hz_comm = 0 := by
    change ∫ x in E, Complex.reCLM (fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm)
        (domWeightVec (H := H) n) (domWeightVec (H := H) n) x)
        ∂domMeasure sk.z sk.hz_proj sk.hz_comm = 0
    rw [hre]
    exact h2
  have hint_real : ∫ x in E, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm) (domWeightVec (H := H) n) x
      ∂domMeasure sk.z sk.hz_proj sk.hz_comm = 0 := by
    rw [← hre']
    refine setIntegral_congr_ae hE (hdiag.mono fun x hx _ ↦ ?_)
    dsimp only at hx
    rw [hx, Complex.ofReal_re]
  have htoReal := cantorMeasure_toReal_eq_setIntegral sk.z sk.hz_proj sk.hz_comm
    (domWeightVec (H := H) n) hac E
  rw [hint_real] at htoReal
  have : IsFiniteMeasure (cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) n)) :=
    isFiniteMeasure_cantorMeasure _ _ _ _
  exact ((ENNReal.toReal_eq_zero_iff _).mp htoReal).resolve_right (measure_ne_top _ E)

lemma disintVec_ne_zero_of_isSeparating (sk : CountableSkeleton H N)
    {u : H} (hu : N.IsSeparatingVector u) :
    ∀ᵐ x ∂skMeasure sk, disintVec sk u x ≠ 0 := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let E : Set CantorSpace :=
    {x : CantorSpace | cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u x = 0}
  have hE : MeasurableSet E :=
    (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ u) (measurableSet_singleton 0)
  let P := cantorProj sk hE
  have hP_mem : P ∈ N := cantorProj_mem sk hE
  have hPu : ⟪P u, u⟫_ℂ = 0 := by
    rw [inner_cantorProj_eq sk hE]
    have hdiag := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm u)
    rw [skMeasure_def]
    have hzero : ∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm
          (domMeasure sk.z sk.hz_proj sk.hz_comm) u u x ∂domMeasure sk.z sk.hz_proj sk.hz_comm =
        ∫ x in E, (0 : ℂ) ∂domMeasure sk.z sk.hz_proj sk.hz_comm :=
      setIntegral_congr_ae hE (hdiag.mono fun x hx hxE ↦ by
        have hxE' : cantorRealDensity sk.z sk.hz_proj sk.hz_comm
            (domMeasure sk.z sk.hz_proj sk.hz_comm) u x = 0 := hxE
        dsimp only at hx
        rw [hx, hxE', Complex.ofReal_zero])
    rw [hzero, integral_zero]
  have hPu_norm : ‖P u‖ ^ 2 = 0 := by
    have hP_proj := cantorProj_isStarProjection sk hE
    have hidem : P * P = P := hP_proj.isIdempotentElem
    have hstar : star P = P := hP_proj.isSelfAdjoint.star_eq
    have h1 : ⟪P u, P u⟫_ℂ = ⟪P u, u⟫_ℂ := by
      calc ⟪P u, P u⟫_ℂ = ⟪P (P u), u⟫_ℂ := by
            rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
              hstar]
        _ = ⟪(P * P) u, u⟫_ℂ := rfl
        _ = ⟪P u, u⟫_ℂ := by rw [hidem]
    rw [hPu, inner_self_eq_norm_sq_to_K] at h1
    simpa using h1
  have hPu_vec : P u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hPu_norm)
  have hP_zero : P = 0 := hu hP_mem hPu_vec
  have hμE : μ E = 0 := by
    dsimp only [μ]; rw [skMeasure_def, domMeasure_def]
    rw [Measure.sum_apply _ hE]
    have hdz : ∀ i : ℕ,
        cantorMeasure sk.z sk.hz_proj sk.hz_comm (domWeightVec (H := H) i) E = 0 :=
      fun i ↦ cantorMeasure_eq_zero_of_cantorProj_zero sk hE hP_zero i
    simp [hdz]
  have hnotE : ∀ᵐ x ∂μ, x ∉ E := by
    rw [ae_iff]; simpa using hμE
  filter_upwards [hnotE, disintVec_norm_sq sk u] with x hxE hnsq hzero
  rw [hzero, norm_zero, zero_pow two_ne_zero] at hnsq
  exact hxE hnsq.symm

end VectorDisint

section HaagerupVecDisint

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

lemma ae_memℓp_disintVec (sk : CountableSkeleton K N) (ξ : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk, Memℓp (fun g : DyadicG ↦ disintVec sk (ξ g) x) 2 := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hmeas : ∀ g : DyadicG,
      AEMeasurable (fun x ↦ ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2)) μ :=
    fun g ↦ (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ
      (ξ g)).aemeasurable.ennreal_ofReal.congr
      ((disintVec_norm_sq sk (ξ g)).mono fun x hx ↦ congrArg ENNReal.ofReal hx.symm)
  have hint : ∀ g : DyadicG,
      ∫⁻ x, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2) ∂μ =
        ENNReal.ofReal (‖ξ g‖ ^ 2) := fun g ↦ by
    let v : K := ξ g
    have hac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
    have hi := integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm v hac
    have hnn : 0 ≤ᵐ[μ] cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v :=
      ae_of_all _ (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ _)
    rw [lintegral_congr_ae ((disintVec_norm_sq sk (ξ g)).mono
      fun x hx ↦ congrArg ENNReal.ofReal hx)]
    dsimp only [μ]; rw [skMeasure_def]
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
    congr 1
    have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
      (cantorCyl_zero Fin.elim0).symm
    rw [← setIntegral_univ, huniv,
      setIntegral_cantorRealDensity_cyl sk.z sk.hz_proj sk.hz_comm v hac 0 Fin.elim0,
      cylProj_zero, one_apply_eq_self]
  have htsum_lt :
      ∫⁻ x, ∑' g : DyadicG, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2) ∂μ < ⊤ := by
    rw [lintegral_tsum hmeas]
    simp_rw [hint]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (norm_sq_haagerupSpace ξ).summable]
    exact ENNReal.ofReal_lt_top
  have hcongr : ∫⁻ x, ∑' g, (hmeas g).mk
      (fun x ↦ ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2)) x ∂μ =
      ∫⁻ x, ∑' g, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2) ∂μ := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr fun g ↦ (hmeas g).ae_eq_mk] with x hx
    exact tsum_congr fun g ↦ (hx g).symm
  filter_upwards [ae_lt_top' (Measurable.tsum (fun g ↦
    (hmeas g).measurable_mk)).aemeasurable (by rw [hcongr]; exact htsum_lt.ne),
    ae_all_iff.mpr fun g ↦ (hmeas g).ae_eq_mk] with x hlt hmk
  have htsum_ne : (∑' g : DyadicG, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2)) ≠ ⊤ := by
    have heq : ∑' g : DyadicG, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2) =
        ∑' g, (hmeas g).mk (fun x ↦ ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2)) x :=
      tsum_congr fun g ↦ hmk g
    rw [heq]
    exact hlt.ne
  have hbd : ∀ F : Finset DyadicG, ∑ g ∈ F, ‖disintVec sk (ξ g) x‖ ^ 2 ≤
      (∑' g : DyadicG, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2)).toReal := fun F ↦ by
    have hle_enn : ENNReal.ofReal (∑ g ∈ F, ‖disintVec sk (ξ g) x‖ ^ 2) ≤
        ∑' g : DyadicG, ENNReal.ofReal (‖disintVec sk (ξ g) x‖ ^ 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)]
      exact sum_le_tsum F
    have hle2 := ENNReal.toReal_le_of_le_ofReal (by positivity) (hle_enn.trans_eq
      (ENNReal.ofReal_toReal htsum_ne).symm)
    rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hle2
  have hsumm : Summable (fun g : DyadicG ↦ ‖disintVec sk (ξ g) x‖ ^ 2) :=
    summable_of_sum_le (fun _ ↦ sq_nonneg _) hbd
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hsumm

/-- Fiber disintegration of a vector `ξ : HaagerupSpace K` into
`HaagerupSpace (fiberSubspace sk x)`. -/
noncomputable def disintHaagerupVec (sk : CountableSkeleton K N) (ξ : HaagerupSpace K)
    (x : CantorSpace) : HaagerupSpace (fiberSubspace sk x) := by
  classical
  exact if h : Memℓp (fun g : DyadicG ↦ disintVec sk (ξ g) x) 2
    then ⟨fun g ↦ disintVec sk (ξ g) x, h⟩
    else 0

lemma disintHaagerupVec_apply (sk : CountableSkeleton K N) (ξ : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk, ∀ g : DyadicG,
      disintHaagerupVec sk ξ x g = disintVec sk (ξ g) x := by
  classical
  filter_upwards [ae_memℓp_disintVec sk ξ] with x hx g
  simp [disintHaagerupVec, dite_eq_left hx]

lemma disintHaagerupVec_single (sk : CountableSkeleton K N) (g : DyadicG) (v : K) :
    ∀ᵐ x ∂skMeasure sk,
      disintHaagerupVec sk (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) x =
        lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g (disintVec sk v x) := by
  have hzero : ∀ᵐ x ∂skMeasure sk, disintVec sk (0 : K) x = 0 := by
    filter_upwards [disintVec_add sk (0 : K) (0 : K)] with x hx
    have h0 : disintVec sk (0 : K) x = disintVec sk (0 : K) x + disintVec sk (0 : K) x := by
      simpa using hx
    calc disintVec sk (0 : K) x
        = (disintVec sk (0 : K) x + disintVec sk (0 : K) x) - disintVec sk (0 : K) x := by
          rw [add_sub_cancel_right]
      _ = disintVec sk (0 : K) x - disintVec sk (0 : K) x := by rw [← h0]
      _ = 0 := sub_self _
  filter_upwards [disintHaagerupVec_apply sk (lp.single (E := fun _ : DyadicG ↦ K) 2 g v),
    hzero] with x hx h0
  apply lp.ext; ext h
  rw [hx h, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
  split_ifs with hh
  · subst hh; simp
  · simp [h0]

lemma disintHaagerupVec_crossedOmega (sk : CountableSkeleton K N) (Ω : K) :
    ∀ᵐ x ∂skMeasure sk,
      disintHaagerupVec sk (crossedOmega Ω) x = crossedOmega (disintVec sk Ω x) :=
  disintHaagerupVec_single sk 0 Ω

lemma disintHaagerupVec_add (sk : CountableSkeleton K N) (ξ η : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk,
      disintHaagerupVec sk (ξ + η) x = disintHaagerupVec sk ξ x + disintHaagerupVec sk η x := by
  have hadd := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_add sk (ξ g) (η g)
  filter_upwards [disintHaagerupVec_apply sk (ξ + η), disintHaagerupVec_apply sk ξ,
    disintHaagerupVec_apply sk η, hadd] with x h1 h2 h3 ha
  apply lp.ext; ext g
  rw [lp.coeFn_add, Pi.add_apply, h1 g, h2 g, h3 g, lp.coeFn_add, Pi.add_apply, ha g]

lemma disintHaagerupVec_smul (sk : CountableSkeleton K N) (c : ℂ) (ξ : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk,
      disintHaagerupVec sk (c • ξ) x = c • disintHaagerupVec sk ξ x := by
  have hsm := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_smul sk c (ξ g)
  filter_upwards [disintHaagerupVec_apply sk (c • ξ), disintHaagerupVec_apply sk ξ,
    hsm] with x h1 h2 hs
  apply lp.ext; ext g
  rw [lp.coeFn_smul, Pi.smul_apply, h1 g, h2 g, lp.coeFn_smul, Pi.smul_apply, hs g]

lemma disintHaagerupVec_norm_sq (sk : CountableSkeleton K N) (ξ : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk,
      ‖disintHaagerupVec sk ξ x‖ ^ 2 =
        ∑' g : DyadicG, cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (ξ g) x := by
  have hnsq := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_norm_sq sk (ξ g)
  filter_upwards [disintHaagerupVec_apply sk ξ, hnsq] with x hx hnx
  have hs1 := norm_sq_haagerupSpace (disintHaagerupVec sk ξ x)
  have hs2 : HasSum (fun g : DyadicG ↦
      cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (ξ g) x)
      (‖disintHaagerupVec sk ξ x‖ ^ 2) :=
    hs1.congr_fun fun g ↦ by rw [hx g, hnx g]
  exact hs2.tsum_eq.symm

lemma disintHaagerupVec_inner (sk : CountableSkeleton K N) (ξ η : HaagerupSpace K) :
    ∀ᵐ x ∂skMeasure sk,
      ⟪disintHaagerupVec sk ξ x, disintHaagerupVec sk η x⟫_ℂ =
        ∑' g : DyadicG,
          fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (ξ g) (η g) x := by
  have hin := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_inner sk (ξ g) (η g)
  filter_upwards [disintHaagerupVec_apply sk ξ, disintHaagerupVec_apply sk η, hin]
    with x hx1 hx2 hxi
  have hs := lp.hasSum_inner (𝕜 := ℂ) (G := fun _ : DyadicG ↦ fiberSubspace sk x)
    (disintHaagerupVec sk ξ x) (disintHaagerupVec sk η x)
  have hs2 : HasSum (fun g : DyadicG ↦
      fiberDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (ξ g) (η g) x)
      ⟪disintHaagerupVec sk ξ x, disintHaagerupVec sk η x⟫_ℂ :=
    hs.congr_fun fun g ↦ by rw [hx1 g, hx2 g, hxi g]
  exact hs2.tsum_eq.symm

lemma ae_tendsto_disintHaagerupVec_of_geom (sk : CountableSkeleton K N)
    (η : ℕ → HaagerupSpace K) (ξ : HaagerupSpace K) (C : ℝ) (hC : 0 ≤ C)
    (hη : ∀ j, ‖η j - ξ‖ ^ 2 ≤ C * (1 / 16 : ℝ) ^ j) :
    ∀ᵐ x ∂skMeasure sk,
      Tendsto (fun j ↦ disintHaagerupVec sk (η j) x) atTop
        (𝓝 (disintHaagerupVec sk ξ x)) := by
  let μ := skMeasure sk
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  let F : ℕ → CantorSpace → ℝ≥0∞ := fun j x ↦ ∑' g : DyadicG,
    ENNReal.ofReal (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ ((η j - ξ) g) x)
  have hF_meas : ∀ j, Measurable (F j) := fun j ↦ Measurable.tsum fun g ↦
    (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ _).ennreal_ofReal
  have hF_eq : ∀ j, ∀ᵐ x ∂μ,
      ENNReal.ofReal (‖disintHaagerupVec sk (η j) x -
        disintHaagerupVec sk ξ x‖ ^ 2) = F j x := by
    intro j
    have hsm := disintHaagerupVec_smul sk (-1 : ℂ) ξ
    have hnsq := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_norm_sq sk ((η j - ξ) g)
    filter_upwards [disintHaagerupVec_add sk (η j) ((-1 : ℂ) • ξ), hsm,
      disintHaagerupVec_apply sk (η j - ξ), hnsq] with x ha hs hap hnx
    have hsub : disintHaagerupVec sk (η j) x - disintHaagerupVec sk ξ x =
        disintHaagerupVec sk (η j - ξ) x := by
      rw [show η j - ξ = η j + (-1 : ℂ) • ξ by simp [sub_eq_add_neg], ha, hs, neg_one_smul,
        ← sub_eq_add_neg]
    rw [hsub]
    have hs1 : HasSum (fun g : DyadicG ↦ ‖disintHaagerupVec sk (η j - ξ) x g‖ ^ 2)
        (‖disintHaagerupVec sk (η j - ξ) x‖ ^ 2) :=
      norm_sq_haagerupSpace _
    have hs2 : HasSum (fun g : DyadicG ↦
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ ((η j - ξ) g) x)
        (‖disintHaagerupVec sk (η j - ξ) x‖ ^ 2) :=
      hs1.congr_fun fun g ↦ by rw [hap g, hnx g]
    rw [← hs2.tsum_eq]
    exact ENNReal.ofReal_tsum_of_nonneg
      (fun g ↦ cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ _ x) hs2.summable
  have hF_int : ∀ j, ∫⁻ x, F j x ∂μ ≤
      ENNReal.ofReal (C * (1 / 16 : ℝ) ^ j) := fun j ↦ by
    dsimp only [F]
    rw [lintegral_tsum (fun g ↦ (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ
      ((η j - ξ) g)).aemeasurable.ennreal_ofReal)]
    have hterm : ∀ g : DyadicG,
        ∫⁻ x, ENNReal.ofReal
            (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ ((η j - ξ) g) x) ∂μ =
          ENNReal.ofReal (‖(η j - ξ) g‖ ^ 2) := fun g ↦ by
      let v : K := (η j - ξ) g
      have hac := cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v
      have hi := integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm v hac
      have hnn : 0 ≤ᵐ[μ] cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ v :=
        ae_of_all _ (cantorRealDensity_nonneg sk.z sk.hz_proj sk.hz_comm μ _)
      dsimp only [μ]; rw [skMeasure_def]
      rw [← ofReal_integral_eq_lintegral_ofReal hi hnn]
      congr 1
      have huniv : (Set.univ : Set CantorSpace) = cantorCyl 0 Fin.elim0 :=
        (cantorCyl_zero Fin.elim0).symm
      rw [← setIntegral_univ, huniv,
        setIntegral_cantorRealDensity_cyl sk.z sk.hz_proj sk.hz_comm v hac 0 Fin.elim0,
        cylProj_zero, one_apply_eq_self]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _)
      (norm_sq_haagerupSpace (η j - ξ)).summable, (norm_sq_haagerupSpace (η j - ξ)).tsum_eq]
    exact ENNReal.ofReal_le_ofReal (hη j)
  have htsum_lt : ∫⁻ x, ∑' j, F j x ∂μ < ⊤ := by
    rw [lintegral_tsum (fun j ↦ (hF_meas j).aemeasurable)]
    refine lt_of_le_of_lt (tsum_le_tsum hF_int) ?_
    have hsumm : Summable (fun j ↦ C * (1 / 16 : ℝ) ^ j) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left C
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hsumm]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top' (Measurable.tsum hF_meas).aemeasurable htsum_lt.ne,
    ae_all_iff.mpr hF_eq] with x hx hxeq
  have hzero : Tendsto (fun j ↦ F j x) atTop (𝓝 0) :=
    ENNReal.tendsto_atTop_zero_of_tsum_ne_top hx.ne
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hzero
  simp only [ENNReal.toReal_zero] at hreal
  have hsq : Tendsto (fun j ↦
      ‖disintHaagerupVec sk (η j) x - disintHaagerupVec sk ξ x‖ ^ 2) atTop (𝓝 0) :=
    hreal.congr' (Eventually.of_forall fun j ↦ by
      change (F j x).toReal = ‖disintHaagerupVec sk (η j) x - disintHaagerupVec sk ξ x‖ ^ 2
      rw [← hxeq j, ENNReal.toReal_ofReal (sq_nonneg _)])
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero] using ((Real.continuous_sqrt.tendsto 0).comp hsq).congr
    fun j ↦ Real.sqrt_sq (norm_nonneg _)

end HaagerupVecDisint

section HaagerupOpDisint

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

/-- Coordinate block `(g, h)` of a bounded operator on `HaagerupSpace K`. -/
noncomputable def haagerupBlock (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (g h : DyadicG) : K →L[ℂ] K :=
  (haagerupCoordCLM h).comp (A.comp (lp.singleContinuousLinearMap ℂ (fun _ : DyadicG ↦ K) 2 g))

omit [CompleteSpace K] [SeparableSpace K] in
@[simp] lemma haagerupBlock_apply (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (g h : DyadicG) (v : K) :
    haagerupBlock A g h v = (A (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)) h := rfl

lemma haagerupBlock_comm_z (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A) (g h : DyadicG) :
    ∀ n, haagerupBlock A g h * sk.z n = sk.z n * haagerupBlock A g h := fun n ↦ by
  ext v
  change (A (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.z n v))) h =
    sk.z n ((A (lp.single (E := fun _ : DyadicG ↦ K) 2 g v)) h)
  have h1 : lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.z n v) =
      lpDiagConst (sk.z n) (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) := by
    ext k
    rw [lpDiagConst_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [h1, ← mul_apply_eq_comp, hA n, mul_apply_eq_comp, lpDiagConst_apply]

lemma comm_lpDiagConst_cantorProj (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    {E : Set CantorSpace} (hE : MeasurableSet E) :
    A * lpDiagConst (cantorProj sk hE) = lpDiagConst (cantorProj sk hE) * A := by
  let P := cantorProj sk hE
  have hsingle : ∀ g (v : K),
      (A * lpDiagConst P) (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) =
        (lpDiagConst P * A) (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) := by
    intro g v
    apply lp.ext; ext h
    have h1 : lpDiagConst P (lp.single (E := fun _ : DyadicG ↦ K) 2 g v) =
        lp.single (E := fun _ : DyadicG ↦ K) 2 g (P v) := by
      ext k
      rw [lpDiagConst_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
      split_ifs <;> simp
    rw [mul_apply_eq_comp, h1, mul_apply_eq_comp, lpDiagConst_apply]
    change (haagerupBlock A g h * P) v = (P * haagerupBlock A g h) v
    rw [cantorProj_comm_of_comm_z sk hE _ (haagerupBlock_comm_z sk A hA g h)]
  ext1 ξ
  have hsum := lp.hasSum_single (p := (2 : ℝ≥0∞)) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) ξ
  have hL : HasSum (fun g : DyadicG ↦
      (A * lpDiagConst P) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)))
      ((A * lpDiagConst P) ξ) :=
    hsum.map (A * lpDiagConst P).toLinearMap (A * lpDiagConst P).continuous
  have hR : HasSum (fun g : DyadicG ↦
      (lpDiagConst P * A) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (ξ g)))
      ((lpDiagConst P * A) ξ) :=
    hsum.map (lpDiagConst P * A).toLinearMap (lpDiagConst P * A).continuous
  exact hL.unique (hR.congr_fun fun g ↦ hsingle g (ξ g))

/-- Disintegration norm bound for `A`. -/ def HasHaagerupDisint (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K) (x : CantorSpace) : Prop :=
  ∀ (F F' : Finset DyadicG) (f : DyadicG → (ℕ →₀ ℚ × ℚ)),
    ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f g)))‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ g ∈ F, ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2

private lemma disintVec_skSpanVec (sk : CountableSkeleton K N) (rf : ℕ →₀ ℂ) :
    ∀ᵐ x ∂skMeasure sk, disintVec sk (skSpanVec sk rf) x = fiberSpanVec sk x rf := by
  have hzero : ∀ᵐ x ∂skMeasure sk, disintVec sk (0 : K) x = 0 := by
    filter_upwards [disintVec_add sk (0 : K) (0 : K)] with x hx
    have h0 : disintVec sk (0 : K) x = disintVec sk (0 : K) x + disintVec sk (0 : K) x := by
      simpa using hx
    calc disintVec sk (0 : K) x
        = (disintVec sk (0 : K) x + disintVec sk (0 : K) x) - disintVec sk (0 : K) x := by
          rw [add_sub_cancel_right]
      _ = disintVec sk (0 : K) x - disintVec sk (0 : K) x := by rw [← h0]
      _ = 0 := sub_self _
  have hall := ae_all_iff.mpr fun m : ℕ ↦ disintVec_v₀ sk m
  induction rf using Finsupp.induction with
  | zero =>
      filter_upwards [hzero] with x hx
      have h0 : fiberSpanVec sk x (0 : ℕ →₀ ℂ) = 0 := by
        ext1; change fiberSpanMap sk x 0 = 0; rw [map_zero]
      rw [h0]; simpa [skSpanVec_def] using hx
  | single_add a b f ha hb ih =>
      have hadd := disintVec_add sk (b • sk.v₀ a) (skSpanVec sk f)
      have hsm := disintVec_smul sk b (sk.v₀ a)
      filter_upwards [ih, hall, hadd, hsm] with x hx_ih hxm hxadd hxsm
      have hsk_eq : skSpanVec sk (Finsupp.single a b + f) = b • sk.v₀ a + skSpanVec sk f := by
        simp only [skSpanVec_def, map_add, Finsupp.linearCombination_single]
      have hfv_eq : fiberSpanVec sk x (Finsupp.single a b + f) =
          b • fiberSpanVec sk x (Finsupp.single a 1) + fiberSpanVec sk x f := by
        ext1
        change fiberSpanMap sk x (Finsupp.single a b + f) =
          b • fiberSpanMap sk x (Finsupp.single a 1) + fiberSpanMap sk x f
        rw [map_add, show Finsupp.single a b = b • Finsupp.single a 1 by simp, map_smul]
      rw [hsk_eq, hxadd, hxsm, hxm a, hx_ih, hfv_eq]

private lemma integrable_finset_cantorRealDensity {sk : CountableSkeleton K N}
    (S : Finset DyadicG) (v : DyadicG → K) :
    Integrable (fun x ↦ ∑ g ∈ S, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (skMeasure sk) (v g) x) (skMeasure sk) := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  induction S using Finset.induction_on with
  | empty => simp
  | @insert g s hgs ih =>
      simp_rw [Finset.sum_insert hgs]
      exact (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (v g)
        (cantorMeasure_ac_domMeasure _ _ _ _)).add ih

private lemma measurable_finset_cantorRealDensity {sk : CountableSkeleton K N}
    (S : Finset DyadicG) (v : DyadicG → K) :
    Measurable (fun x ↦ ∑ g ∈ S, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (skMeasure sk) (v g) x) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert g s hgs ih =>
      simp_rw [Finset.sum_insert hgs]
      exact (measurable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm
        (skMeasure sk) (v g)).add ih

private lemma integral_finset_cantorRealDensity {sk : CountableSkeleton K N}
    (S : Finset DyadicG) (v : DyadicG → K) (E : Set CantorSpace) :
    ∫ x in E, (∑ g ∈ S, cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (v g) x)
        ∂skMeasure sk =
      ∑ g ∈ S, ∫ x in E, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
        (skMeasure sk) (v g) x ∂skMeasure sk := by
  have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
  induction S using Finset.induction_on with
  | empty => simp
  | @insert g s hgs ih =>
      simp_rw [Finset.sum_insert hgs]
      have h1 : Integrable (fun x ↦ cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (skMeasure sk) (v g) x) (skMeasure sk) :=
        integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (v g)
          (cantorMeasure_ac_domMeasure _ _ _ _)
      have h2 : Integrable (fun x ↦ ∑ g' ∈ s, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
          (skMeasure sk) (v g') x) (skMeasure sk) :=
        integrable_finset_cantorRealDensity s v
      rw [integral_add h1.integrableOn h2.integrableOn, ih]

private lemma setIntegral_cantorRealDensity_eq_norm_sq {sk : CountableSkeleton K N}
    {E : Set CantorSpace} (hE : MeasurableSet E) (v : K) :
    ∫ x in E, cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) v x ∂skMeasure sk =
      ‖cantorProj sk hE v‖ ^ 2 := by
  let P := cantorProj sk hE
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have : IsFiniteMeasure (skMeasure sk) := isFiniteMeasure_skMeasure sk
  have hdiag := fiberDensity_self_eq sk.z sk.hz_proj sk.hz_comm
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm v)
  have hin := inner_cantorProj_eq sk hE v v
  have hre := congrArg Complex.re hin
  have hP_proj := cantorProj_isStarProjection sk hE
  have hP_idem : P * P = P := hP_proj.isIdempotentElem
  have hP_star : star P = P := hP_proj.isSelfAdjoint.star_eq
  have hPin : ⟪P v, v⟫_ℂ = ⟪P v, P v⟫_ℂ := by
    calc ⟪P v, v⟫_ℂ = ⟪(P * P) v, v⟫_ℂ := by rw [hP_idem]
      _ = ⟪P (P v), v⟫_ℂ := rfl
      _ = ⟪P v, ContinuousLinearMap.adjoint P v⟫_ℂ :=
          (ContinuousLinearMap.adjoint_inner_right P (P v) v).symm
      _ = ⟪P v, P v⟫_ℂ := by rw [← ContinuousLinearMap.star_eq_adjoint, hP_star]
  have hPin_re : (⟪P v, v⟫_ℂ).re = ‖P v‖ ^ 2 := by
    rw [hPin]
    simp only [inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
  rw [hPin_re] at hre
  rw [skMeasure_def]
  rw [hre]
  have hcon : ∫ x in E, (fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) v v x).re
        ∂domMeasure sk.z sk.hz_proj sk.hz_comm =
      (∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm
        (domMeasure sk.z sk.hz_proj sk.hz_comm) v v x
        ∂domMeasure sk.z sk.hz_proj sk.hz_comm).re :=
    Complex.reCLM.integral_comp_comm
      ((integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm
        (cantorMeasure_ac_domMeasure _ _ _ _)
        (cantorMeasure_ac_domMeasure _ _ _ _)).integrableOn)
  change ∫ x in E, cantorRealDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm) v x ∂domMeasure sk.z sk.hz_proj sk.hz_comm =
    (∫ x in E, fiberDensity sk.z sk.hz_proj sk.hz_comm
      (domMeasure sk.z sk.hz_proj sk.hz_comm) v v x
      ∂domMeasure sk.z sk.hz_proj sk.hz_comm).re
  rw [← hcon]
  refine setIntegral_congr_ae hE ?_
  filter_upwards [hdiag] with x hx _
  rw [hx, Complex.ofReal_re]

private lemma ae_hasHaagerupDisint_one (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A)
    (F' : Finset DyadicG) (f : DyadicG →₀ (ℕ →₀ ℚ × ℚ)) :
    ∀ᵐ x ∂skMeasure sk,
      ∑ h ∈ F', ‖∑ g ∈ f.support, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f g)))‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ g ∈ f.support,
          ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 := by
  have : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  let v_g : DyadicG → K := fun g ↦ skSpanVec sk (ratToComplexFinsupp (f g))
  let ξ : HaagerupSpace K :=
    ∑ g ∈ f.support, lp.single (E := fun _ : DyadicG ↦ K) 2 g (v_g g)
  have hdis_vg : ∀ g ∈ f.support, ∀ᵐ x ∂skMeasure sk,
      disintVec sk (v_g g) x = fiberSpanVec sk x (ratToComplexFinsupp (f g)) :=
    fun g _ ↦ disintVec_skSpanVec sk (ratToComplexFinsupp (f g))
  have hdis_sum : ∀ h ∈ F', ∀ᵐ x ∂skMeasure sk,
      ∑ g ∈ f.support, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f g))) =
        disintVec sk ((A ξ) h) x := fun h _ ↦ by
    have hblk : ∀ g ∈ f.support, ∀ᵐ x ∂skMeasure sk,
        disintOp sk (haagerupBlock A g h) x (fiberSpanVec sk x (ratToComplexFinsupp (f g))) =
          disintVec sk (haagerupBlock A g h (v_g g)) x := fun g hg ↦ by
      filter_upwards [hdis_vg g hg,
        disintOp_disintVec sk (haagerupBlock A g h)
          (haagerupBlock_comm_z sk A hA g h) (v_g g)] with x hx1 hx2
      rw [← hx1, hx2]
    have hAξ : (A ξ) h = ∑ g ∈ f.support, haagerupBlock A g h (v_g g) := by
      dsimp only [ξ]
      rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
      rfl
    have hvec_sum : ∀ (S : Finset DyadicG), ∀ᵐ x ∂skMeasure sk,
        disintVec sk (∑ g ∈ S, haagerupBlock A g h (v_g g)) x =
          ∑ g ∈ S, disintVec sk (haagerupBlock A g h (v_g g)) x := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
          filter_upwards [disintVec_add sk (0 : K) (0 : K)] with x hx
          have h0 : disintVec sk (0 : K) x = disintVec sk (0 : K) x + disintVec sk (0 : K) x := by
            simpa using hx
          have hz : disintVec sk (0 : K) x = 0 := by
            calc disintVec sk (0 : K) x
                = (disintVec sk (0 : K) x + disintVec sk (0 : K) x) -
                    disintVec sk (0 : K) x := by rw [add_sub_cancel_right]
              _ = disintVec sk (0 : K) x - disintVec sk (0 : K) x := by rw [← h0]
              _ = 0 := sub_self _
          simpa using hz
      | @insert g s hgs ih =>
          filter_upwards [ih, disintVec_add sk (haagerupBlock A g h (v_g g))
            (∑ g' ∈ s, haagerupBlock A g' h (v_g g'))] with x hx1 hx2
          rw [Finset.sum_insert hgs, Finset.sum_insert hgs, hx2, hx1]
    filter_upwards [(ae_ball_iff (Finset.countable_toSet f.support)).mpr hblk,
      hvec_sum f.support] with x h1 h2
    rw [hAξ, h2]
    exact Finset.sum_congr rfl fun g hg ↦ h1 g hg
  let lhs : CantorSpace → ℝ := fun x ↦
    ∑ h ∈ F', cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) ((A ξ) h) x
  let rhs : CantorSpace → ℝ := fun x ↦
    ‖A‖ ^ 2 * ∑ g ∈ f.support,
      cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (v_g g) x
  have hlhs_int : Integrable lhs (skMeasure sk) :=
    integrable_finset_cantorRealDensity F' (fun h ↦ (A ξ) h)
  have hrhs_int : Integrable rhs (skMeasure sk) :=
    (integrable_finset_cantorRealDensity f.support v_g).const_mul _
  have hlhs_meas : Measurable lhs := measurable_finset_cantorRealDensity F' (fun h ↦ (A ξ) h)
  have hrhs_meas : Measurable rhs :=
    (measurable_finset_cantorRealDensity f.support v_g).const_mul _
  have hset : ∀ E : Set CantorSpace, MeasurableSet E →
      ∫ x in E, lhs x ∂skMeasure sk ≤ ∫ x in E, rhs x ∂skMeasure sk := fun E hE ↦ by
    let P := cantorProj sk hE
    have hlhs_eq : ∫ x in E, lhs x ∂skMeasure sk = ∑ h ∈ F', ‖P ((A ξ) h)‖ ^ 2 := by
      dsimp only [lhs]
      rw [integral_finset_cantorRealDensity F' (fun h ↦ (A ξ) h) E]
      exact Finset.sum_congr rfl fun h _ ↦ setIntegral_cantorRealDensity_eq_norm_sq hE ((A ξ) h)
    have hrhs_eq : ∫ x in E, rhs x ∂skMeasure sk =
        ‖A‖ ^ 2 * ∑ g ∈ f.support, ‖P (v_g g)‖ ^ 2 := by
      dsimp only [rhs]
      rw [integral_const_mul, integral_finset_cantorRealDensity f.support v_g E]
      congr 1
      exact Finset.sum_congr rfl fun g _ ↦ setIntegral_cantorRealDensity_eq_norm_sq hE (v_g g)
    rw [hlhs_eq, hrhs_eq]
    have hsum_le : ∑ h ∈ F', ‖P ((A ξ) h)‖ ^ 2 ≤ ‖lpDiagConst P (A ξ)‖ ^ 2 := by
      have hlp := (norm_sq_haagerupSpace (lpDiagConst P (A ξ))).summable
      exact (hlp.sum_le_tsum F' (fun _ _ ↦ sq_nonneg _)).trans_eq
        (norm_sq_haagerupSpace (lpDiagConst P (A ξ))).tsum_eq
    have hcomm_apply : lpDiagConst P (A ξ) = A (lpDiagConst P ξ) := by
      rw [← mul_apply_eq_comp, ← comm_lpDiagConst_cantorProj sk A hA hE, mul_apply_eq_comp]
    have hPξ_sq : ‖lpDiagConst P ξ‖ ^ 2 = ∑ g ∈ f.support, ‖P (v_g g)‖ ^ 2 := by
      have h1 : lpDiagConst P ξ =
          ∑ g ∈ f.support, lp.single (E := fun _ : DyadicG ↦ K) 2 g (P (v_g g)) := by
        dsimp only [ξ]
        rw [map_sum]
        refine Finset.sum_congr rfl fun g _ ↦ ?_
        ext k
        rw [lpDiagConst_apply, lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply]
        split_ifs <;> simp
      rw [← (norm_sq_haagerupSpace (lpDiagConst P ξ)).tsum_eq, h1]
      have hzero : ∀ g : DyadicG, g ∉ f.support →
          ‖(∑ g' ∈ f.support,
            lp.single (E := fun _ : DyadicG ↦ K) 2 g' (P (v_g g'))) g‖ ^ 2 = 0 := by
        intro g hg
        rw [lp.coeFn_sum, Finset.sum_apply]
        have h0 : ∑ g' ∈ f.support,
            (lp.single (E := fun _ : DyadicG ↦ K) 2 g' (P (v_g g'))) g = 0 := by
          refine Finset.sum_eq_zero fun g' hg' ↦ ?_
          have hne : g' ≠ g := fun heq ↦ hg (heq ▸ hg')
          rw [lp.single_apply, Pi.single_apply, ite_eq_right hne.symm]
        rw [h0, norm_zero, zero_pow two_ne_zero]
      rw [tsum_eq_sum hzero]
      refine Finset.sum_congr rfl fun g hg ↦ ?_
      rw [lp.coeFn_sum, Finset.sum_apply, Finset.sum_eq_single g]
      · rw [lp.single_apply, Pi.single_apply, ite_eq_left rfl]
      · intro g' _ hne; rw [lp.single_apply, Pi.single_apply, ite_eq_right hne.symm]
      · intro hg'; exact absurd hg hg'
    calc ∑ h ∈ F', ‖P ((A ξ) h)‖ ^ 2
        ≤ ‖lpDiagConst P (A ξ)‖ ^ 2 := hsum_le
      _ = ‖A (lpDiagConst P ξ)‖ ^ 2 := by rw [hcomm_apply]
      _ ≤ (‖A‖ * ‖lpDiagConst P ξ‖) ^ 2 :=
          sq_le_sq₀ (norm_nonneg _) (by positivity) |>.mpr (A.le_opNorm _)
      _ = ‖A‖ ^ 2 * ∑ g ∈ f.support, ‖P (v_g g)‖ ^ 2 := by rw [mul_pow, hPξ_sq]
  have hae_le : lhs ≤ᵐ[skMeasure sk] rhs := by
    let E : Set CantorSpace := {x | rhs x < lhs x}
    have hE : MeasurableSet E := measurableSet_lt hrhs_meas hlhs_meas
    have h0 : ∫ x in E, (lhs x - rhs x) ∂skMeasure sk ≤ 0 := by
      rw [integral_sub hlhs_int.integrableOn hrhs_int.integrableOn]
      exact sub_nonpos.mpr (hset E hE)
    have hnn : ∀ᵐ x ∂(skMeasure sk).restrict E, 0 ≤ lhs x - rhs x := by
      rw [ae_restrict_iff' hE]
      exact ae_of_all _ fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)
    have hzero_ae : ∀ᵐ x ∂(skMeasure sk).restrict E, lhs x - rhs x = 0 :=
      (setIntegral_eq_zero_iff_of_nonneg_ae hnn
        (hlhs_int.integrableOn.sub hrhs_int.integrableOn)).mp
        (le_antisymm h0 (setIntegral_nonneg hE fun x hx ↦ sub_nonneg.mpr (le_of_lt hx)))
    rw [ae_restrict_iff' hE] at hzero_ae
    filter_upwards [hzero_ae] with x hx
    by_contra hlt
    push Not at hlt
    have hsub0 : lhs x - rhs x = 0 := hx hlt
    linarith
  have hnsq_vg := ae_all_iff.mpr fun g : DyadicG ↦ disintVec_norm_sq sk (v_g g)
  have hnsq_Ax := ae_all_iff.mpr fun h : DyadicG ↦ disintVec_norm_sq sk ((A ξ) h)
  filter_upwards [hae_le, (ae_ball_iff (Finset.countable_toSet f.support)).mpr hdis_vg,
    (ae_ball_iff (Finset.countable_toSet F')).mpr hdis_sum, hnsq_vg, hnsq_Ax]
    with x hxle hxvg hxsum hxnv hxna
  have hlhs_x : lhs x = ∑ h ∈ F', ‖∑ g ∈ f.support,
      disintOp sk (haagerupBlock A g h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f g)))‖ ^ 2 :=
    Finset.sum_congr rfl fun h hh ↦ by rw [hxsum h hh, hxna h]
  have hrhs_x : rhs x = ‖A‖ ^ 2 * ∑ g ∈ f.support,
      ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 := by
    have hsum : ∑ g ∈ f.support,
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm (skMeasure sk) (v_g g) x =
        ∑ g ∈ f.support, ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 :=
      Finset.sum_congr rfl fun g hg ↦ by rw [← hxvg g hg, hxnv g]
    exact congrArg (fun t ↦ ‖A‖ ^ 2 * t) hsum
  rwa [← hlhs_x, ← hrhs_x]

private lemma countable_dyadic_finsupp : Countable (DyadicG →₀ (ℕ →₀ ℚ × ℚ)) := by
  classical
  have _ : Countable (ℕ →₀ ℚ × ℚ) := countable_finsupp_rat'
  refine Function.Injective.countable
    (f := fun f : DyadicG →₀ (ℕ →₀ ℚ × ℚ) ↦
      f.support.image (fun g ↦ (g, f g))) fun f g hfg ↦ ?_
  dsimp only at hfg
  ext1 i
  by_cases hi : i ∈ f.support
  · have hmem : (i, f i) ∈ g.support.image (fun j ↦ (j, g j)) := by
      rw [← hfg]; exact Finset.mem_image_of_mem _ hi
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hji := (Prod.ext_iff.mp hj).1
    have hjv := (Prod.ext_iff.mp hj).2
    subst hji; exact hjv.symm
  · have hni : i ∉ g.support := by
      intro hgi
      have hmem : (i, g i) ∈ f.support.image (fun j ↦ (j, f j)) := by
        rw [hfg]; exact Finset.mem_image_of_mem _ hgi
      rcases Finset.mem_image.mp hmem with ⟨j, hjf, hj⟩
      have hji := (Prod.ext_iff.mp hj).1
      subst hji; exact hi hjf
    rw [Finsupp.notMem_support_iff.mp hi, Finsupp.notMem_support_iff.mp hni]

lemma ae_hasHaagerupDisint (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ n, A * lpDiagConst (sk.z n) = lpDiagConst (sk.z n) * A) :
    ∀ᵐ x ∂skMeasure sk, HasHaagerupDisint sk A x := by
  have _ : Countable (DyadicG →₀ (ℕ →₀ ℚ × ℚ)) := countable_dyadic_finsupp
  filter_upwards [ae_all_iff.mpr fun p :
      Finset DyadicG × (DyadicG →₀ (ℕ →₀ ℚ × ℚ)) ↦
    ae_hasHaagerupDisint_one sk A hA p.1 p.2] with x hx
  intro F F' f
  classical
  let f₀ : DyadicG →₀ (ℕ →₀ ℚ × ℚ) :=
    Finsupp.onFinset F (fun g ↦ if g ∈ F then f g else 0) (fun g hg ↦ by
      by_contra hgF; exact hg (ite_eq_right hgF))
  have hf₀_sub : f₀.support ⊆ F := Finsupp.support_onFinset_subset
  have hf₀_apply : ∀ g ∈ F, f₀ g = f g := fun g hg ↦ by simp [f₀, hg]
  have hzero_vec : fiberSpanVec sk x (ratToComplexFinsupp (0 : ℕ →₀ ℚ × ℚ)) = 0 := by
    ext1
    change fiberSpanMap sk x (ratToComplexFinsupp 0) = 0
    have : ratToComplexFinsupp (0 : ℕ →₀ ℚ × ℚ) = 0 := by
      ext i; simp [ratToComplexFinsupp_apply, complexRat_def]
    rw [this, map_zero]
  have hsumL : ∀ h ∈ F', ∑ g ∈ F, disintOp sk (haagerupBlock A g h) x
      (fiberSpanVec sk x (ratToComplexFinsupp (f g))) =
      ∑ g ∈ f₀.support, disintOp sk (haagerupBlock A g h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f₀ g))) := fun h _ ↦ by
    rw [← Finset.sum_subset hf₀_sub (fun g hgF hg0 ↦ by
      have hfg0 : f g = 0 := by
        have hnot := Finsupp.notMem_support_iff.mp hg0
        rwa [hf₀_apply g hgF] at hnot
      rw [hfg0, hzero_vec, map_zero])]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [hf₀_apply g (hf₀_sub hg)]
  have hsumR : ∑ g ∈ F, ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 =
      ∑ g ∈ f₀.support, ‖fiberSpanVec sk x (ratToComplexFinsupp (f₀ g))‖ ^ 2 := by
    rw [← Finset.sum_subset hf₀_sub (fun g hgF hg0 ↦ by
      have hfg0 : f g = 0 := by
        have hnot := Finsupp.notMem_support_iff.mp hg0
        rwa [hf₀_apply g hgF] at hnot
      rw [hfg0, hzero_vec, norm_zero, zero_pow two_ne_zero])]
    refine Finset.sum_congr rfl fun g hg ↦ ?_
    rw [hf₀_apply g (hf₀_sub hg)]
  calc ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f g)))‖ ^ 2
      = ∑ h ∈ F', ‖∑ g ∈ f₀.support, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f₀ g)))‖ ^ 2 := by
          refine Finset.sum_congr rfl fun h hh ↦ ?_; rw [hsumL h hh]
    _ ≤ ‖A‖ ^ 2 * ∑ g ∈ f₀.support,
          ‖fiberSpanVec sk x (ratToComplexFinsupp (f₀ g))‖ ^ 2 := hx (F', f₀)
    _ = ‖A‖ ^ 2 * ∑ g ∈ F,
          ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 := by rw [hsumR]

private lemma finset_sum_continuous {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {ι : Type*} (s : Finset ι)
    (f : ι → α → β) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma hasHaagerupDisint_finset_general {sk : CountableSkeleton K N}
    {A : HaagerupSpace K →L[ℂ] HaagerupSpace K} {x : CantorSpace}
    (hx : HasHaagerupDisint sk A x) (F F' : Finset DyadicG)
    (u : DyadicG → fiberSubspace sk x) :
    ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2 ≤
      ‖A‖ ^ 2 * ∑ g ∈ F, ‖u g‖ ^ 2 := by
  classical
  have hdense := denseRange_ratFiberSpanVec sk x
  have happrox : ∀ ε > 0, ∃ f : DyadicG → (ℕ →₀ ℚ × ℚ),
      ∀ g ∈ F, ‖u g - fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ < ε :=
    fun ε hε ↦ by
      have hex : ∀ g : DyadicG, ∃ r : ℕ →₀ ℚ × ℚ,
          ‖u g - fiberSpanVec sk x (ratToComplexFinsupp r)‖ < ε := fun g ↦ by
        obtain ⟨w, hw_mem, hw⟩ := Metric.mem_closure_iff.mp
          (hdense.closure_eq ▸ Set.mem_univ (u g)) ε hε
        obtain ⟨r, rfl⟩ := hw_mem
        exact ⟨r, by simpa [dist_eq_norm] using hw⟩
      exact ⟨fun g ↦ Classical.choose (hex g), fun g _ ↦ Classical.choose_spec (hex g)⟩
  have hcontL : Continuous (fun v : F → fiberSubspace sk x ↦
      ∑ h ∈ F', ‖∑ g : F, disintOp sk (haagerupBlock A g.1 h) x (v g)‖ ^ 2) := by
    refine finset_sum_continuous F' _ fun h _ ↦ ?_
    exact (finset_sum_continuous Finset.univ _ fun g _ ↦
      (disintOp sk (haagerupBlock A g.1 h) x).continuous.comp
        (continuous_apply g)).norm.pow 2
  have hcontR : Continuous (fun v : F → fiberSubspace sk x ↦
      ‖A‖ ^ 2 * ∑ g : F, ‖v g‖ ^ 2) :=
    continuous_const.mul
      (finset_sum_continuous Finset.univ _ fun g _ ↦ (continuous_apply g).norm.pow 2)
  have hcont := hcontL.sub hcontR
  have hseq : ∀ n : ℕ, ∃ v_n : F → fiberSubspace sk x,
      (∀ g : F, ‖u g.1 - v_n g‖ < (1 / ((n : ℝ) + 1))) ∧
        (∑ h ∈ F', ‖∑ g : F, disintOp sk (haagerupBlock A g.1 h) x (v_n g)‖ ^ 2 -
          ‖A‖ ^ 2 * ∑ g : F, ‖v_n g‖ ^ 2 ≤ 0) := fun n ↦ by
    obtain ⟨f, hf⟩ := happrox (1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨fun g ↦ fiberSpanVec sk x (ratToComplexFinsupp (f g.1)),
      fun g ↦ hf g.1 g.2, ?_⟩
    have h1 := hx F F' f
    have hL : ∀ h ∈ F', ∑ g : F, disintOp sk (haagerupBlock A g.1 h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f g.1))) =
        ∑ g ∈ F, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f g))) := fun h _ ↦
      Finset.sum_coe_sort F (fun g ↦ disintOp sk (haagerupBlock A g h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f g))))
    have hR : ∑ g : F, ‖fiberSpanVec sk x (ratToComplexFinsupp (f g.1))‖ ^ 2 =
        ∑ g ∈ F, ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2 :=
      Finset.sum_coe_sort F (fun g ↦ ‖fiberSpanVec sk x (ratToComplexFinsupp (f g))‖ ^ 2)
    rw [hR]
    have hLsum : ∑ h ∈ F', ‖∑ g : F, disintOp sk (haagerupBlock A g.1 h) x
        (fiberSpanVec sk x (ratToComplexFinsupp (f g.1)))‖ ^ 2 =
        ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x
          (fiberSpanVec sk x (ratToComplexFinsupp (f g)))‖ ^ 2 :=
      Finset.sum_congr rfl fun h hh ↦ by rw [hL h hh]
    rw [hLsum]; linarith
  let vseq : ℕ → F → fiberSubspace sk x := fun n ↦ Classical.choose (hseq n)
  have htend : Tendsto vseq atTop (𝓝 (fun g : F ↦ u g.1)) := by
    rw [tendsto_pi_nhds]
    intro g
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt hε
    refine ⟨N₀, fun n hn ↦ ?_⟩
    have h1 := (Classical.choose_spec (hseq n)).1 g
    rw [dist_eq_norm, norm_sub_rev]
    refine h1.trans_le ((one_div_le_one_div_of_le (by positivity) ?_).trans hN₀.le)
    exact_mod_cast Nat.succ_le_succ hn
  have hlim : ∑ h ∈ F', ‖∑ g : F, disintOp sk (haagerupBlock A g.1 h) x (u g.1)‖ ^ 2 -
      ‖A‖ ^ 2 * ∑ g : F, ‖u g.1‖ ^ 2 ≤ 0 :=
    le_of_tendsto (hcont.tendsto _ |>.comp htend)
      (Eventually.of_forall fun n ↦ (Classical.choose_spec (hseq n)).2)
  have hL : ∀ h ∈ F', ∑ g : F, disintOp sk (haagerupBlock A g.1 h) x (u g.1) =
      ∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g) := fun h _ ↦
    Finset.sum_coe_sort F (fun g ↦ disintOp sk (haagerupBlock A g h) x (u g))
  have hR : ∑ g : F, ‖u g.1‖ ^ 2 = ∑ g ∈ F, ‖u g‖ ^ 2 :=
    Finset.sum_coe_sort F (fun g ↦ ‖u g‖ ^ 2)
  have hLsum : ∑ h ∈ F', ‖∑ g : F, disintOp sk (haagerupBlock A g.1 h) x (u g.1)‖ ^ 2 =
      ∑ h ∈ F', ‖∑ g ∈ F, disintOp sk (haagerupBlock A g h) x (u g)‖ ^ 2 :=
    Finset.sum_congr rfl fun h hh ↦ by rw [hL h hh]
  rw [hLsum, hR] at hlim
  linarith

end HaagerupOpDisint

end VonNeumannAlgebra
