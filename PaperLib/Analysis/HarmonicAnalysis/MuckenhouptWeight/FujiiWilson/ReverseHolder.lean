module

public import PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.FujiiWilson.LogBMO

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.Average
import TauCeti.MeasureTheory.Integral.CalderonZygmund.Decomposition
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Flat Reverse Hölder Inequalities, Constant Rigidity, and Subset Concentration

This module establishes the quantitative flat reverse Hölder theory on `(ι → ℝ)` equipped with
Lebesgue measure:

* `MeasureTheory.setLIntegral_ball_rpow_le_parissisRela`: Parissis–Rela asymptotically sharp flat
  reverse Hölder inequality with constant `2 * [w]_{A_∞}`.
* `MeasureTheory.setLAverage_ball_rpow_le_hpr`: Hytönen–Pérez–Rela reverse Hölder inequality with
  exponent `1 / (2^(n+1) * [w]_{A_∞} - 1)` and constant `2`.
* `MeasureTheory.fujiiWilsonConst_eq_one_iff`: rigidity characterization `[w]_{A_∞} = 1` iff `w`
  is constant almost everywhere.
* `MeasureTheory.IsFujiiWilsonWeight.withDensity_div_le_of_subset`,
  `MeasureTheory.IsFujiiWilsonWeight.withDensity_div_le_of_subset_hpr`: quantitative subset
  concentration estimates.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

section ReverseHolderAndRigidity

variable {ι : Type*} [Fintype ι]

private lemma ofReal_rpow_add_mul_lintegral_Ioo {a b ε : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hε : 0 < ε) :
    ENNReal.ofReal (a ^ ε) +
        ENNReal.ofReal ε * ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) =
      ENNReal.ofReal (b ^ ε) := by
  have hsplit : Ico (0 : ℝ) b = Ico 0 a ∪ Ico a b := (Set.Ico_union_Ico_eq_Ico ha hab).symm
  have hdisj : Disjoint (Ico (0 : ℝ) a) (Ico a b) := Set.Ico_disjoint_Ico_same
  have hsum : ∫⁻ t in Ioo (0 : ℝ) b, ENNReal.ofReal (t ^ (ε - 1)) =
      (∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (ε - 1))) +
        ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) := by
    rw [setLIntegral_congr Ioo_ae_eq_Ico, setLIntegral_congr Ioo_ae_eq_Ico,
      setLIntegral_congr Ioo_ae_eq_Ico, hsplit, lintegral_union measurableSet_Ico hdisj]
  have hcalc := congrArg (ENNReal.ofReal ε * ·) hsum
  simp only [mul_add, TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < ε - 1) ha,
    TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < ε - 1) (ha.trans hab),
    sub_add_cancel] at hcalc
  rw [← ENNReal.ofReal_mul hε.le, ← ENNReal.ofReal_mul hε.le,
    mul_div_cancel₀ _ hε.ne', mul_div_cancel₀ _ hε.ne'] at hcalc
  exact hcalc.symm

private lemma dyadicCube_zero_lintegral_le_dyadicMaximalFunction (v : (ι → ℝ) → ℝ≥0∞)
    {y : ι → ℝ} (hy : y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ)) :
    ∫⁻ u in TauCeti.dyadicCube 0 (0 : ι → ℤ), v u ∂volume ≤
      TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  have havg : ⨍⁻ u in Q₀, ‖Q₀.indicator v u‖ₑ ∂volume = ∫⁻ u in Q₀, v u ∂volume := by
    rw [setLAverage_eq, volume_dyadicCube_zero, div_one]
    exact setLIntegral_congr_fun hQ₀ fun u hu ↦ by simp [hu]
  rw [← havg]
  exact TauCeti.setLAverage_le_dyadicMaximalFunction _ hy

private lemma local_tail_lintegral_le {v : (ι → ℝ) → ℝ≥0∞}
    (hv : AEMeasurable v volume)
    (hv_fin : ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume ≠ ∞)
    {k : ℝ≥0} (hk : (∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume).toReal ≤ k) :
    ∫⁻ s in Ioo (∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume).toReal (k : ℝ),
        volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          ENNReal.ofReal s <
            TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} ≤
      (fujiiWilsonConst volume v - 1) * ∫⁻ y in TauCeti.dyadicCube 0 (0 : ι → ℤ), v y ∂volume := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let M := TauCeti.dyadicMaximalFunction (Q₀.indicator v)
  let μ₀ := volume.restrict Q₀
  let v₀ := ∫⁻ y in Q₀, v y ∂volume
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  have hM_ge : ∀ y ∈ Q₀, v₀ ≤ M y := fun _ hy ↦
    dyadicCube_zero_lintegral_le_dyadicMaximalFunction v hy
  have hφ_eq : ∀ s : ℝ, μ₀ {y | ENNReal.ofReal s < M y} =
      volume {y ∈ Q₀ | ENNReal.ofReal s < M y} := fun s ↦ by
    rw [Measure.restrict_apply (measurableSet_lt measurable_const
      (TauCeti.measurable_dyadicMaximalFunction _)), inter_comm]; rfl
  have hmin_eq := Measure.lintegral_min_rpow_eq μ₀
    (TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v)).aemeasurable k one_pos
  simp only [ENNReal.rpow_one, ENNReal.ofReal_one, one_mul, sub_self, Real.rpow_zero,
    mul_one] at hmin_eq
  have hsplit : Ico (0 : ℝ) (k : ℝ) = Ico 0 v₀.toReal ∪ Ico v₀.toReal k :=
    (Set.Ico_union_Ico_eq_Ico ENNReal.toReal_nonneg hk).symm
  have hdisj : Disjoint (Ico (0 : ℝ) v₀.toReal) (Ico v₀.toReal k) := Set.Ico_disjoint_Ico_same
  have hlow : ∫⁻ s in Ico (0 : ℝ) v₀.toReal, μ₀ {y | ENNReal.ofReal s < M y} = v₀ := by
    have hconst : ∀ s ∈ Ico (0 : ℝ) v₀.toReal, μ₀ {y | ENNReal.ofReal s < M y} = 1 :=
      fun s hs ↦ by
        rw [hφ_eq, show {y ∈ Q₀ | ENNReal.ofReal s < M y} = Q₀ from
          Set.ext fun y ↦ ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ((ENNReal.ofReal_lt_iff_lt_toReal hs.1
            hv_fin).mpr hs.2).trans_le (hM_ge y hy)⟩⟩, volume_dyadicCube_zero]
    rw [setLIntegral_congr_fun measurableSet_Ico hconst, setLIntegral_one, Real.volume_Ico,
      sub_zero, ENNReal.ofReal_toReal hv_fin]
  have hsum : v₀ + ∫⁻ s in Ioo v₀.toReal (k : ℝ), volume {y ∈ Q₀ | ENNReal.ofReal s < M y} ≤
      v₀ + (fujiiWilsonConst volume v - 1) * v₀ := by
    calc v₀ + ∫⁻ s in Ioo v₀.toReal (k : ℝ), volume {y ∈ Q₀ | ENNReal.ofReal s < M y}
      _ = ∫⁻ y in Q₀, min (M y) k ∂volume := by
          rw [hmin_eq, setLIntegral_congr (Ioo_ae_eq_Ico (a := (0 : ℝ)) (b := k)), hsplit,
            lintegral_union measurableSet_Ico hdisj, hlow,
            setLIntegral_congr (Ioo_ae_eq_Ico (a := v₀.toReal) (b := k))]
          congr 1; exact setLIntegral_congr_fun measurableSet_Ico fun s _ ↦ (hφ_eq s).symm
      _ ≤ ∫⁻ y in Q₀, M y ∂volume := lintegral_mono fun y ↦ min_le_left _ _
      _ ≤ fujiiWilsonConst volume v * v₀ := setLIntegral_dyadicMaximalFunction_dyadicCube_le hv 0 0
      _ ≤ (1 + (fujiiWilsonConst volume v - 1)) * v₀ := by gcongr; exact le_add_tsub
      _ = v₀ + (fujiiWilsonConst volume v - 1) * v₀ := by rw [add_mul, one_mul]
  exact (ENNReal.add_le_add_iff_left hv_fin).mp hsum

private lemma local_level_lintegral_lower {v : (ι → ℝ) → ℝ≥0∞} {k : ℝ≥0} {t : ℝ}
    (ht0 : 0 ≤ t) (htk : t < k) :
    ENNReal.ofReal t *
        volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          ENNReal.ofReal t <
            TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} +
      ∫⁻ s in Ioo t (k : ℝ),
        volume {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          ENNReal.ofReal s <
            TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y} ≤
      ∫⁻ y in {y ∈ TauCeti.dyadicCube 0 (0 : ι → ℤ) |
          ENNReal.ofReal t <
            TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y},
        TauCeti.dyadicMaximalFunction ((TauCeti.dyadicCube 0 (0 : ι → ℤ)).indicator v) y
          ∂volume := by
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let M := TauCeti.dyadicMaximalFunction (Q₀.indicator v)
  let B := {y ∈ Q₀ | ENNReal.ofReal t < M y}
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  have hB : MeasurableSet B := hQ₀.inter (measurableSet_lt measurable_const
    (TauCeti.measurable_dyadicMaximalFunction _))
  have hsub_eq : ∫⁻ y in B, (min (M y) k - ENNReal.ofReal t) ∂volume =
      ∫⁻ s in Ioo t (k : ℝ), volume {y ∈ Q₀ | ENNReal.ofReal s < M y} := by
    have h1 : ∫⁻ y in B, (min (M y) k - ENNReal.ofReal t) ∂volume =
        ∫⁻ y in Q₀, (min (M y) k - ENNReal.ofReal t) ∂volume := by
      rw [← lintegral_indicator hB, ← lintegral_indicator hQ₀]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Q₀
      · by_cases hMy : ENNReal.ofReal t < M y
        · rw [Set.indicator_of_mem (show y ∈ B from ⟨hy, hMy⟩), Set.indicator_of_mem hy]
        · have hle : min (M y) k ≤ ENNReal.ofReal t := (min_le_left _ _).trans (not_lt.mp hMy)
          rw [Set.indicator_of_notMem (show y ∉ B from fun h ↦ hMy h.2),
            Set.indicator_of_mem hy, tsub_eq_zero_of_le hle]
      · rw [Set.indicator_of_notMem (show y ∉ B from fun h ↦ hy h.1), Set.indicator_of_notMem hy]
    rw [h1, TauCeti.lintegral_sub_eq_lintegral_measure_sdiff (volume.restrict Q₀)
        ((TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v)).min
          measurable_const).aemeasurable
        aemeasurable_const,
      setLIntegral_congr (Ioo_ae_eq_Ico (a := t) (b := k)),
      ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton t)] with s hs_ne
    by_cases hs0 : 0 < s
    · rw [Set.indicator_of_mem (show s ∈ Ioi (0 : ℝ) from hs0)]
      by_cases hst : t ≤ s
      · have hst' : t < s := lt_of_le_of_ne hst (Ne.symm hs_ne)
        by_cases hsk : s < k
        · have hsk' : ENNReal.ofReal s < k := by
            rw [← ENNReal.ofReal_coe_nnreal]
            exact (ENNReal.ofReal_lt_ofReal_iff (ht0.trans_lt htk)).mpr hsk
          have hset : ({y | ENNReal.ofReal s < min (M y) k} \
              {y | ENNReal.ofReal s < ENNReal.ofReal t}) = {y | ENNReal.ofReal s < M y} := by
            ext y; simp [lt_min_iff, hsk', (ENNReal.ofReal_le_ofReal hst).not_gt]
          rw [Set.indicator_of_mem (show s ∈ Ico t (k : ℝ) from ⟨hst, hsk⟩), hset,
            Measure.restrict_apply (measurableSet_lt measurable_const
              (TauCeti.measurable_dyadicMaximalFunction _)), inter_comm]; rfl
        · have hks : (k : ℝ≥0∞) ≤ ENNReal.ofReal s := by
            rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (not_lt.mp hsk)
          have hempty : ({x | ENNReal.ofReal s < M x ∧ ENNReal.ofReal s < k} \
              {x | ENNReal.ofReal s < ENNReal.ofReal t}) = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun _ h ↦ (hks.trans_lt h.1.2).false
          rw [Set.indicator_of_notMem (show s ∉ Ico t (k : ℝ) from fun h ↦ hsk h.2)]
          change (volume.restrict Q₀) _ = 0
          simp_rw [lt_min_iff]
          rw [hempty, measure_empty]
      · have hst_lt : ENNReal.ofReal s < ENNReal.ofReal t :=
          (ENNReal.ofReal_lt_ofReal_iff (hs0.trans (not_le.mp hst))).mpr (not_le.mp hst)
        have hsub : ({x | ENNReal.ofReal s < M x ∧ ENNReal.ofReal s < k} \
            {x | ENNReal.ofReal s < ENNReal.ofReal t}) = ∅ :=
          eq_empty_iff_forall_notMem.mpr fun _ h ↦ h.2 hst_lt
        rw [Set.indicator_of_notMem (show s ∉ Ico t (k : ℝ) from fun h ↦ hst h.1)]
        change (volume.restrict Q₀) _ = 0
        simp_rw [lt_min_iff]
        rw [hsub, measure_empty]
    · have hnot : s ∉ Ico t (k : ℝ) := fun h ↦
        (Set.mem_compl_singleton_iff.mp hs_ne) (le_antisymm ((not_lt.mp hs0).trans ht0) h.1)
      rw [Set.indicator_of_notMem hs0, Set.indicator_of_notMem hnot]
  have htk' : ENNReal.ofReal t ≤ k := by
    rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal htk.le
  calc ENNReal.ofReal t * volume B +
        ∫⁻ s in Ioo t (k : ℝ), volume {y ∈ Q₀ | ENNReal.ofReal s < M y}
    _ = ∫⁻ y in B, ENNReal.ofReal t ∂volume + ∫⁻ y in B, (min (M y) k - ENNReal.ofReal t) ∂volume :=
        by rw [setLIntegral_const, hsub_eq]
    _ = ∫⁻ y in B, (ENNReal.ofReal t + (min (M y) k - ENNReal.ofReal t)) ∂volume :=
        (lintegral_add_left measurable_const _).symm
    _ = ∫⁻ y in B, min (M y) k ∂volume :=
        setLIntegral_congr_fun hB fun y hy ↦ add_tsub_cancel_of_le (le_min hy.2.le htk')
    _ ≤ ∫⁻ y in B, M y ∂volume := lintegral_mono fun y ↦ min_le_left _ _

private lemma local_tonelli_tail {φ : ℝ → ℝ≥0∞} (hφ : Measurable φ) (a b ε : ℝ)
    (ha : 0 ≤ a) (hε : 0 < ε) :
    (ENNReal.ofReal (a ^ ε) * ∫⁻ s in Ioo a b, φ s) +
        (ENNReal.ofReal ε *
          ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t b, φ s) =
      ∫⁻ s in Ioo a b, φ s * ENNReal.ofReal (s ^ ε) := by
  have hswap : ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t b, φ s =
      ∫⁻ s in Ioo a b, φ s * ∫⁻ t in Ioo a s, ENNReal.ofReal (t ^ (ε - 1)) := by
    let F : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ if p.1 < p.2 then ENNReal.ofReal (p.1 ^ (ε - 1)) * φ p.2 else 0
    have hF : Measurable F :=
      Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((ENNReal.measurable_ofReal.comp (measurable_fst.pow_const _)).mul
          (hφ.comp measurable_snd)) measurable_const
    calc ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t b, φ s
      _ = ∫⁻ t in Ioo a b, ∫⁻ s in Ioo a b, F (t, s) :=
          setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
            rw [← lintegral_const_mul _ hφ, ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun s ↦ ?_
            by_cases hts : t < s
            · by_cases hsb : s < b
              · simp [F, hts, hsb, ht.1.trans hts]
              · simp [F, hts, hsb]
            · by_cases hs : s ∈ Ioo a b <;> simp [F, hts, hs]
      _ = ∫⁻ s in Ioo a b, ∫⁻ t in Ioo a b, F (t, s) :=
          lintegral_lintegral_swap hF.aemeasurable
      _ = ∫⁻ s in Ioo a b, φ s * ∫⁻ t in Ioo a s, ENNReal.ofReal (t ^ (ε - 1)) :=
          setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
            have hm_pow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (t ^ (ε - 1))) :=
              ENNReal.measurable_ofReal.comp (measurable_id.pow_const _)
            rw [← lintegral_const_mul _ hm_pow,
              ← lintegral_indicator measurableSet_Ioo,
              ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_congr fun t ↦ ?_
            by_cases hat : a < t
            · by_cases hts : t < s
              · simp [F, hat, hts, hts.trans hs.2, mul_comm]
              · simp [F, hat, hts]
            · simp [F, hat, show t ∉ Ioo a s from fun h ↦ hat h.1]
  have h1 : ENNReal.ofReal (a ^ ε) * ∫⁻ s in Ioo a b, φ s =
      ∫⁻ s in Ioo a b, φ s * ENNReal.ofReal (a ^ ε) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ ↦ mul_comm _ _
  have h2 : ENNReal.ofReal ε *
        ∫⁻ t in Ioo a b, ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t b, φ s =
      ∫⁻ s in Ioo a b, φ s * (ENNReal.ofReal ε *
        ∫⁻ t in Ioo a s, ENNReal.ofReal (t ^ (ε - 1))) := by
    rw [hswap, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ ↦ mul_left_comm _ _ _
  have hmeas1 : Measurable (fun s ↦ φ s * ENNReal.ofReal (a ^ ε)) := hφ.mul measurable_const
  rw [h1, h2]
  calc (∫⁻ s in Ioo a b, φ s * ENNReal.ofReal (a ^ ε)) +
        ∫⁻ s in Ioo a b, φ s * (ENNReal.ofReal ε * ∫⁻ t in Ioo a s, ENNReal.ofReal (t ^ (ε - 1)))
    _ = ∫⁻ s in Ioo a b, (φ s * ENNReal.ofReal (a ^ ε) +
          φ s * (ENNReal.ofReal ε * ∫⁻ t in Ioo a s, ENNReal.ofReal (t ^ (ε - 1)))) :=
        (lintegral_add_left hmeas1 _).symm
    _ = ∫⁻ s in Ioo a b, φ s * ENNReal.ofReal (s ^ ε) :=
        setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [← mul_add, ofReal_rpow_add_mul_lintegral_Ioo ha hs.1.le hε]

/-- **Parissis–Rela asymptotically sharp flat reverse Hölder inequality**:
for `w ∈ A_∞` on `(ι → ℝ)` and `0 ≤ ε` with `ε * (2^(n+1) * ([w]_{A_∞} - 1)) ≤ 1`,
`⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume ≤ 2 * [w]_{A_∞} * (⨍⁻ y in ball c r, w y) ^ (1 + ε)`. -/
theorem setLIntegral_ball_rpow_le_parissisRela {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hε_le : ε * (2 ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume w).toReal - 1)) ≤ 1) :
    ⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume ≤
      2 * fujiiWilsonConst volume w * (⨍⁻ y in ball c r, w y ∂volume) ^ (1 + ε) := by
  have hwB_pos : 0 < (volume.withDensity w) (ball c r) :=
    hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ := hw.withDensity_ball_lt_top hr
  have h1_le_A : 1 ≤ fujiiWilsonConst volume w :=
    one_le_fujiiWilsonConst hr measure_ball_lt_top hwB_pos
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp_rw [add_zero, ENNReal.rpow_one]
    exact le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le one_le_two h1_le_A)
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have huniv : ball c r = univ := eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y c]; exact mem_ball_self hr
    have hconst : ∀ y, w y = w c := fun y ↦ by rw [Subsingleton.elim y c]
    have havg : ∀ (f : (ι → ℝ) → ℝ≥0∞), (∀ y, f y = f c) →
        ⨍⁻ y in ball c r, f y ∂volume = f c := fun f hf ↦ by
      rw [huniv, setLAverage_eq, Measure.restrict_univ,
        show (fun y ↦ f y) = fun _ ↦ f c from funext hf, lintegral_const]
      simp [volume_pi]
    rw [havg _ hconst, havg (fun y ↦ w y ^ (1 + ε)) (fun y ↦ by rw [hconst y])]
    exact le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le one_le_two h1_le_A)
  set e := fwCubeEquiv c hr
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let v : (ι → ℝ) → ℝ≥0∞ := w ∘ e
  have hv_fw : IsFujiiWilsonWeight volume v := isFujiiWilsonWeight_comp_fwCubeEquiv c hr hw
  have hA_eq : fujiiWilsonConst volume v = fujiiWilsonConst volume w :=
    fujiiWilsonConst_comp_fwCubeEquiv c hr w
  let v₀ : ℝ≥0∞ := ∫⁻ y in Q₀, v y ∂volume
  have hv₀_eq : v₀ = ⨍⁻ y in ball c r, w y ∂volume :=
    (setLAverage_ball_eq_dyadicCube_zero c hr w).symm
  have hv₀_pos : 0 < v₀ := by
    rw [hv₀_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB_pos.ne' measure_ball_lt_top.ne
  have hv₀_top : v₀ < ∞ := by
    rw [hv₀_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_lt_top hwB_top.ne (Metric.measure_ball_pos volume c hr).ne'
  have hv₀_real_pos : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_top.ne
  let M := TauCeti.dyadicMaximalFunction (Q₀.indicator v)
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  let φ : ℝ → ℝ≥0∞ := fun s ↦ volume {y ∈ Q₀ | ENNReal.ofReal s < M y}
  have hφ_meas : Measurable φ :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hy ↦
      ⟨hy.1, (ENNReal.ofReal_le_ofReal h).trans_lt hy.2⟩
  have hφ_le1 : ∀ s, φ s ≤ 1 := fun s ↦
    (measure_mono fun _ h ↦ And.left h).trans_eq volume_dyadicCube_zero
  let A : ℝ≥0∞ := fujiiWilsonConst volume w
  have hA_fin : A ≠ ∞ := hw.2.2.ne
  let δ : ℝ := A.toReal - 1
  have hδ_nonneg : 0 ≤ δ := by
    have h1 := ENNReal.toReal_mono hA_fin h1_le_A; rw [ENNReal.toReal_one] at h1; linarith
  have hδ_eq : A - 1 = ENNReal.ofReal δ := by
    rw [← ENNReal.ofReal_toReal hA_fin, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ zero_le_one]
  have hM_ge : ∀ y ∈ Q₀, v₀ ≤ M y := fun _ hy ↦
    dyadicCube_zero_lintegral_le_dyadicMaximalFunction v hy
  have hcap : ∀ K : ℝ≥0, v₀.toReal ≤ (K : ℝ) →
      ∫⁻ y in Q₀, min (M y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume ≤
        2 * A * v₀ ^ (1 + ε) := fun K hk ↦ by
    let J : ℝ≥0∞ := ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s * ENNReal.ofReal (s ^ ε)
    have hJ_fin : J ≠ ∞ := by
      have hle : J ≤ ∫⁻ _ in Ioo v₀.toReal (K : ℝ), ENNReal.ofReal ((K : ℝ) ^ ε) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        calc φ s * ENNReal.ofReal (s ^ ε)
          _ ≤ 1 * ENNReal.ofReal ((K : ℝ) ^ ε) :=
              mul_le_mul' (hφ_le1 s) (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (hv₀_real_pos.le.trans hs.1.le) hs.2.le hε))
          _ = ENNReal.ofReal ((K : ℝ) ^ ε) := one_mul _
      refine (hle.trans_lt ?_).ne
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have htail_bd : ∀ t ∈ Ioo v₀.toReal (K : ℝ),
        ∫⁻ s in Ioo t (K : ℝ), φ s ≤
          ENNReal.ofReal (2 ^ Fintype.card ι * δ) * (ENNReal.ofReal t * φ t) := fun t ht ↦ by
      have ht_pos : 0 < t := hv₀_real_pos.trans ht.1
      have ht_avg : ⨍⁻ y in Q₀, v y ∂volume ≤ ENNReal.ofReal t := by
        rw [setLAverage_eq, volume_dyadicCube_zero, div_one]
        change v₀ ≤ ENNReal.ofReal t
        rw [← ENNReal.ofReal_toReal hv₀_top.ne]
        exact ENNReal.ofReal_le_ofReal ht.1.le
      have hlow := local_level_lintegral_lower (v := v) (k := K) ht_pos.le ht.2
      have hflat := local_cz_flat_parent hv_fw.1 hv₀_top.ne
        (ENNReal.ofReal_pos.mpr ht_pos).ne' ht_avg
      rw [hA_eq, hδ_eq] at hflat
      have hflat' :
          ∫⁻ y in {y ∈ Q₀ | ENNReal.ofReal t < M y}, M y ∂volume ≤
            ENNReal.ofReal t * φ t +
              ENNReal.ofReal (2 ^ Fintype.card ι * δ) * (ENNReal.ofReal t * φ t) := by
        refine hflat.trans_eq ?_
        rw [ENNReal.ofReal_mul (pow_nonneg two_pos.le _), ENNReal.ofReal_pow two_pos.le,
          ENNReal.ofReal_ofNat]
        dsimp [φ]; ring
      have hfin_t : ENNReal.ofReal t * φ t ≠ ∞ :=
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((hφ_le1 t).trans_lt ENNReal.one_lt_top)).ne
      exact (ENNReal.add_le_add_iff_left hfin_t).mp (hlow.trans hflat')
    have hJ_le_self : J ≤ ENNReal.ofReal δ * v₀ ^ (1 + ε) + (2 : ℝ≥0∞)⁻¹ * J := by
      have hton := local_tonelli_tail hφ_meas v₀.toReal K ε hv₀_real_pos.le hε_pos
      have htail1 : ENNReal.ofReal (v₀.toReal ^ ε) * ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s ≤
          ENNReal.ofReal δ * v₀ ^ (1 + ε) := by
        have ht := local_tail_lintegral_le hv_fw.1 hv₀_top.ne hk
        rw [hA_eq, hδ_eq] at ht
        calc ENNReal.ofReal (v₀.toReal ^ ε) * ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s
          _ ≤ ENNReal.ofReal (v₀.toReal ^ ε) * (ENNReal.ofReal δ * v₀) := mul_le_mul_right ht _
          _ = ENNReal.ofReal δ * (v₀ * ENNReal.ofReal (v₀.toReal ^ ε)) := by ring
          _ = ENNReal.ofReal δ * v₀ ^ (1 + ε) := by
              rw [← ENNReal.ofReal_rpow_of_pos hv₀_real_pos, ENNReal.ofReal_toReal hv₀_top.ne,
                add_comm (1 : ℝ) ε, ENNReal.rpow_add_of_nonneg _ _ hε zero_le_one,
                ENNReal.rpow_one, mul_comm (v₀ ^ ε) v₀]
      have htail2 : ENNReal.ofReal ε *
            ∫⁻ t in Ioo v₀.toReal (K : ℝ),
              ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s ≤
          (2 : ℝ≥0∞)⁻¹ * J := by
        have hstep : ENNReal.ofReal ε *
              ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s ≤
            ENNReal.ofReal (ε * (2 ^ Fintype.card ι * δ)) * J := by
          calc ENNReal.ofReal ε *
                ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                  ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s
            _ = ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                  ENNReal.ofReal ε * (ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s) :=
                (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
            _ ≤ ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                  ENNReal.ofReal ε * (ENNReal.ofReal (2 ^ Fintype.card ι * δ) *
                    (φ t * ENNReal.ofReal (t ^ ε))) := by
                refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
                have ht_pos : 0 < t := hv₀_real_pos.trans ht.1
                refine mul_le_mul_right ?_ _
                calc ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s
                  _ ≤ ENNReal.ofReal (t ^ (ε - 1)) *
                        (ENNReal.ofReal (2 ^ Fintype.card ι * δ) * (ENNReal.ofReal t * φ t)) :=
                      mul_le_mul_right (htail_bd t ht) _
                  _ = ENNReal.ofReal (2 ^ Fintype.card ι * δ) *
                        (φ t * (ENNReal.ofReal (t ^ (ε - 1)) * ENNReal.ofReal t)) := by ring
                  _ = ENNReal.ofReal (2 ^ Fintype.card ι * δ) * (φ t * ENNReal.ofReal (t ^ ε)) := by
                      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
                        ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
            _ = ENNReal.ofReal (ε * (2 ^ Fintype.card ι * δ)) * J := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                  ← ENNReal.ofReal_mul hε]
        have hhalf : ε * (2 ^ Fintype.card ι * δ) ≤ 1 / 2 := by
          have : 2 * (ε * (2 ^ Fintype.card ι * δ)) =
              ε * (2 ^ (Fintype.card ι + 1) * δ) := by rw [pow_succ]; ring
          linarith
        refine hstep.trans (mul_le_mul_left ((ENNReal.ofReal_le_ofReal hhalf).trans_eq ?_) J)
        rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      calc J = (ENNReal.ofReal (v₀.toReal ^ ε) * ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s) +
            ENNReal.ofReal ε * ∫⁻ t in Ioo v₀.toReal (K : ℝ),
              ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s := hton.symm
        _ ≤ ENNReal.ofReal δ * v₀ ^ (1 + ε) + (2 : ℝ≥0∞)⁻¹ * J := add_le_add htail1 htail2
    have hJ_bound : J ≤ 2 * ENNReal.ofReal δ * v₀ ^ (1 + ε) := by
      have hhalf_J : (2 : ℝ≥0∞)⁻¹ * J + (2 : ℝ≥0∞)⁻¹ * J = J := by
        rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
      have hle : (2 : ℝ≥0∞)⁻¹ * J + (2 : ℝ≥0∞)⁻¹ * J ≤
          ENNReal.ofReal δ * v₀ ^ (1 + ε) + (2 : ℝ≥0∞)⁻¹ * J := hhalf_J.symm ▸ hJ_le_self
      have hfin_half : (2 : ℝ≥0∞)⁻¹ * J ≠ ∞ :=
        (ENNReal.mul_lt_top (by norm_num) hJ_fin.lt_top).ne
      have h1 := (ENNReal.add_le_add_iff_right hfin_half).mp hle
      calc J = 2 * ((2 : ℝ≥0∞)⁻¹ * J) := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        _ ≤ 2 * (ENNReal.ofReal δ * v₀ ^ (1 + ε)) := mul_le_mul_right h1 _
        _ = 2 * ENNReal.ofReal δ * v₀ ^ (1 + ε) := by ring
    have hmin_eq := Measure.lintegral_min_rpow_eq (volume.restrict Q₀)
      (TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v)).aemeasurable K
      (by linarith : 0 < 1 + ε)
    simp only [add_sub_cancel_left] at hmin_eq
    have hφ_eq : ∀ s : ℝ, (volume.restrict Q₀) {y | ENNReal.ofReal s < M y} = φ s := fun s ↦ by
      rw [Measure.restrict_apply (measurableSet_lt measurable_const
        (TauCeti.measurable_dyadicMaximalFunction _)), inter_comm]; rfl
    have hsplit : Ioo (0 : ℝ) (K : ℝ) = Ioo 0 v₀.toReal ∪ Ico v₀.toReal K := by
      ext s; simp only [mem_Ioo, mem_union, mem_Ico]
      exact ⟨fun ⟨h0, hsk⟩ ↦ (lt_or_ge s v₀.toReal).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hsk⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans_le hk⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨hv₀_real_pos.trans_le h1, h2⟩)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) v₀.toReal) (Ico v₀.toReal K) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    have hlow_int :
        ENNReal.ofReal (1 + ε) *
            ∫⁻ s in Ioo 0 v₀.toReal, φ s * ENNReal.ofReal (s ^ ε) =
          v₀ ^ (1 + ε) := by
      have hconst : ∀ s ∈ Ioo (0 : ℝ) v₀.toReal, φ s * ENNReal.ofReal (s ^ ε) =
          ENNReal.ofReal (s ^ ε) := fun s hs ↦ by
        dsimp [φ]
        rw [show {y ∈ Q₀ | ENNReal.ofReal s < M y} = Q₀ from
          Set.ext fun y ↦ ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ((ENNReal.ofReal_lt_iff_lt_toReal hs.1.le
            hv₀_top.ne).mpr hs.2).trans_le (hM_ge y hy)⟩⟩, volume_dyadicCube_zero, one_mul]
      rw [setLIntegral_congr_fun measurableSet_Ioo hconst,
        TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < ε) hv₀_real_pos.le,
        ← ENNReal.ofReal_mul (by positivity), add_comm ε 1,
        mul_div_cancel₀ _ (by linarith : (1 + ε) ≠ 0),
        ← ENNReal.ofReal_rpow_of_pos hv₀_real_pos, ENNReal.ofReal_toReal hv₀_top.ne]
    have hconst_le : 1 + 2 * (1 + ε) * δ ≤ 2 * (1 + δ) := by
      have hn : (4 : ℝ) ≤ 2 ^ (Fintype.card ι + 1) := by
        have hcard : 2 ≤ Fintype.card ι + 1 := Nat.succ_le_succ Fintype.card_pos
        calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
          _ ≤ (2 : ℝ) ^ (Fintype.card ι + 1) :=
              pow_le_pow_right₀ (by norm_num) hcard
      have h4δε : 4 * (ε * δ) ≤ 1 := by
        calc 4 * (ε * δ) = ε * (4 * δ) := by ring
          _ ≤ ε * (2 ^ (Fintype.card ι + 1) * δ) := by gcongr
          _ ≤ 1 := hε_le
      linarith
    calc ∫⁻ y in Q₀, min (M y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume
      _ = ENNReal.ofReal (1 + ε) * ∫⁻ s in Ioo 0 (K : ℝ), φ s * ENNReal.ofReal (s ^ ε) := by
          rw [hmin_eq]; congr 1
          exact setLIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by rw [hφ_eq s]
      _ = (ENNReal.ofReal (1 + ε) * ∫⁻ s in Ioo 0 v₀.toReal, φ s * ENNReal.ofReal (s ^ ε)) +
            ENNReal.ofReal (1 + ε) * J := by
          rw [hsplit, lintegral_union measurableSet_Ico hdisj,
            ← setLIntegral_congr Ioo_ae_eq_Ico, mul_add]
      _ ≤ v₀ ^ (1 + ε) + ENNReal.ofReal (1 + ε) * (2 * ENNReal.ofReal δ * v₀ ^ (1 + ε)) := by
          rw [hlow_int]
          exact add_le_add_right (mul_le_mul_right hJ_bound _) _
      _ = (1 + ENNReal.ofReal (2 * (1 + ε) * δ)) * v₀ ^ (1 + ε) := by
          rw [add_mul, one_mul]; congr 1
          rw [← ENNReal.ofReal_ofNat (n := 2), ENNReal.ofReal_mul (by linarith),
            ENNReal.ofReal_mul (by linarith)]; ring
      _ ≤ ENNReal.ofReal (2 * (1 + δ)) * v₀ ^ (1 + ε) := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
          exact ENNReal.ofReal_le_ofReal hconst_le
      _ = 2 * A * v₀ ^ (1 + ε) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_add zero_le_one hδ_nonneg, ENNReal.ofReal_one, ← hδ_eq,
            add_tsub_cancel_of_le h1_le_A]
  have htend := Measure.tendsto_lintegral_mul_min_rpow (volume.restrict Q₀)
    (TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v)) le_rfl (by linarith : 0 < 1 + ε)
  simp only [ENNReal.rpow_zero, one_mul, zero_add] at htend
  have hM_rpow : ∫⁻ y in Q₀, M y ^ (1 + ε) ∂volume ≤ 2 * A * v₀ ^ (1 + ε) := by
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    by_cases hk : v₀.toReal ≤ ((k : ℝ≥0) : ℝ)
    · exact hcap (k : ℝ≥0) hk
    · have hk' : ((k : ℝ≥0) : ℝ) ≤ v₀.toReal := (not_le.mp hk).le
      have hle_v₀ : ((k : ℝ≥0) : ℝ≥0∞) ≤ v₀ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hv₀_top.ne]
        exact ENNReal.ofReal_le_ofReal hk'
      calc ∫⁻ y in Q₀, min (M y) ((k : ℝ≥0) : ℝ≥0∞) ^ (1 + ε) ∂volume
        _ ≤ ∫⁻ _ in Q₀, v₀ ^ (1 + ε) ∂volume :=
            setLIntegral_mono' hQ₀ fun _ _ ↦ ENNReal.rpow_le_rpow
              ((min_le_right _ _).trans hle_v₀) (by positivity)
        _ = v₀ ^ (1 + ε) := by rw [setLIntegral_const, volume_dyadicCube_zero, mul_one]
        _ ≤ 2 * A * v₀ ^ (1 + ε) :=
            le_mul_of_one_le_left' (one_le_mul_of_one_le_of_one_le one_le_two h1_le_A)
  have hdiff := ae_le_dyadicMaximalFunction_indicator hv_fw.1 hv₀_top.ne
  have hv_rpow : ∫⁻ y in Q₀, v y ^ (1 + ε) ∂volume ≤ ∫⁻ y in Q₀, M y ^ (1 + ε) ∂volume :=
    lintegral_mono_ae (hdiff.mono fun y hy ↦ ENNReal.rpow_le_rpow hy (by positivity))
  have havg_rpow : ⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume =
      ∫⁻ y in Q₀, v y ^ (1 + ε) ∂volume :=
    setLAverage_ball_eq_dyadicCube_zero c hr (fun y ↦ w y ^ (1 + ε))
  rw [havg_rpow, ← hv₀_eq]
  exact hv_rpow.trans hM_rpow

/-- **Hytönen–Pérez–Rela flat reverse Hölder inequality**:
for `w ∈ A_∞` on `(ι → ℝ)` and `0 ≤ ε` with `ε * (2^(n+1) * [w]_{A_∞} - 1) ≤ 1`,
`⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume ≤ 2 * (⨍⁻ y in ball c r, w y ∂volume) ^ (1 + ε)`. -/
theorem setLAverage_ball_rpow_le_hpr {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) (c : ι → ℝ) {r : ℝ} (hr : 0 < r) {ε : ℝ}
    (hε : 0 ≤ ε)
    (hε_le : ε * (2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal - 1) ≤ 1) :
    ⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume ≤
      2 * (⨍⁻ y in ball c r, w y ∂volume) ^ (1 + ε) := by
  rcases eq_or_lt_of_le hε with rfl | hε_pos
  · simp_rw [add_zero, ENNReal.rpow_one]
    exact le_mul_of_one_le_left' one_le_two
  rcases isEmpty_or_nonempty ι with hE | hNE
  · have huniv : ball c r = univ := eq_univ_of_forall fun y ↦ by
      rw [Subsingleton.elim y c]; exact mem_ball_self hr
    have hconst : ∀ y, w y = w c := fun y ↦ by rw [Subsingleton.elim y c]
    have havg : ∀ (f : (ι → ℝ) → ℝ≥0∞), (∀ y, f y = f c) →
        ⨍⁻ y in ball c r, f y ∂volume = f c := fun f hf ↦ by
      rw [huniv, setLAverage_eq, Measure.restrict_univ,
        show (fun y ↦ f y) = fun _ ↦ f c from funext hf, lintegral_const]
      simp [volume_pi]
    rw [havg _ hconst, havg (fun y ↦ w y ^ (1 + ε)) (fun y ↦ by rw [hconst y])]
    exact le_mul_of_one_le_left' one_le_two
  have hwB_pos : 0 < (volume.withDensity w) (ball c r) :=
    hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr)
  have hwB_top : (volume.withDensity w) (ball c r) < ∞ := hw.withDensity_ball_lt_top hr
  set e := fwCubeEquiv c hr
  let Q₀ := TauCeti.dyadicCube 0 (0 : ι → ℤ)
  let v : (ι → ℝ) → ℝ≥0∞ := w ∘ e
  have hv_fw : IsFujiiWilsonWeight volume v := isFujiiWilsonWeight_comp_fwCubeEquiv c hr hw
  have hA_eq : fujiiWilsonConst volume v = fujiiWilsonConst volume w :=
    fujiiWilsonConst_comp_fwCubeEquiv c hr w
  let v₀ : ℝ≥0∞ := ∫⁻ y in Q₀, v y ∂volume
  have hv₀_eq : v₀ = ⨍⁻ y in ball c r, w y ∂volume :=
    (setLAverage_ball_eq_dyadicCube_zero c hr w).symm
  have hv₀_pos : 0 < v₀ := by
    rw [hv₀_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_pos hwB_pos.ne' measure_ball_lt_top.ne
  have hv₀_top : v₀ < ∞ := by
    rw [hv₀_eq, setLAverage_eq, ← withDensity_apply _ measurableSet_ball]
    exact ENNReal.div_lt_top hwB_top.ne (Metric.measure_ball_pos volume c hr).ne'
  have hv₀_real_pos : 0 < v₀.toReal := ENNReal.toReal_pos hv₀_pos.ne' hv₀_top.ne
  let M := TauCeti.dyadicMaximalFunction (Q₀.indicator v)
  have hQ₀ := TauCeti.measurableSet_dyadicCube 0 (0 : ι → ℤ)
  let φ : ℝ → ℝ≥0∞ := fun s ↦ volume {y ∈ Q₀ | ENNReal.ofReal s < M y}
  have hφ_meas : Measurable φ :=
    Antitone.measurable fun _ _ h ↦ measure_mono fun _ hy ↦
      ⟨hy.1, (ENNReal.ofReal_le_ofReal h).trans_lt hy.2⟩
  have hφ_le1 : ∀ s, φ s ≤ 1 := fun s ↦
    (measure_mono fun _ h ↦ And.left h).trans_eq volume_dyadicCube_zero
  let A : ℝ≥0∞ := fujiiWilsonConst volume w
  have hA_fin : A ≠ ∞ := hw.2.2.ne
  have h1_le_A : 1 ≤ A := one_le_fujiiWilsonConst hr measure_ball_lt_top hwB_pos
  have hM_ge : ∀ y ∈ Q₀, v₀ ≤ M y := fun _ hy ↦
    dyadicCube_zero_lintegral_le_dyadicMaximalFunction v hy
  have hcap : ∀ K : ℝ≥0, v₀.toReal ≤ (K : ℝ) →
      ∫⁻ y in Q₀, min (v y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume ≤ 2 * v₀ ^ (1 + ε) := fun K hk ↦ by
    let J : ℝ≥0∞ := ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s * ENNReal.ofReal (s ^ ε)
    have hJ_fin : J ≠ ∞ := by
      have hle : J ≤ ∫⁻ _ in Ioo v₀.toReal (K : ℝ), ENNReal.ofReal ((K : ℝ) ^ ε) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
        calc φ s * ENNReal.ofReal (s ^ ε)
          _ ≤ 1 * ENNReal.ofReal ((K : ℝ) ^ ε) :=
              mul_le_mul' (hφ_le1 s) (ENNReal.ofReal_le_ofReal
                (Real.rpow_le_rpow (hv₀_real_pos.le.trans hs.1.le) hs.2.le hε))
          _ = ENNReal.ofReal ((K : ℝ) ^ ε) := one_mul _
      refine (hle.trans_lt ?_).ne
      rw [setLIntegral_const, Real.volume_Ioo]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hA1R : 1 ≤ A.toReal := by
      have h := ENNReal.toReal_mono hA_fin h1_le_A; simpa using h
    have hn1 : (2 : ℝ) ≤ 2 ^ Fintype.card ι := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (2 : ℝ) ^ Fintype.card ι := pow_le_pow_right₀ (by norm_num) Fintype.card_pos
    let B : ℝ := (2 : ℝ) ^ Fintype.card ι * A.toReal
    have hB2 : 2 ≤ B := by nlinarith
    have hB_eq : (2 : ℝ≥0∞) ^ Fintype.card ι * A = 1 + ENNReal.ofReal (B - 1) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by linarith),
        add_sub_cancel, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow two_pos.le,
        ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hA_fin]
    have htail_bd : ∀ t ∈ Ioo v₀.toReal (K : ℝ),
        ∫⁻ s in Ioo t (K : ℝ), φ s ≤
          ENNReal.ofReal (B - 1) * (ENNReal.ofReal t * φ t) := fun t ht ↦ by
      have ht_pos : 0 < t := hv₀_real_pos.trans ht.1
      have ht_avg : ⨍⁻ y in Q₀, v y ∂volume ≤ ENNReal.ofReal t := by
        rw [setLAverage_eq, volume_dyadicCube_zero, div_one]
        change v₀ ≤ ENNReal.ofReal t
        rw [← ENNReal.ofReal_toReal hv₀_top.ne]
        exact ENNReal.ofReal_le_ofReal ht.1.le
      have hlow := local_level_lintegral_lower (v := v) (k := K) ht_pos.le ht.2
      have hmax := local_cz_max_le_fw hv_fw.1 hv₀_top.ne (ENNReal.ofReal_pos.mpr ht_pos).ne' ht_avg
      have hcz := local_cz_reverse_weak hv₀_top.ne (ENNReal.ofReal_pos.mpr ht_pos).ne' ht_avg
      rw [hA_eq] at hmax
      have hsum_le : ENNReal.ofReal t * φ t + ∫⁻ s in Ioo t (K : ℝ), φ s ≤
          ENNReal.ofReal t * φ t + ENNReal.ofReal (B - 1) * (ENNReal.ofReal t * φ t) := by
        calc ENNReal.ofReal t * φ t + ∫⁻ s in Ioo t (K : ℝ), φ s
          _ ≤ A * (2 ^ Fintype.card ι * ENNReal.ofReal t * φ t) :=
              hlow.trans (hmax.trans (mul_le_mul_right hcz _))
          _ = (2 ^ Fintype.card ι * A) * (ENNReal.ofReal t * φ t) := by ring
          _ = ENNReal.ofReal t * φ t + ENNReal.ofReal (B - 1) * (ENNReal.ofReal t * φ t) := by
              rw [hB_eq, add_mul, one_mul]
      have hfin_lhs : ENNReal.ofReal t * φ t ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top ((hφ_le1 t).trans_lt ENNReal.one_lt_top).ne
      exact (ENNReal.add_le_add_iff_left hfin_lhs).mp hsum_le
    have hεB_lt1 : ε * (B - 1) < 1 := by
      have h2B : (2 : ℝ) ^ (Fintype.card ι + 1) * A.toReal - 1 = 2 * B - 1 := by
        dsimp [B]; rw [pow_succ]; ring
      rw [h2B] at hε_le
      nlinarith
    have hJ_le_self : ENNReal.ofReal (1 - ε * (B - 1)) * J ≤ A * v₀ ^ (1 + ε) := by
      have hton := local_tonelli_tail hφ_meas v₀.toReal K ε hv₀_real_pos.le hε_pos
      have htail1 : ENNReal.ofReal (v₀.toReal ^ ε) * ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s ≤
          A * v₀ ^ (1 + ε) := by
        have ht := (local_tail_lintegral_le hv_fw.1 hv₀_top.ne hk).trans
          (mul_le_mul_left (tsub_le_self : fujiiWilsonConst volume v - 1 ≤ _) _)
        rw [hA_eq] at ht
        calc ENNReal.ofReal (v₀.toReal ^ ε) * ∫⁻ s in Ioo v₀.toReal (K : ℝ), φ s
          _ ≤ ENNReal.ofReal (v₀.toReal ^ ε) * (A * v₀) := mul_le_mul_right ht _
          _ = A * (v₀ * ENNReal.ofReal (v₀.toReal ^ ε)) := by ring
          _ = A * v₀ ^ (1 + ε) := by
              rw [← ENNReal.ofReal_rpow_of_pos hv₀_real_pos, ENNReal.ofReal_toReal hv₀_top.ne,
                add_comm (1 : ℝ) ε, ENNReal.rpow_add_of_nonneg _ _ hε zero_le_one,
                ENNReal.rpow_one, mul_comm (v₀ ^ ε) v₀]
      have htail2 : ENNReal.ofReal ε *
            ∫⁻ t in Ioo v₀.toReal (K : ℝ),
              ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s ≤
          ENNReal.ofReal (ε * (B - 1)) * J := by
        calc ENNReal.ofReal ε *
              ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s
          _ = ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                ENNReal.ofReal ε * (ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s) :=
              (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
          _ ≤ ∫⁻ t in Ioo v₀.toReal (K : ℝ),
                ENNReal.ofReal ε *
                  (ENNReal.ofReal (B - 1) * (φ t * ENNReal.ofReal (t ^ ε))) := by
              refine setLIntegral_mono' measurableSet_Ioo fun t ht ↦ ?_
              have ht_pos : 0 < t := hv₀_real_pos.trans ht.1
              refine mul_le_mul_right ?_ _
              calc ENNReal.ofReal (t ^ (ε - 1)) * ∫⁻ s in Ioo t (K : ℝ), φ s
                _ ≤ ENNReal.ofReal (t ^ (ε - 1)) *
                      (ENNReal.ofReal (B - 1) * (ENNReal.ofReal t * φ t)) :=
                    mul_le_mul_right (htail_bd t ht) _
                _ = ENNReal.ofReal (B - 1) *
                      (φ t * (ENNReal.ofReal (t ^ (ε - 1)) * ENNReal.ofReal t)) := by ring
                _ = ENNReal.ofReal (B - 1) * (φ t * ENNReal.ofReal (t ^ ε)) := by
                    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg ht_pos.le _),
                      ← Real.rpow_add_one ht_pos.ne', sub_add_cancel]
          _ = ENNReal.ofReal (ε * (B - 1)) * J := by
              rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
                ← ENNReal.ofReal_mul hε]
      have hJ_sum :
          ENNReal.ofReal (1 - ε * (B - 1)) * J + ENNReal.ofReal (ε * (B - 1)) * J = J := by
        rw [← add_mul,
          ← ENNReal.ofReal_add (sub_nonneg.mpr hεB_lt1.le) (mul_nonneg hε (by linarith)),
          sub_add_cancel, ENNReal.ofReal_one, one_mul]
      have hJ_le : ENNReal.ofReal (1 - ε * (B - 1)) * J + ENNReal.ofReal (ε * (B - 1)) * J ≤
          A * v₀ ^ (1 + ε) + ENNReal.ofReal (ε * (B - 1)) * J := by
        rw [hJ_sum]; exact hton.symm.trans_le (add_le_add htail1 htail2)
      have hfin_right : ENNReal.ofReal (ε * (B - 1)) * J ≠ ∞ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJ_fin
      exact (ENNReal.add_le_add_iff_right hfin_right).mp hJ_le
    let μv : Measure (ι → ℝ) := (volume.restrict Q₀).withDensity v
    have hdiff := ae_le_dyadicMaximalFunction_indicator hv_fw.1 hv₀_top.ne
    have hv_le_M_min : ∫⁻ y in Q₀, min (v y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume ≤
        ∫⁻ y in Q₀, min (M y) (K : ℝ≥0∞) ^ ε ∂μv := by
      have hμv_eq : μv.restrict Q₀ = μv := by
        dsimp [μv]; rw [restrict_withDensity hQ₀, Measure.restrict_restrict hQ₀, inter_self]
      change ∫⁻ y in Q₀, min (v y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume ≤
        ∫⁻ y, min (M y) (K : ℝ≥0∞) ^ ε ∂(μv.restrict Q₀)
      rw [hμv_eq]
      dsimp [μv]
      rw [lintegral_withDensity_eq_lintegral_mul_non_measurable₀ (volume.restrict Q₀)
          hv_fw.1.restrict (ae_restrict_of_ae (hv_fw.2.1.mono fun _ h ↦ h.2))]
      refine lintegral_mono_ae (hdiff.mono fun y hy ↦ ?_)
      dsimp only [Pi.mul_apply]
      have hpow : min (v y) (K : ℝ≥0∞) ^ (1 + ε) =
          min (v y) (K : ℝ≥0∞) * min (v y) (K : ℝ≥0∞) ^ ε := by
        rw [add_comm (1 : ℝ) ε, ENNReal.rpow_add_of_nonneg _ _ hε zero_le_one,
          ENNReal.rpow_one, mul_comm]
      rw [hpow]
      exact mul_le_mul' (min_le_left _ _) (ENNReal.rpow_le_rpow (min_le_min_right _ hy) hε)
    have hmin_μv := Measure.lintegral_min_rpow_eq μv
      (TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v)).aemeasurable K hε_pos
    have hsplit : Ioo (0 : ℝ) (K : ℝ) = Ioo 0 v₀.toReal ∪ Ico v₀.toReal K := by
      ext s; simp only [mem_Ioo, mem_union, mem_Ico]
      exact ⟨fun ⟨h0, hsk⟩ ↦ (lt_or_ge s v₀.toReal).imp (fun h ↦ ⟨h0, h⟩) (fun h ↦ ⟨h, hsk⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨h0, h1.trans_le hk⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨hv₀_real_pos.trans_le h1, h2⟩)⟩
    have hdisj : Disjoint (Ioo (0 : ℝ) v₀.toReal) (Ico v₀.toReal K) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
    have hμv_eq : ∀ s : ℝ, μv {y | ENNReal.ofReal s < M y} =
        ∫⁻ y in {y ∈ Q₀ | ENNReal.ofReal s < M y}, v y ∂volume := fun s ↦ by
      have hm := measurableSet_lt (measurable_const : Measurable fun _ : ι → ℝ ↦ ENNReal.ofReal s)
        (TauCeti.measurable_dyadicMaximalFunction (Q₀.indicator v))
      dsimp [μv]
      rw [withDensity_apply _ hm, Measure.restrict_restrict hm, Set.inter_comm]
      rfl
    have hlow_μv :
        ENNReal.ofReal ε * ∫⁻ s in Ioo 0 v₀.toReal,
            μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1)) =
          v₀ ^ (1 + ε) := by
      have hconst : ∀ s ∈ Ioo (0 : ℝ) v₀.toReal,
          μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1)) =
            v₀ * ENNReal.ofReal (s ^ (ε - 1)) := fun s hs ↦ by
        rw [hμv_eq, show {y ∈ Q₀ | ENNReal.ofReal s < M y} = Q₀ from
          Set.ext fun y ↦ ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, ((ENNReal.ofReal_lt_iff_lt_toReal hs.1.le
            hv₀_top.ne).mpr hs.2).trans_le (hM_ge y hy)⟩⟩]
      rw [setLIntegral_congr_fun measurableSet_Ioo hconst, lintegral_const_mul' _ _ hv₀_top.ne,
        TauCeti.lintegral_ofReal_rpow_Ioo (by linarith : (-1 : ℝ) < ε - 1) hv₀_real_pos.le,
        sub_add_cancel, ← mul_assoc, mul_comm (ENNReal.ofReal ε) v₀, mul_assoc,
        ← ENNReal.ofReal_mul hε, mul_div_cancel₀ _ hε_pos.ne',
        ← ENNReal.ofReal_rpow_of_pos hv₀_real_pos, ENNReal.ofReal_toReal hv₀_top.ne,
        add_comm (1 : ℝ) ε, ENNReal.rpow_add_of_nonneg _ _ hε zero_le_one,
        ENNReal.rpow_one, mul_comm (v₀ ^ ε) v₀]
    have hhi_μv :
        ENNReal.ofReal ε * ∫⁻ s in Ioo v₀.toReal (K : ℝ),
            μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1)) ≤
          ENNReal.ofReal (2 ^ Fintype.card ι * ε) * J := by
      rw [ENNReal.ofReal_mul (pow_nonneg two_pos.le _), mul_assoc,
        mul_left_comm (ENNReal.ofReal (2 ^ Fintype.card ι)) (ENNReal.ofReal ε) J]
      refine mul_le_mul_right ?_ _
      rw [← lintegral_const_mul' _ _ (ENNReal.ofReal_ne_top :
        ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) ≠ ∞)]
      refine setLIntegral_mono' measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < s := hv₀_real_pos.trans hs.1
      have hs_avg : ⨍⁻ y in Q₀, v y ∂volume ≤ ENNReal.ofReal s := by
        rw [setLAverage_eq, volume_dyadicCube_zero, div_one]
        change v₀ ≤ ENNReal.ofReal s
        rw [← ENNReal.ofReal_toReal hv₀_top.ne]
        exact ENNReal.ofReal_le_ofReal hs.1.le
      have hcz := local_cz_reverse_weak hv₀_top.ne (ENNReal.ofReal_pos.mpr hs_pos).ne' hs_avg
      calc μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1))
        _ ≤ (2 ^ Fintype.card ι * ENNReal.ofReal s * φ s) * ENNReal.ofReal (s ^ (ε - 1)) :=
            mul_le_mul_left (by rw [hμv_eq]; exact hcz) _
        _ = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) *
              (φ s * (ENNReal.ofReal s * ENNReal.ofReal (s ^ (ε - 1)))) := by
            rw [ENNReal.ofReal_pow two_pos.le, ENNReal.ofReal_ofNat]; ring
        _ = ENNReal.ofReal ((2 : ℝ) ^ Fintype.card ι) * (φ s * ENNReal.ofReal (s ^ ε)) := by
            rw [← ENNReal.ofReal_mul hs_pos.le, mul_comm s _,
              ← Real.rpow_add_one hs_pos.ne', sub_add_cancel]
    have hhi_le_v₀ : ENNReal.ofReal (2 ^ Fintype.card ι * ε) * J ≤ v₀ ^ (1 + ε) := by
      have hden_pos : 0 < 1 - ε * (B - 1) := sub_pos.mpr hεB_lt1
      have hfac_nn : 0 ≤ (2 : ℝ) ^ Fintype.card ι * ε / (1 - ε * (B - 1)) := by positivity
      have hmul := mul_le_mul_right hJ_le_self
        (ENNReal.ofReal ((2 ^ Fintype.card ι * ε) / (1 - ε * (B - 1))))
      have hlhs : ENNReal.ofReal ((2 ^ Fintype.card ι * ε) / (1 - ε * (B - 1))) *
            (ENNReal.ofReal (1 - ε * (B - 1)) * J) =
          ENNReal.ofReal (2 ^ Fintype.card ι * ε) * J := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_nn, div_mul_cancel₀ _ hden_pos.ne']
      have hratio : (2 : ℝ) ^ Fintype.card ι * ε / (1 - ε * (B - 1)) * A.toReal ≤ 1 := by
        have h2B : (2 : ℝ) ^ (Fintype.card ι + 1) * A.toReal - 1 = 2 * B - 1 := by
          dsimp [B]; rw [pow_succ]; ring
        have hB_eq' : (2 : ℝ) ^ Fintype.card ι * ε * A.toReal = B * ε := by dsimp [B]; ring
        rw [h2B] at hε_le
        rw [div_mul_eq_mul_div, div_le_one hden_pos, hB_eq']
        linarith
      have hrhs : ENNReal.ofReal ((2 ^ Fintype.card ι * ε) / (1 - ε * (B - 1))) *
            (A * v₀ ^ (1 + ε)) ≤
          v₀ ^ (1 + ε) := by
        calc ENNReal.ofReal ((2 ^ Fintype.card ι * ε) / (1 - ε * (B - 1))) * (A * v₀ ^ (1 + ε))
          _ = ENNReal.ofReal (((2 ^ Fintype.card ι * ε) / (1 - ε * (B - 1))) * A.toReal) *
                v₀ ^ (1 + ε) := by
              nth_rw 1 [← ENNReal.ofReal_toReal hA_fin]
              rw [← mul_assoc, ← ENNReal.ofReal_mul hfac_nn]
          _ ≤ 1 * v₀ ^ (1 + ε) := by
              gcongr; simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hratio
          _ = v₀ ^ (1 + ε) := one_mul _
      exact hlhs ▸ hmul.trans hrhs
    calc ∫⁻ y in Q₀, min (v y) (K : ℝ≥0∞) ^ (1 + ε) ∂volume
      _ ≤ ∫⁻ y in Q₀, min (M y) (K : ℝ≥0∞) ^ ε ∂μv := hv_le_M_min
      _ = ENNReal.ofReal ε * ∫⁻ s in Ioo 0 (K : ℝ),
            μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1)) := by
          have hμv_eq_self : μv.restrict Q₀ = μv := by
            dsimp [μv]; rw [restrict_withDensity hQ₀, Measure.restrict_restrict hQ₀, inter_self]
          change ∫⁻ y, min (M y) (K : ℝ≥0∞) ^ ε ∂(μv.restrict Q₀) = _
          rw [hμv_eq_self]
          exact hmin_μv
      _ = (ENNReal.ofReal ε * ∫⁻ s in Ioo 0 v₀.toReal,
            μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1))) +
          ENNReal.ofReal ε * ∫⁻ s in Ioo v₀.toReal (K : ℝ),
            μv {y | ENNReal.ofReal s < M y} * ENNReal.ofReal (s ^ (ε - 1)) := by
          rw [hsplit, lintegral_union measurableSet_Ico hdisj,
            ← setLIntegral_congr Ioo_ae_eq_Ico, mul_add]
      _ ≤ v₀ ^ (1 + ε) + ENNReal.ofReal (2 ^ Fintype.card ι * ε) * J := by
          rw [hlow_μv]; exact add_le_add_right hhi_μv _
      _ ≤ v₀ ^ (1 + ε) + v₀ ^ (1 + ε) := add_le_add_right hhi_le_v₀ _
      _ = 2 * v₀ ^ (1 + ε) := by ring
  let v₀_meas := hv_fw.1.mk v
  have hv₀_eq_ae : v =ᵐ[volume] v₀_meas := hv_fw.1.ae_eq_mk
  have htend := Measure.tendsto_lintegral_mul_min_rpow (volume.restrict Q₀)
    hv_fw.1.measurable_mk le_rfl (by linarith : 0 < 1 + ε)
  simp only [ENNReal.rpow_zero, one_mul, zero_add] at htend
  have hv_rpow_le : ∫⁻ y in Q₀, v y ^ (1 + ε) ∂volume ≤ 2 * v₀ ^ (1 + ε) := by
    have hcongr₀ : ∫⁻ y in Q₀, v y ^ (1 + ε) ∂volume =
        ∫⁻ y in Q₀, v₀_meas y ^ (1 + ε) ∂volume :=
      lintegral_congr_ae (ae_restrict_of_ae (hv₀_eq_ae.mono fun y hy ↦ by dsimp; rw [hy]))
    rw [hcongr₀]
    refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
    have hcongr : ∫⁻ y in Q₀, min (v₀_meas y) (k : ℝ≥0) ^ (1 + ε) ∂volume =
        ∫⁻ y in Q₀, min (v y) ((k : ℝ≥0) : ℝ≥0∞) ^ (1 + ε) ∂volume :=
      lintegral_congr_ae (ae_restrict_of_ae (hv₀_eq_ae.mono fun y hy ↦ by dsimp; rw [hy]))
    rw [hcongr]
    by_cases hk : v₀.toReal ≤ ((k : ℝ≥0) : ℝ)
    · exact hcap (k : ℝ≥0) hk
    · have hk' : ((k : ℝ≥0) : ℝ) ≤ v₀.toReal := (not_le.mp hk).le
      have hle_v₀ : ((k : ℝ≥0) : ℝ≥0∞) ≤ v₀ := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hv₀_top.ne]
        exact ENNReal.ofReal_le_ofReal hk'
      calc ∫⁻ y in Q₀, min (v y) ((k : ℝ≥0) : ℝ≥0∞) ^ (1 + ε) ∂volume
        _ ≤ ∫⁻ _ in Q₀, v₀ ^ (1 + ε) ∂volume :=
            setLIntegral_mono' hQ₀ fun _ _ ↦ ENNReal.rpow_le_rpow
              ((min_le_right _ _).trans hle_v₀) (by positivity)
        _ = v₀ ^ (1 + ε) := by rw [setLIntegral_const, volume_dyadicCube_zero, mul_one]
        _ ≤ 2 * v₀ ^ (1 + ε) := le_mul_of_one_le_left' one_le_two
  have havg_rpow : ⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume =
      ∫⁻ y in Q₀, v y ^ (1 + ε) ∂volume :=
    setLAverage_ball_eq_dyadicCube_zero c hr (fun y ↦ w y ^ (1 + ε))
  rw [havg_rpow, ← hv₀_eq]
  exact hv_rpow_le

/-- Constant-weight rigidity: `[w]_{A_∞} = 1` on `(ι → ℝ)` with Lebesgue measure if and only if
`w` is constant almost everywhere with a positive finite constant. -/
theorem fujiiWilsonConst_eq_one_iff {w : (ι → ℝ) → ℝ≥0∞} (hw_meas : AEMeasurable w volume)
    (hw_ae : ∀ᵐ x ∂volume, 0 < w x ∧ w x < ∞) :
    fujiiWilsonConst volume w = 1 ↔ ∃ c : ℝ≥0∞, 0 < c ∧ c < ∞ ∧ w =ᵐ[volume] fun _ ↦ c := by
  constructor
  · intro h1
    have hw : IsFujiiWilsonWeight volume w := ⟨hw_meas, hw_ae, h1 ▸ ENNReal.one_lt_top⟩
    let μw := volume.withDensity w
    let m : ℕ → ℝ := fun N ↦ ⨍ z in ball (0 : ι → ℝ) (N + 1 : ℝ), Real.log (w z).toReal ∂μw
    have hball_ae : ∀ N : ℕ,
        ∀ᵐ y ∂volume.restrict (ball (0 : ι → ℝ) (N + 1 : ℝ)), Real.log (w y).toReal = m N := by
      intro N
      have hr : (0 : ℝ) < N + 1 := by positivity
      have hosc := setLAverage_log_sub_setAverage_withDensity_le hw 0 hr
      have hterm1 : fujiiWilsonTerm volume 0 (N + 1 : ℝ) w = 1 := by
        have hle := (fujiiWilsonTerm_le_fujiiWilsonConst volume 0 hr w).trans_eq h1
        have hge := one_le_fujiiWilsonTerm (measure_ball_lt_top (x := (0 : ι → ℝ)))
          (hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 hr))
        exact le_antisymm hle hge
      rw [hterm1, ENNReal.toReal_one, sub_self, mul_zero] at hosc
      have hwB_pos : 0 < μw (ball (0 : ι → ℝ) (N + 1 : ℝ)) :=
        hw.withDensity_ball_pos (Metric.measure_ball_pos volume 0 hr)
      have hwB_top : μw (ball (0 : ι → ℝ) (N + 1 : ℝ)) < ∞ := hw.withDensity_ball_lt_top hr
      have hlog_int : IntegrableOn (fun y ↦ Real.log (w y).toReal)
          (ball (0 : ι → ℝ) (N + 1 : ℝ)) μw := hw.integrableOn_log_withDensity 0 hr
      have habs_int : IntegrableOn (fun y ↦ |Real.log (w y).toReal - m N|)
          (ball (0 : ι → ℝ) (N + 1 : ℝ)) μw :=
        (hlog_int.sub (integrableOn_const hwB_top.ne)).abs
      have hint_zero : ∫ y in ball (0 : ι → ℝ) (N + 1 : ℝ),
          |Real.log (w y).toReal - m N| ∂μw = 0 := by
        have hle0 : ⨍ y in ball (0 : ι → ℝ) (N + 1 : ℝ), |Real.log (w y).toReal - m N| ∂μw = 0 :=
          le_antisymm hosc (average_nonneg fun _ ↦ abs_nonneg _)
        have h := congrArg (μw.real (ball (0 : ι → ℝ) (N + 1 : ℝ)) * ·) hle0
        rwa [setAverage_eq, smul_eq_mul, mul_inv_cancel_left₀ (by
          rw [measureReal_def]; exact (ENNReal.toReal_pos hwB_pos.ne' hwB_top.ne).ne'),
          mul_zero] at h
      have hae_μw : ∀ᵐ y ∂μw.restrict (ball (0 : ι → ℝ) (N + 1 : ℝ)),
          |Real.log (w y).toReal - m N| = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _) habs_int).mp hint_zero
      have h_lint : ∫⁻ y in ball (0 : ι → ℝ) (N + 1 : ℝ),
          w y * ENNReal.ofReal |Real.log (w y).toReal - m N| ∂volume = 0 := by
        have h1 : ∫⁻ y in ball (0 : ι → ℝ) (N + 1 : ℝ),
            ENNReal.ofReal |Real.log (w y).toReal - m N| ∂μw = 0 :=
          lintegral_eq_zero_of_ae_eq_zero (hae_μw.mono fun y hy ↦ by simp [hy])
        dsimp [μw] at h1
        rw [restrict_withDensity measurableSet_ball,
          lintegral_withDensity_eq_lintegral_mul_non_measurable₀
            (volume.restrict (ball (0 : ι → ℝ) (N + 1 : ℝ))) hw.1.restrict
            (ae_restrict_of_ae (hw.2.1.mono fun _ h ↦ h.2))] at h1
        exact h1
      have hmeas_abs : AEMeasurable (fun y ↦ ENNReal.ofReal |Real.log (w y).toReal - m N|)
          (volume.restrict (ball (0 : ι → ℝ) (N + 1 : ℝ))) :=
        ENNReal.continuous_ofReal.measurable.comp_aemeasurable
          (continuous_abs.measurable.comp_aemeasurable
            (hw.1.restrict.ennreal_toReal.log.sub aemeasurable_const))
      have hae_mul : ∀ᵐ y ∂volume.restrict (ball (0 : ι → ℝ) (N + 1 : ℝ)),
          w y * ENNReal.ofReal |Real.log (w y).toReal - m N| = 0 :=
        (lintegral_eq_zero_iff' (hw.1.restrict.mul hmeas_abs)).mp h_lint
      filter_upwards [hae_mul, hw.ae_ball_pos_lt_top 0 (N + 1 : ℝ)] with y hy ⟨hy0, hytop⟩
      rcases mul_eq_zero.mp hy with hyw | hyabs
      · exact False.elim (hy0.ne' hyw)
      · rw [ENNReal.ofReal_eq_zero] at hyabs
        exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hyabs (abs_nonneg _)))
    have hm_const : ∀ N : ℕ, m N = m 0 := fun N ↦ by
      have hsub : ball (0 : ι → ℝ) (((0 : ℕ) : ℝ) + 1) ⊆ ball (0 : ι → ℝ) (N + 1 : ℝ) :=
        Metric.ball_subset_ball (by norm_cast; omega)
      have hae0 := hball_ae 0
      have haeN := ae_restrict_of_ae_restrict_of_subset hsub (hball_ae N)
      have hpos : volume (ball (0 : ι → ℝ) (((0 : ℕ) : ℝ) + 1)) ≠ 0 :=
        (Metric.measure_ball_pos volume (0 : ι → ℝ) (by norm_num)).ne'
      have hne : NeZero (volume.restrict (ball (0 : ι → ℝ) (((0 : ℕ) : ℝ) + 1))) :=
        ⟨fun h ↦ hpos (by rw [← Measure.restrict_apply_univ, h]; rfl)⟩
      obtain ⟨y, hy0, hyN⟩ := (hae0.and haeN).exists
      linarith
    have hae_univ : ∀ᵐ y ∂volume, Real.log (w y).toReal = m 0 := by
      have hball' : ∀ N : ℕ, ∀ᵐ y ∂volume,
          y ∈ ball (0 : ι → ℝ) (N + 1 : ℝ) → Real.log (w y).toReal = m 0 := fun N ↦ by
        rw [← ae_restrict_iff' measurableSet_ball]
        exact (hball_ae N).mono fun y hy ↦ hy.trans (hm_const N)
      filter_upwards [ae_all_iff.mpr hball'] with y hy
      obtain ⟨N, hN⟩ := exists_nat_gt (dist y (0 : ι → ℝ))
      exact hy N (by rw [mem_ball]; linarith)
    refine ⟨ENNReal.ofReal (Real.exp (m 0)), ENNReal.ofReal_pos.mpr (Real.exp_pos _),
      ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards [hw_ae, hae_univ] with y ⟨hy0, hytop⟩ hlog
    rw [← ENNReal.ofReal_toReal hytop.ne, ← Real.exp_log (ENNReal.toReal_pos hy0.ne' hytop.ne),
      hlog]
  · rintro ⟨c, hc0, hctop, heq⟩
    rw [fujiiWilsonConst_congr_ae heq]
    exact fujiiWilsonConst_const_eq_one (fun _ _ _ ↦ measure_ball_lt_top)
      ⟨0, 1, one_pos, Metric.measure_ball_pos volume 0 one_pos⟩ hc0 hctop

private lemma subset_concentration_of_rpow_avg {w : (ι → ℝ) → ℝ≥0∞}
    (hw_meas : AEMeasurable w volume) {c : ι → ℝ} {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    {C : ℝ≥0∞} (hC : 1 ≤ C)
    (hrhi : ⨍⁻ y in ball c r, w y ^ (1 + ε) ∂volume ≤
      C * (⨍⁻ y in ball c r, w y ∂volume) ^ (1 + ε))
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (hEB : E ⊆ ball c r) :
    (volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
      C * (volume E / volume (ball c r)) ^ (ε / (1 + ε)) := by
  let B := ball c r
  let p : ℝ := 1 + ε
  let q : ℝ := (1 + ε) / ε
  have hp1 : 1 < p := by dsimp [p]; linarith
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq_pos : 0 < q := div_pos hp_pos hε
  have hconj : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    dsimp [p, q]
    field_simp
  have hB_pos : volume B ≠ 0 := (Metric.measure_ball_pos volume c hr).ne'
  have hB_top : volume B ≠ ∞ := measure_ball_lt_top.ne
  have hf_meas : AEMeasurable (E.indicator (1 : (ι → ℝ) → ℝ≥0∞)) (volume.restrict B) :=
    (measurable_one.indicator hE).aemeasurable
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict B) hconj.symm
    hf_meas hw_meas.restrict
  have hlhs : (volume.withDensity w) E =
      ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y * w y ∂volume := by
    rw [withDensity_apply _ hE, ← lintegral_indicator hE]
    symm
    calc ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y * w y ∂volume
      _ = ∫⁻ y, B.indicator (fun z ↦ E.indicator (1 : (ι → ℝ) → ℝ≥0∞) z * w z) y ∂volume :=
          (lintegral_indicator measurableSet_ball _).symm
      _ = ∫⁻ y, E.indicator w y ∂volume := by
          refine lintegral_congr fun y ↦ ?_
          by_cases hyE : y ∈ E
          · rw [Set.indicator_of_mem (hEB hyE), Set.indicator_of_mem hyE,
              Set.indicator_of_mem hyE, Pi.one_apply, one_mul]
          · by_cases hyB : y ∈ B
            · rw [Set.indicator_of_mem hyB, Set.indicator_of_notMem hyE,
                Set.indicator_of_notMem hyE, zero_mul]
            · rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyE]
  have hLq : (∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y ^ q ∂volume) ^ (1 / q) =
      volume E ^ (1 / q) := by
    have hpow : ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y ^ q ∂volume = volume E := by
      calc ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y ^ q ∂volume
        _ = ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y ∂volume :=
            setLIntegral_congr_fun measurableSet_ball fun y _ ↦ by
              by_cases hy : y ∈ E
              · simp [Set.indicator_of_mem hy]
              · simp [Set.indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hq_pos]
        _ = (volume.restrict B) E := lintegral_indicator_one hE
        _ = volume (E ∩ B) := Measure.restrict_apply hE
        _ = volume E := by rw [inter_eq_left.mpr hEB]
    rw [hpow]
  have hLp : (∫⁻ y in B, w y ^ p ∂volume) ^ (1 / p) ≤
      volume B ^ (1 / p) * C ^ (1 / p) * ((volume.withDensity w) B / volume B) := by
    have hrhi' : ∫⁻ y in B, w y ^ p ∂volume ≤
        volume B * C * ((volume.withDensity w) B / volume B) ^ p := by
      have havg_w : ⨍⁻ y in B, w y ∂volume = (volume.withDensity w) B / volume B := by
        rw [setLAverage_eq, withDensity_apply _ measurableSet_ball]
      calc ∫⁻ y in B, w y ^ p ∂volume
        _ = volume B * ⨍⁻ y in B, w y ^ p ∂volume := by
            rw [setLAverage_eq, ENNReal.mul_div_cancel hB_pos hB_top]
        _ ≤ volume B * (C * (⨍⁻ y in B, w y ∂volume) ^ p) :=
            mul_le_mul_right hrhi _
        _ = volume B * C * ((volume.withDensity w) B / volume B) ^ p := by
            rw [havg_w, mul_assoc]
    calc (∫⁻ y in B, w y ^ p ∂volume) ^ (1 / p)
      _ ≤ (volume B * C * ((volume.withDensity w) B / volume B) ^ p) ^ (1 / p) :=
          ENNReal.rpow_le_rpow hrhi' (by positivity)
      _ = (volume B * C) ^ (1 / p) * (((volume.withDensity w) B / volume B) ^ p) ^ (1 / p) :=
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity)
      _ = volume B ^ (1 / p) * C ^ (1 / p) * ((volume.withDensity w) B / volume B) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
            ENNReal.rpow_rpow_inv hp_pos.ne']
  have hEB_vol : volume E ^ (1 / q) * volume B ^ (1 / p) =
      (volume E / volume B) ^ (1 / q) * volume B := by
    have hq_inv_pos : 0 ≤ 1 / q := by positivity
    rw [ENNReal.div_rpow_of_nonneg _ _ hq_inv_pos,
      div_eq_mul_inv (volume E ^ (1 / q)) (volume B ^ (1 / q)), mul_assoc]
    congr 1
    have hBq0 : volume B ^ (1 / q) ≠ 0 :=
      (ENNReal.rpow_pos (Metric.measure_ball_pos volume c hr) hB_top).ne'
    have hBq_top : volume B ^ (1 / q) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq_inv_pos hB_top
    calc volume B ^ (1 / p)
      _ = (volume B ^ (1 / q))⁻¹ * (volume B ^ (1 / q) * volume B ^ (1 / p)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hBq0 hBq_top, one_mul]
      _ = (volume B ^ (1 / q))⁻¹ * volume B := by
          rw [← ENNReal.rpow_add _ _ hB_pos hB_top, add_comm (1 / q) (1 / p)]
          simp only [one_div, hconj.inv_add_inv_eq_one, ENNReal.rpow_one]
  have hmain : (volume.withDensity w) E ≤
      C * (volume E / volume B) ^ (ε / (1 + ε)) * (volume.withDensity w) B := by
    have hC_pow : C ^ (1 / p) ≤ C := by
      have hp_le1 : 1 / p ≤ 1 := div_le_one_of_le₀ hp1.le (by positivity)
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le hC hp_le1
    have h1q : 1 / q = ε / (1 + ε) := by dsimp [q]; rw [one_div_div]
    calc (volume.withDensity w) E
      _ = ∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y * w y ∂volume := hlhs
      _ ≤ (∫⁻ y in B, E.indicator (1 : (ι → ℝ) → ℝ≥0∞) y ^ q ∂volume) ^ (1 / q) *
            (∫⁻ y in B, w y ^ p ∂volume) ^ (1 / p) := hholder
      _ ≤ volume E ^ (1 / q) *
            (volume B ^ (1 / p) * C ^ (1 / p) * ((volume.withDensity w) B / volume B)) :=
          by rw [hLq]; exact mul_le_mul_right hLp _
      _ = C ^ (1 / p) * ((volume E ^ (1 / q) * volume B ^ (1 / p)) *
            ((volume.withDensity w) B / volume B)) := by ring
      _ = C ^ (1 / p) * ((volume E / volume B) ^ (1 / q) *
            (volume B * ((volume.withDensity w) B / volume B))) := by
          rw [hEB_vol]; ring
      _ = C ^ (1 / p) * (volume E / volume B) ^ (1 / q) * (volume.withDensity w) B := by
          rw [ENNReal.mul_div_cancel hB_pos hB_top]; ring
      _ ≤ C * (volume E / volume B) ^ (ε / (1 + ε)) * (volume.withDensity w) B := by
          rw [h1q]; gcongr
  exact ENNReal.div_le_of_le_mul hmain

/-- **Subset concentration inequality for Fujii–Wilson $A_\infty$ weights**: for `w ∈ A_∞` on
`(ι → ℝ)` and every measurable `E ⊆ ball c r`,
`(volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
  2 * [w]_{A_∞} * (volume E / volume (ball c r)) ^ (1 / (1 + 2^(n+1) * ([w]_{A_∞} - 1)))`. -/
theorem IsFujiiWilsonWeight.withDensity_div_le_of_subset {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) {c : ι → ℝ} {r : ℝ} (hr : 0 < r)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (hEB : E ⊆ ball c r) :
    (volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
      2 * fujiiWilsonConst volume w *
        (volume E / volume (ball c r)) ^
          (1 / (1 + 2 ^ (Fintype.card ι + 1) * ((fujiiWilsonConst volume w).toReal - 1))) := by
  have h1_le_A : 1 ≤ fujiiWilsonConst volume w :=
    one_le_fujiiWilsonConst hr measure_ball_lt_top
      (hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr))
  have hA_fin : fujiiWilsonConst volume w ≠ ∞ := hw.2.2.ne
  set δ : ℝ := (fujiiWilsonConst volume w).toReal - 1
  have hδ_nonneg : 0 ≤ δ := by
    have h1 := ENNReal.toReal_mono hA_fin h1_le_A; rw [ENNReal.toReal_one] at h1; linarith
  rcases eq_or_lt_of_le hδ_nonneg with hδ0 | hδ_pos
  · have hA1 : fujiiWilsonConst volume w = 1 := by
      have hto : (fujiiWilsonConst volume w).toReal = 1 := by linarith
      rw [← ENNReal.ofReal_toReal hA_fin, hto, ENNReal.ofReal_one]
    obtain ⟨c₀, hc₀_pos, hc₀_top, heq⟩ := (fujiiWilsonConst_eq_one_iff hw.1 hw.2.1).mp hA1
    have hμ_eq : volume.withDensity w = c₀ • volume := by
      rw [withDensity_congr_ae heq, withDensity_const]
    have hE_eq : (volume.withDensity w) E = c₀ * volume E := by
      rw [hμ_eq, smul_apply, smul_eq_mul]
    have hB_eq : (volume.withDensity w) (ball c r) = c₀ * volume (ball c r) := by
      rw [hμ_eq, smul_apply, smul_eq_mul]
    have hdiv_eq : (volume.withDensity w) E / (volume.withDensity w) (ball c r) =
        volume E / volume (ball c r) := by
      rw [hE_eq, hB_eq, ENNReal.mul_div_mul_left _ _ hc₀_pos.ne' hc₀_top.ne]
    rw [hdiv_eq, ← hδ0, mul_zero, add_zero, div_one, ENNReal.rpow_one, hA1, mul_one]
    exact le_mul_of_one_le_left' one_le_two
  · let ε : ℝ := 1 / (2 ^ (Fintype.card ι + 1) * δ)
    have hε_pos : 0 < ε := by positivity
    have hε_le : ε * (2 ^ (Fintype.card ι + 1) * δ) ≤ 1 := by
      dsimp [ε]; rw [one_div_mul_cancel (by positivity)]
    have hrhi := setLIntegral_ball_rpow_le_parissisRela hw c hr hε_pos.le hε_le
    have hC : 1 ≤ 2 * fujiiWilsonConst volume w :=
      one_le_mul_of_one_le_of_one_le one_le_two h1_le_A
    have hexp : ε / (1 + ε) = 1 / (1 + 2 ^ (Fintype.card ι + 1) * δ) := by
      dsimp [ε]; field_simp; ring
    simpa only [hexp] using subset_concentration_of_rpow_avg hw.1 hr hε_pos hC hrhi hE hEB

/-- **Hytönen–Pérez–Rela subset concentration inequality**: for `w ∈ A_∞` on `(ι → ℝ)` and
every measurable `E ⊆ ball c r`,
`(volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
  2 * (volume E / volume (ball c r)) ^ (1 / (1 + 2^(n+1) * [w]_{A_∞}))`. -/
theorem IsFujiiWilsonWeight.withDensity_div_le_of_subset_hpr {w : (ι → ℝ) → ℝ≥0∞}
    (hw : IsFujiiWilsonWeight volume w) {c : ι → ℝ} {r : ℝ} (hr : 0 < r)
    {E : Set (ι → ℝ)} (hE : MeasurableSet E) (hEB : E ⊆ ball c r) :
    (volume.withDensity w) E / (volume.withDensity w) (ball c r) ≤
      2 * (volume E / volume (ball c r)) ^
        (1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal)) := by
  have h1_le_A : 1 ≤ fujiiWilsonConst volume w :=
    one_le_fujiiWilsonConst hr measure_ball_lt_top
      (hw.withDensity_ball_pos (Metric.measure_ball_pos volume c hr))
  have hA_pos : 0 < (fujiiWilsonConst volume w).toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le h1_le_A).ne' hw.2.2.ne
  let ε : ℝ := 1 / (2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal)
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε * (2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal - 1) ≤ 1 := by
    calc ε * (2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal - 1)
      _ ≤ ε * (2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal) :=
          mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) hε_pos.le
      _ = 1 := by dsimp [ε]; rw [one_div_mul_cancel (by positivity)]
  have hrhi := setLAverage_ball_rpow_le_hpr hw c hr hε_pos.le hε_le
  have hexp : ε / (1 + ε) =
      1 / (1 + 2 ^ (Fintype.card ι + 1) * (fujiiWilsonConst volume w).toReal) := by
    dsimp [ε]; field_simp; ring
  simpa only [hexp] using subset_concentration_of_rpow_avg hw.1 hr hε_pos one_le_two hrhi hE hEB

end ReverseHolderAndRigidity

end MeasureTheory

end
