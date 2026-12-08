/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import PaperLib.Probability.SkorokhodSpace.Compactness
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Probability.Process.Stopping

import PaperLib.Probability.LevyProcess.BillingsleyMetric
import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import PaperLib.Probability.LevyProcess.PolarStableMeasure
import PaperLib.Probability.SkorokhodSpace.Cylindrical
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Independence.Filtration

/-!
# Aldous Tightness in Skorokhod Space and Lévy Process Bridges

Building on `PaperLib.Probability.LevyProcess.BillingsleyMetric` and
`PaperLib.Probability.LevyProcess.PolarStableMeasure`, this module proves Aldous's stopping-time
tightness criterion on `ProbabilityTheory.SkorokhodD01` and establishes the bridge between
`IsLevyProcess` and `IsLevyTripletProcess`. The compound Poisson Lévy process construction,
characteristic function, and sharpness witnesses live in
`PaperLib.Probability.LevyProcess.CompoundPoissonLevy`.

## Main declarations

- Clamped stopping times: `ProbabilityTheory.clampStop`, `ProbabilityTheory.clampStop_def`,
  `ProbabilityTheory.clampStop_coe`, `ProbabilityTheory.clampStop_top`,
  `ProbabilityTheory.clampStopAdd`, `ProbabilityTheory.clampStopAdd_def`,
  `ProbabilityTheory.clampStopAdd_coe_val`, `ProbabilityTheory.clampStopAdd_top`,
  `ProbabilityTheory.clampStop_le_clampStopAdd`,
  `ProbabilityTheory.measurable_of_adapted_skorokhodD01`,
  `ProbabilityTheory.exists_isStoppingTime_finite_range_tendsto`.
- Aldous tightness: `ProbabilityTheory.exists_skorokhodStepModulus_lt_of_isCompact`,
  `ProbabilityTheory.aldous_isTightMeasureSet_skorokhodD01`,
  `ProbabilityTheory.isTight_of_aldous`,
  `ProbabilityTheory.aldous_isTightMeasureSet_skorokhodD01_eventually`.
- Lévy–Khintchine bridge: `ProbabilityTheory.isLevyTripletProcess_of_isLevyProcess`,
  `ProbabilityTheory.IsLevyProcess.charFun_eq_exp_mul`,
  `ProbabilityTheory.isLevyProcess_of_isLevyTripletProcess`,
  `ProbabilityTheory.isLevyProcess_of_adapted_isLevyTripletProcess`,
  `ProbabilityTheory.isLevyProcess_iff_existsUnique_isLevyTripletProcess`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory unitInterval

namespace ProbabilityTheory

/-! ### Section 1: Clamped Stopping Times and Aldous Tightness Criterion -/

section AldousTightness

/-- Clamps an extended time `u : WithTop I` to `[0, 1]` by sending `⊤ ↦ 1`. -/
@[expose] def clampStop (u : WithTop I) : I := u.untopD 1

/-- Definitional characterization of `clampStop`. -/
lemma clampStop_def (u : WithTop I) : clampStop u = u.untopD 1 := rfl

/-- Evaluation of `clampStop` on a finite time `t : I`. -/
@[simp, grind =] lemma clampStop_coe (t : I) : clampStop (t : WithTop I) = t := rfl

/-- Evaluation of `clampStop` on `⊤`. -/
@[simp, grind =] lemma clampStop_top : clampStop ⊤ = 1 := rfl

/-- Clamped forward shift `min 1 (clampStop u + h)` in `[0, 1]`. -/
@[expose] def clampStopAdd (u : WithTop I) (h : I) : I :=
  ⟨min 1 ((clampStop u : ℝ) + (h : ℝ)),
    le_min zero_le_one (by linarith [(clampStop u).2.1, h.2.1]), min_le_left _ _⟩

/-- Definitional characterization of `clampStopAdd`. -/
lemma clampStopAdd_def (u : WithTop I) (h : I) :
    clampStopAdd u h = ⟨min 1 ((clampStop u : ℝ) + (h : ℝ)),
      le_min zero_le_one (by linarith [(clampStop u).2.1, h.2.1]), min_le_left _ _⟩ := rfl

/-- Real value of `clampStopAdd` at a finite time `t : I`. -/
@[simp, grind =] lemma clampStopAdd_coe_val (t h : I) :
    (clampStopAdd (t : WithTop I) h : ℝ) = min 1 ((t : ℝ) + (h : ℝ)) := rfl

/-- `clampStopAdd` at `⊤` equals `1`. -/
@[simp, grind =] lemma clampStopAdd_top (h : I) : clampStopAdd ⊤ h = 1 := by
  ext; simp [clampStopAdd_def, min_eq_left (by linarith [h.2.1] : (1 : ℝ) ≤ 1 + (h : ℝ))]

/-- Clamped forward shift never decreases time. -/
lemma clampStop_le_clampStopAdd (u : WithTop I) (h : I) : clampStop u ≤ clampStopAdd u h :=
  le_min (clampStop u).2.2 (by linarith [h.2.1])

/-- Any adapted `SkorokhodD01`-valued random path is Borel measurable. -/
theorem measurable_of_adapted_skorokhodD01 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01} (hX : Adapted ℱ (fun t ω ↦ X ω t)) :
    Measurable X := by
  rw [measurable_iff_comap_le]; change MeasurableSpace.comap X inferInstance ≤ mΩ
  rw [SkorokhodD01.instMeasurableSpace_eq_cylindricalMeasurableSpace,
    SkorokhodD01.cylindricalMeasurableSpace_def, MeasurableSpace.comap_iSup]
  exact iSup_le fun t ↦ by rw [MeasurableSpace.comap_comp]; exact (hX t).comap_le.trans (ℱ.le t)

private def dyadicPt (m k : ℕ) (hk : k ≤ 2 ^ m) : I :=
  ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩

private def dyadicGrid (m : ℕ) (k : Fin (2 ^ m + 1)) : I :=
  dyadicPt m k.1 (Nat.lt_succ_iff.mp k.2)

private lemma dyadicGrid_coe (m : ℕ) (k : Fin (2 ^ m + 1)) :
    (dyadicGrid m k : ℝ) = (k.1 : ℝ) / (2 : ℝ) ^ m := rfl

private lemma strictMono_dyadicGrid (m : ℕ) : StrictMono (dyadicGrid m) := fun _ _ hij ↦
  div_lt_div_of_pos_right (by exact_mod_cast hij) (by positivity)

private lemma dyadicGrid_last (m : ℕ) : dyadicGrid m (Fin.last (2 ^ m)) = 1 := by
  ext; simp [dyadicGrid_coe]

private def dyadicRightIdx (m : ℕ) (t : I) : Fin (2 ^ m + 1) :=
  if h : t < 1 then
    ⟨⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt
      ((Nat.floor_lt (mul_nonneg (by positivity) t.2.1)).mpr (by
        have : (t : ℝ) < 1 := h; have : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        push_cast; nlinarith)))⟩
  else Fin.last (2 ^ m)

private def dyadicRightApprox (m : ℕ) (t : I) : I := dyadicGrid m (dyadicRightIdx m t)

private lemma dyadicRightApprox_of_lt {m : ℕ} {t : I} (ht : t < 1) :
    (dyadicRightApprox m t : ℝ) = ((⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m := by
  dsimp only [dyadicRightApprox, dyadicGrid, dyadicPt, dyadicRightIdx]; split_ifs; rfl

private lemma dyadicRightApprox_one (m : ℕ) : dyadicRightApprox m 1 = 1 := by
  dsimp only [dyadicRightApprox, dyadicRightIdx]
  split_ifs with h <;> [exact absurd h (lt_irrefl 1); exact dyadicGrid_last m]

private lemma dyadicRightApprox_le_add (m : ℕ) (t : I) :
    (dyadicRightApprox m t : ℝ) ≤ (t : ℝ) + (1 / 2 : ℝ) ^ m := by
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
  · rw [dyadicRightApprox_one]; simp only [Set.Icc.coe_one, le_add_iff_nonneg_right]; positivity
  · rw [dyadicRightApprox_of_lt ht1, Nat.cast_add, Nat.cast_one, add_div, one_div, ← inv_pow]
    have hfl : (⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊ : ℝ) ≤ (t : ℝ) * (2 : ℝ) ^ m :=
      (Nat.floor_le (mul_nonneg (pow_nonneg zero_le_two m) t.2.1)).trans_eq (mul_comm _ _)
    linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)).mpr hfl]

private lemma lt_dyadicRightApprox {m : ℕ} {t : I} (ht1 : t < 1) : t < dyadicRightApprox m t := by
  change (t : ℝ) < (dyadicRightApprox m t : ℝ)
  rw [dyadicRightApprox_of_lt ht1, lt_div_iff₀ (by positivity), mul_comm]
  push_cast; exact Nat.lt_floor_add_one _

private lemma self_le_dyadicRightApprox (m : ℕ) (t : I) : t ≤ dyadicRightApprox m t :=
  (eq_or_lt_of_le (unitInterval.le_one' (t := t))).elim
    (fun h ↦ h ▸ by rw [dyadicRightApprox_one]) (fun h ↦ (lt_dyadicRightApprox h).le)

private lemma tendsto_dyadicRightApprox (t : I) :
    Tendsto (fun m ↦ dyadicRightApprox m t) atTop (𝓝 t) := by
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
  · simp [dyadicRightApprox_one]
  · refine tendsto_subtype_rng.mpr (tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero
      (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))))
    change |(dyadicRightApprox m t : ℝ) - (t : ℝ)| ≤ _
    rw [abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (self_le_dyadicRightApprox m t)))]
    linarith [dyadicRightApprox_le_add m t]

private lemma dyadicRightIdx_mono (m : ℕ) : Monotone (dyadicRightIdx m) := fun s t hst ↦ by
  refine (strictMono_dyadicGrid m).le_iff_le.mp ?_
  change dyadicRightApprox m s ≤ dyadicRightApprox m t
  rcases eq_or_lt_of_le (unitInterval.le_one' (t := t)) with rfl | ht1
  · rw [dyadicRightApprox_one]; exact (dyadicRightApprox m s).2.2
  · change (dyadicRightApprox m s : ℝ) ≤ (dyadicRightApprox m t : ℝ)
    rw [dyadicRightApprox_of_lt (hst.trans_lt ht1), dyadicRightApprox_of_lt ht1]; gcongr

/-- Rounding an `ℱ`-stopping time up to the `m`-th dyadic grid produces a finite-range
`ℱ`-stopping time approximating `τ` from the right. -/
theorem exists_isStoppingTime_finite_range_tendsto {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {τ : Ω → WithTop I} (hτ : IsStoppingTime ℱ τ) :
    ∃ τ' : ℕ → Ω → WithTop I,
      (∀ m, IsStoppingTime ℱ (τ' m)) ∧ (∀ m, (Set.range (τ' m)).Finite) ∧
      (∀ m ω, τ ω ≤ τ' m ω) ∧
      (∀ ω, Tendsto (fun m ↦ clampStop (τ' m ω)) atTop (𝓝 (clampStop (τ ω)))) := by
  let τ' : ℕ → Ω → WithTop I := fun m ω ↦ (τ ω).map (dyadicRightApprox m)
  refine ⟨τ', fun m t ↦ ?_, fun m ↦ ?_, fun m ω ↦ ?_, fun ω ↦ ?_⟩
  · rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
    · obtain rfl : t = 1 := Subtype.ext ht1
      rw [show {ω | τ' m ω ≤ (1 : I)} = {ω | τ ω ≤ (1 : I)} by
        ext ω; cases h : τ ω <;> simp [τ', h, unitInterval.le_one']]
      exact hτ 1
    · let k : ℕ := ⌊(2 : ℝ) ^ m * (t : ℝ)⌋₊; have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [show {ω | τ' m ω ≤ (t : WithTop I)} = ∅ by
          ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le, τ']
          cases h : τ ω with | top => simp | coe s =>
            simp only [WithTop.map_coe, WithTop.coe_lt_coe]
            rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with rfl | hs1
            · rwa [dyadicRightApprox_one]
            · change (t : ℝ) < (dyadicRightApprox m s : ℝ); rw [dyadicRightApprox_of_lt hs1]
              have hlt1 : (2 : ℝ) ^ m * (t : ℝ) < 1 :=
                (Nat.lt_floor_add_one _).trans_eq (by change (k : ℝ) + 1 = 1; rw [hk0]; norm_num)
              exact ((lt_div_iff₀' h2m).mpr hlt1).trans_le
                (div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_pos _) h2m.le)]
        exact @MeasurableSet.empty _ (ℱ t)
      · have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ m * (t : ℝ) := Nat.floor_le (mul_nonneg h2m.le t.2.1)
        let c : I := ⟨(k : ℝ) / (2 : ℝ) ^ m, by positivity,
          ((div_le_iff₀ h2m).mpr (by linarith)).trans t.2.2⟩
        have hc_le : c ≤ t := Subtype.coe_le_coe.mp ((div_le_iff₀ h2m).mpr (by linarith))
        let g : ℕ → I := fun n ↦ ⟨max 0 ((c : ℝ) - 1 / ((n : ℝ) + 1)), le_max_left _ _,
          max_le zero_le_one (by linarith [c.2.2, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])⟩
        rw [show {ω | τ' m ω ≤ (t : WithTop I)} = ⋃ n : ℕ, {ω | τ ω ≤ (g n : WithTop I)} by
          ext ω; simp only [mem_ofPred_eq, mem_iUnion, τ']
          cases h : τ ω with | top => simp | coe s =>
            simp only [WithTop.map_coe, WithTop.coe_le_coe]
            have hiff : dyadicRightApprox m s ≤ t ↔ s < c := by
              rcases eq_or_lt_of_le (unitInterval.le_one' (t := s)) with rfl | hs1
              · rw [dyadicRightApprox_one]; exact ⟨fun h1 ↦ absurd (ht1.trans_le h1) (lt_irrefl _),
                  fun h1 ↦ absurd (ht1.trans (h1.trans_le hc_le)) (lt_irrefl _)⟩
              · change (dyadicRightApprox m s : ℝ) ≤ (t : ℝ) ↔ (s : ℝ) < (c : ℝ)
                rw [dyadicRightApprox_of_lt hs1]; dsimp only [c]
                rw [div_le_iff₀ h2m, lt_div_iff₀ h2m, mul_comm (t : ℝ), mul_comm (s : ℝ),
                  ← Nat.le_floor_iff (mul_nonneg h2m.le t.2.1)]
                change _ + 1 ≤ k ↔ _; rw [Nat.succ_le_iff, Nat.floor_lt (mul_nonneg h2m.le s.2.1)]
            rw [hiff]; refine ⟨fun hsc ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
            · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr (Subtype.coe_lt_coe.mpr hsc))
              exact ⟨n, le_max_of_le_right (by linarith)⟩
            · change (s : ℝ) < (c : ℝ)
              have hpos : (0 : ℝ) < (c : ℝ) := div_pos (by exact_mod_cast hk_pos) h2m
              have hinv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              exact lt_of_le_of_lt hn (max_lt hpos (sub_lt_self (c : ℝ) hinv))]
        refine @MeasurableSet.iUnion _ _ (ℱ t) _ _ fun n ↦ ℱ.mono ?_ _ (hτ (g n))
        exact (Subtype.coe_le_coe.mp (max_le c.2.1
          (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))).trans hc_le
  · refine ((Set.finite_range fun k : Fin (2 ^ m + 1) ↦ (dyadicGrid m k : WithTop I)).insert
      ⊤).subset fun _ ⟨ω, hω⟩ ↦ by
      rw [← hω]; cases h : τ ω with | top => simp [τ', h] | coe s =>
        exact Or.inr ⟨dyadicRightIdx m s, by simp [τ', h, dyadicRightApprox]⟩
  · cases h : τ ω <;> simp [τ', h, self_le_dyadicRightApprox m]
  · cases h : τ ω with | top => simp [τ', h] | coe s =>
      simpa [τ', h, clampStop_coe] using tendsto_dyadicRightApprox s

private def nextCrossIdx {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ) (γ : ℝ)
    (S : Ω → Fin (2 ^ m + 1)) (ω : Ω) : Fin (2 ^ m + 1) := by
  classical
  let P := Finset.univ.filter fun p : Fin (2 ^ m + 1) ↦
    S ω ≤ p ∧ γ < |X ω (dyadicGrid m p) - X ω (dyadicGrid m (S ω))|
  exact if h : P.Nonempty then P.min' h else Fin.last (2 ^ m)

private lemma self_le_nextCrossIdx {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ) (γ : ℝ)
    (S : Ω → Fin (2 ^ m + 1)) (ω : Ω) : S ω ≤ nextCrossIdx X m γ S ω := by
  classical
  dsimp only [nextCrossIdx]; split_ifs with h
  exacts [(Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1, Fin.le_last _]

private lemma abs_sub_le_of_lt_nextCrossIdx {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ) (γ : ℝ)
    (S : Ω → Fin (2 ^ m + 1)) (ω : Ω) {p : Fin (2 ^ m + 1)} (hp1 : S ω ≤ p)
    (hp2 : p < nextCrossIdx X m γ S ω) :
    |X ω (dyadicGrid m p) - X ω (dyadicGrid m (S ω))| ≤ γ := by
  classical
  by_contra! hgt; dsimp only [nextCrossIdx] at hp2; split_ifs at hp2 with h
  · exact not_lt_of_ge (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hgt⟩))
      hp2
  · exact h ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp1, hgt⟩⟩

private lemma lt_abs_sub_nextCrossIdx_of_lt_last {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ)
    (γ : ℝ) (S : Ω → Fin (2 ^ m + 1)) (ω : Ω) (hlt : nextCrossIdx X m γ S ω < Fin.last (2 ^ m)) :
    γ < |X ω (dyadicGrid m (nextCrossIdx X m γ S ω)) - X ω (dyadicGrid m (S ω))| := by
  classical
  dsimp only [nextCrossIdx] at hlt ⊢; split_ifs at hlt ⊢ with h
  exacts [(Finset.mem_filter.mp (Finset.min'_mem _ h)).2.2, absurd hlt (lt_irrefl _)]

private lemma measurableSet_dyadicStop_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {m : ℕ} {S : Ω → Fin (2 ^ m + 1)}
    (hS : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I))) (i : Fin (2 ^ m + 1)) :
    MeasurableSet[ℱ (dyadicGrid m i)] {ω | S ω = i} := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
  · rw [show {ω | S ω = 0} = {ω | (dyadicGrid m (S ω) : WithTop I) ≤ dyadicGrid m 0} by
      ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe, (strictMono_dyadicGrid m).le_iff_le]
      exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (Fin.zero_le _)⟩]
    exact hS (dyadicGrid m 0)
  · rw [show {ω | S ω = j.succ} = {ω | (dyadicGrid m (S ω) : WithTop I) ≤ dyadicGrid m j.succ} \
        {ω | (dyadicGrid m (S ω) : WithTop I) ≤ dyadicGrid m j.castSucc} by
      ext ω; simp only [mem_ofPred_eq, Set.mem_sdiff, WithTop.coe_le_coe,
        (strictMono_dyadicGrid m).le_iff_le]
      exact ⟨fun h ↦ ⟨h.le, not_le.mpr (h ▸ j.castSucc_lt_succ)⟩,
        fun ⟨h1, h2⟩ ↦ le_antisymm h1 (Nat.succ_le_of_lt (not_le.mp h2))⟩]
    exact (hS (dyadicGrid m j.succ)).diff (ℱ.mono ((strictMono_dyadicGrid m).monotone
      j.castSucc_le_succ) _ (hS (dyadicGrid m j.castSucc)))

private lemma measurable_dyadicStop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {m : ℕ} {S : Ω → Fin (2 ^ m + 1)}
    (hS : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I))) : Measurable S := by
  classical
  refine fun s _ ↦ ?_
  rw [show S ⁻¹' s = ⋃ i ∈ Finset.univ.filter (· ∈ s), {ω | S ω = i} by ext ω; simp [eq_comm]]
  exact Finset.measurableSet_biUnion _ fun i _ ↦ ℱ.le _ _ (measurableSet_dyadicStop_eq hS i)

private lemma measurableSet_dyadicStop_pair {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {m : ℕ} {S₁ S₂ : Ω → Fin (2 ^ m + 1)}
    (hS₁ : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S₁ ω) : WithTop I)))
    (hS₂ : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S₂ ω) : WithTop I)))
    (p : Fin (2 ^ m + 1) → Fin (2 ^ m + 1) → Prop) : MeasurableSet {ω | p (S₁ ω) (S₂ ω)} := by
  rw [show {ω | p (S₁ ω) (S₂ ω)} = (fun ω ↦ (S₁ ω, S₂ ω)) ⁻¹' {q | p q.1 q.2} from rfl]
  exact ((measurable_dyadicStop hS₁).prodMk (measurable_dyadicStop hS₂)) MeasurableSet.of_discrete

private lemma measurable_eval_dyadicStop {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {m : ℕ} {X : Ω → SkorokhodD01} (hXm : Measurable X)
    {S : Ω → Fin (2 ^ m + 1)} (hS : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I)))
    (g : Fin (2 ^ m + 1) → I) : Measurable (fun ω ↦ X ω (g (S ω))) := fun s hs ↦ by
  rw [show (fun ω ↦ X ω (g (S ω))) ⁻¹' s =
      ⋃ i : Fin (2 ^ m + 1), {ω | S ω = i} ∩ ((fun ω ↦ X ω (g i)) ⁻¹' s) by
    ext ω; simp [eq_comm]]
  exact MeasurableSet.iUnion fun i ↦ ((measurable_dyadicStop hS) (measurableSet_singleton i)).inter
    (((SkorokhodD01.measurable_eval (g i)).comp hXm) hs)

private lemma isStoppingTime_nextCrossIdx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01} (hX : Adapted ℱ (fun t ω ↦ X ω t))
    (m : ℕ) (γ : ℝ) {S : Ω → Fin (2 ^ m + 1)}
    (hS : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I))) :
    IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (nextCrossIdx X m γ S ω) : WithTop I)) := by
  classical
  intro t
  have hle : ∀ k : Fin (2 ^ m + 1), dyadicGrid m k ≤ t →
      MeasurableSet[ℱ t] {ω | nextCrossIdx X m γ S ω ≤ k} := fun k hkt ↦ by
    rcases eq_or_lt_of_le (Fin.le_last k) with rfl | hk_lt
    · simp [Fin.le_last]
    · rw [show {ω | nextCrossIdx X m γ S ω ≤ k} = ⋃ p ∈ Finset.Iic k, ⋃ i ∈ Finset.Iic p,
          ({ω | S ω = i} ∩ {ω | γ < |X ω (dyadicGrid m p) - X ω (dyadicGrid m i)|}) by
        ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, Finset.mem_Iic, exists_prop]
        refine ⟨fun hle ↦ ?_, fun ⟨p, hpk, i, hip, hSi, hγ⟩ ↦ ?_⟩
        · dsimp only [nextCrossIdx] at hle; split_ifs at hle with h
          · exact ⟨_, hle, S ω, (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.1, rfl,
              (Finset.mem_filter.mp (Finset.min'_mem _ h)).2.2⟩
          · exact absurd (hle.trans_lt hk_lt) (lt_irrefl _)
        · rw [← hSi] at hip hγ
          dsimp only [nextCrossIdx]; split_ifs with h
          · exact (Finset.min'_le _ p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip, hγ⟩)).trans
              hpk
          · exact absurd ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hip, hγ⟩⟩ h]
      refine Finset.measurableSet_biUnion _ fun p hp ↦ Finset.measurableSet_biUnion _ fun i hi ↦ ?_
      have hgp := ((strictMono_dyadicGrid m).monotone (Finset.mem_Iic.mp hp)).trans hkt
      have hgi := ((strictMono_dyadicGrid m).monotone (Finset.mem_Iic.mp hi)).trans hgp
      exact (ℱ.mono hgi _ (measurableSet_dyadicStop_eq hS i)).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((hX _).mono (ℱ.mono hgp) le_rfl).sub ((hX _).mono (ℱ.mono hgi) le_rfl))))
  rw [show {ω | (dyadicGrid m (nextCrossIdx X m γ S ω) : WithTop I) ≤ t} =
      ⋃ k ∈ Finset.univ.filter (fun k : Fin (2 ^ m + 1) ↦ dyadicGrid m k ≤ t),
        {ω | nextCrossIdx X m γ S ω ≤ k} by
    ext ω; simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_iUnion, Finset.mem_filter,
      Finset.mem_univ, true_and, exists_prop]
    exact ⟨fun h ↦ ⟨_, h, le_rfl⟩,
      fun ⟨k, hkt, hle'⟩ ↦ ((strictMono_dyadicGrid m).monotone hle').trans hkt⟩]
  exact Finset.measurableSet_biUnion _ fun k hk ↦ hle k (Finset.mem_filter.mp hk).2

private lemma finite_range_dyadicStop {Ω : Type*} (m : ℕ) (S : Ω → Fin (2 ^ m + 1)) :
    (Set.range fun ω ↦ (dyadicGrid m (S ω) : WithTop I)).Finite :=
  (Set.finite_range fun k : Fin (2 ^ m + 1) ↦ (dyadicGrid m k : WithTop I)).subset
    fun _ ⟨ω, hω⟩ ↦ ⟨S ω, hω⟩

private lemma aldous_gap_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → SkorokhodD01}
    (hX : Adapted ℱ (fun t ω ↦ X ω t)) {γ η' δ₀ : ℝ} (hη' : 0 ≤ η') (hδ₀ : 0 < δ₀)
    (hδ₀_le : δ₀ < 1)
    (hald : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₀ →
        P {ω | γ / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤ ENNReal.ofReal η')
    {m : ℕ} {S₁ S₂ : Ω → Fin (2 ^ m + 1)}
    (hS₁ : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S₁ ω) : WithTop I)))
    (hS₂ : IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S₂ ω) : WithTop I)))
    (hS₁₂ : ∀ ω, S₁ ω ≤ S₂ ω) {L : ℕ} (hL : 0 < L) (h2L : (2 * L : ℝ) / (2 : ℝ) ^ m ≤ δ₀) :
    P.real {ω | S₁ ω < Fin.last (2 ^ m) ∧ (S₂ ω).1 - (S₁ ω).1 ≤ L ∧
        γ < |X ω (dyadicGrid m (S₂ ω)) - X ω (dyadicGrid m (S₁ ω))|} ≤ 5 * η' := by
  let G := {ω | S₁ ω < Fin.last (2 ^ m) ∧ (S₂ ω).1 - (S₁ ω).1 ≤ L ∧
    γ < |X ω (dyadicGrid m (S₂ ω)) - X ω (dyadicGrid m (S₁ ω))|}
  let G₁ := G ∩ {ω | (S₁ ω).1 + 2 * L ≤ 2 ^ m}; let G₂ := G ∩ {ω | 2 ^ m < (S₁ ω).1 + 2 * L}
  have hXm := measurable_of_adapted_skorokhodD01 hX
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  let E (S : Ω → Fin (2 ^ m + 1)) (h : I) : Set Ω := {ω | γ / 2 ≤
    |X ω (clampStopAdd (dyadicGrid m (S ω)) h) - X ω (clampStop (dyadicGrid m (S ω)))|}
  have hE_m : ∀ {S : Ω → Fin (2 ^ m + 1)},
      IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I)) → ∀ h : I,
      MeasurableSet (E S h) := fun hS h ↦ measurableSet_le measurable_const
    (continuous_abs.measurable.comp
      ((measurable_eval_dyadicStop hXm hS (fun p ↦ clampStopAdd (dyadicGrid m p) h)).sub
        (measurable_eval_dyadicStop hXm hS (fun p ↦ clampStop (dyadicGrid m p)))))
  let hI (d : ℕ) : I :=
    ⟨min 1 ((d : ℝ) / (2 : ℝ) ^ m), le_min zero_le_one (by positivity), min_le_left _ _⟩
  have hI_le : ∀ {d : ℕ}, d ≤ 2 * L → (hI d : ℝ) ≤ δ₀ := fun hd ↦ (min_le_right _ _).trans
    ((div_le_div_of_nonneg_right (by exact_mod_cast hd) h2m.le).trans h2L)
  have hs_clamp : ∀ (q : Fin (2 ^ m + 1)) {d k : ℕ} (hk : k ≤ 2 ^ m) (hsum : q.1 + d = k)
      (hd2 : d ≤ 2 * L), clampStopAdd (dyadicGrid m q) (hI d) = dyadicPt m k hk :=
    fun q {d k} hk hsum hd2 ↦ by
      have hd_eq : (hI d : ℝ) = (d : ℝ) / (2 : ℝ) ^ m := min_eq_right
        ((div_le_div_of_nonneg_right (by exact_mod_cast hd2) h2m.le).trans (h2L.trans hδ₀_le.le))
      ext; rw [clampStopAdd_coe_val, dyadicGrid_coe, hd_eq, ← add_div, ← Nat.cast_add, hsum,
        min_eq_right ((div_le_one h2m).mpr (by exact_mod_cast hk))]; rfl
  have hG₁ : P.real G₁ ≤ 3 * η' := by
    have hG₁_m : MeasurableSet G₁ := by
      rw [show G₁ = {ω | S₁ ω < Fin.last (2 ^ m) ∧ (S₂ ω).1 - (S₁ ω).1 ≤ L ∧
          (S₁ ω).1 + 2 * L ≤ 2 ^ m} ∩
          {ω | γ < |X ω (dyadicGrid m (S₂ ω)) - X ω (dyadicGrid m (S₁ ω))|} by
        ext; simp only [G₁, G, mem_inter_iff, mem_ofPred_eq]; tauto]
      have hdiff_m : Measurable
          fun ω ↦ |X ω (dyadicGrid m (S₂ ω)) - X ω (dyadicGrid m (S₁ ω))| :=
        continuous_abs.measurable.comp ((measurable_eval_dyadicStop hXm hS₂ (dyadicGrid m)).sub
          (measurable_eval_dyadicStop hXm hS₁ (dyadicGrid m)))
      exact (measurableSet_dyadicStop_pair hS₁ hS₂
        (fun a b ↦ a < Fin.last (2 ^ m) ∧ b.1 - a.1 ≤ L ∧ a.1 + 2 * L ≤ 2 ^ m)).inter
        (measurableSet_lt measurable_const hdiff_m)
    have hpt : ∀ ω, (L : ℝ≥0∞) * G₁.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
        ∑ d ∈ Finset.Ico L (2 * L), (E S₁ (hI d)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
          ∑ r ∈ Finset.range (2 * L), (E S₂ (hI r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
      fun ω ↦ by
      by_cases hω : ω ∈ G₁
      · rw [indicator_of_mem hω, mul_one]; rcases hω with ⟨⟨_, _, hγ⟩, hsum_le⟩
        change (S₁ ω).1 + 2 * L ≤ 2 ^ m at hsum_le; have hS₁₂ω : (S₁ ω).1 ≤ (S₂ ω).1 := hS₁₂ ω
        have hstep : ∀ d ∈ Finset.Ico L (2 * L), (1 : ℝ≥0∞) ≤
            (E S₁ (hI d)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω +
              (E S₂ (hI ((S₁ ω).1 + d - (S₂ ω).1))).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω :=
          fun d hd ↦ by
          obtain ⟨hdL, hd2L⟩ := Finset.mem_Ico.mp hd
          have hu : (S₁ ω).1 + d ≤ 2 ^ m := by omega
          have hr : (S₁ ω).1 + d - (S₂ ω).1 < 2 * L := by omega
          let tu : I := dyadicPt m ((S₁ ω).1 + d) hu
          have hs1 := hs_clamp (S₁ ω) hu rfl hd2L.le
          have hs2 := hs_clamp (S₂ ω) hu (by omega) hr.le
          have htri := abs_sub_le (X ω (dyadicGrid m (S₂ ω))) (X ω tu) (X ω (dyadicGrid m (S₁ ω)))
          rw [abs_sub_comm (X ω (dyadicGrid m (S₂ ω))) (X ω tu)] at htri
          by_cases hE1 : γ / 2 ≤ |X ω tu - X ω (dyadicGrid m (S₁ ω))|
          · exact le_add_of_le_of_nonneg (by rw [indicator_of_mem (by
              simpa only [E, mem_ofPred_eq, clampStop_coe, hs1] using hE1)]) zero_le
          · exact le_add_of_nonneg_of_le zero_le (by rw [indicator_of_mem (by
              simpa only [E, mem_ofPred_eq, clampStop_coe, hs2] using (by linarith :
                γ / 2 ≤ |X ω tu - X ω (dyadicGrid m (S₂ ω))|))])
        have hsum_inj : ∑ d ∈ Finset.Ico L (2 * L),
            (E S₂ (hI ((S₁ ω).1 + d - (S₂ ω).1))).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ≤
            ∑ r ∈ Finset.range (2 * L), (E S₂ (hI r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
          rw [← Finset.sum_image (f := fun r ↦ (E S₂ (hI r)).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω)
            (g := fun d ↦ (S₁ ω).1 + d - (S₂ ω).1) fun d₁ hd₁ d₂ hd₂ hEq ↦ by
              dsimp only at hEq; have := (Finset.mem_Ico.mp hd₁).1
              have := (Finset.mem_Ico.mp hd₂).1; omega]
          exact Finset.sum_le_sum_of_subset fun r hr ↦ by
            obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hr
            exact Finset.mem_range.mpr (by have := (Finset.mem_Ico.mp hd).2; omega)
        calc (L : ℝ≥0∞) = ∑ _d ∈ Finset.Ico L (2 * L), (1 : ℝ≥0∞) := by
              rw [Finset.sum_const, Nat.card_Ico, nsmul_one, show 2 * L - L = L by omega]
          _ ≤ _ := (Finset.sum_le_sum hstep).trans
              (Finset.sum_add_distrib.le.trans (add_le_add le_rfl hsum_inj))
      · rw [indicator_of_notMem hω, mul_zero]; exact zero_le
    have hbd_sum : (L : ℝ≥0∞) * P G₁ ≤ (L : ℝ≥0∞) * (3 * ENNReal.ofReal η') := by
      have hlint := lintegral_mono (μ := P) hpt
      rw [lintegral_const_mul _ (measurable_const.indicator hG₁_m), lintegral_indicator hG₁_m,
        setLIntegral_one, lintegral_add_left (Finset.measurable_sum _ fun d _ ↦
          measurable_const.indicator (hE_m hS₁ (hI d))),
        lintegral_finsetSum _ (fun d _ ↦ measurable_const.indicator (hE_m hS₁ (hI d))),
        lintegral_finsetSum _ (fun r _ ↦ measurable_const.indicator (hE_m hS₂ (hI r)))] at hlint
      simp_rw [lintegral_indicator (hE_m hS₁ _), lintegral_indicator (hE_m hS₂ _),
        setLIntegral_one] at hlint
      exact hlint.trans ((add_le_add
        (Finset.sum_le_sum fun d hd ↦ hald _ hS₁ (finite_range_dyadicStop m S₁) _
          (hI_le (Finset.mem_Ico.mp hd).2.le))
        (Finset.sum_le_sum fun r hr ↦ hald _ hS₂ (finite_range_dyadicStop m S₂) _
          (hI_le (Finset.mem_range.mp hr).le))).trans_eq
        (by simp [Nat.card_Ico, show 2 * L - L = L by omega, Nat.cast_mul]; ring))
    rw [measureReal_def]
    exact (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.ofReal_ne_top)
      ((ENNReal.mul_le_mul_iff_right (by exact_mod_cast hL.ne')
        (ENNReal.natCast_ne_top L)).mp hbd_sum)).trans_eq
      (by rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_ofReal hη'])
  have hG₂ : P.real G₂ ≤ 2 * η' := by
    let h₀ : I := ⟨δ₀, hδ₀.le, hδ₀_le.le⟩
    have hsub : G₂ ⊆ E S₁ h₀ ∪ E S₂ h₀ := fun ω ⟨⟨_, _, hγ⟩, hgt⟩ ↦ by
      have h1_le : (1 : ℝ) ≤ (dyadicGrid m (S₁ ω) : ℝ) + (h₀ : ℝ) := by
        rw [dyadicGrid_coe]; change (1 : ℝ) ≤ ((S₁ ω).1 : ℝ) / (2 : ℝ) ^ m + δ₀
        have hnum : (2 : ℝ) ^ m < ((S₁ ω).1 : ℝ) + (2 * L : ℝ) := by exact_mod_cast hgt
        have hdiv : 1 - ((S₁ ω).1 : ℝ) / (2 : ℝ) ^ m < (2 * L : ℝ) / (2 : ℝ) ^ m := by
          rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ h2m, one_mul]; linarith
        linarith
      have hc1 : clampStopAdd (dyadicGrid m (S₁ ω)) h₀ = 1 := by
        ext; rw [clampStopAdd_coe_val, min_eq_left h1_le, Set.Icc.coe_one]
      have hc2 : clampStopAdd (dyadicGrid m (S₂ ω)) h₀ = 1 := by
        ext; rw [clampStopAdd_coe_val, min_eq_left (le_trans h1_le
          (add_le_add ((strictMono_dyadicGrid m).monotone (hS₁₂ ω)) le_rfl)), Set.Icc.coe_one]
      have htri := abs_sub_le (X ω (dyadicGrid m (S₂ ω))) (X ω 1) (X ω (dyadicGrid m (S₁ ω)))
      rw [abs_sub_comm (X ω (dyadicGrid m (S₂ ω))) (X ω 1)] at htri
      by_cases h1 : γ / 2 ≤ |X ω 1 - X ω (dyadicGrid m (S₁ ω))|
      · exact Or.inl (by simpa only [E, mem_ofPred_eq, clampStop_coe, hc1] using h1)
      · exact Or.inr (by simp only [E, mem_ofPred_eq, clampStop_coe, hc2]; linarith)
    have hF : ∀ S, IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I)) →
        P.real (E S h₀) ≤ η' := fun S hS ↦ by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hald _ hS (finite_range_dyadicStop m S) h₀ le_rfl)).trans_eq (ENNReal.toReal_ofReal hη')
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      (by linarith [hF S₁ hS₁, hF S₂ hS₂])
  exact ((measureReal_mono (fun ω hω ↦ if hle : (S₁ ω).1 + 2 * L ≤ 2 ^ m
    then Or.inl ⟨hω, hle⟩ else Or.inr ⟨hω, not_le.mp hle⟩)).trans
    (measureReal_union_le G₁ G₂)).trans (by linarith)

private def dyadicCrossStop {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ) (γ : ℝ) :
    ℕ → Ω → Fin (2 ^ m + 1)
  | 0 => fun _ ↦ 0
  | k + 1 => fun ω ↦ nextCrossIdx X m γ (dyadicCrossStop X m γ k) ω

private lemma dyadicCrossStop_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01} (hX : Adapted ℱ (fun t ω ↦ X ω t))
    (m : ℕ) (γ : ℝ) (k : ℕ) :
    IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (dyadicCrossStop X m γ k ω) : WithTop I)) := by
  induction k with
  | zero => simpa only [dyadicCrossStop] using isStoppingTime_const ℱ (dyadicGrid m 0)
  | succ k ih => exact isStoppingTime_nextCrossIdx hX m γ ih

private lemma dyadicCrossStop_mono {Ω : Type*} (X : Ω → SkorokhodD01) (m : ℕ) (γ : ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (ω : Ω) :
    dyadicCrossStop X m γ k₁ ω ≤ dyadicCrossStop X m γ k₂ ω := by
  induction hk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (self_le_nextCrossIdx X m γ _ ω)

private lemma aldous_crossing_count_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX : Adapted ℱ (fun t ω ↦ X ω t)) {γ c δ₀ : ℝ} (hc : 0 < c) (hδ₀_pos : 0 < δ₀)
    (hδ₀_lt1 : δ₀ < 1) {K m L₀ : ℕ} (hK_pos : 0 < K) (hK_gt : 8 / (c * δ₀) < (K : ℝ))
    (hL₀_pos : 0 < L₀) (hL₀_lo : δ₀ / 2 * (2 : ℝ) ^ m < ((L₀ + 1 : ℕ) : ℝ))
    (h2L₀_le : (2 * L₀ : ℝ) / (2 : ℝ) ^ m ≤ δ₀)
    (hald₀ : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₀ →
        P {ω | γ / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal (c / 10)) :
    P.real {ω | dyadicCrossStop X m γ K ω < Fin.last (2 ^ m)} ≤ c := by
  let T := dyadicCrossStop X m γ; have hT := dyadicCrossStop_isStoppingTime hX m γ
  let A : Set Ω := {ω | T K ω < Fin.last (2 ^ m)}
  have hAm : MeasurableSet A :=
    (measurable_dyadicStop (hT K)) (measurableSet_Iio : MeasurableSet _)
  have hgap_k : ∀ k ∈ Finset.range K,
      P.real (A ∩ {ω | (T (k + 1) ω).1 - (T k ω).1 ≤ L₀}) ≤ c / 2 := fun k hk ↦ by
    have hsub : A ∩ {ω | (T (k + 1) ω).1 - (T k ω).1 ≤ L₀} ⊆
        {ω | T k ω < Fin.last (2 ^ m) ∧ (T (k + 1) ω).1 - (T k ω).1 ≤ L₀ ∧
          γ < |X ω (dyadicGrid m (T (k + 1) ω)) - X ω (dyadicGrid m (T k ω))|} := by
      rintro ω ⟨hωA, hdiff⟩
      have hlt1 := (dyadicCrossStop_mono X m γ (Finset.mem_range.mp hk) ω).trans_lt hωA
      exact ⟨(self_le_nextCrossIdx X m γ (T k) ω).trans_lt hlt1, hdiff,
        lt_abs_sub_nextCrossIdx_of_lt_last X m γ (T k) ω hlt1⟩
    exact (measureReal_mono hsub).trans ((aldous_gap_bound hX (by positivity) hδ₀_pos hδ₀_lt1
      hald₀ (hT k) (hT (k + 1)) (fun ω ↦ self_le_nextCrossIdx X m γ _ ω) hL₀_pos h2L₀_le).trans_eq
      (by ring))
  have hgm : ∀ k, MeasurableSet (A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}) := fun k ↦
    hAm.inter (measurableSet_dyadicStop_pair (hT (k + 1)) (hT k) fun a b ↦ L₀ < a.1 - b.1)
  have hsum_pt : ∀ ω, ∑ k ∈ Finset.range K,
      (A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}).indicator (fun _ ↦ ((L₀ + 1 : ℕ) : ℝ≥0∞)) ω ≤
      A.indicator (fun _ ↦ ((2 ^ m : ℕ) : ℝ≥0∞)) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [indicator_of_mem hω]
      have htel : ∀ n, ∑ k ∈ Finset.range n, ((T (k + 1) ω).1 - (T k ω).1) = (T n ω).1 := by
        intro n; induction n with | zero => rfl | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          have : (T n ω).1 ≤ (T (n + 1) ω).1 := self_le_nextCrossIdx X m γ _ ω; omega
      calc ∑ k ∈ Finset.range K, (A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}).indicator
            (fun _ ↦ ((L₀ + 1 : ℕ) : ℝ≥0∞)) ω
          ≤ ∑ k ∈ Finset.range K, (((T (k + 1) ω).1 - (T k ω).1 : ℕ) : ℝ≥0∞) :=
              Finset.sum_le_sum fun k _ ↦ by
                by_cases hk : ω ∈ A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}
                · rw [indicator_of_mem hk]; exact_mod_cast Nat.succ_le_of_lt hk.2
                · rw [indicator_of_notMem hk]; exact zero_le
        _ = ((T K ω).1 : ℝ≥0∞) := by norm_cast; exact htel K
        _ ≤ ((2 ^ m : ℕ) : ℝ≥0∞) := by exact_mod_cast Nat.le_of_lt_succ (T K ω).2
    · simp [hω]
  have hreal : ∑ k ∈ Finset.range K, ((L₀ + 1 : ℕ) : ℝ) *
      P.real (A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}) ≤ ((2 ^ m : ℕ) : ℝ) * P.real A := by
    have hlint := lintegral_mono (μ := P) hsum_pt
    rw [lintegral_finsetSum _ (fun k _ ↦ Measurable.indicator measurable_const (hgm k)),
      lintegral_indicator hAm, setLIntegral_const] at hlint
    simp_rw [lintegral_indicator (hgm _), setLIntegral_const] at hlint
    have ht := ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _)) hlint
    rw [ENNReal.toReal_sum
      (fun _ _ ↦ ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top _ _))] at ht
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, measureReal_def] using ht
  by_contra! hgt_c
  have hlow : (K : ℝ) * ((L₀ + 1 : ℕ) : ℝ) * (c / 2) < ((2 ^ m : ℕ) : ℝ) := by
    have h1 : ∑ _k ∈ Finset.range K, ((L₀ + 1 : ℕ) : ℝ) * (c / 2) <
        ∑ k ∈ Finset.range K, ((L₀ + 1 : ℕ) : ℝ) *
          P.real (A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}) :=
      Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hK_pos.ne') fun k hk ↦
        mul_lt_mul_of_pos_left (by
          let S₁ := A ∩ {ω | (T (k + 1) ω).1 - (T k ω).1 ≤ L₀}
          let S₂ := A ∩ {ω | L₀ < (T (k + 1) ω).1 - (T k ω).1}
          have hsp := (measureReal_mono (μ := P) (fun ω hω ↦
            if hle : (T (k + 1) ω).1 - (T k ω).1 ≤ L₀ then Or.inl ⟨hω, hle⟩
            else Or.inr ⟨hω, not_le.mp hle⟩)).trans (measureReal_union_le S₁ S₂)
          linarith [hgap_k k hk]) (by positivity)
    simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using
      h1.trans_le (hreal.trans (mul_le_of_le_one_right (by positivity) measureReal_le_one))
  have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hcontr : (K : ℝ) * (δ₀ / 2 * (2 : ℝ) ^ m) * (c / 2) < (2 : ℝ) ^ m :=
    (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hL₀_lo (by positivity))
      (half_pos hc)).trans (by simpa using hlow)
  have hK_lt : (K : ℝ) * (c * δ₀ / 4) < 1 := by
    rw [show (K : ℝ) * (δ₀ / 2 * (2 : ℝ) ^ m) * (c / 2) =
      (K : ℝ) * (c * δ₀ / 4) * (2 : ℝ) ^ m by ring] at hcontr; nlinarith
  linarith [(div_lt_iff₀ (by positivity)).mp hK_gt]

private def aldousBadEvent {Ω : Type*} (X : Ω → SkorokhodD01) (a₀ : I) (γ : ℝ)
    (K L₁ m : ℕ) : Set Ω :=
  {ω | dyadicCrossStop X m γ K ω < Fin.last (2 ^ m)} ∪
    (⋃ k ∈ Finset.range K, {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
      dyadicCrossStop X m γ (k + 1) ω < Fin.last (2 ^ m) ∧
      (dyadicCrossStop X m γ (k + 1) ω).1 - (dyadicCrossStop X m γ k ω).1 ≤ L₁}) ∪
    (⋃ k ∈ Finset.range K, {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
      2 ^ m - (dyadicCrossStop X m γ k ω).1 ≤ L₁ ∧
      γ < |X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))|}) ∪
    {ω | nextCrossIdx X m γ (fun _ ↦ dyadicRightIdx m a₀) ω < Fin.last (2 ^ m) ∧
      (nextCrossIdx X m γ (fun _ ↦ dyadicRightIdx m a₀) ω).1 - (dyadicRightIdx m a₀).1 ≤ L₁}

private lemma aldousBadEvent_measurable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01} (hX : Adapted ℱ (fun t ω ↦ X ω t))
    (a₀ : I) (γ : ℝ) (K L₁ m : ℕ) : MeasurableSet (aldousBadEvent X a₀ γ K L₁ m) := by
  have hXm := measurable_of_adapted_skorokhodD01 hX
  have hT := dyadicCrossStop_isStoppingTime hX m γ
  have hU₀ := isStoppingTime_const ℱ (dyadicGrid m (dyadicRightIdx m a₀))
  refine ((((measurable_dyadicStop (hT K)) (measurableSet_Iio : MeasurableSet _)).union
    (Finset.measurableSet_biUnion _ fun k _ ↦ measurableSet_dyadicStop_pair (hT k) (hT (k + 1))
      fun a b ↦ a < Fin.last (2 ^ m) ∧ b < Fin.last (2 ^ m) ∧ b.1 - a.1 ≤ L₁)).union
    (Finset.measurableSet_biUnion _ fun k _ ↦ by
      rw [show {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
          2 ^ m - (dyadicCrossStop X m γ k ω).1 ≤ L₁ ∧
          γ < |X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))|} =
        {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
          2 ^ m - (dyadicCrossStop X m γ k ω).1 ≤ L₁} ∩
        {ω | γ < |X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))|} by ext; simp [and_assoc]]
      exact (measurable_dyadicStop (hT k) (MeasurableSet.of_discrete
        (s := {a : Fin (2 ^ m + 1) | a < Fin.last (2 ^ m) ∧ 2 ^ m - a.1 ≤ L₁}))).inter
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp
          (((SkorokhodD01.measurable_eval 1).comp hXm).sub
            (measurable_eval_dyadicStop hXm (hT k) (dyadicGrid m))))))).union
    (measurableSet_dyadicStop_pair (isStoppingTime_nextCrossIdx hX m γ hU₀) hU₀
      fun a b ↦ a < Fin.last (2 ^ m) ∧ a.1 - b.1 ≤ L₁)

private lemma aldousBadEvent_measureReal_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration I mΩ} {X : Ω → SkorokhodD01}
    (hX : Adapted ℱ (fun t ω ↦ X ω t)) (a₀ : I) {γ η δ₀ δ₁ : ℝ} (hη : 0 < η)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt1 : δ₀ < 1) (hδ₁_pos : 0 < δ₁) (hδ₁_lt1 : δ₁ < 1)
    {K m L₀ L₁ : ℕ} (hK_pos : 0 < K) (hK_gt : 8 / ((η / 2) * δ₀) < (K : ℝ))
    (hL₀_pos : 0 < L₀) (hL₀_lo : δ₀ / 2 * (2 : ℝ) ^ m < ((L₀ + 1 : ℕ) : ℝ))
    (h2L₀_le : (2 * L₀ : ℝ) / (2 : ℝ) ^ m ≤ δ₀) (hL₁_pos : 0 < L₁)
    (h2L₁_le : (2 * L₁ : ℝ) / (2 : ℝ) ^ m ≤ δ₁)
    (hald₀ : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₀ →
        P {ω | γ / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal ((η / 2) / 10))
    (hald₁ : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₁ →
        P {ω | γ / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal (η / (20 * ((K : ℝ) + 1)))) :
    P.real (aldousBadEvent X a₀ γ K L₁ m) ≤ η := by
  let η₁ := η / (20 * ((K : ℝ) + 1)); have hη₁ : 0 < η₁ := by dsimp only [η₁]; positivity
  have hT := dyadicCrossStop_isStoppingTime hX m γ
  have h1 : P.real {ω | dyadicCrossStop X m γ K ω < Fin.last (2 ^ m)} ≤ η / 2 :=
    aldous_crossing_count_le hX (half_pos hη) hδ₀_pos hδ₀_lt1 hK_pos hK_gt hL₀_pos hL₀_lo
      h2L₀_le hald₀
  have hnext : ∀ {S : Ω → Fin (2 ^ m + 1)},
      IsStoppingTime ℱ (fun ω ↦ (dyadicGrid m (S ω) : WithTop I)) →
      P.real {ω | nextCrossIdx X m γ S ω < Fin.last (2 ^ m) ∧
        (nextCrossIdx X m γ S ω).1 - (S ω).1 ≤ L₁} ≤ 5 * η₁ := fun {S} hS ↦ by
    have hsub : {ω | nextCrossIdx X m γ S ω < Fin.last (2 ^ m) ∧
        (nextCrossIdx X m γ S ω).1 - (S ω).1 ≤ L₁} ⊆
        {ω | S ω < Fin.last (2 ^ m) ∧ (nextCrossIdx X m γ S ω).1 - (S ω).1 ≤ L₁ ∧
          γ < |X ω (dyadicGrid m (nextCrossIdx X m γ S ω)) - X ω (dyadicGrid m (S ω))|} :=
      fun ω ⟨hlt1, hdiff⟩ ↦ ⟨(self_le_nextCrossIdx X m γ S ω).trans_lt hlt1, hdiff,
        lt_abs_sub_nextCrossIdx_of_lt_last X m γ S ω hlt1⟩
    exact (measureReal_mono hsub).trans (aldous_gap_bound hX hη₁.le hδ₁_pos hδ₁_lt1 hald₁ hS
      (isStoppingTime_nextCrossIdx hX m γ hS) (fun ω ↦ self_le_nextCrossIdx X m γ S ω)
      hL₁_pos h2L₁_le)
  have h2 : P.real (⋃ k ∈ Finset.range K, {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
      dyadicCrossStop X m γ (k + 1) ω < Fin.last (2 ^ m) ∧
      (dyadicCrossStop X m γ (k + 1) ω).1 - (dyadicCrossStop X m γ k ω).1 ≤ L₁}) ≤
      (K : ℝ) * (5 * η₁) := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hsub : {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
        dyadicCrossStop X m γ (k + 1) ω < Fin.last (2 ^ m) ∧
        (dyadicCrossStop X m γ (k + 1) ω).1 - (dyadicCrossStop X m γ k ω).1 ≤ L₁} ⊆
        {ω | nextCrossIdx X m γ (dyadicCrossStop X m γ k) ω < Fin.last (2 ^ m) ∧
          (nextCrossIdx X m γ (dyadicCrossStop X m γ k) ω).1 -
            (dyadicCrossStop X m γ k ω).1 ≤ L₁} := fun _ ⟨_, h1, hd⟩ ↦ ⟨h1, hd⟩
    exact (measureReal_mono hsub).trans (hnext (hT k))
  have h3 : P.real (⋃ k ∈ Finset.range K, {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
      2 ^ m - (dyadicCrossStop X m γ k ω).1 ≤ L₁ ∧
      γ < |X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))|}) ≤ (K : ℝ) * η₁ := by
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have hL₁_le : (L₁ : ℝ) / (2 : ℝ) ^ m ≤ δ₁ :=
      (div_le_div_of_nonneg_right (by linarith : (L₁ : ℝ) ≤ 2 * L₁) h2m.le).trans h2L₁_le
    let hL₁I : I := ⟨(L₁ : ℝ) / (2 : ℝ) ^ m, by positivity, hL₁_le.trans hδ₁_lt1.le⟩
    have hsub : {ω | dyadicCrossStop X m γ k ω < Fin.last (2 ^ m) ∧
        2 ^ m - (dyadicCrossStop X m γ k ω).1 ≤ L₁ ∧
        γ < |X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))|} ⊆
        {ω | γ / 2 ≤ |X ω (clampStopAdd (dyadicGrid m (dyadicCrossStop X m γ k ω)) hL₁I) -
          X ω (clampStop (dyadicGrid m (dyadicCrossStop X m γ k ω)))|} := by
      rintro ω ⟨_, hdiff, hγ⟩
      have hge1 : (1 : ℝ) ≤ (dyadicGrid m (dyadicCrossStop X m γ k ω) : ℝ) + (hL₁I : ℝ) := by
        rw [dyadicGrid_coe, ← add_div, one_le_div h2m]; exact_mod_cast (by omega)
      have hc1 : clampStopAdd (dyadicGrid m (dyadicCrossStop X m γ k ω)) hL₁I = 1 := by
        ext; rw [clampStopAdd_coe_val, min_eq_left hge1, Set.Icc.coe_one]
      rw [mem_ofPred_eq, hc1, clampStop_coe]
      linarith [abs_nonneg (X ω 1 - X ω (dyadicGrid m (dyadicCrossStop X m γ k ω)))]
    rw [measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub).trans
      (hald₁ _ (hT k) (finite_range_dyadicStop m _) hL₁I hL₁_le))).trans_eq
      (ENNReal.toReal_ofReal hη₁.le)
  have h4 := hnext (isStoppingTime_const ℱ (dyadicGrid m (dyadicRightIdx m a₀)))
  have hsum := (measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add h1 h2)) h3)) h4)
  have hfrac : (6 * (K : ℝ) + 5) / (20 * ((K : ℝ) + 1)) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) zero_lt_two]; linarith
  have h6K : (6 * (K : ℝ) + 5) * η₁ ≤ η / 2 := by
    dsimp only [η₁]
    rw [show (6 * (K : ℝ) + 5) * (η / (20 * ((K : ℝ) + 1))) =
      η * ((6 * (K : ℝ) + 5) / (20 * ((K : ℝ) + 1))) by ring]; nlinarith
  change P.real (aldousBadEvent X a₀ γ K L₁ m) ≤ _ at hsum; linarith

private lemma dyadicRightIdx_gap_lt {m L : ℕ} {δ δ₁ : ℝ} (hδ : δ = δ₁ / 16)
    (h2m : (1 : ℝ) / (2 : ℝ) ^ m < δ₁ / 32) (hL_gt : (δ₁ / 2) * (2 : ℝ) ^ m - 1 < (L : ℝ))
    {s t : I} (hst : s ≤ t) (hdt : (t : ℝ) - (s : ℝ) ≤ 4 * δ) :
    (dyadicRightIdx m t).1 - (dyadicRightIdx m s).1 < L := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdiff : ((dyadicRightIdx m t).1 : ℝ) / (2 : ℝ) ^ m -
      ((dyadicRightIdx m s).1 : ℝ) / (2 : ℝ) ^ m ≤ 4 * δ + 1 / (2 : ℝ) ^ m := by
    change (dyadicRightApprox m t : ℝ) - (dyadicRightApprox m s : ℝ) ≤ _
    have hg1 : (s : ℝ) ≤ (dyadicRightApprox m s : ℝ) := self_le_dyadicRightApprox m s
    have hg2 : (dyadicRightApprox m t : ℝ) ≤ (t : ℝ) + 1 / (2 : ℝ) ^ m := by
      simpa only [one_div, inv_pow] using dyadicRightApprox_le_add m t
    linarith
  have h1 : ((dyadicRightIdx m t).1 : ℝ) - ((dyadicRightIdx m s).1 : ℝ) ≤
      (4 * δ + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m := (div_le_iff₀ h2m_pos).mp (by rwa [sub_div])
  have h2 : (4 * δ + 1 / (2 : ℝ) ^ m) * (2 : ℝ) ^ m = (δ₁ / 4) * (2 : ℝ) ^ m + 1 := by
    rw [hδ]; field_simp [h2m_pos.ne']; ring
  have h3 : 1 < (δ₁ / 32) * (2 : ℝ) ^ m := by
    rw [one_div, inv_lt_iff_one_lt_mul₀' h2m_pos] at h2m; linarith
  have hlt : ((dyadicRightIdx m t).1 : ℝ) - ((dyadicRightIdx m s).1 : ℝ) < (L : ℝ) := by nlinarith
  rw [← Nat.cast_sub (dyadicRightIdx_mono m hst)] at hlt; exact_mod_cast hlt

private lemma tendsto_eval_dyadicRightApprox (f : SkorokhodD01) (s : I) :
    Tendsto (fun m ↦ f (dyadicRightApprox m s)) atTop (𝓝 (f s)) := by
  by_cases hs1 : s < 1
  · exact (f.isCadlag.tendsto_nhdsGT hs1).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_dyadicRightApprox s)
        (Eventually.of_forall fun _ ↦ lt_dyadicRightApprox hs1))
  · obtain rfl : s = 1 := le_antisymm unitInterval.le_one' (not_lt.mp hs1)
    simp [dyadicRightApprox_one]

private lemma eventually_abs_dyadicRightApprox_lt (f : SkorokhodD01) (s : I) {γ : ℝ}
    (hγ : 0 < γ) : ∀ᶠ m in atTop, |f (dyadicRightApprox m s) - f s| < γ / 2 :=
  ((tendsto_eval_dyadicRightApprox f s).eventually (Metric.ball_mem_nhds _ (half_pos hγ))).mono
    fun _ hm ↦ by rwa [Real.dist_eq] at hm

private lemma abs_sub_le_of_dyadicRightApprox {f : SkorokhodD01} {m : ℕ} {a b : I} {γ M : ℝ}
    (ha : |f (dyadicRightApprox m a) - f a| < γ / 2)
    (hb : |f (dyadicRightApprox m b) - f b| < γ / 2)
    (hab : |f (dyadicRightApprox m b) - f (dyadicRightApprox m a)| ≤ M * γ) :
    |f b - f a| ≤ (M + 1) * γ := by
  have := abs_sub_le (f b) (f (dyadicRightApprox m b)) (f a)
  have := abs_sub_le (f (dyadicRightApprox m b)) (f (dyadicRightApprox m a)) (f a)
  rw [abs_sub_comm (f (dyadicRightApprox m b)) (f b)] at hb; linarith

private lemma abs_sub_le_of_crossBlock {Ω : Type*} (X : Ω → SkorokhodD01) (m k : ℕ) (γ : ℝ)
    (ω : Ω) {q₁ q₂ : Fin (2 ^ m + 1)} (h1 : dyadicCrossStop X m γ k ω ≤ q₁) (h12 : q₁ ≤ q₂)
    (h2 : q₂ < dyadicCrossStop X m γ (k + 1) ω) :
    |X ω (dyadicGrid m q₂) - X ω (dyadicGrid m q₁)| ≤ 2 * γ := by
  have ha := abs_sub_le_of_lt_nextCrossIdx X m γ (dyadicCrossStop X m γ k) ω (h1.trans h12) h2
  have hb := abs_sub_le_of_lt_nextCrossIdx X m γ (dyadicCrossStop X m γ k) ω h1 (h12.trans_lt h2)
  have htri := abs_sub_le (X ω (dyadicGrid m q₂))
    (X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))) (X ω (dyadicGrid m q₁))
  rw [abs_sub_comm (X ω (dyadicGrid m (dyadicCrossStop X m γ k ω))) (X ω (dyadicGrid m q₁))]
    at htri
  linarith

private lemma aldous_modulus3_of_good {Ω : Type*} (X : Ω → SkorokhodD01) (ω : Ω)
    {a₀ : I} {γ δ δ₁ : ℝ} {K : ℕ} {L₁ : ℕ → ℕ} (hγ : 0 < γ) (hδ_pos : 0 < δ)
    (hδ : δ = δ₁ / 16) (hL₁_gt : ∀ m, (δ₁ / 2) * (2 : ℝ) ^ m - 1 < (L₁ m : ℝ))
    (hIO : ∀ Pev : ℕ → Prop, (∀ᶠ m in atTop, Pev m) →
      ∃ m, Pev m ∧ (1 : ℝ) / (2 : ℝ) ^ m < δ₁ / 32 ∧ ω ∉ aldousBadEvent X a₀ γ K (L₁ m) m) :
    skorokhodModulus3 (X ω) (3 * δ) ≤ 3 * γ := by
  refine skorokhodModulus3_le (by positivity) fun t₁ t t₂ ht1 ht2 hdt ↦ ?_
  have hev := fun s ↦ eventually_abs_dyadicRightApprox_lt (X ω) s hγ
  obtain ⟨m, ⟨hc1, hcm, hc2⟩, h2m_lt, hm_good⟩ := hIO _ ((hev t₁).and ((hev t).and (hev t₂)))
  simp only [aldousBadEvent, mem_union, mem_ofPred_eq, mem_iUnion, Finset.mem_range, not_or,
    not_exists, not_and, not_lt] at hm_good
  rcases hm_good with ⟨⟨⟨hTK, hgap_k⟩, hgap_end⟩, _⟩
  let T := dyadicCrossStop X m γ
  let p₁ := dyadicRightIdx m t₁; let p := dyadicRightIdx m t; let p₂ := dyadicRightIdx m t₂
  have hp1_le : p₁ ≤ p := dyadicRightIdx_mono m ht1
  have hp_le2 : p ≤ p₂ := dyadicRightIdx_mono m ht2
  have hgap_p : p₂.1 - p₁.1 < L₁ m :=
    dyadicRightIdx_gap_lt hδ h2m_lt (hL₁_gt m) (ht1.trans ht2) (by linarith)
  have hmin_grid : min |X ω (dyadicGrid m p) - X ω (dyadicGrid m p₁)|
      |X ω (dyadicGrid m p₂) - X ω (dyadicGrid m p)| ≤ 2 * γ := by
    have hbr : ∀ n : ℕ, T n ω ≤ p₁ ∨ ∃ k < n, T k ω ≤ p₁ ∧ p₁ < T (k + 1) ω := by
      intro n; induction n with
      | zero => exact Or.inl (Fin.zero_le _)
      | succ n ih =>
        rcases ih with hn | ⟨k, hk, h1, h2⟩
        · exact if hn1 : T (n + 1) ω ≤ p₁ then Or.inl hn1 else
            Or.inr ⟨n, Nat.lt_succ_self _, hn, not_le.mp hn1⟩
        · exact Or.inr ⟨k, hk.trans (Nat.lt_succ_self _), h1, h2⟩
    rcases hbr K with hK_le | ⟨k, _, hk₀_le, hk₁_gt⟩
    · have hp_eq : p = p₁ := le_antisymm (hp_le2.trans ((Fin.le_last _).trans
        ((le_antisymm (Fin.le_last _) hTK) ▸ hK_le))) hp1_le
      simp only [hp_eq, sub_self, abs_zero]; exact (min_le_left _ _).trans (by positivity)
    · by_cases hp_lt : p < T (k + 1) ω
      · exact (min_le_left _ _).trans (abs_sub_le_of_crossBlock X m k γ ω hk₀_le hp1_le hp_lt)
      · have hT1_le_p : T (k + 1) ω ≤ p := not_lt.mp hp_lt
        rcases eq_or_lt_of_le (Fin.le_last (T (k + 1) ω)) with hT1_last | hT1_lt
        · have hp_eq : p = p₂ :=
            le_antisymm hp_le2 ((Fin.le_last _).trans (hT1_last ▸ hT1_le_p))
          simp only [hp_eq, sub_self, abs_zero]; exact (min_le_right _ _).trans (by positivity)
        · have hk1_lt : k + 1 < K := by
            by_contra! hge
            exact absurd (hTK.trans (dyadicCrossStop_mono X m γ hge ω)) (not_le.mpr hT1_lt)
          have hp₂_sub : p₂.1 - (T (k + 1) ω).1 < L₁ m := by
            have : p₁.1 < (T (k + 1) ω).1 := hk₁_gt; omega
          rcases eq_or_lt_of_le (Fin.le_last (T (k + 2) ω)) with hT2_last | hT2_lt
          · by_cases hp₂_lt : p₂ < Fin.last (2 ^ m)
            · exact (min_le_right _ _).trans (abs_sub_le_of_crossBlock X m (k + 1) γ ω
                hT1_le_p hp_le2 (hp₂_lt.trans_eq hT2_last.symm))
            · have hp₂_eq : p₂ = Fin.last (2 ^ m) :=
                le_antisymm (Fin.le_last _) (not_lt.mp hp₂_lt)
              have h1_bd := hgap_end (k + 1) hk1_lt hT1_lt (by
                have h : p₂.1 = 2 ^ m := hp₂_eq ▸ Fin.val_last _
                dsimp only [T] at hp₂_sub; omega)
              have h2_bd : |X ω (dyadicGrid m p) - X ω (dyadicGrid m (T (k + 1) ω))| ≤ γ := by
                by_cases hp_last : p < Fin.last (2 ^ m)
                · exact abs_sub_le_of_lt_nextCrossIdx X m γ (T (k + 1)) ω
                    hT1_le_p (hp_last.trans_eq hT2_last.symm)
                · rw [le_antisymm (Fin.le_last _) (not_lt.mp hp_last), dyadicGrid_last]; exact h1_bd
              have htri := abs_sub_le (X ω 1) (X ω (dyadicGrid m (T (k + 1) ω)))
                (X ω (dyadicGrid m p))
              rw [abs_sub_comm (X ω (dyadicGrid m (T (k + 1) ω))) (X ω (dyadicGrid m p))] at htri
              exact (min_le_right _ _).trans (by rw [hp₂_eq, dyadicGrid_last]; linarith)
          · have hgap2 := not_le.mp (hgap_k (k + 1) hk1_lt hT1_lt hT2_lt)
            change L₁ m < (T (k + 2) ω).1 - (T (k + 1) ω).1 at hgap2
            exact (min_le_right _ _).trans (abs_sub_le_of_crossBlock X m (k + 1) γ ω hT1_le_p
              hp_le2 (show p₂ < T (k + 2) ω by change p₂.1 < (T (k + 2) ω).1; omega))
  rcases min_le_iff.mp hmin_grid with h12 | h12
  · exact (min_le_left _ _).trans
      (by linarith [abs_sub_le_of_dyadicRightApprox (M := 2) hc1 hcm h12])
  · exact (min_le_right _ _).trans
      (by linarith [abs_sub_le_of_dyadicRightApprox (M := 2) hcm hc2 h12])

private lemma aldous_endpoints_of_good {Ω : Type*} (X : Ω → SkorokhodD01) (ω : Ω)
    {a₀ : I} {γ δ δ₁ : ℝ} {K : ℕ} {L₁ : ℕ → ℕ} (hγ : 0 < γ) (hδ_pos : 0 < δ)
    (hδ : δ = δ₁ / 16) (ha₀ : (a₀ : ℝ) = 1 - 4 * δ) (hK_pos : 0 < K)
    (hL₁_gt : ∀ m, (δ₁ / 2) * (2 : ℝ) ^ m - 1 < (L₁ m : ℝ)) (hL₁_lt : ∀ m, L₁ m < 2 ^ m)
    (hIO : ∀ Pev : ℕ → Prop, (∀ᶠ m in atTop, Pev m) →
      ∃ m, Pev m ∧ (1 : ℝ) / (2 : ℝ) ^ m < δ₁ / 32 ∧ ω ∉ aldousBadEvent X a₀ γ K (L₁ m) m) :
    (∀ s : I, (s : ℝ) < 2 * δ → |X ω s - X ω 0| ≤ 3 * γ) ∧
      (∀ s : I, 1 - 4 * δ ≤ (s : ℝ) → s < 1 → |X ω s - X ω a₀| ≤ 3 * γ) := by
  have hev := fun s ↦ eventually_abs_dyadicRightApprox_lt (X ω) s hγ
  refine ⟨fun s hs ↦ ?_, fun s hs_ge hs1 ↦ ?_⟩
  · obtain ⟨m, hcs, h2m_lt, hm_good⟩ := hIO _ (hev s)
    simp only [aldousBadEvent, mem_union, mem_ofPred_eq, mem_iUnion, Finset.mem_range, not_or,
      not_exists, not_and, not_lt] at hm_good
    let p := dyadicRightIdx m s
    have hp_le_L₁ : p.1 ≤ L₁ m := by
      have h := dyadicRightIdx_gap_lt hδ h2m_lt (hL₁_gt m) (unitInterval.nonneg' : 0 ≤ s)
        (by linarith [show ((0 : I) : ℝ) = 0 from rfl])
      have h0 : (dyadicRightIdx m 0).1 = 1 := by
        dsimp only [dyadicRightIdx]
        split_ifs with hlt <;> [simp; exact absurd (zero_lt_one' I) hlt]
      rw [h0] at h; omega
    have hp_lt_T1 : p < dyadicCrossStop X m γ 1 ω := by
      rcases eq_or_lt_of_le (Fin.le_last (dyadicCrossStop X m γ 1 ω)) with hT1 | hT1
      · change p.1 < _; rw [hT1, Fin.val_last]; exact hp_le_L₁.trans_lt (hL₁_lt m)
      · have hgap0' := not_le.mp (hm_good.1.1.2 0 hK_pos (Nat.pow_pos (by decide)) hT1)
        have hT0 : (dyadicCrossStop X m γ 0 ω).1 = 0 := rfl
        change p.1 < _; change L₁ m < (dyadicCrossStop X m γ 1 ω).1 - _ at hgap0'; omega
    have hbd := abs_sub_le_of_lt_nextCrossIdx X m γ (dyadicCrossStop X m γ 0) ω (Fin.zero_le _)
      hp_lt_T1
    rw [show dyadicGrid m (dyadicCrossStop X m γ 0 ω) = 0 by
      ext; simp [dyadicCrossStop, dyadicGrid_coe]] at hbd
    change |X ω (dyadicRightApprox m s) - X ω 0| ≤ γ at hbd
    have := abs_sub_le (X ω s) (X ω (dyadicRightApprox m s)) (X ω 0)
    rw [abs_sub_comm (X ω (dyadicRightApprox m s)) (X ω s)] at hcs; linarith
  · rcases eq_or_lt_of_le (show a₀ ≤ s from Subtype.coe_le_coe.mp (ha₀ ▸ hs_ge)) with rfl | ha₀s
    · simp [hγ.le]
    · have hs_ev : ∀ᶠ m in atTop, dyadicRightApprox m s < 1 := by
        filter_upwards [(tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
          (by norm_num) (by norm_num)).eventually (Iio_mem_nhds (sub_pos.mpr hs1))] with m hm
        change (dyadicRightApprox m s : ℝ) < (1 : I)
        linarith [dyadicRightApprox_le_add m s, hm, show ((1 : I) : ℝ) = 1 from rfl]
      obtain ⟨m, ⟨hcs, hca, hs_lt1⟩, h2m_lt, hm_good⟩ := hIO _ ((hev s).and ((hev a₀).and hs_ev))
      simp only [aldousBadEvent, mem_union, mem_ofPred_eq, mem_iUnion, Finset.mem_range, not_or,
        not_exists, not_and, not_lt] at hm_good
      let p := dyadicRightIdx m s
      have hp_lt_last : p < Fin.last (2 ^ m) := by
        rw [← (strictMono_dyadicGrid m).lt_iff_lt, dyadicGrid_last]; exact hs_lt1
      have hp_sub : p.1 - (dyadicRightIdx m a₀).1 < L₁ m :=
        dyadicRightIdx_gap_lt hδ h2m_lt (hL₁_gt m) ha₀s.le (by rw [ha₀]; linarith [s.2.2])
      have hp_lt_U1 : p < nextCrossIdx X m γ (fun _ ↦ dyadicRightIdx m a₀) ω := by
        rcases eq_or_lt_of_le (Fin.le_last (nextCrossIdx X m γ (fun _ ↦ dyadicRightIdx m a₀) ω))
          with hU1 | hU1
        · exact hp_lt_last.trans_eq hU1.symm
        · have := hm_good.2 hU1; change p.1 < _; omega
      have hbd := abs_sub_le_of_lt_nextCrossIdx X m γ (fun _ ↦ dyadicRightIdx m a₀) ω
        (dyadicRightIdx_mono m ha₀s.le) hp_lt_U1
      change |X ω (dyadicRightApprox m s) - X ω (dyadicRightApprox m a₀)| ≤ γ at hbd
      linarith [abs_sub_le_of_dyadicRightApprox (M := 1) hca hcs (by linarith [hbd])]

private lemma aldous_stepModulus_bound_single {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration I mΩ}
    {X : Ω → SkorokhodD01} (hX : Adapted ℱ (fun t ω ↦ X ω t))
    {ε η δ₀ δ₁ : ℝ} (hε : 0 < ε) (hη : 0 < η)
    (hδ₀_pos : 0 < δ₀) (hδ₀_lt1 : δ₀ < 1) (hδ₁_pos : 0 < δ₁) (hδ₁_lt1 : δ₁ < 1)
    (hald₀ : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₀ →
        P {ω | (ε / 13) / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal ((η / 2) / 10))
    (hald₁ : ∀ (τ : Ω → WithTop I), IsStoppingTime ℱ τ → (Set.range τ).Finite →
      ∀ h : I, (h : ℝ) ≤ δ₁ →
        P {ω | (ε / 13) / 2 ≤ |X ω (clampStopAdd (τ ω) h) - X ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal (η / (20 * ((⌈8 / ((η / 2) * δ₀)⌉₊ + 1 : ℕ) + 1 : ℝ)))) :
    P {ω | ε ≤ skorokhodStepModulus (X ω) (δ₁ / 16)} ≤ ENNReal.ofReal η := by
  let γ : ℝ := ε / 13; let K : ℕ := ⌈8 / ((η / 2) * δ₀)⌉₊ + 1; let δ : ℝ := δ₁ / 16
  have hγ : 0 < γ := by dsimp only [γ]; linarith
  have hK_pos : 0 < K := Nat.succ_pos _
  have hK_gt : 8 / ((η / 2) * δ₀) < (K : ℝ) := by
    have := Nat.le_ceil (8 / ((η / 2) * δ₀)); push_cast [K]; linarith
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_lt4 : δ < 1 / 4 := by dsimp only [δ]; linarith
  have hpow : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (hpow.eventually (Iio_mem_nhds
    (lt_min (by linarith : 0 < δ₀ / 32) (by linarith : 0 < δ₁ / 32)))).exists_forall_of_atTop
  let a₀ : I := ⟨1 - 4 * δ, by linarith, by linarith⟩
  let L₀ (m : ℕ) : ℕ := ⌊(δ₀ / 2) * (2 : ℝ) ^ m⌋₊
  let L₁ (m : ℕ) : ℕ := ⌊(δ₁ / 2) * (2 : ℝ) ^ m⌋₊
  have hm_small : ∀ m ≥ M₀, (1 : ℝ) / (2 : ℝ) ^ m < min (δ₀ / 32) (δ₁ / 32) := fun m hm ↦ by
    simpa only [one_div, inv_pow] using hM₀ m hm
  have hL_pos : ∀ {δ' : ℝ} (m : ℕ),
      (1 : ℝ) / (2 : ℝ) ^ m < δ' / 32 → 0 < ⌊(δ' / 2) * (2 : ℝ) ^ m⌋₊ := fun {δ'} m hm ↦
    Nat.floor_pos.mpr (by rw [div_lt_iff₀ (by positivity)] at hm; linarith)
  have h2L_le : ∀ (δ' : ℝ) (m : ℕ), 0 ≤ δ' →
      (2 * ⌊(δ' / 2) * (2 : ℝ) ^ m⌋₊ : ℝ) / (2 : ℝ) ^ m ≤ δ' := fun δ' m _ ↦ by
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.floor_le (by positivity : 0 ≤ (δ' / 2) * (2 : ℝ) ^ m)]
  have hL₁_gt : ∀ m, (δ₁ / 2) * (2 : ℝ) ^ m - 1 < (L₁ m : ℝ) := fun m ↦ by
    have := Nat.lt_floor_add_one ((δ₁ / 2) * (2 : ℝ) ^ m); dsimp only [L₁]; linarith
  have hL₁_lt : ∀ m, L₁ m < 2 ^ m := fun m ↦ by
    have := Nat.floor_le (by positivity : 0 ≤ (δ₁ / 2) * (2 : ℝ) ^ m)
    have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    exact_mod_cast (by push_cast; nlinarith : ((L₁ m : ℕ) : ℝ) < ((2 ^ m : ℕ) : ℝ))
  let H (n : ℕ) : Set Ω := ⋃ m ≥ M₀ + n, (aldousBadEvent X a₀ γ K (L₁ m) m)ᶜ
  let Good : Set Ω := ⋂ n : ℕ, H n
  have hH_anti : Antitone H := fun _ _ hab ↦
    iUnion₂_mono' fun m hm ↦ ⟨m, (Nat.add_le_add_left hab M₀).trans hm, Subset.rfl⟩
  have hHm : ∀ n, MeasurableSet (H n) := fun n ↦ MeasurableSet.iUnion fun m ↦
    MeasurableSet.iUnion fun _ ↦ (aldousBadEvent_measurable hX a₀ γ K (L₁ m) m).compl
  have hGood_prob : P Goodᶜ ≤ ENNReal.ofReal η := by
    have hlim := tendsto_measure_iInter_atTop (μ := P)
      (fun n ↦ (hHm n).nullMeasurableSet) hH_anti ⟨0, measure_ne_top P (H 0)⟩
    have hge : 1 - ENNReal.ofReal η ≤ P Good := ge_of_tendsto hlim <|
      Eventually.of_forall fun n ↦ by
        have hm := Nat.le_add_right M₀ n
        have hbad : P (aldousBadEvent X a₀ γ K (L₁ (M₀ + n)) (M₀ + n)) ≤ ENNReal.ofReal η := by
          rw [← ofReal_measureReal]
          exact ENNReal.ofReal_le_ofReal (aldousBadEvent_measureReal_le hX a₀ hη hδ₀_pos hδ₀_lt1
            hδ₁_pos hδ₁_lt1 hK_pos hK_gt
            (hL_pos (M₀ + n) ((hm_small (M₀ + n) hm).trans_le (min_le_left _ _)))
            (by push_cast [L₀]; exact Nat.lt_floor_add_one _) (h2L_le δ₀ (M₀ + n) hδ₀_pos.le)
            (hL_pos (M₀ + n) ((hm_small (M₀ + n) hm).trans_le (min_le_right _ _)))
            (h2L_le δ₁ (M₀ + n) hδ₁_pos.le) hald₀ hald₁)
        have hcomp : P (aldousBadEvent X a₀ γ K (L₁ (M₀ + n)) (M₀ + n))ᶜ =
            1 - P (aldousBadEvent X a₀ γ K (L₁ (M₀ + n)) (M₀ + n)) := by
          rw [measure_compl (aldousBadEvent_measurable hX a₀ γ K (L₁ (M₀ + n)) (M₀ + n))
            (measure_ne_top _ _), measure_univ]
        exact (tsub_le_tsub_left hbad 1).trans (hcomp.symm ▸
          measure_mono (subset_iUnion₂_of_subset (M₀ + n) le_rfl Subset.rfl))
    rw [measure_compl (MeasurableSet.iInter hHm) (measure_ne_top _ _), measure_univ]
    exact tsub_le_iff_tsub_le.mp hge
  refine (measure_mono (t := Goodᶜ) fun ω hω hωG ↦ ?_).trans hGood_prob
  have hIO : ∀ Pev : ℕ → Prop, (∀ᶠ m in atTop, Pev m) →
      ∃ m, Pev m ∧ (1 : ℝ) / (2 : ℝ) ^ m < δ₁ / 32 ∧ ω ∉ aldousBadEvent X a₀ γ K (L₁ m) m :=
    fun Pev hPev ↦ by
      obtain ⟨N, hN⟩ := hPev.exists_forall_of_atTop
      obtain ⟨m, hm, hmG⟩ := mem_iUnion₂.mp (mem_iInter.mp hωG N)
      exact ⟨m, hN m (by omega), (hm_small m (by omega)).trans_le (min_le_right _ _), hmG⟩
  have hw3 := aldous_modulus3_of_good X ω hγ hδ_pos rfl hL₁_gt hIO
  obtain ⟨h0, h1⟩ := aldous_endpoints_of_good X ω hγ hδ_pos rfl rfl hK_pos hL₁_gt hL₁_lt hIO
  have hstep := skorokhodStepModulus_le_of_skorokhodModulus3 (X ω) hδ_pos hδ_lt4
    (by positivity) hw3 h0 h1
  have hω' : ε ≤ skorokhodStepModulus (X ω) δ := hω; dsimp only [γ] at hstep; linarith

private lemma exists_mem_Ico_of_partition {k : ℕ} {t : Fin (k + 2) → I}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last (k + 1)) = 1) {s : I} (hs : s < 1) :
    ∃ j : Fin (k + 1), t j.castSucc ≤ s ∧ s < t j.succ := by
  let S := Finset.univ.filter fun i : Fin (k + 2) ↦ t i ≤ s
  have hSne : S.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.symm ▸ s.2.1⟩⟩
  let i := S.max' hSne
  have hi_le : t i ≤ s := (Finset.mem_filter.mp (Finset.max'_mem S hSne)).2
  have hi_lt : i.1 < k + 1 := by
    by_contra! hge
    have hi_last : i = Fin.last (k + 1) := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) hge)
    rw [hi_last, ht1] at hi_le; exact absurd (hi_le.trans_lt hs) (lt_irrefl _)
  refine ⟨⟨i.1, hi_lt⟩, hi_le, ?_⟩
  by_contra! hle
  exact absurd (Finset.le_max' S _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩))
    (not_le.mpr (Nat.lt_succ_self i.1))

/-- Every compact set in `SkorokhodD01` has uniformly vanishing step-partition modulus. -/
theorem exists_skorokhodStepModulus_lt_of_isCompact {K : Set SkorokhodD01}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ f ∈ K, skorokhodStepModulus f δ < ε := by
  have hpt : ∀ f : SkorokhodD01, ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ skorokhodStepModulus f δ < ε :=
    fun f ↦ by
    obtain ⟨k, t, ht0, ht1, ht_mono, hosc⟩ := SkorokhodD01.exists_osc_partition f (half_pos hε)
    let m : ℝ := Finset.univ.inf' Finset.univ_nonempty
      fun j : Fin (k + 1) ↦ (t j.succ : ℝ) - (t j.castSucc : ℝ)
    have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦
      sub_pos.mpr (ht_mono j.castSucc_lt_succ)
    refine ⟨min (1 / 2) (m / 2), lt_min (by norm_num) (half_pos hm_pos),
      (min_le_left _ _).trans_lt (by norm_num), (skorokhodStepModulus_le_of_partition
        (half_pos hε).le ht0 ht1 (fun j ↦ (min_le_right _ _).trans_lt
          (lt_of_lt_of_le (half_lt_self hm_pos) (Finset.inf'_le _ (Finset.mem_univ j))))
        (fun j u v hu1 hu2 hv1 hv2 ↦ (hosc j u v hu1 hu2 hv1 hv2).le)).trans_lt
          (half_lt_self hε)⟩
  choose δf hδf_pos hδf_lt1 hδf_mod using hpt
  obtain ⟨s, hs_sub⟩ := hK.elim_finite_subcover
    (fun f : SkorokhodD01 ↦ {g : SkorokhodD01 | skorokhodStepModulus g (δf f) < ε})
    (fun f ↦ isOpen_skorokhodStepModulus_lt (hδf_lt1 f) ε)
    (fun f _ ↦ mem_iUnion.mpr ⟨f, hδf_mod f⟩)
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨1 / 2, by norm_num, by norm_num, fun f hf ↦ by exfalso; simpa using hs_sub hf⟩
  · refine ⟨s.inf' hs_ne δf, (Finset.lt_inf'_iff hs_ne).mpr fun f _ ↦ hδf_pos f,
      (Finset.inf'_le _ hs_ne.choose_spec).trans_lt (hδf_lt1 _), fun g hg ↦ ?_⟩
    obtain ⟨f, hf, hgf⟩ := mem_iUnion₂.mp (hs_sub hg)
    exact (skorokhodStepModulus_mono g (Finset.inf'_le _ hf)).trans_lt hgf

private lemma supAbs_tail_of_dense_tight_and_stepModulus {ι : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → SkorokhodD01}
    (hXm : ∀ i, Measurable (X i)) {D : Set I} (hD_dense : Dense D) (hD_one : (1 : I) ∈ D)
    (hmar : ∀ t ∈ D, IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ X i ω t)))
    (hmod1 : ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ i, P i {ω | 1 ≤ skorokhodStepModulus (X i ω) δ} ≤ η) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ M : ℝ, 0 ≤ M ∧
      ∀ i, ((P i).map (X i)) {f : SkorokhodD01 | M < supAbsFunctional f} ≤ η := by
  intro η hη; rcases eq_or_ne η ⊤ with rfl | _; · exact ⟨0, le_rfl, fun _ ↦ le_top⟩
  have hη2_pos : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  obtain ⟨δ, hδ_pos, hδ_lt1, hδ_le⟩ := hmod1 (η / 2) hη2_pos
  let N : ℕ := ⌊2 / δ⌋₊ + 1
  have h2_div_N : (2 : ℝ) / (N : ℝ) < δ := (div_lt_iff₀ (by positivity)).mpr
    (((div_lt_iff₀' hδ_pos).mp (Nat.lt_floor_add_one (2 / δ))).trans_eq (by push_cast [N]; rfl))
  have hpt_dense : ∀ k : Fin N, ∃ d ∈ D,
      (k.1 : ℝ) / (N : ℝ) < (d : ℝ) ∧ (d : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ) := fun k ↦ by
    let U : Set I := Subtype.val ⁻¹' Ioo ((k.1 : ℝ) / (N : ℝ)) (((k.1 + 1 : ℕ) : ℝ) / (N : ℝ))
    have hk : (k.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt k.2
    have hU_ne : U.Nonempty := ⟨⟨((k.1 : ℝ) + 1 / 2) / (N : ℝ), by positivity,
      (div_le_one (by positivity)).mpr (by linarith)⟩,
      div_lt_div_of_pos_right (by linarith) (by positivity), by
        change ((k.1 : ℝ) + 1 / 2) / (N : ℝ) < ((k.1 + 1 : ℕ) : ℝ) / (N : ℝ); push_cast
        exact div_lt_div_of_pos_right (by linarith) (by positivity)⟩
    obtain ⟨d, hdU, hdD⟩ :=
      hD_dense.inter_open_nonempty U (isOpen_Ioo.preimage continuous_subtype_val) hU_ne
    exact ⟨d, hdD, hdU.1, hdU.2⟩
  choose d hd_mem hd_gt hd_lt using hpt_dense
  let F : Finset I := insert (1 : I) (Finset.image d Finset.univ)
  have hF_ne : F.Nonempty := Finset.insert_nonempty _ _
  have htol_pos : 0 < (η / 2) / (F.card : ℝ≥0∞) :=
    ENNReal.div_pos hη2_pos.ne' (ENNReal.natCast_ne_top _)
  have hmar_bd : ∀ t ∈ F, ∃ Mt : ℝ, 0 ≤ Mt ∧
      ∀ i, P i {ω | Mt < |X i ω t|} ≤ (η / 2) / (F.card : ℝ≥0∞) := fun t ht ↦ by
    have htD : t ∈ D := (Finset.mem_insert.mp ht).elim (fun h ↦ h ▸ hD_one)
      fun h ↦ let ⟨k, _, hk⟩ := Finset.mem_image.mp h; hk ▸ hd_mem k
    obtain ⟨K, hK_cpt, hK_le⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
      (hmar t htD)) ((η / 2) / (F.card : ℝ≥0∞)) htol_pos
    obtain ⟨Mt, hMt⟩ := hK_cpt.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max Mt 0, le_max_right _ _,
      fun i ↦ (measure_mono (t := (fun ω ↦ X i ω t) ⁻¹' Kᶜ) fun ω hω hK ↦ ?_).trans ?_⟩
    · have hbd := hMt hK; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hbd
      exact not_lt_of_ge (hbd.trans (le_max_left _ _)) hω
    · change P i (((fun f : SkorokhodD01 ↦ f t) ∘ X i) ⁻¹' Kᶜ) ≤ _
      rw [← Measure.map_apply ((SkorokhodD01.measurable_eval t).comp (hXm i))
        hK_cpt.measurableSet.compl]
      exact hK_le _ (Set.mem_range_self i)
  choose Mt hMt_nonneg hMt_le using fun t : F ↦ hmar_bd t.1 t.2
  let M₀ : ℝ := F.attach.sup' (Finset.attach_nonempty_iff.mpr hF_ne) Mt
  have hM₀_nonneg : 0 ≤ M₀ := (hMt_nonneg ⟨1, Finset.mem_insert_self _ _⟩).trans
    (Finset.le_sup' Mt (Finset.mem_attach _ _))
  refine ⟨M₀ + 1, by linarith, fun i ↦ ?_⟩
  rw [Measure.map_apply (hXm i)
    (isOpen_lt continuous_const continuous_supAbsFunctional).measurableSet]
  have hsub : {ω | M₀ + 1 < supAbsFunctional (X i ω)} ⊆
      {ω | 1 ≤ skorokhodStepModulus (X i ω) δ} ∪ ⋃ t ∈ F, {ω | M₀ < |X i ω t|} := by
    intro ω hω; by_contra hnot
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_le, not_exists, not_lt] at hnot
    rcases hnot with ⟨hmod_lt, hF_le⟩
    refine not_lt_of_ge (supAbsFunctional_le fun s ↦ ?_) hω
    rcases eq_or_lt_of_le s.2.2 with hs1 | hs1
    · obtain rfl : s = 1 := Subtype.ext hs1; linarith [hF_le 1 (Finset.mem_insert_self _ _)]
    · obtain ⟨k, t, ht0, ht1, hgap, hosc⟩ :=
        exists_partition_of_skorokhodStepModulus_lt hδ_lt1 hmod_lt
      obtain ⟨j, hj1, hj2⟩ := exists_mem_Ico_of_partition ht0 ht1 hs1
      let m : ℕ := ⌊(N : ℝ) * (t j.castSucc : ℝ)⌋₊ + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hm_gt : (t j.castSucc : ℝ) < (m : ℝ) / (N : ℝ) := by
        rw [lt_div_iff₀ hN_pos, mul_comm]
        exact (Nat.lt_floor_add_one _).trans_eq (by push_cast [m]; rfl)
      have hm_le : (m : ℝ) / (N : ℝ) ≤ (t j.castSucc : ℝ) + 1 / (N : ℝ) := by
        rw [div_le_iff₀ hN_pos, add_mul, one_div_mul_cancel hN_pos.ne']
        push_cast [m]; linarith [Nat.floor_le (mul_nonneg hN_pos.le (t j.castSucc).2.1)]
      have hm1_lt : ((m + 1 : ℕ) : ℝ) / (N : ℝ) < (t j.succ : ℝ) := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (N : ℝ) = (m : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
          push_cast; ring
        have h2 : (2 : ℝ) / (N : ℝ) = 1 / (N : ℝ) + 1 / (N : ℝ) := by ring
        linarith [hgap j]
      have hm_lt_N : m < N := by
        have h1 : ((m + 1 : ℕ) : ℝ) / (N : ℝ) < 1 := hm1_lt.trans_le (t j.succ).2.2
        rw [div_lt_one hN_pos] at h1; push_cast at h1; exact_mod_cast (by linarith : (m : ℝ) < N)
      let k₀ : Fin N := ⟨m, hm_lt_N⟩
      have hosc' := hosc j s (d k₀) hj1 hj2 (hm_gt.trans (hd_gt k₀)).le ((hd_lt k₀).trans hm1_lt)
      have hd_bd := hF_le (d k₀)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem d (Finset.mem_univ k₀)))
      have htri := abs_sub_le (X i ω s) (X i ω (d k₀)) 0; simp only [sub_zero] at htri; linarith
  calc P i {ω | M₀ + 1 < supAbsFunctional (X i ω)}
      ≤ P i {ω | 1 ≤ skorokhodStepModulus (X i ω) δ} + ∑ t ∈ F, P i {ω | M₀ < |X i ω t|} :=
          (measure_mono hsub).trans ((measure_union_le _ _).trans
            (add_le_add le_rfl (measure_biUnion_finset_le _ _)))
    _ ≤ η / 2 + ∑ t ∈ F.attach, P i {ω | Mt t < |X i ω t.1|} := by
          refine add_le_add (hδ_le i) ?_
          rw [← Finset.sum_attach F]
          exact Finset.sum_le_sum fun t _ ↦ measure_mono fun ω hω ↦
            lt_of_le_of_lt (Finset.le_sup' Mt (Finset.mem_attach _ t)) hω
    _ ≤ η / 2 + ∑ _t ∈ F.attach, (η / 2) / (F.card : ℝ≥0∞) :=
          add_le_add le_rfl (Finset.sum_le_sum fun t _ ↦ hMt_le t i)
    _ = η := by
          simp only [Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
          rw [ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hF_ne.card_pos.ne')
            (ENNReal.natCast_ne_top _), ENNReal.add_halves]

private lemma isTightMeasureSet_skorokhodD01_of_stepModulus_le {ι : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → SkorokhodD01}
    (hXm : ∀ i, Measurable (X i)) {D : Set I} (hD_dense : Dense D) (hD_one : (1 : I) ∈ D)
    (hmar : ∀ t ∈ D, IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ X i ω t)))
    (hmod_P : ∀ ε > 0, ∀ η : ℝ≥0∞, 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ i, P i {ω | ε ≤ skorokhodStepModulus (X i ω) δ} ≤ η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  refine isTightMeasureSet_skorokhodD01_of_modulus (fun η hη ↦ ?_) (fun ε hε η hη ↦ ?_)
  · obtain ⟨M, hM0, hM⟩ := supAbs_tail_of_dense_tight_and_stepModulus hXm hD_dense hD_one hmar
      (hmod_P 1 zero_lt_one) η hη
    exact ⟨M, hM0, by rintro _ ⟨i, rfl⟩; exact hM i⟩
  · obtain ⟨δ, hδ0, hδ1, hbd⟩ := hmod_P ε hε η hη
    exact ⟨δ, hδ0, hδ1, by
      rintro _ ⟨i, rfl⟩
      rw [Measure.map_apply (hXm i) (isClosed_skorokhodStepModulus_ge hδ1 ε).measurableSet]
      exact hbd i⟩

private lemma exists_real_pos_ofReal_le {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r ≤ η := by
  refine ⟨(min η 1).toReal / 2, half_pos (ENNReal.toReal_pos (lt_min hη zero_lt_one).ne'
    (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))),
    (ENNReal.ofReal_le_ofReal (half_le_self ENNReal.toReal_nonneg)).trans ?_⟩
  rw [ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _))]
  exact min_le_left _ _

/-- **Aldous's tightness criterion (finite-range stopping times)**: an adapted family of
càdlàg processes in `SkorokhodD01` is tight if its one-dimensional marginals are tight on a
dense subset containing `1` and increments over bounded finite-range stopping-time intervals
vanish uniformly in probability. -/
theorem aldous_isTightMeasureSet_skorokhodD01 {ι : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : ∀ i, Filtration I (mΩ i)}
    {X : ∀ i, Ω i → SkorokhodD01} (hX : ∀ i, Adapted (ℱ i) (fun t ω ↦ X i ω t))
    {D : Set I} (hD_dense : Dense D) (hD_one : (1 : I) ∈ D)
    (hmar : ∀ t ∈ D, IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ X i ω t)))
    (hald : ∀ ε > 0, ∀ η > 0, ∃ δ₀ > 0, ∀ i,
      ∀ (τ : Ω i → WithTop I), IsStoppingTime (ℱ i) τ → (Set.range τ).Finite →
        ∀ h : I, (h : ℝ) ≤ δ₀ →
          P i {ω | ε ≤ |X i ω (clampStopAdd (τ ω) h) - X i ω (clampStop (τ ω))|} ≤
            ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) := by
  refine isTightMeasureSet_skorokhodD01_of_stepModulus_le
    (fun i ↦ measurable_of_adapted_skorokhodD01 (hX i)) hD_dense hD_one hmar fun ε hε η hη ↦ ?_
  obtain ⟨r, hr_pos, hr_le⟩ := exists_real_pos_ofReal_le hη
  obtain ⟨δ₀_raw, hδ₀_raw, hald₀⟩ :=
    hald ((ε / 13) / 2) (by linarith) ((r / 2) / 10) (by positivity)
  let δ₀ := min δ₀_raw (1 / 2)
  obtain ⟨δ₁_raw, hδ₁_raw, hald₁⟩ := hald ((ε / 13) / 2) (by linarith)
    (r / (20 * ((⌈8 / ((r / 2) * δ₀)⌉₊ + 1 : ℕ) + 1 : ℝ))) (by positivity)
  let δ₁ := min δ₁_raw (1 / 2)
  refine ⟨δ₁ / 16, div_pos (lt_min hδ₁_raw (by norm_num)) (by norm_num),
    by linarith [min_le_right δ₁_raw (1 / 2)], fun i ↦ (aldous_stepModulus_bound_single (hX i) hε
      hr_pos (lt_min hδ₀_raw (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
      (lt_min hδ₁_raw (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num))
      (fun τ hτ hfin h hh ↦ hald₀ i τ hτ hfin h (hh.trans (min_le_left _ _)))
      (fun τ hτ hfin h hh ↦ hald₁ i τ hτ hfin h (hh.trans (min_le_left _ _)))).trans hr_le⟩

/-- **Aldous's tightness criterion**: an adapted family of càdlàg processes in `SkorokhodD01`
is tight if its one-dimensional marginals are tight on a dense subset containing `1` and its
increments at stopping times satisfy Aldous's stochastic continuity condition. -/
theorem isTight_of_aldous {ι : Type*} {Ω : ι → Type*}
    {mΩ : ∀ i, MeasurableSpace (Ω i)} {P : ∀ i, Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] {ℱ : ∀ i, Filtration I (mΩ i)}
    {X : ∀ i, Ω i → SkorokhodD01} (hX : ∀ i, Adapted (ℱ i) (fun t ω ↦ X i ω t))
    {D : Set I} (hD_dense : Dense D) (hD_one : (1 : I) ∈ D)
    (hmar : ∀ t ∈ D, IsTightMeasureSet (Set.range fun i ↦ (P i).map (fun ω ↦ X i ω t)))
    (hald : ∀ ε > 0, ∀ η > 0, ∃ δ₀ > 0, ∀ i,
      ∀ (τ : Ω i → WithTop I), IsStoppingTime (ℱ i) τ → ∀ h : I, (h : ℝ) ≤ δ₀ →
        P i {ω | ε ≤ |X i ω (clampStopAdd (τ ω) h) - X i ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun i ↦ (P i).map (X i)) :=
  aldous_isTightMeasureSet_skorokhodD01 hX hD_dense hD_one hmar
    fun ε hε η hη ↦ let ⟨δ₀, hδ₀, hbd⟩ := hald ε hε η hη; ⟨δ₀, hδ₀, fun i τ hτ _ ↦ hbd i τ hτ⟩

/-- **Eventual Aldous tightness criterion**: for sequences of processes in `SkorokhodD01`, it
suffices that the stopping-time continuity estimate holds for all sufficiently large `n ≥ N₀`. -/
theorem aldous_isTightMeasureSet_skorokhodD01_eventually {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {ℱ : ∀ n, Filtration I (mΩ n)}
    {X : ∀ n, Ω n → SkorokhodD01} (hX : ∀ n, Adapted (ℱ n) (fun t ω ↦ X n ω t))
    {D : Set I} (hD_dense : Dense D) (hD_one : (1 : I) ∈ D)
    (hmar : ∀ t ∈ D, IsTightMeasureSet (Set.range fun n ↦ (P n).map (fun ω ↦ X n ω t)))
    (hald : ∀ ε > 0, ∀ η > 0, ∃ δ₀ > 0, ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ (τ : Ω n → WithTop I), IsStoppingTime (ℱ n) τ → ∀ h : I, (h : ℝ) ≤ δ₀ →
        P n {ω | ε ≤ |X n ω (clampStopAdd (τ ω) h) - X n ω (clampStop (τ ω))|} ≤
          ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun n ↦ (P n).map (X n)) := by
  have hXm : ∀ n, Measurable (X n) := fun n ↦ measurable_of_adapted_skorokhodD01 (hX n)
  have htight_prefix : ∀ N : ℕ,
      IsTightMeasureSet ((fun n ↦ (P n).map (X n)) '' {n : ℕ | n < N}) := by
    intro N; induction N with
    | zero =>
      refine (isTightMeasureSet_singleton (μ := Measure.dirac (0 : SkorokhodD01))).subset ?_
      rintro _ ⟨n, hn, _⟩; exact absurd hn (Nat.not_lt_zero _)
    | succ N ih =>
      let _ : IsProbabilityMeasure ((P N).map (X N)) :=
        (Measure.isProbabilityMeasure_map_iff (hXm N).aemeasurable).mpr inferInstance
      exact (isTightMeasureSet_singleton.union ih).subset fun _ ⟨n, hn, hm⟩ ↦
        (Nat.lt_succ_iff_lt_or_eq.mp hn).elim (fun hlt ↦ Or.inr ⟨n, hlt, hm⟩)
          (fun heq ↦ Or.inl (by subst heq hm; exact Set.mem_singleton _))
  refine isTightMeasureSet_skorokhodD01_of_stepModulus_le hXm hD_dense hD_one hmar
    fun ε hε η hη ↦ ?_
  obtain ⟨r, hr_pos, hr_le⟩ := exists_real_pos_ofReal_le hη
  obtain ⟨δ₀_raw, hδ₀_raw, N_a, h_a⟩ :=
    hald ((ε / 13) / 2) (by linarith) ((r / 2) / 10) (by positivity)
  let δ₀ := min δ₀_raw (1 / 2)
  obtain ⟨δ₁_raw, hδ₁_raw, N_b, h_b⟩ := hald ((ε / 13) / 2) (by linarith)
    (r / (20 * ((⌈8 / ((r / 2) * δ₀)⌉₊ + 1 : ℕ) + 1 : ℝ))) (by positivity)
  let δ₁ := min δ₁_raw (1 / 2); have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_raw (by norm_num)
  obtain ⟨K, hK_cpt, hK_le⟩ := (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (htight_prefix (max N_a N_b))) η hη
  obtain ⟨δ_h, hδ_h0, hδ_h1, hδ_h⟩ := exists_skorokhodStepModulus_lt_of_isCompact hK_cpt hε
  refine ⟨min δ_h (δ₁ / 16), lt_min hδ_h0 (div_pos hδ₁_pos (by norm_num)),
    (min_le_left _ _).trans_lt hδ_h1, fun n ↦ ?_⟩
  rcases lt_or_ge n (max N_a N_b) with hn | hn
  · refine (measure_mono (t := (X n) ⁻¹' Kᶜ) fun ω hω hmemK ↦ not_lt_of_ge (LE.le.trans hω
      (skorokhodStepModulus_mono (X n ω) (min_le_left _ _))) (hδ_h _ hmemK)).trans ?_
    rw [← Measure.map_apply (hXm n) hK_cpt.measurableSet.compl]; exact hK_le _ ⟨n, hn, rfl⟩
  · refine (measure_mono (t := {ω | ε ≤ skorokhodStepModulus (X n ω) (δ₁ / 16)}) fun ω hω ↦
      LE.le.trans hω (skorokhodStepModulus_mono (X n ω) (min_le_right _ _))).trans
      ((aldous_stepModulus_bound_single (hX n) hε hr_pos (lt_min hδ₀_raw (by norm_num))
      ((min_le_right _ _).trans_lt (by norm_num)) hδ₁_pos
      ((min_le_right _ _).trans_lt (by norm_num))
      (fun τ hτ _ h hh ↦ h_a n ((le_max_left _ _).trans hn) τ hτ h (hh.trans (min_le_left _ _)))
      (fun τ hτ _ h hh ↦ h_b n ((le_max_right _ _).trans hn) τ hτ h
        (hh.trans (min_le_left _ _)))).trans hr_le)

end AldousTightness

/-! ### Section 2: Lévy–Khintchine Process Bridge -/

section LevyKhintchineBridge

/-- Every càdlàg Lévy process on `EuclideanSpace ℝ (Fin d)` corresponds to a unique Lévy triplet
`τ` for which it satisfies `IsLevyTripletProcess τ`. -/
theorem isLevyTripletProcess_of_isLevyProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X) :
    ∃! τ : LevyTriplet d, IsLevyTripletProcess τ (fun s : ℝ≥0 ↦ X s) P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  obtain ⟨τ, hτ, hτ_uniq⟩ := existsUnique_levyTriplet_of_isLevyProcess hX
  refine ⟨τ, (isLevyTripletProcess_iff τ (fun s : ℝ≥0 ↦ X s) P).mpr
      ⟨hX.isLevyProcessInProb.ae_zero, hX.hasIndepIncrements, hX.isCadlag,
      fun t ↦ ⟨(hX.measurable_eval t.2).aemeasurable, hτ t⟩, fun s t ↦ ?_⟩,
    fun τ' hτ' ↦ hτ_uniq τ' fun s ↦ (hτ'.hasLaw s).map_eq⟩
  refine ⟨((hX.measurable_eval (s + t : ℝ≥0).coe_nonneg).sub
        (hX.measurable_eval s.coe_nonneg)).aemeasurable, ?_⟩
  have hmap :=
    hX.map_sub_eq s.coe_nonneg
      (show (s : ℝ) ≤ (s + t : ℝ≥0) from by exact_mod_cast le_self_add)
  have hsub : ((s + t : ℝ≥0) : ℝ) - (s : ℝ) = (t : ℝ) := by rw [NNReal.coe_add]; ring
  rw [hsub, hτ t] at hmap
  exact hmap

/-- The characteristic function of a càdlàg Lévy process at time `t ≥ 0` is `exp (t * ψ_τ ξ)`,
where `τ` is the canonical Lévy triplet determined by the time-`1` marginal law. -/
theorem IsLevyProcess.charFun_eq_exp_mul {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} (hX : IsLevyProcess P X)
    {τ : LevyTriplet d} (hτ : P.map (X 1) = levyKhintchineSemigroup τ 1)
    {t : ℝ} (ht : 0 ≤ t) (ξ : EuclideanSpace ℝ (Fin d)) :
    charFun (P.map (X t)) ξ = Complex.exp ((t : ℂ) * levyKhintchineExponent τ ξ) := by
  obtain ⟨τ₀, hτ₀, _⟩ := existsUnique_levyTriplet_of_isLevyProcess hX
  have h1 : levyKhintchineSemigroup τ₀ 1 = levyKhintchineSemigroup τ 1 := (hτ₀ 1).symm.trans hτ
  have hτeq : τ₀ = τ :=
    (ofInfinitelyDivisible_levyKhintchineSemigroup_one τ₀).symm.trans
      (ofInfinitelyDivisible_eq (isInfinitelyDivisible_levyKhintchineSemigroup τ₀ 1) h1)
  let t' : ℝ≥0 := t.toNNReal
  have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht
  have hmap : P.map (X t) = levyKhintchineSemigroup τ t' := by
    simpa [ht', hτeq] using hτ₀ t'
  rw [hmap, charFun_levyKhintchineSemigroup, ht']

/-- Conversely, a càdlàg `IsLevyTripletProcess` starting at `0` with measurable marginals and
independent increments is a càdlàg Lévy process `IsLevyProcess`. -/
theorem isLevyProcess_of_isLevyTripletProcess {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : LevyTriplet d}
    (hX : IsLevyTripletProcess τ (fun s : ℝ≥0 ↦ X s) P)
    (hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t))
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω)) (h0 : ∀ ω, X 0 ω = 0) :
    IsLevyProcess P X := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  refine ⟨⟨this, hmeas, ae_of_all _ h0, hind, fun s t hs hst ↦ ?_, fun t ht ε hε ↦ ?_⟩,
    hcad, h0⟩
  · let s' : ℝ≥0 := s.toNNReal; let δ : ℝ≥0 := (t - s).toNNReal
    have hs' : (s' : ℝ) = s := Real.coe_toNNReal s hs
    have hδ : (δ : ℝ) = t - s := Real.coe_toNNReal (t - s) (sub_nonneg.mpr hst)
    have hsum : ((s' + δ : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_add, hs', hδ]; ring
    have hlaw1 := (hX.hasLaw_increment s' δ).map_eq
    have hlaw2 := (hX.hasLaw δ).map_eq
    rw [hsum, hs'] at hlaw1
    rw [hδ] at hlaw2
    exact hlaw1.trans hlaw2.symm
  · rw [Filter.tendsto_iff_seq_tendsto]
    intro s hs_lim
    have hs_mem : ∀ᶠ n in atTop, 0 ≤ s n := (tendsto_nhdsWithin_iff.mp hs_lim).2
    have hs_tend : Tendsto s atTop (𝓝 t) := (tendsto_nhdsWithin_iff.mp hs_lim).1
    let δ : ℕ → ℝ≥0 := fun n ↦ |s n - t|.toNNReal
    have hδ_coe : ∀ n, (δ n : ℝ) = |s n - t| := fun n ↦ Real.coe_toNNReal _ (abs_nonneg _)
    let Y : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
      fun n ω ↦ if t ≤ s n then X (s n) ω - X t ω else X t ω - X (s n) ω
    have hYn : ∀ᶠ n in atTop, HasLaw (Y n) (levyKhintchineSemigroup τ (δ n)) P := by
      filter_upwards [hs_mem] with n hsn
      let t' : ℝ≥0 := t.toNNReal; have ht' : (t' : ℝ) = t := Real.coe_toNNReal t ht
      let sn' : ℝ≥0 := (s n).toNNReal
      have hsn' : (sn' : ℝ) = s n := Real.coe_toNNReal (s n) hsn
      by_cases hts : t ≤ s n
      · have hsum : ((t' + δ n : ℝ≥0) : ℝ) = s n := by
          rw [NNReal.coe_add, ht', hδ_coe, abs_of_nonneg (sub_nonneg.mpr hts)]; ring
        have hinc := hX.hasLaw_increment t' (δ n)
        rw [hsum, ht'] at hinc
        simpa only [Y, hts, ↓reduceIte] using hinc
      · have hsum : ((sn' + δ n : ℝ≥0) : ℝ) = t := by
          rw [NNReal.coe_add, hsn', hδ_coe, abs_of_neg (sub_neg.mpr (not_le.mp hts))]; ring
        have hinc := hX.hasLaw_increment sn' (δ n)
        rw [hsum, hsn'] at hinc
        simpa only [Y, hts, ↓reduceIte] using hinc
    have hprob : ∀ᶠ n in atTop, P {ω | ε < ‖X (s n) ω - X t ω‖} =
        1 - (levyKhintchineSemigroup τ (δ n)) (Metric.closedBall 0 ε) := by
      filter_upwards [hs_mem, hYn] with n hsn hYnn
      have hset : {ω | ε < ‖X (s n) ω - X t ω‖} = Y n ⁻¹' (Metric.closedBall 0 ε)ᶜ := by
        ext ω; simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, Metric.mem_closedBall,
          dist_zero_right, not_le, Y]
        split_ifs <;> [rfl; rw [norm_sub_rev]]
      have hYm : Measurable (Y n) := by
        dsimp only [Y]; split_ifs
        · exact (hmeas hsn).sub (hmeas ht)
        · exact (hmeas ht).sub (hmeas hsn)
      rw [hset, ← Measure.map_apply hYm Metric.isClosed_closedBall.measurableSet.compl,
        hYnn.map_eq, measure_compl Metric.isClosed_closedBall.measurableSet
          (measure_ne_top _ _), measure_univ]
    let μ : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
      fun n ↦ ⟨levyKhintchineSemigroup τ (δ n), inferInstance⟩
    let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) := ⟨Measure.dirac 0, inferInstance⟩
    have hδ0 : Tendsto (fun n ↦ (δ n : ℝ)) atTop (𝓝 0) := by
      simp_rw [hδ_coe]
      simpa only [sub_self, abs_zero] using (hs_tend.sub_const t).abs
    have hweak : Tendsto μ atTop (𝓝 μ₀) :=
        ProbabilityMeasure.tendsto_of_tendsto_charFun fun u ↦ by
      have hcexp : Continuous fun r : ℝ ↦ Complex.exp ((r : ℂ) * levyKhintchineExponent τ u) := by
        fun_prop
      have h1 : ∀ n, charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u =
          Complex.exp (((δ n : ℝ) : ℂ) * levyKhintchineExponent τ u) := fun n ↦
        charFun_levyKhintchineSemigroup τ (δ n) u
      have h0' : charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u =
          Complex.exp (((0 : ℝ) : ℂ) * levyKhintchineExponent τ u) := by
        change charFun (Measure.dirac (0 : EuclideanSpace ℝ (Fin d))) u = _
        simp [charFun_dirac]
      have hlim' := Tendsto.congr (fun n ↦ (h1 n).symm) ((hcexp.tendsto 0).comp hδ0)
      change Tendsto (fun n ↦ charFun (μ n : Measure (EuclideanSpace ℝ (Fin d))) u) atTop
        (𝓝 (charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) u))
      rwa [← h0'] at hlim'
    have hfront : (μ₀ : Measure (EuclideanSpace ℝ (Fin d)))
        (frontier (Metric.closedBall 0 ε)) = 0 := by
      change Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) (frontier (Metric.closedBall 0 ε)) = 0
      rw [Measure.dirac_apply' _ measurableSet_frontier]
      have hmem : (0 : EuclideanSpace ℝ (Fin d)) ∈ interior (Metric.closedBall 0 ε) :=
        Metric.ball_subset_interior_closedBall (Metric.mem_ball_self hε)
      simp [(mem_interior_iff_notMem_frontier (Metric.mem_closedBall_self hε.le)).mp hmem]
    have hlim := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hfront
    have hdir : (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) (Metric.closedBall 0 ε) = 1 := by
      change Measure.dirac (0 : EuclideanSpace ℝ (Fin d)) (Metric.closedBall 0 ε) = 1
      simp [hε.le]
    have hμ_eq : ∀ n, (μ n : Measure (EuclideanSpace ℝ (Fin d))) =
        levyKhintchineSemigroup τ (δ n) := fun _ ↦ rfl
    simp_rw [hdir, hμ_eq] at hlim
    have htend : Tendsto
        (fun n ↦ 1 - (levyKhintchineSemigroup τ (δ n)) (Metric.closedBall 0 ε)) atTop (𝓝 0) := by
      simpa only [tsub_self] using
        ENNReal.Tendsto.sub tendsto_const_nhds hlim (Or.inl ENNReal.one_ne_top)
    exact htend.congr' (hprob.mono fun _ hn ↦ hn.symm)

/-- Filtration-adapted version of `isLevyProcess_of_isLevyTripletProcess` deriving independent
increments from filtration independence. -/
theorem isLevyProcess_of_adapted_isLevyTripletProcess {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {d : ℕ} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)} {τ : LevyTriplet d}
    (hX : IsLevyTripletProcess τ (fun s : ℝ≥0 ↦ X s) P)
    (hadapt : Adapted ℱ (fun s : ℝ≥0 ↦ X s))
    (hind_filt : ∀ ⦃s t : ℝ≥0⦄, s ≤ t →
      Indep (.comap (fun ω ↦ X t ω - X s ω) inferInstance) (ℱ s) P)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω)) (h0 : ∀ ω, X 0 ω = 0) :
    IsLevyProcess P X := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact isLevyProcess_of_isLevyTripletProcess hX
    (fun t ht ↦ (hadapt ⟨t, ht⟩).mono (ℱ.le ⟨t, ht⟩) le_rfl)
    (hadapt.hasIndepIncrements hind_filt) hcad h0

/-- Equivalence between `IsLevyProcess` and existence-uniqueness of a canonical
`IsLevyTripletProcess` representation under path measurability, independent increments, càdlàg
paths, and initial normalization. -/
theorem isLevyProcess_iff_existsUnique_isLevyTripletProcess {Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {P : Measure Ω} {X : ℝ → Ω → EuclideanSpace ℝ (Fin d)}
    (hmeas : ∀ ⦃t : ℝ⦄, 0 ≤ t → Measurable (X t))
    (hind : HasIndepIncrements (fun t : ℝ≥0 ↦ X t) P)
    (hcad : ∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X (t : ℝ) ω)) (h0 : ∀ ω, X 0 ω = 0) :
    IsLevyProcess P X ↔ ∃! τ : LevyTriplet d, IsLevyTripletProcess τ (fun s : ℝ≥0 ↦ X s) P :=
  ⟨isLevyTripletProcess_of_isLevyProcess,
    fun ⟨_, hτ, _⟩ ↦ isLevyProcess_of_isLevyTripletProcess hτ hmeas hind hcad h0⟩

end LevyKhintchineBridge

end ProbabilityTheory
