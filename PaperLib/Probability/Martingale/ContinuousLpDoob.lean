module

public import Mathlib.Probability.Martingale.Basic

import PaperLib.Probability.Martingale.ConvexComposition
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Martingale.Basic

/-!
# Continuous-Time Doob's $L^p$ Maximal Inequality for Right-Continuous Processes

This module establishes continuous-time (`ℝ≥0`-indexed) Doob $L^p$ maximal inequalities
(`1 < p < ∞`) on raw filtrations for almost surely right-continuous nonnegative submartingales and
Banach-valued martingales, **without** assuming beforehand that the running supremum is bounded or
belongs to `L^p(P)`:

1. **Countable exhaustion and finite-grid monotone convergence**: using
   `TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt` and discrete-time Doob's $L^p$
   inequality (`MeasureTheory.Submartingale.integral_rpow_partialSups_le`) along an increasing
   exhaustion of finite grids terminating at `T`, monotone convergence yields
   `MeasureTheory.Submartingale.lintegral_rpow_iSup_ofReal_le`.
2. **Sample-path boundedness, nonnegativity, and `L^p` maximal bounds**: finiteness of the
   `ℝ≥0∞`-valued moment and measurability via `MeasureTheory.aemeasurable_iSup_le_ofReal` imply
   simultaneous a.s. boundedness above and nonnegativity on `[0, T]`
   (`MeasureTheory.Submartingale.ae_bddAbove_Icc_of_rightContinuous`), hence `L^p` integrability of
   the real running supremum (`MeasureTheory.Submartingale.memLp_iSup_Icc`), the moment and `L^p`
   norm Doob inequalities, the `p = 2` bound with constant `4`, and `sSup` image variants.
3. **Banach-valued martingales**: conditional Jensen (`MeasureTheory.Martingale.norm`) and
   norm continuity yield the corresponding `L^p` and `L^2` maximal bounds for Banach-valued
   right-continuous martingales.
4. **Witnesses**: an explicit discontinuous càdlàg martingale on `Bool` witnessing non-vacuity for
   every `p > 1`, and a Lebesgue-null-spike martingale on `ℝ` showing necessity of right-continuity.

## Main declarations

* `MeasureTheory.Submartingale.lintegral_rpow_iSup_ofReal_le`,
  `MeasureTheory.Submartingale.ae_bddAbove_Icc_of_rightContinuous`,
  `MeasureTheory.Submartingale.memLp_iSup_Icc`,
  `MeasureTheory.Submartingale.integral_rpow_iSup_Icc_le`,
  `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le`,
  `MeasureTheory.Submartingale.memLp_iSup_Icc_of_ennreal`,
  `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le_of_ennreal`,
  `MeasureTheory.Submartingale.integral_sq_iSup_Icc_le`,
  `MeasureTheory.Submartingale.memLp_sSup_Icc`,
  `MeasureTheory.Submartingale.integral_rpow_sSup_Icc_le`,
  `MeasureTheory.Submartingale.eLpNorm_sSup_Icc_le`,
  `MeasureTheory.Submartingale.integral_sq_sSup_Icc_le`.
* `MeasureTheory.Martingale.ae_bddAbove_Icc_norm_of_rightContinuous`,
  `MeasureTheory.Martingale.memLp_iSup_Icc_norm`,
  `MeasureTheory.Martingale.integral_rpow_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.memLp_iSup_Icc_norm_of_ennreal`,
  `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le_of_ennreal`,
  `MeasureTheory.Martingale.integral_sq_iSup_Icc_norm_le`,
  `MeasureTheory.Martingale.memLp_sSup_Icc_norm`,
  `MeasureTheory.Martingale.integral_rpow_sSup_Icc_norm_le`,
  `MeasureTheory.Martingale.eLpNorm_sSup_Icc_norm_le`,
  `MeasureTheory.Martingale.integral_sq_sSup_Icc_norm_le`.
* `MeasureTheory.exists_nontrivial_cadlag_martingale_continuous_doob`,
  `MeasureTheory.exists_non_rightContinuous_martingale_violating_continuous_doob`.
-/

namespace MeasureTheory

@[expose] public section

noncomputable section

open Filter Set
open scoped NNReal ENNReal Topology

/-! ### Private countable-exhaustion and finite-grid helpers -/

section Helpers

private lemma exists_countable_Iic_mem_T (T : ℝ≥0) :
    ∃ S' : Set ℝ≥0, S'.Countable ∧ S' ⊆ Set.Iic T ∧ T ∈ S' ∧
      ∀ ⦃g : ℝ≥0 → ℝ⦄, (∀ t < T, ContinuousWithinAt g (Set.Ioi t) t) →
        ∀ ⦃t⦄, t ≤ T → ∀ ⦃a⦄, a < g t → ∃ s ∈ S', a < g s := by
  obtain ⟨S, hSc, hST, hS⟩ :=
    TopologicalSpace.exists_countable_subset_Iic_exists_mem_lt (α := ℝ) T
  refine ⟨insert T S, hSc.insert T, Set.insert_subset_iff.mpr ⟨le_rfl, hST⟩,
    Set.mem_insert T S, fun _ hg _ htT _ ha ↦ ?_⟩
  obtain ⟨s, hs, has⟩ := hS hg htT ha
  exact ⟨s, Set.mem_insert_of_mem T hs, has⟩

private lemma nonneg_Iic_of_countable_subset {T : ℝ≥0} {S' : Set ℝ≥0}
    (hS' : ∀ ⦃g : ℝ≥0 → ℝ⦄, (∀ t < T, ContinuousWithinAt g (Set.Ioi t) t) →
      ∀ ⦃t⦄, t ≤ T → ∀ ⦃a⦄, a < g t → ∃ s ∈ S', a < g s)
    {g : ℝ≥0 → ℝ} (hg : ∀ t < T, ContinuousWithinAt g (Set.Ioi t) t)
    (hs_nn : ∀ s ∈ S', 0 ≤ g s) : ∀ t ≤ T, 0 ≤ g t := by
  intro t htT
  by_contra! hlt
  obtain ⟨s, hs, has⟩ := hS' (fun u hu ↦ (hg u hu).neg) htT (neg_pos.mpr hlt)
  exact absurd (hs_nn s hs) (not_le.mpr (neg_pos.mp has))

private lemma lintegral_biSup_finset_rpow_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P] {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {p : ℝ} (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P)
    {G : Finset ℝ≥0} (hTG : T ∈ G) (hGT : ∀ t ∈ G, t ≤ T) :
    ∫⁻ ω, (⨆ t ∈ G, ENNReal.ofReal (X t ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P) := by
  classical
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp_enn : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp.le
  have hG_ne : G.Nonempty := ⟨T, hTG⟩
  set m := G.card - 1
  have hcard : G.card = m + 1 := (Nat.sub_add_cancel hG_ne.card_pos).symm
  let e := G.orderEmbOfFin hcard
  let τ : ℕ → ℝ≥0 := fun k ↦ e ⟨min k m, Nat.lt_succ_of_le (min_le_right k m)⟩
  have hτ_mono : Monotone τ :=
    fun _ _ hij ↦ e.monotone (Fin.mk_le_mk.mpr (min_le_min_right m hij))
  have hτ_mem : ∀ k, τ k ∈ G := fun k ↦ G.orderEmbOfFin_mem hcard _
  have hτ_le : ∀ k, τ k ≤ T := fun k ↦ hGT (τ k) (hτ_mem k)
  have hτ_m : τ m = T := by
    have hlast : e ⟨m, Nat.lt_succ_self m⟩ = G.max' hG_ne := by
      simpa [e] using G.orderEmbOfFin_last hcard (Nat.succ_pos m)
    have hmin : min m m = m := min_self m
    have hTmax : G.max' hG_ne = T :=
      le_antisymm (Finset.max'_le G hG_ne _ hGT) (Finset.le_max' G T hTG)
    dsimp only [τ]
    simp_rw [hmin]
    rw [hlast, hTmax]
  let 𝒢 : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (τ k), fun _ _ hij ↦ ℱ.mono (hτ_mono hij), fun _ ↦ ℱ.le _⟩
  let Y : ℕ → Ω → ℝ := fun k ω ↦ X (τ k) ω
  have hY : Submartingale Y 𝒢 P :=
    ⟨fun k ↦ hX.stronglyAdapted (τ k), fun _ _ hij ↦ hX.ae_le_condExp (hτ_mono hij),
      fun k ↦ hX.integrable (τ k)⟩
  have hY_nn : ∀ k, 0 ≤ᵐ[P] Y k := fun k ↦ hX_nn (τ k) (hτ_le k)
  have hYm : MemLp (Y m) (ENNReal.ofReal p) P := by
    simpa only [Y, hτ_m] using hXT
  have hint_le := hY.integral_rpow_partialSups_le (hY_nn m) hp hYm
  have hYm_eq : Y m = X T := by
    ext ω
    simp only [Y, hτ_m]
  rw [hYm_eq] at hint_le
  have hsup_eq (ω : Ω) : partialSups Y m ω = G.sup' hG_ne (fun t ↦ X t ω) := by
    rw [Pi.partialSups_apply, partialSups_apply]
    refine le_antisymm
      (Finset.sup'_le Finset.nonempty_Iic _ fun k _ ↦
        Finset.le_sup' (fun t ↦ X t ω) (hτ_mem k))
      (Finset.sup'_le hG_ne _ fun t ht ↦ ?_)
    obtain ⟨i, rfl⟩ : t ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]
      exact ht
    have him : (i : ℕ) ≤ m := Nat.lt_succ_iff.mp i.isLt
    have hτi : τ i = e i := by
      dsimp only [τ]
      congr 1
      ext
      exact min_eq_left him
    simpa only [Y, hτi] using Finset.le_sup' (fun k ↦ X (τ k) ω) (Finset.mem_Iic.mpr him)
  have hsup_nn : 0 ≤ᵐ[P] partialSups Y m :=
    (hY_nn m).mono fun ω hω ↦ hω.trans (le_partialSups Y m ω)
  have hsup_lp : MemLp (partialSups Y m) (ENNReal.ofReal p) P :=
    hY.memLp_partialSups hY_nn hp_enn hYm
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hint_norm := (integrable_norm_rpow_iff hsup_lp.aestronglyMeasurable hq0
    ENNReal.ofReal_ne_top).mpr hsup_lp
  rw [ENNReal.toReal_ofReal hp0.le] at hint_norm
  have hint_sup : Integrable (fun ω ↦ partialSups Y m ω ^ p) P :=
    hint_norm.congr (hsup_nn.mono fun ω hω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg hω])
  have hofReal_sup (ω : Ω) :
      ENNReal.ofReal (G.sup' hG_ne (fun t ↦ X t ω)) = ⨆ t ∈ G, ENNReal.ofReal (X t ω) := by
    refine le_antisymm ?_ (iSup₂_le fun t ht ↦
      ENNReal.ofReal_le_ofReal (Finset.le_sup' (fun u ↦ X u ω) ht))
    obtain ⟨t₀, ht₀, hmax⟩ := Finset.exists_mem_eq_sup' hG_ne (fun t ↦ X t ω)
    rw [hmax]
    exact le_iSup₂_of_le t₀ ht₀ le_rfl
  have hlint_eq : ∫⁻ ω, (⨆ t ∈ G, ENNReal.ofReal (X t ω)) ^ p ∂P =
      ENNReal.ofReal (∫ ω, partialSups Y m ω ^ p ∂P) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_sup
      (hsup_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae (hsup_nn.mono fun ω hω ↦ ?_)
    have hω' : 0 ≤ partialSups Y m ω := hω
    dsimp only
    rw [← hofReal_sup ω, ← hsup_eq ω, ENNReal.ofReal_rpow_of_nonneg hω' hp0.le]
  rw [hlint_eq]
  exact ENNReal.ofReal_le_ofReal hint_le

private lemma aemeasurable_iSup_Icc_ofReal {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hX : Submartingale X ℱ P)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t) :
    AEMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) P := by
  have heq : (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) =
      fun ω ↦ ⨆ t ≤ T, ENNReal.ofReal (X t ω) := by
    ext ω
    exact le_antisymm (iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2.2 le_rfl)
      (iSup₂_le fun t ht ↦
        le_iSup (fun u : Set.Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (X u ω)) ⟨t, bot_le, ht⟩)
  rw [heq]
  exact aemeasurable_iSup_le_ofReal
    (fun t ↦ (((hX.stronglyAdapted t).mono (ℱ.le t)).measurable).aemeasurable) hX_rc

private lemma iSup_rpow_eq_rpow_iSup {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp0 : 0 < p) :
    (⨆ i, u i ^ p) = (⨆ i, u i) ^ p := by
  refine le_antisymm (iSup_le fun i ↦ ENNReal.rpow_le_rpow (le_iSup u i) hp0.le) ?_
  have h1 : (⨆ i, u i) ≤ (⨆ i, u i ^ p) ^ (1 / p) := by
    refine iSup_le fun i ↦ ?_
    have hi := ENNReal.rpow_le_rpow (le_iSup (fun j ↦ u j ^ p) i) (one_div_nonneg.mpr hp0.le)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one] at hi
  have h2 := ENNReal.rpow_le_rpow h1 hp0.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at h2

private lemma eLpNorm_ofReal_rpow_eq_ofReal_integral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {W : Ω → ℝ} {p : ℝ} (hp0 : 0 < p) (hW_nn : 0 ≤ᵐ[P] W)
    (hW : MemLp W (ENNReal.ofReal p) P) :
    eLpNorm W (ENNReal.ofReal p) P ^ p = ENNReal.ofReal (∫ ω, W ω ^ p ∂P) := by
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  have hint_norm := (integrable_norm_rpow_iff hW.aestronglyMeasurable hq0
    ENNReal.ofReal_ne_top).mpr hW
  rw [ENNReal.toReal_ofReal hp0.le] at hint_norm
  have hint : Integrable (fun ω ↦ W ω ^ p) P :=
    hint_norm.congr (hW_nn.mono fun ω hω ↦ by
      dsimp only
      rw [Real.norm_of_nonneg hω])
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hW.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne',
    ENNReal.rpow_one, ofReal_integral_eq_lintegral_ofReal hint
      (hW_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)]
  refine lintegral_congr_ae (hW_nn.mono fun ω hω ↦ ?_)
  dsimp only
  rw [Real.eNorm_of_nonneg hω, ENNReal.ofReal_rpow_of_nonneg hω hp0.le]

end Helpers

/-! ### Continuous-time Doob's $L^p$ maximal inequality for submartingales -/

section SubmartingaleContinuousDoob

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {p : ℝ}

/-- **Extended-real continuous-time Doob's $L^p$ maximal inequality** (`p > 1`) for an a.s.
right-continuous nonnegative submartingale on a raw filtration, requiring only `X T ∈ L^p(P)`
without any prior boundedness or `MemLp` hypothesis on the running supremum. -/
theorem Submartingale.lintegral_rpow_iSup_ofReal_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) ^ p ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  obtain ⟨S', hS'c, hS'T, hT_mem, hS'⟩ := exists_countable_Iic_mem_T T
  have : Countable ↥S' := hS'c.to_subtype
  have : Nonempty ↥S' := ⟨⟨T, hT_mem⟩⟩
  obtain ⟨q, hq⟩ := exists_surjective_nat ↥S'
  let F : ℕ → Finset ℝ≥0 :=
    fun n ↦ insert T ((Finset.range (n + 1)).image fun k ↦ (q k : ℝ≥0))
  have hF_le : ∀ n, ∀ t ∈ F n, t ≤ T := by
    intro n t ht
    rcases Finset.mem_insert.mp ht with rfl | hmem
    · exact le_rfl
    · rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      exact hS'T (q k).2
  have hF_mono : Monotone F := monotone_nat_of_le_succ fun n ↦
    Finset.insert_subset_insert T
      (Finset.image_subset_image (Finset.range_mono (Nat.le_succ (n + 1))))
  let g : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ (⨆ t ∈ F n, ENNReal.ofReal (X t ω)) ^ p
  have hg_meas : ∀ n, Measurable (g n) := fun n ↦ by
    have heq : (fun ω ↦ ⨆ t ∈ F n, ENNReal.ofReal (X t ω)) =
        fun ω ↦ ⨆ t : {x // x ∈ F n}, ENNReal.ofReal (X t.1 ω) := by
      ext ω
      exact le_antisymm
        (iSup₂_le fun t ht ↦ le_iSup (fun u : {x // x ∈ F n} ↦ ENNReal.ofReal (X u.1 ω)) ⟨t, ht⟩)
        (iSup_le fun t ↦ le_iSup₂_of_le t.1 t.2 le_rfl)
    refine Measurable.pow_const ?_ p
    rw [heq]
    exact Measurable.iSup fun t ↦
      (((hX.stronglyAdapted t.1).mono (ℱ.le t.1)).measurable).ennreal_ofReal
  have hg_mono : Monotone g := fun _ _ hmn ω ↦
    ENNReal.rpow_le_rpow (iSup₂_le fun t ht ↦ le_iSup₂_of_le t (hF_mono hmn ht) le_rfl) hp0.le
  have hbound : ∀ n, ∫⁻ ω, g n ω ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P) := fun n ↦
    lintegral_biSup_finset_rpow_le hX hX_nn hp hXT (Finset.mem_insert_self T _) (hF_le n)
  have hmct : ∫⁻ ω, (⨆ n : ℕ, g n ω) ∂P ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P) := by
    rw [lintegral_iSup hg_meas hg_mono]
    exact iSup_le hbound
  refine (lintegral_congr_ae ?_).symm.trans_le hmct
  filter_upwards [hX_rc] with ω hω
  dsimp only [g]
  rw [iSup_rpow_eq_rpow_iSup _ hp0]
  congr 1
  refine le_antisymm
    (iSup_le fun n ↦ iSup₂_le fun t ht ↦
      le_iSup (fun u : Set.Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (X u ω)) ⟨t, bot_le, hF_le n t ht⟩)
    (iSup_le fun t ↦ le_of_forall_lt fun a ha ↦ ?_)
  have hatop : a ≠ ⊤ := ha.ne_top
  rw [← ENNReal.ofReal_toReal hatop, ENNReal.ofReal_lt_ofReal_iff'] at ha
  obtain ⟨s, hs, has⟩ := hS' hω t.2.2 ha.1
  obtain ⟨k, hk⟩ := hq ⟨s, hs⟩
  have hsk : s ∈ F k := Finset.mem_insert_of_mem (Finset.mem_image.mpr
    ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), congrArg Subtype.val hk⟩)
  refine lt_of_lt_of_le ?_ (le_iSup_of_le k (le_iSup₂_of_le s hsk le_rfl))
  rwa [← ENNReal.ofReal_toReal hatop, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg]

/-- **Almost-sure pathwise boundedness and nonnegativity** on `[0, T]` for an a.s.
right-continuous nonnegative submartingale with `X T ∈ L^p(P)` (`p > 1`). -/
theorem Submartingale.ae_bddAbove_Icc_of_rightContinuous
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ X t ω) ∧ ∀ t ≤ T, 0 ≤ X t ω := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h_aem : AEMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) P :=
    aemeasurable_iSup_Icc_ofReal hX hX_rc
  have h_lt_top_pow : ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) ^ p ∂P < ⊤ :=
    (hX.lintegral_rpow_iSup_ofReal_le hX_nn hX_rc hp hXT).trans_lt ENNReal.ofReal_lt_top
  have h_ae_lt_top : ∀ᵐ ω ∂P, (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) < ⊤ := by
    filter_upwards [ae_lt_top' (h_aem.pow_const p) h_lt_top_pow.ne] with ω hω
    by_contra! htop
    rw [top_le_iff] at htop
    rw [htop, ENNReal.top_rpow_of_pos hp0] at hω
    exact lt_irrefl ⊤ hω
  obtain ⟨S', hS'c, hS'T, _, hS'⟩ := exists_countable_Iic_mem_T T
  have hS'_nn : ∀ᵐ ω ∂P, ∀ s ∈ S', 0 ≤ X s ω :=
    (ae_ball_iff hS'c).mpr fun s hs ↦ hX_nn s (hS'T hs)
  filter_upwards [h_ae_lt_top, hX_rc, hS'_nn] with ω hlt hrc hnn
  refine ⟨⟨(⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)).toReal, ?_⟩,
    nonneg_Iic_of_countable_subset hS' hrc hnn⟩
  rintro _ ⟨t, rfl⟩
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp
    (le_iSup (fun u : Set.Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (X u ω)) t)

private lemma ae_iSup_Icc_identities
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    (0 ≤ᵐ[P] fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ∧
      (∀ᵐ ω ∂P, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) =
        ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) ∧
      AEStronglyMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) P := by
  have hae_bdd := hX.ae_bddAbove_Icc_of_rightContinuous hX_nn hX_rc hp hXT
  have hnn : 0 ≤ᵐ[P] fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω := by
    filter_upwards [hae_bdd] with ω ⟨hbdd, hnonneg⟩
    exact (hnonneg 0 bot_le).trans (le_ciSup hbdd ⟨0, le_rfl, bot_le⟩)
  have hofReal : ∀ᵐ ω ∂P, ENNReal.ofReal (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) =
      ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω) := by
    filter_upwards [hae_bdd] with ω ⟨hbdd, _⟩
    refine le_antisymm ?_ (iSup_le fun t ↦ ENNReal.ofReal_le_ofReal (le_ciSup hbdd t))
    by_cases htop : (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) = ⊤
    · rw [htop]
      exact le_top
    · have : Nonempty (Set.Icc (0 : ℝ≥0) T) := ⟨⟨0, le_rfl, bot_le⟩⟩
      have hle : (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ≤
          (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)).toReal :=
        ciSup_le fun t ↦ (ENNReal.ofReal_le_iff_le_toReal htop).mp
          (le_iSup (fun u : Set.Icc (0 : ℝ≥0) T ↦ ENNReal.ofReal (X u ω)) t)
      exact (ENNReal.ofReal_le_ofReal hle).trans_eq (ENNReal.ofReal_toReal htop)
  have h_aem : AEMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) P :=
    aemeasurable_iSup_Icc_ofReal hX hX_rc
  have hasm : AEStronglyMeasurable (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) P := by
    refine h_aem.ennreal_toReal.aestronglyMeasurable.congr ?_
    filter_upwards [hnn, hofReal] with ω hωnn hωeq
    rw [← hωeq, ENNReal.toReal_ofReal hωnn]
  exact ⟨hnn, hofReal, hasm⟩

/-- **A priori `L^p(P)` integrability of the running supremum** (`p > 1`) of an a.s.
right-continuous nonnegative submartingale on `[0, T]` from terminal `X T ∈ L^p(P)` alone. -/
theorem Submartingale.memLp_iSup_Icc
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hp0
  obtain ⟨hnn, hofReal, hasm⟩ := ae_iSup_Icc_identities hX hX_nn hX_rc hp hXT
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hasm,
    ENNReal.toReal_ofReal hp0.le]
  have heq : ∫⁻ ω, ‖⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω‖ₑ ^ p ∂P =
      ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) ^ p ∂P := by
    refine lintegral_congr_ae ((hnn.and hofReal).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    have h1' : 0 ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω := h1
    dsimp only
    rw [Real.eNorm_of_nonneg h1', h2]
  rw [heq]
  exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp0.le)
    ((hX.lintegral_rpow_iSup_ofReal_le hX_nn hX_rc hp hXT).trans_lt ENNReal.ofReal_lt_top).ne

/-- **Continuous-time Doob's $L^p$ maximal inequality (moment form)** for an a.s. right-continuous
nonnegative submartingale on `[0, T]`, without any prior `MemLp` hypothesis on the supremum. -/
theorem Submartingale.integral_rpow_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmem := hX.memLp_iSup_Icc hX_nn hX_rc hp hXT
  obtain ⟨hnn, hofReal, _⟩ := ae_iSup_Icc_identities hX hX_nn hX_rc hp hXT
  have hlint_eq : eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P ^ p =
      ∫⁻ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ENNReal.ofReal (X t ω)) ^ p ∂P := by
    rw [eLpNorm_ofReal_rpow_eq_ofReal_integral hp0 hnn hmem]
    have hint_norm := (integrable_norm_rpow_iff hmem.aestronglyMeasurable
      (ENNReal.ofReal_ne_zero_iff.mpr hp0) ENNReal.ofReal_ne_top).mpr hmem
    rw [ENNReal.toReal_ofReal hp0.le] at hint_norm
    have hint : Integrable (fun ω ↦ (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ p) P :=
      hint_norm.congr (hnn.mono fun ω hω ↦ by
        dsimp only
        rw [Real.norm_of_nonneg hω])
    rw [ofReal_integral_eq_lintegral_ofReal hint (hnn.mono fun ω hω ↦ Real.rpow_nonneg hω p)]
    refine lintegral_congr_ae ((hnn.and hofReal).mono fun ω ⟨h1, h2⟩ ↦ ?_)
    have h1' : 0 ≤ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω := h1
    dsimp only
    rw [← h2, ENNReal.ofReal_rpow_of_nonneg h1' hp0.le]
  have hbound : ENNReal.ofReal (∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ p ∂P) ≤
      ENNReal.ofReal ((p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P) := by
    rw [← eLpNorm_ofReal_rpow_eq_ofReal_integral hp0 hnn hmem, hlint_eq]
    exact hX.lintegral_rpow_iSup_ofReal_le hX_nn hX_rc hp hXT
  have hrhs_nn : 0 ≤ (p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P :=
    mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)
      (integral_nonneg_of_ae ((hX_nn T le_rfl).mono fun ω hω ↦ Real.rpow_nonneg hω p))
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hbound

/-- **Continuous-time Doob's $L^p$ maximal inequality (`eLpNorm` form)** for an a.s.
right-continuous nonnegative submartingale on `[0, T]`. -/
theorem Submartingale.eLpNorm_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X T) (ENNReal.ofReal p) P := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hmem := hX.memLp_iSup_Icc hX_nn hX_rc hp hXT
  obtain ⟨hnn, _, _⟩ := ae_iSup_Icc_identities hX hX_nn hX_rc hp hXT
  have hrpow : eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) (ENNReal.ofReal p) P ^ p ≤
      (ENNReal.ofReal (p / (p - 1)) * eLpNorm (X T) (ENNReal.ofReal p) P) ^ p := by
    rw [eLpNorm_ofReal_rpow_eq_ofReal_integral hp0 hnn hmem,
      ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (div_nonneg hp0.le hp1.le) hp0.le,
      eLpNorm_ofReal_rpow_eq_ofReal_integral hp0 (hX_nn T le_rfl) hXT,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p)]
    exact ENNReal.ofReal_le_ofReal (hX.integral_rpow_iSup_Icc_le hX_nn hX_rc hp hXT)
  have hle := ENNReal.rpow_le_rpow hrpow (one_div_nonneg.mpr hp0.le)
  rwa [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne',
    ENNReal.rpow_one, ENNReal.rpow_one] at hle

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent)** for an a.s.
right-continuous nonnegative submartingale on `[0, T]`. -/
theorem Submartingale.memLp_iSup_Icc_of_ennreal
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hXT : MemLp (X T) q P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) q P := by
  have hq_real : 1 < q.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top]
  have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
  rw [← hq_eq]
  exact hX.memLp_iSup_Icc hX_nn hX_rc hq_real (hq_eq.symm ▸ hXT)

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent, `eLpNorm` form)**. -/
theorem Submartingale.eLpNorm_iSup_Icc_le_of_ennreal
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hXT : MemLp (X T) q P) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) q P ≤
      (q / (q - 1)) * eLpNorm (X T) q P := by
  have hq_real : 1 < q.toReal := by
    rwa [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq_top]
  have hq_eq : ENNReal.ofReal q.toReal = q := ENNReal.ofReal_toReal hq_top
  have hconst : ENNReal.ofReal (q.toReal / (q.toReal - 1)) = q / (q - 1) := by
    rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hq_real),
      ENNReal.ofReal_sub _ zero_le_one, hq_eq, ENNReal.ofReal_one]
  have h := hX.eLpNorm_iSup_Icc_le hX_nn hX_rc hq_real (hq_eq.symm ▸ hXT)
  rwa [hq_eq, hconst] at h

/-- **Continuous-time Doob's $L^2$ maximal inequality** for an a.s. right-continuous nonnegative
submartingale on `[0, T]`, with sharp constant `4`. -/
theorem Submartingale.integral_sq_iSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hXT : MemLp (X T) 2 P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, X t ω) ^ 2 ∂P ≤ 4 * ∫ ω, X T ω ^ 2 ∂P := by
  have h := hX.integral_rpow_iSup_Icc_le hX_nn hX_rc (p := 2) (by norm_num)
    (by simpa only [ENNReal.ofReal_ofNat] using hXT)
  simpa only [Real.rpow_two, show ((2 : ℝ) / (2 - 1)) ^ (2 : ℕ) = 4 by norm_num] using h

/-- `sSup` image variant of `MeasureTheory.Submartingale.memLp_iSup_Icc`. -/
theorem Submartingale.memLp_sSup_Icc
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ X t ω) '' Set.Icc 0 T)) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hX.memLp_iSup_Icc hX_nn hX_rc hp hXT

/-- `sSup` image variant of `MeasureTheory.Submartingale.integral_rpow_iSup_Icc_le`. -/
theorem Submartingale.integral_rpow_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    ∫ ω, sSup ((fun t ↦ X t ω) '' Set.Icc 0 T) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, X T ω ^ p ∂P := by
  simp_rw [Set.image_eq_range]
  exact hX.integral_rpow_iSup_Icc_le hX_nn hX_rc hp hXT

/-- `sSup` image variant of `MeasureTheory.Submartingale.eLpNorm_iSup_Icc_le`. -/
theorem Submartingale.eLpNorm_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hXT : MemLp (X T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ X t ω) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (X T) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hX.eLpNorm_iSup_Icc_le hX_nn hX_rc hp hXT

/-- `sSup` image variant of `MeasureTheory.Submartingale.integral_sq_iSup_Icc_le`. -/
theorem Submartingale.integral_sq_sSup_Icc_le
    (hX : Submartingale X ℱ P) (hX_nn : ∀ t ≤ T, 0 ≤ᵐ[P] X t)
    (hX_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ X u ω) (Set.Ioi t) t)
    (hXT : MemLp (X T) 2 P) :
    ∫ ω, sSup ((fun t ↦ X t ω) '' Set.Icc 0 T) ^ 2 ∂P ≤ 4 * ∫ ω, X T ω ^ 2 ∂P := by
  simp_rw [Set.image_eq_range]
  exact hX.integral_sq_iSup_Icc_le hX_nn hX_rc hXT

end SubmartingaleContinuousDoob

/-! ### Continuous-time Doob's $L^p$ maximal inequality for Banach-valued martingales -/

section MartingaleContinuousDoob

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℝ≥0 mΩ} {M : ℝ≥0 → Ω → E} {T : ℝ≥0} {p : ℝ}

/-- **Almost-sure pathwise norm boundedness** on `[0, T]` for an a.s. right-continuous
Banach-valued martingale with `M T ∈ L^p(P)` (`p > 1`). -/
theorem Martingale.ae_bddAbove_Icc_norm_of_rightContinuous
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∀ᵐ ω ∂P, BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) T ↦ ‖M t ω‖) :=
  (hM.norm.ae_bddAbove_Icc_of_rightContinuous (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm).mono fun _ h ↦ h.1

/-- **A priori `L^p(P)` integrability of the norm running supremum** (`p > 1`) of an a.s.
right-continuous Banach-valued martingale on `[0, T]` from terminal `M T ∈ L^p(P)` alone. -/
theorem Martingale.memLp_iSup_Icc_norm
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) (ENNReal.ofReal p) P :=
  hM.norm.memLp_iSup_Icc (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (moment form)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.integral_rpow_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, ‖M T ω‖ ^ p ∂P :=
  hM.norm.integral_rpow_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (`eLpNorm` form)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.eLpNorm_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  have h := hM.norm.eLpNorm_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hp hMT.norm
  rwa [eLpNorm_congr_eNorm_ae hMT.aestronglyMeasurable.norm hMT.aestronglyMeasurable
    (.of_forall fun ω ↦ eNorm_norm (M T ω))] at h

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent)** for the norm running
supremum of an a.s. right-continuous Banach-valued martingale on `[0, T]`. -/
theorem Martingale.memLp_iSup_Icc_norm_of_ennreal
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hMT : MemLp (M T) q P) :
    MemLp (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) q P :=
  hM.norm.memLp_iSup_Icc_of_ennreal (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hq hq_top hMT.norm

/-- **Continuous-time Doob's $L^p$ maximal inequality (`ℝ≥0∞` exponent, `eLpNorm` form)** for a
Banach-valued martingale on `[0, T]`. -/
theorem Martingale.eLpNorm_iSup_Icc_norm_le_of_ennreal
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    {q : ℝ≥0∞} (hq : 1 < q) (hq_top : q ≠ ∞) (hMT : MemLp (M T) q P) :
    eLpNorm (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) q P ≤
      (q / (q - 1)) * eLpNorm (M T) q P := by
  have h := hM.norm.eLpNorm_iSup_Icc_le_of_ennreal (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hq hq_top hMT.norm
  rwa [eLpNorm_congr_eNorm_ae hMT.aestronglyMeasurable.norm hMT.aestronglyMeasurable
    (.of_forall fun ω ↦ eNorm_norm (M T ω))] at h

/-- **Continuous-time Doob's $L^2$ maximal inequality** for the norm running supremum of an a.s.
right-continuous Banach-valued martingale on `[0, T]`, with sharp constant `4`. -/
theorem Martingale.integral_sq_iSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hMT : MemLp (M T) 2 P) :
    ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) T, ‖M t ω‖) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P :=
  hM.norm.integral_sq_iSup_Icc_le (fun _ _ ↦ .of_forall fun _ ↦ norm_nonneg _)
    (hM_rc.mono fun _ hω t ht ↦ (hω t ht).norm) hMT.norm

/-- `sSup` image variant of `MeasureTheory.Martingale.memLp_iSup_Icc_norm`. -/
theorem Martingale.memLp_sSup_Icc_norm
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    MemLp (fun ω ↦ sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T)) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hM.memLp_iSup_Icc_norm hM_rc hp hMT

/-- `sSup` image variant of `MeasureTheory.Martingale.integral_rpow_iSup_Icc_norm_le`. -/
theorem Martingale.integral_rpow_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    ∫ ω, sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T) ^ p ∂P ≤
      (p / (p - 1)) ^ p * ∫ ω, ‖M T ω‖ ^ p ∂P := by
  simp_rw [Set.image_eq_range]
  exact hM.integral_rpow_iSup_Icc_norm_le hM_rc hp hMT

/-- `sSup` image variant of `MeasureTheory.Martingale.eLpNorm_iSup_Icc_norm_le`. -/
theorem Martingale.eLpNorm_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hp : 1 < p) (hMT : MemLp (M T) (ENNReal.ofReal p) P) :
    eLpNorm (fun ω ↦ sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T)) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal (p / (p - 1)) * eLpNorm (M T) (ENNReal.ofReal p) P := by
  simp_rw [Set.image_eq_range]
  exact hM.eLpNorm_iSup_Icc_norm_le hM_rc hp hMT

/-- `sSup` image variant of `MeasureTheory.Martingale.integral_sq_iSup_Icc_norm_le`. -/
theorem Martingale.integral_sq_sSup_Icc_norm_le
    (hM : Martingale M ℱ P)
    (hM_rc : ∀ᵐ ω ∂P, ∀ t < T, ContinuousWithinAt (fun u ↦ M u ω) (Set.Ioi t) t)
    (hMT : MemLp (M T) 2 P) :
    ∫ ω, sSup ((fun t ↦ ‖M t ω‖) '' Set.Icc 0 T) ^ 2 ∂P ≤ 4 * ∫ ω, ‖M T ω‖ ^ 2 ∂P := by
  simp_rw [Set.image_eq_range]
  exact hM.integral_sq_iSup_Icc_norm_le hM_rc hMT

end MartingaleContinuousDoob

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Positive discontinuous càdlàg witness** on `Bool` with fair-coin probability: the piecewise
constant martingale jumping at `t = 1 / 2` from `1` to `2 * 1_{true}` is right-continuous,
discontinuous at `1 / 2`, satisfies `MemLp (X 1) (ENNReal.ofReal p) P`, and realizes Doob's $L^p$
and $L^2$ maximal inequalities non-vacuously (`∫ X_1^2 = 2 < 5/2 = ∫ (sup X)^2 ≤ 8`). -/
theorem exists_nontrivial_cadlag_martingale_continuous_doob {p : ℝ} (hp : 1 < p) :
    ∃ (P : Measure Bool) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool))
      (X : ℝ≥0 → Bool → ℝ),
      IsProbabilityMeasure P ∧
      Martingale X ℱ P ∧
      (∀ t b, 0 ≤ X t b) ∧
      (∀ t b, ContinuousWithinAt (fun u ↦ X u b) (Set.Ici t) t) ∧
      (¬ ContinuousAt (fun t ↦ X t true) (1 / 2)) ∧
      MemLp (X 1) (ENNReal.ofReal p) P ∧
      0 < ∫ b, X 1 b ^ p ∂P ∧
      ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ p ∂P ≤
        (p / (p - 1)) ^ p * ∫ b, X 1 b ^ p ∂P ∧
      ∫ b, X 1 b ^ 2 ∂P = 2 ∧
      ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ 2 ∂P = 5 / 2 := by
  let P : Measure Bool :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false
  have hP : IsProbabilityMeasure P := ⟨by
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, one_div]
    exact ENNReal.inv_two_add_inv_two⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace Bool) :=
    { seq := fun t ↦ if t < (1 / 2 : ℝ≥0) then ⊥ else inferInstance
      mono' := fun s t hst ↦ by
        dsimp only
        split_ifs with hs ht ht
        · exact le_rfl
        · exact bot_le
        · exact absurd (hst.trans_lt ht) hs
        · exact le_rfl
      le' := fun t ↦ by
        split_ifs
        · exact bot_le
        · exact le_rfl }
  let X : ℝ≥0 → Bool → ℝ := fun t b ↦ if (1 / 2 : ℝ≥0) ≤ t then (if b then 2 else 0) else 1
  have hsm : StronglyAdapted ℱ X := fun t ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hFt : ℱ t = ⊥ := by dsimp only [ℱ]; split_ifs; rfl
      have hXt : X t = fun _ ↦ (1 : ℝ) := by
        ext b
        exact ite_eq_right (not_le.mpr ht)
      rw [hFt, hXt]
      exact stronglyMeasurable_const
    · have hFt : ℱ t = (inferInstance : MeasurableSpace Bool) := by
        dsimp only [ℱ]; split_ifs; rfl
      rw [hFt]
      exact (measurable_of_finite (X t)).stronglyMeasurable
  have hint (t : ℝ≥0) : Integrable (X t) P := Integrable.of_finite
  have hhalf_int (f : Bool → ℝ) : ∫ b, f b ∂P = (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
    have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
    rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
    simp
  have hMg : Martingale X ℱ P := by
    refine (StronglyAdapted.martingale_iff_setIntegral_eq hsm hint).mpr fun s t hst A hA ↦ ?_
    by_cases hs : (1 / 2 : ℝ≥0) ≤ s
    · have ht : (1 / 2 : ℝ≥0) ≤ t := hs.trans hst
      have heq : X s = X t := by
        ext b
        simp only [X, hs, ht, ↓reduceIte]
      rw [heq]
    · have hs_lt : s < (1 / 2 : ℝ≥0) := not_le.mp hs
      have hFs : ℱ s = ⊥ := by dsimp only [ℱ]; split_ifs; rfl
      rw [hFs] at hA
      rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
      · simp
      · simp only [Measure.restrict_univ, hhalf_int, X, hs, ↓reduceIte]
        by_cases ht : (1 / 2 : ℝ≥0) ≤ t
        · simp only [ht, ↓reduceIte]; norm_num
        · simp only [ht, ↓reduceIte]
  have hnn : ∀ t b, 0 ≤ X t b := fun t b ↦ by
    dsimp only [X]
    split_ifs <;> norm_num
  have hrc : ∀ t b, ContinuousWithinAt (fun u ↦ X u b) (Set.Ici t) t := fun t b ↦ by
    by_cases ht : t < (1 / 2 : ℝ≥0)
    · have hev : (fun u ↦ X u b) =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Iio_mem_nhds ht] with u hu
        exact ite_eq_right (not_le.mpr hu)
      exact (continuousAt_const.congr hev.symm).continuousWithinAt
    · have ht_ge : (1 / 2 : ℝ≥0) ≤ t := not_lt.mp ht
      refine continuousWithinAt_const.congr_of_eventuallyEq
        (eventually_nhdsWithin_of_forall fun u hu ↦ ?_) rfl
      have hu_ge : (1 / 2 : ℝ≥0) ≤ u := ht_ge.trans (Set.mem_Ici.mp hu)
      simp only [X, ht_ge, hu_ge, ↓reduceIte]
  have hnot_cont : ¬ ContinuousAt (fun t ↦ X t true) (1 / 2) := by
    intro hc
    have hmem : Set.Ioi (3 / 2 : ℝ) ∈ 𝓝 (X (1 / 2) true) := by
      have hx : X (1 / 2) true = 2 := by simp [X]
      rw [hx]
      exact Ioi_mem_nhds (by norm_num)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hc hmem)
    let η : ℝ := min (δ / 2) (1 / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ) (by norm_num)
    have hη_lt : η < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
    let t : ℝ≥0 := ⟨(1 / 2 : ℝ) - η, by linarith⟩
    have ht_lt : t < (1 / 2 : ℝ≥0) := by
      rw [← NNReal.coe_lt_coe]
      change (1 / 2 : ℝ) - η < 1 / 2
      linarith
    have ht_dist : dist t (1 / 2 : ℝ≥0) < δ := by
      rw [NNReal.dist_eq]
      change |(1 / 2 : ℝ) - η - (1 / 2 : ℝ)| < δ
      have : |(1 / 2 : ℝ) - η - (1 / 2 : ℝ)| = η := by
        rw [show (1 / 2 : ℝ) - η - 1 / 2 = -η by ring, abs_neg, abs_of_pos hη_pos]
      rw [this]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hval := hball ht_dist
    have hXt : X t true = 1 := ite_eq_right (not_le.mpr ht_lt)
    change (3 / 2 : ℝ) < X t true at hval
    rw [hXt] at hval
    norm_num at hval
  have hmemLp : MemLp (X 1) (ENNReal.ofReal p) P :=
    MemLp.of_bound ((hsm 1).mono (ℱ.le 1)).aestronglyMeasurable 2
      (.of_forall fun b ↦ by cases b <;> norm_num [X])
  have hpos_mom : 0 < ∫ b, X 1 b ^ p ∂P := by
    rw [hhalf_int]
    have h1t : X 1 true = 2 := by norm_num [X]
    have h1f : X 1 false = 0 := by norm_num [X]
    rw [h1t, h1f, Real.zero_rpow (zero_lt_one.trans hp).ne', mul_zero, add_zero]
    positivity
  have hdoob := hMg.submartingale.integral_rpow_iSup_Icc_le
    (fun t _ ↦ .of_forall fun b ↦ hnn t b)
    (.of_forall fun b t _ ↦ (hrc t b).mono Set.Ioi_subset_Ici_self) hp hmemLp
  have hle_true (t : ℝ≥0) : X t true ≤ 2 := by
    by_cases ht : (1 / 2 : ℝ≥0) ≤ t
    · simp only [X, ht, ↓reduceIte]; norm_num
    · simp only [X, ht, ↓reduceIte]; norm_num
  have hle_false (t : ℝ≥0) : X t false ≤ 1 := by
    by_cases ht : (1 / 2 : ℝ≥0) ≤ t
    · simp only [X, ht, ↓reduceIte]; norm_num
    · simp only [X, ht, ↓reduceIte]; norm_num
  have hsup_true : (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t true) = 2 := by
    refine le_antisymm (ciSup_le fun t ↦ hle_true t.1) ?_
    have hhalf : (1 / 2 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, by norm_num⟩
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t true) :=
      ⟨2, by rintro _ ⟨t, rfl⟩; exact hle_true t.1⟩
    have hval : X (⟨1 / 2, hhalf⟩ : Set.Icc (0 : ℝ≥0) 1) true = 2 := by norm_num [X]
    simpa only [hval] using le_ciSup hbdd ⟨1 / 2, hhalf⟩
  have hsup_false : (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t false) = 1 := by
    refine le_antisymm (ciSup_le fun t ↦ hle_false t.1) ?_
    have h0 : (0 : ℝ≥0) ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨le_rfl, bot_le⟩
    have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t false) :=
      ⟨1, by rintro _ ⟨t, rfl⟩; exact hle_false t.1⟩
    have hval : X (⟨0, h0⟩ : Set.Icc (0 : ℝ≥0) 1) false = 1 := by norm_num [X]
    simpa only [hval] using le_ciSup hbdd ⟨0, h0⟩
  have hsq_term : ∫ b, X 1 b ^ 2 ∂P = 2 := by
    rw [hhalf_int]
    have h1t : X 1 true = 2 := by norm_num [X]
    have h1f : X 1 false = 0 := by norm_num [X]
    rw [h1t, h1f]
    norm_num
  have hsq_sup : ∫ b, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t b) ^ 2 ∂P = 5 / 2 := by
    rw [hhalf_int, hsup_true, hsup_false]
    norm_num
  exact ⟨P, ℱ, X, hP, hMg, hnn, hrc, hnot_cont, hmemLp, hpos_mom, hdoob, hsq_term, hsq_sup⟩

/-- **Sharpness counterexample for right-continuity**: on `ℝ` with normalized Lebesgue measure
`volume.restrict (Set.Icc 0 1)` and constant Borel filtration, the spike process
`X t ω = 1_{t = ω}` is a nonnegative martingale with `X t =ᵐ[P] 0` for every `t` (so
`∫ X 1 ^ p = 0`), yet `⨆ t : Set.Icc 0 1, X t ω = 1` on `[0, 1]`, violating Doob's $L^p$ maximal
inequality for every `p > 1`. -/
theorem exists_non_rightContinuous_martingale_violating_continuous_doob {p : ℝ} (hp : 1 < p) :
    ∃ (P : Measure ℝ) (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ))
      (X : ℝ≥0 → ℝ → ℝ),
      IsProbabilityMeasure P ∧
      Martingale X ℱ P ∧
      (∀ t ω, 0 ≤ X t ω) ∧
      (∀ t, MemLp (X t) (ENNReal.ofReal p) P) ∧
      ∫ ω, X 1 ω ^ p ∂P = 0 ∧
      (∀ᵐ ω ∂P, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) = 1) ∧
      (p / (p - 1)) ^ p * ∫ ω, X 1 ω ^ p ∂P <
        ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p ∂P := by
  let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hP : IsProbabilityMeasure P := ⟨by simp [P, Real.volume_Icc]⟩
  let ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℝ≥0 (inferInstance : MeasurableSpace ℝ) le_rfl
  let X : ℝ≥0 → ℝ → ℝ := fun t ω ↦ ({(t : ℝ)} : Set ℝ).indicator (fun _ ↦ (1 : ℝ)) ω
  have hadp : StronglyAdapted ℱ X := fun t ↦ by
    change StronglyMeasurable (X t)
    exact stronglyMeasurable_const.indicator (measurableSet_singleton _)
  have hXae0 (t : ℝ≥0) : (0 : ℝ≥0 → ℝ → ℝ) t =ᵐ[P] X t := by
    rw [EventuallyEq, ae_iff]
    have hsing : P {(t : ℝ)} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq (measure_singleton _)) zero_le
    refine measure_mono_null (fun ω hω ↦ ?_) hsing
    by_contra hne
    exact hω (by simp only [X, Pi.zero_apply, Set.indicator_of_notMem hne])
  have hMg : Martingale X ℱ P := (martingale_zero ℝ ℱ P).congr hadp hXae0
  have hnn : ∀ t ω, 0 ≤ X t ω := fun t ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω
  have hmemLp (t : ℝ≥0) : MemLp (X t) (ENNReal.ofReal p) P :=
    (MemLp.zero : MemLp (0 : ℝ → ℝ) (ENNReal.ofReal p) P).ae_eq (hXae0 t)
  have hint1 : ∫ ω, X 1 ω ^ p ∂P = 0 := by
    have hpow_ae : (fun ω ↦ X 1 ω ^ p) =ᵐ[P] fun _ ↦ (0 : ℝ) :=
      (hXae0 1).symm.mono fun ω hω ↦ by
        dsimp only [Pi.zero_apply] at hω ⊢
        rw [hω, Real.zero_rpow (zero_lt_one.trans hp).ne']
    rw [integral_congr_ae hpow_ae, integral_zero]
  have hsup_eq : (fun ω ↦ ⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) =
      (Set.Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ)) := by
    ext ω
    by_cases hω : ω ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hω]
      refine le_antisymm (ciSup_le fun t ↦ ?_) ?_
      · exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)
      · let t₀ : ℝ≥0 := ⟨ω, hω.1⟩
        have ht₀ : t₀ ∈ Set.Icc (0 : ℝ≥0) 1 := ⟨bot_le, NNReal.coe_le_coe.mp hω.2⟩
        have hbdd : BddAbove (Set.range fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t ω) :=
          ⟨1, by
            rintro _ ⟨t, rfl⟩
            exact Set.indicator_apply_le' (fun _ ↦ le_rfl) (fun _ ↦ zero_le_one)⟩
        have hval : X (⟨t₀, ht₀⟩ : Set.Icc (0 : ℝ≥0) 1) ω = 1 :=
          Set.indicator_of_mem (Set.mem_singleton ω) _
        simpa only [hval] using le_ciSup hbdd ⟨t₀, ht₀⟩
    · rw [Set.indicator_of_notMem hω]
      have hzero : ∀ t : Set.Icc (0 : ℝ≥0) 1, X t ω = 0 := fun t ↦ by
        refine Set.indicator_of_notMem ?_ _
        intro hmem
        rw [Set.mem_singleton_iff] at hmem
        exact hω (hmem ▸ ⟨t.1.coe_nonneg, NNReal.coe_le_coe.mp t.2.2⟩)
      simp only [hzero, ciSup_const]
  have hsup_ae : ∀ᵐ ω ∂P, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) = 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ω hω
    change (fun x ↦ ⨆ t : Set.Icc (0 : ℝ≥0) 1, X t x) ω = 1
    rw [hsup_eq, Set.indicator_of_mem hω]
  have hint_sup : ∫ ω, (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p ∂P = 1 := by
    have hpow_ae : (fun ω ↦ (⨆ t : Set.Icc (0 : ℝ≥0) 1, X t ω) ^ p) =ᵐ[P] fun _ ↦ (1 : ℝ) :=
      hsup_ae.mono fun ω hω ↦ by dsimp only; rw [hω, Real.one_rpow]
    rw [integral_congr_ae hpow_ae, integral_const, smul_eq_mul, mul_one,
      Measure.real_def, measure_univ, ENNReal.toReal_one]
  refine ⟨P, ℱ, X, hP, hMg, hnn, hmemLp, hint1, hsup_ae, ?_⟩
  rw [hint1, hint_sup, mul_zero]
  exact zero_lt_one

end Witnesses

end

end

end MeasureTheory
