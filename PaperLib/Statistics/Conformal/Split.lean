module

public import PaperLib.Probability.Exchangeability.Randomization
public import Mathlib.Analysis.Convex.Quasiconvex
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.Probability.Process.EmpiricalMeasure
public import TauCeti.Probability.Quantile

import PaperLib.Data.Fintype.OrderStatistic
import TauCeti.Probability.Quantile.Finite

/-!
# Split Conformal Prediction

Finite-sample distribution-free predictive inference via split conformal prediction. Given
calibration scores `s : Fin n → ℝ` and a miscoverage level `α : ℝ`, the **conformal quantile**
`ProbabilityTheory.conformalQuantile α s` selects the `⌈(1 - α)(n + 1)⌉`-th smallest
calibration score in `EReal` (returning `⊥` when `1 ≤ α` and `⊤` when `α < 1 / (n + 1)`).
When `1 / (n + 1) < α < 1` and `n ≠ 0`, this matches the empirical quantile of
`TauCeti.Probability.empiricalMeasureOfFintype s` at level `(1 - α)(1 + 1 / n)`.

For a nonconformity score `s : 𝒳 → 𝒴 → ℝ` and calibration sample `cal : Fin n → 𝒳 × 𝒴`, the
**split conformal prediction set** `ProbabilityTheory.splitConformalSet s cal x α` collects all
candidate labels `y : 𝒴` whose score `s x y` does not exceed the conformal quantile. Under
quasiconvexity of `s x`, the prediction set is convex (and an interval when `𝒴 = ℝ`). Under
exchangeability of the `(n + 1)`-tuple of calibration and test observations, the split conformal
prediction set attains coverage at least `1 - α`, and at most `1 - α + 1 / (n + 1)` whenever
scores are almost surely pairwise distinct (including conditional on an independent random training
state via product measure).

## Main declarations

- `ProbabilityTheory.conformalQuantile`, `ProbabilityTheory.conformalQuantile_def`
- `ProbabilityTheory.conformalQuantile_of_one_le`,
  `ProbabilityTheory.conformalQuantile_of_lt_inv_succ`, `ProbabilityTheory.conformalQuantile_zero`,
  `ProbabilityTheory.conformalQuantile_eq_coe_of_mem_Ico`,
  `ProbabilityTheory.conformalQuantile_antitone_left`,
  `ProbabilityTheory.conformalQuantile_comp_perm`,
  `ProbabilityTheory.conformalQuantile_nonneg_of_forall_nonneg`,
  `ProbabilityTheory.conformalQuantile_max_zero_eq_max_zero`,
  `ProbabilityTheory.measurable_conformalQuantile`,
  `ProbabilityTheory.conformalQuantile_eq_quantile_empiricalMeasureOfFintype`
- `ProbabilityTheory.conformalQuantileFun`, `ProbabilityTheory.conformalQuantileFun_def`,
  `ProbabilityTheory.conformalQuantileFun_apply`,
  `ProbabilityTheory.monotone_conformalQuantileFun`,
  `ProbabilityTheory.conformalQuantileFun_of_nonpos`,
  `ProbabilityTheory.conformalQuantileFun_of_one_lt`
- `ProbabilityTheory.splitConformalSet`, `ProbabilityTheory.splitConformalSet_def`,
  `ProbabilityTheory.mem_splitConformalSet_iff`, `ProbabilityTheory.splitConformalSet_antitone`,
  `ProbabilityTheory.splitConformalSet_of_lt_inv_succ`,
  `ProbabilityTheory.convex_splitConformalSet_of_quasiconvexOn`,
  `ProbabilityTheory.ordConnected_splitConformalSet_of_quasiconvexOn`
- `ProbabilityTheory.IsExchangeable.comp_post`,
  `ProbabilityTheory.measureReal_le_conformalQuantile_of_isExchangeable`,
  `ProbabilityTheory.measureReal_le_conformalQuantile_le_of_ae_injective`,
  `ProbabilityTheory.measureReal_mem_splitConformalSet_ge`,
  `ProbabilityTheory.measureReal_mem_splitConformalSet_le_of_ae_injective`,
  `ProbabilityTheory.measureReal_prod_mem_splitConformalSet_ge`,
  `ProbabilityTheory.measureReal_prod_mem_splitConformalSet_le_of_ae_injective`
- `ProbabilityTheory.exists_splitConformalSet_unitCube_witness`,
  `ProbabilityTheory.exists_splitConformalSet_ties_overcoverage_witness`
-/

@[expose] public section

open MeasureTheory Set
open scoped Finset

namespace ProbabilityTheory

/-! ### Conformal quantiles -/

section ConformalQuantile

private lemma conformalReal_mem_Ioc_of_mem_Ico {α : ℝ} {n : ℕ}
    (hlo : 1 / ((n : ℝ) + 1) ≤ α) (hhi : α < 1) :
    0 < (1 - α) * ((n : ℝ) + 1) ∧ (1 - α) * ((n : ℝ) + 1) ≤ n := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have h1 : 1 ≤ α * ((n : ℝ) + 1) := (div_le_iff₀ hn1).mp hlo
  exact ⟨mul_pos (sub_pos.mpr hhi) hn1, by linarith⟩

private lemma lt_inv_succ_iff_nat_lt {α : ℝ} {n : ℕ} :
    α < 1 / ((n : ℝ) + 1) ↔ (n : ℝ) < (1 - α) * ((n : ℝ) + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [lt_div_iff₀ hn1]
  constructor <;> intro h <;> linarith

private lemma one_le_iff_mul_nonpos {α : ℝ} {n : ℕ} :
    1 ≤ α ↔ (1 - α) * ((n : ℝ) + 1) ≤ 0 := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  constructor
  · intro h
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn1.le
  · intro h
    have hsub : 1 - α ≤ 0 := nonpos_of_mul_nonpos_left h hn1
    linarith

/-- The finite-sample **conformal quantile** at miscoverage level `α : ℝ` for calibration scores
`s : Fin n → ℝ`, valued in `EReal`. Setting `r := (1 - α) * (n + 1)`, it returns `⊥` when
`r ≤ 0` (i.e. `1 ≤ α`), `⊤` when `n < r` (i.e. `α < 1 / (n + 1)`), and the `⌈r⌉`-th smallest
entry of `s` (at `0`-based index `⌈r⌉ - 1`) otherwise. -/
noncomputable def conformalQuantile (α : ℝ) {n : ℕ} (s : Fin n → ℝ) : EReal :=
  let r : ℝ := (1 - α) * ((n : ℝ) + 1)
  if hr0 : r ≤ 0 then (⊥ : EReal)
  else if hrn : (n : ℝ) < r then (⊤ : EReal)
  else
    let k : ℕ := Nat.ceil r
    ((TauCeti.orderStatistic
      ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.one_le_ceil_iff.mpr (lt_of_not_ge hr0))
        zero_lt_one) (Nat.ceil_le.mpr (le_of_not_gt hrn))⟩ s : ℝ) : EReal)

/-- Definitional expansion of `ProbabilityTheory.conformalQuantile`. -/
theorem conformalQuantile_def (α : ℝ) {n : ℕ} (s : Fin n → ℝ) :
    conformalQuantile α s =
      let r : ℝ := (1 - α) * ((n : ℝ) + 1)
      if hr0 : r ≤ 0 then (⊥ : EReal)
      else if hrn : (n : ℝ) < r then (⊤ : EReal)
      else
        let k : ℕ := Nat.ceil r
        ((TauCeti.orderStatistic
          ⟨k - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.one_le_ceil_iff.mpr (lt_of_not_ge hr0))
            zero_lt_one) (Nat.ceil_le.mpr (le_of_not_gt hrn))⟩ s : ℝ) : EReal) :=
  rfl

/-- When `1 ≤ α`, the conformal quantile equals `⊥` (producing an empty prediction set). -/
@[simp]
theorem conformalQuantile_of_one_le {α : ℝ} (hα : 1 ≤ α) {n : ℕ} (s : Fin n → ℝ) :
    conformalQuantile α s = ⊥ := by
  have hle : (1 - α) * ((n : ℝ) + 1) ≤ 0 := one_le_iff_mul_nonpos.mp hα
  rw [conformalQuantile_def]
  dsimp only
  split_ifs
  rfl

/-- When `α < 1 / (n + 1)`, the conformal quantile equals `⊤` (producing the full space). -/
theorem conformalQuantile_of_lt_inv_succ {α : ℝ} {n : ℕ} (hα : α < 1 / ((n : ℝ) + 1))
    (s : Fin n → ℝ) :
    conformalQuantile α s = ⊤ := by
  have hrn : (n : ℝ) < (1 - α) * ((n : ℝ) + 1) := lt_inv_succ_iff_nat_lt.mp hα
  have hr0 : ¬ (1 - α) * ((n : ℝ) + 1) ≤ 0 := not_le.mpr ((Nat.cast_nonneg n).trans_lt hrn)
  rw [conformalQuantile_def]
  dsimp only
  split_ifs
  rfl

/-- On an empty calibration sample (`n = 0`), the conformal quantile is `⊥` for `1 ≤ α` and `⊤`
for `α < 1`. -/
@[simp]
theorem conformalQuantile_zero (α : ℝ) (s : Fin 0 → ℝ) :
    conformalQuantile α s = if 1 ≤ α then ⊥ else ⊤ := by
  split_ifs with hα
  · exact conformalQuantile_of_one_le hα s
  · apply conformalQuantile_of_lt_inv_succ
    have hlt : α < 1 := lt_of_not_ge hα
    simpa using hlt

/-- For `α ∈ [1 / (n + 1), 1)`, the conformal quantile equals the `(⌈(1 - α)(n + 1)⌉ - 1)`-th
order statistic of `s` embedded in `EReal`. -/
theorem conformalQuantile_eq_coe_of_mem_Ico {α : ℝ} {n : ℕ} (s : Fin n → ℝ)
    (hlo : 1 / ((n : ℝ) + 1) ≤ α) (hhi : α < 1) :
    conformalQuantile α s =
      ((TauCeti.orderStatistic
        ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, by
          have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hhi
          have hk1 : 1 ≤ Nat.ceil ((1 - α) * ((n : ℝ) + 1)) := Nat.one_le_ceil_iff.mpr hr.1
          have hk2 : Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤ n := Nat.ceil_le.mpr hr.2
          omega⟩ s : ℝ) : EReal) := by
  have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hhi
  rw [conformalQuantile_def]
  dsimp only
  split_ifs with h1 h2
  · exact absurd h1 (not_le.mpr hr.1)
  · exact absurd h2 (not_lt.mpr hr.2)
  · rfl

/-- `conformalQuantile` is antitone in the miscoverage level `α`. -/
theorem conformalQuantile_antitone_left {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {n : ℕ} (s : Fin n → ℝ) :
    conformalQuantile α₂ s ≤ conformalQuantile α₁ s := by
  by_cases h2 : 1 ≤ α₂
  · rw [conformalQuantile_of_one_le h2]
    exact bot_le
  by_cases h1 : α₁ < 1 / ((n : ℝ) + 1)
  · rw [conformalQuantile_of_lt_inv_succ h1]
    exact le_top
  have h1_ge : 1 / ((n : ℝ) + 1) ≤ α₁ := le_of_not_gt h1
  have h2_ge : 1 / ((n : ℝ) + 1) ≤ α₂ := h1_ge.trans hα
  have h2_lt : α₂ < 1 := lt_of_not_ge h2
  have h1_lt : α₁ < 1 := hα.trans_lt h2_lt
  rw [conformalQuantile_eq_coe_of_mem_Ico s h2_ge h2_lt,
    conformalQuantile_eq_coe_of_mem_Ico s h1_ge h1_lt, EReal.coe_le_coe_iff]
  have hr_le : (1 - α₂) * ((n : ℝ) + 1) ≤ (1 - α₁) * ((n : ℝ) + 1) := by
    have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    exact mul_le_mul_of_nonneg_right (sub_le_sub_left hα 1) hn1
  have hceil : Nat.ceil ((1 - α₂) * ((n : ℝ) + 1)) ≤ Nat.ceil ((1 - α₁) * ((n : ℝ) + 1)) :=
    Nat.ceil_mono hr_le
  rw [← PaperLib.Fintype.orderStatistic_fin, ← PaperLib.Fintype.orderStatistic_fin]
  apply PaperLib.Fintype.orderStatistic_mono
  change Nat.ceil ((1 - α₂) * ((n : ℝ) + 1)) - 1 ≤ Nat.ceil ((1 - α₁) * ((n : ℝ) + 1)) - 1
  omega

/-- `conformalQuantile` is invariant under permutations of the calibration scores. -/
@[simp]
theorem conformalQuantile_comp_perm (α : ℝ) {n : ℕ} (s : Fin n → ℝ) (σ : Equiv.Perm (Fin n)) :
    conformalQuantile α (s ∘ σ) = conformalQuantile α s := by
  rw [conformalQuantile_def, conformalQuantile_def]
  dsimp only
  split_ifs with hr0 hrn
  · rfl
  · rfl
  · simp only [TauCeti.orderStatistic_comp_perm]

/-- If every calibration score is nonnegative and `α < 1`, the conformal quantile is nonnegative. -/
theorem conformalQuantile_nonneg_of_forall_nonneg {α : ℝ} (hα : α < 1) {n : ℕ} {s : Fin n → ℝ}
    (hs : ∀ i, 0 ≤ s i) :
    0 ≤ conformalQuantile α s := by
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · rw [conformalQuantile_of_lt_inv_succ hlt]
    exact le_top
  rw [conformalQuantile_eq_coe_of_mem_Ico s (le_of_not_gt hlt) hα]
  change ((0 : ℝ) : EReal) ≤ _
  rw [EReal.coe_le_coe_iff, ← PaperLib.Fintype.orderStatistic_fin]
  exact PaperLib.Fintype.le_orderStatistic_of_forall_le _ hs

/-- For `α < 1`, taking the positive part `max · 0` commutes with `conformalQuantile` (both on the
finite order-statistic regime and at `⊤`). -/
theorem conformalQuantile_max_zero_eq_max_zero {α : ℝ} (hα : α < 1) {n : ℕ} (s : Fin n → ℝ) :
    conformalQuantile α (fun i ↦ max (s i) 0) = max (conformalQuantile α s) 0 := by
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · simp [conformalQuantile_of_lt_inv_succ hlt]
  have hlo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt hlt
  rw [conformalQuantile_eq_coe_of_mem_Ico _ hlo hα, conformalQuantile_eq_coe_of_mem_Ico _ hlo hα]
  have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hα
  have hk_lt : Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1 < n :=
    Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.one_le_ceil_iff.mpr hr.1) zero_lt_one)
      (Nat.ceil_le.mpr hr.2)
  have hmono : Monotone (fun x : ℝ ↦ max x 0) := fun _ _ h ↦ max_le_max_right 0 h
  have hcomm := TauCeti.orderStatistic_comp_of_monotone (fun x : ℝ ↦ max x 0) hmono
    ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1, hk_lt⟩ s
  change ((TauCeti.orderStatistic _ ((fun x : ℝ ↦ max x 0) ∘ s) : ℝ) : EReal) = _
  rw [hcomm]
  rfl

/-- For fixed `α : ℝ` and `n : ℕ`, `conformalQuantile α` is a measurable function on
`Fin n → ℝ`. -/
@[fun_prop]
theorem measurable_conformalQuantile (α : ℝ) {n : ℕ} :
    Measurable (fun s : Fin n → ℝ ↦ conformalQuantile α s) := by
  by_cases hr0 : (1 - α) * ((n : ℝ) + 1) ≤ 0
  · have heq : (fun s : Fin n → ℝ ↦ conformalQuantile α s) = fun _ ↦ (⊥ : EReal) :=
      funext fun s ↦ by rw [conformalQuantile_def]; dsimp only; split_ifs; rfl
    exact heq ▸ measurable_const
  · by_cases hrn : (n : ℝ) < (1 - α) * ((n : ℝ) + 1)
    · have heq : (fun s : Fin n → ℝ ↦ conformalQuantile α s) = fun _ ↦ (⊤ : EReal) :=
        funext fun s ↦ by rw [conformalQuantile_def]; dsimp only; split_ifs; rfl
      exact heq ▸ measurable_const
    · have hk1 : 1 ≤ Nat.ceil ((1 - α) * ((n : ℝ) + 1)) :=
        Nat.one_le_ceil_iff.mpr (lt_of_not_ge hr0)
      have hk2 : Nat.ceil ((1 - α) * ((n : ℝ) + 1)) ≤ n := Nat.ceil_le.mpr (le_of_not_gt hrn)
      have heq : (fun s : Fin n → ℝ ↦ conformalQuantile α s) =
          fun s ↦ ((TauCeti.orderStatistic ⟨Nat.ceil ((1 - α) * ((n : ℝ) + 1)) - 1,
            by omega⟩ s : ℝ) : EReal) :=
        funext fun s ↦ by rw [conformalQuantile_def]; dsimp only; split_ifs; rfl
      exact heq ▸ continuous_coe_real_ereal.measurable.comp (TauCeti.measurable_orderStatistic _)

/-- For `1 / (n + 1) < α < 1` and `n ≠ 0`, `conformalQuantile α s` coincides with the quantile of
the empirical probability measure of `s` at level `(1 - α)(1 + 1 / n)`. -/
theorem conformalQuantile_eq_quantile_empiricalMeasureOfFintype {α : ℝ} {n : ℕ} [NeZero n]
    (hlo : 1 / ((n : ℝ) + 1) < α) (hhi : α < 1) (s : Fin n → ℝ) :
    conformalQuantile α s =
      ((TauCeti.Probability.empiricalMeasureOfFintype s : Measure ℝ).quantile
        ((1 - α) * (1 + 1 / (n : ℝ))) : EReal) := by
  rw [conformalQuantile_eq_coe_of_mem_Ico s hlo.le hhi, EReal.coe_eq_coe_iff]
  symm
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let r : ℝ := (1 - α) * ((n : ℝ) + 1)
  have hr_pos : 0 < r := mul_pos (sub_pos.mpr hhi) hn1_pos
  have hr_lt : r < (n : ℝ) := by
    have h1 : 1 < α * ((n : ℝ) + 1) := (div_lt_iff₀ hn1_pos).mp hlo
    dsimp only [r]
    linarith
  let u : ℝ := (1 - α) * (1 + 1 / (n : ℝ))
  have hu_eq : u = r / (n : ℝ) := by
    dsimp only [u, r]
    field_simp
  have hu : u ∈ Ioo 0 1 := by
    rw [hu_eq]
    exact ⟨div_pos hr_pos hn_pos, (div_lt_one hn_pos).mpr hr_lt⟩
  let _ : MeasurableSingletonClass (Fin n) := inferInstance
  let μ : Measure (Fin n) := uniformOn (Set.univ : Set (Fin n))
  let _ : IsProbabilityMeasure μ :=
    isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  rw [TauCeti.Probability.empiricalMeasureOfFintype_eq_map_uniformOn]
  refine (Measure.quantile_map_finite_eq_iff μ s hu).mpr ?_
  have hreal (p : Fin n → Prop) [DecidablePred p] :
      μ.real {i | p i} = (#(Finset.univ.filter p) : ℝ) / (n : ℝ) := by
    rw [measureReal_def, uniformOn_univ]
    have hpre : {i : Fin n | p i} = (Finset.univ.filter p : Finset (Fin n)) := by
      ext i
      simp
    rw [hpre, Measure.count_apply_finset, Fintype.card_fin, ENNReal.toReal_div,
      ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  let k : ℕ := Nat.ceil r
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr hr_pos
  have hk2 : k ≤ n := Nat.ceil_le.mpr hr_lt.le
  let q : ℝ := TauCeti.orderStatistic ⟨k - 1, by omega⟩ s
  constructor
  · have hlt : #{i : Fin n | s i < q} ≤ k - 1 := by
      by_contra h
      exact (lt_irrefl q) ((TauCeti.orderStatistic_lt_iff ⟨k - 1, by omega⟩ s q).mpr (not_le.mp h))
    have hpre : s ⁻¹' Iio q = {i : Fin n | s i < q} := rfl
    rw [hpre, hreal, hu_eq, div_lt_div_iff_of_pos_right hn_pos]
    have hceil_lt : (k : ℝ) - 1 < r := sub_lt_iff_lt_add.mpr (Nat.ceil_lt_add_one hr_pos.le)
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    exact lt_of_le_of_lt (le_trans (Nat.cast_le.mpr hlt) hk_cast.le) hceil_lt
  · have hle : k - 1 < #{i : Fin n | s i ≤ q} :=
      (TauCeti.orderStatistic_le_iff ⟨k - 1, by omega⟩ s q).mp le_rfl
    have hk_le_card : k ≤ #{i : Fin n | s i ≤ q} := by omega
    have hpre : s ⁻¹' Iic q = {i : Fin n | s i ≤ q} := rfl
    rw [hpre, hreal, hu_eq, div_le_div_iff_of_pos_right hn_pos]
    exact (Nat.le_ceil r).trans (Nat.cast_le.mpr hk_le_card)

/-- The **conformal quantile function** `τ ↦ conformalQuantile (1 - τ) s`, viewed as a monotone
function of the target coverage level `τ : ℝ`. -/
noncomputable def conformalQuantileFun {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) : EReal :=
  conformalQuantile (1 - τ) s

/-- Definitional unfolding of `ProbabilityTheory.conformalQuantileFun`. -/
theorem conformalQuantileFun_def {n : ℕ} (s : Fin n → ℝ) :
    conformalQuantileFun s = fun τ ↦ conformalQuantile (1 - τ) s :=
  rfl

/-- Evaluation of `ProbabilityTheory.conformalQuantileFun` at `τ : ℝ`. -/
@[simp, grind =]
theorem conformalQuantileFun_apply {n : ℕ} (s : Fin n → ℝ) (τ : ℝ) :
    conformalQuantileFun s τ = conformalQuantile (1 - τ) s :=
  rfl

/-- `conformalQuantileFun s` is monotone in the coverage level `τ : ℝ`. -/
theorem monotone_conformalQuantileFun {n : ℕ} (s : Fin n → ℝ) :
    Monotone (conformalQuantileFun s) := by
  intro τ₁ τ₂ hτ
  exact conformalQuantile_antitone_left (sub_le_sub_left hτ 1) s

/-- For nonpositive coverage levels `τ ≤ 0`, `conformalQuantileFun s τ = ⊥`. -/
theorem conformalQuantileFun_of_nonpos {n : ℕ} (s : Fin n → ℝ) {τ : ℝ} (hτ : τ ≤ 0) :
    conformalQuantileFun s τ = ⊥ :=
  conformalQuantile_of_one_le (by linarith) s

/-- For coverage levels `1 < τ`, `conformalQuantileFun s τ = ⊤`. -/
theorem conformalQuantileFun_of_one_lt {n : ℕ} (s : Fin n → ℝ) {τ : ℝ} (hτ : 1 < τ) :
    conformalQuantileFun s τ = ⊤ := by
  apply conformalQuantile_of_lt_inv_succ
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

end ConformalQuantile

/-! ### Split conformal prediction sets and quasiconvexity -/

section SplitConformalSet

/-- The **split conformal prediction set** at test feature `x : 𝒳` and miscoverage level `α : ℝ`,
constructed from a nonconformity score `s : 𝒳 → 𝒴 → ℝ` and calibration sample
`cal : Fin n → 𝒳 × 𝒴`: all labels `y : 𝒴` with `(s x y : EReal) ≤ conformalQuantile α (...)`. -/
def splitConformalSet {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) : Set 𝒴 :=
  {y | (s x y : EReal) ≤ conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2)}

/-- Definitional unfolding of `ProbabilityTheory.splitConformalSet`. -/
theorem splitConformalSet_def {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) :
    splitConformalSet s cal x α =
      {y | (s x y : EReal) ≤ conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2)} :=
  rfl

/-- Membership characterization for `ProbabilityTheory.splitConformalSet`. -/
@[simp, grind =]
theorem mem_splitConformalSet_iff {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) (α : ℝ) (y : 𝒴) :
    y ∈ splitConformalSet s cal x α ↔
      (s x y : EReal) ≤ conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2) :=
  Iff.rfl

/-- Split conformal prediction sets are antitone (nested decreasing) in `α`. -/
theorem splitConformalSet_antitone {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) :
    splitConformalSet s cal x α₂ ⊆ splitConformalSet s cal x α₁ := by
  intro y hy
  exact le_trans hy (conformalQuantile_antitone_left hα _)

/-- When `1 ≤ α`, the split conformal prediction set is empty. -/
@[simp]
theorem splitConformalSet_of_one_le {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α : ℝ} (hα : 1 ≤ α) :
    splitConformalSet s cal x α = ∅ := by
  ext y
  simp [conformalQuantile_of_one_le hα]

/-- When `α < 1 / (n + 1)`, the split conformal prediction set is the full label space `univ`. -/
theorem splitConformalSet_of_lt_inv_succ {𝒳 𝒴 : Type*} (s : 𝒳 → 𝒴 → ℝ) {n : ℕ}
    (cal : Fin n → 𝒳 × 𝒴) (x : 𝒳) {α : ℝ} (hα : α < 1 / ((n : ℝ) + 1)) :
    splitConformalSet s cal x α = Set.univ := by
  ext y
  simp [conformalQuantile_of_lt_inv_succ hα]

/-- If `s x` is quasiconvex on the label vector space `E`, then `splitConformalSet s cal x α` is
a convex subset of `E`. -/
theorem convex_splitConformalSet_of_quasiconvexOn {𝒳 E : Type*} [AddCommMonoid E] [Module ℝ E]
    (s : 𝒳 → E → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × E) (x : 𝒳) (α : ℝ)
    (hs : QuasiconvexOn ℝ Set.univ (s x)) :
    Convex ℝ (splitConformalSet s cal x α) := by
  cases hq : conformalQuantile α (fun i ↦ s (cal i).1 (cal i).2) with
  | bot =>
    have hempty : splitConformalSet s cal x α = ∅ := by
      ext y
      simp [splitConformalSet_def, hq]
    rw [hempty]
    exact convex_empty
  | top =>
    have huniv : splitConformalSet s cal x α = Set.univ := by
      ext y
      simp [splitConformalSet_def, hq]
    rw [huniv]
    exact convex_univ
  | coe r =>
    have hsub : splitConformalSet s cal x α = {y ∈ Set.univ | s x y ≤ r} := by
      ext y
      simp [splitConformalSet_def, hq]
    rw [hsub]
    exact hs r

/-- For real-valued labels (`𝒴 = ℝ`), if `s x` is quasiconvex on `ℝ`, then
`splitConformalSet s cal x α` is an order-connected interval. -/
theorem ordConnected_splitConformalSet_of_quasiconvexOn {𝒳 : Type*}
    (s : 𝒳 → ℝ → ℝ) {n : ℕ} (cal : Fin n → 𝒳 × ℝ) (x : 𝒳) (α : ℝ)
    (hs : QuasiconvexOn ℝ Set.univ (s x)) :
    (splitConformalSet s cal x α).OrdConnected :=
  (convex_splitConformalSet_of_quasiconvexOn s cal x α hs).ordConnected

end SplitConformalSet

/-! ### Finite-sample validity under exchangeability -/

section FiniteSampleValidity

/-- Post-composing an exchangeable, `μ`-almost everywhere measurable coordinate family with a
measurable map preserves exchangeability. -/
theorem IsExchangeable.comp_post {Ω ι α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {ξ : Ω → ι → α} {μ : Measure Ω}
    (hξ : IsExchangeable ξ μ) (hξ_meas : AEMeasurable ξ μ)
    {f : α → β} (hf : Measurable f) :
    IsExchangeable (fun ω i ↦ f (ξ ω i)) μ := by
  rw [isExchangeable_iff]
  intro σ
  let F : (ι → α) → (ι → β) := fun x i ↦ f (x i)
  have hF : Measurable F := Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hL : (fun ω i ↦ f (ξ ω (σ i))) = F ∘ (fun ω i ↦ ξ ω (σ i)) := rfl
  have hR : (fun ω i ↦ f (ξ ω i)) = F ∘ ξ := rfl
  rw [hL, hR, ← AEMeasurable.map_map_of_aemeasurable hF.aemeasurable
    (aemeasurable_comp_perm hξ_meas σ), hξ.map_comp_perm σ,
    AEMeasurable.map_map_of_aemeasurable hF.aemeasurable hξ_meas]

private lemma conformalEvent_measurableSet (α : ℝ) (n : ℕ) :
    MeasurableSet {v : Fin (n + 1) → ℝ |
      (v (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ v i.castSucc)} := by
  let lhs : (Fin (n + 1) → ℝ) → EReal := fun v ↦ (v (Fin.last n) : EReal)
  let rhs : (Fin (n + 1) → ℝ) → EReal := fun v ↦
    conformalQuantile α (fun i : Fin n ↦ v i.castSucc)
  have hlhs : Measurable lhs :=
    continuous_coe_real_ereal.measurable.comp (measurable_pi_apply (Fin.last n))
  have hrhs : Measurable rhs :=
    (measurable_conformalQuantile α).comp
      (Measurable.of_eval fun i : Fin n ↦ measurable_pi_apply i.castSucc)
  exact measurableSet_le hlhs hrhs

private lemma card_filter_swap_lt_eq {n : ℕ} (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    #{i : Fin n | v (Equiv.swap j (Fin.last n) i.castSucc) < v j} =
      #{m : Fin (n + 1) | v m < v j} := by
  refine Finset.card_bij
    (fun i _ ↦ Equiv.swap j (Fin.last n) i.castSucc) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.castSucc_injective n ((Equiv.swap j (Fin.last n)).injective h)
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    have hmj : m ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hm
    have hswap_ne : Equiv.swap j (Fin.last n) m ≠ Fin.last n := by
      intro h
      have h' : m = (Equiv.swap j (Fin.last n)).symm (Fin.last n) :=
        (Equiv.eq_symm_apply _).mpr h
      rw [Equiv.symm_swap, Equiv.swap_apply_right] at h'
      exact hmj h'
    have hlt : (Equiv.swap j (Fin.last n) m).val < n :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp (Equiv.swap j (Fin.last n) m).isLt)
        (fun h ↦ hswap_ne (Fin.ext h))
    refine ⟨⟨(Equiv.swap j (Fin.last n) m).val, hlt⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.castSucc_mk, Fin.eta]
      simpa [Equiv.swap_apply_self] using hm
    · simp [Fin.castSucc_mk]

private lemma swap_mem_conformal_iff {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (v : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    v (Equiv.swap j (Fin.last n) (Fin.last n)) ≤
      TauCeti.orderStatistic ⟨k - 1, by omega⟩
        (fun i : Fin n ↦ v (Equiv.swap j (Fin.last n) i.castSucc)) ↔
      v j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ v := by
  rw [Equiv.swap_apply_right, ← not_lt, ← not_lt]
  refine not_congr ?_
  rw [TauCeti.orderStatistic_lt_iff, TauCeti.orderStatistic_lt_iff, card_filter_swap_lt_eq]

private lemma card_filter_le_orderStatistic_ge {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (v : Fin (n + 1) → ℝ) :
    k ≤ #{j : Fin (n + 1) | v j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ v} := by
  have h := (TauCeti.orderStatistic_le_iff ⟨k - 1, by omega⟩ v
    (TauCeti.orderStatistic ⟨k - 1, by omega⟩ v)).mp le_rfl
  change k - 1 < _ at h
  omega

private lemma card_filter_le_orderStatistic_le_of_injective {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {v : Fin (n + 1) → ℝ} (hv : Function.Injective v) :
    #{j : Fin (n + 1) | v j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ v} ≤ k := by
  obtain ⟨j₀, hj₀⟩ := PaperLib.Fintype.exists_eq_orderStatistic
    ((⟨k - 1, by omega⟩ : Fin (n + 1)).cast (Fintype.card_fin (n + 1)).symm) v
  rw [PaperLib.Fintype.orderStatistic_fin] at hj₀
  have hlt_card :
      #{j : Fin (n + 1) | v j < TauCeti.orderStatistic ⟨k - 1, by omega⟩ v} ≤ k - 1 := by
    by_contra h
    exact (lt_irrefl (TauCeti.orderStatistic ⟨k - 1, by omega⟩ v))
      ((TauCeti.orderStatistic_lt_iff ⟨k - 1, by omega⟩ v
        (TauCeti.orderStatistic ⟨k - 1, by omega⟩ v)).mpr (not_le.mp h))
  have hsub : Finset.univ.filter (fun j : Fin (n + 1) ↦
        v j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ v) ⊆
      insert j₀ (Finset.univ.filter fun j : Fin (n + 1) ↦
        v j < TauCeti.orderStatistic ⟨k - 1, by omega⟩ v) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hj ⊢
    rcases lt_or_eq_of_le hj with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (hv (heq.trans hj₀.symm))
  have hcard := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

private lemma integrable_card_filter_le_orderStatistic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {n : ℕ} (S' : Ω → Fin (n + 1) → ℝ)
    (hS'_meas : Measurable S') (k : Fin (n + 1)) :
    Integrable (fun ω ↦ (#(Finset.univ.filter fun j : Fin (n + 1) ↦
      S' ω j ≤ TauCeti.orderStatistic k (S' ω)) : ℝ)) P := by
  classical
  have hmeas (j : Fin (n + 1)) :
      MeasurableSet {ω | S' ω j ≤ TauCeti.orderStatistic k (S' ω)} :=
    measurableSet_le ((measurable_pi_apply j).comp hS'_meas)
      ((TauCeti.measurable_orderStatistic k).comp hS'_meas)
  have heq : (fun ω ↦ (#(Finset.univ.filter fun j : Fin (n + 1) ↦
        S' ω j ≤ TauCeti.orderStatistic k (S' ω)) : ℝ)) =
      fun ω ↦ ∑ j : Fin (n + 1),
        ({ω' | S' ω' j ≤ TauCeti.orderStatistic k (S' ω')}).indicator (1 : Ω → ℝ) ω := by
    ext ω
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : S' ω j ≤ TauCeti.orderStatistic k (S' ω) <;> simp [hj]
  rw [heq]
  exact integrable_finsetSum _ fun j _ ↦ (integrable_const (1 : ℝ)).indicator (hmeas j)

private lemma mul_succ_measureReal_eq_integral_card {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Fin (n + 1) → ℝ}
    (hS : IsExchangeable S P) (hS_meas : AEMeasurable S P)
    (α : ℝ) (hlo : 1 / ((n : ℝ) + 1) ≤ α) (hhi : α < 1) :
    let k := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
    have hk : 1 ≤ k ∧ k ≤ n := by
      have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hhi
      exact ⟨Nat.one_le_ceil_iff.mpr hr.1, Nat.ceil_le.mpr hr.2⟩
    ((n : ℝ) + 1) * P.real {ω |
      (S ω (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} =
      ∫ ω, (#(Finset.univ.filter fun j : Fin (n + 1) ↦
        hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω)) : ℝ) ∂P := by
  intro k hk
  let E : Set (Fin (n + 1) → ℝ) := {v |
    (v (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ v i.castSucc)}
  have hE : MeasurableSet E := conformalEvent_measurableSet α n
  have hmeasA (j : Fin (n + 1)) : MeasurableSet
      {ω' | (fun m ↦ hS_meas.mk S ω' (Equiv.swap j (Fin.last n) m)) ∈ E} :=
    hE.preimage (measurable_comp_perm hS_meas.measurable_mk (Equiv.swap j (Fin.last n)))
  have hterm (j : Fin (n + 1)) : P.real {ω | S ω ∈ E} =
      ∫ ω, ({ω' | (fun m ↦ hS_meas.mk S ω' (Equiv.swap j (Fin.last n) m)) ∈ E}).indicator
        (1 : Ω → ℝ) ω ∂P := by
    have hperm := hS.measureReal_preimage_comp_perm hS_meas (Equiv.swap j (Fin.last n)) hE
    have hae : ({ω' | (fun m ↦ S ω' (Equiv.swap j (Fin.last n) m)) ∈ E} : Set Ω) =ᵐ[P]
        {ω' | (fun m ↦ hS_meas.mk S ω' (Equiv.swap j (Fin.last n) m)) ∈ E} := by
      filter_upwards [hS_meas.ae_eq_mk] with ω hω
      simp [hω]
    rw [← hperm, measureReal_congr hae, ← integral_indicator_one (hmeasA j)]
  have hsum : ((n : ℝ) + 1) * P.real {ω | S ω ∈ E} = ∑ j : Fin (n + 1),
      ∫ ω, ({ω' | (fun m ↦ hS_meas.mk S ω' (Equiv.swap j (Fin.last n) m)) ∈ E}).indicator
        (1 : Ω → ℝ) ω ∂P := by
    rw [← Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  change ((n : ℝ) + 1) * P.real {ω | S ω ∈ E} = _
  rw [hsum, ← integral_finsetSum _ (fun j _ ↦ show Integrable (fun ω ↦
      ({ω' | (fun m ↦ hS_meas.mk S ω' (Equiv.swap j (Fin.last n) m)) ∈ E}).indicator
        (1 : Ω → ℝ) ω) P from (integrable_const (1 : ℝ)).indicator (hmeasA j))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  have hmem (j : Fin (n + 1)) :
      ((fun m ↦ hS_meas.mk S ω (Equiv.swap j (Fin.last n) m)) ∈ E) ↔
        hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω) := by
    dsimp only [E]
    rw [Set.mem_ofPred_eq, conformalQuantile_eq_coe_of_mem_Ico _ hlo hhi, EReal.coe_le_coe_iff]
    exact swap_mem_conformal_iff hk.1 hk.2 (hS_meas.mk S ω) j
  classical
  dsimp only
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω)
  · simp [hj, (hmem j).mpr hj]
  · simp [hj, mt (hmem j).mp hj]

/-- **Finite-sample split conformal lower bound.** For any exchangeable, `P`-almost everywhere
measurable real score vector `S : Ω → Fin (n + 1) → ℝ` on a probability space `(Ω, P)` and any
`0 ≤ α`, the last (test) score is at most the `α`-conformal quantile of the first `n`
(calibration) scores with probability at least `1 - α`. -/
theorem measureReal_le_conformalQuantile_of_isExchangeable {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Fin (n + 1) → ℝ}
    (hS : IsExchangeable S P) (hS_meas : AEMeasurable S P) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real
      {ω | (S ω (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} := by
  by_cases h1 : 1 ≤ α
  · exact le_trans (sub_nonpos.mpr h1) measureReal_nonneg
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · have huniv : {ω | (S ω (Fin.last n) : EReal) ≤
        conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} = Set.univ := by
      ext ω
      simp [conformalQuantile_of_lt_inv_succ hlt]
    rw [huniv, probReal_univ]
    linarith
  have hlo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt hlt
  have hhi : α < 1 := lt_of_not_ge h1
  have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hhi
  let k := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr hr.1
  have hk2 : k ≤ n := Nat.ceil_le.mpr hr.2
  have hid := mul_succ_measureReal_eq_integral_card hS hS_meas α hlo hhi
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint := integrable_card_filter_le_orderStatistic (P := P) (hS_meas.mk S)
    hS_meas.measurable_mk ⟨k - 1, by omega⟩
  have hlow : (1 - α) * ((n : ℝ) + 1) ≤
      ∫ ω, (#(Finset.univ.filter fun j : Fin (n + 1) ↦
        hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω)) : ℝ) ∂P := by
    have hconst : (1 - α) * ((n : ℝ) + 1) = ∫ _ : Ω, (1 - α) * ((n : ℝ) + 1) ∂P := by simp
    rw [hconst]
    refine integral_mono_ae (integrable_const _) hint (Filter.Eventually.of_forall fun ω ↦ ?_)
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (card_filter_le_orderStatistic_ge hk1 hk2 _))
  dsimp only at hid
  rw [← hid, mul_comm ((n : ℝ) + 1)] at hlow
  exact le_of_mul_le_mul_right hlow hn1_pos

/-- **Finite-sample split conformal upper bound under almost-sure distinctness.** Under the
hypotheses of `measureReal_le_conformalQuantile_of_isExchangeable`, if additionally the coordinates
of `S` are almost surely pairwise distinct (`∀ᵐ ω ∂P, Function.Injective (S ω)`) and
`α ≤ 1 + 1 / (n + 1)` (in particular whenever `α ≤ 1`), then the coverage probability is at most
`1 - α + 1 / (n + 1)`. The upper bound `α ≤ 1 + 1 / (n + 1)` is sharp because when
`1 + 1 / (n + 1) < α` the event has probability `0` while `1 - α + 1 / (n + 1) < 0`. -/
theorem measureReal_le_conformalQuantile_le_of_ae_injective {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {S : Ω → Fin (n + 1) → ℝ}
    (hS : IsExchangeable S P) (hS_meas : AEMeasurable S P)
    (hS_inj : ∀ᵐ ω ∂P, Function.Injective (S ω))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real
      {ω | (S ω (Fin.last n) : EReal) ≤ conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} ≤
        1 - α + 1 / ((n : ℝ) + 1) := by
  by_cases h1 : 1 ≤ α
  · have hempty : {ω | (S ω (Fin.last n) : EReal) ≤
        conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} = ∅ := by
      ext ω
      simp [conformalQuantile_of_one_le h1]
    rw [hempty, measureReal_empty]
    linarith
  by_cases hlt : α < 1 / ((n : ℝ) + 1)
  · have hle1 : P.real {ω | (S ω (Fin.last n) : EReal) ≤
        conformalQuantile α (fun i : Fin n ↦ S ω i.castSucc)} ≤ 1 := measureReal_le_one
    linarith
  have hlo : 1 / ((n : ℝ) + 1) ≤ α := le_of_not_gt hlt
  have hhi : α < 1 := lt_of_not_ge h1
  have hr := conformalReal_mem_Ioc_of_mem_Ico hlo hhi
  let k := Nat.ceil ((1 - α) * ((n : ℝ) + 1))
  have hk1 : 1 ≤ k := Nat.one_le_ceil_iff.mpr hr.1
  have hk2 : k ≤ n := Nat.ceil_le.mpr hr.2
  have hid := mul_succ_measureReal_eq_integral_card hS hS_meas α hlo hhi
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hint := integrable_card_filter_le_orderStatistic (P := P) (hS_meas.mk S)
    hS_meas.measurable_mk ⟨k - 1, by omega⟩
  have hS'_inj : ∀ᵐ ω ∂P, Function.Injective (hS_meas.mk S ω) := by
    filter_upwards [hS_inj, hS_meas.ae_eq_mk] with ω hω_inj hω_eq
    simpa [← hω_eq] using hω_inj
  have hupp : ∫ ω, (#(Finset.univ.filter fun j : Fin (n + 1) ↦
      hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω)) : ℝ) ∂P ≤
      (1 - α) * ((n : ℝ) + 1) + 1 := by
    have hconst : (1 - α) * ((n : ℝ) + 1) + 1 =
        ∫ _ : Ω, (1 - α) * ((n : ℝ) + 1) + 1 ∂P := by simp
    rw [hconst]
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [hS'_inj] with ω hω
    have hcard_le : (#(Finset.univ.filter fun j : Fin (n + 1) ↦
        hS_meas.mk S ω j ≤ TauCeti.orderStatistic ⟨k - 1, by omega⟩ (hS_meas.mk S ω)) : ℝ) ≤ k :=
      Nat.cast_le.mpr (card_filter_le_orderStatistic_le_of_injective hk1 hk2 hω)
    exact hcard_le.trans (Nat.ceil_lt_add_one hr.1.le).le
  dsimp only at hid
  rw [← hid, mul_comm ((n : ℝ) + 1)] at hupp
  have hrhs : (1 - α) * ((n : ℝ) + 1) + 1 = (1 - α + 1 / ((n : ℝ) + 1)) * ((n : ℝ) + 1) := by
    field_simp
  rw [hrhs] at hupp
  exact le_of_mul_le_mul_right hupp hn1_pos

/-- **Split conformal prediction coverage lower bound.** For an exchangeable, `P`-almost everywhere
measurable `(n + 1)`-sample `Z : Ω → Fin (n + 1) → 𝒳 × 𝒴`, a jointly measurable score
`s : 𝒳 → 𝒴 → ℝ`, and `0 ≤ α`, the test label lies in the split conformal prediction set with
probability at least `1 - α`. -/
theorem measureReal_mem_splitConformalSet_ge {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s)) {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ P.real {ω |
      (Z ω (Fin.last n)).2 ∈
        splitConformalSet s (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} := by
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ s (Z ω i).1 (Z ω i).2
  have hS : IsExchangeable S P := hZ.comp_post hZ_meas hs
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦ hs.comp (measurable_pi_apply i)).comp_aemeasurable hZ_meas
  simpa [S, splitConformalSet_def] using
    measureReal_le_conformalQuantile_of_isExchangeable hS hS_meas hα

/-- **Split conformal prediction coverage upper bound under almost-sure score distinctness.**
Under the hypotheses of `measureReal_mem_splitConformalSet_ge`, if additionally the `n + 1`
nonconformity scores `i ↦ s (Z ω i).1 (Z ω i).2` are almost surely pairwise distinct and
`α ≤ 1 + 1 / (n + 1)` (in particular whenever `α ≤ 1`), then the coverage probability is at most
`1 - α + 1 / (n + 1)`. -/
theorem measureReal_mem_splitConformalSet_le_of_ae_injective {Ω 𝒳 𝒴 : Type*} [MeasurableSpace Ω]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒴] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : 𝒳 → 𝒴 → ℝ} (hs : Measurable (Function.uncurry s))
    (hZ_inj : ∀ᵐ ω ∂P, Function.Injective (fun i : Fin (n + 1) ↦ s (Z ω i).1 (Z ω i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    P.real {ω |
      (Z ω (Fin.last n)).2 ∈
        splitConformalSet s (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} ≤
      1 - α + 1 / ((n : ℝ) + 1) := by
  let S : Ω → Fin (n + 1) → ℝ := fun ω i ↦ s (Z ω i).1 (Z ω i).2
  have hS : IsExchangeable S P := hZ.comp_post hZ_meas hs
  have hS_meas : AEMeasurable S P :=
    (Measurable.of_eval fun i ↦ hs.comp (measurable_pi_apply i)).comp_aemeasurable hZ_meas
  simpa [S, splitConformalSet_def] using
    measureReal_le_conformalQuantile_le_of_ae_injective hS hS_meas hZ_inj hα

private lemma prodSplitConformalEvent_prep {Θ Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    (μ : Measure Θ) (P : Measure Ω) {n : ℕ}
    {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ_meas : AEMeasurable Z P)
    {s : Θ → 𝒳 → 𝒴 → ℝ} (hs : Measurable (fun p : Θ × 𝒳 × 𝒴 ↦ s p.1 p.2.1 p.2.2)) (α : ℝ) :
    MeasurableSet {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (s p.1) (fun i : Fin n ↦ hZ_meas.mk Z p.2 i.castSucc)
          (hZ_meas.mk Z p.2 (Fin.last n)).1 α} ∧
      ({p : Θ × Ω | (Z p.2 (Fin.last n)).2 ∈
          splitConformalSet (s p.1) (fun i : Fin n ↦ Z p.2 i.castSucc)
            (Z p.2 (Fin.last n)).1 α} : Set (Θ × Ω)) =ᵐ[μ.prod P]
        {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈
          splitConformalSet (s p.1) (fun i : Fin n ↦ hZ_meas.mk Z p.2 i.castSucc)
            (hZ_meas.mk Z p.2 (Fin.last n)).1 α} ∧
      ∀ θ : Θ, ({ω | (Z ω (Fin.last n)).2 ∈
          splitConformalSet (s θ) (fun i : Fin n ↦ Z ω i.castSucc) (Z ω (Fin.last n)).1 α} :
          Set Ω) =ᵐ[P]
        (Prod.mk θ ⁻¹' {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈
          splitConformalSet (s p.1) (fun i : Fin n ↦ hZ_meas.mk Z p.2 i.castSucc)
            (hZ_meas.mk Z p.2 (Fin.last n)).1 α}) := by
  have hlhs : Measurable (fun p : Θ × Ω ↦ (s p.1 (hZ_meas.mk Z p.2 (Fin.last n)).1
      (hZ_meas.mk Z p.2 (Fin.last n)).2 : EReal)) :=
    continuous_coe_real_ereal.measurable.comp
      (hs.comp (measurable_fst.prodMk ((measurable_pi_apply (Fin.last n)).comp
        (hZ_meas.measurable_mk.comp measurable_snd))))
  have hrhs : Measurable (fun p : Θ × Ω ↦ conformalQuantile α
      (fun i : Fin n ↦ s p.1 (hZ_meas.mk Z p.2 i.castSucc).1
        (hZ_meas.mk Z p.2 i.castSucc).2)) :=
    (measurable_conformalQuantile α).comp (Measurable.of_eval fun i : Fin n ↦
      hs.comp (measurable_fst.prodMk ((measurable_pi_apply i.castSucc).comp
        (hZ_meas.measurable_mk.comp measurable_snd))))
  refine ⟨?_, ?_, fun θ ↦ ?_⟩
  · simpa only [Set.mem_ofPred_eq, mem_splitConformalSet_iff] using measurableSet_le hlhs hrhs
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae hZ_meas.ae_eq_mk] with p hp
    simp only [mem_splitConformalSet_iff, hp]
  · filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_splitConformalSet_iff, hω]

/-- **Split conformal coverage lower bound with independent training randomness.** If a random
training state/sample on `(Θ, μ)` is independent of an exchangeable calibration-and-test sample
`Z : Ω → Fin (n + 1) → 𝒳 × 𝒴` on `(Ω, P)` (modeled by product measure `μ.prod P`), and the
trained nonconformity score `s : Θ → 𝒳 → 𝒴 → ℝ` is jointly measurable, then for `0 ≤ α` the
joint coverage probability under `μ.prod P` is at least `1 - α`. -/
theorem measureReal_prod_mem_splitConformalSet_ge {Θ Ω 𝒳 𝒴 : Type*} [MeasurableSpace Θ]
    [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : Θ → 𝒳 → 𝒴 → ℝ} (hs : Measurable (fun p : Θ × 𝒳 × 𝒴 ↦ s p.1 p.2.1 p.2.2))
    {α : ℝ} (hα : 0 ≤ α) :
    1 - α ≤ (μ.prod P).real {p : Θ × Ω |
      (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (s p.1) (fun i : Fin n ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} := by
  by_cases h1 : 1 ≤ α
  · exact le_trans (sub_nonpos.mpr h1) measureReal_nonneg
  have hprep := prodSplitConformalEvent_prep μ P hZ_meas hs α
  let E' : Set (Θ × Ω) := {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈
    splitConformalSet (s p.1) (fun i : Fin n ↦ hZ_meas.mk Z p.2 i.castSucc)
      (hZ_meas.mk Z p.2 (Fin.last n)).1 α}
  have h_section (θ : Θ) : ENNReal.ofReal (1 - α) ≤ P (Prod.mk θ ⁻¹' E') := by
    have hsθ : Measurable (Function.uncurry (s θ)) :=
      hs.comp (measurable_const.prodMk measurable_id)
    have hge := measureReal_mem_splitConformalSet_ge hZ hZ_meas hsθ hα
    rw [measureReal_congr (hprep.2.2 θ), measureReal_def] at hge
    exact ENNReal.ofReal_le_of_le_toReal hge
  have h_enn : ENNReal.ofReal (1 - α) ≤ (μ.prod P) E' := by
    rw [Measure.prod_apply hprep.1]
    calc
      ENNReal.ofReal (1 - α) = ∫⁻ _ : Θ, ENNReal.ofReal (1 - α) ∂μ := by simp
      _ ≤ ∫⁻ θ, P (Prod.mk θ ⁻¹' E') ∂μ := lintegral_mono h_section
  have h_toReal : 1 - α ≤ ((μ.prod P) E').toReal := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ.prod P) E')] at h_enn
    exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp h_enn
  rw [measureReal_def, measure_congr hprep.2.1]
  exact h_toReal

/-- **Split conformal coverage upper bound with independent training randomness and almost-surely
distinct scores.** Under the hypotheses of `measureReal_prod_mem_splitConformalSet_ge`, if
additionally `μ.prod P`-almost surely all `n + 1` scores `i ↦ s p.1 (Z p.2 i).1 (Z p.2 i).2` are
pairwise distinct and `α ≤ 1 + 1 / (n + 1)`, then the joint coverage probability under `μ.prod P`
is at most `1 - α + 1 / (n + 1)`. -/
theorem measureReal_prod_mem_splitConformalSet_le_of_ae_injective {Θ Ω 𝒳 𝒴 : Type*}
    [MeasurableSpace Θ] [MeasurableSpace Ω] [MeasurableSpace 𝒳] [MeasurableSpace 𝒴]
    {μ : Measure Θ} [IsProbabilityMeasure μ] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {Z : Ω → Fin (n + 1) → 𝒳 × 𝒴} (hZ : IsExchangeable Z P) (hZ_meas : AEMeasurable Z P)
    {s : Θ → 𝒳 → 𝒴 → ℝ} (hs : Measurable (fun p : Θ × 𝒳 × 𝒴 ↦ s p.1 p.2.1 p.2.2))
    (h_inj : ∀ᵐ p ∂(μ.prod P),
      Function.Injective (fun i : Fin (n + 1) ↦ s p.1 (Z p.2 i).1 (Z p.2 i).2))
    {α : ℝ} (hα : α ≤ 1 + 1 / ((n : ℝ) + 1)) :
    (μ.prod P).real {p : Θ × Ω |
      (Z p.2 (Fin.last n)).2 ∈
        splitConformalSet (s p.1) (fun i : Fin n ↦ Z p.2 i.castSucc) (Z p.2 (Fin.last n)).1 α} ≤
      1 - α + 1 / ((n : ℝ) + 1) := by
  have hprep := prodSplitConformalEvent_prep μ P hZ_meas hs α
  let E' : Set (Θ × Ω) := {p : Θ × Ω | (hZ_meas.mk Z p.2 (Fin.last n)).2 ∈
    splitConformalSet (s p.1) (fun i : Fin n ↦ hZ_meas.mk Z p.2 i.castSucc)
      (hZ_meas.mk Z p.2 (Fin.last n)).1 α}
  have h_section : ∀ᵐ θ ∂μ,
      P (Prod.mk θ ⁻¹' E') ≤ ENNReal.ofReal (1 - α + 1 / ((n : ℝ) + 1)) := by
    filter_upwards [Measure.ae_ae_of_ae_prod h_inj] with θ hθ_inj
    have hsθ : Measurable (Function.uncurry (s θ)) :=
      hs.comp (measurable_const.prodMk measurable_id)
    have hle := measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas hsθ hθ_inj hα
    rw [measureReal_congr (hprep.2.2 θ), measureReal_def] at hle
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top P _) (by linarith)).mpr hle
  have h_enn : (μ.prod P) E' ≤ ENNReal.ofReal (1 - α + 1 / ((n : ℝ) + 1)) := by
    rw [Measure.prod_apply hprep.1]
    calc
      ∫⁻ θ, P (Prod.mk θ ⁻¹' E') ∂μ
        ≤ ∫⁻ _ : Θ, ENNReal.ofReal (1 - α + 1 / ((n : ℝ) + 1)) ∂μ := lintegral_mono_ae h_section
      _ = ENNReal.ofReal (1 - α + 1 / ((n : ℝ) + 1)) := by simp
  rw [measureReal_def, measure_congr hprep.2.1]
  exact ENNReal.toReal_le_of_le_ofReal (by linarith) h_enn

end FiniteSampleValidity

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Positive non-vacuity witness on `unitCubeMeasure (Fin 3)` (two calibration points and one
test point, `α = 1 / 2`): an exchangeable sample on `ℝ × ℝ` with continuous residual score
`s x y = y - x` satisfies almost-sure score distinctness and achieves split conformal coverage in
`[1 / 2, 5 / 6]`. -/
theorem exists_splitConformalSet_unitCube_witness :
    ∃ (s : ℝ → ℝ → ℝ) (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry s) ∧
      IsExchangeable Z (unitCubeMeasure (Fin 3)) ∧
      Measurable Z ∧
      (∀ᵐ ω ∂unitCubeMeasure (Fin 3),
        Function.Injective (fun i : Fin 3 ↦ s (Z ω i).1 (Z ω i).2)) ∧
      (1 / 2 : ℝ) ≤ (unitCubeMeasure (Fin 3)).real {ω |
        (Z ω (Fin.last 2)).2 ∈
          splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} ∧
      (unitCubeMeasure (Fin 3)).real {ω |
        (Z ω (Fin.last 2)).2 ∈
          splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} ≤
        (5 / 6 : ℝ) := by
  let s : ℝ → ℝ → ℝ := fun x y ↦ y - x
  let f : ℝ → ℝ × ℝ := fun t ↦ (t, 2 * t)
  let Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ := fun ω i ↦ f (ω i)
  have hs : Measurable (Function.uncurry s) := by fun_prop
  have hf : Measurable f := by fun_prop
  have hZ : IsExchangeable Z (unitCubeMeasure (Fin 3)) :=
    (isExchangeable_id_unitCubeMeasure (Fin 3)).comp_post measurable_id.aemeasurable hf
  have hZ_meas : Measurable Z :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have h_ac : Measure.map (id : (Fin 3 → ℝ) → Fin 3 → ℝ) (unitCubeMeasure (Fin 3)) ≪ volume := by
    rw [Measure.map_id]
    exact unitCubeMeasure_absolutelyContinuous_volume (Fin 3)
  have h_inj_id : ∀ᵐ ω ∂unitCubeMeasure (Fin 3), Function.Injective ω :=
    ae_injective_of_map_absolutelyContinuous measurable_id.aemeasurable h_ac
  have h_inj : ∀ᵐ ω ∂unitCubeMeasure (Fin 3),
      Function.Injective (fun i : Fin 3 ↦ s (Z ω i).1 (Z ω i).2) := by
    filter_upwards [h_inj_id] with ω hω
    simpa [s, Z, f, two_mul] using hω
  have hge := measureReal_mem_splitConformalSet_ge hZ hZ_meas.aemeasurable hs (α := 1 / 2)
    (by norm_num)
  have hle := measureReal_mem_splitConformalSet_le_of_ae_injective hZ hZ_meas.aemeasurable hs
    h_inj (α := 1 / 2) (by norm_num)
  refine ⟨s, Z, hs, hZ, hZ_meas, h_inj, ?_, ?_⟩
  · norm_num at hge; exact hge
  · norm_num at hle; exact hle

/-- Sharpness witness for almost-sure distinctness: on `unitCubeMeasure (Fin 3)` (`n = 2`,
`α = 1 / 2`), an exchangeable sample with tied constant-zero scores `s (Z ω i).1 (Z ω i).2 = 0`
yields coverage probability `1 > 5 / 6 = 1 - 1 / 2 + 1 / (2 + 1)`, showing that the
almost-sure injectivity hypothesis in `measureReal_mem_splitConformalSet_le_of_ae_injective` cannot
be omitted. -/
theorem exists_splitConformalSet_ties_overcoverage_witness :
    ∃ (s : ℝ → ℝ → ℝ) (Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ),
      Measurable (Function.uncurry s) ∧
      IsExchangeable Z (unitCubeMeasure (Fin 3)) ∧
      Measurable Z ∧
      (unitCubeMeasure (Fin 3)).real {ω |
        (Z ω (Fin.last 2)).2 ∈
          splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} = 1 ∧
      (5 / 6 : ℝ) < (unitCubeMeasure (Fin 3)).real {ω |
        (Z ω (Fin.last 2)).2 ∈
          splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} := by
  let s : ℝ → ℝ → ℝ := fun x y ↦ y - x
  let f : ℝ → ℝ × ℝ := fun t ↦ (t, t)
  let Z : (Fin 3 → ℝ) → Fin 3 → ℝ × ℝ := fun ω i ↦ f (ω i)
  have hs : Measurable (Function.uncurry s) := by fun_prop
  have hf : Measurable f := by fun_prop
  have hZ : IsExchangeable Z (unitCubeMeasure (Fin 3)) :=
    (isExchangeable_id_unitCubeMeasure (Fin 3)).comp_post measurable_id.aemeasurable hf
  have hZ_meas : Measurable Z :=
    Measurable.of_eval fun i ↦ hf.comp (measurable_pi_apply i)
  have hcov : {ω : Fin 3 → ℝ | (Z ω (Fin.last 2)).2 ∈
      splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} =
      Set.univ := by
    ext ω
    simp only [mem_splitConformalSet_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true, s, Z, f,
      sub_self]
    rw [conformalQuantile_eq_coe_of_mem_Ico _ (by norm_num) (by norm_num), EReal.coe_le_coe_iff,
      ← PaperLib.Fintype.orderStatistic_fin, PaperLib.Fintype.orderStatistic_const]
  have hprob : (unitCubeMeasure (Fin 3)).real {ω |
      (Z ω (Fin.last 2)).2 ∈
        splitConformalSet s (fun i : Fin 2 ↦ Z ω i.castSucc) (Z ω (Fin.last 2)).1 (1 / 2)} = 1 := by
    rw [hcov, probReal_univ]
  refine ⟨s, Z, hs, hZ, hZ_meas, hprob, ?_⟩
  rw [hprob]
  norm_num

end Witnesses

end ProbabilityTheory
