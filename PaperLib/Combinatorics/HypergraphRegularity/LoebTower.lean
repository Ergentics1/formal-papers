module

public import PaperLib.Combinatorics.HypergraphRegularity.LoebCounting

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Top-Down Partition Towers in Loeb Product Spaces

This module provides internal-algebra finite union/intersection helpers, the strict lower
partition map `fullLower` and its fiber lemmas, the `{0, 1}`-valued fiber deviation bound,
and the top-down inductive construction of a multi-level internal partition tower with
prescribed counting-lemma parameters and `L¹` conditional-expectation accuracy.

## Main declarations

* `HypergraphRegularity.Loeb.LowerCode`: code space for the strict lower partition on `s`.
* `HypergraphRegularity.Loeb.fullLower`: full strict lower partition map on `s`.
* `HypergraphRegularity.Loeb.measure_inter_fiber_le_div_mul_l1`:
  fiber `L¹` bound for `{0, 1}`-valued indicators.
* `HypergraphRegularity.Loeb.exists_partition_tower`:
  top-down inductive construction of a level-`1 .. (r - 1)` internal partition tower with
  prescribed counting-lemma parameters and `L¹` conditional-expectation accuracy.
-/

open Set Finset Filter MeasureTheory
open scoped ENNReal Topology

namespace HypergraphRegularity.Loeb

/-! ### Section 1: Internal Algebra, Fiber, and Partition Helpers -/

public section

theorem biUnion_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} {S : Finset (Fin k)}
    {ι : Type*} (I : Finset ι) {A : ι → Set (UltraSpace k N)}
    (hA : ∀ i ∈ I, A i ∈ internalAlgebra S) :
    (⋃ i ∈ I, A i) ∈ internalAlgebra S := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using empty_mem_internalAlgebra (N := N) S
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left]
    exact (isSetRing_internalAlgebra S).union_mem (hA a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

theorem biInter_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} {S : Finset (Fin k)}
    {ι : Type*} (I : Finset ι) {A : ι → Set (UltraSpace k N)}
    (hA : ∀ i ∈ I, A i ∈ internalAlgebra S) :
    (⋂ i ∈ I, A i) ∈ internalAlgebra S := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using univ_mem_internalAlgebra (N := N) S
  | insert a s ha ih =>
    simp only [Finset.mem_insert, Set.iInter_iInter_eq_or_left]
    exact inter_mem_internalAlgebra (hA a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

/-- Code space for the strict lower partition on subsets of `s` of size `1, ..., |s| - 1`. -/
abbrev LowerCode {k : ℕ} (M : ℕ → ℕ) (s : Finset (Fin k)) : Type :=
  ∀ t : {t : Finset (Fin k) // t ∈ subSets (s.card - 1) s}, Fin (M t.1.card)

/-- The full strict lower partition map on `s`. -/
def fullLower {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card))
    (s : Finset (Fin k)) (x : UltraSpace k N) : LowerCode M s :=
  fun t ↦ π t.1 x

@[simp]
theorem fullLower_apply {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card))
    (s : Finset (Fin k)) (x : UltraSpace k N)
    (t : {t : Finset (Fin k) // t ∈ subSets (s.card - 1) s}) :
    fullLower π s x t = π t.1 x := by
  rfl

theorem mem_fullLower_fiber_self {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card))
    (s : Finset (Fin k)) (x : UltraSpace k N) :
    x ∈ fullLower π s ⁻¹' {(fun t ↦ π t.1 x : LowerCode M s)} := by
  rfl

theorem fullLower_fiber_eq_iInter {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card))
    (s : Finset (Fin k)) (a : LowerCode M s) :
    fullLower π s ⁻¹' {a} =
      ⋂ t : {t : Finset (Fin k) // t ∈ subSets (s.card - 1) s}, π t.1 ⁻¹' {a t} := by
  ext x
  simp [fullLower, funext_iff]

theorem fullLower_fiber_mem_internalAlgebra {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    {π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card)}
    {s : Finset (Fin k)}
    (hπ : ∀ t c, 1 ≤ t.card → t.card ≤ s.card - 1 → π t ⁻¹' {c} ∈ internalAlgebra t)
    (a : LowerCode M s) :
    fullLower π s ⁻¹' {a} ∈ internalAlgebra s := by
  rw [fullLower_fiber_eq_iInter]
  have h1 : (⋂ t : {t : Finset (Fin k) // t ∈ subSets (s.card - 1) s}, π t.1 ⁻¹' {a t}) =
      ⋂ t ∈ (Finset.univ : Finset {t : Finset (Fin k) // t ∈ subSets (s.card - 1) s}),
        π t.1 ⁻¹' {a t} := by
    ext x; simp
  rw [h1]
  refine biInter_mem_internalAlgebra Finset.univ fun t _ ↦ ?_
  have ht := mem_subSets.mp t.2
  exact internalAlgebra_mono ht.1 (hπ t.1 (a t) ht.2.1 ht.2.2)

theorem fullLower_fiber_measurableSet_lowerSigma {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    {π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card)}
    {s : Finset (Fin k)} (hs : 1 ≤ s.card)
    (hπ : ∀ t c, 1 ≤ t.card → t.card ≤ s.card - 1 → π t ⁻¹' {c} ∈ internalAlgebra t)
    (a : LowerCode M s) :
    MeasurableSet[lowerSigma s] (fullLower π s ⁻¹' {a}) := by
  rw [fullLower_fiber_eq_iInter]
  refine MeasurableSet.iInter fun t ↦ ?_
  have ht := mem_subSets.mp t.2
  have hss : t.1 ⊂ s := Finset.ssubset_iff_subset_ne.mpr ⟨ht.1, fun heq ↦ by
    have := congrArg Finset.card heq; omega⟩
  exact coordSigma_le_lowerSigma hss _
    (measurableSet_coordSigma_of_mem_internalAlgebra (hπ t.1 (a t) ht.2.1 ht.2.2))

theorem fullLower_fiber_eq_atomSet {k : ℕ} {N : ℕ → ℕ} {M : ℕ → ℕ}
    (π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card))
    (c : ∀ t : Finset (Fin k), Fin (M t.card)) (s : Finset (Fin k)) :
    fullLower π s ⁻¹' {(fun t ↦ c t.1 : LowerCode M s)} = atomSet π c (s.card - 1) s := by
  ext x
  rw [atomSet_def]
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, atomCell_def, funext_iff,
    fullLower_apply, Subtype.forall]

theorem finCondExpVal_cellCondExp_eq_atomDensity {k : ℕ} {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {M : ℕ → ℕ} {π : ∀ t : Finset (Fin k), UltraSpace k N → Fin (M t.card)}
    {s : Finset (Fin k)} (hs : 1 ≤ s.card)
    (hπ : ∀ t c, 1 ≤ t.card → t.card ≤ s.card - 1 → π t ⁻¹' {c} ∈ internalAlgebra t)
    (hπs : ∀ c, π s ⁻¹' {c} ∈ internalAlgebra s)
    (c : ∀ t : Finset (Fin k), Fin (M t.card)) :
    finCondExpVal (loebMeasure hN) (fullLower π s) (cellCondExp hN π s (c s)) (fun t ↦ c t.1) =
      atomDensity hN π c s := by
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have hfib : fullLower π s ⁻¹' {(fun t ↦ c t.1 : LowerCode M s)} = atomSet π c (s.card - 1) s :=
    fullLower_fiber_eq_atomSet π c s
  have hlower : MeasurableSet[lowerSigma s] (atomSet π c (s.card - 1) s) := by
    rw [← hfib]
    exact fullLower_fiber_measurableSet_lowerSigma hs hπ (fun t ↦ c t.1)
  have hcell_m : MeasurableSet (π s ⁻¹' {c s}) :=
    measurableSet_of_mem_internalAlgebra (hπs (c s))
  have hatom_m : MeasurableSet (atomSet π c (s.card - 1) s) :=
    lowerSigma_le_ambient s _ hlower
  have hind_int : Integrable ((π s ⁻¹' {c s}).indicator (fun _ ↦ (1 : ℝ))) μ :=
    (integrable_const (1 : ℝ)).indicator hcell_m
  have hind_mem : ∀ x, (π s ⁻¹' {c s}).indicator (fun _ ↦ (1 : ℝ)) x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x
    by_cases hx : x ∈ π s ⁻¹' {c s} <;> simp [hx]
  rw [finCondExpVal_def, atomDensity_def, cellCondExp_def, atomCell_def, hfib]
  split_ifs with h0
  · rfl
  · congr 1
    rw [setIntegral_unitCondExp hN s hind_int hind_mem hlower,
      ← integral_indicator hatom_m, Set.indicator_indicator, Set.inter_comm,
      integral_indicator_const (1 : ℝ) (hcell_m.inter hatom_m), smul_eq_mul, mul_one,
      Measure.real_def]

/-- For a `{0, 1}`-valued indicator `1_S`, any fiber `F = β ⁻¹' {a}` with conditional density
`α < 1 - θ` (`0 < θ ≤ 1 / 2`) satisfies `μ(S ∩ F) ≤ (1 / θ) * ∫_F |1_S - α| dμ`. -/
theorem measure_inter_fiber_le_div_mul_l1 {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {β : α → ι} {S : Set α} (hS : MeasurableSet S)
    {a : ι} (hF : MeasurableSet (β ⁻¹' {a}))
    {θ : ℝ} (hθ : 0 < θ) (hθhalf : θ ≤ 1 / 2)
    (hlt : finCondExpVal μ β (S.indicator (fun _ ↦ (1 : ℝ))) a < 1 - θ) :
    (μ (S ∩ β ⁻¹' {a})).toReal ≤
      (1 / θ) * ∫ x in β ⁻¹' {a},
        |S.indicator (fun _ ↦ (1 : ℝ)) x - finCondExpVal μ β (S.indicator (fun _ ↦ (1 : ℝ))) a|
        ∂μ := by
  let F : Set α := β ⁻¹' {a}
  let v : ℝ := finCondExpVal μ β (S.indicator (fun _ ↦ (1 : ℝ))) a
  by_cases h0 : μ F = 0
  · have hSF : μ (S ∩ F) = 0 := measure_mono_null Set.inter_subset_right h0
    have hnn : 0 ≤ (1 / θ) * ∫ x in F, |S.indicator (fun _ ↦ (1 : ℝ)) x - v| ∂μ :=
      mul_nonneg (by positivity) (setIntegral_nonneg hF fun _ _ ↦ abs_nonneg _)
    simpa [F, hSF] using hnn
  · have hFpos : 0 < (μ F).toReal := ENNReal.toReal_pos h0 (measure_ne_top μ F)
    have hintS : ∫ x in F, S.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = (μ (S ∩ F)).toReal := by
      rw [← integral_indicator hF, Set.indicator_indicator, Set.inter_comm,
        integral_indicator_const (1 : ℝ) (hS.inter hF), smul_eq_mul, mul_one, Measure.real_def]
    have hv_eq : v = (μ (S ∩ F)).toReal / (μ F).toReal := by
      change finCondExpVal μ β (S.indicator (fun _ ↦ (1 : ℝ))) a = _
      rw [finCondExpVal_def]
      change (if μ F = 0 then 0 else (∫ y in F, S.indicator (fun _ ↦ (1 : ℝ)) y ∂μ) /
        (μ F).toReal) = _
      rw [ite_eq_right h0, hintS]
    have hv_nn : 0 ≤ v := by rw [hv_eq]; positivity
    have hv_le1 : v ≤ 1 := by
      rw [hv_eq, div_le_one hFpos]
      exact ENNReal.toReal_mono (measure_ne_top μ F) (measure_mono Set.inter_subset_right)
    have hSF_eq : (μ (S ∩ F)).toReal = v * (μ F).toReal := by
      rw [hv_eq, div_mul_cancel₀ _ hFpos.ne']
    have hScF_eq : (μ (Sᶜ ∩ F)).toReal = (1 - v) * (μ F).toReal := by
      have hunion : (S ∩ F) ∪ (Sᶜ ∩ F) = F := by
        ext x; by_cases hx : x ∈ S <;> simp [hx]
      have hdisj : Disjoint (S ∩ F) (Sᶜ ∩ F) :=
        Set.disjoint_left.mpr fun x h1 h2 ↦ h2.1 h1.1
      have hadd := measure_union (μ := μ) hdisj (hS.compl.inter hF)
      rw [hunion] at hadd
      have haddR : (μ F).toReal = (μ (S ∩ F)).toReal + (μ (Sᶜ ∩ F)).toReal := by
        rw [hadd, ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      linarith
    have hpt : ∀ x, |S.indicator (fun _ ↦ (1 : ℝ)) x - v| =
        (1 - v) * S.indicator (fun _ ↦ (1 : ℝ)) x + v * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x := by
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
          mul_one, mul_zero, add_zero]
        exact abs_of_nonneg (by linarith)
      · simp only [Set.indicator_of_notMem hx, Set.indicator_of_mem (Set.mem_compl hx),
          mul_zero, zero_add, mul_one, zero_sub, abs_neg]
        exact abs_of_nonneg hv_nn
    have hint_eq : ∫ x in F, |S.indicator (fun _ ↦ (1 : ℝ)) x - v| ∂μ =
        2 * v * (1 - v) * (μ F).toReal := by
      simp_rw [hpt]
      have hi1 : IntegrableOn (fun x ↦ (1 - v) * S.indicator (fun _ ↦ (1 : ℝ)) x) F μ :=
        (((integrable_const (1 : ℝ)).indicator hS).const_mul _).integrableOn
      have hi2 : IntegrableOn (fun x ↦ v * Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x) F μ :=
        (((integrable_const (1 : ℝ)).indicator hS.compl).const_mul _).integrableOn
      have hintSc : ∫ x in F, Sᶜ.indicator (fun _ ↦ (1 : ℝ)) x ∂μ = (μ (Sᶜ ∩ F)).toReal := by
        rw [← integral_indicator hF, Set.indicator_indicator, Set.inter_comm,
          integral_indicator_const (1 : ℝ) (hS.compl.inter hF), smul_eq_mul, mul_one,
          Measure.real_def]
      rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, hintS, hintSc,
        hSF_eq, hScF_eq]
      ring
    change (μ (S ∩ F)).toReal ≤ (1 / θ) * ∫ x in F, |S.indicator (fun _ ↦ (1 : ℝ)) x - v| ∂μ
    rw [hSF_eq, hint_eq]
    have hcoeff : v ≤ (1 / θ) * (2 * v * (1 - v)) := by
      have h1 : 2 ≤ 1 / θ := by
        rw [le_div_iff₀ hθ]
        linarith
      by_cases hv : v ≤ 1 / 2
      · have h2 : v ≤ 2 * v * (1 - v) := by nlinarith
        have h3 : 1 ≤ 1 / θ := by linarith
        nlinarith
      · push Not at hv
        have h2 : θ < 1 - v := by linarith [show v < 1 - θ from hlt]
        have h3 : 1 < 2 * v := by linarith
        have h4 : θ < 2 * v * (1 - v) := by nlinarith
        have h5 : 1 ≤ (1 / θ) * (2 * v * (1 - v)) := by
          rw [one_div, ← div_eq_inv_mul, one_le_div hθ]
          exact h4.le
        linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hFpos.le
    simpa [mul_assoc] using hmul

end

/-! ### Section 2: Top-Down Partition Tower Construction -/

/-- Updating a partition hierarchy at a single cardinality level `low'`. -/
private def updateLevel {k : ℕ} {N : ℕ → ℕ}
    (M : ℕ → ℕ) (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (low' M_new : ℕ) (π_new : Finset (Fin k) → UltraSpace k N → Fin M_new) :
    ∀ s : Finset (Fin k), UltraSpace k N → Fin (if s.card = low' then M_new else M s.card) :=
  fun s x ↦
    if h : s.card = low' then Fin.cast (by simp [h]) (π_new s x)
    else Fin.cast (by simp [h]) (π s x)

private lemma updateLevel_preimage_eq {k : ℕ} {N : ℕ → ℕ}
    (M : ℕ → ℕ) (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (low' M_new : ℕ) (π_new : Finset (Fin k) → UltraSpace k N → Fin M_new)
    {s : Finset (Fin k)} (hs : s.card = low')
    (c : Fin (if s.card = low' then M_new else M s.card)) :
    updateLevel M π low' M_new π_new s ⁻¹' {c} =
      π_new s ⁻¹' {Fin.cast (by simp [hs]) c} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, updateLevel, hs, ↓reduceDIte]
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

private lemma updateLevel_preimage_ne {k : ℕ} {N : ℕ → ℕ}
    (M : ℕ → ℕ) (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
    (low' M_new : ℕ) (π_new : Finset (Fin k) → UltraSpace k N → Fin M_new)
    {s : Finset (Fin k)} (hs : s.card ≠ low')
    (c : Fin (if s.card = low' then M_new else M s.card)) :
    updateLevel M π low' M_new π_new s ⁻¹' {c} =
      π s ⁻¹' {Fin.cast (by simp [hs]) c} := by
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff, updateLevel, hs, ↓reduceDIte]
  constructor
  · intro h; rw [← h]; simp
  · intro h; rw [h]; simp

public section

/-- Top-down inductive construction of a level-`1 .. (r - 1)` internal partition tower with
prescribed counting-lemma parameters `R, δ, γ, η` and `L¹` conditional-expectation accuracy
on `fullLower π s` for both top-level sets `S e` (`|e| = r`) and intermediate cells
(`2 ≤ |s| ≤ r - 1`). -/
theorem exists_partition_tower {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {N : ℕ → ℕ} (hN : ∀ n, 0 < N n)
    {ε₁ : ℝ} (hε₁ : 0 < ε₁) (hε₁_le : ε₁ ≤ 1)
    (S : {e : Finset (Fin k) // e.card = r} → Set (UltraSpace k N))
    (hS : ∀ e, MeasurableSet[lowerSigma e.1] (S e)) :
    ∃ (M : ℕ → ℕ) (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
      (R δ γ η : ℕ → ℝ),
      (∀ l, 1 ≤ l → l ≤ r - 1 → 0 < M l) ∧
      (∀ s c, 1 ≤ s.card → s.card ≤ r - 1 → π s ⁻¹' {c} ∈ internalAlgebra s) ∧
      R (r - 1) = 1 / (16 * (k.choose r : ℝ)) ∧
      η r = ε₁ / (64 * (k.choose r : ℝ) * ((r : ℝ) + 1)) ∧
      (∀ l, 1 ≤ l → l ≤ r - 1 → 0 < R l ∧ R l ≤ 1) ∧
      (∀ l, 2 ≤ l → l ≤ r - 1 → 0 < δ l ∧ δ l ≤ 1) ∧
      (∀ l, 2 ≤ l → l ≤ r - 1 → 0 < γ l) ∧
      (∀ l, 2 ≤ l → l ≤ r - 1 →
        δ l = ε₁ / (4 * ((r : ℝ) + 1) * (k.choose l : ℝ) * (M l : ℝ))) ∧
      (∀ l, 2 ≤ l → l ≤ r - 1 →
        η l = ε₁ * γ l / (8 * ((r : ℝ) + 1) * (k.choose l : ℝ) * (M l : ℝ))) ∧
      (∀ l, 2 ≤ l → l ≤ r - 1 →
        2 * (k.choose l : ℝ) * γ l + ((k.choose l : ℝ) + 1) * R (l - 1) ≤
          R l * (δ l) ^ (k.choose l)) ∧
      (∀ e : {e : Finset (Fin k) // e.card = r},
        ∫ x, |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
          finCondExp (loebMeasure hN) (fullLower π e.1)
            ((S e).indicator (fun _ ↦ (1 : ℝ))) x| ∂(loebMeasure hN) < η r) ∧
      (∀ (s : Finset (Fin k)) (c : Fin (M s.card)),
        2 ≤ s.card → s.card ≤ r - 1 →
        ∫ x, |cellCondExp hN π s c x -
          finCondExp (loebMeasure hN) (fullLower π s)
            (cellCondExp hN π s c) x| ∂(loebMeasure hN) < η s.card) := by
  classical
  let μ : Measure (UltraSpace k N) := loebMeasure hN
  have hchoose_pos : ∀ l, l ≤ k → (0 : ℝ) < (k.choose l : ℝ) := fun l hl ↦
    Nat.cast_pos.mpr (Nat.choose_pos hl)
  have hchoose_ge1 : ∀ l, l ≤ k → (1 : ℝ) ≤ (k.choose l : ℝ) := fun l hl ↦ by
    exact_mod_cast Nat.choose_pos hl
  -- Upward induction on `d = 0, ..., r - 2`, building levels `low = r - 1 - d` up to `r - 1`.
  have htower : ∀ d : ℕ, d ≤ r - 2 →
      let low := r - 1 - d
      ∃ (M : ℕ → ℕ) (π : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M s.card))
        (R δ γ η : ℕ → ℝ),
        (∀ l, low ≤ l → l ≤ r - 1 → 0 < M l) ∧
        (∀ s c, low ≤ s.card → s.card ≤ r - 1 → π s ⁻¹' {c} ∈ internalAlgebra s) ∧
        R (r - 1) = 1 / (16 * (k.choose r : ℝ)) ∧
        η r = ε₁ / (64 * (k.choose r : ℝ) * ((r : ℝ) + 1)) ∧
        (∀ l, low ≤ l → l ≤ r - 1 → 0 < R l ∧ R l ≤ 1) ∧
        (∀ l, low + 1 ≤ l → l ≤ r - 1 → 0 < δ l ∧ δ l ≤ 1) ∧
        (∀ l, low + 1 ≤ l → l ≤ r - 1 → 0 < γ l) ∧
        (∀ l, low + 1 ≤ l → l ≤ r - 1 →
          δ l = ε₁ / (4 * ((r : ℝ) + 1) * (k.choose l : ℝ) * (M l : ℝ))) ∧
        (∀ l, low + 1 ≤ l → l ≤ r - 1 →
          η l = ε₁ * γ l / (8 * ((r : ℝ) + 1) * (k.choose l : ℝ) * (M l : ℝ))) ∧
        (∀ l, low + 1 ≤ l → l ≤ r - 1 →
          2 * (k.choose l : ℝ) * γ l + ((k.choose l : ℝ) + 1) * R (l - 1) ≤
            R l * (δ l) ^ (k.choose l)) ∧
        (∀ e : {e : Finset (Fin k) // e.card = r},
          let β : UltraSpace k N →
              {t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M (r - 1)) :=
            fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
          ∫ x, |(S e).indicator (fun _ ↦ (1 : ℝ)) x -
            finCondExp μ β ((S e).indicator (fun _ ↦ (1 : ℝ))) x| ∂μ < η r / 2) ∧
        (∀ (s : Finset (Fin k)) (c : Fin (M s.card)),
          low + 1 ≤ s.card → s.card ≤ r - 1 →
          let β : UltraSpace k N →
              {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} → Fin (M (s.card - 1)) :=
            fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
          ∫ x, |cellCondExp hN π s c x -
            finCondExp μ β (cellCondExp hN π s c) x| ∂μ < η s.card / 2) := by
    intro d
    induction d with
    | zero =>
      intro _
      dsimp only [Nat.sub_zero]
      let Rtop : ℝ := 1 / (16 * (k.choose r : ℝ))
      let ηtop : ℝ := ε₁ / (64 * (k.choose r : ℝ) * ((r : ℝ) + 1))
      have hNr : (1 : ℝ) ≤ (k.choose r : ℝ) := hchoose_ge1 r hrk
      have hRtop_pos : 0 < Rtop := by positivity
      have hRtop_le1 : Rtop ≤ 1 := by
        dsimp only [Rtop]
        rw [div_le_one (by positivity)]
        linarith
      have hηtop_pos : 0 < ηtop := by positivity
      obtain ⟨Mtop, hMtop, πtop, hπtop, happrox⟩ :=
        exists_levelPartition_l1_approx hN (j := r) (by omega)
          (Q := {e : Finset (Fin k) // e.card = r})
          (target := fun e ↦ e.1) (htarget := fun e ↦ e.2)
          (f := fun e ↦ (S e).indicator (fun _ ↦ (1 : ℝ)))
          (hf_meas := fun e ↦ measurable_const.indicator (hS e))
          (hf_mem := fun e x ↦ by by_cases hx : x ∈ S e <;> simp [hx])
          (η := ηtop / 2) (by positivity)
      refine ⟨fun _ ↦ Mtop, fun s ↦ πtop s, fun _ ↦ Rtop, fun _ ↦ 1, fun _ ↦ 1,
        fun _ ↦ ηtop, ?_, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l _ _; exact hMtop
      · intro s c h1 h2
        exact hπtop s c (by omega)
      · intro l _ _; exact ⟨hRtop_pos, hRtop_le1⟩
      · intro l h1 h2; omega
      · intro l h1 h2; omega
      · intro l h1 h2; omega
      · intro l h1 h2; omega
      · intro l h1 h2; omega
      · intro e
        simpa using happrox e
      · intro s _ h1 h2; omega
    | succ d' ih =>
      intro hd'
      obtain ⟨M, π, R, δ, γ, η, hM_pos, hπ_mem, hR_top, hη_top, hR_bdd, hδ_bdd, hγ_pos,
        hδ_eq, hη_eq, hparam, htop_approx, hmid_approx⟩ := ih (by omega)
      let low : ℕ := r - 1 - d'
      let low' : ℕ := r - 1 - (d' + 1)
      have hlow_ge2 : 2 ≤ low := by omega
      have hlow_le : low ≤ r - 1 := by omega
      have hlow'_eq : low' = low - 1 := by omega
      have hlow'_lt : low' < low := by omega
      have hMlow_pos : (0 : ℝ) < (M low : ℝ) := Nat.cast_pos.mpr (hM_pos low le_rfl hlow_le)
      have hMlow_ge1 : (1 : ℝ) ≤ (M low : ℝ) := by
        exact_mod_cast hM_pos low le_rfl hlow_le
      have hClow_pos : (0 : ℝ) < (k.choose low : ℝ) := hchoose_pos low (by omega)
      have hClow_ge1 : (1 : ℝ) ≤ (k.choose low : ℝ) := hchoose_ge1 low (by omega)
      have hRlow_pos : 0 < R low := (hR_bdd low le_rfl hlow_le).1
      let δ_low : ℝ := ε₁ / (4 * ((r : ℝ) + 1) * (k.choose low : ℝ) * (M low : ℝ))
      have hδ_low_pos : 0 < δ_low := by positivity
      have hδ_low_le1 : δ_low ≤ 1 := by
        dsimp only [δ_low]
        rw [div_le_one (by positivity)]
        have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
        nlinarith [mul_le_mul hClow_ge1 hMlow_ge1 zero_le_one (by positivity)]
      let γ_low : ℝ := R low * (δ_low) ^ (k.choose low) / (4 * (k.choose low : ℝ))
      have hγ_low_pos : 0 < γ_low := by positivity
      let R_low' : ℝ :=
        min 1 (R low * (δ_low) ^ (k.choose low) / (2 * ((k.choose low : ℝ) + 1)))
      have hR_low'_pos : 0 < R_low' := lt_min zero_lt_one (by positivity)
      have hR_low'_le1 : R_low' ≤ 1 := min_le_left _ _
      let η_low : ℝ := ε₁ * γ_low / (8 * ((r : ℝ) + 1) * (k.choose low : ℝ) * (M low : ℝ))
      have hη_low_pos : 0 < η_low := by positivity
      obtain ⟨M_new, hM_new, π_new, hπ_new, happrox_low⟩ :=
        exists_levelPartition_l1_approx hN (j := low) (by omega)
          (Q := {s : Finset (Fin k) // s.card = low} × Fin (M low))
          (target := fun q ↦ q.1.1) (htarget := fun q ↦ q.1.2)
          (f := fun q ↦ cellCondExp hN π q.1.1 (Fin.cast (congrArg M q.1.2.symm) q.2))
          (hf_meas := fun q ↦ measurable_cellCondExp hN π q.1.1 _)
          (hf_mem := fun q x ↦ cellCondExp_mem_Icc hN π q.1.1 _ x)
          (η := η_low / 2) (by positivity)
      let M' : ℕ → ℕ := fun l ↦ if l = low' then M_new else M l
      let π' : ∀ s : Finset (Fin k), UltraSpace k N → Fin (M' s.card) :=
        updateLevel M π low' M_new π_new
      let R' : ℕ → ℝ := fun l ↦ if l = low' then R_low' else R l
      let δ' : ℕ → ℝ := fun l ↦ if l = low then δ_low else δ l
      let γ' : ℕ → ℝ := fun l ↦ if l = low then γ_low else γ l
      let η' : ℕ → ℝ := fun l ↦ if l = low then η_low else η l
      refine ⟨M', π', R', δ', γ', η', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l h1 h2
        dsimp only [M']
        split_ifs with hl
        · exact hM_new
        · exact hM_pos l (by omega) h2
      · intro s c h1 h2
        by_cases hs : s.card = low'
        · rw [updateLevel_preimage_eq M π low' M_new π_new hs c]
          exact hπ_new s _ (by omega)
        · rw [updateLevel_preimage_ne M π low' M_new π_new hs c]
          exact hπ_mem s _ (by omega) h2
      · dsimp only [R']
        rw [ite_eq_right (by omega), hR_top]
      · dsimp only [η']
        rw [ite_eq_right (by omega), hη_top]
      · intro l h1 h2
        dsimp only [R']
        split_ifs with hl
        · exact ⟨hR_low'_pos, hR_low'_le1⟩
        · exact hR_bdd l (by omega) h2
      · intro l h1 h2
        dsimp only [δ']
        split_ifs with hl
        · exact ⟨hδ_low_pos, hδ_low_le1⟩
        · exact hδ_bdd l (by omega) h2
      · intro l h1 h2
        dsimp only [γ']
        split_ifs with hl
        · exact hγ_low_pos
        · exact hγ_pos l (by omega) h2
      · intro l h1 h2
        dsimp only [δ', M']
        split_ifs with hl1 hl2
        · omega
        · subst hl1; rfl
        · omega
        · exact hδ_eq l (by omega) h2
      · intro l h1 h2
        dsimp only [η', γ', M']
        split_ifs with hl1 hl2
        · omega
        · subst hl1; rfl
        · omega
        · exact hη_eq l (by omega) h2
      · intro l h1 h2
        by_cases hl : l = low
        · subst hl
          dsimp only [γ', R', δ']
          rw [ite_eq_left rfl, ite_eq_left hlow'_eq.symm, ite_eq_right (by omega), ite_eq_left rfl]
          have h1' : 2 * (k.choose low : ℝ) * γ_low =
              R low * (δ_low) ^ (k.choose low) / 2 := by
            dsimp only [γ_low]
            field_simp [hClow_pos.ne']
            ring
          have h2' : ((k.choose low : ℝ) + 1) * R_low' ≤
              R low * (δ_low) ^ (k.choose low) / 2 := by
            have hle := min_le_right 1
              (R low * (δ_low) ^ (k.choose low) / (2 * ((k.choose low : ℝ) + 1)))
            have hpos : (0 : ℝ) < (k.choose low : ℝ) + 1 := by positivity
            calc ((k.choose low : ℝ) + 1) * R_low'
                ≤ ((k.choose low : ℝ) + 1) *
                    (R low * (δ_low) ^ (k.choose low) / (2 * ((k.choose low : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_left hle hpos.le
              _ = R low * (δ_low) ^ (k.choose low) / 2 := by
                  field_simp [hpos.ne']
          linarith
        · dsimp only [γ', R', δ']
          rw [ite_eq_right hl, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hl]
          exact hparam l (by omega) h2
      · intro e
        dsimp only [η']
        rw [ite_eq_right (by omega)]
        let β₀ : UltraSpace k N →
            {t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M (r - 1)) :=
          fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
        let eCast : ({t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M (r - 1))) ≃
            ({t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M' (r - 1))) :=
          Equiv.piCongrRight fun _ ↦
            (Fin.castOrderIso (by dsimp only [M']; rw [ite_eq_right (by omega)])).toEquiv
        have hβ_eq : (fun x (t : {t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)}) ↦
            Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π' t.1 x)) =
            eCast ∘ β₀ := by
          funext x t
          have htne : t.1.card ≠ low' := by
            have htc := (Finset.mem_powersetCard.mp t.2).2; omega
          apply Fin.ext
          simp [eCast, β₀, π', updateLevel, htne]
        rw [hβ_eq]
        simp_rw [finCondExp_comp_equiv eCast β₀]
        exact htop_approx e
      · intro s c h1 h2
        by_cases hs : s.card = low
        · dsimp only [η']
          rw [ite_eq_left hs]
          have hM's : M' s.card = M s.card := by
            dsimp only [M']; rw [ite_eq_right (by omega)]
          have hcell_eq : cellCondExp hN π' s c =
              cellCondExp hN π s (Fin.cast hM's c) := by
            rw [cellCondExp_def, cellCondExp_def]
            congr 2
            exact updateLevel_preimage_ne M π low' M_new π_new (by omega) c
          rw [hcell_eq]
          let q : {s : Finset (Fin k) // s.card = low} × Fin (M low) :=
            (⟨s, hs⟩, Fin.cast (by rw [hM's, hs]) c)
          have hcast_eq : Fin.cast (congrArg M q.1.2.symm) q.2 = Fin.cast hM's c := by
            apply Fin.ext; rfl
          rw [← hcast_eq]
          let β_new : UltraSpace k N →
              {t : Finset (Fin k) // t ∈ s.powersetCard (low - 1)} → Fin M_new :=
            fun x t ↦ π_new t.1 x
          let eCast :
              ({t : Finset (Fin k) // t ∈ s.powersetCard (low - 1)} → Fin M_new) ≃
              ({t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} → Fin (M' (s.card - 1))) :=
            Equiv.arrowCongr
              (Equiv.subtypeEquivRight fun t ↦ by rw [hs])
              (Fin.castOrderIso
                (by dsimp only [M']; rw [hs, ite_eq_left hlow'_eq.symm])).toEquiv
          have hβ_eq :
              (fun x (t : {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)}) ↦
                Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π' t.1 x)) =
              eCast ∘ β_new := by
            funext x t
            have ht_card : t.1.card = low' := by
              have htc := (Finset.mem_powersetCard.mp t.2).2; omega
            apply Fin.ext
            simp [eCast, β_new, π', updateLevel, ht_card]
          rw [hβ_eq]
          simp_rw [finCondExp_comp_equiv eCast β_new]
          exact happrox_low q
        · dsimp only [η']
          rw [ite_eq_right hs]
          have hs_gt : low + 1 ≤ s.card := by omega
          have hM's : M' s.card = M s.card := by
            dsimp only [M']; rw [ite_eq_right (by omega)]
          have hcell_eq : cellCondExp hN π' s c =
              cellCondExp hN π s (Fin.cast hM's c) := by
            rw [cellCondExp_def, cellCondExp_def]
            congr 2
            exact updateLevel_preimage_ne M π low' M_new π_new (by omega) c
          rw [hcell_eq]
          let β₀ : UltraSpace k N →
              {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} → Fin (M (s.card - 1)) :=
            fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
          let eCast :
              ({t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} →
                Fin (M (s.card - 1))) ≃
              ({t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} →
                Fin (M' (s.card - 1))) :=
            Equiv.piCongrRight fun _ ↦
              (Fin.castOrderIso (by dsimp only [M']; rw [ite_eq_right (by omega)])).toEquiv
          have hβ_eq :
              (fun x (t : {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)}) ↦
                Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π' t.1 x)) =
              eCast ∘ β₀ := by
            funext x t
            have htne : t.1.card ≠ low' := by
              have htc := (Finset.mem_powersetCard.mp t.2).2; omega
            apply Fin.ext
            simp [eCast, β₀, π', updateLevel, htne]
          rw [hβ_eq]
          simp_rw [finCondExp_comp_equiv eCast β₀]
          exact hmid_approx s _ hs_gt h2
  -- Specialize at `d = r - 2` (`low = 1`) and refine every conditional expectation to `fullLower`.
  obtain ⟨M, π, R, δ, γ, η, hM_pos, hπ_mem, hR_top, hη_top, hR_bdd, hδ_bdd, hγ_pos,
    hδ_eq, hη_eq, hparam, htop_approx, hmid_approx⟩ := htower (r - 2) le_rfl
  have hlow1 : r - 1 - (r - 2) = 1 := by omega
  simp only [hlow1] at hM_pos hπ_mem hR_bdd hδ_bdd hγ_pos hδ_eq hη_eq hparam hmid_approx
  refine ⟨M, π, R, δ, γ, η, hM_pos, hπ_mem, hR_top, hη_top, hR_bdd, hδ_bdd, hγ_pos,
    hδ_eq, hη_eq, hparam, ?_, ?_⟩
  · intro e
    let β : UltraSpace k N →
        {t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M (r - 1)) :=
      fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
    let proj : LowerCode M e.1 →
        {t : Finset (Fin k) // t ∈ e.1.powersetCard (r - 1)} → Fin (M (r - 1)) :=
      fun a t ↦
        have ht : t.1 ∈ subSets (e.1.card - 1) e.1 := by
          rw [mem_subSets, e.2]
          have htp := Finset.mem_powersetCard.mp t.2
          exact ⟨htp.1, by omega, by omega⟩
        Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (a ⟨t.1, ht⟩)
    have hproj : ∀ x, β x = proj (fullLower π e.1 x) := fun _ ↦ rfl
    have hfull_m : ∀ a : LowerCode M e.1, MeasurableSet (fullLower π e.1 ⁻¹' {a}) := fun a ↦
      measurableSet_of_mem_internalAlgebra
        (fullLower_fiber_mem_internalAlgebra (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) a)
    have hSe_int : Integrable ((S e).indicator (fun _ ↦ (1 : ℝ))) μ :=
      (integrable_const (1 : ℝ)).indicator (lowerSigma_le_ambient e.1 _ (hS e))
    have href := integral_abs_sub_finCondExp_refine hfull_m proj hproj hSe_int
    linarith [htop_approx e]
  · intro s c hs1 hs2
    let β : UltraSpace k N →
        {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} → Fin (M (s.card - 1)) :=
      fun x t ↦ Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (π t.1 x)
    let proj : LowerCode M s →
        {t : Finset (Fin k) // t ∈ s.powersetCard (s.card - 1)} → Fin (M (s.card - 1)) :=
      fun a t ↦
        have ht : t.1 ∈ subSets (s.card - 1) s := by
          rw [mem_subSets]
          have htp := Finset.mem_powersetCard.mp t.2
          exact ⟨htp.1, by omega, by omega⟩
        Fin.cast (by rw [(Finset.mem_powersetCard.mp t.2).2]) (a ⟨t.1, ht⟩)
    have hproj : ∀ x, β x = proj (fullLower π s x) := fun _ ↦ rfl
    have hfull_m : ∀ a : LowerCode M s, MeasurableSet (fullLower π s ⁻¹' {a}) := fun a ↦
      measurableSet_of_mem_internalAlgebra
        (fullLower_fiber_mem_internalAlgebra (fun t c h1 h2 ↦ hπ_mem t c h1 (by omega)) a)
    have hce_m : Measurable (cellCondExp hN π s c) :=
      (measurable_cellCondExp hN π s c).mono (lowerSigma_le_ambient s) le_rfl
    have hce_int : Integrable (cellCondExp hN π s c) μ :=
      Integrable.of_bound hce_m.aestronglyMeasurable 1 (Eventually.of_forall fun x ↦ by
        have hm := cellCondExp_mem_Icc hN π s c x
        rw [Real.norm_eq_abs, abs_of_nonneg hm.1]; exact hm.2)
    have href := integral_abs_sub_finCondExp_refine hfull_m proj hproj hce_int
    linarith [hmid_approx s c hs1 hs2]

end

end HypergraphRegularity.Loeb
