module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import TauCeti.MeasureTheory.Measure.Atom

import Mathlib.Analysis.Real.Cardinality

/-!
# Semifinite Measures, Finite-Part Envelopes, and Purely Infinite Decomposition

This module develops the general theory of semifinite measures, purely infinite measurable sets,
purely infinite measures, the semifinite inner envelope `MeasureTheory.Measure.semifinitePart`,
and the Luther–Mukherjea–Tserpes additive decomposition of an arbitrary measure into its semifinite
and purely infinite parts.

On an arbitrary measurable space $(X, \Sigma)$, a measure $\mu$ is semifinite
(`MeasureTheory.IsSemifinite`) if every measurable set of positive measure contains a measurable
subset of positive finite measure. Dual to semifiniteness, a measurable set $E$ is purely infinite
for $\mu$ (`MeasureTheory.Measure.IsPurelyInfiniteSet`) if $\mu(E) = \infty$ and every measurable
subset of $E$ has $\mu$-measure $0$ or $\infty$, i.e., $E$ is an infinite-mass `Measure.IsAtom`; a
measure is purely infinite (`MeasureTheory.IsPurelyInfinite`) if it takes only the values $0$ and
$\infty$ on measurable sets.

## Main declarations

- `MeasureTheory.IsSemifinite`: class asserting that every measurable set of positive measure
  contains a measurable subset of positive finite measure.
- `MeasureTheory.Measure.IsPurelyInfiniteSet`: predicate for measurable sets of infinite measure
  containing no measurable subset of positive finite measure, bridged to `Measure.IsAtom` via
  `MeasureTheory.Measure.isPurelyInfiniteSet_iff_isAtom_and_eq_top`.
- `MeasureTheory.IsPurelyInfinite`: class asserting that every measurable set has measure $0$ or
  $\infty$.
- `MeasureTheory.Measure.semifinitePart`: the semifinite inner envelope of $\mu$, assigning
  $\sup\{\mu(B) \mid B \in \Sigma,\, B \subseteq A,\, \mu(B) < \infty\}$ to each measurable
  set $A$.
- `MeasureTheory.Measure.exists_measurableSet_subset_eq_semifinitePart_of_lt_top`: exact measurable
  subset attainment when $\mu_{\mathrm{sf}}(A) < \infty$.
- `MeasureTheory.IsSemifinite.exists_lt_measure_lt_top`, `MeasureTheory.isSemifinite_tfae`:
  unbounded finite-subset exhaustion of infinite-measure sets and the five-way characterization of
  semifiniteness.
- `MeasureTheory.Measure.purelyInfinitePart`,
  `MeasureTheory.Measure.semifinitePart_add_purelyInfinitePart`: the purely infinite part of $\mu$
  and the Luther–Mukherjea–Tserpes decomposition $\mu = \mu_{\mathrm{sf}} + \mu_{\mathrm{pi}}$.
- `MeasureTheory.instIsSemifiniteOfSigmaFinite`, `MeasureTheory.instIsSemifiniteCount`,
  `MeasureTheory.IsSemifinite.restrict`, `MeasureTheory.instIsSemifiniteNNRealSMul`,
  `MeasureTheory.IsSemifinite.smul`, `MeasureTheory.instIsSemifiniteAddOfIsFiniteMeasure`,
  `MeasureTheory.IsSemifinite.withDensity_of_ae_lt_top`: permanence properties of semifiniteness.
- `MeasureTheory.isSemifinite_and_not_sigmaFinite_count_real`,
  `MeasureTheory.not_monotone_semifinitePart_real`: separating witnesses on $\mathbb{R}$.

## Source correspondence

- Subsection (`\label{subsec:semifinite-measures}`):
  - Definition (`\label{def:semifinite-and-semifinite-part}`):
    `MeasureTheory.IsSemifinite`, `MeasureTheory.isSemifinite_iff`,
    `MeasureTheory.Measure.IsPurelyInfiniteSet`,
    `MeasureTheory.Measure.isPurelyInfiniteSet_iff`,
    `MeasureTheory.Measure.isPurelyInfiniteSet_iff_isAtom_and_eq_top`,
    `MeasureTheory.IsPurelyInfinite`, `MeasureTheory.isPurelyInfinite_iff`,
    `MeasureTheory.Measure.semifinitePart`, `MeasureTheory.Measure.semifinitePart_def`,
    `MeasureTheory.Measure.semifinitePart_apply`,
    `MeasureTheory.Measure.le_semifinitePart_apply`,
    `MeasureTheory.Measure.semifinitePart_le`,
    `MeasureTheory.Measure.semifinitePart_absolutelyContinuous`,
    `MeasureTheory.Measure.semifinitePart_apply_of_lt_top`,
    `MeasureTheory.Measure.semifinitePart_eq_zero_iff`,
    `MeasureTheory.Measure.instIsSemifiniteSemifinitePart`,
    `MeasureTheory.Measure.semifinitePart_semifinitePart`,
    `MeasureTheory.Measure.semifinitePart_zero`,
    `MeasureTheory.Measure.semifinitePart_top`,
    `MeasureTheory.Measure.semifinitePart_restrict`
  - Proposition (`\label{prop:semifinite-part-characterizations}`):
    `MeasureTheory.Measure.exists_measurableSet_subset_eq_semifinitePart_of_lt_top`,
    `MeasureTheory.IsSemifinite.exists_lt_measure_lt_top`,
    `MeasureTheory.isSemifinite_tfae`,
    `MeasureTheory.isSemifinite_iff_semifinitePart_eq_self`,
    `MeasureTheory.Measure.semifinitePart_eq_self`,
    `MeasureTheory.isSemifinite_iff_not_exists_isPurelyInfiniteSet`,
    `MeasureTheory.Measure.semifinitePart_le_of_le`
  - Theorem (`\label{thm:semifinite-permanence-and-decomposition}`):
    `MeasureTheory.Measure.purelyInfinitePart`,
    `MeasureTheory.Measure.purelyInfinitePart_def`,
    `MeasureTheory.Measure.purelyInfinitePart_apply`,
    `MeasureTheory.Measure.purelyInfinitePart_le`,
    `MeasureTheory.Measure.instIsPurelyInfinitePurelyInfinitePart`,
    `MeasureTheory.Measure.purelyInfinitePart_apply_eq_top_iff`,
    `MeasureTheory.Measure.purelyInfinitePart_apply_eq_zero_iff`,
    `MeasureTheory.Measure.semifinitePart_add_purelyInfinitePart`,
    `MeasureTheory.isSemifinite_iff_purelyInfinitePart_eq_zero`,
    `MeasureTheory.Measure.purelyInfinitePart_eq_zero_of_isSemifinite`,
    `MeasureTheory.eq_zero_of_isSemifinite_of_isPurelyInfinite`,
    `MeasureTheory.instIsSemifiniteOfSigmaFinite`,
    `MeasureTheory.instIsSemifiniteCount`,
    `MeasureTheory.IsSemifinite.restrict`,
    `MeasureTheory.instIsSemifiniteNNRealSMul`,
    `MeasureTheory.IsSemifinite.smul`,
    `MeasureTheory.instIsSemifiniteAddOfIsFiniteMeasure`,
    `MeasureTheory.IsSemifinite.withDensity_of_ae_lt_top`,
    `MeasureTheory.instIsPurelyInfiniteZero`,
    `MeasureTheory.instIsPurelyInfiniteTop`,
    `MeasureTheory.not_isSemifinite_top_of_nonempty`,
    `MeasureTheory.isSemifinite_and_not_sigmaFinite_count_real`,
    `MeasureTheory.not_monotone_semifinitePart_real`,
    `MeasureTheory.exists_isSemifinite_and_ne_zero_real`,
    `MeasureTheory.exists_not_isSemifinite_real`,
    `MeasureTheory.exists_isPurelyInfinite_and_ne_zero_real`,
    `MeasureTheory.exists_not_isPurelyInfinite_real`,
    `MeasureTheory.exists_isPurelyInfiniteSet_real`,
    `MeasureTheory.exists_not_isPurelyInfiniteSet_real`
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### 1. Semifiniteness, Purely Infinite Sets, and Purely Infinite Measures -/

section Predicates

variable {X : Type*} [MeasurableSpace X]

/-- A measure $\mu$ on a measurable space $X$ is semifinite if every measurable set of positive
measure contains a measurable subset of positive finite measure. -/
class IsSemifinite (μ : Measure X) : Prop where
  /-- Every measurable set of positive measure admits a measurable subset of positive finite
  measure. -/
  exists_pos_lt_top :
    ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A → ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ∞

/-- Defining characterization of `MeasureTheory.IsSemifinite`. -/
@[simp, grind =]
theorem isSemifinite_iff {μ : Measure X} :
    IsSemifinite μ ↔
      ∀ ⦃A : Set X⦄, MeasurableSet A → 0 < μ A →
        ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ∞ :=
  ⟨fun h ↦ h.exists_pos_lt_top, fun h ↦ ⟨h⟩⟩

/-- A measurable set $E$ is purely infinite for $\mu$ if $\mu(E) = \infty$ and every measurable
subset of $E$ has measure $0$ or $\infty$. -/
@[expose] def Measure.IsPurelyInfiniteSet (μ : Measure X) (E : Set X) : Prop :=
  MeasurableSet E ∧ μ E = ∞ ∧ ∀ ⦃B : Set X⦄, MeasurableSet B → B ⊆ E → μ B = 0 ∨ μ B = ∞

/-- Defining characterization of `MeasureTheory.Measure.IsPurelyInfiniteSet`. -/
@[simp, grind =]
theorem Measure.isPurelyInfiniteSet_iff {μ : Measure X} {E : Set X} :
    μ.IsPurelyInfiniteSet E ↔
      MeasurableSet E ∧ μ E = ∞ ∧ ∀ ⦃B : Set X⦄, MeasurableSet B → B ⊆ E → μ B = 0 ∨ μ B = ∞ :=
  Iff.rfl

/-- A set is purely infinite for $\mu$ if and only if it is an infinite-mass `Measure.IsAtom`. -/
theorem Measure.isPurelyInfiniteSet_iff_isAtom_and_eq_top {μ : Measure X} {E : Set X} :
    μ.IsPurelyInfiniteSet E ↔ μ.IsAtom E ∧ μ E = ∞ := by
  rw [Measure.isPurelyInfiniteSet_iff, Measure.isAtom_iff]
  refine ⟨fun ⟨hE, htop, hsub⟩ ↦ ⟨⟨hE, by simp [htop], fun B hBE hB ↦ htop ▸ hsub hB hBE⟩, htop⟩,
    fun ⟨⟨hE, _, hsub⟩, htop⟩ ↦ ⟨hE, htop, fun B hB hBE ↦ htop ▸ hsub B hBE hB⟩⟩

/-- A measure $\mu$ is purely infinite if every measurable set has measure $0$ or $\infty$. -/
class IsPurelyInfinite (μ : Measure X) : Prop where
  /-- Every measurable set has measure $0$ or $\infty$. -/
  apply_eq_zero_or_top : ∀ ⦃A : Set X⦄, MeasurableSet A → μ A = 0 ∨ μ A = ∞

/-- Defining characterization of `MeasureTheory.IsPurelyInfinite`. -/
@[simp, grind =]
theorem isPurelyInfinite_iff {μ : Measure X} :
    IsPurelyInfinite μ ↔ ∀ ⦃A : Set X⦄, MeasurableSet A → μ A = 0 ∨ μ A = ∞ :=
  ⟨fun h ↦ h.apply_eq_zero_or_top, fun h ↦ ⟨h⟩⟩

end Predicates

/-! ### 2. The Semifinite Inner Envelope `Measure.semifinitePart` -/

namespace Measure

section SemifinitePart

variable {X : Type*} [MeasurableSpace X]

private noncomputable def semifiniteSetFun (μ : Measure X) (A : Set X) : ℝ≥0∞ :=
  ⨆ (B : Set X) (_ : MeasurableSet B) (_ : B ⊆ A) (_ : μ B < ∞), μ B

private lemma semifiniteSetFun_empty (μ : Measure X) : semifiniteSetFun μ ∅ = 0 := by
  simp only [semifiniteSetFun, subset_empty_iff]
  exact le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hB ↦ iSup_le fun _ ↦ by simp [hB])
    zero_le

private lemma le_semifiniteSetFun {μ : Measure X} {A B : Set X}
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hfin : μ B < ∞) :
    μ B ≤ semifiniteSetFun μ A :=
  le_iSup_of_le B <| le_iSup_of_le hB <| le_iSup_of_le hBA <| le_iSup_of_le hfin le_rfl

private lemma semifiniteSetFun_mono (μ : Measure X) {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) :
    semifiniteSetFun μ A₁ ≤ semifiniteSetFun μ A₂ :=
  iSup_le fun _ ↦ iSup_le fun hB ↦ iSup_le fun hBA₁ ↦ iSup_le fun hfin ↦
    le_semifiniteSetFun hB (hBA₁.trans h) hfin

private lemma semifiniteSetFun_le (μ : Measure X) (A : Set X) :
    semifiniteSetFun μ A ≤ μ A :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hBA ↦ iSup_le fun _ ↦ measure_mono hBA

private lemma lt_semifiniteSetFun_iff {μ : Measure X} {A : Set X} {x : ℝ≥0∞} :
    x < semifiniteSetFun μ A ↔ ∃ B, MeasurableSet B ∧ B ⊆ A ∧ μ B < ∞ ∧ x < μ B := by
  simp only [semifiniteSetFun, lt_iSup_iff, exists_prop]

private lemma semifiniteSetFun_disjoint_union (μ : Measure X) {A₁ A₂ : Set X}
    (hA₁ : MeasurableSet A₁) (hA₂ : MeasurableSet A₂) (hd : Disjoint A₁ A₂) :
    semifiniteSetFun μ (A₁ ∪ A₂) = semifiniteSetFun μ A₁ + semifiniteSetFun μ A₂ := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBU ↦ iSup_le fun hfin ↦ ?_
    have hsplit : B = (B ∩ A₁) ∪ (B ∩ A₂) := by
      rw [← inter_union_distrib_left, inter_eq_left.mpr hBU]
    rw [hsplit, measure_union (hd.mono inter_subset_right inter_subset_right) (hB.inter hA₂)]
    exact add_le_add
      (le_semifiniteSetFun (hB.inter hA₁) inter_subset_right
        ((measure_mono inter_subset_left).trans_lt hfin))
      (le_semifiniteSetFun (hB.inter hA₂) inter_subset_right
        ((measure_mono inter_subset_left).trans_lt hfin))
  · have h_add_le : ∀ {B₁ : Set X}, MeasurableSet B₁ → B₁ ⊆ A₁ → μ B₁ < ∞ →
        μ B₁ + semifiniteSetFun μ A₂ ≤ semifiniteSetFun μ (A₁ ∪ A₂) := by
      intro B₁ hB₁ hsub₁ hfin₁
      have hB₁_le : μ B₁ ≤ semifiniteSetFun μ (A₁ ∪ A₂) :=
        le_semifiniteSetFun hB₁ (hsub₁.trans subset_union_left) hfin₁
      rw [semifiniteSetFun, ENNReal.add_iSup]
      refine iSup_le fun B₂ ↦ ?_
      by_cases h₂ : MeasurableSet B₂ ∧ B₂ ⊆ A₂ ∧ μ B₂ < ∞
      · rcases h₂ with ⟨hB₂, hsub₂, hfin₂⟩
        rw [iSup_pos hB₂, iSup_pos hsub₂, iSup_pos hfin₂,
          ← measure_union (hd.mono hsub₁ hsub₂) hB₂]
        exact le_semifiniteSetFun (hB₁.union hB₂) (union_subset_union hsub₁ hsub₂)
          (measure_union_lt_top hfin₁ hfin₂)
      · have h0 : (⨆ (_ : MeasurableSet B₂) (_ : B₂ ⊆ A₂) (_ : μ B₂ < ∞), μ B₂) = 0 := by
          simp only [ENNReal.iSup_eq_zero]
          exact fun hB₂ hsub₂ hfin₂ ↦ False.elim (h₂ ⟨hB₂, hsub₂, hfin₂⟩)
        simpa [h0] using hB₁_le
    rw [semifiniteSetFun, ENNReal.iSup_add]
    refine iSup_le fun B₁ ↦ ?_
    by_cases h₁ : MeasurableSet B₁ ∧ B₁ ⊆ A₁ ∧ μ B₁ < ∞
    · rcases h₁ with ⟨hB₁, hsub₁, hfin₁⟩
      rw [iSup_pos hB₁, iSup_pos hsub₁, iSup_pos hfin₁]
      exact h_add_le hB₁ hsub₁ hfin₁
    · have h0 : (⨆ (_ : MeasurableSet B₁) (_ : B₁ ⊆ A₁) (_ : μ B₁ < ∞), μ B₁) = 0 := by
        simp only [ENNReal.iSup_eq_zero]
        exact fun hB₁ hsub₁ hfin₁ ↦ False.elim (h₁ ⟨hB₁, hsub₁, hfin₁⟩)
      simpa [h0] using semifiniteSetFun_mono μ subset_union_right

private lemma semifiniteSetFun_finset_biUnion (μ : Measure X) {f : ℕ → Set X}
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) (s : Finset ℕ) :
    semifiniteSetFun μ (⋃ i ∈ s, f i) = ∑ i ∈ s, semifiniteSetFun μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [semifiniteSetFun_empty]
  | @insert a s has ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert has, ← ih]
      refine semifiniteSetFun_disjoint_union μ (hf a)
        (s.measurableSet_biUnion fun i _ ↦ hf i) ?_
      exact disjoint_iUnion₂_right.mpr fun i hi ↦ hd (by rintro rfl; exact has hi)

private lemma semifiniteSetFun_iUnion (μ : Measure X) ⦃f : ℕ → Set X⦄
    (hf : ∀ i, MeasurableSet (f i)) (hd : Pairwise (Disjoint on f)) :
    semifiniteSetFun μ (⋃ i, f i) = ∑' i, semifiniteSetFun μ (f i) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBU ↦ iSup_le fun hfin ↦ ?_
    have hsplit : B = ⋃ i, B ∩ f i := by rw [← inter_iUnion, inter_eq_left.mpr hBU]
    have hdisj : Pairwise (Disjoint on fun i ↦ B ∩ f i) :=
      fun _ _ hij ↦ (hd hij).mono inter_subset_right inter_subset_right
    rw [hsplit, measure_iUnion hdisj (fun i ↦ hB.inter (hf i))]
    exact tsum_le_tsum fun i ↦
      le_semifiniteSetFun (hB.inter (hf i)) inter_subset_right
        ((measure_mono inter_subset_left).trans_lt hfin)
  · rw [tsum_eq_iSup_sum]
    exact iSup_le fun s ↦ (semifiniteSetFun_finset_biUnion μ hf hd s).symm.trans_le <|
      semifiniteSetFun_mono μ (iUnion₂_subset fun i _ ↦ subset_iUnion f i)

/-- The semifinite inner envelope $\mu_{\mathrm{sf}}$ of a measure $\mu$, assigning to each
measurable set $A$ the supremum of $\mu(B)$ over measurable subsets $B \subseteq A$ of finite
$\mu$-measure. -/
@[expose] noncomputable def semifinitePart (μ : Measure X) : Measure X :=
  Measure.ofMeasurable
    (fun A _ ↦ ⨆ (B : Set X) (_ : MeasurableSet B) (_ : B ⊆ A) (_ : μ B < ∞), μ B)
    (by exact semifiniteSetFun_empty μ)
    (by exact semifiniteSetFun_iUnion μ)

/-- Definitional unfolding of `MeasureTheory.Measure.semifinitePart`. -/
theorem semifinitePart_def (μ : Measure X) :
    μ.semifinitePart = Measure.ofMeasurable
      (fun A _ ↦ ⨆ (B : Set X) (_ : MeasurableSet B) (_ : B ⊆ A) (_ : μ B < ∞), μ B)
      (by exact semifiniteSetFun_empty μ)
      (by exact semifiniteSetFun_iUnion μ) :=
  rfl

/-- Evaluation of `MeasureTheory.Measure.semifinitePart` on a measurable set $A$. -/
@[simp, grind =]
theorem semifinitePart_apply {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    μ.semifinitePart A = ⨆ (B : Set X) (_ : MeasurableSet B) (_ : B ⊆ A) (_ : μ B < ∞), μ B :=
  Measure.ofMeasurable_apply A hA

private lemma lt_semifinitePart_apply_iff {μ : Measure X} {A : Set X} (hA : MeasurableSet A)
    {x : ℝ≥0∞} :
    x < μ.semifinitePart A ↔ ∃ B, MeasurableSet B ∧ B ⊆ A ∧ μ B < ∞ ∧ x < μ B := by
  rw [semifinitePart_apply hA]
  exact lt_semifiniteSetFun_iff

/-- Any measurable finite-measure subset $B \subseteq A$ bounds `μ.semifinitePart A` from below. -/
theorem le_semifinitePart_apply {μ : Measure X} {A B : Set X} (hA : MeasurableSet A)
    (hB : MeasurableSet B) (hBA : B ⊆ A) (hfin : μ B < ∞) :
    μ B ≤ μ.semifinitePart A := by
  rw [semifinitePart_apply hA]
  exact le_semifiniteSetFun hB hBA hfin

/-- The semifinite part of $\mu$ is dominated by $\mu$. -/
theorem semifinitePart_le (μ : Measure X) : μ.semifinitePart ≤ μ :=
  le_iff.mpr fun A hA ↦ (semifinitePart_apply hA).trans_le (semifiniteSetFun_le μ A)

/-- The semifinite part of $\mu$ is absolutely continuous with respect to $\mu$. -/
theorem semifinitePart_absolutelyContinuous (μ : Measure X) : μ.semifinitePart ≪ μ :=
  AbsolutelyContinuous.mk fun A _ hA0 ↦ nonpos_iff_eq_zero.mp ((semifinitePart_le μ A).trans_eq hA0)

/-- On any measurable set $A$ of finite $\mu$-measure, `μ.semifinitePart A` equals $\mu(A)$. -/
theorem semifinitePart_apply_of_lt_top {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : μ A < ∞) :
    μ.semifinitePart A = μ A :=
  le_antisymm (semifinitePart_le μ A) (le_semifinitePart_apply hA hA Subset.rfl hfin)

/-- For a measurable set $A$, `μ.semifinitePart A = 0` if and only if every measurable subset of $A$
has $\mu$-measure $0$ or $\infty$. -/
theorem semifinitePart_eq_zero_iff {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    μ.semifinitePart A = 0 ↔ ∀ ⦃B : Set X⦄, MeasurableSet B → B ⊆ A → μ B = 0 ∨ μ B = ∞ := by
  rw [semifinitePart_apply hA]
  constructor
  · intro h0 B hB hBA
    rcases eq_or_ne (μ B) ∞ with htop | hfin
    · exact Or.inr htop
    · exact Or.inl <| nonpos_iff_eq_zero.mp <|
        (le_semifiniteSetFun hB hBA hfin.lt_top).trans_eq h0
  · intro h
    refine le_antisymm
      (iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBA ↦ iSup_le fun hfin ↦ ?_) zero_le
    exact (h hB hBA).elim le_of_eq fun htop ↦ False.elim (hfin.ne htop)

/-- The semifinite inner envelope `μ.semifinitePart` is always semifinite. -/
instance instIsSemifiniteSemifinitePart (μ : Measure X) : IsSemifinite μ.semifinitePart where
  exists_pos_lt_top A hA hpos := by
    obtain ⟨B, hB, hBA, hfin, hBpos⟩ := (lt_semifinitePart_apply_iff hA).mp hpos
    exact ⟨B, hB, hBA, (semifinitePart_apply_of_lt_top hB hfin).symm ▸ hBpos,
      (semifinitePart_apply_of_lt_top hB hfin).symm ▸ hfin⟩

/-- Forming `semifinitePart` is idempotent. -/
theorem semifinitePart_semifinitePart (μ : Measure X) :
    μ.semifinitePart.semifinitePart = μ.semifinitePart := by
  ext A hA
  refine le_antisymm (semifinitePart_le μ.semifinitePart A) ?_
  rw [semifinitePart_apply hA]
  refine iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBA ↦ iSup_le fun hfin ↦ ?_
  have hsfB : μ.semifinitePart B = μ B := semifinitePart_apply_of_lt_top hB hfin
  exact hsfB ▸ le_semifinitePart_apply hA hB hBA (hsfB.symm ▸ hfin)

/-- The semifinite part of the zero measure is zero. -/
theorem semifinitePart_zero : (0 : Measure X).semifinitePart = 0 :=
  nonpos_iff_eq_zero'.mp (semifinitePart_le 0)

/-- The semifinite part of the top measure $\top$ is zero, since every nonempty set has infinite
measure under $\top$. -/
@[simp]
theorem semifinitePart_top : (⊤ : Measure X).semifinitePart = 0 := by
  ext A hA
  rw [FunLike.coe_zero, Pi.zero_apply, semifinitePart_eq_zero_iff hA]
  intro B _ _
  exact B.eq_empty_or_nonempty.elim (fun h ↦ Or.inl (h ▸ measure_empty))
    fun hne ↦ Or.inr (OuterMeasure.top_apply hne)

/-- Restriction to a measurable set commutes with `semifinitePart`. -/
theorem semifinitePart_restrict {μ : Measure X} {S : Set X} (hS : MeasurableSet S) :
    (μ.restrict S).semifinitePart = μ.semifinitePart.restrict S := by
  ext A hA
  rw [semifinitePart_apply hA, restrict_apply hA, semifinitePart_apply (hA.inter hS)]
  refine le_antisymm
    (iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBA ↦ iSup_le fun hfin ↦ ?_)
    (iSup_le fun B ↦ iSup_le fun hB ↦ iSup_le fun hBAS ↦ iSup_le fun hfin ↦ ?_)
  · rw [restrict_apply hB] at hfin ⊢
    exact le_semifiniteSetFun (hB.inter hS) (inter_subset_inter_left S hBA) hfin
  · have hB_eq : (μ.restrict S) B = μ B := by
      rw [restrict_apply hB, inter_eq_left.mpr (hBAS.trans inter_subset_right)]
    exact hB_eq ▸ le_semifiniteSetFun hB (hBAS.trans inter_subset_left) (hB_eq.symm ▸ hfin)

end SemifinitePart

end Measure

/-! ### 3. Attainment and Equivalent Characterizations of Semifiniteness -/

namespace Measure

section Attainment

variable {X : Type*} [MeasurableSpace X]

/-- If $A$ is measurable and $\mu_{\mathrm{sf}}(A) < \infty$, the supremum defining
$\mu_{\mathrm{sf}}(A)$ is attained at a measurable subset $B \subseteq A$ whose complement
$A \setminus B$ satisfies $\mu_{\mathrm{sf}}(A \setminus B) = 0$. -/
theorem exists_measurableSet_subset_eq_semifinitePart_of_lt_top {μ : Measure X} {A : Set X}
    (hA : MeasurableSet A) (hfin : μ.semifinitePart A < ∞) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ μ B = μ.semifinitePart A ∧ μ.semifinitePart (A \ B) = 0 := by
  rcases eq_zero_or_pos (μ.semifinitePart A) with h0 | hpos
  · exact ⟨∅, MeasurableSet.empty, empty_subset A, by simp [h0], by simpa using h0⟩
  · obtain ⟨u, -, hu_mem, hu_lim⟩ := exists_seq_strictMono_tendsto' hpos
    choose Bₙ hBₙ_meas hBₙ_sub hBₙ_fin hBₙ_gt using
      fun n ↦ (lt_semifinitePart_apply_iff hA).mp (hu_mem n).2
    let C : ℕ → Set X := accumulate Bₙ
    have hC_meas : ∀ n, MeasurableSet (C n) :=
      fun n ↦ MeasurableSet.biUnion (finite_le_nat n).countable fun k _ ↦ hBₙ_meas k
    have hC_sub : ∀ n, C n ⊆ A := fun n ↦ iUnion₂_subset fun k _ ↦ hBₙ_sub k
    have hC_fin : ∀ n, μ (C n) < ∞ :=
      fun n ↦ measure_biUnion_lt_top (finite_le_nat n) fun k _ ↦ hBₙ_fin k
    let B : Set X := ⋃ n, C n
    have hB_meas : MeasurableSet B := MeasurableSet.iUnion hC_meas
    have hB_sub : B ⊆ A := iUnion_subset hC_sub
    have h_tendsto : Tendsto (fun n ↦ μ (C n)) atTop (𝓝 (μ B)) :=
      tendsto_measure_iUnion_atTop monotone_accumulate
    have hB_eq : μ B = μ.semifinitePart A := le_antisymm
      (le_of_tendsto' h_tendsto fun n ↦
        le_semifinitePart_apply hA (hC_meas n) (hC_sub n) (hC_fin n))
      (le_of_tendsto_of_tendsto' hu_lim h_tendsto fun n ↦
        (hBₙ_gt n).le.trans (measure_mono fun _ hx ↦ subset_accumulate hx))
    have hsfB : μ.semifinitePart B = μ.semifinitePart A :=
      (semifinitePart_apply_of_lt_top hB_meas (hB_eq.symm ▸ hfin)).trans hB_eq
    have hdiff0 : μ.semifinitePart (A \ B) = 0 := by
      have hsplit : μ.semifinitePart A = μ.semifinitePart B + μ.semifinitePart (A \ B) := by
        conv_lhs => rw [← union_sdiff_cancel hB_sub]
        exact measure_union disjoint_sdiff_self_right (hA.diff hB_meas)
      rw [hsfB] at hsplit
      conv_lhs at hsplit => rw [← add_zero (μ.semifinitePart A)]
      exact ((ENNReal.add_right_inj hfin.ne).mp hsplit).symm
    exact ⟨B, hB_meas, hB_sub, hB_eq, hdiff0⟩

end Attainment

end Measure

section Characterizations

variable {X : Type*} [MeasurableSpace X]

/-- Under a semifinite measure, every measurable set of infinite measure contains measurable
subsets of arbitrarily large finite measure. -/
theorem IsSemifinite.exists_lt_measure_lt_top {μ : Measure X} [IsSemifinite μ]
    {A : Set X} (hA : MeasurableSet A) (hAtop : μ A = ∞) {M : ℝ≥0∞} (hM : M < ∞) :
    ∃ B, MeasurableSet B ∧ B ⊆ A ∧ M < μ B ∧ μ B < ∞ := by
  have hsfA : μ.semifinitePart A = ∞ := by
    by_contra hlt
    obtain ⟨B, hB, hBA, hBeq, hdiff0⟩ :=
      μ.exists_measurableSet_subset_eq_semifinitePart_of_lt_top hA (Ne.lt_top hlt)
    have hdiff_top : μ (A \ B) = ∞ := by
      by_contra hdiff_ne
      have hunion : μ A < ∞ := union_sdiff_cancel hBA ▸
        measure_union_lt_top (hBeq.symm ▸ Ne.lt_top hlt) (Ne.lt_top hdiff_ne)
      exact hunion.ne hAtop
    obtain ⟨C, hC, hCAB, hCpos, hCfin⟩ :=
      IsSemifinite.exists_pos_lt_top (μ := μ) (hA.diff hB) (by simp [hdiff_top])
    exact ((μ.semifinitePart_eq_zero_iff (hA.diff hB)).mp hdiff0 hC hCAB).elim
      hCpos.ne' hCfin.ne
  obtain ⟨B, hB, hBA, hBfin, hMB⟩ := (Measure.lt_semifinitePart_apply_iff hA).mp (hsfA ▸ hM)
  exact ⟨B, hB, hBA, hMB, hBfin⟩

/-- Five-way equivalence characterizing semifiniteness of a measure $\mu$:
1. `IsSemifinite μ`;
2. every measurable set of infinite measure contains a measurable subset of positive finite
   measure;
3. every measurable set of infinite measure contains measurable subsets of arbitrarily large finite
   measure;
4. `μ.semifinitePart = μ`;
5. $\mu$ admits no purely infinite measurable set. -/
theorem isSemifinite_tfae (μ : Measure X) :
    List.TFAE [
      IsSemifinite μ,
      ∀ A, MeasurableSet A → μ A = ∞ → ∃ B, MeasurableSet B ∧ B ⊆ A ∧ 0 < μ B ∧ μ B < ∞,
      ∀ A, MeasurableSet A → μ A = ∞ →
        ∀ M : ℝ≥0∞, M < ∞ → ∃ B, MeasurableSet B ∧ B ⊆ A ∧ M < μ B ∧ μ B < ∞,
      μ.semifinitePart = μ,
      ¬ ∃ E, μ.IsPurelyInfiniteSet E] := by
  tfae_have 1 → 3 := fun _ A hA hAtop M hM ↦
    IsSemifinite.exists_lt_measure_lt_top hA hAtop hM
  tfae_have 3 → 4 := by
    intro h3
    ext A hA
    rcases lt_or_eq_of_le (le_top : μ A ≤ ∞) with hfin | htop
    · exact μ.semifinitePart_apply_of_lt_top hA hfin
    · rw [htop]
      refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
      obtain ⟨B, hB, hBA, hrB, hBfin⟩ := h3 A hA htop r ENNReal.coe_lt_top
      exact hrB.le.trans (μ.le_semifinitePart_apply hA hB hBA hBfin)
  tfae_have 4 → 5 := by
    rintro h4 ⟨E, hEm, hEtop, hEsub⟩
    have hsf0 : μ.semifinitePart E = 0 := (μ.semifinitePart_eq_zero_iff hEm).mpr hEsub
    exact ENNReal.top_ne_zero (hEtop ▸ h4 ▸ hsf0)
  tfae_have 5 → 2 := by
    intro h5 A hA hAtop
    by_contra hno
    exact h5 ⟨A, hA, hAtop, fun B hB hBA ↦ (eq_or_ne (μ B) 0).imp id fun h0 ↦
      eq_top_iff.mpr (by_contra fun hlt ↦
        hno ⟨B, hB, hBA, pos_iff_ne_zero.mpr h0, lt_of_not_ge hlt⟩)⟩
  tfae_have 2 → 1 := fun h2 ↦ ⟨fun A hA hpos ↦
    (lt_or_eq_of_le (le_top : μ A ≤ ∞)).elim
      (fun hfin ↦ ⟨A, hA, Subset.rfl, hpos, hfin⟩) (h2 A hA)⟩
  tfae_finish

/-- A measure $\mu$ is semifinite if and only if it equals its semifinite part. -/
theorem isSemifinite_iff_semifinitePart_eq_self {μ : Measure X} :
    IsSemifinite μ ↔ μ.semifinitePart = μ :=
  (isSemifinite_tfae μ).out 1 4

/-- The semifinite part of a semifinite measure is the measure itself. -/
@[simp]
theorem Measure.semifinitePart_eq_self {μ : Measure X} [IsSemifinite μ] :
    μ.semifinitePart = μ :=
  isSemifinite_iff_semifinitePart_eq_self.mp ‹_›

/-- A measure $\mu$ is semifinite if and only if it admits no purely infinite measurable set. -/
theorem isSemifinite_iff_not_exists_isPurelyInfiniteSet {μ : Measure X} :
    IsSemifinite μ ↔ ¬ ∃ E, μ.IsPurelyInfiniteSet E :=
  (isSemifinite_tfae μ).out 1 5

/-- If $\mu \le \nu$ and $\nu$ is semifinite, then
$\mu_{\mathrm{sf}} \le \nu_{\mathrm{sf}}$. -/
theorem Measure.semifinitePart_le_of_le {μ ν : Measure X} [IsSemifinite ν] (h : μ ≤ ν) :
    μ.semifinitePart ≤ ν.semifinitePart := by
  rw [ν.semifinitePart_eq_self]
  exact μ.semifinitePart_le.trans h

end Characterizations

/-! ### 4. Purely Infinite Part and Luther–Mukherjea–Tserpes Decomposition -/

namespace Measure

section PurelyInfinitePart

variable {X : Type*} [MeasurableSpace X]

private noncomputable def purelyInfiniteSetFun (μ : Measure X) (A : Set X) : ℝ≥0∞ :=
  ⨆ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A) (_ : μ.semifinitePart E = 0), μ E

private lemma purelyInfiniteSetFun_empty (μ : Measure X) : purelyInfiniteSetFun μ ∅ = 0 := by
  simp only [purelyInfiniteSetFun, subset_empty_iff]
  exact le_antisymm (iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hE ↦ iSup_le fun _ ↦ by simp [hE])
    zero_le

private lemma le_purelyInfiniteSetFun {μ : Measure X} {A E : Set X}
    (hE : MeasurableSet E) (hEA : E ⊆ A) (h0 : μ.semifinitePart E = 0) :
    μ E ≤ purelyInfiniteSetFun μ A :=
  le_iSup_of_le E <| le_iSup_of_le hE <| le_iSup_of_le hEA <| le_iSup_of_le h0 le_rfl

private lemma purelyInfiniteSetFun_mono (μ : Measure X) {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) :
    purelyInfiniteSetFun μ A₁ ≤ purelyInfiniteSetFun μ A₂ :=
  iSup_le fun _ ↦ iSup_le fun hE ↦ iSup_le fun hEA₁ ↦ iSup_le fun h0 ↦
    le_purelyInfiniteSetFun hE (hEA₁.trans h) h0

private lemma purelyInfiniteSetFun_le (μ : Measure X) (A : Set X) :
    purelyInfiniteSetFun μ A ≤ μ A :=
  iSup_le fun _ ↦ iSup_le fun _ ↦ iSup_le fun hEA ↦ iSup_le fun _ ↦ measure_mono hEA

private lemma purelyInfiniteSetFun_eq_zero_or_top (μ : Measure X) (A : Set X) :
    purelyInfiniteSetFun μ A = 0 ∨ purelyInfiniteSetFun μ A = ∞ := by
  by_cases hex : ∃ E, MeasurableSet E ∧ E ⊆ A ∧ μ.semifinitePart E = 0 ∧ μ E = ∞
  · rcases hex with ⟨E, hE, hEA, hsf0, htop⟩
    exact Or.inr <| top_unique <| htop ▸ le_purelyInfiniteSetFun hE hEA hsf0
  · refine Or.inl <| le_antisymm
      (iSup_le fun E ↦ iSup_le fun hE ↦ iSup_le fun hEA ↦ iSup_le fun hsf0 ↦ ?_) zero_le
    exact ((semifinitePart_eq_zero_iff hE).mp hsf0 hE Subset.rfl).elim le_of_eq
      fun htop ↦ False.elim (hex ⟨E, hE, hEA, hsf0, htop⟩)

private lemma purelyInfiniteSetFun_iUnion (μ : Measure X) ⦃f : ℕ → Set X⦄
    (hf : ∀ i, MeasurableSet (f i)) :
    purelyInfiniteSetFun μ (⋃ i, f i) = ∑' i, purelyInfiniteSetFun μ (f i) := by
  refine le_antisymm ?_ ?_
  · refine iSup_le fun E ↦ iSup_le fun hE ↦ iSup_le fun hEU ↦ iSup_le fun hsf0 ↦ ?_
    have hsplit : E = ⋃ i, E ∩ f i := by rw [← inter_iUnion, inter_eq_left.mpr hEU]
    exact (hsplit ▸ measure_iUnion_le _).trans <| tsum_le_tsum fun i ↦
      le_purelyInfiniteSetFun (hE.inter (hf i)) inter_subset_right
        (measure_mono_null inter_subset_left hsf0)
  · rw [tsum_eq_iSup_sum]
    refine iSup_le fun s ↦ ?_
    by_cases hpos : ∃ i ∈ s, purelyInfiniteSetFun μ (f i) ≠ 0
    · rcases hpos with ⟨i, _, hi0⟩
      have hitop : purelyInfiniteSetFun μ (f i) = ∞ :=
        (purelyInfiniteSetFun_eq_zero_or_top μ (f i)).resolve_left hi0
      have hUtop : purelyInfiniteSetFun μ (⋃ j, f j) = ∞ :=
        top_unique (hitop ▸ purelyInfiniteSetFun_mono μ (subset_iUnion f i))
      rw [hUtop]
      exact le_top
    · push Not at hpos
      simp [Finset.sum_eq_zero hpos]

/-- The purely infinite part $\mu_{\mathrm{pi}}$ of a measure $\mu$, assigning to each measurable
set $A$ the supremum of $\mu(E)$ over measurable subsets $E \subseteq A$ with
$\mu_{\mathrm{sf}}(E) = 0$. -/
@[expose] noncomputable def purelyInfinitePart (μ : Measure X) : Measure X :=
  Measure.ofMeasurable
    (fun A _ ↦ ⨆ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A) (_ : μ.semifinitePart E = 0), μ E)
    (by exact purelyInfiniteSetFun_empty μ)
    (by exact fun f hf _ ↦ purelyInfiniteSetFun_iUnion μ hf)

/-- Definitional unfolding of `MeasureTheory.Measure.purelyInfinitePart`. -/
theorem purelyInfinitePart_def (μ : Measure X) :
    μ.purelyInfinitePart = Measure.ofMeasurable
      (fun A _ ↦ ⨆ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A) (_ : μ.semifinitePart E = 0), μ E)
      (by exact purelyInfiniteSetFun_empty μ)
      (by exact fun f hf _ ↦ purelyInfiniteSetFun_iUnion μ hf) :=
  rfl

/-- Evaluation of `MeasureTheory.Measure.purelyInfinitePart` on a measurable set $A$. -/
@[simp, grind =]
theorem purelyInfinitePart_apply {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    μ.purelyInfinitePart A =
      ⨆ (E : Set X) (_ : MeasurableSet E) (_ : E ⊆ A) (_ : μ.semifinitePart E = 0), μ E :=
  Measure.ofMeasurable_apply A hA

/-- The purely infinite part of $\mu$ is dominated by $\mu$. -/
theorem purelyInfinitePart_le (μ : Measure X) : μ.purelyInfinitePart ≤ μ :=
  le_iff.mpr fun A hA ↦ (purelyInfinitePart_apply hA).trans_le (purelyInfiniteSetFun_le μ A)

/-- The purely infinite part `μ.purelyInfinitePart` is always a purely infinite measure. -/
instance instIsPurelyInfinitePurelyInfinitePart (μ : Measure X) :
    IsPurelyInfinite μ.purelyInfinitePart where
  apply_eq_zero_or_top A hA := by
    rw [purelyInfinitePart_apply hA]
    exact purelyInfiniteSetFun_eq_zero_or_top μ A

/-- For measurable $A$, `μ.purelyInfinitePart A = ∞` if and only if $A$ contains a purely infinite
measurable subset for $\mu$. -/
theorem purelyInfinitePart_apply_eq_top_iff {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    μ.purelyInfinitePart A = ∞ ↔ ∃ E, E ⊆ A ∧ μ.IsPurelyInfiniteSet E := by
  constructor
  · intro htop
    have hne0 : μ.purelyInfinitePart A ≠ 0 := by simp [htop]
    rw [purelyInfinitePart_apply hA] at hne0
    have hex : ∃ E, MeasurableSet E ∧ E ⊆ A ∧ μ.semifinitePart E = 0 ∧ μ E ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hne0 <| le_antisymm
        (iSup_le fun E ↦ iSup_le fun hE ↦ iSup_le fun hEA ↦ iSup_le fun hsf0 ↦
          (hno E hE hEA hsf0).le) zero_le
    rcases hex with ⟨E, hE, hEA, hsf0, hEne0⟩
    have hsub := (semifinitePart_eq_zero_iff hE).mp hsf0
    exact ⟨E, hEA, hE, (hsub hE Subset.rfl).resolve_left hEne0, hsub⟩
  · rintro ⟨E, hEA, hE, hEtop, hsub⟩
    rw [purelyInfinitePart_apply hA]
    exact top_unique (hEtop ▸ le_purelyInfiniteSetFun hE hEA
      ((semifinitePart_eq_zero_iff hE).mpr hsub))

/-- For measurable $A$, `μ.purelyInfinitePart A = 0` if and only if $A$ contains no purely infinite
measurable subset for $\mu$. -/
theorem purelyInfinitePart_apply_eq_zero_iff {μ : Measure X} {A : Set X} (hA : MeasurableSet A) :
    μ.purelyInfinitePart A = 0 ↔ ¬ ∃ E, E ⊆ A ∧ μ.IsPurelyInfiniteSet E := by
  rcases IsPurelyInfinite.apply_eq_zero_or_top (μ := μ.purelyInfinitePart) hA with h0 | htop
  · exact ⟨fun _ hex ↦ ENNReal.top_ne_zero
      (((purelyInfinitePart_apply_eq_top_iff hA).mpr hex).symm.trans h0), fun _ ↦ h0⟩
  · exact ⟨fun h0 ↦ False.elim (ENNReal.top_ne_zero (htop.symm.trans h0)),
      fun hno ↦ False.elim (hno ((purelyInfinitePart_apply_eq_top_iff hA).mp htop))⟩

/-- **Luther–Mukherjea–Tserpes decomposition**: every measure $\mu$ decomposes additively as the
sum of its semifinite part and its purely infinite part. -/
theorem semifinitePart_add_purelyInfinitePart (μ : Measure X) :
    μ.semifinitePart + μ.purelyInfinitePart = μ := by
  ext A hA
  rw [add_apply]
  rcases lt_or_eq_of_le (le_top : μ.semifinitePart A ≤ ∞) with hsf_lt | hsf_top
  · obtain ⟨B, hB, hBA, hBeq, hdiff0⟩ :=
      exists_measurableSet_subset_eq_semifinitePart_of_lt_top hA hsf_lt
    have hAB_meas : MeasurableSet (A \ B) := hA.diff hB
    rcases (semifinitePart_eq_zero_iff hAB_meas).mp hdiff0 hAB_meas Subset.rfl with hAB0 | hABtop
    · have hA_eq : μ A = μ B := by
        conv_lhs => rw [← union_sdiff_cancel hBA]
        rw [measure_union disjoint_sdiff_self_right hAB_meas, hAB0, add_zero]
      have hA_fin : μ A < ∞ := hA_eq ▸ hBeq ▸ hsf_lt
      have hpi0 : μ.purelyInfinitePart A = 0 := (purelyInfinitePart_apply_eq_zero_iff hA).mpr
        fun ⟨_, hEA, _, hEtop, _⟩ ↦ ((measure_mono hEA).trans_lt hA_fin).ne hEtop
      rw [hpi0, add_zero, ← hBeq, hA_eq]
    · have hpi_top : μ.purelyInfinitePart A = ∞ := (purelyInfinitePart_apply_eq_top_iff hA).mpr
        ⟨A \ B, sdiff_subset, hAB_meas, hABtop, (semifinitePart_eq_zero_iff hAB_meas).mp hdiff0⟩
      have hA_top : μ A = ∞ := measure_mono_top sdiff_subset hABtop
      simp [hpi_top, hA_top]
  · have hA_top : μ A = ∞ := top_unique (hsf_top ▸ semifinitePart_le μ A)
    simp [hsf_top, hA_top]

end PurelyInfinitePart

end Measure

section DecompositionCorollaries

variable {X : Type*} [MeasurableSpace X]

/-- A measure $\mu$ is semifinite if and only if its purely infinite part is zero. -/
theorem isSemifinite_iff_purelyInfinitePart_eq_zero {μ : Measure X} :
    IsSemifinite μ ↔ μ.purelyInfinitePart = 0 := by
  rw [isSemifinite_iff_not_exists_isPurelyInfiniteSet]
  refine ⟨fun hno ↦ ?_, fun h0 ⟨E, hE⟩ ↦ ?_⟩
  · ext A hA
    rw [FunLike.coe_zero, Pi.zero_apply, Measure.purelyInfinitePart_apply_eq_zero_iff hA]
    exact fun ⟨E, _, hE⟩ ↦ hno ⟨E, hE⟩
  · have htop : μ.purelyInfinitePart univ = ∞ :=
      (Measure.purelyInfinitePart_apply_eq_top_iff MeasurableSet.univ).mpr ⟨E, subset_univ E, hE⟩
    exact ENNReal.top_ne_zero (htop.symm.trans (by simp [h0]))

/-- The purely infinite part of a semifinite measure vanishes. -/
@[simp]
theorem Measure.purelyInfinitePart_eq_zero_of_isSemifinite {μ : Measure X} [IsSemifinite μ] :
    μ.purelyInfinitePart = 0 :=
  isSemifinite_iff_purelyInfinitePart_eq_zero.mp ‹_›

/-- The only measure that is simultaneously semifinite and purely infinite is the zero measure. -/
theorem eq_zero_of_isSemifinite_of_isPurelyInfinite {μ : Measure X}
    [IsSemifinite μ] [IsPurelyInfinite μ] : μ = 0 := by
  ext A hA
  rw [FunLike.coe_zero, Pi.zero_apply]
  by_contra hne0
  obtain ⟨B, hB, _, hBpos, hBfin⟩ :=
    IsSemifinite.exists_pos_lt_top hA (pos_iff_ne_zero.mpr hne0)
  exact (IsPurelyInfinite.apply_eq_zero_or_top (μ := μ) hB).elim hBpos.ne' hBfin.ne

end DecompositionCorollaries

/-! ### 5. Permanence Properties and `[Nontrivial]` Separating Witnesses -/

section Permanence

variable {X : Type*} [MeasurableSpace X]

/-- Every $\sigma$-finite measure is semifinite. -/
instance instIsSemifiniteOfSigmaFinite {μ : Measure X} [SigmaFinite μ] : IsSemifinite μ where
  exists_pos_lt_top _ hA hpos := Measure.exists_subset_measure_lt_top hA hpos

/-- Counting measure on any space with measurable singletons is semifinite, without any
countability hypothesis on $X$. -/
instance instIsSemifiniteCount [MeasurableSingletonClass X] :
    IsSemifinite (Measure.count : Measure X) where
  exists_pos_lt_top _ _ hpos :=
    let ⟨x, hx⟩ := Measure.count_ne_zero_iff.mp hpos.ne'
    ⟨{x}, measurableSet_singleton x, singleton_subset_iff.mpr hx, by simp, by simp⟩

/-- Restricting a semifinite measure to a measurable set preserves semifiniteness. -/
theorem IsSemifinite.restrict {μ : Measure X} [IsSemifinite μ] {S : Set X}
    (hS : MeasurableSet S) : IsSemifinite (μ.restrict S) where
  exists_pos_lt_top A hA hpos := by
    rw [Measure.restrict_apply hA] at hpos
    obtain ⟨B, hB, hBAS, hBpos, hBfin⟩ := IsSemifinite.exists_pos_lt_top (hA.inter hS) hpos
    have hB_eq : (μ.restrict S) B = μ B := by
      rw [Measure.restrict_apply hB, inter_eq_left.mpr (hBAS.trans inter_subset_right)]
    exact ⟨B, hB, hBAS.trans inter_subset_left, hB_eq.symm ▸ hBpos, hB_eq.symm ▸ hBfin⟩

/-- Scaling a semifinite measure by any finite scalar $c \in [0, \infty)$ preserves
semifiniteness. -/
theorem IsSemifinite.smul {μ : Measure X} [IsSemifinite μ] {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsSemifinite (c • μ) where
  exists_pos_lt_top A hA hpos := by
    rw [smul_apply, smul_eq_mul, ENNReal.mul_pos_iff] at hpos
    obtain ⟨B, hB, hBA, hBpos, hBfin⟩ := IsSemifinite.exists_pos_lt_top hA hpos.2
    exact ⟨B, hB, hBA, by simpa using ENNReal.mul_pos hpos.1.ne' hBpos.ne',
      by simpa using ENNReal.mul_lt_top hc.lt_top hBfin⟩

/-- Scaling a semifinite measure by $c \in \mathbb{R}_{\ge 0}$ preserves semifiniteness. -/
instance instIsSemifiniteNNRealSMul {μ : Measure X} [IsSemifinite μ] (c : ℝ≥0) :
    IsSemifinite (c • μ) :=
  IsSemifinite.smul (c := (c : ℝ≥0∞)) ENNReal.coe_ne_top

/-- Adding a finite measure to a semifinite measure preserves semifiniteness. -/
instance instIsSemifiniteAddOfIsFiniteMeasure {μ ν : Measure X}
    [IsSemifinite μ] [IsFiniteMeasure ν] : IsSemifinite (μ + ν) where
  exists_pos_lt_top A hA hpos := by
    rw [add_apply] at hpos
    rcases eq_zero_or_pos (μ A) with hμ0 | hμpos
    · exact ⟨A, hA, Subset.rfl, by rwa [add_apply],
        by simp [hμ0]⟩
    · obtain ⟨B, hB, hBA, hBpos, hBfin⟩ := IsSemifinite.exists_pos_lt_top hA hμpos
      exact ⟨B, hB, hBA, by simpa using hBpos.trans_le le_self_add,
        by simpa using ENNReal.add_lt_top.mpr ⟨hBfin, measure_lt_top ν B⟩⟩

/-- Weighting a semifinite measure $\mu$ by a measurable $\mu$-a.e. finite density preserves
semifiniteness. -/
theorem IsSemifinite.withDensity_of_ae_lt_top {μ : Measure X} [IsSemifinite μ]
    {f : X → ℝ≥0∞} (hf : Measurable f) (hfin : ∀ᵐ x ∂μ, f x < ∞) :
    IsSemifinite (μ.withDensity f) where
  exists_pos_lt_top A hA hpos := by
    rw [withDensity_apply f hA, lintegral_pos_iff_support hf, Measure.restrict_apply' hA] at hpos
    have htop_null : μ {x | ¬ f x < ∞} = 0 := ae_iff.mp hfin
    let S : Set X := A ∩ {x | 0 < f x ∧ f x < ∞}
    have hS_meas : MeasurableSet S :=
      hA.inter ((measurableSet_lt measurable_const hf).inter (measurableSet_lt hf measurable_const))
    have hS_pos : 0 < μ S := by
      have hsub : Function.support f ∩ A ⊆ S ∪ {x | ¬ f x < ∞} := fun x hx ↦
        (lt_or_eq_of_le (le_top : f x ≤ ∞)).imp
          (fun hlt ↦ ⟨hx.2, pos_iff_ne_zero.mpr hx.1, hlt⟩) fun htop ↦ not_lt_of_ge htop.ge
      exact hpos.trans_le <| (measure_mono hsub).trans <|
        (measure_union_le _ _).trans_eq (by rw [htop_null, add_zero])
    have hcov : S = ⋃ n : ℕ, S ∩ {x | f x ≤ n} := by
      ext x
      simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      lift f x to ℝ≥0 using hx.2.2.ne with r
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact ⟨n, hx, mod_cast hn⟩
    have hex_n : ∃ n : ℕ, 0 < μ (S ∩ {x | f x ≤ n}) := by
      by_contra hno
      push Not at hno
      exact hS_pos.ne' (hcov ▸ measure_iUnion_null fun n ↦ nonpos_iff_eq_zero.mp (hno n))
    rcases hex_n with ⟨n, hn_pos⟩
    obtain ⟨B, hB, hBsub, hBpos, hBfin⟩ := IsSemifinite.exists_pos_lt_top
      (hS_meas.inter (measurableSet_le hf measurable_const)) hn_pos
    refine ⟨B, hB, hBsub.trans (inter_subset_left.trans inter_subset_left), ?_, ?_⟩
    · rw [withDensity_apply f hB, lintegral_pos_iff_support hf, Measure.restrict_apply' hB,
        inter_eq_right.mpr fun x hx ↦ ((hBsub hx).1.2.1).ne']
      exact hBpos
    · rw [withDensity_apply f hB]
      refine (setLIntegral_mono measurable_const fun x hx ↦ (hBsub hx).2).trans_lt ?_
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.coe_lt_top hBfin

/-- The zero measure is purely infinite. -/
instance instIsPurelyInfiniteZero : IsPurelyInfinite (0 : Measure X) where
  apply_eq_zero_or_top _ _ := Or.inl rfl

/-- The top measure $\top$ is purely infinite. -/
instance instIsPurelyInfiniteTop : IsPurelyInfinite (⊤ : Measure X) where
  apply_eq_zero_or_top A _ := A.eq_empty_or_nonempty.elim
    (fun h ↦ Or.inl (h ▸ measure_empty)) fun hne ↦ Or.inr (OuterMeasure.top_apply hne)

/-- On any nonempty measurable space, the top measure $\top$ is not semifinite. -/
theorem not_isSemifinite_top_of_nonempty [Nonempty X] : ¬ IsSemifinite (⊤ : Measure X) := fun _ ↦ by
  have hzero : (⊤ : Measure X) = 0 := eq_zero_of_isSemifinite_of_isPurelyInfinite
  have htop : (⊤ : Measure X) univ = ∞ := OuterMeasure.top_apply univ_nonempty
  exact ENNReal.top_ne_zero (htop.symm.trans (by simp [hzero]))

end Permanence

/-! ### 6. Separating and Non-Vacuity Witnesses on `ℝ` -/

section RealWitnesses

/-- Counting measure on $\mathbb{R}$ is semifinite yet not $\sigma$-finite, strictly separating
`IsSemifinite` from `SigmaFinite` on `[Nontrivial ℝ]`. -/
theorem isSemifinite_and_not_sigmaFinite_count_real :
    IsSemifinite (Measure.count : Measure ℝ) ∧ ¬ SigmaFinite (Measure.count : Measure ℝ) := by
  refine ⟨inferInstance, fun _ ↦ Cardinal.not_countable_real ?_⟩
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := (Measure.count : Measure ℝ))
    (As := fun x : ℝ ↦ ({x} : Set ℝ)) (fun x ↦ measurableSet_singleton x)
    (fun _ _ hxy ↦ disjoint_singleton.mpr hxy)
  convert hc using 1
  ext x
  simp

/-- `Measure.semifinitePart` is not monotone on the full lattice of measures on $\mathbb{R}$:
`volume ≤ ⊤`, whereas `volume.semifinitePart = volume` is not dominated by
`(⊤ : Measure ℝ).semifinitePart = 0`. -/
theorem not_monotone_semifinitePart_real :
    (volume : Measure ℝ) ≤ (⊤ : Measure ℝ) ∧
      ¬ (volume : Measure ℝ).semifinitePart ≤ (⊤ : Measure ℝ).semifinitePart := by
  refine ⟨le_top, fun hle ↦ ?_⟩
  rw [Measure.semifinitePart_eq_self, Measure.semifinitePart_top] at hle
  have h0 : (volume : Measure ℝ) (Icc 0 1) ≤ 0 := hle (Icc 0 1)
  rw [Real.volume_Icc] at h0
  norm_num at h0

/-- Non-vacuity witness on $\mathbb{R}$: Lebesgue measure is a nonzero semifinite measure. -/
theorem exists_isSemifinite_and_ne_zero_real :
    ∃ μ : Measure ℝ, IsSemifinite μ ∧ μ ≠ 0 := by
  refine ⟨volume, inferInstance, fun h0 ↦ ?_⟩
  have h1 : (volume : Measure ℝ) (Icc 0 1) = 0 := by simp [h0]
  rw [Real.volume_Icc] at h1
  norm_num at h1

/-- Non-tautology witness on $\mathbb{R}$: the top measure $\top$ is not semifinite. -/
theorem exists_not_isSemifinite_real :
    ∃ μ : Measure ℝ, ¬ IsSemifinite μ :=
  ⟨⊤, not_isSemifinite_top_of_nonempty⟩

/-- Non-vacuity witness on $\mathbb{R}$: the top measure $\top$ is a nonzero purely infinite
measure. -/
theorem exists_isPurelyInfinite_and_ne_zero_real :
    ∃ μ : Measure ℝ, IsPurelyInfinite μ ∧ μ ≠ 0 := by
  refine ⟨⊤, inferInstance, fun h0 ↦ ?_⟩
  have htop : (⊤ : Measure ℝ) univ = ∞ := OuterMeasure.top_apply univ_nonempty
  exact ENNReal.top_ne_zero (htop.symm.trans (by simp [h0]))

/-- Non-tautology witness on $\mathbb{R}$: Lebesgue measure is not purely infinite. -/
theorem exists_not_isPurelyInfinite_real :
    ∃ μ : Measure ℝ, ¬ IsPurelyInfinite μ := by
  refine ⟨volume, fun h ↦ ?_⟩
  rcases h.apply_eq_zero_or_top (A := Icc (0 : ℝ) 1) measurableSet_Icc with h0 | htop <;>
    · rw [Real.volume_Icc] at *; norm_num at *

/-- Non-vacuity witness on $\mathbb{R}$: `Set.univ` is a purely infinite measurable set for
`(⊤ : Measure ℝ)`. -/
theorem exists_isPurelyInfiniteSet_real :
    ∃ (μ : Measure ℝ) (E : Set ℝ), μ.IsPurelyInfiniteSet E :=
  ⟨⊤, univ, MeasurableSet.univ, OuterMeasure.top_apply univ_nonempty,
    fun _ hB _ ↦ IsPurelyInfinite.apply_eq_zero_or_top (μ := (⊤ : Measure ℝ)) hB⟩

/-- Non-tautology witness on $\mathbb{R}$: `[0, 1]` is measurable and nonempty, yet is not a purely
infinite set for Lebesgue measure. -/
theorem exists_not_isPurelyInfiniteSet_real :
    ∃ (μ : Measure ℝ) (E : Set ℝ), MeasurableSet E ∧ E.Nonempty ∧ ¬ μ.IsPurelyInfiniteSet E := by
  refine ⟨volume, Icc 0 1, measurableSet_Icc, nonempty_Icc.mpr zero_le_one, ?_⟩
  rintro ⟨_, htop, _⟩
  rw [Real.volume_Icc] at htop
  norm_num at htop

end RealWitnesses

end MeasureTheory
