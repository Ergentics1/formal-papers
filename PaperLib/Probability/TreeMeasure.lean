module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Tree-Indexed Markov Path Measures on Sequence Spaces

This module develops finite-word prefix calculus, word cylinders, the canonical prefix filtration,
and Ionescu–Tulcea tree-indexed Markov path measures on one-sided sequence spaces `ℕ → α` over a
finite nonempty alphabet `α`:

1. **Finite-word prefixes, word cylinders, and canonical word-prefix filtration**:
   `ProbabilityTheory.prefixList`, `ProbabilityTheory.wordCylinder`,
   `ProbabilityTheory.wordPrefixFiltration`, and `ProbabilityTheory.borel_eq_pi_of_finite_discrete`,
   together with prefix length/truncation identities, length-level partitions, measurability,
   clopenness under discrete topology, strong measurability of prefix observables, generation of
   the full product σ-algebra `MeasurableSpace.pi`, and identification with `Filtration.piLE`.
2. **Tree-indexed Markov transition weights and path measures**:
   `ProbabilityTheory.wordWeight`, `ProbabilityTheory.wordPMF`,
   `ProbabilityTheory.iicToList`, `ProbabilityTheory.treeRootMeasure`,
   `ProbabilityTheory.treeStepKernel`, `ProbabilityTheory.treePathMeasure`, exact cylinder
   mass formulas (`ProbabilityTheory.treePathMeasure_wordCylinder`,
   `ProbabilityTheory.treePathMeasure_real_wordCylinder`), cylinder uniqueness
   (`ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder`), finite-horizon expectations
   (`ProbabilityTheory.integral_comp_prefixList`), one-step set integrals
   (`ProbabilityTheory.setIntegral_wordCylinder_comp_prefixList_succ`), and one-step conditional
   expectations (`ProbabilityTheory.condExp_comp_prefixList_succ`).
3. **Concrete examples on `Fin 2`**:
   the fair Bernoulli tree measure (`ProbabilityTheory.fairBernoulliTreeMeasure`) with exact
   cylinder masses, identification with `Measure.infinitePi`, and cumulative count conditional
   expectation; and a path-dependent binary tree measure
   (`ProbabilityTheory.nonIIDTreeMeasure`) separating tree-indexed path measures from all
   product measures (`ProbabilityTheory.not_indepFun_nonIIDTreeMeasure_zero_one`,
   `ProbabilityTheory.nonIIDTreeMeasure_ne_infinitePi`).

## Main declarations

- `ProbabilityTheory.prefixList`, `ProbabilityTheory.prefixList_def`,
  `ProbabilityTheory.length_prefixList`, `ProbabilityTheory.prefixList_zero`,
  `ProbabilityTheory.prefixList_succ`, `ProbabilityTheory.take_prefixList`.
- `ProbabilityTheory.wordCylinder`, `ProbabilityTheory.wordCylinder_def`,
  `ProbabilityTheory.mem_wordCylinder_iff`, `ProbabilityTheory.wordCylinder_nil`,
  `ProbabilityTheory.wordCylinder_append_singleton_subset`,
  `ProbabilityTheory.pairwise_disjoint_wordCylinder_of_length`,
  `ProbabilityTheory.iUnion_wordCylinder_length_eq_univ`,
  `ProbabilityTheory.wordCylinder_eq_biUnion_append_singleton`,
  `ProbabilityTheory.measurableSet_wordCylinder`, `ProbabilityTheory.isOpen_wordCylinder`,
  `ProbabilityTheory.isClosed_wordCylinder`.
- `ProbabilityTheory.wordPrefixFiltration`, `ProbabilityTheory.wordPrefixFiltration_zero`,
  `ProbabilityTheory.measurableSet_wordCylinder_wordPrefixFiltration`,
  `ProbabilityTheory.stronglyMeasurable_comp_prefixList`,
  `ProbabilityTheory.iSup_wordPrefixFiltration_eq_pi`,
  `ProbabilityTheory.wordPrefixFiltration_succ_eq_piLE`,
  `ProbabilityTheory.borel_eq_pi_of_finite_discrete`.
- `ProbabilityTheory.wordLengthEquivFin`, `ProbabilityTheory.instFintypeWordOfLength`,
  `ProbabilityTheory.wordWeight`, `ProbabilityTheory.wordWeight_nil`,
  `ProbabilityTheory.wordWeight_append_singleton`, `ProbabilityTheory.wordWeight_nonneg`,
  `ProbabilityTheory.sum_wordWeight_length_eq_one`.
- `ProbabilityTheory.wordPMF`, `ProbabilityTheory.iicToList`,
  `ProbabilityTheory.treeRootMeasure`, `ProbabilityTheory.treeStepKernel`,
  `ProbabilityTheory.treePathMeasure`,
  `ProbabilityTheory.instIsProbabilityMeasure_treePathMeasure`,
  `ProbabilityTheory.treePathMeasure_wordCylinder`,
  `ProbabilityTheory.treePathMeasure_real_wordCylinder`,
  `ProbabilityTheory.eq_treePathMeasure_of_forall_wordCylinder`,
  `ProbabilityTheory.integral_comp_prefixList`,
  `ProbabilityTheory.condExp_comp_prefixList_succ`,
  `ProbabilityTheory.setIntegral_wordCylinder_comp_prefixList_succ`.
- `ProbabilityTheory.fairBernoulliTransition`, `ProbabilityTheory.fairBernoulliTreeMeasure`,
  `ProbabilityTheory.fairBernoulliTreeMeasure_wordCylinder`,
  `ProbabilityTheory.fairBernoulliTreeMeasure_eq_infinitePi`,
  `ProbabilityTheory.condExp_fairBernoulliTreeMeasure_count_succ`,
  `ProbabilityTheory.nonIIDTreeTransition`, `ProbabilityTheory.nonIIDTreeMeasure`,
  `ProbabilityTheory.not_indepFun_nonIIDTreeMeasure_zero_one`,
  `ProbabilityTheory.nonIIDTreeMeasure_ne_infinitePi`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Preorder Set
open scoped ENNReal Topology

namespace ProbabilityTheory

/-! ### 1. Finite-Word Prefixes, Word Cylinders, and Canonical Prefix Filtration -/

section PrefixList

variable {α : Type*}

/-- The length-`n` prefix word `(ω 0, ..., ω (n - 1))` of a sequence `ω : ℕ → α`. -/
def prefixList (n : ℕ) (ω : ℕ → α) : List α :=
  List.ofFn (fun k : Fin n ↦ ω k)

/-- Definitional unfolding of `ProbabilityTheory.prefixList`. -/
theorem prefixList_def (n : ℕ) (ω : ℕ → α) :
    prefixList n ω = List.ofFn (fun k : Fin n ↦ ω k) := rfl

/-- The length of `prefixList n ω` is `n`. -/
@[simp, grind =]
theorem length_prefixList (n : ℕ) (ω : ℕ → α) : (prefixList n ω).length = n := by
  simp [prefixList_def]

/-- The zero-length prefix of any sequence is the empty list. -/
@[simp, grind =]
theorem prefixList_zero (ω : ℕ → α) : prefixList 0 ω = [] := by
  simp [prefixList_def]

/-- Appending the `n`-th coordinate extends `prefixList n ω` to `prefixList (n + 1) ω`. -/
@[simp, grind =]
theorem prefixList_succ (n : ℕ) (ω : ℕ → α) :
    prefixList (n + 1) ω = prefixList n ω ++ [ω n] := by
  rw [prefixList_def, List.ofFn_succ', List.concat_eq_append]
  rfl

/-- Element lookup inside `prefixList n ω`. -/
@[simp, grind =]
theorem getElem_prefixList {n k : ℕ} (ω : ℕ → α) (hk : k < (prefixList n ω).length) :
    (prefixList n ω)[k] = ω k := by
  simp [prefixList_def]

/-- Truncating `prefixList n ω` to length `m ≤ n` recovers `prefixList m ω`. -/
theorem take_prefixList {m n : ℕ} (hmn : m ≤ n) (ω : ℕ → α) :
    (prefixList n ω).take m = prefixList m ω := by
  refine List.ext_getElem ?_ fun i hi₁ hi₂ ↦ ?_
  · simp [hmn]
  · have hi_m : i < m := by simpa [hmn] using hi₁
    have hi_n : i < n := hi_m.trans_le hmn
    rw [List.getElem_take, getElem_prefixList ω (by simpa using hi_n),
      getElem_prefixList ω (by simpa using hi_m)]

/-- Truncating `prefixList n ω` to any length `m` yields `prefixList (min m n) ω`. -/
theorem take_prefixList_eq_min (m n : ℕ) (ω : ℕ → α) :
    (prefixList n ω).take m = prefixList (min m n) ω := by
  rcases le_total m n with hmn | hnm
  · rw [min_eq_left hmn, take_prefixList hmn]
  · rw [min_eq_right hnm, List.take_of_length_le (by simpa using hnm)]

end PrefixList

section WordCylinder

variable {α : Type*}

/-- The word cylinder of `w : List α`: the set of sequences `ω : ℕ → α` beginning with `w`. -/
def wordCylinder (w : List α) : Set (ℕ → α) :=
  {ω | prefixList w.length ω = w}

/-- Definitional unfolding of `ProbabilityTheory.wordCylinder`. -/
theorem wordCylinder_def (w : List α) :
    wordCylinder w = {ω | prefixList w.length ω = w} := rfl

/-- Membership in `wordCylinder w` characterizes sequences whose prefix of length `w.length`
equals `w`. -/
@[simp, grind =]
theorem mem_wordCylinder_iff {w : List α} {ω : ℕ → α} :
    ω ∈ wordCylinder w ↔ prefixList w.length ω = w := Iff.rfl

/-- Coordinatewise characterization of membership in `wordCylinder w`. -/
theorem mem_wordCylinder_iff_forall {w : List α} {ω : ℕ → α} :
    ω ∈ wordCylinder w ↔ ∀ (k : ℕ) (hk : k < w.length), ω k = w[k] := by
  rw [mem_wordCylinder_iff]
  constructor
  · intro h k hk
    rw [← getElem_prefixList ω (by simpa using hk)]
    simp [h]
  · intro h
    refine List.ext_getElem (length_prefixList w.length ω) fun k hk₁ hk₂ ↦ ?_
    rw [getElem_prefixList ω hk₁]
    exact h k hk₂

/-- The cylinder of the empty word is the whole sequence space. -/
@[simp, grind =]
theorem wordCylinder_nil : wordCylinder ([] : List α) = Set.univ := by
  ext ω
  simp

/-- Over a nonempty alphabet, every word cylinder is nonempty. -/
theorem wordCylinder_nonempty [Nonempty α] (w : List α) : (wordCylinder w).Nonempty := by
  refine ⟨fun k ↦ if hk : k < w.length then w[k] else Classical.arbitrary α, ?_⟩
  rw [mem_wordCylinder_iff_forall]
  intro k hk
  simp [hk]

/-- Extending a word by one letter shrinks its word cylinder. -/
theorem wordCylinder_append_singleton_subset (w : List α) (a : α) :
    wordCylinder (w ++ [a]) ⊆ wordCylinder w := by
  intro ω hω
  rw [mem_wordCylinder_iff] at hω ⊢
  have htake := congrArg (List.take w.length) hω
  simpa [take_prefixList (show w.length ≤ (w ++ [a]).length by simp), List.take_left] using htake

/-- Membership in the one-letter extension `wordCylinder (w ++ [a])`. -/
theorem mem_wordCylinder_append_singleton_iff {w : List α} {a : α} {ω : ℕ → α} :
    ω ∈ wordCylinder (w ++ [a]) ↔ ω ∈ wordCylinder w ∧ ω w.length = a := by
  rw [mem_wordCylinder_iff, List.length_append, List.length_singleton, prefixList_succ,
    mem_wordCylinder_iff]
  constructor
  · intro h
    have hlen : (prefixList w.length ω).length = w.length := length_prefixList _ _
    have htake := congrArg (List.take w.length) h
    simp only [List.take_left] at htake
    have hget := congrArg (fun l : List α ↦ l[w.length]?) h
    simp only [List.getElem?_append_right hlen.le, hlen, Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_append_right le_rfl, Option.some.injEq] at hget
    exact ⟨by simpa [hlen] using htake, hget⟩
  · rintro ⟨hw, ha⟩
    rw [hw, ha]

/-- Distinct words of equal length define disjoint word cylinders. -/
theorem disjoint_wordCylinder_of_length_eq {w₁ w₂ : List α} (hlen : w₁.length = w₂.length)
    (hne : w₁ ≠ w₂) : Disjoint (wordCylinder w₁) (wordCylinder w₂) :=
  Set.disjoint_left.mpr fun ω h₁ h₂ ↦ hne (by
    rw [mem_wordCylinder_iff] at h₁ h₂
    rw [← h₁, hlen, h₂])

/-- Words of length `n` have pairwise disjoint word cylinders. -/
theorem pairwise_disjoint_wordCylinder_of_length (n : ℕ) :
    Pairwise (Disjoint on fun w : {w : List α // w.length = n} ↦ wordCylinder w.1) := by
  intro w₁ w₂ hne
  exact disjoint_wordCylinder_of_length_eq (w₁.2.trans w₂.2.symm) fun h ↦ hne (Subtype.ext h)

/-- The word cylinders of length `n` cover the sequence space `ℕ → α`. -/
theorem iUnion_wordCylinder_length_eq_univ (n : ℕ) :
    (⋃ w : {w : List α // w.length = n}, wordCylinder w.1) = Set.univ := by
  ext ω
  simp only [Set.mem_iUnion, mem_wordCylinder_iff, Set.mem_univ, iff_true]
  exact ⟨⟨prefixList n ω, length_prefixList n ω⟩, by simp⟩

/-- A word cylinder decomposes as the union of its one-letter extensions. -/
theorem wordCylinder_eq_iUnion_append_singleton (w : List α) :
    wordCylinder w = ⋃ a : α, wordCylinder (w ++ [a]) := by
  ext ω
  simp only [Set.mem_iUnion, mem_wordCylinder_append_singleton_iff]
  exact ⟨fun h ↦ ⟨ω w.length, h, rfl⟩, fun ⟨_, h, _⟩ ↦ h⟩

/-- Over a `Fintype` alphabet, `wordCylinder w` is the finite indexed union of its one-letter
extensions. -/
theorem wordCylinder_eq_biUnion_append_singleton [Fintype α] (w : List α) :
    wordCylinder w = ⋃ a ∈ (Finset.univ : Finset α), wordCylinder (w ++ [a]) := by
  simpa using wordCylinder_eq_iUnion_append_singleton w

/-- `wordCylinder w` as the finite intersection of coordinate preimages. -/
theorem wordCylinder_eq_iInter (w : List α) :
    wordCylinder w = ⋂ k : Fin w.length, (fun ω : ℕ → α ↦ ω k.1) ⁻¹' {w[k.1]'k.2} := by
  ext ω
  simp only [mem_wordCylinder_iff_forall, Set.mem_iInter, Set.mem_preimage,
    Set.mem_singleton_iff]
  exact ⟨fun h k ↦ h k.1 k.2, fun h k hk ↦ h ⟨k, hk⟩⟩

/-- Over an alphabet with measurable singletons, every word cylinder is measurable for the
product σ-algebra `MeasurableSpace.pi`. -/
@[measurability]
theorem measurableSet_wordCylinder [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : List α) : MeasurableSet (wordCylinder w) := by
  rw [wordCylinder_eq_iInter]
  exact MeasurableSet.iInter fun k ↦ (measurableSet_singleton _).preimage (measurable_pi_apply k.1)

/-- Over a discrete topological alphabet, every word cylinder is open in the product topology. -/
theorem isOpen_wordCylinder [TopologicalSpace α] [DiscreteTopology α] (w : List α) :
    IsOpen (wordCylinder w) := by
  rw [wordCylinder_eq_iInter]
  exact isOpen_iInter_of_finite fun k ↦
    (isOpen_discrete {w[k.1]'k.2}).preimage (continuous_apply k.1)

/-- Over a `T1Space` (in particular, discrete) alphabet, every word cylinder is closed in the
product topology. -/
theorem isClosed_wordCylinder [TopologicalSpace α] [T1Space α] (w : List α) :
    IsClosed (wordCylinder w) := by
  rw [wordCylinder_eq_iInter]
  exact isClosed_iInter fun k ↦ isClosed_singleton.preimage (continuous_apply k.1)

end WordCylinder

section PrefixFiltration

/-- Canonical equivalence between length-`n` words `{w : List α // w.length = n}` and
`Fin n → α`. -/
def wordLengthEquivFin (α : Type*) (n : ℕ) : {w : List α // w.length = n} ≃ (Fin n → α) where
  toFun w k := w.1[k.1]'(by rw [w.2]; exact k.2)
  invFun f := ⟨List.ofFn f, List.length_ofFn⟩
  left_inv w := Subtype.ext (List.ext_getElem (by simp [w.2]) fun i hi _ ↦ by simp)
  right_inv f := funext fun k ↦ by simp

/-- Canonical `Fintype` instance on fixed-length words `{w : List α // w.length = n}` when `α` is
finite. -/
instance instFintypeWordOfLength (α : Type*) [Fintype α] (n : ℕ) :
    Fintype {w : List α // w.length = n} :=
  Fintype.ofEquiv (Fin n → α) (wordLengthEquivFin α n).symm

/-- Canonical equivalence between `{w : List α // w.length = n + 1}` and
`{w : List α // w.length = n} × α` obtained by splitting off the last letter. -/
def wordLengthSuccEquiv (α : Type*) (n : ℕ) :
    {w : List α // w.length = n + 1} ≃ {w : List α // w.length = n} × α where
  toFun w := (⟨w.1.take n, by simp [w.2]⟩, w.1[n]'(by omega))
  invFun p := ⟨p.1.1 ++ [p.2], by simp [p.1.2]⟩
  left_inv w := by
    ext1
    refine List.ext_getElem (by simp [w.2]) fun i hi _ ↦ ?_
    have hlen : (w.1.take n).length = n := by simp [w.2]
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 (by simpa [w.2] using hi)) with hi' | hi_eq
    · rw [List.getElem_append_left (by simpa [hlen] using hi'), List.getElem_take]
    · subst hi_eq
      rw [List.getElem_append_right hlen.le]
      simp [hlen]
  right_inv p := by
    have hlen : p.1.1.length = n := p.1.2
    ext1
    · ext1
      simp [hlen]
    · simp [hlen]

private lemma preimage_prefixList_eq_biUnion_wordCylinder {α : Type*} (n : ℕ) (s : Set (List α)) :
    (prefixList n) ⁻¹' s = ⋃ w ∈ {w : List α | w ∈ s ∧ w.length = n}, wordCylinder w := by
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, mem_wordCylinder_iff]
  constructor
  · intro hω
    exact ⟨prefixList n ω, ⟨hω, length_prefixList n ω⟩, by simp⟩
  · rintro ⟨w, ⟨hws, rfl⟩, hω⟩
    rwa [hω]

/-- The **canonical word-prefix filtration** on `ℕ → α`, whose `n`-th σ-algebra is the pullback
of the discrete σ-algebra `⊤` on `List α` along `prefixList n`. -/
def wordPrefixFiltration (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (prefixList n) ⊤
  mono' m n hmn := by
    dsimp only
    have hcomp : prefixList (α := α) m = List.take m ∘ prefixList n := by
      ext ω : 1
      exact (take_prefixList hmn ω).symm
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  le' n := by
    rw [MeasurableSpace.comap_le_iff_le_map]
    intro s _
    change MeasurableSet ((prefixList n) ⁻¹' s)
    rw [preimage_prefixList_eq_biUnion_wordCylinder]
    exact MeasurableSet.biUnion (Set.to_countable _) fun w _ ↦ measurableSet_wordCylinder w

/-- Definitional unfolding of `ProbabilityTheory.wordPrefixFiltration`. -/
theorem wordPrefixFiltration_def (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (n : ℕ) :
    wordPrefixFiltration α n = MeasurableSpace.comap (prefixList n) ⊤ := rfl

/-- Evaluation of `ProbabilityTheory.wordPrefixFiltration` at horizon `n`. -/
theorem wordPrefixFiltration_apply (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (n : ℕ) :
    wordPrefixFiltration α n = MeasurableSpace.comap (prefixList n) ⊤ := rfl

/-- At horizon `0`, `wordPrefixFiltration α 0` is the trivial σ-algebra `⊥`. -/
@[simp, grind =]
theorem wordPrefixFiltration_zero (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] : wordPrefixFiltration α 0 = ⊥ := by
  rw [wordPrefixFiltration_apply]
  apply le_bot_iff.mp
  rintro _ ⟨s, -, rfl⟩
  by_cases hnil : ([] : List α) ∈ s
  · convert MeasurableSet.univ using 1
    ext ω
    simp [hnil]
  · convert MeasurableSet.empty using 1
    ext ω
    simp [hnil]

/-- Every word cylinder of length `w.length ≤ n` is measurable with respect to
`wordPrefixFiltration α n`. -/
theorem measurableSet_wordCylinder_wordPrefixFiltration {α : Type*} [MeasurableSpace α]
    [Countable α] [MeasurableSingletonClass α] {n : ℕ} {w : List α} (hw : w.length ≤ n) :
    MeasurableSet[wordPrefixFiltration α n] (wordCylinder w) := by
  refine (wordPrefixFiltration α).mono hw _ ?_
  rw [wordPrefixFiltration_apply]
  exact ⟨{w}, trivial, rfl⟩

/-- Every function factoring through `prefixList n` is strongly measurable with respect to
`wordPrefixFiltration α n`. -/
theorem stronglyMeasurable_comp_prefixList {α E : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] [TopologicalSpace E] (n : ℕ) (g : List α → E) :
    StronglyMeasurable[wordPrefixFiltration α n] (fun ω : ℕ → α ↦ g (prefixList n ω)) := by
  let _ : MeasurableSpace (List α) := ⊤
  have _ : MeasurableSingletonClass (List α) := ⟨fun _ ↦ trivial⟩
  have hg : StronglyMeasurable g := StronglyMeasurable.of_discrete
  have hpre : @Measurable (ℕ → α) (List α) (wordPrefixFiltration α n) ⊤ (prefixList n) :=
    Measurable.of_comap_le (le_of_eq (wordPrefixFiltration_apply α n))
  exact hg.comp_measurable hpre

/-- Every `wordPrefixFiltration α n`-measurable set is a preimage of a set of length-`n` words. -/
theorem measurableSet_wordPrefixFiltration_iff {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {n : ℕ} {s : Set (ℕ → α)} :
    MeasurableSet[wordPrefixFiltration α n] s ↔ ∃ T : Set (List α), (prefixList n) ⁻¹' T = s :=
  ⟨fun h ↦ let ⟨T, _, hT⟩ := h; ⟨T, hT⟩, fun ⟨T, hT⟩ ↦ ⟨T, trivial, hT⟩⟩

/-- When `α` is finite, every `wordPrefixFiltration α n`-measurable set is a finite union of
length-`n` word cylinders. -/
theorem measurableSet_wordPrefixFiltration_eq_biUnion {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] {n : ℕ} {s : Set (ℕ → α)}
    (hs : MeasurableSet[wordPrefixFiltration α n] s) :
    ∃ F : Finset {w : List α // w.length = n}, s = ⋃ w ∈ F, wordCylinder w.1 := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨T, rfl⟩ := measurableSet_wordPrefixFiltration_iff.mp hs
  refine ⟨Finset.univ.filter (fun w : {w : List α // w.length = n} ↦ w.1 ∈ T), ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_wordCylinder_iff]
  constructor
  · intro hω
    exact ⟨⟨prefixList n ω, length_prefixList n ω⟩, hω, by simp⟩
  · rintro ⟨w, hwT, hω⟩
    rw [w.2] at hω
    rwa [hω]

/-- The canonical word-prefix filtration generates the full product σ-algebra
`MeasurableSpace.pi`. -/
theorem iSup_wordPrefixFiltration_eq_pi (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] :
    (⨆ n : ℕ, wordPrefixFiltration α n) = (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (iSup_le fun n ↦ (wordPrefixFiltration α).le n) ?_
  refine iSup_le fun k ↦ ?_
  refine Measurable.comap_le ?_
  refine Measurable.mono ?_ (le_iSup (wordPrefixFiltration α) (k + 1)) le_rfl
  intro s _
  rw [wordPrefixFiltration_apply]
  refine ⟨{w : List α | ∃ h : k < w.length, w[k] ∈ s}, trivial, ?_⟩
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, length_prefixList, Nat.lt_add_one_iff]
  constructor
  · rintro ⟨hk, hmem⟩
    rwa [getElem_prefixList ω (by simp)] at hmem
  · intro hω
    exact ⟨Nat.le_refl k, by simpa using hω⟩

/-- At horizon `n + 1`, `wordPrefixFiltration α (n + 1)` coincides with Mathlib's coordinate
filtration `MeasureTheory.Filtration.piLE n`. -/
theorem wordPrefixFiltration_succ_eq_piLE (α : Type*) [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (n : ℕ) :
    wordPrefixFiltration α (n + 1) = Filtration.piLE (X := fun _ : ℕ ↦ α) n := by
  rw [wordPrefixFiltration_apply, Filtration.piLE_eq_comap_frestrictLe]
  refine le_antisymm (MeasurableSpace.comap_le_iff_le_map.mpr ?_) ?_
  · intro s _
    let f : (Π _ : Finset.Iic n, α) → List α := fun u ↦
      List.ofFn (fun k : Fin (n + 1) ↦ u ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩)
    have hcomp : prefixList (α := α) (n + 1) = f ∘ Preorder.frestrictLe n := rfl
    change MeasurableSet[MeasurableSpace.comap (Preorder.frestrictLe n) MeasurableSpace.pi]
      ((prefixList (α := α) (n + 1)) ⁻¹' s)
    rw [hcomp, Set.preimage_comp]
    refine ⟨f ⁻¹' s, ?_, rfl⟩
    exact (f ⁻¹' s).to_countable.measurableSet
  · rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
    refine iSup_le fun i ↦ ?_
    rw [MeasurableSpace.comap_comp]
    intro s hs
    rcases hs with ⟨t, _, rfl⟩
    have hi : i.1 < n + 1 := Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2)
    refine ⟨{w : List α | ∃ h : i.1 < w.length, w[i.1] ∈ t}, trivial, ?_⟩
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply,
      Preorder.frestrictLe_apply, length_prefixList]
    constructor
    · rintro ⟨_, hmem⟩
      rwa [getElem_prefixList ω (by simp [hi])] at hmem
    · intro hω
      refine ⟨hi, ?_⟩
      rw [getElem_prefixList ω (by simp [hi])]
      exact hω

/-- Over a finite (or countable) discrete alphabet `α`, the Borel σ-algebra on `ℕ → α` agrees
identically with the product σ-algebra `MeasurableSpace.pi`. -/
theorem borel_eq_pi_of_finite_discrete (α : Type*) [TopologicalSpace α] [DiscreteTopology α]
    [Countable α] [MeasurableSpace α] [MeasurableSingletonClass α] :
    borel (ℕ → α) = MeasurableSpace.pi :=
  (@BorelSpace.measurable_eq (ℕ → α) _ _ Pi.borelSpace).symm

end PrefixFiltration

/-! ### 2. Tree-Indexed Markov Transition Probabilities and Path Measure -/

section WordWeight

variable {α : Type*}

/-- The multiplicative tree-transition weight `∏ k < w.length, p (w.take k) w[k]` of a finite
word `w : List α`. -/
def wordWeight (p : List α → α → ℝ) (w : List α) : ℝ :=
  ∏ k : Fin w.length, p (w.take k.1) (w[k.1]'k.2)

/-- Definitional unfolding of `ProbabilityTheory.wordWeight`. -/
theorem wordWeight_def (p : List α → α → ℝ) (w : List α) :
    wordWeight p w = ∏ k : Fin w.length, p (w.take k.1) (w[k.1]'k.2) := rfl

/-- The empty word has weight `1`. -/
@[simp, grind =]
theorem wordWeight_nil (p : List α → α → ℝ) : wordWeight p [] = 1 := by
  simp [wordWeight_def]

/-- Appending a letter multiplies `wordWeight p w` by the transition probability `p w a`. -/
@[simp, grind =]
theorem wordWeight_append_singleton (p : List α → α → ℝ) (w : List α) (a : α) :
    wordWeight p (w ++ [a]) = wordWeight p w * p w a := by
  have hlen : (w ++ [a]).length = w.length + 1 := by simp
  rw [wordWeight_def]
  refine (Fintype.prod_equiv (finCongr hlen) _ (fun k : Fin (w.length + 1) ↦
    p ((w ++ [a]).take k.1) ((w ++ [a])[k.1]'(by omega))) (fun k ↦ by rfl)).trans ?_
  rw [Fin.prod_univ_castSucc, wordWeight_def]
  congr 1
  · refine Finset.prod_congr rfl fun k _ ↦ ?_
    simp [List.take_append_of_le_length k.2.le, List.getElem_append_left k.2]
  · simp

/-- Single-letter word weight equals `p [] a`. -/
@[simp, grind =]
theorem wordWeight_singleton (p : List α → α → ℝ) (a : α) :
    wordWeight p [a] = p [] a := by
  simpa using wordWeight_append_singleton p [] a

/-- Nonnegativity of `wordWeight` under nonnegative transition probabilities. -/
theorem wordWeight_nonneg {p : List α → α → ℝ} (hp_nonneg : ∀ w a, 0 ≤ p w a) (w : List α) :
    0 ≤ wordWeight p w :=
  Finset.prod_nonneg fun _ _ ↦ hp_nonneg _ _

/-- Upper bound `wordWeight p w ≤ 1` for stochastic transition probabilities. -/
theorem wordWeight_le_one [Fintype α] {p : List α → α → ℝ} (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (w : List α) : wordWeight p w ≤ 1 := by
  refine Finset.prod_le_one₀ (fun k _ ↦ hp_nonneg _ _) fun k _ ↦ ?_
  calc p (w.take k.1) (w[k.1]'k.2)
      ≤ ∑ a : α, p (w.take k.1) a :=
        Finset.single_le_sum (fun a _ ↦ hp_nonneg _ a) (Finset.mem_univ _)
    _ = 1 := hp_sum _

/-- The weights of all words of fixed length `n` sum to `1`. -/
theorem sum_wordWeight_length_eq_one [Fintype α] {p : List α → α → ℝ}
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) :
    ∑ w : {w : List α // w.length = n}, wordWeight p w.1 = 1 := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset {w : List α // w.length = 0}) = {⟨[], rfl⟩} := by
      ext w
      simp [Subtype.ext_iff, List.length_eq_zero_iff.mp w.2]
    rw [huniv, Finset.sum_singleton, wordWeight_nil]
  | succ n ih =>
    rw [Fintype.sum_equiv (wordLengthSuccEquiv α n) _ (fun q : {w : List α // w.length = n} × α ↦
      wordWeight p (q.1.1 ++ [q.2])) (fun w ↦ by
        congr 1
        exact congrArg Subtype.val ((wordLengthSuccEquiv α n).left_inv w).symm)]
    rw [Fintype.sum_prod_type]
    simp_rw [wordWeight_append_singleton, ← Finset.mul_sum, hp_sum, mul_one, ih]

end WordWeight

section TreeHelpers

/-- Probability mass function on `α` induced by nonnegative weights summing to `1`. -/
noncomputable def wordPMF {α : Type*} [Fintype α] (q : α → ℝ) (hq_nonneg : ∀ a, 0 ≤ q a)
    (hq_sum : ∑ a, q a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (q a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hq_nonneg a), hq_sum, ENNReal.ofReal_one])

/-- Pointwise evaluation of `ProbabilityTheory.wordPMF`. -/
@[simp, grind =]
theorem wordPMF_apply {α : Type*} [Fintype α] (q : α → ℝ) (hq_nonneg : ∀ a, 0 ≤ q a)
    (hq_sum : ∑ a, q a = 1) (a : α) :
    wordPMF q hq_nonneg hq_sum a = ENNReal.ofReal (q a) := rfl

/-- Conversion from a trajectory prefix `u : Π _ : Finset.Iic n, α` to a list of length `n + 1`. -/
def iicToList {α : Type*} (n : ℕ) (u : Π _ : Finset.Iic n, α) : List α :=
  List.ofFn (fun k : Fin (n + 1) ↦ u ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩)

/-- Definitional unfolding of `ProbabilityTheory.iicToList`. -/
theorem iicToList_def {α : Type*} (n : ℕ) (u : Π _ : Finset.Iic n, α) :
    iicToList n u =
      List.ofFn (fun k : Fin (n + 1) ↦ u ⟨k.1, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 k.2)⟩) := rfl

/-- The list `iicToList n u` has length `n + 1`. -/
@[simp, grind =]
theorem length_iicToList {α : Type*} (n : ℕ) (u : Π _ : Finset.Iic n, α) :
    (iicToList n u).length = n + 1 := by
  simp [iicToList_def]

/-- Evaluation of `iicToList n` on `Preorder.frestrictLe n ω` equals `prefixList (n + 1) ω`. -/
@[simp, grind =]
theorem iicToList_frestrictLe {α : Type*} (n : ℕ) (ω : ℕ → α) :
    iicToList n (Preorder.frestrictLe n ω) = prefixList (n + 1) ω := rfl

end TreeHelpers

section TreePathMeasure

variable {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- Initial probability measure on `α` at the root word `[]`. -/
noncomputable def treeRootMeasure (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) : Measure α :=
  (wordPMF (p []) (hp_nonneg []) (hp_sum [])).toMeasure

/-- `treeRootMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_treeRootMeasure (p : List α → α → ℝ)
    (hp_nonneg : ∀ w a, 0 ≤ p w a) (hp_sum : ∀ w, ∑ a, p w a = 1) :
    IsProbabilityMeasure (treeRootMeasure p hp_nonneg hp_sum) := by
  rw [treeRootMeasure]
  infer_instance

/-- Singleton mass under `treeRootMeasure`. -/
@[simp, grind =]
theorem treeRootMeasure_singleton (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (a : α) :
    treeRootMeasure p hp_nonneg hp_sum {a} = ENNReal.ofReal (p [] a) := by
  rw [treeRootMeasure, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a),
    wordPMF_apply]

/-- One-step tree-indexed Markov transition kernel at horizon `n`: given the length-`n + 1`
prefix `u`, draw the next coordinate from `p (iicToList n u)`. -/
noncomputable def treeStepKernel (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) :
    Kernel (Π _ : Finset.Iic n, α) α :=
  Kernel.ofFunOfCountable fun u ↦
    (wordPMF (p (iicToList n u)) (hp_nonneg (iicToList n u)) (hp_sum (iicToList n u))).toMeasure

/-- Each `treeStepKernel` is a Markov kernel. -/
instance instIsMarkovKernel_treeStepKernel (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) :
    IsMarkovKernel (treeStepKernel p hp_nonneg hp_sum n) :=
  ⟨fun u ↦ by
    change IsProbabilityMeasure
      (wordPMF (p (iicToList n u)) (hp_nonneg (iicToList n u))
        (hp_sum (iicToList n u))).toMeasure
    infer_instance⟩

/-- Singleton mass under `treeStepKernel`. -/
@[simp, grind =]
theorem treeStepKernel_apply_singleton (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) (u : Π _ : Finset.Iic n, α) (a : α) :
    treeStepKernel p hp_nonneg hp_sum n u {a} = ENNReal.ofReal (p (iicToList n u) a) := by
  change (wordPMF (p (iicToList n u)) (hp_nonneg (iicToList n u))
    (hp_sum (iicToList n u))).toMeasure {a} = ENNReal.ofReal (p (iicToList n u) a)
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton a), wordPMF_apply]

/-- The **tree-indexed Markov path measure** on `ℕ → α` determined by transition probabilities
`p : List α → α → ℝ`, constructed via the Ionescu–Tulcea theorem (`Kernel.trajMeasure`). -/
noncomputable def treePathMeasure (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) : Measure (ℕ → α) :=
  Kernel.trajMeasure (treeRootMeasure p hp_nonneg hp_sum) (treeStepKernel p hp_nonneg hp_sum)

/-- `treePathMeasure` is a probability measure on `ℕ → α`. -/
instance instIsProbabilityMeasure_treePathMeasure (p : List α → α → ℝ)
    (hp_nonneg : ∀ w a, 0 ≤ p w a) (hp_sum : ∀ w, ∑ a, p w a = 1) :
    IsProbabilityMeasure (treePathMeasure p hp_nonneg hp_sum) := by
  rw [treePathMeasure]
  infer_instance

private lemma trajMeasure_map_eval_zero {β : Type*} [MeasurableSpace β] (μ₀ : Measure β)
    (κ : (n : ℕ) → Kernel (Π _ : Finset.Iic n, β) β)
    [∀ n, IsMarkovKernel (κ n)] :
    (Kernel.trajMeasure (X := fun _ ↦ β) μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  have h0 : (Kernel.trajMeasure (X := fun _ ↦ β) μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ β).symm := by
    rw [Kernel.trajMeasure, Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      Kernel.traj_map_frestrictLe, Kernel.partialTraj_self, Measure.id_comp]
  have hcomp : (fun ω : ℕ → β ↦ ω 0) =
      (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
        Preorder.frestrictLe 0 := rfl
  have hm1 : Measurable (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦
      u ⟨0, Finset.mem_Iic.2 le_rfl⟩) := measurable_pi_apply _
  have hid : (fun u : Π _ : Finset.Iic (0 : ℕ), β ↦ u ⟨0, Finset.mem_Iic.2 le_rfl⟩) ∘
      (MeasurableEquiv.piUnique fun _ : Finset.Iic (0 : ℕ) ↦ β).symm = id := by
    funext b
    simp [MeasurableEquiv.piUnique, Equiv.piUnique]
  rw [hcomp, ← Measure.map_map hm1 (Preorder.measurable_frestrictLe 0), h0,
    Measure.map_map hm1 (MeasurableEquiv.measurable _), hid, Measure.map_id]

/-- Exact measure of a word cylinder under `treePathMeasure`. -/
theorem treePathMeasure_wordCylinder (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (w : List α) :
    treePathMeasure p hp_nonneg hp_sum (wordCylinder w) = ENNReal.ofReal (wordWeight p w) := by
  suffices h : ∀ n (w : List α), w.length = n →
      treePathMeasure p hp_nonneg hp_sum (wordCylinder w) = ENNReal.ofReal (wordWeight p w) from
    h w.length w rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    obtain rfl := List.length_eq_zero_iff.mp hw
    simp
  | succ n ih =>
    cases n with
    | zero =>
      intro w hw
      obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hw
      have hpre : wordCylinder [a] = (fun ω : ℕ → α ↦ ω 0) ⁻¹' {a} := by
        ext ω
        simp
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a),
        treePathMeasure, trajMeasure_map_eval_zero, treeRootMeasure_singleton, wordWeight_singleton]
    | succ m =>
      intro w hw
      let p_pair := wordLengthSuccEquiv α (m + 1) ⟨w, hw⟩
      let u : List α := p_pair.1.1
      have hu : u.length = m + 1 := p_pair.1.2
      let a : α := p_pair.2
      have hw_eq : w = u ++ [a] :=
        congrArg Subtype.val ((wordLengthSuccEquiv α (m + 1)).left_inv ⟨w, hw⟩).symm
      rw [hw_eq]
      let u₀ : Π _ : Finset.Iic m, α := fun i ↦
        u[i.1]'(by rw [hu]; exact Nat.lt_succ_iff.2 (Finset.mem_Iic.1 i.2))
      have hu₀_list : iicToList m u₀ = u := by
        rw [iicToList_def]
        refine List.ext_getElem (by simp [hu]) fun i hi _ ↦ ?_
        simp only [List.getElem_ofFn]
        rfl
      have hpre_u : Preorder.frestrictLe m ⁻¹' ({u₀} : Set (Π _ : Finset.Iic m, α)) =
          wordCylinder u := by
        ext ω
        simp only [Set.mem_preimage, mem_wordCylinder_iff_forall, hu]
        constructor
        · intro hω k hk
          have hmem : Preorder.frestrictLe m ω = u₀ := by simpa using hω
          have h := congrFun hmem ⟨k, Finset.mem_Iic.2 (Nat.lt_succ_iff.1 hk)⟩
          simpa [Preorder.frestrictLe_apply, u₀] using h
        · intro hω
          change Preorder.frestrictLe m ω = u₀
          ext ⟨k, hk⟩
          simpa [Preorder.frestrictLe_apply, u₀] using
            hω k (Nat.lt_succ_iff.2 (Finset.mem_Iic.1 hk))
      have hpre_ua : wordCylinder (u ++ [a]) =
          (fun ω : ℕ → α ↦ (Preorder.frestrictLe m ω, ω (m + 1))) ⁻¹' ({u₀} ×ˢ {a}) := by
        ext ω
        rw [mem_wordCylinder_append_singleton_iff, hu, Set.mem_preimage, Set.mem_prod,
          Set.mem_singleton_iff, Set.mem_singleton_iff]
        have hmem_u : ω ∈ wordCylinder u ↔ Preorder.frestrictLe m ω = u₀ := by
          rw [← hpre_u, Set.mem_preimage, Set.mem_singleton_iff]
        rw [hmem_u]
      have hmeas_pair : Measurable (fun ω : ℕ → α ↦ (Preorder.frestrictLe m ω, ω (m + 1))) :=
        (Preorder.measurable_frestrictLe m).prodMk (measurable_pi_apply (m + 1))
      rw [hpre_ua, ← Measure.map_apply hmeas_pair
        ((measurableSet_singleton u₀).prod (measurableSet_singleton a)),
        treePathMeasure,
        ← Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure (a := m),
        Measure.compProd_apply_prod (measurableSet_singleton u₀) (measurableSet_singleton a),
        Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        Measure.map_apply (Preorder.measurable_frestrictLe m) (measurableSet_singleton u₀), hpre_u]
      change treePathMeasure p hp_nonneg hp_sum (wordCylinder u) *
          treeStepKernel p hp_nonneg hp_sum m u₀ {a} =
        ENNReal.ofReal (wordWeight p (u ++ [a]))
      rw [ih u hu, treeStepKernel_apply_singleton, hu₀_list, wordWeight_append_singleton,
        ENNReal.ofReal_mul (wordWeight_nonneg hp_nonneg u)]

/-- Real-valued measure of a word cylinder under `treePathMeasure`. -/
theorem treePathMeasure_real_wordCylinder (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (w : List α) :
    (treePathMeasure p hp_nonneg hp_sum).real (wordCylinder w) = wordWeight p w := by
  rw [Measure.real, treePathMeasure_wordCylinder,
    ENNReal.toReal_ofReal (wordWeight_nonneg hp_nonneg w)]

private lemma isPiSystem_range_wordCylinder {β : Type*} :
    IsPiSystem (Set.range (wordCylinder : List β → Set (ℕ → β))) := by
  rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ ⟨ω, hv, hw⟩
  rw [mem_wordCylinder_iff_forall] at hv hw
  rcases le_total v.length w.length with hvw | hwv
  · have hsub : wordCylinder w ⊆ wordCylinder v := fun ω' hω' ↦ by
      rw [mem_wordCylinder_iff_forall] at hω' ⊢
      intro k hk
      rw [hω' k (hk.trans_le hvw), ← hw k (hk.trans_le hvw), hv k hk]
    exact ⟨w, (Set.inter_eq_right.mpr hsub).symm⟩
  · have hsub : wordCylinder v ⊆ wordCylinder w := fun ω' hω' ↦ by
      rw [mem_wordCylinder_iff_forall] at hω' ⊢
      intro k hk
      rw [hω' k (hk.trans_le hwv), ← hv k (hk.trans_le hwv), hw k hk]
    exact ⟨v, (Set.inter_eq_left.mpr hsub).symm⟩

private lemma generateFrom_range_wordCylinder_eq_pi {β : Type*} [Finite β] [MeasurableSpace β]
    [MeasurableSingletonClass β] :
    MeasurableSpace.generateFrom (Set.range (wordCylinder : List β → Set (ℕ → β))) =
      (inferInstance : MeasurableSpace (ℕ → β)) := by
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨w, rfl⟩
    exact measurableSet_wordCylinder w
  · rw [← iSup_wordPrefixFiltration_eq_pi β]
    refine iSup_le fun n s hs ↦ ?_
    obtain ⟨F, rfl⟩ := measurableSet_wordPrefixFiltration_eq_biUnion hs
    exact MeasurableSet.biUnion (Finset.countable_toSet F) fun w _ ↦
      MeasurableSpace.measurableSet_generateFrom ⟨w.1, rfl⟩

/-- **Uniqueness of `treePathMeasure`**: any measure on `ℕ → α` assigning mass
`ENNReal.ofReal (wordWeight p w)` to every `wordCylinder w` equals `treePathMeasure p`. -/
theorem eq_treePathMeasure_of_forall_wordCylinder {p : List α → α → ℝ}
    (hp_nonneg : ∀ w a, 0 ≤ p w a) (hp_sum : ∀ w, ∑ a, p w a = 1) {μ : Measure (ℕ → α)}
    (hμ : ∀ w : List α, μ (wordCylinder w) = ENNReal.ofReal (wordWeight p w)) :
    μ = treePathMeasure p hp_nonneg hp_sum := by
  have huniv : μ Set.univ = 1 := by
    simpa using hμ []
  have : IsFiniteMeasure μ := ⟨huniv ▸ ENNReal.one_lt_top⟩
  refine ext_of_generate_finite (Set.range wordCylinder)
    generateFrom_range_wordCylinder_eq_pi.symm isPiSystem_range_wordCylinder ?_ ?_
  · rintro _ ⟨w, rfl⟩
    rw [hμ w, treePathMeasure_wordCylinder]
  · rw [huniv, measure_univ]

omit [MeasurableSpace α] [MeasurableSingletonClass α] in
private lemma nonempty_of_sum_eq_one {p : List α → α → ℝ}
    (hp_sum : ∀ w, ∑ a, p w a = 1) : Nonempty α := by
  by_contra hE
  rw [not_nonempty_iff] at hE
  have hs := hp_sum []
  simp at hs

omit [Fintype α] in
private lemma integrable_comp_prefixList [Finite α] (μ : Measure (ℕ → α)) [IsFiniteMeasure μ]
    (n : ℕ) (h_ne : Nonempty α) (g : List α → ℝ) :
    Integrable (fun ω : ℕ → α ↦ g (prefixList n ω)) μ := by
  have := Fintype.ofFinite α
  have hsm : StronglyMeasurable (fun ω : ℕ → α ↦ g (prefixList n ω)) :=
    (stronglyMeasurable_comp_prefixList n g).mono ((wordPrefixFiltration α).le n)
  let M : ℝ := Finset.univ.sup'
    (Finset.univ_nonempty_iff.mpr ⟨⟨prefixList n (fun _ ↦ Classical.arbitrary α),
      length_prefixList n _⟩⟩)
    (fun w : {w : List α // w.length = n} ↦ ‖g w.1‖)
  have hbdd : ∀ ω : ℕ → α, ‖g (prefixList n ω)‖ ≤ M := fun ω ↦
    Finset.le_sup' (fun w : {w : List α // w.length = n} ↦ ‖g w.1‖)
      (Finset.mem_univ ⟨prefixList n ω, length_prefixList n ω⟩)
  exact Integrable.of_bound hsm.aestronglyMeasurable M (Eventually.of_forall hbdd)

/-- Finite-horizon expectation formula for any function of `prefixList n ω`. -/
theorem integral_comp_prefixList (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) (g : List α → ℝ) :
    ∫ ω, g (prefixList n ω) ∂(treePathMeasure p hp_nonneg hp_sum) =
      ∑ w : {w : List α // w.length = n}, wordWeight p w.1 * g w.1 := by
  let μ := treePathMeasure p hp_nonneg hp_sum
  have hint : Integrable (fun ω : ℕ → α ↦ g (prefixList n ω)) μ :=
    integrable_comp_prefixList μ n (nonempty_of_sum_eq_one hp_sum) g
  have huniv : (⋃ w ∈ (Finset.univ : Finset {w : List α // w.length = n}), wordCylinder w.1) =
      Set.univ := by
    simpa using iUnion_wordCylinder_length_eq_univ (α := α) n
  rw [← setIntegral_univ, ← huniv, integral_biUnion_finset Finset.univ
    (fun w _ ↦ measurableSet_wordCylinder w.1)
    (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_wordCylinder_of_length n hne)
    (fun w _ ↦ hint.integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr : EqOn (fun ω : ℕ → α ↦ g (prefixList n ω)) (fun _ ↦ g w.1) (wordCylinder w.1) :=
    fun ω hω ↦ by
      rw [mem_wordCylinder_iff] at hω
      have hpre : prefixList n ω = w.1 := by simpa [w.2] using hω
      dsimp only
      rw [hpre]
  rw [setIntegral_congr_fun (measurableSet_wordCylinder w.1) hcongr, setIntegral_const,
    smul_eq_mul, treePathMeasure_real_wordCylinder]

/-- One-step set integral of `g (prefixList (n + 1) ω)` over a length-`n` word cylinder. -/
theorem setIntegral_wordCylinder_comp_prefixList_succ (p : List α → α → ℝ)
    (hp_nonneg : ∀ w a, 0 ≤ p w a) (hp_sum : ∀ w, ∑ a, p w a = 1) {n : ℕ} {w : List α}
    (hw : w.length = n) (g : List α → ℝ) :
    ∫ ω in wordCylinder w, g (prefixList (n + 1) ω) ∂(treePathMeasure p hp_nonneg hp_sum) =
      wordWeight p w * ∑ a : α, p w a * g (w ++ [a]) := by
  let μ := treePathMeasure p hp_nonneg hp_sum
  have hint : Integrable (fun ω : ℕ → α ↦ g (prefixList (n + 1) ω)) μ :=
    integrable_comp_prefixList μ (n + 1) (nonempty_of_sum_eq_one hp_sum) g
  rw [wordCylinder_eq_biUnion_append_singleton w, integral_biUnion_finset Finset.univ
    (fun a _ ↦ measurableSet_wordCylinder (w ++ [a]))
    (fun a _ b _ hab ↦ disjoint_wordCylinder_of_length_eq (by simp) fun h ↦
      hab (by simpa using h))
    (fun a _ ↦ hint.integrableOn), Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hcongr : EqOn (fun ω : ℕ → α ↦ g (prefixList (n + 1) ω)) (fun _ ↦ g (w ++ [a]))
      (wordCylinder (w ++ [a])) := fun ω hω ↦ by
    rw [mem_wordCylinder_iff] at hω
    have hpre : prefixList (n + 1) ω = w ++ [a] := by simpa [hw] using hω
    dsimp only
    rw [hpre]
  rw [setIntegral_congr_fun (measurableSet_wordCylinder (w ++ [a])) hcongr, setIntegral_const,
    smul_eq_mul, treePathMeasure_real_wordCylinder, wordWeight_append_singleton, mul_assoc]

/-- One-step conditional expectation formula for `g (prefixList (n + 1) ω)` given
`wordPrefixFiltration α n`. -/
theorem condExp_comp_prefixList_succ (p : List α → α → ℝ) (hp_nonneg : ∀ w a, 0 ≤ p w a)
    (hp_sum : ∀ w, ∑ a, p w a = 1) (n : ℕ) (g : List α → ℝ) :
    (treePathMeasure p hp_nonneg hp_sum)[fun ω ↦ g (prefixList (n + 1) ω) |
        wordPrefixFiltration α n]
      =ᵐ[treePathMeasure p hp_nonneg hp_sum]
        fun ω ↦ ∑ a : α, p (prefixList n ω) a * g (prefixList n ω ++ [a]) := by
  let μ := treePathMeasure p hp_nonneg hp_sum
  have hne_a : Nonempty α := nonempty_of_sum_eq_one hp_sum
  let h : List α → ℝ := fun w ↦ ∑ a : α, p w a * g (w ++ [a])
  let condFun : (ℕ → α) → ℝ := fun ω ↦ h (prefixList n ω)
  have hint_f : Integrable (fun ω : ℕ → α ↦ g (prefixList (n + 1) ω)) μ :=
    integrable_comp_prefixList μ (n + 1) hne_a g
  have hsm_c : StronglyMeasurable[wordPrefixFiltration α n] condFun :=
    stronglyMeasurable_comp_prefixList n h
  have hint_c : Integrable condFun μ := integrable_comp_prefixList μ n hne_a h
  refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq
    ((wordPrefixFiltration α).le n) hint_f
    (fun _ _ _ ↦ hint_c.integrableOn) (fun s hs _ ↦ ?_) hsm_c.aestronglyMeasurable).symm
  obtain ⟨F, rfl⟩ := measurableSet_wordPrefixFiltration_eq_biUnion hs
  rw [integral_biUnion_finset F (fun w _ ↦ measurableSet_wordCylinder w.1)
      (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_wordCylinder_of_length n hne)
      (fun w _ ↦ hint_c.integrableOn),
    integral_biUnion_finset F (fun w _ ↦ measurableSet_wordCylinder w.1)
      (fun w₁ _ w₂ _ hne ↦ pairwise_disjoint_wordCylinder_of_length n hne)
      (fun w _ ↦ hint_f.integrableOn)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hcongr : EqOn condFun (fun _ ↦ h w.1) (wordCylinder w.1) := fun ω hω ↦ by
    rw [mem_wordCylinder_iff] at hω
    have hpre : prefixList n ω = w.1 := by simpa [w.2] using hω
    dsimp only [condFun]
    rw [hpre]
  rw [setIntegral_congr_fun (measurableSet_wordCylinder w.1) hcongr, setIntegral_const,
    smul_eq_mul, treePathMeasure_real_wordCylinder,
    setIntegral_wordCylinder_comp_prefixList_succ p hp_nonneg hp_sum w.2 g]

end TreePathMeasure

/-! ### 3. Concrete Examples on `Fin 2` -/

section Witnesses

/-- Fair Bernoulli transition probabilities `(1 / 2, 1 / 2)` on `Fin 2`. -/
noncomputable def fairBernoulliTransition : List (Fin 2) → Fin 2 → ℝ :=
  fun _ _ ↦ 1 / 2

/-- `fairBernoulliTransition` is nonnegative. -/
theorem fairBernoulliTransition_nonneg (w : List (Fin 2)) (a : Fin 2) :
    0 ≤ fairBernoulliTransition w a := by
  norm_num [fairBernoulliTransition]

/-- `fairBernoulliTransition` sums to `1` at every prefix word. -/
theorem fairBernoulliTransition_sum (w : List (Fin 2)) :
    ∑ a : Fin 2, fairBernoulliTransition w a = 1 := by
  norm_num [fairBernoulliTransition, Fin.sum_univ_two]

/-- Fair Bernoulli path measure on `ℕ → Fin 2` realized as a `treePathMeasure`. -/
noncomputable def fairBernoulliTreeMeasure : Measure (ℕ → Fin 2) :=
  treePathMeasure fairBernoulliTransition fairBernoulliTransition_nonneg
    fairBernoulliTransition_sum

/-- `fairBernoulliTreeMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_fairBernoulliTreeMeasure :
    IsProbabilityMeasure fairBernoulliTreeMeasure := by
  rw [fairBernoulliTreeMeasure]
  infer_instance

/-- Word-cylinder probability under `fairBernoulliTreeMeasure` is `(1 / 2) ^ w.length`. -/
theorem fairBernoulliTreeMeasure_wordCylinder (w : List (Fin 2)) :
    fairBernoulliTreeMeasure (wordCylinder w) = ENNReal.ofReal ((1 / 2 : ℝ) ^ w.length) := by
  have hw : wordWeight fairBernoulliTransition w = (1 / 2 : ℝ) ^ w.length := by
    simp [wordWeight_def, fairBernoulliTransition]
  rw [fairBernoulliTreeMeasure, treePathMeasure_wordCylinder, hw]

/-- Real-valued word-cylinder probability under `fairBernoulliTreeMeasure`. -/
theorem fairBernoulliTreeMeasure_real_wordCylinder (w : List (Fin 2)) :
    fairBernoulliTreeMeasure.real (wordCylinder w) = (1 / 2 : ℝ) ^ w.length := by
  rw [Measure.real, fairBernoulliTreeMeasure_wordCylinder, ENNReal.toReal_ofReal (by positivity)]

/-- `fairBernoulliTreeMeasure` equals the infinite product of fair coin tosses on `Fin 2`. -/
theorem fairBernoulliTreeMeasure_eq_infinitePi :
    fairBernoulliTreeMeasure =
      Measure.infinitePi (fun _ : ℕ ↦
        treeRootMeasure fairBernoulliTransition fairBernoulliTransition_nonneg
          fairBernoulliTransition_sum) := by
  symm
  refine eq_treePathMeasure_of_forall_wordCylinder fairBernoulliTransition_nonneg
    fairBernoulliTransition_sum fun w ↦ ?_
  have hw : wordCylinder w =
      ((Finset.range w.length : Finset ℕ) : Set ℕ).pi
        (fun k ↦ if hk : k < w.length then {w[k]} else Set.univ) := by
    ext ω
    simp only [mem_wordCylinder_iff_forall, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
    constructor
    · intro h k hk
      simp [hk, h k hk]
    · intro h k hk
      simpa [hk] using h k hk
  rw [hw, Measure.infinitePi_pi _ fun k _ ↦ by split_ifs <;> simp]
  have hprod : (∏ k ∈ Finset.range w.length,
      treeRootMeasure fairBernoulliTransition fairBernoulliTransition_nonneg
        fairBernoulliTransition_sum (if hk : k < w.length then {w[k]} else Set.univ)) =
      ∏ k ∈ Finset.range w.length, ENNReal.ofReal (1 / 2 : ℝ) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [hk, fairBernoulliTransition]
  have hww : wordWeight fairBernoulliTransition w = (1 / 2 : ℝ) ^ w.length := by
    simp [wordWeight_def, fairBernoulliTransition]
  rw [hprod, Finset.prod_const, Finset.card_range, ← ENNReal.ofReal_pow (by positivity), hww]

/-- One-step conditional expectation of the cumulative count of `1`s under
`fairBernoulliTreeMeasure`. -/
theorem condExp_fairBernoulliTreeMeasure_count_succ (n : ℕ) :
    fairBernoulliTreeMeasure[fun ω ↦ ((prefixList (n + 1) ω).count (1 : Fin 2) : ℝ) |
        wordPrefixFiltration (Fin 2) n]
      =ᵐ[fairBernoulliTreeMeasure]
        fun ω ↦ ((prefixList n ω).count (1 : Fin 2) : ℝ) + 1 / 2 := by
  have hcond := condExp_comp_prefixList_succ fairBernoulliTransition
    fairBernoulliTransition_nonneg fairBernoulliTransition_sum n
    (fun w ↦ (w.count (1 : Fin 2) : ℝ))
  change fairBernoulliTreeMeasure[fun ω ↦ ((prefixList (n + 1) ω).count (1 : Fin 2) : ℝ) |
      wordPrefixFiltration (Fin 2) n] =ᵐ[fairBernoulliTreeMeasure] _ at hcond
  filter_upwards [hcond] with ω hω
  rw [hω, Fin.sum_univ_two]
  simp only [fairBernoulliTransition, List.count_append, List.count_cons, List.count_nil,
    beq_iff_eq, zero_add]
  have h0 : (0 : Fin 2) ≠ 1 := by decide
  simp only [h0, ↓reduceIte, Nat.cast_add, add_zero, Nat.cast_one]
  ring

/-- Path-dependent binary tree transition weights with `p [] 0 = 1/3`, `p [0] 0 = 1/4`, and
`p [1] 0 = 3/4`. -/
noncomputable def nonIIDTreeTransition (w : List (Fin 2)) (a : Fin 2) : ℝ :=
  match w, a with
  | [], 0 => 1 / 3
  | [], 1 => 2 / 3
  | [0], 0 => 1 / 4
  | [0], 1 => 3 / 4
  | [1], 0 => 3 / 4
  | [1], 1 => 1 / 4
  | _, _ => 1 / 2

/-- `nonIIDTreeTransition` is nonnegative. -/
theorem nonIIDTreeTransition_nonneg (w : List (Fin 2)) (a : Fin 2) :
    0 ≤ nonIIDTreeTransition w a := by
  rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · fin_cases a <;> norm_num [nonIIDTreeTransition]
  · fin_cases x <;> fin_cases a <;> norm_num [nonIIDTreeTransition]
  · norm_num [nonIIDTreeTransition]

/-- `nonIIDTreeTransition` sums to `1` at every prefix word. -/
theorem nonIIDTreeTransition_sum (w : List (Fin 2)) :
    ∑ a : Fin 2, nonIIDTreeTransition w a = 1 := by
  rw [Fin.sum_univ_two]
  rcases w with _ | ⟨x, _ | ⟨y, ys⟩⟩
  · norm_num [nonIIDTreeTransition]
  · fin_cases x <;> norm_num [nonIIDTreeTransition]
  · norm_num [nonIIDTreeTransition]

/-- Path-dependent (non-i.i.d.) binary tree path measure on `ℕ → Fin 2`. -/
noncomputable def nonIIDTreeMeasure : Measure (ℕ → Fin 2) :=
  treePathMeasure nonIIDTreeTransition nonIIDTreeTransition_nonneg nonIIDTreeTransition_sum

/-- `nonIIDTreeMeasure` is a probability measure. -/
instance instIsProbabilityMeasure_nonIIDTreeMeasure :
    IsProbabilityMeasure nonIIDTreeMeasure := by
  rw [nonIIDTreeMeasure]
  infer_instance

/-- Probability of `[0]` under `nonIIDTreeMeasure` is `1 / 3`. -/
theorem nonIIDTreeMeasure_wordCylinder_zero :
    nonIIDTreeMeasure.real (wordCylinder [(0 : Fin 2)]) = 1 / 3 := by
  rw [nonIIDTreeMeasure, treePathMeasure_real_wordCylinder]
  norm_num [wordWeight_singleton, nonIIDTreeTransition]

/-- Probability of `[0, 0]` under `nonIIDTreeMeasure` is `1 / 12`. -/
theorem nonIIDTreeMeasure_wordCylinder_zero_zero :
    nonIIDTreeMeasure.real (wordCylinder [(0 : Fin 2), 0]) = 1 / 12 := by
  rw [nonIIDTreeMeasure, treePathMeasure_real_wordCylinder]
  have h : ([(0 : Fin 2), 0] : List (Fin 2)) = [0] ++ [0] := rfl
  rw [h, wordWeight_append_singleton, wordWeight_singleton]
  norm_num [nonIIDTreeTransition]

/-- Marginal probability `{ω | ω 1 = 0}` under `nonIIDTreeMeasure` is `7 / 12`. -/
theorem nonIIDTreeMeasure_eval_one_zero :
    nonIIDTreeMeasure.real {ω : ℕ → Fin 2 | ω 1 = 0} = 7 / 12 := by
  have heq : ({ω : ℕ → Fin 2 | ω 1 = 0} : Set (ℕ → Fin 2)) =
      wordCylinder [(0 : Fin 2), 0] ∪ wordCylinder [(1 : Fin 2), 0] := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, mem_wordCylinder_iff_forall]
    constructor
    · intro h1
      have h0 : ω 0 = 0 ∨ ω 0 = 1 := by omega
      rcases h0 with h0 | h0
      · left
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k <;> simp [h0, h1]
      · right
        intro k hk
        simp only [List.length_cons, List.length_nil] at hk
        interval_cases k <;> simp [h0, h1]
    · rintro (h | h)
      · have h' := h 1 (by decide)
        simpa using h'
      · have h' := h 1 (by decide)
        simpa using h'
  have hdisj : Disjoint (wordCylinder [(0 : Fin 2), 0]) (wordCylinder [(1 : Fin 2), 0]) :=
    disjoint_wordCylinder_of_length_eq rfl (by decide)
  rw [heq, measureReal_union hdisj (measurableSet_wordCylinder _),
    nonIIDTreeMeasure_wordCylinder_zero_zero]
  have h10 : nonIIDTreeMeasure.real (wordCylinder [(1 : Fin 2), 0]) = 1 / 2 := by
    rw [nonIIDTreeMeasure, treePathMeasure_real_wordCylinder]
    have h : ([(1 : Fin 2), 0] : List (Fin 2)) = [1] ++ [0] := rfl
    rw [h, wordWeight_append_singleton, wordWeight_singleton]
    norm_num [nonIIDTreeTransition]
  rw [h10]
  norm_num

/-- Coordinates `0` and `1` are not independent under `nonIIDTreeMeasure`. -/
theorem not_indepFun_nonIIDTreeMeasure_zero_one :
    ¬ IndepFun (fun ω : ℕ → Fin 2 ↦ ω 0) (fun ω : ℕ → Fin 2 ↦ ω 1) nonIIDTreeMeasure := by
  intro hind
  have hmeas := congrArg ENNReal.toReal <|
    IndepFun.measure_inter_preimage_eq_mul hind {(0 : Fin 2)} {(0 : Fin 2)}
      (measurableSet_singleton (0 : Fin 2)) (measurableSet_singleton (0 : Fin 2))
  rw [ENNReal.toReal_mul] at hmeas
  change nonIIDTreeMeasure.real _ = nonIIDTreeMeasure.real _ * nonIIDTreeMeasure.real _ at hmeas
  have hpre0 : (fun ω : ℕ → Fin 2 ↦ ω 0) ⁻¹' {0} = wordCylinder [(0 : Fin 2)] := by
    ext ω
    simp
  have hpre1 : (fun ω : ℕ → Fin 2 ↦ ω 1) ⁻¹' {0} = {ω : ℕ → Fin 2 | ω 1 = 0} := by
    ext ω
    simp
  have hinter : wordCylinder [(0 : Fin 2)] ∩ {ω : ℕ → Fin 2 | ω 1 = 0} =
      wordCylinder [(0 : Fin 2), 0] := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_wordCylinder_iff_forall]
    constructor
    · rintro ⟨h0, h1⟩ k hk
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact h0 0 (by decide)
      · exact h1
    · intro h
      refine ⟨fun k hk ↦ ?_, h 1 (by decide)⟩
      simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      exact h 0 (by decide)
  rw [hpre0, hpre1, hinter, nonIIDTreeMeasure_wordCylinder_zero_zero,
    nonIIDTreeMeasure_wordCylinder_zero, nonIIDTreeMeasure_eval_one_zero] at hmeas
  norm_num at hmeas

/-- `nonIIDTreeMeasure` is strictly distinct from every infinite product probability measure on
`ℕ → Fin 2`. -/
theorem nonIIDTreeMeasure_ne_infinitePi (ν : ℕ → Measure (Fin 2))
    [∀ n, IsProbabilityMeasure (ν n)] :
    nonIIDTreeMeasure ≠ Measure.infinitePi ν := by
  intro heq
  apply not_indepFun_nonIIDTreeMeasure_zero_one
  rw [heq]
  exact (iIndepFun_infinitePi fun _ ↦ measurable_id).indepFun (show (0 : ℕ) ≠ 1 by decide)

end Witnesses

end ProbabilityTheory
