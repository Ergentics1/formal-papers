module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Order.Filter.Ultrafilter.Defs
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Tactic.Positivity

/-!
# Loeb Probability Spaces on Finite-Set Ultraproducts

This module constructs Loeb probability spaces on finite-set ultraproducts
`UltraTuple N U k` along a nonprincipal ultrafilter `U : Ultrafilter ℕ`, and establishes
countable saturation, exact internal a.e. equality, measure-preserving coordinate reindexing,
and diagonal nullity for non-injective tuples.
-/

@[expose] public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace TauCeti.UniformHypergraph.InducedRemoval

open TauCeti.UniformHypergraph

/-! ### Ultrafilter limits in `[0, 1]` -/

section UltraLim

/-- Standard part (ultrafilter limit in `[0, 1]`) of a real sequence along `U : Ultrafilter ℕ`. -/
noncomputable def ultraLim (U : Ultrafilter ℕ) (a : ℕ → ℝ) : ℝ :=
  limUnder (U : Filter ℕ) a

@[simp] lemma ultraLim_const (U : Ultrafilter ℕ) (c : ℝ) :
    ultraLim U (fun _ ↦ c) = c :=
  tendsto_const_nhds.limUnder_eq

lemma tendsto_ultraLim {U : Ultrafilter ℕ} {a : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (hM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M) :
    Tendsto a (U : Filter ℕ) (𝓝 (ultraLim U a)) := by
  have hmem : Set.Icc (0 : ℝ) M ∈ U.map a := by
    rw [Ultrafilter.mem_map]
    exact (h0.and hM).mono fun n ⟨hn0, hnM⟩ ↦ ⟨hn0, hnM⟩
  obtain ⟨x, _, hx⟩ :=
    isCompact_Icc.ultrafilter_le_nhds (U.map a) (Filter.le_principal_iff.mpr hmem)
  have htx : Tendsto a (U : Filter ℕ) (𝓝 x) := hx
  rwa [← htx.limUnder_eq] at htx

lemma ultraLim_nonneg {U : Ultrafilter ℕ} {a : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (hM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M) :
    0 ≤ ultraLim U a :=
  ge_of_tendsto (tendsto_ultraLim h0 hM) h0

lemma ultraLim_le {U : Ultrafilter ℕ} {a : ℕ → ℝ} {M : ℝ}
    (h0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (hM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M) :
    ultraLim U a ≤ M :=
  le_of_tendsto (tendsto_ultraLim h0 hM) hM

lemma ultraLim_congr {U : Ultrafilter ℕ} {a b : ℕ → ℝ}
    (h : a =ᶠ[(U : Filter ℕ)] b) : ultraLim U a = ultraLim U b := by
  unfold ultraLim
  rw [limUnder, limUnder, Filter.map_congr h]

lemma ultraLim_add {U : Ultrafilter ℕ} {a b : ℕ → ℝ} {M : ℝ}
    (ha0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (haM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M)
    (hb0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ b n) (hbM : ∀ᶠ n in (U : Filter ℕ), b n ≤ M) :
    ultraLim U (fun n ↦ a n + b n) = ultraLim U a + ultraLim U b :=
  ((tendsto_ultraLim ha0 haM).add (tendsto_ultraLim hb0 hbM)).limUnder_eq

lemma ultraLim_le_ultraLim {U : Ultrafilter ℕ} {a b : ℕ → ℝ} {M : ℝ}
    (ha0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ a n) (haM : ∀ᶠ n in (U : Filter ℕ), a n ≤ M)
    (hb0 : ∀ᶠ n in (U : Filter ℕ), 0 ≤ b n) (hbM : ∀ᶠ n in (U : Filter ℕ), b n ≤ M)
    (hle : ∀ᶠ n in (U : Filter ℕ), a n ≤ b n) :
    ultraLim U a ≤ ultraLim U b :=
  le_of_tendsto_of_tendsto (tendsto_ultraLim ha0 haM) (tendsto_ultraLim hb0 hbM) hle

lemma ultraLim_eq_of_tendsto {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    {a : ℕ → ℝ} {L : ℝ} (ha : Tendsto a atTop (𝓝 L)) :
    ultraLim U a = L :=
  (ha.mono_left hU).limUnder_eq

end UltraLim

/-! ### Ultraproduct vertices and tuples -/

section UltraTuple

/-- Setoid of sequences `(n : ℕ) → Fin (N n)` identified along `U : Ultrafilter ℕ`. -/
def ultraSetoid (N : ℕ → ℕ) (U : Ultrafilter ℕ) : Setoid (∀ n : ℕ, Fin (N n)) where
  r f g := ∀ᶠ n in (U : Filter ℕ), f n = g n
  iseqv :=
    ⟨fun _ ↦ Eventually.of_forall fun _ ↦ rfl,
     fun h ↦ h.mono fun _ hn ↦ hn.symm,
     fun h₁ h₂ ↦ (h₁.and h₂).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2⟩

/-- Ultraproduct vertex type `∏_U Fin (N n)`. -/
def UltraVertex (N : ℕ → ℕ) (U : Ultrafilter ℕ) : Type :=
  Quotient (ultraSetoid N U)

/-- Quotient projection into `UltraVertex N U`. -/
def mkUltraVertex {N : ℕ → ℕ} {U : Ultrafilter ℕ} (f : ∀ n : ℕ, Fin (N n)) : UltraVertex N U :=
  Quotient.mk (ultraSetoid N U) f

@[simp] lemma mkUltraVertex_eq_iff {N : ℕ → ℕ} {U : Ultrafilter ℕ}
    {f g : ∀ n : ℕ, Fin (N n)} :
    mkUltraVertex (U := U) f = mkUltraVertex (U := U) g ↔
      ∀ᶠ n in (U : Filter ℕ), f n = g n :=
  Quotient.eq (r := ultraSetoid N U)

/-- Choice of representative sequence for an ultraproduct vertex. -/
noncomputable def repVertex {N : ℕ → ℕ} {U : Ultrafilter ℕ} (v : UltraVertex N U) :
    ∀ n : ℕ, Fin (N n) :=
  Quotient.out v

@[simp] lemma mkUltraVertex_repVertex {N : ℕ → ℕ} {U : Ultrafilter ℕ} (v : UltraVertex N U) :
    mkUltraVertex (U := U) (repVertex v) = v :=
  Quotient.out_eq v

/-- `k`-tuples of ultraproduct vertices, carrying the Loeb `σ`-algebra. -/
def UltraTuple (N : ℕ → ℕ) (U : Ultrafilter ℕ) (k : ℕ) : Type :=
  Fin k → UltraVertex N U

/-- The coordinate map `Fin k → UltraVertex N U` of an `UltraTuple N U k`. -/
def UltraTuple.coords {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (x : UltraTuple N U k) : Fin k → UltraVertex N U := x

@[ext] lemma UltraTuple.ext {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    {x y : UltraTuple N U k} (h : ∀ i, x.coords i = y.coords i) : x = y :=
  funext h

/-- Construct an `UltraTuple N U k` from a sequence of `k`-tuples in `Fin (N n)`. -/
def mkUltraTuple {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (f : ∀ n : ℕ, Fin k → Fin (N n)) : UltraTuple N U k :=
  fun i ↦ mkUltraVertex (U := U) (fun n ↦ f n i)

/-- Representative sequence of `k`-tuples for `x : UltraTuple N U k`. -/
noncomputable def repTuple {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (x : UltraTuple N U k) (n : ℕ) : Fin k → Fin (N n) :=
  fun i ↦ repVertex (x.coords i) n

@[simp] lemma repTuple_apply {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (x : UltraTuple N U k) (n : ℕ) (i : Fin k) :
    repTuple x n i = repVertex (x.coords i) n := rfl

@[simp] lemma mkUltraTuple_coords {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (f : ∀ n : ℕ, Fin k → Fin (N n)) (i : Fin k) :
    (mkUltraTuple (U := U) f).coords i = mkUltraVertex (U := U) (fun n ↦ f n i) := rfl

@[simp] lemma mkUltraTuple_repTuple {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (x : UltraTuple N U k) :
    mkUltraTuple (U := U) (repTuple x) = x := by
  ext i; exact mkUltraVertex_repVertex (x.coords i)

lemma repTuple_mkUltraTuple {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    (f : ∀ n : ℕ, Fin k → Fin (N n)) :
    ∀ᶠ n in (U : Filter ℕ), repTuple (mkUltraTuple (U := U) f) n = f n := by
  have hi : ∀ i : Fin k, ∀ᶠ n in (U : Filter ℕ),
      repVertex (mkUltraVertex (U := U) (fun m ↦ f m i)) n = f n i := fun i ↦
    mkUltraVertex_eq_iff.mp (mkUltraVertex_repVertex _)
  exact (Filter.eventually_all.mpr hi).mono fun n hn ↦ funext hn

lemma mkUltraTuple_eq_iff {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}
    {f g : ∀ n : ℕ, Fin k → Fin (N n)} :
    mkUltraTuple (U := U) f = mkUltraTuple (U := U) g ↔
      ∀ᶠ n in (U : Filter ℕ), f n = g n := by
  constructor
  · intro h
    have hi : ∀ i : Fin k, ∀ᶠ n in (U : Filter ℕ), f n i = g n i := fun i ↦
      mkUltraVertex_eq_iff.mp (congrArg (fun t ↦ t.coords i) h)
    exact (Filter.eventually_all.mpr hi).mono fun n hn ↦ funext hn
  · intro h
    ext i
    exact mkUltraVertex_eq_iff.mpr (h.mono fun n hn ↦ congrFun hn i)

/-- Coordinate pullback of `UltraTuple N U k` along any index map `φ : Fin j → Fin k`. -/
def UltraTuple.reindex {N : ℕ → ℕ} {U : Ultrafilter ℕ} {j k : ℕ}
    (φ : Fin j → Fin k) (x : UltraTuple N U k) : UltraTuple N U j :=
  fun i ↦ x.coords (φ i)

@[simp] lemma UltraTuple.reindex_coords {N : ℕ → ℕ} {U : Ultrafilter ℕ} {j k : ℕ}
    (φ : Fin j → Fin k) (x : UltraTuple N U k) (i : Fin j) :
    (x.reindex φ).coords i = x.coords (φ i) := rfl

@[simp] lemma UltraTuple.reindex_mkUltraTuple {N : ℕ → ℕ} {U : Ultrafilter ℕ} {j k : ℕ}
    (φ : Fin j → Fin k) (f : ∀ n : ℕ, Fin k → Fin (N n)) :
    (mkUltraTuple (U := U) f).reindex φ = mkUltraTuple (U := U) (fun n i ↦ f n (φ i)) := rfl

@[simp] lemma UltraTuple.reindex_comp {N : ℕ → ℕ} {U : Ultrafilter ℕ} {i j k : ℕ}
    (ψ : Fin i → Fin j) (φ : Fin j → Fin k) (x : UltraTuple N U k) :
    (x.reindex φ).reindex ψ = x.reindex (φ ∘ ψ) := rfl

end UltraTuple

/-! ### Internal sets, countable saturation, and Loeb measure -/

section LoebConstruction

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}

/-- The internal subset of `UltraTuple N U k` defined by a sequence of finite subsets
`A n : Finset (Fin k → Fin (N n))`. -/
def internalSet (U : Ultrafilter ℕ) (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    Set (UltraTuple N U k) :=
  {x | ∀ᶠ n in (U : Filter ℕ), repTuple x n ∈ A n}

@[simp] lemma mem_internalSet_iff {A : ∀ n : ℕ, Finset (Fin k → Fin (N n))}
    {x : UltraTuple N U k} :
    x ∈ internalSet U A ↔ ∀ᶠ n in (U : Filter ℕ), repTuple x n ∈ A n := Iff.rfl

lemma mkUltraTuple_mem_internalSet_iff {A : ∀ n : ℕ, Finset (Fin k → Fin (N n))}
    {f : ∀ n : ℕ, Fin k → Fin (N n)} :
    mkUltraTuple (U := U) f ∈ internalSet U A ↔ ∀ᶠ n in (U : Filter ℕ), f n ∈ A n := by
  have hrep := repTuple_mkUltraTuple (U := U) f
  constructor
  · intro hx; exact (hx.and hrep).mono fun n ⟨h1, h2⟩ ↦ h2 ▸ h1
  · intro hx; exact (hx.and hrep).mono fun n ⟨h1, h2⟩ ↦ h2.symm ▸ h1

/-- A set `S : Set (UltraTuple N U k)` is internal if it is `internalSet U A` for some `A`. -/
def IsInternal (N : ℕ → ℕ) (U : Ultrafilter ℕ) (k : ℕ) (S : Set (UltraTuple N U k)) : Prop :=
  ∃ A : ∀ n : ℕ, Finset (Fin k → Fin (N n)), S = internalSet U A

@[simp] lemma isInternal_internalSet (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    IsInternal N U k (internalSet U A) := ⟨A, rfl⟩

lemma internalSet_empty : internalSet (N := N) (k := k) U (fun _ ↦ ∅) = ∅ := by
  ext x
  simp only [mem_internalSet_iff, Finset.notMem_empty, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ U.neBot.ne (Filter.empty_mem_iff_bot.mp h)

lemma internalSet_univ : internalSet (N := N) (k := k) U (fun _ ↦ Finset.univ) = Set.univ := by
  ext x; simp [internalSet]

lemma internalSet_inter (A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalSet U A ∩ internalSet U B = internalSet U (fun n ↦ A n ∩ B n) := by
  ext x; simp [internalSet, Filter.eventually_and]

lemma internalSet_union (A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalSet U A ∪ internalSet U B = internalSet U (fun n ↦ A n ∪ B n) := by
  ext x
  simp only [Set.mem_union, mem_internalSet_iff, Finset.mem_union]
  exact (Ultrafilter.eventually_or (f := U)).symm

lemma internalSet_compl (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    (internalSet U A)ᶜ = internalSet U (fun n ↦ (A n)ᶜ) := by
  ext x
  simp only [Set.mem_compl_iff, mem_internalSet_iff, Finset.mem_compl]
  exact Ultrafilter.eventually_not.symm

lemma internalSet_sdiff (A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalSet U A \ internalSet U B = internalSet U (fun n ↦ A n \ B n) := by
  rw [Set.sdiff_eq, internalSet_compl, internalSet_inter]
  congr 1; funext n; ext t; simp

lemma internalSet_subset_iff (hN : ∀ n, 0 < N n)
    {A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))} :
    internalSet U A ⊆ internalSet U B ↔ ∀ᶠ n in (U : Filter ℕ), A n ⊆ B n := by
  constructor
  · intro hsub
    by_contra hnot
    rw [← Ultrafilter.eventually_not] at hnot
    have hex : ∀ n, ∃ t : Fin k → Fin (N n), (¬ A n ⊆ B n → t ∈ A n ∧ t ∉ B n) := fun n ↦ by
      by_cases h : A n ⊆ B n
      · exact ⟨fun _ ↦ ⟨0, hN n⟩, fun hn ↦ (hn h).elim⟩
      · obtain ⟨t, htA, htB⟩ := Finset.not_subset.mp h
        exact ⟨t, fun _ ↦ ⟨htA, htB⟩⟩
    choose f hf using hex
    have hfA : mkUltraTuple (U := U) f ∈ internalSet U A :=
      mkUltraTuple_mem_internalSet_iff.mpr (hnot.mono fun n hn ↦ (hf n hn).1)
    have hfB : mkUltraTuple (U := U) f ∈ internalSet U B := hsub hfA
    have hfB' := mkUltraTuple_mem_internalSet_iff.mp hfB
    have hcontra : ∀ᶠ n in (U : Filter ℕ), False :=
      (hnot.and hfB').mono fun n ⟨hn, hB⟩ ↦ (hf n hn).2 hB
    exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hcontra)
  · intro hsub x hx
    exact (hx.and hsub).mono fun n ⟨hxA, hAB⟩ ↦ hAB hxA

lemma internalSet_eq_iff (hN : ∀ n, 0 < N n)
    {A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))} :
    internalSet U A = internalSet U B ↔ ∀ᶠ n in (U : Filter ℕ), A n = B n := by
  rw [Set.Subset.antisymm_iff, internalSet_subset_iff hN, internalSet_subset_iff hN,
    ← Filter.eventually_and]
  exact Filter.eventually_congr (Eventually.of_forall fun n ↦ Finset.Subset.antisymm_iff.symm)

lemma internalSet_eq_empty_iff (hN : ∀ n, 0 < N n)
    {A : ∀ n : ℕ, Finset (Fin k → Fin (N n))} :
    internalSet U A = ∅ ↔ ∀ᶠ n in (U : Filter ℕ), A n = ∅ := by
  rw [← internalSet_empty (N := N) (k := k) (U := U), internalSet_eq_iff hN]

/-- The family of internal sets forms a ring of sets. -/
lemma isSetRing_isInternal (N : ℕ → ℕ) (U : Ultrafilter ℕ) (k : ℕ) :
    IsSetRing {S : Set (UltraTuple N U k) | IsInternal N U k S} where
  empty_mem := ⟨fun _ ↦ ∅, internalSet_empty.symm⟩
  union_mem := fun _ _ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨fun n ↦ A n ∪ B n, by rw [hA, hB, internalSet_union]⟩
  sdiff_mem := fun _ _ ⟨A, hA⟩ ⟨B, hB⟩ ↦ ⟨fun n ↦ A n \ B n, by rw [hA, hB, internalSet_sdiff]⟩

lemma isSetSemiring_isInternal (N : ℕ → ℕ) (U : Ultrafilter ℕ) (k : ℕ) :
    IsSetSemiring {S : Set (UltraTuple N U k) | IsInternal N U k S} :=
  (isSetRing_isInternal N U k).isSetSemiring

/-- **Countable saturation** for sequences of internal sets along a nonprincipal
ultrafilter `U ≤ atTop`: if `⋂ m, internalSet U (A m) = ∅`, then some finite prefix
intersection is already empty. -/
theorem exists_iInter_internalSet_eq_empty (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {A : ℕ → ∀ n : ℕ, Finset (Fin k → Fin (N n))}
    (hempty : (⋂ m : ℕ, internalSet U (A m)) = ∅) :
    ∃ M : ℕ, (⋂ m < M, internalSet U (A m)) = ∅ := by
  by_contra hne
  push Not at hne
  let Q : ℕ → ∀ n : ℕ, Finset (Fin k → Fin (N n)) :=
    fun m n ↦ Finset.univ.filter fun t ↦ ∀ i < m, t ∈ A i n
  have hQ_nonempty : ∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), (Q m n).Nonempty := by
    intro m
    obtain ⟨x, hx⟩ := hne m
    have hxi : ∀ i : Fin m, ∀ᶠ n in (U : Filter ℕ), repTuple x n ∈ A i.1 n := fun i ↦ by
      have hmem : x ∈ internalSet U (A i.1) := (Set.mem_iInter₂.mp hx) i.1 i.2
      exact hmem
    exact (Filter.eventually_all.mpr hxi).mono fun n hn ↦
      ⟨repTuple x n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ hn ⟨i, hi⟩⟩⟩
  let maxM (n : ℕ) : ℕ :=
    ((Finset.range (n + 1)).filter fun m ↦ (Q m n).Nonempty).sup id
  have hmaxM_mem : ∀ n, (Q (maxM n) n).Nonempty := by
    intro n
    have h0 : 0 ∈ (Finset.range (n + 1)).filter fun m ↦ (Q m n).Nonempty := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), ?_⟩
      exact ⟨fun _ ↦ ⟨0, hN n⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi ↦ by omega⟩⟩
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
    rw [show maxM n = m₀ from hsup]
    exact (Finset.mem_filter.mp hm₀).2
  choose f hf using hmaxM_mem
  have hx_mem : mkUltraTuple (U := U) f ∈ ⋂ m : ℕ, internalSet U (A m) := by
    rw [Set.mem_iInter]
    intro m
    rw [mkUltraTuple_mem_internalSet_iff]
    have hge : ∀ᶠ n in (U : Filter ℕ), m + 1 ≤ n := hU (Filter.Ici_mem_atTop (m + 1))
    exact (hge.and (hQ_nonempty (m + 1))).mono fun n ⟨hnge, hQn⟩ ↦ by
      have hm1_le : m + 1 ≤ maxM n :=
        Finset.le_sup (f := id)
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hQn⟩)
      exact (Finset.mem_filter.mp (hf n)).2 m (by omega)
  rw [hempty] at hx_mem
  exact hx_mem

/-- Real-valued stage-`n` normalized density of `A n ⊆ (Fin k → Fin (N n))`. -/
noncomputable def internalDensity (N : ℕ → ℕ) (U : Ultrafilter ℕ) {k : ℕ}
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) : ℝ :=
  ultraLim U (fun n ↦ (#(A n) : ℝ) / (N n : ℝ) ^ k)

lemma internalDensity_def (N : ℕ → ℕ) (U : Ultrafilter ℕ) {k : ℕ}
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalDensity N U A = ultraLim U (fun n ↦ (#(A n) : ℝ) / (N n : ℝ) ^ k) := rfl

private lemma internalDensity_stage_nonneg (N : ℕ → ℕ) {k : ℕ}
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) (n : ℕ) :
    0 ≤ (#(A n) : ℝ) / (N n : ℝ) ^ k := by positivity

lemma internalDensity_stage_le_one (hN : ∀ n, 0 < N n) {k : ℕ}
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) (n : ℕ) :
    (#(A n) : ℝ) / (N n : ℝ) ^ k ≤ 1 := by
  have hpos : (0 : ℝ) < (N n : ℝ) ^ k := pow_pos (by exact_mod_cast hN n) k
  rw [div_le_one hpos]
  have hle : #(A n) ≤ (N n) ^ k := by
    calc #(A n) ≤ #(Finset.univ : Finset (Fin k → Fin (N n))) := Finset.card_le_univ _
      _ = (N n) ^ k := by simp
  exact_mod_cast hle

lemma internalDensity_nonneg (hN : ∀ n, 0 < N n)
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    0 ≤ internalDensity N U A :=
  ultraLim_nonneg (Eventually.of_forall (internalDensity_stage_nonneg N A))
    (Eventually.of_forall (internalDensity_stage_le_one hN A))

lemma internalDensity_le_one (hN : ∀ n, 0 < N n)
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalDensity N U A ≤ 1 :=
  ultraLim_le (Eventually.of_forall (internalDensity_stage_nonneg N A))
    (Eventually.of_forall (internalDensity_stage_le_one hN A))

lemma internalDensity_congr (hN : ∀ n, 0 < N n)
    {A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))}
    (h : internalSet U A = internalSet U B) :
    internalDensity N U A = internalDensity N U B := by
  have hev := (internalSet_eq_iff hN).mp h
  exact ultraLim_congr (hev.mono fun n hn ↦ by dsimp only; rw [hn])

lemma internalDensity_union_disjoint (hN : ∀ n, 0 < N n)
    {A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))}
    (hd : Disjoint (internalSet U A) (internalSet U B)) :
    internalDensity N U (fun n ↦ A n ∪ B n) = internalDensity N U A + internalDensity N U B := by
  have hdisj : ∀ᶠ n in (U : Filter ℕ), Disjoint (A n) (B n) := by
    have h0 : internalSet U (fun n ↦ A n ∩ B n) = ∅ := by
      rw [← internalSet_inter, Set.disjoint_iff_inter_eq_empty.mp hd]
    exact ((internalSet_eq_empty_iff hN).mp h0).mono fun n hn ↦
      Finset.disjoint_iff_inter_eq_empty.mpr hn
  have hadd : (fun n ↦ (#(A n ∪ B n) : ℝ) / (N n : ℝ) ^ k) =ᶠ[(U : Filter ℕ)]
      (fun n ↦ (#(A n) : ℝ) / (N n : ℝ) ^ k + (#(B n) : ℝ) / (N n : ℝ) ^ k) :=
    hdisj.mono fun n hn ↦ by
      dsimp only
      rw [Finset.card_union_of_disjoint hn, Nat.cast_add, add_div]
  rw [internalDensity, ultraLim_congr hadd]
  exact ultraLim_add (Eventually.of_forall (internalDensity_stage_nonneg N A))
    (Eventually.of_forall (internalDensity_stage_le_one hN A))
    (Eventually.of_forall (internalDensity_stage_nonneg N B))
    (Eventually.of_forall (internalDensity_stage_le_one hN B))

/-- The finitely additive content on internal subsets of `UltraTuple N U k`. -/
noncomputable def internalAddContent (hN : ∀ n, 0 < N n) (U : Ultrafilter ℕ) (k : ℕ) :
    AddContent ℝ≥0∞ {S : Set (UltraTuple N U k) | IsInternal N U k S} := by
  classical
  refine (isSetRing_isInternal N U k).addContent_of_union
    (fun S ↦ if h : IsInternal N U k S then ENNReal.ofReal (internalDensity N U h.choose) else 0)
    ?_ ?_
  · have hemp : IsInternal N U k ∅ := ⟨fun _ ↦ ∅, internalSet_empty.symm⟩
    simp only [hemp, ↓reduceDIte]
    have hEq : internalDensity N U hemp.choose = internalDensity N U (fun _ ↦ ∅) :=
      internalDensity_congr hN (hemp.choose_spec.symm.trans internalSet_empty.symm)
    rw [hEq, internalDensity]
    simp [zero_div]
  · intro s t hs ht hdisj
    have hs' : IsInternal N U k s := hs
    have ht' : IsInternal N U k t := ht
    have hst : IsInternal N U k (s ∪ t) := (isSetRing_isInternal N U k).union_mem hs ht
    simp only [hst, hs', ht', ↓reduceDIte]
    have hEq : internalDensity N U hst.choose =
        internalDensity N U (fun n ↦ hs.choose n ∪ ht.choose n) := by
      refine internalDensity_congr hN ?_
      rw [← internalSet_union, ← hs.choose_spec, ← ht.choose_spec, ← hst.choose_spec]
    rw [hEq, internalDensity_union_disjoint hN (by rwa [← hs.choose_spec, ← ht.choose_spec]),
      ENNReal.ofReal_add (internalDensity_nonneg hN _) (internalDensity_nonneg hN _)]

lemma internalAddContent_apply (hN : ∀ n, 0 < N n)
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    internalAddContent hN U k (internalSet U A) = ENNReal.ofReal (internalDensity N U A) := by
  classical
  have hmem : IsInternal N U k (internalSet U A) := ⟨A, rfl⟩
  change (if h : IsInternal N U k (internalSet U A) then
    ENNReal.ofReal (internalDensity N U h.choose) else 0) = _
  simp only [hmem, ↓reduceDIte]
  congr 1
  exact internalDensity_congr hN hmem.choose_spec.symm

lemma internalAddContent_isSigmaSubadditive (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) :
    (internalAddContent hN U k).IsSigmaSubadditive := by
  intro f hf hfU
  have hf' : ∀ m, IsInternal N U k (f m) := hf
  choose A hA using hf'
  have ⟨B, hB⟩ := hfU
  have hempty : (⋂ m : ℕ, internalSet U (fun n ↦ B n \ A m n)) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    by_cases hxB : x ∈ internalSet U B
    · have hxU : x ∈ ⋃ m, f m := hB ▸ hxB
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp hxU
      refine ⟨m, ?_⟩
      rw [← internalSet_sdiff]
      exact fun h ↦ h.2 (hA m ▸ hxm)
    · refine ⟨0, ?_⟩
      rw [← internalSet_sdiff]
      exact fun h ↦ hxB h.1
  obtain ⟨M, hM⟩ := exists_iInter_internalSet_eq_empty hN hU hempty
  have hsub : (⋃ m, f m) ⊆ ⋃ m ∈ Finset.range M, f m := by
    intro x hx
    have hxB : x ∈ internalSet U B := hB ▸ hx
    by_contra hnot
    have hxI : x ∈ ⋂ m < M, internalSet U (fun n ↦ B n \ A m n) := by
      simp only [Set.mem_iInter]
      intro m hm
      rw [← internalSet_sdiff]
      refine ⟨hxB, fun hxm ↦ hnot ?_⟩
      exact Set.mem_biUnion (Finset.mem_range.mpr hm) (hA m ▸ hxm)
    rw [hM] at hxI
    exact hxI
  have hle_fin : internalAddContent hN U k (⋃ m, f m) ≤
      ∑ m ∈ Finset.range M, internalAddContent hN U k (f m) := by
    have hmem_fin : (⋃ m ∈ Finset.range M, f m) ∈
        {S : Set (UltraTuple N U k) | IsInternal N U k S} :=
      (isSetRing_isInternal N U k).biUnion_mem (Finset.range M) (fun m _ ↦ hf m)
    have h1 : internalAddContent hN U k (⋃ m, f m) ≤
        internalAddContent hN U k (⋃ m ∈ Finset.range M, f m) :=
      addContent_mono (isSetSemiring_isInternal N U k) hfU hmem_fin hsub
    have h2 : internalAddContent hN U k (⋃ m ∈ Finset.range M, f m) ≤
        ∑ m ∈ Finset.range M, internalAddContent hN U k (f m) :=
      addContent_biUnion_le (isSetRing_isInternal N U k) (fun m _ ↦ hf m)
    exact h1.trans h2
  exact hle_fin.trans (sum_le_tsum (Finset.range M))

/-- The Loeb outer measure on `UltraTuple N U k`. -/
noncomputable def loebOuterMeasure (hN : ∀ n, 0 < N n) (U : Ultrafilter ℕ) (k : ℕ) :
    OuterMeasure (UltraTuple N U k) :=
  inducedOuterMeasure (fun S _ ↦ internalAddContent hN U k S)
    (isSetSemiring_isInternal N U k).empty_mem addContent_empty

/-- The complete Loeb `σ`-algebra on `UltraTuple N U k`. -/
@[instance_reducible]
noncomputable def loebMeasurableSpace (hN : ∀ n, 0 < N n) (U : Ultrafilter ℕ) (k : ℕ) :
    MeasurableSpace (UltraTuple N U k) :=
  (loebOuterMeasure hN U k).caratheodory

/-- The complete Loeb probability measure on `(UltraTuple N U k, loebMeasurableSpace hN U k)`. -/
noncomputable def loebMeasure (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) (k : ℕ) :
    @Measure (UltraTuple N U k) (loebMeasurableSpace hN U k) :=
  (internalAddContent hN U k).measureCaratheodory
    (isSetSemiring_isInternal N U k) (internalAddContent_isSigmaSubadditive hN hU)

lemma measurableSet_internalSet (hN : ∀ n, 0 < N n)
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    MeasurableSet[loebMeasurableSpace hN U k] (internalSet U A) :=
  AddContent.isCaratheodory_inducedOuterMeasure_of_mem
    (isSetSemiring_isInternal N U k) (internalAddContent hN U k) ⟨A, rfl⟩

lemma loebMeasure_internalSet (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (A : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    loebMeasure hN hU k (internalSet U A) = ENNReal.ofReal (internalDensity N U A) := by
  have hmem : internalSet U A ∈ {S : Set (UltraTuple N U k) | IsInternal N U k S} := ⟨A, rfl⟩
  exact ((internalAddContent hN U k).measureCaratheodory_eq (isSetSemiring_isInternal N U k)
    (internalAddContent_isSigmaSubadditive hN hU) hmem).trans (internalAddContent_apply hN A)

lemma loebMeasure_univ (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) :
    loebMeasure hN hU k Set.univ = 1 := by
  rw [← internalSet_univ (N := N) (k := k) (U := U), loebMeasure_internalSet hN hU]
  have h1 : internalDensity N U (fun n ↦ (Finset.univ : Finset (Fin k → Fin (N n)))) = 1 := by
    rw [internalDensity]
    have hev : (fun n ↦ (#(Finset.univ : Finset (Fin k → Fin (N n))) : ℝ) / (N n : ℝ) ^ k) =
        fun _ ↦ 1 := by
      funext n
      have hpos : (0 : ℝ) < (N n : ℝ) ^ k := pow_pos (by exact_mod_cast hN n) k
      simp [hpos.ne']
    rw [hev, ultraLim_const]
  rw [h1, ENNReal.ofReal_one]

lemma isProbabilityMeasure_loebMeasure (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop) :
    @IsProbabilityMeasure (UltraTuple N U k) (loebMeasurableSpace hN U k) (loebMeasure hN hU k) :=
  ⟨loebMeasure_univ hN hU⟩

lemma loebMeasure_eq_outerMeasure (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (S : Set (UltraTuple N U k)) :
    loebMeasure hN hU k S = loebOuterMeasure hN U k S := rfl

lemma measurableSet_of_loebMeasure_eq_zero (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {S : Set (UltraTuple N U k)} (hS : loebMeasure hN hU k S = 0) :
    MeasurableSet[loebMeasurableSpace hN U k] S :=
  (loebOuterMeasure hN U k).isCaratheodory_of_measure_eq_zero hS

lemma loebMeasure_le_one (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (S : Set (UltraTuple N U k)) :
    loebMeasure hN hU k S ≤ 1 :=
  (measure_mono (Set.subset_univ S)).trans_eq (loebMeasure_univ hN hU)

lemma loebMeasure_ne_top (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (S : Set (UltraTuple N U k)) :
    loebMeasure hN hU k S ≠ ⊤ :=
  ((loebMeasure_le_one hN hU S).trans_lt ENNReal.one_lt_top).ne

end LoebConstruction

/-! ### Internal approximation and exact internal a.e. equality -/

section InternalApproximation

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ} {k : ℕ}

lemma exists_internal_cover (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (S : Set (UltraTuple N U k)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ A : ℕ → ∀ n : ℕ, Finset (Fin k → Fin (N n)),
      S ⊆ ⋃ m, internalSet U (A m) ∧
      ∑' m, loebMeasure hN hU k (internalSet U (A m)) ≤ loebMeasure hN hU k S + ε := by
  have hlt : loebMeasure hN hU k S < loebMeasure hN hU k S + ε :=
    ENNReal.lt_add_right (loebMeasure_ne_top hN hU S) hε
  have hlt_outer : loebOuterMeasure hN U k S < loebMeasure hN hU k S + ε := hlt
  rw [loebOuterMeasure, inducedOuterMeasure, OuterMeasure.ofFunction_apply] at hlt_outer
  simp only [iInf_lt_iff] at hlt_outer
  obtain ⟨f, hSf, hsum_lt⟩ := hlt_outer
  let mfun : ∀ T : Set (UltraTuple N U k),
      T ∈ {S : Set (UltraTuple N U k) | IsInternal N U k S} → ℝ≥0∞ :=
    fun T _ ↦ internalAddContent hN U k T
  by_cases hεtop : ε = ⊤
  · refine ⟨fun _ _ ↦ Finset.univ, ?_, ?_⟩
    · intro x _; exact Set.mem_iUnion.mpr ⟨0, by rw [internalSet_univ]; trivial⟩
    · rw [hεtop, add_top]; exact le_top
  · have hsum_ne_top : ∑' i, extend mfun (f i) ≠ ⊤ :=
      ne_of_lt (lt_trans hsum_lt
        (ENNReal.add_lt_top.mpr
          ⟨(loebMeasure_ne_top hN hU S).lt_top, lt_top_iff_ne_top.mpr hεtop⟩))
    have hf_int : ∀ m, IsInternal N U k (f m) := by
      intro m
      by_contra hnot
      have htop : extend mfun (f m) = ⊤ := by
        simp [extend, hnot]
      have hle : extend mfun (f m) ≤ ∑' i, extend mfun (f i) :=
        le_tsum (fun i ↦ extend mfun (f i)) m
      rw [htop, top_le_iff] at hle
      exact hsum_ne_top hle
    choose A hA using hf_int
    refine ⟨A, ?_, ?_⟩
    · intro x hx
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hSf hx)
      exact Set.mem_iUnion.mpr ⟨m, hA m ▸ hxm⟩
    · refine le_trans ?_ hsum_lt.le
      refine le_of_eq ?_
      refine tsum_congr fun m ↦ ?_
      have hm : f m ∈ {T : Set (UltraTuple N U k) | IsInternal N U k T} := ⟨A m, hA m⟩
      rw [extend_eq mfun hm]
      dsimp only [mfun]
      rw [hA m, loebMeasure_internalSet hN hU, internalAddContent_apply hN]

lemma exists_internal_approx_of_measurable (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {S : Set (UltraTuple N U k)} (hS : MeasurableSet[loebMeasurableSpace hN U k] S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ∀ n : ℕ, Finset (Fin k → Fin (N n)),
      loebMeasure hN hU k (symmDiff S (internalSet U A)) ≤ ENNReal.ofReal ε := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  let μ := loebMeasure hN hU k
  have hε2 : ENNReal.ofReal (ε / 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (half_pos hε)).ne'
  obtain ⟨A, hSA, hsum⟩ := exists_internal_cover hN hU S hε2
  have hsum_ne_top : (∑' m, μ (internalSet U (A m))) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ hsum
    exact ENNReal.add_ne_top.mpr ⟨loebMeasure_ne_top hN hU S, ENNReal.ofReal_ne_top⟩
  have h_tendsto : Tendsto (fun M ↦ ∑ m ∈ Finset.range M, μ (internalSet U (A m)))
      atTop (𝓝 (∑' m, μ (internalSet U (A m)))) :=
    ENNReal.tendsto_nat_tsum _
  have hlt : ∑' m, μ (internalSet U (A m)) - ENNReal.ofReal (ε / 2) <
      ∑' m, μ (internalSet U (A m)) ∨ ∑' m, μ (internalSet U (A m)) = 0 := by
    by_cases h0 : ∑' m, μ (internalSet U (A m)) = 0
    · exact Or.inr h0
    · exact Or.inl (ENNReal.sub_lt_self hsum_ne_top h0 hε2)
  have hexM : ∃ M : ℕ, ∑' m, μ (internalSet U (A m)) ≤
      (∑ m ∈ Finset.range M, μ (internalSet U (A m))) + ENNReal.ofReal (ε / 2) := by
    rcases hlt with hlt | h0
    · obtain ⟨M, hM⟩ := (h_tendsto.eventually (eventually_gt_nhds hlt)).exists
      refine ⟨M, ?_⟩
      exact tsub_le_iff_right.mp hM.le
    · exact ⟨0, by simp [h0]⟩
  obtain ⟨M, hM⟩ := hexM
  let B : ∀ n : ℕ, Finset (Fin k → Fin (N n)) := fun n ↦ (Finset.range M).biUnion (fun m ↦ A m n)
  have hB_eq : internalSet U B = ⋃ m ∈ Finset.range M, internalSet U (A m) := by
    ext x
    simp only [B, mem_internalSet_iff, Finset.mem_biUnion, Set.mem_iUnion]
    constructor
    · intro hx
      have hnot : ¬ ∀ m ∈ Finset.range M, ∀ᶠ n in (U : Filter ℕ), repTuple x n ∉ A m n := by
        intro hall
        have h1 : ∀ᶠ n in (U : Filter ℕ), ∀ m ∈ Finset.range M, repTuple x n ∉ A m n :=
          Filter.eventually_all_finset (Finset.range M) |>.mpr hall
        have hbad : ∀ᶠ n in (U : Filter ℕ), False :=
          (hx.and h1).mono fun n ⟨⟨m, hm, hmem⟩, hno⟩ ↦ hno m hm hmem
        exact U.neBot.ne (Filter.empty_mem_iff_bot.mp hbad)
      push Not at hnot
      obtain ⟨m, hm, hmem⟩ := hnot
      exact ⟨m, hm, hmem⟩
    · rintro ⟨m, hm, hx⟩
      exact hx.mono fun n hn ↦ ⟨m, hm, hn⟩
  have hB_sub : internalSet U B ⊆ ⋃ m, internalSet U (A m) := by
    rw [hB_eq]; exact Set.iUnion₂_subset fun m _ ↦ Set.subset_iUnion (fun i ↦ internalSet U (A i)) m
  have hBS : μ (internalSet U B \ S) ≤ ENNReal.ofReal (ε / 2) := by
    have h1 : μ (internalSet U B \ S) ≤ μ ((⋃ m, internalSet U (A m)) \ S) :=
      measure_mono (Set.sdiff_subset_sdiff_left hB_sub)
    have h2 : μ ((⋃ m, internalSet U (A m)) \ S) + μ S = μ (⋃ m, internalSet U (A m)) := by
      rw [← measure_union disjoint_sdiff_self_left hS, Set.sdiff_union_of_subset hSA]
    have h3 : μ (⋃ m, internalSet U (A m)) ≤ ∑' m, μ (internalSet U (A m)) :=
      measure_iUnion_le _
    have h4 : μ ((⋃ m, internalSet U (A m)) \ S) + μ S ≤ μ S + ENNReal.ofReal (ε / 2) :=
      h2.le.trans (h3.trans hsum)
    have h5 : μ ((⋃ m, internalSet U (A m)) \ S) ≤ ENNReal.ofReal (ε / 2) :=
      (ENNReal.add_le_add_iff_right (loebMeasure_ne_top hN hU S)).mp
        (h4.trans_eq (add_comm _ _))
    exact h1.trans h5
  have hSB : μ (S \ internalSet U B) ≤ ENNReal.ofReal (ε / 2) := by
    have hsub : S \ internalSet U B ⊆ ⋃ m, internalSet U (A (m + M)) := by
      intro x ⟨hxS, hxB⟩
      obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hSA hxS)
      have hmM : M ≤ m := by
        by_contra hltM
        apply hxB
        rw [hB_eq]
        exact Set.mem_biUnion (Finset.mem_range.mpr (Nat.lt_of_not_ge hltM)) hxm
      exact Set.mem_iUnion.mpr ⟨m - M, by rwa [Nat.sub_add_cancel hmM]⟩
    have h1 : μ (S \ internalSet U B) ≤ ∑' m, μ (internalSet U (A (m + M))) :=
      (measure_mono hsub).trans (measure_iUnion_le _)
    let g : ℕ → ℝ≥0∞ := fun m ↦ μ (internalSet U (A m))
    have hsplit : (∑ m ∈ Finset.range M, g m) + ∑' m, g (m + M) = ∑' m, g m :=
      ((CompleteLattice.summable (f := fun m ↦ g (m + M))).hasSum.sum_range_add).tsum_eq.symm
    have hfinM : (∑ m ∈ Finset.range M, g m) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun m _ ↦ loebMeasure_ne_top hN hU _
    have htail : ∑' m, g (m + M) ≤ ENNReal.ofReal (ε / 2) :=
      (ENNReal.add_le_add_iff_left hfinM).mp (hsplit.le.trans hM)
    exact h1.trans htail
  refine ⟨B, ?_⟩
  calc μ (symmDiff S (internalSet U B))
      = μ ((S \ internalSet U B) ∪ (internalSet U B \ S)) := rfl
    _ ≤ μ (S \ internalSet U B) + μ (internalSet U B \ S) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hSB hBS
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]

lemma internalSet_symmDiff (A B : ∀ n : ℕ, Finset (Fin k → Fin (N n))) :
    symmDiff (internalSet U A) (internalSet U B) =
      internalSet U (fun n ↦ symmDiff (A n) (B n)) := by
  rw [symmDiff_def, internalSet_sdiff, internalSet_sdiff, internalSet_union]
  rfl

private lemma finset_card_symmDiff_triangle {α : Type*} [DecidableEq α] (A B C : Finset α) :
    #(symmDiff A C) ≤ #(symmDiff A B) + #(symmDiff B C) := by
  have hsub : symmDiff A C ⊆ symmDiff A B ∪ symmDiff B C := by
    intro x hx
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
    by_cases hxB : x ∈ B <;> tauto
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

private lemma finset_card_symmDiff_telescope {α : Type*} [DecidableEq α]
    (a : ℕ → Finset α) : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      #(symmDiff (a m₁) (a m₂)) ≤ ∑ j ∈ Finset.Ico m₁ m₂, #(symmDiff (a j) (a (j + 1))) := by
  intro m₁ m₂ hle
  induction m₂, hle using Nat.le_induction with
  | base => simp
  | succ m₂ hm₂ ih =>
    rw [Finset.sum_Ico_succ_top hm₂]
    exact (finset_card_symmDiff_triangle (a m₁) (a m₂) (a (m₂ + 1))).trans
      (Nat.add_le_add_right ih _)

/-- Every Loeb-measurable subset of `UltraTuple N U k` is equal a.e. to an internal set. -/
theorem exists_internal_ae_eq (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {S : Set (UltraTuple N U k)} (hS : MeasurableSet[loebMeasurableSpace hN U k] S) :
    ∃ A : ∀ n : ℕ, Finset (Fin k → Fin (N n)),
      loebMeasure hN hU k (symmDiff S (internalSet U A)) = 0 := by
  classical
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  let μ := loebMeasure hN hU k
  have happrox : ∀ m : ℕ, ∃ a : ∀ n : ℕ, Finset (Fin k → Fin (N n)),
      μ (symmDiff S (internalSet U a)) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) := fun m ↦
    exists_internal_approx_of_measurable hN hU hS (by positivity)
  choose a ha using happrox
  have hstep : ∀ j : ℕ, ∀ᶠ n in (U : Filter ℕ),
      (#(symmDiff (a j n) (a (j + 1) n)) : ℝ) / (N n : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have htri : μ (symmDiff (internalSet U (a j)) (internalSet U (a (j + 1)))) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 2)) + ENNReal.ofReal ((1 / 2 : ℝ) ^ (j + 3)) := by
      have hsub : symmDiff (internalSet U (a j)) (internalSet U (a (j + 1))) ⊆
          symmDiff S (internalSet U (a j)) ∪ symmDiff S (internalSet U (a (j + 1))) := by
        intro x hx
        simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
        by_cases hxS : x ∈ S <;> tauto
      exact (measure_mono hsub).trans
        ((measure_union_le _ _).trans (add_le_add (ha j) (ha (j + 1))))
    have hdens_le : internalDensity N U (fun n ↦ symmDiff (a j n) (a (j + 1) n)) <
        (1 / 2 : ℝ) ^ j := by
      rw [internalSet_symmDiff, loebMeasure_internalSet hN hU,
        ← ENNReal.ofReal_add (by positivity) (by positivity)] at htri
      have hle : internalDensity N U (fun n ↦ symmDiff (a j n) (a (j + 1) n)) ≤
          (1 / 2 : ℝ) ^ (j + 2) + (1 / 2 : ℝ) ^ (j + 3) :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp htri
      have hlt : (1 / 2 : ℝ) ^ (j + 2) + (1 / 2 : ℝ) ^ (j + 3) < (1 / 2 : ℝ) ^ j := by
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ j := by positivity
        have hpow2 : (1 / 2 : ℝ) ^ (j + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
        have hpow3 : (1 / 2 : ℝ) ^ (j + 3) = (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ j := by ring
        linarith
      exact hle.trans_lt hlt
    have htend := tendsto_ultraLim (U := U)
      (a := fun n ↦ (#(symmDiff (a j n) (a (j + 1) n)) : ℝ) / (N n : ℝ) ^ k) (M := 1)
      (Eventually.of_forall (internalDensity_stage_nonneg N _))
      (Eventually.of_forall (internalDensity_stage_le_one hN _))
    exact (htend.eventually (eventually_lt_nhds hdens_le)).mono fun _ hn ↦ hn.le
  let good (n m : ℕ) : Prop :=
    ∀ j < m, (#(symmDiff (a j n) (a (j + 1) n)) : ℝ) / (N n : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j
  let mStar (n : ℕ) : ℕ := ((Finset.range (n + 1)).filter (good n)).sup id
  have hmStar_good : ∀ n, good n (mStar n) := by
    intro n
    have h0 : 0 ∈ (Finset.range (n + 1)).filter (good n) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ n), fun j hj ↦ ?_⟩
      omega
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup _ ⟨0, h0⟩ id
    rw [show mStar n = m₀ from hsup]
    exact (Finset.mem_filter.mp hm₀).2
  let Astar : ∀ n : ℕ, Finset (Fin k → Fin (N n)) := fun n ↦ a (mStar n) n
  have hm_le_mStar : ∀ m : ℕ, ∀ᶠ n in (U : Filter ℕ), m ≤ mStar n := by
    intro m
    have hge : ∀ᶠ n in (U : Filter ℕ), m ≤ n := hU (Filter.Ici_mem_atTop m)
    have hall : ∀ᶠ n in (U : Filter ℕ), good n m := by
      have hfin : ∀ j : Fin m, ∀ᶠ n in (U : Filter ℕ),
          (#(symmDiff (a j.1 n) (a (j.1 + 1) n)) : ℝ) / (N n : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ j.1 :=
        fun j ↦ hstep j.1
      exact (Filter.eventually_all.mpr hfin).mono fun n hn j hj ↦ hn ⟨j, hj⟩
    exact (hge.and hall).mono fun n ⟨hmn, hg⟩ ↦
      Finset.le_sup (f := id)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hmn), hg⟩)
  have hdist_m : ∀ m : ℕ, μ (symmDiff S (internalSet U Astar)) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ m) := by
    intro m
    have hstage : ∀ᶠ n in (U : Filter ℕ),
        (#(symmDiff (a m n) (Astar n)) : ℝ) / (N n : ℝ) ^ k ≤ 2 * (1 / 2 : ℝ) ^ m := by
      refine (hm_le_mStar m).mono fun n hle ↦ ?_
      have hcard := finset_card_symmDiff_telescope (fun j ↦ a j n) hle
      have hpos : (0 : ℝ) < (N n : ℝ) ^ k := pow_pos (by exact_mod_cast hN n) k
      have h1 : (#(symmDiff (a m n) (Astar n)) : ℝ) / (N n : ℝ) ^ k ≤
          ∑ j ∈ Finset.Ico m (mStar n),
            (#(symmDiff (a j n) (a (j + 1) n)) : ℝ) / (N n : ℝ) ^ k := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hpos.le
      have h2 : ∑ j ∈ Finset.Ico m (mStar n),
          (#(symmDiff (a j n) (a (j + 1) n)) : ℝ) / (N n : ℝ) ^ k ≤
          ∑ j ∈ Finset.Ico m (mStar n), (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j hj ↦ hmStar_good n j (Finset.mem_Ico.mp hj).2
      have h3 : ∑ j ∈ Finset.Ico m (mStar n), (1 / 2 : ℝ) ^ j ≤ 2 * (1 / 2 : ℝ) ^ m := by
        have hgeom : ∑ j ∈ Finset.range (mStar n - m), (1 / 2 : ℝ) ^ (m + j) ≤
            2 * (1 / 2 : ℝ) ^ m := by
          have hfac : ∑ j ∈ Finset.range (mStar n - m), (1 / 2 : ℝ) ^ (m + j) =
              (1 / 2 : ℝ) ^ m * ∑ j ∈ Finset.range (mStar n - m), (1 / 2 : ℝ) ^ j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]
          rw [hfac, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
          have hq : ((1 / 2 : ℝ) ^ (mStar n - m) - 1) / (1 / 2 - 1) =
              2 - 2 * (1 / 2 : ℝ) ^ (mStar n - m) := by ring
          rw [hq]
          have hposm : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
          have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (mStar n - m) := by positivity
          nlinarith
        have hsum_eq : ∑ j ∈ Finset.Ico m (mStar n), (1 / 2 : ℝ) ^ j =
            ∑ j ∈ Finset.range (mStar n - m), (1 / 2 : ℝ) ^ (m + j) := by
          rw [Finset.sum_Ico_eq_sum_range]
        rwa [hsum_eq]
      exact h1.trans (h2.trans h3)
    have hdens : internalDensity N U (fun n ↦ symmDiff (a m n) (Astar n)) ≤
        2 * (1 / 2 : ℝ) ^ m := by
      have htend := tendsto_ultraLim (U := U)
        (a := fun n ↦ (#(symmDiff (a m n) (Astar n)) : ℝ) / (N n : ℝ) ^ k) (M := 1)
        (Eventually.of_forall (internalDensity_stage_nonneg N _))
        (Eventually.of_forall (internalDensity_stage_le_one hN _))
      exact le_of_tendsto htend hstage
    have hsub : symmDiff S (internalSet U Astar) ⊆
        symmDiff S (internalSet U (a m)) ∪
          symmDiff (internalSet U (a m)) (internalSet U Astar) := by
      intro x hx
      simp only [Set.mem_symmDiff, Set.mem_union] at hx ⊢
      by_cases hxm : x ∈ internalSet U (a m) <;> tauto
    calc μ (symmDiff S (internalSet U Astar))
        ≤ μ (symmDiff S (internalSet U (a m))) +
            μ (symmDiff (internalSet U (a m)) (internalSet U Astar)) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2)) + ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := by
          refine add_le_add (ha m) ?_
          rw [internalSet_symmDiff, loebMeasure_internalSet hN hU]
          exact ENNReal.ofReal_le_ofReal hdens
      _ = ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ m) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ⟨Astar, le_antisymm ?_ zero_le⟩
  have htend0 : Tendsto (fun m : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ m))
      atTop (𝓝 0) := by
    have hr0 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2) + 2 * (1 / 2 : ℝ) ^ m) atTop (𝓝 0) := by
      have h1 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h2 : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
        h1.comp (tendsto_add_atTop_nat 2)
      simpa using h2.add (h1.const_mul 2)
    have hcomp := (ENNReal.continuous_ofReal.tendsto 0).comp hr0
    simpa [Function.comp_def, ENNReal.ofReal_zero] using hcomp
  exact ge_of_tendsto htend0 (Eventually.of_forall hdist_m)

end InternalApproximation

/-! ### Measure-preserving coordinate reindexing and diagonal nullity -/

section Reindexing

variable {N : ℕ → ℕ} {U : Ultrafilter ℕ}

lemma preimage_reindex_internalSet {j k : ℕ} (φ : Fin j → Fin k)
    (A : ∀ n : ℕ, Finset (Fin j → Fin (N n))) :
    (UltraTuple.reindex φ) ⁻¹' (internalSet U A) =
      internalSet U (fun n ↦ Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t ∘ φ ∈ A n) := by
  ext x
  simp only [Set.mem_preimage, mem_internalSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

private lemma card_filter_comp_eq {j k m : ℕ} {φ : Fin j → Fin k} (hφ : Function.Injective φ)
    (A : Finset (Fin j → Fin m)) :
    #(Finset.univ.filter fun t : Fin k → Fin m ↦ t ∘ φ ∈ A) = #A * m ^ (k - j) := by
  classical
  let S : Set (Fin k) := Set.range φ
  let e1 : Fin j ≃ S := Equiv.ofInjective φ hφ
  let e2 : S ⊕ {i : Fin k // i ∉ S} ≃ Fin k := Equiv.sumCompl (· ∈ S)
  let e : Fin j ⊕ {i : Fin k // i ∉ S} ≃ Fin k := (Equiv.sumCongr e1 (Equiv.refl _)).trans e2
  let eFun : (Fin k → Fin m) ≃ (Fin j → Fin m) × ({i : Fin k // i ∉ S} → Fin m) :=
    (Equiv.arrowCongr e (Equiv.refl _)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hcomp : ∀ t : Fin k → Fin m, (eFun t).1 = t ∘ φ := by
    intro t; funext i; rfl
  have hcard_eq : #(Finset.univ.filter fun t : Fin k → Fin m ↦ t ∘ φ ∈ A) =
      #(A ×ˢ (Finset.univ : Finset ({i : Fin k // i ∉ S} → Fin m))) := by
    refine Finset.card_bij (fun t _ ↦ eFun t) ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_filter] at ht
      rw [Finset.mem_product]
      exact ⟨by rw [hcomp]; exact ht.2, Finset.mem_univ _⟩
    · intro t₁ _ t₂ _ h; exact eFun.injective h
    · intro p hp
      rw [Finset.mem_product] at hp
      refine ⟨eFun.symm p, ?_, eFun.apply_symm_apply p⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hcomp, eFun.apply_symm_apply]
      exact hp.1
  rw [hcard_eq, Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  congr 2
  have hcardS : Fintype.card S = j :=
    (Fintype.card_congr e1).symm.trans (Fintype.card_fin j)
  have hsum : Fintype.card S + Fintype.card {i : Fin k // i ∉ S} = k := by
    rw [← Fintype.card_sum, Fintype.card_congr e2, Fintype.card_fin]
  omega

lemma internalDensity_preimage_reindex (hN : ∀ n, 0 < N n) {j k : ℕ}
    {φ : Fin j → Fin k} (hφ : Function.Injective φ)
    (A : ∀ n : ℕ, Finset (Fin j → Fin (N n))) :
    internalDensity N U (fun n ↦ Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t ∘ φ ∈ A n) =
      internalDensity N U A := by
  have hjk : j ≤ k := by
    have := Fintype.card_le_of_injective φ hφ
    simpa using this
  have heq : (fun n ↦ (#(Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t ∘ φ ∈ A n) : ℝ) /
      (N n : ℝ) ^ k) = (fun n ↦ (#(A n) : ℝ) / (N n : ℝ) ^ j) := by
    funext n
    rw [card_filter_comp_eq hφ (A n), Nat.cast_mul, Nat.cast_pow]
    have hpos : (0 : ℝ) < (N n : ℝ) ^ (k - j) := pow_pos (by exact_mod_cast hN n) (k - j)
    have hpow : (N n : ℝ) ^ k = (N n : ℝ) ^ j * (N n : ℝ) ^ (k - j) := by
      rw [← pow_add, Nat.add_sub_of_le hjk]
    rw [hpow, mul_div_mul_right _ _ hpos.ne']
  rw [internalDensity, internalDensity, heq]

lemma loebMeasure_preimage_reindex_le (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j k : ℕ} {φ : Fin j → Fin k} (hφ : Function.Injective φ)
    (S : Set (UltraTuple N U j)) :
    loebMeasure hN hU k ((UltraTuple.reindex φ) ⁻¹' S) ≤ loebMeasure hN hU j S := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨A, hSA, hsum⟩ := exists_internal_cover hN hU S (ENNReal.coe_ne_zero.mpr hε.ne')
  have hsub : (UltraTuple.reindex φ) ⁻¹' S ⊆
      ⋃ m, (UltraTuple.reindex φ) ⁻¹' (internalSet U (A m)) := by
    intro x hx
    obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hSA hx)
    exact Set.mem_iUnion.mpr ⟨m, hxm⟩
  calc loebMeasure hN hU k ((UltraTuple.reindex φ) ⁻¹' S)
      ≤ ∑' m, loebMeasure hN hU k ((UltraTuple.reindex φ) ⁻¹' (internalSet U (A m))) :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ = ∑' m, loebMeasure hN hU j (internalSet U (A m)) := by
        refine tsum_congr fun m ↦ ?_
        rw [preimage_reindex_internalSet, loebMeasure_internalSet hN hU,
          loebMeasure_internalSet hN hU, internalDensity_preimage_reindex hN hφ]
    _ ≤ loebMeasure hN hU j S + ↑ε := hsum

/-- Coordinate reindexing along any injective map `φ : Fin j → Fin k` is measure-preserving
between the complete Loeb probability spaces. -/
theorem measurePreserving_reindex (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    {j k : ℕ} {φ : Fin j → Fin k} (hφ : Function.Injective φ) :
    @MeasurePreserving (UltraTuple N U k) (UltraTuple N U j)
      (loebMeasurableSpace hN U k) (loebMeasurableSpace hN U j)
      (UltraTuple.reindex φ) (loebMeasure hN hU k) (loebMeasure hN hU j) := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  let _ : MeasurableSpace (UltraTuple N U j) := loebMeasurableSpace hN U j
  have hmeas : @Measurable (UltraTuple N U k) (UltraTuple N U j)
      (loebMeasurableSpace hN U k) (loebMeasurableSpace hN U j) (UltraTuple.reindex φ) := by
    intro S hS
    obtain ⟨A, hA⟩ := exists_internal_ae_eq hN hU hS
    have hnull : loebMeasure hN hU k (symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
        ((UltraTuple.reindex φ) ⁻¹' (internalSet U A))) = 0 := by
      have hsd : symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
          ((UltraTuple.reindex φ) ⁻¹' (internalSet U A)) =
          (UltraTuple.reindex φ) ⁻¹' (symmDiff S (internalSet U A)) := by
        ext x; simp [Set.mem_symmDiff]
      rw [hsd]
      exact le_antisymm ((loebMeasure_preimage_reindex_le hN hU hφ _).trans_eq hA) zero_le
    have hdiff_meas : MeasurableSet[loebMeasurableSpace hN U k]
        (symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
          ((UltraTuple.reindex φ) ⁻¹' (internalSet U A))) :=
      measurableSet_of_loebMeasure_eq_zero hN hU hnull
    have hA_meas : MeasurableSet[loebMeasurableSpace hN U k]
        ((UltraTuple.reindex φ) ⁻¹' (internalSet U A)) := by
      rw [preimage_reindex_internalSet]; exact measurableSet_internalSet hN _
    have hEq : (UltraTuple.reindex φ) ⁻¹' S =
        symmDiff ((UltraTuple.reindex φ) ⁻¹' (internalSet U A))
          (symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
            ((UltraTuple.reindex φ) ⁻¹' (internalSet U A))) := by
      ext x; simp only [Set.mem_symmDiff, Set.mem_preimage]; by_cases h1 : x.reindex φ ∈ S <;>
        by_cases h2 : x.reindex φ ∈ internalSet U A <;> simp [h1, h2]
    rw [hEq]
    exact (hA_meas.diff hdiff_meas).union (hdiff_meas.diff hA_meas)
  refine ⟨hmeas, ?_⟩
  ext S hS
  rw [Measure.map_apply hmeas hS]
  obtain ⟨A, hA⟩ := exists_internal_ae_eq hN hU hS
  have hEq1 : loebMeasure hN hU j S = loebMeasure hN hU j (internalSet U A) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hA,
      measure_mono_null Set.subset_union_right hA⟩)
  have hnull : loebMeasure hN hU k (symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
      ((UltraTuple.reindex φ) ⁻¹' (internalSet U A))) = 0 := by
    have hsd : symmDiff ((UltraTuple.reindex φ) ⁻¹' S)
        ((UltraTuple.reindex φ) ⁻¹' (internalSet U A)) =
        (UltraTuple.reindex φ) ⁻¹' (symmDiff S (internalSet U A)) := by
      ext x; simp [Set.mem_symmDiff]
    rw [hsd]
    exact le_antisymm ((loebMeasure_preimage_reindex_le hN hU hφ _).trans_eq hA) zero_le
  have hEq2 : loebMeasure hN hU k ((UltraTuple.reindex φ) ⁻¹' S) =
      loebMeasure hN hU k ((UltraTuple.reindex φ) ⁻¹' (internalSet U A)) :=
    measure_congr (ae_eq_set.mpr ⟨measure_mono_null Set.subset_union_left hnull,
      measure_mono_null Set.subset_union_right hnull⟩)
  rw [hEq1, hEq2, preimage_reindex_internalSet, loebMeasure_internalSet hN hU,
    loebMeasure_internalSet hN hU, internalDensity_preimage_reindex hN hφ]

/-- When `N n → ∞`, non-injective `k`-tuples form a Loeb null set. -/
theorem loebMeasure_not_injective_eq_zero (hN : ∀ n, 0 < N n) (hU : (U : Filter ℕ) ≤ atTop)
    (hN_inf : Tendsto N atTop atTop) (k : ℕ) :
    loebMeasure hN hU k {x : UltraTuple N U k | ¬ Function.Injective x.coords} = 0 := by
  let _ : MeasurableSpace (UltraTuple N U k) := loebMeasurableSpace hN U k
  have hsub : {x : UltraTuple N U k | ¬ Function.Injective x.coords} ⊆
      ⋃ p : {p : Fin k × Fin k // p.1 ≠ p.2},
        {x : UltraTuple N U k | x.coords p.1.1 = x.coords p.1.2} := by
    intro x hx
    simp only [Function.Injective, not_forall] at hx
    obtain ⟨i, j, hij, hne⟩ := hx
    exact Set.mem_iUnion.mpr ⟨⟨(i, j), hne⟩, hij⟩
  refine measure_mono_null hsub (measure_iUnion_null fun ⟨⟨i, j⟩, hij⟩ ↦ ?_)
  have hdiag : {x : UltraTuple N U k | x.coords i = x.coords j} =
      internalSet U (fun n ↦ Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t i = t j) := by
    ext x
    simp only [mem_internalSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    change x.coords i = x.coords j ↔ _
    rw [← mkUltraVertex_repVertex (x.coords i), ← mkUltraVertex_repVertex (x.coords j),
      mkUltraVertex_eq_iff]
    rfl
  rw [hdiag, loebMeasure_internalSet hN hU]
  have hdens : internalDensity N U
      (fun n ↦ Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t i = t j) = 0 := by
    have hcard : ∀ n, #(Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t i = t j) =
        (N n) ^ (k - 1) := by
      intro n
      have hcard_eq : #(Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t i = t j) =
          #(Finset.univ : Finset ({l : Fin k // l ≠ j} → Fin (N n))) := by
        refine Finset.card_bij (fun t _ l ↦ t l.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro t₁ ht₁ t₂ ht₂ h
          rw [Finset.mem_filter] at ht₁ ht₂
          funext l
          by_cases hlj : l = j
          · rw [hlj, ← ht₁.2, ← ht₂.2]
            exact congrFun h ⟨i, hij⟩
          · exact congrFun h ⟨l, hlj⟩
        · intro g _
          refine ⟨fun l ↦ if hlj : l = j then g ⟨i, hij⟩ else g ⟨l, hlj⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            simp [hij]
          · funext ⟨l, hlj⟩; simp [hlj]
      rw [hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
      congr 1
      have := Fintype.card_subtype_compl (fun l : Fin k ↦ l = j)
      simp only [Fintype.card_unique, Fintype.card_fin] at this
      exact this
    have hkpos : 1 ≤ k := Nat.succ_le_of_lt (Fin.pos i)
    have hratio : (fun n ↦ (#(Finset.univ.filter fun t : Fin k → Fin (N n) ↦ t i = t j) : ℝ) /
        (N n : ℝ) ^ k) = fun n ↦ (1 : ℝ) / (N n : ℝ) := by
      funext n
      rw [hcard n, Nat.cast_pow]
      have hpos : (0 : ℝ) < (N n : ℝ) ^ (k - 1) := pow_pos (by exact_mod_cast hN n) (k - 1)
      have hpow : (N n : ℝ) ^ k = (N n : ℝ) * (N n : ℝ) ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hkpos]
      rw [hpow, mul_comm (N n : ℝ), div_mul_eq_div_div, div_self hpos.ne']
    rw [internalDensity, hratio]
    have htend : Tendsto (fun n ↦ (1 : ℝ) / (N n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hN_inf)
    exact ultraLim_eq_of_tendsto hU htend
  rw [hdens, ENNReal.ofReal_zero]

end Reindexing

end TauCeti.UniformHypergraph.InducedRemoval
