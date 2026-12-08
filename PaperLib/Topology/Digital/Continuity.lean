/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.MetricBall
public import PaperLib.Topology.Digital.GridAdjacency
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Tactic.FinCases

/-!
# Digital Continuity, Simple Digital Paths, and Combinatorial Neighborhoods

Reusable Layer-3 infrastructure for digital topology on arbitrary simple graphs `G : SimpleGraph V`:
simple digital paths (`SimpleGraph.IsSimpleDigitalPath`), simple-path extended distance
(`SimpleGraph.simplePathEdist`), combinatorial digital neighborhoods
(`SimpleGraph.digitalNeighborhood`), digital connectedness (`SimpleGraph.IsDigitalConnected`),
Rosenfeld's three-way equivalence for digital continuity (`SimpleGraph.DigitalContinuous`), and
bundled digitally continuous maps (`SimpleGraph.DigitalContinuousMap`).

## Main declarations

* **Simple digital paths & distance**: `SimpleGraph.IsSimpleDigitalPath`,
  `SimpleGraph.isSimpleDigitalPath_def`, `SimpleGraph.isSimpleDigitalPath_iff`,
  `SimpleGraph.IsSimpleDigitalPath.injective`,
  `SimpleGraph.IsSimpleDigitalPath.reverse`, `SimpleGraph.IsSimpleDigitalPath.injective_of_ne`,
  `SimpleGraph.isSimpleDigitalPath_of_ne`,
  `SimpleGraph.IsSimpleDigitalPath.injective_of_chordless_ne_two`,
  `SimpleGraph.isSimpleDigitalPath_of_chordless_ne_two`,
  `SimpleGraph.IsSimpleDigitalPath.toWalk`, `SimpleGraph.IsSimpleDigitalPath.length_toWalk`,
  `SimpleGraph.exists_isSimpleDigitalPath_of_edist_eq`, `SimpleGraph.simplePathEdist`,
  `SimpleGraph.simplePathEdist_def`, `SimpleGraph.simplePathEdist_self`,
  `SimpleGraph.simplePathEdist_eq_edist`.
* **Digital neighborhoods**: `SimpleGraph.digitalNeighborhood`,
  `SimpleGraph.digitalNeighborhood_def`, `SimpleGraph.mem_digitalNeighborhood_iff`,
  `SimpleGraph.mem_digitalNeighborhood_iff_edist`,
  `SimpleGraph.digitalNeighborhood_eq_metricBall`, `SimpleGraph.digitalNeighborhood_one`,
  `SimpleGraph.self_mem_digitalNeighborhood`, `SimpleGraph.digitalNeighborhood_zero`,
  `SimpleGraph.digitalNeighborhood_mono`, `SimpleGraph.Iso.image_digitalNeighborhood`,
  `SimpleGraph.digitalNeighborhood_induce_eq`.
* **Digital connectedness**: `SimpleGraph.IsDigitalConnected`, `SimpleGraph.isDigitalConnected_def`,
  `SimpleGraph.isDigitalConnected_iff_preconnected`,
  `SimpleGraph.IsDigitalConnected.of_subsingleton`,
  `SimpleGraph.isDigitalConnected_singleton`, `SimpleGraph.isDigitalConnected_pair_of_adj`.
* **Digital continuity (Rosenfeld's equivalence)**: `SimpleGraph.DigitalContinuous`,
  `SimpleGraph.digitalContinuous_def`, `SimpleGraph.digitalContinuous_iff`,
  `SimpleGraph.digitalContinuous_id`, `SimpleGraph.DigitalContinuous.comp`,
  `SimpleGraph.digitalContinuous_const`, `SimpleGraph.Hom.digitalContinuous`,
  `SimpleGraph.DigitalContinuous.induce`, `SimpleGraph.DigitalContinuous.edist_le`,
  `SimpleGraph.DigitalContinuous.mapsTo_digitalNeighborhood`,
  `SimpleGraph.digitalContinuous_iff_image_preconnected`,
  `SimpleGraph.digitalContinuous_iff_image_connected`,
  `SimpleGraph.digitalContinuous_iff_image_isDigitalConnected`,
  `SimpleGraph.digitalContinuous_iff_image_digitalNeighborhood_one`.
* **Bundled digitally continuous maps**: `SimpleGraph.DigitalContinuousMap`,
  `SimpleGraph.DigitalContinuousMap.ext`, `SimpleGraph.DigitalContinuousMap.coe_mk`,
  `SimpleGraph.DigitalContinuousMap.id`, `SimpleGraph.DigitalContinuousMap.comp`,
  `SimpleGraph.DigitalContinuousMap.const`, `SimpleGraph.DigitalContinuousMap.ofHom`,
  `SimpleGraph.DigitalContinuousMap.restrict`.
* **Witnesses**: `SimpleGraph.exists_isSimpleDigitalPath_pathGraph_four`,
  `SimpleGraph.not_isSimpleDigitalPath_top_fin_three`,
  `SimpleGraph.exists_not_injective_chordless_two`,
  `SimpleGraph.not_isSimpleDigitalPath_back_forth`,
  `SimpleGraph.isDigitalConnected_pathGraph_four`,
  `SimpleGraph.not_isDigitalConnected_bot_fin_two`,
  `SimpleGraph.exists_digitalContinuousMap_pathGraph_not_hom`,
  `SimpleGraph.not_digitalContinuous_pathGraph_to_bot`,
  `SimpleGraph.not_digitalContinuous_pathGraph_three`.
-/

@[expose] public section

namespace SimpleGraph

variable {V W U : Type*}

/-! ### 1. Simple Digital Paths and Extended Path Length -/

/-- A **simple digital path** of length `l` from `x` to `y` in `G` is an injective sequence
`p : Fin (l + 1) → V` with `p 0 = x`, `p (Fin.last l) = y`, and such that `p i` and `p j` are
adjacent in `G` if and only if `|i - j| = 1` (equivalently `i + 1 = j` or `j + 1 = i`). -/
def IsSimpleDigitalPath (G : SimpleGraph V) (x y : V) (l : ℕ) (p : Fin (l + 1) → V) : Prop :=
  p 0 = x ∧ p (Fin.last l) = y ∧ Function.Injective p ∧
    ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- Definitional expansion of `SimpleGraph.IsSimpleDigitalPath`. -/
lemma isSimpleDigitalPath_def (G : SimpleGraph V) (x y : V) (l : ℕ) (p : Fin (l + 1) → V) :
    G.IsSimpleDigitalPath x y l p =
      (p 0 = x ∧ p (Fin.last l) = y ∧ Function.Injective p ∧
        ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsSimpleDigitalPath`. -/
@[simp, grind =]
lemma isSimpleDigitalPath_iff {G : SimpleGraph V} {x y : V} {l : ℕ} {p : Fin (l + 1) → V} :
    G.IsSimpleDigitalPath x y l p ↔
      p 0 = x ∧ p (Fin.last l) = y ∧ Function.Injective p ∧
        ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  Iff.rfl

/-- Every simple digital path `p : Fin (l + 1) → V` is injective. -/
theorem IsSimpleDigitalPath.injective {G : SimpleGraph V} {x y : V} {l : ℕ}
    {p : Fin (l + 1) → V} (hp : G.IsSimpleDigitalPath x y l p) :
    Function.Injective p :=
  hp.2.2.1

/-- Reversing the indexing of a simple digital path from `x` to `y` yields a simple digital path
from `y` to `x` of the same length. -/
lemma IsSimpleDigitalPath.reverse {G : SimpleGraph V} {x y : V} {l : ℕ} {p : Fin (l + 1) → V}
    (hp : G.IsSimpleDigitalPath x y l p) :
    G.IsSimpleDigitalPath y x l (p ∘ Fin.rev) := by
  refine ⟨?_, ?_, hp.2.2.1.comp Fin.rev_injective, fun i j ↦ ?_⟩
  · simpa using hp.2.1
  · simpa using hp.1
  · have hi := i.isLt
    have hj := j.isLt
    simp only [Function.comp_apply, hp.2.2.2, Fin.val_rev]
    omega

private lemma chordless_ne_of_lt {G : SimpleGraph V} {l : ℕ} {p : Fin (l + 1) → V}
    (hchord : ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (h0l : l = 0 ∨ p 0 ≠ p (Fin.last l))
    {i j : Fin (l + 1)} (hij : i.val < j.val) : p i ≠ p j := by
  intro heq
  by_cases hj : j.val < l
  · let j1 : Fin (l + 1) := ⟨j.val + 1, by omega⟩
    have hadj : G.Adj (p j) (p j1) := (hchord j j1).mpr (Or.inl rfl)
    rw [← heq] at hadj
    have hcases := (hchord i j1).mp hadj
    change i.val + 1 = j.val + 1 ∨ j.val + 1 + 1 = i.val at hcases
    omega
  · by_cases hi : 0 < i.val
    · let i0 : Fin (l + 1) := ⟨i.val - 1, by omega⟩
      have hadj : G.Adj (p i0) (p i) := (hchord i0 i).mpr (Or.inl (by dsimp [i0]; omega))
      rw [heq] at hadj
      have hcases := (hchord i0 j).mp hadj
      change i.val - 1 + 1 = j.val ∨ j.val + 1 = i.val - 1 at hcases
      omega
    · have hi0 : i = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
      have hjl : j = Fin.last l := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hi0
      subst hjl
      rcases h0l with rfl | hne
      · omega
      · exact hne heq

/-- Any chordless sequence between distinct endpoints `p 0 ≠ p (Fin.last l)` is injective. -/
theorem IsSimpleDigitalPath.injective_of_ne {G : SimpleGraph V} {x y : V} {l : ℕ}
    {p : Fin (l + 1) → V} (hp : G.IsSimpleDigitalPath x y l p) (_hxy : x ≠ y) :
    Function.Injective p :=
  hp.injective

/-- Endpoint-distinctness criterion for `SimpleGraph.IsSimpleDigitalPath`: whenever `x ≠ y`, the
endpoint and chordless adjacency conditions alone force injectivity and yield
`G.IsSimpleDigitalPath x y l p`. -/
theorem isSimpleDigitalPath_of_ne {G : SimpleGraph V} {x y : V} {l : ℕ}
    {p : Fin (l + 1) → V} (h0 : p 0 = x) (hl : p (Fin.last l) = y) (hxy : x ≠ y)
    (hchord : ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    G.IsSimpleDigitalPath x y l p := by
  refine ⟨h0, hl, fun i j heq ↦ ?_, hchord⟩
  have h0l : l = 0 ∨ p 0 ≠ p (Fin.last l) := Or.inr (h0 ▸ hl ▸ hxy)
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact False.elim (chordless_ne_of_lt hchord h0l hij heq)
  · exact Fin.ext hij
  · exact False.elim (chordless_ne_of_lt hchord h0l hji heq.symm)

/-- Any chordless sequence of length `l ≠ 2` is automatically injective. -/
theorem IsSimpleDigitalPath.injective_of_chordless_ne_two {G : SimpleGraph V} {l : ℕ}
    {p : Fin (l + 1) → V} (hl : l ≠ 2)
    (hchord : ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    Function.Injective p := by
  have h0l : l = 0 ∨ p 0 ≠ p (Fin.last l) := by
    by_cases hl0 : l = 0
    · exact Or.inl hl0
    · right
      intro heq
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hl0) with rfl | hgt1
      · have hadj : G.Adj (p 0) (p 1) := (hchord 0 1).mpr (Or.inl rfl)
        change p 0 = p 1 at heq
        rw [heq] at hadj
        exact hadj.ne rfl
      · have hl3 : 3 ≤ l := by omega
        let i1 : Fin (l + 1) := ⟨1, by omega⟩
        have hadj : G.Adj (p 0) (p i1) := (hchord 0 i1).mpr (Or.inl rfl)
        rw [heq] at hadj
        have hcases := (hchord (Fin.last l) i1).mp hadj
        change l + 1 = 1 ∨ 1 + 1 = l at hcases
        omega
  intro i j heq
  rcases lt_trichotomy i.val j.val with hij | hij | hji
  · exact False.elim (chordless_ne_of_lt hchord h0l hij heq)
  · exact Fin.ext hij
  · exact False.elim (chordless_ne_of_lt hchord h0l hji heq.symm)

/-- When `l ≠ 2`, endpoint equality and chordless adjacency alone suffice for
`SimpleGraph.IsSimpleDigitalPath`. -/
theorem isSimpleDigitalPath_of_chordless_ne_two {G : SimpleGraph V} {x y : V} {l : ℕ}
    {p : Fin (l + 1) → V} (h0 : p 0 = x) (hl_end : p (Fin.last l) = y) (hl : l ≠ 2)
    (hchord : ∀ i j : Fin (l + 1), G.Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    G.IsSimpleDigitalPath x y l p :=
  ⟨h0, hl_end, IsSimpleDigitalPath.injective_of_chordless_ne_two hl hchord, hchord⟩

/-- The underlying combinatorial walk in `G` from `x` to `y` associated with a simple digital path
`p : Fin (l + 1) → V`. -/
def IsSimpleDigitalPath.toWalk {G : SimpleGraph V} :
    ∀ {x y : V} {l : ℕ} {p : Fin (l + 1) → V}, G.IsSimpleDigitalPath x y l p → G.Walk x y
  | x, y, 0, p, hp => Walk.copy Walk.nil hp.1 (by simpa [Fin.last] using hp.2.1)
  | x, y, l + 1, p, hp =>
    have hadj : G.Adj x (p 1) := by
      rw [← hp.1]
      exact (hp.2.2.2 0 1).mpr (Or.inl (by simp))
    have hp' : G.IsSimpleDigitalPath (p 1) y l (fun i ↦ p i.succ) := by
      refine ⟨congrArg p (Fin.ext (by simp)), ?_, hp.2.2.1.comp (Fin.succ_injective _),
        fun i j ↦ ?_⟩
      · simpa only [Fin.succ_last] using hp.2.1
      · simpa only [Fin.val_succ, Nat.add_right_cancel_iff] using hp.2.2.2 i.succ j.succ
    Walk.cons hadj hp'.toWalk

/-- The walk `hp.toWalk` of a simple digital path `p : Fin (l + 1) → V` has length `l`. -/
@[simp]
lemma IsSimpleDigitalPath.length_toWalk {G : SimpleGraph V} {x y : V} {l : ℕ}
    {p : Fin (l + 1) → V} (hp : G.IsSimpleDigitalPath x y l p) :
    hp.toWalk.length = l := by
  induction l generalizing x with
  | zero => simp [IsSimpleDigitalPath.toWalk]
  | succ l ih =>
    simp only [IsSimpleDigitalPath.toWalk, Walk.length_cons]
    exact congrArg (· + 1) (ih _)

/-- Every shortest walk of finite extended distance `G.edist x y = l` yields a simple digital path
of length `l` from `x` to `y` (obtained from `w.getVert`, which is both injective and
chordless). -/
theorem exists_isSimpleDigitalPath_of_edist_eq {G : SimpleGraph V} {x y : V} {l : ℕ}
    (h : G.edist x y = l) :
    ∃ p : Fin (l + 1) → V, G.IsSimpleDigitalPath x y l p := by
  obtain ⟨w, hw⟩ := exists_walk_of_edist_eq_coe h
  have hinj_lt : ∀ {a b : Fin (l + 1)}, a.val < b.val →
      w.getVert a.val ≠ w.getVert b.val := by
    intro a b hab heq
    let w' : G.Walk x y :=
      (w.take a.val).append ((w.drop b.val).copy (by simp [heq]) rfl)
    have hlen : w'.length < l := by
      have ha : a.val ≤ w.length := by omega
      have hb : b.val ≤ w.length := by omega
      simp only [w', Walk.length_append, Walk.length_copy, Walk.take_length, Walk.drop_length,
        min_eq_left ha]
      omega
    have hle : (l : ℕ∞) ≤ w'.length := h ▸ w'.edist_le
    exact absurd (Nat.cast_le.mp hle) (not_le_of_gt hlen)
  have hinj : Function.Injective (fun i : Fin (l + 1) ↦ w.getVert i.val) := by
    intro a b heq
    rcases lt_trichotomy a.val b.val with hab | hab | hba
    · exact False.elim (hinj_lt hab heq)
    · exact Fin.ext hab
    · exact False.elim (hinj_lt hba heq.symm)
  have hno_chord : ∀ {a b : Fin (l + 1)}, a.val < b.val →
      G.Adj (w.getVert a.val) (w.getVert b.val) → a.val + 1 = b.val := by
    intro a b hab hadj
    by_contra hne
    let w' : G.Walk x y := (w.take a.val).append (Walk.cons hadj (w.drop b.val))
    have hlen : w'.length < l := by
      have ha : a.val ≤ w.length := by omega
      have hb : b.val ≤ w.length := by omega
      simp only [w', Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length,
        min_eq_left ha]
      omega
    have hle : (l : ℕ∞) ≤ w'.length := h ▸ w'.edist_le
    exact absurd (Nat.cast_le.mp hle) (not_le_of_gt hlen)
  refine ⟨fun i ↦ w.getVert i.val, by simp, by simp [Fin.last, ← hw], hinj,
    fun i j ↦ ⟨fun hadj ↦ ?_, ?_⟩⟩
  · rcases lt_trichotomy i.val j.val with hij | hij | hji
    · exact Or.inl (hno_chord hij hadj)
    · dsimp only at hadj
      rw [hij] at hadj
      exact False.elim (hadj.ne rfl)
    · exact Or.inr (hno_chord hji hadj.symm)
  · rintro (h1 | h2)
    · have hi : i.val < w.length := by have := j.isLt; omega
      simpa [h1] using w.adj_getVert_succ hi
    · have hj : j.val < w.length := by have := i.isLt; omega
      simpa [h2] using (w.adj_getVert_succ hj).symm

/-- The extended simple digital path distance `simplePathEdist G x y : ℕ∞`, defined as the
infimum of lengths `l` over all simple digital paths from `x` to `y` in `G` (equal to `⊤` if no
simple digital path exists). -/
noncomputable def simplePathEdist (G : SimpleGraph V) (x y : V) : ℕ∞ :=
  sInf { d : ℕ∞ | ∃ (l : ℕ) (p : Fin (l + 1) → V), d = l ∧ G.IsSimpleDigitalPath x y l p }

/-- Definitional expansion of `SimpleGraph.simplePathEdist`. -/
lemma simplePathEdist_def (G : SimpleGraph V) (x y : V) :
    G.simplePathEdist x y =
      sInf { d : ℕ∞ | ∃ (l : ℕ) (p : Fin (l + 1) → V),
        d = l ∧ G.IsSimpleDigitalPath x y l p } :=
  rfl

/-- Every vertex has simple digital path distance `0` to itself. -/
@[simp, grind =]
lemma simplePathEdist_self (G : SimpleGraph V) (x : V) : G.simplePathEdist x x = 0 := by
  refine le_antisymm (sInf_le ⟨0, fun _ ↦ x, rfl, rfl, rfl,
    fun i j _ ↦ Fin.ext (by omega), fun i j ↦ ?_⟩) zero_le
  simp [Fin.eq_zero i, Fin.eq_zero j]

/-- The simple-path extended distance `G.simplePathEdist x y` coincides everywhere with the
combinatorial graph extended distance `G.edist x y`. -/
theorem simplePathEdist_eq_edist (G : SimpleGraph V) (x y : V) :
    G.simplePathEdist x y = G.edist x y := by
  refine le_antisymm ?_ (le_sInf ?_)
  · by_cases htop : G.edist x y = ⊤
    · rw [htop]
      exact le_top
    · have hr : G.Reachable x y := reachable_of_edist_ne_top htop
      obtain ⟨p, hp⟩ := G.exists_isSimpleDigitalPath_of_edist_eq hr.coe_dist_eq_edist.symm
      calc G.simplePathEdist x y ≤ (G.dist x y : ℕ∞) := sInf_le ⟨G.dist x y, p, rfl, hp⟩
        _ = G.edist x y := hr.coe_dist_eq_edist
  · rintro d ⟨l, p, rfl, hp⟩
    simpa [hp.length_toWalk] using hp.toWalk.edist_le

/-! ### 2. Digital Neighborhoods -/

/-- The **digital neighborhood** of radius `ε : ℕ` centered at `x₀` in `G`, defined as
`{x | G.simplePathEdist x₀ x ≤ ε} ∪ {x₀}`. -/
noncomputable def digitalNeighborhood (G : SimpleGraph V) (x₀ : V) (ε : ℕ) : Set V :=
  {x : V | G.simplePathEdist x₀ x ≤ ε} ∪ {x₀}

/-- Definitional expansion of `SimpleGraph.digitalNeighborhood`. -/
lemma digitalNeighborhood_def (G : SimpleGraph V) (x₀ : V) (ε : ℕ) :
    G.digitalNeighborhood x₀ ε = {x : V | G.simplePathEdist x₀ x ≤ ε} ∪ {x₀} :=
  rfl

/-- Membership characterization of `SimpleGraph.digitalNeighborhood`. -/
@[simp, grind =]
lemma mem_digitalNeighborhood_iff {G : SimpleGraph V} {x₀ x : V} {ε : ℕ} :
    x ∈ G.digitalNeighborhood x₀ ε ↔ G.simplePathEdist x₀ x ≤ ε ∨ x = x₀ :=
  Iff.rfl

/-- Digital neighborhoods coincide set-theoretically with closed combinatorial metric balls
`G.metricBall x₀ ε`. -/
theorem digitalNeighborhood_eq_metricBall (G : SimpleGraph V) (x₀ : V) (ε : ℕ) :
    G.digitalNeighborhood x₀ ε = G.metricBall x₀ ε := by
  ext x
  simp only [mem_digitalNeighborhood_iff, simplePathEdist_eq_edist, mem_metricBall_iff]
  exact ⟨fun h ↦ h.elim id fun hx ↦ hx ▸ by simp, Or.inl⟩

/-- Extended-distance membership characterization of `SimpleGraph.digitalNeighborhood`. -/
lemma mem_digitalNeighborhood_iff_edist {G : SimpleGraph V} {x₀ x : V} {ε : ℕ} :
    x ∈ G.digitalNeighborhood x₀ ε ↔ G.edist x₀ x ≤ ε := by
  rw [digitalNeighborhood_eq_metricBall, mem_metricBall_iff]

/-- The unit-radius digital neighborhood `G.digitalNeighborhood x₀ 1` equals
`insert x₀ (G.neighborSet x₀)`. -/
theorem digitalNeighborhood_one (G : SimpleGraph V) (x₀ : V) :
    G.digitalNeighborhood x₀ 1 = insert x₀ (G.neighborSet x₀) := by
  ext x
  rw [mem_digitalNeighborhood_iff_edist, Nat.cast_one, edist_le_one_iff_adj_or_eq,
    Set.mem_insert_iff, mem_neighborSet, or_comm, eq_comm]

/-- Every vertex belongs to its own digital neighborhood of any radius. -/
lemma self_mem_digitalNeighborhood (G : SimpleGraph V) (x₀ : V) (ε : ℕ) :
    x₀ ∈ G.digitalNeighborhood x₀ ε :=
  Or.inr rfl

/-- The digital neighborhood of radius `0` around `x₀` is the singleton `{x₀}`. -/
@[simp]
lemma digitalNeighborhood_zero (G : SimpleGraph V) (x₀ : V) :
    G.digitalNeighborhood x₀ 0 = {x₀} := by
  rw [digitalNeighborhood_eq_metricBall, metricBall_zero]

/-- Digital neighborhoods are monotone in the radius. -/
lemma digitalNeighborhood_mono {G : SimpleGraph V} {x₀ : V} {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    G.digitalNeighborhood x₀ r₁ ⊆ G.digitalNeighborhood x₀ r₂ := by
  rw [digitalNeighborhood_eq_metricBall, digitalNeighborhood_eq_metricBall]
  exact G.metricBall_mono h

/-- Graph isomorphisms send digital neighborhoods to digital neighborhoods. -/
lemma Iso.image_digitalNeighborhood {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (x : V) (r : ℕ) :
    e '' G.digitalNeighborhood x r = H.digitalNeighborhood (e x) r := by
  rw [digitalNeighborhood_eq_metricBall, digitalNeighborhood_eq_metricBall]
  exact e.image_metricBall x r

/-- For `r₀ ≤ r₁`, the `r₀`-neighborhood of `x` computed inside the induced subgraph on
`G.digitalNeighborhood x r₁` equals the preimage of `G.digitalNeighborhood x r₀` in `G`. -/
theorem digitalNeighborhood_induce_eq {G : SimpleGraph V} {x : V} {r₀ r₁ : ℕ} (hr : r₀ ≤ r₁) :
    (G.induce (G.digitalNeighborhood x r₁)).digitalNeighborhood
        ⟨x, G.self_mem_digitalNeighborhood x r₁⟩ r₀ =
      Subtype.val ⁻¹' G.digitalNeighborhood x r₀ := by
  let S := G.digitalNeighborhood x r₁
  let x' : S := ⟨x, G.self_mem_digitalNeighborhood x r₁⟩
  ext ⟨y, hy⟩
  simp only [mem_digitalNeighborhood_iff_edist, Set.mem_preimage]
  constructor
  · intro h
    exact ((Embedding.induce S).toHom.edist_le x' ⟨y, hy⟩).trans h
  · intro h
    have hne : G.edist x y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top r₀) h
    obtain ⟨w, hw⟩ := exists_walk_of_edist_ne_top hne
    have hwS : ∀ z ∈ w.support, z ∈ S := by
      intro z hz
      obtain ⟨n, rfl, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [mem_digitalNeighborhood_iff_edist]
      have hlen : ((w.take n).length : ℕ∞) ≤ w.length := by
        simp
      calc G.edist x (w.getVert n) ≤ (w.take n).length := (w.take n).edist_le
        _ ≤ w.length := hlen
        _ = G.edist x y := hw
        _ ≤ r₀ := h
        _ ≤ r₁ := Nat.cast_le.mpr hr
    let w' := w.induce S hwS
    have hlen' : w'.length = w.length :=
      (Walk.length_map (Embedding.induce S).toHom w').symm.trans
        (congrArg Walk.length (Walk.map_induce w hwS))
    calc (G.induce S).edist x' ⟨y, hy⟩ ≤ w'.length := w'.edist_le
      _ = w.length := Nat.cast_inj.mpr hlen'
      _ = G.edist x y := hw
      _ ≤ r₀ := h

/-! ### 3. Digital Connectedness -/

/-- A simple graph `G` is **digitally connected** if any two distinct vertices `x ≠ y` can be
joined by a finite sequence `p : Fin (l + 1) → V` with consecutive vertices adjacent in `G`. -/
def IsDigitalConnected (G : SimpleGraph V) : Prop :=
  ∀ x y : V, x ≠ y → ∃ (l : ℕ) (p : Fin (l + 1) → V),
    p 0 = x ∧ p (Fin.last l) = y ∧
      ∀ i j : Fin (l + 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) → G.Adj (p i) (p j)

/-- Definitional expansion of `SimpleGraph.IsDigitalConnected`. -/
lemma isDigitalConnected_def (G : SimpleGraph V) :
    G.IsDigitalConnected =
      (∀ x y : V, x ≠ y → ∃ (l : ℕ) (p : Fin (l + 1) → V),
        p 0 = x ∧ p (Fin.last l) = y ∧
          ∀ i j : Fin (l + 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) → G.Adj (p i) (p j)) :=
  rfl

private lemma reachable_of_adj_seq {G : SimpleGraph V} :
    ∀ {l : ℕ} (p : Fin (l + 1) → V),
      (∀ i j : Fin (l + 1), (i.val + 1 = j.val ∨ j.val + 1 = i.val) → G.Adj (p i) (p j)) →
      G.Reachable (p 0) (p (Fin.last l))
  | 0, p, _ => by simp [Fin.last]
  | l + 1, p, hadj => by
    have h01 : G.Adj (p 0) (p 1) := hadj 0 1 (Or.inl (by simp))
    have hrest : G.Reachable (p 1) (p (Fin.last (l + 1))) := by
      have h0' : p (0 : Fin (l + 1)).succ = p 1 := congrArg p (Fin.ext (by simp))
      have hl' : p (Fin.last l).succ = p (Fin.last (l + 1)) := by rw [Fin.succ_last]
      rw [← h0', ← hl']
      exact reachable_of_adj_seq (fun i : Fin (l + 1) ↦ p i.succ) fun i j hij ↦
        hadj i.succ j.succ (by simpa [Fin.val_succ] using hij)
    exact h01.reachable.trans hrest

/-- Digital connectedness coincides with `SimpleGraph.Preconnected`. -/
theorem isDigitalConnected_iff_preconnected (G : SimpleGraph V) :
    G.IsDigitalConnected ↔ G.Preconnected := by
  constructor
  · intro h x y
    by_cases hxy : x = y
    · rw [hxy]
    · obtain ⟨l, p, h0, hl, hadj⟩ := h x y hxy
      rw [← h0, ← hl]
      exact reachable_of_adj_seq p hadj
  · intro h x y _
    obtain ⟨w⟩ := h x y
    refine ⟨w.length, fun i ↦ w.getVert i.val, by simp, by simp [Fin.last], fun i j hij ↦ ?_⟩
    rcases hij with h1 | h2
    · have hi : i.val < w.length := by have := j.isLt; omega
      simpa [h1] using w.adj_getVert_succ hi
    · have hj : j.val < w.length := by have := i.isLt; omega
      simpa [h2] using (w.adj_getVert_succ hj).symm

/-- Every graph on a `Subsingleton` vertex type is digitally connected. -/
lemma IsDigitalConnected.of_subsingleton [Subsingleton V] (G : SimpleGraph V) :
    G.IsDigitalConnected :=
  (isDigitalConnected_iff_preconnected G).mpr Preconnected.of_subsingleton

/-- Every singleton subset `{x}` induces a digitally connected subgraph. -/
lemma isDigitalConnected_singleton (G : SimpleGraph V) (x : V) :
    (G.induce {x}).IsDigitalConnected :=
  IsDigitalConnected.of_subsingleton _

/-- Every pair `{x, y}` of adjacent vertices in `G` induces a digitally connected subgraph. -/
lemma isDigitalConnected_pair_of_adj {G : SimpleGraph V} {x y : V} (h : G.Adj x y) :
    (G.induce {x, y}).IsDigitalConnected :=
  (isDigitalConnected_iff_preconnected _).mpr (induce_pair_connected_of_adj h).preconnected

/-! ### 4. Digital Continuity and Rosenfeld's Characterization -/

/-- A vertex map `f : V → W` is **digitally continuous** from `G₁` to `G₂` if adjacent vertices in
`G₁` map to equal or adjacent vertices in `G₂`. -/
def DigitalContinuous (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f : V → W) : Prop :=
  ∀ ⦃x y : V⦄, G₁.Adj x y → f x = f y ∨ G₂.Adj (f x) (f y)

/-- Definitional expansion of `SimpleGraph.DigitalContinuous`. -/
lemma digitalContinuous_def (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (f : V → W) :
    G₁.DigitalContinuous G₂ f = (∀ ⦃x y : V⦄, G₁.Adj x y → f x = f y ∨ G₂.Adj (f x) (f y)) :=
  rfl

/-- Logical characterization of `SimpleGraph.DigitalContinuous`. -/
@[simp, grind =]
lemma digitalContinuous_iff {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔ ∀ ⦃x y : V⦄, G₁.Adj x y → f x = f y ∨ G₂.Adj (f x) (f y) :=
  Iff.rfl

/-- The identity map is digitally continuous on any simple graph. -/
lemma digitalContinuous_id (G : SimpleGraph V) : G.DigitalContinuous G id :=
  fun _ _ h ↦ Or.inr h

/-- Composition of digitally continuous maps is digitally continuous. -/
lemma DigitalContinuous.comp {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}
    {g : W → U} {f : V → W} (hg : G₂.DigitalContinuous G₃ g)
    (hf : G₁.DigitalContinuous G₂ f) :
    G₁.DigitalContinuous G₃ (g ∘ f) := by
  intro x y hxy
  rcases hf hxy with heq | hadj
  · exact Or.inl (congrArg g heq)
  · exact hg hadj

/-- Every constant map between simple graphs is digitally continuous. -/
lemma digitalContinuous_const (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (c : W) :
    G₁.DigitalContinuous G₂ (fun _ ↦ c) :=
  fun _ _ _ ↦ Or.inl rfl

/-- Every graph homomorphism is digitally continuous. -/
lemma Hom.digitalContinuous {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} (φ : G₁ →g G₂) :
    G₁.DigitalContinuous G₂ φ :=
  fun _ _ h ↦ Or.inr (φ.map_adj h)

/-- Restricting a digitally continuous map to induced subgraphs along `Set.MapsTo` yields a
digitally continuous map between the induced graphs. -/
lemma DigitalContinuous.induce {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {f : V → W}
    (hf : G₁.DigitalContinuous G₂ f) {s : Set V} {t : Set W} (hst : Set.MapsTo f s t) :
    (G₁.induce s).DigitalContinuous (G₂.induce t) (hst.restrict f s t) := by
  intro x y hxy
  rcases hf hxy with heq | hadj
  · exact Or.inl (Subtype.ext heq)
  · exact Or.inr hadj

/-- Digitally continuous maps are `1`-Lipschitz for the combinatorial extended distance
`SimpleGraph.edist`. -/
theorem DigitalContinuous.edist_le {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {f : V → W}
    (hf : G₁.DigitalContinuous G₂ f) (x y : V) :
    G₂.edist (f x) (f y) ≤ G₁.edist x y := by
  refine le_iInf fun w ↦ ?_
  induction w with
  | nil => simp
  | @cons a b c hab q ih =>
    have h1 : G₂.edist (f a) (f b) ≤ 1 := edist_le_one_iff_adj_or_eq.mpr (hf hab).symm
    calc G₂.edist (f a) (f c) ≤ G₂.edist (f a) (f b) + G₂.edist (f b) (f c) := G₂.edist_triangle
      _ ≤ 1 + (q.length : ℕ∞) := add_le_add h1 ih
      _ = ((Walk.cons hab q).length : ℕ∞) := by simp [add_comm]

/-- A digitally continuous map sends every `r`-neighborhood `G₁.digitalNeighborhood x r` into
`G₂.digitalNeighborhood (f x) r`. -/
theorem DigitalContinuous.mapsTo_digitalNeighborhood {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} (hf : G₁.DigitalContinuous G₂ f) (x : V) (r : ℕ) :
    Set.MapsTo f (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (f x) r) := by
  intro y hy
  rw [mem_digitalNeighborhood_iff_edist] at hy ⊢
  exact (hf.edist_le x y).trans hy

/-- **Rosenfeld's connected-subset characterization of digital continuity**: `f` is digitally
continuous if and only if it maps every `Preconnected` induced subgraph of `G₁` to a
`Preconnected` induced subgraph of `G₂`. -/
theorem digitalContinuous_iff_image_preconnected {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ A : Set V, (G₁.induce A).Preconnected → (G₂.induce (f '' A)).Preconnected := by
  constructor
  · intro hf A hA u' v'
    rcases u' with ⟨_, u, hu, rfl⟩
    rcases v' with ⟨_, v, hv, rfl⟩
    have hreach : ∀ {a b : A} (w : (G₁.induce A).Walk a b),
        (G₂.induce (f '' A)).Reachable ⟨f a.val, ⟨a.val, a.prop, rfl⟩⟩
          ⟨f b.val, ⟨b.val, b.prop, rfl⟩⟩ := by
      intro a b w
      induction w with
      | nil => exact Reachable.refl _
      | @cons p q r hpq _ ih =>
        rcases hf hpq with heq | hadj
        · have hpt : (⟨f p.val, ⟨p.val, p.prop, rfl⟩⟩ : f '' A) =
              ⟨f q.val, ⟨q.val, q.prop, rfl⟩⟩ := Subtype.ext heq
          rwa [hpt]
        · have hadj' : (G₂.induce (f '' A)).Adj ⟨f p.val, ⟨p.val, p.prop, rfl⟩⟩
              ⟨f q.val, ⟨q.val, q.prop, rfl⟩⟩ := hadj
          exact hadj'.reachable.trans ih
    exact hreach (hA ⟨u, hu⟩ ⟨v, hv⟩).some
  · intro h x y hadj
    have hpre := h {x, y} (induce_pair_connected_of_adj hadj).preconnected
    by_cases hxy : f x = f y
    · exact Or.inl hxy
    · obtain ⟨w⟩ := hpre ⟨f x, ⟨x, by simp, rfl⟩⟩ ⟨f y, ⟨y, by simp, rfl⟩⟩
      have hne : (⟨f x, ⟨x, by simp, rfl⟩⟩ : f '' {x, y}) ≠ ⟨f y, ⟨y, by simp, rfl⟩⟩ :=
        fun hsub ↦ hxy (congrArg Subtype.val hsub)
      obtain ⟨z, hxz, _⟩ := Walk.exists_eq_cons_of_ne hne w
      rcases z.prop with ⟨a, ha, haz⟩
      have hfxz : G₂.Adj (f x) z.val := hxz
      rw [← haz] at hfxz
      rcases ha with rfl | rfl
      · exact False.elim (hfxz.ne rfl)
      · exact Or.inr hfxz

/-- **Rosenfeld's connected-subset characterization (`Connected` form)**: `f` is digitally
continuous if and only if it maps every `Connected` induced subgraph of `G₁` to a `Connected`
induced subgraph of `G₂`. -/
theorem digitalContinuous_iff_image_connected {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ A : Set V, (G₁.induce A).Connected → (G₂.induce (f '' A)).Connected := by
  constructor
  · intro hf A hA
    obtain ⟨x⟩ := hA.nonempty
    exact {
      preconnected := digitalContinuous_iff_image_preconnected.mp hf A hA.preconnected
      nonempty := ⟨⟨f x.val, ⟨x.val, x.prop, rfl⟩⟩⟩
    }
  · intro h
    rw [digitalContinuous_iff_image_preconnected]
    intro A hA
    by_cases hne : A.Nonempty
    · exact (h A { preconnected := hA, nonempty := hne.coe_sort }).preconnected
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty]
      intro u
      exact False.elim (Set.notMem_empty _ u.prop)

/-- **Rosenfeld's connected-subset characterization (digital-connectedness form)**: `f` is
digitally continuous if and only if it preserves digital connectedness of induced subsets. -/
theorem digitalContinuous_iff_image_isDigitalConnected {G₁ : SimpleGraph V} {G₂ : SimpleGraph W}
    {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ A : Set V,
        (G₁.induce A).IsDigitalConnected → (G₂.induce (f '' A)).IsDigitalConnected := by
  simp_rw [isDigitalConnected_iff_preconnected]
  exact digitalContinuous_iff_image_preconnected

/-- **Rosenfeld--Han unit-neighborhood characterization of digital continuity**: `f` is digitally
continuous if and only if for every vertex `x`, `f '' G₁.digitalNeighborhood x 1` is contained in
`G₂.digitalNeighborhood (f x) 1`. -/
theorem digitalContinuous_iff_image_digitalNeighborhood_one {G₁ : SimpleGraph V}
    {G₂ : SimpleGraph W} {f : V → W} :
    G₁.DigitalContinuous G₂ f ↔
      ∀ x : V, f '' G₁.digitalNeighborhood x 1 ⊆ G₂.digitalNeighborhood (f x) 1 := by
  constructor
  · intro hf x
    exact (hf.mapsTo_digitalNeighborhood x 1).image_subset
  · intro h x y hadj
    have hy : y ∈ G₁.digitalNeighborhood x 1 := by
      rw [digitalNeighborhood_one]
      exact Set.mem_insert_of_mem x hadj
    have hfy : f y ∈ G₂.digitalNeighborhood (f x) 1 := h x (Set.mem_image_of_mem f hy)
    rw [digitalNeighborhood_one, Set.mem_insert_iff, mem_neighborSet] at hfy
    exact hfy.imp Eq.symm id

/-! ### 5. Bundled Digitally Continuous Maps -/

/-- A bundled digitally continuous map from `G₁ : SimpleGraph V` to `G₂ : SimpleGraph W`. -/
structure DigitalContinuousMap (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) where
  /-- The underlying function on vertex sets. -/
  toFun : V → W
  /-- Proof that `toFun` is digitally continuous from `G₁` to `G₂`. -/
  digitalContinuous' : G₁.DigitalContinuous G₂ toFun

namespace DigitalContinuousMap

section Basic

variable {G₁ : SimpleGraph V} {G₂ : SimpleGraph W} {G₃ : SimpleGraph U}

/-- Underlying `FunLike` coercion from `DigitalContinuousMap G₁ G₂` to `V → W`. -/
@[macro_inline]
instance instFunLike : FunLike (DigitalContinuousMap G₁ G₂) V W where
  coe f := f.toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The field `toFun` equals the function coercion. -/
@[simp]
lemma toFun_eq_coe (f : DigitalContinuousMap G₁ G₂) : f.toFun = (f : V → W) :=
  rfl

/-- Evaluating a `DigitalContinuousMap` built from `mk` returns the underlying function. -/
@[simp]
lemma coe_mk (f : V → W) (hf : G₁.DigitalContinuous G₂ f) :
    ⇑(⟨f, hf⟩ : DigitalContinuousMap G₁ G₂) = f :=
  rfl

/-- Two digitally continuous maps are equal if and only if they agree pointwise. -/
@[ext]
lemma ext {f g : DigitalContinuousMap G₁ G₂} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Every bundled `DigitalContinuousMap` satisfies `SimpleGraph.DigitalContinuous`. -/
protected lemma digitalContinuous (f : DigitalContinuousMap G₁ G₂) : G₁.DigitalContinuous G₂ f :=
  f.digitalContinuous'

/-- The identity digitally continuous map on `G`. -/
protected def id (G : SimpleGraph V) : DigitalContinuousMap G G :=
  ⟨_root_.id, digitalContinuous_id G⟩

/-- Evaluation of `DigitalContinuousMap.id`. -/
@[simp, grind =]
lemma id_apply (G : SimpleGraph V) (x : V) : DigitalContinuousMap.id G x = x :=
  rfl

/-- Composition of bundled digitally continuous maps. -/
def comp (g : DigitalContinuousMap G₂ G₃) (f : DigitalContinuousMap G₁ G₂) :
    DigitalContinuousMap G₁ G₃ :=
  ⟨g ∘ f, g.digitalContinuous.comp f.digitalContinuous⟩

/-- Evaluation of `DigitalContinuousMap.comp`. -/
@[simp, grind =]
lemma comp_apply (g : DigitalContinuousMap G₂ G₃) (f : DigitalContinuousMap G₁ G₂) (x : V) :
    g.comp f x = g (f x) :=
  rfl

/-- Right identity law for composition of digitally continuous maps. -/
@[simp]
lemma comp_id (f : DigitalContinuousMap G₁ G₂) : f.comp (DigitalContinuousMap.id G₁) = f :=
  ext fun _ ↦ rfl

/-- Left identity law for composition of digitally continuous maps. -/
@[simp]
lemma id_comp (f : DigitalContinuousMap G₁ G₂) : (DigitalContinuousMap.id G₂).comp f = f :=
  ext fun _ ↦ rfl

/-- Associativity of composition of digitally continuous maps. -/
lemma comp_assoc {X : Type*} {G₄ : SimpleGraph X} (h : DigitalContinuousMap G₃ G₄)
    (g : DigitalContinuousMap G₂ G₃) (f : DigitalContinuousMap G₁ G₂) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  rfl

/-- The constant digitally continuous map from `G₁` to `G₂` with value `c`. -/
def const (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (c : W) : DigitalContinuousMap G₁ G₂ :=
  ⟨fun _ ↦ c, digitalContinuous_const G₁ G₂ c⟩

/-- Evaluation of `DigitalContinuousMap.const`. -/
@[simp, grind =]
lemma const_apply (G₁ : SimpleGraph V) (G₂ : SimpleGraph W) (c : W) (x : V) :
    DigitalContinuousMap.const G₁ G₂ c x = c :=
  rfl

/-- Composition of a map with a constant digitally continuous map on the right. -/
@[simp]
lemma comp_const (g : DigitalContinuousMap G₂ G₃) (G₁ : SimpleGraph V) (c : W) :
    g.comp (DigitalContinuousMap.const G₁ G₂ c) = DigitalContinuousMap.const G₁ G₃ (g c) :=
  rfl

/-- Composition of a constant digitally continuous map on the left with any map. -/
@[simp]
lemma const_comp (G₃ : SimpleGraph U) (f : DigitalContinuousMap G₁ G₂) (c : U) :
    (DigitalContinuousMap.const G₂ G₃ c).comp f = DigitalContinuousMap.const G₁ G₃ c :=
  rfl

/-- View a graph homomorphism `φ : G₁ →g G₂` as a bundled digitally continuous map. -/
def ofHom (φ : G₁ →g G₂) : DigitalContinuousMap G₁ G₂ :=
  ⟨φ, φ.digitalContinuous⟩

/-- Evaluation of `DigitalContinuousMap.ofHom`. -/
@[simp, grind =]
lemma ofHom_apply (φ : G₁ →g G₂) (x : V) : ofHom φ x = φ x :=
  rfl

/-- Restrict a bundled digitally continuous map to induced subgraphs along `Set.MapsTo`. -/
def restrict (f : DigitalContinuousMap G₁ G₂) {s : Set V} {t : Set W}
    (hst : Set.MapsTo f s t) :
    DigitalContinuousMap (G₁.induce s) (G₂.induce t) :=
  ⟨hst.restrict f s t, f.digitalContinuous.induce hst⟩

/-- Evaluation of `DigitalContinuousMap.restrict`. -/
@[simp, grind =]
lemma restrict_apply (f : DigitalContinuousMap G₁ G₂) {s : Set V} {t : Set W}
    (hst : Set.MapsTo f s t) (x : s) :
    f.restrict hst x = ⟨f x.val, hst x.prop⟩ :=
  rfl

/-- Bundled digitally continuous maps are `1`-Lipschitz for `SimpleGraph.edist`. -/
theorem edist_le (f : DigitalContinuousMap G₁ G₂) (x y : V) :
    G₂.edist (f x) (f y) ≤ G₁.edist x y :=
  f.digitalContinuous.edist_le x y

/-- A bundled digitally continuous map sends every `r`-neighborhood into the `r`-neighborhood of
its image. -/
theorem mapsTo_digitalNeighborhood (f : DigitalContinuousMap G₁ G₂) (x : V) (r : ℕ) :
    Set.MapsTo f (G₁.digitalNeighborhood x r) (G₂.digitalNeighborhood (f x) r) :=
  f.digitalContinuous.mapsTo_digitalNeighborhood x r

end Basic

end DigitalContinuousMap

/-! ### 6. Positive and Negative Witnesses -/

/-- Positive witness for `IsSimpleDigitalPath`: the canonical indexing `id : Fin 4 → Fin 4` is a
simple digital path of length `3` from `0` to `3` in `pathGraph 4`. -/
theorem exists_isSimpleDigitalPath_pathGraph_four :
    (pathGraph 4).IsSimpleDigitalPath 0 3 3 id := by
  refine ⟨rfl, rfl, Function.injective_id, fun i j ↦ ?_⟩
  simp [pathGraph_adj]

/-- Negative witness for `IsSimpleDigitalPath`: in `K₃` (`⊤ : SimpleGraph (Fin 3)`), the
two-step traversal `id : Fin 3 → Fin 3` fails the chordless condition since `0` and `2` are
adjacent. -/
theorem not_isSimpleDigitalPath_top_fin_three :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsSimpleDigitalPath 0 2 2 id := by
  intro hp
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have h02 := (hp.2.2.2 0 2).mp hadj
  revert h02
  decide

/-- At `l = 2`, the back-and-forth triple `(0, 1, 0)` in `pathGraph 2` satisfies the chordless
adjacency condition without being injective. -/
theorem exists_not_injective_chordless_two :
    ∃ p : Fin 3 → Fin 2,
      (∀ i j : Fin 3, (pathGraph 2).Adj (p i) (p j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val) ∧
      ¬ Function.Injective p := by
  let p : Fin 3 → Fin 2 := fun i ↦ if i.val = 1 then 1 else 0
  refine ⟨p, fun i j ↦ ?_, fun hinj ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [p, pathGraph_adj]
  · exact absurd (hinj (by decide : p 0 = p 2)) (by decide)

/-- Injectivity excludes the length-`2` back-and-forth triple `(0, 1, 0)` in `pathGraph 2` from
`SimpleGraph.IsSimpleDigitalPath`. -/
theorem not_isSimpleDigitalPath_back_forth :
    ¬ (pathGraph 2).IsSimpleDigitalPath 0 0 2 (fun i : Fin 3 ↦ if i.val = 1 then 1 else 0) := by
  intro hp
  have h02 : (fun i : Fin 3 ↦ if i.val = 1 then (1 : Fin 2) else 0) 0 =
      (fun i : Fin 3 ↦ if i.val = 1 then (1 : Fin 2) else 0) 2 := by decide
  exact absurd (hp.injective h02) (by decide)

/-- Positive witness for `IsDigitalConnected`: `pathGraph 4` is digitally connected. -/
theorem isDigitalConnected_pathGraph_four : (pathGraph 4).IsDigitalConnected :=
  (isDigitalConnected_iff_preconnected _).mpr (preconnected_pathGraph 4)

/-- Negative witness for `IsDigitalConnected`: the empty graph on `Fin 2` is not digitally
connected. -/
theorem not_isDigitalConnected_bot_fin_two : ¬ (⊥ : SimpleGraph (Fin 2)).IsDigitalConnected := by
  rw [isDigitalConnected_iff_preconnected]
  exact not_preconnected_bot

/-- Positive non-homomorphism witness for `DigitalContinuous` and `DigitalContinuousMap`:
collapsing `{1, 2}` to `1` yields a `DigitalContinuousMap (pathGraph 3) (pathGraph 2)` whose
underlying function is not a graph homomorphism. -/
theorem exists_digitalContinuousMap_pathGraph_not_hom :
    ∃ f : DigitalContinuousMap (pathGraph 3) (pathGraph 2),
      ¬ ∃ φ : pathGraph 3 →g pathGraph 2, ⇑φ = ⇑f := by
  let fn : Fin 3 → Fin 2 := fun i ↦ if i.val = 0 then 0 else 1
  have hcont : (pathGraph 3).DigitalContinuous (pathGraph 2) fn := by
    intro x y hxy
    rw [pathGraph_adj] at hxy
    fin_cases x <;> fin_cases y <;> simp_all [fn, pathGraph_adj]
  refine ⟨⟨fn, hcont⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  have hadj12 : (pathGraph 3).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
  have hφadj : (pathGraph 2).Adj (φ 1) (φ 2) := φ.map_adj hadj12
  have h12 : φ 1 = φ 2 := by
    have h1 := congrFun hφ 1
    have h2 := congrFun hφ 2
    simp only [DigitalContinuousMap.coe_mk, fn] at h1 h2
    rw [h1, h2]
    rfl
  exact hφadj.ne h12

/-- Negative witness for `DigitalContinuous`: the identity `Fin 2 → Fin 2` is not digitally
continuous from `pathGraph 2` to `⊥ : SimpleGraph (Fin 2)`. -/
theorem not_digitalContinuous_pathGraph_to_bot :
    ¬ (pathGraph 2).DigitalContinuous (⊥ : SimpleGraph (Fin 2)) id := by
  intro h
  have hadj : (pathGraph 2).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
  rcases h hadj with heq | hbot
  · exact absurd heq (by decide)
  · exact hbot

/-- Negative witness on nontrivial path graphs: `fun i : Fin 3 ↦ if i.val = 1 then 2 else 0` is
not digitally continuous from `pathGraph 3` to `pathGraph 3` because `0` and `1` are adjacent in
the domain while `0` and `2` are neither equal nor adjacent in the codomain. -/
theorem not_digitalContinuous_pathGraph_three :
    ¬ (pathGraph 3).DigitalContinuous (pathGraph 3)
        (fun i : Fin 3 ↦ if i.val = 1 then 2 else 0) := by
  intro h
  have hadj01 : (pathGraph 3).Adj 0 1 := by rw [pathGraph_adj]; left; rfl
  rcases h hadj01 with heq | hadj
  · revert heq; decide
  · rw [pathGraph_adj] at hadj
    revert hadj; decide


/-! ### 7. Reflexive-Adjacency, Subgraph, Product, and Connectedness API -/

section UnifiedContinuityAPI

/-- Equivalence of `SimpleGraph.DigitalContinuous` with preservation of `SimpleGraph.AdjOrEq` on
edges. -/
theorem digitalContinuous_iff_adjOrEq {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} :
    κ.DigitalContinuous μ h ↔ ∀ ⦃a a' : A⦄, κ.Adj a a' → μ.AdjOrEq (h a) (h a') := by
  simp only [digitalContinuous_iff, adjOrEq_iff, or_comm]

/-- A digitally continuous map sends adjacent vertices to `AdjOrEq` images. -/
theorem DigitalContinuous.adjOrEq {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) {a a' : A} (ha : κ.Adj a a') :
    μ.AdjOrEq (h a) (h a') :=
  (hh ha).elim (fun heq ↦ Or.inr heq) Or.inl

/-- A digitally continuous map preserves reflexive adjacency `AdjOrEq`. -/
theorem DigitalContinuous.map_adjOrEq {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) {a a' : A} (ha : κ.AdjOrEq a a') :
    μ.AdjOrEq (h a) (h a') :=
  (adjOrEq_iff.mp ha).elim (fun hadj ↦ hh.adjOrEq hadj) (fun heq ↦ heq ▸ μ.adjOrEq_refl _)

/-- Equivalence of `DigitalContinuous` with full preservation of reflexive adjacency `AdjOrEq`. -/
theorem digitalContinuous_iff_forall_adjOrEq {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} :
    κ.DigitalContinuous μ h ↔ ∀ ⦃a a' : A⦄, κ.AdjOrEq a a' → μ.AdjOrEq (h a) (h a') :=
  ⟨fun hh _ _ ha ↦ hh.map_adjOrEq ha,
    fun hh ↦ digitalContinuous_iff_adjOrEq.mpr fun _ _ ha ↦ hh (Or.inl ha)⟩

/-- Every function out of `⊥` is digitally continuous. -/
theorem digitalContinuous_bot_left {A B : Type*} (μ : SimpleGraph B) (h : A → B) :
    (⊥ : SimpleGraph A).DigitalContinuous μ h := fun _ _ hf ↦ False.elim hf

/-- Every function into `⊤` is digitally continuous. -/
theorem digitalContinuous_top_right {A B : Type*} (κ : SimpleGraph A) (h : A → B) :
    κ.DigitalContinuous (⊤ : SimpleGraph B) h :=
  fun a a' _ ↦ (eq_or_ne (h a) (h a')).elim Or.inl (fun hne ↦ Or.inr hne)

/-- Domain monotonicity of `DigitalContinuous` along `κ₁ ≤ κ₂`. -/
theorem DigitalContinuous.mono_dom {A B : Type*} {κ₁ κ₂ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hκ : κ₁ ≤ κ₂) (hh : κ₂.DigitalContinuous μ h) : κ₁.DigitalContinuous μ h :=
  fun _ _ ha ↦ hh (hκ ha)

/-- Codomain monotonicity of `DigitalContinuous` along `μ₁ ≤ μ₂`. -/
theorem DigitalContinuous.mono_cod {A B : Type*} {κ : SimpleGraph A} {μ₁ μ₂ : SimpleGraph B}
    {h : A → B} (hμ : μ₁ ≤ μ₂) (hh : κ.DigitalContinuous μ₁ h) : κ.DigitalContinuous μ₂ h :=
  fun _ _ ha ↦ (hh ha).imp_right (@hμ _ _)

/-- Every graph isomorphism `κ ≃g μ` is digitally continuous. -/
theorem Iso.digitalContinuous {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : κ ≃g μ) : κ.DigitalContinuous μ e := e.toHom.digitalContinuous

/-- The inverse of a graph isomorphism `κ ≃g μ` is digitally continuous. -/
theorem Iso.digitalContinuous_symm {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (e : κ ≃g μ) : μ.DigitalContinuous κ e.symm := e.symm.toHom.digitalContinuous

/-- Subtype inclusion `Subtype.val : S → A` is digitally continuous from `κ.induce S` to `κ`. -/
theorem digitalContinuous_subtypeVal {A : Type*} (κ : SimpleGraph A) (S : Set A) :
    (κ.induce S).DigitalContinuous κ Subtype.val := fun _ _ ha ↦ Or.inr ha

/-- Corestriction of a digitally continuous map to an induced subgraph containing its image. -/
theorem DigitalContinuous.subtypeMk {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) {T : Set B} (hT : ∀ a, h a ∈ T) :
    κ.DigitalContinuous (μ.induce T) (fun a ↦ ⟨h a, hT a⟩) :=
  fun _ _ ha ↦ (hh ha).imp_left Subtype.ext

/-- Restriction of `h : A → B` to an induced subgraph `κ.induce S`. -/
theorem DigitalContinuous.restrict {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) (S : Set A) :
    (κ.induce S).DigitalContinuous μ (fun s : S ↦ h s.1) :=
  hh.comp (digitalContinuous_subtypeVal κ S)

/-- `Set.codRestrict` of a digitally continuous map into an induced subgraph. -/
theorem DigitalContinuous.codRestrict {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) (T : Set B) (hT : ∀ a, h a ∈ T) :
    κ.DigitalContinuous (μ.induce T) (Set.codRestrict h T hT) :=
  hh.subtypeMk hT

/-- First projection out of the strong product `κ₁ ⊠ κ₂` is digitally continuous. -/
theorem digitalContinuous_fst {A B : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B) :
    (κ₁ ⊠ κ₂).DigitalContinuous κ₁ Prod.fst :=
  fun _ _ ha ↦ (PaperLib.GrundyDomination.strongProd_adj.mp ha).2.1

/-- Second projection out of the strong product `κ₁ ⊠ κ₂` is digitally continuous. -/
theorem digitalContinuous_snd {A B : Type*} (κ₁ : SimpleGraph A) (κ₂ : SimpleGraph B) :
    (κ₁ ⊠ κ₂).DigitalContinuous κ₂ Prod.snd :=
  fun _ _ ha ↦ (PaperLib.GrundyDomination.strongProd_adj.mp ha).2.2

/-- Pairing into a strong product `μ₁ ⊠ μ₂` is digitally continuous iff both components are. -/
theorem digitalContinuous_prodMk_iff {A B C : Type*} {κ : SimpleGraph A} {μ₁ : SimpleGraph B}
    {μ₂ : SimpleGraph C} {f : A → B} {g : A → C} :
    κ.DigitalContinuous (μ₁ ⊠ μ₂) (fun a ↦ (f a, g a)) ↔
      κ.DigitalContinuous μ₁ f ∧ κ.DigitalContinuous μ₂ g := by
  refine ⟨fun h ↦ ⟨(digitalContinuous_fst μ₁ μ₂).comp h, (digitalContinuous_snd μ₁ μ₂).comp h⟩,
    fun ⟨hf, hg⟩ a a' ha ↦ (eq_or_ne (f a, g a) (f a', g a')).elim Or.inl
      fun hne ↦ Or.inr (PaperLib.GrundyDomination.strongProd_adj.mpr ⟨hne, hf ha, hg ha⟩)⟩

/-- Pairing `a ↦ (f a, g a)` into `μ₁ ⊠ μ₂` preserves digital continuity. -/
theorem DigitalContinuous.prodMk {A B C : Type*} {κ : SimpleGraph A} {μ₁ : SimpleGraph B}
    {μ₂ : SimpleGraph C} {f : A → B} {g : A → C}
    (hf : κ.DigitalContinuous μ₁ f) (hg : κ.DigitalContinuous μ₂ g) :
    κ.DigitalContinuous (μ₁ ⊠ μ₂) (fun a ↦ (f a, g a)) :=
  digitalContinuous_prodMk_iff.mpr ⟨hf, hg⟩

/-- Product map `Prod.map f g` preserves digital continuity between strong products. -/
theorem DigitalContinuous.prodMap {A₁ A₂ B₁ B₂ : Type*} {κ₁ : SimpleGraph A₁}
    {κ₂ : SimpleGraph A₂} {μ₁ : SimpleGraph B₁} {μ₂ : SimpleGraph B₂}
    {f : A₁ → B₁} {g : A₂ → B₂}
    (hf : κ₁.DigitalContinuous μ₁ f) (hg : κ₂.DigitalContinuous μ₂ g) :
    (κ₁ ⊠ κ₂).DigitalContinuous (μ₁ ⊠ μ₂) (Prod.map f g) :=
  (hf.comp (digitalContinuous_fst κ₁ κ₂)).prodMk (hg.comp (digitalContinuous_snd κ₁ κ₂))

/-- The diagonal map `a ↦ (a, a)` is digitally continuous from `κ` to `κ ⊠ κ`. -/
theorem digitalContinuous_diag {A : Type*} (κ : SimpleGraph A) :
    κ.DigitalContinuous (κ ⊠ κ) (fun a ↦ (a, a)) :=
  (digitalContinuous_id κ).prodMk (digitalContinuous_id κ)

/-- Digital continuity on a Cartesian (box) product `κ □ ρ` is equivalent to separate digital
continuity in each variable. -/
theorem digitalContinuous_boxProd_iff {A B C : Type*} {κ : SimpleGraph A} {ρ : SimpleGraph B}
    {μ : SimpleGraph C} {G : A × B → C} :
    (κ □ ρ).DigitalContinuous μ G ↔
      (∀ b, κ.DigitalContinuous μ (fun a ↦ G (a, b))) ∧
        (∀ a, ρ.DigitalContinuous μ (fun b ↦ G (a, b))) := by
  refine ⟨fun h ↦ ⟨fun b a₁ a₂ ha ↦ h (boxProd_adj.mpr (Or.inl ⟨ha, rfl⟩)),
      fun a b₁ b₂ hb ↦ h (boxProd_adj.mpr (Or.inr ⟨hb, rfl⟩))⟩,
    fun ⟨h1, h2⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ ?_⟩
  rcases boxProd_adj.mp h with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
  · exact h1 b₁ ha
  · exact h2 a₁ hb

/-- Digital continuity preserves vertex reachability. -/
theorem DigitalContinuous.reachable {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    {h : A → B} (hh : κ.DigitalContinuous μ h) {a a' : A} (hr : κ.Reachable a a') :
    μ.Reachable (h a) (h a') := by
  obtain ⟨w⟩ := hr
  induction w with
  | nil => exact Reachable.refl _
  | @cons u v _ hadj _ ih =>
    exact ((hh hadj).elim (fun heq ↦ heq ▸ Reachable.refl _) Adj.reachable).trans ih

/-- A surjective digitally continuous image of a preconnected graph is preconnected. -/
theorem DigitalContinuous.preconnected_of_surjective {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} (hh : κ.DigitalContinuous μ h) (hsurj : Function.Surjective h)
    (hc : κ.Preconnected) : μ.Preconnected := fun b₁ b₂ ↦ by
  obtain ⟨a₁, rfl⟩ := hsurj b₁; obtain ⟨a₂, rfl⟩ := hsurj b₂
  exact hh.reachable (hc a₁ a₂)

/-- A surjective digitally continuous image of a connected graph is connected. -/
theorem DigitalContinuous.connected_of_surjective {A B : Type*} {κ : SimpleGraph A}
    {μ : SimpleGraph B} {h : A → B} (hh : κ.DigitalContinuous μ h) (hsurj : Function.Surjective h)
    (hc : κ.Connected) : μ.Connected :=
  let ⟨a₀⟩ := hc.nonempty
  { preconnected := hh.preconnected_of_surjective hsurj hc.preconnected, nonempty := ⟨h a₀⟩ }

/-- Clamping `[0, m + k]_ℤ` onto `[0, m]_ℤ` via `t ↦ min t m`. -/
def clampIntervalRight (m k : ℕ) (t : Set.Icc (0 : ℤ) ↑(m + k)) : Set.Icc (0 : ℤ) m :=
  ⟨min t.1 m, le_min t.2.1 (Nat.cast_nonneg m), min_le_right t.1 m⟩

/-- Right-clamping `[0, m + k]_ℤ → [0, m]_ℤ` is digitally continuous. -/
theorem digitalContinuous_clampIntervalRight (m k : ℕ) :
    (digitalIntervalGraph 0 ↑(m + k)).DigitalContinuous (digitalIntervalGraph 0 m)
      (clampIntervalRight m k) :=
  digitalContinuous_iff_adjOrEq.mpr fun t₁ t₂ h ↦ by
    rw [digitalIntervalGraph_adj_iff_natAbs] at h
    rw [digitalIntervalGraph_adjOrEq_iff_natAbs]
    change (min t₁.1 (m : ℤ) - min t₂.1 (m : ℤ)).natAbs ≤ 1
    omega

namespace DigitalContinuousMap

/-- Every `f : DigitalContinuousMap κ μ` sends adjacent pairs to `AdjOrEq` pairs. -/
theorem map_adj {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (f : DigitalContinuousMap κ μ) {a a' : A} (ha : κ.Adj a a') : μ.AdjOrEq (f a) (f a') :=
  f.digitalContinuous.adjOrEq ha

/-- Every `f : DigitalContinuousMap κ μ` preserves reflexive adjacency `AdjOrEq`. -/
theorem map_adjOrEq {A B : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B}
    (f : DigitalContinuousMap κ μ) {a a' : A} (ha : κ.AdjOrEq a a') : μ.AdjOrEq (f a) (f a') :=
  f.digitalContinuous.map_adjOrEq ha

/-- Coercion of `DigitalContinuousMap.id κ` is `_root_.id`. -/
theorem coe_id {A : Type*} (κ : SimpleGraph A) :
    ((DigitalContinuousMap.id κ : DigitalContinuousMap κ κ) : A → A) = _root_.id := rfl

/-- Coercion of `DigitalContinuousMap.const κ μ b` is `Function.const A b`. -/
theorem coe_const {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) (b : B) :
    ((const κ μ b : DigitalContinuousMap κ μ) : A → B) = Function.const A b := rfl

/-- Coercion of `DigitalContinuousMap.comp g f` is `g ∘ f`. -/
theorem coe_comp {A B C : Type*} {κ : SimpleGraph A} {μ : SimpleGraph B} {ν : SimpleGraph C}
    (g : DigitalContinuousMap μ ν) (f : DigitalContinuousMap κ μ) :
    ((g.comp f : DigitalContinuousMap κ ν) : A → C) = g ∘ f := rfl

/-- Bundled subtype inclusion `(κ.induce S) → κ`. -/
def subtypeVal {A : Type*} (κ : SimpleGraph A) (S : Set A) :
    DigitalContinuousMap (κ.induce S) κ :=
  ⟨Subtype.val, digitalContinuous_subtypeVal κ S⟩

/-- Evaluation of `DigitalContinuousMap.subtypeVal`. -/
@[simp, grind =] theorem subtypeVal_apply {A : Type*} (κ : SimpleGraph A) (S : Set A) (u : S) :
    subtypeVal κ S u = u.1 := rfl

/-- Bundled first projection `(κ ⊠ μ) → κ`. -/
def fst {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) :
    DigitalContinuousMap (κ ⊠ μ) κ :=
  ⟨Prod.fst, digitalContinuous_fst κ μ⟩

/-- Evaluation of `DigitalContinuousMap.fst`. -/
@[simp, grind =] theorem fst_apply {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (p : A × B) : fst κ μ p = p.1 := rfl

/-- Bundled second projection `(κ ⊠ μ) → μ`. -/
def snd {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B) :
    DigitalContinuousMap (κ ⊠ μ) μ :=
  ⟨Prod.snd, digitalContinuous_snd κ μ⟩

/-- Evaluation of `DigitalContinuousMap.snd`. -/
@[simp, grind =] theorem snd_apply {A B : Type*} (κ : SimpleGraph A) (μ : SimpleGraph B)
    (p : A × B) : snd κ μ p = p.2 := rfl

/-- Bundled pairing `ρ → (κ ⊠ μ)` of two digitally continuous maps. -/
def prodMk {A B C : Type*} {ρ : SimpleGraph A} {κ : SimpleGraph B} {μ : SimpleGraph C}
    (f : DigitalContinuousMap ρ κ) (g : DigitalContinuousMap ρ μ) :
    DigitalContinuousMap ρ (κ ⊠ μ) :=
  ⟨fun a ↦ (f a, g a), f.digitalContinuous.prodMk g.digitalContinuous⟩

/-- Evaluation of `DigitalContinuousMap.prodMk`. -/
@[simp, grind =] theorem prodMk_apply {A B C : Type*} {ρ : SimpleGraph A} {κ : SimpleGraph B}
    {μ : SimpleGraph C} (f : DigitalContinuousMap ρ κ) (g : DigitalContinuousMap ρ μ) (a : A) :
    prodMk f g a = (f a, g a) := rfl

/-- Bundled strong-product map `(ρ ⊠ μ) → (κ ⊠ ν)`. -/
def prodMap {A B C D : Type*} {ρ : SimpleGraph A} {κ : SimpleGraph B} {μ : SimpleGraph C}
    {ν : SimpleGraph D} (f : DigitalContinuousMap ρ κ) (g : DigitalContinuousMap μ ν) :
    DigitalContinuousMap (ρ ⊠ μ) (κ ⊠ ν) :=
  ⟨Prod.map f g, f.digitalContinuous.prodMap g.digitalContinuous⟩

/-- Evaluation of `DigitalContinuousMap.prodMap`. -/
@[simp, grind =] theorem prodMap_apply {A B C D : Type*} {ρ : SimpleGraph A} {κ : SimpleGraph B}
    {μ : SimpleGraph C} {ν : SimpleGraph D} (f : DigitalContinuousMap ρ κ)
    (g : DigitalContinuousMap μ ν) (p : A × C) :
    prodMap f g p = (f p.1, g p.2) := rfl

end DigitalContinuousMap

end UnifiedContinuityAPI

end SimpleGraph
