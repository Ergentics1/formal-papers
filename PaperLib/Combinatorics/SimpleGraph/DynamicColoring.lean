/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.DegenerateMixing
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Data.ENat.Lattice
import Mathlib.Tactic.Linarith

/-!
# Dynamic Colorings and the $r$-Dynamic Chromatic Number of Simple Graphs

This module develops $r$-dynamic vertex colorings and the $r$-dynamic chromatic number $\chi_r(G)$
on canonical `Mathlib` `SimpleGraph` carriers:

1. **Definitions and API (`SimpleGraph.IsRDynamicAt`, `SimpleGraph.IsRDynamicColoring`,
   `SimpleGraph.RDynamicColorable`, `SimpleGraph.rDynamicChromaticNumber`)**:
   A proper vertex coloring $c : V \to C$ is $r$-dynamic if every vertex $v$ satisfies
   $\min\{r, |N_G(v)|\} \le |c(N_G(v))|$ in $\mathbb{N}\cup\{\infty\}$ (matching
   $\min\{r, \deg_G(v)\} \le |c(N_G(v))|$ on locally finite graphs). We develop `_def`/`_iff`
   characterizations, finset neighborhood reductions, composition/isomorphism invariance,
   colorability monotonicity, and canonical `rDynamicChromaticNumber` attainment and bounds.
2. **General bounds, stabilization, and monotonicity**:
   Identifies $\chi_0(G) = \chi_1(G) = \chi(G)$, establishes monotonicity $\chi(G) = \chi_1(G) \le
   \chi_r(G) \le \chi_s(G)$ for $r \le s$, proves the maximum-degree lower bound
   $\min\{r, \Delta(G)\} + 1 \le \chi_r(G)$ on nonempty finite graphs, and proves stabilization
   $\chi_r(G) = \chi_{\Delta(G)}(G)$ for $r \ge \Delta(G)$.
3. **Exact evaluations on canonical graph families**:
   Evaluates $\chi_r(\bot) = 1$, $\chi_r(\top) = |V|$, and the full Montgomery–Jahanbekam formula
   for $\chi_r(C_p)$ ($p \ge 3$, $r \ge 2$): $5$ for $p = 5$, $3$ for $3 \mid p$, and $4$
   otherwise.

## Main declarations

- `SimpleGraph.IsRDynamicAt`, `SimpleGraph.IsRDynamicColoring`, `SimpleGraph.RDynamicColorable`,
  `SimpleGraph.rDynamicChromaticNumber`
- `SimpleGraph.isRDynamicAt_iff_card_image`, `SimpleGraph.Iso.isRDynamicColoring_comp_iff`,
  `SimpleGraph.rDynamicChromaticNumber_le_iff`, `SimpleGraph.le_rDynamicChromaticNumber_iff`,
  `SimpleGraph.rDynamicChromaticNumber_eq_iff`, `SimpleGraph.Iso.rDynamicChromaticNumber_eq`
- `SimpleGraph.chromaticNumber_le_rDynamicChromaticNumber`,
  `SimpleGraph.rDynamicChromaticNumber_zero`, `SimpleGraph.rDynamicChromaticNumber_one`,
  `SimpleGraph.rDynamicChromaticNumber_mono`,
  `SimpleGraph.min_maxDegree_add_one_le_rDynamicChromaticNumber`,
  `SimpleGraph.rDynamicChromaticNumber_eq_of_maxDegree_le`
- `SimpleGraph.rDynamicChromaticNumber_bot`, `SimpleGraph.rDynamicChromaticNumber_top`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph_three`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph_four`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph_five`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph_of_dvd_three`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph_of_not_dvd_three`,
  `SimpleGraph.rDynamicChromaticNumber_cycleGraph`
-/

public section

open scoped Finset

namespace SimpleGraph

open PaperLib.SimpleGraph (IsProperColoring)

/-! ### 1. Definitions and Core API -/

section DynamicColoringDefs

variable {V W C C' : Type*}

/-- Vertex `v : V` satisfies the `r`-dynamic neighborhood condition under coloring `c : V → C` in
`G : SimpleGraph V`: at least `min r |N_G(v)|` distinct colors appear in `N_G(v)`. -/
def IsRDynamicAt (G : SimpleGraph V) (r : ℕ) (c : V → C) (v : V) : Prop :=
  min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard

theorem isRDynamicAt_def (G : SimpleGraph V) (r : ℕ) (c : V → C) (v : V) :
    G.IsRDynamicAt r c v =
      (min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard) := by
  rw [IsRDynamicAt]

@[simp, grind =]
theorem isRDynamicAt_iff {G : SimpleGraph V} {r : ℕ} {c : V → C} {v : V} :
    G.IsRDynamicAt r c v ↔
      min (r : ℕ∞) (G.neighborSet v).encard ≤ (c '' G.neighborSet v).encard := by
  rw [IsRDynamicAt]

theorem isRDynamicAt_zero (G : SimpleGraph V) (c : V → C) (v : V) :
    G.IsRDynamicAt 0 c v := by
  simp [isRDynamicAt_iff]

theorem isRDynamicAt_one (G : SimpleGraph V) (c : V → C) (v : V) :
    G.IsRDynamicAt 1 c v := by
  rw [isRDynamicAt_iff]
  by_cases hne : (G.neighborSet v).Nonempty
  · exact (min_le_left _ _).trans (Set.one_le_encard_iff_nonempty.mpr (hne.image c))
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

theorem IsRDynamicAt.of_le {G : SimpleGraph V} {r s : ℕ} {c : V → C} {v : V}
    (h : G.IsRDynamicAt s c v) (hrs : r ≤ s) : G.IsRDynamicAt r c v := by
  rw [isRDynamicAt_iff] at h ⊢
  exact (min_le_min_right _ (Nat.cast_le.mpr hrs)).trans h

/-- Finite-neighborhood characterization of `IsRDynamicAt`: `min r (G.degree v)` is at most the
cardinality of `c '' G.neighborFinset v`. -/
theorem isRDynamicAt_iff_card_image {G : SimpleGraph V} {r : ℕ} {c : V → C} {v : V}
    [Fintype (G.neighborSet v)] [DecidableEq C] :
    G.IsRDynamicAt r c v ↔ min r (G.degree v) ≤ ((G.neighborFinset v).image c).card := by
  rw [isRDynamicAt_iff, G.encard_neighborSet]
  have himg : c '' G.neighborSet v = (((G.neighborFinset v).image c : Finset C) : Set C) := by
    ext a
    simp
  rw [himg, Set.encard_coe_eq_coe_finsetCard]
  rcases le_total r (G.degree v) with hle | hle
  · have hcoe : (r : ℕ∞) ≤ (G.degree v : ℕ∞) := Nat.cast_le.mpr hle
    rw [min_eq_left hcoe, min_eq_left hle, Nat.cast_le]
  · have hcoe : (G.degree v : ℕ∞) ≤ (r : ℕ∞) := Nat.cast_le.mpr hle
    rw [min_eq_right hcoe, min_eq_right hle, Nat.cast_le]

theorem IsRDynamicAt.of_injective_comp {G : SimpleGraph V} {r : ℕ} {c : V → C} {f : C → C'}
    {v : V} (h : G.IsRDynamicAt r c v) (hf : Function.Injective f) :
    G.IsRDynamicAt r (f ∘ c) v := by
  rw [isRDynamicAt_iff] at h ⊢
  rw [Set.image_comp, hf.encard_image]
  exact h

theorem isRDynamicAt_of_comp_injective {G : SimpleGraph V} {r : ℕ} {c : V → C} {f : C → C'}
    {v : V} (h : G.IsRDynamicAt r (f ∘ c) v) : G.IsRDynamicAt r c v := by
  rw [isRDynamicAt_iff] at h ⊢
  rw [Set.image_comp] at h
  exact h.trans (Set.encard_image_le f _)

theorem isRDynamicAt_of_injective (G : SimpleGraph V) (r : ℕ) {c : V → C}
    (hc : Function.Injective c) (v : V) : G.IsRDynamicAt r c v := by
  rw [isRDynamicAt_iff, hc.encard_image]
  exact min_le_right _ _

theorem Iso.isRDynamicAt_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} {c : W → C} {v : V} :
    G.IsRDynamicAt r (c ∘ e) v ↔ H.IsRDynamicAt r c (e v) := by
  have hnb : e '' G.neighborSet v = H.neighborSet (e v) := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, e.apply_symm_apply w⟩⟩
    · rintro ⟨u, hu, rfl⟩
      exact e.map_rel_iff.mpr hu
    · rw [mem_neighborSet, ← e.map_adj_iff, e.apply_symm_apply]
      exact hw
  have henc : (G.neighborSet v).encard = (H.neighborSet (e v)).encard := by
    rw [← hnb, e.injective.encard_image]
  have himg : (c ∘ e) '' G.neighborSet v = c '' H.neighborSet (e v) := by
    rw [Set.image_comp, hnb]
  simp only [isRDynamicAt_iff, henc, himg]

/-- An `r`-dynamic coloring of `G : SimpleGraph V`: a proper vertex coloring `c : V → C` in which
every vertex satisfies the `r`-dynamic neighborhood condition. -/
def IsRDynamicColoring (G : SimpleGraph V) (r : ℕ) (c : V → C) : Prop :=
  IsProperColoring G c ∧ ∀ v : V, G.IsRDynamicAt r c v

theorem isRDynamicColoring_def (G : SimpleGraph V) (r : ℕ) (c : V → C) :
    G.IsRDynamicColoring r c = (IsProperColoring G c ∧ ∀ v : V, G.IsRDynamicAt r c v) := by
  rw [IsRDynamicColoring]

@[simp, grind =]
theorem isRDynamicColoring_iff {G : SimpleGraph V} {r : ℕ} {c : V → C} :
    G.IsRDynamicColoring r c ↔ IsProperColoring G c ∧ ∀ v : V, G.IsRDynamicAt r c v := by
  rw [IsRDynamicColoring]

theorem IsRDynamicColoring.isProperColoring {G : SimpleGraph V} {r : ℕ} {c : V → C}
    (h : G.IsRDynamicColoring r c) : IsProperColoring G c :=
  (isRDynamicColoring_iff.mp h).1

theorem IsRDynamicColoring.at {G : SimpleGraph V} {r : ℕ} {c : V → C}
    (h : G.IsRDynamicColoring r c) (v : V) : G.IsRDynamicAt r c v :=
  (isRDynamicColoring_iff.mp h).2 v

/-- Bundle an `r`-dynamic coloring as a Mathlib proper `G.Coloring C`. -/
def IsRDynamicColoring.toColoring {G : SimpleGraph V} {r : ℕ} {c : V → C}
    (h : G.IsRDynamicColoring r c) : G.Coloring C :=
  h.isProperColoring.toColoring

@[simp]
theorem IsRDynamicColoring.coe_toColoring {G : SimpleGraph V} {r : ℕ} {c : V → C}
    (h : G.IsRDynamicColoring r c) : ⇑h.toColoring = c := by
  rw [IsRDynamicColoring.toColoring, PaperLib.SimpleGraph.IsProperColoring.coe_toColoring]

theorem IsRDynamicColoring.of_le {G : SimpleGraph V} {r s : ℕ} {c : V → C}
    (h : G.IsRDynamicColoring s c) (hrs : r ≤ s) : G.IsRDynamicColoring r c :=
  isRDynamicColoring_iff.mpr ⟨h.isProperColoring, fun v ↦ (h.at v).of_le hrs⟩

theorem IsRDynamicColoring.of_injective_comp {G : SimpleGraph V} {r : ℕ} {c : V → C} {f : C → C'}
    (h : G.IsRDynamicColoring r c) (hf : Function.Injective f) :
    G.IsRDynamicColoring r (f ∘ c) :=
  isRDynamicColoring_iff.mpr
    ⟨fun _ _ hadj hfeq ↦ h.isProperColoring hadj (hf hfeq),
      fun v ↦ (h.at v).of_injective_comp hf⟩

theorem isRDynamicColoring_of_comp_injective {G : SimpleGraph V} {r : ℕ} {c : V → C} {f : C → C'}
    (h : G.IsRDynamicColoring r (f ∘ c)) : G.IsRDynamicColoring r c :=
  isRDynamicColoring_iff.mpr
    ⟨fun _ _ hadj heq ↦ h.isProperColoring hadj (congrArg f heq),
      fun v ↦ isRDynamicAt_of_comp_injective (h.at v)⟩

theorem isRDynamicColoring_of_injective (G : SimpleGraph V) (r : ℕ) {c : V → C}
    (hc : Function.Injective c) : G.IsRDynamicColoring r c :=
  isRDynamicColoring_iff.mpr
    ⟨fun _ _ hadj heq ↦ G.ne_of_adj hadj (hc heq), fun v ↦ isRDynamicAt_of_injective G r hc v⟩

theorem isRDynamicColoring_zero_iff {G : SimpleGraph V} {c : V → C} :
    G.IsRDynamicColoring 0 c ↔ IsProperColoring G c := by
  simp [isRDynamicColoring_iff]

theorem isRDynamicColoring_one_iff {G : SimpleGraph V} {c : V → C} :
    G.IsRDynamicColoring 1 c ↔ IsProperColoring G c :=
  ⟨IsRDynamicColoring.isProperColoring,
    fun h ↦ isRDynamicColoring_iff.mpr ⟨h, fun v ↦ isRDynamicAt_one G c v⟩⟩

/-- Finite-graph characterization of `IsRDynamicColoring` via vertex degrees and image
cardinalities. -/
theorem isRDynamicColoring_iff_card_image {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    [DecidableEq C] {r : ℕ} {c : V → C} :
    G.IsRDynamicColoring r c ↔
      IsProperColoring G c ∧ ∀ v : V, min r (G.degree v) ≤ ((G.neighborFinset v).image c).card :=
  isRDynamicColoring_iff.trans (and_congr_right fun _ ↦ forall_congr' fun _ ↦
    isRDynamicAt_iff_card_image)

/-- Every `Δ(G)`-dynamic coloring on a finite graph is `r`-dynamic for all `r ≥ Δ(G)`. -/
theorem isRDynamicColoring_of_maxDegree_le {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {r : ℕ} {c : V → C} (h : G.IsRDynamicColoring G.maxDegree c) (hr : G.maxDegree ≤ r) :
    G.IsRDynamicColoring r c := by
  refine isRDynamicColoring_iff.mpr ⟨h.isProperColoring, fun v ↦ ?_⟩
  have hv := h.at v
  rw [isRDynamicAt_iff, G.encard_neighborSet] at hv ⊢
  have hdeg : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
  have h1 : min (r : ℕ∞) (G.degree v : ℕ∞) = G.degree v :=
    min_eq_right (Nat.cast_le.mpr (hdeg.trans hr))
  have h2 : min (G.maxDegree : ℕ∞) (G.degree v : ℕ∞) = G.degree v :=
    min_eq_right (Nat.cast_le.mpr hdeg)
  rwa [h1, ← h2]

/-- Transport of `r`-dynamic colorings along a graph isomorphism. -/
theorem Iso.isRDynamicColoring_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r : ℕ} {c : W → C} :
    G.IsRDynamicColoring r (c ∘ e) ↔ H.IsRDynamicColoring r c := by
  rw [isRDynamicColoring_iff, isRDynamicColoring_iff]
  refine ⟨fun ⟨hp, hd⟩ ↦ ⟨fun u v hadj ↦ ?_, fun w ↦ ?_⟩,
      fun ⟨hp, hd⟩ ↦ ⟨fun u v hadj ↦ hp (e.map_rel_iff.mpr hadj),
        fun v ↦ (e.isRDynamicAt_comp_iff).mpr (hd (e v))⟩⟩
  · have := hp ((e.symm).map_rel_iff.mpr hadj)
    simpa [Function.comp_apply] using this
  · simpa using (e.isRDynamicAt_comp_iff (v := e.symm w) (r := r) (c := c)).mp (hd (e.symm w))

/-- `G` is `r`-dynamically `n`-colorable if it admits an `r`-dynamic coloring using `Fin n`. -/
def RDynamicColorable (G : SimpleGraph V) (r n : ℕ) : Prop :=
  ∃ c : V → Fin n, G.IsRDynamicColoring r c

theorem rDynamicColorable_def (G : SimpleGraph V) (r n : ℕ) :
    G.RDynamicColorable r n = ∃ c : V → Fin n, G.IsRDynamicColoring r c := by
  rw [RDynamicColorable]

@[simp, grind =]
theorem rDynamicColorable_iff {G : SimpleGraph V} {r n : ℕ} :
    G.RDynamicColorable r n ↔ ∃ c : V → Fin n, G.IsRDynamicColoring r c := by
  rw [RDynamicColorable]

theorem RDynamicColorable.mono_colors {G : SimpleGraph V} {r m n : ℕ}
    (hmn : m ≤ n) (h : G.RDynamicColorable r m) : G.RDynamicColorable r n := by
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp h
  exact rDynamicColorable_iff.mpr
    ⟨Fin.castLE hmn ∘ c, hc.of_injective_comp (Fin.castLE_injective hmn)⟩

theorem RDynamicColorable.of_le {G : SimpleGraph V} {r s n : ℕ}
    (h : G.RDynamicColorable s n) (hrs : r ≤ s) : G.RDynamicColorable r n := by
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp h
  exact rDynamicColorable_iff.mpr ⟨c, hc.of_le hrs⟩

theorem RDynamicColorable.colorable {G : SimpleGraph V} {r n : ℕ}
    (h : G.RDynamicColorable r n) : G.Colorable n := by
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp h
  exact ⟨hc.toColoring⟩

theorem RDynamicColorable.of_isEmpty [IsEmpty V] (G : SimpleGraph V) (r n : ℕ) :
    G.RDynamicColorable r n :=
  rDynamicColorable_iff.mpr ⟨isEmptyElim,
    isRDynamicColoring_iff.mpr ⟨fun u ↦ isEmptyElim u, fun v ↦ isEmptyElim v⟩⟩

theorem rDynamicColorable_zero_iff {G : SimpleGraph V} {r : ℕ} :
    G.RDynamicColorable r 0 ↔ IsEmpty V :=
  ⟨fun h ↦ let ⟨c, _⟩ := rDynamicColorable_iff.mp h; Function.isEmpty c,
    fun _ ↦ .of_isEmpty G r 0⟩

theorem rDynamicColorable_zero_r_iff {G : SimpleGraph V} {n : ℕ} :
    G.RDynamicColorable 0 n ↔ G.Colorable n :=
  ⟨RDynamicColorable.colorable, fun ⟨c⟩ ↦ rDynamicColorable_iff.mpr
    ⟨c, isRDynamicColoring_zero_iff.mpr c.isProperColoring⟩⟩

theorem rDynamicColorable_one_r_iff {G : SimpleGraph V} {n : ℕ} :
    G.RDynamicColorable 1 n ↔ G.Colorable n :=
  ⟨RDynamicColorable.colorable, fun ⟨c⟩ ↦ rDynamicColorable_iff.mpr
    ⟨c, isRDynamicColoring_one_iff.mpr c.isProperColoring⟩⟩

theorem rDynamicColorable_of_isRDynamicColoring {G : SimpleGraph V} {r : ℕ} {c : V → C}
    [Fintype C] (hc : G.IsRDynamicColoring r c) : G.RDynamicColorable r (Fintype.card C) :=
  rDynamicColorable_iff.mpr
    ⟨Fintype.equivFin C ∘ c, hc.of_injective_comp (Fintype.equivFin C).injective⟩

theorem rDynamicColorable_card_of_fintype (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    G.RDynamicColorable r (Fintype.card V) :=
  rDynamicColorable_of_isRDynamicColoring
    (isRDynamicColoring_of_injective G r Function.injective_id)

theorem Iso.rDynamicColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {r n : ℕ} : G.RDynamicColorable r n ↔ H.RDynamicColorable r n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := SimpleGraph.rDynamicColorable_iff.mp h
    exact SimpleGraph.rDynamicColorable_iff.mpr
      ⟨c ∘ e.symm, (e.symm.isRDynamicColoring_comp_iff).mpr hc⟩
  · obtain ⟨c, hc⟩ := SimpleGraph.rDynamicColorable_iff.mp h
    exact SimpleGraph.rDynamicColorable_iff.mpr
      ⟨c ∘ e, (e.isRDynamicColoring_comp_iff).mpr hc⟩

theorem rDynamicColorable_iff_exists_bdd_nat {G : SimpleGraph V} {r n : ℕ} :
    G.RDynamicColorable r n ↔ ∃ c : V → ℕ, G.IsRDynamicColoring r c ∧ ∀ v : V, c v < n := by
  rw [rDynamicColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨fun v ↦ (c v).val, hc.of_injective_comp Fin.val_injective,
      fun v ↦ (c v).isLt⟩,
    fun ⟨c, hc, hlt⟩ ↦ ⟨fun v ↦ ⟨c v, hlt v⟩, ?_⟩⟩
  refine isRDynamicColoring_of_comp_injective (f := Fin.val) ?_
  have heq : (Fin.val ∘ fun v ↦ (⟨c v, hlt v⟩ : Fin n)) = c := by
    ext v
    rfl
  rwa [heq]

/-- The `r`-dynamic chromatic number `χ_r(G) : ℕ∞` of `G : SimpleGraph V`, defined as the infimum
of natural numbers `n` such that `G` admits an `r`-dynamic `n`-coloring (`⊤` if none exists). -/
noncomputable def rDynamicChromaticNumber (G : SimpleGraph V) (r : ℕ) : ℕ∞ :=
  ⨅ n ∈ Set.ofPred (G.RDynamicColorable r), (n : ℕ∞)

theorem rDynamicChromaticNumber_def (G : SimpleGraph V) (r : ℕ) :
    G.rDynamicChromaticNumber r = ⨅ n ∈ Set.ofPred (G.RDynamicColorable r), (n : ℕ∞) := by
  rw [rDynamicChromaticNumber]

theorem rDynamicChromaticNumber_bddBelow (G : SimpleGraph V) (r : ℕ) :
    BddBelow {n : ℕ | G.RDynamicColorable r n} :=
  ⟨0, fun _ _ ↦ Nat.zero_le _⟩

theorem RDynamicColorable.rDynamicChromaticNumber_eq_sInf {G : SimpleGraph V} {r n : ℕ}
    (h : G.RDynamicColorable r n) :
    G.rDynamicChromaticNumber r = sInf {n' : ℕ | G.RDynamicColorable r n'} := by
  rw [ENat.natCast_sInf, rDynamicChromaticNumber_def]
  exact ⟨n, h⟩

theorem RDynamicColorable.rDynamicChromaticNumber_le {G : SimpleGraph V} {r n : ℕ}
    (h : G.RDynamicColorable r n) : G.rDynamicChromaticNumber r ≤ n := by
  rw [h.rDynamicChromaticNumber_eq_sInf, Nat.cast_le]
  exact Nat.sInf_le h

theorem rDynamicChromaticNumber_ne_top_iff_exists {G : SimpleGraph V} {r : ℕ} :
    G.rDynamicChromaticNumber r ≠ ⊤ ↔ ∃ n : ℕ, G.RDynamicColorable r n := by
  rw [rDynamicChromaticNumber_def]
  simp only [ne_eq, iInf_eq_top, Set.mem_ofPred_eq, ENat.natCast_ne_top, imp_false, not_forall,
    not_not]

theorem rDynamicChromaticNumber_ne_top_of_finite (G : SimpleGraph V) [Finite V] (r : ℕ) :
    G.rDynamicChromaticNumber r ≠ ⊤ := by
  cases nonempty_fintype V
  exact rDynamicChromaticNumber_ne_top_iff_exists.mpr
    ⟨Fintype.card V, rDynamicColorable_card_of_fintype G r⟩

/-- Upper-bound characterization of `rDynamicChromaticNumber`: `χ_r(G) ≤ n` iff `G` is
`r`-dynamically `n`-colorable. -/
theorem rDynamicChromaticNumber_le_iff {G : SimpleGraph V} {r n : ℕ} :
    G.rDynamicChromaticNumber r ≤ n ↔ G.RDynamicColorable r n := by
  refine ⟨fun h ↦ ?_, RDynamicColorable.rDynamicChromaticNumber_le⟩
  have hne : G.rDynamicChromaticNumber r ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top n)).ne
  obtain ⟨m, hm⟩ := rDynamicChromaticNumber_ne_top_iff_exists.mp hne
  rw [hm.rDynamicChromaticNumber_eq_sInf, Nat.cast_le] at h
  have hmem : G.RDynamicColorable r (sInf {k | G.RDynamicColorable r k}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {k | G.RDynamicColorable r k}.Nonempty)
  exact hmem.mono_colors h

/-- Lower-bound characterization of `rDynamicChromaticNumber`: `n ≤ χ_r(G)` iff no `m < n` yields
an `r`-dynamic `m`-coloring of `G`. -/
theorem le_rDynamicChromaticNumber_iff {G : SimpleGraph V} {r n : ℕ} :
    (n : ℕ∞) ≤ G.rDynamicChromaticNumber r ↔ ∀ m < n, ¬ G.RDynamicColorable r m := by
  refine ⟨fun h m hm hcol ↦ ?_, fun h ↦ ?_⟩
  · have h1 := h.trans hcol.rDynamicChromaticNumber_le
    rw [Nat.cast_le] at h1
    exact (Nat.not_le_of_gt hm) h1
  · by_contra! hlt
    have hk : G.rDynamicChromaticNumber r ≠ ⊤ := hlt.ne_top
    obtain ⟨m, hm⟩ := rDynamicChromaticNumber_ne_top_iff_exists.mp hk
    have hs : G.RDynamicColorable r (G.rDynamicChromaticNumber r).toNat := by
      rw [hm.rDynamicChromaticNumber_eq_sInf, ENat.toNat_natCast]
      exact Nat.sInf_mem (⟨m, hm⟩ : {k | G.RDynamicColorable r k}.Nonempty)
    have hltNat : (G.rDynamicChromaticNumber r).toNat < n := by
      have hcast : (((G.rDynamicChromaticNumber r).toNat : ℕ) : ℕ∞) < n := by
        rwa [ENat.natCast_toNat hk]
      exact Nat.cast_lt.mp hcast
    exact h _ hltNat hs

/-- Exactness characterization of `rDynamicChromaticNumber`: `χ_r(G) = n` iff `G` is
`r`-dynamically `n`-colorable and not `r`-dynamically `m`-colorable for any `m < n`. -/
theorem rDynamicChromaticNumber_eq_iff {G : SimpleGraph V} {r n : ℕ} :
    G.rDynamicChromaticNumber r = n ↔
      G.RDynamicColorable r n ∧ ∀ m < n, ¬ G.RDynamicColorable r m := by
  rw [le_antisymm_iff, rDynamicChromaticNumber_le_iff, le_rDynamicChromaticNumber_iff]

/-- Every finite `rDynamicChromaticNumber` is attained by an `r`-dynamic coloring. -/
theorem rDynamicChromaticNumber_spec {G : SimpleGraph V} {r : ℕ}
    (h : G.rDynamicChromaticNumber r ≠ ⊤) :
    G.RDynamicColorable r (G.rDynamicChromaticNumber r).toNat :=
  rDynamicChromaticNumber_le_iff.mp (by rw [ENat.natCast_toNat h])

/-- Every finite graph satisfies `χ_r(G) ≤ |V|`. -/
theorem rDynamicChromaticNumber_le_card (G : SimpleGraph V) [Fintype V] (r : ℕ) :
    G.rDynamicChromaticNumber r ≤ Fintype.card V :=
  (rDynamicColorable_card_of_fintype G r).rDynamicChromaticNumber_le

/-- Invariance of `rDynamicChromaticNumber` under graph isomorphism. -/
theorem Iso.rDynamicChromaticNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (r : ℕ) : G.rDynamicChromaticNumber r = H.rDynamicChromaticNumber r := by
  refine le_antisymm ?_ ?_ <;> rw [rDynamicChromaticNumber_def]
  · refine le_iInf₂ fun n hn ↦ ?_
    exact ((e.rDynamicColorable_iff).mpr hn).rDynamicChromaticNumber_le
  · refine le_iInf₂ fun n hn ↦ ?_
    exact ((e.rDynamicColorable_iff).mp hn).rDynamicChromaticNumber_le

end DynamicColoringDefs

/-! ### 2. General Bounds, Monotonicity, and Stabilization -/

section BoundsAndMonotonicity

variable {V : Type*}

/-- The ordinary chromatic number never exceeds `χ_r(G)`. -/
theorem chromaticNumber_le_rDynamicChromaticNumber (G : SimpleGraph V) (r : ℕ) :
    G.chromaticNumber ≤ G.rDynamicChromaticNumber r := by
  rw [rDynamicChromaticNumber_def]
  refine le_iInf₂ fun n hn ↦ ?_
  exact hn.colorable.chromaticNumber_le

/-- At `r = 0`, `χ_0(G) = χ(G)`. -/
@[simp]
theorem rDynamicChromaticNumber_zero (G : SimpleGraph V) :
    G.rDynamicChromaticNumber 0 = G.chromaticNumber := by
  refine le_antisymm ?_ (chromaticNumber_le_rDynamicChromaticNumber G 0)
  rw [chromaticNumber_eq_biInf]
  refine le_iInf₂ fun n hn ↦ ?_
  exact (rDynamicColorable_zero_r_iff.mpr hn).rDynamicChromaticNumber_le

/-- At `r = 1`, `χ_1(G) = χ(G)`. -/
@[simp]
theorem rDynamicChromaticNumber_one (G : SimpleGraph V) :
    G.rDynamicChromaticNumber 1 = G.chromaticNumber := by
  refine le_antisymm ?_ (chromaticNumber_le_rDynamicChromaticNumber G 1)
  rw [chromaticNumber_eq_biInf]
  refine le_iInf₂ fun n hn ↦ ?_
  exact (rDynamicColorable_one_r_iff.mpr hn).rDynamicChromaticNumber_le

/-- Monotonicity of `rDynamicChromaticNumber` in the threshold `r`. -/
theorem rDynamicChromaticNumber_mono (G : SimpleGraph V) {r s : ℕ} (hrs : r ≤ s) :
    G.rDynamicChromaticNumber r ≤ G.rDynamicChromaticNumber s := by
  rw [rDynamicChromaticNumber_def]
  refine le_iInf₂ fun n hn ↦ ?_
  exact (hn.of_le hrs).rDynamicChromaticNumber_le

/-- Vertex-degree lower bound: `min r (G.degree v) + 1 ≤ χ_r(G)`. -/
theorem min_add_one_le_rDynamicChromaticNumber_of_degree {G : SimpleGraph V} {v : V}
    [Fintype (G.neighborSet v)] (r : ℕ) :
    ((min r (G.degree v) + 1 : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r := by
  rw [le_rDynamicChromaticNumber_iff]
  intro m hm hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  have hat := hc.at v
  rw [isRDynamicAt_iff_card_image] at hat
  have hnot : c v ∉ (G.neighborFinset v).image c := by
    simp only [Finset.mem_image, mem_neighborFinset, not_exists, not_and]
    intro w hw heq
    exact hc.isProperColoring hw heq.symm
  have hcard : ((G.neighborFinset v).image c).card + 1 ≤ m := by
    rw [← Finset.card_insert_of_notMem hnot]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  omega

/-- Maximum-degree lower bound: `min r G.maxDegree + 1 ≤ χ_r(G)` on any nonempty finite graph. -/
theorem min_maxDegree_add_one_le_rDynamicChromaticNumber (G : SimpleGraph V) [Fintype V]
    [Nonempty V] [DecidableRel G.Adj] (r : ℕ) :
    ((min r G.maxDegree + 1 : ℕ) : ℕ∞) ≤ G.rDynamicChromaticNumber r := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  rw [hv]
  exact min_add_one_le_rDynamicChromaticNumber_of_degree r

/-- Stabilization above `Δ(G)`: for `G.maxDegree ≤ r`, `χ_r(G) = χ_{Δ(G)}(G)`. -/
theorem rDynamicChromaticNumber_eq_of_maxDegree_le (G : SimpleGraph V) [Fintype V]
    [DecidableRel G.Adj] {r : ℕ} (hr : G.maxDegree ≤ r) :
    G.rDynamicChromaticNumber r = G.rDynamicChromaticNumber G.maxDegree := by
  refine le_antisymm ?_ (G.rDynamicChromaticNumber_mono hr)
  have hne : G.rDynamicChromaticNumber G.maxDegree ≠ ⊤ :=
    rDynamicChromaticNumber_ne_top_of_finite G G.maxDegree
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp (rDynamicChromaticNumber_spec hne)
  have hcol : G.RDynamicColorable r (G.rDynamicChromaticNumber G.maxDegree).toNat :=
    rDynamicColorable_iff.mpr ⟨c, isRDynamicColoring_of_maxDegree_le hc hr⟩
  exact hcol.rDynamicChromaticNumber_le.trans_eq (ENat.natCast_toNat hne)

end BoundsAndMonotonicity

/-! ### 3. Canonical Graph Families: Edgeless, Complete, and Cycle Graphs -/

section CompleteAndCycleGraphs

variable {V : Type*}

/-- Every graph on an empty vertex type has `χ_r(G) = 0`. -/
theorem rDynamicChromaticNumber_of_isEmpty (G : SimpleGraph V) [IsEmpty V] (r : ℕ) :
    G.rDynamicChromaticNumber r = 0 := by
  rw [← Nat.cast_zero, rDynamicChromaticNumber_eq_iff]
  exact ⟨.of_isEmpty G r 0, fun m hm ↦ (Nat.not_lt_zero m hm).elim⟩

/-- The edgeless graph `⊥` on any nonempty vertex type has `χ_r(⊥) = 1`. -/
theorem rDynamicChromaticNumber_bot [Nonempty V] (r : ℕ) :
    (⊥ : SimpleGraph V).rDynamicChromaticNumber r = 1 := by
  refine le_antisymm ?_ ?_
  · have hcol : (⊥ : SimpleGraph V).RDynamicColorable r 1 := by
      refine rDynamicColorable_iff.mpr ⟨fun _ ↦ 0, isRDynamicColoring_iff.mpr ?_⟩
      exact ⟨fun _ _ h ↦ h.elim, fun v ↦ by simp [isRDynamicAt_iff]⟩
    exact hcol.rDynamicChromaticNumber_le
  · calc (1 : ℕ∞) = (⊥ : SimpleGraph V).chromaticNumber := chromaticNumber_bot.symm
      _ ≤ (⊥ : SimpleGraph V).rDynamicChromaticNumber r :=
        chromaticNumber_le_rDynamicChromaticNumber _ r

/-- The complete graph `⊤` on a finite vertex type `V` has `χ_r(⊤) = |V|`. -/
theorem rDynamicChromaticNumber_top [Fintype V] (r : ℕ) :
    (⊤ : SimpleGraph V).rDynamicChromaticNumber r = Fintype.card V := by
  refine le_antisymm (rDynamicChromaticNumber_le_card _ r) ?_
  calc (Fintype.card V : ℕ∞) = (⊤ : SimpleGraph V).chromaticNumber := chromaticNumber_top.symm
    _ ≤ (⊤ : SimpleGraph V).rDynamicChromaticNumber r :=
      chromaticNumber_le_rDynamicChromaticNumber _ r

/-- `χ_r(C_3) = 3` for all `r : ℕ`. -/
theorem rDynamicChromaticNumber_cycleGraph_three {r : ℕ} :
    (cycleGraph 3).rDynamicChromaticNumber r = 3 := by
  rw [cycleGraph_three_eq_top, rDynamicChromaticNumber_top]
  simp

/-- `χ_r(C_4) = 4` for all `r ≥ 2`. -/
theorem rDynamicChromaticNumber_cycleGraph_four {r : ℕ} (hr : 2 ≤ r) :
    (cycleGraph 4).rDynamicChromaticNumber r = 4 := by
  refine le_antisymm ?_ ?_
  · simpa using rDynamicChromaticNumber_le_card (cycleGraph 4) r
  · change ((4 : ℕ) : ℕ∞) ≤ (cycleGraph 4).rDynamicChromaticNumber r
    rw [le_rDynamicChromaticNumber_iff]
    intro m hm hcol
    obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
    have h01 : c 0 ≠ c 1 := hc.isProperColoring (by decide)
    have h12 : c 1 ≠ c 2 := hc.isProperColoring (by decide)
    have h23 : c 2 ≠ c 3 := hc.isProperColoring (by decide)
    have h30 : c 3 ≠ c 0 := hc.isProperColoring (by decide)
    have h02 : c 0 ≠ c 2 := by
      have h1 := hc.at (1 : Fin 4)
      rw [isRDynamicAt_iff_card_image] at h1
      have hnb : (cycleGraph 4).neighborFinset 1 = {0, 2} := by
        rw [cycleGraph_neighborFinset]
        decide
      have hdeg : (cycleGraph 4).degree 1 = 2 := cycleGraph_degree_three_le
      rw [hnb, hdeg] at h1
      have h2le : 2 ≤ ({c 0, c 2} : Finset (Fin m)).card := by
        have hmin : 2 ≤ min r 2 := le_min hr le_rfl
        simpa [Finset.image_insert, Finset.image_singleton] using hmin.trans h1
      intro heq
      rw [heq, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _),
        Finset.card_singleton] at h2le
      omega
    have h13 : c 1 ≠ c 3 := by
      have h0 := hc.at (0 : Fin 4)
      rw [isRDynamicAt_iff_card_image] at h0
      have hnb : (cycleGraph 4).neighborFinset 0 = {3, 1} := by
        rw [cycleGraph_neighborFinset]
        decide
      have hdeg : (cycleGraph 4).degree 0 = 2 := cycleGraph_degree_three_le
      rw [hnb, hdeg] at h0
      have h2le : 2 ≤ ({c 3, c 1} : Finset (Fin m)).card := by
        have hmin : 2 ≤ min r 2 := le_min hr le_rfl
        simpa [Finset.image_insert, Finset.image_singleton] using hmin.trans h0
      intro heq
      rw [heq, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _),
        Finset.card_singleton] at h2le
      omega
    have hinj : Function.Injective c := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hle
    omega

/-- `χ_r(C_5) = 5` for all `r ≥ 2`. -/
theorem rDynamicChromaticNumber_cycleGraph_five {r : ℕ} (hr : 2 ≤ r) :
    (cycleGraph 5).rDynamicChromaticNumber r = 5 := by
  refine le_antisymm ?_ ?_
  · simpa using rDynamicChromaticNumber_le_card (cycleGraph 5) r
  · change ((5 : ℕ) : ℕ∞) ≤ (cycleGraph 5).rDynamicChromaticNumber r
    rw [le_rDynamicChromaticNumber_iff]
    intro m hm hcol
    obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
    have hdist2 : ∀ i : Fin 5, c (i - 1) ≠ c (i + 1) := by
      intro i
      have hi := hc.at i
      rw [isRDynamicAt_iff_card_image, cycleGraph_neighborFinset, cycleGraph_degree_three_le] at hi
      have h2le : 2 ≤ ({c (i - 1), c (i + 1)} : Finset (Fin m)).card := by
        have hmin : 2 ≤ min r 2 := le_min hr le_rfl
        simpa [Finset.image_insert, Finset.image_singleton] using hmin.trans hi
      intro heq
      rw [heq, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _),
        Finset.card_singleton] at h2le
      omega
    have hadj : ∀ i : Fin 5, c i ≠ c (i + 1) := fun i ↦
      hc.isProperColoring (by rw [cycleGraph_adj]; right; exact add_sub_cancel_left i 1)
    have h01 := hadj 0
    have h12 := hadj 1
    have h23 := hadj 2
    have h34 := hadj 3
    have h40 := hadj 4
    have h02 := hdist2 1
    have h13 := hdist2 2
    have h24 := hdist2 3
    have h30 := hdist2 4
    have h41 := hdist2 0
    change c 0 ≠ c 2 at h02
    change c 1 ≠ c 3 at h13
    change c 2 ≠ c 4 at h24
    change c 3 ≠ c 0 at h30
    change c 4 ≠ c 1 at h41
    have hinj : Function.Injective c := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all
    have hle := Fintype.card_le_of_injective c hinj
    simp only [Fintype.card_fin] at hle
    omega

private lemma cycleGraph_isRDynamicColoring_of_step {k m r : ℕ}
    (c : Fin (k + 3) → Fin m)
    (hadj : ∀ i : Fin (k + 3), c i ≠ c (i + 1))
    (hdist2 : ∀ i : Fin (k + 3), c i ≠ c (i + 2)) :
    (cycleGraph (k + 3)).IsRDynamicColoring r c := by
  refine isRDynamicColoring_iff.mpr ⟨fun u v huv ↦ ?_, fun v ↦ ?_⟩
  · rw [cycleGraph_adj] at huv
    rcases huv with h | h
    · have : u = v + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 v)
      rw [this]
      exact (hadj v).symm
    · have : v = u + 1 := (eq_add_of_sub_eq h).trans (add_comm 1 u)
      rw [this]
      exact hadj u
  · rw [isRDynamicAt_iff_card_image, cycleGraph_neighborFinset, cycleGraph_degree_three_le]
    have hne : c (v - 1) ≠ c (v + 1) := by
      have h := hdist2 (v - 1)
      have hv : (v - 1 : Fin (k + 3)) + 2 = v + 1 := by
        rw [show (2 : Fin (k + 3)) = 1 + 1 from rfl, ← add_assoc, sub_add_cancel]
      rwa [hv] at h
    have hcard : ((({v - 1, v + 1} : Finset (Fin (k + 3))).image c)).card = 2 := by
      rw [Finset.image_insert, Finset.image_singleton, Finset.card_pair hne]
    rw [hcard]
    exact min_le_right r 2

private lemma cycleGraph_three_le_rDynamicChromaticNumber {p r : ℕ} (hp : 3 ≤ p) (hr : 2 ≤ r) :
    (3 : ℕ∞) ≤ (cycleGraph p).rDynamicChromaticNumber r := by
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have h := min_add_one_le_rDynamicChromaticNumber_of_degree (G := cycleGraph (k + 3)) (v := 0) r
  rw [cycleGraph_degree_three_le, min_eq_right hr] at h
  exact h

private lemma fin_val_add_one {k : ℕ} (i : Fin (k + 3)) :
    (i + 1 : Fin (k + 3)).val = (i.val + 1) % (k + 3) := by
  rw [Fin.val_add, Fin.val_one]

private lemma fin_val_add_two {k : ℕ} (i : Fin (k + 3)) :
    (i + 2 : Fin (k + 3)).val = (i.val + 2) % (k + 3) := by
  have h2 : (2 : Fin (k + 3)).val = 2 := by
    change Fin.val (Fin.ofNat (k + 3) 2) = 2
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [Fin.val_add, h2]

/-- For `p ≥ 3` divisible by `3` and `r ≥ 2`, `χ_r(C_p) = 3`. -/
theorem rDynamicChromaticNumber_cycleGraph_of_dvd_three {p r : ℕ} (hp : 3 ≤ p) (hdvd : 3 ∣ p)
    (hr : 2 ≤ r) : (cycleGraph p).rDynamicChromaticNumber r = 3 := by
  refine le_antisymm ?_ (cycleGraph_three_le_rDynamicChromaticNumber hp hr)
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
  have hcol : (cycleGraph (k + 3)).RDynamicColorable r 3 := by
    let c : Fin (k + 3) → Fin 3 := fun i ↦ ⟨i.val % 3, Nat.mod_lt _ (by omega)⟩
    refine rDynamicColorable_iff.mpr
      ⟨c, cycleGraph_isRDynamicColoring_of_step c ?_ ?_⟩ <;> intro i
    · simp only [c, ne_eq, Fin.ext_iff, fin_val_add_one i, Nat.mod_mod_of_dvd _ hdvd]
      omega
    · simp only [c, ne_eq, Fin.ext_iff, fin_val_add_two i, Nat.mod_mod_of_dvd _ hdvd]
      omega
  exact hcol.rDynamicChromaticNumber_le

private lemma four_le_rDynamicChromaticNumber_cycleGraph_of_not_dvd {p r : ℕ} (hp : 3 ≤ p)
    (hndvd : ¬ 3 ∣ p) (hr : 2 ≤ r) :
    (4 : ℕ∞) ≤ (cycleGraph p).rDynamicChromaticNumber r := by
  change ((4 : ℕ) : ℕ∞) ≤ (cycleGraph p).rDynamicChromaticNumber r
  rw [le_rDynamicChromaticNumber_iff]
  intro m hm hcol
  obtain ⟨c, hc⟩ := rDynamicColorable_iff.mp hcol
  rcases Nat.lt_trichotomy m 3 with hm3 | rfl | hm3
  · have h3 := cycleGraph_three_le_rDynamicChromaticNumber hp hr
    change ((3 : ℕ) : ℕ∞) ≤ (cycleGraph p).rDynamicChromaticNumber r at h3
    rw [le_rDynamicChromaticNumber_iff] at h3
    exact h3 m hm3 (rDynamicColorable_iff.mpr ⟨c, hc⟩)
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    let f : ℕ → Fin 3 := fun t ↦ c ⟨t % (k + 3), Nat.mod_lt _ (by omega)⟩
    have hstep_adj : ∀ t : ℕ,
        (cycleGraph (k + 3)).Adj ⟨t % (k + 3), Nat.mod_lt _ (by omega)⟩
          ⟨(t + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
      intro t
      rw [cycleGraph_adj]
      right
      have h1 : (⟨t % (k + 3), Nat.mod_lt _ (by omega)⟩ + (1 : Fin (k + 3))) =
          ⟨(t + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
        ext
        rw [fin_val_add_one]
        simp [Nat.mod_add_mod]
      exact sub_eq_of_eq_add (h1.symm.trans (add_comm _ _))
    have hadj_f : ∀ t : ℕ, f t ≠ f (t + 1) := fun t ↦ hc.isProperColoring (hstep_adj t)
    have hdist2_f : ∀ t : ℕ, f t ≠ f (t + 2) := by
      intro t
      let v : Fin (k + 3) := ⟨(t + 1) % (k + 3), Nat.mod_lt _ (by omega)⟩
      have hv := hc.at v
      rw [isRDynamicAt_iff_card_image, cycleGraph_neighborFinset,
        cycleGraph_degree_three_le] at hv
      have h2le : 2 ≤ ({c (v - 1), c (v + 1)} : Finset (Fin 3)).card := by
        have hmin : 2 ≤ min r 2 := le_min hr le_rfl
        simpa [Finset.image_insert, Finset.image_singleton] using hmin.trans hv
      have hv1 : v - 1 = ⟨t % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
        apply sub_eq_of_eq_add
        ext
        rw [fin_val_add_one]
        simp [v, Nat.mod_add_mod]
      have hv2 : v + 1 = ⟨(t + 2) % (k + 3), Nat.mod_lt _ (by omega)⟩ := by
        ext
        rw [fin_val_add_one]
        simp [v, Nat.mod_add_mod]
      rw [hv1, hv2] at h2le
      intro heq
      change c ⟨t % (k + 3), _⟩ = c ⟨(t + 2) % (k + 3), _⟩ at heq
      rw [heq, Finset.insert_eq_self.mpr (Finset.mem_singleton_self _),
        Finset.card_singleton] at h2le
      omega
    have hper3 : ∀ t : ℕ, f (t + 3) = f t := by
      intro t
      have h01 := hadj_f t
      have h12 := hadj_f (t + 1)
      have h02 := hdist2_f t
      have h23 := hadj_f (t + 2)
      have h13 := hdist2_f (t + 1)
      generalize f t = a at *
      generalize f (t + 1) = b at *
      generalize f (t + 2) = d at *
      generalize f (t + 3) = e at *
      fin_cases a <;> fin_cases b <;> fin_cases d <;> fin_cases e <;> simp_all
    have hmod3 : ∀ t : ℕ, f t = f (t % 3) := by
      intro t
      have hstep : ∀ q a : ℕ, f (a + 3 * q) = f a := by
        intro q
        induction q with
        | zero => intro a; simp
        | succ q ih =>
          intro a
          rw [show a + 3 * (q + 1) = (a + 3 * q) + 3 by omega, hper3, ih]
      have hdiv := hstep (t / 3) (t % 3)
      rwa [show t % 3 + 3 * (t / 3) = t by omega] at hdiv
    have fp0 : f (k + 3) = f 0 := by simp [f]
    have fp1 : f (k + 4) = f 1 := by
      dsimp only [f]
      congr 1
      ext
      simp [show k + 4 = (k + 3) + 1 by omega, Nat.add_mod_left]
    rw [hmod3 (k + 3)] at fp0
    rw [hmod3 (k + 4)] at fp1
    have h01 := hadj_f 0
    have hmod : (k + 3) % 3 = 1 ∨ (k + 3) % 3 = 2 := by omega
    rcases hmod with h | h
    · rw [h] at fp0
      exact h01 fp0.symm
    · rw [show (k + 4) % 3 = 0 by omega] at fp1
      exact h01 fp1
  · omega

private lemma cycleGraph_four_colorable_mod_one {k r : ℕ} (hp : 7 ≤ k + 3)
    (hmod : (k + 3) % 3 = 1) : (cycleGraph (k + 3)).RDynamicColorable r 4 := by
  let p := k + 3
  let f : ℕ → Fin 4 := fun t ↦
    if t < p - 4 then ⟨t % 3, by omega⟩
    else if t = p - 4 then 0
    else if t = p - 3 then 3
    else if t = p - 2 then 1
    else 2
  let c : Fin (k + 3) → Fin 4 := fun i ↦ f i.val
  refine rDynamicColorable_iff.mpr ⟨c, cycleGraph_isRDynamicColoring_of_step c ?_ ?_⟩ <;> intro i
  · change f i.val ≠ f (i + 1 : Fin (k + 3)).val
    rw [fin_val_add_one]
    have hi : i.val < p := i.isLt
    by_cases hi1 : i.val + 1 < p
    · rw [Nat.mod_eq_of_lt hi1]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · have hip : i.val = p - 1 := by omega
      rw [hip, show (p - 1 + 1) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  · change f i.val ≠ f (i + 2 : Fin (k + 3)).val
    rw [fin_val_add_two]
    have hi : i.val < p := i.isLt
    by_cases hi2 : i.val + 2 < p
    · rw [Nat.mod_eq_of_lt hi2]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · rcases (by omega : i.val = p - 2 ∨ i.val = p - 1) with hip | hip
      · rw [hip, show (p - 2 + 2) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
        dsimp only [f]
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
      · rw [hip, show (p - 1 + 2) % p = 1 by
          rw [show p - 1 + 2 = p + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
        dsimp only [f]
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

private lemma cycleGraph_four_colorable_mod_two {k r : ℕ} (hp : 8 ≤ k + 3)
    (hmod : (k + 3) % 3 = 2) : (cycleGraph (k + 3)).RDynamicColorable r 4 := by
  let p := k + 3
  let f : ℕ → Fin 4 := fun t ↦
    if t < p - 5 then ⟨t % 3, by omega⟩
    else if t = p - 5 then 0
    else if t = p - 4 then 3
    else if t = p - 3 then 1
    else if t = p - 2 then 2
    else 3
  let c : Fin (k + 3) → Fin 4 := fun i ↦ f i.val
  refine rDynamicColorable_iff.mpr ⟨c, cycleGraph_isRDynamicColoring_of_step c ?_ ?_⟩ <;> intro i
  · change f i.val ≠ f (i + 1 : Fin (k + 3)).val
    rw [fin_val_add_one]
    have hi : i.val < p := i.isLt
    by_cases hi1 : i.val + 1 < p
    · rw [Nat.mod_eq_of_lt hi1]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · have hip : i.val = p - 1 := by omega
      rw [hip, show (p - 1 + 1) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
  · change f i.val ≠ f (i + 2 : Fin (k + 3)).val
    rw [fin_val_add_two]
    have hi : i.val < p := i.isLt
    by_cases hi2 : i.val + 2 < p
    · rw [Nat.mod_eq_of_lt hi2]
      dsimp only [f]
      split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
    · rcases (by omega : i.val = p - 2 ∨ i.val = p - 1) with hip | hip
      · rw [hip, show (p - 2 + 2) % p = 0 by rw [Nat.sub_add_cancel (by omega), Nat.mod_self]]
        dsimp only [f]
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega
      · rw [hip, show (p - 1 + 2) % p = 1 by
          rw [show p - 1 + 2 = p + 1 by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]]
        dsimp only [f]
        split_ifs <;> simp only [ne_eq, Fin.ext_iff] <;> omega

/-- For `p ≥ 3`, `p ≠ 5`, not divisible by `3`, and `r ≥ 2`, `χ_r(C_p) = 4`. -/
theorem rDynamicChromaticNumber_cycleGraph_of_not_dvd_three {p r : ℕ} (hp : 3 ≤ p) (hne5 : p ≠ 5)
    (hndvd : ¬ 3 ∣ p) (hr : 2 ≤ r) : (cycleGraph p).rDynamicChromaticNumber r = 4 := by
  refine le_antisymm ?_ (four_le_rDynamicChromaticNumber_cycleGraph_of_not_dvd hp hndvd hr)
  change (cycleGraph p).rDynamicChromaticNumber r ≤ ((4 : ℕ) : ℕ∞)
  rw [rDynamicChromaticNumber_le_iff]
  by_cases hp4 : p = 4
  · subst hp4
    exact rDynamicChromaticNumber_le_iff.mp (rDynamicChromaticNumber_cycleGraph_four hr).le
  · obtain ⟨k, rfl⟩ : ∃ k, p = k + 3 := ⟨p - 3, by omega⟩
    have hmod : (k + 3) % 3 = 1 ∨ (k + 3) % 3 = 2 := by omega
    rcases hmod with h1 | h2
    · exact cycleGraph_four_colorable_mod_one (by omega) h1
    · exact cycleGraph_four_colorable_mod_two (by omega) h2

/-- Montgomery–Jahanbekam formula for the `r`-dynamic chromatic number of a cycle `C_p`
(`p ≥ 3`, `r ≥ 2`): `5` if `p = 5`, `3` if `3 ∣ p`, and `4` otherwise. -/
theorem rDynamicChromaticNumber_cycleGraph {p r : ℕ} (hp : 3 ≤ p) (hr : 2 ≤ r) :
    (cycleGraph p).rDynamicChromaticNumber r =
      if p = 5 then 5 else if 3 ∣ p then 3 else 4 := by
  split_ifs with hp5 hdvd
  · subst hp5
    exact rDynamicChromaticNumber_cycleGraph_five hr
  · exact rDynamicChromaticNumber_cycleGraph_of_dvd_three hp hdvd hr
  · exact rDynamicChromaticNumber_cycleGraph_of_not_dvd_three hp hp5 hdvd hr

end CompleteAndCycleGraphs

end SimpleGraph
