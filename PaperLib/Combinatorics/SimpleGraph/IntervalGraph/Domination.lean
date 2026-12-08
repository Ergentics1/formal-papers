module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.Combinatorics.EdgeColoring.RainbowConnection
public import PaperLib.Combinatorics.SimpleGraph.IntervalGraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Combinatorics.SimpleGraph.CircularArc
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Tactic.IntervalCases
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Unit-Interval Graphs, Dominating Paths, Lifted Arcs, and Dominating Cycles

This module develops set-family intersection graphs
(`PaperLib.Combinatorics.IntervalGraph.setFamilyGraph`), unit-interval graphs
(`PaperLib.Combinatorics.IntervalGraph.unitIntervalGraph`,
`PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph`), dominating shortest paths of length at
most `G.diam - 2` in non-complete connected interval graphs, the exact identity
`G.rainbowConnectionNumber = G.diam` for finite connected unit-interval graphs, the equivalence
between `SimpleGraph.IsCircularArcGraph` and closed lifted arcs on `AddCircle (1 : ℝ)`, and
dominating induced cycles of diameter at most `G.diam` in non-interval circular-arc graphs.

## Main declarations

All declarations live in `PaperLib.Combinatorics.IntervalGraph`:

- `PaperLib.Combinatorics.IntervalGraph.setFamilyGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsSetIntersectionGraph`,
  `PaperLib.Combinatorics.IntervalGraph.eq_setFamilyGraph_incidentEdge`,
  `PaperLib.Combinatorics.IntervalGraph.exists_eq_setFamilyGraph`.
- `PaperLib.Combinatorics.IntervalGraph.closedIntervalGraph_adj_iff_le`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_closedIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_iff_exists_closedIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isIntervalGraph_starGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.exists_isSimplicial`,
  `PaperLib.Combinatorics.IntervalGraph.unitIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph`,
  `PaperLib.Combinatorics.IntervalGraph.not_isUnitIntervalGraph_starGraph_fin_four`.
- `IsIntervalGraph.exists_dominating_isPath_length_le_diam_sub_two`,
  `PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam`,
  `PaperLib.Combinatorics.IntervalGraph.IsUnitIntervalGraph.toNat_rainbowConnectionNumber_eq_diam`.
- `PaperLib.Combinatorics.IntervalGraph.liftedArc`,
  `PaperLib.Combinatorics.IntervalGraph.liftedCircularArcGraph`,
  `PaperLib.Combinatorics.IntervalGraph.isCircularArcGraph_iff_exists_liftedArc`,
  `PaperLib.Combinatorics.IntervalGraph.IsClosedIntervalRepr.isCircularArcGraph`,
  `PaperLib.Combinatorics.IntervalGraph.IsIntervalGraph.isCircularArcGraph`,
  `IsCircularArcGraph.exists_dominating_induce_iso_cycleGraph_diam_le`,
  `PaperLib.Combinatorics.IntervalGraph.IsCircularArcGraph.exists_dominating_cycle_diam_le`.
-/

public section

namespace PaperLib.Combinatorics.IntervalGraph

open SimpleGraph

/-! ### 1. Set-Family Intersection Graphs -/
section SetFamilyGraph
variable {V W α : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
/-- Intersection graph of `F : V → Set α`: `u` and `v` are adjacent iff `u ≠ v` and
`(F u ∩ F v).Nonempty`. -/
@[expose] def setFamilyGraph (F : V → Set α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (F u ∩ F v).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩
lemma setFamilyGraph_def (F : V → Set α) :
    setFamilyGraph F = { Adj := fun u v ↦ u ≠ v ∧ (F u ∩ F v).Nonempty
                         symm := ⟨fun _ _ h ↦ ⟨h.1.symm, Set.inter_comm _ _ ▸ h.2⟩⟩
                         loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl
@[simp, grind =] theorem setFamilyGraph_adj {F : V → Set α} {u v : V} :
    (setFamilyGraph F).Adj u v ↔ u ≠ v ∧ (F u ∩ F v).Nonempty := Iff.rfl
/-- Any subset `K ⊆ V` whose assigned sets share a common point `x : α` forms a clique. -/
theorem isClique_setFamilyGraph_of_mem {F : V → Set α} {K : Set V} {x : α}
    (hx : ∀ v ∈ K, x ∈ F v) : (setFamilyGraph F).IsClique K :=
  fun _ hu _ hv hne ↦ ⟨hne, x, hx _ hu, hx _ hv⟩
/-- Pulling `setFamilyGraph F` back along an embedding yields `setFamilyGraph (F ∘ f)`. -/
theorem Embedding.eq_setFamilyGraph_comp {F : W → Set α} (f : G ↪g setFamilyGraph F) :
    G = setFamilyGraph (F ∘ f) := by
  ext u v; rw [← f.map_adj_iff, setFamilyGraph_adj, setFamilyGraph_adj, Function.comp_apply,
    Function.comp_apply, f.injective.ne_iff]
/-- `G` is an `S`-intersection graph if `G = setFamilyGraph F` for some `F` with `∀ v, F v ∈ S`. -/
@[expose] def IsSetIntersectionGraph (G : SimpleGraph V) (S : Set (Set α)) : Prop :=
  ∃ F : V → Set α, (∀ v, F v ∈ S) ∧ G = setFamilyGraph F
lemma isSetIntersectionGraph_def (G : SimpleGraph V) (S : Set (Set α)) :
    IsSetIntersectionGraph G S = (∃ F : V → Set α, (∀ v, F v ∈ S) ∧ G = setFamilyGraph F) := rfl
@[grind =] theorem isSetIntersectionGraph_iff {S : Set (Set α)} :
    IsSetIntersectionGraph G S ↔ ∃ F : V → Set α, (∀ v, F v ∈ S) ∧ G = setFamilyGraph F := Iff.rfl
/-- Increasing the allowed set collection preserves `IsSetIntersectionGraph`. -/
theorem IsSetIntersectionGraph.mono {S T : Set (Set α)} (hST : S ⊆ T)
    (hG : IsSetIntersectionGraph G S) : IsSetIntersectionGraph G T :=
  let ⟨F, hF, hEq⟩ := hG; ⟨F, fun v ↦ hST (hF v), hEq⟩
/-- Pulling back along an induced graph embedding preserves `IsSetIntersectionGraph`. -/
theorem Embedding.isSetIntersectionGraph {S : Set (Set α)} (f : G ↪g H)
    (hH : IsSetIntersectionGraph H S) : IsSetIntersectionGraph G S := by
  obtain ⟨F, hF, rfl⟩ := hH; exact ⟨F ∘ f, fun u ↦ hF (f u), Embedding.eq_setFamilyGraph_comp f⟩
/-- Every induced subgraph of an `S`-intersection graph is an `S`-intersection graph. -/
theorem IsSetIntersectionGraph.induce {S : Set (Set α)} (hG : IsSetIntersectionGraph G S)
    (U : Set V) : IsSetIntersectionGraph (G.induce U) S :=
  Embedding.isSetIntersectionGraph (SimpleGraph.Embedding.induce U) hG
/-- `IsSetIntersectionGraph` is invariant under graph isomorphism. -/
theorem Iso.isSetIntersectionGraph_iff {S : Set (Set α)} (e : G ≃g H) :
    IsSetIntersectionGraph G S ↔ IsSetIntersectionGraph H S :=
  ⟨Embedding.isSetIntersectionGraph e.symm.toEmbedding,
    Embedding.isSetIntersectionGraph e.toEmbedding⟩
/-- Marczewski's incident-edge representation: every simple graph `G` equals the intersection graph
of its incident edge sets. -/
theorem eq_setFamilyGraph_incidentEdge (G : SimpleGraph V) :
    G = setFamilyGraph (fun v : V ↦ {e : G.edgeSet | v ∈ (e : Sym2 V)}) := by
  ext u v; simp only [setFamilyGraph_adj, Set.Nonempty, Set.mem_inter_iff, Set.mem_ofPred_eq]
  refine ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, ⟨s(u, v), hadj⟩, by simp, by simp⟩, ?_⟩
  rintro ⟨hne, ⟨e, he⟩, hu, hv⟩
  exact G.mem_edgeSet.mp (((Sym2.mem_and_mem_iff hne).mp ⟨hu, hv⟩) ▸ he)
end SetFamilyGraph

section ExistsSetFamilyGraph
universe u
/-- Every simple graph is the set-family intersection graph of subsets over a type in the same
universe. -/
theorem exists_eq_setFamilyGraph {V : Type u} (G : SimpleGraph V) :
    ∃ (α : Type u) (F : V → Set α), G = setFamilyGraph F :=
  ⟨G.edgeSet, fun v ↦ {e : G.edgeSet | v ∈ (e : Sym2 V)}, eq_setFamilyGraph_incidentEdge G⟩
end ExistsSetFamilyGraph

/-! ### 2. Closed-Interval Bridges and Simplicial Vertices -/
section IntervalGraph
variable {V : Type*} {G : SimpleGraph V}
/-- `closedIntervalGraph l r` equals `setFamilyGraph (fun v ↦ Set.Icc (l v) (r v))`. -/
theorem closedIntervalGraph_eq_setFamilyGraph {α : Type*} [LinearOrder α] (l r : V → α) :
    closedIntervalGraph l r = setFamilyGraph (fun v ↦ Set.Icc (l v) (r v)) := by
  ext u v; rfl
/-- Linear endpoint characterization of adjacency in `closedIntervalGraph l r` when `l ≤ r`. -/
theorem closedIntervalGraph_adj_iff_le {l r : V → ℝ} {u v : V} (hu : l u ≤ r u) (hv : l v ≤ r v) :
    (closedIntervalGraph l r).Adj u v ↔ u ≠ v ∧ l u ≤ r v ∧ l v ≤ r u := by
  rw [closedIntervalGraph_adj_iff_max_le_min, max_le_iff, le_min_iff, le_min_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ ⟨h.1.2, h.2.1⟩, fun h ↦ ⟨⟨hu, h.1⟩, ⟨h.2, hv⟩⟩⟩
/-- Whenever `l v ≤ r v` for all `v`, `closedIntervalGraph l r` is an interval graph. -/
theorem isIntervalGraph_closedIntervalGraph {l r : V → ℝ} (hlr : ∀ v, l v ≤ r v) :
    IsIntervalGraph (closedIntervalGraph l r) :=
  (isClosedIntervalRepr_closedIntervalGraph hlr).isIntervalGraph
/-- On `[Finite V]`, `G` is an interval graph iff `G = closedIntervalGraph l r` with `l ≤ r`. -/
theorem isIntervalGraph_iff_exists_closedIntervalGraph [Finite V] :
    IsIntervalGraph G ↔ ∃ l r : V → ℝ, (∀ v, l v ≤ r v) ∧ G = closedIntervalGraph l r := by
  rw [isIntervalGraph_iff_exists_isClosedIntervalRepr]
  exact exists_congr fun l ↦ exists_congr fun r ↦
    ⟨fun h ↦ ⟨h.le, h.eq_closedIntervalGraph⟩,
      fun ⟨hlr, hG⟩ ↦ hG ▸ isClosedIntervalRepr_closedIntervalGraph hlr⟩
/-- Any intersection graph of nonempty connected subsets of `ℝ` is an interval graph. -/
theorem isIntervalGraph_setFamilyGraph_of_isConnected {I : V → Set ℝ}
    (hI : ∀ v, (I v).Nonempty ∧ IsConnected (I v)) : IsIntervalGraph (setFamilyGraph I) :=
  ⟨I, ⟨fun v ↦ ⟨(hI v).1, (hI v).2.isPreconnected.ordConnected⟩, fun _ _ hne ↦ by simp [hne]⟩⟩
/-- On any countable vertex type, every star graph `starGraph c` is an interval graph. -/
theorem isIntervalGraph_starGraph [Countable V] (c : V) : IsIntervalGraph (starGraph c) := by
  classical
  obtain ⟨f, hf⟩ := exists_injective_nat V; let pt : V → ℝ := fun v ↦ 1 / ((f v : ℝ) + 2)
  have hpt_mem : ∀ v, pt v ∈ Set.Icc (0 : ℝ) 1 := fun v ↦ by
    have hpos : (0 : ℝ) < (f v : ℝ) + 2 := by positivity
    exact ⟨by positivity, div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (f v)]) hpos.le⟩
  have hpt_inj : Function.Injective pt := fun u v huv ↦ by
    have := (div_eq_div_iff (by positivity : ((f u : ℝ) + 2) ≠ 0) (by positivity)).mp huv
    exact hf (Nat.cast_injective (by linarith : (f u : ℝ) = f v))
  let l : V → ℝ := fun v ↦ if v = c then 0 else pt v
  let r : V → ℝ := fun v ↦ if v = c then 1 else pt v
  have heq : starGraph c = closedIntervalGraph l r := by
    ext u v; rw [starGraph_adj, closedIntervalGraph_adj]
    refine and_congr_right fun hne ↦ ?_
    by_cases hu : u = c
    · subst hu; simp [l, r, hne.symm, hpt_mem v]
    · by_cases hv : v = c
      · subst hv; simp [l, r, hu, hpt_mem u]
      · simp [hu, hv, l, r, Set.Icc_self, hpt_inj.eq_iff, hne]
  exact heq ▸ isIntervalGraph_closedIntervalGraph fun v ↦ by by_cases h : v = c <;> simp [l, r, h]
/-- Every finite nonempty interval graph possesses a simplicial vertex. -/
theorem IsIntervalGraph.exists_isSimplicial [Finite V] [Nonempty V] (hG : IsIntervalGraph G) :
    ∃ a : V, G.IsSimplicial a := by
  obtain ⟨l, r, hlr, rfl⟩ := isIntervalGraph_iff_exists_closedIntervalGraph.mp hG
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  refine ⟨a, isSimplicial_iff.mpr fun u hu w hw hne ↦ ?_⟩
  rw [mem_neighborSet, closedIntervalGraph_adj_iff_le (hlr a) (hlr u)] at hu
  rw [mem_neighborSet, closedIntervalGraph_adj_iff_le (hlr a) (hlr w)] at hw
  exact ⟨hne, r a, ⟨hu.2.2, ha u (Finset.mem_univ u)⟩, ⟨hw.2.2, ha w (Finset.mem_univ w)⟩⟩
end IntervalGraph

/-! ### 3. Unit-Interval Graphs and Claw Separation -/
section UnitIntervalGraph
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
/-- The unit-interval graph generated by left endpoints `l : V → ℝ` (`[l v, l v + 1]`). -/
@[expose] noncomputable def unitIntervalGraph (l : V → ℝ) : SimpleGraph V :=
  closedIntervalGraph l (fun v ↦ l v + 1)
lemma unitIntervalGraph_def (l : V → ℝ) :
    unitIntervalGraph l = closedIntervalGraph l (fun v ↦ l v + 1) := rfl
@[simp, grind =] theorem unitIntervalGraph_adj {l : V → ℝ} {u v : V} :
    (unitIntervalGraph l).Adj u v ↔
      u ≠ v ∧ (Set.Icc (l u) (l u + 1) ∩ Set.Icc (l v) (l v + 1)).Nonempty := Iff.rfl
/-- Adjacency in `unitIntervalGraph l` via linear inequalities. -/
theorem unitIntervalGraph_adj_iff_le {l : V → ℝ} {u v : V} :
    (unitIntervalGraph l).Adj u v ↔ u ≠ v ∧ l u ≤ l v + 1 ∧ l v ≤ l u + 1 :=
  closedIntervalGraph_adj_iff_le (by linarith) (by linarith)
/-- Adjacency in `unitIntervalGraph l` via `|l u - l v| ≤ 1`. -/
theorem unitIntervalGraph_adj_iff_abs_sub_le_one {l : V → ℝ} {u v : V} :
    (unitIntervalGraph l).Adj u v ↔ u ≠ v ∧ |l u - l v| ≤ 1 := by
  rw [unitIntervalGraph_adj_iff_le, abs_sub_le_iff]
  exact and_congr_right fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
/-- `G` is a unit-interval graph if `G = unitIntervalGraph l` for some `l : V → ℝ`. -/
@[expose] def IsUnitIntervalGraph (G : SimpleGraph V) : Prop := ∃ l : V → ℝ, G = unitIntervalGraph l
lemma isUnitIntervalGraph_def (G : SimpleGraph V) :
    IsUnitIntervalGraph G = (∃ l : V → ℝ, G = unitIntervalGraph l) := rfl
@[grind =] theorem isUnitIntervalGraph_iff :
    IsUnitIntervalGraph G ↔ ∃ l : V → ℝ, G = unitIntervalGraph l := Iff.rfl
/-- `G` is a unit-interval graph iff `G = closedIntervalGraph l r` with `r v - l v = 1`. -/
theorem isUnitIntervalGraph_iff_exists_sub_eq_one : IsUnitIntervalGraph G ↔
      ∃ l r : V → ℝ, (∀ v, r v - l v = 1) ∧ G = closedIntervalGraph l r := by
  refine ⟨fun ⟨l, hG⟩ ↦ ⟨l, fun v ↦ l v + 1, fun _ ↦ by ring, hG⟩, ?_⟩
  rintro ⟨l, r, hsub, rfl⟩
  exact ⟨l, by rw [unitIntervalGraph_def, show r = fun v ↦ l v + 1 from
    funext fun v ↦ by linarith [hsub v]]⟩
/-- Every unit-interval graph is an interval graph. -/
theorem IsUnitIntervalGraph.isIntervalGraph (hG : IsUnitIntervalGraph G) : IsIntervalGraph G := by
  obtain ⟨l, rfl⟩ := hG; exact isIntervalGraph_closedIntervalGraph fun _ ↦ by linarith
/-- The complete graph `⊤` on any vertex type is a unit-interval graph. -/
@[simp] theorem isUnitIntervalGraph_top : IsUnitIntervalGraph (⊤ : SimpleGraph V) :=
  ⟨fun _ ↦ 0, by ext u v; simp⟩
/-- On any countable vertex type, the edgeless graph `⊥` is a unit-interval graph. -/
@[simp]
theorem isUnitIntervalGraph_bot [Countable V] : IsUnitIntervalGraph (⊥ : SimpleGraph V) := by
  obtain ⟨f, hf⟩ := exists_injective_nat V; refine ⟨fun v ↦ 2 * (f v : ℝ), ?_⟩
  ext u v; rw [bot_adj, unitIntervalGraph_adj_iff_le]; simp only [false_iff, not_and]
  intro hne h1 h2
  rcases lt_or_gt_of_ne (hf.ne hne) with hlt | hgt
  · have : (f u : ℝ) + 1 ≤ f v := by exact_mod_cast hlt
    linarith
  · have : (f v : ℝ) + 1 ≤ f u := by exact_mod_cast hgt
    linarith
/-- Pulling back along an induced graph embedding preserves `IsUnitIntervalGraph`. -/
theorem Embedding.isUnitIntervalGraph (f : G ↪g H) (hH : IsUnitIntervalGraph H) :
    IsUnitIntervalGraph G := by
  obtain ⟨l, rfl⟩ := hH
  refine ⟨l ∘ f, ?_⟩
  ext u v
  rw [← f.map_adj_iff, unitIntervalGraph_adj, unitIntervalGraph_adj, f.injective.ne_iff]
  rfl
/-- Every induced subgraph of a unit-interval graph is a unit-interval graph. -/
theorem IsUnitIntervalGraph.induce (hG : IsUnitIntervalGraph G) (S : Set V) :
    IsUnitIntervalGraph (G.induce S) :=
  Embedding.isUnitIntervalGraph (SimpleGraph.Embedding.induce S) hG
/-- Being a unit-interval graph is invariant under graph isomorphism. -/
theorem Iso.isUnitIntervalGraph_iff (e : G ≃g H) : IsUnitIntervalGraph G ↔ IsUnitIntervalGraph H :=
  ⟨Embedding.isUnitIntervalGraph e.symm.toEmbedding, Embedding.isUnitIntervalGraph e.toEmbedding⟩
/-- Every path graph `pathGraph n` is a unit-interval graph. -/
theorem isUnitIntervalGraph_pathGraph (n : ℕ) : IsUnitIntervalGraph (pathGraph n) := by
  refine ⟨fun i : Fin n ↦ (i.val : ℝ), ?_⟩
  ext i j; rw [pathGraph_adj, unitIntervalGraph_adj_iff_le]
  refine ⟨fun h ↦ ?_, fun ⟨hne, h1, h2⟩ ↦ ?_⟩
  · rcases h with h | h <;>
      exact ⟨by intro heq; subst heq; omega, by exact_mod_cast (by omega : i.val ≤ j.val + 1),
        by exact_mod_cast (by omega : j.val ≤ i.val + 1)⟩
  · have := Fin.val_ne_of_ne hne
    have : i.val ≤ j.val + 1 := by exact_mod_cast h1
    have : j.val ≤ i.val + 1 := by exact_mod_cast h2
    omega
/-- Every path graph `pathGraph n` is an interval graph. -/
theorem isIntervalGraph_pathGraph (n : ℕ) : IsIntervalGraph (pathGraph n) :=
  (isUnitIntervalGraph_pathGraph n).isIntervalGraph
/-- Separation witness: `starGraph (0 : Fin 4)` ($K_{1, 3}$, the claw) is not a unit-interval
graph. -/
theorem not_isUnitIntervalGraph_starGraph_fin_four :
    ¬ IsUnitIntervalGraph (starGraph (0 : Fin 4)) := by
  rintro ⟨l, heq⟩
  have hadj : ∀ u v : Fin 4, (starGraph (0 : Fin 4)).Adj u v ↔
      u ≠ v ∧ l u ≤ l v + 1 ∧ l v ≤ l u + 1 := fun u v ↦ by rw [heq, unitIntervalGraph_adj_iff_le]
  have h01 := ((hadj 0 1).mp (by simp [starGraph_adj])).2
  have h02 := ((hadj 0 2).mp (by simp [starGraph_adj])).2
  have h03 := ((hadj 0 3).mp (by simp [starGraph_adj])).2
  have h12 : ¬ (l 1 ≤ l 2 + 1 ∧ l 2 ≤ l 1 + 1) := fun h ↦ by
    have := (hadj 1 2).mpr ⟨by decide, h⟩; simp [starGraph_adj] at this
  have h23 : ¬ (l 2 ≤ l 3 + 1 ∧ l 3 ≤ l 2 + 1) := fun h ↦ by
    have := (hadj 2 3).mpr ⟨by decide, h⟩; simp [starGraph_adj] at this
  have h13 : ¬ (l 1 ≤ l 3 + 1 ∧ l 3 ≤ l 1 + 1) := fun h ↦ by
    have := (hadj 1 3).mpr ⟨by decide, h⟩; simp [starGraph_adj] at this
  rw [not_and_or, not_le, not_le] at h12 h23 h13
  rcases h12 with h12 | h12 <;> rcases h23 with h23 | h23 <;> rcases h13 with h13 | h13 <;> linarith
end UnitIntervalGraph

/-! ### 4. Dominating Paths in Non-Complete Connected Interval Graphs -/
section DominatingPath
variable {V : Type*}
/-- Along any walk `p : (closedIntervalGraph l r).Walk x y`, if `s ∈ [l x, r x]` and
`t ∈ [l y, r y]`, then `[s, t]` is covered by the intervals of the vertices in `p.support`. -/
theorem Icc_subset_biUnion_support_of_closedIntervalGraph_walk {l r : V → ℝ} {x y : V}
    (p : (closedIntervalGraph l r).Walk x y) {s t : ℝ} (hs : s ∈ Set.Icc (l x) (r x))
    (ht : t ∈ Set.Icc (l y) (r y)) :
    Set.Icc s t ⊆ ⋃ z ∈ p.support, Set.Icc (l z) (r z) := by
  induction p generalizing s with
  | nil => exact fun _ hξ ↦ Set.mem_iUnion₂.mpr ⟨_, Walk.start_mem_support _,
      hs.1.trans hξ.1, hξ.2.trans ht.2⟩
  | @cons u v w hadj p' ih =>
    obtain ⟨_, m, hmu, hmv⟩ := hadj; intro ξ hξ; rcases le_or_gt ξ m with hle | hgt
    · exact Set.mem_iUnion₂.mpr ⟨u, List.mem_cons_self, hs.1.trans hξ.1, hle.trans hmu.2⟩
    · obtain ⟨z, hz, hz_mem⟩ := Set.mem_iUnion₂.mp (ih hmv ht ⟨hgt.le, hξ.2⟩)
      exact Set.mem_iUnion₂.mpr ⟨z, List.mem_cons_of_mem _ hz, hz_mem⟩
/-- Every finite connected interval graph `G` that is not complete (`G ≠ ⊤`) possesses a simple
dominating path `p` of length satisfying `p.length + 2 ≤ G.diam`. -/
theorem IsIntervalGraph.exists_dominating_isPath_length_le_diam_sub_two [Finite V]
    {G : SimpleGraph V} (hG : G.Connected) (hI : IsIntervalGraph G) (hne : G ≠ ⊤) :
    ∃ (x y : V) (p : G.Walk x y),
      p.IsPath ∧ G.IsDominatingSet {z : V | z ∈ p.support} ∧ p.length + 2 ≤ G.diam := by
  classical
  have : Fintype V := Fintype.ofFinite V; have : Nonempty V := hG.nonempty
  obtain ⟨l, r, hlr, hGeq⟩ := isIntervalGraph_iff_exists_closedIntervalGraph.mp hI
  obtain ⟨a, -, ha⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  set A := r a; set B := l b; have hA : ∀ v, A ≤ r v := fun v ↦ ha v (Finset.mem_univ v)
  have hB : ∀ v, l v ≤ B := fun v ↦ hb v (Finset.mem_univ v); have hAB : A < B := by
    by_contra! hBA; apply hne; ext u v
    rw [hGeq, closedIntervalGraph_adj_iff_le (hlr u) (hlr v), top_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, (hB u).trans (hBA.trans (hA v)),
      (hB v).trans (hBA.trans (hA u))⟩⟩
  let l' : V → ℝ := fun v ↦ max (l v) A; let r' : V → ℝ := fun v ↦ min (r v) B
  have hlr' : ∀ v, l' v ≤ r' v := fun v ↦ max_le (le_min (hlr v) (hB v)) (le_min (hA v) hAB.le)
  have hGeq' : G = closedIntervalGraph l' r' := by
    ext u v; rw [hGeq, closedIntervalGraph_adj_iff_le (hlr u) (hlr v),
      closedIntervalGraph_adj_iff_le (hlr' u) (hlr' v)]
    refine and_congr_right fun _ ↦ ?_; simp only [l', r', max_le_iff, le_min_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨⟨h1, hA v⟩, hB u, hAB.le⟩, ⟨h2, hA u⟩, hB v, hAB.le⟩,
      fun ⟨⟨⟨h1, _⟩, _⟩, ⟨h2, _⟩, _⟩ ↦ ⟨h1, h2⟩⟩
  have hla : l' a = A := max_eq_right (hlr a); have hra : r' a = A := min_eq_left hAB.le
  have hlb : l' b = B := max_eq_left hAB.le; have hrb : r' b = B := min_eq_right (hlr b)
  have hab_ne : a ≠ b := fun heq ↦ by linarith [heq ▸ hla, hlb]
  have hab_nadj : ¬ G.Adj a b := by
    rw [hGeq', closedIntervalGraph_adj_iff_le (hlr' a) (hlr' b), hla, hra, hlb, hrb]
    rintro ⟨_, _, hBA⟩; linarith
  obtain ⟨q₀, hq₀_len⟩ := (hG a b).exists_walk_length_eq_dist
  let q : G.Walk a b := q₀.bypass; have hq_path : q.IsPath := q₀.bypass_isPath
  have hq_len : q.length = G.dist a b :=
    le_antisymm (q₀.length_bypass_le_length.trans_eq hq₀_len) (G.dist_le q)
  have hq_le_diam : q.length ≤ G.diam := hq_len ▸ G.dist_le_diam (connected_iff_ediam_ne_top.mp hG)
  cases hq : q with
  | nil => exact (hab_ne rfl).elim
  | @cons _ x _ hadj_ax q₁ =>
    have hq₁_path : q₁.IsPath := ((Walk.cons_isPath_iff hadj_ax q₁).mp (hq ▸ hq_path)).1
    cases hrev : q₁.reverse with
    | nil => exact (hab_nadj hadj_ax).elim
    | @cons _ y _ hadj_by p_rev =>
      let p : G.Walk x y := p_rev.reverse; have hp_path : p.IsPath :=
        (((Walk.cons_isPath_iff hadj_by p_rev).mp (hrev ▸ hq₁_path.reverse)).1).reverse
      have hp_len : p.length + 2 ≤ G.diam := by
        have h1 : q₁.length = p.length + 1 := by simpa [p] using congrArg Walk.length hrev
        have hq_eq : q.length = q₁.length + 1 := by rw [hq, Walk.length_cons]
        omega
      have hAx : A ∈ Set.Icc (l' x) (r' x) := by
        have hadj' := hadj_ax
        rw [hGeq', closedIntervalGraph_adj_iff_le (hlr' a) (hlr' x), hla, hra] at hadj'
        exact ⟨hadj'.2.2, hadj'.2.1⟩
      have hBy : B ∈ Set.Icc (l' y) (r' y) := by
        have hadj' := hadj_by.symm
        rw [hGeq', closedIntervalGraph_adj_iff_le (hlr' y) (hlr' b), hlb, hrb] at hadj'
        exact ⟨hadj'.2.1, hadj'.2.2⟩
      refine ⟨x, y, p, hp_path,
        isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_, hp_len⟩
      have hw_mem : l' w ∈ Set.Icc A B := ⟨le_max_right _ _, (hlr' w).trans (min_le_right _ _)⟩
      obtain ⟨z, hz_supp, hz_mem⟩ := Set.mem_iUnion₂.mp
        (Icc_subset_biUnion_support_of_closedIntervalGraph_walk (hGeq' ▸ p) hAx hBy hw_mem)
      have hz_p : z ∈ p.support := by subst hGeq'; exact hz_supp
      refine ⟨z, hz_p, ?_⟩; rw [hGeq', closedIntervalGraph_adj]
      exact ⟨fun heq ↦ hw (heq ▸ hz_p), l' w, ⟨le_rfl, hlr' w⟩, hz_mem⟩
end DominatingPath

/-! ### 5. Exact Rainbow Connection Number of Connected Unit-Interval Graphs -/
section UnitIntervalRainbow
variable {V : Type*}
private lemma natCast_diam_le_rainbowConnectionNumber {G : SimpleGraph V}
    (hG : G.Connected) : (G.diam : ℕ∞) ≤ G.rainbowConnectionNumber := by
  rw [le_rainbowConnectionNumber_iff]; intro m ⟨c, hc⟩; have : Nonempty V := hG.nonempty
  obtain ⟨u, v, huv_dist⟩ := G.exists_dist_eq_diam; rw [← huv_dist]
  rcases eq_or_ne u v with rfl | huv
  · simp
  · obtain ⟨p, hp⟩ := isRainbowConnectedColoring_iff.mp hc huv; rw [Walk.isRainbow_iff] at hp
    calc G.dist u v ≤ p.length := G.dist_le p
      _ = (p.edgeList.map (c ·)).length := by simp
      _ ≤ Fintype.card (Fin m) := hp.length_le_card
      _ = m := Fintype.card_fin m
private lemma exists_walk_length_add_one_le_of_mem_edges {H : SimpleGraph V} {w v a b : V} :
    ∀ (R : H.Walk w v), s(a, b) ∈ R.edges →
      ∃ z, z ∈ s(a, b) ∧ ∃ R₂ : H.Walk z v, R₂.length + 1 ≤ R.length
  | .nil, h => by simp at h
  | @Walk.cons _ _ u u' _ _ R', h => by
    rcases List.mem_cons.mp h with heq | hmem
    · exact ⟨u', heq ▸ Sym2.mem_mk_right u u', R', le_rfl⟩
    · obtain ⟨z, hz, R₂, hlen⟩ := exists_walk_length_add_one_le_of_mem_edges R' hmem
      exact ⟨z, hz, R₂, hlen.trans (Nat.le_succ _)⟩
private lemma isKRainbowConnected_of_clique_cover {m : ℕ} {S : Fin m → Set V}
    {H : SimpleGraph V} (hH_adj : ∀ u v, H.Adj u v ↔ u ≠ v ∧ ∃ i : Fin m, u ∈ S i ∧ v ∈ S i)
    (hH_conn : H.Preconnected) : H.IsKRainbowConnected m := by
  classical
  let colorSet : Sym2 V → Finset (Fin m) :=
    fun q ↦ Finset.univ.filter fun i : Fin m ↦ ∀ w ∈ q, w ∈ S i
  have hcolor_ne : ∀ e : H.edgeSet, (colorSet e.1).Nonempty := by
    rintro ⟨q, hq⟩; induction q using Sym2.ind with
    | _ a b =>
      obtain ⟨_, i, ha, hb⟩ := (hH_adj a b).mp (H.mem_edgeSet.mp hq)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
        fun w hw ↦ (Sym2.mem_iff.mp hw).elim (fun h ↦ h ▸ ha) (fun h ↦ h ▸ hb)⟩⟩
  let c : H.EdgeLabeling (Fin m) := fun e ↦ (colorSet e.1).min' (hcolor_ne e)
  have hc_mem : ∀ (e : H.edgeSet) {w : V}, w ∈ e.1 → w ∈ S (c e) := fun e _ hw ↦
    (Finset.mem_filter.mp (Finset.min'_mem _ (hcolor_ne e))).2 _ hw
  have hR_rainbow : ∀ {u v : V} (R : H.Walk u v), R.length = H.dist u v → R.IsRainbow c := by
    intro u v R hR; induction R with
    | nil => exact Walk.isRainbow_nil c
    | @cons u w v hadj R' ih =>
      have hR' : R'.length = H.dist w v := by
        refine le_antisymm ?_ (H.dist_le R')
        obtain ⟨R'', hR''⟩ := (hH_conn w v).exists_walk_length_eq_dist
        have := H.dist_le (Walk.cons hadj R''); rw [Walk.length_cons] at hR this; omega
      rw [Walk.isRainbow_cons]; refine ⟨fun hmem ↦ ?_, ih hR'⟩
      obtain ⟨⟨q, hq⟩, he'_mem, he'_col⟩ := List.mem_map.mp hmem
      have he'_edges : q ∈ R'.edges := Walk.mem_edgeList_iff.mp he'_mem
      induction q using Sym2.ind with
      | _ a b =>
        obtain ⟨z, hz_ab, R₂, hR₂_len⟩ := exists_walk_length_add_one_le_of_mem_edges R' he'_edges
        have hu_Sj := hc_mem ⟨s(u, w), hadj⟩ (Sym2.mem_mk_left u w)
        have hz_Sj := he'_col ▸ hc_mem ⟨s(a, b), hq⟩ hz_ab; rcases eq_or_ne u z with rfl | huz
        · have := H.dist_le R₂; rw [Walk.length_cons] at hR; omega
        · have := H.dist_le (Walk.cons ((hH_adj u z).mpr ⟨huz, _, hu_Sj, hz_Sj⟩) R₂)
          rw [Walk.length_cons] at hR this; omega
  refine ⟨c, isRainbowConnectedColoring_iff.mpr fun u v _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := (hH_conn u v).exists_walk_length_eq_dist; exact ⟨R, hR_rainbow R hR⟩
/-- Every finite connected unit-interval graph `G` satisfies
`G.rainbowConnectionNumber = (G.diam : ℕ∞)`. -/
theorem IsUnitIntervalGraph.rainbowConnectionNumber_eq_diam [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hU : IsUnitIntervalGraph G) :
    G.rainbowConnectionNumber = (G.diam : ℕ∞) := by
  classical
  have : Fintype V := Fintype.ofFinite V; rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · simp [diam_eq_zero.mpr (Or.inr hsub)]
  by_cases htop : G = ⊤
  · subst htop; refine le_antisymm ?_ (natCast_diam_le_rainbowConnectionNumber hG)
    rw [diam_top, Nat.cast_one, ← Nat.cast_one, rainbowConnectionNumber_le_iff_isKRainbowConnected,
      isKRainbowConnected_one_iff]
  refine le_antisymm ?_ (natCast_diam_le_rainbowConnectionNumber hG)
  obtain ⟨l, rfl⟩ := hU; let r : V → ℝ := fun v ↦ l v + 1
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  obtain ⟨y, -, hy⟩ := Finset.exists_max_image Finset.univ l Finset.univ_nonempty
  have hxl : ∀ v, l x ≤ l v := fun v ↦ hx v (Finset.mem_univ v)
  have hyl : ∀ v, l v ≤ l y := fun v ↦ hy v (Finset.mem_univ v); have hxy_gap : l x + 1 < l y := by
    by_contra! hle; apply htop; ext u v; rw [unitIntervalGraph_adj_iff_le, top_adj]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by linarith [hyl u, hxl v], by linarith [hyl v, hxl u]⟩⟩
  have hxy_ne : x ≠ y := by rintro rfl; linarith
  have hxy_nadj : ¬ (unitIntervalGraph l).Adj x y := by
    rw [unitIntervalGraph_adj_iff_le]; rintro ⟨_, _, h⟩; linarith
  obtain ⟨q₀, hq₀_len⟩ := (hG x y).exists_walk_length_eq_dist
  let p : (unitIntervalGraph l).Walk x y := q₀.bypass
  have hp_len : p.length = (unitIntervalGraph l).dist x y :=
    le_antisymm (q₀.length_bypass_le_length.trans_eq hq₀_len) ((unitIntervalGraph l).dist_le p)
  set m := p.length with hm_def; have hm_ge_two : 2 ≤ m := by
    by_contra! hlt; interval_cases m
    · exact hxy_ne (Walk.eq_of_length_eq_zero hm_def.symm)
    · exact hxy_nadj (Walk.adj_of_length_eq_one hm_def.symm)
  have hm_le_diam : m ≤ (unitIntervalGraph l).diam :=
    hp_len ▸ (unitIntervalGraph l).dist_le_diam (connected_iff_ediam_ne_top.mp hG)
  suffices hrc : (unitIntervalGraph l).IsKRainbowConnected m from
    hrc.rainbowConnectionNumber_le.trans (Nat.cast_le.mpr hm_le_diam)
  let S : Fin m → Set V := fun i ↦ {u : V | l u ≤ r (p.getVert i.val) ∧ r (p.getVert i.val) ≤ r u}
  have hS_self : ∀ i : Fin m, p.getVert i.val ∈ S i := fun i ↦ ⟨by dsimp [r]; linarith, le_rfl⟩
  have hlast_bound : ∀ u : V, l u ≤ r (p.getVert (m - 1)) := fun u ↦ by
    have hadj := p.adj_getVert_succ (i := m - 1) (by omega)
    rw [show m - 1 + 1 = p.length by omega, Walk.getVert_length] at hadj
    exact (hyl u).trans (unitIntervalGraph_adj_iff_le.mp hadj).2.2
  have hS_cover : ∀ u : V, ∃ i : Fin m, u ∈ S i := fun u ↦ by
    let Iu : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ r (p.getVert i.val) ≤ r u
    have hIu_ne : Iu.Nonempty := ⟨⟨0, by omega⟩, by
      simp only [Iu, Finset.mem_filter, Finset.mem_univ, true_and, Walk.getVert_zero, r]
      linarith [hxl u]⟩
    let i : Fin m := Iu.max' hIu_ne; refine ⟨i, ?_, (Finset.mem_filter.mp (Iu.max'_mem hIu_ne)).2⟩
    by_cases hlast : i.val = m - 1
    · rw [hlast]; exact hlast_bound u
    · let i' : Fin m := ⟨i.val + 1, by omega⟩
      have hi'_notMem : i' ∉ Iu := fun hmem ↦ by
        have hle := Finset.le_max' Iu i' hmem; simp [Fin.le_def, i', i] at hle
      have hgt : r u < r (p.getVert (i.val + 1)) := by simpa [Iu, i'] using hi'_notMem
      have hlu_lt : l u < l (p.getVert (i.val + 1)) := by dsimp [r] at hgt; linarith
      exact hlu_lt.le.trans (unitIntervalGraph_adj_iff_le.mp (p.adj_getVert_succ i.isLt)).2.2
  have hS_step : ∀ k < m, ∃ j : Fin m, p.getVert k ∈ S j ∧ p.getVert (k + 1) ∈ S j := fun k hk ↦ by
    have hadj := unitIntervalGraph_adj_iff_le.mp (p.adj_getVert_succ hk)
    rcases le_or_gt (r (p.getVert k)) (r (p.getVert (k + 1))) with hle | hgt
    · exact ⟨⟨k, hk⟩, hS_self ⟨k, hk⟩, ⟨hadj.2.2, hle⟩⟩
    · have hk1_lt : k + 1 < m := by
        by_contra! hge
        have hky : p.getVert (k + 1) = y := (show k + 1 = p.length by omega) ▸ p.getVert_length
        have : r (p.getVert k) ≤ r y := by dsimp [r]; linarith [hyl (p.getVert k)]
        linarith [hky ▸ hgt]
      exact ⟨⟨k + 1, hk1_lt⟩, ⟨hadj.2.1, hgt.le⟩, hS_self ⟨k + 1, hk1_lt⟩⟩
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ u ≠ v ∧ ∃ i : Fin m, u ∈ S i ∧ v ∈ S i
      symm := ⟨fun _ _ ⟨hne, i, hu, hv⟩ ↦ ⟨hne.symm, i, hv, hu⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  have hHG : H ≤ unitIntervalGraph l := fun _ _ ⟨hne, _, hu, hv⟩ ↦
    unitIntervalGraph_adj_iff_le.mpr ⟨hne, hu.1.trans hv.2, hv.1.trans hu.2⟩
  have hH_spine : ∀ k ≤ m, H.Reachable x (p.getVert k) := by
    intro k hk; induction k with
    | zero => simp
    | succ k ih =>
      refine (ih (by omega)).trans ?_
      rcases eq_or_ne (p.getVert k) (p.getVert (k + 1)) with heq | hne
      · exact heq ▸ Reachable.rfl
      · obtain ⟨j, hj1, hj2⟩ := hS_step k (by omega); exact Adj.reachable ⟨hne, j, hj1, hj2⟩
  have hH_reach : ∀ u : V, H.Reachable x u := fun u ↦ by
    obtain ⟨i, hu⟩ := hS_cover u; refine (hH_spine i.val i.isLt.le).trans ?_
    rcases eq_or_ne (p.getVert i.val) u with rfl | hne
    · exact Reachable.rfl
    · exact Adj.reachable ⟨hne, i, hS_self i, hu⟩
  exact (isKRainbowConnected_of_clique_cover (fun _ _ ↦ Iff.rfl)
    fun u v ↦ (hH_reach u).symm.trans (hH_reach v)).mono_graph hHG
/-- Every finite connected unit-interval graph satisfies
`G.rainbowConnectionNumber.toNat = G.diam`. -/
theorem IsUnitIntervalGraph.toNat_rainbowConnectionNumber_eq_diam [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hU : IsUnitIntervalGraph G) :
    G.rainbowConnectionNumber.toNat = G.diam := by
  rw [hU.rainbowConnectionNumber_eq_diam hG, ENat.toNat_natCast]
end UnitIntervalRainbow

/-! ### 6. Circular-Arc Graphs and Closed Lifted Arcs -/
section CircularArcBasic
variable {V : Type*} {G : SimpleGraph V}
private lemma addCircle_one_coe_eq_iff {x y : ℝ} :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔ ∃ n : ℤ, x - y = n := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]; simp [eq_comm]

/-- Closed lifted arc on `AddCircle (1 : ℝ)` given as the quotient image of `[a, b] ⊆ ℝ`. -/
@[expose] def liftedArc (a b : ℝ) : Set (AddCircle (1 : ℝ)) :=
  (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a b
lemma liftedArc_def (a b : ℝ) :
    liftedArc a b = (QuotientAddGroup.mk : ℝ → AddCircle (1 : ℝ)) '' Set.Icc a b := rfl
@[simp, grind =] theorem mem_liftedArc {a b : ℝ} {q : AddCircle (1 : ℝ)} :
    q ∈ liftedArc a b ↔ ∃ x ∈ Set.Icc a b, (x : AddCircle (1 : ℝ)) = q := Iff.rfl
/-- Intersection graph of closed lifted arcs `liftedArc (a v) (b v)` on `AddCircle (1 : ℝ)`. -/
@[expose] def liftedCircularArcGraph (a b : V → ℝ) : SimpleGraph V :=
  setFamilyGraph (fun v ↦ liftedArc (a v) (b v))
lemma liftedCircularArcGraph_def (a b : V → ℝ) :
    liftedCircularArcGraph a b = setFamilyGraph (fun v ↦ liftedArc (a v) (b v)) := rfl
@[simp, grind =] theorem liftedCircularArcGraph_adj {a b : V → ℝ} {u v : V} :
    (liftedCircularArcGraph a b).Adj u v ↔
      u ≠ v ∧ (liftedArc (a u) (b u) ∩ liftedArc (a v) (b v)).Nonempty := Iff.rfl
theorem liftedArc_nonempty {a b : ℝ} (hab : a ≤ b) : (liftedArc a b).Nonempty :=
  (Set.nonempty_Icc.mpr hab).image _
theorem isConnected_liftedArc {a b : ℝ} (hab : a ≤ b) : IsConnected (liftedArc a b) :=
  (isConnected_Icc hab).image _ (AddCircle.continuous_mk' (1 : ℝ)).continuousOn
theorem isCompact_liftedArc (a b : ℝ) : IsCompact (liftedArc a b) :=
  isCompact_Icc.image (AddCircle.continuous_mk' (1 : ℝ))
theorem isClosed_liftedArc (a b : ℝ) : IsClosed (liftedArc a b) :=
  (isCompact_liftedArc a b).isClosed
@[simp] theorem liftedArc_add_one (a : ℝ) : liftedArc a (a + 1) = Set.univ :=
  AddCircle.coe_image_Icc_eq (1 : ℝ) a
theorem liftedArc_add_int (a b : ℝ) (n : ℤ) : liftedArc (a + n) (b + n) = liftedArc a b := by
  ext q; simp only [mem_liftedArc]
  refine ⟨fun ⟨x, hx, hxq⟩ ↦ ⟨x - n, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩,
    fun ⟨x, hx, hxq⟩ ↦ ⟨x + n, ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_⟩⟩
  · rw [← hxq, addCircle_one_coe_eq_iff]; exact ⟨-n, by push_cast; ring⟩
  · rw [← hxq, addCircle_one_coe_eq_iff]; exact ⟨n, by ring⟩

private noncomputable def realToAngleScaled : ℝ →+ Real.Angle where
  toFun x := ((2 * Real.pi * x : ℝ) : Real.Angle)
  map_zero' := by simp
  map_add' x y := by simp [mul_add]

private noncomputable def realToUnitScaled : ℝ →+ AddCircle (1 : ℝ) where
  toFun x := ((x / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))
  map_zero' := by simp
  map_add' x y := by rw [add_div, AddCircle.coe_add]

private noncomputable def unitToAngle : AddCircle (1 : ℝ) ≃+ Real.Angle where
  toFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (1 : ℝ)) realToAngleScaled fun x hx ↦ by
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    change ((2 * Real.pi * (n • (1 : ℝ)) : ℝ) : Real.Angle) = ((0 : ℝ) : Real.Angle)
    rw [Real.Angle.angle_eq_iff_two_pi_dvd_sub]
    exact ⟨n, by simp [zsmul_eq_mul]⟩
  invFun := QuotientAddGroup.lift (AddSubgroup.zmultiples (2 * Real.pi)) realToUnitScaled
    fun x hx ↦ by
      obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      change (((n • (2 * Real.pi)) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = 0
      rw [AddCircle.coe_eq_zero_iff]
      exact ⟨n, by simp [zsmul_eq_mul, hpi]⟩
  left_inv q := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    change (((2 * Real.pi * x) / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) = (x : AddCircle (1 : ℝ))
    congr 1; field_simp
  right_inv θ := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    change ((2 * Real.pi * (x / (2 * Real.pi)) : ℝ) : Real.Angle) = (x : Real.Angle)
    congr 1; field_simp
  map_add' := map_add _

private lemma unitToAngle_coe (x : ℝ) :
    unitToAngle (x : AddCircle (1 : ℝ)) = ((2 * Real.pi * x : ℝ) : Real.Angle) := rfl

private lemma image_unitToAngle_univ :
    unitToAngle '' (Set.univ : Set (AddCircle (1 : ℝ))) = Set.univ := by
  ext θ
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨unitToAngle.symm θ, trivial, unitToAngle.apply_symm_apply θ⟩⟩

private lemma image_unitToAngle_liftedArc {a b : ℝ} (hab : a ≤ b) (hba1 : b < a + 1) :
    unitToAngle '' liftedArc a b =
      (Order.Circular.CircularArc.interval
        (unitToAngle (a : AddCircle (1 : ℝ)))
        (unitToAngle (b : AddCircle (1 : ℝ)))).carrier := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Order.Circular.CircularArc.carrier_interval_self]
    simp [liftedArc]
  have hne_ab : (a : AddCircle (1 : ℝ)) ≠ (b : AddCircle (1 : ℝ)) := fun heq ↦ by
    obtain ⟨n, hn⟩ := addCircle_one_coe_eq_iff.mp heq
    have hn_gt : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < n)
    have hn_lt : n < (0 : ℤ) := by exact_mod_cast (by linarith : (n : ℝ) < 0)
    omega
  rw [Order.Circular.CircularArc.carrier_interval_of_ne (unitToAngle.injective.ne hne_ab)]
  ext θ
  obtain ⟨q, rfl⟩ := unitToAngle.surjective θ
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [unitToAngle.injective.mem_set_image, Set.mem_cIcc, unitToAngle_coe, unitToAngle_coe,
    unitToAngle_coe]
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [show btw ((2 * Real.pi * a : ℝ) : Real.Angle) ((2 * Real.pi * t : ℝ) : Real.Angle)
      ((2 * Real.pi * b : ℝ) : Real.Angle) ↔
      toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a) ≤
        toIocMod hp 0 (2 * Real.pi * b - 2 * Real.pi * a) from
    QuotientAddGroup.btw_coe_iff' (hp' := ⟨hp⟩)]
  have hIoc : toIocMod hp 0 (2 * Real.pi * b - 2 * Real.pi * a) =
      2 * Real.pi * b - 2 * Real.pi * a := by
    rw [toIocMod_eq_iff]
    exact ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, 0, by simp⟩
  rw [hIoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨has, hsb⟩, hst⟩
    obtain ⟨n, hsn⟩ := addCircle_one_coe_eq_iff.mp hst
    have hIco : toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a) =
        2 * Real.pi * s - 2 * Real.pi * a := by
      rw [toIcoMod_eq_iff]
      refine ⟨⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩, -n, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_neg]
      nlinarith [Real.pi_pos]
    rw [hIco]
    nlinarith [Real.pi_pos]
  · intro hle
    set u := toIcoMod hp 0 (2 * Real.pi * t - 2 * Real.pi * a)
    obtain ⟨hu_mem, m, hm⟩ := (toIcoMod_eq_iff hp).mp (rfl : toIcoMod hp 0 _ = u)
    refine ⟨a + u / (2 * Real.pi), ⟨?_, ?_⟩, ?_⟩
    · have : 0 ≤ u / (2 * Real.pi) := div_nonneg hu_mem.1 hp.le
      linarith
    · have : u / (2 * Real.pi) ≤ b - a := (div_le_iff₀ hp).mpr (by linarith)
      linarith
    · rw [addCircle_one_coe_eq_iff]
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul] at hm
      have hpi_ne : 2 * Real.pi ≠ 0 := hp.ne'
      push_cast; field_simp; linarith

/-- `G` is a circular-arc graph iff `G` is the intersection graph of closed lifted arcs
`liftedArc (a v) (b v)` on `AddCircle (1 : ℝ)` with `a v ≤ b v ≤ a v + 1`. -/
theorem isCircularArcGraph_iff_exists_liftedArc : G.IsCircularArcGraph ↔
      ∃ a b : V → ℝ, (∀ v, a v ≤ b v ∧ b v ≤ a v + 1) ∧
        G = setFamilyGraph (fun v ↦ liftedArc (a v) (b v)) := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨X, rfl⟩
    have hex : ∀ v : V, ∃ ab : ℝ × ℝ, ab.1 ≤ ab.2 ∧ ab.2 ≤ ab.1 + 1 ∧
        (X v).carrier = unitToAngle '' liftedArc ab.1 ab.2 := fun v ↦ by
      cases hXv : X v with
      | full =>
        have h01 : liftedArc 0 1 = Set.univ := by simpa using liftedArc_add_one 0
        refine ⟨(0, 1), by norm_num, by norm_num, ?_⟩
        dsimp
        rw [h01, image_unitToAngle_univ]
      | closed I =>
        obtain ⟨r₁, hr₁⟩ := QuotientAddGroup.mk_surjective (unitToAngle.symm I.leftEndpoint)
        obtain ⟨r₂', hr₂'⟩ := QuotientAddGroup.mk_surjective (unitToAngle.symm I.rightEndpoint)
        have hleft : unitToAngle (r₁ : AddCircle (1 : ℝ)) = I.leftEndpoint := by
          rw [hr₁, unitToAngle.apply_symm_apply]
        rcases eq_or_ne I.leftEndpoint I.rightEndpoint with heq | hne
        · refine ⟨(r₁, r₁), le_rfl, by linarith, ?_⟩
          dsimp
          rw [image_unitToAngle_liftedArc le_rfl (by linarith), hleft]
          have hI : I = Order.Circular.ClosedArc.singleton I.leftEndpoint := by ext <;> simp [heq]
          rw [hI]
          rfl
        · set r₂ := toIcoMod one_pos r₁ r₂'
          obtain ⟨hr₂_mem, m, hm⟩ :=
            (toIcoMod_eq_iff one_pos).mp (rfl : toIcoMod one_pos r₁ r₂' = r₂)
          have hr₂_coe : (r₂ : AddCircle (1 : ℝ)) = (r₂' : AddCircle (1 : ℝ)) := by
            rw [addCircle_one_coe_eq_iff]
            refine ⟨-m, ?_⟩
            simp only [zsmul_eq_mul, mul_one] at hm
            push_cast; linarith
          have hright : unitToAngle (r₂ : AddCircle (1 : ℝ)) = I.rightEndpoint := by
            rw [hr₂_coe, hr₂', unitToAngle.apply_symm_apply]
          refine ⟨(r₁, r₂), hr₂_mem.1, hr₂_mem.2.le, ?_⟩
          dsimp
          rw [image_unitToAngle_liftedArc hr₂_mem.1 hr₂_mem.2, hleft, hright]
          rfl
    choose ab hab using hex
    refine ⟨fun v ↦ (ab v).1, fun v ↦ (ab v).2, fun v ↦ ⟨(hab v).1, (hab v).2.1⟩, ?_⟩
    ext u v
    simp only [circularArcGraph_adj, setFamilyGraph_adj, (hab u).2.2, (hab v).2.2,
      ← Set.image_inter unitToAngle.injective, Set.image_nonempty]
  · rintro ⟨a, b, hab, rfl⟩
    let X : V → Order.Circular.CircularArc Real.Angle := fun v ↦
      if b v = a v + 1 then .full
      else .interval (unitToAngle (a v : AddCircle (1 : ℝ))) (unitToAngle (b v : AddCircle (1 : ℝ)))
    have hX : ∀ v, (X v).carrier = unitToAngle '' liftedArc (a v) (b v) := fun v ↦ by
      by_cases h : b v = a v + 1
      · simp only [X, h, ↓reduceIte, Order.Circular.CircularArc.carrier_full, liftedArc_add_one,
          image_unitToAngle_univ]
      · simp only [X, h, ↓reduceIte]
        exact (image_unitToAngle_liftedArc (hab v).1 (lt_of_le_of_ne (hab v).2 h)).symm
    refine ⟨X, ?_⟩
    ext u v
    simp only [setFamilyGraph_adj, circularArcGraph_adj, hX u, hX v,
      ← Set.image_inter unitToAngle.injective, Set.image_nonempty]

/-- Equivalent formulation via `PaperLib.Combinatorics.IntervalGraph.liftedCircularArcGraph`. -/
theorem isCircularArcGraph_iff_exists_liftedCircularArcGraph : G.IsCircularArcGraph ↔
      ∃ a b : V → ℝ, (∀ v, a v ≤ b v ∧ b v ≤ a v + 1) ∧ G = liftedCircularArcGraph a b :=
  isCircularArcGraph_iff_exists_liftedArc

private noncomputable def realToUnitIoo (x : ℝ) : ℝ := 1 / 2 + x / (4 * (1 + |x|))
private lemma realToUnitIoo_mem_Ioo (x : ℝ) : realToUnitIoo x ∈ Set.Ioo (1 / 4 : ℝ) (3 / 4) := by
  have hden : (0 : ℝ) < 4 * (1 + |x|) := by positivity
  have hlow : -1 / 4 < x / (4 * (1 + |x|)) := by rw [lt_div_iff₀ hden]; linarith [neg_abs_le x]
  have hhigh : x / (4 * (1 + |x|)) < 1 / 4 := by rw [div_lt_iff₀ hden]; linarith [le_abs_self x]
  exact ⟨by dsimp [realToUnitIoo]; linarith, by dsimp [realToUnitIoo]; linarith⟩
private lemma strictMono_realToUnitIoo : StrictMono realToUnitIoo := by
  intro x y hxy; dsimp [realToUnitIoo]
  rw [add_lt_add_iff_left, div_lt_div_iff₀ (by positivity) (by positivity)]
  rcases le_or_gt 0 x with hx | hx <;> rcases le_or_gt 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]; nlinarith
  · linarith
  · rw [abs_of_neg hx, abs_of_nonneg hy]; nlinarith
  · rw [abs_of_neg hx, abs_of_neg hy]; nlinarith

/-- Every graph admitting a closed real-interval representation is a circular-arc graph. -/
theorem IsClosedIntervalRepr.isCircularArcGraph {l r : V → ℝ}
    (hlr : IsClosedIntervalRepr G l r) : G.IsCircularArcGraph := by
  rw [isCircularArcGraph_iff_exists_liftedArc]
  let a : V → ℝ := fun v ↦ realToUnitIoo (l v)
  let b : V → ℝ := fun v ↦ realToUnitIoo (r v)
  refine ⟨a, b, fun v ↦ ⟨strictMono_realToUnitIoo.monotone (hlr.le v), ?_⟩, ?_⟩
  · linarith [(realToUnitIoo_mem_Ioo (l v)).1, (realToUnitIoo_mem_Ioo (r v)).2]
  · rw [hlr.eq_closedIntervalGraph]
    ext u v
    rw [closedIntervalGraph_adj, setFamilyGraph_adj]
    refine and_congr_right fun _ ↦ ⟨fun ⟨x, hxu, hxv⟩ ↦ ?_, ?_⟩
    · exact ⟨(realToUnitIoo x : AddCircle (1 : ℝ)),
        ⟨realToUnitIoo x, ⟨strictMono_realToUnitIoo.monotone hxu.1,
          strictMono_realToUnitIoo.monotone hxu.2⟩, rfl⟩,
        ⟨realToUnitIoo x, ⟨strictMono_realToUnitIoo.monotone hxv.1,
          strictMono_realToUnitIoo.monotone hxv.2⟩, rfl⟩⟩
    · rintro ⟨q, ⟨x, hxu, hxq⟩, ⟨y, hyv, hyq⟩⟩
      have hxIco : x ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨by linarith [(realToUnitIoo_mem_Ioo (l u)).1, hxu.1],
          by linarith [(realToUnitIoo_mem_Ioo (r u)).2, hxu.2]⟩
      have hyIco : y ∈ Set.Ico (0 : ℝ) (0 + 1) :=
        ⟨by linarith [(realToUnitIoo_mem_Ioo (l v)).1, hyv.1],
          by linarith [(realToUnitIoo_mem_Ioo (r v)).2, hyv.2]⟩
      have hyx_eq : y = x :=
        (AddCircle.coe_eq_coe_iff_of_mem_Ico hyIco hxIco).mp (hyq.trans hxq.symm)
      have hlu_rv : l u ≤ r v :=
        strictMono_realToUnitIoo.le_iff_le.mp (hxu.1.trans (hyx_eq ▸ hyv.2))
      have hlv_ru : l v ≤ r u :=
        strictMono_realToUnitIoo.le_iff_le.mp ((hyx_eq ▸ hyv.1).trans hxu.2)
      rw [Set.Icc_inter_Icc, Set.nonempty_Icc]
      exact max_le (le_min (hlr.le u) hlu_rv) (le_min hlv_ru (hlr.le v))

/-- Every finite interval graph is a circular-arc graph. -/
theorem IsIntervalGraph.isCircularArcGraph [Finite V] (hG : IsIntervalGraph G) :
    G.IsCircularArcGraph := by
  obtain ⟨l, r, hlr⟩ := isIntervalGraph_iff_exists_isClosedIntervalRepr.mp hG
  exact hlr.isCircularArcGraph
end CircularArcBasic

/-! ### 7. Dominating Cycles in Non-Interval Circular-Arc Graphs -/
section DominatingCycle
variable {V : Type*}
private lemma diam_cycleGraph_le_div_two {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).diam ≤ k / 2 := by
  have : NeZero k := ⟨by omega⟩; have hadd : ∀ (d : ℕ) (i : Fin k), (cycleGraph k).edist i
      (i + Fin.ofNat k d) ≤ d := fun d ↦ Nat.recOn d (fun i ↦ by simp) fun d ih i ↦ by
    have h1 : i + Fin.ofNat k (d + 1) = i + 1 + Fin.ofNat k d := by
      rw [add_assoc]; congr 1; ext
      simp [Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_comm 1 d]
    rw [h1]; exact ((cycleGraph k).edist_triangle (v := i + 1)).trans <| (add_le_add
      (edist_eq_one_iff_adj.mpr (TauCeti.cycleGraph_adj_add_one hk i)).le (ih (i + 1))).trans_eq
      (by push_cast; ring)
  refine ENat.toNat_le_of_le_natCast <| ediam_le_of_edist_le fun i j ↦ ?_
  have hneg := Fin.val_neg (j - i); by_cases h : (j - i).val ≤ k / 2
  · exact ((show i + Fin.ofNat k (j - i).val = j by ext; simp) ▸ hadd _ i).trans
      (Nat.cast_le.mpr h)
  · rw [edist_comm]; exact ((show j + Fin.ofNat k (i - j).val = i by ext; simp) ▸ hadd _ j).trans
      (Nat.cast_le.mpr (by rw [← neg_sub j i, hneg]; split_ifs <;> omega))
private lemma inter_nonempty_of_closed_union_eq_univ {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] {U₁ U₂ : Set X} (h₁ : IsClosed U₁) (h₂ : IsClosed U₂)
    (hne₁ : U₁.Nonempty) (hne₂ : U₂.Nonempty) (hu : U₁ ∪ U₂ = Set.univ) :
    (U₁ ∩ U₂).Nonempty := by
  by_contra! hempty; have heq : U₁ = U₂ᶜ := Set.ext fun x ↦
    ⟨fun hx₁ hx₂ ↦ Set.notMem_empty x (hempty ▸ ⟨hx₁, hx₂⟩),
      fun hx₂ ↦ (Set.eq_univ_iff_forall.mp hu x).resolve_right hx₂⟩
  have hclopen : IsClopen U₁ := ⟨h₁, heq ▸ h₂.isOpen_compl⟩; obtain ⟨x, hx₂⟩ := hne₂
  exact Set.notMem_empty x (hempty ▸ ⟨hclopen.eq_univ hne₁ ▸ Set.mem_univ x, hx₂⟩)
private lemma isIntervalGraph_of_exists_notMem_iUnion
    {B : V → Set (AddCircle (1 : ℝ))} (hB : ∀ v, (B v).Nonempty ∧ IsConnected (B v))
    {q₀ : AddCircle (1 : ℝ)} (hq₀ : ∀ v, q₀ ∉ B v) :
    IsIntervalGraph (setFamilyGraph B) := by
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r₀
  have hB_tgt : ∀ v, B v ⊆ e.target := fun v z hz heq ↦ hq₀ v (heq ▸ hz)
  have hEq : setFamilyGraph B = setFamilyGraph (fun v ↦ e.symm '' B v) := by
    ext u v; simp only [setFamilyGraph_adj]
    refine and_congr_right fun _ ↦
      ⟨fun ⟨z, hzu, hzv⟩ ↦ ⟨e.symm z, ⟨z, hzu, rfl⟩, ⟨z, hzv, rfl⟩⟩, ?_⟩
    rintro ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
    have hz₁₂ : z₁ = z₂ := by rw [← e.right_inv (hB_tgt u hz₁), ← e.right_inv (hB_tgt v hz₂), heq]
    exact ⟨z₁, hz₁, hz₁₂ ▸ hz₂⟩
  rw [hEq]
  exact isIntervalGraph_setFamilyGraph_of_isConnected fun v ↦
    ⟨(hB v).1.image e.symm, (hB v).2.image e.symm (e.continuousOn_invFun.mono (hB_tgt v))⟩
private noncomputable def isoCycleGraphThreeOfTriangle [DecidableEq V] {G : SimpleGraph V}
    {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z) (hxz : G.Adj x z) :
    cycleGraph 3 ≃g G.induce (({x, y, z} : Finset V) : Set V) := by
  let g : Fin 3 → V := ![x, y, z]
  have hg_adj : ∀ i j : Fin 3, i ≠ j → G.Adj (g i) (g j) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [g, hxy.symm, hyz.symm, hxz.symm]
  have hg_inj : Function.Injective g := fun i j hij ↦ by
    by_contra hne; exact G.ne_of_adj (hg_adj i j hne) hij
  let f : Fin 3 → {v // v ∈ (({x, y, z} : Finset V) : Set V)} := fun i ↦
    ⟨g i, by fin_cases i <;> simp [g]⟩
  have hf_bij : Function.Bijective f :=
    ⟨fun _ _ h ↦ hg_inj (congrArg Subtype.val h), fun ⟨w, hw⟩ ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩]⟩
  refine { toEquiv := Equiv.ofBijective f hf_bij, map_rel_iff' := fun {i j} ↦ ?_ }
  rw [cycleGraph_three_eq_top, top_adj, comap_adj, Function.Embedding.coe_subtype]
  simp only [Equiv.ofBijective_apply, f]
  exact ⟨fun h hij ↦ G.ne_of_adj h (congrArg g hij), hg_adj i j⟩
private lemma fullCover_and_connected_of_not_isIntervalGraph [Finite V] {a b : V → ℝ}
    (hab : ∀ v, a v ≤ b v ∧ b v ≤ a v + 1)
    (hnotI : ¬ IsIntervalGraph (setFamilyGraph (fun v ↦ liftedArc (a v) (b v)))) :
    (⋃ v, liftedArc (a v) (b v)) = Set.univ ∧
      (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).Connected ∧
      2 ≤ (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).diam ∧
      ∀ D : Finset V, (⋃ v ∈ D, liftedArc (a v) (b v)) = Set.univ →
        (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).IsDominatingSet (D : Set V) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set B : V → Set (AddCircle (1 : ℝ)) := fun v ↦ liftedArc (a v) (b v)
  set G : SimpleGraph V := setFamilyGraph B; have hB : ∀ v, (B v).Nonempty ∧ IsConnected (B v) :=
    fun v ↦ ⟨liftedArc_nonempty (hab v).1, isConnected_liftedArc (hab v).1⟩
  have hcover : (⋃ v, B v) = Set.univ := by
    by_contra hne_univ; obtain ⟨q₀, hq₀⟩ := Set.nonempty_compl.mpr hne_univ
    exact hnotI (isIntervalGraph_of_exists_notMem_iUnion hB fun v hv ↦
      hq₀ (Set.mem_iUnion.mpr ⟨v, hv⟩))
  have hnontriv : Nontrivial V := by
    by_contra! hsub; exact hnotI ((Subsingleton.elim G ⊤) ▸ isIntervalGraph_top)
  have hne_top : G ≠ ⊤ := fun htop ↦ hnotI (htop ▸ isIntervalGraph_top)
  have hconn : G.Connected := ⟨fun v₀ w₀ ↦ by
    by_contra hnot_reach; let S : Set V := {u | G.Reachable v₀ u}
    have hU₁_cl : IsClosed (⋃ u ∈ S, B u) :=
      S.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_liftedArc _ _
    have hU₂_cl : IsClosed (⋃ u ∈ Sᶜ, B u) :=
      Sᶜ.toFinite.isClosed_biUnion fun _ _ ↦ isClosed_liftedArc _ _
    have hu : (⋃ u ∈ S, B u) ∪ (⋃ u ∈ Sᶜ, B u) = Set.univ := by
      rw [← hcover]; ext x; simp only [Set.mem_union, Set.mem_iUnion]
      exact ⟨fun h ↦ h.elim (fun ⟨u, _, hx⟩ ↦ ⟨u, hx⟩) (fun ⟨u, _, hx⟩ ↦ ⟨u, hx⟩),
        fun ⟨u, hx⟩ ↦ (em (u ∈ S)).imp (fun hs ↦ ⟨u, hs, hx⟩) (fun hns ↦ ⟨u, hns, hx⟩)⟩
    obtain ⟨x, hx₁, hx₂⟩ := inter_nonempty_of_closed_union_eq_univ hU₁_cl hU₂_cl
      (let ⟨x, hx⟩ := (hB v₀).1; ⟨x, Set.mem_iUnion₂.mpr ⟨v₀, Reachable.rfl, hx⟩⟩)
      (let ⟨x, hx⟩ := (hB w₀).1; ⟨x, Set.mem_iUnion₂.mpr ⟨w₀, hnot_reach, hx⟩⟩) hu
    obtain ⟨u, hru, hxu⟩ := Set.mem_iUnion₂.mp hx₁; obtain ⟨w, hnrw, hxw⟩ := Set.mem_iUnion₂.mp hx₂
    exact hnrw (hru.trans (Adj.reachable ⟨fun heq ↦ hnrw (heq ▸ hru), x, hxu, hxw⟩))⟩
  have hdiam_ge_two : 2 ≤ G.diam := by
    have := connected_iff_diam_ne_zero.mp hconn
    have : G.diam ≠ 1 := fun h1 ↦ hne_top (diam_eq_one.mp h1); omega
  refine ⟨hcover, hconn, hdiam_ge_two,
    fun D hD ↦ isDominatingSet_iff.mpr fun w ↦ or_iff_not_imp_left.mpr fun hw ↦ ?_⟩
  obtain ⟨x, hxw⟩ := (hB w).1; obtain ⟨v, hvD, hxv⟩ := Set.mem_iUnion₂.mp (hD ▸ Set.mem_univ x)
  exact ⟨v, hvD, ⟨fun heq ↦ hw (heq ▸ hvD), x, hxw, hxv⟩⟩
private lemma isConnected_biUnion_support_of_walk {X : Type*} [TopologicalSpace X]
    {B : V → Set X} (hB : ∀ v, IsConnected (B v)) {x y : V} (P : (setFamilyGraph B).Walk x y) :
    IsConnected (⋃ v ∈ P.support, B v) := by
  induction P with
  | @nil u => exact (show (⋃ v ∈ ([u] : List V), B v) = B u by ext; simp) ▸ hB u
  | @cons u w y hadj P' ih =>
    have heq : (⋃ v ∈ (u :: P'.support), B v) = B u ∪ ⋃ v ∈ P'.support, B v := by ext; simp
    rw [Walk.support_cons, heq]; obtain ⟨_, p, hpu, hpw⟩ := hadj
    exact IsConnected.union ⟨p, hpu, Set.mem_iUnion₂.mpr ⟨w, P'.start_mem_support, hpw⟩⟩ (hB u) ih
private lemma isIntervalGraph_of_two_arc_cover_no_common_neighbor
    {B : V → Set (AddCircle (1 : ℝ))} (hB : ∀ v, (B v).Nonempty ∧ IsConnected (B v))
    (hB_closed : ∀ v, IsClosed (B v)) {c₁ c₂ : V} (hc₁₂_ne : c₁ ≠ c₂)
    (hcover : B c₁ ∪ B c₂ = Set.univ)
    (hno_tri : ∀ w, w ≠ c₁ → w ≠ c₂ → ¬ ((setFamilyGraph B).Adj w c₁ ∧
      (setFamilyGraph B).Adj w c₂)) :
    IsIntervalGraph (setFamilyGraph B) := by
  classical
  have hadj₁₂ : (B c₁ ∩ B c₂).Nonempty := inter_nonempty_of_closed_union_eq_univ
    (hB_closed c₁) (hB_closed c₂) (hB c₁).1 (hB c₂).1 hcover
  obtain ⟨q₂, hq₂⟩ := (hB c₂).1; obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective q₂
  obtain ⟨q₁, hq₁⟩ := (hB c₁).1; obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective q₁
  let e₂ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r₂
  let e₁ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r₁
  let sh : ℝ → ℝ := fun x ↦ x - r₁ + (r₂ + 2)
  have hsh_cont : Continuous sh := (continuous_id.sub continuous_const).add continuous_const
  have hsh_inj : Function.Injective sh := fun _ _ h ↦ by dsimp [sh] at h; linarith
  let V₁ : Set V := {w : V | w ≠ c₁ ∧ w ≠ c₂ ∧ B w ∩ B c₂ = ∅}
  let V₂ : Set V := {w : V | w ≠ c₁ ∧ w ≠ c₂ ∧ B w ∩ B c₁ = ∅ ∧ ¬ B w ∩ B c₂ = ∅}
  have hV₁_tgt : ∀ w ∈ V₁, B w ⊆ e₂.target := fun w hw z hzw heq ↦
    Set.notMem_empty z (hw.2.2 ▸ ⟨hzw, heq ▸ hq₂⟩)
  have hV₂_tgt : ∀ w ∈ V₂, B w ⊆ e₁.target := fun w hw z hzw heq ↦
    Set.notMem_empty z (hw.2.2.1 ▸ ⟨hzw, heq ▸ hq₁⟩)
  have hV₁_sub : ∀ w ∈ V₁, B w ⊆ B c₁ := fun w hw x hx ↦
    (Set.eq_univ_iff_forall.mp hcover x).resolve_right fun hc ↦
      Set.notMem_empty x (hw.2.2 ▸ ⟨hx, hc⟩)
  have hV₂_sub : ∀ w ∈ V₂, B w ⊆ B c₂ := fun w hw x hx ↦
    (Set.eq_univ_iff_forall.mp hcover x).resolve_left fun hc ↦
      Set.notMem_empty x (hw.2.2.1 ▸ ⟨hx, hc⟩)
  let I : V → Set ℝ := fun v ↦
    if v = c₁ then Set.Icc r₂ (r₂ + 1)
    else if v = c₂ then Set.Icc (r₂ + 1) (r₂ + 3)
    else if v ∈ V₁ then e₂.symm '' B v else sh '' (e₁.symm '' B v)
  have hIc₁ : I c₁ = Set.Icc r₂ (r₂ + 1) := by simp [I]
  have hIc₂ : I c₂ = Set.Icc (r₂ + 1) (r₂ + 3) := by simp [I, hc₁₂_ne.symm]
  have hIV₁ : ∀ w ∈ V₁, I w = e₂.symm '' B w := fun w hw ↦ by simp [I, hw.1, hw.2.1, hw]
  have hIV₂ : ∀ w ∈ V₂, I w = sh '' (e₁.symm '' B w) := fun w hw ↦ by
    have hnv₁ : w ∉ V₁ := fun h ↦ hw.2.2.2 h.2.2; simp [I, hw.1, hw.2.1, hnv₁]
  have hpart : ∀ w, (w = c₁ ∨ w ∈ V₁) ∨ (w = c₂ ∨ w ∈ V₂) := fun w ↦ by
    by_cases hw1 : w = c₁; · exact Or.inl (Or.inl hw1)
    by_cases hw2 : w = c₂; · exact Or.inr (Or.inl hw2)
    by_cases h2 : B w ∩ B c₂ = ∅
    · exact Or.inl (Or.inr ⟨hw1, hw2, h2⟩)
    · refine Or.inr (Or.inr ⟨hw1, hw2, ?_, h2⟩)
      by_contra h1; exact hno_tri w hw1 hw2
        ⟨⟨hw1, Set.nonempty_iff_ne_empty.mpr h1⟩, ⟨hw2, Set.nonempty_iff_ne_empty.mpr h2⟩⟩
  have hI₁_sub : ∀ w ∈ V₁, I w ⊆ Set.Ioo r₂ (r₂ + 1) := fun w hw ↦ by
    rw [hIV₁ w hw]; rintro _ ⟨z, hz, rfl⟩; exact e₂.map_target (hV₁_tgt w hw hz)
  have hI₂_sub : ∀ w ∈ V₂, I w ⊆ Set.Ioo (r₂ + 2) (r₂ + 3) := fun w hw ↦ by
    rw [hIV₂ w hw]; rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩; have hm := e₁.map_target (hV₂_tgt w hw hz)
    exact ⟨by dsimp [sh]; linarith [hm.1], by dsimp [sh]; linarith [hm.2]⟩
  have hI_conn : ∀ v, (I v).Nonempty ∧ IsConnected (I v) := fun v ↦ by
    rcases hpart v with (rfl | hv₁) | (rfl | hv₂)
    · rw [hIc₁]; exact ⟨Set.nonempty_Icc.mpr (by linarith), isConnected_Icc (by linarith)⟩
    · rw [hIV₁ v hv₁]; exact ⟨(hB v).1.image _,
        (hB v).2.image _ (e₂.continuousOn_invFun.mono (hV₁_tgt v hv₁))⟩
    · rw [hIc₂]; exact ⟨Set.nonempty_Icc.mpr (by linarith), isConnected_Icc (by linarith)⟩
    · rw [hIV₂ v hv₂]; exact ⟨((hB v).1.image _).image _,
        ((hB v).2.image _ (e₁.continuousOn_invFun.mono (hV₂_tgt v hv₂))).image _
          hsh_cont.continuousOn⟩
  suffices hEq : setFamilyGraph B = setFamilyGraph I from
    hEq ▸ isIntervalGraph_setFamilyGraph_of_isConnected hI_conn
  · ext u v; simp only [setFamilyGraph_adj]; refine and_congr_right fun hne ↦ ?_
    have hcross : ∀ a' b', (a' = c₁ ∨ a' ∈ V₁) → (b' = c₂ ∨ b' ∈ V₂) →
        ((B a' ∩ B b').Nonempty ↔ (I a' ∩ I b').Nonempty) := fun a' b' ha' hb' ↦ by
      rcases ha' with rfl | ha₁ <;> rcases hb' with rfl | hb₂
      · refine ⟨fun _ ↦ ⟨r₂ + 1, ?_⟩, fun _ ↦ hadj₁₂⟩
        rw [hIc₁, hIc₂]; exact ⟨⟨by linarith, le_rfl⟩, ⟨le_rfl, by linarith⟩⟩
      · refine ⟨fun ⟨x, hx₁, hxb⟩ ↦ (Set.notMem_empty x (hb₂.2.2.1 ▸ ⟨hxb, hx₁⟩)).elim, ?_⟩
        rintro ⟨x, hxa, hxb⟩; rw [hIc₁] at hxa; linarith [hxa.2, (hI₂_sub b' hb₂ hxb).1]
      · refine ⟨fun ⟨x, hxa, hx₂⟩ ↦ (Set.notMem_empty x (ha₁.2.2 ▸ ⟨hxa, hx₂⟩)).elim, ?_⟩
        rintro ⟨x, hxa, hxb⟩; rw [hIc₂] at hxb; linarith [(hI₁_sub a' ha₁ hxa).2, hxb.1]
      · refine ⟨fun ⟨x, hxa, hxb⟩ ↦
          (Set.notMem_empty x (ha₁.2.2 ▸ ⟨hxa, hV₂_sub b' hb₂ hxb⟩)).elim, ?_⟩
        rintro ⟨x, hxa, hxb⟩; linarith [(hI₁_sub a' ha₁ hxa).2, (hI₂_sub b' hb₂ hxb).1]
    rcases hpart u with hu | hu <;> rcases hpart v with hv | hv
    · rcases hu with rfl | hu₁ <;> rcases hv with rfl | hv₁
      · exact (hne rfl).elim
      · obtain ⟨x, hx⟩ := (hB v).1
        have hmem : e₂.symm x ∈ I v := by rw [hIV₁ v hv₁]; exact ⟨x, hx, rfl⟩
        exact ⟨fun _ ↦ ⟨e₂.symm x, hIc₁ ▸ Set.Ioo_subset_Icc_self (hI₁_sub v hv₁ hmem), hmem⟩,
          fun _ ↦ ⟨x, hV₁_sub v hv₁ hx, hx⟩⟩
      · obtain ⟨x, hx⟩ := (hB u).1
        have hmem : e₂.symm x ∈ I u := by rw [hIV₁ u hu₁]; exact ⟨x, hx, rfl⟩
        exact ⟨fun _ ↦ ⟨e₂.symm x, hmem, hIc₁ ▸ Set.Ioo_subset_Icc_self (hI₁_sub u hu₁ hmem)⟩,
          fun _ ↦ ⟨x, hx, hV₁_sub u hu₁ hx⟩⟩
      · rw [hIV₁ u hu₁, hIV₁ v hv₁]
        refine ⟨fun ⟨z, hzu, hzv⟩ ↦ ⟨e₂.symm z, ⟨z, hzu, rfl⟩, ⟨z, hzv, rfl⟩⟩, ?_⟩
        rintro ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
        have hz : z₁ = z₂ := by
          rw [← e₂.right_inv (hV₁_tgt u hu₁ hz₁), ← e₂.right_inv (hV₁_tgt v hv₁ hz₂), heq]
        exact ⟨z₁, hz₁, hz ▸ hz₂⟩
    · exact hcross u v hu hv
    · rw [Set.inter_comm (B u), Set.inter_comm (I u)]; exact hcross v u hv hu
    · rcases hu with rfl | hu₂ <;> rcases hv with rfl | hv₂
      · exact (hne rfl).elim
      · obtain ⟨x, hx⟩ := (hB v).1
        have hmem : sh (e₁.symm x) ∈ I v := by rw [hIV₂ v hv₂]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hsub := hI₂_sub v hv₂ hmem
        exact ⟨fun _ ↦ ⟨sh (e₁.symm x), hIc₂ ▸ ⟨by linarith [hsub.1], hsub.2.le⟩, hmem⟩,
          fun _ ↦ ⟨x, hV₂_sub v hv₂ hx, hx⟩⟩
      · obtain ⟨x, hx⟩ := (hB u).1
        have hmem : sh (e₁.symm x) ∈ I u := by rw [hIV₂ u hu₂]; exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        have hsub := hI₂_sub u hu₂ hmem
        exact ⟨fun _ ↦ ⟨sh (e₁.symm x), hmem, hIc₂ ▸ ⟨by linarith [hsub.1], hsub.2.le⟩⟩,
          fun _ ↦ ⟨x, hx, hV₂_sub u hu₂ hx⟩⟩
      · rw [hIV₂ u hu₂, hIV₂ v hv₂, ← Set.image_inter hsh_inj, Set.image_nonempty]
        refine ⟨fun ⟨z, hzu, hzv⟩ ↦ ⟨e₁.symm z, ⟨z, hzu, rfl⟩, ⟨z, hzv, rfl⟩⟩, ?_⟩
        rintro ⟨_, ⟨z₁, hz₁, rfl⟩, ⟨z₂, hz₂, heq⟩⟩
        have hz : z₁ = z₂ := by
          rw [← e₁.right_inv (hV₂_tgt u hu₂ hz₁), ← e₁.right_inv (hV₂_tgt v hv₂ hz₂), heq]
        exact ⟨z₁, hz₁, hz ▸ hz₂⟩
private lemma liftedArc_preimage_Icc_of_open_nhds {a b r₀ : ℝ} {O : Set (AddCircle (1 : ℝ))}
    (hba1 : b < a + 1) (hO_open : IsOpen O) (hO_sub : O ⊆ liftedArc a b)
    (hr₀_O : (r₀ : AddCircle (1 : ℝ)) ∈ O) :
    ∃ b₀ c₀ : ℝ, r₀ < b₀ ∧ b₀ < c₀ ∧ c₀ < r₀ + 1 ∧
      ∀ x ∈ Set.Icc r₀ (r₀ + 1),
        (x : AddCircle (1 : ℝ)) ∈ liftedArc a b ↔ x ∈ Set.Icc r₀ b₀ ∪ Set.Icc c₀ (r₀ + 1) := by
  obtain ⟨y, hy, hyr⟩ := hO_sub hr₀_O; obtain ⟨m, hmy⟩ := addCircle_one_coe_eq_iff.mp hyr.symm
  let a₀ := a + m; let b₀ := b + m; let c₀ := a₀ + 1
  have ha₀_le : a₀ ≤ r₀ := by dsimp [a₀]; linarith [hy.1]
  have hr₀_le : r₀ ≤ b₀ := by dsimp [b₀]; linarith [hy.2]
  have hb₀_lt_c₀ : b₀ < c₀ := by dsimp [b₀, c₀, a₀]; linarith
  have hc₀_le : c₀ ≤ r₀ + 1 := by dsimp [c₀]; linarith
  have harc_eq : liftedArc a b = liftedArc a₀ b₀ := (liftedArc_add_int a b m).symm
  have hiff : ∀ x ∈ Set.Icc r₀ (r₀ + 1),
      (x : AddCircle (1 : ℝ)) ∈ liftedArc a b ↔ x ∈ Set.Icc r₀ b₀ ∪ Set.Icc c₀ (r₀ + 1) := by
    intro x hx; rw [harc_eq]
    refine ⟨?_, fun h ↦ h.elim (fun hx₁ ↦ ⟨x, ⟨ha₀_le.trans hx₁.1, hx₁.2⟩, rfl⟩) fun hx₂ ↦
      ⟨x - 1, ⟨by dsimp [c₀] at hx₂; linarith [hx₂.1], by linarith [hx₂.2, hr₀_le]⟩,
        addCircle_one_coe_eq_iff.mpr ⟨-1, by ring⟩⟩⟩
    rintro ⟨z, hz, hzx⟩; obtain ⟨n, hxz⟩ := addCircle_one_coe_eq_iff.mp hzx.symm
    have hn0 : (-1 : ℤ) < n := by exact_mod_cast (by linarith [hx.1, hz.2] : (-1 : ℝ) < n)
    have hn1 : n < (2 : ℤ) := by exact_mod_cast (by linarith [hx.2, hz.1] : (n : ℝ) < 2)
    interval_cases n
    · left; simp only [Int.cast_zero] at hxz; exact ⟨hx.1, by linarith [hz.2]⟩
    · right; simp only [Int.cast_one] at hxz; exact ⟨by dsimp [c₀]; linarith [hz.1], hx.2⟩
  have hball_pt : ∀ z : ℝ, (z : AddCircle (1 : ℝ)) ∈ O →
      ∃ δ > 0, ∀ t, |t - z| < δ → (t : AddCircle (1 : ℝ)) ∈ liftedArc a b := fun z hz ↦ by
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp
      (hO_open.preimage (AddCircle.continuous_mk' (1 : ℝ))) z hz
    exact ⟨δ, hδ, fun t ht ↦ hO_sub (hb (by rwa [Metric.mem_ball, Real.dist_eq]))⟩
  obtain ⟨δ₁, hδ₁, hb₁⟩ := hball_pt r₀ hr₀_O; let ε₁ := min (δ₁ / 2) ((c₀ - r₀) / 2)
  have hε₁_pos : 0 < ε₁ := lt_min (by positivity) (by linarith)
  have hε₁_r : ε₁ ≤ (c₀ - r₀) / 2 := min_le_right _ _; have hε₁_l : ε₁ ≤ δ₁ / 2 := min_le_left _ _
  have hx₁_mem := (hiff (r₀ + ε₁) ⟨by linarith, by linarith⟩).mp
    (hb₁ _ (by rw [show r₀ + ε₁ - r₀ = ε₁ by ring, abs_of_pos hε₁_pos]; linarith))
  have hr₀_lt_b₀ : r₀ < b₀ := hx₁_mem.elim (fun h ↦ by linarith [h.2]) fun h ↦ by linarith [h.1]
  obtain ⟨δ₂, hδ₂, hb₂⟩ := hball_pt (r₀ + 1) (by rwa [AddCircle.coe_add_period])
  let ε₂ := min (δ₂ / 2) ((r₀ + 1 - b₀) / 2)
  have hε₂_pos : 0 < ε₂ := lt_min (by positivity) (by linarith)
  have hε₂_r : ε₂ ≤ (r₀ + 1 - b₀) / 2 := min_le_right _ _
  have hε₂_l : ε₂ ≤ δ₂ / 2 := min_le_left _ _
  have hx₂_mem := (hiff (r₀ + 1 - ε₂) ⟨by linarith, by linarith⟩).mp <| hb₂ _ <| by
    rw [show r₀ + 1 - ε₂ - (r₀ + 1) = -ε₂ by ring, abs_neg, abs_of_pos hε₂_pos]; linarith
  have hc₀_lt : c₀ < r₀ + 1 := hx₂_mem.elim (fun h ↦ by linarith [h.2]) fun h ↦ by linarith [h.1]
  exact ⟨b₀, c₀, hr₀_lt_b₀, hb₀_lt_c₀, hc₀_lt, hiff⟩
private lemma liftedArc_preimage_Icc_of_notMem {a b r₀ : ℝ} (hab : a ≤ b)
    (hnotMem : (r₀ : AddCircle (1 : ℝ)) ∉ liftedArc a b) :
    ∃ α β : ℝ, r₀ < α ∧ α ≤ β ∧ β < r₀ + 1 ∧
      ∀ x ∈ Set.Icc r₀ (r₀ + 1), (x : AddCircle (1 : ℝ)) ∈ liftedArc a b ↔ x ∈ Set.Icc α β := by
  let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r₀
  have hB_tgt : liftedArc a b ⊆ e.target := fun z hz heq ↦ hnotMem (heq ▸ hz)
  let J : Set ℝ := e.symm '' liftedArc a b
  have hJ_ne : J.Nonempty := (liftedArc_nonempty hab).image e.symm; have hJ_comp : IsCompact J :=
    (isCompact_liftedArc a b).image_of_continuousOn (e.continuousOn_invFun.mono hB_tgt)
  have hJ_ord : J.OrdConnected :=
    ((isConnected_liftedArc hab).image e.symm
      (e.continuousOn_invFun.mono hB_tgt)).isPreconnected.ordConnected
  have hJ_Ioo : J ⊆ Set.Ioo r₀ (r₀ + 1) := by rintro _ ⟨z, hz, rfl⟩; exact e.map_target (hB_tgt hz)
  have hα_mem : sInf J ∈ J := hJ_comp.sInf_mem hJ_ne
  have hβ_mem : sSup J ∈ J := hJ_comp.sSup_mem hJ_ne
  have hJ_eq : J = Set.Icc (sInf J) (sSup J) := Set.Subset.antisymm
    (fun y hy ↦ ⟨csInf_le hJ_comp.bddBelow hy, le_csSup hJ_comp.bddAbove hy⟩)
    (hJ_ord.out hα_mem hβ_mem)
  refine ⟨sInf J, sSup J, (hJ_Ioo hα_mem).1, csInf_le hJ_comp.bddBelow hβ_mem,
    (hJ_Ioo hβ_mem).2, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hx_gt
  · exact ⟨fun h ↦ (hnotMem h).elim, fun h ↦ by linarith [(hJ_Ioo hα_mem).1, h.1]⟩
  rcases eq_or_lt_of_le hx.2 with rfl | hx_lt
  · have hnot1 : ((r₀ + 1 : ℝ) : AddCircle (1 : ℝ)) ∉ liftedArc a b := by
      rwa [AddCircle.coe_add_period]
    exact ⟨fun h ↦ (hnot1 h).elim, fun h ↦ by linarith [(hJ_Ioo hβ_mem).2, h.2]⟩
  rw [← hJ_eq]; refine ⟨fun h ↦ ⟨(x : AddCircle (1 : ℝ)), h, e.left_inv ⟨hx_gt, hx_lt⟩⟩, ?_⟩
  rintro ⟨z, hz, hzx⟩; have heq : (x : AddCircle (1 : ℝ)) = z := hzx ▸ e.right_inv (hB_tgt hz)
  exact heq ▸ hz
private lemma exists_cut_circle_intervals_of_min_cover [Finite V] {a b : V → ℝ}
    (hab : ∀ v, a v ≤ b v ∧ b v ≤ a v + 1) {C₀ : Finset V} {k : ℕ} (hk : 3 ≤ k)
    (hcard : C₀.card = k) (hcover : (⋃ v ∈ C₀, liftedArc (a v) (b v)) = Set.univ)
    (hmin : ∀ D : Finset V, (⋃ v ∈ D, liftedArc (a v) (b v)) = Set.univ → k ≤ D.card) :
    ∃ v₀ ∈ C₀, ∃ (r₀ b₀ c₀ : ℝ) (uFin : Fin (k - 1) → {v // v ∈ C₀ ∧ v ≠ v₀})
      (α β xp : Fin (k - 1) → ℝ),
      r₀ < b₀ ∧ b₀ < c₀ ∧ c₀ < r₀ + 1 ∧ (r₀ : AddCircle (1 : ℝ)) ∈ liftedArc (a v₀) (b v₀) ∧
      Function.Bijective uFin ∧ StrictMono α ∧ StrictMono β ∧ StrictMono xp ∧
      (∀ t, r₀ < α t ∧ α t ≤ β t ∧ β t < r₀ + 1) ∧
      (∀ t, b₀ < xp t ∧ xp t < c₀ ∧ xp t ∈ Set.Icc (α t) (β t) ∧
        ∀ s, s ≠ t → xp t ∉ Set.Icc (α s) (β s)) ∧
      (∀ x ∈ Set.Icc r₀ (r₀ + 1), (x : AddCircle (1 : ℝ)) ∈ liftedArc (a v₀) (b v₀) ↔
        x ∈ Set.Icc r₀ b₀ ∪ Set.Icc c₀ (r₀ + 1)) ∧
      (∀ t, ∀ x ∈ Set.Icc r₀ (r₀ + 1),
        (x : AddCircle (1 : ℝ)) ∈ liftedArc (a (uFin t).1) (b (uFin t).1) ↔
          x ∈ Set.Icc (α t) (β t)) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set B : V → Set (AddCircle (1 : ℝ)) := fun v ↦ liftedArc (a v) (b v)
  have hpriv : ∀ v ∈ C₀, ∃ O : Set (AddCircle (1 : ℝ)), IsOpen O ∧ O.Nonempty ∧ O ⊆ B v ∧
      ∀ u ∈ C₀, u ≠ v → ∀ q ∈ O, q ∉ B u := fun v hv ↦ by
    let O := (⋃ u ∈ C₀.erase v, B u)ᶜ
    have hO_open : IsOpen O := ((C₀.erase v).finite_toSet.isClosed_biUnion
      fun u _ ↦ isClosed_liftedArc (a u) (b u)).isOpen_compl
    have hO_ne : O.Nonempty := Set.nonempty_compl.mpr fun huniv ↦ by
      have := hmin (C₀.erase v) huniv; have := Finset.card_erase_of_mem hv; omega
    refine ⟨O, hO_open, hO_ne, fun q hq ↦ ?_, fun u hu huv q hq hqu ↦
      hq (Set.mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, hu⟩, hqu⟩)⟩
    obtain ⟨u, huC, hqu⟩ := Set.mem_iUnion₂.mp (hcover ▸ Set.mem_univ q)
    exact (eq_or_ne u v).elim (fun h ↦ h ▸ hqu) fun huv ↦
      (hq (Set.mem_iUnion₂.mpr ⟨u, Finset.mem_erase.mpr ⟨huv, huC⟩, hqu⟩)).elim
  obtain ⟨v₀, hv₀⟩ : C₀.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨O₀, hO₀_open, ⟨q₀, hq₀_O⟩, hO₀_sub, hO₀_disj⟩ := hpriv v₀ hv₀
  obtain ⟨r₀, rfl⟩ := QuotientAddGroup.mk_surjective q₀
  have hba1_v₀ : b v₀ < a v₀ + 1 := lt_of_le_of_ne (hab v₀).2 fun heq ↦ by
    have huniv : (⋃ v ∈ ({v₀} : Finset V), B v) = Set.univ := by simp [B, heq, liftedArc_add_one]
    have := hmin {v₀} huniv; simp at this; omega
  obtain ⟨b₀, c₀, hr₀_b₀, hb₀_c₀, hc₀_r₀1, hv₀_iff⟩ :=
    liftedArc_preimage_Icc_of_open_nhds hba1_v₀ hO₀_open hO₀_sub hq₀_O
  let C' := C₀.erase v₀
  have hC'_card : C'.card = k - 1 := by rw [Finset.card_erase_of_mem hv₀, hcard]
  have hu_int : ∀ u : C', ∃ ab : ℝ × ℝ, r₀ < ab.1 ∧ ab.1 ≤ ab.2 ∧ ab.2 < r₀ + 1 ∧
      ∀ x ∈ Set.Icc r₀ (r₀ + 1), (x : AddCircle (1 : ℝ)) ∈ B u.1 ↔ x ∈ Set.Icc ab.1 ab.2 := by
    intro ⟨u, hu⟩; obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp hu
    obtain ⟨α₀, β₀, h1, h2, h3, h4⟩ :=
      liftedArc_preimage_Icc_of_notMem (hab u).1 (hO₀_disj u hu_mem hu_ne _ hq₀_O)
    exact ⟨(α₀, β₀), h1, h2, h3, h4⟩
  choose ab hab_spec using hu_int
  let α₀ : C' → ℝ := fun u ↦ (ab u).1; let β₀ : C' → ℝ := fun u ↦ (ab u).2
  have hpriv_pt : ∀ u : C', ∃ xu : ℝ, b₀ < xu ∧ xu < c₀ ∧ xu ∈ Set.Icc (α₀ u) (β₀ u) ∧
      ∀ w : C', w ≠ u → xu ∉ Set.Icc (α₀ w) (β₀ w) := fun u ↦ by
    obtain ⟨hu_ne, hu_mem⟩ := Finset.mem_erase.mp u.2
    obtain ⟨Ou, _, ⟨pu, hpu_Ou⟩, hOu_sub, hOu_disj⟩ := hpriv u.1 hu_mem
    let e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) r₀
    have hpu_tgt : pu ∈ e.target := fun heq ↦
      hOu_disj v₀ hv₀ hu_ne.symm pu hpu_Ou (heq ▸ hO₀_sub hq₀_O)
    let xu := e.symm pu
    have hxu_Icc : xu ∈ Set.Icc r₀ (r₀ + 1) := Set.Ioo_subset_Icc_self (e.map_target hpu_tgt)
    have hxu_coe : (xu : AddCircle (1 : ℝ)) = pu := e.right_inv hpu_tgt
    have hxu_not_v₀ : xu ∉ Set.Icc r₀ b₀ ∪ Set.Icc c₀ (r₀ + 1) := fun hmem ↦
      hOu_disj v₀ hv₀ hu_ne.symm pu hpu_Ou (hxu_coe ▸ (hv₀_iff xu hxu_Icc).mpr hmem)
    refine ⟨xu, by by_contra! h; exact hxu_not_v₀ (Or.inl ⟨hxu_Icc.1, h⟩),
      by by_contra! h; exact hxu_not_v₀ (Or.inr ⟨h, hxu_Icc.2⟩),
      ((hab_spec u).2.2.2 xu hxu_Icc).mp (hxu_coe ▸ hOu_sub hpu_Ou), fun w hwu hmem ↦
      hOu_disj w.1 (Finset.mem_erase.mp w.2).2 (Subtype.coe_ne_coe.mpr hwu) pu hpu_Ou
        (hxu_coe ▸ ((hab_spec w).2.2.2 xu hxu_Icc).mpr hmem)⟩
  choose xp hxp using hpriv_pt
  have hα_inj : Function.Injective α₀ := fun u w heq ↦ by
    by_contra hne; rcases le_total (β₀ u) (β₀ w) with hβ | hβ
    · exact (hxp u).2.2.2 w (Ne.symm hne) ⟨heq ▸ (hxp u).2.2.1.1, (hxp u).2.2.1.2.trans hβ⟩
    · exact (hxp w).2.2.2 u hne ⟨heq.symm ▸ (hxp w).2.2.1.1, (hxp w).2.2.1.2.trans hβ⟩
  let Aset : Finset ℝ := Finset.univ.image α₀; have hAset_card : Aset.card = k - 1 := by
    rw [Finset.card_image_of_injective _ hα_inj, Finset.card_univ, Fintype.card_coe, hC'_card]
  let ordIso : Fin (k - 1) ≃o Aset := Aset.orderIsoOfFin hAset_card
  choose u₀ hu₀ using fun t : Fin (k - 1) ↦ Finset.mem_image.mp (ordIso t).2
  have hu₀_inj : Function.Injective u₀ := fun t₁ t₂ heq ↦
    ordIso.injective (Subtype.ext ((hu₀ t₁).2.symm.trans ((congrArg α₀ heq).trans (hu₀ t₂).2)))
  have hu₀_bij : Function.Bijective u₀ := (Fintype.bijective_iff_injective_and_card u₀).mpr
    ⟨hu₀_inj, by rw [Fintype.card_fin, Fintype.card_coe, hC'_card]⟩
  have hα_mono : StrictMono (α₀ ∘ u₀) := fun t₁ t₂ hlt ↦ by
    simp only [Function.comp_apply, (hu₀ _).2]; exact ordIso.strictMono hlt
  have hβ_mono : StrictMono (β₀ ∘ u₀) := fun t₁ t₂ hlt ↦ by
    have hltα := hα_mono hlt; dsimp at hltα ⊢; by_contra! hge
    exact (hxp (u₀ t₂)).2.2.2 (u₀ t₁) (hu₀_inj.ne hlt.ne)
      ⟨by linarith [(hxp (u₀ t₂)).2.2.1.1], (hxp (u₀ t₂)).2.2.1.2.trans hge⟩
  have hx_mono : StrictMono (xp ∘ u₀) := fun t₁ t₂ hlt ↦ by
    have hltα := hα_mono hlt; dsimp at hltα ⊢; by_contra! hge
    exact (hxp (u₀ t₂)).2.2.2 (u₀ t₁) (hu₀_inj.ne hlt.ne)
      ⟨by linarith [(hxp (u₀ t₂)).2.2.1.1], hge.trans (hxp (u₀ t₁)).2.2.1.2⟩
  let eqv : C' ≃ {v // v ∈ C₀ ∧ v ≠ v₀} :=
    ⟨fun u ↦ ⟨u.1, (Finset.mem_erase.mp u.2).2, (Finset.mem_erase.mp u.2).1⟩,
      fun u ↦ ⟨u.1, Finset.mem_erase.mpr ⟨u.2.2, u.2.1⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact ⟨v₀, hv₀, r₀, b₀, c₀, eqv ∘ u₀, α₀ ∘ u₀, β₀ ∘ u₀, xp ∘ u₀, hr₀_b₀, hb₀_c₀, hc₀_r₀1,
    hO₀_sub hq₀_O, eqv.bijective.comp hu₀_bij, hα_mono, hβ_mono, hx_mono,
    fun t ↦ ⟨(hab_spec (u₀ t)).1, (hab_spec (u₀ t)).2.1, (hab_spec (u₀ t)).2.2.1⟩,
    fun t ↦ ⟨(hxp (u₀ t)).1, (hxp (u₀ t)).2.1, (hxp (u₀ t)).2.2.1,
      fun s hst ↦ (hxp (u₀ t)).2.2.2 (u₀ s) (hu₀_inj.ne hst)⟩,
    hv₀_iff, fun t x hx ↦ (hab_spec (u₀ t)).2.2.2 x hx⟩
private lemma induce_iso_cycleGraph_and_diam_le_of_min_cover [Finite V] {a b : V → ℝ}
    (hab : ∀ v, a v ≤ b v ∧ b v ≤ a v + 1) {C₀ : Finset V} {k : ℕ} (hk : 3 ≤ k)
    (hcard : C₀.card = k) (hcover : (⋃ v ∈ C₀, liftedArc (a v) (b v)) = Set.univ)
    (hmin : ∀ D : Finset V, (⋃ v ∈ D, liftedArc (a v) (b v)) = Set.univ → k ≤ D.card)
    (hconn : (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).Connected)
    (hdiam2 : 2 ≤ (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).diam) :
    Nonempty (cycleGraph k ≃g
      (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).induce (C₀ : Set V)) ∧
      (cycleGraph k).diam ≤ (setFamilyGraph (fun v ↦ liftedArc (a v) (b v))).diam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set B : V → Set (AddCircle (1 : ℝ)) := fun v ↦ liftedArc (a v) (b v)
  set G : SimpleGraph V := setFamilyGraph B
  obtain ⟨v₀, hv₀, r₀, b₀, c₀, uFin, α, β, xp, hr₀_b₀, hb₀_c₀, hc₀_r₀1, hr₀_Bv₀, huFin_bij,
    hα_mono, hβ_mono, hx_mono, hab_t, hxp, hv₀_iff, hu_iff⟩ :=
    exists_cut_circle_intervals_of_min_cover hab hk hcard hcover hmin
  let cycMap : Fin k → {v // v ∈ (C₀ : Set V)} := fun i ↦
    if i.val = 0 then ⟨v₀, hv₀⟩ else ⟨(uFin ⟨i.val - 1, by omega⟩).1, (uFin _).2.1⟩
  have hcyc_inj : Function.Injective cycMap := fun i j hij ↦ by
    have hval := congrArg Subtype.val hij; by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
    · exact Fin.ext (hi.trans hj.symm)
    · simp only [cycMap, hi, hj, ↓reduceIte] at hval; exact ((uFin _).2.2 hval.symm).elim
    · simp only [cycMap, hi, hj, ↓reduceIte] at hval; exact ((uFin _).2.2 hval).elim
    · simp only [cycMap, hi, hj, ↓reduceIte] at hval
      have := congrArg Fin.val (huFin_bij.1 (Subtype.ext hval))
      dsimp at this; exact Fin.ext (by omega)
  have hcyc_bij : Function.Bijective cycMap :=
    (Fintype.bijective_iff_injective_and_card cycMap).mpr ⟨hcyc_inj, by simp [hcard]⟩
  have hcov_Ioo : ∀ x, b₀ < x → x < c₀ → ∃ t : Fin (k - 1), x ∈ Set.Icc (α t) (β t) :=
    fun x hbx hxc ↦ by
      have hx : x ∈ Set.Icc r₀ (r₀ + 1) := ⟨by linarith, by linarith⟩
      obtain ⟨v, hvC, hxv⟩ := Set.mem_iUnion₂.mp (hcover ▸ Set.mem_univ (x : AddCircle (1 : ℝ)))
      by_cases hvv₀ : v = v₀
      · rcases (hv₀_iff x hx).mp (hvv₀ ▸ hxv) with h | h <;> linarith [h.1, h.2]
      · obtain ⟨t, ht⟩ := huFin_bij.2 ⟨v, hvC, hvv₀⟩
        exact ⟨t, (hu_iff t x hx).mp (by simpa [ht] using hxv)⟩
  let t0 : Fin (k - 1) := ⟨0, by omega⟩; let tl : Fin (k - 1) := ⟨k - 2, by omega⟩
  have hα0_le : α t0 ≤ b₀ := by
    by_contra! hgt
    obtain ⟨t, ht⟩ := hcov_Ioo ((b₀ + min (α t0) c₀) / 2) (by linarith [lt_min hgt hb₀_c₀])
      (by linarith [min_le_right (α t0) c₀, hb₀_c₀])
    linarith [ht.1, min_le_left (α t0) c₀,
      hα_mono.monotone (show t0 ≤ t from Fin.le_def.mpr (Nat.zero_le _))]
  have hc₀_le_βl : c₀ ≤ β tl := by
    by_contra! hlt
    obtain ⟨t, ht⟩ := hcov_Ioo ((max b₀ (β tl) + c₀) / 2) (by linarith [le_max_left b₀ (β tl)])
      (by linarith [max_lt hb₀_c₀ hlt])
    linarith [ht.2, le_max_right b₀ (β tl),
      hβ_mono.monotone (show t ≤ tl from Fin.le_def.mpr (by dsimp [tl]; omega))]
  have hconsec : ∀ t₁ t₂ : Fin (k - 1), t₂.val = t₁.val + 1 → α t₂ ≤ β t₁ := fun t₁ t₂ h12 ↦ by
    by_contra! hgap
    obtain ⟨t, ht⟩ := hcov_Ioo ((β t₁ + α t₂) / 2)
      (by linarith [(hxp t₁).1, (hxp t₁).2.2.1.2]) (by linarith [(hxp t₂).2.2.1.1, (hxp t₂).2.1])
    rcases le_or_gt t.val t₁.val with hle | hgt
    · linarith [ht.2, hβ_mono.monotone (show t ≤ t₁ from Fin.le_def.mpr hle)]
    · linarith [ht.1, hα_mono.monotone (show t₂ ≤ t from Fin.le_def.mpr (by omega))]
  have hadj_0 : ∀ t : Fin (k - 1), G.Adj v₀ (uFin t).1 ↔ t.val = 0 ∨ t.val = k - 2 := fun t ↦ by
    refine ⟨?_, fun h ↦ h.elim (fun ht0 ↦ ?_) fun htl ↦ ?_⟩
    · rintro ⟨-, q, hqv₀, hqut⟩
      have hq_mem : q ∈ liftedArc r₀ (r₀ + 1) := by rw [liftedArc_add_one]; trivial
      obtain ⟨x, hxIcc, rfl⟩ := hq_mem; have hx_ut := (hu_iff t x hxIcc).mp hqut
      rcases (hv₀_iff x hxIcc).mp hqv₀ with hxl | hxr
      · left; by_contra ht0; have hp : t0 < t := Fin.lt_def.mpr (by dsimp [t0]; omega)
        exact (hxp t0).2.2.2 t hp.ne' ⟨by linarith [hx_ut.1, hxl.2, (hxp t0).1],
          (hx_mono hp).le.trans (hxp t).2.2.1.2⟩
      · right; by_contra htl; have hp : t < tl := Fin.lt_def.mpr (by dsimp [tl]; omega)
        exact (hxp tl).2.2.2 t hp.ne ⟨(hxp t).2.2.1.1.trans (hx_mono hp).le,
          by linarith [(hxp tl).2.1, hxr.1, hx_ut.2]⟩
    · rw [show t = t0 from Fin.ext ht0]
      exact ⟨(uFin t0).2.2.symm, (b₀ : AddCircle (1 : ℝ)),
        (hv₀_iff b₀ ⟨hr₀_b₀.le, by linarith⟩).mpr (Or.inl ⟨hr₀_b₀.le, le_rfl⟩),
        (hu_iff t0 b₀ ⟨hr₀_b₀.le, by linarith⟩).mpr ⟨hα0_le, (hxp t0).1.le.trans (hxp t0).2.2.1.2⟩⟩
    · rw [show t = tl from Fin.ext htl]
      exact ⟨(uFin tl).2.2.symm, (c₀ : AddCircle (1 : ℝ)),
        (hv₀_iff c₀ ⟨by linarith, hc₀_r₀1.le⟩).mpr (Or.inr ⟨le_rfl, hc₀_r₀1.le⟩),
        (hu_iff tl c₀ ⟨by linarith, hc₀_r₀1.le⟩).mpr
          ⟨(hxp tl).2.2.1.1.trans (hxp tl).2.1.le, hc₀_le_βl⟩⟩
  have hadj_ts : ∀ t₁ t₂ : Fin (k - 1), t₁.val < t₂.val →
      (G.Adj (uFin t₁).1 (uFin t₂).1 ↔ t₂.val = t₁.val + 1) := fun t₁ t₂ hlt ↦ by
    refine ⟨?_, fun h12 ↦ ?_⟩
    · rintro ⟨-, q, hq1, hq2⟩
      have hq_mem : q ∈ liftedArc r₀ (r₀ + 1) := by rw [liftedArc_add_one]; trivial
      obtain ⟨x, hxIcc, rfl⟩ := hq_mem
      have hx1 := (hu_iff t₁ x hxIcc).mp hq1; have hx2 := (hu_iff t₂ x hxIcc).mp hq2
      by_contra hskip; let tm : Fin (k - 1) := ⟨t₁.val + 1, by omega⟩
      have h1 : t₁ < tm := Fin.lt_def.mpr (by dsimp [tm]; omega)
      have h2 : tm < t₂ := Fin.lt_def.mpr (by dsimp [tm]; omega)
      rcases le_or_gt (xp tm) (β t₁) with hle | hgt
      · exact (hxp tm).2.2.2 t₁ h1.ne ⟨(hα_mono h1).le.trans (hxp tm).2.2.1.1, hle⟩
      · exact (hxp tm).2.2.2 t₂ h2.ne' ⟨by linarith [hx2.1, hx1.2],
          (hxp tm).2.2.1.2.trans (hβ_mono h2).le⟩
    · have hβIcc : β t₁ ∈ Set.Icc r₀ (r₀ + 1) := ⟨(hab_t t₁).1.le.trans (hab_t t₁).2.1,
        (hab_t t₁).2.2.le⟩
      exact ⟨Subtype.coe_ne_coe.mpr (huFin_bij.1.ne (Fin.ne_of_lt hlt)), (β t₁ : AddCircle (1 : ℝ)),
        (hu_iff t₁ _ hβIcc).mpr ⟨(hab_t t₁).2.1, le_rfl⟩,
        (hu_iff t₂ _ hβIcc).mpr ⟨hconsec t₁ t₂ h12, (hβ_mono (Fin.lt_def.mpr hlt)).le⟩⟩
  have : NeZero k := ⟨by omega⟩; let iso : cycleGraph k ≃g G.induce (C₀ : Set V) :=
    { toEquiv := Equiv.ofBijective cycMap hcyc_bij
      map_rel_iff' := fun {i j} ↦ by
        rw [comap_adj, Function.Embedding.coe_subtype, Equiv.ofBijective_apply,
          Equiv.ofBijective_apply, cycleGraph_adj']
        have hstep : ∀ a' b' : Fin k, a'.val < b'.val →
            (G.Adj (cycMap a').1 (cycMap b').1 ↔ b'.val = a'.val + 1 ∨
              (a'.val = 0 ∧ b'.val = k - 1)) := fun a' b' hab_lt ↦ by
          have ha_lt := a'.isLt; have hb_lt := b'.isLt; by_cases ha0 : a'.val = 0
          · have hb0 : b'.val ≠ 0 := by omega
            simp only [cycMap, ha0, hb0, ↓reduceIte]; rw [hadj_0]
            change (b'.val - 1 = 0 ∨ b'.val - 1 = k - 2) ↔ _
            exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr ⟨trivial, by omega⟩),
              fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) (fun ⟨_, _⟩ ↦ Or.inr (by omega))⟩
          · have hb0 : b'.val ≠ 0 := by omega
            simp only [cycMap, ha0, hb0, ↓reduceIte]
            rw [hadj_ts ⟨a'.val - 1, by omega⟩ ⟨b'.val - 1, by omega⟩ (by dsimp; omega)]
            change b'.val - 1 = (a'.val - 1) + 1 ↔ _
            exact ⟨fun _ ↦ Or.inl (by omega),
              fun h ↦ h.elim (fun _ ↦ by omega) fun ⟨h0, _⟩ ↦ h0.elim⟩
        rcases eq_or_ne i j with rfl | hne
        · simp
        have hi_lt := i.isLt; have hj_lt := j.isLt
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · rw [hstep i j hlt, Fin.sub_val_of_le (Fin.le_def.mpr hlt.le),
            Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hlt)]
          exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inr (by omega)) (fun _ ↦ Or.inl (by omega)),
            fun h ↦ h.elim (fun _ ↦ Or.inr ⟨by omega, by omega⟩) (fun _ ↦ Or.inl (by omega))⟩
        · rw [adj_comm, hstep j i hgt, Fin.sub_val_of_le (Fin.le_def.mpr hgt.le),
            Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hgt)]
          exact ⟨fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr (by omega)),
            fun h ↦ h.elim (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr ⟨by omega, by omega⟩)⟩ }
  refine ⟨⟨iso⟩, (diam_cycleGraph_le_div_two hk).trans ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk4
  · exact (show 3 / 2 = 1 by rfl).trans_le (by omega)
  have : Nonempty V := ⟨v₀⟩; let tj : Fin (k - 1) := ⟨k / 2 - 1, by omega⟩
  suffices hdist_ge : k / 2 ≤ G.dist v₀ (uFin tj).1 from
    hdist_ge.trans (G.dist_le_diam (connected_iff_ediam_ne_top.mp hconn))
  by_contra! hd_lt; set d := G.dist v₀ (uFin tj).1
  have hnot_adj_0j : ¬ G.Adj v₀ (uFin tj).1 := by rw [hadj_0]; dsimp [tj]; omega
  have hb₀_lt_αj : b₀ < α tj := by
    by_contra! hle
    exact hnot_adj_0j ⟨(uFin tj).2.2.symm, (b₀ : AddCircle (1 : ℝ)),
      (hv₀_iff b₀ ⟨hr₀_b₀.le, by linarith⟩).mpr (Or.inl ⟨hr₀_b₀.le, le_rfl⟩),
      (hu_iff tj b₀ ⟨hr₀_b₀.le, by linarith⟩).mpr ⟨hle, (hxp tj).1.le.trans (hxp tj).2.2.1.2⟩⟩
  have hβj_lt_c₀ : β tj < c₀ := by
    by_contra! hge
    exact hnot_adj_0j ⟨(uFin tj).2.2.symm, (c₀ : AddCircle (1 : ℝ)),
      (hv₀_iff c₀ ⟨by linarith, hc₀_r₀1.le⟩).mpr (Or.inr ⟨le_rfl, hc₀_r₀1.le⟩),
      (hu_iff tj c₀ ⟨by linarith, hc₀_r₀1.le⟩).mpr ⟨(hxp tj).2.2.1.1.trans (hxp tj).2.1.le, hge⟩⟩
  obtain ⟨P, hP_len⟩ := (hconn v₀ (uFin tj).1).exists_walk_length_eq_dist
  let Pset : Finset V := P.support.toFinset; have hP_card : Pset.card ≤ d + 1 :=
    (List.toFinset_card_le _).trans_eq (P.length_support.trans (by rw [hP_len]))
  have hv₀_P : v₀ ∈ Pset := List.mem_toFinset.mpr P.start_mem_support
  have hcj_P : (uFin tj).1 ∈ Pset := List.mem_toFinset.mpr P.end_mem_support
  let UP : Set (AddCircle (1 : ℝ)) := ⋃ w ∈ Pset, B w
  have hUP_conn : IsConnected UP := (show UP = ⋃ w ∈ P.support, B w by ext; simp [UP, Pset]) ▸
    isConnected_biUnion_support_of_walk (fun v ↦ isConnected_liftedArc (hab v).1) P
  have hUP_side : (∀ x ∈ Set.Ioo b₀ (α tj), (x : AddCircle (1 : ℝ)) ∈ UP) ∨
      (∀ x ∈ Set.Ioo (β tj) c₀, (x : AddCircle (1 : ℝ)) ∈ UP) := by
    by_contra! hneither; obtain ⟨⟨s₁, hs₁, hs₁_not⟩, ⟨s₂, hs₂, hs₂_not⟩⟩ := hneither
    let e₁ := AddCircle.openPartialHomeomorphCoe (1 : ℝ) s₁
    have hUP_tgt : UP ⊆ e₁.target := fun z hz heq ↦ hs₁_not (heq ▸ hz)
    have hUP_ord : (e₁.symm '' UP).OrdConnected :=
      (hUP_conn.image e₁.symm (e₁.continuousOn_invFun.mono hUP_tgt)).isPreconnected.ordConnected
    have hαβ : α tj ≤ β tj := (hab_t tj).2.1; have hα_src : α tj ∈ Set.Ioo s₁ (s₁ + 1) :=
      ⟨hs₁.2, by linarith [hs₂.1, hs₂.2, hc₀_r₀1, hr₀_b₀, hs₁.1]⟩
    have hr_src : r₀ + 1 ∈ Set.Ioo s₁ (s₁ + 1) :=
      ⟨by linarith [hs₁.2, hαβ, hs₂.1, hs₂.2, hc₀_r₀1], by linarith [hr₀_b₀, hs₁.1]⟩
    have hα_UP : (α tj : AddCircle (1 : ℝ)) ∈ UP := Set.mem_iUnion₂.mpr ⟨(uFin tj).1, hcj_P,
      (hu_iff tj (α tj) ⟨by linarith, by linarith⟩).mpr ⟨le_rfl, hαβ⟩⟩
    have hr_UP : ((r₀ + 1 : ℝ) : AddCircle (1 : ℝ)) ∈ UP := Set.mem_iUnion₂.mpr ⟨v₀, hv₀_P, by
      rwa [AddCircle.coe_add_period]⟩
    obtain ⟨z, hzUP, hzs₂⟩ := hUP_ord.out ⟨_, hα_UP, e₁.left_inv hα_src⟩
      ⟨_, hr_UP, e₁.left_inv hr_src⟩ ⟨hαβ.trans hs₂.1.le, hs₂.2.le.trans hc₀_r₀1.le⟩
    have hzeq : (s₂ : AddCircle (1 : ℝ)) = z := by rw [← hzs₂]; exact e₁.right_inv (hUP_tgt hzUP)
    exact hs₂_not (hzeq ▸ hzUP)
  let Rset : Finset V := (Finset.Ico 0 tj.val).attach.image fun t ↦
    (uFin ⟨t.1, by have := (Finset.mem_Ico.mp t.2).2; omega⟩).1
  let Lset : Finset V := (Finset.Ico (tj.val + 1) (k - 1)).attach.image fun t ↦
    (uFin ⟨t.1, (Finset.mem_Ico.mp t.2).2⟩).1
  have hR_card : Rset.card ≤ k / 2 - 1 := Finset.card_image_le.trans_eq (by simp [tj])
  have hL_card : Lset.card ≤ k - 1 - k / 2 := Finset.card_image_le.trans_eq (by simp [tj]; omega)
  have hBase : ∀ x ∈ Set.Icc r₀ (r₀ + 1), x ∉ Set.Ioo b₀ (α tj) → x ∉ Set.Ioo (β tj) c₀ →
      (x : AddCircle (1 : ℝ)) ∈ UP := fun x hxIcc hn1 hn2 ↦ by
    by_cases hx1 : x ≤ b₀
    · exact Set.mem_iUnion₂.mpr ⟨v₀, hv₀_P, (hv₀_iff x hxIcc).mpr (Or.inl ⟨hxIcc.1, hx1⟩)⟩
    by_cases hx3 : x ≤ β tj
    · have : α tj ≤ x := by by_contra! h; exact hn1 ⟨by linarith, h⟩
      exact Set.mem_iUnion₂.mpr ⟨(uFin tj).1, hcj_P, (hu_iff tj x hxIcc).mpr ⟨this, hx3⟩⟩
    have : c₀ ≤ x := by by_contra! h; exact hn2 ⟨by linarith, h⟩
    exact Set.mem_iUnion₂.mpr ⟨v₀, hv₀_P, (hv₀_iff x hxIcc).mpr (Or.inr ⟨this, hxIcc.2⟩)⟩
  have hS₁_R : ∀ x ∈ Set.Ioo b₀ (α tj), ∃ w ∈ Rset, (x : AddCircle (1 : ℝ)) ∈ B w :=
    fun x hx ↦ by
      obtain ⟨t, ht⟩ := hcov_Ioo x hx.1 (hx.2.trans ((hab_t tj).2.1.trans_lt hβj_lt_c₀))
      have ht_lt : t.val < tj.val := by
        by_contra! hge
        linarith [ht.1, hx.2, hα_mono.monotone (show tj ≤ t from Fin.le_def.mpr hge)]
      have ht_mem : t.val ∈ Finset.Ico 0 tj.val := Finset.mem_Ico.mpr ⟨Nat.zero_le _, ht_lt⟩
      exact ⟨(uFin t).1, Finset.mem_image.mpr ⟨⟨t.val, ht_mem⟩, Finset.mem_attach _ _, rfl⟩,
        (hu_iff t x ⟨by linarith [hx.1], by linarith [hx.2, (hab_t tj).2.1]⟩).mpr ht⟩
  have hS₂_L : ∀ x ∈ Set.Ioo (β tj) c₀, ∃ w ∈ Lset, (x : AddCircle (1 : ℝ)) ∈ B w :=
    fun x hx ↦ by
      obtain ⟨t, ht⟩ := hcov_Ioo x ((hb₀_lt_αj.trans_le (hab_t tj).2.1).trans hx.1) hx.2
      have ht_gt : tj.val < t.val := by
        by_contra! hle
        linarith [ht.2, hx.1, hβ_mono.monotone (show t ≤ tj from Fin.le_def.mpr hle)]
      have ht_mem : t.val ∈ Finset.Ico (tj.val + 1) (k - 1) := Finset.mem_Ico.mpr ⟨by omega, t.isLt⟩
      exact ⟨(uFin t).1, Finset.mem_image.mpr ⟨⟨t.val, ht_mem⟩, Finset.mem_attach _ _, rfl⟩,
        (hu_iff t x ⟨by linarith [hx.1, (hab_t tj).2.1], by linarith [hx.2]⟩).mpr ht⟩
  have hcov_mk : ∀ (E : Finset V), (∀ x ∈ Set.Ioo b₀ (α tj), ∃ w ∈ Pset ∪ E, ↑x ∈ B w) →
      (∀ x ∈ Set.Ioo (β tj) c₀, ∃ w ∈ Pset ∪ E, ↑x ∈ B w) → (⋃ w ∈ Pset ∪ E, B w) = Set.univ :=
    fun E h1E h2E ↦ Set.Subset.antisymm (Set.subset_univ _) <| by
      rw [← liftedArc_add_one r₀]; rintro _ ⟨x, hxIcc, rfl⟩
      by_cases h1 : x ∈ Set.Ioo b₀ (α tj)
      · obtain ⟨w, hw, hxw⟩ := h1E x h1; exact Set.mem_iUnion₂.mpr ⟨w, hw, hxw⟩
      by_cases h2 : x ∈ Set.Ioo (β tj) c₀
      · obtain ⟨w, hw, hxw⟩ := h2E x h2; exact Set.mem_iUnion₂.mpr ⟨w, hw, hxw⟩
      obtain ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hBase x hxIcc h1 h2)
      exact Set.mem_iUnion₂.mpr ⟨w, Finset.mem_union_left _ hw, hxw⟩
  rcases hUP_side with hcov1 | hcov2
  · have hD := hmin (Pset ∪ Lset) <| hcov_mk Lset
      (fun x hx ↦ let ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hcov1 x hx)
        ⟨w, Finset.mem_union_left _ hw, hxw⟩)
      (fun x hx ↦ let ⟨w, hw, hxw⟩ := hS₂_L x hx; ⟨w, Finset.mem_union_right _ hw, hxw⟩)
    have := (Finset.card_union_le Pset Lset).trans (Nat.add_le_add hP_card hL_card); omega
  · have hD := hmin (Pset ∪ Rset) <| hcov_mk Rset
      (fun x hx ↦ let ⟨w, hw, hxw⟩ := hS₁_R x hx; ⟨w, Finset.mem_union_right _ hw, hxw⟩)
      (fun x hx ↦ let ⟨w, hw, hxw⟩ := Set.mem_iUnion₂.mp (hcov2 x hx)
        ⟨w, Finset.mem_union_left _ hw, hxw⟩)
    have := (Finset.card_union_le Pset Rset).trans (Nat.add_le_add hP_card hR_card); omega
/-- Every finite circular-arc graph `G` that is not an interval graph possesses a dominating vertex
finset `C` of cardinality `k ≥ 3` whose induced subgraph `G.induce (C : Set V)` is isomorphic to
`cycleGraph k` and satisfies `(cycleGraph k).diam ≤ G.diam`. -/
theorem IsCircularArcGraph.exists_dominating_induce_iso_cycleGraph_diam_le [Finite V]
    {G : SimpleGraph V} (hCA : G.IsCircularArcGraph) (hnotI : ¬ IsIntervalGraph G) :
    ∃ (k : ℕ), 3 ≤ k ∧ ∃ (C : Finset V),
      Nonempty (cycleGraph k ≃g G.induce (C : Set V)) ∧
      G.IsDominatingSet (C : Set V) ∧ (cycleGraph k).diam ≤ G.diam := by
  classical
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨a, b, hab, rfl⟩ := isCircularArcGraph_iff_exists_liftedArc.mp hCA
  set B : V → Set (AddCircle (1 : ℝ)) := fun v ↦ liftedArc (a v) (b v)
  obtain ⟨hcover_all, hconn, hdiam2, hdom_of_cov⟩ :=
    fullCover_and_connected_of_not_isIntervalGraph hab hnotI
  let covSet : Set ℕ := {k : ℕ | ∃ D : Finset V, D.card = k ∧ (⋃ v ∈ D, B v) = Set.univ}
  have hcov_ne : covSet.Nonempty :=
    ⟨_, Finset.univ, Finset.card_univ, by simpa using hcover_all⟩
  let kmin := sInf covSet; obtain ⟨C₀, hC₀_card, hC₀_cov⟩ := Nat.sInf_mem hcov_ne
  have hC₀_min : ∀ D : Finset V, (⋃ v ∈ D, B v) = Set.univ → kmin ≤ D.card :=
    fun D hD ↦ Nat.sInf_le ⟨D, rfl, hD⟩
  have hkmin_pos : 1 ≤ kmin := by
    by_contra! hk0; have h0 := hC₀_cov ▸ Set.mem_univ ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [show C₀ = ∅ from Finset.card_eq_zero.mp (by omega)] at h0; simp at h0
  rcases lt_trichotomy kmin 2 with hk1 | hk2 | hk3
  · obtain ⟨c₁, rfl⟩ := Finset.card_eq_one.mp (show C₀.card = 1 by omega)
    have hBc₁_univ : B c₁ = Set.univ := by simpa using hC₀_cov
    have hc₁_univ : ∀ u, u ≠ c₁ → (setFamilyGraph B).Adj c₁ u := fun u hu ↦
      let ⟨x, hxu⟩ := liftedArc_nonempty (hab u).1
      ⟨hu.symm, x, hBc₁_univ ▸ Set.mem_univ x, hxu⟩
    have hex_edge : ∃ u v, u ≠ c₁ ∧ v ≠ c₁ ∧ (setFamilyGraph B).Adj u v := by
      by_contra! hno; apply hnotI; have heq : setFamilyGraph B = starGraph c₁ := by
        ext u v; rw [starGraph_adj]
        refine ⟨fun hadj ↦ ⟨(setFamilyGraph B).ne_of_adj hadj, ?_⟩, fun ⟨hne, hor⟩ ↦
          hor.elim (fun h ↦ h ▸ hc₁_univ v (h ▸ hne).symm) fun h ↦ h ▸ (hc₁_univ u (h ▸ hne)).symm⟩
        by_contra! hneither; exact hno u v hneither.1 hneither.2 hadj
      exact heq ▸ isIntervalGraph_starGraph c₁
    obtain ⟨u, v, huc₁, hvc₁, huv⟩ := hex_edge
    refine ⟨3, le_rfl, {c₁, u, v}, ⟨isoCycleGraphThreeOfTriangle (hc₁_univ u huc₁) huv
      (hc₁_univ v hvc₁)⟩, (hdom_of_cov {c₁} hC₀_cov).mono (by intro z hz; simp at hz ⊢; tauto), ?_⟩
    rw [cycleGraph_three_eq_top, diam_top]; change 2 ≤ (setFamilyGraph B).diam at hdiam2; omega
  · obtain ⟨c₁, c₂, hc₁₂_ne, rfl⟩ := Finset.card_eq_two.mp (hC₀_card.trans hk2)
    have hcov12 : B c₁ ∪ B c₂ = Set.univ := by rw [← hC₀_cov]; ext x; simp
    have hB_props : ∀ v, (B v).Nonempty ∧ IsConnected (B v) :=
      fun v ↦ ⟨liftedArc_nonempty (hab v).1, isConnected_liftedArc (hab v).1⟩
    have hex_tri : ∃ w, w ≠ c₁ ∧ w ≠ c₂ ∧ ((setFamilyGraph B).Adj w c₁ ∧
        (setFamilyGraph B).Adj w c₂) := by
      by_contra hno_tri
      exact hnotI (isIntervalGraph_of_two_arc_cover_no_common_neighbor hB_props
        (fun v ↦ isClosed_liftedArc (a v) (b v)) hc₁₂_ne hcov12
        fun w hw1 hw2 h ↦ hno_tri ⟨w, hw1, hw2, h⟩)
    obtain ⟨w, _, _, hadj_wc₁, hadj_wc₂⟩ := hex_tri
    have hadj₁₂ : (setFamilyGraph B).Adj c₁ c₂ := ⟨hc₁₂_ne, inter_nonempty_of_closed_union_eq_univ
      (isClosed_liftedArc _ _) (isClosed_liftedArc _ _) (hB_props c₁).1 (hB_props c₂).1 hcov12⟩
    refine ⟨3, le_rfl, {c₁, c₂, w}, ⟨isoCycleGraphThreeOfTriangle hadj₁₂ hadj_wc₂.symm
      hadj_wc₁.symm⟩, (hdom_of_cov {c₁, c₂} hC₀_cov).mono (by intro z hz; simp at hz ⊢; tauto), ?_⟩
    rw [cycleGraph_three_eq_top, diam_top]; change 2 ≤ (setFamilyGraph B).diam at hdiam2; omega
  · obtain ⟨hiso, hdiam_le⟩ := induce_iso_cycleGraph_and_diam_le_of_min_cover hab hk3 hC₀_card
      hC₀_cov hC₀_min hconn hdiam2
    exact ⟨kmin, hk3, C₀, hiso, hdom_of_cov C₀ hC₀_cov, hdiam_le⟩
/-- Every finite circular-arc graph `G` that is not an interval graph admits a dominating `k`-cycle
(`3 ≤ k`) of diameter at most `G.diam`, given as an injective graph homomorphism
`f : cycleGraph k →g G` spanning a dominating finset `C : Finset V`. -/
theorem IsCircularArcGraph.exists_dominating_cycle_diam_le [Finite V] {G : SimpleGraph V}
    (hCA : G.IsCircularArcGraph) (hnotI : ¬ IsIntervalGraph G) :
    ∃ (k : ℕ), 3 ≤ k ∧ ∃ (C : Finset V) (f : cycleGraph k →g G),
      Function.Injective f ∧ (∀ v, v ∈ C ↔ ∃ i, f i = v) ∧
      G.IsDominatingSet (C : Set V) ∧ (cycleGraph k).diam ≤ G.diam := by
  obtain ⟨k, hk, C, ⟨e⟩, hdom, hdiam⟩ :=
    IsCircularArcGraph.exists_dominating_induce_iso_cycleGraph_diam_le hCA hnotI
  let emb := SimpleGraph.Embedding.induce (G := G) (C : Set V); let f := emb.toHom.comp e.toHom
  refine ⟨k, hk, C, f, emb.injective.comp e.injective, fun v ↦ ?_, hdom, hdiam⟩
  exact ⟨fun hv ↦ ⟨e.symm ⟨v, hv⟩, by simp [f, emb]⟩, fun ⟨i, hfi⟩ ↦ hfi ▸ (e i).2⟩
end DominatingCycle
end PaperLib.Combinatorics.IntervalGraph
