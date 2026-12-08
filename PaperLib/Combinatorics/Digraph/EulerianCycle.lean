/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RootedForest

import PaperLib.Combinatorics.Digraph.AntiAut

/-!
# Eulerian Digraphs, Average Out-Degree, and Weighted/Long Cycle Conjectures

This module develops Eulerian directed graphs (`PaperLib.Digraph.IsEulerian` = strongly connected
and balanced), average out-degree (`PaperLib.Digraph.avgOutDegree`), directed cycle arc weights
(`PaperLib.Digraph.directedCycleArcWeight`), canonical open conjectures on long cycles and long
paths in loopless Eulerian digraphs (the Bollobás–Scott weighted cycle conjecture, the Eulerian
long cycle conjecture, and the Eulerian long path conjecture) in the `RiemannHypothesis` style,
unconditional reductions among these conjectures in Lean under standard Lean axioms, and
nontrivial base-case and separation witnesses on `Fin 2` and `Fin 3`.

On an empty or subsingleton vertex type (`Fintype.card V ≤ 1`), every digraph is strongly
connected and balanced (`⊥` on `Fin 1` is loopless and Eulerian with `avgOutDegree = 0`), while
`avgOutDegree` defaults to `0 / 0 = 0` on empty vertex types; nontrivial degree, arc-count, cycle,
and positive-average-outdegree guarantees assume `[Nontrivial V]`. In
`PaperLib.Digraph.EulerianLongCycleConjecture` and
`PaperLib.Digraph.BollobasScottWeightedCycleConjecture`, the cardinality lower bound `2 ≤ n` avoids
the cycle-free loopless `n = 1` case, whereas `PaperLib.Digraph.EulerianLongPathConjecture` holds
down to `1 ≤ n` via a zero-arc singleton path.

## Main definitions

- `PaperLib.Digraph.IsEulerian`: strong connectivity together with vertex degree balance.
- `PaperLib.Digraph.avgOutDegree`: average out-degree `(∑ v, D.outDegree v) / Fintype.card V` in
  `ℝ`.
- `PaperLib.Digraph.directedCycleArcWeight`: total arc weight around a cyclic vertex list.
- `PaperLib.Digraph.BollobasScottWeightedCycleConjecture`,
  `PaperLib.Digraph.EulerianLongCycleConjecture`,
  `PaperLib.Digraph.EulerianLongPathConjecture`: canonical open conjectures on long and heavy
  cycles/paths in loopless Eulerian digraphs.

## Main results

- `PaperLib.Digraph.IsEulerian.outCutArcCount_eq_inCutArcCount`,
  `PaperLib.Digraph.isEulerian_reverse_iff`, `PaperLib.Digraph.Iso.isEulerian_iff`,
  `PaperLib.Digraph.IsEulerian.exists_closed_isEulerianTrail`,
  `PaperLib.Digraph.IsEulerian.outDegree_pos_of_nontrivial`,
  `PaperLib.Digraph.IsEulerian.arcCount_pos_of_nontrivial`,
  `PaperLib.Digraph.IsEulerian.exists_isDirectedCycle_of_nontrivial`: cut balance, invariance,
  Eulerian trail existence, and nontriviality consequences.
- `PaperLib.Digraph.avgOutDegree_eq_arcCount_div`, `PaperLib.Digraph.card_mul_avgOutDegree`,
  `PaperLib.Digraph.avgOutDegree_mono`, `PaperLib.Digraph.Iso.avgOutDegree_eq`,
  `PaperLib.Digraph.one_le_avgOutDegree_of_isStronglyConnected`,
  `PaperLib.Digraph.avgOutDegree_pos_of_isEulerian`: arc-count identities, monotonicity,
  isomorphism invariance, and lower bounds.
- `PaperLib.Digraph.bollobasScottWeightedCycleConjecture_iff_fintype`,
  `PaperLib.Digraph.eulerianLongCycleConjecture_iff_fintype`,
  `PaperLib.Digraph.eulerianLongPathConjecture_iff_fintype`,
  `PaperLib.Digraph.bollobasScottWeightedCycleConjecture_imp_eulerianLongCycleConjecture`,
  `PaperLib.Digraph.eulerianLongCycleConjecture_imp_eulerianLongPathConjecture`: finite-type
  equivalences and unconditional reductions.
- `PaperLib.Digraph.isEulerian_cycleFinThree`, `PaperLib.Digraph.avgOutDegree_cycleFinThree`,
  `PaperLib.Digraph.isEulerian_loopless_top_fin_two`,
  `PaperLib.Digraph.not_isEulerian_orientedPath_three`,
  `PaperLib.Digraph.not_isEulerian_twoCycleWithTailFinThree`: `Fin 2` and `Fin 3` witnesses.

## References

* B. Bollobás and A. D. Scott, *A proof of a conjecture of Bondy concerning paths in weighted
  digraphs*, J. Combin. Theory Ser. B 66 (1996), no. 2, 283–292, doi:10.1006/jctb.1996.0021.
* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, 2nd ed., Springer,
  2009, Ch. 1 and Ch. 4, doi:10.1007/978-1-84800-998-1.
* R. Diestel, *Graph Theory*, 6th ed., Graduate Texts in Mathematics 173, Springer, 2025,
  Ch. 1 and Ch. 10, doi:10.1007/978-3-662-70107-2.

## Tags

digraph, Eulerian digraph, average out-degree, directed cycle, Bollobás–Scott conjecture
-/

public section

open Finset Function Relation Digraph

namespace PaperLib

namespace Digraph

section IsoTransport
variable {V W : Type*}

private lemma iso_isStronglyConnected_iff {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) : D.IsStronglyConnected ↔ E.IsStronglyConnected := by
  have hmap : D.mapEquiv φ.toEquiv = E := by
    ext x y
    simp only [mapEquiv_adj]
    exact φ.symm.map_rel_iff
  rw [← hmap, isStronglyConnected_mapEquiv_iff]

/-- Mapping a directed path along a digraph isomorphism yields a directed path in the target. -/
theorem Iso.isDirectedPath_map {D : _root_.Digraph V} {E : _root_.Digraph W} (φ : D.Iso E)
    {P : List V} (hP : D.IsDirectedPath P) : E.IsDirectedPath (P.map φ) := by
  refine ⟨fun h ↦ hP.ne_nil (List.map_eq_nil_iff.mp h), hP.nodup.map φ.injective, ?_⟩
  rw [List.isChain_map]
  exact hP.isChain.imp fun _ _ hadj ↦ φ.map_rel_iff.mpr hadj

end IsoTransport

section EulerianDigraphs
variable {V W : Type*} [Fintype V]

/-- A finite digraph `D` is Eulerian if it is strongly connected and balanced (`D.inDegree v =
D.outDegree v` for every `v`). -/
@[expose] def IsEulerian (D : _root_.Digraph V) : Prop := D.IsStronglyConnected ∧ D.IsBalanced

/-- Definitional unfolding of `PaperLib.Digraph.IsEulerian`. -/
lemma isEulerian_def (D : _root_.Digraph V) :
    IsEulerian D = (D.IsStronglyConnected ∧ D.IsBalanced) := rfl

-- `@[simp]` omitted: keeps `isEulerian_reverse_iff` and `isEulerian_top` in `simpNF`.
/-- Characterization of `PaperLib.Digraph.IsEulerian` as strong connectivity together with degree
balance. -/
@[grind =] theorem isEulerian_iff {D : _root_.Digraph V} :
    IsEulerian D ↔ D.IsStronglyConnected ∧ D.IsBalanced := .rfl

/-- Every Eulerian digraph is strongly connected. -/
theorem IsEulerian.isStronglyConnected {D : _root_.Digraph V} (h : IsEulerian D) :
    D.IsStronglyConnected := h.1

/-- Every Eulerian digraph is balanced. -/
theorem IsEulerian.isBalanced {D : _root_.Digraph V} (h : IsEulerian D) : D.IsBalanced := h.2

/-- In an Eulerian digraph, every vertex subset `S` has equal numbers of outgoing and incoming
cut arcs. -/
theorem IsEulerian.outCutArcCount_eq_inCutArcCount {D : _root_.Digraph V} (h : IsEulerian D)
    (S : Finset V) : D.outCutArcCount S = D.inCutArcCount S :=
  isBalanced_iff_forall_outCutArcCount_eq_inCutArcCount.mp h.isBalanced S

/-- The converse `D.reverse` of an Eulerian digraph `D` is Eulerian. -/
theorem IsEulerian.reverse {D : _root_.Digraph V} (h : IsEulerian D) :
    IsEulerian D.reverse :=
  ⟨h.isStronglyConnected.reverse, h.isBalanced.reverse⟩

/-- Arc reversal preserves and reflects the Eulerian property on finite digraphs. -/
@[simp] theorem isEulerian_reverse_iff {D : _root_.Digraph V} :
    IsEulerian D.reverse ↔ IsEulerian D :=
  ⟨fun h ↦ reverse_reverse D ▸ h.reverse, IsEulerian.reverse⟩

/-- Digraph isomorphisms preserve and reflect the Eulerian property on finite vertex types. -/
theorem Iso.isEulerian_iff [Fintype W] {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) : IsEulerian D ↔ IsEulerian E :=
  and_congr (iso_isStronglyConnected_iff φ) φ.isBalanced_iff

/-- Every Eulerian digraph admits a closed directed Eulerian trail based at any vertex `v`. -/
theorem IsEulerian.exists_closed_isEulerianTrail {D : _root_.Digraph V} (h : IsEulerian D)
    (v : V) : ∃ p : TauCeti.ArrowWalk D.AdjHom v v, D.IsEulerianTrail p :=
  (exists_closed_isEulerianTrail_iff D v).mpr
    ⟨h.isBalanced, fun u _ ↦ h.isStronglyConnected.preconnected v u⟩

/-- The complete digraph `⊤` on a finite vertex type is Eulerian. -/
@[simp] theorem isEulerian_top : IsEulerian (⊤ : _root_.Digraph V) :=
  ⟨isStronglyConnected_top, isBalanced_top⟩

/-- The loopless complete digraph `(⊤ : Digraph V).loopless` on a finite vertex type is Eulerian.
-/
theorem isEulerian_loopless_top : IsEulerian (⊤ : _root_.Digraph V).loopless := by
  refine ⟨fun u v ↦ ?_, isSymmetric_top.loopless.isBalanced⟩
  by_cases huv : u = v
  · exact huv ▸ .refl
  · exact .single ⟨trivial, huv⟩

/-- On a subsingleton vertex type, every digraph is Eulerian. -/
theorem isEulerian_of_subsingleton [Subsingleton V] (D : _root_.Digraph V) : IsEulerian D := by
  refine ⟨isStronglyConnected_of_subsingleton D, fun v ↦ ?_⟩
  have hrev : D.reverse = D := by
    ext x y
    rw [Subsingleton.elim x y, reverse_adj]
  rw [← outDegree_reverse, hrev]

/-- On a vertex type with at least two vertices, `⊥` is not Eulerian. -/
theorem not_isEulerian_bot_of_nontrivial [Nontrivial V] :
    ¬ IsEulerian (⊥ : _root_.Digraph V) :=
  fun h ↦ not_isStronglyConnected_bot_of_nontrivial h.isStronglyConnected

private lemma outDegree_pos_of_isStronglyConnected_of_nontrivial [Nontrivial V]
    {D : _root_.Digraph V} (h : D.IsStronglyConnected) (v : V) : 0 < D.outDegree v := by
  obtain ⟨w, hwv⟩ := exists_ne v
  have hne : ({v} : Set V) ≠ Set.univ := fun heq ↦ by
    have hw : w ∈ ({v} : Set V) := heq.symm ▸ Set.mem_univ w
    exact hwv (Set.mem_singleton_iff.mp hw)
  obtain ⟨u, hu, z, -, huz⟩ := h.exists_adj_mem_notMem (Set.singleton_nonempty v) hne
  rw [Set.mem_singleton_iff] at hu
  exact outDegree_pos_iff.mpr ⟨z, hu ▸ huz⟩

/-- Every vertex in an Eulerian digraph on at least two vertices has positive outdegree. -/
theorem IsEulerian.outDegree_pos_of_nontrivial [Nontrivial V] {D : _root_.Digraph V}
    (h : IsEulerian D) (v : V) : 0 < D.outDegree v :=
  outDegree_pos_of_isStronglyConnected_of_nontrivial h.isStronglyConnected v

/-- Every Eulerian digraph on at least two vertices has at least one arc. -/
theorem IsEulerian.arcCount_pos_of_nontrivial [Nontrivial V] {D : _root_.Digraph V}
    (h : IsEulerian D) : 0 < D.arcCount := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  rw [← sum_outDegree_eq_arcCount]
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨v, Finset.mem_univ v, h.outDegree_pos_of_nontrivial v⟩

/-- Every Eulerian digraph on at least two vertices contains a directed cycle (of length at least
`2`). -/
theorem IsEulerian.exists_isDirectedCycle_of_nontrivial [Nontrivial V] {D : _root_.Digraph V}
    (h : IsEulerian D) : ∃ C : List V, D.IsDirectedCycle C := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have hsc : D.toSCC u = D.toSCC v := toSCC_eq_iff.mpr ⟨h.isStronglyConnected u v,
    h.isStronglyConnected v u⟩
  obtain ⟨C, hC, _⟩ := SCC.exists_isDirectedCycle_of_nontrivial
    (C₀ := D.toSCC u) (u := u) (v := v) rfl hsc.symm huv
  exact ⟨C, hC⟩

end EulerianDigraphs

section AverageOutDegree
variable {V W : Type*} [Fintype V]

/-- The average out-degree `(∑ v, D.outDegree v) / Fintype.card V` of a finite digraph `D` in `ℝ`
(defaulting to `0` when `V` is empty). -/
@[expose] noncomputable def avgOutDegree (D : _root_.Digraph V) : ℝ :=
  (∑ v : V, (D.outDegree v : ℝ)) / (Fintype.card V : ℝ)

/-- Definitional unfolding of `PaperLib.Digraph.avgOutDegree`. -/
lemma avgOutDegree_def (D : _root_.Digraph V) :
    avgOutDegree D = (∑ v : V, (D.outDegree v : ℝ)) / (Fintype.card V : ℝ) := rfl

/-- Average out-degree equals `D.arcCount / Fintype.card V`. -/
theorem avgOutDegree_eq_arcCount_div (D : _root_.Digraph V) :
    avgOutDegree D = (D.arcCount : ℝ) / (Fintype.card V : ℝ) := by
  rw [avgOutDegree_def, ← Nat.cast_sum, sum_outDegree_eq_arcCount]

/-- Clearing the denominator on a finite nonempty digraph recovers the total arc count. -/
theorem card_mul_avgOutDegree [Nonempty V] (D : _root_.Digraph V) :
    (Fintype.card V : ℝ) * avgOutDegree D = (D.arcCount : ℝ) := by
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [avgOutDegree_eq_arcCount_div, mul_div_cancel₀ _ hne]

/-- Average out-degree is always nonnegative. -/
theorem avgOutDegree_nonneg (D : _root_.Digraph V) : 0 ≤ avgOutDegree D :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- The empty digraph `⊥` has average out-degree `0`. -/
@[simp] theorem avgOutDegree_bot : avgOutDegree (⊥ : _root_.Digraph V) = 0 := by
  simp [avgOutDegree_def]

/-- Arc reversal preserves average out-degree. -/
@[simp] theorem avgOutDegree_reverse (D : _root_.Digraph V) :
    avgOutDegree D.reverse = avgOutDegree D := by
  rw [avgOutDegree_eq_arcCount_div, avgOutDegree_eq_arcCount_div, arcCount_reverse]

/-- Average out-degree is monotone with respect to spanning subdigraph inclusion. -/
@[gcongr] theorem avgOutDegree_mono {D₁ D₂ : _root_.Digraph V} (h : D₁ ≤ D₂) :
    avgOutDegree D₁ ≤ avgOutDegree D₂ := by
  rw [avgOutDegree_eq_arcCount_div, avgOutDegree_eq_arcCount_div]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (arcCount_mono h)) (Nat.cast_nonneg _)

/-- Digraph isomorphisms preserve average out-degree on finite vertex types. -/
theorem Iso.avgOutDegree_eq [Fintype W] {D : _root_.Digraph V} {E : _root_.Digraph W}
    (φ : D.Iso E) : avgOutDegree E = avgOutDegree D := by
  rw [avgOutDegree_eq_arcCount_div, avgOutDegree_eq_arcCount_div, φ.arcCount_eq,
    Fintype.card_congr φ.toEquiv]

/-- Every strongly connected finite digraph on at least two vertices has average out-degree at
least `1`. -/
theorem one_le_avgOutDegree_of_isStronglyConnected [Nontrivial V] {D : _root_.Digraph V}
    (h : D.IsStronglyConnected) : 1 ≤ avgOutDegree D := by
  have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  rw [avgOutDegree_def, le_div_iff₀ hpos, one_mul]
  calc
    (Fintype.card V : ℝ) = ∑ _v : V, (1 : ℝ) := by simp
    _ ≤ ∑ v : V, (D.outDegree v : ℝ) := Finset.sum_le_sum fun v _ ↦ by
      exact_mod_cast outDegree_pos_of_isStronglyConnected_of_nontrivial h v

/-- Every Eulerian digraph on at least two vertices has strictly positive average out-degree. -/
theorem avgOutDegree_pos_of_isEulerian [Nontrivial V] {D : _root_.Digraph V} (h : IsEulerian D) :
    0 < avgOutDegree D :=
  lt_of_lt_of_le zero_lt_one (one_le_avgOutDegree_of_isStronglyConnected h.isStronglyConnected)

end AverageOutDegree

section CycleWeightsAndConjectures
variable {V W : Type*}

/-- The total weight of the directed arcs around a cyclic vertex list `C` with respect to an
arc weight matrix `w : V → V → ℝ`, computed as the sum of `w u v` over consecutive cyclic pairs
`(u, v)` in `C.zip (C.rotate 1)`. -/
@[expose] def directedCycleArcWeight (C : List V) (w : V → V → ℝ) : ℝ :=
  ((C.zip (C.rotate 1)).map fun p ↦ w p.1 p.2).sum

/-- Definitional unfolding of `PaperLib.Digraph.directedCycleArcWeight`. -/
lemma directedCycleArcWeight_def (C : List V) (w : V → V → ℝ) :
    directedCycleArcWeight C w = ((C.zip (C.rotate 1)).map fun p ↦ w p.1 p.2).sum := rfl

/-- The arc weight of an empty cycle list is `0`. -/
@[simp] theorem directedCycleArcWeight_nil (w : V → V → ℝ) :
    directedCycleArcWeight ([] : List V) w = 0 := rfl

/-- Under unit arc weights `fun _ _ ↦ 1`, `directedCycleArcWeight C` equals `C.length`. -/
theorem directedCycleArcWeight_const_one (C : List V) :
    directedCycleArcWeight C (fun _ _ ↦ 1) = (C.length : ℝ) := by
  rw [directedCycleArcWeight_def, List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one,
    List.length_zip, List.length_rotate, min_self]

/-- Under nonnegative weights, `directedCycleArcWeight C w` is nonnegative. -/
theorem directedCycleArcWeight_nonneg (C : List V) {w : V → V → ℝ} (hw : ∀ u v, 0 ≤ w u v) :
    0 ≤ directedCycleArcWeight C w := by
  rw [directedCycleArcWeight_def]
  refine List.sum_nonneg fun x hx ↦ ?_
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact hw p.1 p.2

/-- Mapping a vertex list along `f : V → W` pulls back the cycle arc weight matrix along `f`. -/
theorem directedCycleArcWeight_map (f : V → W) (C : List V) (w : W → W → ℝ) :
    directedCycleArcWeight (C.map f) w =
      directedCycleArcWeight C (fun u v ↦ w (f u) (f v)) := by
  rw [directedCycleArcWeight_def, directedCycleArcWeight_def, ← List.map_rotate]
  have hzip : ((C.map f).zip ((C.rotate 1).map f)).map (fun p ↦ w p.1 p.2) =
      (C.zip (C.rotate 1)).map (fun p ↦ w (f p.1) (f p.2)) := by
    have h1 : ∀ (l₁ l₂ : List V), ((l₁.map f).zip (l₂.map f)).map (fun p ↦ w p.1 p.2) =
        (l₁.zip l₂).map (fun p ↦ w (f p.1) (f p.2)) := by
      intro l₁
      induction l₁ with
      | nil => intro _; simp
      | cons a l₁ ih =>
        intro l₂
        cases l₂ with
        | nil => simp
        | cons b l₂ => simp [ih l₂]
    exact h1 C (C.rotate 1)
  rw [hzip]

/-- **Bollobás–Scott weighted cycle conjecture** (1996): there exists an absolute constant
`c > 0` such that for every `n ≥ 2`, every loopless Eulerian digraph `D` on `n` vertices, and every
nonnegative weight assignment `w` on vertex pairs, `D` contains a directed cycle whose arc weight
is at least `c` times the average weighted out-degree of `D`. -/
@[expose] def BollobasScottWeightedCycleConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
      ∀ w : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ w u v) →
        ∃ C : List (Fin n), D.IsDirectedCycle C ∧
          c * (∑ u : Fin n, ∑ v : Fin n, @ite ℝ (D.Adj u v) (Classical.dec _) (w u v) 0) /
            (n : ℝ) ≤ directedCycleArcWeight C w

/-- Definitional unfolding of `PaperLib.Digraph.BollobasScottWeightedCycleConjecture`. -/
lemma bollobasScottWeightedCycleConjecture_def :
    BollobasScottWeightedCycleConjecture =
      (∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
          ∀ w : Fin n → Fin n → ℝ, (∀ u v, 0 ≤ w u v) →
            ∃ C : List (Fin n), D.IsDirectedCycle C ∧
              c * (∑ u : Fin n, ∑ v : Fin n,
                @ite ℝ (D.Adj u v) (Classical.dec _) (w u v) 0) / (n : ℝ) ≤
                directedCycleArcWeight C w) := rfl

/-- **Eulerian long cycle conjecture** (Bollobás–Scott): there exists an absolute constant `c > 0`
such that every loopless Eulerian digraph `D` on `n ≥ 2` vertices contains a directed cycle of
length at least `c * avgOutDegree D`. -/
@[expose] def EulerianLongCycleConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
      ∃ C : List (Fin n), D.IsDirectedCycle C ∧ c * avgOutDegree D ≤ (C.length : ℝ)

/-- Definitional unfolding of `PaperLib.Digraph.EulerianLongCycleConjecture`. -/
lemma eulerianLongCycleConjecture_def :
    EulerianLongCycleConjecture =
      (∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ), 2 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
          ∃ C : List (Fin n), D.IsDirectedCycle C ∧ c * avgOutDegree D ≤ (C.length : ℝ)) := rfl

/-- **Eulerian long path conjecture**: there exists an absolute constant `c > 0` such that every
loopless Eulerian digraph `D` on `n ≥ 1` vertices contains a directed path with at least
`c * avgOutDegree D` arcs (`P.length - 1`). -/
@[expose] def EulerianLongPathConjecture : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
      ∃ P : List (Fin n), D.IsDirectedPath P ∧ c * avgOutDegree D ≤ ((P.length - 1 : ℕ) : ℝ)

/-- Definitional unfolding of `PaperLib.Digraph.EulerianLongPathConjecture`. -/
lemma eulerianLongPathConjecture_def :
    EulerianLongPathConjecture =
      (∃ c : ℝ, 0 < c ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ (D : _root_.Digraph (Fin n)), D.IsLoopless → IsEulerian D →
          ∃ P : List (Fin n), D.IsDirectedPath P ∧
            c * avgOutDegree D ≤ ((P.length - 1 : ℕ) : ℝ)) := rfl

private abbrev pullbackDigraph {V W : Type*} (D : _root_.Digraph V) (e : W ≃ V) :
    _root_.Digraph W :=
  ⟨fun i j ↦ D.Adj (e i) (e j)⟩

private abbrev pullbackIso {V W : Type*} (D : _root_.Digraph V) (e : W ≃ V) :
    (pullbackDigraph D e).Iso D :=
  ⟨e, fun {_ _} ↦ Iff.rfl⟩

private lemma sum_ite_adj_mapEquiv {V W : Type*} [Fintype V] [Fintype W]
    {D : _root_.Digraph V} {E : _root_.Digraph W} (φ : D.Iso E) (w : W → W → ℝ) :
    (∑ x : W, ∑ y : W, @ite ℝ (E.Adj x y) (Classical.dec _) (w x y) 0) =
      ∑ u : V, ∑ v : V, @ite ℝ (D.Adj u v) (Classical.dec _) (w (φ u) (φ v)) 0 := by
  classical
  rw [← φ.toEquiv.sum_comp (fun x ↦ ∑ y : W, if E.Adj x y then w x y else 0)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← φ.toEquiv.sum_comp (fun y ↦ if E.Adj (φ.toEquiv u) y then w (φ.toEquiv u) y else 0)]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  change (if E.Adj (φ u) (φ v) then w (φ u) (φ v) else 0) =
    if D.Adj u v then w (φ u) (φ v) else 0
  simp only [φ.map_rel_iff]

/-- `BollobasScottWeightedCycleConjecture` is equivalent to the same statement quantified over
arbitrary finite vertex types `V : Type u` with `2 ≤ Fintype.card V`. -/
theorem bollobasScottWeightedCycleConjecture_iff_fintype.{u} :
    BollobasScottWeightedCycleConjecture ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V], 2 ≤ Fintype.card V →
          ∀ (D : _root_.Digraph V), D.IsLoopless → IsEulerian D →
            ∀ w : V → V → ℝ, (∀ x y, 0 ≤ w x y) →
              ∃ C : List V, D.IsDirectedCycle C ∧
                c * (∑ x : V, ∑ y : V, @ite ℝ (D.Adj x y) (Classical.dec _) (w x y) 0) /
                  (Fintype.card V : ℝ) ≤ directedCycleArcWeight C w := by
  constructor
  · rintro ⟨c, hc, hBS⟩
    refine ⟨c, hc, fun V _ hcard D hloop hEul w hw ↦ ?_⟩
    let n : ℕ := Fintype.card V
    let e : Fin n ≃ V := (Fintype.equivFin V).symm
    let E : _root_.Digraph (Fin n) := pullbackDigraph D e
    let φ : E.Iso D := pullbackIso D e
    let w' : Fin n → Fin n → ℝ := fun i j ↦ w (e i) (e j)
    obtain ⟨C', hC', hwt⟩ :=
      hBS n hcard E (φ.isLoopless_iff.mpr hloop) ((Iso.isEulerian_iff φ).mpr hEul) w'
        fun _ _ ↦ hw _ _
    refine ⟨C'.map φ, Iso.isDirectedCycle_map φ hC', ?_⟩
    have hsum : (∑ x : V, ∑ y : V, @ite ℝ (D.Adj x y) (Classical.dec _) (w x y) 0) =
        ∑ i : Fin n, ∑ j : Fin n, @ite ℝ (E.Adj i j) (Classical.dec _) (w' i j) 0 := by
      simpa [w', φ] using sum_ite_adj_mapEquiv φ w
    have hw_eq : (fun u v ↦ w (φ u) (φ v)) = w' := rfl
    rw [directedCycleArcWeight_map, hsum, hw_eq]
    simpa [n] using hwt
  · rintro ⟨c, hc, hBS⟩
    refine ⟨c, hc, fun n hn D hloop hEul w hw ↦ ?_⟩
    let e : ULift.{u} (Fin n) ≃ Fin n := Equiv.ulift
    let E : _root_.Digraph (ULift.{u} (Fin n)) := pullbackDigraph D e
    let φ : E.Iso D := pullbackIso D e
    have hcard : 2 ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
    let w' : ULift.{u} (Fin n) → ULift.{u} (Fin n) → ℝ := fun i j ↦ w (e i) (e j)
    obtain ⟨C, hC, hwt⟩ :=
      hBS (ULift.{u} (Fin n)) hcard E (φ.isLoopless_iff.mpr hloop)
        ((Iso.isEulerian_iff φ).mpr hEul) w' fun _ _ ↦ hw _ _
    refine ⟨C.map φ, Iso.isDirectedCycle_map φ hC, ?_⟩
    have hsum : (∑ i : Fin n, ∑ j : Fin n, @ite ℝ (D.Adj i j) (Classical.dec _) (w i j) 0) =
        ∑ x : ULift.{u} (Fin n), ∑ y : ULift.{u} (Fin n),
          @ite ℝ (E.Adj x y) (Classical.dec _) (w' x y) 0 := by
      simpa [w', φ] using sum_ite_adj_mapEquiv φ w
    have hw_eq : (fun u v ↦ w (φ u) (φ v)) = w' := rfl
    rw [directedCycleArcWeight_map, hsum, hw_eq]
    simpa using hwt

/-- `EulerianLongCycleConjecture` is equivalent to the same statement quantified over arbitrary
finite vertex types `V : Type u` with `2 ≤ Fintype.card V`. -/
theorem eulerianLongCycleConjecture_iff_fintype.{u} :
    EulerianLongCycleConjecture ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V], 2 ≤ Fintype.card V →
          ∀ (D : _root_.Digraph V), D.IsLoopless → IsEulerian D →
            ∃ C : List V, D.IsDirectedCycle C ∧ c * avgOutDegree D ≤ (C.length : ℝ) := by
  constructor
  · rintro ⟨c, hc, hC⟩
    refine ⟨c, hc, fun V _ hcard D hloop hEul ↦ ?_⟩
    let E : _root_.Digraph (Fin (Fintype.card V)) :=
      pullbackDigraph D (Fintype.equivFin V).symm
    let φ : E.Iso D := pullbackIso D (Fintype.equivFin V).symm
    obtain ⟨C', hC', hlen⟩ :=
      hC (Fintype.card V) hcard E (φ.isLoopless_iff.mpr hloop) ((Iso.isEulerian_iff φ).mpr hEul)
    refine ⟨C'.map φ, Iso.isDirectedCycle_map φ hC', ?_⟩
    rw [List.length_map, Iso.avgOutDegree_eq φ]
    exact hlen
  · rintro ⟨c, hc, hC⟩
    refine ⟨c, hc, fun n hn D hloop hEul ↦ ?_⟩
    let E : _root_.Digraph (ULift.{u} (Fin n)) := pullbackDigraph D Equiv.ulift
    let φ : E.Iso D := pullbackIso D Equiv.ulift
    have hcard : 2 ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
    obtain ⟨C, hC', hlen⟩ :=
      hC (ULift.{u} (Fin n)) hcard E (φ.isLoopless_iff.mpr hloop) ((Iso.isEulerian_iff φ).mpr hEul)
    refine ⟨C.map φ, Iso.isDirectedCycle_map φ hC', ?_⟩
    rw [List.length_map, Iso.avgOutDegree_eq φ]
    exact hlen

/-- `EulerianLongPathConjecture` is equivalent to the same statement quantified over arbitrary
finite vertex types `V : Type u` with `1 ≤ Fintype.card V`. -/
theorem eulerianLongPathConjecture_iff_fintype.{u} :
    EulerianLongPathConjecture ↔
      ∃ c : ℝ, 0 < c ∧
        ∀ (V : Type u) [Fintype V], 1 ≤ Fintype.card V →
          ∀ (D : _root_.Digraph V), D.IsLoopless → IsEulerian D →
            ∃ P : List V, D.IsDirectedPath P ∧ c * avgOutDegree D ≤ ((P.length - 1 : ℕ) : ℝ) := by
  constructor
  · rintro ⟨c, hc, hP⟩
    refine ⟨c, hc, fun V _ hcard D hloop hEul ↦ ?_⟩
    let E : _root_.Digraph (Fin (Fintype.card V)) :=
      pullbackDigraph D (Fintype.equivFin V).symm
    let φ : E.Iso D := pullbackIso D (Fintype.equivFin V).symm
    obtain ⟨P', hP', hlen⟩ :=
      hP (Fintype.card V) hcard E (φ.isLoopless_iff.mpr hloop) ((Iso.isEulerian_iff φ).mpr hEul)
    refine ⟨P'.map φ, Iso.isDirectedPath_map φ hP', ?_⟩
    rw [List.length_map, Iso.avgOutDegree_eq φ]
    exact hlen
  · rintro ⟨c, hc, hP⟩
    refine ⟨c, hc, fun n hn D hloop hEul ↦ ?_⟩
    let E : _root_.Digraph (ULift.{u} (Fin n)) := pullbackDigraph D Equiv.ulift
    let φ : E.Iso D := pullbackIso D Equiv.ulift
    have hcard : 1 ≤ Fintype.card (ULift.{u} (Fin n)) := by simpa using hn
    obtain ⟨P, hP', hlen⟩ :=
      hP (ULift.{u} (Fin n)) hcard E (φ.isLoopless_iff.mpr hloop) ((Iso.isEulerian_iff φ).mpr hEul)
    refine ⟨P.map φ, Iso.isDirectedPath_map φ hP', ?_⟩
    rw [List.length_map, Iso.avgOutDegree_eq φ]
    exact hlen

/-- Specializing the Bollobás–Scott weighted cycle conjecture to unit arc weights `w = 1` implies
the Eulerian long cycle conjecture (with the same constant `c`). -/
theorem bollobasScottWeightedCycleConjecture_imp_eulerianLongCycleConjecture :
    BollobasScottWeightedCycleConjecture → EulerianLongCycleConjecture := by
  classical
  rintro ⟨c, hc, hBS⟩
  refine ⟨c, hc, fun n hn D hloop hEul ↦ ?_⟩
  obtain ⟨C, hC, hwt⟩ := hBS n hn D hloop hEul (fun _ _ ↦ 1) (fun _ _ ↦ zero_le_one)
  have hsum : (∑ u : Fin n, ∑ v : Fin n, @ite ℝ (D.Adj u v) (Classical.dec _) 1 0) =
      (D.arcCount : ℝ) := by
    rw [← sum_outDegree_eq_arcCount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [outDegree_eq_card_filter, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    split_ifs <;> simp
  have havg : c * avgOutDegree D =
      c * (∑ u : Fin n, ∑ v : Fin n, @ite ℝ (D.Adj u v) (Classical.dec _) 1 0) / (n : ℝ) := by
    rw [hsum, avgOutDegree_eq_arcCount_div, Fintype.card_fin, mul_div_assoc]
  rw [directedCycleArcWeight_const_one] at hwt
  exact ⟨C, hC, havg ▸ hwt⟩

/-- The Eulerian long cycle conjecture implies the Eulerian long path conjecture (halving the
constant `c ↦ c / 2` to account for removing one closing arc on `2`-cycles, and handling `n = 1`
via a singleton path). -/
theorem eulerianLongCycleConjecture_imp_eulerianLongPathConjecture :
    EulerianLongCycleConjecture → EulerianLongPathConjecture := by
  rintro ⟨c, hc, hC⟩
  refine ⟨c / 2, half_pos hc, fun n hn D hloop hEul ↦ ?_⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨[0], isDirectedPath_singleton D 0, ?_⟩
    have hzero : D.outDegree 0 = 0 := outDegree_eq_zero_iff.mpr fun w hw ↦ by
      have h0 : w = 0 := Subsingleton.elim w 0
      exact hloop 0 (h0 ▸ hw)
    have havg : avgOutDegree D = 0 := by
      rw [avgOutDegree_def, Fin.sum_univ_one, hzero]
      simp
    simp [havg]
  · obtain ⟨C, hCyc, hlen⟩ := hC n (by omega) D hloop hEul
    have htwo : 2 ≤ C.length := hCyc.two_le_length_of_isLoopless hloop
    have hle : (C.length : ℝ) ≤ 2 * ((C.length - 1 : ℕ) : ℝ) := by
      exact_mod_cast (show C.length ≤ 2 * (C.length - 1) by omega)
    refine ⟨C, hCyc.isDirectedPath, ?_⟩
    linarith

end CycleWeightsAndConjectures

section Witnesses

private lemma outDegree_cycleFinThree (v : Fin 3) : cycleFinThree.outDegree v = 1 := by
  rw [outDegree_def]
  fin_cases v <;> dsimp
  · have h : cycleFinThree.outNeighborSet 0 = {1} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]
  · have h : cycleFinThree.outNeighborSet 1 = {2} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]
  · have h : cycleFinThree.outNeighborSet 2 = {0} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]

private lemma inDegree_cycleFinThree (v : Fin 3) : cycleFinThree.inDegree v = 1 := by
  rw [inDegree_def]
  fin_cases v <;> dsimp
  · have h : cycleFinThree.inNeighborSet 0 = {2} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]
  · have h : cycleFinThree.inNeighborSet 1 = {0} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]
  · have h : cycleFinThree.inNeighborSet 2 = {1} := by ext w; fin_cases w <;> simp
    rw [h, Set.ncard_singleton]

/-- Positive witness: the directed `3`-cycle `cycleFinThree` is Eulerian. -/
theorem isEulerian_cycleFinThree : IsEulerian cycleFinThree :=
  ⟨isStronglyConnected_cycleFinThree,
    fun v ↦ (inDegree_cycleFinThree v).trans (outDegree_cycleFinThree v).symm⟩

/-- The directed `3`-cycle `cycleFinThree` has average out-degree `1`. -/
theorem avgOutDegree_cycleFinThree : avgOutDegree cycleFinThree = 1 := by
  rw [avgOutDegree_def, Fintype.card_fin]
  simp only [Fin.sum_univ_three, outDegree_cycleFinThree, Nat.cast_one]
  norm_num

/-- Positive witness on `Fin 2`: `(⊤ : Digraph (Fin 2)).loopless` is loopless and Eulerian with
average out-degree `1` and directed `2`-cycle `[0, 1]`. -/
theorem isEulerian_loopless_top_fin_two :
    (⊤ : _root_.Digraph (Fin 2)).loopless.IsLoopless ∧
      IsEulerian (⊤ : _root_.Digraph (Fin 2)).loopless ∧
      avgOutDegree (⊤ : _root_.Digraph (Fin 2)).loopless = 1 ∧
      (⊤ : _root_.Digraph (Fin 2)).loopless.IsDirectedCycle ([0, 1] : List (Fin 2)) := by
  let D : _root_.Digraph (Fin 2) := (⊤ : _root_.Digraph (Fin 2)).loopless
  have hout : ∀ v : Fin 2, D.outDegree v = 1 := fun v ↦ by
    rw [outDegree_def]
    fin_cases v <;> dsimp
    · have h : D.outNeighborSet 0 = {1} := by
        ext w; fin_cases w <;> simp [D]
      rw [h, Set.ncard_singleton]
    · have h : D.outNeighborSet 1 = {0} := by
        ext w; fin_cases w <;> simp [D]
      rw [h, Set.ncard_singleton]
  have havg : avgOutDegree D = 1 := by
    rw [avgOutDegree_def, Fintype.card_fin]
    simp only [Fin.sum_univ_two, hout, Nat.cast_one]
    norm_num
  have hcyc : D.IsDirectedCycle ([0, 1] : List (Fin 2)) := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_, ?_⟩
    · simp [D, List.isChain_cons_cons]
    · simp [D]
  exact ⟨isLoopless_loopless ⊤, isEulerian_loopless_top, havg, hcyc⟩

/-- Negative witness on `Fin 3`: the directed path `directedPath 3` is not Eulerian (it is neither
balanced nor strongly connected). -/
theorem not_isEulerian_orientedPath_three : ¬ IsEulerian (directedPath 3) := by
  intro h
  have h0 := h.isBalanced 0
  have hin0 : (directedPath 3).inDegree 0 = 0 :=
    isSource_iff_inDegree_eq_zero.mp ((isSource_orientedPath_succ_iff 2 0).mpr rfl)
  have hout0 : 0 < (directedPath 3).outDegree 0 :=
    outDegree_pos_iff.mpr ⟨1, by simp [directedPath_adj]⟩
  omega

/-- Negative witness on `Fin 3`: `twoCycleWithTailFinThree` is not Eulerian (vertex `2` has
indegree `0` and outdegree `1`). -/
theorem not_isEulerian_twoCycleWithTailFinThree : ¬ IsEulerian twoCycleWithTailFinThree := by
  intro h
  have h2 := h.isBalanced 2
  rw [inDegree_def, outDegree_def] at h2
  have hin2 : twoCycleWithTailFinThree.inNeighborSet 2 = ∅ := by ext w; fin_cases w <;> simp
  have hout2 : twoCycleWithTailFinThree.outNeighborSet 2 = {0} := by ext w; fin_cases w <;> simp
  rw [hin2, hout2, Set.ncard_empty, Set.ncard_singleton] at h2
  omega

end Witnesses

end Digraph

end PaperLib
