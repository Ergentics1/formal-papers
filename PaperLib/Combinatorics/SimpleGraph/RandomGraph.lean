/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.LabeledAsymptotics
public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.MeasureTheory.Constructions.SimpleGraph

import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Erdős–Rényi Random Graphs, Clique Asymptotics, and Common-Neighbor Extensions

Probabilistic graph theory on finite simple graphs via homogeneous Bernoulli product measures on
non-diagonal vertex pairs:
1. Erdős–Rényi measure `ProbabilityTheory.erdosRenyiMeasure`, `SimpleGraph.edgeBoolEquiv`,
   `SimpleGraph.edgeBoolMeasurableEquiv`, clique cylinders, complement symmetry, and uniform
   counting at `p = 1 / 2`.
2. Bollobás–Erdős (1976) & Frieze (1990) clique and independence number asymptotics in `G(n, 1/2)`.
3. Common-neighbor `k`-clique extension `SimpleGraph.HasCommonCliqueExt` in `G(n, p)` for
   `p ∈ (0, 1)`.

## Main declarations

- `SimpleGraph.edgeBoolEquiv`, `SimpleGraph.edgeBoolMeasurableEquiv`,
  `SimpleGraph.measurableSpace_simpleGraph_eq_top`, `ProbabilityTheory.erdosRenyiMeasure`,
  `ProbabilityTheory.erdosRenyiMeasure_def`,
  `ProbabilityTheory.instIsProbabilityMeasureErdosRenyiMeasure`,
  `ProbabilityTheory.erdosRenyiMeasure_real_apply`,
  `ProbabilityTheory.erdosRenyiMeasure_real_isClique`,
  `ProbabilityTheory.erdosRenyiMeasure_real_inter_isClique`,
  `ProbabilityTheory.erdosRenyiMeasure_map_compl`,
  `ProbabilityTheory.erdosRenyiMeasure_map_compl_half`,
  `ProbabilityTheory.erdosRenyiMeasure_half_real_set`,
  `ProbabilityTheory.erdosRenyiMeasure_half_real`.
- `SimpleGraph.almostAll_compl_iff`, `SimpleGraph.almostAll_cliqueNum_le`,
  `SimpleGraph.almostAll_le_cliqueNum`, `SimpleGraph.almostAll_cliqueNum_asymptotic`,
  `SimpleGraph.almostAll_indepNum_le`, `SimpleGraph.almostAll_le_indepNum`,
  `SimpleGraph.almostAll_indepNum_asymptotic`.
- `SimpleGraph.HasCommonCliqueExt`, `SimpleGraph.hasCommonCliqueExt_def`,
  `SimpleGraph.hasCommonCliqueExt_iff`, `SimpleGraph.Iso.hasCommonCliqueExt_iff`,
  `SimpleGraph.HasCommonCliqueExt.mono`, `SimpleGraph.hasCommonCliqueExt_zero`,
  `ProbabilityTheory.tendsto_erdosRenyiMeasure_hasCommonCliqueExt`,
  `SimpleGraph.almostAll_hasCommonCliqueExt`, `SimpleGraph.hasCommonCliqueExt_top_of_lt`,
  `SimpleGraph.not_hasCommonCliqueExt_top_of_le`,
  `SimpleGraph.not_hasCommonCliqueExt_cycleGraph_four`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped Topology Finset

/-! ### 1. Edge–Boolean Equivalence and the Erdős–Rényi Measure -/

namespace SimpleGraph

section EdgeBoolEquiv

/-- Canonical bijection between Boolean assignments on non-diagonal unordered pairs of `V` and
simple graphs on `V`. -/
noncomputable def edgeBoolEquiv (V : Type*) :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ SimpleGraph V where
  toFun ω :=
    { Adj := fun u v ↦ ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true
      symm := ⟨fun _ _ ⟨h, hω⟩ ↦ ⟨h.symm, by simpa only [Sym2.eq_swap] using hω⟩⟩
      loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩ }
  invFun G e := @decide (e.1 ∈ G.edgeSet) (Classical.propDecidable _)
  left_inv ω := by
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp he
      cases hval : ω ⟨s(u, v), he⟩ <;> simp [huv, hval]
  right_inv G := by
    ext u v
    by_cases huv : u = v
    · subst huv; simp [SimpleGraph.irrefl]
    · classical
      simp only [huv, ne_eq, not_false_eq_true, exists_true_left, mem_edgeSet, decide_eq_true_eq]

/-- Definitional expansion of adjacency in `SimpleGraph.edgeBoolEquiv`. -/
theorem edgeBoolEquiv_def (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (u v : V) :
    (edgeBoolEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  Iff.rfl

/-- Adjacency characterization for `SimpleGraph.edgeBoolEquiv`. -/
@[simp, grind =]
theorem edgeBoolEquiv_adj (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (u v : V) :
    (edgeBoolEquiv V ω).Adj u v ↔
      ∃ h : u ≠ v, ω ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr h⟩ = true :=
  Iff.rfl

/-- Edge-membership characterization for `SimpleGraph.edgeBoolEquiv`. -/
@[simp, grind =]
theorem edgeBoolEquiv_mem_edgeSet (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    e.1 ∈ (edgeBoolEquiv V ω).edgeSet ↔ ω e = true := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v => simp [Sym2.mk_isDiag_iff.not.mp he]

/-- Evaluating the inverse of `SimpleGraph.edgeBoolEquiv` gives `true` iff the pair is an edge. -/
@[simp, grind =]
theorem edgeBoolEquiv_symm_apply_eq_true (V : Type*) (G : SimpleGraph V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) :
    (edgeBoolEquiv V).symm G e = true ↔ e.1 ∈ G.edgeSet := by
  classical simp [edgeBoolEquiv]

/-- Spin-flip involution on Boolean edge assignments corresponds to graph complementation. -/
@[simp, grind =]
theorem edgeBoolEquiv_flipConfig (V : Type*) (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    edgeBoolEquiv V (flipConfig ω) = (edgeBoolEquiv V ω)ᶜ := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp
  · simp [compl_adj, huv]

/-- Measurable isomorphism between Boolean assignments on non-diagonal pairs of a finite vertex type
`V` and `SimpleGraph V`. -/
noncomputable def edgeBoolMeasurableEquiv (V : Type*) [Fintype V] :
    ({e : Sym2 V // ¬ e.IsDiag} → Bool) ≃ᵐ SimpleGraph V where
  toEquiv := edgeBoolEquiv V
  measurable_toFun := by rw [measurableSpace_pi_bool_eq_top]; exact measurable_from_top
  measurable_invFun := by
    refine Measurable.of_eval fun e ↦ measurable_to_countable' fun b ↦ ?_
    have hm_mem : MeasurableSet {G : SimpleGraph V | e.1 ∈ G.edgeSet} := by
      rcases e with ⟨e, _⟩
      induction e using Sym2.ind with
      | _ u v =>
        dsimp only
        rw [show {G : SimpleGraph V | s(u, v) ∈ G.edgeSet} =
            (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {True} by ext G; simp]
        exact (measurable_iff_adj.mp measurable_id u v) (measurableSet_singleton True)
    have hpre : (fun G : SimpleGraph V ↦ (edgeBoolEquiv V).symm G e) ⁻¹' {b} =
        if b then {G : SimpleGraph V | e.1 ∈ G.edgeSet}
        else {G : SimpleGraph V | e.1 ∈ G.edgeSet}ᶜ := by
      ext G; cases b <;> simp [← Bool.not_eq_true]
    rw [hpre]; split_ifs
    · exact hm_mem
    · exact hm_mem.compl

/-- Forward evaluation of `SimpleGraph.edgeBoolMeasurableEquiv` agrees with `edgeBoolEquiv`. -/
@[simp]
theorem edgeBoolMeasurableEquiv_apply (V : Type*) [Fintype V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) :
    edgeBoolMeasurableEquiv V ω = edgeBoolEquiv V ω := rfl

/-- Inverse evaluation of `SimpleGraph.edgeBoolMeasurableEquiv` agrees with
`(edgeBoolEquiv V).symm`. -/
@[simp]
theorem edgeBoolMeasurableEquiv_symm_apply (V : Type*) [Fintype V] (G : SimpleGraph V) :
    (edgeBoolMeasurableEquiv V).symm G = (edgeBoolEquiv V).symm G := rfl

/-- On a finite vertex type `V`, the induced measurable space on `SimpleGraph V` is `⊤`. -/
theorem measurableSpace_simpleGraph_eq_top (V : Type*) [Finite V] :
    (inferInstance : MeasurableSpace (SimpleGraph V)) = ⊤ :=
  eq_top_iff.mpr fun s _ ↦ (Set.toFinite s).measurableSet

end EdgeBoolEquiv

end SimpleGraph

namespace ProbabilityTheory

open SimpleGraph

/-- The Erdős–Rényi random graph probability measure $G(V, p)$ on `SimpleGraph V` for a finite
vertex type `V`, obtained by pushing forward `bernoulliHomMeasure {e : Sym2 V // ¬ e.IsDiag} p`
along `SimpleGraph.edgeBoolMeasurableEquiv V`. -/
noncomputable def erdosRenyiMeasure (V : Type*) [Fintype V] (p : unitInterval) :
    Measure (SimpleGraph V) :=
  (bernoulliHomMeasure {e : Sym2 V // ¬ e.IsDiag} p).map (edgeBoolMeasurableEquiv V)

/-- Definitional unfolding of `ProbabilityTheory.erdosRenyiMeasure` via `edgeBoolEquiv`. -/
theorem erdosRenyiMeasure_def (V : Type*) [Fintype V] (p : unitInterval) :
    erdosRenyiMeasure V p =
      (bernoulliHomMeasure {e : Sym2 V // ¬ e.IsDiag} p).map (edgeBoolEquiv V) :=
  rfl

/-- `ProbabilityTheory.erdosRenyiMeasure V p` is a probability measure. -/
instance instIsProbabilityMeasureErdosRenyiMeasure (V : Type*) [Fintype V] (p : unitInterval) :
    IsProbabilityMeasure (erdosRenyiMeasure V p) :=
  ⟨by rw [erdosRenyiMeasure, Measure.map_apply (edgeBoolMeasurableEquiv V).measurable .univ,
    Set.preimage_univ, measure_univ]⟩

/-- Real-valued event probability under `erdosRenyiMeasure V p` expressed via preimage under
`edgeBoolEquiv V`. -/
theorem erdosRenyiMeasure_real_apply (V : Type*) [Fintype V] (p : unitInterval)
    (A : Set (SimpleGraph V)) :
    (erdosRenyiMeasure V p).real A =
      (bernoulliHomMeasure {e : Sym2 V // ¬ e.IsDiag} p).real ((edgeBoolEquiv V) ⁻¹' A) := by
  rw [erdosRenyiMeasure, measureReal_def,
    Measure.map_apply (edgeBoolMeasurableEquiv V).measurable (Set.toFinite A).measurableSet,
    ← measureReal_def]; rfl

private def cliqueEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    Finset {e : Sym2 V // ¬ e.IsDiag} := Finset.univ.filter fun e ↦ ∀ v ∈ e.1, v ∈ S

private lemma mem_cliqueEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (e : {e : Sym2 V // ¬ e.IsDiag}) : e ∈ cliqueEdgeFinset S ↔ ∀ v ∈ e.1, v ∈ S := by
  simp [cliqueEdgeFinset]

private lemma cliqueEdgeFinset_inter {V : Type*} [Fintype V] [DecidableEq V] (S T : Finset V) :
    cliqueEdgeFinset (S ∩ T) = cliqueEdgeFinset S ∩ cliqueEdgeFinset T := by
  ext e; simp only [mem_cliqueEdgeFinset, Finset.mem_inter, forall_and]

private lemma card_cliqueEdgeFinset {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V) :
    (cliqueEdgeFinset S).card = S.card.choose 2 := by
  rw [← Fintype.card_coe, ← Fintype.card_coe S, ← Sym2.card_subtype_not_diag (α := S)]
  let f : {e : Sym2 S // ¬ e.IsDiag} → cliqueEdgeFinset S := fun e ↦
    ⟨⟨e.1.map Subtype.val, by
      rcases e with ⟨e, he⟩; induction e using Sym2.ind with
      | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he⟩,
      (mem_cliqueEdgeFinset S _).mpr fun v hv ↦ by
        rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩; exact w.2⟩
  refine (Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩).symm
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective
      (congrArg (fun x : cliqueEdgeFinset S ↦ x.1.1) h))
  · rintro ⟨⟨e, he⟩, hmem⟩; rw [mem_cliqueEdgeFinset] at hmem
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e; change ¬ (s(u, v)).IsDiag at he
    have hu : u ∈ S := hmem u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hmem v (Sym2.mem_mk_right u v)
    have hne : (⟨u, hu⟩ : S) ≠ ⟨v, hv⟩ := fun h ↦
      Sym2.mk_isDiag_iff.not.mp he (congrArg Subtype.val h)
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr hne⟩, Subtype.ext (Subtype.ext rfl)⟩

private lemma isClique_edgeBoolEquiv_iff {V : Type*} [Fintype V] [DecidableEq V]
    (ω : {e : Sym2 V // ¬ e.IsDiag} → Bool) (S : Finset V) :
    (edgeBoolEquiv V ω).IsClique (S : Set V) ↔ ∀ e ∈ cliqueEdgeFinset S, ω e = true := by
  constructor
  · intro hS ⟨e, hnd⟩ he
    rw [mem_cliqueEdgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
      exact (edgeBoolEquiv_adj V ω u v).mp
        (hS (he u (Sym2.mem_mk_left u v)) (he v (Sym2.mem_mk_right u v)) huv) |>.2
  · intro hω u hu v hv huv
    have he : ⟨s(u, v), Sym2.mk_isDiag_iff.not.mpr huv⟩ ∈ cliqueEdgeFinset S := by
      rw [mem_cliqueEdgeFinset]; intro w hw; rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption
    exact (edgeBoolEquiv_adj V ω u v).mpr ⟨huv, hω _ he⟩

private lemma bernoulliHomMeasure_real_forall_mem_true {ι : Type*}
    (p : unitInterval) (E : Finset ι) :
    (bernoulliHomMeasure ι p).real {ω : ι → Bool | ∀ e ∈ E, ω e = true} = (p : ℝ) ^ E.card := by
  let S : Set ι := (E : Set ι)
  have hm_dom : Measurable (S.domRestrict : (ι → Bool) → (S → Bool)) :=
    Measurable.of_eval fun e ↦ measurable_pi_apply e.1
  have hm_sing : MeasurableSet ({fun _ : S ↦ true} : Set (S → Bool)) := by
    rw [measurableSpace_pi_bool_eq_top]; trivial
  have hpre : {ω : ι → Bool | ∀ e ∈ E, ω e = true} =
      S.domRestrict ⁻¹' ({fun _ : S ↦ true} : Set (S → Bool)) := by
    ext ω; simp [S, Set.domRestrict, funext_iff]
  rw [hpre, bernoulliHomMeasure_def, measureReal_def, ← Measure.map_apply hm_dom hm_sing,
    map_domRestrict_bernoulliProdMeasure, ← measureReal_def, bernoulliProdMeasure_real_singleton]
  simp [S, Finset.prod_const]

/-- Under $G(V, p)$, the probability that a vertex subset `S : Finset V` forms a clique is
$p^{\binom{|S|}{2}}$. -/
theorem erdosRenyiMeasure_real_isClique (V : Type*) [Fintype V] (p : unitInterval) (S : Finset V) :
    (erdosRenyiMeasure V p).real {G : SimpleGraph V | G.IsClique (S : Set V)} =
      (p : ℝ) ^ S.card.choose 2 := by
  classical
  rw [erdosRenyiMeasure_real_apply]
  have hpre : edgeBoolEquiv V ⁻¹' {G : SimpleGraph V | G.IsClique (S : Set V)} =
      {ω | ∀ e ∈ cliqueEdgeFinset S, ω e = true} := by
    ext ω; exact isClique_edgeBoolEquiv_iff ω S
  rw [hpre, bernoulliHomMeasure_real_forall_mem_true, card_cliqueEdgeFinset]

/-- Under $G(V, p)$, the joint probability that both `S` and `T` form cliques is
$p^{\binom{|S|}{2} + \binom{|T|}{2} - \binom{|S \cap T|}{2}}$. -/
theorem erdosRenyiMeasure_real_inter_isClique (V : Type*) [Fintype V] [DecidableEq V]
    (p : unitInterval) (S T : Finset V) :
    (erdosRenyiMeasure V p).real
        {G : SimpleGraph V | G.IsClique (S : Set V) ∧ G.IsClique (T : Set V)} =
      (p : ℝ) ^ (S.card.choose 2 + T.card.choose 2 - (S ∩ T).card.choose 2) := by
  rw [erdosRenyiMeasure_real_apply]
  have hpre :
      edgeBoolEquiv V ⁻¹' {G : SimpleGraph V | G.IsClique (S : Set V) ∧ G.IsClique (T : Set V)} =
        {ω | ∀ e ∈ cliqueEdgeFinset S ∪ cliqueEdgeFinset T, ω e = true} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Finset.mem_union, isClique_edgeBoolEquiv_iff]
    exact ⟨fun ⟨hS, hT⟩ e he ↦ he.elim (hS e) (hT e),
      fun h ↦ ⟨fun e he ↦ h e (Or.inl he), fun e he ↦ h e (Or.inr he)⟩⟩
  have hcard : (cliqueEdgeFinset S ∪ cliqueEdgeFinset T).card =
      S.card.choose 2 + T.card.choose 2 - (S ∩ T).card.choose 2 := by
    have huni := Finset.card_union_add_card_inter (cliqueEdgeFinset S) (cliqueEdgeFinset T)
    rw [← cliqueEdgeFinset_inter, card_cliqueEdgeFinset, card_cliqueEdgeFinset,
      card_cliqueEdgeFinset] at huni
    omega
  rw [hpre, bernoulliHomMeasure_real_forall_mem_true, hcard]

/-- Complement symmetry of `erdosRenyiMeasure V p`: pushing forward by `G ↦ Gᶜ` flips the edge
density `p` to `1 - p`. -/
theorem erdosRenyiMeasure_map_compl (V : Type*) [Fintype V] (p : unitInterval) :
    (erdosRenyiMeasure V p).map Compl.compl = erdosRenyiMeasure V (unitInterval.symm p) := by
  have hm_compl : Measurable (Compl.compl : SimpleGraph V → SimpleGraph V) :=
    fun s _ ↦ (Set.toFinite _).measurableSet
  have hcomm : (Compl.compl : SimpleGraph V → SimpleGraph V) ∘ edgeBoolMeasurableEquiv V =
      edgeBoolMeasurableEquiv V ∘ flipConfig := by
    ext ω u v
    change ((edgeBoolEquiv V ω)ᶜ).Adj u v ↔ (edgeBoolEquiv V (flipConfig ω)).Adj u v
    rw [edgeBoolEquiv_flipConfig]
  rw [erdosRenyiMeasure, erdosRenyiMeasure,
    Measure.map_map hm_compl (edgeBoolMeasurableEquiv V).measurable, hcomm,
    ← Measure.map_map (edgeBoolMeasurableEquiv V).measurable measurable_flipConfig,
    map_flipConfig_bernoulliHomMeasure]

/-- Complement invariance of the fair Erdős–Rényi measure at `p = 1 / 2`. -/
theorem erdosRenyiMeasure_map_compl_half (V : Type*) [Fintype V] :
    (erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩).map Compl.compl =
      erdosRenyiMeasure V ⟨1 / 2, by norm_num⟩ := by
  have hsymm : unitInterval.symm (⟨1 / 2, by norm_num⟩ : unitInterval) = ⟨1 / 2, by norm_num⟩ := by
    apply Subtype.ext; rw [unitInterval.coe_symm_eq]; norm_num
  rw [erdosRenyiMeasure_map_compl, hsymm]

/-- Uniform counting formula for any set `A` of labeled simple graphs on `Fin n` under the fair
Erdős–Rényi measure `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩`. -/
theorem erdosRenyiMeasure_half_real_set (n : ℕ) (A : Set (SimpleGraph (Fin n))) :
    (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real A =
      (Nat.card A : ℝ) / (2 : ℝ) ^ n.choose 2 := by
  classical
  let ι := {e : Sym2 (Fin n) // ¬ e.IsDiag}
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  change (erdosRenyiMeasure (Fin n) half).real A = _
  let B : Finset (ι → Bool) := (edgeBoolEquiv (Fin n) ⁻¹' A).toFinset
  have hpre : edgeBoolEquiv (Fin n) ⁻¹' A = (B : Set (ι → Bool)) := by ext ω; simp [B]
  have hcardB : B.card = Nat.card A := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨edgeBoolEquiv (Fin n) ω, by simpa [B] using hω⟩
        invFun := fun ⟨G, hG⟩ ↦ ⟨(edgeBoolEquiv (Fin n)).symm G, by simpa [B] using hG⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext ((edgeBoolEquiv (Fin n)).left_inv ω)
        right_inv := fun ⟨G, _⟩ ↦ Subtype.ext ((edgeBoolEquiv (Fin n)).right_inv G) }
  have hcardι : Fintype.card ι = n.choose 2 := by
    simpa [ι, Fintype.card_fin] using Sym2.card_subtype_not_diag (α := Fin n)
  rw [erdosRenyiMeasure_real_apply, hpre, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_apply_finset]
  have hprod : ∀ ω : ι → Bool,
      (∏ e : ι, ((fun _ : ι ↦ half) e : ℝ) ^ (ω e).toNat *
        (1 - ((fun _ : ι ↦ half) e : ℝ)) ^ (1 - (ω e).toNat)) =
        ((2 : ℝ) ^ n.choose 2)⁻¹ := fun ω ↦ by
    have hfactor : ∀ e : ι, (half : ℝ) ^ (ω e).toNat * (1 - (half : ℝ)) ^ (1 - (ω e).toNat) =
        (2 : ℝ)⁻¹ := fun e ↦ by cases ω e <;> norm_num [half]
    simp_rw [hfactor, Finset.prod_const, Finset.card_univ, hcardι, inv_pow]
  rw [Finset.sum_congr rfl fun ω _ ↦ hprod ω, Finset.sum_const, nsmul_eq_mul, hcardB,
    div_eq_mul_inv]

/-- Uniform counting equivalence at `p = 1 / 2`: for every graph property `H`, the probability of
`{G | H G}` under `erdosRenyiMeasure (Fin n) ⟨1 / 2, _⟩` equals
`labeledGraphCount H n / 2 ^ n.choose 2`. -/
theorem erdosRenyiMeasure_half_real (H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) (n : ℕ) :
    (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real {G : SimpleGraph (Fin n) | H G} =
      (labeledGraphCount H n : ℝ) / (2 : ℝ) ^ n.choose 2 := by
  rw [erdosRenyiMeasure_half_real_set, labeledGraphCount_def]; rfl

end ProbabilityTheory

/-! ### 2. Bollobás–Erdős & Frieze Clique and Independence Number Asymptotics -/

namespace SimpleGraph

section CliqueAndIndepAsymptotics

open ProbabilityTheory

private lemma almostAll_mono_eventually {H₁ H₂ : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h₁ : AlmostAll H₁) (himp : ∀ᶠ n in atTop, ∀ G : SimpleGraph (Fin n), H₁ G → H₂ G) :
    AlmostAll H₂ := by
  rw [almostAll_iff] at h₁ ⊢
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds
    (himp.mono fun n hn ↦ by gcongr; exact labeledGraphCount_mono (hn ·))
    (Eventually.of_forall fun n ↦ by
      rw [div_le_one (by positivity)]
      exact_mod_cast labeledGraphCount_le_two_pow_choose_two H₂ n)

private lemma almostAll_of_erdosRenyi_tendsto_zero {H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop}
    (h : Tendsto (fun n ↦ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real {G | ¬ H G})
      atTop (nhds 0)) : AlmostAll H := by
  rw [almostAll_iff]
  refine (by simpa using tendsto_const_nhds.sub h : Tendsto
    (fun n ↦ 1 - (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real {G | ¬ H G})
    atTop (nhds 1)).congr fun n ↦ ?_
  rw [erdosRenyiMeasure_half_real (fun G ↦ ¬ H G) n]
  have hadd : (labeledGraphCount H n : ℝ) + (labeledGraphCount (fun G ↦ ¬ H G) n : ℝ) =
      (2 : ℝ) ^ n.choose 2 := by exact_mod_cast labeledGraphCount_add_not H n
  have hden : (2 : ℝ) ^ n.choose 2 ≠ 0 := by positivity
  field_simp [hden]; linarith

/-- Complement symmetry for `SimpleGraph.AlmostAll`: almost all labeled simple graphs satisfy
`H Gᶜ` if and only if almost all labeled simple graphs satisfy `H G`. -/
theorem almostAll_compl_iff (H : ∀ {n : ℕ}, SimpleGraph (Fin n) → Prop) :
    AlmostAll (fun G ↦ H Gᶜ) ↔ AlmostAll H := by
  have hprob : ∀ n,
      (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real {G : SimpleGraph (Fin n) | H Gᶜ} =
        (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real {G : SimpleGraph (Fin n) | H G} :=
    fun n ↦ by
      have hm : MeasurableSet {G : SimpleGraph (Fin n) | H G} := (Set.toFinite _).measurableSet
      have hm_c : Measurable (Compl.compl : SimpleGraph (Fin n) → SimpleGraph (Fin n)) :=
        fun s _ ↦ (Set.toFinite _).measurableSet
      rw [show {G : SimpleGraph (Fin n) | H Gᶜ} = Compl.compl ⁻¹' {G | H G} from rfl,
        measureReal_def, ← Measure.map_apply hm_c hm, erdosRenyiMeasure_map_compl_half,
        ← measureReal_def]
  simp only [almostAll_iff, ← erdosRenyiMeasure_half_real, hprob]

private lemma choose_two_cast_real (k : ℕ) :
    ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  cases k with
  | zero => norm_num
  | succ m =>
    have h2 : 2 * (m + 1).choose 2 = (m + 1) * m := by
      rw [Nat.choose_two_right, mul_comm]
      exact Nat.div_mul_cancel (Nat.even_mul_pred_self (m + 1)).two_dvd
    have h2r : (2 : ℝ) * ((m + 1).choose 2 : ℝ) = ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by
      exact_mod_cast h2
    push_cast at h2r ⊢; linarith

private lemma erdosRenyi_half_real_le_cliqueNum_le (n k : ℕ) :
    (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | k ≤ G.cliqueNum} ≤
      (n.choose k : ℝ) * (2 : ℝ) ^ (-(k.choose 2 : ℤ)) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsub : {G : SimpleGraph (Fin n) | k ≤ G.cliqueNum} ⊆
      ⋃ S ∈ K, {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} := fun G hG ↦ by
    obtain ⟨C, hC⟩ := G.exists_isNClique_cliqueNum
    obtain ⟨S, hSC, hScard⟩ := Finset.exists_subset_card_eq (hG.trans hC.card_eq.symm.le)
    exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩)
      (hC.isClique.subset hSC)
  calc
    (erdosRenyiMeasure (Fin n) half).real {G : SimpleGraph (Fin n) | k ≤ G.cliqueNum}
      ≤ (erdosRenyiMeasure (Fin n) half).real
          (⋃ S ∈ K, {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ K, (erdosRenyiMeasure (Fin n) half).real
          {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} :=
        measureReal_biUnion_finset_le K _
    _ = ∑ _ ∈ K, (2 : ℝ) ^ (-(k.choose 2 : ℤ)) := Finset.sum_congr rfl fun S hS ↦ by
        rw [erdosRenyiMeasure_real_isClique, (Finset.mem_powersetCard.mp hS).2]
        rw [show (half : ℝ) = (2 : ℝ)⁻¹ by norm_num [half], inv_pow, ← zpow_natCast, zpow_neg]
    _ = (n.choose k : ℝ) * (2 : ℝ) ^ (-(k.choose 2 : ℤ)) := by simp [K, Finset.card_powersetCard]

private lemma two_rpow_log_div_log_two {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    (2 : ℝ) ^ (c * Real.log n / Real.log 2) = (n : ℝ) ^ c := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), Real.rpow_def_of_pos hn_pos]
  congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']

private lemma tendsto_two_div_log_two_mul_log :
    Tendsto (fun n : ℕ ↦ 2 / Real.log 2 * Real.log n) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop
    (div_pos (by norm_num) (Real.log_pos (by norm_num)))

/-- **Bollobás–Erdős first-moment upper bound**: for every `ε > 0`, almost all labeled simple
graphs on `n` vertices have clique number at most `(1 + ε) * (2 / Real.log 2 * Real.log n)`. -/
theorem almostAll_cliqueNum_le (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦ (G.cliqueNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) := by
  refine almostAll_of_erdosRenyi_tendsto_zero ?_
  let L : ℕ → ℝ := fun n ↦ (1 + ε) * (2 / Real.log 2 * Real.log n)
  let k : ℕ → ℕ := fun n ↦ ⌊L n⌋₊ + 1
  have hlim_env : Tendsto (fun n : ℕ ↦ Real.sqrt 2 * (n : ℝ) ^ (-ε)) atTop (nhds 0) := by
    have hpow := (tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero, Function.comp_apply] using
      (tendsto_const_nhds (x := Real.sqrt 2)).mul hpow
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim_env
  filter_upwards [eventually_ge_atTop 2, hlim_env.eventually (Iic_mem_nhds zero_lt_one)]
    with n hn2 hle1
  have hn1 : 1 ≤ n := by omega
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL_nonneg : 0 ≤ L n := by
    have h1 := Real.log_nonneg hn1R; have h2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    positivity
  have hsub : {G : SimpleGraph (Fin n) | ¬ (G.cliqueNum : ℝ) ≤ L n} ⊆
      {G : SimpleGraph (Fin n) | k n ≤ G.cliqueNum} := fun G hG ↦
    Nat.succ_le_of_lt ((Nat.floor_lt hL_nonneg).mpr (lt_of_not_ge hG))
  have hk_gt : L n < (k n : ℝ) := by dsimp only [k]; push_cast; exact Nat.lt_floor_add_one (L n)
  have hbase_bound : (n : ℝ) * (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2)) ≤
      Real.sqrt 2 * (n : ℝ) ^ (-ε) := by
    have hexp : -(1 / 2 : ℝ) + (1 + ε) * Real.log n / Real.log 2 ≤ ((k n : ℝ) - 1) / 2 := by
      have : L n / 2 = (1 + ε) * Real.log n / Real.log 2 := by dsimp only [L]; ring
      linarith
    have hpow_gt : (2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 + ε) ≤
        (2 : ℝ) ^ (((k n : ℝ) - 1) / 2) := by
      rw [← two_rpow_log_div_log_two hn1, ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    have hinv_le : (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2)) ≤ Real.sqrt 2 * (n : ℝ) ^ (-(1 + ε)) := by
      rw [Real.rpow_neg (by norm_num), inv_le_iff_one_le_mul₀ (by positivity)]
      have h12 : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add (by norm_num)]; norm_num
      have hne : (n : ℝ) ^ (-(1 + ε)) * (n : ℝ) ^ (1 + ε) = 1 := by
        rw [← Real.rpow_add hn_pos]; norm_num
      calc (1 : ℝ) = (Real.sqrt 2 * (n : ℝ) ^ (-(1 + ε))) *
            ((2 : ℝ) ^ (-(1 / 2 : ℝ)) * (n : ℝ) ^ (1 + ε)) := by
              rw [Real.sqrt_eq_rpow]; nlinarith [h12, hne]
        _ ≤ (Real.sqrt 2 * (n : ℝ) ^ (-(1 + ε))) * (2 : ℝ) ^ (((k n : ℝ) - 1) / 2) :=
            mul_le_mul_of_nonneg_left hpow_gt (by positivity)
    calc (n : ℝ) * (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2))
        ≤ (n : ℝ) * (Real.sqrt 2 * (n : ℝ) ^ (-(1 + ε))) :=
            mul_le_mul_of_nonneg_left hinv_le (Nat.cast_nonneg n)
      _ = Real.sqrt 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-(1 + ε))) := by rw [Real.rpow_one]; ring
      _ = Real.sqrt 2 * (n : ℝ) ^ (-ε) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hpow_rewrite : (n : ℝ) ^ k n * (2 : ℝ) ^ (-((k n).choose 2 : ℤ)) =
      ((n : ℝ) * (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2))) ^ k n := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) (k n), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_intCast]
    congr 2; rw [Int.cast_neg, Int.cast_natCast, choose_two_cast_real]; ring
  calc (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
        {G : SimpleGraph (Fin n) | ¬ (G.cliqueNum : ℝ) ≤ L n}
      ≤ (erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩).real
          {G : SimpleGraph (Fin n) | k n ≤ G.cliqueNum} :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (n.choose (k n) : ℝ) * (2 : ℝ) ^ (-((k n).choose 2 : ℤ)) :=
        erdosRenyi_half_real_le_cliqueNum_le n (k n)
    _ ≤ (n : ℝ) ^ k n * (2 : ℝ) ^ (-((k n).choose 2 : ℤ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n (k n)) (by positivity)
    _ = ((n : ℝ) * (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2))) ^ k n := hpow_rewrite
    _ ≤ (n : ℝ) * (2 : ℝ) ^ (-(((k n : ℝ) - 1) / 2)) :=
        pow_le_of_le_one (by positivity) (hbase_bound.trans hle1) (Nat.succ_ne_zero _)
    _ ≤ Real.sqrt 2 * (n : ℝ) ^ (-ε) := hbase_bound

private lemma cliqueFinset_card_eq_sum_indicator {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    (#(G.cliqueFinset k) : ℝ) =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ({G' : SimpleGraph (Fin n) | G'.IsClique (S : Set (Fin n))} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G := by
  classical
  have heq : G.cliqueFinset k = ((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun S : Finset (Fin n) ↦ G.IsClique (S : Set (Fin n))) := by
    ext S
    simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_filter, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, and_comm]
  rw [heq, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  by_cases hS : G.IsClique (S : Set (Fin n)) <;> simp [hS]

private lemma card_filter_inter_card_eq (n k : ℕ) {S : Finset (Fin n)} (hS : S.card = k)
    {j : ℕ} (hj : j ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun T ↦ (S ∩ T).card = j)).card =
      k.choose j * (n - k).choose (k - j) := by
  have hinter_eq : ∀ {A B : Finset (Fin n)}, A ⊆ S → B ⊆ Finset.univ \ S →
      S ∩ (A ∪ B) = A ∧ (A ∪ B) \ S = B := fun hAS hBS ↦ ⟨by
    ext x; simp only [Finset.mem_inter, Finset.mem_union]
    exact ⟨fun ⟨hxS, hx⟩ ↦ hx.elim id fun hxB ↦ False.elim ((Finset.mem_sdiff.mp (hBS hxB)).2 hxS),
      fun hxA ↦ ⟨hAS hxA, Or.inl hxA⟩⟩, by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨hx, hxS⟩ ↦ hx.elim (fun hxA ↦ False.elim (hxS (hAS hxA))) id,
      fun hxB ↦ ⟨Or.inr hxB, (Finset.mem_sdiff.mp (hBS hxB)).2⟩⟩⟩
  have hbij : (((Finset.univ : Finset (Fin n)).powersetCard k).filter
        (fun T ↦ (S ∩ T).card = j)).card =
      ((S.powersetCard j) ×ˢ ((Finset.univ \ S).powersetCard (k - j))).card := by
    refine (Finset.card_bij (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_).symm
    · rintro ⟨A, B⟩ hp
      rcases Finset.mem_product.mp hp with ⟨hA, hB⟩
      rcases Finset.mem_powersetCard.mp hA with ⟨hAS, hAc⟩
      rcases Finset.mem_powersetCard.mp hB with ⟨hBS, hBc⟩
      have hdisj : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB ↦
        (Finset.mem_sdiff.mp (hBS hxB)).2 (hAS hxA)
      rw [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_union_of_disjoint hdisj,
        hAc, hBc, (hinter_eq hAS hBS).1]
      exact ⟨⟨Finset.subset_univ _, by omega⟩, hAc⟩
    · rintro ⟨A₁, B₁⟩ hp₁ ⟨A₂, B₂⟩ hp₂ heq
      have h₁ := hinter_eq (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).1).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₁).2).1
      have h₂ := hinter_eq (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).1).1
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp hp₂).2).1
      exact Prod.ext (by rw [← h₁.1, ← h₂.1, heq]) (by rw [← h₁.2, ← h₂.2, heq])
    · intro T hT; rcases Finset.mem_filter.mp hT with ⟨hTK, hST⟩
      refine ⟨(S ∩ T, T \ S), Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.inter_subset_left, hST⟩, Finset.mem_powersetCard.mpr
        ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) le_rfl, ?_⟩⟩, ?_⟩
      · dsimp only; have hp := Finset.card_sdiff_add_card_inter T S
        rw [Finset.inter_comm T S, hST, (Finset.mem_powersetCard.mp hTK).2] at hp; omega
      · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  rw [hbij, Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
    Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]

private lemma cliqueCount_first_moment (n k : ℕ) :
    let μ := erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩
    ∫ G, (by classical exact (#(G.cliqueFinset k) : ℝ)) ∂μ =
      (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k.choose 2) := by
  classical
  intro μ
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  have hfun : (fun G : SimpleGraph (Fin n) ↦ (#(G.cliqueFinset k) : ℝ)) =
      fun G ↦ ∑ S ∈ K,
        ({G' : SimpleGraph (Fin n) | G'.IsClique (S : Set (Fin n))} :
          Set (SimpleGraph (Fin n))).indicator (1 : SimpleGraph (Fin n) → ℝ) G :=
    funext fun G ↦ cliqueFinset_card_eq_sum_indicator G
  rw [hfun, PaperLib.ProbabilityTheory.integral_sum_indicator_one μ K _
    fun _ _ ↦ (Set.toFinite _).measurableSet]
  have hterm : ∀ S ∈ K, μ.real {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} =
      (1 / 2 : ℝ) ^ k.choose 2 := fun S hS ↦ by
    rw [erdosRenyiMeasure_real_isClique, (Finset.mem_powersetCard.mp hS).2]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  simp [K, Finset.card_powersetCard]

private lemma cliqueCount_second_moment_ratio {n k : ℕ} (hk : k ≤ n) :
    let μ := erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩
    let X : SimpleGraph (Fin n) → ℝ := fun G ↦ by classical exact (#(G.cliqueFinset k) : ℝ)
    (∫ G, X G ^ 2 ∂μ) / (∫ G, X G ∂μ) ^ 2 =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j * (n - k).choose (k - j) : ℝ) / (n.choose k : ℝ)) *
          (2 : ℝ) ^ j.choose 2 := by
  classical
  intro μ X
  let half : unitInterval := ⟨1 / 2, by norm_num⟩
  let K : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard k
  let C : Finset (Fin n) → Set (SimpleGraph (Fin n)) := fun S ↦ {G | G.IsClique (S : Set (Fin n))}
  have hX_sq : (fun G ↦ X G ^ 2) = fun G ↦ (∑ S ∈ K, (C S).indicator 1 G) ^ 2 := by
    ext G; dsimp only [X]; rw [cliqueFinset_card_eq_sum_indicator G]
  have hterm : ∀ S ∈ K, ∀ T ∈ K,
      μ.real (C S ∩ C T) = ((1 / 2 : ℝ) ^ k.choose 2) ^ 2 * (2 : ℝ) ^ (S ∩ T).card.choose 2 := by
    intro S hS T hT
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hTcard : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hST_le : (S ∩ T).card.choose 2 ≤ k.choose 2 + k.choose 2 :=
      (hScard ▸ Nat.choose_le_choose 2 (Finset.card_le_card Finset.inter_subset_left)).trans
        (Nat.le_add_right _ _)
    have hprob := erdosRenyiMeasure_real_inter_isClique (Fin n) half S T
    change μ.real (C S ∩ C T) = _
    rw [show C S ∩ C T = {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n)) ∧
        G.IsClique (T : Set (Fin n))} from rfl, hprob, hScard, hTcard]
    have h2ne : (2 : ℝ) ^ (k.choose 2 + k.choose 2) ≠ 0 := by positivity
    have h2ne' : (2 : ℝ) ^ (k.choose 2 + k.choose 2 - (S ∩ T).card.choose 2) ≠ 0 := by positivity
    rw [show (half : ℝ) = 1 / 2 by norm_num [half], one_div, ← pow_mul, mul_two, inv_pow, inv_pow]
    field_simp [h2ne, h2ne']; rw [← pow_add, Nat.sub_add_cancel hST_le]
  have hsum_inner : ∀ S ∈ K,
      (∑ T ∈ K, (2 : ℝ) ^ (S ∩ T).card.choose 2) =
        ∑ j ∈ Finset.range (k + 1),
          (k.choose j * (n - k).choose (k - j) : ℝ) * (2 : ℝ) ^ j.choose 2 := fun S hS ↦ by
    have hScard : S.card = k := (Finset.mem_powersetCard.mp hS).2
    have hmaps : ∀ T ∈ K, (S ∩ T).card ∈ Finset.range (k + 1) := fun T _ ↦
      Finset.mem_range.mpr
        (Nat.lt_succ_of_le ((Finset.card_le_card Finset.inter_subset_left).trans_eq hScard))
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hconst : ∑ T ∈ Finset.filter (fun T ↦ (S ∩ T).card = j) K,
          (2 : ℝ) ^ (S ∩ T).card.choose 2 =
        ∑ _ ∈ Finset.filter (fun T ↦ (S ∩ T).card = j) K, (2 : ℝ) ^ j.choose 2 :=
      Finset.sum_congr rfl fun T hT ↦ by rw [(Finset.mem_filter.mp hT).2]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_inter_card_eq n k hScard hj_le]
    push_cast; rfl
  have hE2_final : ∫ G, X G ^ 2 ∂μ = (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k.choose 2) ^ 2 *
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j * (n - k).choose (k - j) : ℝ) * (2 : ℝ) ^ j.choose 2 := by
    rw [hX_sq, integral_sq_sum_indicator_one μ K C fun _ _ ↦ (Set.toFinite _).measurableSet]
    have h1 : (∑ S ∈ K, ∑ T ∈ K, μ.real (C S ∩ C T)) =
        ∑ _ ∈ K, ((1 / 2 : ℝ) ^ k.choose 2) ^ 2 * ∑ j ∈ Finset.range (k + 1),
          (k.choose j * (n - k).choose (k - j) : ℝ) * (2 : ℝ) ^ j.choose 2 :=
      Finset.sum_congr rfl fun S hS ↦ by
        rw [← hsum_inner S hS, Finset.mul_sum]
        exact Finset.sum_congr rfl fun T hT ↦ hterm S hS T hT
    rw [h1, Finset.sum_const, nsmul_eq_mul]
    simp only [K, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; ring
  have hE1 : ∫ G, X G ∂μ = (n.choose k : ℝ) * ((1 / 2 : ℝ) ^ k.choose 2) :=
    cliqueCount_first_moment n k
  have h1 : (n.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk).ne'
  have h2 : ((1 / 2 : ℝ) ^ k.choose 2) ^ 2 ≠ 0 := by positivity
  rw [hE2_final, hE1, mul_pow, div_eq_mul_inv, mul_right_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_; field_simp [h1, h2]

private lemma choose_sub_div_choose_le {n k j : ℕ} (hj : j ≤ k) (hkn : k < n) :
    ((n - k).choose (k - j) : ℝ) / (n.choose k : ℝ) ≤ ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ j := by
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
  have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
  rw [div_pow, div_le_div_iff₀ hch_pos (pow_pos hnk_pos j)]
  have hnat : (n - k).choose (k - j) * (n - k) ^ j ≤ n.choose k * k ^ j := by
    refine Nat.le_of_mul_le_mul_right ?_ (Nat.factorial_pos k)
    have h1 : (n - k).choose (k - j) * (k - j).factorial = (n - k).descFactorial (k - j) := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : n.choose k * k.factorial = n.descFactorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h3 : (k - j).factorial * k.descFactorial j = k.factorial := by
      have hm := Nat.descFactorial_mul_descFactorial (k := j) (m := k) (n := k) hj
      rwa [Nat.descFactorial_self, Nat.descFactorial_self] at hm
    have h4 : (n - (k - j)).descFactorial j * n.descFactorial (k - j) = n.descFactorial k := by
      have hm := Nat.descFactorial_mul_descFactorial (k := k - j) (m := k) (n := n) (Nat.sub_le k j)
      rwa [show k - (k - j) = j by omega] at hm
    have hpow_df : (n - k) ^ j ≤ (n - (k - j)).descFactorial j := by
      have hp := Nat.pow_sub_le_descFactorial (n - (k - j)) j
      rw [show n - (k - j) + 1 - j = n - k + 1 by omega] at hp
      exact (Nat.pow_le_pow_left (Nat.le_succ (n - k)) j).trans hp
    calc
      ((n - k).choose (k - j) * (n - k) ^ j) * k.factorial
        = (n - k).descFactorial (k - j) * k.descFactorial j * (n - k) ^ j := by
            rw [← h3, ← h1]; ring
      _ ≤ n.descFactorial (k - j) * k ^ j * (n - (k - j)).descFactorial j :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.descFactorial_le (k - j) (Nat.sub_le n k))
              (Nat.descFactorial_le_pow k j)) hpow_df
      _ = (n.choose k * k ^ j) * k.factorial := by
            rw [mul_assoc, mul_comm (k ^ j), ← mul_assoc, mul_comm (n.descFactorial (k - j)),
              h4, ← h2]
            ring
  have hnatR : ((n - k).choose (k - j) : ℝ) * ((n - k : ℕ) : ℝ) ^ j ≤
      (n.choose k : ℝ) * (k : ℝ) ^ j := by exact_mod_cast hnat
  linarith

private lemma choose_le_exp_div_pow {k j : ℕ} (hj : 1 ≤ j) :
    (k.choose j : ℝ) ≤ (Real.exp 1 * (k : ℝ) / (j : ℝ)) ^ j := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hexp_term : (j : ℝ) ^ j / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) :=
    (Finset.single_le_sum (fun i _ ↦ by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_self j))).trans
      (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ)) (j + 1))
  calc
    (k.choose j : ℝ) ≤ (k : ℝ) ^ j / (j.factorial : ℝ) := Nat.choose_le_pow_div j k
    _ = ((k : ℝ) / (j : ℝ)) ^ j * ((j : ℝ) ^ j / (j.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hj_pos.ne']
    _ ≤ ((k : ℝ) / (j : ℝ)) ^ j * (Real.exp 1) ^ j := by
        rw [← Real.exp_nat_mul, mul_one]; exact mul_le_mul_of_nonneg_left hexp_term (by positivity)
    _ = (Real.exp 1 * (k : ℝ) / (j : ℝ)) ^ j := by rw [← mul_pow]; congr 1; ring

private lemma two_rpow_sub_half_div_le {j k : ℕ} (hj2 : 2 ≤ j) (hjk : j ≤ k) :
    (2 : ℝ) ^ (((j : ℝ) - 1) / 2) / (j : ℝ) ≤
      max 1 ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) / (k : ℝ)) := by
  rcases eq_or_lt_of_le hj2 with rfl | hj3
  · refine le_max_of_le_left ?_
    have hsq : ((2 : ℝ) ^ (((2 : ℝ) - 1) / 2) / (2 : ℝ)) ^ 2 ≤ (1 : ℝ) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast ((2 : ℝ) ^ _) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) zero_le_one hsq
  · refine le_max_of_le_right ?_
    have hj3' : 3 ≤ j := hj3
    induction k, hjk using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih =>
      refine ih.trans ?_
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hm1_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep : (((m + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ) := by
        have hsq : (((m + 1 : ℕ) : ℝ)) ^ 2 ≤ ((2 : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul (by norm_num)]
          norm_num; have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (hj3'.trans hm)
          nlinarith
        exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
      rw [div_le_div_iff₀ hm_pos hm1_pos]
      calc
        (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * ((m + 1 : ℕ) : ℝ)
          ≤ (2 : ℝ) ^ (((m : ℝ) - 1) / 2) * ((2 : ℝ) ^ (1 / 2 : ℝ) * (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 : ℝ) ^ ((((m + 1 : ℕ) : ℝ) - 1) / 2) * (m : ℝ) := by
            rw [← mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; push_cast; ring

private lemma vandermonde_choose_sum {n k : ℕ} (hk : k ≤ n) :
    ∑ j ∈ Finset.range (k + 1), k.choose j * (n - k).choose (k - j) = n.choose k := by
  have hadd := Nat.add_choose_eq k (n - k) k
  rw [Nat.add_sub_of_le hk, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hadd
  exact hadd.symm

private lemma geom_half_sum_le_two (m : ℕ) :
    ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) ≤ 2 := by
  have heq : ∑ i ∈ Finset.range m, ((1 / 2 : ℝ) ^ i) = 2 - 2 * (1 / 2 : ℝ) ^ m := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [heq]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) m]

private lemma sum_Icc_two_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (k : ℕ) :
    ∑ j ∈ Finset.Icc 2 k, r ^ j ≤ 2 * r ^ 2 := by
  have hshift : ∑ j ∈ Finset.Icc 2 k, r ^ j = ∑ i ∈ Finset.range (k - 1), r ^ (i + 2) :=
    Finset.sum_nbij' (· - 2) (· + 2)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun i hi ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hi; omega))
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun i _ ↦ by omega)
      (fun j hj ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hj).1])
  rw [hshift]
  calc
    ∑ i ∈ Finset.range (k - 1), r ^ (i + 2)
      = r ^ 2 * ∑ i ∈ Finset.range (k - 1), r ^ i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_add]; ring
    _ ≤ r ^ 2 * ∑ i ∈ Finset.range (k - 1), (1 / 2 : ℝ) ^ i :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ hr0 hr i)
            (sq_nonneg r)
    _ ≤ r ^ 2 * 2 := mul_le_mul_of_nonneg_left (geom_half_sum_le_two (k - 1)) (sq_nonneg r)
    _ = 2 * r ^ 2 := by ring

private lemma cliqueCount_ratio_sub_one_le {n k : ℕ} (hk2 : 2 ≤ k) (hkn : k < n) :
    let μ := erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩
    let X : SimpleGraph (Fin n) → ℝ := fun G ↦ by classical exact (#(G.cliqueFinset k) : ℝ)
    let r : ℝ := (Real.exp 1 * (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ)) *
      max 1 ((2 : ℝ) ^ (((k : ℝ) - 1) / 2) / (k : ℝ))
    r ≤ 1 / 2 → (∫ G, X G ^ 2 ∂μ) / (∫ G, X G ∂μ) ^ 2 - 1 ≤ 2 * r ^ 2 := by
  intro μ X r hr
  have hratio := cliqueCount_second_moment_ratio hkn.le
  change (∫ G, X G ^ 2 ∂μ) / (∫ G, X G ∂μ) ^ 2 = _ at hratio
  have hsplit : Finset.range (k + 1) = insert 0 (insert 1 (Finset.Icc 2 k)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have hj0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 k) := by simp
  have hj1 : (1 : ℕ) ∉ Finset.Icc 2 k := by simp
  have hvand :
      ((k.choose 0 * (n - k).choose (k - 0) : ℝ) / (n.choose k : ℝ)) * (2 : ℝ) ^ (0 : ℕ).choose 2 +
        ((k.choose 1 * (n - k).choose (k - 1) : ℝ) / (n.choose k : ℝ)) *
          (2 : ℝ) ^ (1 : ℕ).choose 2 ≤ 1 := by
    have hv : k.choose 0 * (n - k).choose (k - 0) + k.choose 1 * (n - k).choose (k - 1) ≤
        n.choose k := by
      rw [← vandermonde_choose_sum hkn.le, hsplit, Finset.sum_insert hj0, Finset.sum_insert hj1]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    have hch_pos : (0 : ℝ) < (n.choose k : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    rw [show (0 : ℕ).choose 2 = 0 by decide, show (1 : ℕ).choose 2 = 0 by decide, pow_zero,
      mul_one, mul_one, ← add_div, div_le_one hch_pos]
    exact_mod_cast hv
  have hterm_le : ∀ j ∈ Finset.Icc 2 k,
      ((k.choose j * (n - k).choose (k - j) : ℝ) / (n.choose k : ℝ)) * (2 : ℝ) ^ j.choose 2 ≤
        r ^ j := by
    intro j hj; rcases Finset.mem_Icc.mp hj with ⟨hj2, hjk⟩
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (by omega : 0 < j)
    have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k)
    have hpow2 : (2 : ℝ) ^ j.choose 2 = ((2 : ℝ) ^ (((j : ℝ) - 1) / 2)) ^ j := by
      rw [← Real.rpow_natCast _ j, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast _ (j.choose 2)]
      congr 1; rw [choose_two_cast_real]; ring
    have hr_j : (Real.exp 1 * (k : ℝ) / (j : ℝ)) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) *
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) ≤ r := by
      rw [show (Real.exp 1 * (k : ℝ) / (j : ℝ)) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) *
          (2 : ℝ) ^ (((j : ℝ) - 1) / 2) =
          (Real.exp 1 * (k : ℝ) ^ 2 / ((n - k : ℕ) : ℝ)) *
            ((2 : ℝ) ^ (((j : ℝ) - 1) / 2) / (j : ℝ)) by field_simp [hj_pos.ne', hnk_pos.ne']]
      exact mul_le_mul_of_nonneg_left (two_rpow_sub_half_div_le hj2 hjk) (by positivity)
    have h1 := choose_le_exp_div_pow (k := k) (by omega : 1 ≤ j)
    have h2 := choose_sub_div_choose_le hjk hkn
    calc
      ((k.choose j * (n - k).choose (k - j) : ℝ) / (n.choose k : ℝ)) * (2 : ℝ) ^ j.choose 2
        = (k.choose j : ℝ) * (((n - k).choose (k - j) : ℝ) / (n.choose k : ℝ)) *
            ((2 : ℝ) ^ (((j : ℝ) - 1) / 2)) ^ j := by rw [hpow2]; ring
      _ ≤ (Real.exp 1 * (k : ℝ) / (j : ℝ)) ^ j * ((k : ℝ) / ((n - k : ℕ) : ℝ)) ^ j *
            ((2 : ℝ) ^ (((j : ℝ) - 1) / 2)) ^ j := by gcongr
      _ = ((Real.exp 1 * (k : ℝ) / (j : ℝ)) * ((k : ℝ) / ((n - k : ℕ) : ℝ)) *
            (2 : ℝ) ^ (((j : ℝ) - 1) / 2)) ^ j := by rw [← mul_pow, ← mul_pow]
      _ ≤ r ^ j := pow_le_pow_left₀ (by positivity) hr_j j
  rw [hratio, hsplit, Finset.sum_insert hj0, Finset.sum_insert hj1, ← add_assoc]
  linarith [Finset.sum_le_sum hterm_le, sum_Icc_two_pow_le (by positivity) hr k]

private lemma tendsto_log_pow_div_nat (p : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ p / (n : ℝ) ^ r) atTop (nhds 0) := by
  have hrp : 0 < r / ((p + 1 : ℕ) : ℝ) := div_pos hr (by positivity)
  have hdiv : Tendsto (fun n : ℕ ↦ Real.log n / (n : ℝ) ^ (r / ((p + 1 : ℕ) : ℝ)))
      atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hrp).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hrem : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(r / ((p + 1 : ℕ) : ℝ)))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hrp).comp tendsto_natCast_atTop_atTop
  have hprod : Tendsto (fun n : ℕ ↦
      (Real.log n / (n : ℝ) ^ (r / ((p + 1 : ℕ) : ℝ))) ^ p *
        (n : ℝ) ^ (-(r / ((p + 1 : ℕ) : ℝ)))) atTop (nhds 0) := by
    rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa using hrem
    · simpa [zero_pow hp.ne'] using (hdiv.pow p).mul hrem
  refine hprod.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) := by positivity
  have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hexp : -(r / ((p + 1 : ℕ) : ℝ) * (p : ℝ)) + -(r / ((p + 1 : ℕ) : ℝ)) = -r := by
    field_simp [hp1]; push_cast; ring
  calc
    (Real.log n / (n : ℝ) ^ (r / ((p + 1 : ℕ) : ℝ))) ^ p * (n : ℝ) ^ (-(r / ((p + 1 : ℕ) : ℝ)))
      = (Real.log n) ^ p *
          ((n : ℝ) ^ (-(r / ((p + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (n : ℝ) ^ (-(r / ((p + 1 : ℕ) : ℝ)))) := by
          rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast ((n : ℝ) ^ _) p,
            ← Real.rpow_mul hn.le, ← Real.rpow_neg hn.le, mul_assoc]
    _ = (Real.log n) ^ p / (n : ℝ) ^ r := by
          rw [← Real.rpow_add hn, hexp, Real.rpow_neg hn.le, div_eq_mul_inv]

private lemma tendsto_second_moment_ratio_base {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    let L : ℕ → ℝ := fun n ↦ (1 - δ) * (2 / Real.log 2 * Real.log n)
    let k : ℕ → ℕ := fun n ↦ ⌊L n⌋₊
    let r : ℕ → ℝ := fun n ↦ (Real.exp 1 * (k n : ℝ) ^ 2 / ((n - k n : ℕ) : ℝ)) *
      max 1 ((2 : ℝ) ^ (((k n : ℝ) - 1) / 2) / (k n : ℝ))
    (∀ᶠ n : ℕ in atTop, 2 ≤ k n) ∧ (∀ᶠ n : ℕ in atTop, 2 * k n ≤ n) ∧
      Tendsto r atTop (nhds 0) := by
  intro L k r
  have hk2_ev : ∀ᶠ n : ℕ in atTop, 2 ≤ k n :=
    (tendsto_nat_floor_atTop.comp
      (tendsto_two_div_log_two_mul_log.const_mul_atTop (sub_pos.mpr hδ1))).eventually_ge_atTop 2
  have hL_nn_of : ∀ {n : ℕ}, 1 ≤ n → 0 ≤ L n := fun {n} hn1 ↦ by
    have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have h1 := Real.log_nonneg hn1R; have h2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    have h3 := sub_nonneg.mpr hδ1.le; positivity
  have hk_le_half_n : ∀ᶠ n : ℕ in atTop, 2 * k n ≤ n := by
    have hL_div : Tendsto (fun n : ℕ ↦ (1 - δ) * (2 / Real.log 2) * (Real.log n / (n : ℝ)))
        atTop (nhds 0) := by
      simpa using (tendsto_log_pow_div_nat 1 zero_lt_one).const_mul ((1 - δ) * (2 / Real.log 2))
    filter_upwards [eventually_ge_atTop 2,
      hL_div.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with n hn2 hq
    have hk_le_L : (k n : ℝ) ≤ L n := Nat.floor_le (hL_nn_of (by omega))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hdiv_le : (2 : ℝ) * L n / (n : ℝ) ≤ 1 / 2 := by
      rw [show (2 : ℝ) * L n / (n : ℝ) =
          2 * ((1 - δ) * (2 / Real.log 2) * (Real.log n / (n : ℝ))) by dsimp only [L]; ring]
      linarith
    have h1 : (2 : ℝ) * L n ≤ (n : ℝ) / 2 := by rw [div_le_iff₀ hn_pos] at hdiv_le; linarith
    exact_mod_cast (by linarith : (2 * k n : ℝ) ≤ (n : ℝ))
  refine ⟨hk2_ev, hk_le_half_n, ?_⟩
  let c₁ : ℝ := 2 * Real.exp 1 * ((1 - δ) * (2 / Real.log 2)) ^ 2
  let c₂ : ℝ := 2 * Real.exp 1 * ((1 - δ) * (2 / Real.log 2))
  have h1_lim : Tendsto (fun n : ℕ ↦ c₁ * ((Real.log n) ^ 2 / (n : ℝ))) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_nat 2 zero_lt_one).const_mul c₁
  have h2_lim : Tendsto (fun n : ℕ ↦ c₂ * (Real.log n / (n : ℝ) ^ δ)) atTop (nhds 0) := by
    simpa using (tendsto_log_pow_div_nat 1 hδ0).const_mul c₂
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by dsimp only [r]; positivity) ?_
    (by simpa using h1_lim.max h2_lim)
  filter_upwards [eventually_ge_atTop 2, hk2_ev, hk_le_half_n] with n hn2 hk2 h2kn
  have hn1 : 1 ≤ n := by omega
  have hnk_ge : (n : ℝ) / 2 ≤ ((n - k n : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    have : (2 : ℝ) * (k n : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2kn
    linarith
  have hnk_pos : (0 : ℝ) < ((n - k n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - k n)
  have hk_le_L : (k n : ℝ) ≤ L n := Nat.floor_le (hL_nn_of hn1)
  have hpow_le : (2 : ℝ) ^ (((k n : ℝ) - 1) / 2) ≤ (n : ℝ) ^ (1 - δ) := by
    have hexp : ((k n : ℝ) - 1) / 2 ≤ (1 - δ) * Real.log n / Real.log 2 := by
      have : L n / 2 = (1 - δ) * Real.log n / Real.log 2 := by dsimp only [L]; ring
      linarith
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
      (two_rpow_log_div_log_two hn1 (1 - δ))
  have hb1 : Real.exp 1 * (k n : ℝ) ^ 2 / ((n - k n : ℕ) : ℝ) ≤
      c₁ * ((Real.log n) ^ 2 / (n : ℝ)) := by
    have hk_sq : (k n : ℝ) ^ 2 ≤ ((1 - δ) * (2 / Real.log 2) * Real.log n) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (by simpa [L, mul_assoc] using hk_le_L) 2
    refine (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hk_sq (by positivity))
      (by positivity) hnk_ge).trans_eq ?_
    dsimp only [c₁]; ring
  have hb2 : (Real.exp 1 * (k n : ℝ) ^ 2 / ((n - k n : ℕ) : ℝ)) *
        ((2 : ℝ) ^ (((k n : ℝ) - 1) / 2) / (k n : ℝ)) ≤ c₂ * (Real.log n / (n : ℝ) ^ δ) := by
    have hk_ne : (k n : ℝ) ≠ 0 := by exact_mod_cast (by omega : k n ≠ 0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnum : Real.exp 1 * (k n : ℝ) * (2 : ℝ) ^ (((k n : ℝ) - 1) / 2) ≤
        Real.exp 1 * ((1 - δ) * (2 / Real.log 2) * Real.log n) * (n : ℝ) ^ (1 - δ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (by simpa [L, mul_assoc] using hk_le_L) (by positivity))
        hpow_le (by positivity) (by positivity)
    have hn_pow : (n : ℝ) ^ (1 - δ) / (n : ℝ) = ((n : ℝ) ^ δ)⁻¹ := by
      rw [sub_eq_add_neg, Real.rpow_add hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]
      field_simp [hn_pos.ne']
    rw [show (Real.exp 1 * (k n : ℝ) ^ 2 / ((n - k n : ℕ) : ℝ)) *
          ((2 : ℝ) ^ (((k n : ℝ) - 1) / 2) / (k n : ℝ)) =
        Real.exp 1 * (k n : ℝ) * (2 : ℝ) ^ (((k n : ℝ) - 1) / 2) / ((n - k n : ℕ) : ℝ) by
      field_simp [hk_ne, hnk_pos.ne']]
    refine (div_le_div₀ (by positivity) hnum (by positivity) hnk_ge).trans_eq ?_
    rw [show Real.exp 1 * ((1 - δ) * (2 / Real.log 2) * Real.log n) * (n : ℝ) ^ (1 - δ) /
        ((n : ℝ) / 2) = 2 * Real.exp 1 * ((1 - δ) * (2 / Real.log 2)) * Real.log n *
          ((n : ℝ) ^ (1 - δ) / (n : ℝ)) by ring, hn_pow]
    dsimp only [c₂]; ring
  dsimp only [r]; rw [mul_max_of_nonneg _ _ (by positivity), mul_one]; exact max_le_max hb1 hb2

private lemma almostAll_le_cliqueNum_sub {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    AlmostAll (fun {n} G ↦
      ((⌊(1 - δ) * (2 / Real.log 2 * Real.log n)⌋₊ : ℕ) : ℝ) ≤ (G.cliqueNum : ℝ)) := by
  refine almostAll_of_erdosRenyi_tendsto_zero ?_
  let k : ℕ → ℕ := fun n ↦ ⌊(1 - δ) * (2 / Real.log 2 * Real.log n)⌋₊
  let r : ℕ → ℝ := fun n ↦ (Real.exp 1 * (k n : ℝ) ^ 2 / ((n - k n : ℕ) : ℝ)) *
    max 1 ((2 : ℝ) ^ (((k n : ℝ) - 1) / 2) / (k n : ℝ))
  obtain ⟨hk2_ev, hk_le_half_n, hr_tendsto⟩ := tendsto_second_moment_ratio_base hδ0 hδ1
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa using (hr_tendsto.pow 2).const_mul 2 : Tendsto (fun n ↦ 2 * (r n) ^ 2) atTop (nhds 0))
  filter_upwards [hk2_ev, hk_le_half_n,
    hr_tendsto.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n hk2 h2kn hr_le
  classical
  change 2 ≤ k n at hk2; change 2 * k n ≤ n at h2kn; have hkn : k n < n := by omega
  let μ := erdosRenyiMeasure (Fin n) ⟨1 / 2, by norm_num⟩
  let X : SimpleGraph (Fin n) → ℝ := fun G ↦ (#(G.cliqueFinset (k n)) : ℝ)
  have hsub : {G : SimpleGraph (Fin n) | ¬ ((k n : ℕ) : ℝ) ≤ (G.cliqueNum : ℝ)} ⊆
      {G : SimpleGraph (Fin n) | X G = 0} := by
    intro G hG; have hlt : G.cliqueNum < k n := by exact_mod_cast lt_of_not_ge hG
    by_contra hX0
    have hpos : 0 < #(G.cliqueFinset (k n)) := by
      rw [Finset.card_pos]; by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty; apply hX0
      change (#(G.cliqueFinset (k n)) : ℝ) = 0; rw [hempty, Finset.card_empty, Nat.cast_zero]
    obtain ⟨S, hS⟩ := Finset.card_pos.mp hpos
    have hSc : G.IsClique (S : Set (Fin n)) ∧ S.card = k n := by
      simpa [mem_cliqueFinset_iff, isNClique_iff] using hS
    have := hSc.2 ▸ hSc.1.card_le_cliqueNum; omega
  have hX_Lp : MemLp X 2 μ := by
    obtain ⟨C, hC⟩ := Finite.exists_le (fun G ↦ ‖X G‖)
    exact MemLp.of_bound Integrable.of_finite.aestronglyMeasurable C (Eventually.of_forall hC)
  have hE1_pos : 0 < ∫ G, X G ∂μ := by
    rw [cliqueCount_first_moment n (k n)]
    have hch_pos : (0 : ℝ) < (n.choose (k n) : ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    positivity
  have hcheb := measureReal_eq_zero_le_variance_div_sq hX_Lp
    (Eventually.of_forall fun G ↦ by dsimp only [X]; positivity) hE1_pos
  have hvar_eq : Var[X; μ] / (∫ G, X G ∂μ) ^ 2 = (∫ G, X G ^ 2 ∂μ) / (∫ G, X G ∂μ) ^ 2 - 1 := by
    rw [variance_eq_sub hX_Lp]
    change ((∫ G, X G ^ 2 ∂μ) - (∫ G, X G ∂μ) ^ 2) / (∫ G, X G ∂μ) ^ 2 = _
    rw [sub_div, div_self (pow_ne_zero 2 hE1_pos.ne')]
  exact (measureReal_mono hsub (measure_ne_top μ _)).trans
    (hcheb.trans (hvar_eq ▸ cliqueCount_ratio_sub_one_le hk2 hkn hr_le))

/-- **Bollobás–Erdős second-moment lower bound**: for every `ε > 0`, almost all labeled simple
graphs on `n` vertices have clique number at least `(1 - ε) * (2 / Real.log 2 * Real.log n)`. -/
theorem almostAll_le_cliqueNum (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦ (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.cliqueNum : ℝ)) := by
  by_cases hε1 : 1 ≤ ε
  · refine almostAll_mono almostAll_true fun {n} G _ ↦ ?_
    have h1e : 1 - ε ≤ 0 := sub_nonpos.mpr hε1
    have hlog_nn : 0 ≤ 2 / Real.log 2 * Real.log n := by
      rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn
      · simp
      · have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hlogn := Real.log_nonneg hnR
        have hlog2 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
        positivity
    exact (mul_nonpos_of_nonpos_of_nonneg h1e hlog_nn).trans (Nat.cast_nonneg _)
  · have hε_lt : ε < 1 := lt_of_not_ge hε1; let δ : ℝ := ε / 2
    have hδ0 : 0 < δ := half_pos hε; have hδ1 : δ < 1 := by dsimp only [δ]; linarith
    refine almostAll_mono_eventually (almostAll_le_cliqueNum_sub hδ0 hδ1) ?_
    have hL : Tendsto (fun n : ℕ ↦ (ε - δ) * (2 / Real.log 2 * Real.log n)) atTop atTop :=
      tendsto_two_div_log_two_mul_log.const_mul_atTop (by dsimp only [δ]; linarith)
    filter_upwards [hL.eventually_ge_atTop 1] with n hn G hG
    have hfloor : (1 - δ) * (2 / Real.log 2 * Real.log n) - 1 <
        (⌊(1 - δ) * (2 / Real.log 2 * Real.log n)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hstep : (1 - ε) * (2 / Real.log 2 * Real.log n) ≤
        (1 - δ) * (2 / Real.log 2 * Real.log n) - 1 := by
      have : (ε - δ) * (2 / Real.log 2 * Real.log n) = (1 - δ) * (2 / Real.log 2 * Real.log n) -
          (1 - ε) * (2 / Real.log 2 * Real.log n) := by ring
      linarith
    linarith

/-- **Bollobás–Erdős clique number asymptotic**: for every `ε > 0`, almost all labeled simple
graphs on `n` vertices satisfy `(1 - ε) * L n ≤ G.cliqueNum ≤ (1 + ε) * L n` where
`L n = 2 / Real.log 2 * Real.log n`. -/
theorem almostAll_cliqueNum_asymptotic (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.cliqueNum : ℝ) ∧
      (G.cliqueNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) :=
  almostAll_inter (almostAll_le_cliqueNum ε hε) (almostAll_cliqueNum_le ε hε)

/-- **Frieze independence number upper bound**: for every `ε > 0`, almost all labeled simple graphs
on `n` vertices have independence number at most `(1 + ε) * (2 / Real.log 2 * Real.log n)`. -/
theorem almostAll_indepNum_le (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦ (G.indepNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) := by
  simpa only [cliqueNum_compl] using (almostAll_compl_iff
    (fun {n} G ↦ (G.cliqueNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n))).mpr
    (almostAll_cliqueNum_le ε hε)

/-- **Frieze independence number lower bound**: for every `ε > 0`, almost all labeled simple graphs
on `n` vertices have independence number at least `(1 - ε) * (2 / Real.log 2 * Real.log n)`. -/
theorem almostAll_le_indepNum (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦ (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.indepNum : ℝ)) := by
  simpa only [cliqueNum_compl] using (almostAll_compl_iff
    (fun {n} G ↦ (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.cliqueNum : ℝ))).mpr
    (almostAll_le_cliqueNum ε hε)

/-- **Frieze independence number asymptotic**: for every `ε > 0`, almost all labeled simple graphs
on `n` vertices satisfy `(1 - ε) * L n ≤ G.indepNum ≤ (1 + ε) * L n` where
`L n = 2 / Real.log 2 * Real.log n`. -/
theorem almostAll_indepNum_asymptotic (ε : ℝ) (hε : 0 < ε) :
    AlmostAll (fun {n} G ↦
      (1 - ε) * (2 / Real.log 2 * Real.log n) ≤ (G.indepNum : ℝ) ∧
      (G.indepNum : ℝ) ≤ (1 + ε) * (2 / Real.log 2 * Real.log n)) :=
  almostAll_inter (almostAll_le_indepNum ε hε) (almostAll_indepNum_le ε hε)

end CliqueAndIndepAsymptotics

/-! ### 3. Common-Neighbor `k`-Clique Extension (`HasCommonCliqueExt`) -/

section CommonCliqueExt

variable {V W : Type*}

/-- A graph `G` has the **common-neighbor `k`-clique extension property** if every pair of vertices
`u, v` admits a `k`-element vertex set `S` disjoint from `{u, v}` such that both `insert u S` and
`insert v S` are cliques in `G`. -/
def HasCommonCliqueExt (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ u v : V, ∃ S : Finset V, S.card = k ∧ u ∉ S ∧ v ∉ S ∧
    G.IsClique (insert u (S : Set V)) ∧ G.IsClique (insert v (S : Set V))

/-- Definitional unfolding of `SimpleGraph.HasCommonCliqueExt`. -/
theorem hasCommonCliqueExt_def (G : SimpleGraph V) (k : ℕ) :
    G.HasCommonCliqueExt k =
      ∀ u v : V, ∃ S : Finset V, S.card = k ∧ u ∉ S ∧ v ∉ S ∧
        G.IsClique (insert u (S : Set V)) ∧ G.IsClique (insert v (S : Set V)) :=
  rfl

/-- Logical characterization of `SimpleGraph.HasCommonCliqueExt`. -/
@[grind =]
theorem hasCommonCliqueExt_iff (G : SimpleGraph V) (k : ℕ) :
    G.HasCommonCliqueExt k ↔
      ∀ u v : V, ∃ S : Finset V, S.card = k ∧ u ∉ S ∧ v ∉ S ∧
        G.IsClique (insert u (S : Set V)) ∧ G.IsClique (insert v (S : Set V)) :=
  Iff.rfl

private lemma isClique_map_insert_of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {w : W} {S : Finset V} (hc : G.IsClique (insert (e.symm w) (S : Set V))) :
    H.IsClique (insert w ((S.map e.toEquiv.toEmbedding : Finset W) : Set W)) := by
  rintro x hx y hy hxy
  simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_map, Equiv.coe_toEmbedding] at hx hy
  have hpre : ∀ z, z = w ∨ (∃ a ∈ S, e a = z) → e.symm z ∈ insert (e.symm w) (S : Set V) := by
    rintro z (rfl | ⟨a, ha, rfl⟩); exacts [Or.inl rfl, Or.inr (by simpa using ha)]
  exact (e.symm.map_adj_iff).mp (hc (hpre x hx) (hpre y hy) fun heq ↦ hxy (e.symm.injective heq))

private lemma HasCommonCliqueExt.of_iso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {k : ℕ} (h : G.HasCommonCliqueExt k) : H.HasCommonCliqueExt k := fun u v ↦ by
  obtain ⟨S, hcard, huS, hvS, hcU, hcV⟩ := h (e.symm u) (e.symm v)
  refine ⟨S.map e.toEquiv.toEmbedding, by simp [hcard], ?_, ?_,
    isClique_map_insert_of_iso e hcU, isClique_map_insert_of_iso e hcV⟩
  · intro hmem; obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hmem
    rw [← heq] at huS; exact huS (by simpa using ha)
  · intro hmem; obtain ⟨a, ha, heq⟩ := Finset.mem_map.mp hmem
    rw [← heq] at hvS; exact hvS (by simpa using ha)

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasCommonCliqueExt`. -/
theorem Iso.hasCommonCliqueExt_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (k : ℕ) :
    G.HasCommonCliqueExt k ↔ H.HasCommonCliqueExt k :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Downward monotonicity of `SimpleGraph.HasCommonCliqueExt` in `k`. -/
theorem HasCommonCliqueExt.mono {G : SimpleGraph V} {j k : ℕ} (hjk : j ≤ k)
    (h : G.HasCommonCliqueExt k) : G.HasCommonCliqueExt j := fun u v ↦ by
  obtain ⟨S, hcard, huS, hvS, hcU, hcV⟩ := h u v
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq (hjk.trans hcard.symm.le)
  have hTset : (T : Set V) ⊆ (S : Set V) := Finset.coe_subset.mpr hTS
  exact ⟨T, hTcard, fun huT ↦ huS (hTS huT), fun hvT ↦ hvS (hTS hvT),
    hcU.subset (Set.insert_subset_insert hTset), hcV.subset (Set.insert_subset_insert hTset)⟩

/-- Every simple graph satisfies `HasCommonCliqueExt 0`. -/
@[simp]
theorem hasCommonCliqueExt_zero (G : SimpleGraph V) : G.HasCommonCliqueExt 0 := fun u v ↦
  ⟨∅, Finset.card_empty, Finset.notMem_empty u, Finset.notMem_empty v, by simp, by simp⟩

/-- Every complete graph on at least `k + 2` vertices satisfies `HasCommonCliqueExt k`. -/
theorem hasCommonCliqueExt_top_of_lt [Fintype V] {k : ℕ} (h : k + 1 < Fintype.card V) :
    (⊤ : SimpleGraph V).HasCommonCliqueExt k := by
  classical
  intro u v
  have hle : k ≤ (Finset.univ \ {u, v}).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    have hp : ({u, v} : Finset V).card ≤ 2 := Finset.card_le_two; omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, hScard, fun hu ↦ (Finset.mem_sdiff.mp (hSsub hu)).2 (by simp),
    fun hv ↦ (Finset.mem_sdiff.mp (hSsub hv)).2 (by simp), IsClique.top _, IsClique.top _⟩

/-- For `1 ≤ k` and a nontrivial finite vertex type `V` with `Fintype.card V ≤ k + 1`, the complete
graph `(⊤ : SimpleGraph V)` fails `HasCommonCliqueExt k`. -/
theorem not_hasCommonCliqueExt_top_of_le [Fintype V] [Nontrivial V] {k : ℕ} (hk : 1 ≤ k)
    (h : Fintype.card V ≤ k + 1) : ¬ (⊤ : SimpleGraph V).HasCommonCliqueExt k := by
  classical
  intro hce; obtain ⟨u, v, huv⟩ := exists_pair_ne V
  obtain ⟨S, hScard, huS, hvS, _, _⟩ := hce u v
  have hsub : S ⊆ Finset.univ \ {u, v} := fun w hw ↦ by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_and]
    rintro (rfl | rfl) <;> contradiction
  have hle : S.card ≤ Fintype.card V - 2 := (Finset.card_le_card hsub).trans_eq (by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Finset.card_pair huv])
  omega

/-- The 4-cycle `cycleGraph 4` fails `HasCommonCliqueExt k` for every `1 ≤ k` (adjacent vertices
`0` and `1` have no common neighbor). -/
theorem not_hasCommonCliqueExt_cycleGraph_four {k : ℕ} (hk : 1 ≤ k) :
    ¬ (cycleGraph 4).HasCommonCliqueExt k := by
  intro hce; obtain ⟨S, hScard, h0S, h1S, hc0, hc1⟩ := hce 0 1
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hw0 : (0 : Fin 4) ≠ w := fun h ↦ h0S (h ▸ hw)
  have hw1 : (1 : Fin 4) ≠ w := fun h ↦ h1S (h ▸ hw)
  have h0w : (cycleGraph 4).Adj 0 w := hc0 (Set.mem_insert 0 _) (Set.mem_insert_of_mem 0 hw) hw0
  have h1w : (cycleGraph 4).Adj 1 w := hc1 (Set.mem_insert 1 _) (Set.mem_insert_of_mem 1 hw) hw1
  fin_cases w <;> first | exact hw0 rfl | exact hw1 rfl | exact absurd h0w (by decide) |
    exact absurd h1w (by decide)

end CommonCliqueExt

end SimpleGraph

namespace ProbabilityTheory

open SimpleGraph

private lemma bernoulliHomMeasure_real_iInter_compl_forall_mem_true {ι α : Type*}
    (p : unitInterval) (F : α → Finset ι)
    (hdisj : Pairwise fun i j ↦ Disjoint (F i) (F j)) (s : Finset α) :
    (bernoulliHomMeasure ι p).real (⋂ i ∈ s, {ω : ι → Bool | ∀ e ∈ F i, ω e = true}ᶜ) =
      ∏ i ∈ s, (1 - (p : ℝ) ^ (F i).card) := by
  classical
  induction s using Finset.induction with
  | empty => simp [probReal_univ]
  | insert a s ha ih =>
    let A : α → Set (ι → Bool) := fun i ↦ {ω | ∀ e ∈ F i, ω e = true}
    have hA_meas : ∀ i, MeasurableSet (A i) := fun i ↦ by
      rw [show A i = ⋂ e ∈ F i, {ω : ι → Bool | ω e = true} by ext ω; simp [A]]
      exact (F i).measurableSet_biInter fun e _ ↦
        (measurableSet_singleton true).preimage (measurable_pi_apply e)
    let S₁ : Set ι := (F a : Set ι)
    let S₂ : Set ι := ((s.biUnion F : Finset ι) : Set ι)
    have hS_disj : Disjoint S₁ S₂ := by
      dsimp only [S₁, S₂]
      rw [Finset.coe_biUnion, Set.disjoint_iUnion_right]
      intro i; rw [Set.disjoint_iUnion_right]
      intro hi; exact Finset.disjoint_coe.mpr (hdisj fun h ↦ ha (h ▸ hi))
    have hindep : IndepFun (fun ω : ι → Bool ↦ S₁.domRestrict ω)
        (fun ω : ι → Bool ↦ S₂.domRestrict ω) (bernoulliHomMeasure ι p) := by
      rw [bernoulliHomMeasure_def]
      exact indepFun_domRestrict_bernoulliProdMeasure (fun _ ↦ p) hS_disj
    let U₁ : Set (S₁ → Bool) := ⋃ e : S₁, {z : S₁ → Bool | z e = false}
    let U₂ : Set (S₂ → Bool) := ⋂ i ∈ s, ⋃ (e : F i) (hmem : (e.1 : ι) ∈ S₂),
      {z : S₂ → Bool | z ⟨e.1, hmem⟩ = false}
    have hU₁_meas : MeasurableSet U₁ := MeasurableSet.iUnion fun e ↦
      (measurableSet_singleton false).preimage (measurable_pi_apply e)
    have hU₂_meas : MeasurableSet U₂ := s.measurableSet_biInter fun i _ ↦
      MeasurableSet.iUnion fun e ↦ MeasurableSet.iUnion fun hmem ↦
        (measurableSet_singleton false).preimage (measurable_pi_apply (⟨e.1, hmem⟩ : S₂))
    have hpre₁ : (fun ω : ι → Bool ↦ S₁.domRestrict ω) ⁻¹' U₁ = (A a)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, U₁, Set.mem_iUnion, Set.mem_ofPred_eq, Set.domRestrict,
        Set.mem_compl_iff, A, not_forall, Bool.not_eq_true]
      exact ⟨fun ⟨⟨e, he⟩, h⟩ ↦ ⟨e, he, h⟩, fun ⟨e, he, h⟩ ↦ ⟨⟨e, he⟩, h⟩⟩
    have hpre₂ : (fun ω : ι → Bool ↦ S₂.domRestrict ω) ⁻¹' U₂ = ⋂ i ∈ s, (A i)ᶜ := by
      ext ω
      simp only [Set.mem_preimage, U₂, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq,
        Set.domRestrict, Set.mem_compl_iff, A, not_forall, Bool.not_eq_true]
      refine ⟨fun h i hi ↦ let ⟨⟨e, he⟩, _, h0⟩ := h i hi; ⟨e, he, h0⟩, fun h i hi ↦ ?_⟩
      obtain ⟨e, he, h0⟩ := h i hi
      exact ⟨⟨e, he⟩, Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨i, hi, he⟩), h0⟩
    have hinter_indep : (bernoulliHomMeasure ι p) ((A a)ᶜ ∩ ⋂ i ∈ s, (A i)ᶜ) =
        (bernoulliHomMeasure ι p) (A a)ᶜ * (bernoulliHomMeasure ι p) (⋂ i ∈ s, (A i)ᶜ) := by
      rw [← hpre₁, ← hpre₂]
      exact hindep.measure_inter_preimage_eq_mul U₁ U₂ hU₁_meas hU₂_meas
    rw [Finset.prod_insert ha, Finset.set_biInter_insert, measureReal_def, hinter_indep,
      ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def, ih,
      probReal_compl_eq_one_sub (hA_meas a), bernoulliHomMeasure_real_forall_mem_true p (F a)]

private lemma cliqueEdgeFinset_insert_mem {n : ℕ} {w x y : Fin n} (hxy : x ≠ y)
    {T : Finset (Fin n)} (hed : ¬ (s(x, y)).IsDiag)
    (hmem : ⟨s(x, y), hed⟩ ∈ cliqueEdgeFinset (insert w T)) :
    (x ∈ T ∨ y ∈ T) ∧ x ∈ insert w T ∧ y ∈ insert w T := by
  rw [mem_cliqueEdgeFinset] at hmem
  have hx := hmem x (Sym2.mem_mk_left x y)
  have hy := hmem y (Sym2.mem_mk_right x y)
  refine ⟨?_, hx, hy⟩
  rcases Finset.mem_insert.mp hx with rfl | hxT <;> rcases Finset.mem_insert.mp hy with rfl | hyT
  · exact (hxy rfl).elim
  · exact Or.inr hyT
  · exact Or.inl hxT
  · exact Or.inl hxT

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf0 i (Finset.mem_insert_of_mem hi))
      ((hf0 a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma erdosRenyiMeasure_real_not_common_pair_le (n k : ℕ)
    (p : unitInterval) (u v : Fin n) :
    (erdosRenyiMeasure (Fin n) p).real
        {G : SimpleGraph (Fin n) | ¬ ∃ S : Finset (Fin n), S.card = k ∧ u ∉ S ∧ v ∉ S ∧
          G.IsClique (insert u (S : Set (Fin n))) ∧ G.IsClique (insert v (S : Set (Fin n)))} ≤
      (1 - (p : ℝ) ^ (2 * (k + 1).choose 2)) ^ ((n - 2) / k) := by
  classical
  let rest : Finset (Fin n) := Finset.univ \ {u, v}
  let m : ℕ := Fintype.card rest / k
  have hm_ge : (n - 2) / k ≤ m := Nat.div_le_div_right (by
    rw [Fintype.card_coe, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have hp : ({u, v} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two; omega)
  let e : Fin (Fintype.card rest) ≃ rest := (Fintype.equivFin rest).symm
  have hstep : ∀ (i : ℕ) (j : Fin k), i * k + j.val < (i + 1) * k := fun i j ↦ by
    rw [Nat.add_mul, one_mul]; exact Nat.add_lt_add_left j.isLt _
  have hbound : ∀ (i : Fin m) (j : Fin k), i.val * k + j.val < Fintype.card rest := fun i j ↦
    (hstep i.val j).trans_le ((Nat.mul_le_mul_right k (Nat.succ_le_of_lt i.isLt)).trans
      (Nat.div_mul_le_self (Fintype.card rest) k))
  let B (i : Fin m) : Finset (Fin n) := Finset.univ.map
    ⟨fun j : Fin k ↦ (e ⟨i.val * k + j.val, hbound i j⟩).1, fun j₁ j₂ h ↦ by
      have heq := congrArg Fin.val (e.injective (Subtype.ext h)); dsimp only at heq
      exact Fin.ext (by omega)⟩
  have hB_card : ∀ i : Fin m, (B i).card = k := fun i ↦ by simp [B]
  have hB_mem : ∀ (i : Fin m) {w : Fin n}, w ∈ B i → w ∈ rest := fun i w hw ↦ by
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hw; exact (e ⟨i.val * k + j.val, hbound i j⟩).2
  have hB_disj : Pairwise fun i₁ i₂ : Fin m ↦ Disjoint (B i₁) (B i₂) := by
    intro i₁ i₂ hne; refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
    obtain ⟨j₁, _, rfl⟩ := Finset.mem_map.mp hw₁; obtain ⟨j₂, _, hv⟩ := Finset.mem_map.mp hw₂
    have hval := congrArg Fin.val (e.injective (Subtype.ext hv)); dsimp only at hval
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have := (hstep i₁.val j₁).trans_le (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)); omega
    · have := (hstep i₂.val j₂).trans_le (Nat.mul_le_mul_right k (Nat.succ_le_of_lt hlt)); omega
  let F : Fin m → Finset {e : Sym2 (Fin n) // ¬ e.IsDiag} :=
    fun i ↦ cliqueEdgeFinset (insert u (B i)) ∪ cliqueEdgeFinset (insert v (B i))
  have hF_disj : Pairwise fun i₁ i₂ : Fin m ↦ Disjoint (F i₁) (F i₂) := by
    intro i₁ i₂ hne; rw [Finset.disjoint_left]; intro ed hed₁ hed₂
    rcases ed with ⟨ed, hed⟩; obtain ⟨⟨x, y⟩, rfl⟩ := Quot.exists_rep ed
    have hxy : x ≠ y := Sym2.mk_isDiag_iff.not.mp hed
    have hinfo : ∀ i : Fin m, ⟨s(x, y), hed⟩ ∈ F i →
        (x ∈ B i ∨ y ∈ B i) ∧ x ∈ B i ∪ {u, v} ∧ y ∈ B i ∪ {u, v} := fun i hi ↦ by
      have step : ∀ {w : Fin n}, w = u ∨ w = v →
          ⟨s(x, y), hed⟩ ∈ cliqueEdgeFinset (insert w (B i)) →
          (x ∈ B i ∨ y ∈ B i) ∧ x ∈ B i ∪ {u, v} ∧ y ∈ B i ∪ {u, v} := fun hw hmem ↦ by
        obtain ⟨hxyB, hx, hy⟩ := cliqueEdgeFinset_insert_mem hxy hed hmem
        rcases hw with rfl | rfl <;> exact ⟨hxyB,
          by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto,
          by simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy ⊢; tauto⟩
      rcases Finset.mem_union.mp hi with h | h
      · exact step (Or.inl rfl) h
      · exact step (Or.inr rfl) h
    obtain ⟨-, hx₁, hy₁⟩ := hinfo i₁ hed₁; obtain ⟨hxy₂, -, -⟩ := hinfo i₂ hed₂
    rcases hxy₂ with hxB₂ | hyB₂
    · rcases Finset.mem_union.mp hx₁ with hxB₁ | hxuv
      · exact Finset.disjoint_left.mp (hB_disj hne) hxB₁ hxB₂
      · exact (Finset.mem_sdiff.mp (hB_mem i₂ hxB₂)).2 hxuv
    · rcases Finset.mem_union.mp hy₁ with hyB₁ | hyuv
      · exact Finset.disjoint_left.mp (hB_disj hne) hyB₁ hyB₂
      · exact (Finset.mem_sdiff.mp (hB_mem i₂ hyB₂)).2 hyuv
  have hsub : edgeBoolEquiv (Fin n) ⁻¹'
        {G : SimpleGraph (Fin n) | ¬ ∃ S : Finset (Fin n), S.card = k ∧ u ∉ S ∧ v ∉ S ∧
          G.IsClique (insert u (S : Set (Fin n))) ∧ G.IsClique (insert v (S : Set (Fin n)))} ⊆
      ⋂ i ∈ (Finset.univ : Finset (Fin m)),
        {ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool | ∀ e ∈ F i, ω e = true}ᶜ := by
    intro ω hω; simp only [Set.mem_iInter, Finset.mem_univ, forall_true_left, Set.mem_compl_iff,
      Set.mem_ofPred_eq]
    intro i hFi; apply hω
    refine ⟨B i, hB_card i, fun hu ↦ (Finset.mem_sdiff.mp (hB_mem i hu)).2 (by simp),
      fun hv ↦ (Finset.mem_sdiff.mp (hB_mem i hv)).2 (by simp), ?_, ?_⟩
    · rw [← Finset.coe_insert, isClique_edgeBoolEquiv_iff]
      exact fun e he ↦ hFi e (Finset.mem_union_left _ he)
    · rw [← Finset.coe_insert, isClique_edgeBoolEquiv_iff]
      exact fun e he ↦ hFi e (Finset.mem_union_right _ he)
  have hF_card : ∀ i : Fin m, (F i).card ≤ 2 * (k + 1).choose 2 := fun i ↦ by
    have huB : u ∉ B i := fun hu ↦ (Finset.mem_sdiff.mp (hB_mem i hu)).2 (by simp)
    have hvB : v ∉ B i := fun hv ↦ (Finset.mem_sdiff.mp (hB_mem i hv)).2 (by simp)
    calc (F i).card ≤ (cliqueEdgeFinset (insert u (B i))).card +
          (cliqueEdgeFinset (insert v (B i))).card := Finset.card_union_le _ _
      _ = 2 * (k + 1).choose 2 := by
          rw [card_cliqueEdgeFinset, card_cliqueEdgeFinset, Finset.card_insert_of_notMem huB,
            Finset.card_insert_of_notMem hvB, hB_card i]; ring
  rw [erdosRenyiMeasure_real_apply]
  calc (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} p).real _
      ≤ (bernoulliHomMeasure {e : Sym2 (Fin n) // ¬ e.IsDiag} p).real
          (⋂ i ∈ (Finset.univ : Finset (Fin m)),
            {ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool | ∀ e ∈ F i, ω e = true}ᶜ) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ = ∏ i : Fin m, (1 - (p : ℝ) ^ (F i).card) :=
        bernoulliHomMeasure_real_iInter_compl_forall_mem_true p F hF_disj Finset.univ
    _ ≤ ∏ _ : Fin m, (1 - (p : ℝ) ^ (2 * (k + 1).choose 2)) :=
        prod_le_prod_nonneg Finset.univ (fun i _ ↦ sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))
          (fun i _ ↦ sub_le_sub_left (pow_le_pow_of_le_one p.2.1 p.2.2 (hF_card i)) 1)
    _ = (1 - (p : ℝ) ^ (2 * (k + 1).choose 2)) ^ m := by simp [Finset.prod_const, Finset.card_univ]
    _ ≤ (1 - (p : ℝ) ^ (2 * (k + 1).choose 2)) ^ ((n - 2) / k) := pow_le_pow_of_le_one
        (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) (sub_le_self 1 (pow_nonneg p.2.1 _)) hm_ge

/-- For every `k : ℕ` and every `p ∈ (0, 1)`, the Erdős–Rényi random graph $G(n, p)$ satisfies the
common-neighbor `k`-clique extension property `HasCommonCliqueExt k` with probability tending to
`1` as `n → ∞`. -/
theorem tendsto_erdosRenyiMeasure_hasCommonCliqueExt (k : ℕ) {p : unitInterval}
    (hp0 : 0 < (p : ℝ)) (hp1 : (p : ℝ) < 1) :
    Tendsto (fun n ↦ (erdosRenyiMeasure (Fin n) p).real {G | G.HasCommonCliqueExt k})
      atTop (nhds 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine tendsto_const_nhds.congr fun n ↦ ?_
    have huniv : {G : SimpleGraph (Fin n) | G.HasCommonCliqueExt 0} = Set.univ := by ext G; simp
    rw [huniv, probReal_univ]
  · have hbad : Tendsto (fun n ↦
        (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k})
        atTop (nhds 0) := by
      let r : ℝ := 1 - (p : ℝ) ^ (2 * (k + 1).choose 2)
      have hM_pos : 0 < 2 * (k + 1).choose 2 :=
        Nat.mul_pos (by decide) (Nat.choose_pos (by omega))
      have hr0 : 0 < r := sub_pos.mpr (pow_lt_one₀ p.2.1 hp1 hM_pos.ne')
      have hr1 : r < 1 := by dsimp only [r]; linarith [pow_pos hp0 (2 * (k + 1).choose 2)]
      have hm_tendsto : Tendsto (fun n : ℕ ↦ (n - 2) / k) atTop atTop :=
        tendsto_atTop_atTop.mpr fun M ↦
          ⟨M * k + 2, fun n hn ↦ (Nat.le_div_iff_mul_le hk).mpr (by omega)⟩
      have hlim_m : Tendsto (fun m : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ) ^ 2 * ((m : ℝ) ^ 2 * r ^ m))
          atTop (nhds 0) := by
        simpa using ((tendsto_pow_const_mul_const_pow_of_lt_one 2 hr0.le hr1).comp
          tendsto_natCast_atTop_atTop).const_mul (((2 * k + 2 : ℕ) : ℝ) ^ 2)
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
        (hlim_m.comp hm_tendsto)
      filter_upwards [eventually_ge_atTop (k + 2)] with n hn
      have hsub : {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k} ⊆
          ⋃ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
            {G : SimpleGraph (Fin n) | ¬ ∃ S : Finset (Fin n), S.card = k ∧
              uv.1 ∉ S ∧ uv.2 ∉ S ∧ G.IsClique (insert uv.1 (S : Set (Fin n))) ∧
              G.IsClique (insert uv.2 (S : Set (Fin n)))} := by
        intro G hG; rw [Set.mem_ofPred_eq, hasCommonCliqueExt_iff] at hG; push Not at hG
        obtain ⟨u, v, huv⟩ := hG
        refine Set.mem_biUnion (Finset.mem_univ (u, v)) ?_; simpa using huv
      have hunion : (erdosRenyiMeasure (Fin n) p).real
            {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k} ≤
          (n : ℝ) ^ 2 * r ^ ((n - 2) / k) := calc
        _ ≤ (erdosRenyiMeasure (Fin n) p).real _ := measureReal_mono hsub (measure_ne_top _ _)
        _ ≤ ∑ uv ∈ (Finset.univ : Finset (Fin n × Fin n)),
              (erdosRenyiMeasure (Fin n) p).real _ := measureReal_biUnion_finset_le Finset.univ _
        _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin n × Fin n)), r ^ ((n - 2) / k) :=
              Finset.sum_le_sum fun uv _ ↦ erdosRenyiMeasure_real_not_common_pair_le n k p uv.1 uv.2
        _ = (n : ℝ) ^ 2 * r ^ ((n - 2) / k) := by
            simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      have hn_le : (n : ℝ) ≤ ((2 * k + 2 : ℕ) : ℝ) * (((n - 2) / k : ℕ) : ℝ) := by
        have hm1 : 1 ≤ (n - 2) / k := (Nat.le_div_iff_mul_le hk).mpr (by omega)
        have hdiv_mod := Nat.div_add_mod (n - 2) k
        have hmod : (n - 2) % k < k := Nat.mod_lt (n - 2) hk
        exact_mod_cast (show n ≤ (2 * k + 2) * ((n - 2) / k) by
          have := Nat.mul_le_mul_left (k + 2) hm1
          calc n ≤ (n - 2) + 2 := by omega
            _ = k * ((n - 2) / k) + (n - 2) % k + 2 := by rw [hdiv_mod]
            _ ≤ k * ((n - 2) / k) + (k + 2) * ((n - 2) / k) := by omega
            _ = (2 * k + 2) * ((n - 2) / k) := by ring)
      have hsq_le : (n : ℝ) ^ 2 ≤ ((2 * k + 2 : ℕ) : ℝ) ^ 2 * (((n - 2) / k : ℕ) : ℝ) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn_le 2
      calc (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k}
          ≤ (n : ℝ) ^ 2 * r ^ ((n - 2) / k) := hunion
        _ ≤ (((2 * k + 2 : ℕ) : ℝ) ^ 2 * (((n - 2) / k : ℕ) : ℝ) ^ 2) * r ^ ((n - 2) / k) :=
            mul_le_mul_of_nonneg_right hsq_le (pow_nonneg hr0.le _)
        _ = ((2 * k + 2 : ℕ) : ℝ) ^ 2 * ((((n - 2) / k : ℕ) : ℝ) ^ 2 * r ^ ((n - 2) / k)) := by ring
    refine (by simpa using tendsto_const_nhds.sub hbad : Tendsto (fun n ↦
        1 - (erdosRenyiMeasure (Fin n) p).real {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k})
        atTop (nhds 1)).congr fun n ↦ ?_
    rw [show {G : SimpleGraph (Fin n) | ¬ G.HasCommonCliqueExt k} =
        {G : SimpleGraph (Fin n) | G.HasCommonCliqueExt k}ᶜ from rfl,
      probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]; ring

end ProbabilityTheory

namespace SimpleGraph

/-- For every `k : ℕ`, almost all labeled simple graphs satisfy `HasCommonCliqueExt k`. -/
theorem almostAll_hasCommonCliqueExt (k : ℕ) : AlmostAll (fun G ↦ G.HasCommonCliqueExt k) := by
  rw [almostAll_iff]
  exact (ProbabilityTheory.tendsto_erdosRenyiMeasure_hasCommonCliqueExt k
    (p := ⟨1 / 2, by norm_num⟩) (by norm_num) (by norm_num)).congr fun n ↦
      ProbabilityTheory.erdosRenyiMeasure_half_real (fun G ↦ G.HasCommonCliqueExt k) n

end SimpleGraph
