module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Moments.Basic

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Codegree Laws, Cut-Empty Probabilities, and Connectivity in `G(V, p)`

This module establishes exact binomial codegree distributions, exponential moment-generating and
Chernoff upper-tail inequalities for pairwise common-neighbor counts, exact bipartite cut-empty
probabilities, balanced cut witnesses for disconnected graphs, and finite-`n` and asymptotic
high-probability connectivity bounds above the logarithmic threshold under standard Lean axioms
for the binomial Erdős–Rényi random graph `G(V, p)` (`SimpleGraph.binomialRandom V p`).

## Main declarations

- Disjoint cherry independence & exact codegree law:
  `SimpleGraph.iIndepSet_mem_inter_neighborSet_binomialRandom`,
  `SimpleGraph.iIndepFun_indicator_mem_inter_neighborSet_binomialRandom`,
  `SimpleGraph.hasLaw_indicator_mem_inter_neighborSet_binomialRandom`,
  `SimpleGraph.hasLaw_ncard_inter_neighborSet_binomialRandom`,
  `SimpleGraph.integral_ncard_inter_neighborSet_binomialRandom`.
- Codegree MGF & Chernoff upper tails:
  `SimpleGraph.mgf_ncard_inter_neighborSet_binomialRandom`,
  `SimpleGraph.mgf_ncard_inter_neighborSet_binomialRandom_le_exp`,
  `SimpleGraph.binomialRandom_real_ncard_inter_neighborSet_ge_le_exp`,
  `SimpleGraph.binomialRandom_real_ncard_inter_neighborSet_gt_le_exp`,
  `SimpleGraph.binomialRandom_real_ncard_inter_neighborSet_gt_le_exp_sub_one`,
  `SimpleGraph.binomialRandom_real_exists_ncard_inter_neighborSet_gt_le`.
- Cut-empty cylinder, balanced disconnection cuts & connectivity threshold:
  `SimpleGraph.binomialRandom_real_forall_not_adj_finset`,
  `SimpleGraph.exists_cut_finset_of_not_connected`,
  `PaperLib.SimpleGraph.binomialRandom_real_not_connected_le_sum`,
  `SimpleGraph.binomialRandom_real_not_connected_le_rpow`,
  `SimpleGraph.binomialRandom_real_not_connected_le_inv`,
  `SimpleGraph.tendsto_binomialRandom_real_connected_one`.
- Finite benchmarks & witnesses:
  `SimpleGraph.binomialRandom_real_connected_fin_three`,
  `SimpleGraph.exists_nontrivial_binomialRandom_connectivity_witness`,
  `SimpleGraph.exists_nontrivial_binomialRandom_log_connectivity_witness`.
-/

@[expose] public section

open Filter MeasureTheory Measure ProbabilityTheory Real unitInterval
open scoped ENNReal Finset ProbabilityTheory Topology

namespace SimpleGraph

/-! ### 1. Disjoint cherry independence, exact codegree law, and Chernoff upper tails -/

section Codegree

private lemma coe_sq_unitInterval (p : unitInterval) :
    ((p ^ 2 : unitInterval) : ℝ) = (p : ℝ) ^ 2 := by
  rw [sq, sq]; rfl

private def cherryFinset {V : Type*} [DecidableEq V] (u v w : V) : Finset (Sym2 V) :=
  {s(u, w), s(v, w)}

private lemma card_cherryFinset {V : Type*} [DecidableEq V] {u v w : V}
    (huv : u ≠ v) (hwu : w ≠ u) : #(cherryFinset u v w) = 2 := by
  refine Finset.card_pair fun h ↦ ?_
  rcases Sym2.eq_iff.mp h with ⟨hu, _⟩ | ⟨hu, _⟩
  · exact huv hu
  · exact hwu hu.symm

private lemma not_isDiag_of_mem_cherryFinset {V : Type*} [DecidableEq V] {u v w : V}
    (hwu : w ≠ u) (hwv : w ≠ v) {e : Sym2 V} (he : e ∈ cherryFinset u v w) : ¬ e.IsDiag := by
  rcases Finset.mem_insert.mp he with rfl | he'
  · exact Sym2.mk_isDiag_iff.not.mpr hwu.symm
  · rw [Finset.mem_singleton.mp he']
    exact Sym2.mk_isDiag_iff.not.mpr hwv.symm

private lemma disjoint_cherryFinset {V : Type*} [DecidableEq V] {u v : V}
    {w₁ w₂ : {w : V // w ≠ u ∧ w ≠ v}} (hne : w₁ ≠ w₂) :
    Disjoint (cherryFinset u v w₁.1) (cherryFinset u v w₂.1) := by
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have hw₁_ne : w₁.1 ≠ w₂.1 := fun h ↦ hne (Subtype.ext h)
  rcases Finset.mem_insert.mp he₁ with rfl | he₁' <;>
    rcases Finset.mem_insert.mp he₂ with h | he₂'
  · rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨hu, _⟩
    · exact hw₁_ne hw
    · exact w₂.2.1 hu.symm
  · rw [Finset.mem_singleton] at he₂'
    rcases Sym2.eq_iff.mp he₂' with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact hw₁_ne hw
    · exact w₁.2.2 hw
  · rw [Finset.mem_singleton] at he₁'
    rw [he₁'] at h
    rcases Sym2.eq_iff.mp h with ⟨_, hw⟩ | ⟨_, hw⟩
    · exact hw₁_ne hw
    · exact w₁.2.1 hw
  · rw [Finset.mem_singleton] at he₁' he₂'
    rw [he₁'] at he₂'
    rcases Sym2.eq_iff.mp he₂' with ⟨_, hw⟩ | ⟨hv, _⟩
    · exact hw₁_ne hw
    · exact w₂.2.2 hv.symm

private lemma measurableSet_mem_inter_neighborSet {V : Type*} (u v w : V) :
    MeasurableSet {G : SimpleGraph V | w ∈ G.neighborSet u ∩ G.neighborSet v} := by
  have heq : {G : SimpleGraph V | w ∈ G.neighborSet u ∩ G.neighborSet v} =
      {G : SimpleGraph V | G.Adj u w} ∩ {G : SimpleGraph V | G.Adj v w} := by
    ext G; simp [mem_neighborSet]
  rw [heq]
  exact (measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id u w)).inter
    (measurableSet_setOfPred.mpr (measurable_iff_adj.mp measurable_id v w))

private lemma binomialRandom_biInter_mem_inter_neighborSet {V : Type*} [Countable V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) (F : Finset {w : V // w ≠ u ∧ w ≠ v}) :
    G(V, p) (⋂ w ∈ F, {G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}) =
      (unitInterval.toNNReal p : ℝ≥0∞) ^ (2 * #F) := by
  classical
  let E : Finset (Sym2 V) := F.biUnion fun w ↦ cherryFinset u v w.1
  let H : SimpleGraph V := fromEdgeSet (E : Set (Sym2 V))
  have hdisj_diag : Disjoint (E : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he
    obtain ⟨w, _, hw⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
    exact not_isDiag_of_mem_cherryFinset w.2.1 w.2.2 hw
  have hedge : H.edgeSet = (E : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, hdisj_diag.sdiff_eq_left]
  have hcardE : #E = 2 * #F := by
    rw [Finset.card_biUnion (fun _ _ _ _ hne ↦ disjoint_cherryFinset hne)]
    have hsum : ∑ w ∈ F, #(cherryFinset u v w.1) = ∑ _ ∈ F, 2 :=
      Finset.sum_congr rfl fun w _ ↦ card_cherryFinset huv w.2.1
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_comm]
  have hncard : H.edgeSet.ncard = 2 * #F := by
    rw [hedge, Set.ncard_coe_finset, hcardE]
  have heq : (⋂ w ∈ F, {G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}) =
      {G : SimpleGraph V | H ≤ G} := by
    ext G
    rw [Set.mem_iInter₂]
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, mem_neighborSet,
      ← edgeSet_subset_edgeSet, hedge, Set.subset_def, Finset.mem_coe, Finset.mem_biUnion, E]
    constructor
    · rintro hG e ⟨w, hwF, hew⟩
      rcases Finset.mem_insert.mp hew with rfl | hew'
      · rw [mem_edgeSet]
        exact (hG w hwF).1
      · rw [Finset.mem_singleton.mp hew', mem_edgeSet]
        exact (hG w hwF).2
    · intro hG w hwF
      have h1 : s(u, w.1) ∈ G.edgeSet := hG s(u, w.1) ⟨w, hwF, Finset.mem_insert_self _ _⟩
      have h2 : s(v, w.1) ∈ G.edgeSet :=
        hG s(v, w.1) ⟨w, hwF, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      rw [mem_edgeSet] at h1 h2
      exact ⟨h1, h2⟩
  rw [heq, binomialRandom_le p (hedge ▸ E.finite_toSet), hncard]

/-- **Mutual independence of common-neighbor events**: on any countable vertex type `V`, for any
distinct vertices `u ≠ v` and edge probability `p : unitInterval`, the events
`{G | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}` indexed by `w : {w : V // w ≠ u ∧ w ≠ v}` are
mutually independent under `G(V, p)`. -/
theorem iIndepSet_mem_inter_neighborSet_binomialRandom {V : Type*} [Countable V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) :
    iIndepSet
      (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦
        {G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v})
      G(V, p) := by
  refine (iIndepSet_iff_meas_biInter
    (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦ measurableSet_mem_inter_neighborSet u v w.1)).mpr
    fun F ↦ ?_
  rw [binomialRandom_biInter_mem_inter_neighborSet huv p F]
  have hsingle : ∀ w : {w : V // w ≠ u ∧ w ≠ v},
      G(V, p) {G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v} =
        (unitInterval.toNNReal p : ℝ≥0∞) ^ 2 := fun w ↦ by
    simpa using binomialRandom_biInter_mem_inter_neighborSet huv p {w}
  simp_rw [hsingle, Finset.prod_const, pow_mul]

/-- **Mutual independence of common-neighbor indicators**: on any countable vertex type `V`, for
any distinct vertices `u ≠ v` and `p : unitInterval`, the `{0, 1}`-valued common-neighbor indicator
functions indexed by `{w : V // w ≠ u ∧ w ≠ v}` are mutually independent under `G(V, p)`. -/
theorem iIndepFun_indicator_mem_inter_neighborSet_binomialRandom {V : Type*} [Countable V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) :
    iIndepFun
      (fun w : {w : V // w ≠ u ∧ w ≠ v} ↦
        ({G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}).indicator
          (fun _ ↦ (1 : ℕ)))
      G(V, p) :=
  (iIndepSet_mem_inter_neighborSet_binomialRandom huv p).iIndepFun_indicator

/-- **Bernoulli `p ^ 2` marginal of each common-neighbor indicator**: on any countable vertex type
`V`, for distinct vertices `u ≠ v`, `p : unitInterval`, and `w : {w : V // w ≠ u ∧ w ≠ v}`, the
`{0, 1}`-valued indicator of `w.1 ∈ G.neighborSet u ∩ G.neighborSet v` has law
`Ber((1 : ℕ), 0, p ^ 2)` under `G(V, p)`. -/
theorem hasLaw_indicator_mem_inter_neighborSet_binomialRandom {V : Type*} [Countable V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) (w : {w : V // w ≠ u ∧ w ≠ v}) :
    HasLaw
      (({G : SimpleGraph V | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}).indicator
        (fun _ ↦ (1 : ℕ)))
      Ber((1 : ℕ), 0, p ^ 2) G(V, p) := by
  let A : Set (SimpleGraph V) := {G | w.1 ∈ G.neighborSet u ∩ G.neighborSet v}
  have hmA : MeasurableSet A := measurableSet_mem_inter_neighborSet u v w.1
  have hm : Measurable (A.indicator fun _ : SimpleGraph V ↦ (1 : ℕ)) :=
    measurable_const.indicator hmA
  have hrealA : (G(V, p)).real A = ((p ^ 2 : unitInterval) : ℝ) := by
    have hA : G(V, p) A = (unitInterval.toNNReal p : ℝ≥0∞) ^ 2 := by
      simpa [A] using binomialRandom_biInter_mem_inter_neighborSet huv p {w}
    rw [measureReal_def, hA, coe_sq_unitInterval]
    simp
  refine ⟨hm.aemeasurable, Measure.ext_of_measureReal_singleton fun k ↦ ?_⟩
  rw [map_measureReal_apply hm (measurableSet_singleton k)]
  rcases eq_or_ne k 0 with rfl | hk0
  · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {0} = Aᶜ := by
      ext G; by_cases hG : G ∈ A <;> simp [hG]
    rw [hpre, probReal_compl_eq_one_sub hmA, hrealA]
    exact (bernoulliMeasure_real_apply_of_notMem_of_mem (p ^ 2) (measurableSet_singleton 0)
      (by simp) rfl).symm
  · rcases eq_or_ne k 1 with rfl | hk1
    · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {1} = A := by
        ext G; by_cases hG : G ∈ A <;> simp [hG]
      rw [hpre, hrealA]
      exact (bernoulliMeasure_real_apply_of_mem_of_notMem (p ^ 2) (measurableSet_singleton 1)
        rfl (by simp)).symm
    · have hpre : A.indicator (fun _ : SimpleGraph V ↦ (1 : ℕ)) ⁻¹' {k} = ∅ := by
        ext G; by_cases hG : G ∈ A <;> simp [hG, Ne.symm hk0, Ne.symm hk1]
      rw [hpre, measureReal_empty]
      exact (bernoulliMeasure_real_apply_of_notMem_of_notMem (p ^ 2) (measurableSet_singleton k)
        (by simpa using Ne.symm hk1) (by simpa using Ne.symm hk0)).symm

/-- **Exact binomial codegree marginal**: on any finite vertex type `V`, for any distinct vertices
`u ≠ v` and edge probability `p : unitInterval`, the common-neighbor count
`G ↦ (G.neighborSet u ∩ G.neighborSet v).ncard` under `G(V, p)` has exact law
`Bin(Fintype.card V - 2, p ^ 2)`. -/
theorem hasLaw_ncard_inter_neighborSet_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ (G.neighborSet u ∩ G.neighborSet v).ncard)
      Bin(Fintype.card V - 2, p ^ 2) G(V, p) := by
  classical
  let W := {w : V // w ≠ u ∧ w ≠ v}
  have hcardW : Fintype.card W = Fintype.card V - 2 := by
    let U : Finset V := (Finset.univ.erase u).erase v
    have hvU : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    have hU : #U = Fintype.card V - 2 := by
      rw [Finset.card_erase_of_mem hvU, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Nat.sub_sub]
    have hequiv : W ≃ U :=
      { toFun := fun w ↦ ⟨w.1, Finset.mem_erase.mpr
          ⟨w.2.2, Finset.mem_erase.mpr ⟨w.2.1, Finset.mem_univ w.1⟩⟩⟩
        invFun := fun w ↦ ⟨w.1, (Finset.mem_erase.mp (Finset.mem_erase.mp w.2).2).1,
          (Finset.mem_erase.mp w.2).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Fintype.card_congr hequiv, Fintype.card_coe, hU]
  have hsum_law := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli
    (iIndepFun_indicator_mem_inter_neighborSet_binomialRandom huv p)
    (hasLaw_indicator_mem_inter_neighborSet_binomialRandom huv p)
  rw [hcardW] at hsum_law
  have hfun : (fun G : SimpleGraph V ↦
      ∑ w : W, ({G' : SimpleGraph V | w.1 ∈ G'.neighborSet u ∩ G'.neighborSet v}).indicator
        (fun _ ↦ (1 : ℕ)) G) =
      fun G : SimpleGraph V ↦ (G.neighborSet u ∩ G.neighborSet v).ncard := by
    ext G
    let S : Finset V := (G.neighborSet u ∩ G.neighborSet v).toFinset
    have hncard : (G.neighborSet u ∩ G.neighborSet v).ncard = #S :=
      Set.ncard_eq_toFinset_card' _
    rw [hncard]
    have hsum_eq : (∑ w : W,
        ({G' : SimpleGraph V | w.1 ∈ G'.neighborSet u ∩ G'.neighborSet v}).indicator
          (fun _ ↦ (1 : ℕ)) G) =
        #(Finset.univ.filter fun w : W ↦ w.1 ∈ S) := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w.1 ∈ G.neighborSet u ∩ G.neighborSet v
      · have hwG : G ∈ {G' : SimpleGraph V | w.1 ∈ G'.neighborSet u ∩ G'.neighborSet v} := hw
        have hwS : w.1 ∈ S := Set.mem_toFinset.mpr hw
        rw [Set.indicator_of_mem hwG]
        simp only [hwS, ↓reduceIte]
      · have hwG : G ∉ {G' : SimpleGraph V | w.1 ∈ G'.neighborSet u ∩ G'.neighborSet v} := hw
        have hwS : w.1 ∉ S := mt Set.mem_toFinset.mp hw
        rw [Set.indicator_of_notMem hwG]
        simp only [hwS, ↓reduceIte]
    rw [hsum_eq]
    refine Finset.card_bij (fun (w : W) _ ↦ w.1)
      (fun _ hw ↦ (Finset.mem_filter.mp hw).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ?_)
    have hx' : x ∈ G.neighborSet u ∩ G.neighborSet v := Set.mem_toFinset.mp hx
    exact ⟨⟨x, (G.ne_of_adj hx'.1).symm, (G.ne_of_adj hx'.2).symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
  rwa [hfun] at hsum_law

private lemma hasLaw_cast_ncard_inter_neighborSet_binomialRandom {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) :
    HasLaw (fun G : SimpleGraph V ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ))
      Bin(ℝ, Fintype.card V - 2, p ^ 2) G(V, p) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ)
      Bin(ℝ, Fintype.card V - 2, p ^ 2) Bin(Fintype.card V - 2, p ^ 2)).fun_comp
    (hasLaw_ncard_inter_neighborSet_binomialRandom huv p)

/-- **Expected codegree under `G(V, p)`**: on any finite vertex type `V`, for any distinct vertices
`u ≠ v` and `p : unitInterval`, the expected number of common neighbors of `u` and `v` equals
`(|V| - 2) * p ^ 2`. -/
theorem integral_ncard_inter_neighborSet_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) :
    ∫ G, ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ) ∂G(V, p) =
      ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 := by
  rw [integral_of_hasLaw_binomial (hasLaw_cast_ncard_inter_neighborSet_binomialRandom huv p),
    coe_sq_unitInterval, mul_comm]

/-- **Exact moment-generating function of the codegree**: for any distinct vertices `u ≠ v` of a
finite type `V`, edge probability `p : unitInterval`, and real tilt `s : ℝ`,
`mgf (fun G ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) G(V, p) s =
  (1 - p ^ 2 + p ^ 2 * exp s) ^ (|V| - 2)`. -/
theorem mgf_ncard_inter_neighborSet_binomialRandom {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) (s : ℝ) :
    mgf (fun G : SimpleGraph V ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) G(V, p) s =
      (1 - (p : ℝ) ^ 2 + (p : ℝ) ^ 2 * Real.exp s) ^ (Fintype.card V - 2) := by
  rw [mgf_of_hasLaw_map_cast_binomial
    (hasLaw_cast_ncard_inter_neighborSet_binomialRandom huv p) s, coe_sq_unitInterval]

/-- **Poissonian MGF majorant for the codegree**: for any distinct vertices `u ≠ v` of a finite
type `V`, edge probability `p : unitInterval`, and real tilt `s : ℝ`,
`mgf (fun G ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) G(V, p) s ≤
  exp ((exp s - 1) * (|V| - 2) * p ^ 2)`. -/
theorem mgf_ncard_inter_neighborSet_binomialRandom_le_exp {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) (s : ℝ) :
    mgf (fun G : SimpleGraph V ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)) G(V, p) s ≤
      Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
  refine (mgf_le_exp_of_hasLaw_map_cast_binomial
    (hasLaw_cast_ncard_inter_neighborSet_binomialRandom huv p) s).trans_eq ?_
  rw [coe_sq_unitInterval]
  congr 1
  ring

/-- **Weak exponential Chernoff upper tail for the codegree**: on any finite vertex type `V`, for
distinct vertices `u ≠ v`, `p : unitInterval`, `0 < s`, and `t : ℝ`,
`(G(V, p)).real {G | t ≤ |N_G(u) ∩ N_G(v)|} ≤ exp ((exp s - 1) * (|V| - 2) * p ^ 2 - s * t)`. -/
theorem binomialRandom_real_ncard_inter_neighborSet_ge_le_exp {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) {s t : ℝ} (hs : 0 < s) :
    (G(V, p)).real {G : SimpleGraph V | t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ≤
      Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t) := by
  have hY := hasLaw_cast_ncard_inter_neighborSet_binomialRandom huv p
  calc (G(V, p)).real {G : SimpleGraph V | t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)}
      ≤ Real.exp (-s * t) *
          mgf (fun G : SimpleGraph V ↦ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ))
            G(V, p) s :=
        measure_ge_le_exp_mul_mgf t hs.le (integrable_exp_mul_of_hasLaw_map_cast_binomial hY s)
    _ ≤ Real.exp (-s * t) *
          Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2) := by
        gcongr
        exact mgf_ncard_inter_neighborSet_binomialRandom_le_exp huv p s
    _ = Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t) := by
        rw [← Real.exp_add]; congr 1; ring

/-- **Strict exponential Chernoff upper tail for the codegree**: on any finite vertex type `V`, for
distinct vertices `u ≠ v`, `p : unitInterval`, `0 < s`, and `t : ℝ`,
`(G(V, p)).real {G | t < |N_G(u) ∩ N_G(v)|} ≤ exp ((exp s - 1) * (|V| - 2) * p ^ 2 - s * t)`. -/
theorem binomialRandom_real_ncard_inter_neighborSet_gt_le_exp {V : Type*} [Fintype V] {u v : V}
    (huv : u ≠ v) (p : unitInterval) {s t : ℝ} (hs : 0 < s) :
    (G(V, p)).real {G : SimpleGraph V | t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ≤
      Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t) := by
  have hsub : {G : SimpleGraph V | t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ⊆
      {G : SimpleGraph V | t ≤ ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} := by
    intro G h
    simp only [Set.mem_ofPred_eq] at h ⊢
    exact le_of_lt h
  exact (measureReal_mono hsub (measure_ne_top _ _)).trans
    (binomialRandom_real_ncard_inter_neighborSet_ge_le_exp huv p hs)

/-- **Relaxed `(|V| - 1)` exponential Chernoff upper tail for the codegree**: on any finite vertex
type `V`, for distinct vertices `u ≠ v`, `p : unitInterval`, `0 < s`, and `t : ℝ`,
`(G(V, p)).real {G | t < |N_G(u) ∩ N_G(v)|} ≤ exp ((exp s - 1) * (|V| - 1) * p ^ 2 - s * t)`. -/
theorem binomialRandom_real_ncard_inter_neighborSet_gt_le_exp_sub_one {V : Type*} [Fintype V]
    {u v : V} (huv : u ≠ v) (p : unitInterval) {s t : ℝ} (hs : 0 < s) :
    (G(V, p)).real {G : SimpleGraph V | t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ≤
      Real.exp ((Real.exp s - 1) * ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t) := by
  refine (binomialRandom_real_ncard_inter_neighborSet_gt_le_exp huv p hs).trans
    (Real.exp_le_exp.mpr ?_)
  have hes : 0 ≤ Real.exp s - 1 := sub_nonneg.mpr (Real.one_le_exp hs.le)
  have hsub : ((Fintype.card V - 2 : ℕ) : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : Fintype.card V - 2 ≤ Fintype.card V - 1)
  have hmul : (Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 ≤
      (Real.exp s - 1) * ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub hes) (sq_nonneg _)
  linarith

/-- **Global maximum-codegree union bound**: on any finite vertex type `V` (including `|V| ≤ 1`),
for all `p : unitInterval`, `0 < s`, and `t : ℝ`, the probability that some pair of distinct
vertices has codegree strictly exceeding `t` is at most
`(|V|).choose 2 * exp ((exp s - 1) * (|V| - 2) * p ^ 2 - s * t)`. -/
theorem binomialRandom_real_exists_ncard_inter_neighborSet_gt_le {V : Type*} [Fintype V]
    (p : unitInterval) {s t : ℝ} (hs : 0 < s) :
    (G(V, p)).real {G : SimpleGraph V |
        ∃ u v : V, u ≠ v ∧ t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ≤
      ((Fintype.card V).choose 2 : ℝ) *
        Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t) := by
  classical
  let E₂ : Finset (Sym2 V) := (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)
  have hcardE₂ : #E₂ = (Fintype.card V).choose 2 := by
    rw [← Fintype.card_of_subtype E₂ (p := fun x : Sym2 V ↦ ¬ x.IsDiag) (fun x ↦ by simp [E₂]),
      Sym2.card_subtype_not_diag]
  let codeg : SimpleGraph V → Sym2 V → ℕ := fun G ↦
    Sym2.lift ⟨fun u v ↦ (G.neighborSet u ∩ G.neighborSet v).ncard,
      fun u v ↦ by dsimp only; rw [Set.inter_comm]⟩
  have hsub : {G : SimpleGraph V |
        ∃ u v : V, u ≠ v ∧ t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)} ⊆
      ⋃ e ∈ E₂, {G : SimpleGraph V | t < (codeg G e : ℝ)} := by
    rintro G ⟨u, v, huv, hgt⟩
    refine Set.mem_biUnion (x := s(u, v))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Sym2.mk_isDiag_iff.not.mpr huv⟩) ?_
    exact hgt
  set B : ℝ := Real.exp ((Real.exp s - 1) * ((Fintype.card V - 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 - s * t)
  calc (G(V, p)).real {G : SimpleGraph V |
          ∃ u v : V, u ≠ v ∧ t < ((G.neighborSet u ∩ G.neighborSet v).ncard : ℝ)}
      ≤ (G(V, p)).real (⋃ e ∈ E₂, {G : SimpleGraph V | t < (codeg G e : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ e ∈ E₂, (G(V, p)).real {G : SimpleGraph V | t < (codeg G e : ℝ)} :=
        measureReal_biUnion_finset_le E₂ _
    _ ≤ ∑ _e ∈ E₂, B := by
        refine Finset.sum_le_sum fun e he ↦ ?_
        induction e using Sym2.ind with | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp (Finset.mem_filter.mp he).2
        exact binomialRandom_real_ncard_inter_neighborSet_gt_le_exp huv p hs
    _ = ((Fintype.card V).choose 2 : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul, hcardE₂]

end Codegree

/-! ### 2. Cut-empty cylinders, balanced disconnection cuts, and connectivity threshold -/

section Connectivity

/-- **Disjoint-bipartite cut-empty probability**: on any countable vertex type `V`, for any
disjoint finite subsets `A, B : Finset V` and edge probability `p : unitInterval`, the probability
under `G(V, p)` that no edge joins `A` to `B` equals `(1 - p) ^ (#A * #B)`. -/
theorem binomialRandom_real_forall_not_adj_finset {V : Type*} [Countable V] {A B : Finset V}
    (hAB : Disjoint A B) (p : unitInterval) :
    (G(V, p)).real {G : SimpleGraph V | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} =
      (1 - (p : ℝ)) ^ (#A * #B) := by
  classical
  let C : Finset (Sym2 V) := (A ×ˢ B).image fun x : V × V ↦ s(x.1, x.2)
  let H : SimpleGraph V := fromEdgeSet (C : Set (Sym2 V))
  have hdisj_diag : Disjoint (C : Set (Sym2 V)) Sym2.diagSet := by
    rw [Set.disjoint_left]
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    exact Sym2.mk_isDiag_iff.not.mpr fun h ↦ Finset.disjoint_left.mp hAB ha (h ▸ hb)
  have hedge : H.edgeSet = (C : Set (Sym2 V)) := by
    rw [edgeSet_fromEdgeSet, hdisj_diag.sdiff_eq_left]
  have hinj :
      Set.InjOn (fun x : V × V ↦ s(x.1, x.2)) ((A ×ˢ B : Finset (V × V)) : Set (V × V)) := by
    rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    obtain ⟨ha₁, _⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₁)
    obtain ⟨_, hb₂⟩ := Finset.mem_product.mp (Finset.mem_coe.mp h₂)
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact False.elim (Finset.disjoint_left.mp hAB ha₁ hb₂)
  have hncard : H.edgeSet.ncard = #A * #B := by
    rw [hedge, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product]
  have heq : {G : SimpleGraph V | ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b} =
      {G : SimpleGraph V | Disjoint H G} := by
    ext G
    simp only [Set.mem_ofPred_eq, ← disjoint_edgeSet, hedge, Set.disjoint_left, Finset.mem_coe,
      Finset.mem_image, Finset.mem_product, Prod.exists, C]
    constructor
    · rintro h e ⟨a, b, ⟨ha, hb⟩, rfl⟩ hadj
      rw [mem_edgeSet] at hadj
      exact h a ha b hb hadj
    · intro h a ha b hb hadj
      refine h ⟨a, b, ⟨ha, hb⟩, rfl⟩ ?_
      rwa [mem_edgeSet]
  rw [heq, binomialRandom_real_disjoint p (hedge ▸ C.finite_toSet), hncard]

/-- **Balanced cut witness of disconnection**: on any finite vertex type `V` with `2 ≤ |V|`, every
disconnected simple graph `G` on `V` admits a vertex subset `S : Finset V` satisfying
`1 ≤ #S ≤ |V| / 2` with no edges between `S` and `V \ S`. -/
theorem exists_cut_finset_of_not_connected {V : Type*} [Fintype V] (hcard : 2 ≤ Fintype.card V)
    {G : SimpleGraph V} (hnc : ¬ G.Connected) :
    ∃ S : Finset V, 1 ≤ #S ∧ #S ≤ Fintype.card V / 2 ∧ ∀ a ∈ S, ∀ b ∉ S, ¬ G.Adj a b := by
  classical
  have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨u⟩ := hne
  have hnot_all : ¬ ∀ w : V, G.Reachable u w :=
    fun hall ↦ hnc (G.connected_iff_exists_forall_reachable.mpr ⟨u, hall⟩)
  push Not at hnot_all
  obtain ⟨v, huv⟩ := hnot_all
  let C : Finset V := Finset.univ.filter fun x ↦ G.Reachable u x
  have huC : u ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hvC : v ∈ Cᶜ := by simp [C, huv]
  have hC_pos : 1 ≤ #C := Finset.one_le_card.mpr ⟨u, huC⟩
  have hCc_pos : 1 ≤ #Cᶜ := Finset.one_le_card.mpr ⟨v, hvC⟩
  have hsum : #C + #Cᶜ = Fintype.card V := Finset.card_add_card_compl C
  have hcutC : ∀ a ∈ C, ∀ b ∉ C, ¬ G.Adj a b := fun a ha b hb hadj ↦
    hb (Finset.mem_filter.mpr ⟨Finset.mem_univ b,
      (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
  by_cases hle : #C ≤ Fintype.card V / 2
  · exact ⟨C, hC_pos, hle, hcutC⟩
  · refine ⟨Cᶜ, hCc_pos, by omega, fun a ha b hb hadj ↦ ?_⟩
    rw [Finset.mem_compl] at ha hb
    push Not at hb
    exact hcutC b hb a ha hadj.symm

end Connectivity

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- **Union-bound disconnection sum**: on any finite vertex type `V` with `2 ≤ |V|` and edge
probability `p : unitInterval`, `(G(V, p)).real {G | ¬ G.Connected}` is at most
`∑ k ∈ Icc 1 (|V| / 2), (|V|).choose k * (1 - p) ^ (k * (|V| - k))`. -/
theorem binomialRandom_real_not_connected_le_sum {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) (p : unitInterval) :
    (G(V, p)).real {G : _root_.SimpleGraph V | ¬ G.Connected} ≤
      ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
        ((Fintype.card V).choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (Fintype.card V - k)) := by
  classical
  let cutEvent : Finset V → Set (_root_.SimpleGraph V) := fun S ↦
    {G : _root_.SimpleGraph V | ∀ a ∈ S, ∀ b ∈ Finset.univ \ S, ¬ G.Adj a b}
  have hsub : {G : _root_.SimpleGraph V | ¬ G.Connected} ⊆
      ⋃ k ∈ Finset.Icc 1 (Fintype.card V / 2),
        ⋃ S ∈ (Finset.univ : Finset V).powersetCard k, cutEvent S := by
    intro G hG
    obtain ⟨S, hS1, hS2, hScut⟩ := exists_cut_finset_of_not_connected hcard hG
    refine Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hS1, hS2⟩) ?_
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩) ?_
    intro a ha b hb
    exact hScut a ha b (Finset.mem_sdiff.mp hb).2
  calc (G(V, p)).real {G : _root_.SimpleGraph V | ¬ G.Connected}
      ≤ (G(V, p)).real (⋃ k ∈ Finset.Icc 1 (Fintype.card V / 2),
          ⋃ S ∈ (Finset.univ : Finset V).powersetCard k, cutEvent S) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
          (G(V, p)).real (⋃ S ∈ (Finset.univ : Finset V).powersetCard k, cutEvent S) :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
          ∑ S ∈ (Finset.univ : Finset V).powersetCard k, (G(V, p)).real (cutEvent S) :=
        Finset.sum_le_sum fun k _ ↦ measureReal_biUnion_finset_le _ _
    _ = ∑ k ∈ Finset.Icc 1 (Fintype.card V / 2),
          ((Fintype.card V).choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (Fintype.card V - k)) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hterm : ∀ S ∈ (Finset.univ : Finset V).powersetCard k,
            (G(V, p)).real (cutEvent S) = (1 - (p : ℝ)) ^ (k * (Fintype.card V - k)) := by
          intro S hS
          have hScard : #S = k := (Finset.mem_powersetCard.mp hS).2
          have hcompl_card : #(Finset.univ \ S) = Fintype.card V - k := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ S),
              Finset.card_univ, hScard]
          rw [binomialRandom_real_forall_not_adj_finset disjoint_sdiff_self_right p,
            hScard, hcompl_card]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
          Finset.card_powersetCard, Finset.card_univ]

end PaperLib.SimpleGraph

namespace SimpleGraph

section Connectivity

private lemma choose_le_pow_div_two {n k : ℕ} (hk : 2 ≤ k) :
    (n.choose k : ℝ) ≤ (n : ℝ) ^ k / 2 := by
  have hfact : 2 ≤ k.factorial := by
    have h2 : (2 : ℕ).factorial ≤ k.factorial := Nat.factorial_le hk
    simpa using h2
  have hnat : 2 * n.choose k ≤ n ^ k :=
    calc 2 * n.choose k
        ≤ k.factorial * n.choose k := Nat.mul_le_mul_right _ hfact
      _ = n.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
      _ ≤ n ^ k := Nat.descFactorial_le_pow n k
  have hreal : (2 : ℝ) * (n.choose k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
  linarith

private lemma one_sub_pow_le_exp_neg_mul (p : unitInterval) (m : ℕ) :
    (1 - (p : ℝ)) ^ m ≤ Real.exp (-(m : ℝ) * (p : ℝ)) := by
  calc (1 - (p : ℝ)) ^ m
      ≤ Real.exp (-(p : ℝ)) ^ m :=
        pow_le_pow_left₀ (sub_nonneg.mpr p.2.2) (by linarith [Real.add_one_le_exp (-(p : ℝ))]) m
    _ = Real.exp (-(m : ℝ) * (p : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring

/-- **Polynomial decay of disconnection above the logarithmic threshold**: following Bollobás
(*Random Graphs*, 2001, pp. 164–165), on any finite vertex type `V` with `n = |V| ≥ 2`, whenever
`4 ≤ c` and `c * log n ≤ (n - 1) * p`, the disconnection probability under `G(V, p)` satisfies
`(G(V, p)).real {G | ¬ G.Connected} ≤ n ^ (3 - c)`. -/
theorem binomialRandom_real_not_connected_le_rpow {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {p : unitInterval} {c : ℝ} (hc : 4 ≤ c)
    (hp : c * Real.log (Fintype.card V : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) :
    (G(V, p)).real {G : SimpleGraph V | ¬ G.Connected} ≤ (Fintype.card V : ℝ) ^ (3 - c) := by
  set n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hcard
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
  have hIcc_split : Finset.Icc 1 (n / 2) = insert 1 (Finset.Icc 2 (n / 2)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_notMem : (1 : ℕ) ∉ Finset.Icc 2 (n / 2) := by simp
  let term : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (1 - (p : ℝ)) ^ (k * (n - k))
  have hterm1 : term 1 ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) := by
    have ht1 : term 1 = (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := by
      simp [term]
    have hexp1 : (1 - (p : ℝ)) ^ (n - 1) ≤ Real.exp (-c * Real.log (n : ℝ)) := by
      refine (one_sub_pow_le_exp_neg_mul p (n - 1)).trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hrpow1 : (n : ℝ) * Real.exp (-c * Real.log (n : ℝ)) = (n : ℝ) ^ (1 - c) := by
      calc (n : ℝ) * Real.exp (-c * Real.log (n : ℝ))
          = Real.exp (Real.log (n : ℝ)) * Real.exp (-c * Real.log (n : ℝ)) := by
            rw [Real.exp_log hn_pos]
        _ = Real.exp (Real.log (n : ℝ) * (1 - c)) := by rw [← Real.exp_add]; congr 1; ring
        _ = (n : ℝ) ^ (1 - c) := (Real.rpow_def_of_pos hn_pos (1 - c)).symm
    have hrpow_step : (n : ℝ) ^ (1 - c) ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) := by
      have hsplit : (n : ℝ) ^ (3 - c) = (n : ℝ) ^ (1 - c) * (n : ℝ) ^ (2 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have hsq : (2 : ℝ) ≤ (n : ℝ) ^ (2 : ℝ) := by
        rw [Real.rpow_two]; nlinarith
      rw [hsplit]
      have hpos : 0 ≤ (n : ℝ) ^ (1 - c) := Real.rpow_nonneg hn_pos.le _
      nlinarith
    calc term 1
        = (n : ℝ) * (1 - (p : ℝ)) ^ (n - 1) := ht1
      _ ≤ (n : ℝ) * Real.exp (-c * Real.log (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp1 hn_pos.le
      _ = (n : ℝ) ^ (1 - c) := hrpow1
      _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) := hrpow_step
  have hterm_ge2 : ∀ k ∈ Finset.Icc 2 (n / 2),
      term k ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (2 - c) := by
    intro k hk
    obtain ⟨hk2, hkn2⟩ := Finset.mem_Icc.mp hk
    have hk_le_n : k ≤ n := by omega
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have h2k_le : 2 * k ≤ n := by omega
    have h2k_real : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2k_le
    have hnk_ge : ((n - 1 : ℕ) : ℝ) / 2 ≤ ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk_le_n, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      linarith
    have hkp_ge : (k : ℝ) * (c / 2) * Real.log (n : ℝ) ≤
        ((k * (n - k) : ℕ) : ℝ) * (p : ℝ) := by
      have h1 : c / 2 * Real.log (n : ℝ) ≤ ((n - k : ℕ) : ℝ) * (p : ℝ) := by
        have hp_half : c / 2 * Real.log (n : ℝ) ≤ (((n - 1 : ℕ) : ℝ) / 2) * (p : ℝ) := by linarith
        exact hp_half.trans (mul_le_mul_of_nonneg_right hnk_ge p.2.1)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ))
      simpa [Nat.cast_mul, mul_assoc] using h2
    have hexp_k : (1 - (p : ℝ)) ^ (k * (n - k)) ≤
        Real.exp (-(k : ℝ) * (c / 2) * Real.log (n : ℝ)) := by
      refine (one_sub_pow_le_exp_neg_mul p (k * (n - k))).trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hchoose_k : (n.choose k : ℝ) ≤ (1 / 2 : ℝ) * Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
      refine (choose_le_pow_div_two hk2).trans_eq ?_
      have hpow : (n : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := by
        calc (n : ℝ) ^ k = (Real.exp (Real.log (n : ℝ))) ^ k := by rw [Real.exp_log hn_pos]
          _ = Real.exp ((k : ℝ) * Real.log (n : ℝ)) := (Real.exp_nat_mul _ _).symm
      rw [hpow]; ring
    have hexp_le : (k : ℝ) * Real.log (n : ℝ) + (-(k : ℝ) * (c / 2) * Real.log (n : ℝ)) ≤
        (2 - c) * Real.log (n : ℝ) := by
      have hslope : (k : ℝ) * (1 - c / 2) ≤ 2 - c := by nlinarith
      have hmul := mul_le_mul_of_nonneg_right hslope hlog_pos.le
      linarith
    calc term k
        ≤ ((1 / 2 : ℝ) * Real.exp ((k : ℝ) * Real.log (n : ℝ))) *
            Real.exp (-(k : ℝ) * (c / 2) * Real.log (n : ℝ)) := by
          refine mul_le_mul hchoose_k hexp_k (pow_nonneg (sub_nonneg.mpr p.2.2) _) (by positivity)
      _ = (1 / 2 : ℝ) *
            Real.exp ((k : ℝ) * Real.log (n : ℝ) + (-(k : ℝ) * (c / 2) * Real.log (n : ℝ))) := by
          rw [mul_assoc, ← Real.exp_add]
      _ ≤ (1 / 2 : ℝ) * Real.exp ((2 - c) * Real.log (n : ℝ)) := by
          gcongr
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (2 - c) := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ)) (2 - c)]
  have hsum_ge2 : ∑ k ∈ Finset.Icc 2 (n / 2), term k ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) := by
    have hcard_le : (#(Finset.Icc 2 (n / 2)) : ℝ) ≤ (n : ℝ) := by
      rw [Nat.card_Icc]
      exact_mod_cast (by omega : n / 2 + 1 - 2 ≤ n)
    have hrpow_mul : (n : ℝ) * (n : ℝ) ^ (2 - c) = (n : ℝ) ^ (3 - c) := by
      calc (n : ℝ) * (n : ℝ) ^ (2 - c)
          = (n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (2 - c) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) + (2 - c)) := (Real.rpow_add hn_pos 1 (2 - c)).symm
        _ = (n : ℝ) ^ (3 - c) := by congr 1; ring
    calc ∑ k ∈ Finset.Icc 2 (n / 2), term k
        ≤ ∑ _k ∈ Finset.Icc 2 (n / 2), (1 / 2 : ℝ) * (n : ℝ) ^ (2 - c) :=
          Finset.sum_le_sum hterm_ge2
      _ = (#(Finset.Icc 2 (n / 2)) : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 - c)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((1 / 2 : ℝ) * (n : ℝ) ^ (2 - c)) :=
          mul_le_mul_of_nonneg_right hcard_le (by positivity)
      _ = (1 / 2 : ℝ) * ((n : ℝ) * (n : ℝ) ^ (2 - c)) := by ring
      _ = (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) := by rw [hrpow_mul]
  calc (G(V, p)).real {G : SimpleGraph V | ¬ G.Connected}
      ≤ ∑ k ∈ Finset.Icc 1 (n / 2), term k :=
        PaperLib.SimpleGraph.binomialRandom_real_not_connected_le_sum hcard p
    _ = term 1 + ∑ k ∈ Finset.Icc 2 (n / 2), term k := by
        rw [hIcc_split, Finset.sum_insert h1_notMem]
    _ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) + (1 / 2 : ℝ) * (n : ℝ) ^ (3 - c) :=
        add_le_add hterm1 hsum_ge2
    _ = (n : ℝ) ^ (3 - c) := by ring

/-- **Inverse-cardinality disconnection bound**: on any finite vertex type `V` with `2 ≤ |V|`,
whenever `4 ≤ c` and `c * log |V| ≤ (|V| - 1) * p`,
`(G(V, p)).real {G | ¬ G.Connected} ≤ |V|⁻¹`. -/
theorem binomialRandom_real_not_connected_le_inv {V : Type*} [Fintype V]
    (hcard : 2 ≤ Fintype.card V) {p : unitInterval} {c : ℝ} (hc : 4 ≤ c)
    (hp : c * Real.log (Fintype.card V : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) * (p : ℝ)) :
    (G(V, p)).real {G : SimpleGraph V | ¬ G.Connected} ≤ (Fintype.card V : ℝ)⁻¹ := by
  refine (binomialRandom_real_not_connected_le_rpow hcard hc hp).trans ?_
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ Fintype.card V))
    (by linarith)

/-- **Asymptotic high-probability connectivity above `4 log n / (n - 1)`**: for any edge-probability
sequence `p : ℕ → unitInterval` satisfying `4 * log n ≤ (n - 1) * p n` eventually as `n → ∞`,
`(G(Fin n, p n)).real {G | G.Connected} → 1`. -/
theorem tendsto_binomialRandom_real_connected_one {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in Filter.atTop, 4 * Real.log (n : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.Connected})
      Filter.atTop (nhds 1) := by
  have hnc : Tendsto (fun n ↦ (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected})
      atTop (nhds 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    filter_upwards [hp, eventually_ge_atTop (2 : ℕ)] with n hpn hn2
    have hcard_n : 2 ≤ Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact hn2
    have hp_n : 4 * Real.log (Fintype.card (Fin n) : ℝ) ≤
        ((Fintype.card (Fin n) - 1 : ℕ) : ℝ) * (p n : ℝ) := by
      rw [Fintype.card_fin]; exact hpn
    exact (binomialRandom_real_not_connected_le_inv hcard_n le_rfl hp_n).trans_eq
      (by rw [Fintype.card_fin, one_div])
  have hcompl : ∀ n : ℕ, (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | G.Connected} =
      1 - (G(Fin n, p n)).real {G : SimpleGraph (Fin n) | ¬ G.Connected} := fun n ↦ by
    have heq : {G : SimpleGraph (Fin n) | G.Connected} =
        ({G : SimpleGraph (Fin n) | ¬ G.Connected})ᶜ := by ext G; simp
    rw [heq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet]
  simp_rw [hcompl]
  simpa using tendsto_const_nhds.sub hnc

end Connectivity

/-! ### 3. Finite benchmark evaluations and `[Nontrivial]` witnesses -/

section Witnesses

private lemma connected_fin_three_iff (G : SimpleGraph (Fin 3)) :
    G.Connected ↔ G.edgeSet.ncard = 2 ∨ G.edgeSet.ncard = 3 := by
  classical
  have hcard_eq : G.edgeSet.ncard = G.edgeFinset.card := by
    rw [← Set.ncard_coe_finset, coe_edgeFinset]
  have hle3 : G.edgeFinset.card ≤ 3 := by
    have h := Set.ncard_le_ncard G.edgeSet_subset_compl_diagSet (Set.toFinite _)
    have htop : (Sym2.diagSetᶜ : Set (Sym2 (Fin 3))).ncard = 3 := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]; decide
    omega
  rw [hcard_eq]
  constructor
  · intro hconn
    have hdeg : ∀ v : Fin 3, 1 ≤ G.degree v := fun v ↦
      hconn.preconnected.degree_pos_of_nontrivial v
    have hsum : 3 ≤ ∑ v : Fin 3, G.degree v :=
      calc 3 = ∑ _v : Fin 3, 1 := by decide
        _ ≤ ∑ v : Fin 3, G.degree v := Finset.sum_le_sum fun v _ ↦ hdeg v
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    omega
  · intro hcard
    have h2 : 2 ≤ G.edgeFinset.card := by omega
    have hsum : 4 ≤ ∑ v : Fin 3, G.degree v := by
      rw [G.sum_degrees_eq_twice_card_edges]; omega
    by_contra hnc
    have hall_le1 : ∀ v : Fin 3, G.degree v ≤ 1 := by
      intro v
      by_contra hv
      have hv2 : 2 ≤ G.degree v := by omega
      have hlt : G.degree v < 3 := by simpa using G.degree_lt_card_verts v
      have hdeg2 : #(G.neighborFinset v) = 2 := by
        rw [G.card_neighborFinset_eq_degree v]; omega
      have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
        Finset.mem_erase.mpr ⟨(G.ne_of_adj ((G.mem_neighborFinset v w).mp hw)).symm,
          Finset.mem_univ w⟩
      have heq_nb : G.neighborFinset v = Finset.univ.erase v :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [hdeg2, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
                Fintype.card_fin])
      have huniv : G.IsUniversal v := fun w hvw ↦ by
        have hw : w ∈ G.neighborFinset v := by
          rw [heq_nb]; exact Finset.mem_erase.mpr ⟨hvw.symm, Finset.mem_univ w⟩
        exact (G.mem_neighborFinset v w).mp hw
      exact hnc (Connected.of_isUniversal huniv)
    have hsum_le3 : ∑ v : Fin 3, G.degree v ≤ 3 :=
      calc ∑ v : Fin 3, G.degree v
          ≤ ∑ _v : Fin 3, 1 := Finset.sum_le_sum fun v _ ↦ hall_le1 v
        _ = 3 := by decide
    omega

/-- **Exact connectivity probability on `Fin 3`**: for every `p : unitInterval`,
`(G(Fin 3, p)).real {G | G.Connected} = 3 * p ^ 2 * (1 - p) + p ^ 3`. -/
theorem binomialRandom_real_connected_fin_three (p : unitInterval) :
    (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | G.Connected} =
      3 * (p : ℝ) ^ 2 * (1 - (p : ℝ)) + (p : ℝ) ^ 3 := by
  have heq : {G : SimpleGraph (Fin 3) | G.Connected} =
      {G : SimpleGraph (Fin 3) | G.edgeSet.ncard = 2} ∪
        {G : SimpleGraph (Fin 3) | G.edgeSet.ncard = 3} := by
    ext G; exact connected_fin_three_iff G
  have hdisj : Disjoint {G : SimpleGraph (Fin 3) | G.edgeSet.ncard = 2}
      {G : SimpleGraph (Fin 3) | G.edgeSet.ncard = 3} :=
    Set.disjoint_left.mpr fun G (h₂ : G.edgeSet.ncard = 2) (h₃ : G.edgeSet.ncard = 3) ↦ by omega
  rw [heq, measureReal_union hdisj (Set.toFinite _).measurableSet,
    binomialRandom_real_edgeSet_ncard_eq, binomialRandom_real_edgeSet_ncard_eq]
  simp only [Fintype.card_fin]
  have hc32 : (3 : ℕ).choose 2 = 3 := by decide
  rw [hc32]
  norm_num

/-- **Concrete `[Nontrivial]` benchmark witness on `Fin 3` at `p = 1 / 2`**: certifies on
`Nontrivial (Fin 3)` at `p = 1 / 2` that the codegree `|N_G(0) ∩ N_G(1)|` has exact law
`Bin(1, p ^ 2)`, `(G(Fin 3, p)).real {G | G.Connected} = 1 / 2`, and
`(G(Fin 3, p)).real {G | (G.neighborSet 0 ∩ G.neighborSet 1).ncard = 1} = 1 / 4`. -/
theorem exists_nontrivial_binomialRandom_connectivity_witness :
    Nontrivial (Fin 3) ∧ ∃ p : unitInterval,
      (p : ℝ) = 1 / 2 ∧
      HasLaw (fun G : SimpleGraph (Fin 3) ↦ (G.neighborSet 0 ∩ G.neighborSet 1).ncard)
        Bin(1, p ^ 2) G(Fin 3, p) ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) | G.Connected} = 1 / 2 ∧
      (G(Fin 3, p)).real {G : SimpleGraph (Fin 3) |
        (G.neighborSet 0 ∩ G.neighborSet 1).ncard = 1} = 1 / 4 := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hlaw : HasLaw (fun G : SimpleGraph (Fin 3) ↦ (G.neighborSet 0 ∩ G.neighborSet 1).ncard)
      Bin(1, half ^ 2) G(Fin 3, half) := by
    simpa using hasLaw_ncard_inter_neighborSet_binomialRandom
      (u := (0 : Fin 3)) (v := 1) (by decide) half
  refine ⟨inferInstance, half, rfl, hlaw, ?_, ?_⟩
  · rw [binomialRandom_real_connected_fin_three half]
    norm_num [half]
  · rw [hlaw.measureReal_eq (p := fun k : ℕ ↦ k = 1) (measurableSet_singleton 1)]
    change Bin(1, half ^ 2).real {1} = 1 / 4
    rw [binomial_real_self, coe_sq_unitInterval]
    norm_num [half]

/-- **Active interior-probability logarithmic-threshold witness on `Fin 16`**: certifies at the
interior edge probability `p = 9 / 10 ∈ (0, 1)` that `4 * log 16 ≤ 15 * p` holds actively and
`(G(Fin 16, p)).real {G | ¬ G.Connected} ≤ 1 / 16`. -/
theorem exists_nontrivial_binomialRandom_log_connectivity_witness :
    Nontrivial (Fin 16) ∧ ∃ p : unitInterval,
      0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧
      4 * Real.log (Fintype.card (Fin 16) : ℝ) ≤
        ((Fintype.card (Fin 16) - 1 : ℕ) : ℝ) * (p : ℝ) ∧
      (G(Fin 16, p)).real {G : SimpleGraph (Fin 16) | ¬ G.Connected} ≤ 1 / 16 := by
  let p : unitInterval := ⟨9 / 10, by norm_num, by norm_num⟩
  have hlog16 : Real.log (16 : ℝ) < 3 := by
    have hgt : (16 : ℝ) < Real.exp 3 := by
      have he : (271 / 100 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (271 / 100 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow ⊢
      linarith
    have h := Real.log_lt_log (by norm_num) hgt
    rwa [Real.log_exp] at h
  have hp_thresh : 4 * Real.log (Fintype.card (Fin 16) : ℝ) ≤
      ((Fintype.card (Fin 16) - 1 : ℕ) : ℝ) * (p : ℝ) := by
    simp only [Fintype.card_fin]
    change 4 * Real.log (16 : ℝ) ≤ ((16 - 1 : ℕ) : ℝ) * (9 / 10 : ℝ)
    norm_num
    linarith
  refine ⟨inferInstance, p, by norm_num [p], by norm_num [p], hp_thresh, ?_⟩
  have hbound := binomialRandom_real_not_connected_le_inv (V := Fin 16) (p := p) (c := 4)
    (by decide) le_rfl hp_thresh
  simpa [Fintype.card_fin, one_div] using hbound

end Witnesses

end SimpleGraph
