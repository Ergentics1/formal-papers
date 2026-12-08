module

public import PaperLib.Combinatorics.GirthRamseyTheory.RamseyArrows
public import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Basic
public import Mathlib.Probability.Moments.Variance

import PaperLib.Probability.Combinatorics.BinomialRandomGraph.Correlation
import PaperLib.Probability.Combinatorics.SetBernoulli.SecondMoment
import Mathlib.Data.Sym.Card
import TauCeti.Combinatorics.SimpleGraph.Counting
import TauCeti.Combinatorics.SimpleGraph.Measurable

/-!
# Subgraph Moments, Disappearance Thresholds, and Erdős's Ramsey Lower Bound

This module develops moment calculations, first-moment subgraph containment thresholds, Erdős's
1947 probabilistic lower bound on diagonal Ramsey numbers, and finite non-vacuity witnesses for
binomial and uniform Erdős–Rényi random graphs:

1. **Edge and subgraph copy moments and Markov disappearance threshold**:
   exact expectation and variance of `G.edgeSet.ncard` under `G(V, p)`, expectation of
   `SimpleGraph.labelledCopyCount`, falling-factorial and power Markov bounds for subgraph
   containment, and disappearance threshold limits as `|V| ^ |W| * p ^ |E(H)| → 0`.
2. **Erdős's 1947 diagonal Ramsey lower bound**:
   union bound on `k`-cliques and `k`-independent sets under `G(V, 1 / 2)`, quantitative
   existence of `k`-clique-free and `k`-independent-set-free graphs up to `2 ^ (k / 2)`, and the
   exponential bound `(2 : ℝ) ^ ((k : ℝ) / 2) < edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin k)) ⊤`
   for every `3 ≤ k`.
3. **Non-vacuity witnesses on `Fin 3`**:
   explicit nontrivial witnesses for `uniformRandom (Fin 3) 1` and `G(Fin 3, 1 / 2)`.

## Main declarations

- `SimpleGraph.integral_edgeSet_ncard_binomialRandom`,
  `SimpleGraph.variance_edgeSet_ncard_binomialRandom`:
  mean and variance of edge count under `G(V, p)`.
- `SimpleGraph.labelledCopyCount_eq_ncard_le_comap`,
  `SimpleGraph.integral_labelledCopyCount_binomialRandom`,
  `SimpleGraph.binomialRandom_real_one_le_labelledCopyCount_le`,
  `SimpleGraph.binomialRandom_real_one_le_labelledCopyCount_le_pow`,
  `PaperLib.SimpleGraph.binomialRandom_real_isContained_le`,
  `SimpleGraph.binomialRandom_real_isContained_le_pow`,
  `SimpleGraph.tendsto_binomialRandom_real_one_le_labelledCopyCount`,
  `PaperLib.SimpleGraph.tendsto_binomialRandom_real_isContained`:
  expected labelled subgraph copies, Markov upper bounds, and disappearance threshold limits.
- `SimpleGraph.binomialRandom_real_exists_isNClique_or_isNIndepSet_le`,
  `SimpleGraph.exists_cliqueFree_and_indepSetFree_of_choose_mul_lt_one`,
  `SimpleGraph.choose_mul_two_zpow_lt_one_of_le_rpow`,
  `SimpleGraph.exists_cliqueFree_and_indepSetFree_of_card_le_rpow`,
  `SimpleGraph.exists_cliqueFree_and_indepSetFree_of_card_le_floor`,
  `SimpleGraph.two_rpow_half_lt_edgeRamseyNumber₂_top`:
  Erdős's probabilistic Ramsey lower bound.
- `SimpleGraph.exists_nontrivial_uniformRandom_fin_three_witness`,
  `SimpleGraph.exists_nontrivial_binomialRandom_fin_three_witness`:
  concrete `Fin 3` non-vacuity witnesses.
-/

@[expose] public section

open MeasureTheory Measure ProbabilityTheory unitInterval
open scoped ENNReal Finset ProbabilityTheory

namespace SimpleGraph

private lemma card_filter_not_isDiag (V : Type*) [Fintype V] [DecidableEq V] :
    #((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)) = (Fintype.card V).choose 2 := by
  rw [← Fintype.card_of_subtype ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag))
    (p := fun x ↦ ¬ x.IsDiag) (fun x ↦ by simp), Sym2.card_subtype_not_diag]

/-! ### 1. Subgraph moments, Markov disappearance threshold, and Erdős's Ramsey lower bound -/

section MomentsAndRamsey

private lemma edgeSet_ncard_eq_sum_indicator {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (G.edgeSet.ncard : ℝ) =
      ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag),
        ({G' : SimpleGraph V | e ∈ G'.edgeSet} : Set (SimpleGraph V)).indicator
          (1 : SimpleGraph V → ℝ) G := by
  classical
  have hfin : G.edgeSet.Finite := Set.toFinite G.edgeSet
  rw [Set.ncard_eq_toFinset_card G.edgeSet hfin]
  have hsum : ∑ e ∈ (Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag),
        ({G' : SimpleGraph V | e ∈ G'.edgeSet} : Set (SimpleGraph V)).indicator
          (1 : SimpleGraph V → ℝ) G =
      ∑ _ ∈ ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)).filter (· ∈ G.edgeSet),
        (1 : ℝ) := by
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases he : e ∈ G.edgeSet <;> simp [he]
  have hfilt : ((Finset.univ : Finset (Sym2 V)).filter (¬ ·.IsDiag)).filter (· ∈ G.edgeSet) =
      hfin.toFinset := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨G.not_isDiag_of_mem_edgeSet h, h⟩⟩
  rw [hsum, hfilt, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma binomialRandom_real_mem_edgeSet {V : Type*} [Countable V] (p : unitInterval)
    {e : Sym2 V} (he : ¬ e.IsDiag) :
    (G(V, p)).real {G : SimpleGraph V | e ∈ G.edgeSet} = (p : ℝ) := by
  have hdisj : ({e} : Set (Sym2 V)) \ Sym2.diagSet = {e} := by ext x; simp +contextual [he]
  have hle : {G : SimpleGraph V | e ∈ G.edgeSet} = {G | fromEdgeSet {e} ≤ G} := by
    ext G; simp [fromEdgeSet_le, hdisj]
  have hfin : (fromEdgeSet ({e} : Set (Sym2 V))).edgeSet.Finite := by
    rw [edgeSet_fromEdgeSet]; exact (Set.finite_singleton e).sdiff
  rw [hle, binomialRandom_real_le p hfin, edgeSet_fromEdgeSet, hdisj, Set.ncard_singleton, pow_one]

private lemma binomialRandom_real_mem_edgeSet_inter_ne {V : Type*} [Countable V]
    (p : unitInterval) {e₁ e₂ : Sym2 V} (he₁ : ¬ e₁.IsDiag) (he₂ : ¬ e₂.IsDiag) (hne : e₁ ≠ e₂) :
    (G(V, p)).real ({G : SimpleGraph V | e₁ ∈ G.edgeSet} ∩
        {G : SimpleGraph V | e₂ ∈ G.edgeSet}) = (p : ℝ) * (p : ℝ) := by
  have hdisj : ({e₁, e₂} : Set (Sym2 V)) \ Sym2.diagSet = {e₁, e₂} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet,
      and_iff_left_iff_imp]; rintro (rfl | rfl) <;> assumption
  have heq : ({G : SimpleGraph V | e₁ ∈ G.edgeSet} ∩ {G : SimpleGraph V | e₂ ∈ G.edgeSet}) =
      {G : SimpleGraph V | fromEdgeSet ({e₁, e₂} : Set (Sym2 V)) ≤ G} := by
    ext G; simp [fromEdgeSet_le, hdisj, Set.insert_subset_iff]
  have hfin : (fromEdgeSet ({e₁, e₂} : Set (Sym2 V))).edgeSet.Finite := by
    rw [edgeSet_fromEdgeSet, hdisj]; exact Set.toFinite _
  rw [heq, binomialRandom_real_le p hfin, edgeSet_fromEdgeSet, hdisj, Set.ncard_pair hne, sq]

/-- **Expected edge count**: on a finite vertex set `V`, the expected number of edges under
`G(V, p)` equals `((Fintype.card V).choose 2 : ℝ) * (p : ℝ)`. -/
theorem integral_edgeSet_ncard_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    ∫ G, (G.edgeSet.ncard : ℝ) ∂G(V, p) = ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) := by
  classical
  let U : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU : #U = (Fintype.card V).choose 2 := card_filter_not_isDiag V
  have hfun : (fun G : SimpleGraph V ↦ (G.edgeSet.ncard : ℝ)) =
      fun G ↦ ∑ e ∈ U, ({G' : SimpleGraph V | e ∈ G'.edgeSet} : Set (SimpleGraph V)).indicator
        (1 : SimpleGraph V → ℝ) G := funext edgeSet_ncard_eq_sum_indicator
  rw [hfun, PaperLib.ProbabilityTheory.integral_sum_indicator_one G(V, p) U _
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hsum : ∑ e ∈ U, (G(V, p)).real {G : SimpleGraph V | e ∈ G.edgeSet} =
      ∑ _ ∈ U, (p : ℝ) :=
    Finset.sum_congr rfl fun e he ↦ binomialRandom_real_mem_edgeSet p (Finset.mem_filter.mp he).2
  rw [hsum, Finset.sum_const, nsmul_eq_mul, hU]

/-- **Edge-count variance**: on a finite vertex set `V`, the variance of `G.edgeSet.ncard` under
`G(V, p)` equals `((Fintype.card V).choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ))`. -/
theorem variance_edgeSet_ncard_binomialRandom {V : Type*} [Fintype V] (p : unitInterval) :
    Var[fun G : SimpleGraph V ↦ (G.edgeSet.ncard : ℝ); G(V, p)] =
      ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
  classical
  let U : Finset (Sym2 V) := Finset.univ.filter (¬ ·.IsDiag)
  have hU : #U = (Fintype.card V).choose 2 := card_filter_not_isDiag V
  let A : Sym2 V → Set (SimpleGraph V) := fun e ↦ {G' : SimpleGraph V | e ∈ G'.edgeSet}
  have hfun : (fun G : SimpleGraph V ↦ (G.edgeSet.ncard : ℝ)) =
      fun G ↦ ∑ e ∈ U, (A e).indicator (1 : SimpleGraph V → ℝ) G :=
    funext edgeSet_ncard_eq_sum_indicator
  rw [hfun, ProbabilityTheory.variance_sum_indicator_one_eq U (A := A)
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hdiag : ∑ e ∈ U, (G(V, p)).real (A e) * (1 - (G(V, p)).real (A e)) =
      ((Fintype.card V).choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hcongr : ∑ e ∈ U, (G(V, p)).real (A e) * (1 - (G(V, p)).real (A e)) =
        ∑ _ ∈ U, (p : ℝ) * (1 - (p : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by
        dsimp only [A]; rw [binomialRandom_real_mem_edgeSet p (Finset.mem_filter.mp he).2]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, hU, mul_assoc]
  rw [hdiag, add_eq_left]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.sum_filter]
  refine Finset.sum_eq_zero fun j hjU ↦ ?_
  split_ifs with hne
  swap; · rfl
  dsimp only [A]
  rw [binomialRandom_real_mem_edgeSet_inter_ne p (Finset.mem_filter.mp hi).2
    (Finset.mem_filter.mp hjU).2 hne.symm,
    binomialRandom_real_mem_edgeSet p (Finset.mem_filter.mp hi).2,
    binomialRandom_real_mem_edgeSet p (Finset.mem_filter.mp hjU).2, sub_self]

/-- Mathlib's `G.labelledCopyCount H` coincides with `{ι : W ↪ V | H ≤ G.comap ι}.ncard`. -/
theorem labelledCopyCount_eq_ncard_le_comap {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    G.labelledCopyCount H = {ι : W ↪ V | H ≤ G.comap ι}.ncard := by
  classical
  rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le,
    Finset.sum_boole, Nat.cast_id]
  have hset : ((Finset.univ.filter fun f : W ↪ V ↦ H.map f ≤ G) : Set (W ↪ V)) =
      {ι : W ↪ V | H ≤ G.comap ι} := by
    ext ι; simp [map_le_iff_le_comap]
  rw [← Set.ncard_coe_finset, hset]

/-- **Expected labelled subgraph copies**: for a pattern graph `H : SimpleGraph W` on a finite
vertex set `W` and a finite host vertex set `V`, the expectation of `G.labelledCopyCount H` under
`G(V, p)` is `((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard`. -/
theorem integral_labelledCopyCount_binomialRandom {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    ∫ G, (G.labelledCopyCount H : ℝ) ∂G(V, p) =
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard := by
  classical
  have hfun : (fun G : SimpleGraph V ↦ (G.labelledCopyCount H : ℝ)) =
      fun G ↦ ∑ ι ∈ (Finset.univ : Finset (W ↪ V)),
        ({G' : SimpleGraph V | H ≤ G'.comap ι} : Set (SimpleGraph V)).indicator
          (1 : SimpleGraph V → ℝ) G := by
    ext G
    rw [← card_injective_hom_eq_labelledCopyCount, card_injective_hom_eq_sum_map_le, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ι _ ↦ ?_
    by_cases hι : H ≤ G.comap ι <;> simp [map_le_iff_le_comap, hι]
  rw [hfun, PaperLib.ProbabilityTheory.integral_sum_indicator_one G(V, p) Finset.univ _
    (fun _ _ ↦ (Set.toFinite _).measurableSet)]
  have hterm : ∀ ι : W ↪ V,
      (G(V, p)).real {G : SimpleGraph V | H ≤ G.comap ι} = (p : ℝ) ^ H.edgeSet.ncard := by
    intro ι
    have hpre : {G : SimpleGraph V | H ≤ G.comap ι} =
        SimpleGraph.comap ι ⁻¹' {G' : SimpleGraph W | H ≤ G'} := rfl
    rw [hpre, measureReal_def,
      ← Measure.map_apply (measurable_comap ι) (Set.toFinite _).measurableSet,
      map_comap_binomialRandom ι.injective p, ← measureReal_def,
      binomialRandom_real_le p (Set.toFinite _)]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_embedding_eq, nsmul_eq_mul]

/-- **Markov containment bound** (falling-factorial form): on a finite vertex set `V`, the
probability under `G(V, p)` that `G` contains at least one labelled copy of `H` is at most
`((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard`. -/
theorem binomialRandom_real_one_le_labelledCopyCount_le {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    (G(V, p)).real {G : SimpleGraph V | 1 ≤ G.labelledCopyCount H} ≤
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard := by
  let S : Set (SimpleGraph V) := {G | 1 ≤ G.labelledCopyCount H}
  have hmS : MeasurableSet S := (Set.toFinite S).measurableSet
  have hle : ∫ G, S.indicator (1 : SimpleGraph V → ℝ) G ∂G(V, p) ≤
      ∫ G, (G.labelledCopyCount H : ℝ) ∂G(V, p) := by
    refine integral_mono Integrable.of_finite Integrable.of_finite fun G ↦ ?_
    by_cases hG : G ∈ S
    · simp only [Set.indicator_of_mem hG, Pi.one_apply]
      exact_mod_cast hG
    · simp only [Set.indicator_of_notMem hG]
      exact Nat.cast_nonneg _
  rwa [integral_indicator_one hmS, integral_labelledCopyCount_binomialRandom] at hle

/-- **Markov containment bound** (power form): `(G(V, p)).real {G | 1 ≤ G.labelledCopyCount H}` is
at most `(Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ H.edgeSet.ncard`. -/
theorem binomialRandom_real_one_le_labelledCopyCount_le_pow {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    (G(V, p)).real {G : SimpleGraph V | 1 ≤ G.labelledCopyCount H} ≤
      (Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ H.edgeSet.ncard := by
  refine (binomialRandom_real_one_le_labelledCopyCount_le p H).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 _)
  exact_mod_cast Nat.descFactorial_le_pow (Fintype.card V) (Fintype.card W)

/-- Subgraph containment bound in `H ⊑ G` form (power bound). -/
theorem binomialRandom_real_isContained_le_pow {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : SimpleGraph W) :
    (G(V, p)).real {G : SimpleGraph V | H ⊑ G} ≤
      (Fintype.card V : ℝ) ^ Fintype.card W * (p : ℝ) ^ H.edgeSet.ncard := by
  have heq : {G : SimpleGraph V | H ⊑ G} = {G : SimpleGraph V | 1 ≤ G.labelledCopyCount H} := by
    ext G; simp [Nat.one_le_iff_ne_zero]
  rw [heq]
  exact binomialRandom_real_one_le_labelledCopyCount_le_pow p H

/-- **Markov disappearance threshold** (`labelledCopyCount` form): along any sequence of finite
vertex sets `V r` and parameters `p r : unitInterval` with
`(Fintype.card (V r) : ℝ) ^ Fintype.card W * (p r : ℝ) ^ H.edgeSet.ncard → 0`, the probability
`(G(V r, p r)).real {G | 1 ≤ G.labelledCopyCount H}` tends to `0`. -/
theorem tendsto_binomialRandom_real_one_le_labelledCopyCount {W : Type*} [Fintype W]
    (H : SimpleGraph W) (V : ℕ → Type*) [∀ r, Fintype (V r)] (p : ℕ → unitInterval)
    (hlim : Filter.Tendsto
      (fun r ↦ (Fintype.card (V r) : ℝ) ^ Fintype.card W * (p r : ℝ) ^ H.edgeSet.ncard)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun r ↦ (G(V r, p r)).real {G : SimpleGraph (V r) | 1 ≤ G.labelledCopyCount H})
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun r ↦ binomialRandom_real_one_le_labelledCopyCount_le_pow (p r) H) hlim

end MomentsAndRamsey

end SimpleGraph

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-- Subgraph containment bound in `H ⊑ G` form (falling factorial). -/
theorem binomialRandom_real_isContained_le {V W : Type*} [Fintype V] [Fintype W]
    (p : unitInterval) (H : _root_.SimpleGraph W) :
    (G(V, p)).real {G : _root_.SimpleGraph V | H ⊑ G} ≤
      ((Fintype.card V).descFactorial (Fintype.card W) : ℝ) * (p : ℝ) ^ H.edgeSet.ncard := by
  have heq : {G : _root_.SimpleGraph V | H ⊑ G} =
      {G : _root_.SimpleGraph V | 1 ≤ G.labelledCopyCount H} := by
    ext G; simp [Nat.one_le_iff_ne_zero]
  rw [heq]
  exact binomialRandom_real_one_le_labelledCopyCount_le p H

/-- **Markov disappearance threshold** (`H ⊑ G` form): along any sequence of finite vertex sets
`V r` and parameters `p r : unitInterval` with
`(Fintype.card (V r) : ℝ) ^ Fintype.card W * (p r : ℝ) ^ H.edgeSet.ncard → 0`, the probability
`(G(V r, p r)).real {G | H ⊑ G}` tends to `0`. -/
theorem tendsto_binomialRandom_real_isContained {W : Type*} [Fintype W]
    (H : _root_.SimpleGraph W) (V : ℕ → Type*) [∀ r, Fintype (V r)] (p : ℕ → unitInterval)
    (hlim : Filter.Tendsto
      (fun r ↦ (Fintype.card (V r) : ℝ) ^ Fintype.card W * (p r : ℝ) ^ H.edgeSet.ncard)
      Filter.atTop (nhds 0)) :
    Filter.Tendsto
      (fun r ↦ (G(V r, p r)).real {G : _root_.SimpleGraph (V r) | H ⊑ G})
      Filter.atTop (nhds 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun r ↦ binomialRandom_real_isContained_le_pow (p r) H) hlim

end PaperLib.SimpleGraph

namespace SimpleGraph

section MomentsAndRamsey

private def cliqueSpanningGraph {V : Type*} (S : Set V) : SimpleGraph V where
  Adj u v := u ∈ S ∧ v ∈ S ∧ u ≠ v
  symm := ⟨fun _ _ h ↦ ⟨h.2.1, h.1, h.2.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.2.2 rfl⟩

private lemma edgeSet_cliqueSpanningGraph_ncard {V : Type*} (S : Finset V) :
    (cliqueSpanningGraph (S : Set V)).edgeSet.ncard = (#S).choose 2 := by
  classical
  have heq : (cliqueSpanningGraph (S : Set V)).edgeSet =
      ((S.offDiag.image Sym2.mk.uncurry : Finset (Sym2 V)) : Set (Sym2 V)) := by
    ext e
    induction e using Sym2.ind with | _ u v =>
    simp only [mem_edgeSet, cliqueSpanningGraph, Finset.mem_coe, Finset.mem_image,
      Finset.mem_offDiag, Prod.exists, Function.uncurry_apply_pair, Sym2.eq_iff]
    refine ⟨fun ⟨hu, hv, huv⟩ ↦ ⟨u, v, ⟨hu, hv, huv⟩, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    rintro ⟨a, b, ⟨ha, hb, hab⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    exacts [⟨ha, hb, hab⟩, ⟨hb, ha, hab.symm⟩]
  rw [heq, Set.ncard_coe_finset, Sym2.card_image_offDiag]

private lemma isNClique_iff_cliqueSpanningGraph_le {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {S : Finset V} (hS : #S = k) :
    G.IsNClique k S ↔ cliqueSpanningGraph (S : Set V) ≤ G := by
  rw [isNClique_iff, and_iff_left hS, isClique_iff]
  refine ⟨fun h u v huv ↦ h huv.1 huv.2.1 huv.2.2,
    fun h u hu v hv huv ↦ h ⟨hu, hv, huv⟩⟩

private lemma isNIndepSet_iff_disjoint_cliqueSpanningGraph {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {S : Finset V} (hS : #S = k) :
    G.IsNIndepSet k S ↔ Disjoint (cliqueSpanningGraph (S : Set V)).edgeSet G.edgeSet := by
  rw [← isNClique_compl, isNClique_iff, and_iff_left hS, isClique_iff, disjoint_edgeSet,
    disjoint_left]
  refine ⟨fun h u v huv hadj ↦ (h huv.1 huv.2.1 huv.2.2).2 hadj,
    fun h u hu v hv huv ↦ (G.compl_adj u v).mpr ⟨huv, h u v ⟨hu, hv, huv⟩⟩⟩

/-- **Erdős's 1947 bad-event union bound**: for `2 ≤ k`, under the fair random graph
`G(V, ⟨1 / 2, _⟩)`, the probability that `G` contains either a `k`-clique or a `k`-independent set
is at most `((Fintype.card V).choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ))`. -/
theorem binomialRandom_real_exists_isNClique_or_isNIndepSet_le {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) :
    (G(V, ⟨1 / 2, by norm_num, by norm_num⟩)).real
        {G : SimpleGraph V | (∃ S, G.IsNClique k S) ∨ (∃ S, G.IsNIndepSet k S)} ≤
      ((Fintype.card V).choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) := by
  classical
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let K : Finset (Finset V) := (Finset.univ : Finset V).powersetCard k
  have hK_card : #K = (Fintype.card V).choose k := by
    simp [K, Finset.card_powersetCard]
  let B : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (∃ S, G.IsNClique k S) ∨ (∃ S, G.IsNIndepSet k S)}
  let E : Finset V → Set (SimpleGraph V) :=
    fun S ↦ {G : SimpleGraph V | G.IsNClique k S} ∪ {G : SimpleGraph V | G.IsNIndepSet k S}
  have hsub : B ⊆ ⋃ S ∈ K, E S := by
    intro G hG
    rcases hG with ⟨S, hS⟩ | ⟨S, hS⟩
    · exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hS.card_eq⟩)
        (Or.inl hS)
    · exact Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S,
        (G.isNClique_compl.mpr hS).card_eq⟩) (Or.inr hS)
  have hE_prob : ∀ S ∈ K, (G(V, half)).real (E S) = (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) := by
    intro S hSK
    have hScard : #S = k := (Finset.mem_powersetCard.mp hSK).2
    let H : SimpleGraph V := cliqueSpanningGraph (S : Set V)
    have hHcard : H.edgeSet.ncard = k.choose 2 := by
      dsimp only [H]; rw [edgeSet_cliqueSpanningGraph_ncard, hScard]
    have hHpos : 0 < H.edgeSet.ncard := by
      rw [hHcard]; exact Nat.choose_pos hk
    obtain ⟨e₀, he₀⟩ := Set.ncard_pos (Set.toFinite H.edgeSet) |>.mp hHpos
    have hC : {G : SimpleGraph V | G.IsNClique k S} = {G : SimpleGraph V | H ≤ G} := by
      ext G; exact isNClique_iff_cliqueSpanningGraph_le hScard
    have hI : {G : SimpleGraph V | G.IsNIndepSet k S} = {G : SimpleGraph V | Disjoint H G} := by
      ext G; rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
        isNIndepSet_iff_disjoint_cliqueSpanningGraph hScard, disjoint_edgeSet]
    have hdisj : Disjoint {G : SimpleGraph V | H ≤ G} {G : SimpleGraph V | Disjoint H G} :=
      Set.disjoint_left.mpr fun G hle hd ↦
        Set.disjoint_left.mp (disjoint_edgeSet.mpr hd) he₀ (edgeSet_mono hle he₀)
    change (G(V, half)).real
      ({G : SimpleGraph V | G.IsNClique k S} ∪ {G : SimpleGraph V | G.IsNIndepSet k S}) = _
    rw [hC, hI, measureReal_union hdisj (Set.toFinite _).measurableSet,
      binomialRandom_real_le half (Set.toFinite _),
      binomialRandom_real_disjoint half (Set.toFinite _), hHcard]
    have hhalf : (half : ℝ) = 2⁻¹ := by norm_num [half]
    have hsub2 : (1 : ℝ) - 2⁻¹ = 2⁻¹ := by norm_num
    rw [hhalf, hsub2, ← two_mul, inv_pow, ← zpow_neg_one, ← zpow_natCast (2 : ℝ) (k.choose 2),
      ← zpow_mul, mul_neg_one]
    have h21 : (2 : ℝ) * (2 : ℝ) ^ (-(k.choose 2 : ℤ)) =
        (2 : ℝ) ^ (1 : ℤ) * (2 : ℝ) ^ (-(k.choose 2 : ℤ)) := by simp
    rw [h21, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), sub_eq_add_neg]
  calc
    (G(V, half)).real B ≤ (G(V, half)).real (⋃ S ∈ K, E S) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ K, (G(V, half)).real (E S) := measureReal_biUnion_finset_le K E
    _ = ∑ _ ∈ K, (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) := Finset.sum_congr rfl hE_prob
    _ = ((Fintype.card V).choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hK_card]

/-- Whenever `2 ≤ k` and `((Fintype.card V).choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) < 1`,
there exists a simple graph `G : SimpleGraph V` that is simultaneously `k`-clique-free and
`k`-independent-set-free. -/
theorem exists_cliqueFree_and_indepSetFree_of_choose_mul_lt_one {V : Type*} [Fintype V] {k : ℕ}
    (hk : 2 ≤ k)
    (hlt : ((Fintype.card V).choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) < 1) :
    ∃ G : SimpleGraph V, G.CliqueFree k ∧ G.IndepSetFree k := by
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let B : Set (SimpleGraph V) :=
    {G : SimpleGraph V | (∃ S, G.IsNClique k S) ∨ (∃ S, G.IsNIndepSet k S)}
  have hBle : (G(V, half)).real B < 1 :=
    (binomialRandom_real_exists_isNClique_or_isNIndepSet_le (V := V) hk).trans_lt hlt
  have hcompl_pos : 0 < (G(V, half)).real Bᶜ := by
    rw [probReal_compl_eq_one_sub (Set.toFinite B).measurableSet]
    linarith
  have hne : Bᶜ.Nonempty := by
    by_contra! hempty
    simp [hempty] at hcompl_pos
  obtain ⟨G, hG⟩ := hne
  simp only [B, Set.mem_compl_iff, Set.mem_ofPred_eq, not_or, not_exists] at hG
  exact ⟨G, hG.1, hG.2⟩

private lemma two_rpow_one_add_half_lt_factorial {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ (1 + (k : ℝ) / 2) < (k.factorial : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hsq : ((2 : ℝ) ^ (1 + (3 : ℝ) / 2)) ^ 2 < ((Nat.factorial 3 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num [Nat.factorial]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  | succ k hk ih =>
    have hsqrt2 : (2 : ℝ) ^ ((1 : ℝ) / 2) < 4 := by
      have hsq : ((2 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 < (4 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have hk4 : (4 : ℝ) ≤ (k + 1 : ℝ) := by exact_mod_cast (by omega : 4 ≤ k + 1)
    have hsplit : 1 + ((k + 1 : ℕ) : ℝ) / 2 = (1 + (k : ℝ) / 2) + 1 / 2 := by
      push_cast; ring
    rw [hsplit, Real.rpow_add (by norm_num), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, mul_comm ((k : ℝ) + 1)]
    exact mul_lt_mul'' ih (hsqrt2.trans_le hk4) (by positivity) (by positivity)

/-- Quantitative Erdős inequality: for `3 ≤ k` and `(n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)`,
`(n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) < 1`. -/
theorem choose_mul_two_zpow_lt_one_of_le_rpow {n k : ℕ} (hk : 3 ≤ k)
    (hn : (n : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)) :
    (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) < 1 := by
  by_cases hnk : n < k
  · simp [Nat.choose_eq_zero_of_lt hnk]
  · have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hchoose_le : (n.choose k : ℝ) ≤ (n : ℝ) ^ k / (k.factorial : ℝ) := by
      rw [le_div_iff₀ hfac_pos]
      have hnat : n.choose k * k.factorial ≤ n ^ k := by
        rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.descFactorial_le_pow n k
      exact_mod_cast hnat
    have hpow_le : (n : ℝ) ^ k ≤ (2 : ℝ) ^ ((k : ℝ) ^ 2 / 2) := by
      calc
        (n : ℝ) ^ k ≤ ((2 : ℝ) ^ ((k : ℝ) / 2)) ^ k :=
          pow_le_pow_left₀ (Nat.cast_nonneg n) hn k
        _ = (2 : ℝ) ^ ((k : ℝ) ^ 2 / 2) := by
          rw [← Real.rpow_natCast _ k, ← Real.rpow_mul (by norm_num)]
          congr 1; ring
    have hchoose2 : ((k.choose 2 : ℕ) : ℝ) = ((k : ℝ) ^ 2 - (k : ℝ)) / 2 := by
      have h2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right, mul_comm]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self k).two_dvd
      have h2r : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
        have hk1 : 1 ≤ k := by omega
        have := congrArg (Nat.cast (R := ℝ)) h2
        simpa [Nat.cast_sub hk1] using this
      linarith
    have hzpow : (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) =
        (2 : ℝ) ^ (1 - ((k : ℝ) ^ 2 - (k : ℝ)) / 2) := by
      rw [← Real.rpow_intCast]
      congr 1
      push_cast
      rw [hchoose2]
    have hprod_le : (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) ≤
        (2 : ℝ) ^ (1 + (k : ℝ) / 2) / (k.factorial : ℝ) := by
      calc
        (n.choose k : ℝ) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ))
          ≤ ((n : ℝ) ^ k / (k.factorial : ℝ)) * (2 : ℝ) ^ (1 - (k.choose 2 : ℤ)) :=
            mul_le_mul_of_nonneg_right hchoose_le (by positivity)
        _ ≤ ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 2) / (k.factorial : ℝ)) *
              (2 : ℝ) ^ (1 - ((k : ℝ) ^ 2 - (k : ℝ)) / 2) := by
            rw [hzpow]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hpow_le hfac_pos.le)
              (by positivity)
        _ = ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 2) *
              (2 : ℝ) ^ (1 - ((k : ℝ) ^ 2 - (k : ℝ)) / 2)) / (k.factorial : ℝ) :=
            div_mul_eq_mul_div _ _ _
        _ = (2 : ℝ) ^ (1 + (k : ℝ) / 2) / (k.factorial : ℝ) := by
            rw [← Real.rpow_add (by norm_num)]
            congr 2; ring
    exact hprod_le.trans_lt ((div_lt_one hfac_pos).mpr (two_rpow_one_add_half_lt_factorial hk))

/-- For `3 ≤ k` and `(Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)`, there exists a simple graph
`G : SimpleGraph V` having neither a `k`-clique nor a `k`-independent set. -/
theorem exists_cliqueFree_and_indepSetFree_of_card_le_rpow {V : Type*} [Fintype V] {k : ℕ}
    (hk : 3 ≤ k) (hV : (Fintype.card V : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2)) :
    ∃ G : SimpleGraph V, G.CliqueFree k ∧ G.IndepSetFree k :=
  exists_cliqueFree_and_indepSetFree_of_choose_mul_lt_one (by omega)
    (choose_mul_two_zpow_lt_one_of_le_rpow hk hV)

/-- Floor-form existence: for `3 ≤ k` and `Fintype.card V ≤ ⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊`, there
exists `G : SimpleGraph V` with `G.CliqueFree k ∧ G.IndepSetFree k`. -/
theorem exists_cliqueFree_and_indepSetFree_of_card_le_floor {V : Type*} [Fintype V] {k : ℕ}
    (hk : 3 ≤ k) (hV : Fintype.card V ≤ ⌊(2 : ℝ) ^ ((k : ℝ) / 2)⌋₊) :
    ∃ G : SimpleGraph V, G.CliqueFree k ∧ G.IndepSetFree k := by
  refine exists_cliqueFree_and_indepSetFree_of_card_le_rpow hk ?_
  exact (Nat.cast_le.mpr hV).trans (Nat.floor_le (by positivity))

/-- **Erdős's 1947 exponential lower bound for diagonal Ramsey numbers**: for every integer
`3 ≤ k`, `(2 : ℝ) ^ ((k : ℝ) / 2) < (edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin k)) ⊤ : ℝ)`. -/
theorem two_rpow_half_lt_edgeRamseyNumber₂_top {k : ℕ} (hk : 3 ≤ k) :
    (2 : ℝ) ^ ((k : ℝ) / 2) <
      (edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) : ℝ) := by
  by_contra! hle
  set R : ℕ := edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k))
  obtain ⟨G, hcf, hif⟩ :=
    exists_cliqueFree_and_indepSetFree_of_card_le_rpow (V := Fin R) hk (by simpa using hle)
  have hRamsey : (⊤ : SimpleGraph (Fin R)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin k)) (⊤ : SimpleGraph (Fin k)) :=
    isEdgeRamsey₂_top_edgeRamseyNumber₂ _ _
  classical
  let C : (⊤ : SimpleGraph (Fin R)).EdgeLabeling (Fin 2) :=
    EdgeLabeling.mk (fun u v _ ↦ if G.Adj u v then 0 else 1)
      (fun u v _ ↦ by simp [G.adj_comm])
  rcases isEdgeRamsey₂_iff.mp hRamsey C with h0 | h1
  · have hle0 : C.labelGraph 0 ≤ G := by
      intro u v huv
      obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
      change C.get u v hadj = 0 at hC
      rw [EdgeLabeling.get_mk] at hC
      by_contra hnot
      simp [hnot] at hC
    exact ((not_cliqueFree_iff_top_isContained k).mpr (h0.mono_right hle0)) hcf
  · have hle1 : C.labelGraph 1 ≤ Gᶜ := by
      intro u v huv
      obtain ⟨hadj, hC⟩ := (EdgeLabeling.labelGraph_adj u v).mp huv
      change C.get u v hadj = 1 at hC
      rw [EdgeLabeling.get_mk] at hC
      refine (G.compl_adj u v).mpr ⟨hadj, fun hGuv ↦ ?_⟩
      simp [hGuv] at hC
    exact ((not_cliqueFree_iff_top_isContained k).mpr (h1.mono_right hle1))
      (G.cliqueFree_compl.mpr hif)

/-! ### 2. Non-vacuity witnesses on `Fin 3` -/

/-- Non-vacuity witness on `Fin 3` for `uniformRandom (Fin 3) 1`: `Fin 3` is nontrivial,
`uniformRandom (Fin 3) 1` is a probability measure supported on the `3` single-edge graphs with
singleton mass `1 / 3`, and assigns mass `0` to `⊥` and `⊤`. -/
theorem exists_nontrivial_uniformRandom_fin_three_witness :
    Nontrivial (Fin 3) ∧
      IsProbabilityMeasure (uniformRandom (Fin 3) 1) ∧
      (uniformRandom (Fin 3) 1).real {fromEdgeSet {s((0 : Fin 3), 1)}} = 1 / 3 ∧
      (uniformRandom (Fin 3) 1).real {⊥} = 0 ∧
      (uniformRandom (Fin 3) 1).real {⊤} = 0 := by
  have hprob : IsProbabilityMeasure (uniformRandom (Fin 3) 1) :=
    isProbabilityMeasure_uniformRandom (by decide)
  have h1 : (fromEdgeSet ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3)))).edgeSet.ncard = 1 := by
    have hdisj : ({s((0 : Fin 3), 1)} : Set (Sym2 (Fin 3))) \ Sym2.diagSet =
        {s((0 : Fin 3), 1)} := by
      ext e; simp +contextual
    rw [edgeSet_fromEdgeSet, hdisj, Set.ncard_singleton]
  have htop : (⊤ : SimpleGraph (Fin 3)).edgeSet.ncard = 3 := by
    rw [edgeSet_top, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Sym2.card_diagSet_compl]
    decide
  refine ⟨inferInstance, hprob, ?_, ?_, ?_⟩
  · rw [uniformRandom_real_singleton, ite_eq_left h1, Fintype.card_fin]
    norm_num [Nat.choose]
  · simp
  · rw [uniformRandom_real_singleton, htop]
    norm_num

/-- Non-vacuity witness on `Fin 3` for `G(Fin 3, 1 / 2)` verifying expected edge count `3 / 2`,
edge-count variance `3 / 4`, conditioning equivalence at `m = 1`, and existence of a `3`-clique-free
and `3`-independent-set-free graph on `Fin 2`. -/
theorem exists_nontrivial_binomialRandom_fin_three_witness :
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    Nontrivial (SimpleGraph (Fin 3)) ∧
      (∫ G, (G.edgeSet.ncard : ℝ) ∂G(Fin 3, half)) = 3 / 2 ∧
      Var[fun G : SimpleGraph (Fin 3) ↦ (G.edgeSet.ncard : ℝ); G(Fin 3, half)] = 3 / 4 ∧
      (G(Fin 3, half))[|{G : SimpleGraph (Fin 3) | G.edgeSet.ncard = 1}] =
        uniformRandom (Fin 3) 1 ∧
      (∃ G : SimpleGraph (Fin 2), G.CliqueFree 3 ∧ G.IndepSetFree 3) := by
  intro half
  refine ⟨inferInstance, ?_, ?_, ?_, ?_⟩
  · rw [integral_edgeSet_ncard_binomialRandom, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · rw [variance_edgeSet_ncard_binomialRandom, Fintype.card_fin]
    norm_num [half, Nat.choose]
  · exact cond_binomialRandom_edgeSet_ncard_eq (by norm_num [half]) (by norm_num [half]) (by decide)
  · refine exists_cliqueFree_and_indepSetFree_of_card_le_rpow (V := Fin 2) (by decide) ?_
    rw [Fintype.card_fin]
    have hsq : ((2 : ℝ) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq

end MomentsAndRamsey

end SimpleGraph
