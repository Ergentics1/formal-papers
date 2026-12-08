module

public import PaperLib.Combinatorics.Hypergraph.EdgeColoring
public import PaperLib.Topology.MetricSpace.NaorNeimanAssouad.WeightedLocalLemma
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Nibble Isolated Matching Expectation and Thinning Step

This module formalizes a single randomized nibble and vertex-thinning step on a finite linear
`k`-uniform hypergraph `H : UniformHypergraph k V`. Each hyperedge `e ∈ H.edges` is sampled
independently with probability `p = δ / D_t`, and `isolatedMatching H ω` retains those sampled
edges whose conflict neighborhoods `edgeConflictFinset H e` contain no other sampled edges.

For nearly `D_t`-regular linear `k`-uniform hypergraphs (`k ≥ 3`), every vertex `u` is matched
with probability `matchedVertexProb H p u` tightly concentrated below `nibbleMStar k D_t ε_t δ`,
enabling a random thinning `thinSurviveProb H p mStar u` that equalizes vertex survival
probabilities to `1 - mStar`. Using an exact inclusion-exclusion expansion over subsets
`T ⊆ e.erase v`, we show that the expected survival weight of `e.erase v` approximates
`(1 - mStar) ^ (k - 1)` within `2 ^ (k + 4) * k ^ 4 / D_t`, and summing over all edges incident
to `v` approximates `(1 - mStar) ^ (k - 1) * H.degree v` within `2 ^ (k + 5) * k ^ 4`.

## Main declarations

- `TauCeti.UniformHypergraph.isolatedMatching`, `isolatedMatching_subset`,
  `isolatedMatching_pairwiseDisjoint`, `mem_isolatedMatching_iff`, `edgeConflictFinset`,
  `card_edgeConflictFinset_eq_of_isLinear`, `card_inter_edgeConflictFinset_le_of_isLinear`.
- `TauCeti.UniformHypergraph.edgeBernoulliWeight`, `isProbWeight_edgeBernoulliWeight`,
  `weightedPiProb_mem_isolatedMatching_eq`, `weightedPiProb_forall_mem_isolatedMatching_eq`,
  `weightedPiProb_forall_mem_isolatedMatching_eq_zero`, `matchedVertexProb`,
  `weightedPiProb_mem_biUnion_isolatedMatching_eq`.
- `Combinatorics.LinearNibble.nibbleMStar`, `TauCeti.UniformHypergraph.matchedVertexProb_bounds`,
  `TauCeti.UniformHypergraph.thinSurviveProb`, `TauCeti.UniformHypergraph.thinSurviveProb_nonneg`,
  `TauCeti.UniformHypergraph.thinSurviveProb_le_one`,
  `TauCeti.UniformHypergraph.one_sub_thinSurviveProb_le`,
  `TauCeti.UniformHypergraph.one_sub_matchedVertexProb_mul_thinSurviveProb`.
- `TauCeti.UniformHypergraph.edgeSurviveExpect`, `survivingEdgeMean_approx`,
  `sum_edgeSurviveExpect_approx`.

## Formalization notes

None.
-/

public section

open Finset Metric.NaorNeiman

namespace Combinatorics.LinearNibble

/-- Target upper bound `m*` on the single-step vertex matching probabilities. -/
noncomputable def nibbleMStar (k : ℕ) (D_t ε_t δ : ℝ) : ℝ :=
  δ * (1 + ε_t) * Real.exp (- (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t)

/-- Definitional unfolding of `Combinatorics.LinearNibble.nibbleMStar`. -/
lemma nibbleMStar_def (k : ℕ) (D_t ε_t δ : ℝ) :
    nibbleMStar k D_t ε_t δ =
      δ * (1 + ε_t) * Real.exp (- (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t) := by rfl

end Combinatorics.LinearNibble

open Combinatorics.LinearNibble

namespace TauCeti.UniformHypergraph

/-! ### 1. Isolated Matching and Conflict Neighborhood -/

section IsolatedMatching

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- The isolated matching `M_ω` selected from `H.edges` by a Boolean configuration `ω`: an edge
`e ∈ H.edges` belongs to `isolatedMatching H ω` iff `ω e = true` and every other intersecting edge
`f ∈ H.edges` satisfies `ω f = false`. -/
def isolatedMatching (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) : Finset (Finset V) :=
  (Finset.univ.filter fun e : ↥H.edges ↦
    ω e = true ∧ ∀ f : ↥H.edges, f ≠ e → ¬ Disjoint e.1 f.1 → ω f = false).image Subtype.val

/-- Definitional unfolding of `TauCeti.UniformHypergraph.isolatedMatching`. -/
lemma isolatedMatching_def (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) :
    isolatedMatching H ω =
      (Finset.univ.filter fun e : ↥H.edges ↦
        ω e = true ∧ ∀ f : ↥H.edges, f ≠ e → ¬ Disjoint e.1 f.1 → ω f = false).image
          Subtype.val := by rfl

/-- Every hyperedge in `isolatedMatching H ω` belongs to `H.edges`. -/
theorem isolatedMatching_subset (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) :
    isolatedMatching H ω ⊆ H.edges := fun _ he ↦ by
  rcases Finset.mem_image.mp he with ⟨f, _, rfl⟩; exact f.2

/-- Membership characterization of `TauCeti.UniformHypergraph.isolatedMatching`. -/
@[simp] theorem mem_isolatedMatching_iff {H : UniformHypergraph k V} {ω : ↥H.edges → Bool}
    {e : Finset V} :
    e ∈ isolatedMatching H ω ↔
      ∃ he : e ∈ H.edges,
        ω ⟨e, he⟩ = true ∧ ∀ f : ↥H.edges, f ≠ ⟨e, he⟩ → ¬ Disjoint e f.1 → ω f = false := by
  constructor
  · intro he
    rcases Finset.mem_image.mp he with ⟨⟨e', he'⟩, hf, rfl⟩
    exact ⟨he', (Finset.mem_filter.mp hf).2⟩
  · rintro ⟨he, htrue, hisol⟩
    exact Finset.mem_image.mpr
      ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue, hisol⟩, rfl⟩

/-- Subtype-edge membership characterization of `TauCeti.UniformHypergraph.isolatedMatching`. -/
theorem val_mem_isolatedMatching_iff {H : UniformHypergraph k V} {ω : ↥H.edges → Bool}
    {e : ↥H.edges} :
    e.1 ∈ isolatedMatching H ω ↔
      ω e = true ∧ ∀ f : ↥H.edges, f ≠ e → ¬ Disjoint e.1 f.1 → ω f = false :=
  mem_isolatedMatching_iff.trans ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨e.2, h⟩⟩

/-- Distinct hyperedges in `isolatedMatching H ω` are pairwise disjoint. -/
theorem isolatedMatching_pairwiseDisjoint (H : UniformHypergraph k V) (ω : ↥H.edges → Bool) :
    (isolatedMatching H ω : Set (Finset V)).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_isolatedMatching_iff.mp (Finset.mem_coe.mp he₁) with ⟨h₁, _, hisol₁⟩
  rcases mem_isolatedMatching_iff.mp (Finset.mem_coe.mp he₂) with ⟨h₂, htrue₂, _⟩
  by_contra hnd
  have hfalse : ω ⟨e₂, h₂⟩ = false :=
    hisol₁ ⟨e₂, h₂⟩ (fun heq ↦ hne (congrArg Subtype.val heq).symm) hnd
  rw [htrue₂] at hfalse; cases hfalse

/-- The conflict neighborhood of `e : ↥H.edges`: all other hyperedges `f ≠ e` in `H` that
intersect `e`. -/
def edgeConflictFinset (H : UniformHypergraph k V) (e : ↥H.edges) : Finset ↥H.edges :=
  Finset.univ.filter fun f : ↥H.edges ↦ f ≠ e ∧ ¬ Disjoint e.1 f.1

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeConflictFinset`. -/
lemma edgeConflictFinset_def (H : UniformHypergraph k V) (e : ↥H.edges) :
    edgeConflictFinset H e = Finset.univ.filter fun f : ↥H.edges ↦ f ≠ e ∧ ¬ Disjoint e.1 f.1 := by
  rfl

/-- Membership characterization of `TauCeti.UniformHypergraph.edgeConflictFinset`. -/
@[simp] theorem mem_edgeConflictFinset_iff {H : UniformHypergraph k V} {e f : ↥H.edges} :
    f ∈ edgeConflictFinset H e ↔ f ≠ e ∧ ¬ Disjoint e.1 f.1 := by
  simp [edgeConflictFinset_def]

/-- In a linear `k`-uniform hypergraph `H`, the conflict neighborhood of `e` has cardinality
`∑ v ∈ e.1, (H.degree v - 1)`. -/
theorem card_edgeConflictFinset_eq_of_isLinear {H : UniformHypergraph k V} (hlin : H.IsLinear)
    (e : ↥H.edges) :
    #(edgeConflictFinset H e) = ∑ v ∈ e.1, (H.degree v - 1) := by
  let incOther : V → Finset ↥H.edges := fun v ↦
    Finset.univ.filter fun f : ↥H.edges ↦ f ≠ e ∧ v ∈ f.1
  have hdecomp : edgeConflictFinset H e = e.1.biUnion incOther := by
    ext f; simp only [mem_edgeConflictFinset_iff, Finset.mem_biUnion, incOther, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨hne, hnd⟩ ↦ let ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd; ⟨v, hv₁, hne, hv₂⟩,
      fun ⟨v, hv₁, hne, hv₂⟩ ↦ ⟨hne, Finset.not_disjoint_iff.mpr ⟨v, hv₁, hv₂⟩⟩⟩
  have hdisj : (e.1 : Set V).PairwiseDisjoint incOther := by
    intro v₁ hv₁ v₂ hv₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro f hf₁ hf₂
    rcases Finset.mem_filter.mp hf₁ with ⟨_, hne₁, hvf₁⟩
    rcases Finset.mem_filter.mp hf₂ with ⟨_, _, hvf₂⟩
    have hsub : ({v₁, v₂} : Finset V) ⊆ e.1 ∩ f.1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hv₁, hvf₁⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hv₂, hvf₂⟩
    have h2 : 2 ≤ #(e.1 ∩ f.1) := (Finset.card_pair hne).symm ▸ Finset.card_le_card hsub
    have h1 := hlin.card_inter_le_one e.2 f.2 fun heq ↦ hne₁ (Subtype.ext heq.symm); omega
  have hcard_inc : ∀ v ∈ e.1, #(incOther v) = H.degree v - 1 := fun v hv ↦ by
    have himg : (incOther v).image Subtype.val = (H.incEdges v).erase e.1 := by
      ext x; simp only [Finset.mem_image, incOther, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_erase, mem_incEdges_iff]
      exact ⟨fun ⟨⟨x', hx'⟩, ⟨hne, hmem⟩, hEq⟩ ↦
          hEq ▸ ⟨fun heq ↦ hne (Subtype.ext heq), hx', hmem⟩,
        fun ⟨hne, hx, hmem⟩ ↦ ⟨⟨x, hx⟩, ⟨fun heq ↦ hne (congrArg Subtype.val heq), hmem⟩, rfl⟩⟩
    rw [← Finset.card_image_of_injective (incOther v) Subtype.val_injective, himg,
      Finset.card_erase_of_mem (mem_incEdges_iff.mpr ⟨e.2, hv⟩), ← degree_def]
  rw [hdecomp, Finset.card_biUnion hdisj]; exact Finset.sum_congr rfl hcard_inc

/-- In a linear `k`-uniform hypergraph `H`, two disjoint edges `e₁` and `e₂` share at most `k ^ 2`
conflicting edges. -/
theorem card_inter_edgeConflictFinset_le_of_isLinear {H : UniformHypergraph k V}
    (hlin : H.IsLinear) {e₁ e₂ : ↥H.edges} (hdisj : Disjoint e₁.1 e₂.1) :
    #(edgeConflictFinset H e₁ ∩ edgeConflictFinset H e₂) ≤ k ^ 2 := by
  let box : Finset (V × V) := e₁.1 ×ˢ e₂.1
  let fiber : V × V → Finset ↥H.edges := fun p ↦
    Finset.univ.filter fun f : ↥H.edges ↦ p.1 ∈ f.1 ∧ p.2 ∈ f.1
  have hsub : edgeConflictFinset H e₁ ∩ edgeConflictFinset H e₂ ⊆ box.biUnion fiber := fun f hf ↦ by
    rcases Finset.mem_inter.mp hf with ⟨hf₁, hf₂⟩
    obtain ⟨u, hu₁, huf⟩ := Finset.not_disjoint_iff.mp (mem_edgeConflictFinset_iff.mp hf₁).2
    obtain ⟨v, hv₂, hvf⟩ := Finset.not_disjoint_iff.mp (mem_edgeConflictFinset_iff.mp hf₂).2
    exact Finset.mem_biUnion.mpr ⟨(u, v), Finset.mem_product.mpr ⟨hu₁, hv₂⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, huf, hvf⟩⟩
  have hfiber_le : ∀ p ∈ box, #(fiber p) ≤ 1 := by
    rintro ⟨u, v⟩ hp; rcases Finset.mem_product.mp hp with ⟨hu, hv⟩; dsimp only at hu hv
    have huv : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
    refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
    rcases Finset.mem_filter.mp hf₁ with ⟨_, hu₁, hv₁⟩
    rcases Finset.mem_filter.mp hf₂ with ⟨_, hu₂, hv₂⟩
    have hpair : ({u, v} : Finset V) ⊆ f₁.1 ∩ f₂.1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨hu₁, hu₂⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨hv₁, hv₂⟩
    have h2 : 2 ≤ #(f₁.1 ∩ f₂.1) := (Finset.card_pair huv).symm ▸ Finset.card_le_card hpair
    by_contra hne
    have h1 := hlin.card_inter_le_one f₁.2 f₂.2 (fun heq ↦ hne (Subtype.ext heq))
    omega
  calc #(edgeConflictFinset H e₁ ∩ edgeConflictFinset H e₂)
      ≤ #(box.biUnion fiber) := Finset.card_le_card hsub
    _ ≤ ∑ p ∈ box, #(fiber p) := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ box, 1 := Finset.sum_le_sum hfiber_le
    _ = k ^ 2 := by
        simp [box, Finset.card_product, H.edge_card e₁.1 e₁.2, H.edge_card e₂.1 e₂.2, sq]

end IsolatedMatching

/-! ### 2. Bernoulli Weight Space and Marginal Probabilities -/

section BernoulliWeightDef

variable {k : ℕ} {V : Type*}

/-- Independent Bernoulli coordinate weight on `↥H.edges`, assigning `p` to `true` and `1 - p` to
`false`. -/
def edgeBernoulliWeight (H : UniformHypergraph k V) (p : ℝ) : ↥H.edges → Bool → ℝ :=
  fun _ b ↦ if b then p else 1 - p

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeBernoulliWeight`. -/
lemma edgeBernoulliWeight_def (H : UniformHypergraph k V) (p : ℝ) :
    edgeBernoulliWeight H p = fun _ b ↦ if b then p else 1 - p := by rfl

/-- Evaluation of `edgeBernoulliWeight H p` at an edge and Boolean value. -/
@[simp] lemma edgeBernoulliWeight_apply (H : UniformHypergraph k V) (p : ℝ) (e : ↥H.edges)
    (b : Bool) : edgeBernoulliWeight H p e b = if b then p else 1 - p := by rfl

/-- For `0 ≤ p ≤ 1`, `edgeBernoulliWeight H p` is a valid probability weight family. -/
theorem isProbWeight_edgeBernoulliWeight (H : UniformHypergraph k V) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbWeight (edgeBernoulliWeight H p) := by
  refine ⟨fun _ b ↦ ?_, fun _ ↦ ?_⟩
  · cases b <;> simp <;> linarith
  · simp

private lemma weightedPiProb_forall_eq {α : Type*} [Fintype α]
    {β : α → Type*} [∀ a, Fintype (β a)] {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (S : Finset α) (target : ∀ a, β a) :
    weightedPiProb w (fun f ↦ ∀ a ∈ S, f a = target a) = ∏ a ∈ S, w a (target a) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp,
      weightedPiProb_true hw]
  | @insert a₀ S' ha₀ ih =>
    have hcongr : weightedPiProb w (fun f ↦ ∀ a ∈ insert a₀ S', f a = target a) =
        weightedPiProb w (fun f ↦ f a₀ = target a₀ ∧ ∀ a ∈ S', f a = target a) :=
      weightedPiProb_congr fun f ↦ Finset.forall_mem_insert a₀ S' (fun a ↦ f a = target a)
    have hindep := weightedPiProb_and_eq_mul_of_disjoint_support hw ({a₀} : Finset α)
      (fun f ↦ f a₀ = target a₀) (fun f ↦ ∀ a ∈ S', f a = target a)
      (fun f g hfg ↦ by rw [hfg a₀ (Finset.mem_singleton_self a₀)])
      (fun f g hfg ↦ forall₂_congr fun a ha ↦ by
        have hne : a ∉ ({a₀} : Finset α) := by
          simp only [Finset.mem_singleton]; exact fun h ↦ ha₀ (h ▸ ha)
        rw [hfg a hne])
    have hcoord : weightedPiProb w (fun f ↦ f a₀ = target a₀) = w a₀ (target a₀) := by
      rw [weightedPiProb_coord hw a₀ (fun b ↦ b = target a₀)]; simp
    rw [hcongr, hindep, hcoord, ih, Finset.prod_insert ha₀]

end BernoulliWeightDef

section BernoulliProb

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Exact probability that every edge in a pairwise-disjoint family `T` belongs to
`isolatedMatching H ω`. -/
theorem weightedPiProb_forall_mem_isolatedMatching_eq {H : UniformHypergraph k V} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (T : Finset ↥H.edges)
    (hdisj : ∀ e₁ ∈ T, ∀ e₂ ∈ T, e₁ ≠ e₂ → Disjoint e₁.1 e₂.1) :
    weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ ∀ e ∈ T, e.1 ∈ isolatedMatching H ω) =
      p ^ #T * (1 - p) ^ #(T.biUnion (edgeConflictFinset H)) := by
  let N : Finset ↥H.edges := T.biUnion (edgeConflictFinset H)
  have hdisjTN : Disjoint T N := Finset.disjoint_left.mpr fun x hxT hxN ↦ by
    rcases Finset.mem_biUnion.mp hxN with ⟨e, heT, hxe⟩
    rcases mem_edgeConflictFinset_iff.mp hxe with ⟨hne, hnd⟩
    exact hnd (hdisj e heT x hxT hne.symm)
  let target : ↥H.edges → Bool := fun a ↦ if a ∈ T then true else false
  have hcongr : ∀ ω : ↥H.edges → Bool,
      (∀ e ∈ T, e.1 ∈ isolatedMatching H ω) ↔ ∀ a ∈ T ∪ N, ω a = target a := fun ω ↦ by
    constructor
    · intro hm a ha
      rcases Finset.mem_union.mp ha with haT | haN
      · simp only [target, haT, ↓reduceIte]; exact (val_mem_isolatedMatching_iff.mp (hm a haT)).1
      · have haT : a ∉ T := Finset.disjoint_right.mp hdisjTN haN
        simp only [target, haT, ↓reduceIte]
        rcases Finset.mem_biUnion.mp haN with ⟨e, heT, hae⟩
        rcases mem_edgeConflictFinset_iff.mp hae with ⟨hne, hnd⟩
        exact (val_mem_isolatedMatching_iff.mp (hm e heT)).2 a hne hnd
    · intro hval e heT
      rw [val_mem_isolatedMatching_iff]
      refine ⟨by simpa [target, heT] using hval e (Finset.mem_union_left N heT), fun f hne hnd ↦ ?_⟩
      have hfN : f ∈ N :=
        Finset.mem_biUnion.mpr ⟨e, heT, mem_edgeConflictFinset_iff.mpr ⟨hne, hnd⟩⟩
      simpa [target,
        Finset.disjoint_right.mp hdisjTN hfN] using hval f (Finset.mem_union_right T hfN)
  rw [weightedPiProb_congr hcongr,
    weightedPiProb_forall_eq (isProbWeight_edgeBernoulliWeight H hp0 hp1) (T ∪ N) target,
    Finset.prod_union hdisjTN]
  have hprodT : ∏ a ∈ T, edgeBernoulliWeight H p a (target a) = p ^ #T :=
    (Finset.prod_congr rfl fun a ha ↦ by simp [target, ha]).trans (Finset.prod_const _)
  have hprodN : ∏ a ∈ N, edgeBernoulliWeight H p a (target a) = (1 - p) ^ #N :=
    (Finset.prod_congr rfl fun a ha ↦ by
      simp [target, Finset.disjoint_right.mp hdisjTN ha]).trans (Finset.prod_const _)
  rw [hprodT, hprodN]

/-- Exact probability that a single hyperedge `e` belongs to `isolatedMatching H ω`. -/
theorem weightedPiProb_mem_isolatedMatching_eq {H : UniformHypergraph k V} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (e : ↥H.edges) :
    weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ e.1 ∈ isolatedMatching H ω) =
      p * (1 - p) ^ #(edgeConflictFinset H e) := by
  simpa using weightedPiProb_forall_mem_isolatedMatching_eq hp0 hp1 {e} (by simp)

/-- If `T` contains two distinct intersecting hyperedges, the probability that all edges in `T`
belong to `isolatedMatching H ω` is `0`. -/
theorem weightedPiProb_forall_mem_isolatedMatching_eq_zero {H : UniformHypergraph k V} (p : ℝ)
    (T : Finset ↥H.edges) (hnd : ∃ e₁ ∈ T, ∃ e₂ ∈ T, e₁ ≠ e₂ ∧ ¬ Disjoint e₁.1 e₂.1) :
    weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ ∀ e ∈ T, e.1 ∈ isolatedMatching H ω) =
      0 := by
  have hfalse : ∀ ω, ¬ (∀ e ∈ T, e.1 ∈ isolatedMatching H ω) := fun ω h ↦ by
    rcases hnd with ⟨e₁, he₁, e₂, he₂, hne, hnd'⟩
    have h1 := (val_mem_isolatedMatching_iff.mp (h e₁ he₁)).2 e₂ hne.symm hnd'
    rw [(val_mem_isolatedMatching_iff.mp (h e₂ he₂)).1] at h1; cases h1
  rw [weightedPiProb_congr (Q := fun _ ↦ False) fun ω ↦ ⟨fun h ↦ hfalse ω h, False.elim⟩,
    weightedPiProb_false]

/-- Marginal vertex-matching probability `∑_{e ∋ u} p (1 - p)^{|N(e)|}`. -/
noncomputable def matchedVertexProb (H : UniformHypergraph k V) (p : ℝ) (u : V) : ℝ :=
  ∑ e ∈ (Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1),
    p * (1 - p) ^ #(edgeConflictFinset H e)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.matchedVertexProb`. -/
lemma matchedVertexProb_def (H : UniformHypergraph k V) (p : ℝ) (u : V) :
    matchedVertexProb H p u =
      ∑ e ∈ (Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1),
        p * (1 - p) ^ #(edgeConflictFinset H e) := by rfl

/-- Exact marginal probability that vertex `u` is covered by `isolatedMatching H ω`. -/
theorem weightedPiProb_mem_biUnion_isolatedMatching_eq {H : UniformHypergraph k V} {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (u : V) :
    weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ u ∈ (isolatedMatching H ω).biUnion id) =
      matchedVertexProb H p u := by
  let inc : Finset ↥H.edges := Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1
  have hev : ∀ ω, u ∈ (isolatedMatching H ω).biUnion id ↔
      ∃ e ∈ inc, e.1 ∈ isolatedMatching H ω := fun ω ↦ by
    simp only [Finset.mem_biUnion, id_eq, mem_isolatedMatching_iff, inc, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨e, ⟨he, htrue, hisol⟩, hu⟩ ↦ ⟨⟨e, he⟩, hu, he, htrue, hisol⟩,
      fun ⟨e, hu, he, htrue, hisol⟩ ↦ ⟨e.1, ⟨he, htrue, hisol⟩, hu⟩⟩
  have hdisj : ∀ ω, ∀ e₁ ∈ inc, ∀ e₂ ∈ inc, e₁ ≠ e₂ →
      e₁.1 ∈ isolatedMatching H ω → ¬ e₂.1 ∈ isolatedMatching H ω := by
    intro ω e₁ he₁ e₂ he₂ hne hm₁ hm₂
    have hnd : ¬ Disjoint e₁.1 e₂.1 := Finset.not_disjoint_iff.mpr
      ⟨u, (Finset.mem_filter.mp he₁).2, (Finset.mem_filter.mp he₂).2⟩
    have hfalse := (val_mem_isolatedMatching_iff.mp hm₁).2 e₂ hne.symm hnd
    rw [(val_mem_isolatedMatching_iff.mp hm₂).1] at hfalse; cases hfalse
  rw [weightedPiProb_congr hev,
    weightedPiProb_exists_mem_eq_sum_of_disjoint (edgeBernoulliWeight H p) inc _ hdisj,
    matchedVertexProb_def]
  exact Finset.sum_congr rfl fun e _ ↦ weightedPiProb_mem_isolatedMatching_eq hp0 hp1 e

end BernoulliProb

/-! ### 3. Target Ceiling `mStar`, Thinning Probabilities, and Degree Bounds -/

section ThinningAndDegreeBounds

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Vertex thinning probability `(1 - mStar) / (1 - matchedVertexProb H p u)`. -/
noncomputable def thinSurviveProb (H : UniformHypergraph k V) (p mStar : ℝ) (u : V) : ℝ :=
  (1 - mStar) / (1 - matchedVertexProb H p u)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.thinSurviveProb`. -/
lemma thinSurviveProb_def (H : UniformHypergraph k V) (p mStar : ℝ) (u : V) :
    thinSurviveProb H p mStar u = (1 - mStar) / (1 - matchedVertexProb H p u) := by rfl

private lemma card_filter_mem_edges_eq_degree (H : UniformHypergraph k V) (u : V) :
    #(Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1) = H.degree u := by
  have himg : (Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1).image Subtype.val = H.incEdges u := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, mem_incEdges_iff]
    exact ⟨fun ⟨f, hf, heq⟩ ↦ heq ▸ ⟨f.2, hf⟩, fun ⟨hx, hu⟩ ↦ ⟨⟨x, hx⟩, hu, rfl⟩⟩
  rw [← Finset.card_image_of_injective _ Subtype.val_injective, himg, degree_def]

private lemma exp_neg_sub_two_sq_le_one_sub {p : ℝ} (hp_half : p ≤ 1 / 2) :
    Real.exp (- (p + 2 * p ^ 2)) ≤ 1 - p := by
  have h1 : 1 + p + 2 * p ^ 2 ≤ Real.exp (p + 2 * p ^ 2) := by
    linarith [Real.add_one_le_exp (p + 2 * p ^ 2)]
  have hmul := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - p)
  have hpoly : 1 ≤ (1 + p + 2 * p ^ 2) * (1 - p) := by
    nlinarith [mul_nonneg (sq_nonneg p) (by linarith : 0 ≤ 1 - 2 * p)]
  calc Real.exp (- (p + 2 * p ^ 2))
      ≤ Real.exp (- (p + 2 * p ^ 2)) * (Real.exp (p + 2 * p ^ 2) * (1 - p)) :=
        le_mul_of_one_le_right (Real.exp_pos _).le (hpoly.trans hmul)
    _ = 1 - p := by rw [← mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]

private lemma nibble_params_basic {k : ℕ} {D_t ε_t δ : ℝ}
    (hk3 : 3 ≤ k) (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t)
    (_hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16) :
    (3 : ℝ) ≤ k ∧ (900 : ℝ) ≤ D_t ∧ ε_t ≤ 1 / 48 ∧ δ ≤ 1 / 48 ∧ 0 < δ / D_t ∧
      δ / D_t ≤ 1 / 2 ∧ - (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t ≤ 0 := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hDt900 : (900 : ℝ) ≤ D_t := by nlinarith
  have hε48 : ε_t ≤ 1 / 48 :=
    hε1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hδ48 : δ ≤ 1 / 48 := by nlinarith
  have hp_pos : 0 < δ / D_t := div_pos hδ0 (by linarith)
  have hp_half : δ / D_t ≤ 1 / 2 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have hexp_le : - (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t ≤ 0 := by
    have hmul := mul_le_mul_of_nonneg_left
      ((one_div_le_one_div_of_le (by norm_num) hDt900).trans (by linarith : 1 / 900 ≤ 1 - ε_t))
      (mul_pos (by linarith : (0 : ℝ) < k) hδ0).le
    rw [mul_div_assoc', mul_one, mul_sub, mul_one] at hmul; linarith
  exact ⟨hkR, hDt900, hε48, hδ48, hp_pos, hp_half, hexp_le⟩

private lemma edgeConflictFinset_card_bounds {H : UniformHypergraph k V} (hlin : H.IsLinear)
    {D_t ε_t : ℝ} (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧
      (H.degree v : ℝ) ≤ (1 + ε_t) * D_t) (e : ↥H.edges) :
    (k : ℝ) * ((1 - ε_t) * D_t - 1) ≤ (#(edgeConflictFinset H e) : ℝ) ∧
      (#(edgeConflictFinset H e) : ℝ) ≤ (k : ℝ) * ((1 + ε_t) * D_t - 1) := by
  rw [card_edgeConflictFinset_eq_of_isLinear hlin e, Nat.cast_sum]
  have hcast : ∀ v ∈ e.1, ((H.degree v - 1 : ℕ) : ℝ) = (H.degree v : ℝ) - 1 := fun v hv ↦ by
    have hpos : 1 ≤ H.degree v := by
      rw [degree_def]; exact Finset.card_pos.mpr ⟨e.1, mem_incEdges_iff.mpr ⟨e.2, hv⟩⟩
    simpa using Nat.cast_sub (R := ℝ) hpos
  rw [Finset.sum_congr rfl hcast]
  constructor
  · calc (k : ℝ) * ((1 - ε_t) * D_t - 1)
        = ∑ _v ∈ e.1, ((1 - ε_t) * D_t - 1) := by
            rw [Finset.sum_const, H.edge_card e.1 e.2, nsmul_eq_mul]
      _ ≤ ∑ v ∈ e.1, ((H.degree v : ℝ) - 1) :=
            Finset.sum_le_sum fun v _ ↦ by linarith [(hdeg v).1]
  · calc ∑ v ∈ e.1, ((H.degree v : ℝ) - 1)
        ≤ ∑ _v ∈ e.1, ((1 + ε_t) * D_t - 1) :=
            Finset.sum_le_sum fun v _ ↦ by linarith [(hdeg v).2]
      _ = (k : ℝ) * ((1 + ε_t) * D_t - 1) := by
            rw [Finset.sum_const, H.edge_card e.1 e.2, nsmul_eq_mul]

/-- Tight two-sided estimates on `matchedVertexProb` and `nibbleMStar` for a nearly `D_t`-regular
linear `k`-uniform hypergraph (`k ≥ 3`). -/
theorem matchedVertexProb_bounds {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (u : V) :
    matchedVertexProb H (δ / D_t) u ≤ nibbleMStar k D_t ε_t δ ∧
      nibbleMStar k D_t ε_t δ ≤ 1 / 2 ∧
      (1 / 4 : ℝ) * δ ≤ nibbleMStar k D_t ε_t δ ∧
      nibbleMStar k D_t ε_t δ - matchedVertexProb H (δ / D_t) u ≤
        4 * (k : ℝ) * δ * (ε_t + 1 / D_t) := by
  obtain ⟨hkR, hDt900, hε48, hδ48, hp_pos, hp_half, hexp_le⟩ :=
    nibble_params_basic hk3 hDt hε0 hε1 hδ0 hkδ
  have hDt_pos : 0 < D_t := by linarith
  let p : ℝ := δ / D_t
  let E : ℝ := - (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t
  let inc : Finset ↥H.edges := Finset.univ.filter fun e : ↥H.edges ↦ u ∈ e.1
  have hinc_card : (#inc : ℝ) = (H.degree u : ℝ) := by
    exact_mod_cast card_filter_mem_edges_eq_degree H u
  have hm_upper : matchedVertexProb H p u ≤ nibbleMStar k D_t ε_t δ := by
    have hterm : ∀ e ∈ inc, p * (1 - p) ^ #(edgeConflictFinset H e) ≤ p * Real.exp E := by
      intro e _
      have hN_lo := (edgeConflictFinset_card_bounds hlin hdeg e).1
      have hpow : (1 - p) ^ #(edgeConflictFinset H e) ≤
          Real.exp (- p) ^ #(edgeConflictFinset H e) :=
        pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (- p)]) _
      rw [← Real.exp_nat_mul] at hpow
      have hexp_arg : (#(edgeConflictFinset H e) : ℝ) * (- p) ≤ E := by
        have hmul := mul_le_mul_of_nonneg_right hN_lo hp_pos.le
        have hrw : (k : ℝ) * ((1 - ε_t) * D_t - 1) * p =
            (k : ℝ) * δ * (1 - ε_t) - (k : ℝ) * δ / D_t := by dsimp [p]; field_simp
        linarith
      exact mul_le_mul_of_nonneg_left (hpow.trans (Real.exp_le_exp.mpr hexp_arg)) hp_pos.le
    calc matchedVertexProb H p u
        ≤ ∑ _e ∈ inc, p * Real.exp E := Finset.sum_le_sum hterm
      _ = (H.degree u : ℝ) * p * Real.exp E := by
            rw [Finset.sum_const, nsmul_eq_mul, hinc_card]; ring
      _ ≤ ((1 + ε_t) * D_t) * p * Real.exp E :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdeg u).2 hp_pos.le)
              (Real.exp_pos _).le
      _ = nibbleMStar k D_t ε_t δ := by dsimp [p, E, nibbleMStar]; field_simp
  have hmStar_half : nibbleMStar k D_t ε_t δ ≤ 1 / 2 := by
    have hexp1 : Real.exp E ≤ 1 := Real.exp_le_one_iff.mpr hexp_le
    have hcoeff : δ * (1 + ε_t) ≤ 1 / 2 := by nlinarith
    calc nibbleMStar k D_t ε_t δ = δ * (1 + ε_t) * Real.exp E := rfl
      _ ≤ δ * (1 + ε_t) * 1 := mul_le_mul_of_nonneg_left hexp1 (by positivity)
      _ ≤ 1 / 2 := by linarith
  have hmStar_quarter : (1 / 4 : ℝ) * δ ≤ nibbleMStar k D_t ε_t δ := by
    have hE_ge : - (1 / 16 : ℝ) ≤ E := by
      dsimp [E]; nlinarith [show 0 ≤ (k : ℝ) * δ / D_t by positivity]
    have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp E :=
      (by norm_num : (1 / 4 : ℝ) ≤ 1 - 1 / 16).trans
        ((by linarith [Real.add_one_le_exp (- (1 / 16 : ℝ))] :
          1 - (1 / 16 : ℝ) ≤ Real.exp (- (1 / 16 : ℝ))).trans (Real.exp_le_exp.mpr hE_ge))
    calc (1 / 4 : ℝ) * δ = δ * 1 * (1 / 4) := by ring
      _ ≤ δ * (1 + ε_t) * Real.exp E :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hδ0.le) hexp_ge
              (by norm_num) (by positivity)
  have hdiff : nibbleMStar k D_t ε_t δ - matchedVertexProb H p u ≤
      4 * (k : ℝ) * δ * (ε_t + 1 / D_t) := by
    let E' : ℝ := - ((k : ℝ) * ((1 + ε_t) * D_t - 1) * (p + 2 * p ^ 2))
    have hE'_nonpos : E' ≤ 0 := by
      have h1pe_pos : 1 ≤ (1 + ε_t) * D_t := by nlinarith
      have hfac : 0 ≤ (k : ℝ) * ((1 + ε_t) * D_t - 1) := mul_nonneg (by linarith) (by linarith)
      dsimp [E']; nlinarith [show 0 ≤ p + 2 * p ^ 2 by positivity]
    have hterm_lo : ∀ e ∈ inc, p * Real.exp E' ≤ p * (1 - p) ^ #(edgeConflictFinset H e) := by
      intro e _
      have hN_hi := (edgeConflictFinset_card_bounds hlin hdeg e).2
      have hpow : (Real.exp (- (p + 2 * p ^ 2))) ^ #(edgeConflictFinset H e) ≤
          (1 - p) ^ #(edgeConflictFinset H e) :=
        pow_le_pow_left₀ (Real.exp_pos _).le (exp_neg_sub_two_sq_le_one_sub hp_half) _
      rw [← Real.exp_nat_mul] at hpow
      have harg : E' ≤ (#(edgeConflictFinset H e) : ℝ) * (- (p + 2 * p ^ 2)) := by
        have hmul := mul_le_mul_of_nonneg_right hN_hi (by positivity : 0 ≤ p + 2 * p ^ 2)
        dsimp [E']; linarith
      exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr harg).trans hpow) hp_pos.le
    have hm_lower : δ * (1 - ε_t) * Real.exp E' ≤ matchedVertexProb H p u := by
      calc δ * (1 - ε_t) * Real.exp E'
          = ((1 - ε_t) * D_t) * p * Real.exp E' := by dsimp [p]; field_simp
        _ ≤ (H.degree u : ℝ) * p * Real.exp E' :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hdeg u).1 hp_pos.le)
                (Real.exp_pos _).le
        _ = ∑ _e ∈ inc, p * Real.exp E' := by
              rw [Finset.sum_const, nsmul_eq_mul, hinc_card]; ring
        _ ≤ matchedVertexProb H p u := Finset.sum_le_sum hterm_lo
    have hgap_exp : Real.exp E - Real.exp E' ≤ 2 * (k : ℝ) * δ * ε_t + 3 * (k : ℝ) * δ / D_t := by
      have h1 : (k : ℝ) * ((1 + ε_t) * D_t - 1) * p =
          (k : ℝ) * δ * (1 + ε_t) - (k : ℝ) * δ / D_t := by dsimp [p]; field_simp
      have h2 : (k : ℝ) * ((1 + ε_t) * D_t - 1) * (2 * p ^ 2) ≤ 2 * (k : ℝ) * δ / D_t := by
        have hle1 : (k : ℝ) * ((1 + ε_t) * D_t - 1) * (2 * p ^ 2) ≤
            (2 * (1 + ε_t) * δ) * ((k : ℝ) * δ / D_t) := by
          have : (k : ℝ) * ((1 + ε_t) * D_t) * (2 * p ^ 2) =
              (2 * (1 + ε_t) * δ) * ((k : ℝ) * δ / D_t) := by dsimp [p]; field_simp
          nlinarith [show 0 ≤ 2 * p ^ 2 by positivity]
        nlinarith [show 2 * (1 + ε_t) * δ ≤ 1 by nlinarith, show 0 ≤
          (k : ℝ) * δ / D_t by positivity,
          show 2 * (k : ℝ) * δ / D_t = 2 * ((k : ℝ) * δ / D_t) by ring]
      have hEE' : E - E' ≤ 2 * (k : ℝ) * δ * ε_t + 3 * (k : ℝ) * δ / D_t := by
        have hsplit : E - E' = 2 * ((k : ℝ) * δ * ε_t) +
            ((k : ℝ) * ((1 + ε_t) * D_t - 1) * p - ((k : ℝ) * δ * (1 + ε_t) - (k : ℝ) * δ / D_t)) +
            (k : ℝ) * ((1 + ε_t) * D_t - 1) * (2 * p ^ 2) := by dsimp [E, E']; ring
        rw [hsplit, h1, sub_self, add_zero]
        linarith [show 0 ≤ (k : ℝ) * δ / D_t by positivity,
          show 2 * (k : ℝ) * δ * ε_t = 2 * ((k : ℝ) * δ * ε_t) by ring,
          show 2 * (k : ℝ) * δ / D_t = 2 * ((k : ℝ) * δ / D_t) by ring,
          show 3 * (k : ℝ) * δ / D_t = 3 * ((k : ℝ) * δ / D_t) by ring]
      by_cases hle : E' ≤ E
      · have hnn : 0 ≤ 1 - Real.exp (E' - E) := by
          linarith [Real.exp_le_one_iff.mpr (show E' - E ≤ 0 by linarith)]
        have hfac : Real.exp E - Real.exp E' = Real.exp E * (1 - Real.exp (E' - E)) := by
          rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
        rw [hfac]
        linarith [Real.add_one_le_exp (E' - E),
          mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr hexp_le) hnn]
      · linarith [Real.exp_le_exp.mpr (le_of_not_ge hle),
          show 0 ≤ 2 * (k : ℝ) * δ * ε_t + 3 * (k : ℝ) * δ / D_t by positivity]
    have hid : δ * (1 + ε_t) * Real.exp E - δ * (1 - ε_t) * Real.exp E' =
        (δ * (1 + ε_t)) * (Real.exp E - Real.exp E') + 2 * δ * ε_t * Real.exp E' := by ring
    have hterm1 : (δ * (1 + ε_t)) * (Real.exp E - Real.exp E') ≤
        2 * (k : ℝ) * δ * ε_t + 3 * (k : ℝ) * δ / D_t :=
      (mul_le_mul_of_nonneg_left hgap_exp (by positivity)).trans
        ((mul_le_mul_of_nonneg_right (by nlinarith : δ * (1 + ε_t) ≤ 1) (by positivity)).trans_eq
          (one_mul _))
    have hterm2 : 2 * δ * ε_t * Real.exp E' ≤ (k : ℝ) * δ * ε_t := by
      have h1 := mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hE'_nonpos)
        (by positivity : 0 ≤ 2 * δ * ε_t)
      nlinarith [show 0 ≤ δ * ε_t by positivity]
    have hcomb : 2 * (k : ℝ) * δ * ε_t + 3 * (k : ℝ) * δ / D_t + (k : ℝ) * δ * ε_t ≤
        4 * (k : ℝ) * δ * (ε_t + 1 / D_t) := by
      have : 0 ≤ (k : ℝ) * δ * ε_t := by positivity
      have : 0 ≤ (k : ℝ) * δ / D_t := by positivity
      linarith [show 4 * (k : ℝ) * δ * (ε_t + 1 / D_t) =
        4 * ((k : ℝ) * δ * ε_t) + 4 * ((k : ℝ) * δ / D_t) by ring,
        show 3 * (k : ℝ) * δ / D_t = 3 * ((k : ℝ) * δ / D_t) by ring]
    have hmStar_eq : nibbleMStar k D_t ε_t δ = δ * (1 + ε_t) * Real.exp E := rfl
    linarith
  exact ⟨hm_upper, hmStar_half, hmStar_quarter, hdiff⟩

/-- Nonnegativity of `matchedVertexProb H p u` when `0 ≤ p ≤ 1`. -/
lemma matchedVertexProb_nonneg (H : UniformHypergraph k V) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : V) : 0 ≤ matchedVertexProb H p u := by
  rw [← weightedPiProb_mem_biUnion_isolatedMatching_eq hp0 hp1 u]
  exact weightedPiProb_nonneg (isProbWeight_edgeBernoulliWeight H hp0 hp1) _

/-- Canceling identity `(1 - matchedVertexProb H p u) * thinSurviveProb H p mStar u = 1 - mStar`
whenever `matchedVertexProb H p u ≠ 1`. -/
theorem one_sub_matchedVertexProb_mul_thinSurviveProb (H : UniformHypergraph k V) (p mStar : ℝ)
    (u : V) (hne : matchedVertexProb H p u ≠ 1) :
    (1 - matchedVertexProb H p u) * thinSurviveProb H p mStar u = 1 - mStar := by
  rw [thinSurviveProb_def]
  have hsub : 1 - matchedVertexProb H p u ≠ 0 := sub_ne_zero.mpr hne.symm
  field_simp

/-- Under the nibble hypotheses, `0 ≤ thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u`. -/
theorem thinSurviveProb_nonneg {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (u : V) :
    0 ≤ thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u := by
  obtain ⟨hm_le, hmStar_half, -, -⟩ := matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u
  rw [thinSurviveProb_def]; exact div_nonneg (by linarith) (by linarith)

/-- Under the nibble hypotheses, `thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u ≤ 1`. -/
theorem thinSurviveProb_le_one {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (u : V) :
    thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u ≤ 1 := by
  obtain ⟨hm_le, hmStar_half, -, -⟩ := matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u
  rw [thinSurviveProb_def, div_le_one (by linarith)]; linarith

/-- Under the nibble hypotheses, `1 - thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u` is
at most `8 * k * δ * (ε_t + 1 / D_t)`. -/
theorem one_sub_thinSurviveProb_le {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16) (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (u : V) :
    1 - thinSurviveProb H (δ / D_t) (nibbleMStar k D_t ε_t δ) u ≤
      8 * (k : ℝ) * δ * (ε_t + 1 / D_t) := by
  obtain ⟨hm_le, hmStar_half, -, hdiff⟩ :=
    matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u
  have hden_pos : 0 < 1 - matchedVertexProb H (δ / D_t) u := by linarith
  have hDt_pos : 0 < D_t := by nlinarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
  rw [thinSurviveProb_def, show 1 - (1 - nibbleMStar k D_t ε_t δ) /
      (1 - matchedVertexProb H (δ / D_t) u) =
      (nibbleMStar k D_t ε_t δ - matchedVertexProb H (δ / D_t) u) /
        (1 - matchedVertexProb H (δ / D_t) u) by field_simp; ring, div_le_iff₀ hden_pos]
  calc nibbleMStar k D_t ε_t δ - matchedVertexProb H (δ / D_t) u
      ≤ 4 * (k : ℝ) * δ * (ε_t + 1 / D_t) := hdiff
    _ = 8 * (k : ℝ) * δ * (ε_t + 1 / D_t) * (1 / 2) := by ring
    _ ≤ 8 * (k : ℝ) * δ * (ε_t + 1 / D_t) * (1 - matchedVertexProb H (δ / D_t) u) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end ThinningAndDegreeBounds

/-! ### 4. Inclusion-Exclusion Survival Expectation on `e.erase v` -/

section InclusionExclusionExpect

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- Expected survival weight of a vertex subset `S : Finset V` under Bernoulli edge-selection `p`
and thinning probabilities `thinSurviveProb H p mStar`. -/
noncomputable def edgeSurviveExpect (H : UniformHypergraph k V) (p mStar : ℝ) (S : Finset V) : ℝ :=
  ∑ ω : ↥H.edges → Bool,
    configWeight (edgeBernoulliWeight H p) ω *
      ∏ u ∈ S,
        (if u ∈ (isolatedMatching H ω).biUnion id then 0 else thinSurviveProb H p mStar u)

/-- Definitional unfolding of `TauCeti.UniformHypergraph.edgeSurviveExpect`. -/
lemma edgeSurviveExpect_def (H : UniformHypergraph k V) (p mStar : ℝ) (S : Finset V) :
    edgeSurviveExpect H p mStar S =
      ∑ ω : ↥H.edges → Bool,
        configWeight (edgeBernoulliWeight H p) ω *
          ∏ u ∈ S,
            (if u ∈ (isolatedMatching H ω).biUnion id then 0
              else thinSurviveProb H p mStar u) := by rfl

omit [DecidableEq V] in
private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

omit [DecidableEq V] in
private lemma prod_mul_one_sub_eq_sum_powerset (S : Finset V) (a b : V → ℝ) :
    ∏ u ∈ S, (a u * (1 - b u)) =
      (∏ u ∈ S, a u) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T * ∏ u ∈ T, b u := by
  rw [Finset.prod_mul_distrib]; congr 1
  rw [Finset.prod_congr rfl (fun u _ ↦ sub_eq_add_neg 1 (b u)), Finset.prod_one_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Finset.prod_congr rfl (fun u _ ↦ neg_eq_neg_one_mul (b u)),
    Finset.prod_mul_distrib, Finset.prod_const]

private lemma edgeSurviveExpect_sub_pow_eq (H : UniformHypergraph k V) {p mStar : ℝ}
    (S : Finset V) (hneq : ∀ u ∈ S, matchedVertexProb H p u ≠ 1) :
    edgeSurviveExpect H p mStar S - (1 - mStar) ^ #S =
      (∏ u ∈ S, thinSurviveProb H p mStar u) *
        ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T *
          (weightedPiProb (edgeBernoulliWeight H p)
              (fun ω ↦ ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) -
            ∏ u ∈ T, matchedVertexProb H p u) := by
  classical
  let s : V → ℝ := thinSurviveProb H p mStar
  let B : (↥H.edges → Bool) → Finset V := fun ω ↦ (isolatedMatching H ω).biUnion id
  have hL : edgeSurviveExpect H p mStar S =
      (∏ u ∈ S, s u) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T *
        weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ ∀ u ∈ T, u ∈ B ω) := by
    have hprod_ω : ∀ ω : ↥H.edges → Bool,
        ∏ u ∈ S, (if u ∈ B ω then 0 else s u) =
          (∏ u ∈ S, s u) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T *
            (if ∀ u ∈ T, u ∈ B ω then (1 : ℝ) else 0) := fun ω ↦ by
      have hfac : ∀ u ∈ S,
          (if u ∈ B ω then 0 else s u) = s u * (1 - if u ∈ B ω then (1 : ℝ) else 0) :=
        fun u _ ↦ by by_cases hu : u ∈ B ω <;> simp [hu]
      rw [Finset.prod_congr rfl hfac, prod_mul_one_sub_eq_sum_powerset]
      congr 1; refine Finset.sum_congr rfl fun T _ ↦ ?_; congr 1
      split_ifs with hT
      · exact Finset.prod_eq_one fun u hu ↦ by simp [hT u hu]
      · push Not at hT; rcases hT with ⟨u, huT, huB⟩; exact Finset.prod_eq_zero huT (by simp [huB])
    rw [edgeSurviveExpect_def]
    calc ∑ ω : ↥H.edges → Bool, configWeight (edgeBernoulliWeight H p) ω *
          ∏ u ∈ S, (if u ∈ B ω then 0 else s u)
        = ∑ ω : ↥H.edges → Bool, ∑ T ∈ S.powerset,
            (∏ u ∈ S, s u) * ((-1 : ℝ) ^ #T *
              (if ∀ u ∈ T, u ∈ B ω then configWeight (edgeBernoulliWeight H p) ω else 0)) := by
            refine Finset.sum_congr rfl fun ω _ ↦ ?_
            rw [hprod_ω ω, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_; split_ifs <;> ring
      _ = (∏ u ∈ S, s u) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T *
            weightedPiProb (edgeBernoulliWeight H p) (fun ω ↦ ∀ u ∈ T, u ∈ B ω) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun T _ ↦ ?_
            rw [weightedPiProb_eq, Finset.mul_sum, Finset.mul_sum]
  have hR : (1 - mStar) ^ #S =
      (∏ u ∈ S, s u) * ∑ T ∈ S.powerset, (-1 : ℝ) ^ #T * ∏ u ∈ T, matchedVertexProb H p u := by
    have h1 : (1 - mStar) ^ #S = ∏ u ∈ S, (s u * (1 - matchedVertexProb H p u)) :=
      (Finset.prod_const (b := 1 - mStar) (s := S)).symm.trans (Finset.prod_congr rfl fun u hu ↦ by
        rw [mul_comm, one_sub_matchedVertexProb_mul_thinSurviveProb H p mStar u (hneq u hu)])
    rw [h1, prod_mul_one_sub_eq_sum_powerset]
  rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun T _ ↦ by ring

private lemma abs_edgeSurviveExpect_sub_pow_le (H : UniformHypergraph k V) {p mStar : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (S : Finset V)
    (hneq : ∀ u ∈ S, matchedVertexProb H p u ≠ 1)
    (hs0 : ∀ u ∈ S, 0 ≤ thinSurviveProb H p mStar u)
    (hs1 : ∀ u ∈ S, thinSurviveProb H p mStar u ≤ 1) :
    |edgeSurviveExpect H p mStar S - (1 - mStar) ^ #S| ≤
      ∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T),
        |weightedPiProb (edgeBernoulliWeight H p)
            (fun ω ↦ ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) -
          ∏ u ∈ T, matchedVertexProb H p u| := by
  let diff : Finset V → ℝ := fun T ↦
    weightedPiProb (edgeBernoulliWeight H p)
        (fun ω ↦ ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) -
      ∏ u ∈ T, matchedVertexProb H p u
  have hw := isProbWeight_edgeBernoulliWeight H hp0 hp1
  rw [edgeSurviveExpect_sub_pow_eq H S hneq, abs_mul]
  have hprod_abs : |∏ u ∈ S, thinSurviveProb H p mStar u| ≤ 1 := by
    rw [abs_of_nonneg (Finset.prod_nonneg fun u hu ↦ hs0 u hu)]
    exact (real_prod_le_prod S hs0 hs1).trans_eq Finset.prod_const_one
  have hpart0 : ∑ T ∈ S.powerset.filter (fun T ↦ ¬ 2 ≤ #T), (-1 : ℝ) ^ #T * diff T = 0 :=
    Finset.sum_eq_zero fun T hT ↦ by
      have hlt : #T < 2 := Nat.lt_of_not_le (Finset.mem_filter.mp hT).2
      interval_cases hcard : #T
      · obtain rfl := Finset.card_eq_zero.mp hcard
        dsimp [diff]
        rw [weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp, weightedPiProb_true hw]; ring
      · obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp hcard
        dsimp [diff]; rw [Finset.prod_singleton,
          weightedPiProb_congr (Q := fun ω ↦ u ∈ (isolatedMatching H ω).biUnion id)
            fun _ ↦ by simp, weightedPiProb_mem_biUnion_isolatedMatching_eq hp0 hp1 u]; ring
  rw [← Finset.sum_filter_add_sum_filter_not S.powerset (fun T ↦ 2 ≤ #T)
    (fun T ↦ (-1 : ℝ) ^ #T * diff T), hpart0, add_zero]
  calc |∏ u ∈ S, thinSurviveProb H p mStar u| *
        |∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T), (-1 : ℝ) ^ #T * diff T|
      ≤ 1 * |∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T), (-1 : ℝ) ^ #T * diff T| :=
          mul_le_mul_of_nonneg_right hprod_abs (abs_nonneg _)
    _ = |∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T), (-1 : ℝ) ^ #T * diff T| := one_mul _
    _ ≤ ∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T), |(-1 : ℝ) ^ #T * diff T| :=
          Finset.abs_sum_le_sum_abs _ _
    _ = ∑ T ∈ S.powerset.filter (fun T ↦ 2 ≤ #T), |diff T| :=
          Finset.sum_congr rfl fun T _ ↦ by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

private lemma card_biUnion_add_defect {α β : Type*} [DecidableEq α] [DecidableEq β]
    (U : Finset α) (A : α → Finset β) :
    ∑ x ∈ U, #(A x) ≤ #(U.biUnion A) + ∑ x ∈ U, ∑ y ∈ U.erase x, #(A x ∩ A y) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x₀ U' hx₀ ih =>
    rw [Finset.sum_insert hx₀, Finset.biUnion_insert, Finset.sum_insert hx₀,
      Finset.erase_insert hx₀]
    have hcu : #(A x₀ ∪ U'.biUnion A) + #(A x₀ ∩ U'.biUnion A) =
        #(A x₀) + #(U'.biUnion A) := Finset.card_union_add_card_inter _ _
    have hinter : #(A x₀ ∩ U'.biUnion A) ≤ ∑ y ∈ U', #(A x₀ ∩ A y) := by
      rw [Finset.inter_biUnion]; exact Finset.card_biUnion_le
    have htail : ∑ x ∈ U', ∑ y ∈ U'.erase x, #(A x ∩ A y) ≤
        ∑ x ∈ U', ∑ y ∈ (insert x₀ U').erase x, #(A x ∩ A y) :=
      Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum_of_subset fun y hy ↦
        Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
          Finset.mem_insert_of_mem (Finset.mem_erase.mp hy).2⟩
    omega

private lemma one_sub_mul_le_pow {p : ℝ} (hp1 : p ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * p ≤ (1 - p) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have hmul := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ 1 - p)
    have hdp2 : 0 ≤ (d : ℝ) * p ^ 2 := by positivity
    nlinarith

private lemma biUnion_image_eq {α β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (s : Finset α) (g : α → β) (f : β → Finset γ) :
    (s.image g).biUnion f = s.biUnion (fun x ↦ f (g x)) := by
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_image]
  exact ⟨fun ⟨_, ⟨x, hx, rfl⟩, hy⟩ ↦ ⟨x, hx, hy⟩, fun ⟨x, hx, hy⟩ ↦ ⟨g x, ⟨x, hx, rfl⟩, hy⟩⟩

private lemma card_pi_filter_eq_prod {ι α : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] (L : ι → Finset α) :
    #(Finset.univ.filter fun g : ι → α ↦ ∀ i : ι, g i ∈ L i) = ∏ i : ι, #(L i) := by
  let S := Finset.univ.filter fun g : ι → α ↦ ∀ i : ι, g i ∈ L i
  let e : ↥S ≃ ∀ i : ι, ↥(L i) :=
    { toFun := fun g i ↦ ⟨g.1 i, (Finset.mem_filter.mp g.2).2 i⟩
      invFun := fun f ↦ ⟨fun i ↦ (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        fun i ↦ (f i).2⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← Fintype.card_coe S, Fintype.card_congr e, Fintype.card_pi]; simp

private def allEdgeTuples (H : UniformHypergraph k V) (T : Finset V) :
    Finset (↥T → ↥H.edges) :=
  Finset.univ.filter fun g ↦ ∀ u : ↥T, u.1 ∈ (g u).1

private def goodEdgeTuples (H : UniformHypergraph k V) (e₀ : ↥H.edges) (T : Finset V) :
    Finset (↥T → ↥H.edges) :=
  (allEdgeTuples H T).filter fun g ↦
    (∀ u : ↥T, g u ≠ e₀) ∧ ∀ u₁ u₂ : ↥T, u₁ ≠ u₂ → Disjoint (g u₁).1 (g u₂).1

private lemma prod_matchedVertexProb_eq_sum_allEdgeTuples (H : UniformHypergraph k V) (p : ℝ)
    (T : Finset V) :
    ∏ u ∈ T, matchedVertexProb H p u =
      ∑ g ∈ allEdgeTuples H T,
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) := by
  let inc : V → Finset ↥H.edges := fun u ↦ Finset.univ.filter fun f : ↥H.edges ↦ u ∈ f.1
  rw [← Finset.prod_coe_sort T (fun u ↦ matchedVertexProb H p u)]
  have hprod_sum : (∏ u : ↥T, matchedVertexProb H p u.1) =
      ∑ g : (∀ u : ↥T, ↥(inc u.1)),
        ∏ u : ↥T, p * (1 - p) ^ #(edgeConflictFinset H (g u).1) := by
    simp only [matchedVertexProb_def]
    calc (∏ u : ↥T, ∑ f ∈ inc u.1, p * (1 - p) ^ #(edgeConflictFinset H f))
        = ∏ u : ↥T, ∑ f : ↥(inc u.1), p * (1 - p) ^ #(edgeConflictFinset H f.1) :=
            Finset.prod_congr rfl fun u _ ↦ (Finset.sum_coe_sort (inc u.1) _).symm
      _ = ∑ g : (∀ u : ↥T, ↥(inc u.1)),
            ∏ u : ↥T, p * (1 - p) ^ #(edgeConflictFinset H (g u).1) := Fintype.prod_sum _
  let e : (∀ u : ↥T, ↥(inc u.1)) ≃ ↥(allEdgeTuples H T) :=
    { toFun := fun g ↦ ⟨fun u ↦ (g u).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ (Finset.mem_filter.mp (g u).2).2⟩⟩
      invFun := fun g u ↦ ⟨g.1 u,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp g.2).2 u⟩⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hsum_eq : (∑ g : (∀ u : ↥T, ↥(inc u.1)),
        ∏ u : ↥T, p * (1 - p) ^ #(edgeConflictFinset H (g u).1)) =
      ∑ g : ↥(allEdgeTuples H T),
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g.1 u))) := by
    refine Fintype.sum_equiv e _ _ fun g ↦ ?_
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      Finset.prod_pow_eq_pow_sum]; rfl
  rw [hprod_sum, hsum_eq]
  exact Finset.sum_coe_sort (allEdgeTuples H T)
    (fun g ↦ p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))))

private lemma card_allEdgeTuples_le (H : UniformHypergraph k V) (T : Finset V)
    {M : ℝ} (hM : ∀ u ∈ T, (H.degree u : ℝ) ≤ M) :
    (#(allEdgeTuples H T) : ℝ) ≤ M ^ #T := by
  let inc : ↥T → Finset ↥H.edges := fun u ↦ Finset.univ.filter fun f : ↥H.edges ↦ u.1 ∈ f.1
  have hall : allEdgeTuples H T = Finset.univ.filter fun g : ↥T → ↥H.edges ↦ ∀ u, g u ∈ inc u := by
    ext g; simp [allEdgeTuples, inc]
  rw [hall, card_pi_filter_eq_prod inc, Nat.cast_prod]
  calc ∏ u : ↥T, (#(inc u) : ℝ)
      = ∏ u : ↥T, (H.degree u.1 : ℝ) :=
          Finset.prod_congr rfl fun u _ ↦ by exact_mod_cast card_filter_mem_edges_eq_degree H u.1
    _ ≤ ∏ _u : ↥T, M := real_prod_le_prod Finset.univ
          (fun u _ ↦ Nat.cast_nonneg (H.degree u.1)) (fun u _ ↦ hM u.1 u.2)
    _ = M ^ #T := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]

private lemma goodEdgeTuples_injective {H : UniformHypergraph k V} (hk1 : 1 ≤ k)
    {e₀ : ↥H.edges} {T : Finset V} {g : ↥T → ↥H.edges} (hg : g ∈ goodEdgeTuples H e₀ T) :
    Function.Injective g := fun u₁ u₂ heq ↦ by
  by_contra hne
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by rw [H.edge_card (g u₂).1 (g u₂).2]; omega)
  exact (Finset.not_disjoint_iff.mpr ⟨w, heq ▸ hw, hw⟩) ((Finset.mem_filter.mp hg).2.2 u₁ u₂ hne)

private lemma weightedPiProb_not_mem_and_forall_mem_eq {H : UniformHypergraph k V} (hk1 : 1 ≤ k)
    (hlin : H.IsLinear) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (e₀ : ↥H.edges) {T : Finset V} (hTe₀ : T ⊆ e₀.1) (hTne : T.Nonempty) :
    weightedPiProb (edgeBernoulliWeight H p)
        (fun ω ↦ e₀.1 ∉ isolatedMatching H ω ∧
          ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) =
      ∑ g ∈ goodEdgeTuples H e₀ T,
        p ^ #T * (1 - p) ^ #(((Finset.univ : Finset ↥T).image g).biUnion
          (edgeConflictFinset H)) := by
  let B : (↥H.edges → Bool) → Finset V := fun ω ↦ (isolatedMatching H ω).biUnion id
  have hev : ∀ ω : ↥H.edges → Bool,
      (e₀.1 ∉ isolatedMatching H ω ∧ ∀ u ∈ T, u ∈ B ω) ↔
        ∃ g ∈ goodEdgeTuples H e₀ T, ∀ u : ↥T, (g u).1 ∈ isolatedMatching H ω := fun ω ↦ by
    constructor
    · rintro ⟨he₀, hT⟩
      have hex : ∀ u : ↥T, ∃ f : ↥H.edges, u.1 ∈ f.1 ∧ f.1 ∈ isolatedMatching H ω := fun u ↦ by
        rcases Finset.mem_biUnion.mp (hT u.1 u.2) with ⟨e, he_iso, hu_e⟩
        exact ⟨⟨e, isolatedMatching_subset H ω he_iso⟩, hu_e, he_iso⟩
      let g : ↥T → ↥H.edges := fun u ↦ (hex u).choose
      have hg_mem : ∀ u : ↥T, (g u).1 ∈ isolatedMatching H ω := fun u ↦ (hex u).choose_spec.2
      have hg_ne : ∀ u : ↥T, g u ≠ e₀ := fun u heq ↦ he₀ (heq ▸ hg_mem u)
      have hg_inj : Function.Injective g := fun u₁ u₂ heq ↦ by
        by_contra hne
        have hsub : ({u₁.1, u₂.1} : Finset V) ⊆ e₀.1 ∩ (g u₁).1 := fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_inter.mpr ⟨hTe₀ u₁.2, (hex u₁).choose_spec.1⟩
          · rw [Finset.mem_singleton.mp hx']
            exact Finset.mem_inter.mpr ⟨hTe₀ u₂.2, heq ▸ (hex u₂).choose_spec.1⟩
        have h2 : 2 ≤ #(e₀.1 ∩ (g u₁).1) :=
          (Finset.card_pair (fun h ↦ hne (Subtype.ext h))).symm ▸ Finset.card_le_card hsub
        have h1 := hlin.card_inter_le_one e₀.2 (g u₁).2 fun heq' ↦ hg_ne u₁ (Subtype.ext heq'.symm)
        omega
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, fun u ↦ (hex u).choose_spec.1⟩, hg_ne,
        fun u₁ u₂ hne ↦ isolatedMatching_pairwiseDisjoint H ω (hg_mem u₁) (hg_mem u₂)
          fun h ↦ hne (hg_inj (Subtype.ext h))⟩, hg_mem⟩
    · rintro ⟨g, hg, hmem⟩
      have hgu : ∀ u : ↥T, u.1 ∈ (g u).1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2
      refine ⟨fun he₀_mem ↦ ?_, fun u hu ↦
        Finset.mem_biUnion.mpr ⟨(g ⟨u, hu⟩).1, hmem ⟨u, hu⟩, hgu ⟨u, hu⟩⟩⟩
      obtain ⟨u₀, hu₀⟩ := hTne
      have hnd : ¬ Disjoint e₀.1 (g ⟨u₀, hu₀⟩).1 :=
        Finset.not_disjoint_iff.mpr ⟨u₀, hTe₀ hu₀, hgu ⟨u₀, hu₀⟩⟩
      have hfalse := (val_mem_isolatedMatching_iff.mp he₀_mem).2 (g ⟨u₀, hu₀⟩)
        ((Finset.mem_filter.mp hg).2.1 _) hnd
      rw [(val_mem_isolatedMatching_iff.mp (hmem ⟨u₀, hu₀⟩)).1] at hfalse; cases hfalse
  have hdisj_ev : ∀ ω, ∀ g₁ ∈ goodEdgeTuples H e₀ T, ∀ g₂ ∈ goodEdgeTuples H e₀ T, g₁ ≠ g₂ →
      (∀ u : ↥T, (g₁ u).1 ∈ isolatedMatching H ω) →
        ¬ (∀ u : ↥T, (g₂ u).1 ∈ isolatedMatching H ω) := fun ω g₁ hg₁ g₂ hg₂ hne hm₁ hm₂ ↦ by
    have hex : ∃ u : ↥T, g₁ u ≠ g₂ u := by by_contra hall; push Not at hall; exact hne (funext hall)
    rcases hex with ⟨u, hu_ne⟩
    have hnd : ¬ Disjoint (g₁ u).1 (g₂ u).1 := Finset.not_disjoint_iff.mpr
      ⟨u.1, (Finset.mem_filter.mp (Finset.mem_filter.mp hg₁).1).2 u,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hg₂).1).2 u⟩
    have hfalse := (val_mem_isolatedMatching_iff.mp (hm₁ u)).2 (g₂ u) hu_ne.symm hnd
    rw [(val_mem_isolatedMatching_iff.mp (hm₂ u)).1] at hfalse; cases hfalse
  rw [weightedPiProb_congr hev, weightedPiProb_exists_mem_eq_sum_of_disjoint
    (edgeBernoulliWeight H p) (goodEdgeTuples H e₀ T) _ hdisj_ev]
  refine Finset.sum_congr rfl fun g hg ↦ ?_
  have hcongr_im : ∀ ω, (∀ u : ↥T, (g u).1 ∈ isolatedMatching H ω) ↔
      ∀ e ∈ (Finset.univ : Finset ↥T).image g, e.1 ∈ isolatedMatching H ω := fun ω ↦
    ⟨fun h e he ↦ by rcases Finset.mem_image.mp he with ⟨u, _, rfl⟩; exact h u,
      fun h u ↦ h (g u) (Finset.mem_image_of_mem g (Finset.mem_univ u))⟩
  have him_disj : ∀ e₁ ∈ (Finset.univ : Finset ↥T).image g,
      ∀ e₂ ∈ (Finset.univ : Finset ↥T).image g, e₁ ≠ e₂ → Disjoint e₁.1 e₂.1 := by
    rintro _ he₁ _ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨u₁, _, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨u₂, _, rfl⟩
    exact (Finset.mem_filter.mp hg).2.2 u₁ u₂ fun h ↦ hne (congrArg g h)
  rw [weightedPiProb_congr hcongr_im,
    weightedPiProb_forall_mem_isolatedMatching_eq hp0 hp1 _ him_disj,
    Finset.card_image_of_injective _ (goodEdgeTuples_injective hk1 hg),
    Finset.card_univ, Fintype.card_coe]

private lemma card_allEdgeTuples_filter_mem_le (H : UniformHypergraph k V) (T : Finset V)
    {M : ℝ} (hM : ∀ v : V, (H.degree v : ℝ) ≤ M) (u₀ : ↥T) (E₀ : Finset ↥H.edges)
    (hE₀ : #E₀ ≤ 1) :
    (#((allEdgeTuples H T).filter fun g ↦ g u₀ ∈ E₀) : ℝ) ≤ M ^ (#T - 1) := by
  let inc : ↥T → Finset ↥H.edges := fun u ↦ Finset.univ.filter fun f : ↥H.edges ↦ u.1 ∈ f.1
  let L : ↥T → Finset ↥H.edges := fun u ↦ if u = u₀ then E₀ else inc u
  have hfilt : ((allEdgeTuples H T).filter fun g ↦ g u₀ ∈ E₀) ⊆
      Finset.univ.filter fun g ↦ ∀ u, g u ∈ L u := fun g hg ↦ by
    rcases Finset.mem_filter.mp hg with ⟨hg_all, hgu₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u ↦ ?_⟩
    by_cases hu : u = u₀ <;> simp [L, hu, hgu₀, inc, (Finset.mem_filter.mp hg_all).2 u]
  calc (#((allEdgeTuples H T).filter fun g ↦ g u₀ ∈ E₀) : ℝ)
      ≤ ∏ u : ↥T, (#(L u) : ℝ) := by
          rw [← Nat.cast_prod]; exact_mod_cast (Finset.card_le_card hfilt).trans_eq
            (card_pi_filter_eq_prod L)
    _ ≤ ∏ u : ↥T, (if u = u₀ then (1 : ℝ) else M) := by
          refine real_prod_le_prod Finset.univ (fun u _ ↦ Nat.cast_nonneg (#(L u))) fun u _ ↦ ?_
          by_cases hu : u = u₀
          · simp only [L, hu, ↓reduceIte]; exact_mod_cast hE₀
          · simp only [L, hu, ↓reduceIte, inc]; rw [card_filter_mem_edges_eq_degree]; exact hM u.1
    _ = M ^ (#T - 1) := by
          have heq : ∏ u ∈ (Finset.univ : Finset ↥T).erase u₀,
              (if u = u₀ then (1 : ℝ) else M) =
              ∏ _u ∈ (Finset.univ : Finset ↥T).erase u₀, M :=
            Finset.prod_congr rfl fun u hu ↦ by simp [(Finset.mem_erase.mp hu).1]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u₀), heq]
          simp

private lemma card_badSecond_le (H : UniformHypergraph k V) (hlin : H.IsLinear)
    (u₂ : V) (e₁ : ↥H.edges) :
    #((Finset.univ.filter fun e₂ : ↥H.edges ↦ u₂ ∈ e₂.1).filter
      fun e₂ ↦ u₂ ∉ e₁.1 ∧ ¬ Disjoint e₁.1 e₂.1) ≤ k := by
  let inc₂ : Finset ↥H.edges := Finset.univ.filter fun f : ↥H.edges ↦ u₂ ∈ f.1
  have hsub_bs : (inc₂.filter fun e₂ ↦ u₂ ∉ e₁.1 ∧ ¬ Disjoint e₁.1 e₂.1) ⊆
      e₁.1.biUnion fun w ↦ inc₂.filter fun e₂ ↦ w ≠ u₂ ∧ w ∈ e₂.1 := fun e₂ he₂ ↦ by
    rcases Finset.mem_filter.mp he₂ with ⟨he₂_inc, hu₂_not, hnd⟩
    obtain ⟨w, hw₁, hw₂⟩ := Finset.not_disjoint_iff.mp hnd
    exact Finset.mem_biUnion.mpr
      ⟨w, hw₁, Finset.mem_filter.mpr ⟨he₂_inc, fun h ↦ hu₂_not (h ▸ hw₁), hw₂⟩⟩
  have hterm_bs : ∀ w ∈ e₁.1, #(inc₂.filter fun e₂ ↦ w ≠ u₂ ∧ w ∈ e₂.1) ≤ 1 := fun w _ ↦ by
    refine Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ ?_
    rcases Finset.mem_filter.mp hf₁ with ⟨hf₁_inc, hw_ne, hw₁⟩
    rcases Finset.mem_filter.mp hf₂ with ⟨hf₂_inc, _, hw₂⟩
    have hsub2 : ({w, u₂} : Finset V) ⊆ f₁.1 ∩ f₂.1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨hw₁, hw₂⟩
      · rw [Finset.mem_singleton.mp hx']
        exact Finset.mem_inter.mpr
          ⟨(Finset.mem_filter.mp hf₁_inc).2, (Finset.mem_filter.mp hf₂_inc).2⟩
    have h2c : 2 ≤ #(f₁.1 ∩ f₂.1) := (Finset.card_pair hw_ne).symm ▸ Finset.card_le_card hsub2
    by_contra hnef
    have h1c := hlin.card_inter_le_one f₁.2 f₂.2 fun heq ↦ hnef (Subtype.ext heq)
    omega
  calc #(inc₂.filter fun e₂ ↦ u₂ ∉ e₁.1 ∧ ¬ Disjoint e₁.1 e₂.1)
      ≤ #(e₁.1.biUnion fun w ↦ inc₂.filter fun e₂ ↦ w ≠ u₂ ∧ w ∈ e₂.1) :=
          Finset.card_le_card hsub_bs
    _ ≤ ∑ w ∈ e₁.1, #(inc₂.filter fun e₂ ↦ w ≠ u₂ ∧ w ∈ e₂.1) := Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ e₁.1, 1 := Finset.sum_le_sum hterm_bs
    _ = k := by simp [H.edge_card e₁.1 e₁.2]

private lemma card_badPair_le (H : UniformHypergraph k V) (hlin : H.IsLinear) (T : Finset V)
    {M : ℝ} (hM : ∀ v : V, (H.degree v : ℝ) ≤ M) (hM0 : 0 ≤ M)
    {u₁ u₂ : ↥T} (hne : u₁ ≠ u₂) :
    (#((allEdgeTuples H T).filter fun g ↦ ¬ Disjoint (g u₁).1 (g u₂).1) : ℝ) ≤
      ((k : ℝ) + 1) * M ^ (#T - 1) := by
  let inc : ↥T → Finset ↥H.edges := fun u ↦ Finset.univ.filter fun f : ↥H.edges ↦ u.1 ∈ f.1
  let F_in := (allEdgeTuples H T).filter fun g ↦ u₂.1 ∈ (g u₁).1
  let F_out := (allEdgeTuples H T).filter fun g ↦ u₂.1 ∉ (g u₁).1 ∧ ¬ Disjoint (g u₁).1 (g u₂).1
  have hsplit : ((allEdgeTuples H T).filter fun g ↦ ¬ Disjoint (g u₁).1 (g u₂).1) ⊆ F_in ∪ F_out :=
    fun g hg ↦ by
      rcases Finset.mem_filter.mp hg with ⟨hg_all, hnd⟩
      by_cases hin : u₂.1 ∈ (g u₁).1
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hg_all, hin⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hg_all, hin, hnd⟩)
  let pairEdges : Finset ↥H.edges := (inc u₁).filter fun e ↦ u₂.1 ∈ e.1
  have hpair_le : #pairEdges ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ ↦ by
    have h1 := Finset.mem_filter.mp hf₁; have h2 := Finset.mem_filter.mp hf₂
    have hsub2 : ({u₁.1, u₂.1} : Finset V) ⊆ f₁.1 ∩ f₂.1 := fun x hx ↦ by
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1.1).2, (Finset.mem_filter.mp h2.1).2⟩
      · rw [Finset.mem_singleton.mp hx']; exact Finset.mem_inter.mpr ⟨h1.2, h2.2⟩
    have h2c : 2 ≤ #(f₁.1 ∩ f₂.1) :=
      (Finset.card_pair (fun h ↦ hne (Subtype.ext h))).symm ▸ Finset.card_le_card hsub2
    by_contra hnef
    have h1c := hlin.card_inter_le_one f₁.2 f₂.2 fun heq ↦ hnef (Subtype.ext heq)
    omega
  have hFin_le : (#F_in : ℝ) ≤ M ^ (#T - 1) := by
    have hsub_in : F_in ⊆ (allEdgeTuples H T).filter fun g ↦ g u₁ ∈ pairEdges := fun g hg ↦ by
      rcases Finset.mem_filter.mp hg with ⟨hg_all, hin⟩
      exact Finset.mem_filter.mpr ⟨hg_all, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg_all).2 u₁⟩, hin⟩⟩
    exact (show (#F_in : ℝ) ≤ (#((allEdgeTuples H T).filter fun g ↦ g u₁ ∈ pairEdges) : ℝ) by
      exact_mod_cast Finset.card_le_card hsub_in).trans
      (card_allEdgeTuples_filter_mem_le H T hM u₁ pairEdges hpair_le)
  let badSecond : ↥H.edges → Finset ↥H.edges := fun e₁ ↦
    (inc u₂).filter fun e₂ ↦ u₂.1 ∉ e₁.1 ∧ ¬ Disjoint e₁.1 e₂.1
  let L : ↥H.edges → ↥T → Finset ↥H.edges := fun e₁ u ↦
    if u = u₁ then ({e₁} : Finset ↥H.edges) else if u = u₂ then badSecond e₁ else inc u
  let cell : ↥H.edges → Finset (↥T → ↥H.edges) := fun e₁ ↦
    Finset.univ.filter fun g ↦ ∀ u : ↥T, g u ∈ L e₁ u
  have hFout_sub : F_out ⊆ (inc u₁).biUnion cell := fun g hg ↦ by
    rcases Finset.mem_filter.mp hg with ⟨hg_all, hu₂_not, hnd⟩
    have hgu : ∀ u : ↥T, g u ∈ inc u := fun u ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hg_all).2 u⟩
    refine Finset.mem_biUnion.mpr ⟨g u₁, hgu u₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun u ↦ ?_⟩⟩
    by_cases hu₁ : u = u₁
    · subst hu₁; simp [L]
    · by_cases hu₂ : u = u₂
      · subst hu₂; simp [L, hu₁, badSecond, hgu u, hu₂_not, hnd]
      · simp [L, hu₁, hu₂, hgu u]
  have hcell_le : ∀ e₁ ∈ inc u₁, (#(cell e₁) : ℝ) ≤ (k : ℝ) * M ^ (#T - 2) := fun e₁ _ ↦ by
    rw [show #(cell e₁) = ∏ u : ↥T, #(L e₁ u) from card_pi_filter_eq_prod (L e₁), Nat.cast_prod]
    have hS1 : u₁ ∈ (Finset.univ : Finset ↥T) := Finset.mem_univ u₁
    have hS2 : u₂ ∈ (Finset.univ : Finset ↥T).erase u₁ :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ u₂⟩
    have hsub2 : #T - 1 - 1 = #T - 2 := by omega
    calc ∏ u : ↥T, (#(L e₁ u) : ℝ)
        ≤ ∏ u : ↥T, (if u = u₁ then (1 : ℝ) else if u = u₂ then (k : ℝ) else M) := by
            refine real_prod_le_prod Finset.univ (fun u _ ↦ Nat.cast_nonneg _) fun u _ ↦ ?_
            dsimp only [L]; split_ifs
            · simp
            · exact_mod_cast card_badSecond_le H hlin u₂.1 e₁
            · rw [card_filter_mem_edges_eq_degree]; exact hM u.1
      _ = (k : ℝ) * M ^ (#T - 2) := by
            have heq : ∏ u ∈ ((Finset.univ : Finset ↥T).erase u₁).erase u₂,
                (if u = u₁ then (1 : ℝ) else if u = u₂ then (k : ℝ) else M) =
                ∏ _u ∈ ((Finset.univ : Finset ↥T).erase u₁).erase u₂, M :=
              Finset.prod_congr rfl fun u hu ↦ by
                simp [(Finset.mem_erase.mp hu).1,
                  (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1]
            rw [← Finset.mul_prod_erase _ _ hS1, ← Finset.mul_prod_erase _ _ hS2, heq]
            simp [hne.symm, hsub2]
  have hFout_le : (#F_out : ℝ) ≤ (k : ℝ) * M ^ (#T - 1) := by
    have hcast : (#F_out : ℝ) ≤ ∑ _e₁ ∈ inc u₁, (k : ℝ) * M ^ (#T - 2) :=
      (show (#F_out : ℝ) ≤ ∑ e₁ ∈ inc u₁, (#(cell e₁) : ℝ) by
        rw [← Nat.cast_sum]
        exact_mod_cast (Finset.card_le_card hFout_sub).trans Finset.card_biUnion_le).trans
        (Finset.sum_le_sum hcell_le)
    have hT2 : 2 ≤ #T := by
      rw [← Fintype.card_coe]
      exact (Finset.card_pair hne).symm.trans_le (Finset.card_le_univ ({u₁, u₂} : Finset ↥T))
    have hpow_M : M * M ^ (#T - 2) = M ^ (#T - 1) := by
      rw [mul_comm, ← pow_succ, show #T - 2 + 1 = #T - 1 by omega]
    calc (#F_out : ℝ) ≤ (#(inc u₁) : ℝ) * ((k : ℝ) * M ^ (#T - 2)) := by
          simpa [Finset.sum_const, nsmul_eq_mul] using hcast
      _ ≤ M * ((k : ℝ) * M ^ (#T - 2)) := mul_le_mul_of_nonneg_right
          (by rw [card_filter_mem_edges_eq_degree]; exact hM u₁.1)
          (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hM0 _))
      _ = (k : ℝ) * M ^ (#T - 1) := by rw [← hpow_M]; ring
  have hsum : (#((allEdgeTuples H T).filter fun g ↦ ¬ Disjoint (g u₁).1 (g u₂).1) : ℝ) ≤
      (#F_in : ℝ) + (#F_out : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsplit).trans (Finset.card_union_le F_in F_out)
  linarith

private lemma card_sdiff_goodEdgeTuples_le {H : UniformHypergraph k V} (hlin : H.IsLinear)
    (e₀ : ↥H.edges) {T : Finset V} (hTk : #T ≤ k)
    {M : ℝ} (hM : ∀ v : V, (H.degree v : ℝ) ≤ M) (hM0 : 0 ≤ M) :
    (#(allEdgeTuples H T \ goodEdgeTuples H e₀ T) : ℝ) ≤
      ((k : ℝ) + (k : ℝ) ^ 2 * ((k : ℝ) + 1)) * M ^ (#T - 1) := by
  let bad₁ : Finset (↥T → ↥H.edges) :=
    Finset.univ.biUnion fun u₀ : ↥T ↦ (allEdgeTuples H T).filter fun g ↦ g u₀ = e₀
  let bad₂ : Finset (↥T → ↥H.edges) :=
    (Finset.univ : Finset ↥T).offDiag.biUnion fun p ↦
      (allEdgeTuples H T).filter fun g ↦ ¬ Disjoint (g p.1).1 (g p.2).1
  have hsub : allEdgeTuples H T \ goodEdgeTuples H e₀ T ⊆ bad₁ ∪ bad₂ := fun g hg ↦ by
    rcases Finset.mem_sdiff.mp hg with ⟨hg_all, hg_not⟩
    rw [goodEdgeTuples, Finset.mem_filter] at hg_not; push Not at hg_not
    by_cases h1 : ∀ u : ↥T, g u ≠ e₀
    · obtain ⟨u₁, u₂, hne, hnd⟩ := hg_not hg_all h1
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(u₁, u₂),
        Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hne⟩,
        Finset.mem_filter.mpr ⟨hg_all, hnd⟩⟩)
    · push Not at h1; rcases h1 with ⟨u₀, hu₀⟩
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨hg_all, hu₀⟩⟩)
  have hbad₁_le : (#bad₁ : ℝ) ≤ (k : ℝ) * M ^ (#T - 1) := by
    have hterm : ∀ u₀ : ↥T,
        (#((allEdgeTuples H T).filter fun g ↦ g u₀ = e₀) : ℝ) ≤ M ^ (#T - 1) := fun u₀ ↦ by
      rw [show ((allEdgeTuples H T).filter fun g ↦ g u₀ = e₀) =
        (allEdgeTuples H T).filter fun g ↦ g u₀ ∈ ({e₀} : Finset ↥H.edges) by ext g; simp]
      exact card_allEdgeTuples_filter_mem_le H T hM u₀ {e₀} (by simp)
    have hreal : (#bad₁ : ℝ) ≤ (#T : ℝ) * M ^ (#T - 1) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (show (#bad₁ : ℝ) ≤ ∑ u₀ : ↥T, (#((allEdgeTuples H T).filter fun g ↦ g u₀ = e₀) : ℝ) by
          rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun u₀ _ ↦ hterm u₀)
    exact hreal.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hTk) (pow_nonneg hM0 _))
  have hbad₂_le : (#bad₂ : ℝ) ≤ (k : ℝ) ^ 2 * ((k : ℝ) + 1) * M ^ (#T - 1) := by
    have hreal : (#bad₂ : ℝ) ≤ (#((Finset.univ : Finset ↥T).offDiag) : ℝ) *
        (((k : ℝ) + 1) * M ^ (#T - 1)) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        (show (#bad₂ : ℝ) ≤ ∑ p ∈ (Finset.univ : Finset ↥T).offDiag,
            (#((allEdgeTuples H T).filter fun g ↦ ¬ Disjoint (g p.1).1 (g p.2).1) : ℝ) by
          rw [← Nat.cast_sum]; exact_mod_cast Finset.card_biUnion_le).trans
          (Finset.sum_le_sum fun p hp ↦
            card_badPair_le H hlin T hM hM0 (Finset.mem_offDiag.mp hp).2.2)
    have hoff : (#((Finset.univ : Finset ↥T).offDiag) : ℝ) ≤ (k : ℝ) ^ 2 := by
      exact_mod_cast (show #((Finset.univ : Finset ↥T).offDiag) ≤ k ^ 2 by
        rw [Finset.offDiag_card, Finset.card_univ, Fintype.card_coe]
        exact (Nat.sub_le (#T * #T) #T).trans ((Nat.mul_le_mul hTk hTk).trans_eq (sq k).symm))
    exact hreal.trans ((mul_le_mul_of_nonneg_right hoff
      (mul_nonneg (by positivity) (pow_nonneg hM0 _))).trans_eq (by ring))
  have htotal : (#(allEdgeTuples H T \ goodEdgeTuples H e₀ T) : ℝ) ≤ (#bad₁ : ℝ) + (#bad₂ : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le bad₁ bad₂)
  linarith

private lemma one_plus_eps_pow_le_two {k m : ℕ} {ε_t : ℝ} (hk3 : 3 ≤ k) (hmk : m ≤ k)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) : (1 + ε_t) ^ m ≤ 2 := by
  have hk_pos : (0 : ℝ) < k := by linarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
  have h1 : (1 + ε_t) ^ m ≤ (1 + 1 / (16 * (k : ℝ))) ^ k :=
    (pow_le_pow_left₀ (by linarith) (by linarith) m).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hmk)
  have h2 : (1 + 1 / (16 * (k : ℝ))) ^ k ≤ Real.exp (1 / 16) := by
    have hpow : (1 + 1 / (16 * (k : ℝ))) ^ k ≤ (Real.exp (1 / (16 * (k : ℝ)))) ^ k := by
      simpa [add_comm] using pow_le_pow_left₀ (by positivity)
        (Real.add_one_le_exp (1 / (16 * (k : ℝ)))) k
    rw [← Real.exp_nat_mul, show (k : ℝ) * (1 / (16 * (k : ℝ))) = 1 / 16 by field_simp] at hpow
    exact hpow
  have h3 : Real.exp (1 / 16) ≤ 2 := by
    have hneg := Real.add_one_le_exp (- (1 / 16 : ℝ))
    rw [Real.exp_neg] at hneg
    calc Real.exp (1 / 16) = ((Real.exp (1 / 16))⁻¹)⁻¹ := (inv_inv _).symm
      _ ≤ (15 / 16 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (by linarith)
      _ ≤ 2 := by norm_num
  exact h1.trans (h2.trans h3)

private lemma goodTuples_prob_diff_bounds {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (e₀ : ↥H.edges) {T : Finset V} (hTk : #T ≤ k) :
    0 ≤ (∑ g ∈ goodEdgeTuples H e₀ T, (δ / D_t) ^ #T * (1 - δ / D_t) ^
        #(((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H))) -
      (∑ g ∈ goodEdgeTuples H e₀ T, (δ / D_t) ^ #T * (1 - δ / D_t) ^
        (∑ u : ↥T, #(edgeConflictFinset H (g u)))) ∧
    (∑ g ∈ goodEdgeTuples H e₀ T, (δ / D_t) ^ #T * (1 - δ / D_t) ^
        #(((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H))) -
      (∑ g ∈ goodEdgeTuples H e₀ T, (δ / D_t) ^ #T * (1 - δ / D_t) ^
        (∑ u : ↥T, #(edgeConflictFinset H (g u)))) ≤ 2 * (k : ℝ) ^ 4 / D_t := by
  obtain ⟨hkR, -, -, hδ48, hp_pos, hp_half, -⟩ :=
    nibble_params_basic hk3 hDt hε0 hε1 hδ0 hkδ
  have hDt_pos : 0 < D_t := by nlinarith
  let p : ℝ := δ / D_t; have hp1 : p ≤ 1 := by linarith
  have hnn : 0 ≤ (∑ g ∈ goodEdgeTuples H e₀ T, p ^ #T * (1 - p) ^
      #(((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H))) -
      (∑ g ∈ goodEdgeTuples H e₀ T, p ^ #T * (1 - p) ^
        (∑ u : ↥T, #(edgeConflictFinset H (g u)))) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_nonneg fun g _ ↦ sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by linarith) (by linarith)
        (by rw [biUnion_image_eq]; exact Finset.card_biUnion_le))
      (pow_nonneg hp_pos.le #T))
  have hterm_diff : ∀ g ∈ goodEdgeTuples H e₀ T,
      p ^ #T * (1 - p) ^ #(((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H)) -
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) ≤
        p ^ #T * ((k : ℝ) ^ 4 * p) := fun g hg ↦ by
    let A : ↥T → Finset ↥H.edges := fun u ↦ edgeConflictFinset H (g u)
    let N_g := ((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H)
    have hN_eq : N_g = (Finset.univ : Finset ↥T).biUnion A := biUnion_image_eq Finset.univ g _
    have hdefect_nat : ∑ u : ↥T, #(A u) ≤ #N_g + k ^ 4 := by
      have h1 := card_biUnion_add_defect (Finset.univ : Finset ↥T) A
      rw [← hN_eq] at h1
      have hsum1 : ∑ u₁ : ↥T, ∑ u₂ ∈ (Finset.univ : Finset ↥T).erase u₁, #(A u₁ ∩ A u₂) ≤
          ∑ _u₁ : ↥T, ∑ _u₂ ∈ (Finset.univ : Finset ↥T).erase _u₁, k ^ 2 :=
        Finset.sum_le_sum fun u₁ _ ↦ Finset.sum_le_sum fun u₂ hu₂ ↦
          card_inter_edgeConflictFinset_le_of_isLinear hlin
            ((Finset.mem_filter.mp hg).2.2 u₁ u₂ (Finset.mem_erase.mp hu₂).1.symm)
      have hsum2 : (∑ _u₁ : ↥T, ∑ _u₂ ∈ (Finset.univ : Finset ↥T).erase _u₁, k ^ 2) ≤
          k * (k * k ^ 2) := by
        simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_coe, smul_eq_mul]
        exact Nat.mul_le_mul hTk (Nat.mul_le_mul_right (k ^ 2) ((Nat.sub_le #T 1).trans hTk))
      exact h1.trans (Nat.add_le_add_left (hsum1.trans (hsum2.trans_eq (by ring))) #N_g)
    have hcard_le : #N_g ≤ ∑ u : ↥T, #(A u) := by rw [hN_eq]; exact Finset.card_biUnion_le
    let d : ℕ := (∑ u : ↥T, #(A u)) - #N_g
    have hd_le : (d : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast Nat.sub_le_iff_le_add'.mpr hdefect_nat
    have hpow_fac : (1 - p) ^ #N_g - (1 - p) ^ (∑ u : ↥T, #(A u)) =
        (1 - p) ^ #N_g * (1 - (1 - p) ^ d) := by
      rw [show ∑ u : ↥T, #(A u) = #N_g + d from (Nat.add_sub_of_le hcard_le).symm, pow_add]; ring
    have hdiff_pow : (1 - p) ^ #N_g - (1 - p) ^ (∑ u : ↥T, #(A u)) ≤ (k : ℝ) ^ 4 * p := by
      rw [hpow_fac]
      have hd_le1 : (1 - p) ^ d ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hN_le1 : (1 - p) ^ #N_g ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have hstep1 : (1 - p) ^ #N_g * (1 - (1 - p) ^ d) ≤ 1 - (1 - p) ^ d := by
        simpa using mul_le_mul_of_nonneg_right hN_le1 (by linarith)
      linarith [one_sub_mul_le_pow hp1 d, mul_le_mul_of_nonneg_right hd_le hp_pos.le]
    rw [show p ^ #T * (1 - p) ^ #N_g - p ^ #T * (1 - p) ^ (∑ u : ↥T, #(A u)) =
      p ^ #T * ((1 - p) ^ #N_g - (1 - p) ^ (∑ u : ↥T, #(A u))) by ring]
    exact mul_le_mul_of_nonneg_left hdiff_pow (pow_nonneg hp_pos.le _)
  let M : ℝ := (1 + ε_t) * D_t
  have hcard_good : (#(goodEdgeTuples H e₀ T) : ℝ) ≤ M ^ #T :=
    (show (#(goodEdgeTuples H e₀ T) : ℝ) ≤ (#(allEdgeTuples H T) : ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)).trans
      (card_allEdgeTuples_le H T (fun v _ ↦ (hdeg v).2))
  have hMp_full : M ^ #T * p ^ #T ≤ 2 := by
    have hcancel : (1 + ε_t) * D_t * (δ / D_t) = (1 + ε_t) * δ := by field_simp
    rw [show M ^ #T * p ^ #T = (1 + ε_t) ^ #T * δ ^ #T from by
      dsimp [M, p]; rw [← mul_pow, hcancel, mul_pow]]
    exact (mul_le_mul (one_plus_eps_pow_le_two hk3 hTk hε0 hε1)
      (pow_le_one₀ hδ0.le (by linarith)) (pow_nonneg hδ0.le _) (by norm_num)).trans_eq (mul_one _)
  have hp_le : p ≤ 1 / D_t := div_le_div_of_nonneg_right (by linarith) hDt_pos.le
  have hle : (∑ g ∈ goodEdgeTuples H e₀ T, p ^ #T * (1 - p) ^
        #(((Finset.univ : Finset ↥T).image g).biUnion (edgeConflictFinset H))) -
      (∑ g ∈ goodEdgeTuples H e₀ T, p ^ #T * (1 - p) ^
        (∑ u : ↥T, #(edgeConflictFinset H (g u)))) ≤ 2 * (k : ℝ) ^ 4 / D_t := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ (#(goodEdgeTuples H e₀ T) : ℝ) * p ^ #T * ((k : ℝ) ^ 4 * p) := by
            simpa [Finset.sum_const, nsmul_eq_mul, mul_assoc] using Finset.sum_le_sum hterm_diff
      _ ≤ M ^ #T * p ^ #T * ((k : ℝ) ^ 4 * p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_good
              (pow_nonneg hp_pos.le _)) (by positivity)
      _ ≤ 2 * ((k : ℝ) ^ 4 * (1 / D_t)) :=
            mul_le_mul hMp_full (mul_le_mul_of_nonneg_left hp_le (by positivity))
              (by positivity) (by norm_num)
      _ = 2 * (k : ℝ) ^ 4 / D_t := by ring
  exact ⟨hnn, hle⟩

private lemma abs_subset_event_prob_sub_prod_le {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (e₀ : ↥H.edges) {T : Finset V} (hTe₀ : T ⊆ e₀.1) (hT2 : 2 ≤ #T) :
    |weightedPiProb (edgeBernoulliWeight H (δ / D_t))
        (fun ω ↦ ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) -
      ∏ u ∈ T, matchedVertexProb H (δ / D_t) u| ≤ 32 * (k : ℝ) ^ 4 / D_t := by
  obtain ⟨hkR, -, -, hδ48, hp_pos, hp_half, -⟩ :=
    nibble_params_basic hk3 hDt hε0 hε1 hδ0 hkδ
  have hk1 : 1 ≤ k := by omega
  have hTk : #T ≤ k := (Finset.card_le_card hTe₀).trans (H.edge_card e₀.1 e₀.2).le
  have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hDt_pos : 0 < D_t := by nlinarith
  let p : ℝ := δ / D_t; have hp1 : p ≤ 1 := by linarith
  let w := edgeBernoulliWeight H p; have hw := isProbWeight_edgeBernoulliWeight H hp_pos.le hp1
  let B : (↥H.edges → Bool) → Finset V := fun ω ↦ (isolatedMatching H ω).biUnion id
  let evA : (↥H.edges → Bool) → Prop := fun ω ↦ e₀.1 ∈ isolatedMatching H ω ∧ ∀ u ∈ T, u ∈ B ω
  let evB : (↥H.edges → Bool) → Prop := fun ω ↦ e₀.1 ∉ isolatedMatching H ω ∧ ∀ u ∈ T, u ∈ B ω
  have hP_split : weightedPiProb w (fun ω ↦ ∀ u ∈ T, u ∈ B ω) =
      weightedPiProb w evA + weightedPiProb w evB := by
    have h1 := weightedPiProb_not_and w (fun ω ↦ e₀.1 ∈ isolatedMatching H ω)
      (fun ω ↦ ∀ u ∈ T, u ∈ B ω)
    change weightedPiProb w evB =
      weightedPiProb w (fun ω ↦ ∀ u ∈ T, u ∈ B ω) - weightedPiProb w evA at h1
    linarith
  have hA_nonneg : 0 ≤ weightedPiProb w evA := weightedPiProb_nonneg hw _
  have hA_le : weightedPiProb w evA ≤ 1 / D_t := by
    have hmono := weightedPiProb_mono hw (P := evA)
      (Q := fun ω ↦ e₀.1 ∈ isolatedMatching H ω) fun _ h ↦ h.1
    rw [weightedPiProb_mem_isolatedMatching_eq hp_pos.le hp1 e₀] at hmono
    have hpow_le : (1 - p) ^ #(edgeConflictFinset H e₀) ≤ 1 :=
      pow_le_one₀ (by linarith) (by linarith)
    have hp_le : p * (1 - p) ^ #(edgeConflictFinset H e₀) ≤ p := by
      simpa using mul_le_mul_of_nonneg_left hpow_le hp_pos.le
    exact (hmono.trans hp_le).trans (div_le_div_of_nonneg_right (by linarith) hDt_pos.le)
  have hB_eq := weightedPiProb_not_mem_and_forall_mem_eq hk1 hlin hp_pos.le hp1 e₀ hTe₀ hTne
  have hgood_sub : goodEdgeTuples H e₀ T ⊆ allEdgeTuples H T := Finset.filter_subset _ _
  have hQ_split : ∏ u ∈ T, matchedVertexProb H p u =
      (∑ g ∈ goodEdgeTuples H e₀ T,
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u)))) +
      (∑ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u)))) := by
    rw [prod_matchedVertexProb_eq_sum_allEdgeTuples H p T, ← Finset.sum_sdiff hgood_sub, add_comm]
  let M : ℝ := (1 + ε_t) * D_t
  have hQ_bad_nonneg : 0 ≤ ∑ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
      p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hp_pos.le _) (pow_nonneg (by linarith) _)
  have hQ_bad_le : ∑ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
      p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) ≤ 2 * (k : ℝ) ^ 4 / D_t := by
    have hsum_le : ∑ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
        p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) ≤
        (#(allEdgeTuples H T \ goodEdgeTuples H e₀ T) : ℝ) * p ^ #T := by
      have hterm1 : ∀ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
          p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u))) ≤ p ^ #T := fun g _ ↦
        mul_le_of_le_one_right (pow_nonneg hp_pos.le _) (pow_le_one₀ (by linarith) (by linarith))
      simpa [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hterm1
    have hcard_bad := card_sdiff_goodEdgeTuples_le hlin e₀ hTk (fun v ↦ (hdeg v).2) (by positivity)
    have hMp : M ^ (#T - 1) * p ^ #T ≤ 2 / D_t := by
      have hsub1 : #T - 1 + 1 = #T := by omega
      have hDt_pow : D_t ^ #T = D_t ^ (#T - 1) * D_t := by conv_lhs => rw [← hsub1, pow_succ]
      rw [show M ^ (#T - 1) * p ^ #T = (1 + ε_t) ^ (#T - 1) * δ ^ #T / D_t from by
        dsimp [M, p]; rw [div_pow, mul_pow, hDt_pow]; field_simp]
      exact div_le_div_of_nonneg_right ((mul_le_mul
        (one_plus_eps_pow_le_two hk3 ((Nat.sub_le #T 1).trans hTk) hε0 hε1)
        (pow_le_one₀ hδ0.le (by linarith)) (pow_nonneg hδ0.le _) (by norm_num)).trans_eq
        (mul_one _)) hDt_pos.le
    have hk2 : 9 ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk3' : 27 ≤ (k : ℝ) ^ 3 := by nlinarith
    have hpoly_k : (k : ℝ) + (k : ℝ) ^ 2 * ((k : ℝ) + 1) ≤ (k : ℝ) ^ 4 := by nlinarith
    calc _ ≤ (#(allEdgeTuples H T \ goodEdgeTuples H e₀ T) : ℝ) * p ^ #T := hsum_le
      _ ≤ ((k : ℝ) + (k : ℝ) ^ 2 * ((k : ℝ) + 1)) * (M ^ (#T - 1) * p ^ #T) :=
            (mul_le_mul_of_nonneg_right hcard_bad (pow_nonneg hp_pos.le #T)).trans_eq
              (mul_assoc _ _ _)
      _ ≤ (k : ℝ) ^ 4 * (2 / D_t) :=
            mul_le_mul hpoly_k hMp (mul_nonneg (pow_nonneg (by positivity) _)
              (pow_nonneg hp_pos.le _)) (by positivity)
      _ = 2 * (k : ℝ) ^ 4 / D_t := by ring
  obtain ⟨hgood_diff_nonneg, hgood_diff_le⟩ :=
    goodTuples_prob_diff_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg e₀ hTk
  rw [← hB_eq] at hgood_diff_nonneg hgood_diff_le
  let D_good := weightedPiProb w evB - ∑ g ∈ goodEdgeTuples H e₀ T,
    p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u)))
  let Q_bad := ∑ g ∈ allEdgeTuples H T \ goodEdgeTuples H e₀ T,
    p ^ #T * (1 - p) ^ (∑ u : ↥T, #(edgeConflictFinset H (g u)))
  rw [show weightedPiProb w (fun ω ↦ ∀ u ∈ T, u ∈ B ω) - ∏ u ∈ T, matchedVertexProb H p u =
      D_good + weightedPiProb w evA -
        Q_bad from by rw [hP_split, hQ_split]; dsimp [D_good, Q_bad]; ring]
  have habs_tri : |D_good + weightedPiProb w evA - Q_bad| ≤
      |D_good| + |weightedPiProb w evA| + |Q_bad| := by
    linarith [abs_sub (D_good +
      weightedPiProb w evA) Q_bad, abs_add_le D_good (weightedPiProb w evA)]
  have h1_le_k4 : 1 / D_t ≤ (k : ℝ) ^ 4 / D_t := by
    have hk2 : 9 ≤ (k : ℝ) ^ 2 := by nlinarith
    have hk4 : 81 ≤ (k : ℝ) ^ 4 := by nlinarith
    exact div_le_div_of_nonneg_right (by linarith) hDt_pos.le
  have hD_abs : |D_good| ≤ 2 * (k : ℝ) ^ 4 / D_t := by
    change |weightedPiProb w evB - _| ≤ _; rw [abs_of_nonneg hgood_diff_nonneg]; exact hgood_diff_le
  have hA_abs : |weightedPiProb w evA| ≤ (k : ℝ) ^ 4 / D_t := by
    rw [abs_of_nonneg hA_nonneg]; exact hA_le.trans h1_le_k4
  have hQ_abs : |Q_bad| ≤ 2 * (k : ℝ) ^ 4 / D_t := by
    rw [abs_of_nonneg hQ_bad_nonneg]; exact hQ_bad_le
  have h5_le_32 : 5 * (k : ℝ) ^ 4 / D_t ≤ 32 * (k : ℝ) ^ 4 / D_t :=
    div_le_div_of_nonneg_right (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity]) hDt_pos.le
  linarith [show 2 * (k : ℝ) ^ 4 / D_t + (k : ℝ) ^ 4 / D_t + 2 * (k : ℝ) ^ 4 / D_t =
    5 * (k : ℝ) ^ 4 / D_t by ring]

/-- Single-nibble survival expectation estimate: on `e.erase v` (for `e ∈ H.edges` and `v ∈ e`),
`edgeSurviveExpect H (δ / D_t) (nibbleMStar k D_t ε_t δ) (e.erase v)` approximates
`(1 - nibbleMStar k D_t ε_t δ) ^ (k - 1)` within `(2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t`. -/
theorem survivingEdgeMean_approx {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    {e : Finset V} (he : e ∈ H.edges) {v : V} (hv : v ∈ e) :
    |edgeSurviveExpect H (δ / D_t) (nibbleMStar k D_t ε_t δ) (e.erase v) -
        (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1)| ≤ (2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t := by
  obtain ⟨-, -, -, -, hp_pos, hp_half, -⟩ := nibble_params_basic hk3 hDt hε0 hε1 hδ0 hkδ
  have hDt_pos : 0 < D_t := by nlinarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
  have hcard_erase : #(e.erase v) = k - 1 := by rw [Finset.card_erase_of_mem hv, H.edge_card e he]
  have hmain := abs_edgeSurviveExpect_sub_pow_le H hp_pos.le (by linarith) (e.erase v)
    (fun u _ ↦ by linarith [(matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u).1,
      (matchedVertexProb_bounds hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u).2.1])
    (fun u _ ↦ thinSurviveProb_nonneg hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u)
    (fun u _ ↦ thinSurviveProb_le_one hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg u)
  rw [hcard_erase] at hmain
  have hterm : ∀ T ∈ (e.erase v).powerset.filter (fun T ↦ 2 ≤ #T),
      |weightedPiProb (edgeBernoulliWeight H (δ / D_t))
          (fun ω ↦ ∀ u ∈ T, u ∈ (isolatedMatching H ω).biUnion id) -
        ∏ u ∈ T, matchedVertexProb H (δ / D_t) u| ≤ 32 * (k : ℝ) ^ 4 / D_t := fun T hT ↦ by
    rcases Finset.mem_filter.mp hT with ⟨hTpow, hT2⟩
    exact abs_subset_event_prob_sub_prod_le hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg ⟨e, he⟩
      ((Finset.mem_powerset.mp hTpow).trans (Finset.erase_subset v e)) hT2
  have hcard_filt : (#((e.erase v).powerset.filter (fun T ↦ 2 ≤ #T)) : ℝ) ≤
      (2 : ℝ) ^ (k - 1) := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_powerset, hcard_erase])
  have hpow_eq : (2 : ℝ) ^ (k - 1) * (32 * (k : ℝ) ^ 4 / D_t) =
      (2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t := by
    rw [show k + 4 = (k - 1) + 5 by omega, pow_add]; norm_num; ring
  calc _ ≤ (#((e.erase v).powerset.filter (fun T ↦ 2 ≤ #T)) : ℝ) * (32 * (k : ℝ) ^ 4 / D_t) := by
            simpa [Finset.sum_const, nsmul_eq_mul] using hmain.trans (Finset.sum_le_sum hterm)
    _ ≤ (2 : ℝ) ^ (k - 1) * (32 * (k : ℝ) ^ 4 / D_t) :=
          mul_le_mul_of_nonneg_right hcard_filt (by positivity)
    _ = (2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t := hpow_eq

/-- Summing `edgeSurviveExpect` over all hyperedges incident to `v`: the total expected survival
weight approximates `(1 - mStar) ^ (k - 1) * H.degree v` within `(2 : ℝ) ^ (k + 5) * k ^ 4`. -/
theorem sum_edgeSurviveExpect_approx {H : UniformHypergraph k V} (hk3 : 3 ≤ k)
    {D_t ε_t δ : ℝ} (hDt : 100 * (k : ℝ) ^ 2 ≤ D_t) (hε0 : 0 ≤ ε_t)
    (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) (hδ0 : 0 < δ) (hkδ : (k : ℝ) * δ ≤ 1 / 16)
    (hlin : H.IsLinear)
    (hdeg : ∀ v : V, (1 - ε_t) * D_t ≤ (H.degree v : ℝ) ∧ (H.degree v : ℝ) ≤ (1 + ε_t) * D_t)
    (v : V) :
    |∑ e ∈ H.incEdges v,
        edgeSurviveExpect H (δ / D_t) (nibbleMStar k D_t ε_t δ) (e.erase v) -
        (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1) * (H.degree v : ℝ)| ≤
      (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 := by
  obtain ⟨-, -, hε48, -, -, -, -⟩ := nibble_params_basic hk3 hDt hε0 hε1 hδ0 hkδ
  have hDt_pos : 0 < D_t := by nlinarith [show (3 : ℝ) ≤ k by exact_mod_cast hk3]
  have hconst : (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1) * (H.degree v : ℝ) =
      ∑ _e ∈ H.incEdges v, (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1) := by
    rw [Finset.sum_const, ← degree_def, nsmul_eq_mul, mul_comm]
  rw [hconst, ← Finset.sum_sub_distrib]
  have hterm : ∀ e ∈ H.incEdges v,
      |edgeSurviveExpect H (δ / D_t) (nibbleMStar k D_t ε_t δ) (e.erase v) -
        (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1)| ≤
        (2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t := fun e he ↦ by
    rcases mem_incEdges_iff.mp he with ⟨he_edges, hv_e⟩
    exact survivingEdgeMean_approx hk3 hDt hε0 hε1 hδ0 hkδ hlin hdeg he_edges hv_e
  have hdeg_le : (H.degree v : ℝ) ≤ 2 * D_t := by
    nlinarith [(hdeg v).2, show 1 + ε_t ≤ 2 by linarith]
  have hpow_eq : 2 * D_t * ((2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t) =
      (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 := by
    have h2 : (2 : ℝ) * (2 : ℝ) ^ (k + 4) = (2 : ℝ) ^ (k + 5) := by
      rw [show k + 5 = (k + 4) + 1 by omega, pow_succ' (2 : ℝ) (k + 4)]
    calc 2 * D_t * ((2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t)
        = (2 * (2 : ℝ) ^ (k + 4)) * (k : ℝ) ^ 4 * (D_t / D_t) := by ring
      _ = (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 := by rw [div_self hDt_pos.ne', mul_one, h2]
  calc |∑ e ∈ H.incEdges v,
        (edgeSurviveExpect H (δ / D_t) (nibbleMStar k D_t ε_t δ) (e.erase v) -
          (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1))|
      ≤ (H.degree v : ℝ) * ((2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t) := by
          simpa [Finset.sum_const, ← degree_def, nsmul_eq_mul] using
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ (2 * D_t) * ((2 : ℝ) ^ (k + 4) * (k : ℝ) ^ 4 / D_t) :=
          mul_le_mul_of_nonneg_right hdeg_le (by positivity)
    _ = (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 := hpow_eq

end InclusionExclusionExpect

end TauCeti.UniformHypergraph
