module

public import PaperLib.Combinatorics.Hypergraph.LinearNibbleStep
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hypergraph Restriction, Matching Lifting, and Deterministic Nibble Schedule

Deterministic restriction and scheduling infrastructure for iterating the linear hypergraph nibble
from `PaperLib.Combinatorics.Hypergraph.LinearNibbleStep`, proved under standard Lean axioms:

1. **Restriction and matching lifting**: `restrictFinset` transfers `H : UniformHypergraph k V` to
   `↥S` preserving linearity and degrees (`restrictFinset_isLinear`, `degree_restrictFinset_eq`),
   `liftMatchingRestrict` lifts and combines matchings, and `card_vertices_ge_of_isLinear` bounds
   `|V|` from below.
2. **Deterministic nibble schedule**: `nibbleSchedulePair`, `nibbleScheduleD`, `nibbleScheduleEps`,
   and `nibbleFloor` govern the round parameters, with `nibbleSchedule_threshold`,
   `nibbleSchedule_step_bounds`, `nibbleSchedule_bounds`, `nibbleSchedule_exists_stop`, and the
   universe-polymorphic iterated matching-lifting theorem `nibble_matching_lift_iterate`.

## Formalization notes

None.
-/

public section

open Finset Combinatorics.LinearNibble

namespace TauCeti.UniformHypergraph

/-! ### 1. Hypergraph Restriction to `↥S` and Matching Lifting -/

section RestrictAndLift

variable {k : ℕ} {V : Type*} [DecidableEq V]

private lemma subtype_image_val_eq {S e : Finset V} (he : e ⊆ S) :
    (e.subtype (· ∈ S)).image Subtype.val = e := by
  ext x
  simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists, exists_and_right,
    exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he hx, hx⟩⟩

private lemma image_val_subtype_eq {S : Finset V} (e' : Finset ↥S) :
    (e'.image Subtype.val).subtype (· ∈ S) = e' := by
  ext x
  simp only [Finset.mem_subtype, Finset.mem_image, Subtype.exists]
  exact ⟨fun ⟨y, hyS, hy, hyx⟩ ↦ (show (⟨y, hyS⟩ : ↥S) = x from Subtype.ext hyx) ▸ hy,
    fun hx ↦ ⟨x.1, x.2, hx, rfl⟩⟩

private lemma image_val_subset {S : Finset V} (e' : Finset ↥S) :
    e'.image Subtype.val ⊆ S :=
  Finset.image_subset_iff.mpr fun x _ ↦ x.2

/-- Restricting a `k`-uniform hypergraph `H` on `V` to the subtype `↥S` of a vertex subset
`S : Finset V`, keeping all hyperedges of `H` contained in `S`. -/
def restrictFinset (H : UniformHypergraph k V) (S : Finset V) : UniformHypergraph k ↥S where
  edges := (H.edges.filter (· ⊆ S)).image (fun e ↦ e.subtype (· ∈ S))
  edge_card e' he' := by
    rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heH, heS⟩
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq heS]
    exact H.edge_card e heH

/-- Definitional unfolding of `TauCeti.UniformHypergraph.restrictFinset`. -/
lemma restrictFinset_def (H : UniformHypergraph k V) (S : Finset V) :
    H.restrictFinset S =
      ⟨(H.edges.filter (· ⊆ S)).image (fun e ↦ e.subtype (· ∈ S)),
        fun e' he' ↦ by
          rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
          rcases Finset.mem_filter.mp he with ⟨heH, heS⟩
          rw [← Finset.card_image_of_injective _ Subtype.val_injective, subtype_image_val_eq heS]
          exact H.edge_card e heH⟩ := by rfl

/-- Hyperedge finset of `H.restrictFinset S`. -/
lemma edges_restrictFinset (H : UniformHypergraph k V) (S : Finset V) :
    (H.restrictFinset S).edges =
      (H.edges.filter (· ⊆ S)).image (fun e ↦ e.subtype (· ∈ S)) := by rfl

/-- Membership characterization for `(H.restrictFinset S).edges`: `e'` is an edge of
`H.restrictFinset S` iff `e'.image Subtype.val` is an edge of `H`. -/
@[simp, grind =] theorem mem_edges_restrictFinset_iff {H : UniformHypergraph k V} {S : Finset V}
    {e' : Finset ↥S} :
    e' ∈ (H.restrictFinset S).edges ↔ e'.image Subtype.val ∈ H.edges := by
  rw [edges_restrictFinset, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases Finset.mem_filter.mp he with ⟨heH, heS⟩
    rwa [subtype_image_val_eq heS]
  · intro himg
    exact ⟨e'.image Subtype.val, Finset.mem_filter.mpr ⟨himg, image_val_subset e'⟩,
      image_val_subtype_eq e'⟩

/-- Restricting a linear `k`-uniform hypergraph `H` to `↥S` preserves linearity. -/
theorem restrictFinset_isLinear {H : UniformHypergraph k V} (hlin : H.IsLinear) (S : Finset V) :
    (H.restrictFinset S).IsLinear := by
  rw [isLinear_iff]
  intro e₁ he₁ e₂ he₂ hne
  have h1 : e₁.image Subtype.val ∈ H.edges := mem_edges_restrictFinset_iff.mp he₁
  have h2 : e₂.image Subtype.val ∈ H.edges := mem_edges_restrictFinset_iff.mp he₂
  have hne' : e₁.image Subtype.val ≠ e₂.image Subtype.val :=
    fun heq ↦ hne (Finset.image_injective Subtype.val_injective heq)
  calc #(e₁ ∩ e₂)
      = #((e₁ ∩ e₂).image Subtype.val) :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ #(e₁.image Subtype.val ∩ e₂.image Subtype.val) :=
          Finset.card_le_card (Finset.image_inter_subset Subtype.val e₁ e₂)
    _ ≤ 1 := hlin.card_inter_le_one h1 h2 hne'

/-- For every `v : ↥S`, the degree of `v` in `H.restrictFinset S` equals the degree of `v.1` in
`H.induce S`. -/
theorem degree_restrictFinset_eq (H : UniformHypergraph k V) (S : Finset V) (v : ↥S) :
    (H.restrictFinset S).degree v = (H.induce S).degree v.1 := by
  rw [degree_def, degree_def]
  refine Finset.card_bij (fun e' _ ↦ e'.image Subtype.val) ?_
    (fun _ _ _ _ h ↦ Finset.image_injective Subtype.val_injective h) ?_
  · intro e' he'
    rcases mem_incEdges_iff.mp he' with ⟨he'E, hv⟩
    exact mem_incEdges_iff.mpr ⟨mem_induce_edges_iff.mpr
      ⟨mem_edges_restrictFinset_iff.mp he'E, image_val_subset e'⟩,
      Finset.mem_image_of_mem Subtype.val hv⟩
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heE, hv⟩
    rcases mem_induce_edges_iff.mp heE with ⟨heH, heS⟩
    refine ⟨e.subtype (· ∈ S), mem_incEdges_iff.mpr ⟨mem_edges_restrictFinset_iff.mpr ?_, ?_⟩,
      subtype_image_val_eq heS⟩
    · rwa [subtype_image_val_eq heS]
    · exact Finset.mem_subtype.mpr hv

/-- On `Finset.univ`, the degree of `v : ↥(Finset.univ : Finset V)` in
`H.restrictFinset Finset.univ` equals `H.degree v.1`. -/
theorem degree_restrictFinset_univ [Fintype V] (H : UniformHypergraph k V)
    (v : ↥(Finset.univ : Finset V)) :
    (H.restrictFinset Finset.univ).degree v = H.degree v.1 := by
  rw [degree_restrictFinset_eq, induce_univ]

/-- Relates vertex degrees in `H.restrictFinset (V'.image Subtype.val)` to vertex degrees in
`(H.restrictFinset S).induce V'`. -/
theorem degree_restrictFinset_image_eq (H : UniformHypergraph k V) {S : Finset V}
    (V' : Finset ↥S) {u : ↥(V'.image Subtype.val)} {v : ↥S} (hvu : v.1 = u.1) :
    (H.restrictFinset (V'.image Subtype.val)).degree u =
      ((H.restrictFinset S).induce V').degree v := by
  rw [degree_restrictFinset_eq, degree_def, degree_def]
  refine Finset.card_bij (fun e _ ↦ e.subtype (· ∈ S)) ?_ ?_ ?_
  · intro e he
    rcases mem_incEdges_iff.mp he with ⟨heE, hue⟩
    rcases mem_induce_edges_iff.mp heE with ⟨heH, heS⟩
    refine mem_incEdges_iff.mpr ⟨mem_induce_edges_iff.mpr
      ⟨mem_edges_restrictFinset_iff.mpr ?_, fun x hx ↦ ?_⟩, Finset.mem_subtype.mpr (hvu ▸ hue)⟩
    · have heS' : e ⊆ S := heS.trans (image_val_subset V')
      rwa [subtype_image_val_eq heS']
    · rcases Finset.mem_image.mp (heS (Finset.mem_subtype.mp hx)) with ⟨y, hyV', hyx⟩
      exact (Subtype.ext hyx) ▸ hyV'
  · intro e₁ he₁ e₂ he₂ heq
    have h1 : e₁ ⊆ S := (mem_induce_edges_iff.mp (mem_incEdges_iff.mp he₁).1).2.trans
      (image_val_subset V')
    have h2 : e₂ ⊆ S := (mem_induce_edges_iff.mp (mem_incEdges_iff.mp he₂).1).2.trans
      (image_val_subset V')
    rw [← subtype_image_val_eq h1, ← subtype_image_val_eq h2, heq]
  · intro e' he'
    rcases mem_incEdges_iff.mp he' with ⟨he'E, hve'⟩
    rcases mem_induce_edges_iff.mp he'E with ⟨he'S, he'V'⟩
    refine ⟨e'.image Subtype.val, mem_incEdges_iff.mpr ⟨mem_induce_edges_iff.mpr
      ⟨mem_edges_restrictFinset_iff.mp he'S, Finset.image_subset_image he'V'⟩, ?_⟩,
      image_val_subtype_eq e'⟩
    rw [← hvu]; exact Finset.mem_image_of_mem Subtype.val hve'

end RestrictAndLift

end TauCeti.UniformHypergraph

namespace Combinatorics.LinearNibble

section LiftMatching

variable {V : Type*} [DecidableEq V]

/-- Lifts a hyperedge family `M' : Finset (Finset ↥S)` on the subtype `↥S` back to a hyperedge
family on `V` by taking `Finset.image Subtype.val` of each edge. -/
def liftMatching {S : Finset V} (M' : Finset (Finset ↥S)) : Finset (Finset V) :=
  M'.image (Finset.image Subtype.val)

/-- Definitional unfolding of `Combinatorics.LinearNibble.liftMatching`. -/
lemma liftMatching_def {S : Finset V} (M' : Finset (Finset ↥S)) :
    liftMatching M' = M'.image (Finset.image Subtype.val) := by rfl

/-- Membership characterization for `Combinatorics.LinearNibble.liftMatching`. -/
@[simp, grind =] theorem mem_liftMatching_iff {S : Finset V} {M' : Finset (Finset ↥S)}
    {e : Finset V} :
    e ∈ liftMatching M' ↔ ∃ e' ∈ M', e'.image Subtype.val = e := Finset.mem_image

/-- Lifting preserves the number of hyperedges. -/
@[simp] theorem card_liftMatching {S : Finset V} (M' : Finset (Finset ↥S)) :
    #(liftMatching M') = #M' :=
  Finset.card_image_of_injective M' (Finset.image_injective Subtype.val_injective)

/-- Lifting preserves pairwise disjointness of hyperedges. -/
theorem liftMatching_pairwiseDisjoint {S : Finset V} {M' : Finset (Finset ↥S)}
    (hdisj : (M' : Set (Finset ↥S)).PairwiseDisjoint id) :
    (liftMatching M' : Set (Finset V)).PairwiseDisjoint id := by
  intro e₁ he₁ e₂ he₂ hne
  rcases mem_liftMatching_iff.mp (Finset.mem_coe.mp he₁) with ⟨e₁', he₁', rfl⟩
  rcases mem_liftMatching_iff.mp (Finset.mem_coe.mp he₂) with ⟨e₂', he₂', rfl⟩
  have hne' : e₁' ≠ e₂' := fun h ↦ hne (congrArg (Finset.image Subtype.val) h)
  exact (Finset.disjoint_image Subtype.val_injective).mpr (hdisj he₁' he₂' hne')

/-- Every hyperedge in `liftMatching M'` is contained in `S`, so
`(liftMatching M').biUnion id ⊆ S`. -/
theorem liftMatching_biUnion_subset {S : Finset V} (M' : Finset (Finset ↥S)) :
    (liftMatching M').biUnion id ⊆ S := by
  intro v hv
  rcases Finset.mem_biUnion.mp hv with ⟨e, he, hve⟩
  rcases mem_liftMatching_iff.mp he with ⟨e', _, rfl⟩
  exact TauCeti.UniformHypergraph.image_val_subset e' hve

end LiftMatching

end Combinatorics.LinearNibble

namespace TauCeti.UniformHypergraph

section RestrictAndLiftContinue

variable {k : ℕ} {V : Type*} [DecidableEq V]

/-- If `M' ⊆ (H.restrictFinset S).edges`, then `liftMatching M' ⊆ H.edges`. -/
theorem liftMatching_subset_edges {H : UniformHypergraph k V} {S : Finset V}
    {M' : Finset (Finset ↥S)} (hM' : M' ⊆ (H.restrictFinset S).edges) :
    liftMatching M' ⊆ H.edges := fun _ he ↦ by
  rcases mem_liftMatching_iff.mp he with ⟨e', he', rfl⟩
  exact mem_edges_restrictFinset_iff.mp (hM' he')

/-- Combining an existing matching `M₀ ⊆ H.edges` (disjoint from `S`) with a lifted matching
`liftMatching M'` from `H.restrictFinset S` yields a disjoint union matching of cardinality
`#M₀ + #M'` inside `H.edges` (requiring `1 ≤ k` so lifted edges are nonempty and cannot
collide with `∅ ∈ M₀`). -/
theorem liftMatchingRestrict {H : UniformHypergraph k V} (hk : 1 ≤ k) {S : Finset V}
    {M₀ : Finset (Finset V)} {M' : Finset (Finset ↥S)}
    (hM₀_sub : M₀ ⊆ H.edges)
    (hM₀_disj : (M₀ : Set (Finset V)).PairwiseDisjoint id)
    (hS_disj : Disjoint S (M₀.biUnion id))
    (hM'_sub : M' ⊆ (H.restrictFinset S).edges)
    (hM'_disj : (M' : Set (Finset ↥S)).PairwiseDisjoint id) :
    M₀ ∪ liftMatching M' ⊆ H.edges ∧
      (M₀ ∪ liftMatching M' : Set (Finset V)).PairwiseDisjoint id ∧
      Disjoint M₀ (liftMatching M') ∧
      #(M₀ ∪ liftMatching M') = #M₀ + #M' := by
  have hcross : ∀ e₁ ∈ M₀, ∀ e₂ ∈ liftMatching M', Disjoint e₁ e₂ := by
    intro e₁ he₁ e₂ he₂
    rcases mem_liftMatching_iff.mp he₂ with ⟨e₂', _, rfl⟩
    exact hS_disj.symm.mono (Finset.subset_biUnion_of_mem id he₁) (image_val_subset e₂')
  have hdisj_all : (M₀ ∪ liftMatching M' : Set (Finset V)).PairwiseDisjoint id := by
    intro e₁ he₁ e₂ he₂ hne
    rcases he₁ with he₁ | he₁ <;> rcases he₂ with he₂ | he₂
    · exact hM₀_disj he₁ he₂ hne
    · exact hcross e₁ (Finset.mem_coe.mp he₁) e₂ (Finset.mem_coe.mp he₂)
    · exact (hcross e₂ (Finset.mem_coe.mp he₂) e₁ (Finset.mem_coe.mp he₁)).symm
    · exact liftMatching_pairwiseDisjoint hM'_disj he₁ he₂ hne
  have hdisj_sets : Disjoint M₀ (liftMatching M') := Finset.disjoint_left.mpr fun e he₁ he₂ ↦ by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by rw [H.edge_card e (hM₀_sub he₁)]; exact hk)
    exact Finset.disjoint_left.mp (hcross e he₁ e he₂) hv hv
  exact ⟨Finset.union_subset hM₀_sub (liftMatching_subset_edges hM'_sub), hdisj_all, hdisj_sets,
    by rw [Finset.card_union_of_disjoint hdisj_sets, card_liftMatching]⟩

/-- In a finite linear `k`-uniform hypergraph `H`, every vertex `v₀` witnesses
`(k - 1) * H.degree v₀ + 1 ≤ Fintype.card V`. -/
theorem card_vertices_ge_of_isLinear [Fintype V] {H : UniformHypergraph k V} (hlin : H.IsLinear)
    (v₀ : V) : (k - 1) * H.degree v₀ + 1 ≤ Fintype.card V := by
  let links : Finset V := (H.incEdges v₀).biUnion fun e ↦ e.erase v₀
  have hnot : v₀ ∉ links := by simp [links]
  have hdisj : (H.incEdges v₀ : Set (Finset V)).PairwiseDisjoint fun e ↦ e.erase v₀ := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx₁ hx₂
    rcases Finset.mem_erase.mp hx₁ with ⟨hxne, hxe₁⟩
    rcases mem_incEdges_iff.mp (Finset.mem_coe.mp he₁) with ⟨he₁H, hv₀e₁⟩
    rcases mem_incEdges_iff.mp (Finset.mem_coe.mp he₂) with ⟨he₂H, hv₀e₂⟩
    have hsub : ({x, v₀} : Finset V) ⊆ e₁ ∩ e₂ := fun y hy ↦ by
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact Finset.mem_inter.mpr ⟨hxe₁, (Finset.mem_erase.mp hx₂).2⟩
      · rw [Finset.mem_singleton.mp hy']; exact Finset.mem_inter.mpr ⟨hv₀e₁, hv₀e₂⟩
    have h2 : 2 ≤ #(e₁ ∩ e₂) := (Finset.card_pair hxne).symm ▸ Finset.card_le_card hsub
    have h1 := hlin.card_inter_le_one he₁H he₂H hne
    omega
  have hcard_links : #links = (k - 1) * H.degree v₀ := by
    dsimp only [links]; rw [Finset.card_biUnion hdisj]
    have hterm : ∀ e ∈ H.incEdges v₀, #(e.erase v₀) = k - 1 := fun e he ↦ by
      rcases mem_incEdges_iff.mp he with ⟨heH, hv₀e⟩
      rw [Finset.card_erase_of_mem hv₀e, H.edge_card e heH]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm, ← degree_def]
  calc (k - 1) * H.degree v₀ + 1
      = #(insert v₀ links) := by rw [Finset.card_insert_of_notMem hnot, hcard_links]
    _ ≤ Fintype.card V := Finset.card_le_univ _

end RestrictAndLiftContinue

end TauCeti.UniformHypergraph

/-! ### 2. Deterministic Nibble Schedule and Iterated Lifting -/

namespace Combinatorics.LinearNibble

section DeterministicSchedule

/-- Simultaneous recursion defining `(D_t, ε_t)` along the deterministic nibble schedule. -/
noncomputable def nibbleSchedulePair (k : ℕ) (D_init L : ℝ) : ℕ → ℝ × ℝ
  | 0 => (D_init, 0)
  | t + 1 =>
    let D_t := (nibbleSchedulePair k D_init L t).1
    let ε_t := (nibbleSchedulePair k D_init L t).2
    let q := 1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))
    let D_next := q ^ (k - 1) * D_t
    (D_next, ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
      (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next)

/-- Definitional unfolding of `Combinatorics.LinearNibble.nibbleSchedulePair`. -/
lemma nibbleSchedulePair_def (k : ℕ) (D_init L : ℝ) :
    nibbleSchedulePair k D_init L = fun t ↦ match t with
      | 0 => (D_init, 0)
      | t + 1 =>
        let D_t := (nibbleSchedulePair k D_init L t).1
        let ε_t := (nibbleSchedulePair k D_init L t).2
        let q := 1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))
        let D_next := q ^ (k - 1) * D_t
        (D_next, ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
          (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next) := by
  funext t; cases t <;> rfl

/-- Base case `t = 0` of `nibbleSchedulePair`. -/
@[simp] lemma nibbleSchedulePair_zero (k : ℕ) (D_init L : ℝ) :
    nibbleSchedulePair k D_init L 0 = (D_init, 0) := by rfl

/-- Recursive step `t + 1` of `nibbleSchedulePair`. -/
lemma nibbleSchedulePair_succ (k : ℕ) (D_init L : ℝ) (t : ℕ) :
    nibbleSchedulePair k D_init L (t + 1) =
      let D_t := (nibbleSchedulePair k D_init L t).1
      let ε_t := (nibbleSchedulePair k D_init L t).2
      let q := 1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))
      let D_next := q ^ (k - 1) * D_t
      (D_next, ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
        (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next) := by rfl

/-- Target degree parameter `D_t` at round `t` of the deterministic nibble schedule. -/
noncomputable def nibbleScheduleD (k : ℕ) (D_init L : ℝ) (t : ℕ) : ℝ :=
  (nibbleSchedulePair k D_init L t).1

/-- Definitional unfolding of `Combinatorics.LinearNibble.nibbleScheduleD`. -/
lemma nibbleScheduleD_def (k : ℕ) (D_init L : ℝ) (t : ℕ) :
    nibbleScheduleD k D_init L t = (nibbleSchedulePair k D_init L t).1 := by rfl

/-- Initial target degree `nibbleScheduleD k D_init L 0 = D_init`. -/
@[simp] lemma nibbleScheduleD_zero (k : ℕ) (D_init L : ℝ) :
    nibbleScheduleD k D_init L 0 = D_init := by rfl

/-- Relative degree-error tolerance `ε_t` at round `t` of the deterministic nibble schedule. -/
noncomputable def nibbleScheduleEps (k : ℕ) (D_init L : ℝ) (t : ℕ) : ℝ :=
  (nibbleSchedulePair k D_init L t).2

/-- Definitional unfolding of `Combinatorics.LinearNibble.nibbleScheduleEps`. -/
lemma nibbleScheduleEps_def (k : ℕ) (D_init L : ℝ) (t : ℕ) :
    nibbleScheduleEps k D_init L t = (nibbleSchedulePair k D_init L t).2 := by rfl

/-- Initial error tolerance `nibbleScheduleEps k D_init L 0 = 0`. -/
@[simp] lemma nibbleScheduleEps_zero (k : ℕ) (D_init L : ℝ) :
    nibbleScheduleEps k D_init L 0 = 0 := by rfl

/-- One-step recurrence for `nibbleScheduleD`. -/
lemma nibbleScheduleD_succ (k : ℕ) (D_init L : ℝ) (t : ℕ) :
    nibbleScheduleD k D_init L (t + 1) =
      (1 - nibbleMStar k (nibbleScheduleD k D_init L t)
        (nibbleScheduleEps k D_init L t) (1 / (16 * (k : ℝ)))) ^ (k - 1) *
        nibbleScheduleD k D_init L t := by rfl

/-- One-step recurrence for `nibbleScheduleEps`. -/
lemma nibbleScheduleEps_succ (k : ℕ) (D_init L : ℝ) (t : ℕ) :
    nibbleScheduleEps k D_init L (t + 1) =
      nibbleScheduleEps k D_init L t +
        ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
          (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt (nibbleScheduleD k D_init L t)) /
          nibbleScheduleD k D_init L (t + 1) := by rfl

/-- Degree threshold `2 ^ (2 * k + 36) * k ^ 12 * L ^ 2` halting the deterministic nibble
schedule. -/
noncomputable def nibbleFloor (k : ℕ) (L : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2

/-- Definitional unfolding of `Combinatorics.LinearNibble.nibbleFloor`. -/
lemma nibbleFloor_def (k : ℕ) (L : ℝ) :
    nibbleFloor k L = (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2 := by rfl

/-- Any degree `D ≥ ⌈exp (100 * k ^ 2)⌉ + 2` (`k ≥ 3`) satisfies `100 * k ^ 2 ≤ log D` and
`nibbleFloor k (log D) ≤ D`. -/
theorem nibbleSchedule_threshold {k D : ℕ} (hk3 : 3 ≤ k)
    (hD : Nat.ceil (Real.exp (100 * (k : ℝ) ^ 2)) + 2 ≤ D) :
    100 * (k : ℝ) ^ 2 ≤ Real.log (D : ℝ) ∧ nibbleFloor k (Real.log (D : ℝ)) ≤ (D : ℝ) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hexp_le_D : Real.exp (100 * (k : ℝ) ^ 2) ≤ (D : ℝ) := by
    have hD' : (Nat.ceil (Real.exp (100 * (k : ℝ) ^ 2)) : ℝ) + 2 ≤ (D : ℝ) := by exact_mod_cast hD
    linarith only [Nat.le_ceil (Real.exp (100 * (k : ℝ) ^ 2)), hD']
  have hD_pos : (0 : ℝ) < D := lt_of_lt_of_le (Real.exp_pos _) hexp_le_D
  set L : ℝ := Real.log (D : ℝ)
  have hL : 100 * (k : ℝ) ^ 2 ≤ L := by
    rw [← Real.log_exp (100 * (k : ℝ) ^ 2)]
    exact Real.log_le_log (Real.exp_pos _) hexp_le_D
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  have hpow2 : (2 : ℝ) ^ (2 * k + 36) ≤ Real.exp (L / 2) := by
    have h1 := pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)] :
      (2 : ℝ) ≤ Real.exp 1) (2 * k + 36)
    rw [← Real.exp_nat_mul, mul_one, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hkR, hL]))
  have hk_pow12 : (k : ℝ) ^ 12 ≤ Real.exp (L / 4) := by
    have h1 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (k : ℝ)] : (k : ℝ) ≤ Real.exp (k : ℝ)) 12
    rw [← Real.exp_nat_mul, Nat.cast_ofNat] at h1
    exact h1.trans (Real.exp_le_exp.mpr (by nlinarith only [hkR, hL]))
  have hL_sq : L ^ 2 ≤ Real.exp (L / 4) := by
    have h4 := pow_le_pow_left₀ (by linarith only [hL900] : 0 ≤ L / 16)
      (by linarith [Real.add_one_le_exp (L / 16)] : L / 16 ≤ Real.exp (L / 16)) 4
    rw [← Real.exp_nat_mul, Nat.cast_ofNat,
      show (4 : ℝ) * (L / 16) = L / 4 by ring] at h4
    have hL2 : L ^ 2 ≤ (L / 16) ^ 4 := by
      have : (256 : ℝ) ^ 2 ≤ L ^ 2 := by nlinarith only [hL900]
      nlinarith only [this, show 0 ≤ L ^ 2 by positivity,
        show (L / 16) ^ 4 = L ^ 2 * L ^ 2 / 256 ^ 2 by ring]
    exact hL2.trans h4
  refine ⟨hL, ?_⟩
  rw [nibbleFloor_def]
  calc (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2
      ≤ Real.exp (L / 2) * Real.exp (L / 4) * Real.exp (L / 4) :=
          mul_le_mul (mul_le_mul hpow2 hk_pow12 (by positivity) (by positivity))
            hL_sq (by positivity) (by positivity)
    _ = Real.exp L := by rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ = (D : ℝ) := Real.exp_log hD_pos

private lemma nibbleFloor_ge_42 {k : ℕ} {L : ℝ} (hk3 : 3 ≤ k) (hL : 100 * (k : ℝ) ^ 2 ≤ L) :
    (2 : ℝ) ^ 42 ≤ nibbleFloor k L := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  have h2 : (2 : ℝ) ^ 42 ≤ (2 : ℝ) ^ (2 * k + 36) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hkL : (1 : ℝ) ≤ (k : ℝ) ^ 12 * L ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith only [hkR]))
      (by nlinarith only [hL900])
  rw [nibbleFloor_def, mul_assoc]
  exact (mul_one ((2 : ℝ) ^ 42)).symm.le.trans (mul_le_mul h2 hkL zero_le_one (by positivity))

private lemma nibbleSchedule_step_seven_eighths {k : ℕ} {L D_t ε_t : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt : nibbleFloor k L ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) :
    1 / (64 * (k : ℝ)) ≤ nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ∧
      nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ≤ 1 / (8 * (k : ℝ)) ∧
      (7 / 8 : ℝ) * D_t ≤
        (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hDt_ge : (900 : ℝ) ≤ D_t := by
    linarith only [hDt, nibbleFloor_ge_42 hk3 hL, show (900 : ℝ) ≤ (2 : ℝ) ^ 42 by norm_num]
  set δ : ℝ := 1 / (16 * (k : ℝ))
  set E : ℝ := - (k : ℝ) * δ * (1 - ε_t) + (k : ℝ) * δ / D_t
  have hm_eq : nibbleMStar k D_t ε_t δ = δ * (1 + ε_t) * Real.exp E := by rw [nibbleMStar_def]
  have hkδ : (k : ℝ) * δ = 1 / 16 := by dsimp [δ]; field_simp
  have hε48 : ε_t ≤ 1 / 48 := hε1.trans (one_div_le_one_div_of_le (by positivity) (by linarith))
  have hE_nonpos : E ≤ 0 := by
    have h1 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (k : ℝ) * δ) (by norm_num) hDt_ge
    dsimp [E]
    rw [show - (k : ℝ) * δ * (1 - ε_t) = - ((k : ℝ) * δ) * (1 - ε_t) by ring, hkδ]
    rw [hkδ] at h1; linarith only [h1, hε48]
  have hE_ge : - (1 / 16 : ℝ) ≤ E := by
    have hpos : 0 ≤ (k : ℝ) * δ / D_t := by positivity
    rw [hkδ] at hpos
    dsimp [E]
    rw [show - (k : ℝ) * δ * (1 - ε_t) = - ((k : ℝ) * δ) * (1 - ε_t) by ring, hkδ]
    nlinarith only [hpos, hε0]
  have hm_lo : 1 / (64 * (k : ℝ)) ≤ nibbleMStar k D_t ε_t δ := by
    have hexp_ge : (1 / 4 : ℝ) ≤ Real.exp E := by
      have h1 := Real.add_one_le_exp (- (1 / 16 : ℝ))
      exact (by norm_num : (1 / 4 : ℝ) ≤ 1 - 1 / 16).trans
        ((by linarith only [h1] : 1 - (1 / 16 : ℝ) ≤ Real.exp (- (1 / 16 : ℝ))).trans
          (Real.exp_le_exp.mpr hE_ge))
    rw [hm_eq]
    calc 1 / (64 * (k : ℝ)) = δ * 1 * (1 / 4) := by dsimp [δ]; ring
      _ ≤ δ * (1 + ε_t) * Real.exp E :=
          mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hε0]) (by positivity))
            hexp_ge (by norm_num) (by positivity)
  have hm_hi : nibbleMStar k D_t ε_t δ ≤ 1 / (8 * (k : ℝ)) := by
    rw [hm_eq]
    calc δ * (1 + ε_t) * Real.exp E
        ≤ δ * 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_left (by linarith only [hε48])
            (by positivity)) (Real.exp_le_one_iff.mpr hE_nonpos) (Real.exp_pos _).le (by positivity)
      _ = 1 / (8 * (k : ℝ)) := by dsimp [δ]; ring
  have hpow_ge : (7 / 8 : ℝ) ≤ (1 - nibbleMStar k D_t ε_t δ) ^ (k - 1) := by
    have hm_le_one : nibbleMStar k D_t ε_t δ ≤ 1 :=
      hm_hi.trans (by rw [div_le_one (by positivity)]; linarith only [hkR])
    have h1 : ∀ n : ℕ, 1 - (n : ℝ) * nibbleMStar k D_t ε_t δ ≤
        (1 - nibbleMStar k D_t ε_t δ) ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have hmul := mul_le_mul_of_nonneg_right ih
          (by linarith only [hm_le_one] : 0 ≤ 1 - nibbleMStar k D_t ε_t δ)
        have hsq : 0 ≤ (n : ℝ) * (nibbleMStar k D_t ε_t δ) ^ 2 := by positivity
        nlinarith only [hmul, hsq]
    have hprod_le : ((k - 1 : ℕ) : ℝ) * nibbleMStar k D_t ε_t δ ≤ 1 / 8 := by
      calc ((k - 1 : ℕ) : ℝ) * nibbleMStar k D_t ε_t δ
          ≤ (k : ℝ) * (1 / (8 * (k : ℝ))) :=
              mul_le_mul (by exact_mod_cast Nat.sub_le k 1) hm_hi
                (by linarith only [hm_lo, show (0 : ℝ) < 1 / (64 * (k : ℝ)) by positivity])
                (by positivity)
        _ = 1 / 8 := by field_simp
    linarith only [h1 (k - 1), hprod_le]
  exact ⟨hm_lo, hm_hi, mul_le_mul_of_nonneg_right hpow_ge (by linarith only [hDt_ge])⟩

/-- Single-step bounds for the deterministic nibble schedule whenever `nibbleFloor k L ≤ D_t`
and `0 ≤ ε_t ≤ 1 / (16 * k)`. -/
theorem nibbleSchedule_step_bounds {k : ℕ} {L D_t ε_t : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt : nibbleFloor k L ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ))) :
    1 / (64 * (k : ℝ)) ≤ nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ∧
      nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ≤ 1 / (8 * (k : ℝ)) ∧
      1 / 2 ≤ 1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ∧
      1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ))) ≤ 1 - 1 / (64 * (k : ℝ)) ∧
      (1 / 2 : ℝ) ^ (k - 1) * D_t ≤
        (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t ∧
      (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t ≤
        (1 - 1 / (64 * (k : ℝ))) * D_t ∧
      (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t ≤ D_t ∧
      (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 ≤
        (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t := by
  obtain ⟨hm_lo, hm_hi, h78⟩ := nibbleSchedule_step_seven_eighths hk3 hL hDt hε0 hε1
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  set q : ℝ := 1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))
  have hq_lo : 1 / 2 ≤ q := by
    have := hm_hi.trans (by rw [div_le_iff₀ (by positivity)]; linarith only [hkR] :
      1 / (8 * (k : ℝ)) ≤ 1 / 2)
    linarith only [this]
  have hq_hi : q ≤ 1 - 1 / (64 * (k : ℝ)) := by linarith only [hm_lo]
  have hq_le1 : q ≤ 1 := hq_hi.trans (by linarith only [show 0 ≤ 1 / (64 * (k : ℝ)) by positivity])
  have hDt_nn : 0 ≤ D_t := by
    have : 0 ≤ nibbleFloor k L := by rw [nibbleFloor_def]; positivity
    linarith only [this, hDt]
  have hpow_lo : (1 / 2 : ℝ) ^ (k - 1) * D_t ≤ q ^ (k - 1) * D_t :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hq_lo _) hDt_nn
  have hpow_hi : q ^ (k - 1) * D_t ≤ (1 - 1 / (64 * (k : ℝ))) * D_t :=
    mul_le_mul_of_nonneg_right
      (((pow_le_pow_of_le_one (by linarith only [hq_lo]) hq_le1 (by omega : 1 ≤ k - 1)).trans_eq
        (pow_one q)).trans hq_hi) hDt_nn
  have hpow_le : q ^ (k - 1) * D_t ≤ D_t :=
    hpow_hi.trans (by nlinarith only [hDt_nn, show 0 ≤ 1 / (64 * (k : ℝ)) by positivity])
  have hfloor_next : (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 ≤ q ^ (k - 1) * D_t := by
    have h2 : (2 : ℝ) ^ (2 * k + 26) = (2 : ℝ) ^ (2 * k + 36) / 1024 := by
      rw [show 2 * k + 36 = (2 * k + 26) + 10 by omega, pow_add]; norm_num; ring
    have hDt' : (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2 ≤ D_t := by
      rwa [nibbleFloor_def] at hDt
    calc (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2
        = ((2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2) / 1024 := by rw [h2]; ring
      _ ≤ (7 / 8 : ℝ) * D_t := by
          linarith only [hDt', show 0 ≤ (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * L ^ 2 by positivity]
      _ ≤ q ^ (k - 1) * D_t := h78
  exact ⟨hm_lo, hm_hi, hq_lo, hq_hi, hpow_lo, hpow_hi, hpow_le, hfloor_next⟩

private lemma sqrt_one_sub_le {x : ℝ} (hx1 : x ≤ 1) :
    Real.sqrt (1 - x) ≤ 1 - x / 2 := by
  refine Real.sqrt_le_iff.mpr ⟨by linarith only [hx1], ?_⟩
  linarith only [show 0 ≤ x ^ 2 / 4 by positivity, show (1 - x / 2) ^ 2 = 1 - x + x ^ 2 / 4 by ring]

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

private lemma nibbleSchedule_sqrt_step_le {k : ℕ} {D_t D_next : ℝ} (hk3 : 3 ≤ k)
    (hstep : D_next ≤ (1 - 1 / (64 * (k : ℝ))) * D_t) :
    Real.sqrt D_next ≤ (1 - 1 / (128 * (k : ℝ))) * Real.sqrt D_t := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have h64_le1 : 1 / (64 * (k : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [hkR]
  calc Real.sqrt D_next
      ≤ Real.sqrt ((1 - 1 / (64 * (k : ℝ))) * D_t) := Real.sqrt_le_sqrt hstep
    _ = Real.sqrt (1 - 1 / (64 * (k : ℝ))) * Real.sqrt D_t :=
        Real.sqrt_mul (sub_nonneg.mpr h64_le1) D_t
    _ ≤ (1 - (1 / (64 * (k : ℝ))) / 2) * Real.sqrt D_t :=
        mul_le_mul_of_nonneg_right (sqrt_one_sub_le h64_le1) (Real.sqrt_nonneg _)
    _ = (1 - 1 / (128 * (k : ℝ))) * Real.sqrt D_t := by ring_nf

private lemma one_lt_nibbleFloor {k : ℕ} {L : ℝ} (hk3 : 3 ≤ k) (hL : 100 * (k : ℝ) ^ 2 ≤ L) :
    1 < nibbleFloor k L :=
  lt_of_lt_of_le (by norm_num) (nibbleFloor_ge_42 hk3 hL)

private noncomputable def schedQ (k : ℕ) (D_init L : ℝ) (s : ℕ) : ℝ :=
  1 - nibbleMStar k (nibbleScheduleD k D_init L s)
    (nibbleScheduleEps k D_init L s) (1 / (16 * (k : ℝ)))

private noncomputable def schedF (k : ℕ) (D_init L : ℝ) (s : ℕ) : ℝ :=
  schedQ k D_init L s + L / Real.sqrt (nibbleScheduleD k D_init L s)

private lemma nibbleSchedule_eps_step {k : ℕ} {L D_t D_next ε_t ε_next : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hDt_floor : nibbleFloor k L ≤ D_t)
    (hε0 : 0 ≤ ε_t) (hε1 : ε_t ≤ 1 / (16 * (k : ℝ)))
    (hε_sqrt : ε_t ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / Real.sqrt D_t)
    (hD_next_eq : D_next = (1 - nibbleMStar k D_t ε_t (1 / (16 * (k : ℝ)))) ^ (k - 1) * D_t)
    (hε_next_eq : ε_next = ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
      (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next) :
    0 ≤ ε_next ∧ ε_next ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / Real.sqrt D_next ∧
      ε_next ≤ 1 / (16 * (k : ℝ)) ∧ D_next ≤ D_t ∧
      (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 ≤ D_next := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  obtain ⟨_, _, _, _, _, hD_step, hD_dec, hD_next_floor⟩ :=
    nibbleSchedule_step_bounds hk3 hL hDt_floor hε0 hε1
  obtain ⟨_, _, h78⟩ := nibbleSchedule_step_seven_eighths hk3 hL hDt_floor hε0 hε1
  rw [← hD_next_eq] at hD_step hD_dec hD_next_floor h78
  have hDt_pos : 0 < D_t := by linarith only [one_lt_nibbleFloor hk3 hL, hDt_floor]
  have hD_next_pos : 0 < D_next := by
    have : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 := by positivity
    linarith only [this, hD_next_floor]
  have hsqrt_Dt : (2 : ℝ) ^ (k + 18) * (k : ℝ) ^ 6 * L ≤ Real.sqrt D_t :=
    Real.le_sqrt_of_sq_le (by
      rw [nibbleFloor_def] at hDt_floor
      rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (k + 18) * 2 = 2 * k + 36 by omega])
  have hsqrt_next : (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 6 * L ≤ Real.sqrt D_next :=
    Real.le_sqrt_of_sq_le (by
      rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (k + 13) * 2 = 2 * k + 26 by omega])
  have hnum_le : (2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 + (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t ≤
      33 * (k : ℝ) ^ 2 * L * Real.sqrt D_t := by
    have h26 := mul_le_mul
      (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ (k + 5) ≤ (2 : ℝ) ^ (k + 18))
      (pow_le_pow_right₀ (by linarith only [hkR]) (by omega) : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 6)
      (by positivity) (by positivity)
    have h1 := (h26.trans (le_mul_of_one_le_right (by positivity)
      (by linarith only [hL900]))).trans hsqrt_Dt
    have h2 : Real.sqrt D_t ≤ (k : ℝ) ^ 2 * L * Real.sqrt D_t :=
      le_mul_of_one_le_left (Real.sqrt_nonneg _) (by nlinarith only [hkR, hL900])
    linarith only [h1, h2]
  have hstep_eps : ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
      (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next ≤
      38 * (k : ℝ) ^ 2 * L / Real.sqrt D_t := by
    have hdiv1 := div_le_div₀ (by positivity) hnum_le (by positivity) h78
    have hsq : Real.sqrt D_t * Real.sqrt D_t = D_t := Real.mul_self_sqrt hDt_pos.le
    have hsq_ne : Real.sqrt D_t ≠ 0 := (Real.sqrt_pos.mpr hDt_pos).ne'
    have hdiv2 : (33 * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / ((7 / 8 : ℝ) * D_t) =
        (264 / 7 : ℝ) * (k : ℝ) ^ 2 * L / Real.sqrt D_t := by
      calc (33 * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / ((7 / 8 : ℝ) * D_t)
          = (33 * (k : ℝ) ^ 2 * L * Real.sqrt D_t) /
              ((7 / 8 : ℝ) * (Real.sqrt D_t * Real.sqrt D_t)) := by rw [hsq]
        _ = (264 / 7 : ℝ) * (k : ℝ) ^ 2 * L / Real.sqrt D_t := by field_simp; ring
    exact hdiv1.trans (hdiv2 ▸ div_le_div_of_nonneg_right
      (by nlinarith only [show 0 ≤ (k : ℝ) ^ 2 * L by positivity]) (Real.sqrt_nonneg _))
  have hε_next_sqrt : ε_next ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / Real.sqrt D_next := by
    rw [hε_next_eq]
    have hsum_le : ε_t + ((2 : ℝ) ^ (k + 5) * (k : ℝ) ^ 4 +
        (32 : ℝ) * (k : ℝ) ^ 2 * L * Real.sqrt D_t) / D_next ≤
        ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) * L / Real.sqrt D_t := by
      linarith only [add_le_add hε_sqrt hstep_eps,
        show (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / Real.sqrt D_t +
          38 * (k : ℝ) ^ 2 * L / Real.sqrt D_t =
          ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) * L / Real.sqrt D_t by ring]
    refine hsum_le.trans ?_
    rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hDt_pos) (Real.sqrt_pos.mpr hD_next_pos)]
    have hpoly : ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) *
        (1 - 1 / (128 * (k : ℝ))) ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 := by
      rw [show ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) *
        (1 - 1 / (128 * (k : ℝ))) = (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 - 26 * (k : ℝ) ^ 2 -
        38 * (k : ℝ) / 128 by field_simp; ring]
      nlinarith only [hkR]
    calc ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) * L * Real.sqrt D_next
        ≤ ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) * L *
            ((1 - 1 / (128 * (k : ℝ))) * Real.sqrt D_t) :=
            mul_le_mul_of_nonneg_left (nibbleSchedule_sqrt_step_le hk3 hD_step) (by positivity)
      _ = ((2 : ℝ) ^ 13 * (k : ℝ) ^ 3 + 38 * (k : ℝ) ^ 2) *
            (1 - 1 / (128 * (k : ℝ))) * L * Real.sqrt D_t := by ring
      _ ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L * Real.sqrt D_t :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpoly (by linarith only [hL900])) (Real.sqrt_nonneg _)
  have hε_next_16k : ε_next ≤ 1 / (16 * (k : ℝ)) := by
    have h1 := div_le_div_of_nonneg_left
      (by positivity : 0 ≤ (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L) (by positivity) hsqrt_next
    have h2 : (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / ((2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 6 * L) =
        1 / ((2 : ℝ) ^ k * (k : ℝ) ^ 3) := by rw [pow_add]; field_simp
    have h3 : 16 * (k : ℝ) ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 3 := by
      have h2k : (8 : ℝ) ≤ (2 : ℝ) ^ k :=
        (by norm_num : (8 : ℝ) = 2 ^ 3).symm ▸ pow_le_pow_right₀ (by norm_num) hk3
      calc 16 * (k : ℝ) = 8 * (2 * (k : ℝ)) := by ring
        _ ≤ 8 * ((k : ℝ) ^ 2 * (k : ℝ)) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (by nlinarith only [hkR] : (2 : ℝ) ≤ (k : ℝ) ^ 2)
              (by positivity)) (by norm_num)
        _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ 3 := by
            rw [show 8 * ((k : ℝ) ^ 2 * (k : ℝ)) = 8 * (k : ℝ) ^ 3 by ring]
            exact mul_le_mul_of_nonneg_right h2k (by positivity)
    exact hε_next_sqrt.trans (h1.trans (h2 ▸ one_div_le_one_div_of_le (by positivity) h3))
  exact ⟨by rw [hε_next_eq]; positivity, hε_next_sqrt, hε_next_16k, hD_dec, hD_next_floor⟩

private lemma nibbleSchedule_eps_and_D_bounds {k : ℕ} {D_init L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init : nibbleFloor k L ≤ D_init)
    {T : ℕ} (hfloor : ∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) :
    ∀ t ≤ T,
      0 ≤ nibbleScheduleEps k D_init L t ∧
        nibbleScheduleEps k D_init L t ≤
          (2 : ℝ) ^ 13 * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L t) ∧
        nibbleScheduleEps k D_init L t ≤ 1 / (16 * (k : ℝ)) ∧
        nibbleScheduleD k D_init L t ≤ D_init ∧
        (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 ≤ nibbleScheduleD k D_init L t := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  intro t
  induction t with
  | zero =>
    intro _
    have hD_floor : (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 ≤ D_init := by
      rw [nibbleFloor_def] at hD_init
      have h2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * k + 26 ≤ 2 * k + 36)
      nlinarith only [hD_init, mul_le_mul_of_nonneg_right h2
        (by positivity : 0 ≤ (k : ℝ) ^ 12 * L ^ 2)]
    refine ⟨le_rfl, ?_, by positivity, le_rfl, by simpa using hD_floor⟩
    rw [nibbleScheduleEps_zero, nibbleScheduleD_zero]; positivity
  | succ t ih =>
    intro ht
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hε0, hε_sqrt, hε1, hD_le, _⟩ := ih (Nat.le_of_lt ht_lt)
    obtain ⟨h0, hsq, h16, hdec, hfl⟩ := nibbleSchedule_eps_step hk3 hL (hfloor t ht_lt)
      hε0 hε1 hε_sqrt (nibbleScheduleD_succ k D_init L t) (nibbleScheduleEps_succ k D_init L t)
    exact ⟨h0, hsq, h16, hdec.trans hD_le, hfl⟩

private lemma nibbleSchedule_prod_q_eq {k : ℕ} {D_init L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init : nibbleFloor k L ≤ D_init)
    {T : ℕ} (hfloor : ∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) :
    ∀ t ≤ T, ∏ s ∈ Finset.range t, schedQ k D_init L s =
      (nibbleScheduleD k D_init L t / D_init) ^ (((k : ℝ) - 1)⁻¹) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hD_init_pos : 0 < D_init := by linarith only [one_lt_nibbleFloor hk3 hL, hD_init]
  have hpow_eq : ∀ t ≤ T,
      (∏ s ∈ Finset.range t, schedQ k D_init L s) ^ (k - 1) =
        nibbleScheduleD k D_init L t / D_init := fun t ↦ by
    induction t with
    | zero => intro _; simp [div_self hD_init_pos.ne']
    | succ t ih =>
      intro ht
      rw [Finset.prod_range_succ, mul_pow, ih (Nat.le_of_lt (Nat.lt_of_succ_le ht)),
        nibbleScheduleD_succ]
      change _ = (schedQ k D_init L t) ^ (k - 1) * nibbleScheduleD k D_init L t / D_init
      ring
  intro t ht
  have hprod_nn : 0 ≤ ∏ s ∈ Finset.range t, schedQ k D_init L s :=
    Finset.prod_nonneg fun s hs ↦ by
      have hs_lt : s < T := (Finset.mem_range.mp hs).trans_le ht
      obtain ⟨hε0, _, hε1, _, _⟩ :=
        nibbleSchedule_eps_and_D_bounds hk3 hL hD_init hfloor s (Nat.le_of_lt hs_lt)
      exact (by norm_num : (0 : ℝ) ≤ 1 / 2).trans
        (nibbleSchedule_step_bounds hk3 hL (hfloor s hs_lt) hε0 hε1).2.2.1
  have hk1_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
  calc ∏ s ∈ Finset.range t, schedQ k D_init L s
      = ((∏ s ∈ Finset.range t, schedQ k D_init L s) ^ ((k : ℝ) - 1)) ^ (((k : ℝ) - 1)⁻¹) := by
          rw [← Real.rpow_mul hprod_nn, mul_inv_cancel₀ (by linarith only [hkR]), Real.rpow_one]
    _ = ((∏ s ∈ Finset.range t, schedQ k D_init L s) ^ (k - 1)) ^ (((k : ℝ) - 1)⁻¹) := by
          rw [← hk1_cast, Real.rpow_natCast]
    _ = (nibbleScheduleD k D_init L t / D_init) ^ (((k : ℝ) - 1)⁻¹) := by rw [hpow_eq t ht]

private lemma nibbleSchedule_sqrt_inv_sum_le {k : ℕ} {D_init L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init : nibbleFloor k L ≤ D_init)
    {T : ℕ} (hfloor : ∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) :
    ∀ t ≤ T,
      ∑ s ∈ Finset.range t, 2 * L / Real.sqrt (nibbleScheduleD k D_init L s) ≤
        256 * (k : ℝ) * L / Real.sqrt (nibbleScheduleD k D_init L t) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  intro t
  induction t with
  | zero => intro _; simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ t ih =>
    intro ht
    have ht_lt : t < T := Nat.lt_of_succ_le ht
    obtain ⟨hε0, _, hε1, _, hD_lo⟩ :=
      nibbleSchedule_eps_and_D_bounds hk3 hL hD_init hfloor t (Nat.le_of_lt ht_lt)
    obtain ⟨_, _, _, _, _, hD_step, _, hD_next_lo⟩ :=
      nibbleSchedule_step_bounds hk3 hL (hfloor t ht_lt) hε0 hε1
    rw [← nibbleScheduleD_succ] at hD_step hD_next_lo
    have hfl_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 := by positivity
    have hDt_pos : 0 < nibbleScheduleD k D_init L t := by linarith only [hfl_pos, hD_lo]
    have hDnext_pos : 0 < nibbleScheduleD k D_init L (t + 1) := by
      linarith only [hfl_pos, hD_next_lo]
    rw [Finset.sum_range_succ]
    calc (∑ s ∈ Finset.range t, 2 * L / Real.sqrt (nibbleScheduleD k D_init L s)) +
          2 * L / Real.sqrt (nibbleScheduleD k D_init L t)
        ≤ 256 * (k : ℝ) * L / Real.sqrt (nibbleScheduleD k D_init L t) +
            2 * L / Real.sqrt (nibbleScheduleD k D_init L t) :=
          add_le_add (ih (Nat.le_of_lt ht_lt)) le_rfl
      _ = (256 * (k : ℝ) + 2) * L / Real.sqrt (nibbleScheduleD k D_init L t) := by ring
      _ ≤ 256 * (k : ℝ) * L / Real.sqrt (nibbleScheduleD k D_init L (t + 1)) := by
          rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hDt_pos) (Real.sqrt_pos.mpr hDnext_pos)]
          have hpoly : (256 * (k : ℝ) + 2) * (1 - 1 / (128 * (k : ℝ))) ≤ 256 * (k : ℝ) := by
            rw [show (256 * (k : ℝ) + 2) * (1 - 1 / (128 * (k : ℝ))) =
              256 * (k : ℝ) - 1 / (64 * (k : ℝ)) by field_simp; ring]
            linarith only [show 0 ≤ 1 / (64 * (k : ℝ)) by positivity]
          calc (256 * (k : ℝ) + 2) * L * Real.sqrt (nibbleScheduleD k D_init L (t + 1))
              ≤ (256 * (k : ℝ) + 2) * L * ((1 - 1 / (128 * (k : ℝ))) *
                  Real.sqrt (nibbleScheduleD k D_init L t)) :=
                  mul_le_mul_of_nonneg_left (nibbleSchedule_sqrt_step_le hk3 hD_step)
                    (by positivity)
            _ = (256 * (k : ℝ) + 2) * (1 - 1 / (128 * (k : ℝ))) * L *
                  Real.sqrt (nibbleScheduleD k D_init L t) := by ring
            _ ≤ 256 * (k : ℝ) * L * Real.sqrt (nibbleScheduleD k D_init L t) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hpoly (by linarith only [hL900]))
                  (Real.sqrt_nonneg _)

/-- Inductive invariants along any prefix `t ≤ T` where `nibbleScheduleD` remains at least
`nibbleFloor k L` before `T`. -/
theorem nibbleSchedule_bounds {k : ℕ} {D_init L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init : nibbleFloor k L ≤ D_init)
    {T : ℕ} (hfloor : ∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s)
    {t : ℕ} (ht : t ≤ T) :
    0 ≤ nibbleScheduleEps k D_init L t ∧
      nibbleScheduleEps k D_init L t ≤
        (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L t) ∧
      nibbleScheduleEps k D_init L t ≤ 1 / (16 * (k : ℝ)) ∧
      nibbleScheduleD k D_init L t ≤ D_init ∧
      1 ≤ nibbleScheduleD k D_init L t ∧
      ∏ s ∈ Finset.range t,
        (1 - nibbleMStar k (nibbleScheduleD k D_init L s)
          (nibbleScheduleEps k D_init L s) (1 / (16 * (k : ℝ))) +
          L / Real.sqrt (nibbleScheduleD k D_init L s)) ≤
        3 * (nibbleScheduleD k D_init L t / D_init) ^ (((k : ℝ) - 1)⁻¹) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  obtain ⟨hε0, hε_tight, hε1, hD_le, hD_floor26⟩ :=
    nibbleSchedule_eps_and_D_bounds hk3 hL hD_init hfloor t ht
  have hε_sqrt : nibbleScheduleEps k D_init L t ≤
      (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L t) :=
    hε_tight.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega) :
        (2 : ℝ) ^ 13 ≤ (2 : ℝ) ^ (k + 13)) (by positivity))
      (by linarith only [hL900])) (Real.sqrt_nonneg _))
  have hD_ge1 : 1 ≤ nibbleScheduleD k D_init L t :=
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
      (one_le_pow₀ (by linarith only [hkR]))) (by nlinarith only [hL900])).trans hD_floor26
  have hprod_le : ∏ s ∈ Finset.range t, schedF k D_init L s ≤
      3 * (nibbleScheduleD k D_init L t / D_init) ^ (((k : ℝ) - 1)⁻¹) := by
    let w : ℕ → ℝ := fun s ↦ 2 * L / Real.sqrt (nibbleScheduleD k D_init L s)
    have hfac : ∀ s ∈ Finset.range t,
        0 ≤ schedF k D_init L s ∧ schedF k D_init L s ≤ schedQ k D_init L s * Real.exp (w s) := by
      intro s hs
      have hs_lt : s < T := (Finset.mem_range.mp hs).trans_le ht
      obtain ⟨hε0s, _, hε1s, _, hDs_lo⟩ :=
        nibbleSchedule_eps_and_D_bounds hk3 hL hD_init hfloor s (Nat.le_of_lt hs_lt)
      have hqs_half : 1 / 2 ≤ schedQ k D_init L s :=
        (nibbleSchedule_step_bounds hk3 hL (hfloor s hs_lt) hε0s hε1s).2.2.1
      have hqs_pos : 0 < schedQ k D_init L s := by linarith only [hqs_half]
      have hfl_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * k + 26) * (k : ℝ) ^ 12 * L ^ 2 := by positivity
      have hsqrt_pos : 0 < Real.sqrt (nibbleScheduleD k D_init L s) :=
        Real.sqrt_pos.mpr (by linarith only [hfl_pos, hDs_lo])
      have hdiv_le : L / (schedQ k D_init L s * Real.sqrt (nibbleScheduleD k D_init L s)) ≤
        w s := by
        rw [div_le_div_iff₀ (mul_pos hqs_pos hsqrt_pos) hsqrt_pos]
        nlinarith only [mul_le_mul_of_nonneg_right hqs_half hsqrt_pos.le, hL900]
      have hrew : schedF k D_init L s = schedQ k D_init L s *
          (1 + L / (schedQ k D_init L s * Real.sqrt (nibbleScheduleD k D_init L s))) := by
        change schedQ k D_init L s + L / Real.sqrt (nibbleScheduleD k D_init L s) = _
        have hqs_ne : schedQ k D_init L s ≠ 0 := hqs_pos.ne'; field_simp
      exact ⟨by change 0 ≤ schedQ k D_init L s + _; positivity,
        hrew ▸ mul_le_mul_of_nonneg_left ((add_le_add_right hdiv_le 1).trans
          (by linarith only [Real.add_one_le_exp (w s)])) hqs_pos.le⟩
    have hsum_le1 : ∑ s ∈ Finset.range t, w s ≤ 1 := by
      refine (nibbleSchedule_sqrt_inv_sum_le hk3 hL hD_init hfloor t ht).trans ?_
      have hsqrt_t : (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 6 * L ≤
          Real.sqrt (nibbleScheduleD k D_init L t) := by
        refine Real.le_sqrt_of_sq_le ?_
        rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul, show (k + 13) * 2 = 2 * k + 26 by omega]
      have hmul := mul_le_mul
        (pow_le_pow_right₀ (by norm_num) (by omega) : (2 : ℝ) ^ 16 ≤ (2 : ℝ) ^ (k + 13))
        (le_self_pow₀ (by linarith only [hkR] : (1 : ℝ) ≤ k) (by omega) : (k : ℝ) ≤ (k : ℝ) ^ 6)
        (by linarith only [hkR]) (by positivity)
      have h256 : 256 * (k : ℝ) * L ≤ (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 6 * L :=
        mul_le_mul_of_nonneg_right (by linarith only [hmul, show (2 : ℝ) ^ 16 = 65536 by norm_num,
          hkR] : 256 * (k : ℝ) ≤ (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 6) (by linarith only [hL900])
      rw [div_le_one (Real.sqrt_pos.mpr (by linarith only [hD_ge1]))]
      exact h256.trans hsqrt_t
    have hq_eq := nibbleSchedule_prod_q_eq hk3 hL hD_init hfloor t ht
    have hq_nn : 0 ≤ ∏ s ∈ Finset.range t, schedQ k D_init L s :=
      hq_eq ▸ Real.rpow_nonneg (div_nonneg (by linarith only [hD_ge1])
        (by linarith only [one_lt_nibbleFloor hk3 hL, hD_init])) _
    calc ∏ s ∈ Finset.range t, schedF k D_init L s
        ≤ ∏ s ∈ Finset.range t, (schedQ k D_init L s * Real.exp (w s)) :=
            real_prod_le_prod (Finset.range t) (fun s hs ↦ (hfac s hs).1)
              (fun s hs ↦ (hfac s hs).2)
      _ = (∏ s ∈ Finset.range t, schedQ k D_init L s) * Real.exp (∑ s ∈ Finset.range t, w s) := by
            rw [Finset.prod_mul_distrib, Real.exp_sum]
      _ ≤ (∏ s ∈ Finset.range t, schedQ k D_init L s) * 3 := mul_le_mul_of_nonneg_left
            ((Real.exp_le_exp.mpr hsum_le1).trans Real.exp_one_lt_three.le) hq_nn
      _ = 3 * (nibbleScheduleD k D_init L t / D_init) ^ (((k : ℝ) - 1)⁻¹) := by
            rw [hq_eq, mul_comm]
  exact ⟨hε0, hε_sqrt, hε1, hD_le, hD_ge1, hprod_le⟩

/-- Under `100 * k ^ 2 ≤ L` and `nibbleFloor k L ≤ D_init ≤ exp L`, the deterministic nibble
schedule crosses below `nibbleFloor k L` at some round `T ≤ 65 * k * L`. -/
theorem nibbleSchedule_exists_stop {k : ℕ} {D_init L : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init_lo : nibbleFloor k L ≤ D_init)
    (hD_init_hi : D_init ≤ Real.exp L) :
    ∃ T : ℕ, (T : ℝ) ≤ 65 * (k : ℝ) * L ∧
      (∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) ∧
      nibbleScheduleD k D_init L T < nibbleFloor k L := by
  classical
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  have hfloor_gt1 : 1 < nibbleFloor k L := one_lt_nibbleFloor hk3 hL
  have h64_le1 : 1 / (64 * (k : ℝ)) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith only [hkR]
  have hsub_nn : 0 ≤ 1 - 1 / (64 * (k : ℝ)) := sub_nonneg.mpr h64_le1
  let t_max : ℕ := Nat.ceil (64 * (k : ℝ) * L) + 1
  have hdec : ∀ t ≤ t_max,
      (∀ s < t, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) →
      nibbleScheduleD k D_init L t ≤ (1 - 1 / (64 * (k : ℝ))) ^ t * D_init := fun t ↦ by
    induction t with
    | zero => intro _ _; simp
    | succ t ih =>
      intro ht hpre
      have hih := ih (Nat.le_of_lt (Nat.lt_of_succ_le ht)) fun s hs ↦ hpre s (Nat.lt_succ_of_lt hs)
      obtain ⟨hε0, _, hε1, _, _⟩ := nibbleSchedule_eps_and_D_bounds hk3 hL hD_init_lo
        (fun s hs ↦ hpre s (Nat.lt_trans hs (Nat.lt_succ_self t))) t le_rfl
      have hstep :=
        (nibbleSchedule_step_bounds hk3 hL (hpre t (Nat.lt_succ_self t)) hε0 hε1).2.2.2.2.2.1
      rw [← nibbleScheduleD_succ] at hstep
      calc nibbleScheduleD k D_init L (t + 1)
          ≤ (1 - 1 / (64 * (k : ℝ))) * nibbleScheduleD k D_init L t := hstep
        _ ≤ (1 - 1 / (64 * (k : ℝ))) * ((1 - 1 / (64 * (k : ℝ))) ^ t * D_init) :=
            mul_le_mul_of_nonneg_left hih hsub_nn
        _ = (1 - 1 / (64 * (k : ℝ))) ^ (t + 1) * D_init := by rw [pow_succ]; ring
  have hcast : (t_max : ℝ) = (Nat.ceil (64 * (k : ℝ) * L) : ℝ) + 1 := by
    dsimp only [t_max]; rw [Nat.cast_add, Nat.cast_one]
  have ht_max_ge : 64 * (k : ℝ) * L ≤ (t_max : ℝ) := by
    linarith only [hcast, Nat.le_ceil (64 * (k : ℝ) * L)]
  have ht_max_le : (t_max : ℝ) ≤ 65 * (k : ℝ) * L := by
    linarith only [hcast, Nat.ceil_lt_add_one (by positivity : 0 ≤ 64 * (k : ℝ) * L),
      (by nlinarith only [hkR, hL900] : 2 ≤ (k : ℝ) * L)]
  have hex_le : ∃ t ≤ t_max, nibbleScheduleD k D_init L t < nibbleFloor k L := by
    by_cases hpre : ∀ s < t_max, nibbleFloor k L ≤ nibbleScheduleD k D_init L s
    · refine ⟨t_max, le_rfl, lt_of_le_of_lt ?_ hfloor_gt1⟩
      have hpow_exp : (1 - 1 / (64 * (k : ℝ))) ^ t_max ≤
          Real.exp (- (t_max : ℝ) / (64 * (k : ℝ))) := by
        have h1 : 1 - 1 / (64 * (k : ℝ)) ≤ Real.exp (- (1 / (64 * (k : ℝ)))) := by
          linarith only [Real.add_one_le_exp (- (1 / (64 * (k : ℝ))))]
        have h2 := pow_le_pow_left₀ hsub_nn h1 t_max
        rw [← Real.exp_nat_mul] at h2; exact h2.trans_eq (by congr 1; ring)
      have harg_le : - (t_max : ℝ) / (64 * (k : ℝ)) ≤ - L := by
        rw [div_le_iff₀ (by positivity)]; linarith only [ht_max_ge]
      calc nibbleScheduleD k D_init L t_max
          ≤ (1 - 1 / (64 * (k : ℝ))) ^ t_max * D_init := hdec t_max le_rfl hpre
        _ ≤ Real.exp (- L) * Real.exp L :=
            mul_le_mul (hpow_exp.trans (Real.exp_le_exp.mpr harg_le)) hD_init_hi
              (by linarith only [hfloor_gt1, hD_init_lo]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    · push Not at hpre
      obtain ⟨s, hs_lt, hs_stop⟩ := hpre
      exact ⟨s, Nat.le_of_lt hs_lt, hs_stop⟩
  have hex : ∃ t : ℕ, nibbleScheduleD k D_init L t < nibbleFloor k L :=
    let ⟨t, _, ht⟩ := hex_le; ⟨t, ht⟩
  obtain ⟨t₀, ht₀_le, ht₀_stop⟩ := hex_le
  have hT_le_tmax : Nat.find hex ≤ t_max := (Nat.find_min' hex ht₀_stop).trans ht₀_le
  exact ⟨Nat.find hex, (by exact_mod_cast hT_le_tmax : ((Nat.find hex : ℕ) : ℝ) ≤
    (t_max : ℝ)).trans ht_max_le, fun s hs ↦ not_lt.mp (Nat.find_min hex hs), Nat.find_spec hex⟩

end DeterministicSchedule

end Combinatorics.LinearNibble

namespace TauCeti.UniformHypergraph

section IteratedLifting

private lemma nibble_lift_step_rem.{u} {k : ℕ} {V : Type u} [DecidableEq V]
    {H₀ : UniformHypergraph k V} (hk1 : 1 ≤ k) (hlin₀ : H₀.IsLinear)
    {D_s ε_s f : ℕ → ℝ} {L : ℝ} {T : ℕ}
    (hsched_nonneg : ∀ r < T, 0 ≤ f r ∧ 0 ≤ ε_s r + 1 / D_s r)
    (hstep : ∀ t < T, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : UniformHypergraph k W), G.IsLinear →
      (∀ v : W, |(G.degree v : ℝ) - D_s t| ≤ ε_s t * D_s t) →
      ∃ (M : Finset (Finset W)) (V' W_thin : Finset W),
        M ⊆ G.edges ∧ (M : Set (Finset W)).PairwiseDisjoint id ∧
          Disjoint V' (M.biUnion id) ∧
          (Fintype.card W : ℝ) - (k : ℝ) * (#M : ℝ) = (#V' : ℝ) + (#W_thin : ℝ) ∧
          (#V' : ℝ) ≤ f t * (Fintype.card W : ℝ) ∧
          (#W_thin : ℝ) ≤ 64 * (ε_s t + 1 / D_s t) * (Fintype.card W : ℝ) + 8 * L ∧
          ∀ v ∈ V', |((G.induce V').degree v : ℝ) - D_s (t + 1)| ≤ ε_s (t + 1) * D_s (t + 1)) :
    ∀ (rem t : ℕ) (S : Finset V) (M₀ : Finset (Finset V)),
      t + rem ≤ T → M₀ ⊆ H₀.edges → (M₀ : Set (Finset V)).PairwiseDisjoint id →
      Disjoint S (M₀.biUnion id) →
      (∀ v : ↥S, |((H₀.restrictFinset S).degree v : ℝ) - D_s t| ≤ ε_s t * D_s t) →
      ∃ M ⊆ H₀.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
        (#S : ℝ) - (k : ℝ) * ((#M : ℝ) - (#M₀ : ℝ)) ≤
          (∏ s ∈ Finset.Ico t (t + rem), f s) * (#S : ℝ) +
            ∑ s ∈ Finset.Ico t (t + rem),
              (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.Ico t s, f r) * (#S : ℝ) + 8 * L) := by
  classical
  intro rem
  induction rem with
  | zero =>
    intro t S M₀ _ hM₀_sub hM₀_disj _ _
    exact ⟨M₀, hM₀_sub, hM₀_disj, by simp⟩
  | succ rem ih =>
    intro t S M₀ ht_rem hM₀_sub hM₀_disj hS_disj hS_deg
    have ht_lt : t < T := by omega
    obtain ⟨M_step, V', W_thin, hMs_sub, hMs_disj, hV'_disj, hbal, hV'_le, hW_le, hdeg_next⟩ :=
      hstep t ht_lt (H₀.restrictFinset S) (restrictFinset_isLinear hlin₀ S) hS_deg
    let S' : Finset V := V'.image Subtype.val
    let M₁ : Finset (Finset V) := M₀ ∪ liftMatching M_step
    obtain ⟨hM₁_sub, hM₁_disj, _, hM₁_card⟩ :=
      liftMatchingRestrict hk1 hM₀_sub hM₀_disj hS_disj hMs_sub hMs_disj
    rw [← Finset.coe_union] at hM₁_disj
    have hS'_disj : Disjoint S' (M₁.biUnion id) := Finset.disjoint_left.mpr fun x hxS' hxM₁ ↦ by
      rcases Finset.mem_biUnion.mp hxM₁ with ⟨e, heM₁, hxe⟩
      rcases Finset.mem_union.mp heM₁ with heM₀ | heLift
      · exact Finset.disjoint_left.mp hS_disj (image_val_subset V' hxS')
          (Finset.mem_biUnion.mpr ⟨e, heM₀, hxe⟩)
      · rcases mem_liftMatching_iff.mp heLift with ⟨e', he', rfl⟩
        rcases Finset.mem_image.mp hxS' with ⟨v, hvV', hvx⟩
        rcases Finset.mem_image.mp hxe with ⟨w, hw, hwx⟩
        exact Finset.disjoint_left.mp hV'_disj hvV'
          (Finset.mem_biUnion.mpr ⟨e', he', (Subtype.ext (hvx.trans hwx.symm)) ▸ hw⟩)
    have hS'_deg : ∀ u : ↥S',
        |((H₀.restrictFinset S').degree u : ℝ) - D_s (t + 1)| ≤ ε_s (t + 1) * D_s (t + 1) :=
      fun u ↦ by
        rcases Finset.mem_image.mp u.2 with ⟨v, hvV', hvu⟩
        rw [degree_restrictFinset_image_eq H₀ V' hvu]
        exact hdeg_next v hvV'
    obtain ⟨M, hM_sub, hM_disj, hM_bound⟩ :=
      ih (t + 1) S' M₁ (by omega) hM₁_sub hM₁_disj hS'_disj hS'_deg
    refine ⟨M, hM_sub, hM_disj, ?_⟩
    have hS'_card : (#S' : ℝ) = (#V' : ℝ) := by
      exact_mod_cast Finset.card_image_of_injective V' Subtype.val_injective
    have hS_coe_card : (Fintype.card ↥S : ℝ) = (#S : ℝ) := by exact_mod_cast Fintype.card_coe S
    have hM₁_cardR : (#M₁ : ℝ) = (#M₀ : ℝ) + (#M_step : ℝ) := by exact_mod_cast hM₁_card
    rw [hS_coe_card] at hbal hV'_le hW_le
    have hsplit_lhs : (#S : ℝ) - (k : ℝ) * ((#M : ℝ) - (#M₀ : ℝ)) =
        (#W_thin : ℝ) + ((#S' : ℝ) - (k : ℝ) * ((#M : ℝ) - (#M₁ : ℝ))) := by
      rw [hS'_card, hM₁_cardR]; linarith only [hbal]
    have hstep_prod : ∀ b, t + 1 ≤ b → b ≤ T →
        (∏ r ∈ Finset.Ico (t + 1) b, f r) * (#S' : ℝ) ≤
          (∏ r ∈ Finset.Ico t b, f r) * (#S : ℝ) := fun b _ hbT ↦ by
      have hIco : Finset.Ico t b = insert t (Finset.Ico (t + 1) b) := by
        ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
      have hnn : 0 ≤ ∏ r ∈ Finset.Ico (t + 1) b, f r :=
        Finset.prod_nonneg fun r hr ↦ (hsched_nonneg r ((Finset.mem_Ico.mp hr).2.trans_le hbT)).1
      rw [hIco, Finset.prod_insert (by simp : t ∉ Finset.Ico (t + 1) b), hS'_card]
      calc (∏ r ∈ Finset.Ico (t + 1) b, f r) * (#V' : ℝ)
          ≤ (∏ r ∈ Finset.Ico (t + 1) b, f r) * (f t * (#S : ℝ)) :=
            mul_le_mul_of_nonneg_left hV'_le hnn
        _ = (f t * ∏ r ∈ Finset.Ico (t + 1) b, f r) * (#S : ℝ) := by ring
    have hprod_step := hstep_prod (t + (rem + 1)) (by omega) ht_rem
    have hsum_step : ∑ s ∈ Finset.Ico (t + 1) (t + (rem + 1)),
          (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.Ico (t + 1) s, f r) * (#S' : ℝ) + 8 * L) ≤
        ∑ s ∈ Finset.Ico (t + 1) (t + (rem + 1)),
          (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.Ico t s, f r) * (#S : ℝ) + 8 * L) :=
      Finset.sum_le_sum fun s hs ↦ by
        have hs_mem := Finset.mem_Ico.mp hs
        have hcoeff_nn : 0 ≤ 64 * (ε_s s + 1 / D_s s) := by
          have := (hsched_nonneg s (by omega)).2; positivity
        linarith only [mul_le_mul_of_nonneg_left (hstep_prod s hs_mem.1 (by omega)) hcoeff_nn]
    have hIco_top : Finset.Ico t (t + (rem + 1)) =
        insert t (Finset.Ico (t + 1) (t + (rem + 1))) := by
      ext x; simp only [Finset.mem_insert, Finset.mem_Ico]; omega
    have hsum_top : ∑ s ∈ Finset.Ico t (t + (rem + 1)),
          (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.Ico t s, f r) * (#S : ℝ) + 8 * L) =
        (64 * (ε_s t + 1 / D_s t) * (#S : ℝ) + 8 * L) +
          ∑ s ∈ Finset.Ico (t + 1) (t + (rem + 1)),
            (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.Ico t s, f r) * (#S : ℝ) + 8 * L) := by
      rw [hIco_top, Finset.sum_insert (by simp : t ∉ Finset.Ico (t + 1) (t + (rem + 1)))]
      simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
    rw [show t + 1 + rem = t + (rem + 1) by omega] at hM_bound
    rw [hsplit_lhs, hsum_top]
    linarith only [hM_bound, hW_le, hprod_step, hsum_step]

private lemma nibble_waste_const_le {k : ℕ} (hk3 : 3 ≤ k) :
    3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 +
        3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4 + 520 * (k : ℝ) ≤
      (2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have h12 : (k : ℝ) ^ 12 ≤ (k : ℝ) ^ 14 := pow_le_pow_right₀ hk1 (by omega)
  have h4 : (k : ℝ) ^ 4 ≤ (k : ℝ) ^ 14 := pow_le_pow_right₀ hk1 (by omega)
  have h1' : (k : ℝ) ≤ (k : ℝ) ^ 14 := le_self_pow₀ hk1 (by omega)
  have h2a := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 2 * k + 38 ≤ 2 * k + 54)
  have h2b := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : k + 28 ≤ 2 * k + 54)
  have h2c := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 10 ≤ 2 * k + 54)
  have h2a_eq : (2 : ℝ) ^ (2 * k + 38) = 4 * (2 : ℝ) ^ (2 * k + 36) := by
    rw [show 2 * k + 38 = (2 * k + 36) + 2 by omega, pow_add]; ring
  have h2b_eq : (2 : ℝ) ^ (k + 28) = (2 : ℝ) ^ 14 * (2 : ℝ) ^ (k + 14) := by
    rw [show k + 28 = (k + 14) + 14 by omega, pow_add]; ring
  have hc1 : 3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 ≤ (2 : ℝ) ^ (2 * k + 54) * (k : ℝ) ^ 14 :=
    mul_le_mul (by linarith only [h2a, h2a_eq, show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 36) by positivity])
      h12 (by positivity) (by positivity)
  have hc2 : 3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4 ≤
      (2 : ℝ) ^ (2 * k + 54) * (k : ℝ) ^ 14 :=
    mul_le_mul (by nlinarith only [h2b, h2b_eq, show (3 * 64 * 65 : ℝ) ≤ (2 : ℝ) ^ 14 by norm_num,
      show (0 : ℝ) ≤ (2 : ℝ) ^ (k + 14) by positivity]) h4 (by positivity) (by positivity)
  have hc3 : 520 * (k : ℝ) ≤ (2 : ℝ) ^ (2 * k + 54) * (k : ℝ) ^ 14 :=
    mul_le_mul (by linarith only [h2c, show (520 : ℝ) ≤ (2 : ℝ) ^ 10 by norm_num])
      h1' (by positivity) (by positivity)
  have h56 : 4 * ((2 : ℝ) ^ (2 * k + 54) * (k : ℝ) ^ 14) = (2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14 :=
    by rw [show 2 * k + 56 = (2 * k + 54) + 2 by omega, pow_add]; ring
  linarith only [hc1, hc2, hc3, h56,
    show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * k + 54) * (k : ℝ) ^ 14 by positivity]

private lemma nibble_waste_term2_each {k : ℕ} {D_init L N : ℝ} (hk3 : 3 ≤ k)
    (hL : 100 * (k : ℝ) ^ 2 ≤ L) (hD_init : nibbleFloor k L ≤ D_init)
    (hN_nn : 0 ≤ N) {T : ℕ}
    (hT_floor : ∀ s < T, nibbleFloor k L ≤ nibbleScheduleD k D_init L s) {s : ℕ} (hs : s < T) :
    64 * (nibbleScheduleEps k D_init L s + 1 / nibbleScheduleD k D_init L s) *
        (∏ r ∈ Finset.range s, schedF k D_init L r) * N ≤
      192 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L * N * D_init ^ (-(((k : ℝ) - 1)⁻¹)) := by
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  have hL900 : (900 : ℝ) ≤ L := by nlinarith only [hkR, hL]
  have hD_pos : 0 < D_init := by linarith only [one_lt_nibbleFloor hk3 hL, hD_init]
  have hα_half : ((k : ℝ) - 1)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hkR]) (by norm_num)]; linarith only [hkR]
  obtain ⟨_, hε_sqrt, _, _, hDs_ge1, hprod_s⟩ :=
    nibbleSchedule_bounds hk3 hL hD_init hT_floor hs.le
  have hDs_pos : 0 < nibbleScheduleD k D_init L s := by linarith only [hDs_ge1]
  have hsqrt_pos : 0 < Real.sqrt (nibbleScheduleD k D_init L s) := Real.sqrt_pos.mpr hDs_pos
  have hinv_Ds : 1 / nibbleScheduleD k D_init L s ≤
      (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s) := by
    have hsqrt_le : Real.sqrt (nibbleScheduleD k D_init L s) ≤ nibbleScheduleD k D_init L s := by
      calc Real.sqrt (nibbleScheduleD k D_init L s)
          = Real.sqrt (nibbleScheduleD k D_init L s) * 1 := (mul_one _).symm
        _ ≤ Real.sqrt (nibbleScheduleD k D_init L s) * Real.sqrt (nibbleScheduleD k D_init L s) :=
            mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr hDs_ge1) hsqrt_pos.le
        _ = nibbleScheduleD k D_init L s := Real.mul_self_sqrt hDs_pos.le
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
        (one_le_pow₀ (by linarith only [hkR]))) (by linarith only [hL900])
    exact (one_div_le_one_div_of_le hsqrt_pos hsqrt_le).trans
      (div_le_div_of_nonneg_right h1_le hsqrt_pos.le)
  have hsum_eps : nibbleScheduleEps k D_init L s + 1 / nibbleScheduleD k D_init L s ≤
      (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s) := by
    have h2pow : (2 : ℝ) ^ (k + 14) = 2 * (2 : ℝ) ^ (k + 13) := by
      rw [show k + 14 = (k + 13) + 1 by omega, pow_succ']
    linarith only [add_le_add hε_sqrt hinv_Ds,
      show (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s) +
        (2 : ℝ) ^ (k + 13) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s) =
        (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s) by
          rw [h2pow]; ring]
  have hprod_s' : ∏ r ∈ Finset.range s, schedF k D_init L r ≤
      3 * Real.sqrt (nibbleScheduleD k D_init L s) * D_init ^ (-(((k : ℝ) - 1)⁻¹)) := by
    have hDs_rpow_le : (nibbleScheduleD k D_init L s) ^ (((k : ℝ) - 1)⁻¹) ≤
        Real.sqrt (nibbleScheduleD k D_init L s) :=
      (Real.sqrt_eq_rpow _).symm ▸ Real.rpow_le_rpow_of_exponent_le hDs_ge1 hα_half
    calc ∏ r ∈ Finset.range s, schedF k D_init L r
        ≤ 3 * (nibbleScheduleD k D_init L s / D_init) ^ (((k : ℝ) - 1)⁻¹) := hprod_s
      _ = 3 * (nibbleScheduleD k D_init L s) ^ (((k : ℝ) - 1)⁻¹) *
            D_init ^ (-(((k : ℝ) - 1)⁻¹)) := by
          rw [Real.div_rpow hDs_pos.le hD_pos.le, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]; ring
      _ ≤ 3 * Real.sqrt (nibbleScheduleD k D_init L s) * D_init ^ (-(((k : ℝ) - 1)⁻¹)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDs_rpow_le (by norm_num))
            (Real.rpow_nonneg hD_pos.le _)
  have hprod_nn : 0 ≤ ∏ r ∈ Finset.range s, schedF k D_init L r :=
    Finset.prod_nonneg fun r hr ↦ by
      have hr_lt : r < T := (Finset.mem_range.mp hr).trans hs
      obtain ⟨hε0r, _, hε1r, _, _, _⟩ := nibbleSchedule_bounds hk3 hL hD_init hT_floor hr_lt.le
      have hqr := (nibbleSchedule_step_bounds hk3 hL (hT_floor r hr_lt) hε0r hε1r).2.2.1
      change 0 ≤ 1 - nibbleMStar _ _ _ _ + _; positivity
  calc 64 * (nibbleScheduleEps k D_init L s + 1 / nibbleScheduleD k D_init L s) *
        (∏ r ∈ Finset.range s, schedF k D_init L r) * N
      ≤ 64 * ((2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L / Real.sqrt (nibbleScheduleD k D_init L s)) *
          (3 * Real.sqrt (nibbleScheduleD k D_init L s) * D_init ^ (-(((k : ℝ) - 1)⁻¹))) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul
            (mul_le_mul_of_nonneg_left hsum_eps (by norm_num)) hprod_s' hprod_nn
            (by positivity)) hN_nn
    _ = 192 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L * N * D_init ^ (-(((k : ℝ) - 1)⁻¹)) := by
          have hne := hsqrt_pos.ne'; field_simp; ring

/-- Universe-polymorphic iterated matching-lifting theorem: given a `D`-regular linear
`k`-uniform hypergraph `H₀` (`k ≥ 3`, `D ≥ ⌈exp (100 * k ^ 2)⌉ + 2`), a stopping round `T`
witnessed by `nibbleSchedule_exists_stop`, and a single-step nibble construction on induced
subhypergraphs `↥W` in the same universe `u`, iterating `T` rounds yields a matching `M ⊆ H₀.edges`
leaving at most `2 ^ (2 * k + 56) * k ^ 14 * |V| * D ^ (-(k - 1)⁻¹) * (log D) ^ 2` uncovered
vertices. -/
theorem nibble_matching_lift_iterate.{u} {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
    {H₀ : UniformHypergraph k V} (hk3 : 3 ≤ k) {D : ℕ}
    (hD_thr : Nat.ceil (Real.exp (100 * (k : ℝ) ^ 2)) + 2 ≤ D)
    (hlin₀ : H₀.IsLinear) (hreg₀ : ∀ v : V, H₀.degree v = D)
    {T : ℕ}
    (hT_le : (T : ℝ) ≤ 65 * (k : ℝ) * Real.log (D : ℝ))
    (hT_floor : ∀ t < T, nibbleFloor k (Real.log (D : ℝ)) ≤
      nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t)
    (hT_stop : nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) T <
      nibbleFloor k (Real.log (D : ℝ)))
    (hstep : ∀ t < T, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (G : UniformHypergraph k W), G.IsLinear →
      (∀ v : W, |(G.degree v : ℝ) - nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t| ≤
        nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t *
          nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t) →
      ∃ (M : Finset (Finset W)) (V' W_thin : Finset W),
        M ⊆ G.edges ∧ (M : Set (Finset W)).PairwiseDisjoint id ∧
          Disjoint V' (M.biUnion id) ∧
          (Fintype.card W : ℝ) - (k : ℝ) * (#M : ℝ) = (#V' : ℝ) + (#W_thin : ℝ) ∧
          (#V' : ℝ) ≤
            (1 - nibbleMStar k (nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t)
              (nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t) (1 / (16 * (k : ℝ))) +
              Real.log (D : ℝ) /
                Real.sqrt (nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t)) *
              (Fintype.card W : ℝ) ∧
          (#W_thin : ℝ) ≤
            64 * (nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) t +
              1 / nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) t) *
              (Fintype.card W : ℝ) + 8 * Real.log (D : ℝ) ∧
          ∀ v ∈ V', |((G.induce V').degree v : ℝ) -
            nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) (t + 1)| ≤
            nibbleScheduleEps k (D : ℝ) (Real.log (D : ℝ)) (t + 1) *
              nibbleScheduleD k (D : ℝ) (Real.log (D : ℝ)) (t + 1)) :
    ∃ M ⊆ H₀.edges, (M : Set (Finset V)).PairwiseDisjoint id ∧
      (Fintype.card V : ℝ) - (k : ℝ) * (#M : ℝ) ≤
        (2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14 * (Fintype.card V : ℝ) *
          (D : ℝ) ^ (-(((k : ℝ) - 1)⁻¹)) * (Real.log (D : ℝ)) ^ 2 := by
  classical
  rcases isEmpty_or_nonempty V with hV_empty | hV_ne
  · exact ⟨∅, Finset.empty_subset _, by simp, by simp [Fintype.card_eq_zero]⟩
  obtain ⟨v₀⟩ := hV_ne
  obtain ⟨hL, hD_floor⟩ := nibbleSchedule_threshold hk3 hD_thr
  have hkR : (3 : ℝ) ≤ k := by exact_mod_cast hk3
  let L : ℝ := Real.log (D : ℝ)
  let D_s : ℕ → ℝ := nibbleScheduleD k (D : ℝ) L
  let ε_s : ℕ → ℝ := nibbleScheduleEps k (D : ℝ) L
  let f : ℕ → ℝ := schedF k (D : ℝ) L
  have hsched_nonneg : ∀ r < T, 0 ≤ f r ∧ 0 ≤ ε_s r + 1 / D_s r := fun r hr ↦ by
    obtain ⟨hε0, _, hε1, _, _, _⟩ :=
      nibbleSchedule_bounds hk3 hL hD_floor hT_floor (Nat.le_of_lt hr)
    have hqr := (nibbleSchedule_step_bounds hk3 hL (hT_floor r hr) hε0 hε1).2.2.1
    change 0 ≤ 1 - nibbleMStar k (D_s r) (ε_s r) (1 / (16 * (k : ℝ))) + L / Real.sqrt (D_s r) ∧
      0 ≤ ε_s r + 1 / D_s r
    exact ⟨by positivity, by positivity⟩
  have h0_deg : ∀ v : ↥(Finset.univ : Finset V),
      |((H₀.restrictFinset Finset.univ).degree v : ℝ) - D_s 0| ≤ ε_s 0 * D_s 0 := fun v ↦ by
    rw [degree_restrictFinset_univ, hreg₀ v.1]; simp [D_s, ε_s]
  obtain ⟨M, hM_sub, hM_disj, hM_raw⟩ :=
    nibble_lift_step_rem (by omega : 1 ≤ k) hlin₀ hsched_nonneg hstep
      T 0 Finset.univ ∅ (by omega) (Finset.empty_subset _) (by simp) (by simp) h0_deg
  refine ⟨M, hM_sub, hM_disj, ?_⟩
  have huniv_card : (#(Finset.univ : Finset V) : ℝ) = (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_univ
  have hIco_zero : ∀ m : ℕ, Finset.Ico 0 m = Finset.range m := fun m ↦ by ext x; simp
  simp only [zero_add, Finset.card_empty, CharP.cast_eq_zero, sub_zero, huniv_card, hIco_zero]
    at hM_raw
  let N : ℝ := (Fintype.card V : ℝ)
  let α : ℝ := ((k : ℝ) - 1)⁻¹
  have hfloor1 : 1 ≤ nibbleFloor k L := (one_lt_nibbleFloor hk3 hL).le
  have hD_ge1 : (1 : ℝ) ≤ (D : ℝ) := hfloor1.trans hD_floor
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith only [hD_ge1]
  have hα_pos : 0 < α := inv_pos.mpr (by linarith only [hkR])
  have hα_half : α ≤ 1 / 2 := by
    dsimp only [α]; rw [inv_eq_one_div, div_le_div_iff₀ (by linarith only [hkR]) (by norm_num)]
    linarith only [hkR]
  have hN_ge_D : (D : ℝ) ≤ N := by
    have hcard_ge := card_vertices_ge_of_isLinear hlin₀ v₀
    rw [hreg₀ v₀] at hcard_ge
    have h2D : 2 * D ≤ Fintype.card V := by
      have : 2 ≤ k - 1 := by omega
      nlinarith only [hcard_ge, Nat.mul_le_mul_right D this]
    have h2DR : (2 : ℝ) * (D : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast h2D
    linarith only [h2DR, hD_pos]
  have hN_nn : 0 ≤ N := Nat.cast_nonneg _
  have h1_le_NDα : 1 ≤ N * (D : ℝ) ^ (-α) := by
    have hD_inv : ((D : ℝ) ^ (-1 : ℝ)) ≤ (D : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hD_ge1 (by linarith only [hα_half])
    rw [Real.rpow_neg_one] at hD_inv
    calc 1 = (D : ℝ) * (D : ℝ)⁻¹ := (mul_inv_cancel₀ hD_pos.ne').symm
      _ ≤ (D : ℝ) * (D : ℝ) ^ (-α) := mul_le_mul_of_nonneg_left hD_inv hD_pos.le
      _ ≤ N * (D : ℝ) ^ (-α) := mul_le_mul_of_nonneg_right hN_ge_D (Real.rpow_nonneg hD_pos.le _)
  obtain ⟨_, _, _, _, hDT_ge1, hprod_T⟩ :=
    nibbleSchedule_bounds hk3 hL hD_floor hT_floor (le_refl T)
  change ∏ s ∈ Finset.range T, f s ≤ 3 * (D_s T / (D : ℝ)) ^ α at hprod_T
  have hDT_nn : 0 ≤ D_s T := by change 0 ≤ nibbleScheduleD k (D : ℝ) L T; linarith only [hDT_ge1]
  have hterm1 : (∏ s ∈ Finset.range T, f s) * N ≤
      3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * N * (D : ℝ) ^ (-α) * L ^ 2 := by
    have hDT_rpow : (D_s T / (D : ℝ)) ^ α ≤ nibbleFloor k L * (D : ℝ) ^ (-α) := by
      rw [Real.div_rpow hDT_nn hD_pos.le, div_eq_mul_inv, ← Real.rpow_neg hD_pos.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow hDT_nn hT_stop.le hα_pos.le).trans
        ((Real.rpow_le_rpow_of_exponent_le hfloor1 (by linarith only [hα_half])).trans_eq
          (Real.rpow_one _))) (Real.rpow_nonneg hD_pos.le _)
    calc (∏ s ∈ Finset.range T, f s) * N
        ≤ (3 * (D_s T / (D : ℝ)) ^ α) * N := mul_le_mul_of_nonneg_right hprod_T hN_nn
      _ ≤ (3 * (nibbleFloor k L * (D : ℝ) ^ (-α))) * N :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDT_rpow (by norm_num)) hN_nn
      _ = 3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * N * (D : ℝ) ^ (-α) * L ^ 2 := by
          rw [nibbleFloor_def]; ring
  have hsum_split : ∑ s ∈ Finset.range T,
        (64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.range s, f r) * N + 8 * L) =
      (∑ s ∈ Finset.range T, 64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.range s, f r) * N) +
        (T : ℝ) * (8 * L) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hterm2 : ∑ s ∈ Finset.range T,
        64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.range s, f r) * N ≤
      (3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4) * N * (D : ℝ) ^ (-α) * L ^ 2 :=
    calc ∑ s ∈ Finset.range T, 64 * (ε_s s + 1 / D_s s) * (∏ r ∈ Finset.range s, f r) * N
        ≤ ∑ _s ∈ Finset.range T,
            (192 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L * N * (D : ℝ) ^ (-α)) :=
          Finset.sum_le_sum fun s hs ↦
            nibble_waste_term2_each hk3 hL hD_floor hN_nn hT_floor (Finset.mem_range.mp hs)
      _ = (T : ℝ) * (192 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L * N * (D : ℝ) ^ (-α)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (65 * (k : ℝ) * L) *
            (192 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 3 * L * N * (D : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = (3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4) * N * (D : ℝ) ^ (-α) * L ^ 2 := by
          ring
  have hterm3 : (T : ℝ) * (8 * L) ≤ 520 * (k : ℝ) * N * (D : ℝ) ^ (-α) * L ^ 2 :=
    calc (T : ℝ) * (8 * L)
        ≤ (65 * (k : ℝ) * L) * (8 * L) := mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = 520 * (k : ℝ) * L ^ 2 * 1 := by ring
      _ ≤ 520 * (k : ℝ) * L ^ 2 * (N * (D : ℝ) ^ (-α)) :=
          mul_le_mul_of_nonneg_left h1_le_NDα (by positivity)
      _ = 520 * (k : ℝ) * N * (D : ℝ) ^ (-α) * L ^ 2 := by ring
  have hfactor := mul_le_mul_of_nonneg_right (nibble_waste_const_le hk3)
    (by positivity : 0 ≤ N * (D : ℝ) ^ (-α) * L ^ 2)
  rw [hsum_split] at hM_raw
  linarith only [hM_raw, hterm1, hterm2, hterm3, hfactor,
    show 3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 * N * (D : ℝ) ^ (-α) * L ^ 2 +
        ((3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4) * N * (D : ℝ) ^ (-α) * L ^ 2 +
          520 * (k : ℝ) * N * (D : ℝ) ^ (-α) * L ^ 2) =
        (3 * (2 : ℝ) ^ (2 * k + 36) * (k : ℝ) ^ 12 +
          3 * 64 * 65 * (2 : ℝ) ^ (k + 14) * (k : ℝ) ^ 4 + 520 * (k : ℝ)) *
          (N * (D : ℝ) ^ (-α) * L ^ 2) by ring,
    show (2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14 * N * (D : ℝ) ^ (-α) * L ^ 2 =
      ((2 : ℝ) ^ (2 * k + 56) * (k : ℝ) ^ 14) * (N * (D : ℝ) ^ (-α) * L ^ 2) by ring]

end IteratedLifting

end TauCeti.UniformHypergraph
