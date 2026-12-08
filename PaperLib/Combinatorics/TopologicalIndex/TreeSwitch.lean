/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import PaperLib.Combinatorics.TopologicalIndex.VertexFunction
public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.Domination.MultiDomination

import Mathlib.Data.Multiset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Degree Sequences, Crossing Kernels, and Tree-Preserving Edge Switches

Theory (under standard Lean axioms) of degree-sequence equivalence (`SimpleGraph.SameDegreeSeq`),
internal degree sequences of finite trees (`SimpleGraph.IsInternalDegSeq`,
`SimpleGraph.HasInternalDegSeq`), crossing kernels (`SimpleGraph.IsCrossingKernel`,
`SimpleGraph.IsStrictCrossingKernel`), and tree-preserving edge switches (`SimpleGraph.treeSwitch`)
preserving `IsTree`, degrees, `SameDegreeSeq`, and `HasInternalDegSeq`, with `symEdgeWeightSum` and
`edgeDegreeSum` balance identities, crossing-kernel monotonicity, and concrete witnesses.

## Main declarations

- `SimpleGraph.SameDegreeSeq`, `SimpleGraph.sameDegreeSeq_iff_forall_degreeCount_eq`,
  `SimpleGraph.IsInternalDegSeq`, `SimpleGraph.HasInternalDegSeq`,
  `SimpleGraph.IsTree.hasInternalDegSeq_card_eq`,
  `SimpleGraph.IsTree.sameDegreeSeq_of_hasInternalDegSeq`,
  `SimpleGraph.IsTree.exists_isInternalDegSeq`.
- `SimpleGraph.IsCrossingKernel`, `SimpleGraph.IsStrictCrossingKernel`,
  `SimpleGraph.isCrossingKernel_nat_mul`, `SimpleGraph.isStrictCrossingKernel_mul`.
- `SimpleGraph.treeSwitch`, `SimpleGraph.IsTree.Switchable`, `SimpleGraph.isTree_treeSwitch`,
  `SimpleGraph.degree_treeSwitch`, `SimpleGraph.edgeWeightSum_treeSwitch`,
  `SimpleGraph.edgeDegreeSum_treeSwitch`, `SimpleGraph.edgeDegreeSum_le_edgeDegreeSum_treeSwitch`,
  `SimpleGraph.edgeWeightSum_le_edgeWeightSum_treeSwitch`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. Degree Sequence Equivalence and Internal Degree Sequences -/

section SameDegreeSeq
variable {V W U : Type*} [Fintype V] [Fintype W] [Fintype U]

/-- Two finite graphs have the **same degree sequence** if a vertex bijection preserves degrees. -/
def SameDegreeSeq (G : SimpleGraph V) (H : SimpleGraph W)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ e : V ≃ W, ∀ v, G.degree v = H.degree (e v)

/-- Definitional unfolding of `SimpleGraph.SameDegreeSeq`. -/
theorem sameDegreeSeq_def {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.SameDegreeSeq H ↔ ∃ e : V ≃ W, ∀ v, G.degree v = H.degree (e v) := Iff.rfl

/-- Reflexivity of `SimpleGraph.SameDegreeSeq`. -/
@[simp] theorem SameDegreeSeq.refl (G : SimpleGraph V) [DecidableRel G.Adj] : G.SameDegreeSeq G :=
  ⟨Equiv.refl V, fun _ ↦ rfl⟩

/-- Symmetry of `SimpleGraph.SameDegreeSeq`. -/
theorem SameDegreeSeq.symm {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) : H.SameDegreeSeq G :=
  let ⟨e, he⟩ := h; ⟨e.symm, fun w ↦ by rw [he (e.symm w), e.apply_symm_apply]⟩

/-- Transitivity of `SimpleGraph.SameDegreeSeq`. -/
theorem SameDegreeSeq.trans {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (h₁ : G.SameDegreeSeq H) (h₂ : H.SameDegreeSeq K) : G.SameDegreeSeq K :=
  let ⟨e₁, he₁⟩ := h₁; let ⟨e₂, he₂⟩ := h₂; ⟨e₁.trans e₂, fun v ↦ (he₁ v).trans (he₂ (e₁ v))⟩

/-- Graphs with the same degree sequence have equal vertex counts. -/
theorem SameDegreeSeq.card_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) :
    Fintype.card V = Fintype.card W := let ⟨e, _⟩ := h; Fintype.card_congr e

/-- Graphs with the same degree sequence have identical `degreeCount r`. -/
theorem SameDegreeSeq.degreeCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) (r : ℕ) :
    G.degreeCount r = H.degreeCount r := by
  obtain ⟨e, he⟩ := h; rw [degreeCount_def, degreeCount_def]
  exact Finset.card_equiv e fun v ↦ by simp [he v]

/-- Graphs with the same degree sequence have equal `vertexDegreeFunctionIndex`. -/
theorem SameDegreeSeq.vertexDegreeFunctionIndex_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) (f : ℕ → ℝ) :
    G.vertexDegreeFunctionIndex f = H.vertexDegreeFunctionIndex f := by
  obtain ⟨e, he⟩ := h; rw [vertexDegreeFunctionIndex_def, vertexDegreeFunctionIndex_def]
  exact Fintype.sum_equiv e _ _ fun v ↦ by simp [he v]

/-- Graphs with the same degree sequence have equal `sortedDegreeSeq`. -/
theorem SameDegreeSeq.sortedDegreeSeq_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) (i : Fin (Fintype.card V)) :
    G.sortedDegreeSeq i = H.sortedDegreeSeq (i.cast h.card_eq) := by
  have hcard : ∀ k, #(Finset.univ.filter fun v : V ↦ G.degree v < k) =
      #(Finset.univ.filter fun w : W ↦ H.degree w < k) := fun k ↦ by
    obtain ⟨e, he⟩ := h; exact Finset.card_equiv e fun v ↦ by simp [he v]
  exact le_antisymm
    (le_sortedDegreeSeq_iff.mpr <| by
      rw [Fin.val_cast, ← hcard]; exact le_sortedDegreeSeq_iff.mp le_rfl)
    (le_sortedDegreeSeq_iff.mpr <| by
      rw [hcard]; exact le_sortedDegreeSeq_iff.mp (le_refl (H.sortedDegreeSeq (i.cast h.card_eq))))

/-- Two finite graphs have the same degree sequence iff they agree on all `degreeCount r`. -/
theorem sameDegreeSeq_iff_forall_degreeCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.SameDegreeSeq H ↔ ∀ r, G.degreeCount r = H.degreeCount r := by
  classical
  refine ⟨fun h r ↦ h.degreeCount_eq r, fun h ↦ ?_⟩
  let B := max G.maxDegree H.maxDegree
  let SG : Fin (B + 1) → Finset V := fun r ↦ Finset.univ.filter fun v ↦ G.degree v = r.1
  let SH : Fin (B + 1) → Finset W := fun r ↦ Finset.univ.filter fun w ↦ H.degree w = r.1
  have hfiber : ∀ r : Fin (B + 1), SG r ≃ SH r := fun r ↦
    Fintype.equivOfCardEq <| by simpa only [SG, SH, degreeCount_def, Fintype.card_coe] using h r.1
  let eG : V ≃ Σ r : Fin (B + 1), SG r :=
    { toFun v := ⟨⟨G.degree v, Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans
          (le_max_left _ _))⟩, ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩⟩
      invFun p := p.2.1, left_inv _ := rfl, right_inv := fun ⟨r, ⟨v, hv⟩⟩ ↦ by
        have hr : G.degree v = r.1 := (Finset.mem_filter.mp hv).2
        exact Sigma.ext (Fin.ext hr) ((Subtype.heq_iff_coe_eq fun _ ↦ by simp [SG, hr]).mpr rfl) }
  let eH : W ≃ Σ r : Fin (B + 1), SH r :=
    { toFun w := ⟨⟨H.degree w, Nat.lt_succ_of_le ((H.degree_le_maxDegree w).trans
          (le_max_right _ _))⟩, ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, rfl⟩⟩⟩
      invFun p := p.2.1, left_inv _ := rfl, right_inv := fun ⟨r, ⟨w, hw⟩⟩ ↦ by
        have hr : H.degree w = r.1 := (Finset.mem_filter.mp hw).2
        exact Sigma.ext (Fin.ext hr) ((Subtype.heq_iff_coe_eq fun _ ↦ by simp [SH, hr]).mpr rfl) }
  refine ⟨(eG.trans (Equiv.sigmaCongrRight hfiber)).trans eH.symm, fun v ↦ ?_⟩
  have hmem := (hfiber ⟨G.degree v, Nat.lt_succ_of_le ((G.degree_le_maxDegree v).trans
    (le_max_left _ _))⟩ ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩).2
  exact (Finset.mem_filter.mp hmem).2.symm

/-- Equivalent characterization of `SameDegreeSeq` with explicit vertex-cardinality equality. -/
theorem sameDegreeSeq_iff_card_eq_and_forall_degreeCount_eq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.SameDegreeSeq H ↔
      Fintype.card V = Fintype.card W ∧ ∀ r, G.degreeCount r = H.degreeCount r :=
  ⟨fun h ↦ ⟨h.card_eq, h.degreeCount_eq⟩,
    fun ⟨_, h⟩ ↦ sameDegreeSeq_iff_forall_degreeCount_eq.mpr h⟩

/-- Graph isomorphisms induce `SimpleGraph.SameDegreeSeq`. -/
theorem Iso.sameDegreeSeq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) : G.SameDegreeSeq H :=
  ⟨e.toEquiv, fun v ↦ (e.degree_eq v).symm⟩

/-- Two edgeless finite graphs have the same degree sequence iff they have the same order. -/
@[simp, grind =] theorem sameDegreeSeq_bot_iff :
    (⊥ : SimpleGraph V).SameDegreeSeq (⊥ : SimpleGraph W) ↔ Fintype.card V = Fintype.card W :=
  ⟨SameDegreeSeq.card_eq, fun h ↦ ⟨Fintype.equivOfCardEq h, fun _ ↦ by simp⟩⟩

/-- Two complete finite graphs have the same degree sequence iff they have the same order. -/
@[simp, grind =] theorem sameDegreeSeq_top_iff [DecidableEq V] [DecidableEq W] :
    (⊤ : SimpleGraph V).SameDegreeSeq (⊤ : SimpleGraph W) ↔ Fintype.card V = Fintype.card W :=
  ⟨SameDegreeSeq.card_eq, fun h ↦ ⟨Fintype.equivOfCardEq h, fun _ ↦ by simp [h]⟩⟩
end SameDegreeSeq

section InternalDegSeq
/-- A list `d : List ℕ` is a valid **internal degree sequence** if it is nonincreasing with all
entries at least `2`. -/
def IsInternalDegSeq (d : List ℕ) : Prop := d.Pairwise (· ≥ ·) ∧ ∀ x ∈ d, 2 ≤ x

/-- Definitional unfolding of `SimpleGraph.IsInternalDegSeq`. -/
theorem isInternalDegSeq_def (d : List ℕ) :
    IsInternalDegSeq d ↔ d.Pairwise (· ≥ ·) ∧ ∀ x ∈ d, 2 ≤ x := Iff.rfl

/-- The empty list is a valid internal degree sequence. -/
@[simp] theorem isInternalDegSeq_nil : IsInternalDegSeq [] :=
  ⟨List.Pairwise.nil, fun _ h ↦ by cases h⟩

/-- A singleton list `[a]` is an internal degree sequence iff `2 ≤ a`. -/
@[grind =] theorem isInternalDegSeq_singleton (a : ℕ) : IsInternalDegSeq [a] ↔ 2 ≤ a := by
  simp [IsInternalDegSeq]

/-- Cons decomposition of `SimpleGraph.IsInternalDegSeq`. -/
@[simp, grind =] theorem isInternalDegSeq_cons (a : ℕ) (d : List ℕ) :
    IsInternalDegSeq (a :: d) ↔ 2 ≤ a ∧ (∀ x ∈ d, x ≤ a) ∧ IsInternalDegSeq d := by
  simp only [IsInternalDegSeq, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]; tauto

/-- In `IsInternalDegSeq (a :: d)`, `a` bounds every tail entry from above. -/
theorem IsInternalDegSeq.head_ge {a : ℕ} {d : List ℕ} (h : IsInternalDegSeq (a :: d))
    {x : ℕ} (hx : x ∈ d) : x ≤ a := (isInternalDegSeq_cons a d).mp h |>.2.1 x hx

/-- For nonempty `d` with `IsInternalDegSeq d`, `d.head hd` bounds every entry of `d`. -/
theorem IsInternalDegSeq.head_ge_mem {d : List ℕ} (h : IsInternalDegSeq d) (hd : d ≠ [])
    {x : ℕ} (hx : x ∈ d) : x ≤ d.head hd := by
  cases d with
  | nil => exact (hd rfl).elim
  | cons a t => exact (List.mem_cons.mp hx).elim (fun e ↦ e ▸ le_rfl) (h.head_ge ·)

/-- Every entry of an internal degree sequence is at least `2`. -/
theorem IsInternalDegSeq.ge_two {d : List ℕ} (h : IsInternalDegSeq d) {x : ℕ} (hx : x ∈ d) :
    2 ≤ x := h.2 x hx

/-- The tail of an internal degree sequence is an internal degree sequence. -/
theorem IsInternalDegSeq.tail {d : List ℕ} (h : IsInternalDegSeq d) : IsInternalDegSeq d.tail :=
  ⟨h.1.tail, fun x hx ↦ h.2 x (List.mem_of_mem_tail hx)⟩

/-- Dropping `k` elements preserves `IsInternalDegSeq`. -/
theorem IsInternalDegSeq.drop {d : List ℕ} (h : IsInternalDegSeq d) (k : ℕ) :
    IsInternalDegSeq (d.drop k) := ⟨h.1.drop, fun x hx ↦ h.2 x (List.mem_of_mem_drop hx)⟩

/-- Taking `k` elements preserves `IsInternalDegSeq`. -/
theorem IsInternalDegSeq.take {d : List ℕ} (h : IsInternalDegSeq d) (k : ℕ) :
    IsInternalDegSeq (d.take k) :=
  ⟨h.1.sublist (List.take_sublist k d), fun x hx ↦ h.2 x (List.mem_of_mem_take hx)⟩

/-- Dropping the last element preserves `IsInternalDegSeq`. -/
theorem IsInternalDegSeq.dropLast {d : List ℕ} (h : IsInternalDegSeq d) :
    IsInternalDegSeq d.dropLast :=
  ⟨h.1.sublist d.dropLast_sublist, fun x hx ↦ h.2 x (d.dropLast_sublist.subset hx)⟩

variable {V W : Type*} [Fintype V] [Fintype W]

/-- A finite graph `G` **has internal degree sequence** `d` if the multiset of degrees `≥ 2`
equals `Multiset.ofList d`. -/
def HasInternalDegSeq (G : SimpleGraph V) [DecidableRel G.Adj] (d : List ℕ) : Prop :=
  (Finset.univ.val.filter (fun v ↦ 2 ≤ G.degree v)).map (fun v ↦ G.degree v) = Multiset.ofList d

/-- Definitional unfolding of `SimpleGraph.HasInternalDegSeq`. -/
theorem hasInternalDegSeq_def (G : SimpleGraph V) [DecidableRel G.Adj] (d : List ℕ) :
    G.HasInternalDegSeq d ↔ (Finset.univ.val.filter (fun v ↦ 2 ≤ G.degree v)).map
      (fun v ↦ G.degree v) = Multiset.ofList d := Iff.rfl

/-- An edgeless graph has internal degree sequence `d` iff `d = []`. -/
@[simp, grind =] theorem hasInternalDegSeq_bot_iff (d : List ℕ) :
    (⊥ : SimpleGraph V).HasInternalDegSeq d ↔ d = [] := by simp [HasInternalDegSeq, eq_comm]

/-- Having the same degree sequence preserves `HasInternalDegSeq`. -/
theorem SameDegreeSeq.hasInternalDegSeq_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.SameDegreeSeq H) (d : List ℕ) :
    G.HasInternalDegSeq d ↔ H.HasInternalDegSeq d := by
  obtain ⟨e, he⟩ := h
  have huniv : Finset.univ.val.map e = (Finset.univ : Finset W).val :=
    congrArg Finset.val (by ext; simp : Finset.univ.map e.toEmbedding = (Finset.univ : Finset W))
  have hmult : (Finset.univ.val.filter (fun v : V ↦ 2 ≤ G.degree v)).map (fun v ↦ G.degree v) =
      (Finset.univ.val.filter (fun w : W ↦ 2 ≤ H.degree w)).map (fun w ↦ H.degree w) := by
    rw [← huniv, Multiset.filter_map, Multiset.map_map]; simp only [Function.comp_def, he]
  simp only [HasInternalDegSeq, hmult]

/-- Graph isomorphisms preserve `HasInternalDegSeq`. -/
theorem Iso.hasInternalDegSeq_iff {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) (d : List ℕ) :
    G.HasInternalDegSeq d ↔ H.HasInternalDegSeq d := e.sameDegreeSeq.hasInternalDegSeq_iff d

/-- Every entry of `d` is at least `2` whenever `G.HasInternalDegSeq d`. -/
theorem HasInternalDegSeq.ge_two {G : SimpleGraph V} [DecidableRel G.Adj] {d : List ℕ}
    (h : G.HasInternalDegSeq d) {x : ℕ} (hx : x ∈ d) : 2 ≤ x := by
  have hx' : x ∈ Multiset.ofList d := Multiset.mem_coe.mpr hx
  rw [hasInternalDegSeq_def] at h; rw [← h, Multiset.mem_map] at hx'
  obtain ⟨v, hv, rfl⟩ := hx'; exact (Multiset.mem_filter.mp hv).2

/-- A nonempty internal degree sequence forces at least three vertices. -/
theorem HasInternalDegSeq.three_le_card_of_ne_nil {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : List ℕ} (h : G.HasInternalDegSeq d) (hd : d ≠ []) : 3 ≤ Fintype.card V := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil d hd
  have hx' : x ∈ Multiset.ofList d := Multiset.mem_coe.mpr hx
  rw [hasInternalDegSeq_def] at h; rw [← h, Multiset.mem_map] at hx'
  obtain ⟨v, hv, rfl⟩ := hx'
  have := (Multiset.mem_filter.mp hv).2; have := G.degree_lt_card_verts v; omega

/-- A nonempty internal degree sequence forces at least two vertices. -/
theorem HasInternalDegSeq.two_le_card_of_ne_nil {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : List ℕ} (h : G.HasInternalDegSeq d) (hd : d ≠ []) : 2 ≤ Fintype.card V :=
  le_trans (by decide) (h.three_le_card_of_ne_nil hd)

/-- In a finite tree with `2 ≤ |V|`, `HasInternalDegSeq d` gives
`G.internalNodes.card = d.length`. -/
theorem HasInternalDegSeq.card_internalNodes {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (h : G.HasInternalDegSeq d) :
    G.internalNodes.card = d.length := by
  have hfilt : G.internalNodes = Finset.univ.filter (fun v ↦ 2 ≤ G.degree v) := by
    ext v; simp [hT.mem_internalNodes_iff_two_le_degree hcard]
  have hcard' := congrArg Multiset.card h
  simp only [Multiset.card_map, Multiset.coe_card] at hcard'; rw [hfilt]; exact hcard'

/-- For a finite tree with `2 ≤ |V|` and internal degree sequence `d`,
`|V| = 2 + (d.map (· - 1)).sum` and `|G.leaves| = 2 + (d.map (· - 2)).sum`. -/
theorem IsTree.hasInternalDegSeq_card_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 2 ≤ Fintype.card V) {d : List ℕ} (h : G.HasInternalDegSeq d) :
    Fintype.card V = 2 + (d.map (· - 1)).sum ∧ G.leaves.card = 2 + (d.map (· - 2)).sum := by
  classical
  have hdeg1 : ∀ v : V, 1 ≤ G.degree v := fun v ↦ hT.one_le_degree hcard v
  have : ∑ v : V, G.degree v = 2 * Fintype.card V - 2 := by
    have := hT.card_edgeFinset; rw [G.sum_degrees_eq_twice_card_edges]; omega
  have : ∑ v : V, (G.degree v - 1) + Fintype.card V = ∑ v : V, G.degree v := by
    calc ∑ v : V, (G.degree v - 1) + Fintype.card V = ∑ v : V, ((G.degree v - 1) + 1) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
      _ = ∑ v : V, G.degree v := Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hdeg1 v)
  have : ∑ v : V, (G.degree v - 1) =
      ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ G.degree v), (G.degree v - 1) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : V ↦ 2 ≤ G.degree v)
      (fun v ↦ G.degree v - 1)]
    have : ∑ v ∈ Finset.univ.filter (fun v : V ↦ ¬2 ≤ G.degree v), (G.degree v - 1) = 0 :=
      Finset.sum_eq_zero fun v hv ↦ by
        have := (Finset.mem_filter.mp hv).2; have := hdeg1 v; omega
    omega
  have : ∑ v ∈ Finset.univ.filter (fun v : V ↦ 2 ≤ G.degree v), (G.degree v - 1) =
      (d.map (· - 1)).sum := by
    have hm := congrArg (fun s : Multiset ℕ ↦ (s.map (· - 1)).sum) h
    simp only [Multiset.map_map, Function.comp_def, Multiset.map_coe, Multiset.sum_coe] at hm
    exact hm
  have h12 : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) →
      (l.map (· - 1)).sum = (l.map (· - 2)).sum + l.length := fun l ↦ by
    induction l with | nil => simp | cons a t ih =>
      intro hl; have := hl a (List.mem_cons_self ..)
      have := ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)
      simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  have := h12 d (fun _ hx ↦ h.ge_two hx)
  have := h.card_internalNodes hT hcard; have := card_leaves_add_card_internalNodes (G := G)
  exact ⟨by omega, by omega⟩

private lemma degreeCount_eq_count_of_hasInternalDegSeq {U : Type*} [Fintype U]
    (K : SimpleGraph U) [DecidableRel K.Adj] {d : List ℕ} (hdK : K.HasInternalDegSeq d)
    {r : ℕ} (hr : 2 ≤ r) : K.degreeCount r = d.count r := by
  have hfilt : (Finset.univ.filter fun u : U ↦ K.degree u = r) =
      (Finset.univ.filter fun u : U ↦ 2 ≤ K.degree u).filter (fun u ↦ K.degree u = r) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
  calc K.degreeCount r
      = #((Finset.univ.filter fun u : U ↦ 2 ≤ K.degree u).filter fun u ↦ K.degree u = r) := by
        rw [degreeCount_def, hfilt]
    _ = Multiset.card (((Finset.univ.val.filter fun u : U ↦ 2 ≤ K.degree u).map
          (fun u ↦ K.degree u)).filter (fun x ↦ r = x)) := by
        rw [Multiset.filter_map, Multiset.card_map]; simp only [eq_comm]; rfl
    _ = d.count r := by rw [← Multiset.count_eq_card_filter_eq, hdK, Multiset.coe_count]

/-- Two finite trees with `2 ≤ |V|, |W|` sharing an internal degree sequence have the same
degree sequence. -/
theorem IsTree.sameDegreeSeq_of_hasInternalDegSeq {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.IsTree) (hH : H.IsTree)
    (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) {d : List ℕ}
    (hdG : G.HasInternalDegSeq d) (hdH : H.HasInternalDegSeq d) : G.SameDegreeSeq H := by
  rw [sameDegreeSeq_iff_forall_degreeCount_eq]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have := hG.hasInternalDegSeq_card_eq hV hdG; have := hH.hasInternalDegSeq_card_eq hW hdH
  intro r; rcases Nat.lt_trichotomy r 1 with hr0 | rfl | hr2
  · have hr : r = 0 := by omega
    subst hr; rw [hG.connected.degreeCount_zero_eq_zero_of_nontrivial,
      hH.connected.degreeCount_zero_eq_zero_of_nontrivial]
  · change G.leaves.card = H.leaves.card; omega
  · rw [degreeCount_eq_count_of_hasInternalDegSeq G hdG hr2,
      degreeCount_eq_count_of_hasInternalDegSeq H hdH hr2]

/-- Two finite trees sharing a nonempty internal degree sequence have the same degree sequence. -/
theorem IsTree.sameDegreeSeq_of_hasInternalDegSeq_of_ne_nil {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hG : G.IsTree) (hH : H.IsTree) {d : List ℕ}
    (hd : d ≠ []) (hdG : G.HasInternalDegSeq d) (hdH : H.HasInternalDegSeq d) :
    G.SameDegreeSeq H :=
  hG.sameDegreeSeq_of_hasInternalDegSeq hH
    (hdG.two_le_card_of_ne_nil hd) (hdH.two_le_card_of_ne_nil hd) hdG hdH

/-- Two valid internal degree sequences representing the same graph are equal. -/
theorem IsInternalDegSeq.eq_of_hasInternalDegSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    {d₁ d₂ : List ℕ} (h₁ : IsInternalDegSeq d₁) (h₂ : IsInternalDegSeq d₂)
    (hg₁ : G.HasInternalDegSeq d₁) (hg₂ : G.HasInternalDegSeq d₂) : d₁ = d₂ :=
  (Multiset.coe_eq_coe.mp (hg₁.symm.trans hg₂)).eq_of_pairwise' h₁.1 h₂.1

/-- Every finite tree with `3 ≤ |V|` admits a nonempty descending internal degree sequence. -/
theorem IsTree.exists_isInternalDegSeq {G : SimpleGraph V} [DecidableRel G.Adj]
    (hT : G.IsTree) (hcard : 3 ≤ Fintype.card V) :
    ∃ d : List ℕ, d ≠ [] ∧ IsInternalDegSeq d ∧ G.HasInternalDegSeq d := by
  let s : Multiset ℕ := (Finset.univ.val.filter (fun v ↦ 2 ≤ G.degree v)).map (fun v ↦ G.degree v)
  let d : List ℕ := s.sort (· ≥ ·)
  have hhas : G.HasInternalDegSeq d := (Multiset.sort_eq s (· ≥ ·)).symm
  have hseq : IsInternalDegSeq d := ⟨Multiset.pairwise_sort s (· ≥ ·), fun x hx ↦ by
    rw [Multiset.mem_sort] at hx; obtain ⟨v, hv, rfl⟩ := Multiset.mem_map.mp hx
    exact (Multiset.mem_filter.mp hv).2⟩
  have hne : d ≠ [] := fun heq ↦ by
    have hc := (hT.hasInternalDegSeq_card_eq (by omega) hhas).1; rw [heq] at hc; simp at hc; omega
  exact ⟨d, hne, hseq, hhas⟩
end InternalDegSeq

/-! ### 2. Crossing Kernels and Strict Crossing Kernels -/

section CrossingKernels
/-- A symmetric kernel `f : ℕ → ℕ → ℝ` is a **crossing kernel** if `f y a + f x b ≤ f x a + f y b`
whenever `y ≤ x` and `b ≤ a`. -/
def IsCrossingKernel (f : ℕ → ℕ → ℝ) : Prop :=
  (∀ x y, f x y = f y x) ∧ ∀ ⦃x y a b : ℕ⦄, y ≤ x → b ≤ a → f y a + f x b ≤ f x a + f y b

/-- A crossing kernel `f` is a **strict crossing kernel** if `f y a + f x b < f x a + f y b`
whenever `y < x` and `b < a`. -/
def IsStrictCrossingKernel (f : ℕ → ℕ → ℝ) : Prop :=
  IsCrossingKernel f ∧ ∀ ⦃x y a b : ℕ⦄, y < x → b < a → f y a + f x b < f x a + f y b

/-- Definitional unfolding of `SimpleGraph.IsCrossingKernel`. -/
theorem isCrossingKernel_def (f : ℕ → ℕ → ℝ) : IsCrossingKernel f ↔ (∀ x y, f x y = f y x) ∧
    ∀ ⦃x y a b : ℕ⦄, y ≤ x → b ≤ a → f y a + f x b ≤ f x a + f y b := Iff.rfl

/-- Definitional unfolding of `SimpleGraph.IsStrictCrossingKernel`. -/
theorem isStrictCrossingKernel_def (f : ℕ → ℕ → ℝ) : IsStrictCrossingKernel f ↔
    IsCrossingKernel f ∧ ∀ ⦃x y a b : ℕ⦄, y < x → b < a → f y a + f x b < f x a + f y b := Iff.rfl

/-- Symmetry of a crossing kernel. -/
theorem IsCrossingKernel.symm {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) (x y : ℕ) :
    f x y = f y x := hf.1 x y

/-- Supermodular crossing inequality for a crossing kernel. -/
theorem IsCrossingKernel.crossing {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {x y a b : ℕ}
    (hyx : y ≤ x) (hba : b ≤ a) : f y a + f x b ≤ f x a + f y b := hf.2 hyx hba

/-- Every strict crossing kernel is a crossing kernel. -/
theorem IsStrictCrossingKernel.isCrossingKernel {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) :
    IsCrossingKernel f := hf.1

/-- Symmetry of a strict crossing kernel. -/
theorem IsStrictCrossingKernel.symm {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) (x y : ℕ) :
    f x y = f y x := hf.1.1 x y

/-- Non-strict crossing inequality for a strict crossing kernel. -/
theorem IsStrictCrossingKernel.crossing {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    {x y a b : ℕ} (hyx : y ≤ x) (hba : b ≤ a) : f y a + f x b ≤ f x a + f y b := hf.1.2 hyx hba

/-- Strict crossing inequality for a strict crossing kernel. -/
theorem IsStrictCrossingKernel.strictCrossing {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    {x y a b : ℕ} (hyx : y < x) (hba : b < a) : f y a + f x b < f x a + f y b := hf.2 hyx hba

/-- Constant kernels are crossing kernels. -/
@[simp] theorem isCrossingKernel_const (c : ℝ) : IsCrossingKernel (fun _ _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun _ _ _ _ _ _ ↦ le_rfl⟩

/-- The sum of two crossing kernels is a crossing kernel. -/
theorem IsCrossingKernel.add {f g : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) (hg : IsCrossingKernel g) :
    IsCrossingKernel (fun x y ↦ f x y + g x y) :=
  ⟨fun x y ↦ by dsimp only; rw [hf.symm, hg.symm], fun _ _ _ _ hyx hba ↦ by
    linarith [hf.crossing hyx hba, hg.crossing hyx hba]⟩

/-- Adding a constant on the left preserves `IsCrossingKernel`. -/
theorem IsCrossingKernel.const_add {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) (c : ℝ) :
    IsCrossingKernel (fun x y ↦ c + f x y) := (isCrossingKernel_const c).add hf

/-- Adding a constant on the right preserves `IsCrossingKernel`. -/
theorem IsCrossingKernel.add_const {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) (c : ℝ) :
    IsCrossingKernel (fun x y ↦ f x y + c) := hf.add (isCrossingKernel_const c)

/-- Nonnegative scalar multiplication preserves `IsCrossingKernel`. -/
theorem IsCrossingKernel.smul_nonneg {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f) {c : ℝ}
    (hc : 0 ≤ c) : IsCrossingKernel (fun x y ↦ c * f x y) :=
  ⟨fun x y ↦ by dsimp only; rw [hf.symm], fun _ _ _ _ hyx hba ↦ by
    have := mul_le_mul_of_nonneg_left (hf.crossing hyx hba) hc; linarith⟩

/-- Adding a crossing kernel to a strict crossing kernel yields a strict crossing kernel. -/
theorem IsStrictCrossingKernel.add_isCrossingKernel {f g : ℕ → ℕ → ℝ}
    (hf : IsStrictCrossingKernel f) (hg : IsCrossingKernel g) :
    IsStrictCrossingKernel (fun x y ↦ f x y + g x y) :=
  ⟨hf.isCrossingKernel.add hg, fun _ _ _ _ hyx hba ↦ by
    linarith [hf.strictCrossing hyx hba, hg.crossing hyx.le hba.le]⟩

/-- Positive scalar multiplication preserves `IsStrictCrossingKernel`. -/
theorem IsStrictCrossingKernel.smul_pos {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f) {c : ℝ}
    (hc : 0 < c) : IsStrictCrossingKernel (fun x y ↦ c * f x y) :=
  ⟨hf.isCrossingKernel.smul_nonneg hc.le, fun _ _ _ _ hyx hba ↦ by
    have := mul_lt_mul_of_pos_left (hf.strictCrossing hyx hba) hc; linarith⟩

/-- Product of a monotone function `g : ℕ → ℝ` is a crossing kernel. -/
theorem isCrossingKernel_monotone_mul {g : ℕ → ℝ} (hg : Monotone g) :
    IsCrossingKernel (fun x y ↦ g x * g y) := ⟨fun _ _ ↦ mul_comm _ _, fun _ _ _ _ hyx hba ↦ by
  have := sub_nonneg.mpr (hg hyx); have := sub_nonneg.mpr (hg hba); nlinarith⟩

/-- Product of a strictly monotone function `g : ℕ → ℝ` is a strict crossing kernel. -/
theorem isStrictCrossingKernel_strictMono_mul {g : ℕ → ℝ} (hg : StrictMono g) :
    IsStrictCrossingKernel (fun x y ↦ g x * g y) :=
  ⟨isCrossingKernel_monotone_mul hg.monotone, fun _ _ _ _ hyx hba ↦ by
    have := sub_pos.mpr (hg hyx); have := sub_pos.mpr (hg hba); nlinarith⟩

/-- Product `(w x : ℝ) * (w y : ℝ)` of a monotone `w : ℕ → ℕ` is a crossing kernel. -/
theorem isCrossingKernel_nat_mul {w : ℕ → ℕ} (hw : Monotone w) :
    IsCrossingKernel (fun x y : ℕ ↦ (w x : ℝ) * (w y : ℝ)) :=
  isCrossingKernel_monotone_mul (fun _ _ h ↦ Nat.cast_le.mpr (hw h))

/-- The multiplicative Zagreb kernel `(x : ℝ) * (y : ℝ)` is a strict crossing kernel. -/
theorem isStrictCrossingKernel_mul : IsStrictCrossingKernel (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ)) :=
  isStrictCrossingKernel_strictMono_mul Nat.strictMono_cast
end CrossingKernels

/-! ### 3. Tree-Preserving Edge Switches -/

section TreeSwitch
variable {V : Type*}

/-- The **tree switch** of `T` along `(x, y, u, v)` replaces `s(x, u)` and `s(y, v)` by
`s(x, v)` and `s(y, u)`. -/
def treeSwitch (T : SimpleGraph V) (x y u v : V) : SimpleGraph V :=
  (T.deleteEdges {s(x, u), s(y, v)}) ⊔ SimpleGraph.edge x v ⊔ SimpleGraph.edge y u

/-- Definitional unfolding of `SimpleGraph.treeSwitch`. -/
theorem treeSwitch_def (T : SimpleGraph V) (x y u v : V) : T.treeSwitch x y u v =
    (T.deleteEdges {s(x, u), s(y, v)}) ⊔ SimpleGraph.edge x v ⊔ SimpleGraph.edge y u := rfl

/-- Symmetry of `SimpleGraph.treeSwitch` under swapping `(x, u)` and `(y, v)`. -/
theorem treeSwitch_symm (T : SimpleGraph V) (x y u v : V) :
    T.treeSwitch x y u v = T.treeSwitch y x v u := by
  rw [treeSwitch_def, treeSwitch_def, Set.pair_comm, sup_assoc,
    sup_comm (SimpleGraph.edge x v) (SimpleGraph.edge y u), ← sup_assoc]

/-- Adjacency characterization for `SimpleGraph.treeSwitch`. -/
@[simp, grind =] theorem treeSwitch_adj (T : SimpleGraph V) (x y u v a b : V) :
    (T.treeSwitch x y u v).Adj a b ↔ (T.Adj a b ∧ s(a, b) ≠ s(x, u) ∧ s(a, b) ≠ s(y, v)) ∨
      (SimpleGraph.edge x v).Adj a b ∨ (SimpleGraph.edge y u).Adj a b := by
  simp only [treeSwitch_def, sup_adj, deleteEdges_adj, Set.mem_insert_iff,
    Set.mem_singleton_iff, not_or, or_assoc]

/-- Decidability of adjacency in `T.treeSwitch x y u v`. -/
instance instDecidableRelTreeSwitchAdj (T : SimpleGraph V) [DecidableEq V] [DecidableRel T.Adj]
    (x y u v : V) : DecidableRel (T.treeSwitch x y u v).Adj := fun a b ↦
  decidable_of_iff ((T.Adj a b ∧ s(a, b) ≠ s(x, u) ∧ s(a, b) ≠ s(y, v)) ∨
    (SimpleGraph.edge x v).Adj a b ∨ (SimpleGraph.edge y u).Adj a b)
    (T.treeSwitch_adj x y u v a b).symm

/-- Switch-validity condition on a tree `hT`: `x ≠ y`, `T.Adj x u` with `u` off `uniquePath x y`,
and `T.Adj y v` with `v` off `uniquePath x y`. -/
def IsTree.Switchable {T : SimpleGraph V} (hT : T.IsTree) (x y u v : V) : Prop :=
  x ≠ y ∧ T.Adj x u ∧ u ∉ (hT.uniquePath x y).support ∧
    T.Adj y v ∧ v ∉ (hT.uniquePath x y).support

/-- Definitional unfolding of `SimpleGraph.IsTree.Switchable`. -/
theorem IsTree.switchable_def {T : SimpleGraph V} (hT : T.IsTree) (x y u v : V) :
    hT.Switchable x y u v ↔ x ≠ y ∧ T.Adj x u ∧ u ∉ (hT.uniquePath x y).support ∧
      T.Adj y v ∧ v ∉ (hT.uniquePath x y).support := Iff.rfl

/-- Simplification equivalence for `SimpleGraph.IsTree.Switchable`. -/
@[simp, grind =] theorem IsTree.switchable_iff {T : SimpleGraph V} (hT : T.IsTree) (x y u v : V) :
    hT.Switchable x y u v ↔ x ≠ y ∧ T.Adj x u ∧ u ∉ (hT.uniquePath x y).support ∧
      T.Adj y v ∧ v ∉ (hT.uniquePath x y).support := Iff.rfl

/-- Symmetry of `IsTree.Switchable` under swapping `(x, u)` and `(y, v)`. -/
theorem IsTree.Switchable.symm {T : SimpleGraph V} {hT : T.IsTree} {x y u v : V}
    (hs : hT.Switchable x y u v) : hT.Switchable y x v u := by
  rcases hs with ⟨hxy, hxu, hu, hyv, hv⟩
  refine ⟨hxy.symm, hyv, ?_, hxu, ?_⟩ <;>
    rwa [← hT.uniquePath_reverse x y, Walk.support_reverse, List.mem_reverse]

private lemma two_step_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree) {a b w : V}
    (hab : a ≠ b) (haw : T.Adj a w) (hbw : T.Adj b w) : w ∈ (hT.uniquePath a b).support := by
  let q : T.Walk a b := Walk.cons haw (Walk.cons hbw.symm Walk.nil)
  have hq : q.IsPath := Walk.IsPath.cons
    (Walk.IsPath.cons Walk.IsPath.nil (by simp [hbw.ne.symm])) (by simp [haw.ne, hab])
  rw [← hT.uniquePath_eq_of_isPath hq]; simp [q]

section SwitchableConsequences
variable {T : SimpleGraph V} {hT : T.IsTree} {x y u v : V}
/-- In a valid switch, `u ≠ y`. -/
theorem IsTree.Switchable.u_ne_y (hs : hT.Switchable x y u v) : u ≠ y :=
  fun h ↦ hs.2.2.1 (h ▸ (hT.uniquePath x y).end_mem_support)

/-- In a valid switch, `v ≠ x`. -/
theorem IsTree.Switchable.v_ne_x (hs : hT.Switchable x y u v) : v ≠ x := hs.symm.u_ne_y

/-- In a valid switch, `u ≠ v`. -/
theorem IsTree.Switchable.u_ne_v (hs : hT.Switchable x y u v) : u ≠ v :=
  fun huv ↦ hs.2.2.1 (two_step_mem_uniquePath hT hs.1 hs.2.1 (huv ▸ hs.2.2.2.1))

/-- In a valid switch, `x ≠ v`. -/
theorem IsTree.Switchable.x_ne_v (hs : hT.Switchable x y u v) : x ≠ v := hs.v_ne_x.symm

/-- In a valid switch, `y ≠ u`. -/
theorem IsTree.Switchable.y_ne_u (hs : hT.Switchable x y u v) : y ≠ u := hs.u_ne_y.symm

/-- In a valid switch, `s(x, u) ≠ s(y, v)`. -/
theorem IsTree.Switchable.pair_ne_pair (hs : hT.Switchable x y u v) : s(x, u) ≠ s(y, v) := by
  intro h; exact (Sym2.eq_iff.mp h).elim (fun h' ↦ hs.1 h'.1) (fun h' ↦ hs.x_ne_v h'.1)

/-- In a valid switch, `¬T.Adj x v`. -/
theorem IsTree.Switchable.not_adj_left (hs : hT.Switchable x y u v) : ¬T.Adj x v :=
  fun hxv ↦ hs.2.2.2.2 (two_step_mem_uniquePath hT hs.1 hxv hs.2.2.2.1)

/-- In a valid switch, `¬T.Adj y u`. -/
theorem IsTree.Switchable.not_adj_right (hs : hT.Switchable x y u v) : ¬T.Adj y u :=
  hs.symm.not_adj_left

/-- In a valid switch, `s(x, v) ≠ s(y, u)`. -/
theorem IsTree.Switchable.new_pair_ne (hs : hT.Switchable x y u v) : s(x, v) ≠ s(y, u) := by
  intro h; exact (Sym2.eq_iff.mp h).elim (fun h' ↦ hs.1 h'.1) (fun h' ↦ hs.2.2.2.1.ne.symm h'.2)

/-- In a valid switch, `s(x, v) ∉ T.edgeSet`. -/
theorem IsTree.Switchable.new_left_notMem_edgeSet (hs : hT.Switchable x y u v) :
    s(x, v) ∉ T.edgeSet := hs.not_adj_left

/-- In a valid switch, `s(y, u) ∉ T.edgeSet`. -/
theorem IsTree.Switchable.new_right_notMem_edgeSet (hs : hT.Switchable x y u v) :
    s(y, u) ∉ T.edgeSet := hs.not_adj_right
end SwitchableConsequences

private lemma splitSide_boundary_mem_uniquePath {T : SimpleGraph V} (hT : T.IsTree)
    {a b c w : V} (hab : T.Adj a b) (hw : w ∈ hT.splitSide b a) (hc : c ∉ hT.splitSide b a) :
    a ∈ (hT.uniquePath c w).support := by
  obtain ⟨d, hd, hfst, _⟩ := (hT.uniquePath w c).exists_boundary_dart (hT.splitSide b a) hw hc
  have hnot : d.snd ∈ hT.splitSide a b := by rwa [← hT.compl_splitSide hab.symm]
  have heq := (hT.eq_endpoints_of_adj_of_mem_splitSide hab.symm d.adj hfst hnot).2
  have hsnd : d.snd ∈ (hT.uniquePath w c).support :=
    Walk.snd_mem_support_of_mem_edges _ (List.mem_map_of_mem hd)
  rw [← heq]; rwa [← hT.uniquePath_reverse c w, Walk.support_reverse, List.mem_reverse] at hsnd

private lemma IsTree.Switchable.disjoint_splitSide {T : SimpleGraph V} {hT : T.IsTree}
    {x y u v : V} (hs : hT.Switchable x y u v) :
    Disjoint (hT.splitSide u x) (hT.splitSide v y) := by
  rw [Set.disjoint_left]; intro w hwu hwv
  have hx_not : x ∉ hT.splitSide v y := by
    simpa [IsTree.splitSide_def, IsTree.mem_sector_iff, IsTree.isAncestor_def] using hs.symm.2.2.1
  have h1 := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (splitSide_boundary_mem_uniquePath hT hs.2.1 hwu hs.2.2.1)
  have := hT.dist_add_dist_eq_of_mem_uniquePath_support
    (splitSide_boundary_mem_uniquePath hT hs.2.2.2.1 hwv hx_not)
  have := hT.connected.pos_dist_of_ne hs.1; rw [T.dist_comm (u := y)] at h1; omega

private lemma IsTree.Switchable.reachable_deleteEdges_of_mem_left {T : SimpleGraph V}
    {hT : T.IsTree} {x y u v : V} (hs : hT.Switchable x y u v) {z : V}
    (hz : z ∈ hT.splitSide u x) : (T.deleteEdges {s(x, u), s(y, v)}).Reachable u z := by
  have hsub : ∀ a ∈ (hT.uniquePath u z).support, a ∈ hT.splitSide u x := fun a ha ↦ by
    have := hT.isAncestor_iff_dist_add_dist_eq.mp hz
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support ha
    have := hT.connected.dist_triangle (u := x) (v := a) (w := z)
    have := hT.connected.dist_triangle (u := x) (v := u) (w := a)
    exact hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
  refine ⟨(hT.uniquePath u z).transfer _ fun e he ↦ ?_⟩
  simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨(hT.uniquePath u z).edges_subset_edgeSet he, ?_, ?_⟩
  · rintro rfl
    exact hT.notMem_splitSide_of_adj hs.2.1.symm (hsub x (Walk.fst_mem_support_of_mem_edges _ he))
  · rintro rfl; exact Set.disjoint_left.mp hs.disjoint_splitSide
      (hsub v (Walk.snd_mem_support_of_mem_edges _ he)) (hT.self_mem_splitSide v y)

private lemma IsTree.Switchable.reachable_deleteEdges_of_notMem_sides {T : SimpleGraph V}
    {hT : T.IsTree} {x y u v : V} (hs : hT.Switchable x y u v) {z : V}
    (hzu : z ∉ hT.splitSide u x) (hzv : z ∉ hT.splitSide v y) :
    (T.deleteEdges {s(x, u), s(y, v)}).Reachable x z := by
  have hx_not : x ∉ hT.splitSide v y := by
    simpa [IsTree.splitSide_def, IsTree.mem_sector_iff, IsTree.isAncestor_def] using hs.symm.2.2.1
  have hv_not : v ∉ (hT.uniquePath x z).support := fun h ↦ by
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support h
    have := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (splitSide_boundary_mem_uniquePath hT hs.2.2.2.1 (hT.self_mem_splitSide v y) hx_not)
    have hvz := hT.dist_add_dist_eq_of_mem_uniquePath_support
      (splitSide_boundary_mem_uniquePath hT hs.2.2.2.1 (hT.self_mem_splitSide v y) hzv)
    have := hT.connected.dist_triangle (u := x) (v := y) (w := z)
    have : T.dist y v = 1 := dist_eq_one_iff_adj.mpr hs.2.2.2.1
    rw [T.dist_comm (u := z) (v := v), T.dist_comm (u := z) (v := y)] at hvz; omega
  refine ⟨(hT.uniquePath x z).transfer _ fun e he ↦ ?_⟩
  simp only [edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  refine ⟨(hT.uniquePath x z).edges_subset_edgeSet he, ?_, ?_⟩
  · rintro rfl; exact hzu (Walk.snd_mem_support_of_mem_edges _ he)
  · rintro rfl; exact hv_not (Walk.snd_mem_support_of_mem_edges _ he)

private lemma mem_set_iff_of_walk {K : SimpleGraph V} {S : Set V}
    (hstep : ∀ ⦃a b : V⦄, K.Adj a b → (a ∈ S ↔ b ∈ S)) {a b : V} (h : K.Reachable a b) :
    a ∈ S ↔ b ∈ S := by
  obtain ⟨q⟩ := h; induction q with | nil => exact Iff.rfl | cons h _ ih => exact (hstep h).trans ih

private lemma splitSide_step_invariant {T : SimpleGraph V} (hT : T.IsTree) {p q a b : V}
    (hpq : T.Adj p q) (ht : T.Adj a b) (hne : s(a, b) ≠ s(p, q)) :
    a ∈ hT.splitSide q p ↔ b ∈ hT.splitSide q p := by
  refine ⟨fun ha ↦ ?_, fun hb ↦ ?_⟩ <;> by_contra hnot
  · have heq := hT.eq_endpoints_of_adj_of_mem_splitSide hpq.symm ht ha
      (by rwa [← hT.compl_splitSide hpq.symm])
    exact hne (by simp [heq.1, heq.2, Sym2.eq_swap])
  · have heq := hT.eq_endpoints_of_adj_of_mem_splitSide hpq.symm ht.symm hb
      (by rwa [← hT.compl_splitSide hpq.symm])
    exact hne (by simp [heq.1, heq.2])

private lemma IsTree.Switchable.not_reachable_deleteEdges {T : SimpleGraph V}
    {hT : T.IsTree} {x y u v : V} (hs : hT.Switchable x y u v) :
    ¬(T.deleteEdges {s(x, u), s(y, v)}).Reachable x v := fun h ↦ by
  have hinv := mem_set_iff_of_walk (S := hT.splitSide v y) (fun {a b} hab ↦ by
    rw [deleteEdges_adj] at hab
    exact splitSide_step_invariant hT hs.2.2.2.1 hab.1 (fun he ↦ hab.2 (by simp [he]))) h
  have hx : x ∉ hT.splitSide v y := by
    simpa [IsTree.splitSide_def, IsTree.mem_sector_iff, IsTree.isAncestor_def] using hs.symm.2.2.1
  exact hx (hinv.mpr (hT.self_mem_splitSide v y))

private lemma IsTree.Switchable.not_reachable_sup_edge {T : SimpleGraph V}
    {hT : T.IsTree} {x y u v : V} (hs : hT.Switchable x y u v) :
    ¬(T.deleteEdges {s(x, u), s(y, v)} ⊔ SimpleGraph.edge x v).Reachable y u := fun h ↦ by
  have hv : v ∉ hT.splitSide u x :=
    Set.disjoint_right.mp hs.disjoint_splitSide (hT.self_mem_splitSide v y)
  have hx : x ∉ hT.splitSide u x := hT.notMem_splitSide_of_adj hs.2.1.symm
  have hinv := mem_set_iff_of_walk (S := hT.splitSide u x) (fun {a b} hab ↦ by
    rw [sup_adj, deleteEdges_adj, edge_adj] at hab
    rcases hab with ⟨ht, hne⟩ | ⟨hxv, -⟩
    · exact splitSide_step_invariant hT hs.2.1 ht (fun he ↦ hne (by simp [he]))
    · rcases hxv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hx, hv]) h
  exact hs.2.2.1 (hinv.mpr (hT.self_mem_splitSide u x))

/-- Performing a valid tree switch yields a tree. -/
theorem isTree_treeSwitch {T : SimpleGraph V} (hT : T.IsTree) {x y u v : V}
    (hxy : x ≠ y) (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support)
    (hyv : T.Adj y v) (hv : v ∉ (hT.uniquePath x y).support) : (T.treeSwitch x y u v).IsTree := by
  have hs : hT.Switchable x y u v := ⟨hxy, hxu, hu, hyv, hv⟩
  let D := T.deleteEdges {s(x, u), s(y, v)}; let T' := T.treeSwitch x y u v
  have hDT' : D ≤ T' := le_sup_left.trans le_sup_left
  have hxy_r : T'.Reachable x y :=
    (hs.reachable_deleteEdges_of_notMem_sides hu (hT.notMem_splitSide_of_adj hyv.symm)).mono hDT'
  have hxv_r : T'.Reachable x v := Adj.reachable <| (T.treeSwitch_adj x y u v x v).mpr
    (Or.inr (Or.inl ((edge_adj x v x v).mpr ⟨Or.inl ⟨rfl, rfl⟩, hs.x_ne_v⟩)))
  have hyu_r : T'.Reachable y u := Adj.reachable <| (T.treeSwitch_adj x y u v y u).mpr
    (Or.inr (Or.inr ((edge_adj y u y u).mpr ⟨Or.inl ⟨rfl, rfl⟩, hs.y_ne_u⟩)))
  have hreach_x : ∀ z : V, T'.Reachable x z := fun z ↦ by
    by_cases hzu : z ∈ hT.splitSide u x
    · exact hxy_r.trans (hyu_r.trans ((hs.reachable_deleteEdges_of_mem_left hzu).mono hDT'))
    · by_cases hzv : z ∈ hT.splitSide v y
      · refine hxv_r.trans ((hs.symm.reachable_deleteEdges_of_mem_left hzv).mono ?_)
        change T.deleteEdges {s(y, v), s(x, u)} ≤ T.treeSwitch x y u v
        rw [T.treeSwitch_symm]; exact le_sup_left.trans le_sup_left
      · exact (hs.reachable_deleteEdges_of_notMem_sides hzu hzv).mono hDT'
  exact ⟨(connected_iff _).mpr ⟨fun a b ↦ (hreach_x a).symm.trans (hreach_x b), ⟨x⟩⟩,
    ((hT.isAcyclic.anti (T.deleteEdges_le _)).sup_edge_of_not_reachable
      hs.not_reachable_deleteEdges).sup_edge_of_not_reachable hs.not_reachable_sup_edge⟩

/-- Valid-switch dot-notation version of `SimpleGraph.isTree_treeSwitch`. -/
theorem IsTree.Switchable.isTree_treeSwitch {T : SimpleGraph V} {hT : T.IsTree}
    {x y u v : V} (hs : hT.Switchable x y u v) : (T.treeSwitch x y u v).IsTree :=
  SimpleGraph.isTree_treeSwitch hT hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2

private lemma treeSwitch_adj_left_iff {T : SimpleGraph V} {hT : T.IsTree} {x y u v : V}
    (hs : hT.Switchable x y u v) (w : V) :
    (T.treeSwitch x y u v).Adj x w ↔ (T.Adj x w ∧ w ≠ u) ∨ w = v := by
  have := hs.1; have := hs.2.1.ne; have hxv := hs.x_ne_v
  simp only [T.treeSwitch_adj, edge_adj, ne_eq, Sym2.eq_iff, true_and]
  constructor
  · rintro (⟨hadj, h1, -⟩ | ⟨hw | ⟨h, _⟩, -⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, -⟩)
    · exact Or.inl ⟨hadj, fun hwu ↦ h1 (Or.inl hwu)⟩
    · exact Or.inr hw
    all_goals contradiction
  · rintro (⟨hadj, hwu⟩ | rfl)
    · refine Or.inl ⟨hadj, ?_, ?_⟩
      · rintro (rfl | ⟨h, _⟩) <;> contradiction
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
    · exact Or.inr (Or.inl ⟨Or.inl rfl, hxv⟩)

private lemma treeSwitch_adj_left_leaf_iff {T : SimpleGraph V} {hT : T.IsTree} {x y u v : V}
    (hs : hT.Switchable x y u v) (w : V) :
    (T.treeSwitch x y u v).Adj u w ↔ (T.Adj u w ∧ w ≠ x) ∨ w = y := by
  have := hs.2.1.ne.symm; have huy := hs.u_ne_y; have := hs.u_ne_v
  simp only [T.treeSwitch_adj, edge_adj, ne_eq, Sym2.eq_iff, true_and]
  constructor
  · rintro (⟨hadj, h1, -⟩ | ⟨⟨h, _⟩ | ⟨h, _⟩, -⟩ | ⟨⟨h, _⟩ | hw, -⟩)
    · exact Or.inl ⟨hadj, fun hwx ↦ h1 (Or.inr hwx)⟩
    all_goals first | contradiction | exact Or.inr hw
  · rintro (⟨hadj, hwx⟩ | rfl)
    · refine Or.inl ⟨hadj, ?_, ?_⟩
      · rintro (⟨h, _⟩ | rfl) <;> contradiction
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> contradiction
    · exact Or.inr (Or.inr ⟨Or.inr rfl, huy⟩)

section FiniteTreeSwitch
variable [Fintype V]

private lemma card_neighborFinset_insert_erase {G G' : SimpleGraph V}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] {z a b : V} (ha : G.Adj z a) (hb : ¬G.Adj z b)
    (hspec : ∀ w : V, G'.Adj z w ↔ (G.Adj z w ∧ w ≠ a) ∨ w = b) : G'.degree z = G.degree z := by
  classical
  rw [← G'.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  have hset : G'.neighborFinset z = insert b ((G.neighborFinset z).erase a) := by
    ext w; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_erase, hspec]; tauto
  have hnb : b ∉ (G.neighborFinset z).erase a := fun hmem ↦
    hb ((mem_neighborFinset G z b).mp (Finset.mem_erase.mp hmem).2)
  rw [hset, Finset.card_insert_of_notMem hnb,
    Finset.card_erase_add_one ((mem_neighborFinset G z a).mpr ha)]

/-- A valid tree switch preserves every vertex degree. -/
theorem degree_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj] {x y u v : V}
    [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u)
    (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) (z : V) :
    (T.treeSwitch x y u v).degree z = T.degree z := by
  have hs : hT.Switchable x y u v := ⟨hxy, hxu, hu, hyv, hv⟩
  by_cases hzx : z = x
  · rw [hzx]; exact card_neighborFinset_insert_erase hxu hs.not_adj_left
      (treeSwitch_adj_left_iff hs)
  by_cases hzy : z = y
  · rw [hzy]; refine card_neighborFinset_insert_erase hyv hs.symm.not_adj_left fun w ↦ ?_
    rw [T.treeSwitch_symm]; exact treeSwitch_adj_left_iff hs.symm w
  by_cases hzu : z = u
  · rw [hzu]; refine card_neighborFinset_insert_erase hxu.symm (fun h ↦ hs.not_adj_right h.symm)
      (treeSwitch_adj_left_leaf_iff hs)
  by_cases hzv : z = v
  · rw [hzv]; refine card_neighborFinset_insert_erase hyv.symm
      (fun h ↦ hs.symm.not_adj_right h.symm) fun w ↦ ?_
    rw [T.treeSwitch_symm]; exact treeSwitch_adj_left_leaf_iff hs.symm w
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]; congr 1; ext w
  simp only [mem_neighborFinset, T.treeSwitch_adj, edge_adj, ne_eq, Sym2.eq_iff]
  constructor
  · rintro (⟨hadj, -⟩ | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩ | ⟨⟨h, -⟩ | ⟨h, -⟩, -⟩) <;> first
      | exact hadj | exact (hzx h).elim | exact (hzv h).elim
      | exact (hzy h).elim | exact (hzu h).elim
  · intro hadj; refine Or.inl ⟨hadj, ?_, ?_⟩
    · exact fun hc ↦ hc.elim (fun h ↦ hzx h.1) (fun h ↦ hzu h.1)
    · exact fun hc ↦ hc.elim (fun h ↦ hzy h.1) (fun h ↦ hzv h.1)

/-- Valid-switch dot-notation version of `SimpleGraph.degree_treeSwitch`. -/
theorem IsTree.Switchable.degree_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] {hT : T.IsTree}
    (hs : hT.Switchable x y u v) (z : V) : (T.treeSwitch x y u v).degree z = T.degree z :=
  SimpleGraph.degree_treeSwitch hT hs.1 hs.2.1 hs.2.2.1 hs.2.2.2.1 hs.2.2.2.2 z

/-- A valid tree switch preserves `SameDegreeSeq`. -/
theorem IsTree.Switchable.sameDegreeSeq_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] {hT : T.IsTree}
    (hs : hT.Switchable x y u v) : (T.treeSwitch x y u v).SameDegreeSeq T :=
  ⟨Equiv.refl V, fun z ↦ hs.degree_treeSwitch z⟩

/-- A valid tree switch preserves `HasInternalDegSeq`. -/
theorem IsTree.Switchable.hasInternalDegSeq_treeSwitch_iff {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] {hT : T.IsTree}
    (hs : hT.Switchable x y u v) (d : List ℕ) :
    (T.treeSwitch x y u v).HasInternalDegSeq d ↔ T.HasInternalDegSeq d :=
  hs.sameDegreeSeq_treeSwitch.hasInternalDegSeq_iff d

private lemma edgeFinset_treeSwitch [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] {hT : T.IsTree}
    (hs : hT.Switchable x y u v) : (T.treeSwitch x y u v).edgeFinset =
      insert s(y, u) (insert s(x, v) ((T.edgeFinset.erase s(x, u)).erase s(y, v))) := by
  ext e; induction e using Sym2.ind with | _ a b =>
  simp only [mem_edgeFinset, mem_edgeSet, T.treeSwitch_adj, edge_adj, Sym2.eq_iff,
    Finset.mem_insert, Finset.mem_erase, ne_eq]
  constructor
  · rintro (⟨hadj, h1, h2⟩ | ⟨h3, -⟩ | ⟨h4, -⟩)
    · exact Or.inr (Or.inr ⟨h2, h1, hadj⟩)
    · exact Or.inr (Or.inl h3)
    · exact Or.inl h4
  · rintro (h | h | ⟨h2, h1, hadj⟩)
    · refine Or.inr (Or.inr ⟨h, fun hab ↦ ?_⟩); subst hab
      exact h.elim (fun ⟨rfl, h'⟩ ↦ hs.y_ne_u h') (fun ⟨rfl, h'⟩ ↦ hs.u_ne_y h')
    · refine Or.inr (Or.inl ⟨h, fun hab ↦ ?_⟩); subst hab
      exact h.elim (fun ⟨rfl, h'⟩ ↦ hs.x_ne_v h') (fun ⟨rfl, h'⟩ ↦ hs.v_ne_x h')
    · exact Or.inl ⟨hadj, h1, h2⟩

/-- Edge-weight sum identity for `SimpleGraph.treeSwitch` (additive balance form). -/
theorem edgeWeightSum_treeSwitch_add {T : SimpleGraph V} [DecidableRel T.Adj] {x y u v : V}
    [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u)
    (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) (φ : V → V → ℝ) (hφ : ∀ a b, φ a b = φ b a) :
    (T.treeSwitch x y u v).symEdgeWeightSum φ hφ + (φ x u + φ y v) =
      T.symEdgeWeightSum φ hφ + (φ x v + φ y u) := by
  classical
  have hs : hT.Switchable x y u v := ⟨hxy, hxu, hu, hyv, hv⟩
  let g : Sym2 V → ℝ := Sym2.lift ⟨φ, hφ⟩
  let R := (T.edgeFinset.erase s(x, u)).erase s(y, v)
  have hmem_xu : s(x, u) ∈ T.edgeFinset := T.mem_edgeFinset.mpr hxu
  have hmem_yv : s(y, v) ∈ T.edgeFinset.erase s(x, u) :=
    Finset.mem_erase.mpr ⟨hs.pair_ne_pair.symm, T.mem_edgeFinset.mpr hyv⟩
  have hsum_T : T.symEdgeWeightSum φ hφ = g s(x, u) + g s(y, v) + ∑ e ∈ R, g e := by
    rw [edgeWeightSum_def, ← Finset.add_sum_erase T.edgeFinset g hmem_xu,
      ← Finset.add_sum_erase (T.edgeFinset.erase s(x, u)) g hmem_yv]; ring
  have hxv_not : s(x, v) ∉ R := fun h ↦
    hs.not_adj_left (T.mem_edgeFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))
  have hyu_not : s(y, u) ∉ insert s(x, v) R := by
    rw [Finset.mem_insert, not_or]; exact ⟨hs.new_pair_ne.symm, fun h ↦ hs.not_adj_right
      (T.mem_edgeFinset.mp (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)))⟩
  have hsum_T' : (T.treeSwitch x y u v).symEdgeWeightSum φ hφ =
      g s(x, v) + g s(y, u) + ∑ e ∈ R, g e := by
    rw [edgeWeightSum_def, edgeFinset_treeSwitch hs, Finset.sum_insert hyu_not,
      Finset.sum_insert hxv_not]
    change g s(y, u) + (g s(x, v) + ∑ e ∈ R, g e) = g s(x, v) + g s(y, u) + ∑ e ∈ R, g e; ring
  have : g s(x, u) = φ x u ∧ g s(y, v) = φ y v ∧ g s(x, v) = φ x v ∧ g s(y, u) = φ y u :=
    ⟨rfl, rfl, rfl, rfl⟩
  linarith

/-- Edge-weight sum difference identity for `SimpleGraph.treeSwitch`. -/
theorem edgeWeightSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj] {x y u v : V}
    [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u)
    (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) (φ : V → V → ℝ) (hφ : ∀ a b, φ a b = φ b a) :
    (T.treeSwitch x y u v).symEdgeWeightSum φ hφ - T.symEdgeWeightSum φ hφ =
      φ x v + φ y u - (φ x u + φ y v) := by
  linarith [edgeWeightSum_treeSwitch_add hT hxy hxu hu hyv hv φ hφ]

/-- Edge-degree sum balance identity for `SimpleGraph.treeSwitch`. -/
theorem edgeDegreeSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj] {x y u v : V}
    [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y) (hxu : T.Adj x u)
    (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, f a b = f b a) :
    (T.treeSwitch x y u v).edgeDegreeSum f hf +
        (f (T.degree x) (T.degree u) + f (T.degree y) (T.degree v)) =
      T.edgeDegreeSum f hf + (f (T.degree x) (T.degree v) + f (T.degree y) (T.degree u)) := by
  have hdeg := degree_treeSwitch hT hxy hxu hu hyv hv
  have hcongr : (T.treeSwitch x y u v).edgeDegreeSum f hf = (T.treeSwitch x y u v).symEdgeWeightSum
      (fun a b ↦ f (T.degree a) (T.degree b)) (fun _ _ ↦ hf _ _) := by
    rw [edgeDegreeSum_def]
    exact (T.treeSwitch x y u v).edgeWeightSum_congr _ _ fun a b _ ↦ by rw [hdeg a, hdeg b]
  rw [hcongr, edgeDegreeSum_def]
  exact edgeWeightSum_treeSwitch_add hT hxy hxu hu hyv hv
    (fun a b ↦ f (T.degree a) (T.degree b)) (fun _ _ ↦ hf _ _)

/-- Crossing-kernel monotonicity (nondecreasing) for `edgeDegreeSum` under `treeSwitch`. -/
theorem edgeDegreeSum_le_edgeDegreeSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    (hdx : T.degree y ≤ T.degree x) (hdu : T.degree u ≤ T.degree v) :
    T.edgeDegreeSum f hf.symm ≤ (T.treeSwitch x y u v).edgeDegreeSum f hf.symm := by
  linarith [edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv f hf.symm, hf.crossing hdx hdu]

/-- Crossing-kernel monotonicity (nonincreasing) for `edgeDegreeSum` under `treeSwitch`. -/
theorem edgeDegreeSum_treeSwitch_le_edgeDegreeSum {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    (hdx : T.degree y ≤ T.degree x) (hdv : T.degree v ≤ T.degree u) :
    (T.treeSwitch x y u v).edgeDegreeSum f hf.symm ≤ T.edgeDegreeSum f hf.symm := by
  linarith [edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv f hf.symm, hf.crossing hdx hdv]

/-- Strict crossing-kernel monotonicity (increasing) for `edgeDegreeSum` under `treeSwitch`. -/
theorem edgeDegreeSum_lt_edgeDegreeSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    (hdx : T.degree y < T.degree x) (hdu : T.degree u < T.degree v) :
    T.edgeDegreeSum f hf.symm < (T.treeSwitch x y u v).edgeDegreeSum f hf.symm := by
  linarith [edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv f hf.symm, hf.strictCrossing hdx hdu]

/-- Strict crossing-kernel monotonicity (decreasing) for `edgeDegreeSum` under `treeSwitch`. -/
theorem edgeDegreeSum_treeSwitch_lt_edgeDegreeSum {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    (hdx : T.degree y < T.degree x) (hdv : T.degree v < T.degree u) :
    (T.treeSwitch x y u v).edgeDegreeSum f hf.symm < T.edgeDegreeSum f hf.symm := by
  linarith [edgeDegreeSum_treeSwitch hT hxy hxu hu hyv hv f hf.symm, hf.strictCrossing hdx hdv]

/-- Crossing-kernel monotonicity (nondecreasing) for vertex-weighted `symEdgeWeightSum`. -/
theorem edgeWeightSum_le_edgeWeightSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    (w : V → ℕ) (hwx : w y ≤ w x) (hwu : w u ≤ w v) :
    T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
      (T.treeSwitch x y u v).symEdgeWeightSum
        (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  linarith [edgeWeightSum_treeSwitch hT hxy hxu hu hyv hv
    (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _), hf.crossing hwx hwu]

/-- Crossing-kernel monotonicity (nonincreasing) for vertex-weighted `symEdgeWeightSum`. -/
theorem edgeWeightSum_treeSwitch_le_edgeWeightSum {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsCrossingKernel f)
    (w : V → ℕ) (hwx : w y ≤ w x) (hwv : w v ≤ w u) :
    (T.treeSwitch x y u v).symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) ≤
      T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  linarith [edgeWeightSum_treeSwitch hT hxy hxu hu hyv hv
    (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _), hf.crossing hwx hwv]

/-- Strict crossing-kernel monotonicity (increasing) for vertex-weighted `symEdgeWeightSum`. -/
theorem edgeWeightSum_lt_edgeWeightSum_treeSwitch {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    (w : V → ℕ) (hwx : w y < w x) (hwu : w u < w v) :
    T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) <
      (T.treeSwitch x y u v).symEdgeWeightSum
        (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  linarith [edgeWeightSum_treeSwitch hT hxy hxu hu hyv hv
    (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _), hf.strictCrossing hwx hwu]

/-- Strict crossing-kernel monotonicity (decreasing) for vertex-weighted `symEdgeWeightSum`. -/
theorem edgeWeightSum_treeSwitch_lt_edgeWeightSum {T : SimpleGraph V} [DecidableRel T.Adj]
    {x y u v : V} [DecidableRel (T.treeSwitch x y u v).Adj] (hT : T.IsTree) (hxy : x ≠ y)
    (hxu : T.Adj x u) (hu : u ∉ (hT.uniquePath x y).support) (hyv : T.Adj y v)
    (hv : v ∉ (hT.uniquePath x y).support) {f : ℕ → ℕ → ℝ} (hf : IsStrictCrossingKernel f)
    (w : V → ℕ) (hwx : w y < w x) (hwv : w v < w u) :
    (T.treeSwitch x y u v).symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) <
      T.symEdgeWeightSum (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _) := by
  linarith [edgeWeightSum_treeSwitch hT hxy hxu hu hyv hv
    (fun a b ↦ f (w a) (w b)) (fun _ _ ↦ hf.symm _ _), hf.strictCrossing hwx hwv]
end FiniteTreeSwitch
end TreeSwitch

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Additive first-Zagreb kernel witness: `IsCrossingKernel` holds, `IsStrictCrossingKernel`
fails. -/
theorem isCrossingKernel_add_not_strict :
    IsCrossingKernel (fun x y : ℕ ↦ (x : ℝ) + (y : ℝ)) ∧
      ¬IsStrictCrossingKernel (fun x y : ℕ ↦ (x : ℝ) + (y : ℝ)) := by
  refine ⟨⟨fun _ _ ↦ add_comm _ _, fun _ _ _ _ _ _ ↦ le_of_eq (by ring)⟩, fun h ↦ ?_⟩
  have hlt := h.strictCrossing (x := 1) (y := 0) (a := 1) (b := 0) Nat.zero_lt_one Nat.zero_lt_one
  norm_num at hlt

/-- Explicit 6-vertex tree on `Fin 6` with internal degree sequence `[3, 2, 2]`. -/
def switchWitnessTree : SimpleGraph (Fin 6) where
  Adj a b := (a = 0 ∧ (b = 1 ∨ b = 2 ∨ b = 3)) ∨ (b = 0 ∧ (a = 1 ∨ a = 2 ∨ a = 3)) ∨
    (a = 1 ∧ b = 4) ∨ (b = 1 ∧ a = 4) ∨ (a = 4 ∧ b = 5) ∨ (b = 4 ∧ a = 5)
  symm := ⟨fun _ _ h ↦ by rcases h with h | h | h | h | h | h <;> tauto⟩
  loopless := ⟨fun x ↦ by fin_cases x <;> decide⟩

/-- Decidability of adjacency in `switchWitnessTree`. -/
instance instDecidableRelSwitchWitnessTreeAdj : DecidableRel switchWitnessTree.Adj :=
  fun _ _ ↦ by dsimp [switchWitnessTree]; infer_instance

/-- `switchWitnessTree` is a tree on `Fin 6`. -/
theorem isTree_switchWitnessTree : switchWitnessTree.IsTree := by
  rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    ← edgeFinset_card]
  refine ⟨(connected_iff _).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, by decide⟩
  have h0 : ∀ v : Fin 6, switchWitnessTree.Reachable 0 v := fun v ↦ by
    fin_cases v <;> try exact Adj.reachable (by decide)
    · exact Reachable.rfl
    · exact (Adj.reachable (v := (1 : Fin 6)) (by decide)).trans (Adj.reachable (by decide))
    · exact (Adj.reachable (v := (1 : Fin 6)) (by decide)).trans
        ((Adj.reachable (v := (4 : Fin 6)) (by decide)).trans (Adj.reachable (by decide)))
  exact (h0 a).symm.trans (h0 b)

/-- Concrete valid switch on `switchWitnessTree` strictly increasing `secondZagrebIndex` from `18`
to `19` while preserving `IsTree` and `HasInternalDegSeq [3, 2, 2]`. -/
theorem switchWitnessTree_valid_switch :
    isTree_switchWitnessTree.Switchable 0 1 2 4 ∧
      (switchWitnessTree.treeSwitch 0 1 2 4).IsTree ∧
      switchWitnessTree.HasInternalDegSeq [3, 2, 2] ∧
      (switchWitnessTree.treeSwitch 0 1 2 4).HasInternalDegSeq [3, 2, 2] ∧
      switchWitnessTree.secondZagrebIndex = 18 ∧
      (switchWitnessTree.treeSwitch 0 1 2 4).secondZagrebIndex = 19 := by
  have hpath : isTree_switchWitnessTree.uniquePath 0 1 = Walk.cons (by decide) Walk.nil :=
    (isTree_switchWitnessTree.uniquePath_eq_of_isPath
      (Walk.IsPath.cons Walk.IsPath.nil (by simp))).symm
  have hs : isTree_switchWitnessTree.Switchable 0 1 2 4 := by
    refine ⟨by decide, by decide, ?_, by decide, ?_⟩ <;> simp [hpath]
  have hd : switchWitnessTree.degree 0 = 3 ∧ switchWitnessTree.degree 1 = 2 ∧
      switchWitnessTree.degree 2 = 1 ∧ switchWitnessTree.degree 3 = 1 ∧
      switchWitnessTree.degree 4 = 2 ∧ switchWitnessTree.degree 5 = 1 := by decide
  have hdeg_s : switchWitnessTree.HasInternalDegSeq [3, 2, 2] := by
    have hfilt : (Finset.univ.filter fun v : Fin 6 ↦ 2 ≤ switchWitnessTree.degree v) =
        {0, 1, 4} := by decide
    rw [hasInternalDegSeq_def, show Finset.univ.val.filter (fun v : Fin 6 ↦
      2 ≤ switchWitnessTree.degree v) = ({0, 1, 4} : Finset (Fin 6)).val from
      congrArg Finset.val hfilt]
    change Multiset.map _ (0 ::ₘ 1 ::ₘ {4}) = _
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.map_singleton, hd.1, hd.2.1,
      hd.2.2.2.2.1]; rfl
  have hm2 : switchWitnessTree.secondZagrebIndex = 18 := by
    have hE : switchWitnessTree.edgeFinset =
        {s(0, 1), s(0, 2), s(0, 3), s(1, 4), s(4, 5)} := by decide
    rw [secondZagrebIndex_def, edgeDegreeSum_def, edgeWeightSum_def, hE]
    norm_num [Sym2.lift_mk]; simp [hd]; norm_num
  have hm2' : (switchWitnessTree.treeSwitch 0 1 2 4).secondZagrebIndex = 19 := by
    have heq := edgeDegreeSum_treeSwitch isTree_switchWitnessTree hs.1 hs.2.1 hs.2.2.1
      hs.2.2.2.1 hs.2.2.2.2 (fun x y : ℕ ↦ (x : ℝ) * (y : ℝ)) (fun _ _ ↦ mul_comm _ _)
    rw [← secondZagrebIndex_def, ← secondZagrebIndex_def, hm2, hd.1, hd.2.1, hd.2.2.1,
      hd.2.2.2.2.1] at heq; norm_num at heq; linarith
  exact ⟨hs, hs.isTree_treeSwitch, hdeg_s,
    (hs.hasInternalDegSeq_treeSwitch_iff [3, 2, 2]).mpr hdeg_s, hm2, hm2'⟩

end Witnesses

end SimpleGraph
