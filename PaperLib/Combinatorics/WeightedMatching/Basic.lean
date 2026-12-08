/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.MatchingEnumeration.Basic
public import TauCeti.Combinatorics.Enumerative.PerfectMatching.Weighted

import Mathlib.Algebra.BigOperators.Fin

/-!
# Weighted Perfect Matchings: Core Definitions and Structural Identities

This module develops edge-weighted perfect matchings and generating functions on finite vertex
types over a commutative semiring `R`:

* Edge finset lemmas and disjoint sums for `TauCeti.PerfectMatching.edgeFinset`:
  `mem_edgeFinset_iff`, `mk_mem_edgeFinset_iff`, `self_mem_edgeFinset`,
  `pairwiseDisjoint_edgeFinset`, `edgeFinset_injective`, and `TauCeti.PerfectMatching.sum`.
* `WeightedGraph.EdgeWeight`: symmetric, zero-diagonal `R`-valued edge weights on `V`, with
  `evalSym2`, `comap`, `sum`, `scale`, `scaleIncident`, `deleteEdge`, `restrictInl`,
  `restrictInr`, `restrictInlSubtype`, `restrictInrSubtype`, and `splitVertex`.
* `WeightedGraph.EdgeWeight.matchingWeight` and `WeightedGraph.EdgeWeight.matchingGenFun`:
  matching weights and the weighted perfect matching generating function
  `∑ μ : TauCeti.PerfectMatching V, ∏ e ∈ μ.edgeFinset, w.evalSym2 e`.
* Structural identities: isomorphism invariance (`matchingGenFun_congr`), disjoint union
  multiplicativity (`matchingGenFun_sum`), odd-cardinality and isolated-vertex vanishing
  (`matchingGenFun_eq_zero_of_odd`, `matchingGenFun_eq_zero_of_isolated`), uniform and
  vertex-incident scaling (`matchingGenFun_scale`, `matchingGenFun_scaleIncident`), and
  degree-two edge deletion (`matchingGenFun_deleteEdge_of_deg_le_two`).
* `SimpleGraph` bridge: `SimpleGraph.toEdgeWeight` and
  `SimpleGraph.matchingGenFun_toEdgeWeight_eq_perfectMatchingCount`.

## References

* L. Lovász and M. D. Plummer, *Matching Theory*, North-Holland, 1986.
* M. E. Fisher, *On the dimer solution of planar Ising models*, J. Math. Phys. 7 (1966),
  1776–1781.
-/

@[expose] public section

open scoped Finset

/-! ### 1. Edge Finsets and Sum Decompositions of Perfect Matchings -/

namespace TauCeti.PerfectMatching

section EdgeFinset

variable {V : Type*} [Fintype V] [DecidableEq V]

@[simp, grind =]
theorem mem_edgeFinset_iff (μ : PerfectMatching V) (e : Sym2 V) :
    e ∈ μ.edgeFinset ↔ ∃ v, s(v, μ.val v) = e := by
  simp [edgeFinset_def]

/-- Unordered pair membership in `μ.edgeFinset` in terms of `μ.val`. -/
theorem mk_mem_edgeFinset_iff (μ : PerfectMatching V) (u v : V) :
    s(u, v) ∈ μ.edgeFinset ↔ μ.val u = v :=
  mk_mem_edgeFinset μ u v

/-- Every vertex's matched pair lies in `μ.edgeFinset`. -/
theorem self_mem_edgeFinset (μ : PerfectMatching V) (v : V) :
    s(v, μ.val v) ∈ μ.edgeFinset :=
  (mk_mem_edgeFinset_iff μ v (μ.val v)).mpr rfl

/-- Distinct edges in `μ.edgeFinset` have disjoint endpoint finsets. -/
theorem pairwiseDisjoint_edgeFinset (μ : PerfectMatching V) :
    (μ.edgeFinset : Set (Sym2 V)).PairwiseDisjoint Sym2.toFinset := by
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨v₁, rfl⟩ := (mem_edgeFinset_iff μ e₁).mp he₁
  obtain ⟨v₂, rfl⟩ := (mem_edgeFinset_iff μ e₂).mp he₂
  refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ hne ?_
  rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₁) with rfl | rfl <;>
    rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx₂) with h | h
  · rw [h]
  · rw [h, μ.apply_apply, Sym2.eq_swap]
  · rw [← h, μ.apply_apply, Sym2.eq_swap]
  · rw [μ.val.injective h]

/-- A perfect matching is uniquely determined by its `edgeFinset`. -/
theorem edgeFinset_injective : Function.Injective (edgeFinset (α := V)) :=
  fun _ _ h ↦ ext_edgeFinset h

end EdgeFinset

section SumDecomposition

variable {A B : Type*}

/-- Disjoint sum of two perfect matchings `μ₁` on `A` and `μ₂` on `B`. -/
def sum (μ₁ : PerfectMatching A) (μ₂ : PerfectMatching B) : PerfectMatching (A ⊕ B) :=
  ofInvolutive
    (f := Sum.elim (fun a ↦ Sum.inl (μ₁.val a)) (fun b ↦ Sum.inr (μ₂.val b)))
    (fun x ↦ by rcases x with a | b <;> simp)
    (fun x ↦ by rcases x with a | b <;> simp [apply_ne])

@[simp]
theorem sum_val_inl (μ₁ : PerfectMatching A) (μ₂ : PerfectMatching B) (a : A) :
    (sum μ₁ μ₂).val (.inl a) = .inl (μ₁.val a) :=
  (ofInvolutive_apply _ _ (Sum.inl a)).trans (Sum.elim_inl _ _ a)

@[simp]
theorem sum_val_inr (μ₁ : PerfectMatching A) (μ₂ : PerfectMatching B) (b : B) :
    (sum μ₁ μ₂).val (.inr b) = .inr (μ₂.val b) :=
  (ofInvolutive_apply _ _ (Sum.inr b)).trans (Sum.elim_inr _ _ b)

/-- Edge finset of a disjoint sum of two perfect matchings. -/
theorem edgeFinset_sum [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (μ₁ : PerfectMatching A) (μ₂ : PerfectMatching B) :
    (sum μ₁ μ₂).edgeFinset =
      μ₁.edgeFinset.map Function.Embedding.inl.sym2Map ∪
        μ₂.edgeFinset.map Function.Embedding.inr.sym2Map := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    rcases x with a | b <;> rcases y with a' | b' <;> simp

private def restrictInr (μ : PerfectMatching (A ⊕ B)) (h : ∀ b, (μ.val (.inr b)).isRight) :
    PerfectMatching B :=
  (μ.congr (Equiv.sumComm A B)).restrictInl fun a ↦ by
    simpa [Equiv.sumComm] using μ.isLeft_apply_inl h a

private theorem inr_restrictInr_val (μ : PerfectMatching (A ⊕ B))
    (h : ∀ b, (μ.val (.inr b)).isRight) (b : B) :
    Sum.inr ((restrictInr μ h).val b) = μ.val (.inr b) := by
  have h1 : Sum.inl ((restrictInr μ h).val b) = (μ.congr (Equiv.sumComm A B)).val (.inl b) :=
    (μ.congr (Equiv.sumComm A B)).inl_restrictInl_val
      (fun a ↦ by simpa [Equiv.sumComm] using μ.isLeft_apply_inl h a) b
  rw [congr_val_apply] at h1
  simpa [Equiv.sumComm] using congrArg (Equiv.sumComm B A) h1

private def sumEquiv :
    PerfectMatching A × PerfectMatching B ≃
      {μ : PerfectMatching (A ⊕ B) // ∀ b, (μ.val (.inr b)).isRight} where
  toFun p := ⟨sum p.1 p.2, fun b ↦ by simp⟩
  invFun μ := ⟨μ.1.restrictInl μ.2, restrictInr μ.1 μ.2⟩
  left_inv p := by
    refine Prod.ext (Subtype.ext (Equiv.ext fun a ↦ ?_)) (Subtype.ext (Equiv.ext fun b ↦ ?_))
    · exact Sum.inl.inj (((sum p.1 p.2).inl_restrictInl_val (fun a ↦ by simp) a).trans
        (sum_val_inl p.1 p.2 a))
    · exact Sum.inr.inj ((inr_restrictInr_val (sum p.1 p.2) (fun b ↦ by simp) b).trans
        (sum_val_inr p.1 p.2 b))
  right_inv μ := by
    refine Subtype.ext (Subtype.ext (Equiv.ext fun x ↦ ?_))
    rcases x with a | b
    · exact (sum_val_inl (μ.1.restrictInl μ.2) (restrictInr μ.1 μ.2) a).trans
        (μ.1.inl_restrictInl_val μ.2 a)
    · exact (sum_val_inr (μ.1.restrictInl μ.2) (restrictInr μ.1 μ.2) b).trans
        (inr_restrictInr_val μ.1 μ.2 b)

end SumDecomposition

end TauCeti.PerfectMatching

/-! ### 2. Symmetric Zero-Diagonal Edge Weights -/

namespace WeightedGraph

/-- Symmetric, zero-diagonal `R`-valued edge weights on a vertex type `V`. -/
@[ext]
structure EdgeWeight (V : Type*) (R : Type*) [CommSemiring R] where
  /-- Edge weight between two vertices. -/
  weight : V → V → R
  /-- Symmetry of edge weights: `weight u v = weight v u`. -/
  symm : ∀ u v, weight u v = weight v u
  /-- Vanishing of self-loop weights: `weight v v = 0`. -/
  diag : ∀ v, weight v v = 0

namespace EdgeWeight

section BasicOps

variable {V V₁ V₂ W R : Type*} [CommSemiring R]

/-- Symmetry of `EdgeWeight.weight`. -/
theorem weight_symm (w : EdgeWeight V R) (u v : V) : w.weight u v = w.weight v u :=
  w.symm u v

/-- Vanishing of `EdgeWeight.weight` on the diagonal. -/
@[simp]
theorem weight_diag (w : EdgeWeight V R) (v : V) : w.weight v v = 0 :=
  w.diag v

/-- Evaluation of an `EdgeWeight` on unordered pairs `Sym2 V`. -/
def evalSym2 (w : EdgeWeight V R) : Sym2 V → R :=
  Sym2.lift ⟨w.weight, w.symm⟩

theorem evalSym2_def (w : EdgeWeight V R) :
    w.evalSym2 = Sym2.lift ⟨w.weight, w.symm⟩ := rfl

@[simp]
theorem evalSym2_mk (w : EdgeWeight V R) (u v : V) :
    w.evalSym2 s(u, v) = w.weight u v := rfl

theorem evalSym2_diag (w : EdgeWeight V R) (v : V) :
    w.evalSym2 s(v, v) = 0 :=
  w.diag v

/-- Pullback of an edge weight along an equivalence `e : W ≃ V`. -/
def comap (e : W ≃ V) (w : EdgeWeight V R) : EdgeWeight W R where
  weight u v := w.weight (e u) (e v)
  symm u v := w.symm (e u) (e v)
  diag v := w.diag (e v)

@[simp]
theorem comap_weight (e : W ≃ V) (w : EdgeWeight V R) (u v : W) :
    (w.comap e).weight u v = w.weight (e u) (e v) := rfl

@[simp]
theorem comap_evalSym2 (e : W ≃ V) (w : EdgeWeight V R) (x : Sym2 W) :
    (w.comap e).evalSym2 x = w.evalSym2 (x.map e) := by
  induction x using Sym2.ind with
  | _ u v => simp

/-- Disjoint union of two edge weights on `V₁ ⊕ V₂`, assigning `0` to crossing pairs. -/
def sum (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) : EdgeWeight (V₁ ⊕ V₂) R where
  weight
    | .inl u, .inl v => w₁.weight u v
    | .inr u, .inr v => w₂.weight u v
    | _, _ => 0
  symm u v := by
    rcases u with u | u <;> rcases v with v | v <;> simp [w₁.weight_symm, w₂.weight_symm]
  diag v := by rcases v with v | v <;> simp

@[simp]
theorem sum_weight_inl_inl (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (u v : V₁) :
    (w₁.sum w₂).weight (.inl u) (.inl v) = w₁.weight u v := rfl

@[simp]
theorem sum_weight_inl_inr (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (u : V₁) (v : V₂) :
    (w₁.sum w₂).weight (.inl u) (.inr v) = 0 := rfl

@[simp]
theorem sum_weight_inr_inl (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (u : V₂) (v : V₁) :
    (w₁.sum w₂).weight (.inr u) (.inl v) = 0 := rfl

@[simp]
theorem sum_weight_inr_inr (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (u v : V₂) :
    (w₁.sum w₂).weight (.inr u) (.inr v) = w₂.weight u v := rfl

@[simp]
theorem sum_evalSym2_inl (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (e : Sym2 V₁) :
    (w₁.sum w₂).evalSym2 (e.map Sum.inl) = w₁.evalSym2 e := by
  induction e using Sym2.ind with
  | _ u v => simp

@[simp]
theorem sum_evalSym2_inr (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) (e : Sym2 V₂) :
    (w₁.sum w₂).evalSym2 (e.map Sum.inr) = w₂.evalSym2 e := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- Uniform scaling of all edge weights by `c : R`. -/
def scale (c : R) (w : EdgeWeight V R) : EdgeWeight V R where
  weight u v := c * w.weight u v
  symm u v := by rw [w.symm]
  diag v := by simp

@[simp]
theorem scale_weight (c : R) (w : EdgeWeight V R) (u v : V) :
    (w.scale c).weight u v = c * w.weight u v := rfl

@[simp]
theorem scale_evalSym2 (c : R) (w : EdgeWeight V R) (e : Sym2 V) :
    (w.scale c).evalSym2 e = c * w.evalSym2 e := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- Scaling edges incident to `S : Finset V` by `c` per endpoint in `S`. -/
noncomputable def scaleIncident (S : Finset V) (c : R) (w : EdgeWeight V R) : EdgeWeight V R where
  weight u v := by
    classical exact (if u ∈ S then c else 1) * (if v ∈ S then c else 1) * w.weight u v
  symm u v := by
    classical rw [w.symm u v, mul_comm (if u ∈ S then c else 1) (if v ∈ S then c else 1)]
  diag v := by
    classical simp

@[simp]
theorem scaleIncident_weight [DecidableEq V] (S : Finset V) (c : R) (w : EdgeWeight V R)
    (u v : V) :
    (w.scaleIncident S c).weight u v =
      (if u ∈ S then c else 1) * (if v ∈ S then c else 1) * w.weight u v := by
  classical
  simp only [scaleIncident]
  split_ifs <;> rfl

/-- Deleting the unordered pair `{u, v}` by setting its edge weight to `0`. -/
noncomputable def deleteEdge (u v : V) (w : EdgeWeight V R) : EdgeWeight V R where
  weight x y := by classical exact if s(x, y) = s(u, v) then 0 else w.weight x y
  symm x y := by classical rw [Sym2.eq_swap, w.symm]
  diag x := by classical split_ifs <;> simp

@[simp]
theorem deleteEdge_weight [DecidableEq V] (u v : V) (w : EdgeWeight V R) (x y : V) :
    (w.deleteEdge u v).weight x y = if s(x, y) = s(u, v) then 0 else w.weight x y := by
  classical simp [deleteEdge]

@[simp]
theorem deleteEdge_evalSym2 [DecidableEq V] (u v : V) (w : EdgeWeight V R) (e : Sym2 V) :
    (w.deleteEdge u v).evalSym2 e = if e = s(u, v) then 0 else w.evalSym2 e := by
  induction e using Sym2.ind with
  | _ x y => simp

/-- Restriction of an edge weight on `A ⊕ B` to the left summand `A`. -/
def restrictInl {A B : Type*} (w : EdgeWeight (A ⊕ B) R) : EdgeWeight A R where
  weight u v := w.weight (.inl u) (.inl v)
  symm u v := w.symm (.inl u) (.inl v)
  diag v := w.diag (.inl v)

@[simp]
theorem restrictInl_weight {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (u v : A) :
    w.restrictInl.weight u v = w.weight (.inl u) (.inl v) := rfl

@[simp]
theorem restrictInl_evalSym2 {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (e : Sym2 A) :
    w.restrictInl.evalSym2 e = w.evalSym2 (e.map Function.Embedding.inl) := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- Restriction of an edge weight on `A ⊕ B` to the right summand `B`. -/
def restrictInr {A B : Type*} (w : EdgeWeight (A ⊕ B) R) : EdgeWeight B R where
  weight u v := w.weight (.inr u) (.inr v)
  symm u v := w.symm (.inr u) (.inr v)
  diag v := w.diag (.inr v)

@[simp]
theorem restrictInr_weight {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (u v : B) :
    w.restrictInr.weight u v = w.weight (.inr u) (.inr v) := rfl

@[simp]
theorem restrictInr_evalSym2 {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (e : Sym2 B) :
    w.restrictInr.evalSym2 e = w.evalSym2 (e.map Function.Embedding.inr) := by
  induction e using Sym2.ind with
  | _ u v => simp

/-- Restriction of an edge weight on `A ⊕ B` to a subtype (or coerced type) `S` of `A`. -/
def restrictInlSubtype {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (S : Type*) [CoeOut S A] :
    EdgeWeight S R where
  weight u v := w.weight (.inl (u : A)) (.inl (v : A))
  symm u v := w.symm (.inl (u : A)) (.inl (v : A))
  diag v := w.diag (.inl (v : A))

@[simp]
theorem restrictInlSubtype_weight {A B : Type*} (w : EdgeWeight (A ⊕ B) R)
    (S : Type*) [CoeOut S A] (u v : S) :
    (w.restrictInlSubtype S).weight u v = w.weight (.inl (u : A)) (.inl (v : A)) := rfl

/-- Restriction of an edge weight on `A ⊕ B` to a subtype (or coerced type) `S` of `B`. -/
def restrictInrSubtype {A B : Type*} (w : EdgeWeight (A ⊕ B) R) (S : Type*) [CoeOut S B] :
    EdgeWeight S R where
  weight u v := w.weight (.inr (u : B)) (.inr (v : B))
  symm u v := w.symm (.inr (u : B)) (.inr (v : B))
  diag v := w.diag (.inr (v : B))

@[simp]
theorem restrictInrSubtype_weight {A B : Type*} (w : EdgeWeight (A ⊕ B) R)
    (S : Type*) [CoeOut S B] (u v : S) :
    (w.restrictInrSubtype S).weight u v = w.weight (.inr (u : B)) (.inr (v : B)) := rfl

/-- Splitting a vertex `v₀` along a Boolean partition `part : V → Bool` into a path
`v_true - s - v_false` on `{u : V // u ≠ v₀} ⊕ Bool ⊕ Unit`. -/
def splitVertex (w : EdgeWeight V R) (v₀ : V) (part : V → Bool) :
    EdgeWeight ({u : V // u ≠ v₀} ⊕ Bool ⊕ Unit) R where
  weight
    | .inl u₁, .inl u₂ => w.weight u₁.1 u₂.1
    | .inl u, .inr (.inl b) => if part u.1 = b then w.weight u.1 v₀ else 0
    | .inr (.inl b), .inl u => if part u.1 = b then w.weight v₀ u.1 else 0
    | .inr (.inl _), .inr (.inr ()) => 1
    | .inr (.inr ()), .inr (.inl _) => 1
    | _, _ => 0
  symm x y := by
    rcases x with u₁ | (b₁ | ⟨⟩) <;> rcases y with u₂ | (b₂ | ⟨⟩) <;> simp [w.weight_symm]
  diag x := by
    rcases x with u | (b | ⟨⟩) <;> simp

@[simp]
theorem splitVertex_weight_inl_inl (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (u₁ u₂ : {u : V // u ≠ v₀}) :
    (w.splitVertex v₀ part).weight (.inl u₁) (.inl u₂) = w.weight u₁.1 u₂.1 := rfl

@[simp]
theorem splitVertex_weight_inl_bool (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (u : {u : V // u ≠ v₀}) (b : Bool) :
    (w.splitVertex v₀ part).weight (.inl u) (.inr (.inl b)) =
      if part u.1 = b then w.weight u.1 v₀ else 0 := rfl

@[simp]
theorem splitVertex_weight_bool_inl (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (b : Bool) (u : {u : V // u ≠ v₀}) :
    (w.splitVertex v₀ part).weight (.inr (.inl b)) (.inl u) =
      if part u.1 = b then w.weight v₀ u.1 else 0 := rfl

@[simp]
theorem splitVertex_weight_bool_unit (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (b : Bool) :
    (w.splitVertex v₀ part).weight (.inr (.inl b)) (.inr (.inr ())) = 1 := rfl

@[simp]
theorem splitVertex_weight_unit_bool (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (b : Bool) :
    (w.splitVertex v₀ part).weight (.inr (.inr ())) (.inr (.inl b)) = 1 := rfl

@[simp]
theorem splitVertex_weight_bool_bool (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (b₁ b₂ : Bool) :
    (w.splitVertex v₀ part).weight (.inr (.inl b₁)) (.inr (.inl b₂)) = 0 := rfl

@[simp]
theorem splitVertex_weight_inl_unit (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (u : {u : V // u ≠ v₀}) :
    (w.splitVertex v₀ part).weight (.inl u) (.inr (.inr ())) = 0 := rfl

@[simp]
theorem splitVertex_weight_unit_inl (w : EdgeWeight V R) (v₀ : V) (part : V → Bool)
    (u : {u : V // u ≠ v₀}) :
    (w.splitVertex v₀ part).weight (.inr (.inr ())) (.inl u) = 0 := rfl

@[simp]
theorem splitVertex_weight_unit_unit (w : EdgeWeight V R) (v₀ : V) (part : V → Bool) :
    (w.splitVertex v₀ part).weight (.inr (.inr ())) (.inr (.inr ())) = 0 := rfl

end BasicOps

/-! ### 3. Matching Weights, Generating Functions, and Structural Identities -/

section MatchingGenFun

variable {V V₁ V₂ W R : Type*} [CommSemiring R]

/-- The weight of a perfect matching `μ` under edge weight `w`, defined as the product of
`w.evalSym2 e` over all edges `e ∈ μ.edgeFinset`. -/
def matchingWeight [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (μ : TauCeti.PerfectMatching V) : R :=
  ∏ e ∈ μ.edgeFinset, w.evalSym2 e

theorem matchingWeight_def [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (μ : TauCeti.PerfectMatching V) :
    w.matchingWeight μ = ∏ e ∈ μ.edgeFinset, w.evalSym2 e := rfl

/-- The weighted perfect matching generating function of `w`, summing `w.matchingWeight μ`
over all perfect matchings `μ` of `V`. -/
def matchingGenFun [Fintype V] [DecidableEq V] (w : EdgeWeight V R) : R :=
  ∑ μ : TauCeti.PerfectMatching V, w.matchingWeight μ

theorem matchingGenFun_def [Fintype V] [DecidableEq V] (w : EdgeWeight V R) :
    w.matchingGenFun = ∑ μ : TauCeti.PerfectMatching V, w.matchingWeight μ := rfl

private lemma edgeFinset_congr [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (μ : TauCeti.PerfectMatching V) :
    (TauCeti.PerfectMatching.congr e μ).edgeFinset = μ.edgeFinset.map e.toEmbedding.sym2Map := by
  ext x
  induction x using Sym2.ind with
  | _ u v =>
    simp only [TauCeti.PerfectMatching.mem_edgeFinset_iff, Finset.mem_map,
      Function.Embedding.sym2Map_apply, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨s(e.symm y, μ.val (e.symm y)), ⟨e.symm y, rfl⟩, ?_⟩
      simpa [TauCeti.PerfectMatching.congr_val_apply] using hy
    · rintro ⟨z, ⟨x, rfl⟩, hz⟩
      refine ⟨e x, ?_⟩
      simpa [TauCeti.PerfectMatching.congr_val_apply_apply] using hz

/-- Transporting an edge weight along an equivalence preserves `matchingGenFun`. -/
theorem matchingGenFun_congr [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (e : V ≃ W) (w : EdgeWeight V R) :
    (w.comap e.symm).matchingGenFun = w.matchingGenFun := by
  rw [matchingGenFun_def, matchingGenFun_def]
  refine (Fintype.sum_equiv (TauCeti.PerfectMatching.congr e) _ _ fun μ ↦ ?_).symm
  rw [matchingWeight_def, matchingWeight_def, edgeFinset_congr, Finset.prod_map]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  induction x using Sym2.ind with
  | _ a b => simp

private lemma matchingWeight_sum_of_crossing [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R)
    (μ : TauCeti.PerfectMatching (V₁ ⊕ V₂)) (h : ¬ ∀ b, (μ.val (.inr b)).isRight) :
    (w₁.sum w₂).matchingWeight μ = 0 := by
  push Not at h
  obtain ⟨b, hb⟩ := h
  rcases hx : μ.val (.inr b) with a | b'
  · exact Finset.prod_eq_zero (μ.self_mem_edgeFinset (.inr b)) (by simp [hx])
  · simp [hx] at hb

private lemma matchingWeight_sum_pair [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R)
    (μ₁ : TauCeti.PerfectMatching V₁) (μ₂ : TauCeti.PerfectMatching V₂) :
    (w₁.sum w₂).matchingWeight (TauCeti.PerfectMatching.sum μ₁ μ₂) =
      w₁.matchingWeight μ₁ * w₂.matchingWeight μ₂ := by
  have hdisj : Disjoint (μ₁.edgeFinset.map Function.Embedding.inl.sym2Map)
      (μ₂.edgeFinset.map Function.Embedding.inr.sym2Map) := by
    refine Finset.disjoint_left.mpr fun e h₁ h₂ ↦ ?_
    obtain ⟨e₁, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨e₂, _, heq⟩ := Finset.mem_map.mp h₂
    induction e₁ using Sym2.ind with | _ a₁ b₁ =>
    induction e₂ using Sym2.ind with | _ a₂ b₂ => simp at heq
  have hinl : ∀ z : Sym2 V₁,
      (w₁.sum w₂).evalSym2 (Sym2.map (fun x ↦ Sum.inl x) z) = w₁.evalSym2 z :=
    fun z ↦ sum_evalSym2_inl w₁ w₂ z
  have hinr : ∀ z : Sym2 V₂,
      (w₁.sum w₂).evalSym2 (Sym2.map (fun x ↦ Sum.inr x) z) = w₂.evalSym2 z :=
    fun z ↦ sum_evalSym2_inr w₁ w₂ z
  rw [matchingWeight_def, TauCeti.PerfectMatching.edgeFinset_sum,
    Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]
  simp_rw [Function.Embedding.sym2Map_apply, Function.Embedding.inl_apply,
    Function.Embedding.inr_apply, hinl, hinr, matchingWeight_def]

/-- The matching generating function of a disjoint sum factors as the product of the summands'
matching generating functions. -/
theorem matchingGenFun_sum [Fintype V₁] [DecidableEq V₁] [Fintype V₂] [DecidableEq V₂]
    (w₁ : EdgeWeight V₁ R) (w₂ : EdgeWeight V₂ R) :
    (w₁.sum w₂).matchingGenFun = w₁.matchingGenFun * w₂.matchingGenFun := by
  classical
  rw [matchingGenFun_def, ← Fintype.sum_subtype_add_sum_subtype
    (fun μ : TauCeti.PerfectMatching (V₁ ⊕ V₂) ↦ ∀ b, (μ.val (.inr b)).isRight)]
  have hzero : ∑ μ : {μ : TauCeti.PerfectMatching (V₁ ⊕ V₂) //
      ¬ ∀ b, (μ.val (.inr b)).isRight},
      (w₁.sum w₂).matchingWeight μ.1 = 0 :=
    Fintype.sum_eq_zero _ fun μ ↦ matchingWeight_sum_of_crossing w₁ w₂ μ.1 μ.2
  rw [hzero, add_zero]
  have hsum : (∑ μ : {μ : TauCeti.PerfectMatching (V₁ ⊕ V₂) // ∀ b, (μ.val (.inr b)).isRight},
      (w₁.sum w₂).matchingWeight μ.1) =
      ∑ p : TauCeti.PerfectMatching V₁ × TauCeti.PerfectMatching V₂,
        w₁.matchingWeight p.1 * w₂.matchingWeight p.2 := by
    refine Fintype.sum_equiv TauCeti.PerfectMatching.sumEquiv.symm _ _ fun μ ↦ ?_
    have h1 := matchingWeight_sum_pair w₁ w₂ (μ.1.restrictInl μ.2)
      (TauCeti.PerfectMatching.restrictInr μ.1 μ.2)
    have h2 : TauCeti.PerfectMatching.sum (μ.1.restrictInl μ.2)
        (TauCeti.PerfectMatching.restrictInr μ.1 μ.2) = μ.1 :=
      congrArg Subtype.val (TauCeti.PerfectMatching.sumEquiv.right_inv μ)
    rwa [h2] at h1
  rw [hsum, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, matchingGenFun_def]

/-- On a vertex type of odd cardinality, the matching generating function vanishes. -/
theorem matchingGenFun_eq_zero_of_odd [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (h : Odd (Fintype.card V)) : w.matchingGenFun = 0 := by
  have : IsEmpty (TauCeti.PerfectMatching V) :=
    TauCeti.isEmpty_perfectMatching_of_not_even (Nat.not_even_iff_odd.mpr h)
  rw [matchingGenFun_def, Fintype.sum_empty]

/-- If `v` has weight `0` to every vertex, then the matching generating function vanishes. -/
theorem matchingGenFun_eq_zero_of_isolated [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (v : V) (hv : ∀ u, w.weight v u = 0) : w.matchingGenFun = 0 := by
  rw [matchingGenFun_def]
  refine Finset.sum_eq_zero fun μ _ ↦ ?_
  exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hv])

/-- Uniformly scaling all edge weights by `c` scales `matchingGenFun` by `c ^ (card V / 2)`
when `Fintype.card V` is even. -/
theorem matchingGenFun_scale [Fintype V] [DecidableEq V]
    (c : R) (w : EdgeWeight V R) (h : Even (Fintype.card V)) :
    (w.scale c).matchingGenFun = c ^ (Fintype.card V / 2) * w.matchingGenFun := by
  rw [matchingGenFun_def, matchingGenFun_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  have hcard : #μ.edgeFinset = Fintype.card V / 2 :=
    Nat.eq_of_mul_eq_mul_left zero_lt_two
      (μ.two_mul_card_edgeFinset.trans (Nat.two_mul_div_two_of_even h).symm)
  rw [matchingWeight_def, matchingWeight_def]
  simp_rw [scale_evalSym2, Finset.prod_mul_distrib, Finset.prod_const, hcard]

private lemma matchingWeight_scaleIncident [Fintype V] [DecidableEq V]
    (S : Finset V) (c : R) (w : EdgeWeight V R)
    (hInd : ∀ u ∈ S, ∀ v ∈ S, w.weight u v = 0) (μ : TauCeti.PerfectMatching V) :
    (w.scaleIncident S c).matchingWeight μ = c ^ #S * w.matchingWeight μ := by
  classical
  by_cases hpair : ∃ v ∈ S, μ.val v ∈ S
  · obtain ⟨v, hvS, hmvS⟩ := hpair
    have hw0 : w.weight v (μ.val v) = 0 := hInd v hvS (μ.val v) hmvS
    have h1 : (w.scaleIncident S c).matchingWeight μ = 0 :=
      Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hw0])
    have h2 : w.matchingWeight μ = 0 :=
      Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hw0])
    rw [h1, h2, mul_zero]
  · push Not at hpair
    let f : V → Sym2 V := fun v ↦ s(v, μ.val v)
    have hinj : Set.InjOn f S := by
      intro x hx y hy hxy
      rcases Sym2.eq_iff.mp hxy with ⟨rfl, _⟩ | ⟨rfl, hmy⟩
      · rfl
      · exact False.elim (hpair y hy (hmy.symm ▸ hx))
    let E_S : Finset (Sym2 V) := S.image f
    have hsub : E_S ⊆ μ.edgeFinset := by
      intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact μ.self_mem_edgeFinset v
    have hcardE : #E_S = #S := Finset.card_image_of_injOn hinj
    have hprod_in : ∏ e ∈ E_S, (w.scaleIncident S c).evalSym2 e =
        c ^ #E_S * ∏ e ∈ E_S, w.evalSym2 e := by
      rw [Finset.prod_image hinj, Finset.prod_image hinj]
      have hcongr : ∏ v ∈ S, (w.scaleIncident S c).evalSym2 (f v) =
          ∏ v ∈ S, c * w.evalSym2 (f v) := by
        refine Finset.prod_congr rfl fun v hv ↦ ?_
        have hmv : μ.val v ∉ S := hpair v hv
        simp [f, hv, hmv]
      rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, hcardE]
    have hprod_out : ∏ e ∈ μ.edgeFinset \ E_S, (w.scaleIncident S c).evalSym2 e =
        ∏ e ∈ μ.edgeFinset \ E_S, w.evalSym2 e := by
      refine Finset.prod_congr rfl fun e he ↦ ?_
      obtain ⟨heM, henot⟩ := Finset.mem_sdiff.mp he
      obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp heM
      have hv : v ∉ S := fun hvS ↦ henot (Finset.mem_image.mpr ⟨v, hvS, rfl⟩)
      have hmv : μ.val v ∉ S := fun hmvS ↦ henot (Finset.mem_image.mpr
        ⟨μ.val v, hmvS, by simp [f, Sym2.eq_swap]⟩)
      simp [hv, hmv]
    rw [matchingWeight_def, matchingWeight_def, ← Finset.prod_sdiff hsub, hprod_in, hprod_out,
      hcardE, mul_left_comm]
    congr 1
    exact Finset.prod_sdiff hsub

/-- Scaling edges incident to an independent set `S` by `c` scales `matchingGenFun` by `c ^ #S`. -/
theorem matchingGenFun_scaleIncident [Fintype V] [DecidableEq V]
    (S : Finset V) (c : R) (w : EdgeWeight V R)
    (hInd : ∀ u ∈ S, ∀ v ∈ S, w.weight u v = 0) :
    (w.scaleIncident S c).matchingGenFun = c ^ #S * w.matchingGenFun := by
  rw [matchingGenFun_def, matchingGenFun_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ ↦ matchingWeight_scaleIncident S c w hInd μ

/-- Deleting `{u, v}` preserves `matchingGenFun` whenever some vertex `x ∉ {u, v}` has weight `0`
to every vertex outside `{u, v}`. -/
theorem matchingGenFun_deleteEdge_of_deg_le_two [Fintype V] [DecidableEq V]
    (w : EdgeWeight V R) (x u v : V) (hxu : x ≠ u) (hxv : x ≠ v)
    (hx : ∀ z, z ≠ u → z ≠ v → w.weight x z = 0) :
    (w.deleteEdge u v).matchingGenFun = w.matchingGenFun := by
  rw [matchingGenFun_def, matchingGenFun_def]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  by_cases hmuv : μ.val x = u ∨ μ.val x = v
  · have hnot : s(u, v) ∉ μ.edgeFinset := by
      intro hmem
      have huv : μ.val u = v := (μ.mk_mem_edgeFinset_iff u v).mp hmem
      rcases hmuv with h | h
      · exact hxv (μ.apply_eq_of_apply_eq h |>.symm.trans huv)
      · exact hxu (μ.apply_eq_of_apply_eq h |>.symm.trans (μ.apply_eq_of_apply_eq huv))
    rw [matchingWeight_def, matchingWeight_def]
    refine Finset.prod_congr rfl fun e he ↦ ?_
    have hne : e ≠ s(u, v) := fun heq ↦ hnot (heq ▸ he)
    simp [hne]
  · push Not at hmuv
    have hw0 : w.weight x (μ.val x) = 0 := hx (μ.val x) hmuv.1 hmuv.2
    have hne : s(x, μ.val x) ≠ s(u, v) := by
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hxu rfl
      · exact hxv rfl
    have h1 : (w.deleteEdge u v).matchingWeight μ = 0 :=
      Finset.prod_eq_zero (μ.self_mem_edgeFinset x) (by simp [hne, hw0])
    have h2 : w.matchingWeight μ = 0 :=
      Finset.prod_eq_zero (μ.self_mem_edgeFinset x) (by simp [hw0])
    rw [h1, h2]

end MatchingGenFun

end EdgeWeight

export EdgeWeight (matchingGenFun_congr matchingGenFun_sum matchingGenFun_eq_zero_of_odd
  matchingGenFun_eq_zero_of_isolated matchingGenFun_scale matchingGenFun_scaleIncident
  matchingGenFun_deleteEdge_of_deg_le_two)

end WeightedGraph

/-! ### 4. Bridge to `SimpleGraph.perfectMatchingCount` -/

namespace SimpleGraph

section ToEdgeWeight

variable {V : Type*}

/-- The `{0, 1}`-valued `EdgeWeight` associated with a simple graph `G`. -/
noncomputable def toEdgeWeight (G : SimpleGraph V) (R : Type*) [CommSemiring R] :
    WeightedGraph.EdgeWeight V R where
  weight u v := by classical exact if G.Adj u v then 1 else 0
  symm u v := by classical simp only [G.adj_comm]
  diag v := by classical simp

theorem toEdgeWeight_def (G : SimpleGraph V) (R : Type*) [CommSemiring R] :
    G.toEdgeWeight R =
      { weight := fun u v ↦ by classical exact if G.Adj u v then 1 else 0
        symm := fun u v ↦ by classical simp only [G.adj_comm]
        diag := fun v ↦ by classical simp } := rfl

@[simp]
theorem toEdgeWeight_weight (G : SimpleGraph V) (R : Type*) [CommSemiring R]
    [DecidableRel G.Adj] (u v : V) :
    (G.toEdgeWeight R).weight u v = if G.Adj u v then 1 else 0 := by
  classical simp [toEdgeWeight_def]

@[simp]
theorem toEdgeWeight_evalSym2 (G : SimpleGraph V) (R : Type*) [CommSemiring R]
    [DecidableRel G.Adj] (e : Sym2 V) :
    (G.toEdgeWeight R).evalSym2 e = if e ∈ G.edgeSet then 1 else 0 := by
  induction e using Sym2.ind with
  | _ u v => simp

private lemma matchingWeight_toEdgeWeight [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (R : Type*) [CommSemiring R] [DecidableRel G.Adj]
    (μ : TauCeti.PerfectMatching V) :
    (G.toEdgeWeight R).matchingWeight μ = if ∀ v, G.Adj v (μ.val v) then 1 else 0 := by
  rw [WeightedGraph.EdgeWeight.matchingWeight_def]
  split_ifs with h
  · refine Finset.prod_eq_one fun e he ↦ ?_
    obtain ⟨v, rfl⟩ := (μ.mem_edgeFinset_iff e).mp he
    simp [h v]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    exact Finset.prod_eq_zero (μ.self_mem_edgeFinset v) (by simp [hv])

private lemma existsUnique_mem_of_isKMatching [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hMk : G.IsKMatching (2 * (Fintype.card V / 2)) M) (heven : Even (Fintype.card V)) :
    ∀ v : V, ∃ e, (e ∈ M ∧ v ∈ e) ∧ ∀ e', e' ∈ M ∧ v ∈ e' → e' = e := by
  have huniv : M.biUnion Sym2.toFinset = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [hMk.card_biUnion]
    exact Nat.two_mul_div_two_of_even heven
  intro v
  have hv : v ∈ M.biUnion Sym2.toFinset := huniv ▸ Finset.mem_univ v
  obtain ⟨e, heM, hve⟩ := Finset.mem_biUnion.mp hv
  refine ⟨e, ⟨heM, Sym2.mem_toFinset.mp hve⟩, fun e' ⟨he'M, hve'⟩ ↦ ?_⟩
  by_contra hne
  exact Finset.disjoint_left.mp (hMk.disjoint he'M heM hne)
    (Sym2.mem_toFinset.mpr hve') hve

private noncomputable def perfectMatchingOfEdgeMatching [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (heven : Even (Fintype.card V))
    (M : G.edgeMatchings (Fintype.card V / 2)) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} :=
  let hMk : G.IsKMatching (2 * (Fintype.card V / 2)) M.1 :=
    isEdgeMatching_iff_isKMatching.mp (mem_edgeMatchings_iff.mp M.2)
  let hex := existsUnique_mem_of_isKMatching hMk heven
  let f : V → V := fun v ↦ Sym2.Mem.other (hex v).choose_spec.1.2
  have hf_mem : ∀ v : V, s(v, f v) ∈ M.1 := fun v ↦ by
    rw [Sym2.other_spec (hex v).choose_spec.1.2]
    exact (hex v).choose_spec.1.1
  have hf_inv : Function.Involutive f := fun v ↦ by
    have heq : s(v, f v) = s(f v, f (f v)) :=
      (hex (f v)).choose_spec.2 s(v, f v) ⟨hf_mem v, Sym2.mem_mk_right v (f v)⟩ |>.trans
        ((hex (f v)).choose_spec.2 s(f v, f (f v))
          ⟨hf_mem (f v), Sym2.mem_mk_left (f v) (f (f v))⟩).symm
    rw [Sym2.eq_swap] at heq
    exact (Sym2.congr_right.mp heq).symm
  have hf_ne : ∀ v : V, f v ≠ v := fun v ↦
    Sym2.other_ne (G.not_isDiag_of_mem_edgeSet (hMk.mem_edgeSet (hex v).choose_spec.1.1))
      (hex v).choose_spec.1.2
  ⟨TauCeti.PerfectMatching.ofInvolutive hf_inv hf_ne,
    fun v ↦ (G.mem_edgeSet).mp (hMk.mem_edgeSet (by
      simpa only [TauCeti.PerfectMatching.ofInvolutive_apply] using hf_mem v))⟩

private lemma perfectMatchingOfEdgeMatching_val [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (heven : Even (Fintype.card V))
    (M : G.edgeMatchings (Fintype.card V / 2)) (u : V) :
    (perfectMatchingOfEdgeMatching G heven M).1.val u =
      Sym2.Mem.other
        (existsUnique_mem_of_isKMatching
          (isEdgeMatching_iff_isKMatching.mp (mem_edgeMatchings_iff.mp M.2))
          heven u).choose_spec.1.2 :=
  TauCeti.PerfectMatching.ofInvolutive_apply _ _ u

private noncomputable def perfectMatchingSubtypeEquiv [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (heven : Even (Fintype.card V)) :
    {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} ≃
      G.edgeMatchings (Fintype.card V / 2) where
  toFun μ := ⟨μ.1.edgeFinset, by
    rw [mem_edgeMatchings_iff, isEdgeMatching_iff_card]
    refine ⟨fun e he ↦ ?_, fun _ h₁ _ h₂ hne ↦ μ.1.pairwiseDisjoint_edgeFinset h₁ h₂ hne, ?_⟩
    · obtain ⟨v, rfl⟩ := (μ.1.mem_edgeFinset_iff e).mp he
      exact μ.2 v
    · have htwo := μ.1.two_mul_card_edgeFinset
      omega⟩
  invFun := perfectMatchingOfEdgeMatching G heven
  left_inv μ := by
    refine Subtype.ext (TauCeti.PerfectMatching.edgeFinset_injective ?_)
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [TauCeti.PerfectMatching.mk_mem_edgeFinset_iff,
        perfectMatchingOfEdgeMatching_val]
      have hMk : G.IsKMatching (2 * (Fintype.card V / 2)) μ.1.edgeFinset :=
        isEdgeMatching_iff_isKMatching.mp (isEdgeMatching_iff_card.mpr
          ⟨fun e he ↦ by obtain ⟨w, rfl⟩ := (μ.1.mem_edgeFinset_iff e).mp he; exact μ.2 w,
           fun _ h₁ _ h₂ hne ↦ μ.1.pairwiseDisjoint_edgeFinset h₁ h₂ hne,
           by have := μ.1.two_mul_card_edgeFinset; omega⟩)
      have hex := existsUnique_mem_of_isKMatching hMk heven
      have heq : (hex u).choose = s(u, μ.1.val u) :=
        ((hex u).choose_spec.2 s(u, μ.1.val u)
          ⟨μ.1.self_mem_edgeFinset u, Sym2.mem_mk_left u (μ.1.val u)⟩).symm
      constructor
      · intro hother
        have hspec := Sym2.other_spec (hex u).choose_spec.1.2
        rw [hother] at hspec
        exact hspec ▸ (hex u).choose_spec.1.1
      · intro huv
        have huv' := (μ.1.mk_mem_edgeFinset_iff u v).mp huv
        rw [← huv']
        exact Sym2.congr_right.mp ((Sym2.other_spec (hex u).choose_spec.1.2).trans heq)
  right_inv M := by
    refine Subtype.ext ?_
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      rw [TauCeti.PerfectMatching.mk_mem_edgeFinset_iff,
        perfectMatchingOfEdgeMatching_val]
      have hMk := isEdgeMatching_iff_isKMatching.mp (mem_edgeMatchings_iff.mp M.2)
      have hex := existsUnique_mem_of_isKMatching hMk heven
      constructor
      · intro hother
        have hspec := Sym2.other_spec (hex u).choose_spec.1.2
        rw [hother] at hspec
        exact hspec ▸ (hex u).choose_spec.1.1
      · intro huv
        have heq : (hex u).choose = s(u, v) :=
          ((hex u).choose_spec.2 s(u, v) ⟨huv, Sym2.mem_mk_left u v⟩).symm
        exact Sym2.congr_right.mp ((Sym2.other_spec (hex u).choose_spec.1.2).trans heq)

/-- For any finite simple graph `G` and commutative semiring `R`, the matching generating
function of `G.toEdgeWeight R` equals `(G.perfectMatchingCount : R)`. -/
theorem matchingGenFun_toEdgeWeight_eq_perfectMatchingCount
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] :
    (G.toEdgeWeight R).matchingGenFun = (G.perfectMatchingCount : R) := by
  classical
  rw [WeightedGraph.EdgeWeight.matchingGenFun_def, perfectMatchingCount_def]
  simp_rw [matchingWeight_toEdgeWeight]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, ← Fintype.card_subtype]
  split_ifs with heven
  · rw [edgeMatchingCount_eq_card_edgeMatchings, Fintype.card_congr
      (perfectMatchingSubtypeEquiv G heven), Fintype.card_coe]
  · have : IsEmpty (TauCeti.PerfectMatching V) :=
      TauCeti.isEmpty_perfectMatching_of_not_even heven
    have : IsEmpty {μ : TauCeti.PerfectMatching V // ∀ v, G.Adj v (μ.val v)} :=
      ⟨fun μ ↦ IsEmpty.false μ.1⟩
    simp

end ToEdgeWeight

end SimpleGraph
