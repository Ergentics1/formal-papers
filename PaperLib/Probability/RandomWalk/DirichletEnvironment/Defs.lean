module

public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Probability.MarkovProcess.IntertwiningDuality
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import TauCeti.Probability.Distributions.Dirichlet.Basic
public import TauCeti.Probability.Process.MarkovChain

/-!
# Digraph Edges, Divergence, and Dirichlet Environment Laws

This module develops the foundational edge-bundle combinatorics, divergence conservation, quenched
and annealed RWRE path-space laws, and product Dirichlet environmental measures on finite directed
graphs (`Digraph V`):

1. **Directed edges, converse equivalences, and edge-weight divergence (`Digraph`)**:
   subtype carriers `Digraph.Edge`, `Digraph.OutEdge`, and `Digraph.InEdge` with explicit reversal
   and endpoint equivalences (`Digraph.edgeRev`, `Digraph.outEdgeTargetEquiv`,
   `Digraph.inEdgeSourceEquiv`, `Digraph.outEdgeEquivInEdgeReverse`,
   `Digraph.inEdgeEquivOutEdgeReverse`, `Digraph.sigmaOutEdgeEquiv`, `Digraph.sigmaInEdgeEquiv`),
   edge-weight matrices `Digraph.weightMatrix`, reversed weights `Digraph.revWeight`, vertex
   divergence `Digraph.divergence` ($\mathrm{div}(a)(x) = \sum_{e_+ = x} a(e) - \sum_{e_- = x}
   a(e)$), conservation $\sum_x \mathrm{div}(a)(x) = 0$, exact equivalence with
   `Matrix.IsWeightBalanced`, and positive-step strong connectivity (`Relation.TransGen`) helpers.
2. **Environment space, quenched/annealed RWRE laws, and Dirichlet environments
   (`ProbabilityTheory`)**:
   the product Euclidean environment carrier `ProbabilityTheory.Env`, the measurable open-simplex
   locus `ProbabilityTheory.posSimplexEnv`, the continuous transition-matrix map
   `ProbabilityTheory.envMatrix` (row-stochastic on `posSimplexEnv` and irreducible under strong
   connectivity), the Markov path-law kernel `ProbabilityTheory.quenchedKernel` with quenched law
   `ProbabilityTheory.quenchedLaw` and annealed law `ProbabilityTheory.annealedLaw`, and the
   product Dirichlet law `ProbabilityTheory.dirichletEnvMeasure` concentrated almost surely on
   `posSimplexEnv`.

## Main declarations

* `Digraph`: `Edge`, `OutEdge`, `InEdge`, `edgeRev`, `outEdgeTargetEquiv`, `inEdgeSourceEquiv`,
  `outEdgeEquivInEdgeReverse`, `inEdgeEquivOutEdgeReverse`, `sigmaOutEdgeEquiv`,
  `sigmaInEdgeEquiv`, `revWeight`, `weightMatrix`, `outWeightSum`, `inWeightSum`, `divergence`,
  `outWeightSum_reverse`, `inWeightSum_reverse`, `divergence_reverse`, `sum_divergence_eq_zero`,
  `divergence_eq_zero_iff_isWeightBalanced`, `nonempty_outEdge_of_transGen`,
  `nonempty_inEdge_of_transGen`, `forall_transGen_reverse_iff`,
  `forall_transGen_iff_forall_reflTransGen`.
* `ProbabilityTheory`: `Env`, `posSimplexEnv`, `measurableSet_posSimplexEnv`, `envMatrix`,
  `continuous_envMatrix`, `measurable_envMatrix`, `isStochasticMatrix_envMatrix`,
  `isIrreducible_envMatrix`, `envStepKernel`, `quenchedLaw`, `quenchedKernel`, `annealedLaw`,
  `dirichletEnvMeasure`, `isProbabilityMeasure_dirichletEnvMeasure`,
  `isProbabilityMeasure_dirichletEnvMeasure_of_transGen`, `eval_dirichletEnvMeasure`,
  `ae_mem_posSimplexEnv_dirichletEnvMeasure`.
-/

@[expose] public section

open scoped BigOperators Matrix ENNReal NNReal
open Finset Function MeasureTheory Relation

/-! ### Directed edges, reversal equivalences, divergence, and strong connectivity -/

namespace Digraph
section EdgesAndEquivs
variable {V : Type*}

/-- The subtype of directed edges `{(x, y) : V × V // G.Adj p.1 p.2}` of a digraph `G`. -/
abbrev Edge (G : Digraph V) : Type _ := {p : V × V // G.Adj p.1 p.2}

/-- The subtype of directed edges of `G` with tail (initial vertex) `x`. -/
abbrev OutEdge (G : Digraph V) (x : V) : Type _ := {e : G.Edge // e.1.1 = x}

/-- The subtype of directed edges of `G` with head (terminal vertex) `x`. -/
abbrev InEdge (G : Digraph V) (x : V) : Type _ := {e : G.Edge // e.1.2 = x}

/-- Decidability of adjacency in `G` transfers to its converse digraph `G.reverse`. -/
scoped instance instDecidableRelReverseAdj (G : Digraph V) [DecidableRel G.Adj] :
    DecidableRel G.reverse.Adj :=
  fun u v ↦ decidable_of_iff (G.Adj v u) G.reverse_adj.symm

/-- Decidable equality on `G.Edge` induced by decidable equality on `V`. -/
scoped instance instDecidableEqEdge [DecidableEq V] (G : Digraph V) : DecidableEq G.Edge :=
  inferInstanceAs (DecidableEq {p : V × V // G.Adj p.1 p.2})

/-- Decidable equality on `G.OutEdge x` induced by decidable equality on `V`. -/
scoped instance instDecidableEqOutEdge [DecidableEq V] (G : Digraph V) (x : V) :
    DecidableEq (G.OutEdge x) := inferInstanceAs (DecidableEq {e : G.Edge // e.1.1 = x})

/-- Decidable equality on `G.InEdge x` induced by decidable equality on `V`. -/
scoped instance instDecidableEqInEdge [DecidableEq V] (G : Digraph V) (x : V) :
    DecidableEq (G.InEdge x) := inferInstanceAs (DecidableEq {e : G.Edge // e.1.2 = x})

/-- Finiteness of `G.Edge` on a finite vertex type with decidable adjacency. -/
scoped instance instFintypeEdge [Fintype V] (G : Digraph V) [DecidableRel G.Adj] :
    Fintype G.Edge :=
  Subtype.fintype fun p : V × V ↦ G.Adj p.1 p.2

/-- Finiteness of `G.OutEdge x` on a finite vertex type with decidable equality and adjacency. -/
scoped instance instFintypeOutEdge [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (x : V) : Fintype (G.OutEdge x) := Subtype.fintype fun e : G.Edge ↦ e.1.1 = x

/-- Finiteness of `G.InEdge x` on a finite vertex type with decidable equality and adjacency. -/
scoped instance instFintypeInEdge [Fintype V] [DecidableEq V] (G : Digraph V) [DecidableRel G.Adj]
    (x : V) : Fintype (G.InEdge x) := Subtype.fintype fun e : G.Edge ↦ e.1.2 = x

/-- Outgoing edge adjacency witness: every `e : G.OutEdge x` satisfies `G.Adj x e.1.1.2`. -/
theorem OutEdge.adj_target {G : Digraph V} {x : V} (e : G.OutEdge x) : G.Adj x e.1.1.2 := by
  have h := e.1.2; rwa [e.2] at h

/-- Incoming edge adjacency witness: every `e : G.InEdge x` satisfies `G.Adj e.1.1.1 x`. -/
theorem InEdge.adj_source {G : Digraph V} {x : V} (e : G.InEdge x) : G.Adj e.1.1.1 x := by
  have h := e.1.2; rwa [e.2] at h

/-- Reversed outgoing edge adjacency witness: every `er : G.reverse.OutEdge y` corresponds to a
forward edge `G.Adj er.1.1.2 y`. -/
theorem adj_of_reverse_outEdge {G : Digraph V} {y : V} (er : G.reverse.OutEdge y) :
    G.Adj er.1.1.2 y := by
  have h := G.reverse_adj.mp er.1.2; rwa [er.2] at h

/-- Equivalence between directed edges of `G` and reversed edges of `G.reverse`, swapping
endpoints `⟨(x, y), h⟩ ↦ ⟨(y, x), h⟩`. -/
def edgeRev (G : Digraph V) : G.Edge ≃ G.reverse.Edge where
  toFun e := ⟨(e.1.2, e.1.1), G.reverse_adj.mpr e.2⟩
  invFun e := ⟨(e.1.2, e.1.1), G.reverse_adj.mp e.2⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- Underlying vertex pair of `G.edgeRev e`. -/
@[simp, grind =] theorem edgeRev_coe (G : Digraph V) (e : G.Edge) :
    (G.edgeRev e : V × V) = (e.1.2, e.1.1) := rfl

/-- Underlying vertex pair of `G.edgeRev.symm e`. -/
@[simp, grind =] theorem edgeRev_symm_coe (G : Digraph V) (e : G.reverse.Edge) :
    (G.edgeRev.symm e : V × V) = (e.1.2, e.1.1) := rfl

/-- The inverse of `G.edgeRev` coincides with `G.reverse.edgeRev`. -/
theorem edgeRev_symm (G : Digraph V) : G.edgeRev.symm = G.reverse.edgeRev := rfl

/-- Applying `edgeRev` twice across `G.reverse` recovers the original edge. -/
@[grind =] theorem reverse_edgeRev_edgeRev (G : Digraph V) (e : G.Edge) :
    (G.reverse.edgeRev : G.reverse.Edge ≃ G.Edge) (G.edgeRev e) = e := rfl

/-- Equivalence between outgoing edges `G.OutEdge x` and out-neighbors `{y : V // G.Adj x y}`. -/
def outEdgeTargetEquiv (G : Digraph V) (x : V) : G.OutEdge x ≃ {y : V // G.Adj x y} where
  toFun e := ⟨e.1.1.2, OutEdge.adj_target e⟩
  invFun y := ⟨⟨(x, y.1), y.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Target vertex extracted by `G.outEdgeTargetEquiv x`. -/
@[simp, grind =] theorem outEdgeTargetEquiv_coe (G : Digraph V) (x : V) (e : G.OutEdge x) :
    (G.outEdgeTargetEquiv x e : V) = e.1.1.2 := rfl

/-- Outgoing edge constructed from an out-neighbor via `(G.outEdgeTargetEquiv x).symm`. -/
@[simp, grind =] theorem outEdgeTargetEquiv_symm_apply (G : Digraph V) (x : V)
    (y : {y : V // G.Adj x y}) :
    (G.outEdgeTargetEquiv x).symm y = ⟨⟨(x, y.1), y.2⟩, rfl⟩ := rfl

/-- Equivalence between incoming edges `G.InEdge x` and in-neighbors `{y : V // G.Adj y x}`. -/
def inEdgeSourceEquiv (G : Digraph V) (x : V) : G.InEdge x ≃ {y : V // G.Adj y x} where
  toFun e := ⟨e.1.1.1, InEdge.adj_source e⟩
  invFun y := ⟨⟨(y.1, x), y.2⟩, rfl⟩
  left_inv := by rintro ⟨⟨⟨_, _⟩, _⟩, rfl⟩; rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl

/-- Source vertex extracted by `G.inEdgeSourceEquiv x`. -/
@[simp, grind =] theorem inEdgeSourceEquiv_coe (G : Digraph V) (x : V) (e : G.InEdge x) :
    (G.inEdgeSourceEquiv x e : V) = e.1.1.1 := rfl

/-- Incoming edge constructed from an in-neighbor via `(G.inEdgeSourceEquiv x).symm`. -/
@[simp, grind =] theorem inEdgeSourceEquiv_symm_apply (G : Digraph V) (x : V)
    (y : {y : V // G.Adj y x}) :
    (G.inEdgeSourceEquiv x).symm y = ⟨⟨(y.1, x), y.2⟩, rfl⟩ := rfl

/-- Equivalence between outgoing edges from `x` in `G` and incoming edges at `x` in `G.reverse`. -/
def outEdgeEquivInEdgeReverse (G : Digraph V) (x : V) : G.OutEdge x ≃ G.reverse.InEdge x where
  toFun e := ⟨G.edgeRev e.1, e.2⟩
  invFun e := ⟨G.edgeRev.symm e.1, e.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

/-- Underlying reversed edge of `G.outEdgeEquivInEdgeReverse x e`. -/
@[simp, grind =] theorem outEdgeEquivInEdgeReverse_coe (G : Digraph V) (x : V) (e : G.OutEdge x) :
    (G.outEdgeEquivInEdgeReverse x e : G.reverse.Edge) = G.edgeRev e.1 := rfl

/-- Underlying edge of `(G.outEdgeEquivInEdgeReverse x).symm e`. -/
@[simp, grind =] theorem outEdgeEquivInEdgeReverse_symm_coe (G : Digraph V) (x : V)
    (e : G.reverse.InEdge x) :
    ((G.outEdgeEquivInEdgeReverse x).symm e : G.Edge) = G.edgeRev.symm e.1 := rfl

/-- Equivalence between incoming edges at `x` in `G` and outgoing edges from `x` in `G.reverse`. -/
def inEdgeEquivOutEdgeReverse (G : Digraph V) (x : V) : G.InEdge x ≃ G.reverse.OutEdge x where
  toFun e := ⟨G.edgeRev e.1, e.2⟩
  invFun e := ⟨G.edgeRev.symm e.1, e.2⟩
  left_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

/-- Underlying reversed edge of `G.inEdgeEquivOutEdgeReverse x e`. -/
@[simp, grind =] theorem inEdgeEquivOutEdgeReverse_coe (G : Digraph V) (x : V) (e : G.InEdge x) :
    (G.inEdgeEquivOutEdgeReverse x e : G.reverse.Edge) = G.edgeRev e.1 := rfl

/-- Underlying edge of `(G.inEdgeEquivOutEdgeReverse x).symm e`. -/
@[simp, grind =] theorem inEdgeEquivOutEdgeReverse_symm_coe (G : Digraph V) (x : V)
    (e : G.reverse.OutEdge x) :
    ((G.inEdgeEquivOutEdgeReverse x).symm e : G.Edge) = G.edgeRev.symm e.1 := rfl

/-- Partition equivalence identifying `(Σ x : V, G.OutEdge x)` with `G.Edge`. -/
def sigmaOutEdgeEquiv (G : Digraph V) : (Σ x : V, G.OutEdge x) ≃ G.Edge where
  toFun p := p.2.1
  invFun e := ⟨e.1.1, ⟨e, rfl⟩⟩
  left_inv := by rintro ⟨_, ⟨_, rfl⟩⟩; rfl
  right_inv := fun _ ↦ rfl

/-- Forward evaluation of `G.sigmaOutEdgeEquiv`. -/
@[simp, grind =] theorem sigmaOutEdgeEquiv_apply (G : Digraph V) (p : Σ x : V, G.OutEdge x) :
    G.sigmaOutEdgeEquiv p = p.2.1 := rfl

/-- Inverse evaluation of `G.sigmaOutEdgeEquiv`. -/
@[simp, grind =] theorem sigmaOutEdgeEquiv_symm_apply (G : Digraph V) (e : G.Edge) :
    G.sigmaOutEdgeEquiv.symm e = ⟨e.1.1, ⟨e, rfl⟩⟩ := rfl

/-- Partition equivalence identifying `(Σ x : V, G.InEdge x)` with `G.Edge`. -/
def sigmaInEdgeEquiv (G : Digraph V) : (Σ x : V, G.InEdge x) ≃ G.Edge where
  toFun p := p.2.1
  invFun e := ⟨e.1.2, ⟨e, rfl⟩⟩
  left_inv := by rintro ⟨_, ⟨_, rfl⟩⟩; rfl
  right_inv := fun _ ↦ rfl

/-- Forward evaluation of `G.sigmaInEdgeEquiv`. -/
@[simp, grind =] theorem sigmaInEdgeEquiv_apply (G : Digraph V) (p : Σ x : V, G.InEdge x) :
    G.sigmaInEdgeEquiv p = p.2.1 := rfl

/-- Inverse evaluation of `G.sigmaInEdgeEquiv`. -/
@[simp, grind =] theorem sigmaInEdgeEquiv_symm_apply (G : Digraph V) (e : G.Edge) :
    G.sigmaInEdgeEquiv.symm e = ⟨e.1.2, ⟨e, rfl⟩⟩ := rfl

end EdgesAndEquivs

section WeightsAndDivergence
variable {V : Type*}

/-- Transport an edge-weight family `a : G.Edge → ℝ` to `G.reverse` via $\check{a}(\check{e}) =
a(e)$. -/
def revWeight (G : Digraph V) (a : G.Edge → ℝ) : G.reverse.Edge → ℝ := fun e ↦ a (G.edgeRev.symm e)

/-- Definitional unfolding of `Digraph.revWeight`. -/
lemma revWeight_def (G : Digraph V) (a : G.Edge → ℝ) :
    G.revWeight a = fun e ↦ a (G.edgeRev.symm e) := rfl

/-- Pointwise evaluation of `G.revWeight a`. -/
@[simp, grind =] theorem revWeight_apply (G : Digraph V) (a : G.Edge → ℝ) (e : G.reverse.Edge) :
    G.revWeight a e = a (G.edgeRev.symm e) := rfl

/-- Evaluating `G.revWeight a` at `G.edgeRev e` recovers `a e`. -/
theorem revWeight_edgeRev (G : Digraph V) (a : G.Edge → ℝ) (e : G.Edge) :
    G.revWeight a (G.edgeRev e) = a e := by simp [revWeight_apply]

/-- Applying `revWeight` twice across `G.reverse` recovers `a`. -/
@[simp] theorem revWeight_revWeight (G : Digraph V) (a : G.Edge → ℝ) :
    G.reverse.revWeight (G.revWeight a) = a := rfl

/-- Square matrix on `V` extending `a : G.Edge → ℝ` by zero outside `G.Adj`. -/
def weightMatrix (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if h : G.Adj x y then a ⟨(x, y), h⟩ else 0

/-- Definitional unfolding of `Digraph.weightMatrix`. -/
lemma weightMatrix_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    G.weightMatrix a = Matrix.of fun x y ↦ if h : G.Adj x y then a ⟨(x, y), h⟩ else 0 := rfl

/-- Entry `(x, y)` of `G.weightMatrix a` on an arc `h : G.Adj x y`. -/
@[simp, grind =] theorem weightMatrix_apply_of_adj (G : Digraph V) [DecidableRel G.Adj]
    (a : G.Edge → ℝ) {x y : V} (h : G.Adj x y) :
    G.weightMatrix a x y = a ⟨(x, y), h⟩ := by simp [weightMatrix_def, h]

/-- Entry `(x, y)` of `G.weightMatrix a` vanishes when `¬ G.Adj x y`. -/
@[simp, grind =] theorem weightMatrix_apply_of_not_adj (G : Digraph V) [DecidableRel G.Adj]
    (a : G.Edge → ℝ) {x y : V} (h : ¬ G.Adj x y) :
    G.weightMatrix a x y = 0 := by simp [weightMatrix_def, h]

/-- Reversing edges and weights transposes `G.weightMatrix a`. -/
@[simp] theorem weightMatrix_reverse (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    G.reverse.weightMatrix (G.revWeight a) = (G.weightMatrix a)ᵀ := by
  ext x y
  by_cases h : G.Adj y x
  · have hr : G.reverse.Adj x y := G.reverse_adj.mpr h
    rw [weightMatrix_apply_of_adj _ _ hr, Matrix.transpose_apply,
      weightMatrix_apply_of_adj _ _ h, revWeight_apply]; rfl
  · have hr : ¬ G.reverse.Adj x y := fun hxy ↦ h (G.reverse_adj.mp hxy)
    rw [weightMatrix_apply_of_not_adj _ _ hr, Matrix.transpose_apply,
      weightMatrix_apply_of_not_adj _ _ h]

section FiniteWeights
variable [Fintype V] [DecidableEq V]

/-- Total outgoing edge weight `∑ e : G.OutEdge x, a e.1` leaving vertex `x`. -/
def outWeightSum (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) : ℝ :=
  ∑ e : G.OutEdge x, a e.1

/-- Definitional unfolding of `Digraph.outWeightSum`. -/
lemma outWeightSum_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) :
    G.outWeightSum a x = ∑ e : G.OutEdge x, a e.1 := rfl

/-- Total incoming edge weight `∑ e : G.InEdge x, a e.1` entering vertex `x`. -/
def inWeightSum (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) : ℝ :=
  ∑ e : G.InEdge x, a e.1

/-- Definitional unfolding of `Digraph.inWeightSum`. -/
lemma inWeightSum_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) :
    G.inWeightSum a x = ∑ e : G.InEdge x, a e.1 := rfl

/-- Divergence of an edge-weight family at vertex `x`: incoming weight minus outgoing weight
$\mathrm{div}(a)(x) = \sum_{e_+ = x} a(e) - \sum_{e_- = x} a(e)$. -/
def divergence (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) : ℝ :=
  G.inWeightSum a x - G.outWeightSum a x

/-- Definitional unfolding of `Digraph.divergence`. -/
lemma divergence_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) (x : V) :
    G.divergence a x = G.inWeightSum a x - G.outWeightSum a x := rfl

/-- The matrix weighted out-degree of `G.weightMatrix a` at `x` equals `G.outWeightSum a x`. -/
@[simp] theorem outWeight_weightMatrix (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (x : V) : (G.weightMatrix a).outWeight x = G.outWeightSum a x := by
  rw [Matrix.outWeight_def, outWeightSum_def]
  calc ∑ y : V, G.weightMatrix a x y
      = ∑ y ∈ univ.filter (G.Adj x), G.weightMatrix a x y :=
        (Finset.sum_filter_of_ne fun y _ hne ↦ by
          by_contra hadj; exact hne (G.weightMatrix_apply_of_not_adj a hadj)).symm
    _ = ∑ y : {y : V // G.Adj x y}, G.weightMatrix a x y.1 :=
        Finset.sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = ∑ y : {y : V // G.Adj x y}, a ⟨(x, y.1), y.2⟩ :=
        Finset.sum_congr rfl fun y _ ↦ G.weightMatrix_apply_of_adj a y.2
    _ = ∑ e : G.OutEdge x, a e.1 :=
        Equiv.sum_comp (G.outEdgeTargetEquiv x).symm (fun e : G.OutEdge x ↦ a e.1)

/-- The matrix weighted in-degree of `G.weightMatrix a` at `x` equals `G.inWeightSum a x`. -/
@[simp] theorem inWeight_weightMatrix (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (x : V) : (G.weightMatrix a).inWeight x = G.inWeightSum a x := by
  rw [Matrix.inWeight_def, inWeightSum_def]
  calc ∑ y : V, G.weightMatrix a y x
      = ∑ y ∈ univ.filter (fun y ↦ G.Adj y x), G.weightMatrix a y x :=
        (Finset.sum_filter_of_ne fun y _ hne ↦ by
          by_contra hadj; exact hne (G.weightMatrix_apply_of_not_adj a hadj)).symm
    _ = ∑ y : {y : V // G.Adj y x}, G.weightMatrix a y.1 x :=
        Finset.sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = ∑ y : {y : V // G.Adj y x}, a ⟨(y.1, x), y.2⟩ :=
        Finset.sum_congr rfl fun y _ ↦ G.weightMatrix_apply_of_adj a y.2
    _ = ∑ e : G.InEdge x, a e.1 :=
        Equiv.sum_comp (G.inEdgeSourceEquiv x).symm (fun e : G.InEdge x ↦ a e.1)

/-- Outgoing weight sum on `G.reverse` with reversed weights equals incoming weight sum on `G`. -/
@[simp, grind =] theorem outWeightSum_reverse (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (x : V) : G.reverse.outWeightSum (G.revWeight a) x = G.inWeightSum a x := by
  rw [outWeightSum_def, inWeightSum_def]
  exact (Equiv.sum_comp (G.inEdgeEquivOutEdgeReverse x)
    (fun e : G.reverse.OutEdge x ↦ G.revWeight a e.1)).symm.trans
    (Finset.sum_congr rfl fun e _ ↦ by simp)

/-- Incoming weight sum on `G.reverse` with reversed weights equals outgoing weight sum on `G`. -/
@[simp, grind =] theorem inWeightSum_reverse (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (x : V) : G.reverse.inWeightSum (G.revWeight a) x = G.outWeightSum a x := by
  rw [inWeightSum_def, outWeightSum_def]
  exact (Equiv.sum_comp (G.outEdgeEquivInEdgeReverse x)
    (fun e : G.reverse.InEdge x ↦ G.revWeight a e.1)).symm.trans
    (Finset.sum_congr rfl fun e _ ↦ by simp)

/-- Reversing all arcs negates vertex divergence. -/
@[simp, grind =] theorem divergence_reverse (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ)
    (x : V) : G.reverse.divergence (G.revWeight a) x = -G.divergence a x := by
  simp only [divergence_def, inWeightSum_reverse, outWeightSum_reverse, neg_sub]

/-- Summing outgoing weights over all vertices sums `a` over all directed edges. -/
theorem sum_outWeightSum_eq_sum_edge (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    ∑ x : V, G.outWeightSum a x = ∑ e : G.Edge, a e := by
  simp_rw [outWeightSum_def]
  exact (Fintype.sum_sigma (f := fun p : Σ x : V, G.OutEdge x ↦ a p.2.1)).symm.trans
    (Equiv.sum_comp G.sigmaOutEdgeEquiv a)

/-- Summing incoming weights over all vertices sums `a` over all directed edges. -/
theorem sum_inWeightSum_eq_sum_edge (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    ∑ x : V, G.inWeightSum a x = ∑ e : G.Edge, a e := by
  simp_rw [inWeightSum_def]
  exact (Fintype.sum_sigma (f := fun p : Σ x : V, G.InEdge x ↦ a p.2.1)).symm.trans
    (Equiv.sum_comp G.sigmaInEdgeEquiv a)

/-- Conservation law: the sum of divergences over all vertices of a finite digraph vanishes. -/
@[simp, grind =] theorem sum_divergence_eq_zero (G : Digraph V) [DecidableRel G.Adj]
    (a : G.Edge → ℝ) : ∑ x : V, G.divergence a x = 0 := by
  simp_rw [divergence_def, Finset.sum_sub_distrib, sum_inWeightSum_eq_sum_edge,
    sum_outWeightSum_eq_sum_edge, sub_self]

/-- Edge weights have zero divergence everywhere if and only if `G.weightMatrix a` is
weight-balanced (`outWeight = inWeight` at every vertex). -/
theorem divergence_eq_zero_iff_isWeightBalanced (G : Digraph V) [DecidableRel G.Adj]
    (a : G.Edge → ℝ) :
    (∀ x : V, G.divergence a x = 0) ↔ (G.weightMatrix a).IsWeightBalanced := by
  rw [Matrix.isWeightBalanced_iff]
  refine forall_congr' fun x ↦ ?_
  rw [divergence_def, outWeight_weightMatrix, inWeight_weightMatrix, sub_eq_zero, eq_comm]

end FiniteWeights
end WeightsAndDivergence

section TransGenHelpers
variable {V : Type*}

/-- Under positive-step strong connectivity (`∀ u v, TransGen G.Adj u v`), every vertex `x` has at
least one outgoing edge. -/
theorem nonempty_outEdge_of_transGen {G : Digraph V}
    (hconn : ∀ u v : V, TransGen G.Adj u v) (x : V) : Nonempty (G.OutEdge x) := by
  obtain ⟨y, hxy, -⟩ := TransGen.head'_iff.mp (hconn x x)
  exact ⟨⟨⟨(x, y), hxy⟩, rfl⟩⟩

/-- Under positive-step strong connectivity (`∀ u v, TransGen G.Adj u v`), every vertex `x` has at
least one incoming edge. -/
theorem nonempty_inEdge_of_transGen {G : Digraph V}
    (hconn : ∀ u v : V, TransGen G.Adj u v) (x : V) : Nonempty (G.InEdge x) := by
  cases hconn x x with
  | single hxx => exact ⟨⟨⟨(x, x), hxx⟩, rfl⟩⟩
  | @tail y _ _ hyx => exact ⟨⟨⟨(y, x), hyx⟩, rfl⟩⟩

/-- Positive-step strong connectivity is invariant under reversing all arcs of `G`. -/
theorem forall_transGen_reverse_iff {G : Digraph V} :
    (∀ x y : V, TransGen G.reverse.Adj x y) ↔ ∀ x y : V, TransGen G.Adj x y := by
  simp only [G.transGen_reverse_iff]; exact forall_comm

/-- On a vertex type with at least two vertices, positive-step strong connectivity (`TransGen`)
coincides with reflexive-transitive strong connectivity (`ReflTransGen`). -/
theorem forall_transGen_iff_forall_reflTransGen [Nontrivial V] {G : Digraph V} :
    (∀ x y : V, TransGen G.Adj x y) ↔ ∀ x y : V, ReflTransGen G.Adj x y := by
  refine ⟨fun h x y ↦ (h x y).to_reflTransGen, fun h x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy
    obtain ⟨z, hzx⟩ := exists_ne x
    exact ((reflTransGen_iff_eq_or_transGen.mp (h x z)).resolve_left hzx).trans
      ((reflTransGen_iff_eq_or_transGen.mp (h z x)).resolve_left hzx.symm)
  · exact (reflTransGen_iff_eq_or_transGen.mp (h x y)).resolve_left (Ne.symm hxy)

end TransGenHelpers
end Digraph

/-! ### RWRE transition matrices, path-law kernels, and Dirichlet environment laws -/

open scoped Digraph

namespace ProbabilityTheory
section EnvAndMatrix
variable {V : Type*}

/-- Space of local transition environments on a digraph `G`, assigning to each vertex `x` a real
Euclidean vector indexed by `G.OutEdge x`. -/
abbrev Env (G : Digraph V) : Type _ := ∀ x : V, EuclideanSpace ℝ (G.OutEdge x)

/-- Square transition-weight matrix associated to an environment `ω : Env G`, equal to
`ω x ⟨⟨(x, y), h⟩, rfl⟩` when `h : G.Adj x y` and `0` otherwise. -/
def envMatrix (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) : Matrix V V ℝ :=
  Matrix.of fun x y ↦ if h : G.Adj x y then ω x ⟨⟨(x, y), h⟩, rfl⟩ else 0

/-- Definitional unfolding of `ProbabilityTheory.envMatrix`. -/
lemma envMatrix_def (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) :
    envMatrix G ω = Matrix.of fun x y ↦ if h : G.Adj x y then ω x ⟨⟨(x, y), h⟩, rfl⟩ else 0 := rfl

/-- Entry `(x, y)` of `envMatrix G ω` along an arc `h : G.Adj x y`. -/
@[simp, grind =] theorem envMatrix_apply_of_adj (G : Digraph V) [DecidableRel G.Adj] (ω : Env G)
    {x y : V} (h : G.Adj x y) :
    envMatrix G ω x y = ω x ⟨⟨(x, y), h⟩, rfl⟩ := by simp [envMatrix_def, h]

/-- Entry `(x, y)` of `envMatrix G ω` vanishes when `¬ G.Adj x y`. -/
@[simp, grind =] theorem envMatrix_apply_of_not_adj (G : Digraph V) [DecidableRel G.Adj] (ω : Env G)
    {x y : V} (h : ¬ G.Adj x y) :
    envMatrix G ω x y = 0 := by simp [envMatrix_def, h]

/-- The environment-to-matrix map `envMatrix G` is continuous. -/
@[fun_prop] theorem continuous_envMatrix (G : Digraph V) [DecidableRel G.Adj] :
    Continuous (envMatrix G) := by
  refine continuous_matrix fun x y ↦ ?_
  by_cases h : G.Adj x y
  · let e : G.OutEdge x := ⟨⟨(x, y), h⟩, rfl⟩
    simp only [envMatrix_apply_of_adj G _ h]
    exact (PiLp.continuous_apply 2 (fun _ : G.OutEdge x ↦ ℝ) e).comp (continuous_apply x)
  · simp only [envMatrix_apply_of_not_adj G _ h]; exact continuous_const

/-- The environment-to-matrix map `envMatrix G` is globally measurable. -/
@[fun_prop] theorem measurable_envMatrix (G : Digraph V) [DecidableRel G.Adj] :
    Measurable (envMatrix G) := by
  rw [Matrix.measurable_iff]; intro x y
  by_cases h : G.Adj x y
  · let e : G.OutEdge x := ⟨⟨(x, y), h⟩, rfl⟩
    simp only [envMatrix_apply_of_adj G _ h]
    exact ((measurable_pi_apply e).comp
      (WithLp.measurable_ofLp 2 (G.OutEdge x → ℝ))).comp (measurable_pi_apply x)
  · simp only [envMatrix_apply_of_not_adj G _ h]; exact measurable_const

section FiniteSimplex
variable [Fintype V] [DecidableEq V]

/-- The strictly positive row-stochastic environment locus
`{ω : Env G | (∀ x e, 0 < ω x e) ∧ ∀ x, ∑ e, ω x e = 1}`. -/
def posSimplexEnv (G : Digraph V) [DecidableRel G.Adj] : Set (Env G) :=
  {ω | (∀ x e, 0 < ω x e) ∧ ∀ x, ∑ e, ω x e = 1}

/-- Definitional unfolding of `ProbabilityTheory.posSimplexEnv`. -/
lemma posSimplexEnv_def (G : Digraph V) [DecidableRel G.Adj] :
    posSimplexEnv G = {ω | (∀ x e, 0 < ω x e) ∧ ∀ x, ∑ e, ω x e = 1} := rfl

/-- Membership characterization for `posSimplexEnv G`. -/
@[simp, grind =] theorem mem_posSimplexEnv_iff {G : Digraph V} [DecidableRel G.Adj] {ω : Env G} :
    ω ∈ posSimplexEnv G ↔ (∀ x e, 0 < ω x e) ∧ ∀ x, ∑ e, ω x e = 1 := Iff.rfl

/-- The strictly positive simplex environment set `posSimplexEnv G` is measurable. -/
theorem measurableSet_posSimplexEnv (G : Digraph V) [DecidableRel G.Adj] :
    MeasurableSet (posSimplexEnv G) := by
  have heval (x : V) (e : G.OutEdge x) : Measurable fun ω : Env G ↦ ω x e :=
    ((measurable_pi_apply e).comp (WithLp.measurable_ofLp 2 _)).comp (measurable_pi_apply x)
  have heq : posSimplexEnv G =
      (⋂ x : V, ⋂ e : G.OutEdge x, {ω : Env G | 0 < ω x e}) ∩
        (⋂ x : V, {ω : Env G | ∑ e : G.OutEdge x, ω x e = 1}) := by
    ext ω; simp [posSimplexEnv_def]
  rw [heq]
  exact (MeasurableSet.iInter fun x ↦ MeasurableSet.iInter fun e ↦
    measurableSet_lt measurable_const (heval x e)).inter
    (MeasurableSet.iInter fun x ↦
      measurableSet_eq_fun (Finset.measurable_sum univ fun e _ ↦ heval x e) measurable_const)

/-- Summing row `(x, ·)` of `envMatrix G ω` equals summing `ω x` over `G.OutEdge x`. -/
theorem sum_envMatrix_row (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) (x : V) :
    ∑ y : V, envMatrix G ω x y = ∑ e : G.OutEdge x, ω x e := by
  calc ∑ y : V, envMatrix G ω x y
      = ∑ y ∈ univ.filter (G.Adj x), envMatrix G ω x y :=
        (Finset.sum_filter_of_ne fun y _ hne ↦ by
          by_contra hadj; exact hne (envMatrix_apply_of_not_adj G ω hadj)).symm
    _ = ∑ y : {y : V // G.Adj x y}, envMatrix G ω x y.1 :=
        Finset.sum_subtype _ (fun _ ↦ by simp only [mem_filter, mem_univ, true_and]) _
    _ = ∑ y : {y : V // G.Adj x y}, ω x ⟨⟨(x, y.1), y.2⟩, rfl⟩ :=
        Finset.sum_congr rfl fun y _ ↦ envMatrix_apply_of_adj G ω y.2
    _ = ∑ e : G.OutEdge x, ω x e :=
        Equiv.sum_comp (G.outEdgeTargetEquiv x).symm (fun e : G.OutEdge x ↦ ω x e)

/-- Every environment in `posSimplexEnv G` induces a row-stochastic matrix `envMatrix G ω`. -/
theorem isStochasticMatrix_envMatrix {G : Digraph V} [DecidableRel G.Adj] {ω : Env G}
    (hω : ω ∈ posSimplexEnv G) : IsStochasticMatrix (envMatrix G ω) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · by_cases h : G.Adj x y
    · rw [envMatrix_apply_of_adj G ω h]; exact (hω.1 x _).le
    · rw [envMatrix_apply_of_not_adj G ω h]
  · rw [sum_envMatrix_row, hω.2 x]

private lemma nonempty_quiverPath_of_transGen {G : Digraph V} [DecidableRel G.Adj] {ω : Env G}
    (hω : ω ∈ posSimplexEnv G) {x y : V} (hxy : TransGen G.Adj x y) :
    ∃ p : @Quiver.Path V (envMatrix G ω).toQuiver x y,
      0 < @Quiver.Path.length V (envMatrix G ω).toQuiver x y p := by
  induction hxy with
  | @single z hxz =>
    have hpos : 0 < envMatrix G ω x z := by
      rw [envMatrix_apply_of_adj G ω hxz]; exact hω.1 x _
    exact ⟨@Quiver.Path.cons V (envMatrix G ω).toQuiver x x z
      (@Quiver.Path.nil V (envMatrix G ω).toQuiver x) ⟨hpos⟩, Nat.one_pos⟩
  | @tail b c _ hbc ih =>
    obtain ⟨p, _⟩ := ih
    have hpos : 0 < envMatrix G ω b c := by
      rw [envMatrix_apply_of_adj G ω hbc]; exact hω.1 b _
    exact ⟨@Quiver.Path.cons V (envMatrix G ω).toQuiver x b c p ⟨hpos⟩, by
      rw [@Quiver.Path.length_cons V (envMatrix G ω).toQuiver]; exact Nat.succ_pos _⟩

/-- Under positive-step strong connectivity of `G`, every environment in `posSimplexEnv G` induces
an irreducible transition matrix `envMatrix G ω`. -/
theorem isIrreducible_envMatrix {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {ω : Env G} (hω : ω ∈ posSimplexEnv G) :
    (envMatrix G ω).IsIrreducible :=
  ⟨(isStochasticMatrix_envMatrix hω).nonneg,
    fun x y ↦ nonempty_quiverPath_of_transGen hω (hconn x y)⟩

/-- Entrywise `ℝ≥0` coercion of `envMatrix G ω` belongs to `Matrix.rowStochastic ℝ≥0 V` whenever
`ω ∈ posSimplexEnv G`. -/
theorem envMatrix_toNNReal_mem_rowStochastic {G : Digraph V} [DecidableRel G.Adj] {ω : Env G}
    (hω : ω ∈ posSimplexEnv G) :
    (Matrix.of fun x y ↦ (envMatrix G ω x y).toNNReal) ∈ Matrix.rowStochastic ℝ≥0 V := by
  have hst := isStochasticMatrix_envMatrix hω
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun _ _ ↦ zero_le, fun x ↦ ?_⟩
  apply NNReal.coe_injective; push_cast
  calc ∑ y : V, ((Matrix.of (fun x y ↦ (envMatrix G ω x y).toNNReal) x y : ℝ≥0) : ℝ)
      = ∑ y : V, envMatrix G ω x y :=
        Finset.sum_congr rfl fun y _ ↦ Real.coe_toNNReal _ (hst.nonneg x y)
    _ = 1 := hst.row_sum x

end FiniteSimplex
end EnvAndMatrix

section QuenchedAndAnnealed
variable {V : Type*} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- Single-step Markov transition kernel in environment `ω`, equal to the transition kernel of
`envMatrix G ω` when `ω ∈ posSimplexEnv G` and `Kernel.id` outside `posSimplexEnv G`. -/
noncomputable def envStepKernel (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) : Kernel V V := by
  classical
  exact if hω : ω ∈ posSimplexEnv G then
    Matrix.rowStochastic.toKernel
      ⟨Matrix.of fun x y ↦ (envMatrix G ω x y).toNNReal, envMatrix_toNNReal_mem_rowStochastic hω⟩
  else Kernel.id

/-- Definitional unfolding of `ProbabilityTheory.envStepKernel`. -/
lemma envStepKernel_def (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) :
    envStepKernel G ω =
      let _ := Classical.propDecidable (ω ∈ posSimplexEnv G)
      if hω : ω ∈ posSimplexEnv G then
        Matrix.rowStochastic.toKernel
          ⟨Matrix.of fun x y ↦ (envMatrix G ω x y).toNNReal,
            envMatrix_toNNReal_mem_rowStochastic hω⟩
      else Kernel.id := by classical rfl

/-- `envStepKernel G ω` is a Markov kernel for every environment `ω : Env G`. -/
instance instIsMarkovKernelEnvStepKernel (G : Digraph V) [DecidableRel G.Adj] (ω : Env G) :
    IsMarkovKernel (envStepKernel G ω) := by
  classical rw [envStepKernel_def]; split_ifs <;> infer_instance

/-- Singleton transition probability of `envStepKernel G ω` for `ω ∈ posSimplexEnv G`. -/
@[simp] theorem envStepKernel_apply_singleton_of_mem {G : Digraph V} [DecidableRel G.Adj]
    {ω : Env G} (hω : ω ∈ posSimplexEnv G) (x y : V) :
    envStepKernel G ω x {y} = ENNReal.ofReal (envMatrix G ω x y) := by
  simp [envStepKernel_def, hω]; rfl

/-- Outside `posSimplexEnv G`, `envStepKernel G ω` defaults to `Kernel.id`. -/
@[simp] theorem envStepKernel_of_notMem {G : Digraph V} [DecidableRel G.Adj] {ω : Env G}
    (hω : ¬ ω ∈ posSimplexEnv G) :
    envStepKernel G ω = Kernel.id := by simp [envStepKernel_def, hω]

private lemma measurable_envStepKernel_singleton (G : Digraph V) [DecidableRel G.Adj] (x y : V) :
    Measurable fun ω : Env G ↦ envStepKernel G ω x {y} := by
  classical
  have hpiece : (fun ω : Env G ↦ envStepKernel G ω x {y}) =
      (posSimplexEnv G).piecewise (fun ω ↦ ENNReal.ofReal (envMatrix G ω x y))
        (fun _ ↦ (Kernel.id : Kernel V V) x {y}) := by
    ext ω; by_cases hω : ω ∈ posSimplexEnv G <;> simp [hω]
  rw [hpiece]
  exact Measurable.piecewise (measurableSet_posSimplexEnv G)
    (ENNReal.measurable_ofReal.comp
      ((Matrix.measurable_apply (i := x) (j := y)).comp (measurable_envMatrix G)))
    measurable_const

/-- Quenched path law $P_{z, \omega}$ on `ℕ → V` of the random walk in environment `ω` started at
vertex `z : V`. -/
noncomputable def quenchedLaw (G : Digraph V) [DecidableRel G.Adj] (z : V) (ω : Env G) :
    Measure (ℕ → V) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac z) (envStepKernel G ω)

/-- Definitional unfolding of `ProbabilityTheory.quenchedLaw`. -/
lemma quenchedLaw_def (G : Digraph V) [DecidableRel G.Adj] (z : V) (ω : Env G) :
    quenchedLaw G z ω =
      TauCeti.Probability.markovChainLaw (Measure.dirac z) (envStepKernel G ω) := rfl

/-- For every starting vertex `z` and environment `ω`, `quenchedLaw G z ω` is a probability
measure on `ℕ → V`. -/
instance instIsProbabilityMeasureQuenchedLaw (G : Digraph V) [DecidableRel G.Adj] (z : V)
    (ω : Env G) : IsProbabilityMeasure (quenchedLaw G z ω) :=
  inferInstanceAs (IsProbabilityMeasure (TauCeti.Probability.markovChainLaw _ _))

/-- Time-zero marginal of `quenchedLaw G z ω` is the Dirac mass at `z`. -/
@[simp] theorem quenchedLaw_map_eval_zero (G : Digraph V) [DecidableRel G.Adj] (z : V)
    (ω : Env G) : (quenchedLaw G z ω).map (fun path ↦ path 0) = Measure.dirac z :=
  TauCeti.Probability.markovChainLaw_map_eval_zero _ _

/-- Finite-path singleton mass under `quenchedLaw G z ω`. -/
theorem quenchedLaw_map_prefix_apply_singleton (G : Digraph V) [DecidableRel G.Adj] (z : V)
    (ω : Env G) (n : ℕ) (w : Fin (n + 1) → V) :
    ((quenchedLaw G z ω).map fun path (i : Fin (n + 1)) ↦ path i.1) {w} =
      Measure.dirac z {w 0} * ∏ i : Fin n, envStepKernel G ω (w i.castSucc) {w i.succ} :=
  TauCeti.Probability.markovChainLaw_map_prefix_apply_singleton _ _ n w

private lemma measurable_quenchedLaw_prefix_apply (G : Digraph V) [DecidableRel G.Adj] (z : V)
    (n : ℕ) (T : Set (Fin (n + 1) → V)) :
    Measurable fun ω : Env G ↦
      ((quenchedLaw G z ω).map fun path (i : Fin (n + 1)) ↦ path i.1) T := by
  classical
  have hsum (ω : Env G) :
      ((quenchedLaw G z ω).map fun path (i : Fin (n + 1)) ↦ path i.1) T =
        ∑ w ∈ univ.filter (· ∈ T),
          Measure.dirac z {w 0} * ∏ i : Fin n, envStepKernel G ω (w i.castSucc) {w i.succ} := by
    let μ := (quenchedLaw G z ω).map fun path (i : Fin (n + 1)) ↦ path i.1
    have hT : T = ⋃ w ∈ univ.filter (· ∈ T), ({w} : Set (Fin (n + 1) → V)) := by ext w; simp
    calc μ T = μ (⋃ w ∈ univ.filter (· ∈ T), ({w} : Set (Fin (n + 1) → V))) := by rw [← hT]
      _ = ∑ w ∈ univ.filter (· ∈ T), μ {w} :=
          measure_biUnion_finset (fun u _ v _ huv ↦ Set.disjoint_singleton.mpr huv)
            (fun w _ ↦ measurableSet_singleton w)
      _ = _ := Finset.sum_congr rfl fun w _ ↦ quenchedLaw_map_prefix_apply_singleton G z ω n w
  simp_rw [hsum]
  exact Finset.measurable_sum _ fun w _ ↦ measurable_const.mul
    (Finset.measurable_prod _ fun i _ ↦
      measurable_envStepKernel_singleton G (w i.castSucc) (w i.succ))

/-- The quenched law `ω ↦ quenchedLaw G z ω` is measurable from `Env G` to `Measure (ℕ → V)`. -/
theorem measurable_quenchedLaw (G : Digraph V) [DecidableRel G.Adj] (z : V) :
    Measurable (quenchedLaw G z) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  refine MeasurableSpace.induction_on_inter
    (C := fun t _ ↦ Measurable fun ω : Env G ↦ quenchedLaw G z ω t)
    generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders ?_ ?_ ?_ ?_ s hs
  · simp
  · intro t ht
    obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders t).mp ht
    let n : ℕ := I.sup id
    let r : (Fin (n + 1) → V) → (∀ i : I, V) :=
      fun w i ↦ w ⟨i.1, Nat.lt_succ_of_le (Finset.le_sup (f := id) i.2)⟩
    have hr : Measurable r := Measurable.of_eval fun i ↦ measurable_pi_apply _
    have hcyl : cylinder I S =
        (fun path : ℕ → V ↦ fun i : Fin (n + 1) ↦ path i.1) ⁻¹' (r ⁻¹' S) := by ext path; rfl
    have heval (ω : Env G) :
        quenchedLaw G z ω (cylinder I S) =
          ((quenchedLaw G z ω).map fun path (i : Fin (n + 1)) ↦ path i.1) (r ⁻¹' S) := by
      rw [Measure.map_apply (by fun_prop) (hr hS), hcyl]
    simp_rw [heval]; exact measurable_quenchedLaw_prefix_apply G z n (r ⁻¹' S)
  · intro t ht iht
    have hcompl (ω : Env G) : quenchedLaw G z ω tᶜ = 1 - quenchedLaw G z ω t :=
      prob_compl_eq_one_sub ht
    simp_rw [hcompl]; exact measurable_const.sub iht
  · intro f hdisj hf ihf
    have hiUnion (ω : Env G) : quenchedLaw G z ω (⋃ k, f k) = ∑' k, quenchedLaw G z ω (f k) :=
      measure_iUnion hdisj hf
    simp_rw [hiUnion]; exact Measurable.tsum ihf

/-- Quenched RWRE Markov kernel `Env G ↝ (ℕ → V)` sending `ω` to `quenchedLaw G z ω`. -/
noncomputable def quenchedKernel (G : Digraph V) [DecidableRel G.Adj] (z : V) :
    Kernel (Env G) (ℕ → V) where
  toFun := quenchedLaw G z
  measurable' := measurable_quenchedLaw G z

/-- Definitional unfolding of `ProbabilityTheory.quenchedKernel`. -/
lemma quenchedKernel_def (G : Digraph V) [DecidableRel G.Adj] (z : V) :
    quenchedKernel G z = ⟨quenchedLaw G z, measurable_quenchedLaw G z⟩ := rfl

/-- Evaluating `quenchedKernel G z` at `ω` gives `quenchedLaw G z ω`. -/
@[simp, grind =] theorem quenchedKernel_apply (G : Digraph V) [DecidableRel G.Adj] (z : V)
    (ω : Env G) : quenchedKernel G z ω = quenchedLaw G z ω := rfl

/-- `quenchedKernel G z` is a genuine Markov kernel from `Env G` to path space `ℕ → V`. -/
instance instIsMarkovKernelQuenchedKernel (G : Digraph V) [DecidableRel G.Adj] (z : V) :
    IsMarkovKernel (quenchedKernel G z) := ⟨fun ω ↦ instIsProbabilityMeasureQuenchedLaw G z ω⟩

/-- Annealed path law on `ℕ → V` of the RWRE with environmental law `P : Measure (Env G)` started
at `z : V`, defined as the path marginal `(P ⊗ₘ quenchedKernel G z).map Prod.snd`. -/
noncomputable def annealedLaw (G : Digraph V) [DecidableRel G.Adj] (P : Measure (Env G)) (z : V) :
    Measure (ℕ → V) := (P ⊗ₘ quenchedKernel G z).map Prod.snd

/-- Definitional unfolding of `ProbabilityTheory.annealedLaw`. -/
lemma annealedLaw_def (G : Digraph V) [DecidableRel G.Adj] (P : Measure (Env G)) (z : V) :
    annealedLaw G P z = (P ⊗ₘ quenchedKernel G z).map Prod.snd := rfl

/-- On any s-finite environmental measure `P`, the annealed path law equals the kernel composition
`quenchedKernel G z ∘ₘ P`. -/
theorem annealedLaw_eq_comp (G : Digraph V) [DecidableRel G.Adj] (P : Measure (Env G)) [SFinite P]
    (z : V) : annealedLaw G P z = quenchedKernel G z ∘ₘ P :=
  Measure.snd_compProd P (quenchedKernel G z)

/-- When `P` is a probability measure on `Env G`, `annealedLaw G P z` is a probability measure on
`ℕ → V`. -/
instance instIsProbabilityMeasureAnnealedLaw (G : Digraph V) [DecidableRel G.Adj]
    (P : Measure (Env G)) [IsProbabilityMeasure P] (z : V) :
    IsProbabilityMeasure (annealedLaw G P z) :=
  ⟨by rw [annealedLaw_def, Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ,
    measure_univ]⟩

/-- Joint environment-trajectory rectangle formula
`(P ⊗ₘ quenchedKernel G z) (A ×ˢ B) = ∫⁻ ω in A, quenchedLaw G z ω B ∂P`. -/
theorem compProd_quenchedKernel_apply_prod (G : Digraph V) [DecidableRel G.Adj]
    (P : Measure (Env G)) [SFinite P] (z : V) {A : Set (Env G)} {B : Set (ℕ → V)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (P ⊗ₘ quenchedKernel G z) (A ×ˢ B) = ∫⁻ ω in A, quenchedLaw G z ω B ∂P := by
  rw [Measure.compProd_apply_prod hA hB]; rfl

end QuenchedAndAnnealed

section DirichletEnv
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Product Dirichlet environmental measure $\mathbb{P}_{\mathcal{D}}^{(a)} = \bigotimes_{x \in V}
\mathcal{D}((a_e)_{e \in \mathcal{E}_x})$ on `Env G`. -/
noncomputable def dirichletEnvMeasure (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    Measure (Env G) :=
  Measure.pi fun x ↦ TauCeti.Probability.dirichletMeasure (fun e : G.OutEdge x ↦ a e.1)

/-- Definitional unfolding of `ProbabilityTheory.dirichletEnvMeasure`. -/
lemma dirichletEnvMeasure_def (G : Digraph V) [DecidableRel G.Adj] (a : G.Edge → ℝ) :
    dirichletEnvMeasure G a =
      Measure.pi fun x ↦ TauCeti.Probability.dirichletMeasure (fun e : G.OutEdge x ↦ a e.1) := rfl

private lemma sigmaFinite_dirichletMeasure {ι : Type*} [Fintype ι] (b : ι → ℝ) :
    SigmaFinite (TauCeti.Probability.dirichletMeasure b) := by
  by_cases hv : Nonempty ι ∧ ∀ i, 0 < b i
  · obtain ⟨hι, hb⟩ := hv; let _ : Nonempty ι := hι
    let _ := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure hb; infer_instance
  · rw [TauCeti.Probability.dirichletMeasure_eq_zero_of_invalid hv]; infer_instance

/-- When every vertex has at least one outgoing edge and every edge weight `a e` is strictly
positive, `dirichletEnvMeasure G a` is a probability measure on `Env G`. -/
theorem isProbabilityMeasure_dirichletEnvMeasure (G : Digraph V) [DecidableRel G.Adj]
    [∀ x, Nonempty (G.OutEdge x)] {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    IsProbabilityMeasure (dirichletEnvMeasure G a) := by
  rw [dirichletEnvMeasure_def]
  let _ (x : V) := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (a := fun e : G.OutEdge x ↦ a e.1) (fun e ↦ ha e.1)
  infer_instance

/-- Under positive-step strong connectivity (`∀ x y, TransGen G.Adj x y`) and positive edge weights,
`dirichletEnvMeasure G a` is a probability measure on `Env G`. -/
theorem isProbabilityMeasure_dirichletEnvMeasure_of_transGen {G : Digraph V} [DecidableRel G.Adj]
    (hconn : ∀ x y : V, TransGen G.Adj x y) {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) :
    IsProbabilityMeasure (dirichletEnvMeasure G a) := by
  let _ (x : V) : Nonempty (G.OutEdge x) := G.nonempty_outEdge_of_transGen hconn x
  exact isProbabilityMeasure_dirichletEnvMeasure G ha

/-- Coordinate projection at vertex `x` under `dirichletEnvMeasure G a` has law
`dirichletMeasure (fun e : G.OutEdge x ↦ a e.1)`. -/
@[simp] theorem eval_dirichletEnvMeasure (G : Digraph V) [DecidableRel G.Adj]
    [∀ x, Nonempty (G.OutEdge x)] {a : G.Edge → ℝ} (ha : ∀ e, 0 < a e) (x : V) :
    (dirichletEnvMeasure G a).map (Function.eval x) =
      TauCeti.Probability.dirichletMeasure (fun e : G.OutEdge x ↦ a e.1) := by
  rw [dirichletEnvMeasure_def]
  let _ (y : V) := TauCeti.Probability.isProbabilityMeasure_dirichletMeasure
    (a := fun e : G.OutEdge y ↦ a e.1) (fun e ↦ ha e.1)
  exact (MeasureTheory.measurePreserving_eval _ x).map_eq

/-- Under `dirichletEnvMeasure G a`, almost every environment belongs to `posSimplexEnv G`. -/
theorem ae_mem_posSimplexEnv_dirichletEnvMeasure (G : Digraph V) [DecidableRel G.Adj]
    (a : G.Edge → ℝ) : ∀ᵐ ω ∂dirichletEnvMeasure G a, ω ∈ posSimplexEnv G := by
  rw [dirichletEnvMeasure_def]
  let μ : ∀ x : V, Measure (EuclideanSpace ℝ (G.OutEdge x)) :=
    fun x ↦ TauCeti.Probability.dirichletMeasure (fun e : G.OutEdge x ↦ a e.1)
  let _ (x : V) : SigmaFinite (μ x) := sigmaFinite_dirichletMeasure _
  have hpos : ∀ᵐ ω ∂Measure.pi μ, ∀ x : V, ∀ e : G.OutEdge x, 0 < ω x e :=
    Filter.eventually_all.mpr fun x ↦
      (Measure.quasiMeasurePreserving_eval μ x).ae TauCeti.Probability.ae_pos_dirichletMeasure
  have hsum : ∀ᵐ ω ∂Measure.pi μ, ∀ x : V, ∑ e : G.OutEdge x, ω x e = 1 :=
    Filter.eventually_all.mpr fun x ↦
      (Measure.quasiMeasurePreserving_eval μ x).ae
        TauCeti.Probability.ae_sum_eq_one_dirichletMeasure
  filter_upwards [hpos, hsum] with ω hωpos hωsum
  exact ⟨hωpos, hωsum⟩

end DirichletEnv
end ProbabilityTheory
