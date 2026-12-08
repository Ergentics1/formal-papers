/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SpectralExpander
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum

/-!
# Pseudorandom `(n, d, λ)`-Graphs and Strict Expander Mixing

This module formalizes `(n, d, λ)`-pseudorandom regular graphs
(`PaperLib.SimpleGraph.IsNDLambdaGraph`) on finite vertex sets without pre-assuming connectedness,
identifies the top real adjacency eigenvalue `d` of arbitrary (possibly disconnected) `d`-regular
graphs on nonempty finite vertex types, bridges `(n, d, λ)`-graphs to directed spectral expanders
(`Digraph.IsSpectralExpander`) unconditionally and to connected undirected spectral expanders
(`SimpleGraph.IsSpectralExpander`) whenever `λ < d`, establishes the second-moment trace variance
bound `d * (n - d) ≤ (n - 1) * λ ^ 2` and the universal lower bound `1 ≤ λ` for `1 ≤ d`, proves
both the non-strict and strict Alon–Chung Expander Mixing Lemmas, and determines exact `(n, d, λ)`
thresholds for complete equipartite graphs, complete graphs, and disjoint unions of regular graphs.

## Main declarations

- **Regular top eigenvalue and `(n, d, λ)`-graph API**:
  `PaperLib.SimpleGraph.IsRegularOfDegree.adjEigenvalues_zero_eq`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph`, `PaperLib.SimpleGraph.isNDLambdaGraph_iff`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.card_eq`, `PaperLib.SimpleGraph.IsNDLambdaGraph.pos`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.card_pos`, `PaperLib.SimpleGraph.IsNDLambdaGraph.nonneg`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.nonempty`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.isRegularOfDegree`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_adjEigenvalues_le`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.adjEigenvalues_zero_eq`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.d_lt_n`, `PaperLib.SimpleGraph.IsNDLambdaGraph.mono`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.of_isSpectralExpander`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.of_isSpectralExpander_of_card_eq`,
  `PaperLib.SimpleGraph.Iso.isNDLambdaGraph_iff`,
  `PaperLib.SimpleGraph.IsRegularOfDegree.isNDLambdaGraph_self`.
- **Directed bridge, connectedness under `λ < d`, and `IsSpectralExpander` equivalence**:
  `PaperLib.SimpleGraph.IsNDLambdaGraph.toDigraph_isSpectralExpander`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.connected_of_lt`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.isSpectralExpander_of_lt`,
  `PaperLib.SimpleGraph.isNDLambdaGraph_iff_isSpectralExpander_of_lt`.
- **Trace-square variance bound and `1 ≤ λ`**:
  `PaperLib.SimpleGraph.IsNDLambdaGraph.mul_sub_le_sub_one_mul_sq`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.one_le_lam`.
- **Non-strict and strict Expander Mixing Lemmas**:
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_interedges_sub_le_density`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_interedges_sub_div_le`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_rel_interedges_sub_div_le`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_two_mul_card_edgeFinset_induce_sub_le`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_interedges_sub_div_lt_of_lam_pos`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_interedges_sub_div_lt`,
  `PaperLib.SimpleGraph.IsNDLambdaGraph.abs_card_rel_interedges_sub_div_lt`.
- **Complete equipartite, complete, and disjoint-union families**:
  `PaperLib.SimpleGraph.isNDLambdaGraph_completeEquipartiteGraph_iff`,
  `PaperLib.SimpleGraph.isNDLambdaGraph_completeEquipartiteGraph`,
  `PaperLib.SimpleGraph.completeEquipartiteGraph_ne_top`,
  `PaperLib.SimpleGraph.isNDLambdaGraph_top_iff`, `PaperLib.SimpleGraph.isNDLambdaGraph_top`,
  `PaperLib.SimpleGraph.isNDLambdaGraph_sum_iff`, `PaperLib.SimpleGraph.isNDLambdaGraph_sum`,
  `PaperLib.SimpleGraph.isNDLambdaGraph_top_sum_top_iff`.

## References

- N. Alon and F. R. K. Chung, "Explicit construction of linear sized tolerant networks",
  *Discrete Mathematics* 72 (1988), 15–19, `doi:10.1016/0012-365x(88)90189-6`.
- M. Krivelevich and B. Sudakov, "Pseudo-random graphs", in *More Sets, Graphs and Numbers*,
  Bolyai Soc. Math. Stud. 15, Springer, 2006, 199–262, `doi:10.1007/978-3-540-32439-3_10`.
- B. Bollobás, *Modern Graph Theory*, Graduate Texts in Mathematics 184, Springer, 1998,
  `doi:10.1007/978-1-4612-0619-4`.
- L. Lovász, *Large Networks and Graph Limits*, Colloquium Publications 60, AMS, 2012,
  `doi:10.1090/coll/060`.
-/

public section

open Finset
open scoped Matrix
open _root_.SimpleGraph

namespace PaperLib.SimpleGraph

private lemma adjEigenvalues_congr {V : Type*} [Fintype V] {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) :
    @adjEigenvalues V _ d₁ G r₁ = @adjEigenvalues V _ d₂ G r₂ := by
  have hd : d₁ = d₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr; rfl

private lemma isRegularOfDegree_congr {V : Type*} {G : SimpleGraph V}
    (l₁ l₂ : G.LocallyFinite) (d : ℕ) :
    @_root_.SimpleGraph.IsRegularOfDegree V G l₁ d ↔
      @_root_.SimpleGraph.IsRegularOfDegree V G l₂ d := by
  have hl : l₁ = l₂ := funext fun _ ↦ Subsingleton.elim _ _
  subst hl; rfl

private lemma degree_congr {V : Type*} {G : SimpleGraph V} (v : V)
    (f₁ f₂ : Fintype (G.neighborSet v)) :
    @degree V G v f₁ = @degree V G v f₂ := by
  rw [Subsingleton.elim f₁ f₂]

/-! ### 1. Top Eigenvalue of Regular Graphs and `(n, d, λ)`-Graphs -/

section PredicateAndAPI

/-- For any `d`-regular simple graph `G` on a nonempty finite vertex type `V` (even when `G` is
disconnected), the leading real adjacency eigenvalue `G.adjEigenvalues 0` equals `(d : ℝ)`. -/
theorem IsRegularOfDegree.adjEigenvalues_zero_eq {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d) :
    G.adjEigenvalues ⟨0, Fintype.card_pos⟩ = (d : ℝ) := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  let ones : V → ℝ := Function.const V 1
  have hAv : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
    ext v
    simp only [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, ones,
      Function.const_apply, mul_one, hreg.degree_eq v]
  rw [← G.adjSpectralRadius_eq_adjEigenvalues_zero, adjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv

/-- A finite simple graph `G` on `V` is an `(n, d, λ)`-graph
(`PaperLib.SimpleGraph.IsNDLambdaGraph`) if `Fintype.card V = n`, `0 < n`, `0 ≤ λ`, `G` is
`d`-regular, and every nontrivial real adjacency eigenvalue (`0 < i`) satisfies
`|G.adjEigenvalues i| ≤ λ`. Connectedness is not assumed. -/
def IsNDLambdaGraph {V : Type*} [Fintype V] (G : SimpleGraph V) (n d : ℕ) (lam : ℝ) : Prop := by
  classical
  exact Fintype.card V = n ∧ 0 < n ∧ 0 ≤ lam ∧ G.IsRegularOfDegree d ∧
    ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam

/-- Characterization of `PaperLib.SimpleGraph.IsNDLambdaGraph` with explicit decidability
instances. -/
@[grind =]
theorem isNDLambdaGraph_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n d : ℕ) (lam : ℝ) :
    IsNDLambdaGraph G n d lam ↔
      Fintype.card V = n ∧ 0 < n ∧ 0 ≤ lam ∧ G.IsRegularOfDegree d ∧
        ∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam := by
  classical
  simp only [IsNDLambdaGraph, isRegularOfDegree_congr inferInstance _,
    adjEigenvalues_congr inferInstance _ inferInstance _]

section Accessors

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ}

/-- An `(n, d, λ)`-graph on `V` has `Fintype.card V = n`. -/
theorem IsNDLambdaGraph.card_eq (h : IsNDLambdaGraph G n d lam) : Fintype.card V = n := by
  classical exact ((isNDLambdaGraph_iff G n d lam).mp h).1

/-- The vertex count `n` of an `(n, d, λ)`-graph is positive. -/
theorem IsNDLambdaGraph.pos (h : IsNDLambdaGraph G n d lam) : 0 < n := by
  classical exact ((isNDLambdaGraph_iff G n d lam).mp h).2.1

/-- `Fintype.card V` is positive for any `(n, d, λ)`-graph on `V`. -/
theorem IsNDLambdaGraph.card_pos (h : IsNDLambdaGraph G n d lam) : 0 < Fintype.card V :=
  h.card_eq.symm ▸ h.pos

/-- The spectral bound `λ` of an `(n, d, λ)`-graph is nonnegative. -/
theorem IsNDLambdaGraph.nonneg (h : IsNDLambdaGraph G n d lam) : 0 ≤ lam := by
  classical exact ((isNDLambdaGraph_iff G n d lam).mp h).2.2.1

/-- The vertex type of an `(n, d, λ)`-graph is nonempty. -/
theorem IsNDLambdaGraph.nonempty (h : IsNDLambdaGraph G n d lam) : Nonempty V :=
  Fintype.card_pos_iff.mp h.card_pos

/-- An `(n, d, λ)`-graph is `d`-regular. -/
theorem IsNDLambdaGraph.isRegularOfDegree [LocallyFinite G] (h : IsNDLambdaGraph G n d lam) :
    G.IsRegularOfDegree d := by
  classical
  have h' := ((isNDLambdaGraph_iff G n d lam).mp h).2.2.2.1
  exact (isRegularOfDegree_congr _ _ d).mpr h'

/-- Every nontrivial real adjacency eigenvalue (`0 < i`) of an `(n, d, λ)`-graph satisfies
`|G.adjEigenvalues i| ≤ λ`. -/
theorem IsNDLambdaGraph.abs_adjEigenvalues_le [DecidableEq V] [DecidableRel G.Adj]
    (h : IsNDLambdaGraph G n d lam) {i : Fin (Fintype.card V)} (hi : 0 < (i : ℕ)) :
    |G.adjEigenvalues i| ≤ lam :=
  ((isNDLambdaGraph_iff G n d lam).mp h).2.2.2.2 i hi

/-- The leading real adjacency eigenvalue of an `(n, d, λ)`-graph equals `(d : ℝ)`. -/
theorem IsNDLambdaGraph.adjEigenvalues_zero_eq [DecidableEq V] [DecidableRel G.Adj]
    (h : IsNDLambdaGraph G n d lam) :
    G.adjEigenvalues ⟨0, h.card_pos⟩ = (d : ℝ) := by
  have : Nonempty V := h.nonempty
  exact IsRegularOfDegree.adjEigenvalues_zero_eq h.isRegularOfDegree

/-- In any `(n, d, λ)`-graph, the regularity degree satisfies `d < n` (`d ≤ n - 1`). -/
theorem IsNDLambdaGraph.d_lt_n (h : IsNDLambdaGraph G n d lam) : d < n := by
  classical
  obtain ⟨v₀⟩ := h.nonempty
  calc d = G.degree v₀ := (h.isRegularOfDegree v₀).symm
    _ < Fintype.card V := G.degree_lt_card_verts v₀
    _ = n := h.card_eq

/-- Monotonicity of `PaperLib.SimpleGraph.IsNDLambdaGraph` in the spectral bound `λ`. -/
theorem IsNDLambdaGraph.mono {lam' : ℝ} (h : IsNDLambdaGraph G n d lam) (hle : lam ≤ lam') :
    IsNDLambdaGraph G n d lam' := by
  classical
  rw [isNDLambdaGraph_iff]
  exact ⟨h.card_eq, h.pos, h.nonneg.trans hle, h.isRegularOfDegree,
    fun i hi ↦ (h.abs_adjEigenvalues_le hi).trans hle⟩

/-- Every undirected `(d, λ)`-spectral expander on `V` is a `(Fintype.card V, d, λ)`-graph. -/
theorem IsNDLambdaGraph.of_isSpectralExpander (h : G.IsSpectralExpander d lam) :
    IsNDLambdaGraph G (Fintype.card V) d lam := by
  classical
  rw [isNDLambdaGraph_iff]
  exact ⟨rfl, Fintype.card_pos_iff.mpr h.nonempty, h.nonneg, h.isRegularOfDegree,
    fun _ hi ↦ h.abs_adjEigenvalues_le hi⟩

/-- Every undirected `(d, λ)`-spectral expander on `V` with `Fintype.card V = n` is an
`(n, d, λ)`-graph. -/
theorem IsNDLambdaGraph.of_isSpectralExpander_of_card_eq (hn : Fintype.card V = n)
    (h : G.IsSpectralExpander d lam) : IsNDLambdaGraph G n d lam :=
  hn ▸ IsNDLambdaGraph.of_isSpectralExpander h

end Accessors

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsNDLambdaGraph`. -/
theorem Iso.isNDLambdaGraph_iff {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {n d : ℕ} {lam : ℝ} :
    IsNDLambdaGraph G n d lam ↔ IsNDLambdaGraph H n d lam := by
  classical
  rw [PaperLib.SimpleGraph.isNDLambdaGraph_iff, PaperLib.SimpleGraph.isNDLambdaGraph_iff]
  have hcard : Fintype.card V = n ↔ Fintype.card W = n := by rw [Fintype.card_congr e.toEquiv]
  have hreg : G.IsRegularOfDegree d ↔ H.IsRegularOfDegree d :=
    ⟨fun h w ↦ by rw [← e.apply_symm_apply w, e.degree_eq]; exact h (e.symm w),
      fun h v ↦ by rw [← e.degree_eq v]; exact h (e v)⟩
  have heig :
      (∀ i : Fin (Fintype.card V), 0 < (i : ℕ) → |G.adjEigenvalues i| ≤ lam) ↔
        ∀ j : Fin (Fintype.card W), 0 < (j : ℕ) → |H.adjEigenvalues j| ≤ lam := by
    let c := finCongr (Fintype.card_congr e.toEquiv)
    have hfun : G.adjEigenvalues = H.adjEigenvalues ∘ c := e.adjEigenvalues_eq
    refine ⟨fun h j hj ↦ ?_, fun h i hi ↦ ?_⟩
    · have hc : G.adjEigenvalues (c.symm j) = H.adjEigenvalues j := by
        simpa [c] using congrFun hfun (c.symm j)
      rw [← hc]; exact h (c.symm j) (by simpa [c] using hj)
    · rw [congrFun hfun i]; exact h (c i) (by simpa [c] using hi)
  exact and_congr hcard (and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr hreg heig)

/-- Every `d`-regular graph on a nonempty finite vertex type `V` with `Fintype.card V = n` is
automatically an `(n, d, d)`-graph. -/
theorem IsRegularOfDegree.isNDLambdaGraph_self {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [LocallyFinite G] {n d : ℕ} (hn : Fintype.card V = n)
    (hreg : G.IsRegularOfDegree d) : IsNDLambdaGraph G n d (d : ℝ) := by
  classical
  rw [isNDLambdaGraph_iff]
  refine ⟨hn, hn ▸ Fintype.card_pos, Nat.cast_nonneg d,
    (isRegularOfDegree_congr _ _ d).mp hreg, fun i _ ↦ ?_⟩
  have hnn : ∀ u v : V, 0 ≤ G.adjMatrix ℝ u v := fun u v ↦ by
    simp only [adjMatrix_apply]; split_ifs <;> norm_num
  let ones : V → ℝ := Function.const V 1
  have hAv : G.adjMatrix ℝ *ᵥ ones = (d : ℝ) • ones := by
    ext v
    simp only [adjMatrix_mulVec_const_apply, Pi.smul_apply, smul_eq_mul, ones,
      Function.const_apply, mul_one]
    exact Nat.cast_inj.mpr ((degree_congr v _ _).trans (hreg v))
  have hrad : (G.adjMatrix ℝ).realSpectralRadius = (d : ℝ) :=
    Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one) hAv
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  have heig : G.adjEigenvalues i = G.isHermitian_adjMatrix_real.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e, adjEigenvalues_def]
  rw [heig, ← hrad]
  exact (G.isSymm_adjMatrix (α := ℝ)).abs_eigenvalue_le_realSpectralRadius (e i)

end PredicateAndAPI

/-! ### 2. Directed Bridge, Connectedness for `λ < d`, and `IsSpectralExpander` Equivalence -/

section ConnectednessAndBridge

private lemma toDigraph_isRegularOfDegree_of_regular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [LocallyFinite G] {d : ℕ} (hreg : G.IsRegularOfDegree d) :
    G.toDigraph.IsRegularOfDegree d := by
  classical
  intro v
  have hout : G.toDigraph.outDegree v = G.degree v := by
    rw [Digraph.outDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [G.mem_neighborFinset]
  have hin : G.toDigraph.inDegree v = G.degree v := by
    rw [Digraph.inDegree_eq_card_filter, ← G.card_neighborFinset_eq_degree]
    congr 1; ext w; simp [G.mem_neighborFinset, G.adj_comm]
  exact ⟨hout.trans (hreg.degree_eq v), hin.trans (hreg.degree_eq v)⟩

private lemma toDigraph_adjMatrix_transpose_eq {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (R : Type*) [Zero R] [One R] :
    (PaperLib.Digraph.adjMatrix G.toDigraph R)ᵀ = G.adjMatrix R := by
  classical ext u v; simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

/-- Every `(n, d, λ)`-graph `G` (even if disconnected) induces a directed `(d, λ)`-spectral
expander `G.toDigraph`. -/
theorem IsNDLambdaGraph.toDigraph_isSpectralExpander {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hG : IsNDLambdaGraph G n d lam) :
    G.toDigraph.IsSpectralExpander d lam := by
  classical
  rw [Digraph.isSpectralExpander_iff_transpose_mulVec]
  refine ⟨hG.nonneg, toDigraph_isRegularOfDegree_of_regular hG.isRegularOfDegree, fun g hg ↦ ?_⟩
  rw [toDigraph_adjMatrix_transpose_eq]
  have : Nonempty V := hG.nonempty
  by_cases hcard1 : Fintype.card V = 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hcard1.le
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hg0 : g = 0 := by
      ext v
      have hsum_eq : ∑ u : V, g u = g v₀ := by
        rw [Finset.sum_eq_single v₀ (fun u _ hu ↦ absurd (Subsingleton.elim u v₀) hu)
          (fun h ↦ absurd (Finset.mem_univ v₀) h)]
      rw [Subsingleton.elim v v₀, ← hsum_eq, hg]
      rfl
    simp [hg0]
  · have hcard : 1 < Fintype.card V := Nat.lt_of_le_of_ne Fintype.card_pos (Ne.symm hcard1)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
      G.isHermitian_adjMatrix_real.eigenvectorBasis.reindex e.symm
    let μ : Fin (Fintype.card V) → ℝ := G.adjEigenvalues
    let T := (G.adjMatrix ℝ).toEuclideanLin
    have hT_symm : T.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr G.isHermitian_adjMatrix_real
    have hb_eig : ∀ i : Fin (Fintype.card V), T (b i) = μ i • b i := fun i ↦ by
      have heig_val : G.isHermitian_adjMatrix_real.eigenvalues (e i) = μ i := by
        simp [Matrix.IsHermitian.eigenvalues, e, μ, adjEigenvalues_def]
      apply WithLp.ofLp_injective 2
      simpa [T, Matrix.toLpLin_apply, b, OrthonormalBasis.reindex_apply, heig_val] using
        G.isHermitian_adjMatrix_real.mulVec_eigenvectorBasis (e i)
    let gE : EuclideanSpace ℝ V := WithLp.toLp 2 g
    let AgE : EuclideanSpace ℝ V := T gE
    have hAgE_coe : AgE.ofLp = G.adjMatrix ℝ *ᵥ g := rfl
    have hnorm_eq : ∀ f : V → ℝ, ‖WithLp.toLp 2 f‖ ^ 2 = f ⬝ᵥ f := fun f ↦ by
      rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, sq]
    have hnorm_g : g ⬝ᵥ g = ∑ i : Fin (Fintype.card V), (inner ℝ (b i) gE) ^ 2 := by
      rw [← hnorm_eq g, ← b.sum_sq_norm_inner_right gE]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [sq_abs]
    have hnorm_Ag : (G.adjMatrix ℝ *ᵥ g) ⬝ᵥ (G.adjMatrix ℝ *ᵥ g) =
        ∑ i : Fin (Fintype.card V), (μ i) ^ 2 * (inner ℝ (b i) gE) ^ 2 := by
      rw [← hAgE_coe, ← hnorm_eq, ← b.sum_sq_norm_inner_right AgE]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hinn : inner ℝ (b i) AgE = μ i * inner ℝ (b i) gE := by
        change inner ℝ (b i) (T gE) = μ i * inner ℝ (b i) gE
        rw [← hT_symm (b i) gE, hb_eig i, inner_smul_left]; simp
      rw [hinn, Real.norm_eq_abs, sq_abs, mul_pow]
    rw [hnorm_Ag, hnorm_g, Finset.mul_sum]
    let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    let i₁ : Fin (Fintype.card V) := ⟨1, hcard⟩
    have hμ0 : μ i₀ = (d : ℝ) := hG.adjEigenvalues_zero_eq
    by_cases hμ1 : μ i₁ = (d : ℝ)
    · have hd_le : (d : ℝ) ≤ lam := by
        have h1 := hG.abs_adjEigenvalues_le (i := i₁) (by simp [i₁])
        change |μ i₁| ≤ lam at h1; rwa [hμ1, abs_of_nonneg (Nat.cast_nonneg d)] at h1
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have habs : |μ i| ≤ lam := by
        by_cases hi0 : (i : ℕ) = 0
        · have hi_eq : i = i₀ := Fin.ext hi0
          rw [hi_eq, hμ0, abs_of_nonneg (Nat.cast_nonneg d)]; exact hd_le
        · exact hG.abs_adjEigenvalues_le (Nat.pos_of_ne_zero hi0)
      have hsq : μ i ^ 2 ≤ lam ^ 2 := by
        rw [← sq_abs (μ i)]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    · have hμ1_lt : μ i₁ < (d : ℝ) :=
        lt_of_le_of_ne (hμ0 ▸ G.adjEigenvalues_antitone (Fin.zero_le i₁)) hμ1
      have hne_d : ∀ i : Fin (Fintype.card V), i ≠ i₀ → μ i ≠ (d : ℝ) := fun i hi0 ↦ by
        have hi1 : i₁ ≤ i := Fin.le_def.mpr (Nat.succ_le_of_lt (Nat.pos_of_ne_zero
          (fun h0 ↦ hi0 (Fin.ext h0))))
        exact ((G.adjEigenvalues_antitone hi1).trans_lt hμ1_lt).ne
      let ones : V → ℝ := Function.const V 1
      let onesE : EuclideanSpace ℝ V := WithLp.toLp 2 ones
      have hT_ones : T onesE = (d : ℝ) • onesE := by
        apply WithLp.ofLp_injective 2; ext v
        simp [T, Matrix.toLpLin_apply, onesE, ones, hG.isRegularOfDegree.degree_eq v]
      have hones_orth : ∀ i : Fin (Fintype.card V), i ≠ i₀ → inner ℝ (b i) onesE = 0 := by
        intro i hi0
        have h1 : μ i * inner ℝ (b i) onesE = (d : ℝ) * inner ℝ (b i) onesE := by
          calc μ i * inner ℝ (b i) onesE
              = inner ℝ (μ i • b i) onesE := by rw [inner_smul_left]; simp
            _ = inner ℝ (T (b i)) onesE := by rw [hb_eig i]
            _ = inner ℝ (b i) (T onesE) := hT_symm (b i) onesE
            _ = inner ℝ (b i) ((d : ℝ) • onesE) := by rw [hT_ones]
            _ = (d : ℝ) * inner ℝ (b i) onesE := by rw [inner_smul_right]
        have hmul : (μ i - (d : ℝ)) * inner ℝ (b i) onesE = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr (hne_d i hi0))
      have hones_repr : onesE = inner ℝ (b i₀) onesE • b i₀ := by
        conv_lhs => rw [← b.sum_repr' onesE]
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by rw [hones_orth i hi, zero_smul])
          (fun h ↦ absurd (Finset.mem_univ i₀) h)]
      have hones_inn_ne : inner ℝ (b i₀) onesE ≠ 0 := fun h0 ↦ by
        have hzero : onesE = 0 := by rw [hones_repr, h0, zero_smul]
        obtain ⟨v₀⟩ := ‹Nonempty V›
        have := congrArg (fun x : EuclideanSpace ℝ V ↦ x.ofLp v₀) hzero
        simp [onesE, ones] at this
      have hbg0 : inner ℝ (b i₀) gE = 0 := by
        have h0 : inner ℝ onesE gE = 0 := by
          simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, onesE,
            ones, Function.const_apply, mul_one, gE] using hg
        have h1 : inner ℝ onesE gE = inner ℝ (b i₀) onesE * inner ℝ (b i₀) gE := by
          conv_lhs => rw [hones_repr, inner_smul_left]; simp
        rw [h1] at h0
        exact (mul_eq_zero.mp h0).resolve_left hones_inn_ne
      refine Finset.sum_le_sum fun i _ ↦ ?_
      by_cases hi0 : i = i₀
      · subst hi0; simp [hbg0]
      · have hi_pos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h0 ↦ hi0 (Fin.ext h0)
        have hsq : μ i ^ 2 ≤ lam ^ 2 := by
          rw [← sq_abs (μ i)]
          exact pow_le_pow_left₀ (abs_nonneg _) (hG.abs_adjEigenvalues_le hi_pos) 2
        exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)

/-- Every `(n, d, λ)`-graph with `λ < d` is connected. -/
theorem IsNDLambdaGraph.connected_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V}
    {n d : ℕ} {lam : ℝ} (h : IsNDLambdaGraph G n d lam) (hlam : lam < (d : ℝ)) :
    G.Connected := by
  classical
  have : Nonempty V := h.nonempty
  refine ⟨fun u v ↦ ?_⟩
  by_contra huv
  let S : Finset V := Finset.univ.filter fun w ↦ G.Reachable u w
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ u, Reachable.refl u⟩
  have hvSc : v ∈ Sᶜ := Finset.mem_compl.mpr fun hv ↦ huv (Finset.mem_filter.mp hv).2
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨u, huS⟩)
  have hSc_pos : (0 : ℝ) < #(Sᶜ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨v, hvSc⟩)
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr h.card_pos
  have hsum : (#S : ℝ) + (#(Sᶜ) : ℝ) = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl S
  have hinter : G.toDigraph.interedges S Sᶜ = ∅ := by
    ext ⟨x, y⟩
    simp only [Digraph.mem_interedges_iff, Finset.notMem_empty, iff_false]
    rintro ⟨hx, hy, hadj⟩
    have hx' : G.Reachable u x := (Finset.mem_filter.mp hx).2
    have hy' : ¬ G.Reachable u y := fun hr ↦
      Finset.mem_compl.mp hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hr⟩)
    exact hy' (hx'.trans hadj.reachable)
  have hmix := h.toDigraph_isSpectralExpander.abs_card_interedges_sub_le_density h.card_pos S Sᶜ
  rw [hinter, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg] at hmix
  have hprod_pos : 0 < (#S : ℝ) * (#(Sᶜ) : ℝ) / Fintype.card V :=
    div_pos (mul_pos hS_pos hSc_pos) hn_pos
  have hlhs : |(d : ℝ) / (Fintype.card V : ℝ) * (#S : ℝ) * (#(Sᶜ) : ℝ)| =
      (d : ℝ) * ((#S : ℝ) * (#(Sᶜ) : ℝ) / Fintype.card V) := by
    rw [abs_of_nonneg (by positivity)]; ring
  have h1 : 1 - (#S : ℝ) / Fintype.card V = (#(Sᶜ) : ℝ) / Fintype.card V := by
    field_simp [hn_pos.ne']; linarith
  have h2 : 1 - (#(Sᶜ) : ℝ) / Fintype.card V = (#S : ℝ) / Fintype.card V := by
    field_simp [hn_pos.ne']; linarith
  have hrhs : Real.sqrt ((#S : ℝ) * (1 - (#S : ℝ) / Fintype.card V)) *
      Real.sqrt ((#(Sᶜ) : ℝ) * (1 - (#(Sᶜ) : ℝ) / Fintype.card V)) =
      (#S : ℝ) * (#(Sᶜ) : ℝ) / Fintype.card V := by
    rw [h1, h2, ← Real.sqrt_mul (by positivity)]
    have hsq : (#S : ℝ) * ((#(Sᶜ) : ℝ) / Fintype.card V) *
        ((#(Sᶜ) : ℝ) * ((#S : ℝ) / Fintype.card V)) =
        ((#S : ℝ) * (#(Sᶜ) : ℝ) / Fintype.card V) ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hprod_pos.le]
  rw [hlhs, mul_assoc, hrhs] at hmix
  exact hlam.not_ge (le_of_mul_le_mul_right hmix hprod_pos)

/-- Every `(n, d, λ)`-graph with `λ < d` is an undirected `(d, λ)`-spectral expander. -/
theorem IsNDLambdaGraph.isSpectralExpander_of_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (h : IsNDLambdaGraph G n d lam)
    (hlam : lam < (d : ℝ)) : G.IsSpectralExpander d lam := by
  classical
  rw [isSpectralExpander_iff]
  exact ⟨h.nonneg, h.isRegularOfDegree, h.connected_of_lt hlam,
    fun _ hi ↦ h.abs_adjEigenvalues_le hi⟩

/-- When `Fintype.card V = n` and `λ < d`, `G` is an `(n, d, λ)`-graph if and only if `G` is an
undirected `(d, λ)`-spectral expander. -/
theorem isNDLambdaGraph_iff_isSpectralExpander_of_lt {V : Type*} [Fintype V]
    {G : SimpleGraph V} {n d : ℕ} {lam : ℝ} (hn : Fintype.card V = n) (hlam : lam < (d : ℝ)) :
    IsNDLambdaGraph G n d lam ↔ G.IsSpectralExpander d lam :=
  ⟨fun h ↦ h.isSpectralExpander_of_lt hlam, IsNDLambdaGraph.of_isSpectralExpander_of_card_eq hn⟩

end ConnectednessAndBridge

/-! ### 3. Trace-Square Variance Bound and `1 ≤ λ` -/

section TraceSquareBounds

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ}

/-- **Second-moment trace variance bound**: for every `(n, d, λ)`-graph,
`d * (n - d) ≤ (n - 1) * λ ^ 2`. -/
theorem IsNDLambdaGraph.mul_sub_le_sub_one_mul_sq (h : IsNDLambdaGraph G n d lam) :
    (d : ℝ) * ((n - d : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * lam ^ 2 := by
  classical
  let i₀ : Fin (Fintype.card V) := ⟨0, h.card_pos⟩
  have hsum : ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = (n : ℝ) * (d : ℝ) := by
    rw [G.sum_adjEigenvalues_sq_eq_sum_degrees]
    calc ∑ v : V, (G.degree v : ℝ)
        = ∑ _v : V, (d : ℝ) := Finset.sum_congr rfl fun v _ ↦ by rw [h.isRegularOfDegree.degree_eq]
      _ = (n : ℝ) * (d : ℝ) := by simp [h.card_eq]
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 2) (Finset.mem_univ i₀),
    h.adjEigenvalues_zero_eq] at hsum
  have htail : ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2 ≤
      ((n - 1 : ℕ) : ℝ) * lam ^ 2 := by
    calc ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2
        ≤ ∑ _i ∈ Finset.univ.erase i₀, lam ^ 2 := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi_pos : 0 < (i : ℕ) :=
            Nat.pos_of_ne_zero fun h0 ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h0)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h.abs_adjEigenvalues_le hi_pos) 2
      _ = ((n - 1 : ℕ) : ℝ) * lam ^ 2 := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
            Fintype.card_fin, h.card_eq, nsmul_eq_mul]
  rw [Nat.cast_sub h.d_lt_n.le]
  linarith

/-- Every `(n, d, λ)`-graph with `1 ≤ d` satisfies `1 ≤ λ`. -/
theorem IsNDLambdaGraph.one_le_lam (h : IsNDLambdaGraph G n d lam) (hd : 1 ≤ d) : 1 ≤ lam := by
  have hd_lt : d < n := h.d_lt_n
  have hn2 : 2 ≤ n := by omega
  have hsq_bd := h.mul_sub_le_sub_one_mul_sq
  rw [Nat.cast_sub hd_lt.le, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hsq_bd
  have hd1 : (1 : ℝ) ≤ d := Nat.one_le_cast.mpr hd
  have hnd1 : (1 : ℝ) ≤ (n : ℝ) - d := by
    have hcast : (d : ℝ) + 1 ≤ n := by exact_mod_cast hd_lt
    linarith
  have hprod : (n : ℝ) - 1 ≤ (d : ℝ) * ((n : ℝ) - d) := by nlinarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hlam_sq : 1 ≤ lam ^ 2 :=
    le_of_mul_le_mul_left (by linarith : ((n : ℝ) - 1) * 1 ≤ ((n : ℝ) - 1) * lam ^ 2) hn1_pos
  nlinarith [h.nonneg]

end TraceSquareBounds

/-! ### 4. Non-Strict and Strict Expander Mixing Lemmas -/

section ExpanderMixing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {n d : ℕ} {lam : ℝ}

/-- **Density-adjusted Expander Mixing Lemma** for `(n, d, λ)`-graphs: for all `B C : Finset V`,
`|e_G(B, C) - |B| * |C| * d / n| ≤ λ * √(|B| * (1 - |B| / n)) * √(|C| * (1 - |C| / n))`. -/
theorem IsNDLambdaGraph.abs_card_interedges_sub_le_density (h : IsNDLambdaGraph G n d lam)
    (B C : Finset V) :
    |(#(G.toDigraph.interedges B C) : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| ≤
      lam * Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / (n : ℝ))) *
        Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / (n : ℝ))) := by
  have hmix := h.toDigraph_isSpectralExpander.abs_card_interedges_sub_le_density h.card_pos B C
  rw [h.card_eq] at hmix
  have heq : (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ) =
      (d : ℝ) / (n : ℝ) * (#B : ℝ) * (#C : ℝ) := by ring
  rwa [heq]

/-- **Non-strict Expander Mixing Lemma** (`G.toDigraph.interedges` form) for `(n, d, λ)`-graphs:
for all `B C : Finset V`, `|e_G(B, C) - |B| * |C| * d / n| ≤ λ * √(|B| * |C|)`. -/
theorem IsNDLambdaGraph.abs_card_interedges_sub_div_le (h : IsNDLambdaGraph G n d lam)
    (B C : Finset V) :
    |(#(G.toDigraph.interedges B C) : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| ≤
      lam * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  have hmix := h.toDigraph_isSpectralExpander.abs_card_interedges_sub_div_le_mul_sqrt_card B C
  rw [h.card_eq] at hmix
  have heq : (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ) =
      (d : ℝ) / (n : ℝ) * ((#B : ℝ) * (#C : ℝ)) := by ring
  rwa [heq]

/-- **Non-strict Expander Mixing Lemma** (`Rel.interedges` form) for `(n, d, λ)`-graphs. -/
theorem IsNDLambdaGraph.abs_card_rel_interedges_sub_div_le [DecidableRel G.Adj]
    (h : IsNDLambdaGraph G n d lam) (B C : Finset V) :
    |((Rel.interedges G.Adj B C).card : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| ≤
      lam * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  have hcard : (Rel.interedges G.Adj B C).card = #(G.toDigraph.interedges B C) := by
    congr 1; ext ⟨u, v⟩; simp [Rel.mem_interedges_iff, Digraph.mem_interedges_iff]
  rw [hcard]
  exact h.abs_card_interedges_sub_div_le B C

/-- **Induced-subgraph Expander Mixing Lemma** for `(n, d, λ)`-graphs: for every `U : Finset V`,
`|2 * #E(G[U]) - |U|^2 * d / n| ≤ λ * |U|`. -/
theorem IsNDLambdaGraph.abs_two_mul_card_edgeFinset_induce_sub_le [DecidableRel G.Adj]
    (h : IsNDLambdaGraph G n d lam) (U : Finset V) :
    |(2 : ℝ) * #(G.induce (U : Set V)).edgeFinset - (#U : ℝ) ^ 2 * (d : ℝ) / (n : ℝ)| ≤
      lam * (#U : ℝ) := by
  have hmix := h.abs_card_interedges_sub_div_le U U
  rw [G.card_interedges_self_eq_two_mul_card_edgeFinset_induce U,
    Real.sqrt_mul_self (Nat.cast_nonneg _)] at hmix
  simpa only [Nat.cast_mul, Nat.cast_ofNat, sq] using hmix

/-- **Strict Alon–Chung Expander Mixing Lemma** (`0 < λ` form): for any `(n, d, λ)`-graph with
`0 < λ` and any nonempty subsets `B, C : Finset V`,
`|e_G(B, C) - |B| * |C| * d / n| < λ * √(|B| * |C|)`. -/
theorem IsNDLambdaGraph.abs_card_interedges_sub_div_lt_of_lam_pos (h : IsNDLambdaGraph G n d lam)
    (hlam : 0 < lam) {B C : Finset V} (hB : B.Nonempty) (hC : C.Nonempty) :
    |(#(G.toDigraph.interedges B C) : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| <
      lam * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr h.pos
  have hB_pos : (0 : ℝ) < #B := Nat.cast_pos.mpr hB.card_pos
  have hC_pos : (0 : ℝ) < #C := Nat.cast_pos.mpr hC.card_pos
  have hB_le : (#B : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ B).trans_eq h.card_eq
  have hC_le : (#C : ℝ) ≤ n := by exact_mod_cast (Finset.card_le_univ C).trans_eq h.card_eq
  have h1B_nn : 0 ≤ 1 - (#B : ℝ) / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hB_le)
  have h1C_nn : 0 ≤ 1 - (#C : ℝ) / n := sub_nonneg.mpr ((div_le_one hn_pos).mpr hC_le)
  have h1B_lt : (#B : ℝ) * (1 - (#B : ℝ) / n) < (#B : ℝ) := by
    nlinarith [div_pos hB_pos hn_pos]
  have h1C_lt : (#C : ℝ) * (1 - (#C : ℝ) / n) < (#C : ℝ) := by
    nlinarith [div_pos hC_pos hn_pos]
  have hsB : Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / n)) < Real.sqrt (#B) :=
    Real.sqrt_lt_sqrt (mul_nonneg hB_pos.le h1B_nn) h1B_lt
  have hsC : Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / n)) < Real.sqrt (#C) :=
    Real.sqrt_lt_sqrt (mul_nonneg hC_pos.le h1C_nn) h1C_lt
  have hprod_lt : Real.sqrt ((#B : ℝ) * (1 - (#B : ℝ) / n)) *
      Real.sqrt ((#C : ℝ) * (1 - (#C : ℝ) / n)) < Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
    rw [Real.sqrt_mul hB_pos.le (#C : ℝ)]
    exact (mul_le_mul_of_nonneg_right hsB.le (Real.sqrt_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_left hsC (Real.sqrt_pos.mpr hB_pos))
  refine (h.abs_card_interedges_sub_le_density B C).trans_lt ?_
  rw [mul_assoc]; exact mul_lt_mul_of_pos_left hprod_lt hlam

/-- **Strict Alon–Chung Expander Mixing Lemma** (`0 < d` form, `G.toDigraph.interedges`): for any
`(n, d, λ)`-graph with `0 < d` and any nonempty subsets `B, C : Finset V`,
`|e_G(B, C) - |B| * |C| * d / n| < λ * √(|B| * |C|)`. -/
theorem IsNDLambdaGraph.abs_card_interedges_sub_div_lt (h : IsNDLambdaGraph G n d lam)
    (hd : 0 < d) {B C : Finset V} (hB : B.Nonempty) (hC : C.Nonempty) :
    |(#(G.toDigraph.interedges B C) : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| <
      lam * Real.sqrt ((#B : ℝ) * (#C : ℝ)) :=
  h.abs_card_interedges_sub_div_lt_of_lam_pos (zero_lt_one.trans_le (h.one_le_lam hd)) hB hC

/-- **Strict Alon–Chung Expander Mixing Lemma** (`0 < d` form, `Rel.interedges`): for any
`(n, d, λ)`-graph with `0 < d` and any nonempty subsets `B, C : Finset V`,
`|#(Rel.interedges G.Adj B C) - |B| * |C| * d / n| < λ * √(|B| * |C|)`. -/
theorem IsNDLambdaGraph.abs_card_rel_interedges_sub_div_lt [DecidableRel G.Adj]
    (h : IsNDLambdaGraph G n d lam) (hd : 0 < d) {B C : Finset V}
    (hB : B.Nonempty) (hC : C.Nonempty) :
    |((Rel.interedges G.Adj B C).card : ℝ) - (#B : ℝ) * (#C : ℝ) * (d : ℝ) / (n : ℝ)| <
      lam * Real.sqrt ((#B : ℝ) * (#C : ℝ)) := by
  have hcard : (Rel.interedges G.Adj B C).card = #(G.toDigraph.interedges B C) := by
    congr 1; ext ⟨u, v⟩; simp [Rel.mem_interedges_iff, Digraph.mem_interedges_iff]
  rw [hcard]
  exact h.abs_card_interedges_sub_div_lt hd hB hC

end ExpanderMixing

/-! ### 5. Complete Equipartite, Complete, and Disjoint-Union Regular Families -/

section ConcreteFamilies

/-- Sharp `(n, d, λ)` threshold for complete equipartite graphs: for `2 ≤ r` and `1 ≤ m`,
`completeEquipartiteGraph r m` is an `(r * m, (r - 1) * m, λ)`-graph if and only if `m ≤ λ`. -/
theorem isNDLambdaGraph_completeEquipartiteGraph_iff {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m)
    {lam : ℝ} :
    IsNDLambdaGraph (completeEquipartiteGraph r m) (r * m) ((r - 1) * m) lam ↔ (m : ℝ) ≤ lam := by
  rw [isNDLambdaGraph_iff]
  have hcard : Fintype.card (Fin r × Fin m) = r * m := by simp
  have hpos : 0 < r * m := Nat.mul_pos (by omega) (by omega)
  refine ⟨fun ⟨_, _, _, _, heig⟩ ↦ ?_, fun hle ↦ ?_⟩
  · have hlast_lt : r * m - 1 < Fintype.card (Fin r × Fin m) := by rw [hcard]; omega
    let i_last : Fin (Fintype.card (Fin r × Fin m)) := ⟨r * m - 1, hlast_lt⟩
    have hi_pos : 0 < (i_last : ℕ) := by
      change 0 < r * m - 1
      have : 2 ≤ r * m := by nlinarith
      omega
    have hbd := heig i_last hi_pos
    rw [adjEigenvalues_completeEquipartiteGraph hr hm i_last] at hbd
    have hne0 : (i_last : ℕ) ≠ 0 := hi_pos.ne'
    have hgt : ¬ (i_last : ℕ) ≤ r * (m - 1) := by
      change ¬ (r * m - 1 ≤ r * (m - 1))
      have hsub : r * (m - 1) = r * m - r := Nat.mul_sub_one r m
      have hrm : r ≤ r * m := Nat.le_mul_of_pos_right r (by omega)
      omega
    simp only [hne0, ↓reduceIte, hgt, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] at hbd
    exact hbd
  · refine ⟨hcard, hpos, (Nat.cast_nonneg m).trans hle,
      isRegularOfDegree_completeEquipartiteGraph r m, fun i hi ↦ ?_⟩
    rw [adjEigenvalues_completeEquipartiteGraph hr hm i]
    have hne0 : i.1 ≠ 0 := hi.ne'
    simp only [hne0, ↓reduceIte]
    split_ifs
    · simpa using (Nat.cast_nonneg m).trans hle
    · simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m)] using hle

/-- For `2 ≤ r` and `1 ≤ m`, `completeEquipartiteGraph r m` is an
`(r * m, (r - 1) * m, m)`-graph (achieving spectral ratio `d / λ = r - 1`). -/
theorem isNDLambdaGraph_completeEquipartiteGraph {r m : ℕ} (hr : 2 ≤ r) (hm : 1 ≤ m) :
    IsNDLambdaGraph (completeEquipartiteGraph r m) (r * m) ((r - 1) * m) (m : ℝ) :=
  (isNDLambdaGraph_completeEquipartiteGraph_iff hr hm).mpr le_rfl

/-- Whenever `1 ≤ r` and `2 ≤ m`, the complete equipartite graph `completeEquipartiteGraph r m` is
strictly non-complete (`≠ ⊤`). -/
theorem completeEquipartiteGraph_ne_top {r m : ℕ} (hr : 1 ≤ r) (hm : 2 ≤ m) :
    completeEquipartiteGraph r m ≠ ⊤ := by
  intro heq
  let u : Fin r × Fin m := (⟨0, hr⟩, ⟨0, by omega⟩)
  let v : Fin r × Fin m := (⟨0, hr⟩, ⟨1, hm⟩)
  have htop : (⊤ : SimpleGraph (Fin r × Fin m)).Adj u v := by
    simp [u, v]
  rw [← heq] at htop
  exact htop rfl

private noncomputable def topIsoCompleteEquipartiteOne {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V) ≃g completeEquipartiteGraph (Fintype.card V) 1 where
  toEquiv := (Fintype.equivFin V).trans (Equiv.prodPUnit (Fin (Fintype.card V))).symm |>.trans
    (Equiv.prodCongr (Equiv.refl _) finOneEquiv.symm)
  map_rel_iff' := by
    intro u v
    simp [Equiv.prodPUnit]

/-- Sharp `(n, d, λ)` threshold for complete graphs: when `2 ≤ Fintype.card V`, `⊤ : SimpleGraph V`
is a `(Fintype.card V, Fintype.card V - 1, λ)`-graph if and only if `1 ≤ λ`. -/
theorem isNDLambdaGraph_top_iff {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) {lam : ℝ} :
    IsNDLambdaGraph (⊤ : SimpleGraph V) (Fintype.card V) (Fintype.card V - 1) lam ↔ 1 ≤ lam := by
  rw [Iso.isNDLambdaGraph_iff (topIsoCompleteEquipartiteOne (V := V))]
  simpa using isNDLambdaGraph_completeEquipartiteGraph_iff hV le_rfl (lam := lam)

/-- For every finite vertex type `V` with `2 ≤ Fintype.card V`, the complete graph
`⊤ : SimpleGraph V` is a `(Fintype.card V, Fintype.card V - 1, 1)`-graph. -/
theorem isNDLambdaGraph_top {V : Type*} [Fintype V] (hV : 2 ≤ Fintype.card V) :
    IsNDLambdaGraph (⊤ : SimpleGraph V) (Fintype.card V) (Fintype.card V - 1) 1 :=
  (isNDLambdaGraph_top_iff hV).mpr le_rfl

private lemma isRegularOfDegree_sum {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [G₁.LocallyFinite] [G₂.LocallyFinite] [(G₁ ⊕g G₂).LocallyFinite] {d : ℕ}
    (h₁ : G₁.IsRegularOfDegree d) (h₂ : G₂.IsRegularOfDegree d) :
    (G₁ ⊕g G₂).IsRegularOfDegree d := by
  rintro (v | v)
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (G₁ ⊕g G₂).neighborFinset (.inl v) =
        (G₁.neighborFinset v).map ⟨Sum.inl, Sum.inl_injective⟩ := by
      ext (w | w) <;> simp [mem_neighborFinset]
    rw [hnb, Finset.card_map, card_neighborFinset_eq_degree, h₁ v]
  · rw [← card_neighborFinset_eq_degree]
    have hnb : (G₁ ⊕g G₂).neighborFinset (.inr v) =
        (G₂.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (w | w) <;> simp [mem_neighborFinset]
    rw [hnb, Finset.card_map, card_neighborFinset_eq_degree, h₂ v]

/-- Sharp `(n, d, λ)` threshold for the disjoint union `G₁ ⊕g G₂` of two `d`-regular graphs on
nonempty finite vertex types `V₁`, `V₂`: `G₁ ⊕g G₂` is an `(n₁ + n₂, d, λ)`-graph if and only if
`d ≤ λ`. Because `G₁ ⊕g G₂` is disconnected (`SimpleGraph.not_connected_sum`), this demonstrates
that strictness `λ < d` in `PaperLib.SimpleGraph.IsNDLambdaGraph.connected_of_lt` cannot be relaxed
to `λ ≤ d`. -/
theorem isNDLambdaGraph_sum_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite]
    [G₂.LocallyFinite] {n₁ n₂ d : ℕ} (hn₁ : Fintype.card V₁ = n₁) (hn₂ : Fintype.card V₂ = n₂)
    (h₁ : G₁.IsRegularOfDegree d) (h₂ : G₂.IsRegularOfDegree d) {lam : ℝ} :
    IsNDLambdaGraph (G₁ ⊕g G₂) (n₁ + n₂) d lam ↔ (d : ℝ) ≤ lam := by
  classical
  refine ⟨fun h ↦ ?_, fun hle ↦ ?_⟩
  · by_contra! hlt
    exact not_connected_sum (h.connected_of_lt hlt)
  · have hreg : (G₁ ⊕g G₂).IsRegularOfDegree d :=
      isRegularOfDegree_sum ((isRegularOfDegree_congr _ _ d).mpr h₁)
        ((isRegularOfDegree_congr _ _ d).mpr h₂)
    have hself := IsRegularOfDegree.isNDLambdaGraph_self (n := n₁ + n₂)
      (by simp [hn₁, hn₂]) hreg
    exact hself.mono hle

/-- The disjoint union `G₁ ⊕g G₂` of two `d`-regular graphs on nonempty finite vertex types
`V₁`, `V₂` is a disconnected `(Fintype.card V₁ + Fintype.card V₂, d, d)`-graph. -/
theorem isNDLambdaGraph_sum {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [Nonempty V₁]
    [Nonempty V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} [G₁.LocallyFinite]
    [G₂.LocallyFinite] {d : ℕ} (h₁ : G₁.IsRegularOfDegree d) (h₂ : G₂.IsRegularOfDegree d) :
    IsNDLambdaGraph (G₁ ⊕g G₂) (Fintype.card V₁ + Fintype.card V₂) d (d : ℝ) :=
  (isNDLambdaGraph_sum_iff rfl rfl h₁ h₂).mpr le_rfl

/-- Sharp `(n, d, λ)` threshold for the disjoint union `K_{V₁} ⊕g K_{V₂}` of two complete graphs
of equal order `m ≥ 1`: it is an `(m + m, m - 1, λ)`-graph if and only if `m - 1 ≤ λ`. -/
theorem isNDLambdaGraph_top_sum_top_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {m : ℕ} (hm : 1 ≤ m) (hm₁ : Fintype.card V₁ = m) (hm₂ : Fintype.card V₂ = m) {lam : ℝ} :
    IsNDLambdaGraph ((⊤ : SimpleGraph V₁) ⊕g (⊤ : SimpleGraph V₂)) (m + m) (m - 1) lam ↔
      ((m - 1 : ℕ) : ℝ) ≤ lam := by
  classical
  have : Nonempty V₁ := Fintype.card_pos_iff.mp (hm₁ ▸ hm)
  have : Nonempty V₂ := Fintype.card_pos_iff.mp (hm₂ ▸ hm)
  have h₁ : (⊤ : SimpleGraph V₁).IsRegularOfDegree (m - 1) := by
    simpa [hm₁] using IsRegularOfDegree.top (V := V₁)
  have h₂ : (⊤ : SimpleGraph V₂).IsRegularOfDegree (m - 1) := by
    simpa [hm₂] using IsRegularOfDegree.top (V := V₂)
  exact isNDLambdaGraph_sum_iff hm₁ hm₂ h₁ h₂

end ConcreteFamilies

end PaperLib.SimpleGraph
