/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Spectrum
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import PaperLib.Combinatorics.SimpleGraph.Energy
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Matrix Exponential Traces and the Graph Estrada Index

This module establishes trace power-series expansions, continuous functional calculus bridges,
Hermitian spectral formulas, linear trace lower bounds, and entrywise nonnegative monotonicity for
matrix exponentials, and develops the Estrada index `SimpleGraph.estradaIndex`
($\mathrm{EE}(G) = \mathrm{tr}(\exp(A(G)))$) of finite simple graphs together with its walk-moment
expansion, unconditional strict subgraph monotonicity, sharp $|V| + |E(G)|$ lower bound, complete
graph closed form, and concrete two-vertex witnesses.

## Main declarations

- **Matrix exponential trace, spectral formula, and monotonicity (`Matrix`)**:
  `Matrix.hasSum_trace_exp`, `Matrix.trace_exp_eq_tsum`,
  `Matrix.IsHermitian.trace_exp_eq_sum_exp_eigenvalues`,
  `Matrix.IsHermitian.trace_exp_eq_sum_exp_eigenvalues₀`,
  `Matrix.IsHermitian.trace_exp_nonneg`, `Matrix.IsHermitian.trace_exp_pos_estrada_index`,
  `Matrix.IsHermitian.card_add_trace_le_trace_exp`,
  `Matrix.IsHermitian.card_add_trace_eq_trace_exp_iff`,
  `Matrix.trace_pow_nonneg`, `Matrix.pow_apply_mono`, `Matrix.trace_pow_mono`,
  `Matrix.trace_exp_mono`.
- **Graph Estrada index, walk moments, and subgraph monotonicity (`SimpleGraph`)**:
  `SimpleGraph.estradaIndex`, `SimpleGraph.estradaIndex_def`, `SimpleGraph.estradaIndex_congr`,
  `SimpleGraph.estradaIndex_eq_sum_exp_eigenvalues`,
  `SimpleGraph.estradaIndex_eq_sum_exp_adjEigenvalues`,
  `SimpleGraph.estradaIndex_hasSum_trace_pow`, `SimpleGraph.estradaIndex_eq_tsum_trace_pow`,
  `SimpleGraph.trace_adjMatrix_pow_nonneg`, `SimpleGraph.estradaIndex_isEmpty`,
  `SimpleGraph.estradaIndex_bot`, `SimpleGraph.estradaIndex_nonneg`,
  `SimpleGraph.estradaIndex_pos`, `SimpleGraph.estradaIndex_pos_iff`,
  `SimpleGraph.Iso.estradaIndex_eq`, `SimpleGraph.estradaIndex_add_sub_card_edgeFinset_le`,
  `SimpleGraph.estradaIndex_mono`, `SimpleGraph.estradaIndex_lt_of_lt`,
  `SimpleGraph.estradaIndex_eq_iff_eq_of_le`.
- **Order-size lower bound, complete graphs, and concrete witnesses (`SimpleGraph`)**:
  `SimpleGraph.card_add_edgeFinset_card_le_estradaIndex`,
  `SimpleGraph.card_add_edgeFinset_card_eq_estradaIndex_iff`,
  `SimpleGraph.card_add_edgeFinset_card_lt_estradaIndex_of_ne_bot`,
  `SimpleGraph.estradaIndex_top`, `SimpleGraph.estradaIndex_top_fin_two`,
  `SimpleGraph.card_add_edgeFinset_card_top_fin_two`,
  `SimpleGraph.three_lt_estradaIndex_top_fin_two`,
  `SimpleGraph.card_add_edgeFinset_card_lt_estradaIndex_top_fin_two`,
  `SimpleGraph.estradaIndex_bot_fin_two`,
  `SimpleGraph.estradaIndex_bot_fin_two_eq_card_add_edgeFinset_card`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

/-! ### 1. Matrix Exponential Power-Series Trace, Spectral Formula, and Monotonicity -/

namespace Matrix

section TraceSeriesAndCFC

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For any finite real square matrix `A`, the series `∑ k, (k!)⁻¹ * (A ^ k).trace` converges to
`(NormedSpace.exp A).trace`. -/
theorem hasSum_trace_exp (A : Matrix n n ℝ) :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (A ^ k).trace) (NormedSpace.exp A).trace := by
  have hcont : Continuous (Matrix.traceLinearMap n ℝ ℝ) := by
    change Continuous fun M : Matrix n n ℝ ↦ ∑ i : n, M i i
    fun_prop
  simpa only [Function.comp_def, Matrix.traceLinearMap_apply, Matrix.trace_smul, smul_eq_mul] using
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (Matrix.traceLinearMap n ℝ ℝ) hcont

/-- Power-series `tsum` expansion of `(NormedSpace.exp A).trace` for a finite real square matrix
`A`. -/
theorem trace_exp_eq_tsum (A : Matrix n n ℝ) :
    (NormedSpace.exp A).trace = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (A ^ k).trace :=
  (hasSum_trace_exp A).tsum_eq.symm

/-- For a real symmetric (`IsHermitian`) matrix `A`, the trace of `NormedSpace.exp A` equals the sum
of `Real.exp` evaluated at its real eigenvalues `hA.eigenvalues`. -/
theorem IsHermitian.trace_exp_eq_sum_exp_eigenvalues {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : n, Real.exp (hA.eigenvalues i) := by
  rw [← hA.cfc_exp, hA.trace_cfc Real.exp]
  simp

/-- For a real symmetric (`IsHermitian`) matrix `A`, the trace of `NormedSpace.exp A` equals the sum
of `Real.exp` over its nonincreasingly sorted eigenvalues `hA.eigenvalues₀`. -/
theorem IsHermitian.trace_exp_eq_sum_exp_eigenvalues₀ {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (NormedSpace.exp A).trace = ∑ i : Fin (Fintype.card n), Real.exp (hA.eigenvalues₀ i) := by
  rw [hA.trace_exp_eq_sum_exp_eigenvalues]
  refine (Fintype.sum_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun i ↦ ?_).symm
  rw [hA.eigenvalues_apply_equivOfCardEq]

/-- The trace of `NormedSpace.exp A` is nonnegative for any real symmetric (`IsHermitian`) matrix
`A`. -/
theorem IsHermitian.trace_exp_nonneg {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    0 ≤ (NormedSpace.exp A).trace := by
  rw [hA.trace_exp_eq_sum_exp_eigenvalues]
  exact Finset.sum_nonneg fun i _ ↦ (Real.exp_pos (hA.eigenvalues i)).le

/-- On a nonempty finite index type, the trace of `NormedSpace.exp A` is strictly positive for any
real symmetric (`IsHermitian`) matrix `A`. -/
theorem IsHermitian.trace_exp_pos_estrada_index [Nonempty n] {A : Matrix n n ℝ}
    (hA : A.IsHermitian) : 0 < (NormedSpace.exp A).trace := by
  rw [hA.trace_exp_eq_sum_exp_eigenvalues]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos (hA.eigenvalues i)) Finset.univ_nonempty

/-- First-order convexity lower bound for the trace of the matrix exponential of a real symmetric
(`IsHermitian`) matrix: `(Fintype.card n : ℝ) + A.trace ≤ (NormedSpace.exp A).trace`. -/
theorem IsHermitian.card_add_trace_le_trace_exp {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (Fintype.card n : ℝ) + A.trace ≤ (NormedSpace.exp A).trace := by
  have htr : A.trace = ∑ i : n, hA.eigenvalues i := by
    simpa using hA.trace_eq_sum_eigenvalues
  rw [hA.trace_exp_eq_sum_exp_eigenvalues, htr]
  calc
    (Fintype.card n : ℝ) + ∑ i : n, hA.eigenvalues i
      = ∑ i : n, (1 + hA.eigenvalues i) := by simp [Finset.sum_add_distrib]
    _ ≤ ∑ i : n, Real.exp (hA.eigenvalues i) :=
      Finset.sum_le_sum fun i _ ↦ by linarith [Real.add_one_le_exp (hA.eigenvalues i)]

/-- Equality `(Fintype.card n : ℝ) + A.trace = (NormedSpace.exp A).trace` holds for a real symmetric
(`IsHermitian`) matrix `A` if and only if `A = 0`. -/
theorem IsHermitian.card_add_trace_eq_trace_exp_iff {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (Fintype.card n : ℝ) + A.trace = (NormedSpace.exp A).trace ↔ A = 0 := by
  refine ⟨fun heq ↦ hA.eigenvalues_eq_zero_iff.mp ?_, fun h0 ↦ ?_⟩
  · ext i
    by_contra hne
    have htr : A.trace = ∑ j : n, hA.eigenvalues j := by
      simpa using hA.trace_eq_sum_eigenvalues
    have hsum : ∑ j : n, (1 + hA.eigenvalues j) = ∑ j : n, Real.exp (hA.eigenvalues j) := by
      simpa [Finset.sum_add_distrib, htr, hA.trace_exp_eq_sum_exp_eigenvalues] using heq
    have hlt : ∑ j : n, (1 + hA.eigenvalues j) < ∑ j : n, Real.exp (hA.eigenvalues j) :=
      Finset.sum_lt_sum (fun j _ ↦ by linarith [Real.add_one_le_exp (hA.eigenvalues j)])
        ⟨i, Finset.mem_univ i, by linarith [Real.add_one_lt_exp hne]⟩
    exact hlt.ne hsum
  · subst h0
    simp

end TraceSeriesAndCFC

section NonnegativeMonotonicity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every power of an entrywise nonnegative real square matrix has nonnegative trace. -/
theorem trace_pow_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) :
    0 ≤ (A ^ k).trace :=
  Finset.sum_nonneg fun i _ ↦ Matrix.pow_apply_nonneg hA k i i

/-- Entrywise monotonicity of matrix powers for entrywise nonnegative real square matrices:
if `0 ≤ A i j ≤ B i j` for all `i, j`, then `(A ^ k) i j ≤ (B ^ k) i j` for all `k, i, j`. -/
theorem pow_apply_mono {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (k : ℕ) (i j : n) :
    (A ^ k) i j ≤ (B ^ k) i j := by
  have hB : ∀ u v, 0 ≤ B u v := fun u v ↦ (hA u v).trans (hAB u v)
  induction k generalizing i j with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun l _ ↦
      mul_le_mul (ih i l) (hAB l j) (hA l j) (Matrix.pow_apply_nonneg hB m i l)

/-- Trace monotonicity of matrix powers for entrywise nonnegative real square matrices:
if `0 ≤ A i j ≤ B i j` for all `i, j`, then `(A ^ k).trace ≤ (B ^ k).trace` for all `k`. -/
theorem trace_pow_mono {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j)
    (k : ℕ) :
    (A ^ k).trace ≤ (B ^ k).trace :=
  Finset.sum_le_sum fun i _ ↦ pow_apply_mono hA hAB k i i

/-- Trace monotonicity of the matrix exponential for entrywise nonnegative real square matrices:
if `0 ≤ A i j ≤ B i j` for all `i, j`, then `(NormedSpace.exp A).trace ≤ (NormedSpace.exp B).trace`.
-/
theorem trace_exp_mono {A B : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (hAB : ∀ i j, A i j ≤ B i j) :
    (NormedSpace.exp A).trace ≤ (NormedSpace.exp B).trace :=
  hasSum_le
    (fun k ↦ mul_le_mul_of_nonneg_left (trace_pow_mono hA hAB k)
      (inv_nonneg.mpr (Nat.cast_nonneg _)))
    (hasSum_trace_exp A) (hasSum_trace_exp B)

end NonnegativeMonotonicity

end Matrix

/-! ### 2. The Graph Estrada Index, Walk Moments, and Subgraph Monotonicity -/

namespace SimpleGraph

private lemma adjMatrix_real_nonneg {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (i j : V) :
    0 ≤ G.adjMatrix ℝ i j := by
  rw [adjMatrix_apply]
  split_ifs <;> norm_num

private lemma adjMatrix_real_mono {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) (i j : V) :
    H.adjMatrix ℝ i j ≤ G.adjMatrix ℝ i j := by
  simp only [adjMatrix_apply]
  by_cases hij : H.Adj i j
  · simp [hij, hHG hij]
  · simp only [hij, ↓reduceIte]
    split_ifs <;> norm_num

private lemma adjMatrix_real_eq_of_eq {V : Type*} {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H = G) :
    H.adjMatrix ℝ = G.adjMatrix ℝ := by
  ext i j
  simp only [adjMatrix_apply, hHG]

section EstradaBasic

variable {V : Type*} [Fintype V]

/-- The **Estrada index** `EE(G) = tr(exp(A(G)))` of a finite simple graph `G`, defined as the trace
of the matrix exponential of its real adjacency matrix `G.adjMatrix ℝ`. -/
noncomputable def estradaIndex (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ := by
  classical
  exact (NormedSpace.exp (G.adjMatrix ℝ)).trace

/-- Definitional expansion of `SimpleGraph.estradaIndex`. -/
theorem estradaIndex_def [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.estradaIndex = (NormedSpace.exp (G.adjMatrix ℝ)).trace := by
  rw [estradaIndex]
  congr!

/-- `SimpleGraph.estradaIndex` does not depend on the `DecidableRel` instance on `G.Adj`. -/
theorem estradaIndex_congr {G : SimpleGraph V} (d₁ d₂ : DecidableRel G.Adj) :
    @estradaIndex V _ G d₁ = @estradaIndex V _ G d₂ := by
  classical
  rw [estradaIndex_def, estradaIndex_def, @adjMatrix_real_eq_of_eq V G G d₁ d₂ rfl]

/-- Spectral formula expressing `G.estradaIndex` as the sum of `Real.exp` over the real eigenvalues
`G.isHermitian_adjMatrix_real.eigenvalues`. -/
theorem estradaIndex_eq_sum_exp_eigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.estradaIndex = ∑ i : V, Real.exp (G.isHermitian_adjMatrix_real.eigenvalues i) := by
  rw [estradaIndex_def, G.isHermitian_adjMatrix_real.trace_exp_eq_sum_exp_eigenvalues]

/-- Spectral formula expressing `G.estradaIndex` as the sum of `Real.exp` over the sorted real
adjacency eigenvalues `G.adjEigenvalues`. -/
theorem estradaIndex_eq_sum_exp_adjEigenvalues [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.estradaIndex = ∑ i : Fin (Fintype.card V), Real.exp (G.adjEigenvalues i) := by
  rw [estradaIndex_def, G.isHermitian_adjMatrix_real.trace_exp_eq_sum_exp_eigenvalues₀,
    adjEigenvalues_def]

/-- Walk-moment power-series convergence `∑ k, (k!)⁻¹ * tr(A(G)^k) = G.estradaIndex`. -/
theorem estradaIndex_hasSum_trace_pow [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (G.adjMatrix ℝ ^ k).trace) G.estradaIndex := by
  rw [estradaIndex_def]
  exact Matrix.hasSum_trace_exp (G.adjMatrix ℝ)

/-- Walk-moment `tsum` expansion of `G.estradaIndex`. -/
theorem estradaIndex_eq_tsum_trace_pow [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.estradaIndex = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (G.adjMatrix ℝ ^ k).trace :=
  G.estradaIndex_hasSum_trace_pow.tsum_eq.symm

/-- Every walk-moment `tr(A(G)^k)` of a finite simple graph is nonnegative. -/
theorem trace_adjMatrix_pow_nonneg [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    0 ≤ (G.adjMatrix ℝ ^ k).trace :=
  Matrix.trace_pow_nonneg G.adjMatrix_real_nonneg k

/-- On an empty vertex type, the Estrada index of any simple graph is `0`. -/
@[simp]
theorem estradaIndex_isEmpty [IsEmpty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.estradaIndex = 0 := by
  classical
  rw [estradaIndex_def, Matrix.trace]
  simp

/-- The Estrada index of the edgeless graph `⊥` on `V` equals `Fintype.card V`. -/
@[simp, grind =]
theorem estradaIndex_bot [DecidableRel (⊥ : SimpleGraph V).Adj] :
    (⊥ : SimpleGraph V).estradaIndex = Fintype.card V := by
  classical
  have hbot : (⊥ : SimpleGraph V).adjMatrix ℝ = 0 := by
    ext i j
    simp [adjMatrix_apply]
  rw [estradaIndex_def, hbot, NormedSpace.exp_zero, Matrix.trace_one]

/-- The Estrada index of any finite simple graph is nonnegative. -/
theorem estradaIndex_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ G.estradaIndex := by
  classical
  rw [estradaIndex_def]
  exact G.isHermitian_adjMatrix_real.trace_exp_nonneg

/-- On a nonempty finite vertex type, the Estrada index of any simple graph is strictly positive. -/
theorem estradaIndex_pos [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.estradaIndex := by
  classical
  rw [estradaIndex_def]
  exact G.isHermitian_adjMatrix_real.trace_exp_pos_estrada_index

/-- The Estrada index of a finite simple graph on `V` is strictly positive if and only if `V` is
nonempty. -/
@[simp]
theorem estradaIndex_pos_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 < G.estradaIndex ↔ Nonempty V := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [not_nonempty_iff.mpr hV]
  · exact iff_of_true G.estradaIndex_pos hV

/-- Graph isomorphisms preserve the Estrada index. -/
theorem Iso.estradaIndex_eq {W : Type*} [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    G.estradaIndex = H.estradaIndex := by
  classical
  have htr : ∀ k : ℕ, (G.adjMatrix ℝ ^ k).trace = (H.adjMatrix ℝ ^ k).trace := fun k ↦ by
    have hpow : (G.adjMatrix ℝ ^ k).reindex e e = H.adjMatrix ℝ ^ k := by
      have hm := map_pow (Matrix.reindexAlgEquiv ℝ ℝ (e : V ≃ W)) (G.adjMatrix ℝ) k
      rw [Matrix.coe_reindexAlgEquiv] at hm
      rw [hm, e.reindex_adjMatrix ℝ]
    rw [← hpow, Matrix.trace, Matrix.trace]
    exact (Equiv.sum_comp (e : V ≃ W).symm fun v ↦ (G.adjMatrix ℝ ^ k) v v).symm
  exact G.estradaIndex_hasSum_trace_pow.unique
    (by simpa only [← htr] using H.estradaIndex_hasSum_trace_pow)

/-- Quantitative subgraph monotonicity for the Estrada index: if `H ≤ G`, then
`H.estradaIndex + (#G.edgeFinset - #H.edgeFinset) ≤ G.estradaIndex`. -/
theorem estradaIndex_add_sub_card_edgeFinset_le {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) :
    H.estradaIndex + ((G.edgeFinset.card : ℝ) - (H.edgeFinset.card : ℝ)) ≤ G.estradaIndex := by
  classical
  have hdiff : HasSum
      (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (G.adjMatrix ℝ ^ k).trace -
        (k.factorial : ℝ)⁻¹ * (H.adjMatrix ℝ ^ k).trace)
      (G.estradaIndex - H.estradaIndex) :=
    G.estradaIndex_hasSum_trace_pow.sub H.estradaIndex_hasSum_trace_pow
  have hnn : ∀ k : ℕ, 0 ≤ (k.factorial : ℝ)⁻¹ * (G.adjMatrix ℝ ^ k).trace -
      (k.factorial : ℝ)⁻¹ * (H.adjMatrix ℝ ^ k).trace := fun k ↦
    sub_nonneg.mpr <| mul_le_mul_of_nonneg_left
      (Matrix.trace_pow_mono H.adjMatrix_real_nonneg (adjMatrix_real_mono hHG) k)
      (inv_nonneg.mpr (Nat.cast_nonneg _))
  have h2 := le_hasSum hdiff 2 (fun k _ ↦ hnn k)
  rw [G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ,
    H.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ] at h2
  norm_num [Nat.factorial] at h2
  linarith

/-- Subgraph monotonicity of the Estrada index: `H ≤ G` implies `H.estradaIndex ≤ G.estradaIndex`.
-/
theorem estradaIndex_mono {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H ≤ G) :
    H.estradaIndex ≤ G.estradaIndex := by
  have hcard : (H.edgeFinset.card : ℝ) ≤ G.edgeFinset.card :=
    Nat.cast_le.mpr (Finset.card_le_card (edgeFinset_mono hHG))
  linarith [estradaIndex_add_sub_card_edgeFinset_le hHG]

/-- Unconditional strict subgraph monotonicity of the Estrada index: `H < G` implies
`H.estradaIndex < G.estradaIndex` without any connectedness assumption. -/
theorem estradaIndex_lt_of_lt {H G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (hHG : H < G) :
    H.estradaIndex < G.estradaIndex := by
  have hcard : (H.edgeFinset.card : ℝ) < G.edgeFinset.card :=
    Nat.cast_lt.mpr (Finset.card_lt_card (edgeFinset_strict_mono hHG))
  linarith [estradaIndex_add_sub_card_edgeFinset_le hHG.le]

/-- For a subgraph `H ≤ G`, `H.estradaIndex = G.estradaIndex` holds if and only if `H = G`. -/
theorem estradaIndex_eq_iff_eq_of_le {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) :
    H.estradaIndex = G.estradaIndex ↔ H = G :=
  ⟨fun heq ↦ hHG.eq_or_lt.resolve_right fun hlt ↦ (estradaIndex_lt_of_lt hlt).ne heq,
    fun heq ↦ by
      subst heq
      exact estradaIndex_congr _ _⟩

end EstradaBasic

/-! ### 3. Sharp Order–Size Lower Bound, Complete Graphs, and Concrete Witnesses -/

section BoundsCompleteAndWitnesses

variable {V : Type*} [Fintype V]

/-- Sharp combinatorial lower bound on the Estrada index:
`#V + #G.edgeFinset ≤ G.estradaIndex` for every finite simple graph `G`. -/
theorem card_add_edgeFinset_card_le_estradaIndex (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) ≤ G.estradaIndex := by
  have h := estradaIndex_add_sub_card_edgeFinset_le (bot_le : (⊥ : SimpleGraph V) ≤ G)
  have hbot : (@edgeFinset V ⊥ (SimpleGraph.fintypeEdgeSet ⊥)).card = 0 :=
    Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem (by simp))
  rw [hbot] at h
  simpa using h

/-- For any non-edgeless finite simple graph `G ≠ ⊥`, the Estrada index strictly exceeds
`#V + #G.edgeFinset`. -/
theorem card_add_edgeFinset_card_lt_estradaIndex_of_ne_bot {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G ≠ ⊥) :
    (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) < G.estradaIndex := by
  classical
  obtain ⟨u, v, huv⟩ : ∃ u v : V, G.Adj u v := by
    by_contra! hno
    refine hG ?_
    ext a b
    exact iff_of_false (hno a b) id
  have hdeg : (1 : ℝ) ≤ (G.adjMatrix ℝ ^ 2) u u := by
    have hpos : 1 ≤ G.degree u :=
      Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
    have hdiag : (G.adjMatrix ℝ ^ 2) u u = G.degree u := by
      simpa only [sq] using G.adjMatrix_mul_self_apply_self (α := ℝ) u
    rw [hdiag]
    exact_mod_cast hpos
  have hpow4_uu : (1 : ℝ) ≤ (G.adjMatrix ℝ ^ 4) u u := by
    have hsplit : G.adjMatrix ℝ ^ 4 = G.adjMatrix ℝ ^ 2 * G.adjMatrix ℝ ^ 2 := by
      rw [← pow_add]
    rw [hsplit, Matrix.mul_apply]
    have hnn2 := Matrix.pow_apply_nonneg G.adjMatrix_real_nonneg 2
    have hsingle : (G.adjMatrix ℝ ^ 2) u u * (G.adjMatrix ℝ ^ 2) u u ≤
        ∑ w : V, (G.adjMatrix ℝ ^ 2) u w * (G.adjMatrix ℝ ^ 2) w u :=
      Finset.single_le_sum (fun w _ ↦ mul_nonneg (hnn2 u w) (hnn2 w u)) (Finset.mem_univ u)
    nlinarith
  have htr4 : (1 : ℝ) ≤ (G.adjMatrix ℝ ^ 4).trace := by
    have hnn4 := Matrix.pow_apply_nonneg G.adjMatrix_real_nonneg 4
    exact hpow4_uu.trans <|
      Finset.single_le_sum (fun w _ ↦ hnn4 w w) (Finset.mem_univ u)
  let s : Finset ℕ := {0, 1, 2, 4}
  have hsum := sum_le_hasSum s
    (fun k _ ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (G.trace_adjMatrix_pow_nonneg k))
    G.estradaIndex_hasSum_trace_pow
  have hs_eval : ∑ k ∈ s, (k.factorial : ℝ)⁻¹ * (G.adjMatrix ℝ ^ k).trace =
      (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) +
        (24 : ℝ)⁻¹ * (G.adjMatrix ℝ ^ 4).trace := by
    simp only [s, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Nat.reduceEqDiff,
      not_false_eq_true, or_self, Finset.sum_singleton, pow_zero, pow_one, Matrix.trace_one,
      G.trace_adjMatrix ℝ, G.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset ℝ, Nat.factorial]
    ring
  linarith

/-- Equality `#V + #G.edgeFinset = G.estradaIndex` holds if and only if `G = ⊥`. -/
theorem card_add_edgeFinset_card_eq_estradaIndex_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Fintype.card V : ℝ) + (G.edgeFinset.card : ℝ) = G.estradaIndex ↔ G = ⊥ := by
  refine ⟨fun heq ↦ ?_, fun hbot ↦ ?_⟩
  · by_contra hne
    exact (card_add_edgeFinset_card_lt_estradaIndex_of_ne_bot hne).ne heq
  · subst hbot
    simp

/-- Closed-form Estrada index of the complete graph `⊤ : SimpleGraph V` on a finite vertex type `V`:
`EE(K_V) = exp(#V - 1) + (#V - 1) * exp(-1)`. -/
theorem estradaIndex_top [DecidableRel (⊤ : SimpleGraph V).Adj] :
    (⊤ : SimpleGraph V).estradaIndex =
      Real.exp ((Fintype.card V : ℝ) - 1) + ((Fintype.card V : ℝ) - 1) * Real.exp (-1) := by
  classical
  let n : ℝ := Fintype.card V
  let J : Matrix V V ℝ := Matrix.of 1
  have hJJ : J * J = n • J := by
    ext i j
    simp [J, n, Matrix.mul_apply]
  have hJpow : ∀ k : ℕ, J ^ (k + 1) = n ^ k • J := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, ih, smul_mul_assoc, hJJ, smul_smul, pow_succ]
  have hJtr_term : ∀ k : ℕ,
      (k.factorial : ℝ)⁻¹ * (J ^ k).trace =
        (k.factorial : ℝ)⁻¹ * n ^ k + if k = 0 then n - 1 else 0 := fun k ↦ by
    rcases k with _ | m
    · simp [n, Matrix.trace_one]
    · have htrJ : J.trace = n := by simp [J, n, Matrix.trace]
      rw [hJpow m, Matrix.trace_smul, htrJ, smul_eq_mul, ← pow_succ]
      simp
  have hExp_n : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * n ^ k) (Real.exp n) := by
    simpa only [Real.exp_eq_exp_ℝ, smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) n
  have hJ_sum : HasSum (fun k : ℕ ↦ (k.factorial : ℝ)⁻¹ * (J ^ k).trace)
      (Real.exp n + (n - 1)) := by
    simpa only [← hJtr_term] using hExp_n.add (hasSum_ite_eq (0 : ℕ) (n - 1))
  have htr_expJ : (NormedSpace.exp J).trace = Real.exp n + (n - 1) :=
    (Matrix.hasSum_trace_exp J).unique hJ_sum
  have hadj : (⊤ : SimpleGraph V).adjMatrix ℝ = J + (-1 : ℝ) • (1 : Matrix V V ℝ) := by
    ext i j
    by_cases hij : i = j <;> simp [J, adjMatrix_apply, hij]
  have hcomm : Commute J ((-1 : ℝ) • (1 : Matrix V V ℝ)) :=
    (Commute.one_right J).smul_right (-1 : ℝ)
  rw [estradaIndex_def, hadj, Matrix.exp_add_of_commute J _ hcomm,
    NormedSpace.exp_real_smul_one (-1 : ℝ), mul_smul_comm, mul_one, Matrix.trace_smul,
    htr_expJ, smul_eq_mul, mul_add, ← Real.exp_add, show (-1 : ℝ) + n = n - 1 by ring]
  dsimp only [n]
  ring

/-- Concrete evaluation on `Fin 2`: the complete graph `K₂` has Estrada index
`exp 1 + exp (-1)`. -/
theorem estradaIndex_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).estradaIndex = Real.exp 1 + Real.exp (-1) := by
  rw [estradaIndex_top, Fintype.card_fin]
  norm_num

/-- On `Fin 2`, `#V + #E(K₂) = 3`. -/
theorem card_add_edgeFinset_card_top_fin_two :
    (Fintype.card (Fin 2) : ℝ) + ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) = 3 := by
  have hedg : (⊤ : SimpleGraph (Fin 2)).edgeFinset.card = 1 := by decide
  rw [Fintype.card_fin, hedg]
  norm_num

/-- Strict lower-bound witness on `Fin 2`: `#V + #E(K₂) < EE(K₂)`. -/
theorem card_add_edgeFinset_card_lt_estradaIndex_top_fin_two :
    (Fintype.card (Fin 2) : ℝ) + ((⊤ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) <
      (⊤ : SimpleGraph (Fin 2)).estradaIndex := by
  refine card_add_edgeFinset_card_lt_estradaIndex_of_ne_bot fun hbot ↦ ?_
  have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  rw [hbot] at hadj
  exact hadj

/-- Strict numerical gap witness for `K₂`: `3 < EE(K₂) = exp 1 + exp (-1)`. -/
theorem three_lt_estradaIndex_top_fin_two :
    (3 : ℝ) < (⊤ : SimpleGraph (Fin 2)).estradaIndex := by
  linarith [card_add_edgeFinset_card_top_fin_two,
    card_add_edgeFinset_card_lt_estradaIndex_top_fin_two]

/-- Equality witness on `Fin 2`: the edgeless graph `⊥` has Estrada index `2`. -/
theorem estradaIndex_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).estradaIndex = 2 := by
  simp

/-- Equality attainment witness on `Fin 2`: `EE(⊥) = #V + #E(⊥) = 2`. -/
theorem estradaIndex_bot_fin_two_eq_card_add_edgeFinset_card :
    (⊥ : SimpleGraph (Fin 2)).estradaIndex =
      (Fintype.card (Fin 2) : ℝ) + ((⊥ : SimpleGraph (Fin 2)).edgeFinset.card : ℝ) := by
  simp

end BoundsCompleteAndWitnesses

end SimpleGraph
