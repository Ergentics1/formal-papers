module

public import PaperLib.Combinatorics.Digraph.Boundary
public import PaperLib.Combinatorics.Digraph.ExpanderMixing
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.Probability.CoveringHittingTimes.MeanHitting
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import PaperLib.Combinatorics.Digraph.Circulant
import PaperLib.Probability.CoveringHittingTimes.TailBounds
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Directed Graph Out-Laplacian Matrices and Random-Walk Markov Kernels

Combinatorial out-Laplacian matrices `Digraph.outLaplacianMatrix`, simple random-walk Markov
kernels `Digraph.randomWalkKernel` on finite directed graphs, one-step expectation formulas,
isomorphism and vertex-transitivity invariance of pairwise mean hitting times, first-step Poisson
equations, and worked calculations on the two-vertex directed cycle `directedCycleTwo`.

## Main declarations

- `Digraph.outLaplacianMatrix`, `Digraph.outLaplacianMatrix_def`,
  `Digraph.outLaplacianMatrix_apply`, `Digraph.outLaplacianMatrix_diag`,
  `Digraph.outLaplacianMatrix_apply_of_ne`, `Digraph.outLaplacianMatrix_eq_piecewise`,
  `Digraph.outLaplacianMatrix_eq_piecewise_of_isLoopless`,
  `Digraph.outLaplacianMatrix_mulVec_apply`, `Digraph.outLaplacianMatrix_mulVec_const`: the
  combinatorial out-Laplacian `Matrix.diagonal (fun i ↦ (D.outDegree i : R)) - adjMatrix D R` of a
  finite digraph and its action on vectors.
- `Digraph.randomWalkKernel`, `Digraph.randomWalkKernel_apply`, `Digraph.randomWalkKernel_def`,
  `Digraph.instIsMarkovKernelRandomWalkKernel`,
  `Digraph.randomWalkKernel_apply_of_outDegree_eq_zero`,
  `Digraph.randomWalkKernel_apply_singleton`, `Digraph.randomWalkKernel_apply_singleton_of_adj`,
  `Digraph.randomWalkKernel_apply_singleton_of_not_adj`, `Digraph.lintegral_randomWalkKernel`,
  `Digraph.lintegral_randomWalkKernel_of_outDegree_pos`,
  `Digraph.lintegral_randomWalkKernel_eq_outNeighborSet_sum`: the simple random-walk Markov kernel
  choosing uniformly among out-neighbors when `0 < D.outDegree x` and remaining at `x` when
  `D.outDegree x = 0`.
- `Digraph.Iso.map_randomWalkKernel`, `Digraph.Iso.meanHittingTime_randomWalkKernel`,
  `Digraph.Iso.meanHittingTime_randomWalkKernel_of_apply_eq`,
  `Digraph.IsVertexTransitive.meanHittingTime_randomWalkKernel_eq`,
  `Digraph.IsVertexTransitive.sum_meanHittingTime_randomWalkKernel_eq`,
  `Digraph.IsVertexTransitive.iSup_meanHittingTime_randomWalkKernel_eq`: invariance of random-walk
  transition laws and pairwise mean hitting times under digraph isomorphisms and vertex
  transitivity.
- `Digraph.meanHittingTime_randomWalkKernel_eq_one_add_lintegral`,
  `Digraph.meanHittingTime_randomWalkKernel_eq_one_add_inv_mul_sum`,
  `Digraph.meanHittingTime_randomWalkKernel_eq_top_of_outDegree_eq_zero`: first-step Poisson
  equations and sink hitting-time divergence for `D.randomWalkKernel`.
- `Digraph.randomWalkKernel_directedCycleTwo_zero`,
  `Digraph.randomWalkKernel_directedCycleTwo_one`,
  `Digraph.meanHittingTime_randomWalkKernel_directedCycleTwo`: explicit transition laws, mean
  hitting times, and commute time on the two-vertex directed cycle `directedCycleTwo`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped ENNReal Matrix
open PaperLib.Digraph (adjMatrix adjMatrix_apply)

namespace Digraph

/-! ### Combinatorial out-Laplacian matrix of a digraph -/

section OutLaplacianMatrix

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The combinatorial **out-Laplacian matrix** `L_out(D) = D_out - A` of a finite digraph `D`
with entries in `R`, defined as the matrix out-Laplacian `(adjMatrix D R).outLaplacian`. -/
@[expose]
noncomputable def outLaplacianMatrix (D : Digraph V) (R : Type*) [AddCommGroupWithOne R] :
    Matrix V V R :=
  (adjMatrix D R).outLaplacian

/-- Definitional expansion of `Digraph.outLaplacianMatrix` as `(D.adjMatrix R).outLaplacian`. -/
theorem outLaplacianMatrix_def (D : Digraph V) (R : Type*) [AddCommGroupWithOne R] :
    D.outLaplacianMatrix R = (adjMatrix D R).outLaplacian :=
  rfl

/-- Entrywise evaluation of `D.outLaplacianMatrix R` at `(i, j)`. -/
@[simp, grind =]
theorem outLaplacianMatrix_apply (D : Digraph V) (R : Type*) [AddCommGroupWithOne R]
    (i j : V) :
    D.outLaplacianMatrix R i j =
      (if i = j then (D.outDegree i : R) else 0) - adjMatrix D R i j := by
  rw [outLaplacianMatrix_def, Matrix.outLaplacian_apply, Matrix.outWeight_def, D.sum_adjMatrix_row]

/-- Diagonal entry `(i, i)` of `D.outLaplacianMatrix R`. -/
theorem outLaplacianMatrix_diag (D : Digraph V) (R : Type*) [AddCommGroupWithOne R]
    (i : V) :
    D.outLaplacianMatrix R i i = (D.outDegree i : R) - adjMatrix D R i i := by
  simp

/-- Off-diagonal entry `(i, j)` (`i ≠ j`) of `D.outLaplacianMatrix R`. -/
theorem outLaplacianMatrix_apply_of_ne (D : Digraph V) (R : Type*) [AddCommGroupWithOne R]
    {i j : V} (hij : i ≠ j) :
    D.outLaplacianMatrix R i j = -adjMatrix D R i j := by
  simp [hij]

/-- Piecewise formula for `D.outLaplacianMatrix R i j` separating diagonal and off-diagonal
entries. -/
theorem outLaplacianMatrix_eq_piecewise (D : Digraph V) (R : Type*) [AddCommGroupWithOne R]
    (i j : V) :
    D.outLaplacianMatrix R i j =
      if i = j then (D.outDegree i : R) - adjMatrix D R i i else -adjMatrix D R i j := by
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

/-- On a loopless digraph `D`, `D.outLaplacianMatrix R i j` equals `D.outDegree i` on the diagonal
`i = j`, `-1` on arcs `D.Adj i j`, and `0` elsewhere. -/
theorem outLaplacianMatrix_eq_piecewise_of_isLoopless {D : Digraph V} (hD : D.IsLoopless)
    (R : Type*) [AddCommGroupWithOne R] [DecidableRel D.Adj] (i j : V) :
    D.outLaplacianMatrix R i j =
      if i = j then (D.outDegree i : R) else if D.Adj i j then -1 else 0 := by
  by_cases hij : i = j
  · subst hij
    simp [hD.not_adj_self i]
  · simp only [hij, ↓reduceIte, outLaplacianMatrix_apply_of_ne _ _ hij, adjMatrix_apply]
    split_ifs <;> simp

/-- Action of `D.outLaplacianMatrix R` on a vector `x : V → R`. -/
theorem outLaplacianMatrix_mulVec_apply (D : Digraph V) (R : Type*) [Ring R] (x : V → R) (i : V) :
    (D.outLaplacianMatrix R *ᵥ x) i = ∑ j : V, adjMatrix D R i j * (x i - x j) :=
  Matrix.outLaplacian_mulVec_apply (adjMatrix D R) x i

/-- Constant vectors lie in the right kernel of `D.outLaplacianMatrix R`. -/
theorem outLaplacianMatrix_mulVec_const (D : Digraph V) (R : Type*) [Ring R] (c : R) :
    D.outLaplacianMatrix R *ᵥ (fun _ ↦ c) = 0 :=
  Matrix.outLaplacian_mulVec_const (adjMatrix D R) c

end OutLaplacianMatrix

/-! ### Simple random-walk Markov kernel on a finite digraph -/

section RandomWalkKernel

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma sum_smul_dirac_singleton (w : V → ℝ≥0∞) (y : V) :
    (∑ z : V, w z • Measure.dirac z) {y} = w y := by
  classical
  have hterm : ∀ z : V, (w z • Measure.dirac z) {y} = if z = y then w z else 0 := fun z ↦ by
    rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hzy : z = y
    · subst hzy; simp
    · simp [hzy]
  simp only [sum_apply, hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- The **simple random-walk Markov kernel** on a finite digraph `D`: from vertex `x`, it stays
at `x` via `Measure.dirac x` when `D.outDegree x = 0`, and otherwise steps uniformly to an
out-neighbor `y` with probability `(D.outDegree x : ℝ≥0∞)⁻¹`. -/
noncomputable def randomWalkKernel (D : Digraph V) : Kernel V V :=
  Kernel.ofFunOfCountable fun x ↦
    if D.outDegree x = 0 then Measure.dirac x
    else ∑ y : V,
      (@ite ℝ≥0∞ (D.Adj x y) (Classical.propDecidable (D.Adj x y))
        ((D.outDegree x : ℝ≥0∞))⁻¹ 0) • Measure.dirac y

/-- Evaluation of `D.randomWalkKernel` at a vertex `x : V`. -/
theorem randomWalkKernel_apply (D : Digraph V) (x : V) :
    D.randomWalkKernel x =
      if D.outDegree x = 0 then Measure.dirac x
      else ∑ y : V,
        (@ite ℝ≥0∞ (D.Adj x y) (Classical.propDecidable (D.Adj x y))
          ((D.outDegree x : ℝ≥0∞))⁻¹ 0) • Measure.dirac y := by
  rfl

/-- Definitional expansion of `D.randomWalkKernel`. -/
theorem randomWalkKernel_def (D : Digraph V) [DecidableRel D.Adj] :
    D.randomWalkKernel = Kernel.ofFunOfCountable fun x ↦
      if D.outDegree x = 0 then Measure.dirac x
      else ∑ y : V, (if D.Adj x y then ((D.outDegree x : ℝ≥0∞))⁻¹ else 0) • Measure.dirac y := by
  ext x s
  rw [randomWalkKernel_apply]
  change (if D.outDegree x = 0 then Measure.dirac x else _) s =
    (if D.outDegree x = 0 then Measure.dirac x else _) s
  split_ifs with hx
  · rfl
  · congr 1
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : D.Adj x y <;> simp [hxy]

/-- `D.randomWalkKernel` is a Markov transition kernel on `V`. -/
instance instIsMarkovKernelRandomWalkKernel (D : Digraph V) :
    IsMarkovKernel D.randomWalkKernel := by
  classical
  refine ⟨fun x ↦ ⟨?_⟩⟩
  rw [randomWalkKernel_def]
  change (if D.outDegree x = 0 then Measure.dirac x else _) Set.univ = 1
  split_ifs with hx
  · simp
  · simp only [sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
      ← D.outDegree_eq_card_filter x]
    exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hx) (ENNReal.natCast_ne_top _)

/-- At a sink vertex `x` (`D.outDegree x = 0`), `D.randomWalkKernel x` is `Measure.dirac x`. -/
@[simp, grind =]
theorem randomWalkKernel_apply_of_outDegree_eq_zero {D : Digraph V} {x : V}
    (hx : D.outDegree x = 0) :
    D.randomWalkKernel x = Measure.dirac x := by
  rw [randomWalkKernel_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

/-- Evaluation of `D.randomWalkKernel x` on a singleton `{y}`. -/
@[simp, grind =]
theorem randomWalkKernel_apply_singleton [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (x y : V) :
    D.randomWalkKernel x {y} =
      if D.outDegree x = 0 then (if y = x then 1 else 0)
      else if D.Adj x y then ((D.outDegree x : ℝ≥0∞))⁻¹ else 0 := by
  rw [randomWalkKernel_def]
  change (if D.outDegree x = 0 then Measure.dirac x else _) {y} = _
  by_cases hx : D.outDegree x = 0
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      Measure.dirac_apply' x (measurableSet_singleton y)]
    by_cases hyx : y = x
    · subst hyx; simp
    · simp [hyx]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      sum_smul_dirac_singleton]

/-- Along an arc `D.Adj x y`, the one-step transition probability is `(D.outDegree x : ℝ≥0∞)⁻¹`. -/
theorem randomWalkKernel_apply_singleton_of_adj {D : Digraph V} {x y : V} (hxy : D.Adj x y) :
    D.randomWalkKernel x {y} = ((D.outDegree x : ℝ≥0∞))⁻¹ := by
  classical
  have hx : D.outDegree x ≠ 0 := (D.outDegree_pos_iff.mpr ⟨y, hxy⟩).ne'
  simp [hx, hxy]

/-- When `0 < D.outDegree x` and `¬ D.Adj x y`, the one-step transition probability is `0`. -/
theorem randomWalkKernel_apply_singleton_of_not_adj {D : Digraph V} {x y : V}
    (hx : 0 < D.outDegree x) (hxy : ¬ D.Adj x y) :
    D.randomWalkKernel x {y} = 0 := by
  classical
  simp [hx.ne', hxy]

/-- One-step Lebesgue expectation against `D.randomWalkKernel x`. -/
theorem lintegral_randomWalkKernel (D : Digraph V) [DecidableRel D.Adj] (f : V → ℝ≥0∞) (x : V) :
    ∫⁻ y, f y ∂(D.randomWalkKernel x) =
      if D.outDegree x = 0 then f x
      else ((D.outDegree x : ℝ≥0∞))⁻¹ * ∑ y : V, if D.Adj x y then f y else 0 := by
  have hf : Measurable f := measurable_of_countable f
  rw [randomWalkKernel_def]
  change ∫⁻ y, f y ∂(if D.outDegree x = 0 then Measure.dirac x else _) = _
  split_ifs with hx
  · exact lintegral_dirac' x hf
  · rw [lintegral_fintype]
    have hterm : ∀ y : V,
        f y * (∑ z : V, (if D.Adj x z then ((D.outDegree x : ℝ≥0∞))⁻¹ else 0) •
          Measure.dirac z) {y} =
          ((D.outDegree x : ℝ≥0∞))⁻¹ * (if D.Adj x y then f y else 0) := fun y ↦ by
      rw [sum_smul_dirac_singleton]
      by_cases hxy : D.Adj x y
      · simp [hxy, mul_comm]
      · simp [hxy]
    simp_rw [hterm, ← Finset.mul_sum]

/-- Filtered `Finset` form of the one-step expectation when `0 < D.outDegree x`. -/
theorem lintegral_randomWalkKernel_of_outDegree_pos {D : Digraph V} [DecidableRel D.Adj]
    {x : V} (hx : 0 < D.outDegree x) (f : V → ℝ≥0∞) :
    ∫⁻ y, f y ∂(D.randomWalkKernel x) =
      ((D.outDegree x : ℝ≥0∞))⁻¹ * ∑ y ∈ Finset.univ.filter (D.Adj x), f y := by
  rw [lintegral_randomWalkKernel, ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne',
    Finset.sum_filter]

/-- `Set.toFinite.toFinset` out-neighborhood form of the one-step expectation when
`0 < D.outDegree x`. -/
theorem lintegral_randomWalkKernel_eq_outNeighborSet_sum {D : Digraph V} {x : V}
    (hx : 0 < D.outDegree x) (f : V → ℝ≥0∞) :
    ∫⁻ y, f y ∂(D.randomWalkKernel x) =
      ((D.outDegree x : ℝ≥0∞))⁻¹ * ∑ y ∈ (Set.toFinite (D.outNeighborSet x)).toFinset, f y := by
  classical
  rw [lintegral_randomWalkKernel_of_outDegree_pos hx]
  congr 2
  ext y
  simp [D.mem_outNeighborSet_iff]

end RandomWalkKernel

/-! ### Invariance under digraph isomorphisms and vertex transitivity -/

section IsomorphismInvariance

variable {V W : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
  [Fintype W] [MeasurableSpace W] [MeasurableSingletonClass W]

/-- A digraph isomorphism `φ : D.Iso E` pushes forward the transition law `D.randomWalkKernel x`
to `E.randomWalkKernel (φ x)`. -/
theorem Iso.map_randomWalkKernel {D : Digraph V} {E : Digraph W} (φ : D.Iso E) (x : V) :
    (D.randomWalkKernel x).map φ = E.randomWalkKernel (φ x) := by
  classical
  have hφ : Measurable φ := measurable_of_countable φ
  rw [randomWalkKernel_def, randomWalkKernel_def]
  change Measure.map φ (if D.outDegree x = 0 then Measure.dirac x else _) =
    (if E.outDegree (φ x) = 0 then Measure.dirac (φ x) else _)
  by_cases hx : D.outDegree x = 0
  · have hx' : E.outDegree (φ x) = 0 := (φ.outDegree_eq x).trans hx
    simp [hx, hx', Measure.map_dirac' hφ x]
  · have hx' : E.outDegree (φ x) ≠ 0 := by rwa [φ.outDegree_eq x]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx',
      φ.outDegree_eq x]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.map_apply hφ hs]
    simp only [sum_apply, smul_apply, Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (hφ hs),
      smul_eq_mul]
    refine Fintype.sum_equiv φ.toEquiv _ _ fun z ↦ ?_
    simp [φ.map_rel_iff, Set.indicator_apply]

/-- Digraph isomorphisms preserve pairwise mean hitting times of the simple random walk. -/
theorem Iso.meanHittingTime_randomWalkKernel {D : Digraph V} {E : Digraph W} (φ : D.Iso E)
    (x y : V) :
    E.randomWalkKernel.meanHittingTime (φ x) (φ y) = D.randomWalkKernel.meanHittingTime x y := by
  have hφ : Measurable φ := measurable_of_countable φ
  have hlaw :
      (markovChainLaw (Measure.dirac x) D.randomWalkKernel).map (fun ω n ↦ φ (ω n)) =
        markovChainLaw (Measure.dirac (φ x)) E.randomWalkKernel := by
    rw [← Measure.map_dirac' hφ x]
    exact Measure.markovChainLaw_map_comp (Measure.dirac x) D.randomWalkKernel
      E.randomWalkKernel hφ φ.map_randomWalkKernel
  have hmeas : Measurable fun ω : ℕ → W ↦
      ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {φ y} 0 ω) :=
    (measurable_of_countable _).comp
      (Filtration.adapted_piLE.isStoppingTime_hittingAfter (n := 0)
        (measurableSet_singleton (φ y))).measurable'
  calc E.randomWalkKernel.meanHittingTime (φ x) (φ y)
      = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {φ y} 0 ω)
          ∂markovChainLaw (Measure.dirac (φ x)) E.randomWalkKernel := by
        rw [Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def]
    _ = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {φ y} 0 ω)
          ∂((markovChainLaw (Measure.dirac x) D.randomWalkKernel).map (fun ω n ↦ φ (ω n))) := by
        rw [hlaw]
    _ = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {φ y} 0 (fun n ↦ φ (ω n)))
          ∂markovChainLaw (Measure.dirac x) D.randomWalkKernel :=
        MeasureTheory.lintegral_map hmeas
          (measurable_pi_iff.mpr fun n ↦ hφ.comp (measurable_pi_apply n))
    _ = ∫⁻ ω, ENat.toENNReal (hittingAfter (fun n ω ↦ ω n) {y} 0 ω)
          ∂markovChainLaw (Measure.dirac x) D.randomWalkKernel := by
        refine lintegral_congr fun ω ↦ congrArg ENat.toENNReal ?_
        have hpred : ∀ j : ℕ, (φ (ω j) ∈ ({φ y} : Set W)) ↔ (ω j ∈ ({y} : Set V)) := fun j ↦ by
          simp [φ.injective.eq_iff]
        dsimp only [hittingAfter]
        rw [exists_congr fun j ↦ and_congr_right fun _ ↦ hpred j]
        simp_rw [hpred]
        rfl
    _ = D.randomWalkKernel.meanHittingTime x y := by
        rw [Kernel.meanHittingTime_def, Kernel.meanSetHittingTime_def]

/-- Automorphism transport of pairwise mean hitting times when `φ x = u`. -/
theorem Iso.meanHittingTime_randomWalkKernel_of_apply_eq {D : Digraph V} (φ : D.Iso D) {x u : V}
    (hφ : φ x = u) (y : V) :
    D.randomWalkKernel.meanHittingTime u (φ y) = D.randomWalkKernel.meanHittingTime x y :=
  hφ ▸ φ.meanHittingTime_randomWalkKernel x y

/-- In a vertex-transitive finite digraph, for any `x, u, y : V` there is an automorphism `φ`
carrying `x` to `u` such that `meanHittingTime u (φ y) = meanHittingTime x y`. -/
theorem IsVertexTransitive.meanHittingTime_randomWalkKernel_eq {D : Digraph V}
    (hD : D.IsVertexTransitive) (x u y : V) :
    ∃ φ : D.Iso D, φ x = u ∧
      D.randomWalkKernel.meanHittingTime u (φ y) = D.randomWalkKernel.meanHittingTime x y := by
  obtain ⟨φ, hφ⟩ := hD x u
  exact ⟨φ, hφ, φ.meanHittingTime_randomWalkKernel_of_apply_eq hφ y⟩

/-- In a vertex-transitive finite digraph, the sum of mean hitting times over all targets is
independent of the starting vertex. -/
theorem IsVertexTransitive.sum_meanHittingTime_randomWalkKernel_eq {D : Digraph V}
    (hD : D.IsVertexTransitive) (x u : V) :
    ∑ y : V, D.randomWalkKernel.meanHittingTime u y =
      ∑ y : V, D.randomWalkKernel.meanHittingTime x y := by
  obtain ⟨φ, hφ⟩ := hD x u
  refine Fintype.sum_equiv φ.toEquiv.symm _ _ fun y ↦ ?_
  have h := φ.meanHittingTime_randomWalkKernel_of_apply_eq hφ (φ.symm y)
  have happ : φ (φ.symm y) = y := φ.apply_symm_apply y
  rwa [happ] at h

/-- In a vertex-transitive finite digraph, the maximum mean hitting time over all targets is
independent of the starting vertex. -/
theorem IsVertexTransitive.iSup_meanHittingTime_randomWalkKernel_eq {D : Digraph V}
    (hD : D.IsVertexTransitive) (x u : V) :
    (⨆ y : V, D.randomWalkKernel.meanHittingTime u y) =
      ⨆ y : V, D.randomWalkKernel.meanHittingTime x y := by
  obtain ⟨φ, hφ⟩ := hD x u
  refine φ.toEquiv.symm.iSup_congr fun y ↦ ?_
  have h := φ.meanHittingTime_randomWalkKernel_of_apply_eq hφ (φ.symm y)
  have happ : φ (φ.symm y) = y := φ.apply_symm_apply y
  exact (happ ▸ h).symm

end IsomorphismInvariance

/-! ### First-step Poisson equation for digraph random walks -/

section Poisson

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- **First-step Poisson equation for `D.randomWalkKernel`.** For `x ≠ y`, the mean hitting time
from `x` to `y` equals `1` plus the one-step expectation of `meanHittingTime · y`. -/
theorem meanHittingTime_randomWalkKernel_eq_one_add_lintegral (D : Digraph V) {x y : V}
    (hxy : x ≠ y) :
    D.randomWalkKernel.meanHittingTime x y =
      1 + ∫⁻ z, D.randomWalkKernel.meanHittingTime z y ∂(D.randomWalkKernel x) := by
  simp only [Kernel.meanHittingTime_def]
  exact D.randomWalkKernel.meanSetHittingTime_eq_one_add_lintegral (measurableSet_singleton y)
    (Set.mem_singleton_iff.not.mpr hxy)

/-- Explicit out-degree sum form of the first-step Poisson equation when `x ≠ y` and
`0 < D.outDegree x`. -/
theorem meanHittingTime_randomWalkKernel_eq_one_add_inv_mul_sum (D : Digraph V) [DecidableRel D.Adj]
    {x y : V} (hxy : x ≠ y) (hx : 0 < D.outDegree x) :
    D.randomWalkKernel.meanHittingTime x y =
      1 + ((D.outDegree x : ℝ≥0∞))⁻¹ *
        ∑ z : V, if D.Adj x z then D.randomWalkKernel.meanHittingTime z y else 0 := by
  rw [D.meanHittingTime_randomWalkKernel_eq_one_add_lintegral hxy, lintegral_randomWalkKernel,
    ite_eq_right_iff.mpr fun h ↦ absurd h hx.ne']

/-- From a sink vertex `x` (`D.outDegree x = 0`), the random walk remains at `x` forever, so the
mean hitting time to any distinct vertex `y ≠ x` is `⊤`. -/
theorem meanHittingTime_randomWalkKernel_eq_top_of_outDegree_eq_zero {D : Digraph V} {x y : V}
    (hx : D.outDegree x = 0) (hxy : x ≠ y) :
    D.randomWalkKernel.meanHittingTime x y = ⊤ := by
  have heq : D.randomWalkKernel.meanHittingTime x y =
      1 + D.randomWalkKernel.meanHittingTime x y := by
    calc D.randomWalkKernel.meanHittingTime x y
        = 1 + ∫⁻ z, D.randomWalkKernel.meanHittingTime z y ∂(D.randomWalkKernel x) :=
          D.meanHittingTime_randomWalkKernel_eq_one_add_lintegral hxy
      _ = 1 + ∫⁻ z, D.randomWalkKernel.meanHittingTime z y ∂(Measure.dirac x) := by
          rw [randomWalkKernel_apply_of_outDegree_eq_zero hx]
      _ = 1 + D.randomWalkKernel.meanHittingTime x y := by
          rw [lintegral_dirac' x (D.randomWalkKernel.measurable_meanHittingTime_left y)]
  by_contra hne
  have hsub := congrArg (· - D.randomWalkKernel.meanHittingTime x y) heq.symm
  rw [ENNReal.add_sub_cancel_right hne, tsub_self] at hsub
  exact one_ne_zero hsub

end Poisson

/-! ### Non-degenerate finite witnesses -/

section Witnesses

/-- On the two-vertex directed cycle `directedCycleTwo`, the walk from `0` jumps deterministically
to `1`. -/
theorem randomWalkKernel_directedCycleTwo_zero :
    directedCycleTwo.randomWalkKernel 0 = Measure.dirac 1 := by
  have hadj : directedCycleTwo.Adj 0 1 := by decide
  have hdeg : directedCycleTwo.outDegree 0 = 1 := (isRegularOfDegree_directedCycleTwo 0).1
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.dirac_apply' 1 hs]
  by_cases h1 : (1 : Fin 2) ∈ s
  · have hsub : ({1} : Set (Fin 2)) ⊆ s := Set.singleton_subset_iff.mpr h1
    have hle : (1 : ℝ≥0∞) ≤ directedCycleTwo.randomWalkKernel 0 s := by
      calc (1 : ℝ≥0∞) = directedCycleTwo.randomWalkKernel 0 {1} := by
            rw [randomWalkKernel_apply_singleton_of_adj hadj, hdeg]; simp
        _ ≤ directedCycleTwo.randomWalkKernel 0 s := measure_mono hsub
    simp [h1, le_antisymm (prob_le_one) hle]
  · have hsub : s ⊆ ({0} : Set (Fin 2)) := fun z hz ↦ by
      fin_cases z
      · rfl
      · exact absurd hz h1
    have h0 : directedCycleTwo.randomWalkKernel 0 {0} = 0 :=
      randomWalkKernel_apply_singleton_of_not_adj (by omega) (by decide)
    simp [h1, measure_mono_null hsub h0]

/-- On the two-vertex directed cycle `directedCycleTwo`, the walk from `1` jumps deterministically
to `0`. -/
theorem randomWalkKernel_directedCycleTwo_one :
    directedCycleTwo.randomWalkKernel 1 = Measure.dirac 0 := by
  have hadj : directedCycleTwo.Adj 1 0 := by decide
  have hdeg : directedCycleTwo.outDegree 1 = 1 := (isRegularOfDegree_directedCycleTwo 1).1
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.dirac_apply' 0 hs]
  by_cases h0 : (0 : Fin 2) ∈ s
  · have hsub : ({0} : Set (Fin 2)) ⊆ s := Set.singleton_subset_iff.mpr h0
    have hle : (1 : ℝ≥0∞) ≤ directedCycleTwo.randomWalkKernel 1 s := by
      calc (1 : ℝ≥0∞) = directedCycleTwo.randomWalkKernel 1 {0} := by
            rw [randomWalkKernel_apply_singleton_of_adj hadj, hdeg]; simp
        _ ≤ directedCycleTwo.randomWalkKernel 1 s := measure_mono hsub
    simp [h0, le_antisymm prob_le_one hle]
  · have hsub : s ⊆ ({1} : Set (Fin 2)) := fun z hz ↦ by
      fin_cases z
      · exact absurd hz h0
      · rfl
    have h1 : directedCycleTwo.randomWalkKernel 1 {1} = 0 :=
      randomWalkKernel_apply_singleton_of_not_adj (by omega) (by decide)
    simp [h0, measure_mono_null hsub h1]

/-- On `directedCycleTwo`, the pairwise mean hitting time between `0` and `1` is `1` in both
directions, and the commute time is `2`. -/
theorem meanHittingTime_randomWalkKernel_directedCycleTwo :
    directedCycleTwo.randomWalkKernel.meanHittingTime 0 1 = 1 ∧
      directedCycleTwo.randomWalkKernel.meanHittingTime 1 0 = 1 ∧
      directedCycleTwo.randomWalkKernel.commuteTime 0 1 = 2 := by
  have h01 : directedCycleTwo.randomWalkKernel.meanHittingTime 0 1 = 1 := by
    rw [directedCycleTwo.meanHittingTime_randomWalkKernel_eq_one_add_lintegral (by decide),
      randomWalkKernel_directedCycleTwo_zero,
      lintegral_dirac' 1 (directedCycleTwo.randomWalkKernel.measurable_meanHittingTime_left 1),
      Kernel.meanHittingTime_self, add_zero]
  have h10 : directedCycleTwo.randomWalkKernel.meanHittingTime 1 0 = 1 := by
    rw [directedCycleTwo.meanHittingTime_randomWalkKernel_eq_one_add_lintegral (by decide),
      randomWalkKernel_directedCycleTwo_one,
      lintegral_dirac' 0 (directedCycleTwo.randomWalkKernel.measurable_meanHittingTime_left 0),
      Kernel.meanHittingTime_self, add_zero]
  refine ⟨h01, h10, ?_⟩
  rw [Kernel.commuteTime_def, h01, h10, one_add_one_eq_two]

/-- Non-degenerate `Fin 2` witnesses contrasting a positive-outdegree directed cycle (finite
mean hitting time `1`) and the empty sink digraph `⊥` (divergent mean hitting time `⊤`). -/
theorem exists_fin_two_randomWalkKernel_witnesses :
    (∃ D : Digraph (Fin 2), D.IsLoopless ∧ (∀ x : Fin 2, D.outDegree x = 1) ∧
      D.randomWalkKernel.meanHittingTime 0 1 = 1 ∧
      D.randomWalkKernel.commuteTime 0 1 = 2) ∧
    (∃ E : Digraph (Fin 2), (∀ x : Fin 2, E.outDegree x = 0) ∧
      E.randomWalkKernel 0 = Measure.dirac 0 ∧
      E.randomWalkKernel.meanHittingTime 0 1 = ⊤) := by
  refine ⟨⟨directedCycleTwo, fun v ↦ by fin_cases v <;> decide,
    fun x ↦ (isRegularOfDegree_directedCycleTwo x).1,
    meanHittingTime_randomWalkKernel_directedCycleTwo.1,
    meanHittingTime_randomWalkKernel_directedCycleTwo.2.2⟩, ?_⟩
  refine ⟨⊥, fun x ↦ outDegree_bot x, randomWalkKernel_apply_of_outDegree_eq_zero (outDegree_bot 0),
    meanHittingTime_randomWalkKernel_eq_top_of_outDegree_eq_zero (outDegree_bot 0) (by decide)⟩

/-- Non-degenerate `ZMod 4` witness on a `2`-regular loopless vertex-transitive circulant digraph
with uniform transition probability `2⁻¹` along arcs and invariant hitting-time sums. -/
theorem exists_zmod_four_circulant_randomWalkKernel_witness :
    ∃ D : Digraph (ZMod 4), D.IsLoopless ∧ D.IsVertexTransitive ∧
      (∀ x : ZMod 4, D.outDegree x = 2) ∧
      (∀ x y : ZMod 4, D.Adj x y → D.randomWalkKernel x {y} = (2 : ℝ≥0∞)⁻¹) ∧
      (∀ x u : ZMod 4,
        ∑ y : ZMod 4, D.randomWalkKernel.meanHittingTime u y =
          ∑ y : ZMod 4, D.randomWalkKernel.meanHittingTime x y) := by
  let D := twoArcCirculant 4 1 2
  have hdeg : ∀ x : ZMod 4, D.outDegree x = 2 :=
    outDegree_twoArcCirculant_of_lt (by omega) (by omega)
  refine ⟨D, isLoopless_twoArcCirculant (by omega) (by omega) (by omega),
    isVertexTransitive_twoArcCirculant 4 1 2, hdeg, ?_, ?_⟩
  · intro x y hxy
    rw [randomWalkKernel_apply_singleton_of_adj hxy, hdeg x]
    norm_num
  · intro x u
    exact (isVertexTransitive_twoArcCirculant 4 1 2).sum_meanHittingTime_randomWalkKernel_eq x u

end Witnesses

end Digraph
