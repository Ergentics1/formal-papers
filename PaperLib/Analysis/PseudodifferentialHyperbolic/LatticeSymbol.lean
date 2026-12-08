module

public import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
public import TauCeti.Analysis.Pseudodifferential.SchwartzMapping
public import TauCeti.Analysis.Pseudodifferential.Symbol.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Topology.Algebra.InfiniteSum.PiProd

/-!
# Lattice-Localized Symbols, Series of Uniform Symbols, and Schwartz Partitions

This module builds the shared lattice-partition infrastructure for extending TauCeti's
compact-spatial-support symbolic calculus (composition and formal `L²` adjoint) to global uniform
Hörmander symbols `a ∈ S^m_{\mathrm{unif}}(ℝⁿ; 𝓛(V, W))`:

1. **Summable lattice weights** (`TauCeti.latticeWeight`) and decay conversion bounds from
   `(1 + ‖x - latticePoint k‖)^{-2n}` to `latticeWeight (j - k)` (uniformly in `x`) and to
   `(1 + R)^{2n} * latticeWeight k` (on `‖x‖ ≤ R`).
2. **Smoothness of compact-support parametric integrals**
   (`TauCeti.contDiff_integral_of_compact_support` and
   `PaperLib.PseudodifferentialHyperbolic.hasFDerivAt_integral_of_compact_support`).
3. **Spatially localized symbols** (`TauCeti.Symbol.cutoffSymbol`) multiplying a symbol by a
   translated smooth compactly supported cutoff `y ↦ φ (y - c)`, together with their spatial and
   frequency derivative rules, quantization formula, and uniform-in-`c` Fourier decay of the
   translated position slices `z ↦ φ z • a(z + c, ξ)`.
4. **Locally finite lattice sums of symbols** (`TauCeti.Symbol.symbolTsum`): summing a family of
   symbols `k ↦ s k` with uniform `(1 + ‖x - latticePoint k‖)^{-2n}` spatial decay yields a uniform
   symbol whose mixed derivatives are computed termwise.
5. **Schwartz convergence of the lattice partition of unity**
   (`TauCeti.hasSum_latticeBumpSchwartzSmul`): `∑_{k ∈ ℤⁿ} χ(· - k) • w = w` in `𝓢(ℝⁿ, V)`.
-/

public section

noncomputable section

open MeasureTheory Real FourierTransform Finset Metric
open scoped ContDiff RealInnerProductSpace SchwartzMap Topology

namespace TauCeti

/-! ### Summable lattice weights and spatial-decay conversion -/

section LatticeWeight

/-- Every lattice weight is positive. -/
theorem latticeWeight_pos {n : ℕ} (d : Fin n → ℤ) : 0 < latticeWeight d := by
  rw [latticeWeight_def]
  exact prod_pos fun _ _ ↦ by positivity

/-- The constant `(1 + √n)^{2n} ∑_{d ∈ ℤⁿ} latticeWeight d` bounding
`∑_{k ∈ ℤⁿ} (1 + ‖x - k‖)^{-2n}` uniformly in `x : ℝⁿ`. -/
def latticeSumConst (n : ℕ) : ℝ :=
  (1 + √n) ^ (2 * n) * ∑' d : Fin n → ℤ, latticeWeight d

/-- Definitional unfolding of `TauCeti.latticeSumConst`. -/
theorem latticeSumConst_def (n : ℕ) :
    latticeSumConst n = (1 + √n) ^ (2 * n) * ∑' d : Fin n → ℤ, latticeWeight d := by
  rfl

/-- `latticeSumConst n` is nonnegative. -/
theorem latticeSumConst_nonneg (n : ℕ) : 0 ≤ latticeSumConst n :=
  mul_nonneg (by positivity) (tsum_nonneg latticeWeight_nonneg)

/-- General bound converting `(1 + ‖y‖)^{-2n}` into `latticeWeight d` whenever
`1 + ‖latticePoint d‖ ≤ A * (1 + ‖y‖)`. -/
private lemma inv_one_add_norm_pow_le_of_mul_le {n : ℕ} {d : Fin n → ℤ} {y : CoordinateSpace n}
    {A : ℝ} (hA : 0 < A) (hd : 1 + ‖latticePoint d‖ ≤ A * (1 + ‖y‖)) :
    ((1 + ‖y‖) ^ (2 * n))⁻¹ ≤ A ^ (2 * n) * latticeWeight d := by
  have hcoord : ∀ i, 1 + |(d i : ℝ)| ≤ 1 + ‖latticePoint d‖ := fun i ↦ by
    have := PiLp.norm_apply_le (latticePoint d) i
    simpa using this
  have hprod : ∏ i, (1 + |(d i : ℝ)|) ^ 2 ≤ (1 + ‖latticePoint d‖) ^ (2 * n) := by
    rw [pow_mul, ← Fin.prod_const]
    exact prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ by gcongr; simpa using hcoord i
  have hw : latticeWeight d = (∏ i, (1 + |(d i : ℝ)|) ^ 2)⁻¹ := by
    rw [latticeWeight_def, ← prod_inv_distrib]
  have hpos : 0 < ∏ i, (1 + |(d i : ℝ)|) ^ 2 := prod_pos fun _ _ ↦ by positivity
  rw [hw]
  calc ((1 + ‖y‖) ^ (2 * n))⁻¹
      = A ^ (2 * n) * ((A * (1 + ‖y‖)) ^ (2 * n))⁻¹ := by
        rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    _ ≤ A ^ (2 * n) * ((1 + ‖latticePoint d‖) ^ (2 * n))⁻¹ := by gcongr
    _ ≤ A ^ (2 * n) * (∏ i, (1 + |(d i : ℝ)|) ^ 2)⁻¹ := by gcongr

/-- The integer floor lattice point `j i = ⌊x i⌋` lies within distance `√n` of `x`. -/
private lemma norm_sub_latticePoint_floor_le {n : ℕ} (x : CoordinateSpace n) :
    ‖x - latticePoint (fun i ↦ ⌊x i⌋)‖ ≤ √n := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin n, ‖(x - latticePoint (fun i ↦ ⌊x i⌋)) i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine sum_le_sum fun i _ ↦ ?_
        have h1 : 0 ≤ x i - ⌊x i⌋ := sub_nonneg.2 (Int.floor_le (x i))
        have h2 : x i - ⌊x i⌋ ≤ 1 := by linarith [Int.lt_floor_add_one (x i)]
        simp only [PiLp.sub_apply, latticePoint_apply, Real.norm_eq_abs, abs_of_nonneg h1]
        nlinarith
    _ = n := by simp

/-- Pointwise decay `(1 + ‖x - k‖)^{-2n}` is controlled by `(1 + √n)^{2n} latticeWeight (⌊x⌋ - k)`,
with constant independent of `x` and `k`. -/
theorem inv_one_add_norm_pow_le_latticeWeight_floor {n : ℕ} (x : CoordinateSpace n)
    (k : Fin n → ℤ) :
    ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ ≤
      (1 + √n) ^ (2 * n) * latticeWeight ((fun i ↦ ⌊x i⌋) - k) := by
  set j : Fin n → ℤ := fun i ↦ ⌊x i⌋
  refine inv_one_add_norm_pow_le_of_mul_le (by positivity) ?_
  have htri : ‖latticePoint (j - k)‖ ≤ ‖x - latticePoint k‖ + √n := by
    have heq : latticePoint (j - k) = (x - latticePoint k) - (x - latticePoint j) := by
      rw [latticePoint_sub]; abel
    have h1 := norm_sub_le (x - latticePoint k) (x - latticePoint j)
    have h2 := norm_sub_latticePoint_floor_le x
    rw [heq]
    linarith
  nlinarith [norm_nonneg (x - latticePoint k), Real.sqrt_nonneg n]

/-- On the ball `‖x‖ ≤ R`, `(1 + ‖x - k‖)^{-2n}` is dominated by `(1 + R)^{2n} latticeWeight k`. -/
theorem inv_one_add_norm_pow_le_of_norm_le {n : ℕ} {x : CoordinateSpace n} {R : ℝ}
    (hR : 0 ≤ R) (hx : ‖x‖ ≤ R) (k : Fin n → ℤ) :
    ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ ≤ (1 + R) ^ (2 * n) * latticeWeight k := by
  refine inv_one_add_norm_pow_le_of_mul_le (by positivity) ?_
  have htri : ‖latticePoint k‖ ≤ ‖x - latticePoint k‖ + R := by
    have h1 := norm_sub_le x (x - latticePoint k)
    rw [sub_sub_cancel] at h1
    linarith
  nlinarith [norm_nonneg (x - latticePoint k)]

/-- For every `x : ℝⁿ`, the inverse powers `(1 + ‖x - k‖)^{-2n}` are summable over `k ∈ ℤⁿ`. -/
theorem summable_inv_one_add_norm_pow {n : ℕ} (x : CoordinateSpace n) :
    Summable fun k : Fin n → ℤ ↦ ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
  set j : Fin n → ℤ := fun i ↦ ⌊x i⌋
  have hsum : Summable fun k : Fin n → ℤ ↦ (1 + √n) ^ (2 * n) * latticeWeight (j - k) := by
    refine (summable_latticeWeight.comp_injective ?_).mul_left _
    intro k₁ k₂ h
    exact sub_right_inj.1 h
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity)
    (inv_one_add_norm_pow_le_latticeWeight_floor x) hsum

/-- Uniform-in-`x` bound `∑_{k ∈ ℤⁿ} (1 + ‖x - k‖)^{-2n} ≤ latticeSumConst n`. -/
theorem tsum_inv_one_add_norm_pow_le {n : ℕ} (x : CoordinateSpace n) :
    (∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹) ≤ latticeSumConst n := by
  set j : Fin n → ℤ := fun i ↦ ⌊x i⌋
  let e : (Fin n → ℤ) ≃ (Fin n → ℤ) := Equiv.subLeft j
  have hsum : Summable fun k : Fin n → ℤ ↦ (1 + √n) ^ (2 * n) * latticeWeight (e k) :=
    (e.summable_iff.2 summable_latticeWeight).mul_left _
  calc (∑' k : Fin n → ℤ, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹)
      ≤ ∑' k : Fin n → ℤ, (1 + √n) ^ (2 * n) * latticeWeight (e k) :=
        (summable_inv_one_add_norm_pow x).tsum_le_tsum
          (inv_one_add_norm_pow_le_latticeWeight_floor x) hsum
    _ = (1 + √n) ^ (2 * n) * ∑' k : Fin n → ℤ, latticeWeight (e k) := tsum_mul_left
    _ = latticeSumConst n := by rw [e.tsum_eq, latticeSumConst_def]

end LatticeWeight

end TauCeti

/-! ### Smoothness of compact-support parametric integrals -/

namespace PaperLib.PseudodifferentialHyperbolic

/-- Differentiation under the integral sign for a `C¹` integrand vanishing outside a fixed compact
set in the integration variable. -/
theorem hasFDerivAt_integral_of_compact_support
    {E P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P] [BorelSpace P]
    [IsLocallyFiniteMeasure (volume : Measure P)]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {F : E × P → G}
    (hF : ContDiff ℝ 1 F) (hKF : ∀ x, ∀ y ∉ K, F (x, y) = 0) (x₀ : E) :
    HasFDerivAt (fun x ↦ ∫ y, F (x, y)) (∫ y, fderiv ℝ (fun x ↦ F (x, y)) x₀) x₀ := by
  have h := hasFDerivAt_integral_of_contDiffOn (μ := volume) (x₀ := x₀)
    (f := fun x y ↦ F (x, y)) Filter.univ_mem hK hK.measure_lt_top.ne subset_rfl hF.contDiffOn
  have hI (x : E) : ∫ y in K, F (x, y) = ∫ y, F (x, y) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ hKF x y hy
  have hI' : ∫ y in K, fderiv ℝ (fun x ↦ F (x, y)) x₀ = ∫ y, fderiv ℝ (fun x ↦ F (x, y)) x₀ := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hz : (fun x ↦ F (x, y)) = 0 := funext fun x ↦ hKF x y hy
    rw [hz, fderiv_zero, Pi.zero_apply]
  simpa only [hI, hI'] using h

end PaperLib.PseudodifferentialHyperbolic

namespace TauCeti

section ParametricSmooth

/-- Inductive finite-order smoothness of compact-support parametric integrals. -/
private lemma contDiff_integral_of_compact_support_nat
    {E : Type} {P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P] [BorelSpace P]
    [IsLocallyFiniteMeasure (volume : Measure P)]
    (m : ℕ) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {F : E × P → G}
    (hF : ContDiff ℝ ∞ F) (hKF : ∀ x, ∀ y ∉ K, F (x, y) = 0) :
    ContDiff ℝ m (fun x ↦ ∫ y, F (x, y)) := by
  induction m generalizing G with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuousOn_univ.1 <|
      continuousOn_integral_of_compact_support hK hF.continuous.continuousOn
        fun x y _ hy ↦ hKF x y hy
  | succ m ih =>
    have hderiv (x₀ : E) :=
      PaperLib.PseudodifferentialHyperbolic.hasFDerivAt_integral_of_compact_support hK
        (hF.of_le (by simp)) hKF x₀
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun x₀ ↦ (hderiv x₀).differentiableAt, fun h ↦ absurd h (by simp), ?_⟩
    have hfeq : fderiv ℝ (fun x ↦ ∫ y, F (x, y)) =
        fun x ↦ ∫ y, fderiv ℝ (fun x' ↦ F (x', y)) x :=
      funext fun x ↦ (hderiv x).fderiv
    rw [hfeq]
    have hF' : ContDiff ℝ ∞ (fun p : E × P ↦ fderiv ℝ (fun x' ↦ F (x', p.2)) p.1) := by
      have hcomp : ContDiff ℝ ∞ (fun q : (E × P) × E ↦ F (q.2, q.1.2)) :=
        hF.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact ContDiff.fderiv (f := fun (q : E × P) (x' : E) ↦ F (x', q.2))
        hcomp contDiff_fst (by simp)
    refine ih hF' fun x y hy ↦ ?_
    have hz : (fun x' ↦ F (x', y)) = 0 := funext fun x' ↦ hKF x' y hy
    rw [hz, fderiv_zero, Pi.zero_apply]

/-- **Smoothness of compact-support parametric integrals.** If `F : E × P → G` is smooth and
vanishes whenever `y ∉ K` for a fixed compact set `K ⊆ P`, then `x ↦ ∫ y, F (x, y)` is smooth. -/
theorem contDiff_integral_of_compact_support
    {E : Type} {P G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasureSpace P] [BorelSpace P]
    [IsLocallyFiniteMeasure (volume : Measure P)]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : Set P} (hK : IsCompact K) {F : E × P → G}
    (hF : ContDiff ℝ ∞ F) (hKF : ∀ x, ∀ y ∉ K, F (x, y) = 0) :
    ContDiff ℝ ∞ (fun x ↦ ∫ y, F (x, y)) :=
  contDiff_infty.2 fun m ↦ contDiff_integral_of_compact_support_nat m hK hF hKF

end ParametricSmooth

/-- **Decay of the Fourier transform from `L¹` derivative bounds.** If `f : ℝⁿ → G` is `C^N` and
its derivatives of orders `0 ≤ p ≤ N` are integrable with `∫ ‖D^p f‖ ≤ B`, then
`(1 + ‖w‖)^N * ‖𝓕 f w‖ ≤ 2^N * B` for all `w : ℝⁿ`. -/
theorem one_add_norm_pow_mul_norm_fourier_le_of_integral_iteratedFDeriv
    {n N : ℕ} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {f : CoordinateSpace n → G} (hf : ContDiff ℝ N f)
    (hint : ∀ p ≤ N, Integrable (iteratedFDeriv ℝ p f))
    {B : ℝ} (hB : ∀ p ≤ N, ∫ v, ‖iteratedFDeriv ℝ p f v‖ ≤ B)
    (w : CoordinateSpace n) :
    (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ 2 ^ N * B := by
  have h0 : ‖𝓕 f w‖ ≤ B :=
    (Real.norm_fourier_le_integral_norm f w).trans (by simpa using hB 0 (Nat.zero_le _))
  rcases le_total ‖w‖ 1 with hw | hw
  · have h2 : (1 + ‖w‖) ^ N ≤ 2 ^ N := by gcongr; linarith
    exact mul_le_mul h2 h0 (norm_nonneg _) (by positivity)
  · have hN := (pow_mul_norm_fourier_le_integral_norm_iteratedFDeriv
      (fun p hp ↦ hf.differentiable_iteratedFDeriv (by exact_mod_cast hp)) hint w).trans
      (hB N le_rfl)
    calc (1 + ‖w‖) ^ N * ‖𝓕 f w‖ ≤ (2 * ‖w‖) ^ N * ‖𝓕 f w‖ := by
          gcongr
          linarith
      _ = 2 ^ N * (‖w‖ ^ N * ‖𝓕 f w‖) := by ring
      _ ≤ 2 ^ N * ((2 * π * ‖w‖) ^ N * ‖𝓕 f w‖) := by
          gcongr
          nlinarith [two_le_pi]
      _ ≤ 2 ^ N * B := by gcongr

/-! ### Fréchet derivative bound on `ℝⁿ × ℝⁿ` by mixed derivatives -/

section ProductFDeriv

variable {n : ℕ} {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- A continuous multilinear map on `ℝⁿ × ℝⁿ` has norm at most the sum of the norms of its values
on tuples of standard position/frequency basis directions `mixedDirection`. -/
private lemma norm_multilinear_prod_le_sum_mixedDirection {d : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin d ↦ CoordinateSpace n × CoordinateSpace n) A) :
    ‖M‖ ≤ ∑ r : Fin d → Fin n ⊕ Fin n, ‖M fun i ↦ mixedDirection (r i)‖ := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun v ↦ ?_
  let coord : Fin n ⊕ Fin n → CoordinateSpace n × CoordinateSpace n → ℝ :=
    Sum.elim (fun j p ↦ p.1 j) (fun j p ↦ p.2 j)
  have hv : v = fun i ↦ ∑ s : Fin n ⊕ Fin n, coord s (v i) • mixedDirection s := by
    funext i
    rw [Fintype.sum_sum_type]
    have h1 : ∑ j : Fin n, (v i).1 j • EuclideanSpace.single j (1 : ℝ) = (v i).1 := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v i).1
    have h2 : ∑ j : Fin n, (v i).2 j • EuclideanSpace.single j (1 : ℝ) = (v i).2 := by
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr (v i).2
    have hsum1 : ∑ j : Fin n, coord (Sum.inl j) (v i) • mixedDirection (Sum.inl j) =
        ((v i).1, (0 : CoordinateSpace n)) := by
      apply Prod.ext
      · simp [coord, mixedDirection_inl, Prod.fst_sum, h1]
      · simp [coord, mixedDirection_inl, Prod.snd_sum]
    have hsum2 : ∑ j : Fin n, coord (Sum.inr j) (v i) • mixedDirection (Sum.inr j) =
        ((0 : CoordinateSpace n), (v i).2) := by
      apply Prod.ext
      · simp [coord, mixedDirection_inr, Prod.fst_sum]
      · simp [coord, mixedDirection_inr, Prod.snd_sum, h2]
    rw [hsum1, hsum2, Prod.mk_add_mk, add_zero, zero_add]
  rw [hv, M.map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
  rw [M.map_smul_univ, norm_smul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [norm_prod]
  gcongr with i
  cases hr : r i with
  | inl j =>
    calc ‖coord (Sum.inl j) (v i)‖ = ‖(v i).1 j‖ := rfl
      _ ≤ ‖(v i).1‖ := PiLp.norm_apply_le (v i).1 j
      _ ≤ ‖v i‖ := norm_fst_le (v i)
      _ = ‖∑ s : Fin n ⊕ Fin n, coord s (v i) • mixedDirection s‖ := by rw [← congrFun hv i]
  | inr j =>
    calc ‖coord (Sum.inr j) (v i)‖ = ‖(v i).2 j‖ := rfl
      _ ≤ ‖(v i).2‖ := PiLp.norm_apply_le (v i).2 j
      _ ≤ ‖v i‖ := norm_snd_le (v i)
      _ = ‖∑ s : Fin n ⊕ Fin n, coord s (v i) • mixedDirection s‖ := by rw [← congrFun hv i]

/-- The `d`-th Fréchet derivative of a smooth function `a : ℝⁿ × ℝⁿ → A` is bounded in norm by the
sum of the norms of its mixed derivatives along all length-`d` words of position/frequency
directions. -/
theorem norm_iteratedFDeriv_prod_le_sum_mixedDeriv {a : CoordinateSpace n × CoordinateSpace n → A}
    (ha : ContDiff ℝ ∞ a) (d : ℕ) (p : CoordinateSpace n × CoordinateSpace n) :
    ‖iteratedFDeriv ℝ d a p‖ ≤
      ∑ r : Fin d → Fin n ⊕ Fin n,
        ‖mixedDeriv ((List.ofFn r).filterMap Sum.getLeft?)
          ((List.ofFn r).filterMap Sum.getRight?) a p.1 p.2‖ := by
  refine (norm_multilinear_prod_le_sum_mixedDirection (iteratedFDeriv ℝ d a p)).trans_eq ?_
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : iteratedFDeriv ℝ d a p (fun i ↦ mixedDirection (r i)) =
      iteratedFDerivAlong ℝ ((List.ofFn r).map mixedDirection) a p := by
    rw [← List.ofFn_comp']
    exact (iteratedFDerivAlong_ofFn_eq_iteratedFDeriv (ha.of_le (by simp))
      (fun i ↦ mixedDirection (r i)) p).symm
  rw [h1, iteratedFDerivAlong_map_mixedDirection (List.ofFn r)
    (by simpa using ha.of_le (by simp)) p]

end ProductFDeriv

/-! ### Spatially localized cutoff symbols and translated slice decay -/

section CutoffSymbol

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- Coordinate derivatives preserve compact support. -/
theorem hasCompactSupport_coordinateDeriv {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {f : CoordinateSpace n → A} (hf : HasCompactSupport f) (α : List (Fin n)) :
    HasCompactSupport (coordinateDeriv α f) := by
  induction α with
  | nil => simpa using hf
  | cons j js ih =>
    refine HasCompactSupport.of_support_subset_isCompact ih fun x hx ↦ ?_
    have hfd : fderiv ℝ (coordinateDeriv js f) x ≠ 0 := fun h ↦ by
      apply hx
      simp [coordinateDeriv_cons, h]
    exact support_fderiv_subset ℝ hfd

/-- Coordinate derivatives of `y ↦ φ (y - c)` are translates of coordinate derivatives of `φ`. -/
theorem coordinateDeriv_comp_sub_const {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : CoordinateSpace n → A) (c : CoordinateSpace n) (α : List (Fin n))
    (x : CoordinateSpace n) :
    coordinateDeriv α (fun y ↦ φ (y - c)) x = coordinateDeriv α φ (x - c) := by
  induction α generalizing x with
  | nil => simp [coordinateDeriv_nil]
  | cons j js ih =>
    have hfn : coordinateDeriv js (fun y ↦ φ (y - c)) = fun y ↦ coordinateDeriv js φ (y - c) :=
      funext ih
    rw [coordinateDeriv_cons, hfn, fderiv_comp_sub, coordinateDeriv_cons]

/-- Coordinate derivatives of `z ↦ φ (z + c)` are translates of coordinate derivatives of `φ`. -/
private lemma coordinateDeriv_comp_add_const {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (φ : CoordinateSpace n → A) (c : CoordinateSpace n) (α : List (Fin n))
    (x : CoordinateSpace n) :
    coordinateDeriv α (fun y ↦ φ (y + c)) x = coordinateDeriv α φ (x + c) := by
  simpa only [sub_neg_eq_add] using coordinateDeriv_comp_sub_const φ (-c) α x

namespace Symbol

/-- Multiply a symbol `a` by the translated smooth compactly supported scalar cutoff
`y ↦ φ (y - c)`. -/
def cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) : Symbol n V W m where
  coefficient := fun p ↦ φ (p.1 - c) • a.coefficient p
  contDiff_coefficient := (hφ.comp (contDiff_fst.sub contDiff_const)).smul a.contDiff_coefficient
  exists_bound K hK α β := by
    have hφc : ContDiff ℝ ∞ fun y ↦ φ (y - c) := hφ.comp (contDiff_id.sub contDiff_const)
    have hφcs : HasCompactSupport fun y ↦ φ (y - c) :=
      hφs.comp_homeomorph (Homeomorph.subRight c)
    obtain ⟨B, hB0, hB⟩ := hφcs.exists_bound_iteratedFDeriv_of_contDiff
      (hφc.of_le (by exact_mod_cast le_top : (α.length : WithTop ℕ∞) ≤ ∞))
    choose D hD0 hD using fun w : List (Fin n) ↦ a.exists_bound K hK w β
    let C : ℝ := ∑ i ∈ Finset.range (α.length + 1), (α.length.choose i : ℝ) * B *
      ∑ w : Fin (α.length - i) → Fin n, D (List.ofFn w)
    refine ⟨C, Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0)
      (Finset.sum_nonneg fun w _ ↦ hD0 _), fun x hx ξ ↦ ?_⟩
    have hinner : (fun y ↦ coordinateDeriv β (fun η ↦ φ (y - c) • a.coefficient (y, η)) ξ) =
        fun y ↦ φ (y - c) • coordinateDeriv β (fun η ↦ a.coefficient (y, η)) ξ := by
      funext y
      exact congrFun (coordinateDeriv_const_smul β (fun η ↦ a.coefficient (y, η)) (φ (y - c))) ξ
    rw [mixedDeriv_def, hinner]
    have hg : ContDiff ℝ α.length fun y ↦ coordinateDeriv β (fun η ↦ a.coefficient (y, η)) ξ :=
      (contDiff_coordinateDeriv_slice a.contDiff_coefficient β ξ).of_le (by exact_mod_cast le_top)
    refine (norm_coordinateDeriv_smul_le α (hφc.of_le (by exact_mod_cast le_top)) hg x).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i ≤ α.length := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hsum : ∑ w : Fin (α.length - i) → Fin n,
          ‖coordinateDeriv (List.ofFn w)
            (fun y ↦ coordinateDeriv β (fun η ↦ a.coefficient (y, η)) ξ) x‖ ≤
        (∑ w : Fin (α.length - i) → Fin n, D (List.ofFn w)) *
          (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      simpa [mixedDeriv_def] using hD (List.ofFn w) x hx ξ
    have hBi : ‖iteratedFDeriv ℝ i (fun y ↦ φ (y - c)) x‖ ≤ B := hB i hi' x
    have hDsum : 0 ≤ ∑ w : Fin (α.length - i) → Fin n, D (List.ofFn w) :=
      Finset.sum_nonneg fun w _ ↦ hD0 _
    calc (α.length.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y ↦ φ (y - c)) x‖ *
          ∑ w : Fin (α.length - i) → Fin n,
            ‖coordinateDeriv (List.ofFn w)
              (fun y ↦ coordinateDeriv β (fun η ↦ a.coefficient (y, η)) ξ) x‖
        ≤ (α.length.choose i : ℝ) * B *
            ((∑ w : Fin (α.length - i) → Fin n, D (List.ofFn w)) *
              (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) := by
          gcongr
      _ = (α.length.choose i : ℝ) * B * (∑ w : Fin (α.length - i) → Fin n, D (List.ofFn w)) *
            (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring

/-- Coefficient formula for `TauCeti.Symbol.cutoffSymbol`. -/
@[simp]
theorem coefficient_cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m)
    (p : CoordinateSpace n × CoordinateSpace n) :
    (cutoffSymbol φ hφ hφs c a).coefficient p = φ (p.1 - c) • a.coefficient p := by
  rfl

/-- Every `cutoffSymbol` has compact spatial support. -/
theorem hasCompactSpatialSupport_cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m) :
    (cutoffSymbol φ hφ hφs c a).HasCompactSpatialSupport := by
  refine hasCompactSpatialSupport_iff.2 ⟨tsupport (fun y ↦ φ (y - c)),
    hφs.comp_homeomorph (Homeomorph.subRight c), fun x hx ξ ↦ ?_⟩
  rw [coefficient_cutoffSymbol, image_eq_zero_of_notMem_tsupport hx, zero_smul]

/-- Spatial derivative Leibniz rule for `cutoffSymbol`. -/
theorem spatialDeriv_cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m) (j : Fin n) :
    spatialDeriv j (cutoffSymbol φ hφ hφs c a) =
      cutoffSymbol (coordinateDeriv [j] φ) (hφ.coordinateDeriv [j])
        (hasCompactSupport_coordinateDeriv hφs [j]) c a +
        cutoffSymbol φ hφ hφs c (spatialDeriv j a) := by
  ext1
  funext ⟨x, ξ⟩
  rw [coefficient_spatialDeriv, coefficient_add, Pi.add_apply, coefficient_cutoffSymbol,
    coefficient_cutoffSymbol, coefficient_spatialDeriv]
  have h1 : HasFDerivAt (fun y ↦ φ (y - c)) (fderiv ℝ (fun y ↦ φ (y - c)) x) x :=
    ((hφ.comp (contDiff_id.sub contDiff_const)).differentiable (by simp) x).hasFDerivAt
  have h2 : HasFDerivAt (fun y ↦ a.coefficient (y, ξ))
      (fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x) x :=
    ((a.contDiff_coefficient.comp (contDiff_prodMk_left ξ)).differentiable (by simp) x).hasFDerivAt
  change coordinateDeriv [j] (fun y ↦ φ (y - c) • a.coefficient (y, ξ)) x = _
  rw [coordinateDeriv_cons, coordinateDeriv_nil, (h1.fun_smul h2).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, smul_apply]
  have hd1 : fderiv ℝ (fun y ↦ φ (y - c)) x (EuclideanSpace.single j 1) =
      coordinateDeriv [j] φ (x - c) := by
    rw [← coordinateDeriv_nil (f := fun y ↦ φ (y - c)), ← coordinateDeriv_cons,
      coordinateDeriv_comp_sub_const φ c [j] x]
  have hd2 : fderiv ℝ (fun y ↦ a.coefficient (y, ξ)) x (EuclideanSpace.single j 1) =
      coordinateDeriv [j] (fun y ↦ a.coefficient (y, ξ)) x := by
    rw [coordinateDeriv_cons, coordinateDeriv_nil]
  rw [hd1, hd2, add_comm]

/-- Frequency derivatives pass inside `cutoffSymbol`. -/
theorem frequencyDeriv_cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m) (j : Fin n) :
    frequencyDeriv j (cutoffSymbol φ hφ hφs c a) =
      cutoffSymbol φ hφ hφs c (frequencyDeriv j a) := by
  ext1
  funext ⟨x, ξ⟩
  rw [coefficient_frequencyDeriv, coefficient_cutoffSymbol, coefficient_frequencyDeriv]
  exact congrFun (coordinateDeriv_const_smul [j] (fun η ↦ a.coefficient (x, η)) (φ (x - c))) ξ

/-- Quantization of `cutoffSymbol` multiplies the output pointwise by `φ (x - c)`. -/
theorem quantizeSchwartzValue_cutoffSymbol (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m)
    (u : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    quantizeSchwartzValue (cutoffSymbol φ hφ hφs c a).coefficient u x =
      φ (x - c) • quantizeSchwartzValue a.coefficient u x := by
  rw [quantizeSchwartzValue_def, quantizeSchwartzValue_def, ← integral_smul]
  refine integral_congr_ae (.of_forall fun ζ ↦ ?_)
  simp only [coefficient_cutoffSymbol, FunLike.coe_smul, Pi.smul_apply,
    Circle.smul_def, smul_comm (φ (x - c))]

/-- Translation identity for the Fourier transform of a `cutoffSymbol` position slice. -/
theorem fourier_cutoffSymbol_slice (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφs : HasCompactSupport φ) (c : CoordinateSpace n) (a : Symbol n V W m)
    (ξ η : CoordinateSpace n) :
    𝓕 (fun y ↦ (cutoffSymbol φ hφ hφs c a).coefficient (y, ξ)) η =
      (𝐞 (-⟪c, η⟫) : ℂ) • 𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ)) η := by
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_smul]
  rw [← integral_add_right_eq_self
    (fun y ↦ 𝐞 (-⟪y, η⟫) • (cutoffSymbol φ hφ hφs c a).coefficient (y, ξ)) c]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [coefficient_cutoffSymbol, add_sub_cancel_right, inner_add_left, neg_add,
    AddChar.map_add_eq_mul, Circle.smul_def, Circle.coe_mul, smul_smul, mul_comm]

/-- Uniform-in-`c` rapid Fourier decay of the translated slices `z ↦ φ z • a(z + c, ξ)` for any
uniform symbol `a` and smooth compactly supported cutoff `φ`. -/
theorem exists_one_add_norm_pow_mul_norm_fourier_translated_le
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    {a : Symbol n V W m} (ha : a.IsUniform) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (c η ξ : CoordinateSpace n),
      (1 + ‖η‖) ^ N * ‖𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ)) η‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
  obtain ⟨R, hR⟩ := hφs.isBounded.subset_closedBall 0
  set S : Set (CoordinateSpace n) := closedBall 0 R
  have hS' : volume S ≠ ⊤ := (isCompact_closedBall 0 R).measure_lt_top.ne
  obtain ⟨B, hB0, hB⟩ := hφs.exists_bound_iteratedFDeriv_of_contDiff
    (hφ.of_le (by exact_mod_cast le_top : (N : WithTop ℕ∞) ≤ ∞))
  choose D hD0 hD using fun w : List (Fin n) ↦ isUniform_iff.1 ha w []
  let M : ℕ → ℝ := fun p ↦ ∑ r : Fin p → Fin n,
    ∑ i ∈ Finset.range (p + 1), (p.choose i : ℝ) * B *
      ∑ w : Fin (p - i) → Fin n, D (List.ofFn w)
  let C₀ : ℝ := ∑ p ∈ Finset.range (N + 1), M p
  have hM0 (p : ℕ) : 0 ≤ M p :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (Finset.sum_nonneg fun _ _ ↦ hD0 _)
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun p _ ↦ hM0 p
  refine ⟨2 ^ N * (C₀ * volume.real S), by positivity, fun c η ξ ↦ ?_⟩
  set g : CoordinateSpace n → V →L[ℂ] W := fun z ↦ φ z • a.coefficient (z + c, ξ)
  have hg_cd : ContDiff ℝ N g :=
    (hφ.smul (a.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
      contDiff_const))).of_le (by exact_mod_cast le_top)
  have hgS : tsupport g ⊆ S :=
    (tsupport_smul_subset_left _ _).trans hR
  have hbound : ∀ p ≤ N, ∀ z, ‖iteratedFDeriv ℝ p g z‖ ≤ C₀ * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
    intro p hp z
    have hp_le : ‖iteratedFDeriv ℝ p g z‖ ≤ M p * (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
      refine (norm_iteratedFDeriv_le_sum_coordinateDeriv
        (hg_cd.of_le (by exact_mod_cast hp)) z).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hcd1 : ContDiff ℝ (List.ofFn r).length φ := hφ.of_le (by simp)
      have hcd2 : ContDiff ℝ (List.ofFn r).length (fun z ↦ a.coefficient (z + c, ξ)) :=
        (a.contDiff_coefficient.comp ((contDiff_id.add contDiff_const).prodMk
          contDiff_const)).of_le (by simp)
      refine (norm_coordinateDeriv_smul_le (List.ofFn r) hcd1 hcd2 z).trans ?_
      have hlen : (List.ofFn r).length = p := List.length_ofFn
      rw [Finset.sum_mul]
      have hstep : ∀ i ∈ Finset.range ((List.ofFn r).length + 1),
          ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
            ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖ ≤
          ((List.ofFn r).length.choose i : ℝ) * B *
            (∑ w : Fin ((List.ofFn r).length - i) → Fin n, D (List.ofFn w)) *
              (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
        intro i hi
        have hi' : i ≤ p := by
          have := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
          omega
        have hBi : ‖iteratedFDeriv ℝ i φ z‖ ≤ B := hB i (hi'.trans hp) z
        have hsumw : ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
              ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖ ≤
            (∑ w : Fin ((List.ofFn r).length - i) → Fin n, D (List.ofFn w)) *
              (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun w _ ↦ ?_
          rw [coordinateDeriv_comp_add_const (fun y ↦ a.coefficient (y, ξ)) c (List.ofFn w) z]
          simpa [mixedDeriv_def, coordinateDeriv_nil] using hD (List.ofFn w) (z + c) ξ
        have hDsum : 0 ≤ ∑ w : Fin ((List.ofFn r).length - i) → Fin n, D (List.ofFn w) :=
          Finset.sum_nonneg fun _ _ ↦ hD0 _
        calc ((List.ofFn r).length.choose i : ℝ) * ‖iteratedFDeriv ℝ i φ z‖ *
              ∑ w : Fin ((List.ofFn r).length - i) → Fin n,
                ‖coordinateDeriv (List.ofFn w) (fun z ↦ a.coefficient (z + c, ξ)) z‖
            ≤ ((List.ofFn r).length.choose i : ℝ) * B *
                ((∑ w : Fin ((List.ofFn r).length - i) → Fin n, D (List.ofFn w)) *
                  (1 + ‖ξ‖ ^ 2) ^ (m / 2)) := by
              gcongr
          _ = ((List.ofFn r).length.choose i : ℝ) * B *
                (∑ w : Fin ((List.ofFn r).length - i) → Fin n, D (List.ofFn w)) *
                (1 + ‖ξ‖ ^ 2) ^ (m / 2) := by ring
      have hsum_le := Finset.sum_le_sum hstep
      revert hsum_le
      rw [hlen]
      exact id
    refine hp_le.trans ?_
    gcongr
    exact Finset.single_le_sum (fun q _ ↦ hM0 q) (Finset.mem_range_succ_iff.2 hp)
  have hF := one_add_norm_pow_mul_norm_fourier_le_of_tsupport_subset hg_cd hS' hgS hbound η
  refine hF.trans_eq ?_
  ring

/-- The `j`-th coordinate derivative in `η` of the translated slice Fourier transform multiplies
the cutoff by `z ↦ z j` and scales by `-2πi`. -/
theorem coordinateDeriv_fourier_translated
    (φ : CoordinateSpace n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφs : HasCompactSupport φ)
    (c : CoordinateSpace n) (a : Symbol n V W m) (ξ η : CoordinateSpace n) (j : Fin n) :
    coordinateDeriv [j] (fun η' ↦ 𝓕 (fun z ↦ φ z • a.coefficient (z + c, ξ)) η') η =
      (-(2 * π * Complex.I)) •
        𝓕 (fun z ↦ (z j * φ z) • a.coefficient (z + c, ξ)) η := by
  set f : CoordinateSpace n → V →L[ℂ] W := fun z ↦ φ z • a.coefficient (z + c, ξ)
  have hf_cont : Continuous f :=
    hφ.continuous.smul (a.contDiff_coefficient.continuous.comp
      ((continuous_id.add continuous_const).prodMk continuous_const))
  have hf_supp : HasCompactSupport f := hφs.smul_right
  have hf_int : Integrable f := hf_cont.integrable_of_hasCompactSupport hf_supp
  have hvf_int : Integrable fun z ↦ ‖z‖ * ‖f z‖ :=
    (continuous_norm.mul hf_cont.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hf_supp fun z hz ↦ by
        refine subset_tsupport _ fun h0 ↦ hz ?_
        simp [h0])
  have hsmul_int : Integrable (VectorFourier.fourierSMulRight (innerSL ℝ) f) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ ?_
    · have h2 : Continuous fun z : CoordinateSpace n ↦
          ContinuousLinearMap.smulRight (innerSL ℝ z) (f z) :=
        (ContinuousLinearMap.smulRightL ℝ (CoordinateSpace n) (V →L[ℂ] W)).isBoundedBilinearMap
          |>.continuous.comp ((innerSL ℝ).continuous.prodMk hf_cont)
      have heq : VectorFourier.fourierSMulRight (innerSL ℝ) f =
          fun z ↦ -((2 * π * Complex.I : ℂ) •
            ContinuousLinearMap.smulRight (innerSL ℝ z) (f z)) := by
        funext z
        ext w v
        simp [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ]
      rw [heq]
      exact (h2.const_smul (2 * π * Complex.I : ℂ)).neg
    · refine HasCompactSupport.of_support_subset_isCompact hf_supp fun z hz ↦ ?_
      refine subset_tsupport _ fun h0 ↦ hz ?_
      ext w
      simp [VectorFourier.fourierSMulRight_apply, h0]
  rw [coordinateDeriv_cons, coordinateDeriv_nil, Real.fderiv_fourier hf_int hvf_int,
    Real.fourier_continuousLinearMap_apply hsmul_int, Real.fourier_eq, Real.fourier_eq,
    ← integral_smul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  simp only [VectorFourier.fourierSMulRight_apply, innerSL_apply_apply ℝ,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul, f, Circle.smul_def,
    ← Complex.coe_smul (E := V →L[ℂ] W), smul_smul]
  congr 1
  push_cast
  ring

end Symbol

end CutoffSymbol

/-! ### Uniform symbols from spatially decaying lattice sums -/

section SymbolTsum

variable {n : ℕ} {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

namespace Symbol

/-- Auxiliary localized `C^∞` and termwise `iteratedFDeriv` lemma for a lattice-decaying family
of symbols. -/
private lemma contDiffAt_and_iteratedFDeriv_tsum_of_lattice_decay
    (s : (Fin n → ℤ) → Symbol n V W m)
    (hs : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ,
      (1 + ‖x - latticePoint k‖) ^ (2 * n) * ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (p₀ : CoordinateSpace n × CoordinateSpace n) :
    ContDiffAt ℝ ∞ (fun p ↦ ∑' k, (s k).coefficient p) p₀ ∧
      ∀ d : ℕ, iteratedFDeriv ℝ d (fun p ↦ ∑' k, (s k).coefficient p) p₀ =
        ∑' k, iteratedFDeriv ℝ d (s k).coefficient p₀ := by
  let b : ContDiffBump p₀ := ⟨1, 2, one_pos, one_lt_two⟩
  let f : (Fin n → ℤ) → CoordinateSpace n × CoordinateSpace n → V →L[ℂ] W :=
    fun k p ↦ b p • (s k).coefficient p
  have hf_cd (k : Fin n → ℤ) : ContDiff ℝ ∞ (f k) := b.contDiff.smul (s k).contDiff_coefficient
  set R : ℝ := ‖p₀.1‖ + 2
  have hR0 : 0 ≤ R := by positivity
  set Rξ : ℝ := ‖p₀.2‖ + 2
  have hRξ0 : 0 ≤ Rξ := by positivity
  choose C hC0 hC using hs
  -- On `closedBall p₀ 2`, every mixed derivative of `s k` is bounded by `C' * latticeWeight k`.
  have hmix_ball (α β : List (Fin n)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ k, ∀ p ∈ closedBall p₀ 2,
        ‖mixedDeriv α β (s k).coefficient p.1 p.2‖ ≤ M * latticeWeight k := by
    set wmax : ℝ := (1 + Rξ ^ 2) ^ (max (m - β.length) 0 / 2)
    have hwmax0 : 0 ≤ wmax := by positivity
    refine ⟨C α β * wmax * (1 + R) ^ (2 * n),
      mul_nonneg (mul_nonneg (hC0 α β) hwmax0) (by positivity), fun k p hp ↦ ?_⟩
    have hdist : ‖p - p₀‖ ≤ 2 := by simpa [mem_closedBall, dist_eq_norm] using hp
    have hxR : ‖p.1‖ ≤ R := by
      have h1 : ‖p.1 - p₀.1‖ ≤ 2 := (norm_fst_le (p - p₀)).trans hdist
      calc ‖p.1‖ = ‖p₀.1 + (p.1 - p₀.1)‖ := by abel_nf
        _ ≤ ‖p₀.1‖ + ‖p.1 - p₀.1‖ := norm_add_le _ _
        _ ≤ R := by linarith
    have hξR : ‖p.2‖ ≤ Rξ := by
      have h2 : ‖p.2 - p₀.2‖ ≤ 2 := (norm_snd_le (p - p₀)).trans hdist
      calc ‖p.2‖ = ‖p₀.2 + (p.2 - p₀.2)‖ := by abel_nf
        _ ≤ ‖p₀.2‖ + ‖p.2 - p₀.2‖ := norm_add_le _ _
        _ ≤ Rξ := by linarith
    have hw : (1 + ‖p.2‖ ^ 2) ^ ((m - β.length) / 2) ≤ wmax := by
      calc (1 + ‖p.2‖ ^ 2) ^ ((m - β.length) / 2)
          ≤ (1 + ‖p.2‖ ^ 2) ^ (max (m - β.length) 0 / 2) :=
            rpow_weight_le_rpow_weight p.2 (le_max_left _ _)
        _ ≤ wmax := Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg p.2])
            (by positivity)
    have hbase := hC α β k p.1 p.2
    have hpos : 0 < (1 + ‖p.1 - latticePoint k‖) ^ (2 * n) := by positivity
    have hdiv : ‖mixedDeriv α β (s k).coefficient p.1 p.2‖ ≤
        C α β * (1 + ‖p.2‖ ^ 2) ^ ((m - β.length) / 2) *
          ((1 + ‖p.1 - latticePoint k‖) ^ (2 * n))⁻¹ := by
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      exact hbase
    have hlat := inv_one_add_norm_pow_le_of_norm_le hR0 hxR k
    calc ‖mixedDeriv α β (s k).coefficient p.1 p.2‖
        ≤ C α β * wmax * ((1 + R) ^ (2 * n) * latticeWeight k) := by
          refine hdiv.trans ?_
          have h1 : C α β * (1 + ‖p.2‖ ^ 2) ^ ((m - β.length) / 2) ≤ C α β * wmax :=
            mul_le_mul_of_nonneg_left hw (hC0 α β)
          exact mul_le_mul h1 hlat (by positivity) (mul_nonneg (hC0 α β) hwmax0)
      _ = C α β * wmax * (1 + R) ^ (2 * n) * latticeWeight k := by ring
  choose M hM0 hM using hmix_ball
  -- Hence every `iteratedFDeriv ℝ d (f k) p` is bounded globally by `V d * latticeWeight k`.
  have hbound : ∀ d : ℕ, ∃ V : ℝ, 0 ≤ V ∧ ∀ k p,
      ‖iteratedFDeriv ℝ d (f k) p‖ ≤ V * latticeWeight k := by
    intro d
    obtain ⟨B, hB0, hB⟩ := b.hasCompactSupport.exists_bound_iteratedFDeriv_of_contDiff
      (b.contDiff.of_le (by exact_mod_cast le_top : (d : WithTop ℕ∞) ≤ ∞))
    let V : ℝ := ∑ i ∈ Finset.range (d + 1), (d.choose i : ℝ) * B *
      ∑ r : Fin (d - i) → Fin n ⊕ Fin n,
        M ((List.ofFn r).filterMap Sum.getLeft?) ((List.ofFn r).filterMap Sum.getRight?)
    refine ⟨V, Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0)
      (Finset.sum_nonneg fun _ _ ↦ hM0 _ _), fun k p ↦ ?_⟩
    by_cases hp : p ∈ closedBall p₀ 2
    · refine (norm_iteratedFDeriv_smul_le (b.contDiff.of_le (by exact_mod_cast le_top))
        ((s k).contDiff_coefficient.of_le (by exact_mod_cast le_top)) p le_rfl).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi' : i ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hBi : ‖iteratedFDeriv ℝ i b p‖ ≤ B := hB i hi' p
      have hS : ‖iteratedFDeriv ℝ (d - i) (s k).coefficient p‖ ≤
          (∑ r : Fin (d - i) → Fin n ⊕ Fin n,
            M ((List.ofFn r).filterMap Sum.getLeft?) ((List.ofFn r).filterMap Sum.getRight?)) *
            latticeWeight k := by
        refine (norm_iteratedFDeriv_prod_le_sum_mixedDeriv
          (s k).contDiff_coefficient (d - i) p).trans ?_
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun r _ ↦ hM _ _ k p hp
      have hMsum : 0 ≤ ∑ r : Fin (d - i) → Fin n ⊕ Fin n,
          M ((List.ofFn r).filterMap Sum.getLeft?) ((List.ofFn r).filterMap Sum.getRight?) :=
        Finset.sum_nonneg fun _ _ ↦ hM0 _ _
      calc (d.choose i : ℝ) * ‖iteratedFDeriv ℝ i b p‖ *
            ‖iteratedFDeriv ℝ (d - i) (s k).coefficient p‖
          ≤ (d.choose i : ℝ) * B *
              ((∑ r : Fin (d - i) → Fin n ⊕ Fin n,
                M ((List.ofFn r).filterMap Sum.getLeft?)
                  ((List.ofFn r).filterMap Sum.getRight?)) * latticeWeight k) := by
            gcongr
        _ = (d.choose i : ℝ) * B *
              (∑ r : Fin (d - i) → Fin n ⊕ Fin n,
                M ((List.ofFn r).filterMap Sum.getLeft?)
                  ((List.ofFn r).filterMap Sum.getRight?)) * latticeWeight k := by ring
    · have hts : tsupport (f k) ⊆ closedBall p₀ 2 := by
        refine (tsupport_smul_subset_left _ _).trans ?_
        rw [b.tsupport_eq]
      have hz : iteratedFDeriv ℝ d (f k) p = 0 :=
        Function.notMem_support.1 fun hmem ↦ hp (hts (support_iteratedFDeriv_subset d hmem))
      rw [hz, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0)
        (Finset.sum_nonneg fun _ _ ↦ hM0 _ _)) (latticeWeight_nonneg k)
  choose V hV0 hV using hbound
  have hv_sum (d : ℕ) (_ : (d : ℕ∞) ≤ ⊤) : Summable fun k : Fin n → ℤ ↦ V d * latticeWeight k :=
    summable_latticeWeight.mul_left (V d)
  have hsum_cd : ContDiff ℝ ∞ fun p ↦ ∑' k, f k p :=
    contDiff_tsum hf_cd hv_sum (fun d k p _ ↦ hV d k p)
  have hsum_it (d : ℕ) :
      iteratedFDeriv ℝ d (fun p ↦ ∑' k, f k p) p₀ = ∑' k, iteratedFDeriv ℝ d (f k) p₀ :=
    iteratedFDeriv_tsum_apply hf_cd hv_sum (fun d k p _ ↦ hV d k p) (by simp) p₀
  have hev_k (k : Fin n → ℤ) : f k =ᶠ[nhds p₀] (s k).coefficient := by
    filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    simp only [f, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_smul]
  have hev : (fun p ↦ ∑' k, f k p) =ᶠ[nhds p₀] fun p ↦ ∑' k, (s k).coefficient p := by
    filter_upwards [Metric.ball_mem_nhds p₀ one_pos] with p hp
    refine tsum_congr fun k ↦ ?_
    simp only [f, b.one_of_mem_closedBall (Metric.ball_subset_closedBall hp), one_smul]
  refine ⟨hsum_cd.contDiffAt.congr_of_eventuallyEq hev.symm, fun d ↦ ?_⟩
  rw [← (hev.iteratedFDeriv ℝ d).eq_of_nhds, hsum_it d]
  exact tsum_congr fun k ↦ ((hev_k k).iteratedFDeriv ℝ d).eq_of_nhds

/-- Sum a family of symbols `s : (Fin n → ℤ) → Symbol n V W m` satisfying uniform
`(1 + ‖x - k‖)^{-2n}` decay for every mixed derivative into a single symbol of order `m`. -/
def symbolTsum (s : (Fin n → ℤ) → Symbol n V W m)
    (hs : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ,
      (1 + ‖x - latticePoint k‖) ^ (2 * n) * ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) : Symbol n V W m where
  coefficient := fun p ↦ ∑' k, (s k).coefficient p
  contDiff_coefficient := contDiff_iff_contDiffAt.2 fun p₀ ↦
    (contDiffAt_and_iteratedFDeriv_tsum_of_lattice_decay s hs p₀).1
  exists_bound _ _ α β := by
    obtain ⟨C, hC0, hC⟩ := hs α β
    refine ⟨C * latticeSumConst n, mul_nonneg hC0 (latticeSumConst_nonneg n), fun x _ ξ ↦ ?_⟩
    have hcd : ContDiff ℝ ∞ fun p ↦ ∑' k, (s k).coefficient p :=
      contDiff_iff_contDiffAt.2 fun p₀ ↦
        (contDiffAt_and_iteratedFDeriv_tsum_of_lattice_decay s hs p₀).1
    have hit := (contDiffAt_and_iteratedFDeriv_tsum_of_lattice_decay s hs (x, ξ)).2
      (α.length + β.length)
    set dirs : Fin (α.length + β.length) → CoordinateSpace n × CoordinateSpace n :=
      Fin.append (fun i ↦ (EuclideanSpace.single (α.get i) 1, 0))
        fun i ↦ (0, EuclideanSpace.single (β.get i) 1)
    let ev : ContinuousMultilinearMap ℝ
        (fun _ : Fin (α.length + β.length) ↦ CoordinateSpace n × CoordinateSpace n)
        (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] W) := ContinuousMultilinearMap.apply ℝ _ _ dirs
    have hnorm (k : Fin n → ℤ) :
        ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
          C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
            ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
      have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      exact hC k x ξ
    have hsum_norm : Summable fun k ↦ ‖mixedDeriv α β (s k).coefficient x ξ‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
        ((summable_inv_one_add_norm_pow x).mul_left _)
    -- First show `iteratedFDeriv` is summable at `(x, ξ)` so `ev.map_tsum` applies.
    have hsum_it :
        Summable fun k ↦ iteratedFDeriv ℝ (α.length + β.length) (s k).coefficient (x, ξ) := by
      refine Summable.of_norm ?_
      have hbound_it : ∀ k,
          ‖iteratedFDeriv ℝ (α.length + β.length) (s k).coefficient (x, ξ)‖ ≤
            (∑ r : Fin (α.length + β.length) → Fin n ⊕ Fin n,
              (hs ((List.ofFn r).filterMap Sum.getLeft?)
                ((List.ofFn r).filterMap Sum.getRight?)).choose *
                (1 + ‖ξ‖ ^ 2) ^ ((m - ((List.ofFn r).filterMap Sum.getRight?).length) / 2)) *
              ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
        intro k
        refine (norm_iteratedFDeriv_prod_le_sum_mixedDeriv
          (s k).contDiff_coefficient (α.length + β.length) (x, ξ)).trans ?_
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun r _ ↦ ?_
        have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
        rw [le_mul_inv_iff₀ hpos, mul_comm]
        exact (hs _ _).choose_spec.2 k x ξ
      exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_it
        ((summable_inv_one_add_norm_pow x).mul_left _)
    have hmix_eq : mixedDeriv α β (fun p ↦ ∑' k, (s k).coefficient p) x ξ =
        ∑' k, mixedDeriv α β (s k).coefficient x ξ := by
      rw [mixedDeriv_eq_iteratedFDeriv_append α β (hcd.of_le (by simp)), hit]
      change ev (∑' k, iteratedFDeriv ℝ (α.length + β.length) (s k).coefficient (x, ξ)) = _
      rw [ev.map_tsum hsum_it]
      refine tsum_congr fun k ↦ ?_
      exact (mixedDeriv_eq_iteratedFDeriv_append α β
        ((s k).contDiff_coefficient.of_le (by simp)) x ξ).symm
    rw [hmix_eq]
    calc ‖∑' k, mixedDeriv α β (s k).coefficient x ξ‖
        ≤ ∑' k, ‖mixedDeriv α β (s k).coefficient x ξ‖ := norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' k, C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
            ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ :=
          hsum_norm.tsum_le_tsum hnorm ((summable_inv_one_add_norm_pow x).mul_left _)
      _ = C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
            ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := tsum_mul_left
      _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) * latticeSumConst n := by
          gcongr
          exact tsum_inv_one_add_norm_pow_le x
      _ = C * latticeSumConst n * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring

/-- Coefficient formula for `TauCeti.Symbol.symbolTsum`. -/
@[simp]
theorem coefficient_symbolTsum (s : (Fin n → ℤ) → Symbol n V W m)
    (hs : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ,
      (1 + ‖x - latticePoint k‖) ^ (2 * n) * ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (p : CoordinateSpace n × CoordinateSpace n) :
    (symbolTsum s hs).coefficient p = ∑' k, (s k).coefficient p := by
  rfl

/-- Mixed derivatives of `symbolTsum` are computed termwise. -/
theorem mixedDeriv_symbolTsum (s : (Fin n → ℤ) → Symbol n V W m)
    (hs : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ,
      (1 + ‖x - latticePoint k‖) ^ (2 * n) * ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2))
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (symbolTsum s hs).coefficient x ξ =
      ∑' k, mixedDeriv α β (s k).coefficient x ξ := by
  have hit := (contDiffAt_and_iteratedFDeriv_tsum_of_lattice_decay s hs (x, ξ)).2
    (α.length + β.length)
  set dirs : Fin (α.length + β.length) → CoordinateSpace n × CoordinateSpace n :=
    Fin.append (fun i ↦ (EuclideanSpace.single (α.get i) 1, 0))
      fun i ↦ (0, EuclideanSpace.single (β.get i) 1)
  let ev : ContinuousMultilinearMap ℝ
      (fun _ : Fin (α.length + β.length) ↦ CoordinateSpace n × CoordinateSpace n)
      (V →L[ℂ] W) →L[ℝ] (V →L[ℂ] W) := ContinuousMultilinearMap.apply ℝ _ _ dirs
  have hsum_it :
      Summable fun k ↦ iteratedFDeriv ℝ (α.length + β.length) (s k).coefficient (x, ξ) := by
    refine Summable.of_norm ?_
    have hbound_it : ∀ k,
        ‖iteratedFDeriv ℝ (α.length + β.length) (s k).coefficient (x, ξ)‖ ≤
          (∑ r : Fin (α.length + β.length) → Fin n ⊕ Fin n,
            (hs ((List.ofFn r).filterMap Sum.getLeft?)
              ((List.ofFn r).filterMap Sum.getRight?)).choose *
              (1 + ‖ξ‖ ^ 2) ^ ((m - ((List.ofFn r).filterMap Sum.getRight?).length) / 2)) *
            ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
      intro k
      refine (norm_iteratedFDeriv_prod_le_sum_mixedDeriv
        (s k).contDiff_coefficient (α.length + β.length) (x, ξ)).trans ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ ↦ ?_
      have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      exact (hs _ _).choose_spec.2 k x ξ
    exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound_it
      ((summable_inv_one_add_norm_pow x).mul_left _)
  rw [mixedDeriv_eq_iteratedFDeriv_append α β
    ((symbolTsum s hs).contDiff_coefficient.of_le (by simp))]
  change ev (iteratedFDeriv ℝ (α.length + β.length) (fun p ↦ ∑' k, (s k).coefficient p) (x, ξ)) = _
  rw [hit, ev.map_tsum hsum_it]
  exact tsum_congr fun k ↦
    (mixedDeriv_eq_iteratedFDeriv_append α β ((s k).contDiff_coefficient.of_le (by simp)) x ξ).symm

/-- Every `symbolTsum` satisfies uniform symbol estimates. -/
theorem isUniform_symbolTsum (s : (Fin n → ℤ) → Symbol n V W m)
    (hs : ∀ α β : List (Fin n), ∃ C : ℝ, 0 ≤ C ∧ ∀ k x ξ,
      (1 + ‖x - latticePoint k‖) ^ (2 * n) * ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2)) :
    (symbolTsum s hs).IsUniform := by
  refine isUniform_iff.2 fun α β ↦ ?_
  obtain ⟨C, hC0, hC⟩ := hs α β
  refine ⟨C * latticeSumConst n, mul_nonneg hC0 (latticeSumConst_nonneg n), fun x ξ ↦ ?_⟩
  have hnorm (k : Fin n → ℤ) :
      ‖mixedDeriv α β (s k).coefficient x ξ‖ ≤
        C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := by
    have hpos : 0 < (1 + ‖x - latticePoint k‖) ^ (2 * n) := by positivity
    rw [le_mul_inv_iff₀ hpos, mul_comm]
    exact hC k x ξ
  have hsum_norm : Summable fun k ↦ ‖mixedDeriv α β (s k).coefficient x ξ‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hnorm
      ((summable_inv_one_add_norm_pow x).mul_left _)
  rw [mixedDeriv_symbolTsum s hs α β x ξ]
  calc ‖∑' k, mixedDeriv α β (s k).coefficient x ξ‖
      ≤ ∑' k, ‖mixedDeriv α β (s k).coefficient x ξ‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k, C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
          ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ :=
        hsum_norm.tsum_le_tsum hnorm ((summable_inv_one_add_norm_pow x).mul_left _)
    _ = C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) *
          ∑' k, ((1 + ‖x - latticePoint k‖) ^ (2 * n))⁻¹ := tsum_mul_left
    _ ≤ C * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) * latticeSumConst n := by
        gcongr
        exact tsum_inv_one_add_norm_pow_le x
    _ = C * latticeSumConst n * (1 + ‖ξ‖ ^ 2) ^ ((m - β.length) / 2) := by ring

end Symbol

end SymbolTsum

/-! ### Local finiteness of `latticeBump` and Schwartz-space partition convergence -/

section LatticePartitionSchwartz

variable {n : ℕ}

/-- The finite set of lattice points `k ∈ ℤⁿ` whose `latticeBump` translate can intersect
`Metric.ball x₀ (1 / 2)`. -/
def localLatticeFinset (x₀ : CoordinateSpace n) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun i ↦ Finset.Icc (⌊x₀ i⌋ - 2) (⌊x₀ i⌋ + 2)

/-- Definitional unfolding of `TauCeti.localLatticeFinset`. -/
theorem localLatticeFinset_def (x₀ : CoordinateSpace n) :
    localLatticeFinset x₀ = Fintype.piFinset fun i ↦ Finset.Icc (⌊x₀ i⌋ - 2) (⌊x₀ i⌋ + 2) := by
  rfl

/-- Outside `localLatticeFinset x₀`, every translate `latticeBump n (y - k)` vanishes identically
on `Metric.ball x₀ (1 / 2)`. -/
theorem latticeBump_sub_eq_zero_of_notMem_localLatticeFinset {x₀ y : CoordinateSpace n}
    (hy : y ∈ Metric.ball x₀ (1 / 2)) {k : Fin n → ℤ} (hk : k ∉ localLatticeFinset x₀) :
    latticeBump n (y - latticePoint k) = 0 := by
  by_contra hne
  apply hk
  rw [localLatticeFinset_def, Fintype.mem_piFinset]
  intro i
  have h1 : |y i - (k i : ℝ)| < 1 := by
    simpa [PiLp.sub_apply, latticePoint_apply] using abs_lt_one_of_latticeBump_ne_zero hne i
  have h2 : |y i - x₀ i| < 1 / 2 := by
    have hnorm : ‖y - x₀‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    calc |y i - x₀ i| = ‖(y - x₀) i‖ := by simp [PiLp.sub_apply, Real.norm_eq_abs]
      _ ≤ ‖y - x₀‖ := PiLp.norm_apply_le (y - x₀) i
      _ < 1 / 2 := hnorm
  have hfl := Int.floor_le (x₀ i)
  have hcl := Int.lt_floor_add_one (x₀ i)
  rw [abs_lt] at h1 h2
  rw [Finset.mem_Icc]
  have hlo : ((⌊x₀ i⌋ - 2 : ℤ) : ℝ) < (k i : ℝ) := by push_cast; linarith
  have hhi : (k i : ℝ) < ((⌊x₀ i⌋ + 3 : ℤ) : ℝ) := by push_cast; linarith
  have hlo' : ⌊x₀ i⌋ - 2 < k i := Int.cast_lt.1 hlo
  have hhi' : k i < ⌊x₀ i⌋ + 3 := Int.cast_lt.1 hhi
  exact ⟨by omega, by omega⟩

/-- On `Metric.ball x₀ (1 / 2)`, the finite sum over `localLatticeFinset x₀` of the lattice bumps
equals `1`. -/
theorem sum_localLatticeFinset_latticeBump {x₀ y : CoordinateSpace n}
    (hy : y ∈ Metric.ball x₀ (1 / 2)) :
    ∑ k ∈ localLatticeFinset x₀, latticeBump n (y - latticePoint k) = 1 := by
  have h := (hasSum_latticeBump_sub y).tsum_eq
  rw [tsum_eq_sum (s := localLatticeFinset x₀) fun k hk ↦
    latticeBump_sub_eq_zero_of_notMem_localLatticeFinset hy hk] at h
  exact h

/-- The lattice-localized piece `cutoffSymbol (latticeBump n) ... (latticePoint k) a`. -/
def Symbol.latticePiece {m : ℝ} {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] (k : Fin n → ℤ) (a : Symbol n V W m) :
    Symbol n V W m :=
  Symbol.cutoffSymbol (latticeBump n) contDiff_latticeBump hasCompactSupport_latticeBump
    (latticePoint k) a

/-- Coefficient formula for `TauCeti.Symbol.latticePiece`. -/
@[simp]
theorem Symbol.coefficient_latticePiece {m : ℝ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (k : Fin n → ℤ)
    (a : Symbol n V W m) (p : CoordinateSpace n × CoordinateSpace n) :
    (a.latticePiece k).coefficient p = latticeBump n (p.1 - latticePoint k) • a.coefficient p := by
  rfl

/-- Every lattice piece of a symbol has compact spatial support. -/
theorem Symbol.hasCompactSpatialSupport_latticePiece {m : ℝ} {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (k : Fin n → ℤ) (a : Symbol n V W m) :
    (a.latticePiece k).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_cutoffSymbol _ _ _ _ _

/-- Outside `localLatticeFinset x`, all mixed derivatives of `a.latticePiece k` vanish at
`(x, ξ)`. -/
theorem Symbol.mixedDeriv_latticePiece_eq_zero {m : ℝ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (a : Symbol n V W m)
    {x : CoordinateSpace n} {k : Fin n → ℤ} (hk : k ∉ localLatticeFinset x)
    (α β : List (Fin n)) (ξ : CoordinateSpace n) :
    mixedDeriv α β (a.latticePiece k).coefficient x ξ = 0 := by
  refine mixedDeriv_eq_zero_of_eventually ?_ α β ξ
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy η
  rw [Symbol.coefficient_latticePiece,
    latticeBump_sub_eq_zero_of_notMem_localLatticeFinset hy hk, zero_smul]

/-- The mixed derivatives of the lattice pieces `a.latticePiece k` sum (finitely) to those
of `a`. -/
theorem Symbol.tsum_mixedDeriv_latticePiece {m : ℝ} {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] (a : Symbol n V W m)
    (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    ∑' k : Fin n → ℤ, mixedDeriv α β (a.latticePiece k).coefficient x ξ =
      mixedDeriv α β a.coefficient x ξ := by
  rw [tsum_eq_sum (s := localLatticeFinset x) fun k hk ↦
    Symbol.mixedDeriv_latticePiece_eq_zero a hk α β ξ]
  rw [← mixedDeriv_sum (fun k _ ↦ (a.latticePiece k).contDiff_coefficient)]
  refine mixedDeriv_congr_of_eventually ?_ α β ξ
  filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy η
  simp only [Finset.sum_apply, Symbol.coefficient_latticePiece, ← Finset.sum_smul,
    sum_localLatticeFinset_latticeBump hy, one_smul]

/-- Multiply a Schwartz function `w` by the translated lattice bump `x ↦ latticeBump n (x - k)`. -/
def latticeBumpSchwartzSmul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : Fin n → ℤ) (w : 𝓢(CoordinateSpace n, V)) : 𝓢(CoordinateSpace n, V) :=
  ((hasCompactSupport_latticeBump.comp_homeomorph
      (Homeomorph.subRight (latticePoint k))).smul_right).toSchwartzMap
    ((contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).smul w.smooth')

/-- Pointwise evaluation of `TauCeti.latticeBumpSchwartzSmul`. -/
@[simp]
theorem latticeBumpSchwartzSmul_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (k : Fin n → ℤ) (w : 𝓢(CoordinateSpace n, V)) (x : CoordinateSpace n) :
    latticeBumpSchwartzSmul k w x = latticeBump n (x - latticePoint k) • w x :=
  HasCompactSupport.toSchwartzMap_toFun _ _ x

/-- The Schwartz seminorms of `latticeBumpSchwartzSmul k w` are summable over `k ∈ ℤⁿ`. -/
private lemma summable_seminorm_latticeBumpSchwartzSmul {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℂ V] (w : 𝓢(CoordinateSpace n, V)) (p q : ℕ) :
    Summable fun k : Fin n → ℤ ↦ SchwartzMap.seminorm ℂ p q (latticeBumpSchwartzSmul k w) := by
  obtain ⟨B, hB0, hB⟩ := hasCompactSupport_latticeBump.exists_bound_iteratedFDeriv_of_contDiff
    (contDiff_latticeBump.of_le (by exact_mod_cast le_top : (q : WithTop ℕ∞) ≤ ∞))
  -- Bound `(1 + ‖x‖)^{2n} * ‖x‖^p * ‖D^j w x‖` uniformly in `x` by Schwartz seminorms.
  have hw_dec (j : ℕ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : CoordinateSpace n,
      (1 + ‖x‖) ^ (2 * n) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ j w x‖) ≤ M := by
    let s : Finset (ℕ × ℕ) := Finset.Iic (2 * n + p, j)
    let M : ℝ := 2 ^ (2 * n + p) * s.sup (fun m ↦ SchwartzMap.seminorm ℂ m.1 m.2) w
    refine ⟨M, by positivity, fun x ↦ ?_⟩
    have h1 := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (2 * n + p, j))
      le_rfl le_rfl w x
    have h2 : (1 + ‖x‖) ^ (2 * n) * ‖x‖ ^ p ≤ (1 + ‖x‖) ^ (2 * n + p) := by
      rw [pow_add]
      gcongr
      linarith
    calc (1 + ‖x‖) ^ (2 * n) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ j w x‖)
        = ((1 + ‖x‖) ^ (2 * n) * ‖x‖ ^ p) * ‖iteratedFDeriv ℝ j w x‖ := by ring
      _ ≤ (1 + ‖x‖) ^ (2 * n + p) * ‖iteratedFDeriv ℝ j w x‖ := by gcongr
      _ ≤ M := h1
  choose M hM0 hM using hw_dec
  let C : ℝ := (1 + √n) ^ (2 * n) *
    ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i)
  have hC0 : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (hM0 (q - i)))
  refine Summable.of_nonneg_of_le (fun k ↦ apply_nonneg _ _) (fun k ↦ ?_)
    (summable_latticeWeight.mul_left C)
  refine SchwartzMap.seminorm_le_bound ℂ p q _ (mul_nonneg hC0 (latticeWeight_nonneg k)) fun x ↦ ?_
  set χk : CoordinateSpace n → ℝ := fun y ↦ latticeBump n (y - latticePoint k)
  by_cases hx : x ∈ closedBall (latticePoint k) √n
  · have hfn : ⇑(latticeBumpSchwartzSmul k w) = fun y ↦ χk y • w y :=
      funext (latticeBumpSchwartzSmul_apply k w)
    have hχk_cd : ContDiff ℝ q χk :=
      (contDiff_latticeBump.comp (contDiff_id.sub contDiff_const)).of_le (by exact_mod_cast le_top)
    have hχk_B (i : ℕ) (hi : i ≤ q) : ‖iteratedFDeriv ℝ i χk x‖ ≤ B := by
      have heq :
          iteratedFDeriv ℝ i χk x = iteratedFDeriv ℝ i (latticeBump n) (x - latticePoint k) :=
        iteratedFDeriv_comp_sub (f := latticeBump n) i (latticePoint k) x
      rw [heq]
      exact hB i hi (x - latticePoint k)
    have hlat : ((1 + ‖x‖) ^ (2 * n))⁻¹ ≤ (1 + √n) ^ (2 * n) * latticeWeight k := by
      refine inv_one_add_norm_pow_le_of_mul_le (by positivity) ?_
      rw [mem_closedBall, dist_eq_norm] at hx
      have htri : ‖latticePoint k‖ ≤ ‖x‖ + √n := by
        have h1 := norm_sub_le x (x - latticePoint k)
        rw [sub_sub_cancel] at h1
        linarith
      nlinarith [norm_nonneg x, Real.sqrt_nonneg n]
    have hpos : 0 < (1 + ‖x‖) ^ (2 * n) := by positivity
    have hmain : (1 + ‖x‖) ^ (2 * n) *
        (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x‖) ≤
        ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i) := by
      rw [hfn]
      calc (1 + ‖x‖) ^ (2 * n) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ q (fun y ↦ χk y • w y) x‖)
          ≤ (1 + ‖x‖) ^ (2 * n) * (‖x‖ ^ p *
              ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i χk x‖ *
                ‖iteratedFDeriv ℝ (q - i) w x‖) := by
            gcongr
            exact norm_iteratedFDeriv_smul_le hχk_cd (w.smooth'.of_le (by exact_mod_cast le_top))
              x le_rfl
        _ = ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * ‖iteratedFDeriv ℝ i χk x‖ *
              ((1 + ‖x‖) ^ (2 * n) * (‖x‖ ^ p * ‖iteratedFDeriv ℝ (q - i) w x‖)) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hi' : i ≤ q := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
            gcongr
            · exact hχk_B i hi'
            · exact hM (q - i) x
    have hdiv : ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x‖ ≤
        (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i)) *
          ((1 + ‖x‖) ^ (2 * n))⁻¹ := by
      rw [le_mul_inv_iff₀ hpos, mul_comm]
      exact hmain
    refine hdiv.trans ?_
    have hS0 : 0 ≤ ∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB0) (hM0 (q - i))
    calc (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i)) *
          ((1 + ‖x‖) ^ (2 * n))⁻¹
        ≤ (∑ i ∈ Finset.range (q + 1), (q.choose i : ℝ) * B * M (q - i)) *
            ((1 + √n) ^ (2 * n) * latticeWeight k) := by gcongr
      _ = C * latticeWeight k := by dsimp [C]; ring
  · have hfn : ⇑(latticeBumpSchwartzSmul k w) = fun y ↦ χk y • w y :=
      funext (latticeBumpSchwartzSmul_apply k w)
    have hts : tsupport (latticeBumpSchwartzSmul k w) ⊆ closedBall (latticePoint k) √n := by
      rw [hfn]
      refine (tsupport_smul_subset_left _ _).trans ?_
      refine closure_minimal (fun y hy ↦ ?_) Metric.isClosed_closedBall
      exact mem_closedBall_of_latticeBump_sub_ne_zero hy
    have hz : iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x = 0 :=
      Function.notMem_support.1 fun hmem ↦ hx (hts (support_iteratedFDeriv_subset q hmem))
    rw [hz, norm_zero, mul_zero]
    exact mul_nonneg hC0 (latticeWeight_nonneg k)

/-- **Schwartz-space convergence of the lattice partition of unity:** for every Schwartz function
`w ∈ 𝓢(ℝⁿ, V)`, `∑_{k ∈ ℤⁿ} latticeBump n (· - k) • w = w` unconditionally in `𝓢(ℝⁿ, V)`. -/
theorem hasSum_latticeBumpSchwartzSmul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (w : 𝓢(CoordinateSpace n, V)) :
    HasSum (fun k : Fin n → ℤ ↦ latticeBumpSchwartzSmul k w) w := by
  change Filter.Tendsto (fun s : Finset (Fin n → ℤ) ↦ ∑ k ∈ s, latticeBumpSchwartzSmul k w)
    Filter.atTop (nhds w)
  rw [(schwartz_withSeminorms ℂ (CoordinateSpace n) V).tendsto_nhds _ _]
  intro ⟨p, q⟩ ε hε
  have hsum := summable_seminorm_latticeBumpSchwartzSmul w p q
  rw [Filter.eventually_atTop]
  obtain ⟨s₀, hs₀⟩ := (summable_iff_vanishing_norm.1 hsum) (ε / 2) (half_pos hε)
  refine ⟨s₀, fun s hs ↦ ?_⟩
  have hle : SchwartzMap.seminorm ℂ p q ((∑ k ∈ s, latticeBumpSchwartzSmul k w) - w) ≤ ε / 2 := by
    refine SchwartzMap.seminorm_le_bound ℂ p q _ (by positivity) fun x ↦ ?_
    set T : Finset (Fin n → ℤ) := localLatticeFinset x
    have hev : (fun y ↦ ((∑ k ∈ s, latticeBumpSchwartzSmul k w) - w) y) =ᶠ[nhds x]
        fun y ↦ (-(∑ k ∈ T \ s, latticeBumpSchwartzSmul k w)) y := by
      filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0 : ℝ) < 1 / 2)] with y hy
      simp only [sub_apply, neg_apply, sum_apply, latticeBumpSchwartzSmul_apply]
      have hsub1 : ∑ k ∈ s, latticeBump n (y - latticePoint k) • w y =
          ∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y := by
        refine (Finset.sum_subset Finset.inter_subset_right fun k hks hkT ↦ ?_).symm
        have hk : k ∉ T := fun h ↦ hkT (Finset.mem_inter.2 ⟨h, hks⟩)
        rw [latticeBump_sub_eq_zero_of_notMem_localLatticeFinset hy hk, zero_smul]
      have hfull : ∑ k ∈ T, latticeBump n (y - latticePoint k) • w y = w y := by
        rw [← Finset.sum_smul, sum_localLatticeFinset_latticeBump hy, one_smul]
      have hsplit : ∑ k ∈ T \ s, latticeBump n (y - latticePoint k) • w y +
          ∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y =
          ∑ k ∈ T, latticeBump n (y - latticePoint k) • w y := by
        rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T s), Finset.sdiff_union_inter]
      rw [hsub1]
      calc (∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y) - w y
          = (∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y) -
              ∑ k ∈ T, latticeBump n (y - latticePoint k) • w y := by rw [hfull]
        _ = (∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y) -
              (∑ k ∈ T \ s, latticeBump n (y - latticePoint k) • w y +
                ∑ k ∈ T ∩ s, latticeBump n (y - latticePoint k) • w y) := by rw [hsplit]
        _ = -∑ k ∈ T \ s, latticeBump n (y - latticePoint k) • w y := by abel
    rw [(hev.iteratedFDeriv ℝ q).eq_of_nhds]
    have hneg : (fun y ↦ (-(∑ k ∈ T \ s, latticeBumpSchwartzSmul k w)) y) =
        -(∑ k ∈ T \ s, ⇑(latticeBumpSchwartzSmul k w)) := by
      ext y
      simp
    rw [hneg, iteratedFDeriv_neg_apply, norm_neg,
      iteratedFDeriv_sum_apply (f := fun k ↦ ⇑(latticeBumpSchwartzSmul k w)) (fun k _ ↦
        ((latticeBumpSchwartzSmul k w).smooth'.of_le (by exact_mod_cast le_top)).contDiffAt)]
    calc ‖x‖ ^ p * ‖∑ k ∈ T \ s, iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x‖
        ≤ ‖x‖ ^ p * ∑ k ∈ T \ s, ‖iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
      _ = ∑ k ∈ T \ s, ‖x‖ ^ p * ‖iteratedFDeriv ℝ q (latticeBumpSchwartzSmul k w) x‖ := by
          rw [Finset.mul_sum]
      _ ≤ ∑ k ∈ T \ s, SchwartzMap.seminorm ℂ p q (latticeBumpSchwartzSmul k w) :=
          Finset.sum_le_sum fun k _ ↦ SchwartzMap.le_seminorm ℂ p q (latticeBumpSchwartzSmul k w) x
      _ ≤ ε / 2 := by
          have hdisj : Disjoint (T \ s) s₀ :=
            Finset.disjoint_left.2 fun k hk hk0 ↦ (Finset.mem_sdiff.1 hk).2 (hs hk0)
          have hlt := hs₀ (T \ s) hdisj
          rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ ↦ apply_nonneg _ _)] at hlt
          exact hlt.le
  exact hle.trans_lt (half_lt_self hε)

end LatticePartitionSchwartz

end TauCeti
