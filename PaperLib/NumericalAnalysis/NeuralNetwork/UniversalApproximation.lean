/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Taylor
import PaperLib.NumericalAnalysis.NeuralNetwork.ShallowDensity

/-!
# Universal Approximation Theorem for Feedforward Artificial Neural Networks

This module establishes the universal approximation theorem on compact sets `W ⊆ Fin k → ℝ` for
feedforward neural networks (`NeuralNetwork.ANN`) equipped with any non-affine continuous scalar
activation `σ : ℝ → ℝ`, under standard Lean axioms, covering:

1. **Identity approximation and depth padding**:
   `NeuralNetwork.ANN.exists_idApprox_sub_lt` constructs a depth-`2` network approximating `id`
   on any closed ball via difference quotients around `x₀` (`deriv σ x₀ ≠ 0`), and
   `NeuralNetwork.ANN.exists_padToLength_sub_lt` extends any network to arbitrary target depth
   `L ≥ Φ.length` uniformly on compact sets.
2. **Non-polynomial continuous activations (shallow, depth `2`)**:
   `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_not_polynomial` proves that for any continuous
   `σ : ℝ → ℝ` not globally equal to a polynomial (bounded or unbounded, including `relu` and
   SELU), single-hidden-layer (`length = 2`) networks approximate any continuous function
   `H : (Fin k → ℝ) → (Fin D → ℝ)` uniformly on compact `W ⊆ Fin k → ℝ` in `ℓ^∞` norm.
3. **Non-affine polynomial activations**:
   `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_polynomial` constructs depth-`2` squaring and
   multiplication networks via centered second differences around `a₀` with
   `iteratedDeriv 2 σ a₀ ≠ 0`, approximates multivariate polynomials inductively, and applies
   Stone–Weierstrass.
4. **General universal approximation and concrete activations**:
   `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_not_affine` combines the polynomial and
   non-polynomial cases for any continuous non-affine activation (with compatibility wrappers
   `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_isCompact` and
   `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_contDiffAt`), alongside the activation lemmas
   `NeuralNetwork.not_polynomial_relu` and `NeuralNetwork.not_affine_sq`, concrete
   approximation examples for `relu` and `t ↦ t ^ 2` on `[0, 1]`, and a sharpness
   counterexample showing affine activations fail to approximate `t ↦ t ^ 2` within `1 / 8`
   on `[0, 1]`.

## Main results

- `NeuralNetwork.ANN.exists_idApprox_sub_lt`
- `NeuralNetwork.ANN.exists_padToLength_sub_lt`
- `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_not_polynomial`
- `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_polynomial`
- `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_not_affine`
- `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_isCompact`
- `NeuralNetwork.exists_ann_realizeAt_sub_lt_of_contDiffAt`
- `NeuralNetwork.not_polynomial_relu`
- `NeuralNetwork.not_affine_sq`
- `NeuralNetwork.exists_relu_ann_realizeAt_sq_sub_lt`
- `NeuralNetwork.exists_sq_ann_realizeAt_cube_sub_lt`
- `NeuralNetwork.not_exists_affine_ann_realizeAt_sq_sub_lt`

## References

- G. Cybenko, *Approximation by superpositions of a sigmoidal function*, Math. Control Signals
  Systems **2** (1989), 303–314, doi:10.1007/BF02551274.
- K. Hornik, *Approximation capabilities of multilayer feedforward networks*, Neural Networks **4**
  (1991), no. 2, 251–257, doi:10.1016/0893-6080(91)90009-T.
- M. Leshno, V. Ya. Lin, A. Pinkus, and S. Schocken, *Multilayer feedforward networks with a
  nonpolynomial activation function can approximate any function*, Neural Networks **6** (1993),
  no. 6, 861–867, doi:10.1016/S0893-6080(05)80131-5.
- A. Pinkus, *Approximation theory of the MLP model in neural networks*, Acta Numerica **8**
  (1999), 143–195, doi:10.1017/S0962492900002919.
- P. Kidger and T. Lyons, *Universal approximation with deep narrow networks*, Proceedings of
  Machine Learning Research (COLT 2020) **125** (2020), 2306–2327.

## Tags

neural networks, universal approximation, Stone-Weierstrass, Kidger-Lyons
-/

public section

noncomputable section

open Metric Set
open scoped ContDiff

namespace NeuralNetwork

/-! ### Identity Approximation and Depth Padding -/

namespace ANN

private def idApproxLayer (x₀ δ d₁ s₀ : ℝ) : ANN :=
  let L₁ : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ δ, fun _ ↦ x₀⟩
  let L₂ : AffineLayer 1 1 := ⟨Matrix.of fun _ _ ↦ (δ * d₁)⁻¹, fun _ ↦ -((δ * d₁)⁻¹ * s₀)⟩
  ANN.mk 1 1 (ANNChain.cons L₁ (ANNChain.single L₂))

private lemma inDim_idApproxLayer (x₀ δ d₁ s₀ : ℝ) :
    (idApproxLayer x₀ δ d₁ s₀).inDim = 1 := rfl

private lemma outDim_idApproxLayer (x₀ δ d₁ s₀ : ℝ) :
    (idApproxLayer x₀ δ d₁ s₀).outDim = 1 := rfl

private lemma length_idApproxLayer (x₀ δ d₁ s₀ : ℝ) :
    (idApproxLayer x₀ δ d₁ s₀).length = 2 := rfl

private lemma realizeAt_idApproxLayer (x₀ δ d₁ s₀ : ℝ) (σ : ℝ → ℝ) (x : Fin 1 → ℝ) :
    (idApproxLayer x₀ δ d₁ s₀).realizeAt σ (inDim_idApproxLayer x₀ δ d₁ s₀)
        (outDim_idApproxLayer x₀ δ d₁ s₀) x 0 =
      (σ (x₀ + δ * x 0) - s₀) / (δ * d₁) := by
  rw [realizeAt_apply]
  dsimp only [idApproxLayer]
  simp only [realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply,
    multidimAct_apply, castVec_rfl, add_comm (δ * x 0) x₀]
  ring

private def idApproxNet (d : ℕ) (x₀ δ d₁ s₀ : ℝ) : ANN :=
  parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idApproxLayer x₀ δ d₁ s₀)
    (fun _ ↦ length_idApproxLayer x₀ δ d₁ s₀)
    (fun _ ↦ inDim_idApproxLayer x₀ δ d₁ s₀)
    (fun _ ↦ outDim_idApproxLayer x₀ δ d₁ s₀)

private lemma inDim_idApproxNet (d : ℕ) (x₀ δ d₁ s₀ : ℝ) :
    (idApproxNet d x₀ δ d₁ s₀).inDim = d := Nat.mul_one d

private lemma outDim_idApproxNet (d : ℕ) (x₀ δ d₁ s₀ : ℝ) :
    (idApproxNet d x₀ δ d₁ s₀).outDim = d := Nat.mul_one d

private lemma length_idApproxNet (d : ℕ) (x₀ δ d₁ s₀ : ℝ) :
    (idApproxNet d x₀ δ d₁ s₀).length = 2 :=
  length_parallelizeConstInOut (by decide : 1 ≤ 2) 1 1 _ _ _ _

private lemma hasPosDims_idApproxNet {d : ℕ} (hd : 0 < d) (x₀ δ d₁ s₀ : ℝ) :
    (idApproxNet d x₀ δ d₁ s₀).HasPosDims := by
  rw [hasPosDims_iff]
  intro j hj
  rw [length_idApproxNet] at hj
  match j with
  | 0 => rw [dimAt_zero, inDim_idApproxNet]; exact hd
  | 1 =>
    dsimp only [idApproxNet]
    rw [dimAt_parallelizeConstInOut_of_eq (by decide : 1 ≤ 2) 1 1 1
      (fun _ : Fin d ↦ idApproxLayer x₀ δ d₁ s₀)
      (fun _ ↦ length_idApproxLayer x₀ δ d₁ s₀)
      (fun _ ↦ inDim_idApproxLayer x₀ δ d₁ s₀)
      (fun _ ↦ outDim_idApproxLayer x₀ δ d₁ s₀)
      (by decide : 1 ≤ 2) (fun _ ↦ rfl)]
    simpa using hd
  | 2 => rw [← length_idApproxNet d x₀ δ d₁ s₀, dimAt_length, outDim_idApproxNet]; exact hd
  | _ + 3 => omega

private lemma realizeAt_idApproxNet (d : ℕ) (x₀ δ d₁ s₀ : ℝ) (σ : ℝ → ℝ) (x : Fin d → ℝ)
    (i : Fin d) :
    (idApproxNet d x₀ δ d₁ s₀).realizeAt σ (inDim_idApproxNet d x₀ δ d₁ s₀)
        (outDim_idApproxNet d x₀ δ d₁ s₀) x i =
      (σ (x₀ + δ * x i) - s₀) / (δ * d₁) := by
  have hcast : castVec (Nat.mul_one d) x = concatVec (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k) := by
    ext idx; obtain ⟨⟨k, q⟩, rfl⟩ := finProdFinEquiv.surjective idx; fin_cases q
    rw [castVec_apply, concatVec_apply]; congr 1; apply Fin.ext; simp [finProdFinEquiv_apply_val]
  have hpar := realize_parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idApproxLayer x₀ δ d₁ s₀)
    (fun _ ↦ length_idApproxLayer x₀ δ d₁ s₀) (fun _ ↦ inDim_idApproxLayer x₀ δ d₁ s₀)
    (fun _ ↦ outDim_idApproxLayer x₀ δ d₁ s₀) σ (fun k : Fin d ↦ fun _ : Fin 1 ↦ x k)
  have hidx : i.cast (Nat.mul_one d).symm = finProdFinEquiv (i, (0 : Fin 1)) := by
    apply Fin.ext; simp [finProdFinEquiv_apply_val]
  have hstep : (idApproxNet d x₀ δ d₁ s₀).realizeAt σ (inDim_idApproxNet d x₀ δ d₁ s₀)
      (outDim_idApproxNet d x₀ δ d₁ s₀) x i =
      concatVec (fun k : Fin d ↦ (idApproxLayer x₀ δ d₁ s₀).realizeAt σ
        (inDim_idApproxLayer x₀ δ d₁ s₀) (outDim_idApproxLayer x₀ δ d₁ s₀) (fun _ : Fin 1 ↦ x k))
        (finProdFinEquiv (i, (0 : Fin 1))) :=
    (congrFun ((congrArg ((parallelizeConstInOut 2 1 1 (fun _ : Fin d ↦ idApproxLayer x₀ δ d₁ s₀)
      (fun _ ↦ length_idApproxLayer x₀ δ d₁ s₀) (fun _ ↦ inDim_idApproxLayer x₀ δ d₁ s₀)
      (fun _ ↦ outDim_idApproxLayer x₀ δ d₁ s₀)).realize σ) hcast).trans hpar)
      (i.cast (Nat.mul_one d).symm)).trans
      (congrArg (concatVec fun k : Fin d ↦ (idApproxLayer x₀ δ d₁ s₀).realizeAt σ
        (inDim_idApproxLayer x₀ δ d₁ s₀) (outDim_idApproxLayer x₀ δ d₁ s₀)
        (fun _ : Fin 1 ↦ x k)) hidx)
  exact hstep.trans ((concatVec_apply _ i (0 : Fin 1)).trans
    (realizeAt_idApproxLayer x₀ δ d₁ s₀ σ (fun _ ↦ x i)))

/-- Given an activation `σ : ℝ → ℝ` differentiable at some `x₀` with `deriv σ x₀ ≠ 0`, for
every dimension `d : ℕ`, radius `R : ℝ`, and `ε > 0`, there exists a depth-`2` feedforward network
`Φ` from `ℝ^d` to `ℝ^d` (with strictly positive layer dimensions whenever `0 < d`) whose
realization approximates the identity within `ε` on `{x | ‖x‖ ≤ R}`. -/
theorem exists_idApprox_sub_lt {σ : ℝ → ℝ}
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    (d : ℕ) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = d) (hout : Φ.outDim = d),
      Φ.length = 2 ∧ (0 < d → Φ.HasPosDims) ∧
      ∀ x : Fin d → ℝ, ‖x‖ ≤ R → ‖Φ.realizeAt σ hin hout x - x‖ < ε := by
  obtain ⟨x₀, hx₀, hd⟩ := hdiff
  set R₁ := max R 0 + 1
  have hR₁ : 0 < R₁ := by positivity
  set η := ε * |deriv σ x₀| / (2 * R₁)
  have hη : 0 < η := by positivity [abs_pos.mpr hd]
  obtain ⟨r, hrpos, hr⟩ := Metric.eventually_nhds_iff.mp
    ((hasDerivAt_iff_isLittleO.mp hx₀.hasDerivAt).bound hη)
  set δ := min 1 (r / (2 * R₁))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  refine ⟨idApproxNet d x₀ δ (deriv σ x₀) (σ x₀), inDim_idApproxNet d x₀ δ (deriv σ x₀) (σ x₀),
    outDim_idApproxNet d x₀ δ (deriv σ x₀) (σ x₀), length_idApproxNet d x₀ δ (deriv σ x₀) (σ x₀),
    fun hd0 ↦ hasPosDims_idApproxNet hd0 x₀ δ (deriv σ x₀) (σ x₀), fun x hx ↦ ?_⟩
  refine (pi_norm_lt_iff hε).mpr fun i ↦ ?_
  rw [Pi.sub_apply, Real.norm_eq_abs, realizeAt_idApproxNet]
  have hxi : |x i| ≤ R₁ := by
    have h1 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
    linarith [hx, le_max_left R 0]
  have hdist : dist (x₀ + δ * x i) x₀ < r := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_pos hδ]
    calc δ * |x i| ≤ (r / (2 * R₁)) * R₁ :=
          mul_le_mul (min_le_right 1 (r / (2 * R₁))) hxi (abs_nonneg (x i)) (by positivity)
      _ = r / 2 := by field_simp [hR₁.ne']
      _ < r := half_lt_self hrpos
  have hbd := @hr (x₀ + δ * x i) hdist
  simp only [add_sub_cancel_left, smul_eq_mul, Real.norm_eq_abs] at hbd
  have hdiff_eq : (σ (x₀ + δ * x i) - σ x₀) / (δ * deriv σ x₀) - x i =
      (σ (x₀ + δ * x i) - σ x₀ - (δ * x i) * deriv σ x₀) / (δ * deriv σ x₀) := by
    field_simp [hδ.ne', hd]
  rw [hdiff_eq, abs_div, abs_mul, abs_of_pos hδ]
  calc |σ (x₀ + δ * x i) - σ x₀ - δ * x i * deriv σ x₀| / (δ * |deriv σ x₀|)
      ≤ (η * (δ * |x i|)) / (δ * |deriv σ x₀|) := by
        refine div_le_div_of_nonneg_right (hbd.trans_eq ?_) (by positivity)
        rw [abs_mul, abs_of_pos hδ]
    _ ≤ (η * (δ * R₁)) / (δ * |deriv σ x₀|) := by
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hxi hδ.le) hη.le
    _ = ε / 2 := by dsimp only [η]; field_simp [hδ.ne', hd, hR₁.ne']
    _ < ε := half_lt_self hε

private lemma exists_padAdd_sub_lt {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    (Φ : ANN) {K : Set (Fin Φ.inDim → ℝ)} (hK : IsCompact K) :
    ∀ (m : ℕ) {ε : ℝ}, 0 < ε →
      ∃ (Ψ : ANN) (hin : Ψ.inDim = Φ.inDim) (hout : Ψ.outDim = Φ.outDim),
        Ψ.length = Φ.length + m ∧ (Φ.HasPosDims → Ψ.HasPosDims) ∧
        ∀ x ∈ K, ‖Ψ.realizeAt σ hin hout x - Φ.realize σ x‖ < ε
  | 0, ε, hε => ⟨Φ, rfl, rfl, rfl, id, fun x _ ↦ by simpa using hε⟩
  | m + 1, ε, hε => by
    obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (Φ.continuous_realize hσ).continuousOn
    obtain ⟨Ψ, hinΨ, houtΨ, hlenΨ, hposΨ, happroxΨ⟩ :=
      exists_padAdd_sub_lt hσ hdiff Φ hK m (half_pos hε)
    obtain ⟨I, hinI, houtI, hlenI, hposI, happroxI⟩ :=
      exists_idApprox_sub_lt hdiff Φ.outDim (R + ε / 2) (half_pos hε)
    refine ⟨I.comp Ψ (hinI.trans houtΨ.symm), hinΨ, houtI, ?_, ?_, fun x hx ↦ ?_⟩
    · rw [length_comp, hlenI, hlenΨ]; omega
    · exact fun hΦ ↦ hasPosDims_comp _ (hposI (outDim_pos_of_hasPosDims hΦ)) (hposΨ hΦ)
    · rw [realizeAt_comp I Ψ _ σ hinΨ houtΨ hinI houtI x]
      have hy_bd : ‖Ψ.realizeAt σ hinΨ houtΨ x‖ ≤ R + ε / 2 :=
        (norm_le_norm_sub_add (Ψ.realizeAt σ hinΨ houtΨ x) (Φ.realize σ x)).trans
          (by linarith [(happroxΨ x hx).le, hR x hx])
      calc ‖I.realizeAt σ hinI houtI (Ψ.realizeAt σ hinΨ houtΨ x) - Φ.realize σ x‖
          ≤ ‖I.realizeAt σ hinI houtI (Ψ.realizeAt σ hinΨ houtΨ x) -
              Ψ.realizeAt σ hinΨ houtΨ x‖ +
              ‖Ψ.realizeAt σ hinΨ houtΨ x - Φ.realize σ x‖ :=
                norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add (happroxI _ hy_bd) (happroxΨ x hx)
        _ = ε := add_halves ε

/-- Given a continuous activation `σ : ℝ → ℝ` differentiable at some `x₀` with `deriv σ x₀ ≠ 0`,
any network `Φ : ANN` can be padded to any target depth `L ≥ Φ.length` preserving input/output
dimensions (and strict positivity of dimensions) while approximating `Φ.realize σ` uniformly
within `ε > 0` on any compact set `K ⊆ Fin Φ.inDim → ℝ`. -/
theorem exists_padToLength_sub_lt {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    (Φ : ANN) {L : ℕ} (hL : Φ.length ≤ L)
    {K : Set (Fin Φ.inDim → ℝ)} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Ψ : ANN) (hin : Ψ.inDim = Φ.inDim) (hout : Ψ.outDim = Φ.outDim),
      Ψ.length = L ∧ (Φ.HasPosDims → Ψ.HasPosDims) ∧
      ∀ x ∈ K, ‖Ψ.realizeAt σ hin hout x - Φ.realize σ x‖ < ε := by
  obtain ⟨Ψ, hin, hout, hlen, hpos, happrox⟩ :=
    exists_padAdd_sub_lt hσ hdiff Φ hK (L - Φ.length) hε
  exact ⟨Ψ, hin, hout, by omega, hpos, happrox⟩

end ANN

/-! ### Non-Polynomial Continuous Activations (Depth 2) -/

/-- **Universal Approximation Theorem for non-polynomial continuous activations (depth `2`).**
For any input dimension `k : ℕ`, output dimension `D : ℕ`, continuous activation `σ : ℝ → ℝ`
that does not agree globally with any univariate polynomial, compact set `W ⊆ Fin k → ℝ`,
function `H : (Fin k → ℝ) → (Fin D → ℝ)` continuous on `W`, and `ε > 0`, there exists a
single-hidden-layer (`length = 2`) feedforward neural network `Φ` from `ℝ^k` to `ℝ^D` (with
strictly positive dimensions whenever `0 < k` and `0 < D`) approximating `H` within `ε` in `ℓ^∞`
norm uniformly on `W`. -/
theorem exists_ann_realizeAt_sub_lt_of_not_polynomial
    (k D : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hnp : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      Φ.length = 2 ∧ (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε := by
  let K : Set (EuclideanSpace ℝ (Fin k)) := WithLp.toLp 2 '' W
  have hK : IsCompact K := hW.image (PiLp.continuous_toLp 2 _)
  have hcoord : ∀ i : Fin D, ∃ Φi : ANN, ∃ (hin : Φi.inDim = k) (hout : Φi.outDim = 1),
      Φi.length = 2 ∧ (0 < k → Φi.HasPosDims) ∧
      ∀ x ∈ W, |Φi.realizeAt σ hin hout x 0 - H x i| < ε := fun i ↦ by
    have hHi : ContinuousOn (fun x ↦ H x i) W := (continuous_apply i).comp_continuousOn hH
    obtain ⟨p, hp⟩ := exists_mvPoly_approx_continuousOn hW hHi (half_pos hε)
    obtain ⟨g, hg, hgp⟩ := exists_mem_hypothesisSpace_approx_mvPoly_of_not_polynomial
      hσ hnp hK p (half_pos hε)
    obtain ⟨N, P, hP⟩ := ShallowNetwork.mem_hypothesisSpace_iff_exists_params.mp hg
    refine ⟨ANN.shallowOfParams P, ANN.inDim_shallowOfParams P, ANN.outDim_shallowOfParams P,
      ANN.length_shallowOfParams P, fun hk ↦ ANN.hasPosDims_shallowOfParams hk P, fun x hx ↦ ?_⟩
    rw [ANN.realizeAt_shallowOfParams, hP]
    linarith [abs_sub_le (g (WithLp.toLp 2 x)) (MvPolynomial.eval x p) (H x i),
      hgp (WithLp.toLp 2 x) (Set.mem_image_of_mem _ hx), hp x hx]
  choose Φ hΦin hΦout hΦlen hΦpos hΦapprox using hcoord
  refine ⟨ANN.combineSameLengthScalar 2 k D Φ hΦlen hΦin hΦout,
    ANN.inDim_combineSameLengthScalar Φ hΦlen hΦin hΦout,
    ANN.outDim_combineSameLengthScalar Φ hΦlen hΦin hΦout,
    ANN.length_combineSameLengthScalar (by decide : 1 ≤ 2) Φ hΦlen hΦin hΦout,
    fun hk hD ↦ ANN.hasPosDims_combineSameLengthScalar (by decide : 1 ≤ 2) hk hD Φ hΦlen hΦin
      hΦout (fun i ↦ hΦpos i hk),
    fun x hx ↦ (pi_norm_lt_iff hε).mpr fun i ↦ ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, ANN.realizeAt_combineSameLengthScalar]
  exact hΦapprox i x hx

/-! ### Non-Affine Polynomial Activations -/

section PolynomialActivation

private lemma exists_iteratedDeriv_two_ne_zero_of_contDiff_not_affine {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b) :
    ∃ a₀ : ℝ, iteratedDeriv 2 σ a₀ ≠ 0 := by
  by_contra h
  push Not at h
  have h1_diff : Differentiable ℝ (deriv σ) := by
    rw [← iteratedDeriv_one]
    exact hσ.differentiable_iteratedDeriv 1 (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top 1))
  have h1_const : ∀ t : ℝ, deriv σ t = deriv σ 0 := fun t ↦
    is_const_of_deriv_eq_zero h1_diff
      (fun x ↦ by simpa [iteratedDeriv_succ, iteratedDeriv_one] using h x) t 0
  have h0_diff : Differentiable ℝ (fun y ↦ σ y - deriv σ 0 * y) :=
    (hσ.differentiable (by simp)).fun_sub ((differentiable_const (deriv σ 0)).mul differentiable_id)
  have h0_const : ∀ t : ℝ, σ t - deriv σ 0 * t = σ 0 - deriv σ 0 * 0 := fun t ↦
    is_const_of_deriv_eq_zero h0_diff
      (fun x ↦ by
        have hd : HasDerivAt (fun y ↦ σ y - deriv σ 0 * y) (deriv σ x - deriv σ 0) x := by
          simpa using (hσ.differentiable (by simp) x).hasDerivAt.fun_sub
            ((hasDerivAt_id x).const_mul (deriv σ 0))
        rw [hd.deriv, h1_const x, sub_self]) t 0
  exact hna ⟨deriv σ 0, σ 0, fun t ↦ by linarith [h0_const t]⟩

private def sqApproxNet (a₀ δ d₂ s₀ : ℝ) : ANN :=
  let L₁ : AffineLayer 1 2 := ⟨Matrix.of fun i _ ↦ if i = (0 : Fin 2) then δ else -δ, fun _ ↦ a₀⟩
  let L₂ : AffineLayer 2 1 :=
    ⟨Matrix.of fun _ _ ↦ (δ ^ 2 * d₂)⁻¹, fun _ ↦ -((2 * s₀) / (δ ^ 2 * d₂))⟩
  ANN.mk 1 1 (ANNChain.cons L₁ (ANNChain.single L₂))

private lemma inDim_sqApproxNet (a₀ δ d₂ s₀ : ℝ) : (sqApproxNet a₀ δ d₂ s₀).inDim = 1 := rfl

private lemma outDim_sqApproxNet (a₀ δ d₂ s₀ : ℝ) : (sqApproxNet a₀ δ d₂ s₀).outDim = 1 := rfl

private lemma length_sqApproxNet (a₀ δ d₂ s₀ : ℝ) : (sqApproxNet a₀ δ d₂ s₀).length = 2 := rfl

private lemma hasPosDims_sqApproxNet (a₀ δ d₂ s₀ : ℝ) : (sqApproxNet a₀ δ d₂ s₀).HasPosDims := by
  rw [ANN.hasPosDims_iff]
  intro j hj
  match j with
  | 0 => exact Nat.zero_lt_one
  | 1 =>
    dsimp only [sqApproxNet]
    rw [ANN.dimAt_mk, ANNChain.dimAt_cons_succ, ANNChain.dimAt_zero]
    decide
  | 2 => exact Nat.zero_lt_one
  | _ + 3 => rw [length_sqApproxNet] at hj; omega

private lemma realizeAt_sqApproxNet (a₀ δ d₂ s₀ : ℝ) (σ : ℝ → ℝ) (x : Fin 1 → ℝ) :
    (sqApproxNet a₀ δ d₂ s₀).realizeAt σ (inDim_sqApproxNet a₀ δ d₂ s₀)
        (outDim_sqApproxNet a₀ δ d₂ s₀) x 0 =
      (σ (a₀ + δ * x 0) + σ (a₀ - δ * x 0) - 2 * s₀) / (δ ^ 2 * d₂) := by
  rw [ANN.realizeAt_apply]
  dsimp only [sqApproxNet]
  simp only [ANN.realize_mk, ANNChain.realize_cons, ANNChain.realize_single, AffineLayer.eval_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.of_apply, Pi.add_apply,
    multidimAct_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff, neg_mul,
    castVec_rfl]
  rw [add_comm (δ * x 0) a₀, show -(δ * x 0) + a₀ = a₀ - δ * x 0 by ring]
  ring

private lemma taylor_order_two_remainder {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    {a₀ M : ℝ} (hM : ∀ ξ ∈ Icc (a₀ - 1) (a₀ + 1), |iteratedDeriv 3 σ ξ| ≤ M)
    {h : ℝ} (hh : |h| ≤ 1) :
    ∃ r : ℝ, σ (a₀ + h) = σ a₀ + deriv σ a₀ * h + iteratedDeriv 2 σ a₀ * h ^ 2 / 2 + r ∧
      |r| ≤ M * |h| ^ 3 / 6 := by
  rcases eq_or_ne h 0 with rfl | hh0
  · exact ⟨0, by simp, by simp⟩
  · have hne : a₀ ≠ a₀ + h := fun heq ↦ hh0 (by linarith)
    obtain ⟨ξ, hξ, hξeq⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (f := σ) (n := 2) hne
      (hσ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn
    have hteq : taylorWithinEval σ 2 (uIcc a₀ (a₀ + h)) a₀ (a₀ + h) =
        σ a₀ + deriv σ a₀ * h + iteratedDeriv 2 σ a₀ * h ^ 2 / 2 := by
      rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      have hu := uniqueDiffOn_uIcc hne
      have hid {n : ℕ} : iteratedDerivWithin n σ (uIcc a₀ (a₀ + h)) a₀ = iteratedDeriv n σ a₀ :=
        iteratedDerivWithin_eq_iteratedDeriv hu
          (hσ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt left_mem_uIcc
      rw [hid (n := 0), hid (n := 1), hid (n := 2), iteratedDeriv_zero, iteratedDeriv_one]
      simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, smul_eq_mul, one_mul,
        mul_one, add_sub_cancel_left, Nat.factorial_one, pow_one, Nat.factorial_two,
        Nat.cast_ofNat]
      ring
    rw [hteq] at hξeq
    refine ⟨σ (a₀ + h) - (σ a₀ + deriv σ a₀ * h + iteratedDeriv 2 σ a₀ * h ^ 2 / 2), by ring, ?_⟩
    rw [hξeq, add_sub_cancel_left]
    have hξ_mem : ξ ∈ Icc (a₀ - 1) (a₀ + 1) := by
      have h1 : a₀ - 1 ≤ min a₀ (a₀ + h) := le_min (by linarith) (by linarith [abs_le.mp hh])
      have h2 : max a₀ (a₀ + h) ≤ a₀ + 1 := max_le (by linarith) (by linarith [abs_le.mp hh])
      exact ⟨h1.trans hξ.1.le, hξ.2.le.trans h2⟩
    have hderiv_bd : |iteratedDeriv 3 σ ξ| ≤ M := hM ξ hξ_mem
    rw [abs_div, abs_mul, abs_pow, Nat.abs_cast, show (Nat.factorial 3 : ℝ) = 6 by norm_num]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hderiv_bd (by positivity))
      (by norm_num)

private lemma exists_sqApprox_sub_lt {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧
      ∀ t : ℝ, |t| ≤ R → |Φ.realizeAt σ hin hout ![t] 0 - t ^ 2| < ε := by
  -- Step 1: Pick a₀ with nonzero second derivative and bound σ''' on [a₀ - 1, a₀ + 1].
  obtain ⟨a₀, hd₂⟩ := exists_iteratedDeriv_two_ne_zero_of_contDiff_not_affine hσ hna
  set d₂ := iteratedDeriv 2 σ a₀
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hσ.continuous_iteratedDeriv 3 (WithTop.coe_le_coe.mpr le_top)).continuousOn
      (s := Icc (a₀ - 1) (a₀ + 1)))
  set M := max M₀ 0; set R₁ := max R 1
  have hM : 0 ≤ M := le_max_right M₀ 0
  have hM_bd : ∀ ξ ∈ Icc (a₀ - 1) (a₀ + 1), |iteratedDeriv 3 σ ξ| ≤ M := fun ξ hξ ↦
    le_trans (by simpa [Real.norm_eq_abs] using hM₀ ξ hξ) (le_max_left M₀ 0)
  -- Step 2: Choose step scale δ so δ * |t| ≤ 1 and the Taylor remainder error is < ε.
  set δ := min (1 / (R₁ + 1)) (ε * |d₂| / (M * R₁ ^ 3 + 1))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity [abs_pos.mpr hd₂])
  have hδ_le : δ * R₁ ≤ 1 := by
    calc δ * R₁ ≤ (1 / (R₁ + 1)) * R₁ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by linarith [le_max_right R 1])
      _ ≤ 1 := by
          rw [one_div_mul_eq_div]
          exact (div_le_one (by linarith [le_max_right R 1])).mpr (by linarith [le_max_right R 1])
  refine ⟨sqApproxNet a₀ δ d₂ (σ a₀), inDim_sqApproxNet a₀ δ d₂ (σ a₀),
    outDim_sqApproxNet a₀ δ d₂ (σ a₀), length_sqApproxNet a₀ δ d₂ (σ a₀),
    hasPosDims_sqApproxNet a₀ δ d₂ (σ a₀), fun t ht ↦ ?_⟩
  -- Step 3: Cancel odd terms in the centered second difference and bound the cubic remainder.
  rw [realizeAt_sqApproxNet]
  have ht₁ : |t| ≤ R₁ := ht.trans (le_max_left R 1)
  have hdt : |δ * t| ≤ 1 := by
    rw [abs_mul, abs_of_pos hδ]; exact (mul_le_mul_of_nonneg_left ht₁ hδ.le).trans hδ_le
  obtain ⟨r₁, hr₁eq, hr₁bd⟩ := taylor_order_two_remainder hσ hM_bd hdt
  obtain ⟨r₂, hr₂eq, hr₂bd⟩ :=
    taylor_order_two_remainder hσ hM_bd (h := -(δ * t)) (by simpa [abs_neg] using hdt)
  have hr₂eq' : σ (a₀ - δ * t) =
      σ a₀ + deriv σ a₀ * (-(δ * t)) + d₂ * (-(δ * t)) ^ 2 / 2 + r₂ := by
    simpa [sub_eq_add_neg] using hr₂eq
  have hquot : (σ (a₀ + δ * t) + σ (a₀ - δ * t) - 2 * σ a₀) / (δ ^ 2 * d₂) - t ^ 2 =
      (r₁ + r₂) / (δ ^ 2 * d₂) := by
    rw [hr₁eq, hr₂eq']; field_simp [hδ.ne', hd₂]; ring
  have hrem_sum : |r₁ + r₂| ≤ M * (δ * |t|) ^ 3 / 3 := by
    have h1 : |r₁| ≤ M * (δ * |t|) ^ 3 / 6 := by simpa [abs_mul, abs_of_pos hδ] using hr₁bd
    have h2 : |r₂| ≤ M * (δ * |t|) ^ 3 / 6 := by
      simpa [abs_neg, abs_mul, abs_of_pos hδ] using hr₂bd
    linarith [abs_add_le r₁ r₂]
  change |(σ (a₀ + δ * t) + σ (a₀ - δ * t) - 2 * σ a₀) / (δ ^ 2 * d₂) - t ^ 2| < ε
  rw [hquot, abs_div, abs_mul, abs_pow, abs_of_pos hδ]
  calc |r₁ + r₂| / (δ ^ 2 * |d₂|)
      ≤ (M * (δ * |t|) ^ 3 / 3) / (δ ^ 2 * |d₂|) :=
        div_le_div_of_nonneg_right hrem_sum (by positivity)
    _ = M * |t| ^ 3 * δ / (3 * |d₂|) := by field_simp [hδ.ne', hd₂]
    _ ≤ M * R₁ ^ 3 * δ / (3 * |d₂|) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg t) ht₁ 3) hM) hδ.le) (by positivity)
    _ ≤ M * R₁ ^ 3 * (ε * |d₂| / (M * R₁ ^ 3 + 1)) / (3 * |d₂|) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity))
          (by positivity)
    _ < ε := by
        have hd_pos : 0 < |d₂| := abs_pos.mpr hd₂
        have hfrac : M * R₁ ^ 3 * (ε * |d₂| / (M * R₁ ^ 3 + 1)) / (3 * |d₂|) =
            (M * R₁ ^ 3 / (M * R₁ ^ 3 + 1)) * (ε / 3) := by field_simp [hd_pos.ne']
        rw [hfrac]
        have h1 : M * R₁ ^ 3 / (M * R₁ ^ 3 + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (lt_add_one _).le
        linarith [mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ ε / 3)]

private lemma exists_mulApprox_sub_lt {σ : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b) (R : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = 2) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧
      ∀ u v : ℝ, |u| ≤ R → |v| ≤ R → |Φ.realizeAt σ hin hout ![u, v] 0 - u * v| < ε := by
  -- Step 1: Approximate squaring on [-2 * max R 0, 2 * max R 0] within 2 * ε.
  obtain ⟨Φsq, hinSq, houtSq, hlenSq, hposSq, happroxSq⟩ :=
    exists_sqApprox_sub_lt hσ hna (2 * max R 0) (by positivity : 0 < 2 * ε)
  let Φsq₁ : ANN := ANN.mk 1 1 (Φsq.chain.cast hinSq houtSq)
  have hlen₁ : Φsq₁.length = 2 := by
    change Φsq.chain.length = 2 at hlenSq
    rw [ANN.length_mk, ANNChain.length_cast, hlenSq]
  have hpos₁ : Φsq₁.HasPosDims := by
    rw [ANN.hasPosDims_mk, ANNChain.hasPosDims_cast]; exact hposSq
  have hreal₁ : ∀ t : ℝ, Φsq₁.realize σ ![t] 0 = Φsq.realizeAt σ hinSq houtSq ![t] 0 := fun t ↦ by
    rw [ANN.realize_mk, ANNChain.realize_cast, ANN.realizeAt_def]
    rfl
  -- Step 2: Assemble B ∘ (Φsq₁ ‖ Φsq₁) ∘ A realizing (Φsq(u+v) - Φsq(u-v)) / 4.
  let A : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = (0 : Fin 2) then 1 else if j = 0 then 1 else -1
  let B : Matrix (Fin 1) (Fin 2) ℝ :=
    Matrix.of fun _ j ↦ if j = (0 : Fin 2) then (4⁻¹ : ℝ) else -(4⁻¹ : ℝ)
  let par := Φsq₁.parallel₂ Φsq₁ rfl
  let mid := par.comp (ANN.matrixANN A) (by rw [ANN.inDim_parallel₂, ANN.outDim_matrixANN]; rfl)
  let Φ : ANN := (ANN.matrixANN B).comp mid
    (by rw [ANN.inDim_matrixANN, ANN.outDim_comp, ANN.outDim_parallel₂]; rfl)
  have hinΦ : Φ.inDim = 2 := rfl
  have houtΦ : Φ.outDim = 1 := rfl
  refine ⟨Φ, hinΦ, houtΦ, ?_, ?_, fun u v hu hv ↦ ?_⟩
  · dsimp only [Φ, mid]
    rw [ANN.length_comp, ANN.length_matrixANN, ANN.length_comp, ANN.length_parallel₂,
      ANN.length_matrixANN, hlen₁]
  · refine ANN.hasPosDims_comp _ ((ANN.hasPosDims_matrixANN B).mpr ⟨by decide, by decide⟩)
      (ANN.hasPosDims_comp _ (ANN.hasPosDims_parallel₂ _ hpos₁)
        ((ANN.hasPosDims_matrixANN A).mpr ⟨by decide, by decide⟩))
  · -- Step 3: Evaluate Φ on ![u, v] and bound polarization error against u * v.
    have hA_raw : A.mulVec ![u, v] = Fin.append ![u + v] ![u - v] := by
      ext i; fin_cases i
      · change (A.mulVec ![u, v]) 0 = (Fin.append ![u + v] ![u - v]) (Fin.castAdd 1 0)
        rw [Fin.append_left]; simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · change (A.mulVec ![u, v]) 1 = (Fin.append ![u + v] ![u - v]) (Fin.natAdd 1 0)
        rw [Fin.append_right]
        simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
          Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, neg_mul]
        ring
    have hA : (ANN.matrixANN A).realizeAt σ (ANN.inDim_matrixANN A) (ANN.outDim_matrixANN A)
        ![u, v] = Fin.append ![u + v] ![u - v] := by
      change (ANN.matrixANN A).realize σ ![u, v] = _
      rw [ANN.realize_matrixANN]
      exact hA_raw
    have heval : Φ.realizeAt σ hinΦ houtΦ ![u, v] 0 =
        (Φsq.realizeAt σ hinSq houtSq ![u + v] 0 -
          Φsq.realizeAt σ hinSq houtSq ![u - v] 0) / 4 := by
      have h1 := ANN.realizeAt_comp (ANN.matrixANN B) mid
        (by rw [ANN.inDim_matrixANN, ANN.outDim_comp, ANN.outDim_parallel₂]; rfl) σ
        (ANN.inDim_matrixANN A) (by rw [ANN.outDim_comp, ANN.outDim_parallel₂]; rfl)
        (ANN.inDim_matrixANN B) (ANN.outDim_matrixANN B) ![u, v]
      have h2 := ANN.realizeAt_comp par (ANN.matrixANN A)
        (by rw [ANN.inDim_parallel₂, ANN.outDim_matrixANN]; rfl) σ
        (ANN.inDim_matrixANN A) (ANN.outDim_matrixANN A)
        (by rw [ANN.inDim_parallel₂]; rfl) (by rw [ANN.outDim_parallel₂]) ![u, v]
      have hpar : par.realizeAt σ (by rw [ANN.inDim_parallel₂])
          (by rw [ANN.outDim_parallel₂]) (Fin.append ![u + v] ![u - v]) =
          Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v]) :=
        ANN.realize_parallel₂ Φsq₁ Φsq₁ rfl σ ![u + v] ![u - v]
      have hfull : Φ.realizeAt σ hinΦ houtΦ ![u, v] =
          (ANN.matrixANN B).realizeAt σ (ANN.inDim_matrixANN B) (ANN.outDim_matrixANN B)
            (Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v])) := by
        change ((ANN.matrixANN B).comp mid _).realizeAt σ _ _ ![u, v] = _
        rw [h1]
        change (ANN.matrixANN B).realizeAt σ _ _ (mid.realizeAt σ _ _ ![u, v]) = _
        rw [h2, hA, hpar]
      have hB_vec : (ANN.matrixANN B).realizeAt σ (ANN.inDim_matrixANN B) (ANN.outDim_matrixANN B)
          (Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v])) =
          B.mulVec (Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v])) := by
        change (ANN.matrixANN B).realize σ
          (Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v])) = _
        rw [ANN.realize_matrixANN]
      rw [hfull, hB_vec]
      simp only [B, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Fin.isValue,
        ↓reduceIte, Fin.one_eq_zero_iff, Nat.reduceEqDiff]
      have h0 : Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v]) 0 =
          Φsq₁.realize σ ![u + v] 0 := Fin.append_left _ _ 0
      have h1' : Fin.append (Φsq₁.realize σ ![u + v]) (Φsq₁.realize σ ![u - v]) 1 =
          Φsq₁.realize σ ![u - v] 0 := Fin.append_right _ _ 0
      rw [h0, h1', hreal₁, hreal₁]
      ring
    rw [heval]
    have hpol : u * v = ((u + v) ^ 2 - (u - v) ^ 2) / 4 := by ring
    have huR : |u| ≤ max R 0 := hu.trans (le_max_left R 0)
    have hvR : |v| ≤ max R 0 := hv.trans (le_max_left R 0)
    have h1 := happroxSq (u + v) ((abs_add_le u v).trans (by linarith))
    have h2 := happroxSq (u - v) ((abs_sub u v).trans (by linarith))
    rw [hpol, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htri : |(Φsq.realizeAt σ hinSq houtSq ![u + v] 0 -
        Φsq.realizeAt σ hinSq houtSq ![u - v] 0) - ((u + v) ^ 2 - (u - v) ^ 2)| ≤
        |Φsq.realizeAt σ hinSq houtSq ![u + v] 0 - (u + v) ^ 2| +
          |Φsq.realizeAt σ hinSq houtSq ![u - v] 0 - (u - v) ^ 2| := by
      rw [show (Φsq.realizeAt σ hinSq houtSq ![u + v] 0 -
          Φsq.realizeAt σ hinSq houtSq ![u - v] 0) - ((u + v) ^ 2 - (u - v) ^ 2) =
          (Φsq.realizeAt σ hinSq houtSq ![u + v] 0 - (u + v) ^ 2) -
            (Φsq.realizeAt σ hinSq houtSq ![u - v] 0 - (u - v) ^ 2) by ring]
      exact abs_sub _ _
    linarith

private lemma exists_ann_realizeAt_sub_mvPoly_lt_of_polynomial (k : ℕ) {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ ∞ σ) (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W) (p : MvPolynomial (Fin k) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = 1),
      (0 < k → Φ.HasPosDims) ∧
      ∀ x ∈ W, |Φ.realizeAt σ hin hout x 0 - MvPolynomial.eval x p| < ε := by
  induction p using MvPolynomial.induction_on generalizing ε with
  | C a =>
    refine ⟨ANN.affineANN (0 : Matrix (Fin 1) (Fin k) ℝ) (fun _ ↦ a),
      ANN.inDim_affineANN _ _, ANN.outDim_affineANN _ _,
      fun hk ↦ (ANN.hasPosDims_affineANN _ _).mpr ⟨hk, Nat.zero_lt_one⟩, fun x _ ↦ ?_⟩
    have hval : (ANN.affineANN (0 : Matrix (Fin 1) (Fin k) ℝ) (fun _ ↦ a)).realizeAt σ
        (ANN.inDim_affineANN _ _) (ANN.outDim_affineANN _ _) x = (fun _ : Fin 1 ↦ a) := by
      change (ANN.affineANN (0 : Matrix (Fin 1) (Fin k) ℝ) (fun _ ↦ a)).realize σ x = _
      rw [ANN.realize_affineANN, Matrix.zero_mulVec, zero_add]
    rw [hval, MvPolynomial.eval_C, sub_self, abs_zero]
    exact hε
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨Φ₁, hin₁, hout₁, hpos₁, h1⟩ := ih₁ (by positivity : 0 < ε / 4)
    obtain ⟨Φ₂, hin₂, hout₂, hpos₂, h2⟩ := ih₂ (by positivity : 0 < ε / 4)
    let L := max Φ₁.length Φ₂.length
    have hK₁ : IsCompact (castVec hin₁ '' W) := hW.image (continuous_castVec hin₁)
    have hK₂ : IsCompact (castVec hin₂ '' W) := hW.image (continuous_castVec hin₂)
    obtain ⟨Ψ₁, hinΨ₁, houtΨ₁, hlenΨ₁, hposΨ₁, hpad₁⟩ :=
      ANN.exists_padToLength_sub_lt hσ.continuous hdiff Φ₁ (L := L) (le_max_left _ _) hK₁
        (by positivity : 0 < ε / 4)
    obtain ⟨Ψ₂, hinΨ₂, houtΨ₂, hlenΨ₂, hposΨ₂, hpad₂⟩ :=
      ANN.exists_padToLength_sub_lt hσ.continuous hdiff Φ₂ (L := L) (le_max_right _ _) hK₂
        (by positivity : 0 < ε / 4)
    let fam : Fin 2 → ANN := fun i ↦ if i = 0 then Ψ₁ else Ψ₂
    have hfam_len : ∀ i, (fam i).length = L := fun i ↦ by fin_cases i <;> simp [fam, hlenΨ₁, hlenΨ₂]
    have hfam_in : ∀ i, (fam i).inDim = k := fun i ↦ by
      fin_cases i <;> [exact hinΨ₁.trans hin₁; exact hinΨ₂.trans hin₂]
    have hfam_out : ∀ i, (fam i).outDim = 1 := fun i ↦ by
      fin_cases i <;> [exact houtΨ₁.trans hout₁; exact houtΨ₂.trans hout₂]
    refine ⟨ANN.sumSameLength L 1 k fam hfam_len hfam_in hfam_out, rfl, rfl, fun hk ↦ ?_,
      fun x hx ↦ ?_⟩
    · refine ANN.hasPosDims_sumSameLength L 1 k fam hfam_len hfam_in hfam_out (by decide) fun i ↦ ?_
      fin_cases i <;> [exact hposΨ₁ (hpos₁ hk); exact hposΨ₂ (hpos₂ hk)]
    · rw [ANN.realizeAt_sumSameLength L 1 k fam hfam_len hfam_in hfam_out σ rfl rfl x,
        Finset.sum_apply, Fin.sum_univ_two, map_add]
      have hn1 : |Ψ₁.realizeAt σ (hinΨ₁.trans hin₁) (houtΨ₁.trans hout₁) x 0 -
          Φ₁.realizeAt σ hin₁ hout₁ x 0| < ε / 4 := by
        simpa [Real.norm_eq_abs, ANN.realizeAt_apply] using
          (norm_le_pi_norm (Ψ₁.realizeAt σ hinΨ₁ houtΨ₁ (castVec hin₁ x) -
            Φ₁.realize σ (castVec hin₁ x)) (Fin.cast hout₁.symm 0)).trans_lt
            (hpad₁ (castVec hin₁ x) (Set.mem_image_of_mem _ hx))
      have hn2 : |Ψ₂.realizeAt σ (hinΨ₂.trans hin₂) (houtΨ₂.trans hout₂) x 0 -
          Φ₂.realizeAt σ hin₂ hout₂ x 0| < ε / 4 := by
        simpa [Real.norm_eq_abs, ANN.realizeAt_apply] using
          (norm_le_pi_norm (Ψ₂.realizeAt σ hinΨ₂ houtΨ₂ (castVec hin₂ x) -
            Φ₂.realize σ (castVec hin₂ x)) (Fin.cast hout₂.symm 0)).trans_lt
            (hpad₂ (castVec hin₂ x) (Set.mem_image_of_mem _ hx))
      have hq1 : |(fam 0).realizeAt σ (hfam_in 0) (hfam_out 0) x 0 -
          MvPolynomial.eval x p₁| < ε / 2 := by
        change |Ψ₁.realizeAt σ (hinΨ₁.trans hin₁) (houtΨ₁.trans hout₁) x 0 -
          MvPolynomial.eval x p₁| < ε / 2
        linarith [abs_sub_le (Ψ₁.realizeAt σ (hinΨ₁.trans hin₁) (houtΨ₁.trans hout₁) x 0)
          (Φ₁.realizeAt σ hin₁ hout₁ x 0) (MvPolynomial.eval x p₁), hn1, h1 x hx]
      have hq2 : |(fam 1).realizeAt σ (hfam_in 1) (hfam_out 1) x 0 -
          MvPolynomial.eval x p₂| < ε / 2 := by
        change |Ψ₂.realizeAt σ (hinΨ₂.trans hin₂) (houtΨ₂.trans hout₂) x 0 -
          MvPolynomial.eval x p₂| < ε / 2
        linarith [abs_sub_le (Ψ₂.realizeAt σ (hinΨ₂.trans hin₂) (houtΨ₂.trans hout₂) x 0)
          (Φ₂.realizeAt σ hin₂ hout₂ x 0) (MvPolynomial.eval x p₂), hn2, h2 x hx]
      have hsum_abs := abs_add_le
        ((fam 0).realizeAt σ (hfam_in 0) (hfam_out 0) x 0 - MvPolynomial.eval x p₁)
        ((fam 1).realizeAt σ (hfam_in 1) (hfam_out 1) x 0 - MvPolynomial.eval x p₂)
      have heq_sum : ((fam 0).realizeAt σ (hfam_in 0) (hfam_out 0) x 0 +
          (fam 1).realizeAt σ (hfam_in 1) (hfam_out 1) x 0) -
          (MvPolynomial.eval x p₁ + MvPolynomial.eval x p₂) =
          ((fam 0).realizeAt σ (hfam_in 0) (hfam_out 0) x 0 - MvPolynomial.eval x p₁) +
          ((fam 1).realizeAt σ (hfam_in 1) (hfam_out 1) x 0 - MvPolynomial.eval x p₂) := by ring
      rw [heq_sum]
      linarith
  | mul_X p i ih =>
    -- Step 1: Bound p and x_i on W and choose sub-tolerances δ₁, δ₂.
    obtain ⟨Mp, hMp⟩ := hW.exists_bound_of_continuousOn (continuous_mvPoly_eval k p).continuousOn
    obtain ⟨Mx, hMx⟩ := hW.exists_bound_of_continuousOn (continuous_apply i).continuousOn
    set Mp' := max Mp 0; set Mx' := max Mx 0
    set δ₁ := min 1 (ε / (3 * (Mx' + 1))); set δ₂ := min 1 (ε / (3 * (Mp' + 1)))
    have hδ₁ : 0 < δ₁ := lt_min one_pos (by positivity)
    have hδ₂ : 0 < δ₂ := lt_min one_pos (by positivity)
    -- Step 2: Approximate p by Φp, pad coordinate projection X_i to depth Φp.length, and multiply.
    obtain ⟨Φp, hinp, houtp, hposp, hpapprox⟩ := ih hδ₁
    let coordMat : Matrix (Fin 1) (Fin k) ℝ := Matrix.of fun _ j ↦ if j = i then 1 else 0
    let Xnet : ANN := ANN.matrixANN coordMat
    have hXlen : Xnet.length ≤ Φp.length := by rw [ANN.length_matrixANN]; exact Φp.one_le_length
    obtain ⟨Ψi, hinΨi, houtΨi, hlenΨi, hposΨi, hXapprox⟩ :=
      ANN.exists_padToLength_sub_lt hσ.continuous hdiff Xnet hXlen hW hδ₂
    set B := max (Mp' + 1) (Mx' + 1)
    obtain ⟨Φmul, hinMul, houtMul, _, hposMul, hmulApprox⟩ :=
      exists_mulApprox_sub_lt hσ hna B (by positivity : 0 < ε / 3)
    let fam : Fin 2 → ANN := fun q ↦ if q = 0 then Φp else Ψi
    have hfam_len : ∀ q, (fam q).length = Φp.length := fun q ↦ by
      fin_cases q <;> simp [fam, hlenΨi]
    have hfam_in : ∀ q, (fam q).inDim = k := fun q ↦ by
      fin_cases q <;> [exact hinp; exact hinΨi]
    have hfam_out : ∀ q, (fam q).outDim = 1 := fun q ↦ by
      fin_cases q <;> [exact houtp; exact houtΨi]
    let pair := ANN.combineSameLengthScalar Φp.length k 2 fam hfam_len hfam_in hfam_out
    let Φ := Φmul.comp pair (by rw [hinMul, ANN.outDim_combineSameLengthScalar])
    refine ⟨Φ, ANN.inDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out, houtMul,
      fun hk ↦ ?_, fun x hx ↦ ?_⟩
    · refine ANN.hasPosDims_comp _ hposMul (ANN.hasPosDims_combineSameLengthScalar
        Φp.one_le_length hk (by decide) fam hfam_len hfam_in hfam_out fun q ↦ ?_)
      fin_cases q
      · exact hposp hk
      · exact hposΨi ((ANN.hasPosDims_matrixANN coordMat).mpr ⟨hk, Nat.zero_lt_one⟩)
    · -- Step 3: Split |Φmul(u, v) - eval x p * x i| into multiplication, p, and coordinate errors.
      set u := Φp.realizeAt σ hinp houtp x 0
      set v := Ψi.realizeAt σ hinΨi (houtΨi.trans (ANN.outDim_matrixANN coordMat)) x 0
      have hpair_eq :
          pair.realizeAt σ (ANN.inDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out)
          (ANN.outDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out) x = ![u, v] := by
        ext q; fin_cases q
        · exact ANN.realizeAt_combineSameLengthScalar fam hfam_len hfam_in hfam_out σ x 0
        · exact ANN.realizeAt_combineSameLengthScalar fam hfam_len hfam_in hfam_out σ x 1
      have hΦeval : Φ.realizeAt σ (ANN.inDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out)
          houtMul x 0 = Φmul.realizeAt σ hinMul houtMul ![u, v] 0 := by
        have hc := ANN.realizeAt_comp Φmul pair
          (by rw [hinMul, ANN.outDim_combineSameLengthScalar]) σ
          (ANN.inDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out)
          (ANN.outDim_combineSameLengthScalar fam hfam_len hfam_in hfam_out) hinMul houtMul x
        change (Φmul.comp pair _).realizeAt σ _ _ x 0 = _
        rw [hc, hpair_eq]
      have hXp : |v - x i| < δ₂ := by
        have hxnet_at : Xnet.realizeAt σ (ANN.inDim_matrixANN coordMat)
            (ANN.outDim_matrixANN coordMat) x = coordMat.mulVec x := by
          change (ANN.matrixANN coordMat).realize σ x = _
          rw [ANN.realize_matrixANN]
        have hxnet : Xnet.realizeAt σ (ANN.inDim_matrixANN coordMat)
            (ANN.outDim_matrixANN coordMat) x 0 = x i := by
          rw [hxnet_at]; simp [coordMat, Matrix.mulVec, dotProduct]
        have hle := (norm_le_pi_norm (Ψi.realizeAt σ hinΨi houtΨi x - Xnet.realize σ x)
          (Fin.cast (ANN.outDim_matrixANN coordMat).symm 0)).trans_lt (hXapprox x hx)
        have hsub_eq : (Ψi.realizeAt σ hinΨi houtΨi x - Xnet.realize σ x)
            (Fin.cast (ANN.outDim_matrixANN coordMat).symm 0) = v - x i := by
          change Ψi.realizeAt σ hinΨi houtΨi x (Fin.cast (ANN.outDim_matrixANN coordMat).symm 0) -
            Xnet.realizeAt σ (ANN.inDim_matrixANN coordMat) (ANN.outDim_matrixANN coordMat) x 0 =
            v - x i
          rw [hxnet]; rfl
        simpa [Real.norm_eq_abs, hsub_eq] using hle
      have hpp : |u - MvPolynomial.eval x p| < δ₁ := hpapprox x hx
      have hp_le : |MvPolynomial.eval x p| ≤ Mp' :=
        le_trans (by simpa [Real.norm_eq_abs] using hMp x hx) (le_max_left Mp 0)
      have hx_le : |x i| ≤ Mx' :=
        le_trans (by simpa [Real.norm_eq_abs] using hMx x hx) (le_max_left Mx 0)
      have hu_bd : |u| ≤ B := by
        have h1 : |u| ≤ |u - MvPolynomial.eval x p| + |MvPolynomial.eval x p| := by
          simpa using abs_sub_le u (MvPolynomial.eval x p) 0
        linarith [hpp, min_le_left 1 (ε / (3 * (Mx' + 1))), le_max_left (Mp' + 1) (Mx' + 1)]
      have hv_le : |v| ≤ Mx' + 1 := by
        have h1 : |v| ≤ |v - x i| + |x i| := by simpa using abs_sub_le v (x i) 0
        linarith [h1, hXp, min_le_left 1 (ε / (3 * (Mp' + 1)))]
      have hmul := hmulApprox u v hu_bd (hv_le.trans (le_max_right (Mp' + 1) (Mx' + 1)))
      have h1 : δ₁ * (Mx' + 1) ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq
          (by field_simp [(by positivity : Mx' + 1 ≠ 0)])
      have h2 : Mp' * δ₂ ≤ ε / 3 :=
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans
          ((mul_le_mul_of_nonneg_right (lt_add_one Mp').le (by positivity)).trans_eq
            (by field_simp [(by positivity : Mp' + 1 ≠ 0)]))
      have htri : |Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - MvPolynomial.eval x p * x i| ≤
          |Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - u * v| +
            |u - MvPolynomial.eval x p| * |v| + |MvPolynomial.eval x p| * |v - x i| := by
        have ha := abs_add_le ((Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - u * v) +
          (u - MvPolynomial.eval x p) * v) (MvPolynomial.eval x p * (v - x i))
        have hb := abs_add_le (Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - u * v)
          ((u - MvPolynomial.eval x p) * v)
        rw [show ((Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - u * v) +
          (u - MvPolynomial.eval x p) * v) + MvPolynomial.eval x p * (v - x i) =
          Φmul.realizeAt σ hinMul houtMul ![u, v] 0 - MvPolynomial.eval x p * x i by ring] at ha
        rw [abs_mul] at ha hb
        linarith
      have hterm2 : |u - MvPolynomial.eval x p| * |v| < δ₁ * (Mx' + 1) :=
        (mul_le_mul_of_nonneg_left hv_le (abs_nonneg _)).trans_lt
          (mul_lt_mul_of_pos_right hpp (by positivity))
      have hterm3 : |MvPolynomial.eval x p| * |v - x i| ≤ Mp' * δ₂ :=
        mul_le_mul hp_le hXp.le (abs_nonneg _) (by positivity)
      rw [hΦeval, map_mul, MvPolynomial.eval_X]
      linarith

private lemma contDiff_of_eq_poly_eval {σ : ℝ → ℝ} (p : Polynomial ℝ)
    (hp : ∀ t : ℝ, σ t = p.eval t) : ContDiff ℝ ∞ σ := by
  rw [show σ = fun t ↦ p.aeval t from funext fun t ↦ by simpa using hp t]
  exact p.contDiff_aeval ∞

private lemma exists_ann_realizeAt_sub_lt_of_polynomial_with_diff
    (k D : ℕ) {σ : ℝ → ℝ} (hpoly : ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε := by
  obtain ⟨p, hp⟩ := hpoly
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_of_eq_poly_eval p hp
  have hcoord : ∀ i : Fin D, ∃ Φi : ANN, ∃ (hin : Φi.inDim = k) (hout : Φi.outDim = 1),
      (0 < k → Φi.HasPosDims) ∧
      ∀ x ∈ W, |Φi.realizeAt σ hin hout x 0 - H x i| < ε / 2 := fun i ↦ by
    have hHi : ContinuousOn (fun x ↦ H x i) W := (continuous_apply i).comp_continuousOn hH
    obtain ⟨q, hq⟩ := exists_mvPoly_approx_continuousOn hW hHi (by positivity : 0 < ε / 4)
    obtain ⟨Φi, hin, hout, hpos, happrox⟩ :=
      exists_ann_realizeAt_sub_mvPoly_lt_of_polynomial k hσ_cd hna hdiff hW q
        (by positivity : 0 < ε / 4)
    refine ⟨Φi, hin, hout, hpos, fun x hx ↦ ?_⟩
    linarith [abs_sub_le (Φi.realizeAt σ hin hout x 0) (MvPolynomial.eval x q) (H x i),
      happrox x hx, hq x hx]
  choose Φ hΦin hΦout hΦpos hΦapprox using hcoord
  let L := max 1 (Finset.univ.sup fun i : Fin D ↦ (Φ i).length)
  have hL1 : 1 ≤ L := le_max_left _ _
  have hpad : ∀ i : Fin D, ∃ Ψi : ANN, ∃ (hin : Ψi.inDim = k) (hout : Ψi.outDim = 1),
      Ψi.length = L ∧ (0 < k → Ψi.HasPosDims) ∧
      ∀ x ∈ W, |Ψi.realizeAt σ hin hout x 0 - H x i| < ε := fun i ↦ by
    have hle : (Φ i).length ≤ L :=
      le_trans (Finset.le_sup (f := fun j : Fin D ↦ (Φ j).length) (Finset.mem_univ i))
        (le_max_right _ _)
    have hKi : IsCompact (castVec (hΦin i) '' W) := hW.image (continuous_castVec (hΦin i))
    obtain ⟨Ψi, hinΨ, houtΨ, hlenΨ, hposΨ, happroxΨ⟩ :=
      ANN.exists_padToLength_sub_lt hσ_cd.continuous hdiff (Φ i) hle hKi (half_pos hε)
    refine ⟨Ψi, hinΨ.trans (hΦin i), houtΨ.trans (hΦout i), hlenΨ,
      fun hk ↦ hposΨ (hΦpos i hk), fun x hx ↦ ?_⟩
    have hle' := (norm_le_pi_norm (Ψi.realizeAt σ hinΨ houtΨ (castVec (hΦin i) x) -
      (Φ i).realize σ (castVec (hΦin i) x)) (Fin.cast (hΦout i).symm 0)).trans_lt
      (happroxΨ (castVec (hΦin i) x) (Set.mem_image_of_mem _ hx))
    have hdiff_i : |Ψi.realizeAt σ (hinΨ.trans (hΦin i)) (houtΨ.trans (hΦout i)) x 0 -
        (Φ i).realizeAt σ (hΦin i) (hΦout i) x 0| < ε / 2 := by
      simpa [Real.norm_eq_abs, ANN.realizeAt_apply] using hle'
    linarith [abs_sub_le
      (Ψi.realizeAt σ (hinΨ.trans (hΦin i)) (houtΨ.trans (hΦout i)) x 0)
      ((Φ i).realizeAt σ (hΦin i) (hΦout i) x 0) (H x i), hΦapprox i x hx]
  choose Ψ hΨin hΨout hΨlen hΨpos hΨapprox using hpad
  refine ⟨ANN.combineSameLengthScalar L k D Ψ hΨlen hΨin hΨout,
    ANN.inDim_combineSameLengthScalar Ψ hΨlen hΨin hΨout,
    ANN.outDim_combineSameLengthScalar Ψ hΨlen hΨin hΨout,
    fun hk hD ↦ ANN.hasPosDims_combineSameLengthScalar hL1 hk hD Ψ hΨlen hΨin hΨout
      (fun i ↦ hΨpos i hk),
    fun x hx ↦ (pi_norm_lt_iff hε).mpr fun i ↦ ?_⟩
  rw [Pi.sub_apply, Real.norm_eq_abs, ANN.realizeAt_combineSameLengthScalar]
  exact hΨapprox i x hx

/-- **Universal Approximation Theorem for non-affine polynomial activations.** For any input
dimension `k : ℕ`, output dimension `D : ℕ`, polynomial activation `σ = p.eval` that is
non-affine (`¬ ∃ a b, ∀ t, σ t = a * t + b`), compact set `W ⊆ Fin k → ℝ`, function
`H : (Fin k → ℝ) → (Fin D → ℝ)` continuous on `W`, and `ε > 0`, there exists a feedforward
neural network `Φ` from `ℝ^k` to `ℝ^D` (with strictly positive layer dimensions whenever
`0 < k` and `0 < D`) approximating `H` within `ε` in `ℓ^∞` norm uniformly on `W`. -/
theorem exists_ann_realizeAt_sub_lt_of_polynomial
    (k D : ℕ) {σ : ℝ → ℝ} (hpoly : ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε := by
  obtain ⟨p, hp⟩ := hpoly
  have hσ_cd : ContDiff ℝ ∞ σ := contDiff_of_eq_poly_eval p hp
  have hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0 := by
    by_contra hc; push Not at hc
    have h0 : ∀ x : ℝ, deriv σ x = 0 := fun x ↦ hc x (hσ_cd.differentiable (by simp) x)
    have hconst := is_const_of_deriv_eq_zero (hσ_cd.differentiable (by simp)) h0
    exact hna ⟨0, σ 0, fun t ↦ by simpa using hconst t 0⟩
  exact exists_ann_realizeAt_sub_lt_of_polynomial_with_diff k D ⟨p, hp⟩ hna hdiff hW hH hε

end PolynomialActivation

/-! ### General Universal Approximation Theorems and Sharpness Witnesses -/

section MainTheorems

/-- **Universal Approximation Theorem (general non-affine continuous activations).** For any input
dimension `k : ℕ`, output dimension `D : ℕ`, continuous non-affine activation `σ : ℝ → ℝ`, compact
set `W ⊆ Fin k → ℝ`, function `H : (Fin k → ℝ) → (Fin D → ℝ)` continuous on `W`, and `ε > 0`,
there exists a feedforward neural network `Φ` from `ℝ^k` to `ℝ^D` (with strictly positive layer
dimensions whenever `0 < k` and `0 < D`) approximating `H` within `ε` in `ℓ^∞` norm uniformly
on `W`. -/
theorem exists_ann_realizeAt_sub_lt_of_not_affine
    (k D : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε := by
  by_cases hpoly : ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t
  · exact exists_ann_realizeAt_sub_lt_of_polynomial k D hpoly hna hW hH hε
  · obtain ⟨Φ, hin, hout, _, hpos, happrox⟩ :=
      exists_ann_realizeAt_sub_lt_of_not_polynomial k D hσ hpoly hW hH hε
    exact ⟨Φ, hin, hout, hpos, happrox⟩

/-- **Universal Approximation Theorem (differentiable-point compatibility wrapper).**
Specialization of `exists_ann_realizeAt_sub_lt_of_not_affine` assuming additionally that `σ` is
differentiable at some point `x₀` with `deriv σ x₀ ≠ 0`. -/
theorem exists_ann_realizeAt_sub_lt_of_isCompact
    (k D : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hdiff : ∃ x₀ : ℝ, DifferentiableAt ℝ σ x₀ ∧ deriv σ x₀ ≠ 0)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε := by
  by_cases hpoly : ∃ p : Polynomial ℝ, ∀ t : ℝ, σ t = p.eval t
  · exact exists_ann_realizeAt_sub_lt_of_polynomial_with_diff k D hpoly hna hdiff hW hH hε
  · obtain ⟨Φ, hin, hout, _, hpos, happrox⟩ :=
      exists_ann_realizeAt_sub_lt_of_not_polynomial k D hσ hpoly hW hH hε
    exact ⟨Φ, hin, hout, hpos, happrox⟩

/-- **Universal Approximation Theorem (Kidger–Lyons regularity compatibility wrapper).**
Specialization of `exists_ann_realizeAt_sub_lt_of_not_affine` assuming additionally that `σ` is
continuously differentiable (`ContDiffAt ℝ 1`) at some point `x₀` with `deriv σ x₀ ≠ 0`. -/
theorem exists_ann_realizeAt_sub_lt_of_contDiffAt
    (k D : ℕ) {σ : ℝ → ℝ} (hσ : Continuous σ)
    (hna : ¬ ∃ a b : ℝ, ∀ t : ℝ, σ t = a * t + b)
    (hcd : ∃ x₀ : ℝ, ContDiffAt ℝ 1 σ x₀ ∧ deriv σ x₀ ≠ 0)
    {W : Set (Fin k → ℝ)} (hW : IsCompact W)
    {H : (Fin k → ℝ) → (Fin D → ℝ)} (hH : ContinuousOn H W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : ANN) (hin : Φ.inDim = k) (hout : Φ.outDim = D),
      (0 < k → 0 < D → Φ.HasPosDims) ∧
      ∀ x ∈ W, ‖Φ.realizeAt σ hin hout x - H x‖ < ε :=
  exists_ann_realizeAt_sub_lt_of_isCompact k D hσ hna
    (let ⟨x₀, hx₀, hd⟩ := hcd; ⟨x₀, hx₀.differentiableAt one_ne_zero, hd⟩) hW hH hε

/-- The rectifier activation `relu` does not agree globally with any univariate polynomial. -/
theorem not_polynomial_relu : ¬ ∃ p : Polynomial ℝ, ∀ t : ℝ, relu t = p.eval t := fun ⟨p, hp⟩ ↦ by
  have hp0 : ∀ n : ℕ, p.eval (-(n : ℝ)) = 0 := fun n ↦ by
    rw [← hp, relu_eq_zero_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
  have hp_zero : p = 0 := by
    classical
    by_contra hne
    let S : Finset ℝ := Finset.image (fun n : ℕ ↦ -(n : ℝ)) (Finset.range (p.natDegree + 1))
    have hsub : S ⊆ p.roots.toFinset := fun z hz ↦ by
      rw [Finset.mem_image] at hz
      obtain ⟨n, _, rfl⟩ := hz
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hp0 n))
    have hcard : S.card = p.natDegree + 1 := by
      rw [Finset.card_image_of_injective _ fun a b hab ↦
        Nat.cast_injective (neg_inj.mp hab), Finset.card_range]
    have hle := (Finset.card_le_card hsub).trans (Multiset.toFinset_card_le p.roots)
    have hroots := Polynomial.card_roots' p
    omega
  have h1 := hp 1
  rw [hp_zero, Polynomial.eval_zero, relu_eq_self_of_nonneg zero_le_one] at h1
  norm_num at h1

/-- The quadratic activation `t ↦ t ^ 2` is not globally affine. -/
theorem not_affine_sq : ¬ ∃ a b : ℝ, ∀ t : ℝ, t ^ 2 = a * t + b := fun ⟨a, b, h⟩ ↦ by
  have h0 := h 0; have h1 := h 1; have hm1 := h (-1)
  linarith

/-- Positive witness: depth-`2` ReLU networks uniformly approximate `t ↦ t ^ 2` on `[0, 1]`
within `1 / 10`. -/
theorem exists_relu_ann_realizeAt_sq_sub_lt :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.length = 2 ∧ Φ.HasPosDims ∧
      ∀ x ∈ Set.pi Set.univ (Function.const (Fin 1) (Set.Icc (0 : ℝ) 1)),
        ‖Φ.realizeAt relu hin hout x - ![x 0 ^ 2]‖ < 1 / 10 := by
  have hW : IsCompact (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hH : Continuous (fun x : Fin 1 → ℝ ↦ ![x 0 ^ 2]) :=
    continuous_pi fun i ↦ by fin_cases i; exact (continuous_apply 0).pow 2
  obtain ⟨Φ, hin, hout, hlen, hpos, happrox⟩ :=
    exists_ann_realizeAt_sub_lt_of_not_polynomial 1 1 continuous_relu not_polynomial_relu
      hW hH.continuousOn (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨Φ, hin, hout, hlen, hpos Nat.zero_lt_one Nat.zero_lt_one, happrox⟩

/-- Positive witness: networks with quadratic activation `t ↦ t ^ 2` uniformly approximate
`t ↦ t ^ 3` on `[0, 1]` within `1 / 10`. -/
theorem exists_sq_ann_realizeAt_cube_sub_lt :
    ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      Φ.HasPosDims ∧
      ∀ x ∈ Set.pi Set.univ (Function.const (Fin 1) (Set.Icc (0 : ℝ) 1)),
        ‖Φ.realizeAt (fun t : ℝ ↦ t ^ 2) hin hout x - ![x 0 ^ 3]‖ < 1 / 10 := by
  have hW : IsCompact (Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hH : Continuous (fun x : Fin 1 → ℝ ↦ ![x 0 ^ 3]) :=
    continuous_pi fun i ↦ by fin_cases i; exact (continuous_apply 0).pow 3
  obtain ⟨Φ, hin, hout, hpos, happrox⟩ :=
    exists_ann_realizeAt_sub_lt_of_not_affine 1 1 (continuous_pow 2) not_affine_sq
      hW hH.continuousOn (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨Φ, hin, hout, hpos Nat.zero_lt_one Nat.zero_lt_one, happrox⟩

private lemma annChain_realize_affine_activation {m n : ℕ} (c : ANNChain m n) (a b : ℝ) :
    ∃ (W : Matrix (Fin n) (Fin m) ℝ) (B : Fin n → ℝ),
      ∀ x : Fin m → ℝ, c.realize (fun t ↦ a * t + b) x = W.mulVec x + B := by
  induction c with
  | single L => exact ⟨L.weight, L.bias, fun x ↦ L.eval_def x⟩
  | cons head tail ih =>
    obtain ⟨Wt, Bt, ht⟩ := ih
    refine ⟨Wt * (a • head.weight), Wt.mulVec (a • head.bias + fun _ ↦ b) + Bt, fun x ↦ ?_⟩
    rw [ANNChain.realize_cons, ht]
    have hact : multidimAct (fun t ↦ a * t + b) (head.eval x) =
        (a • head.weight).mulVec x + (a • head.bias + fun _ ↦ b) := by
      ext i
      simp only [multidimAct_apply, AffineLayer.eval_def, Pi.add_apply, Matrix.smul_mulVec,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hact, Matrix.mulVec_add, Matrix.mulVec_mulVec, add_assoc]

/-- Sharpness counterexample: for any affine activation `σ t = a * t + b`, every feedforward
network realization is globally affine and therefore cannot uniformly approximate `t ↦ t ^ 2`
within `1 / 8` on `[0, 1]`. -/
theorem not_exists_affine_ann_realizeAt_sq_sub_lt (a b : ℝ) :
    ¬ ∃ (Φ : ANN) (hin : Φ.inDim = 1) (hout : Φ.outDim = 1),
      ∀ x ∈ Set.pi Set.univ (Function.const (Fin 1) (Set.Icc (0 : ℝ) 1)),
        ‖Φ.realizeAt (fun t ↦ a * t + b) hin hout x - ![x 0 ^ 2]‖ < 1 / 8 := by
  rintro ⟨Φ, hin, hout, happrox⟩
  obtain ⟨W, B, hreal⟩ := annChain_realize_affine_activation Φ.chain a b
  let α : ℝ := W (Fin.cast hout.symm 0) (Fin.cast hin.symm 0)
  let β : ℝ := B (Fin.cast hout.symm 0)
  have haff : ∀ t : ℝ,
      Φ.realizeAt (fun s ↦ a * s + b) hin hout ![t] 0 = α * t + β := fun t ↦ by
    rw [ANN.realizeAt_apply]
    change Φ.chain.realize (fun s ↦ a * s + b) (castVec hin ![t]) (Fin.cast hout.symm 0) = _
    rw [hreal]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
    have hsum : ∑ j : Fin Φ.inDim, W (Fin.cast hout.symm 0) j * castVec hin ![t] j = α * t := by
      rw [Finset.sum_eq_single (Fin.cast hin.symm 0)]
      · simp [α, castVec_apply]
      · intro j _ hj
        exfalso; apply hj; apply Fin.ext
        have := j.isLt; have := (Fin.cast hin.symm 0).isLt; omega
      · intro h0; exact absurd (Finset.mem_univ _) h0
    rw [hsum]
  have hmem : ∀ t : ℝ, t ∈ Set.Icc (0 : ℝ) 1 →
      (![t] : Fin 1 → ℝ) ∈ Set.pi Set.univ (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) :=
    fun t ht i _ ↦ by fin_cases i; exact ht
  have h0 := (norm_le_pi_norm _ 0).trans_lt (happrox ![0] (hmem 0 ⟨le_rfl, zero_le_one⟩))
  have h12 := (norm_le_pi_norm _ 0).trans_lt
    (happrox ![1 / 2] (hmem (1 / 2) ⟨by norm_num, by norm_num⟩))
  have h1 := (norm_le_pi_norm _ 0).trans_lt (happrox ![1] (hmem 1 ⟨zero_le_one, le_rfl⟩))
  simp only [Pi.sub_apply, Real.norm_eq_abs, Matrix.cons_val_zero, haff] at h0 h12 h1
  have hid : (α * 0 + β - 0 ^ 2) - 2 * (α * (1 / 2) + β - (1 / 2) ^ 2) +
      (α * 1 + β - 1 ^ 2) = -(1 / 2) := by ring
  have htri : (1 / 2 : ℝ) ≤ |α * 0 + β - 0 ^ 2| + 2 * |α * (1 / 2) + β - (1 / 2) ^ 2| +
      |α * 1 + β - 1 ^ 2| := by
    have ha := abs_add_le ((α * 0 + β - 0 ^ 2) - 2 * (α * (1 / 2) + β - (1 / 2) ^ 2))
      (α * 1 + β - 1 ^ 2)
    have hb := abs_sub (α * 0 + β - 0 ^ 2) (2 * (α * (1 / 2) + β - (1 / 2) ^ 2))
    rw [hid, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ha
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hb
    linarith
  linarith

end MainTheorems

end NeuralNetwork
