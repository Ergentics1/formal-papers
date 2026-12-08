module

public import PaperLib.NumericalAnalysis.NeuralNetwork.SimplicialHatNetwork

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Quantitative Sparse ReLU Grid Interpolation and Hypercube Coverings

Building on `PaperLib.NumericalAnalysis.NeuralNetwork.SimplicialHatNetwork`, this module proves
quantitative uniform Lipschitz grid interpolation theorems (`exists_relu_lipschitz_grid_approx`
and the small-`ε` corollary `exists_relu_lipschitz_grid_approx_small_eps`) under standard Lean
axioms, establishes an explicit Euclidean open-ball covering bound for hypercubes
(`exists_ball_cover_hypercube`), and proves the sharp minimum-width obstruction
`not_exists_relu_lipschitz_grid_approx_width_lt` showing that for every `d ≥ 2` no hidden width
`p < d` can achieve uniform Lipschitz grid approximation.

## Main declarations

- **Quantitative sparse ReLU grid approximation (`namespace NeuralNetwork`)**:
  `exists_relu_lipschitz_grid_approx`, `exists_relu_lipschitz_grid_approx_small_eps`.
- **Hypercube Euclidean ball coverings and minimum-width obstruction**:
  `exists_ball_cover_hypercube`, `not_exists_relu_lipschitz_grid_approx_width_lt`.
-/

public section

namespace NeuralNetwork

open MeasureTheory

/-! ### Quantitative Sparse ReLU Grid Approximation and Hypercube Ball Coverings -/

/-- **Quantitative Sparse ReLU Grid Approximation of Lipschitz Functions**: on `[-γ, γ]^d`
(`d ≥ 1`, `γ, L_lip, ε > 0`), for every target depth `L ≥ 2 * d + 3` and grid count
`N = max 2 ⌈3 * γ * L_lip * √d / ε⌉₊`, the explicit sparse ReLU hat networks achieve uniform
`ε`-approximation of every `L_lip`-Lipschitz function via point evaluations on the uniform
`N^d` cell-center grid. -/
theorem exists_relu_lipschitz_grid_approx {d : ℕ} (hd : 1 ≤ d) {γ L_lip ε : ℝ}
    (hγ : 0 < γ) (hL_lip : 0 < L_lip) (hε : 0 < ε) (L : ℕ) (hL : 2 * d + 3 ≤ L) :
    let N := max 2 ⌈3 * γ * L_lip * Real.sqrt d / ε⌉₊
    ∃ q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ),
      InReluClass (hypercube d γ) L (2 * d) (16 * d ^ 2 + L)
        (max 1 (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ)))) 1 q ∧
      (∀ k x, 0 ≤ q k x ∧ q k x ≤ 1) ∧
      (∀ x ∈ hypercube d γ, (∑ k : Fin (N ^ d), q k x) = 1) ∧
      ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
        (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖) →
        ∀ x ∈ hypercube d γ,
          |u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x| ≤ ε := by
  intro N
  have hN2 : 2 ≤ N := le_max_left _ _
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  set pad := L - (2 * d + 3)
  have hL_eq : 2 * d + 3 + pad = L := Nat.add_sub_of_le hL
  let Φ : Fin (N ^ d) → ANN := fun k ↦
    simplicialHatGridANN d hd γ N (gridIndexEquiv d N k) pad
  let q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ) := fun k x ↦
    (Φ k).realizeEuclidScalar relu
      (inDim_simplicialHatGridANN d hd γ N _ pad)
      (outDim_simplicialHatGridANN d hd γ N _ pad) x
  have hq_eq : ∀ k x, q k x =
      simplicialHat (fun i ↦ clampedGridCoord γ N (x i) - (gridIndexEquiv d N k i : ℝ)) :=
    fun k x ↦ realizeEuclidScalar_simplicialHatGridANN d hd γ N _ pad x
  have hq_bounds : ∀ k x, 0 ≤ q k x ∧ q k x ≤ 1 := fun k x ↦ by
    rw [hq_eq]; exact ⟨simplicialHat_nonneg _, simplicialHat_le_one _⟩
  have hq_sum : ∀ x ∈ hypercube d γ, (∑ k : Fin (N ^ d), q k x) = 1 := by
    intro x _
    simp_rw [hq_eq]
    rw [← (gridIndexEquiv d N).sum_comp
      (fun m : Fin d → Fin N ↦ simplicialHat (fun i ↦ clampedGridCoord γ N (x i) - (m i : ℝ)))
      |>.symm]
    exact sum_simplicialHat_grid hN2 fun i ↦ clampedGridCoord_mem_Icc γ hN1 (x i)
  refine ⟨q, ?_, hq_bounds, hq_sum, ?_⟩
  · rw [inReluClass_iff]
    intro k
    rw [inScalarReluClass_def]
    refine ⟨Φ k, inDim_simplicialHatGridANN d hd γ N _ pad,
      outDim_simplicialHatGridANN d hd γ N _ pad, fun _ ↦ rfl, ?_, ?_, ?_, ?_, fun x _ ↦ ?_⟩
    · rw [length_simplicialHatGridANN, hL_eq]
    · exact maxHiddenWidth_simplicialHatGridANN_le d hd γ N _ pad
    · rw [← hL_eq]; exact nonzeroParamCount_simplicialHatGridANN_le d hd γ N _ pad
    · exact maxAbsParam_simplicialHatGridANN_le d hd hγ hN1 _ pad
    · rw [abs_of_nonneg (hq_bounds k x).1]; exact (hq_bounds k x).2
  · intro u hlip x hx
    have hceil : 3 * γ * L_lip * Real.sqrt d / ε ≤ (N : ℝ) := by
      calc 3 * γ * L_lip * Real.sqrt d / ε
          ≤ (⌈3 * γ * L_lip * Real.sqrt d / ε⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast le_max_right 2 _
    have hrad : L_lip * (3 * γ * Real.sqrt d / (N : ℝ)) ≤ ε := by
      have h1 : 3 * γ * L_lip * Real.sqrt d ≤ (N : ℝ) * ε := (div_le_iff₀ hε).mp hceil
      rw [mul_div_assoc', div_le_iff₀ hNpos]
      linarith
    have hterm : ∀ k : Fin (N ^ d),
        |u x - u (uniformGridPoint d γ N k)| * q k x ≤ ε * q k x := by
      intro k
      rcases eq_or_lt_of_le (hq_bounds k x).1 with hq0 | hq_pos
      · rw [← hq0, mul_zero, mul_zero]
      · refine mul_le_mul_of_nonneg_right ?_ hq_pos.le
        have hlt1 : ∀ i : Fin d,
            |clampedGridCoord γ N (x i) - (gridIndexEquiv d N k i : ℝ)| < 1 := by
          intro i; by_contra hge; push Not at hge
          have hz := simplicialHat_eq_zero_of_one_le_abs
            (y := fun j ↦ clampedGridCoord γ N (x j) - (gridIndexEquiv d N k j : ℝ)) hge
          rw [hq_eq] at hq_pos; linarith
        have hcoord : ∀ i : Fin d,
            |x i - uniformGridPoint d γ N k i| ≤ 3 * γ / (N : ℝ) := fun i ↦ by
          rw [uniformGridPoint_apply]
          exact abs_sub_uniformGridCoord_le_of_abs_lt_one hγ hN1 (mem_hypercube_iff.mp hx i) _
            (hlt1 i)
        have hnorm : ‖x - uniformGridPoint d γ N k‖ ≤ 3 * γ * Real.sqrt d / (N : ℝ) := by
          rw [EuclideanSpace.norm_eq]
          have hsq : (∑ i : Fin d, ‖(x - uniformGridPoint d γ N k) i‖ ^ 2) ≤
              (3 * γ * Real.sqrt d / (N : ℝ)) ^ 2 := by
            calc (∑ i : Fin d, ‖(x - uniformGridPoint d γ N k) i‖ ^ 2)
                = ∑ i : Fin d, |x i - uniformGridPoint d γ N k i| ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ ↦ ?_
                  rw [PiLp.sub_apply, Real.norm_eq_abs]
              _ ≤ ∑ _ : Fin d, (3 * γ / (N : ℝ)) ^ 2 :=
                  Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
              _ = (d : ℝ) * (3 * γ / (N : ℝ)) ^ 2 := by simp
              _ = (3 * γ * Real.sqrt d / (N : ℝ)) ^ 2 := by
                  have hsqd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
                  calc (d : ℝ) * (3 * γ / (N : ℝ)) ^ 2
                      = Real.sqrt d ^ 2 * (3 * γ / (N : ℝ)) ^ 2 := by rw [hsqd]
                    _ = (3 * γ * Real.sqrt d / (N : ℝ)) ^ 2 := by ring
          exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
        calc |u x - u (uniformGridPoint d γ N k)|
            ≤ L_lip * ‖x - uniformGridPoint d γ N k‖ :=
              hlip x hx _ (uniformGridPoint_mem_hypercube hγ.le k)
          _ ≤ L_lip * (3 * γ * Real.sqrt d / (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hnorm hL_lip.le
          _ ≤ ε := hrad
    have hsplit : u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x =
        ∑ k : Fin (N ^ d), (u x - u (uniformGridPoint d γ N k)) * q k x := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum x hx, mul_one]
    rw [hsplit]
    calc |∑ k : Fin (N ^ d), (u x - u (uniformGridPoint d γ N k)) * q k x|
        ≤ ∑ k : Fin (N ^ d), |(u x - u (uniformGridPoint d γ N k)) * q k x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ k : Fin (N ^ d), |u x - u (uniformGridPoint d γ N k)| * q k x := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hq_bounds k x).1]
      _ ≤ ∑ k : Fin (N ^ d), ε * q k x := Finset.sum_le_sum fun k _ ↦ hterm k
      _ = ε * ∑ k : Fin (N ^ d), q k x := (Finset.mul_sum _ _ _).symm
      _ = ε := by rw [hq_sum x hx, mul_one]

/-- **Asymptotic Small-`ε` Sparse ReLU Grid Approximation** (`0 < ε ≤ 1/2`): yields explicit
constants `C_grid, C_L, C_K, C_κ > 0` depending only on `(γ, L_lip)` with depth
`L ≤ C_L * (d^2 log d + d^2 log(ε⁻¹))`, width `2 * d`, sparse parameter count
`K ≤ C_K * (d^2 log d + d^2 log(ε⁻¹))`, and `κ ≤ C_κ * d^{d/2 + 1} * ε^{-d - 1}`. -/
theorem exists_relu_lipschitz_grid_approx_small_eps {γ L_lip : ℝ}
    (hγ : 0 < γ) (hL_lip : 0 < L_lip) :
    ∃ C_grid C_L C_K C_κ : ℝ,
      0 < C_grid ∧ 0 < C_L ∧ 0 < C_K ∧ 0 < C_κ ∧
      ∀ {d : ℕ}, 1 ≤ d → ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
        let N := max 2 ⌈C_grid * Real.sqrt d / ε⌉₊
        ∃ (L K : ℕ) (κ : ℝ) (q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ)),
          (L : ℝ) ≤ C_L * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          (K : ℝ) ≤ C_K * ((d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)) ∧
          κ ≤ C_κ * (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) ∧
          InReluClass (hypercube d γ) L (2 * d) K κ 1 q ∧
          (∀ k x, 0 ≤ q k x ∧ q k x ≤ 1) ∧
          (∀ x ∈ hypercube d γ, (∑ k : Fin (N ^ d), q k x) = 1) ∧
          ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
            (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖) →
            ∀ x ∈ hypercube d γ,
              |u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x| ≤ ε := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨3 * γ * L_lip, 6 / Real.log 2, 22 / Real.log 2,
    (3 * γ * L_lip + 2) * max 1 (1 / (2 * γ)),
    by positivity, div_pos (by norm_num) hlog2, div_pos (by norm_num) hlog2,
    by positivity, ?_⟩
  intro d hd ε hε hε_half N
  set C_g := 3 * γ * L_lip
  set S := (d : ℝ) ^ 2 * Real.log d + (d : ℝ) ^ 2 * Real.log (ε⁻¹)
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd1
  have hinv2 : (2 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith
  have hlog_inv : Real.log 2 ≤ Real.log (ε⁻¹) := Real.log_le_log (by norm_num) hinv2
  have hd2_log2 : (d : ℝ) ^ 2 * Real.log 2 ≤ S := by
    dsimp only [S]
    have h1 : 0 ≤ (d : ℝ) ^ 2 * Real.log d := by positivity
    have h2 : (d : ℝ) ^ 2 * Real.log 2 ≤ (d : ℝ) ^ 2 * Real.log (ε⁻¹) :=
      mul_le_mul_of_nonneg_left hlog_inv (sq_nonneg _)
    linarith
  have hS0 : 0 ≤ S := le_trans (mul_nonneg (sq_nonneg _) hlog2.le) hd2_log2
  have h1_le_S : 1 ≤ S / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    calc 1 * Real.log 2 ≤ (d : ℝ) ^ 2 * Real.log 2 :=
          mul_le_mul_of_nonneg_right (by nlinarith) hlog2.le
      _ ≤ S := hd2_log2
  have h5_nonneg : 0 ≤ 5 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
  have h16_nonneg : 0 ≤ 16 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
  let L := ⌈(5 / Real.log 2) * S⌉₊
  have hL_ge : 2 * d + 3 ≤ L := by
    have hcast : ((2 * d + 3 : ℕ) : ℝ) ≤ (L : ℝ) := by
      calc ((2 * d + 3 : ℕ) : ℝ) = 2 * (d : ℝ) + 3 := by push_cast; ring
        _ ≤ 5 * (d : ℝ) ^ 2 := by nlinarith
        _ = (5 / Real.log 2) * ((d : ℝ) ^ 2 * Real.log 2) := by
            field_simp [hlog2.ne']
        _ ≤ (5 / Real.log 2) * S := mul_le_mul_of_nonneg_left hd2_log2 h5_nonneg
        _ ≤ (L : ℝ) := Nat.le_ceil _
    exact_mod_cast hcast
  have hL_le : (L : ℝ) ≤ (6 / Real.log 2) * S := by
    have hlt := (Nat.ceil_lt_add_one (mul_nonneg h5_nonneg hS0)).le
    calc (L : ℝ) ≤ (5 / Real.log 2) * S + 1 := hlt
      _ ≤ (5 / Real.log 2) * S + S / Real.log 2 := by linarith
      _ = (6 / Real.log 2) * S := by ring
  let K := 16 * d ^ 2 + L
  have hK_le : (K : ℝ) ≤ (22 / Real.log 2) * S := by
    have hd2_le : 16 * (d : ℝ) ^ 2 ≤ (16 / Real.log 2) * S := by
      calc 16 * (d : ℝ) ^ 2
          = (16 / Real.log 2) * ((d : ℝ) ^ 2 * Real.log 2) := by
            field_simp [hlog2.ne']
        _ ≤ (16 / Real.log 2) * S := mul_le_mul_of_nonneg_left hd2_log2 h16_nonneg
    calc (K : ℝ) = 16 * (d : ℝ) ^ 2 + (L : ℝ) := by push_cast [K]; ring
      _ ≤ (16 / Real.log 2) * S + (6 / Real.log 2) * S := add_le_add hd2_le hL_le
      _ = (22 / Real.log 2) * S := by ring
  obtain ⟨q, hclass, hqbdd, hqsum, happr⟩ :=
    exists_relu_lipschitz_grid_approx hd hγ hL_lip hε L hL_ge
  let κ := max (1 : ℝ) (max ((N : ℝ) - 1) ((N : ℝ) / (2 * γ)))
  have hκ_le : κ ≤ (C_g + 2) * max 1 (1 / (2 * γ)) *
      (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) := by
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by
      have : 1 ≤ N := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
      exact_mod_cast this
    have hκ_N : κ ≤ (N : ℝ) * max 1 (1 / (2 * γ)) := by
      dsimp only [κ]
      rw [max_le_iff, max_le_iff]
      refine ⟨?_, ?_, ?_⟩
      · calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ (N : ℝ) * max 1 (1 / (2 * γ)) :=
            mul_le_mul hN_ge1 (le_max_left _ _) zero_le_one (by linarith)
      · calc (N : ℝ) - 1 ≤ (N : ℝ) * 1 := by linarith
          _ ≤ (N : ℝ) * max 1 (1 / (2 * γ)) :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
      · calc (N : ℝ) / (2 * γ) = (N : ℝ) * (1 / (2 * γ)) := by ring
          _ ≤ (N : ℝ) * max 1 (1 / (2 * γ)) :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith)
    have hd_pow_ge1 : 1 ≤ (d : ℝ) ^ ((d : ℝ) / 2 + 1) :=
      Real.one_le_rpow hd1 (by positivity)
    have hd_sqrt_le : Real.sqrt d ≤ (d : ℝ) ^ ((d : ℝ) / 2 + 1) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le hd1 (by linarith)
    have heps_rpow : ε ^ (-(d : ℝ) - 1) = (ε⁻¹) ^ ((d : ℝ) + 1) := by
      rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
      congr 1; ring
    have heps_ge1 : 1 ≤ ε ^ (-(d : ℝ) - 1) := by
      rw [heps_rpow]
      exact Real.one_le_rpow (by linarith) (by positivity)
    have heps_inv_le : ε⁻¹ ≤ ε ^ (-(d : ℝ) - 1) := by
      rw [heps_rpow]
      calc ε⁻¹ = (ε⁻¹) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (ε⁻¹) ^ ((d : ℝ) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hprod_ge1 : 1 ≤ (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) :=
      one_le_mul_of_one_le_of_one_le hd_pow_ge1 heps_ge1
    have hCg0 : 0 ≤ C_g := by dsimp [C_g]; positivity
    have hN_upper : (N : ℝ) ≤ (C_g + 2) *
        ((d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1)) := by
      have hceil_lt :=
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ 3 * γ * L_lip * Real.sqrt d / ε)).le
      have hmax : (N : ℝ) ≤ max (2 : ℝ) (C_g * (Real.sqrt d * ε⁻¹) + 1) := by
        have hN_cast : (N : ℝ) = max (2 : ℝ) (⌈3 * γ * L_lip * Real.sqrt d / ε⌉₊ : ℝ) := by
          dsimp only [N]; rw [Nat.cast_max]; norm_num
        rw [hN_cast]
        refine max_le_max le_rfl ?_
        calc (⌈3 * γ * L_lip * Real.sqrt d / ε⌉₊ : ℝ)
            ≤ 3 * γ * L_lip * Real.sqrt d / ε + 1 := hceil_lt
          _ = C_g * (Real.sqrt d * ε⁻¹) + 1 := by dsimp only [C_g]; ring
      refine le_trans hmax (max_le ?_ ?_)
      · nlinarith
      · have hmul : Real.sqrt d * ε⁻¹ ≤
            (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) :=
          mul_le_mul hd_sqrt_le heps_inv_le (inv_nonneg.mpr hε.le) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hmul hCg0]
    calc κ ≤ (N : ℝ) * max 1 (1 / (2 * γ)) := hκ_N
      _ ≤ (C_g + 2) * ((d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1)) *
            max 1 (1 / (2 * γ)) :=
          mul_le_mul_of_nonneg_right hN_upper (le_trans zero_le_one (le_max_left _ _))
      _ = (C_g + 2) * max 1 (1 / (2 * γ)) *
            (d : ℝ) ^ ((d : ℝ) / 2 + 1) * ε ^ (-(d : ℝ) - 1) := by ring
  exact ⟨L, K, κ, q, hL_le, hK_le, hκ_le, hclass, hqbdd, hqsum, happr⟩

/-- **Quantitative Euclidean Open-Ball Covering of `[-γ, γ]^d`**: for `d ≥ 1` and `γ, δ > 0`,
setting `M = ⌊2 * γ * √d / δ⌋₊ + 1` and `n_c = M^d`, the `n_c` uniform cell-center grid points
lie in `[-γ, γ]^d`, their open Euclidean `δ`-balls cover `[-γ, γ]^d`, and
`n_c ≤ (2 * γ * √d / δ + 1)^d`. -/
theorem exists_ball_cover_hypercube {d : ℕ} (hd : 1 ≤ d) {γ δ : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) :
    let M := Nat.floor (2 * γ * Real.sqrt d / δ) + 1
    let n_c := M ^ d
    (∀ k : Fin n_c, uniformGridPoint d γ M k ∈ hypercube d γ) ∧
    (∀ x ∈ hypercube d γ, ∃ k : Fin n_c, x ∈ Metric.ball (uniformGridPoint d γ M k) δ) ∧
    (n_c : ℝ) ≤ (2 * γ * Real.sqrt d / δ + 1) ^ d := by
  intro M n_c
  have hM1 : 1 ≤ M := Nat.le_add_left 1 _
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
  have hquot_nonneg : 0 ≤ 2 * γ * Real.sqrt d / δ := by positivity
  have hM_gt : 2 * γ * Real.sqrt d / δ < (M : ℝ) := by
    simpa [M] using Nat.lt_floor_add_one (2 * γ * Real.sqrt d / δ)
  have hM_le : (M : ℝ) ≤ 2 * γ * Real.sqrt d / δ + 1 := by
    have hf := Nat.floor_le hquot_nonneg
    dsimp only [M]; push_cast; linarith
  have hrad_lt : γ * Real.sqrt d / (M : ℝ) < δ := by
    have h1 : 2 * γ * Real.sqrt d < (M : ℝ) * δ := (div_lt_iff₀ hδ).mp hM_gt
    rw [div_lt_iff₀ hMpos]
    have hsd : 0 < Real.sqrt d := Real.sqrt_pos.mpr (by exact_mod_cast hd)
    have hpos : 0 < γ * Real.sqrt d := mul_pos hγ hsd
    linarith
  refine ⟨fun k ↦ uniformGridPoint_mem_hypercube hγ.le k, ?_, ?_⟩
  · intro x hx
    let j : Fin d → Fin M := fun i ↦
      ⟨min (M - 1) (Nat.floor ((M : ℝ) * (x i + γ) / (2 * γ))), by omega⟩
    let k : Fin n_c := (gridIndexEquiv d M).symm j
    refine ⟨k, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm]
    have hcoord : ∀ i : Fin d, |x i - uniformGridPoint d γ M k i| ≤ γ / (M : ℝ) := by
      intro i
      rw [uniformGridPoint_apply]
      have hj_eq : gridIndexEquiv d M k i = j i := by simp [k]
      rw [hj_eq]
      obtain ⟨hxi_lo, hxi_hi⟩ := mem_hypercube_iff.mp hx i
      have hxγ : 0 ≤ x i + γ := by linarith
      set u := (M : ℝ) * (x i + γ) / (2 * γ)
      have hu0 : 0 ≤ u := div_nonneg (mul_nonneg hMpos.le hxγ) (by positivity)
      have hji_val : (j i : ℕ) = min (M - 1) (Nat.floor u) := rfl
      have hji_bounds : (j i : ℝ) ≤ u ∧ u ≤ (j i : ℝ) + 1 := by
        rw [hji_val]
        by_cases hfl : Nat.floor u ≤ M - 1
        · rw [min_eq_right hfl]
          exact ⟨Nat.floor_le hu0, (Nat.lt_floor_add_one u).le⟩
        · push Not at hfl
          rw [min_eq_left hfl.le]
          have huM : u ≤ (M : ℝ) := by
            dsimp only [u]; rw [div_le_iff₀ (by positivity)]; nlinarith
          have hcast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by rw [Nat.cast_sub hM1]; norm_num
          have hge : ((M - 1 + 1 : ℕ) : ℝ) ≤ u := by
            exact_mod_cast (Nat.le_floor_iff hu0).mp hfl
          rw [hcast]
          have hM_eq : ((M - 1 + 1 : ℕ) : ℝ) = (M : ℝ) := by
            have : M - 1 + 1 = M := by omega
            simp [this]
          exact ⟨by linarith, by linarith⟩
      have hdiff : x i - uniformGridCoord γ M (j i) =
          (u - ((j i : ℝ) + 1 / 2)) * (2 * γ / (M : ℝ)) := by
        rw [uniformGridCoord_def]; dsimp only [u]; field_simp [hγ.ne', hMpos.ne']; ring
      rw [hdiff, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ / (M : ℝ))]
      have habs : |u - ((j i : ℝ) + 1 / 2)| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hji_bounds.1], by linarith [hji_bounds.2]⟩
      calc |u - ((j i : ℝ) + 1 / 2)| * (2 * γ / (M : ℝ))
          ≤ (1 / 2) * (2 * γ / (M : ℝ)) :=
            mul_le_mul_of_nonneg_right habs (by positivity)
        _ = γ / (M : ℝ) := by ring
    have hnorm : ‖x - uniformGridPoint d γ M k‖ ≤ γ * Real.sqrt d / (M : ℝ) := by
      rw [EuclideanSpace.norm_eq]
      have hsq : (∑ i : Fin d, ‖(x - uniformGridPoint d γ M k) i‖ ^ 2) ≤
          (γ * Real.sqrt d / (M : ℝ)) ^ 2 := by
        calc (∑ i : Fin d, ‖(x - uniformGridPoint d γ M k) i‖ ^ 2)
            = ∑ i : Fin d, |x i - uniformGridPoint d γ M k i| ^ 2 := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [PiLp.sub_apply, Real.norm_eq_abs]
          _ ≤ ∑ _ : Fin d, (γ / (M : ℝ)) ^ 2 :=
              Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
          _ = (d : ℝ) * (γ / (M : ℝ)) ^ 2 := by simp
          _ = (γ * Real.sqrt d / (M : ℝ)) ^ 2 := by
              have hsqd : Real.sqrt d ^ 2 = (d : ℝ) := Real.sq_sqrt (Nat.cast_nonneg d)
              calc (d : ℝ) * (γ / (M : ℝ)) ^ 2
                  = Real.sqrt d ^ 2 * (γ / (M : ℝ)) ^ 2 := by rw [hsqd]
                _ = (γ * Real.sqrt d / (M : ℝ)) ^ 2 := by ring
      exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    exact lt_of_le_of_lt hnorm hrad_lt
  · dsimp only [n_c]; push_cast
    exact pow_le_pow_left₀ hMpos.le hM_le d

/-! ### Minimum-Width Obstruction for Uniform ReLU Grid Interpolation -/

private lemma exists_unit_ker_vec {d h : ℕ} (hh : h < d) (W : Matrix (Fin h) (Fin d) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ W.mulVec v.ofLp = 0 := by
  let T : (Fin d → ℝ) →ₗ[ℝ] (Fin h → ℝ) := Matrix.mulVecLin W
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker T) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker T
    have hrange : Module.finrank ℝ (LinearMap.range T) ≤ h := by
      simpa [Module.finrank_fin_fun] using Submodule.finrank_le (LinearMap.range T)
    rw [Module.finrank_fin_fun] at hsum
    omega
  have hker_ne : LinearMap.ker T ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hker_pos; exact lt_irrefl 0 hker_pos
  obtain ⟨w, hw_ker, hw_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  let w' : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
  have hw'_ne : w' ≠ 0 := fun h0 ↦ hw_ne (by simpa [w'] using congrArg WithLp.ofLp h0)
  have hnorm_ne : ‖w'‖ ≠ 0 := norm_ne_zero_iff.mpr hw'_ne
  refine ⟨‖w'‖⁻¹ • w', ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ hnorm_ne]
  · change W.mulVec (‖w'‖⁻¹ • w) = 0
    rw [Matrix.mulVec_smul, show W.mulVec w = 0 from hw_ker, smul_zero]

private lemma exists_invariant_unit_vec_of_inScalarReluClass {d L p K : ℕ} (hd : 2 ≤ d)
    (hp : p < d) {Ω : Set (EuclideanSpace ℝ (Fin d))} {κ R : ℝ}
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : InScalarReluClass Ω L p K κ R q) :
    Continuous q ∧
      ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ∀ x (t : ℝ), q (x + t • v) = q x := by
  rw [inScalarReluClass_def] at hq
  obtain ⟨⟨m, n, c⟩, hin, hout, heval, -, hwidth, -, -, -⟩ := hq
  dsimp only at hin hout
  subst m; subst n
  have hcont : Continuous q :=
    (funext heval) ▸ ANN.continuous_realizeEuclidScalar ⟨d, 1, c⟩ continuous_relu rfl rfl
  refine ⟨hcont, ?_⟩
  cases c with
  | single layer =>
      obtain ⟨v, hv1, hv0⟩ := exists_unit_ker_vec (show 1 < d by omega) layer.weight
      refine ⟨v, hv1, fun x t ↦ ?_⟩
      rw [heval, heval, ANN.realizeEuclidScalar_apply, ANN.realizeEuclidScalar_apply,
        ANN.realizeAt_rfl, ANN.realizeAt_rfl]
      have hl : layer.eval (x + t • v).ofLp = layer.eval x.ofLp := by
        rw [AffineLayer.eval_def, AffineLayer.eval_def]
        change layer.weight.mulVec (x.ofLp + t • v.ofLp) + layer.bias =
          layer.weight.mulVec x.ofLp + layer.bias
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv0, smul_zero, add_zero]
      change (ANNChain.single layer).realize relu (x + t • v).ofLp 0 =
        (ANNChain.single layer).realize relu x.ofLp 0
      rw [ANNChain.realize_single, ANNChain.realize_single, hl]
  | cons layer rest =>
      rename_i h
      have hdim_le : h ≤ (ANN.mk d 1 (ANNChain.cons layer rest)).maxHiddenWidth := by
        have hlt : 1 < (ANN.mk d 1 (ANNChain.cons layer rest)).length := by
          rw [ANN.length_mk, ANNChain.length_cons]
          have := rest.one_le_length; omega
        simpa [ANN.dimAt_mk] using
          (ANN.mk d 1 (ANNChain.cons layer rest)).dimAt_le_maxHiddenWidth le_rfl hlt
      obtain ⟨v, hv1, hv0⟩ := exists_unit_ker_vec (lt_of_le_of_lt (hdim_le.trans hwidth) hp)
        layer.weight
      refine ⟨v, hv1, fun x t ↦ ?_⟩
      rw [heval, heval, ANN.realizeEuclidScalar_apply, ANN.realizeEuclidScalar_apply,
        ANN.realizeAt_rfl, ANN.realizeAt_rfl]
      have hl : layer.eval (x + t • v).ofLp = layer.eval x.ofLp := by
        rw [AffineLayer.eval_def, AffineLayer.eval_def]
        change layer.weight.mulVec (x.ofLp + t • v.ofLp) + layer.bias =
          layer.weight.mulVec x.ofLp + layer.bias
        rw [Matrix.mulVec_add, Matrix.mulVec_smul, hv0, smul_zero, add_zero]
      change (ANNChain.cons layer rest).realize relu (x + t • v).ofLp 0 =
        (ANNChain.cons layer rest).realize relu x.ofLp 0
      rw [ANNChain.realize_cons, ANNChain.realize_cons, hl]

private lemma dist_uniformGridPoint_ge_of_ne {d N : ℕ} {γ : ℝ} (hγ : 0 < γ) (hN : 1 ≤ N)
    {k k' : Fin (N ^ d)} (hne : k ≠ k') :
    2 * γ / (N : ℝ) ≤ ‖uniformGridPoint d γ N k - uniformGridPoint d γ N k'‖ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hfun_ne : gridIndexEquiv d N k ≠ gridIndexEquiv d N k' :=
    fun h ↦ hne ((gridIndexEquiv d N).injective h)
  have hex : ∃ i : Fin d, gridIndexEquiv d N k i ≠ gridIndexEquiv d N k' i := by
    by_contra hall; push Not at hall; exact hfun_ne (funext hall)
  obtain ⟨i, hi⟩ := hex
  set a := gridIndexEquiv d N k i
  set b := gridIndexEquiv d N k' i
  have hab1 : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
    have hne_nat : (a : ℕ) ≠ (b : ℕ) := fun h ↦ hi (Fin.ext h)
    rcases lt_or_gt_of_ne hne_nat with hlt | hgt
    · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
      rw [abs_of_nonpos (by linarith)]; linarith
    · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
      rw [abs_of_nonneg (by linarith)]; linarith
  have hstep_pos : 0 < 2 * γ / (N : ℝ) := by positivity
  have hcoord : 2 * γ / (N : ℝ) ≤ |uniformGridPoint d γ N k i - uniformGridPoint d γ N k' i| := by
    rw [uniformGridPoint_apply, uniformGridPoint_apply, uniformGridCoord_def, uniformGridCoord_def]
    have hsub : (-γ + ((a : ℝ) + 1 / 2) * (2 * γ / (N : ℝ))) -
        (-γ + ((b : ℝ) + 1 / 2) * (2 * γ / (N : ℝ))) =
        ((a : ℝ) - (b : ℝ)) * (2 * γ / (N : ℝ)) := by ring
    rw [hsub, abs_mul, abs_of_pos hstep_pos]
    exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hab1 hstep_pos.le)
  exact hcoord.trans (by
    simpa [PiLp.sub_apply, Real.norm_eq_abs] using
      PiLp.norm_apply_le (uniformGridPoint d γ N k - uniformGridPoint d γ N k') i)

private lemma l1_sum_le_of_lipschitz_grid_approx {d N : ℕ} {γ L_lip β ε : ℝ} (hγ : 0 < γ)
    (hL_lip : 0 < L_lip) (hN : 1 ≤ N) (hβ : L_lip * γ / (N : ℝ) ≤ β)
    {q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (happr : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖) →
      (∀ x ∈ hypercube d γ, |u x| ≤ β) →
      ∀ x ∈ hypercube d γ,
        |u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x| ≤ ε)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ hypercube d γ) :
    (∑ k : Fin (N ^ d), |q k x₀|) ≤ 1 + (N : ℝ) * ε / (L_lip * γ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNd_pos : 0 < N ^ d := pow_pos hN d
  have _ : Nonempty (Fin (N ^ d)) := ⟨⟨0, hNd_pos⟩⟩
  set c : ℝ := L_lip * γ / (N : ℝ)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  let s : Fin (N ^ d) → ℝ := fun k ↦ if 0 ≤ q k x₀ then 1 else -1
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦
    Finset.univ.inf' Finset.univ_nonempty fun j ↦
      c * s j + L_lip * ‖y - uniformGridPoint d γ N j‖
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ max (-c) (min c (g y))
  have hg_lip : ∀ x y : EuclideanSpace ℝ (Fin d), |g x - g y| ≤ L_lip * ‖x - y‖ := by
    have h1 : ∀ x y : EuclideanSpace ℝ (Fin d), g x ≤ g y + L_lip * ‖x - y‖ := fun x y ↦ by
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ c * s j + L_lip * ‖y - uniformGridPoint d γ N j‖)
      have hle : g x ≤ c * s j + L_lip * ‖x - uniformGridPoint d γ N j‖ :=
        Finset.inf'_le _ (Finset.mem_univ j)
      have htri : ‖x - uniformGridPoint d γ N j‖ ≤
          ‖y - uniformGridPoint d γ N j‖ + ‖x - y‖ := by
        have := norm_add_le (x - y) (y - uniformGridPoint d γ N j)
        rw [sub_add_sub_cancel] at this; linarith
      have : g y = c * s j + L_lip * ‖y - uniformGridPoint d γ N j‖ := hj
      nlinarith
    intro x y
    have h1yx : g y ≤ g x + L_lip * ‖x - y‖ := by simpa [norm_sub_rev] using h1 y x
    exact abs_le.mpr ⟨by linarith, by linarith [h1 x y]⟩
  have hu_lip : ∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖ := by
    intro x _ y _
    have hcl : |max (-c) (min c (g x)) - max (-c) (min c (g y))| ≤ |g x - g y| := by
      have hmin : |min c (g x) - min c (g y)| ≤ |g x - g y| := by
        rw [abs_le]
        constructor <;> simp only [min_def] <;> split_ifs <;> linarith [le_abs_self (g x - g y),
          neg_le_abs (g x - g y)]
      have hmax : |max (-c) (min c (g x)) - max (-c) (min c (g y))| ≤
          |min c (g x) - min c (g y)| := by
        rw [abs_le]
        constructor <;> simp only [max_def] <;> split_ifs <;>
          linarith [le_abs_self (min c (g x) - min c (g y)),
            neg_le_abs (min c (g x) - min c (g y))]
      exact hmax.trans hmin
    exact hcl.trans (hg_lip x y)
  have hu_bdd : ∀ y, |u y| ≤ c := fun y ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hu_grid : ∀ k : Fin (N ^ d), u (uniformGridPoint d γ N k) = c * s k := by
    intro k
    have hg_eq : g (uniformGridPoint d γ N k) = c * s k := by
      refine le_antisymm ?_ ?_
      · calc g (uniformGridPoint d γ N k)
            ≤ c * s k + L_lip * ‖uniformGridPoint d γ N k - uniformGridPoint d γ N k‖ :=
              Finset.inf'_le _ (Finset.mem_univ k)
          _ = c * s k := by simp
      · refine Finset.le_inf' _ _ fun j _ ↦ ?_
        by_cases hjk : j = k
        · subst hjk; simp
        · have hdist := dist_uniformGridPoint_ge_of_ne hγ hN (Ne.symm hjk)
          have h2c : 2 * c ≤ L_lip * ‖uniformGridPoint d γ N k - uniformGridPoint d γ N j‖ := by
            calc 2 * c = L_lip * (2 * γ / (N : ℝ)) := by dsimp only [c]; ring
              _ ≤ L_lip * ‖uniformGridPoint d γ N k - uniformGridPoint d γ N j‖ :=
                  mul_le_mul_of_nonneg_left hdist hL_lip.le
          have hsj : -1 ≤ s j := by dsimp only [s]; split_ifs <;> norm_num
          have hsk : s k ≤ 1 := by dsimp only [s]; split_ifs <;> norm_num
          nlinarith
    have hcs_lo : -c ≤ c * s k := by
      have : -1 ≤ s k := by dsimp only [s]; split_ifs <;> norm_num
      nlinarith
    have hcs_hi : c * s k ≤ c := by
      have : s k ≤ 1 := by dsimp only [s]; split_ifs <;> norm_num
      nlinarith
    dsimp only [u]; rw [hg_eq, min_eq_right hcs_hi, max_eq_right hcs_lo]
  have hsum_eq : (∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x₀) =
      c * ∑ k : Fin (N ^ d), |q k x₀| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hu_grid k, mul_assoc]
    congr 1
    dsimp only [s]
    split_ifs with hq
    · rw [one_mul, abs_of_nonneg hq]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hq)]
  have happ := happr u hu_lip (fun x _ ↦ (hu_bdd x).trans hβ) x₀ hx₀
  rw [hsum_eq] at happ
  have hbound : (∑ k : Fin (N ^ d), |q k x₀|) * c ≤ c + ε := by
    have h1 := (abs_le.mp happ).1
    have h2 := (abs_le.mp (hu_bdd x₀)).2
    linarith
  have hdiv : (∑ k : Fin (N ^ d), |q k x₀|) ≤ (c + ε) / c := (le_div_iff₀ hc_pos).mpr hbound
  calc (∑ k : Fin (N ^ d), |q k x₀|) ≤ (c + ε) / c := hdiv
    _ = 1 + (N : ℝ) * ε / (L_lip * γ) := by
          dsimp only [c]
          field_simp [hL_lip.ne', hγ.ne', hNpos.ne']

private lemma local_l1_sum_ge_of_lipschitz_grid_approx {d N : ℕ} {γ L_lip β ε : ℝ}
    (hL_lip : 0 < L_lip) (hε : 0 < ε) (hβ : 10 * ε ≤ β)
    {q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ)}
    (happr : ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖) →
      (∀ x ∈ hypercube d γ, |u x| ≤ β) →
      ∀ x ∈ hypercube d γ,
        |u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x| ≤ ε)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ hypercube d γ) :
    (9 / 10 : ℝ) ≤
      ∑ k : Fin (N ^ d),
        (Metric.ball (uniformGridPoint d γ N k) (10 * ε / L_lip)).indicator
          (fun z ↦ |q k z|) y := by
  let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max 0 (10 * ε - L_lip * ‖x - y‖)
  have hu_lip : ∀ x₁ ∈ hypercube d γ, ∀ x₂ ∈ hypercube d γ, |u x₁ - u x₂| ≤ L_lip * ‖x₁ - x₂‖ := by
    intro x₁ _ x₂ _
    have hnorm : |‖x₁ - y‖ - ‖x₂ - y‖| ≤ ‖x₁ - x₂‖ := by
      simpa [sub_sub_sub_cancel_right] using abs_norm_sub_norm_le (x₁ - y) (x₂ - y)
    have hmax : |u x₁ - u x₂| ≤ L_lip * |‖x₁ - y‖ - ‖x₂ - y‖| := by
      dsimp only [u]
      rw [abs_le]
      constructor <;> simp only [max_def] <;> split_ifs <;>
        nlinarith [le_abs_self (‖x₁ - y‖ - ‖x₂ - y‖), neg_le_abs (‖x₁ - y‖ - ‖x₂ - y‖)]
    exact hmax.trans (mul_le_mul_of_nonneg_left hnorm hL_lip.le)
  have hu_bdd : ∀ x ∈ hypercube d γ, |u x| ≤ β := fun x _ ↦ by
    have h0 : 0 ≤ u x := le_max_left 0 _
    have hle : u x ≤ 10 * ε := max_le (by linarith) (by nlinarith [norm_nonneg (x - y)])
    rw [abs_of_nonneg h0]; linarith
  have happ := happr u hu_lip hu_bdd y hy
  have huy : u y = 10 * ε := by simp [u, max_eq_right (by linarith : (0 : ℝ) ≤ 10 * ε)]
  rw [huy] at happ
  have hge : 9 * ε ≤ ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k y := by
    linarith [(abs_le.mp happ).2]
  have hle_sum : (∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k y) ≤
      (10 * ε) * ∑ k : Fin (N ^ d),
        (Metric.ball (uniformGridPoint d γ N k) (10 * ε / L_lip)).indicator
          (fun z ↦ |q k z|) y := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hball : y ∈ Metric.ball (uniformGridPoint d γ N k) (10 * ε / L_lip)
    · rw [Set.indicator_of_mem hball]
      have h0 : 0 ≤ u (uniformGridPoint d γ N k) := le_max_left 0 _
      have h10 : u (uniformGridPoint d γ N k) ≤ 10 * ε :=
        max_le (by linarith) (by nlinarith [norm_nonneg (uniformGridPoint d γ N k - y)])
      calc u (uniformGridPoint d γ N k) * q k y
          ≤ u (uniformGridPoint d γ N k) * |q k y| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) h0
        _ ≤ (10 * ε) * |q k y| := mul_le_mul_of_nonneg_right h10 (abs_nonneg _)
    · rw [Set.indicator_of_notMem hball]
      rw [Metric.mem_ball, dist_comm, dist_eq_norm, not_lt, div_le_iff₀ hL_lip] at hball
      have hzero : u (uniformGridPoint d γ N k) = 0 := by
        dsimp only [u]; exact max_eq_left (by nlinarith)
      rw [hzero, zero_mul, mul_zero]
  nlinarith

private lemma volume_hypercube_eq_local (d : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) :
    volume (hypercube d γ) = ENNReal.ofReal ((2 * γ) ^ d) := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpres : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : hypercube d γ = e ⁻¹' Set.pi Set.univ (fun _ : Fin d ↦ Set.Icc (-γ) γ) := by
    ext x; simp only [mem_hypercube_iff, Set.mem_preimage, Set.mem_univ_pi]; rfl
  rw [hpre, hpres.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [show γ - -γ = 2 * γ by ring, ENNReal.ofReal_pow (by positivity)]

private lemma isClosed_hypercube_local (d : ℕ) (γ : ℝ) : IsClosed (hypercube d γ) := by
  have h : hypercube d γ = ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹'
      Set.Icc (-γ) γ := by
    ext x; simp [mem_hypercube_iff]
  rw [h]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- **Minimum-Width Obstruction for Uniform ReLU Grid Interpolation**: for every dimension
`d ≥ 2`, domain radius `γ > 0`, Lipschitz constant `L_lip > 0`, uniform amplitude bound `β > 0`,
grid-rate constant `C_grid > 0`, and hidden width `p < d`, there exists `ε ∈ (0, 1 / 2]` such that
for `N = max 1 ⌈C_grid * √d / ε⌉₊`, no family `q : Fin (N ^ d) → (ℝ^d → ℝ)` of ReLU networks in
`InReluClass (hypercube d γ) L p K κ R q` (for arbitrary `L, K, κ, R`) can uniformly
`ε`-approximate every `L_lip`-Lipschitz `β`-bounded function on `[-γ, γ]^d` via point evaluations
`∑ k, u (c_k) * q k x`. In particular, dimension-independent constant width `p = O(1)` is
impossible, and the linear width `p = 2 * d` in `exists_relu_lipschitz_grid_approx` is optimal up
to a factor of `2`. -/
theorem not_exists_relu_lipschitz_grid_approx_width_lt {d p : ℕ} (hd : 2 ≤ d) (hp : p < d)
    {γ L_lip β C_grid : ℝ} (hγ : 0 < γ) (hL_lip : 0 < L_lip) (hβ : 0 < β) (hCg : 0 < C_grid) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧
      let N := max 1 ⌈C_grid * Real.sqrt d / ε⌉₊
      ∀ (L K : ℕ) (κ R : ℝ) (q : Fin (N ^ d) → (EuclideanSpace ℝ (Fin d) → ℝ)),
        InReluClass (hypercube d γ) L p K κ R q →
        ¬ ∀ u : EuclideanSpace ℝ (Fin d) → ℝ,
          (∀ x ∈ hypercube d γ, ∀ y ∈ hypercube d γ, |u x - u y| ≤ L_lip * ‖x - y‖) →
          (∀ x ∈ hypercube d γ, |u x| ≤ β) →
          ∀ x ∈ hypercube d γ,
            |u x - ∑ k : Fin (N ^ d), u (uniformGridPoint d γ N k) * q k x| ≤ ε := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
  set M : ℝ := 1 + 2 * C_grid * Real.sqrt d / (L_lip * γ)
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  set m : ℕ := ⌈(10 / 9 : ℝ) * M * (2 : ℝ) ^ d⌉₊ + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.succ_pos _
  have hm_gt : M * (2 : ℝ) ^ d < (9 / 10 : ℝ) * (m : ℝ) := by
    have hceil : (10 / 9 : ℝ) * M * (2 : ℝ) ^ d ≤ (⌈(10 / 9 : ℝ) * M * (2 : ℝ) ^ d⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hm_cast : (m : ℝ) = (⌈(10 / 9 : ℝ) * M * (2 : ℝ) ^ d⌉₊ : ℝ) + 1 := by
      dsimp only [m]; push_cast; ring
    linarith
  let ε : ℝ := min (1 / 2) (min (C_grid * Real.sqrt d)
    (min (β * C_grid * Real.sqrt d / (L_lip * γ))
      (min (β / 10) (γ * L_lip / (40 * (m : ℝ))))))
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    exact lt_min (by norm_num) (lt_min (by positivity)
      (lt_min (by positivity) (lt_min (by positivity) (by positivity))))
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_Cg : ε ≤ C_grid * Real.sqrt d := (min_le_right _ _).trans (min_le_left _ _)
  have hε_β1 : ε ≤ β * C_grid * Real.sqrt d / (L_lip * γ) :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_β2 : ε ≤ β / 10 :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hε_m : ε ≤ γ * L_lip / (40 * (m : ℝ)) :=
    (((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)).trans
      (min_le_right _ _)
  refine ⟨ε, hε_pos, hε_half, ?_⟩
  intro N L K κ R q hq happr
  have hN1 : 1 ≤ N := le_max_left 1 _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : C_grid * Real.sqrt d / ε ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hN_le : (N : ℝ) ≤ 2 * C_grid * Real.sqrt d / ε := by
    have hge1 : 1 ≤ C_grid * Real.sqrt d / ε := (one_le_div hε_pos).mpr hε_Cg
    have hceil : (⌈C_grid * Real.sqrt d / ε⌉₊ : ℝ) ≤ C_grid * Real.sqrt d / ε + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hcast : (N : ℝ) = max (1 : ℝ) (⌈C_grid * Real.sqrt d / ε⌉₊ : ℝ) := by
      dsimp only [N]; rw [Nat.cast_max, Nat.cast_one]
    have h2 : 2 * C_grid * Real.sqrt d / ε = 2 * (C_grid * Real.sqrt d / ε) := by ring
    rw [hcast, h2]; exact max_le (by linarith) (by linarith)
  have hβ_grid : L_lip * γ / (N : ℝ) ≤ β := by
    rw [div_le_iff₀ hNpos]
    have h1 : ε * (L_lip * γ) ≤ β * (C_grid * Real.sqrt d) := by
      have := (le_div_iff₀ (by positivity : 0 < L_lip * γ)).mp hε_β1
      linarith
    have h2 : C_grid * Real.sqrt d ≤ (N : ℝ) * ε := (div_le_iff₀ hε_pos).mp hN_ge
    nlinarith
  have hM_bound : ∀ x ∈ hypercube d γ, (∑ k : Fin (N ^ d), |q k x|) ≤ M := fun x hx ↦ by
    have h1 := l1_sum_le_of_lipschitz_grid_approx hγ hL_lip hN1 hβ_grid happr hx
    have h2 : (N : ℝ) * ε ≤ 2 * C_grid * Real.sqrt d := by
      have := (le_div_iff₀ hε_pos).mp hN_le; linarith
    have h3 : (N : ℝ) * ε / (L_lip * γ) ≤ 2 * C_grid * Real.sqrt d / (L_lip * γ) :=
      div_le_div_of_nonneg_right h2 (by positivity)
    dsimp only [M]; linarith
  have hlocal : ∀ y ∈ hypercube d (γ / 2), (9 / 10 : ℝ) ≤
      ∑ k : Fin (N ^ d),
        (Metric.ball (uniformGridPoint d γ N k) (10 * ε / L_lip)).indicator
          (fun z ↦ |q k z|) y := by
    intro y hy
    have hy' : y ∈ hypercube d γ := mem_hypercube_iff.mpr fun i ↦ by
      obtain ⟨hlo, hhi⟩ := mem_hypercube_iff.mp hy i
      exact ⟨by linarith, by linarith⟩
    exact local_l1_sum_ge_of_lipschitz_grid_approx hL_lip hε_pos (by linarith) happr hy'
  set r : ℝ := 10 * ε / L_lip
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hmr_le : (m : ℝ) * (2 * r) ≤ γ / 2 := by
    have h1 : ε * (40 * (m : ℝ)) ≤ γ * L_lip := (le_div_iff₀ (by positivity)).mp hε_m
    dsimp only [r]
    rw [show (m : ℝ) * (2 * (10 * ε / L_lip)) = (20 * (m : ℝ) * ε) / L_lip by ring,
      div_le_div_iff₀ hL_lip zero_lt_two]
    linarith
  have hinv_all : ∀ k : Fin (N ^ d), Continuous (q k) ∧
      ∃ v : EuclideanSpace ℝ (Fin d), ‖v‖ = 1 ∧ ∀ x (t : ℝ), q k (x + t • v) = q k x :=
    fun k ↦ exists_invariant_unit_vec_of_inScalarReluClass hd hp ((inReluClass_iff.mp hq) k)
  let fk : Fin (N ^ d) → EuclideanSpace ℝ (Fin d) → ENNReal :=
    fun k x ↦ ENNReal.ofReal |q k x|
  have hfk_meas : ∀ k, Measurable (fk k) := fun k ↦
    ENNReal.measurable_ofReal.comp ((hinv_all k).1.abs.measurable)
  have hhalf_meas : MeasurableSet (hypercube d (γ / 2)) :=
    (isClosed_hypercube_local d (γ / 2)).measurableSet
  have hshift_ineq : ∀ k : Fin (N ^ d),
      (m : ENNReal) * ∫⁻ y in Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2),
          fk k y ≤
        ∫⁻ x in hypercube d γ, fk k x := by
    intro k
    obtain ⟨v, hv1, hv_inv⟩ := (hinv_all k).2
    let S : Set (EuclideanSpace ℝ (Fin d)) :=
      Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2)
    have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet.inter hhalf_meas
    let a : Fin m → EuclideanSpace ℝ (Fin d) := fun j ↦ ((j : ℝ) * (2 * r)) • v
    let Sj : Fin m → Set (EuclideanSpace ℝ (Fin d)) := fun j ↦ (fun y ↦ y + a j) '' S
    have hSj_meas : ∀ j : Fin m, MeasurableSet (Sj j) := fun j ↦
      (MeasurableEquiv.addRight (a j)).measurableSet_image.mpr hS_meas
    have hSj_disj : Pairwise (fun j₁ j₂ : Fin m ↦ Disjoint (Sj j₁) (Sj j₂)) := by
      intro j₁ j₂ hne
      rw [Set.disjoint_left]
      rintro x ⟨y₁, hy₁, rfl⟩ ⟨y₂, hy₂, hxeq⟩
      have hdiff : y₁ - y₂ = (((j₂ : ℝ) - (j₁ : ℝ)) * (2 * r)) • v := by
        have h1 : y₁ - y₂ = a j₂ - a j₁ := by
          have h2 : y₁ + a j₁ = y₂ + a j₂ := hxeq.symm
          calc y₁ - y₂ = (y₁ + a j₁) - y₂ - a j₁ := by abel
            _ = (y₂ + a j₂) - y₂ - a j₁ := by rw [h2]
            _ = a j₂ - a j₁ := by abel
        rw [h1]; dsimp only [a]; rw [← sub_smul]; congr 1; ring
      have hge1 : (1 : ℝ) ≤ |(j₂ : ℝ) - (j₁ : ℝ)| := by
        have hne' : (j₂ : ℕ) ≠ (j₁ : ℕ) := fun h ↦ hne (Fin.ext h.symm)
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : (j₂ : ℝ) + 1 ≤ (j₁ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonpos (by linarith)]; linarith
        · have : (j₁ : ℝ) + 1 ≤ (j₂ : ℝ) := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      have hnorm_ge : 2 * r ≤ ‖y₁ - y₂‖ := by
        rw [hdiff, norm_smul, hv1, mul_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (by positivity : 0 < 2 * r)]
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hge1 (by positivity))
      have hnorm_lt : ‖y₁ - y₂‖ < 2 * r := by
        have hd1 : dist y₁ (uniformGridPoint d γ N k) < r := Metric.mem_ball.mp hy₁.1
        have hd2 : dist y₂ (uniformGridPoint d γ N k) < r := Metric.mem_ball.mp hy₂.1
        have htri := dist_triangle_right y₁ y₂ (uniformGridPoint d γ N k)
        rw [dist_eq_norm] at htri; linarith
      linarith
    have hSj_sub : (⋃ j : Fin m, Sj j) ⊆ hypercube d γ := by
      rintro x hx
      obtain ⟨j, y, hy, rfl⟩ := Set.mem_iUnion.mp hx
      refine mem_hypercube_iff.mpr fun i ↦ ?_
      obtain ⟨hlo, hhi⟩ := mem_hypercube_iff.mp hy.2 i
      have hvi : |v i| ≤ 1 := by
        calc |v i| = ‖v i‖ := (Real.norm_eq_abs _).symm
          _ ≤ ‖v‖ := PiLp.norm_apply_le v i
          _ = 1 := hv1
      have hj_le : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast j.isLt.le
      have hstep : |(a j) i| ≤ γ / 2 := by
        change |(((j : ℝ) * (2 * r)) * v i)| ≤ γ / 2
        rw [abs_mul, abs_of_nonneg (by positivity)]
        calc (j : ℝ) * (2 * r) * |v i| ≤ (j : ℝ) * (2 * r) * 1 :=
              mul_le_mul_of_nonneg_left hvi (by positivity)
          _ = (j : ℝ) * (2 * r) := mul_one _
          _ ≤ (m : ℝ) * (2 * r) := mul_le_mul_of_nonneg_right hj_le (by positivity)
          _ ≤ γ / 2 := hmr_le
      have hstep_b := abs_le.mp hstep
      change y i + (a j) i ∈ Set.Icc (-γ) γ
      exact ⟨by linarith, by linarith⟩
    have hSj_int : ∀ j : Fin m, ∫⁻ x in Sj j, fk k x = ∫⁻ y in S, fk k y := fun j ↦ by
      have hmp : MeasurePreserving (fun y ↦ y + a j) volume volume :=
        measurePreserving_add_right volume (a j)
      have hpre : (fun y ↦ y + a j) ⁻¹' Sj j = S :=
        Set.preimage_image_eq S (add_left_injective (a j))
      have h1 : ∫⁻ x in Sj j, fk k x = ∫⁻ y in S, fk k (y + a j) := by
        rw [← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addRight (a j)) (fk k) (Sj j),
          hpre]
      rw [h1]
      refine setLIntegral_congr_fun hS_meas fun y _ ↦ ?_
      dsimp only [fk, a]; rw [hv_inv y _]
    calc (m : ENNReal) * ∫⁻ y in S, fk k y
        = ∑ j : Fin m, ∫⁻ x in Sj j, fk k x := by
          simp_rw [hSj_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = ∑' j : Fin m, ∫⁻ x in Sj j, fk k x := (tsum_fintype _).symm
      _ = ∫⁻ x in ⋃ j : Fin m, Sj j, fk k x :=
          (lintegral_iUnion hSj_meas hSj_disj (fk k)).symm
      _ ≤ ∫⁻ x in hypercube d γ, fk k x := lintegral_mono_set hSj_sub
  have hLHS : (m : ENNReal) * ENNReal.ofReal (9 / 10) * volume (hypercube d (γ / 2)) ≤
      ∑ k : Fin (N ^ d), ∫⁻ x in hypercube d γ, fk k x := by
    have h1 : ENNReal.ofReal (9 / 10) * volume (hypercube d (γ / 2)) ≤
        ∑ k : Fin (N ^ d),
          ∫⁻ y in Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2), fk k y := by
      have hrew : ∀ k : Fin (N ^ d),
          ∫⁻ y in Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2), fk k y =
            ∫⁻ y in hypercube d (γ / 2),
              (Metric.ball (uniformGridPoint d γ N k) r).indicator (fk k) y := fun k ↦ by
        rw [lintegral_indicator Metric.isOpen_ball.measurableSet,
          Measure.restrict_restrict Metric.isOpen_ball.measurableSet]
      simp_rw [hrew]
      rw [← lintegral_finsetSum Finset.univ fun k _ ↦
        (hfk_meas k).indicator Metric.isOpen_ball.measurableSet]
      calc ENNReal.ofReal (9 / 10) * volume (hypercube d (γ / 2))
          = ∫⁻ _ in hypercube d (γ / 2), ENNReal.ofReal (9 / 10) := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ y in hypercube d (γ / 2),
              ∑ k : Fin (N ^ d), (Metric.ball (uniformGridPoint d γ N k) r).indicator (fk k) y := by
            refine setLIntegral_mono_ae
              (Finset.measurable_sum _ fun k _ ↦
                (hfk_meas k).indicator Metric.isOpen_ball.measurableSet).aemeasurable ?_
            exact Filter.Eventually.of_forall fun y hy ↦ by
              have hpt := ENNReal.ofReal_le_ofReal (hlocal y hy)
              rw [ENNReal.ofReal_sum_of_nonneg fun k _ ↦
                Set.indicator_nonneg (fun _ _ ↦ abs_nonneg _) _] at hpt
              refine hpt.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
              by_cases hmem : y ∈ Metric.ball (uniformGridPoint d γ N k) r
              · simp [Set.indicator_of_mem hmem, fk, r]
              · simp [Set.indicator_of_notMem hmem, r]
    calc (m : ENNReal) * ENNReal.ofReal (9 / 10) * volume (hypercube d (γ / 2))
        = (m : ENNReal) * (ENNReal.ofReal (9 / 10) * volume (hypercube d (γ / 2))) := mul_assoc ..
      _ ≤ (m : ENNReal) * ∑ k : Fin (N ^ d),
            ∫⁻ y in Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2), fk k y := by
          gcongr
      _ = ∑ k : Fin (N ^ d),
            (m : ENNReal) *
              ∫⁻ y in Metric.ball (uniformGridPoint d γ N k) r ∩ hypercube d (γ / 2), fk k y :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ k : Fin (N ^ d), ∫⁻ x in hypercube d γ, fk k x :=
          Finset.sum_le_sum fun k _ ↦ hshift_ineq k
  have hRHS : (∑ k : Fin (N ^ d), ∫⁻ x in hypercube d γ, fk k x) ≤
      ENNReal.ofReal M * volume (hypercube d γ) := by
    rw [← lintegral_finsetSum Finset.univ fun k _ ↦ hfk_meas k]
    calc ∫⁻ x in hypercube d γ, ∑ k : Fin (N ^ d), fk k x
        ≤ ∫⁻ _ in hypercube d γ, ENNReal.ofReal M := by
          refine setLIntegral_mono_ae measurable_const.aemeasurable ?_
          exact Filter.Eventually.of_forall fun x hx ↦ by
            have hpt := ENNReal.ofReal_le_ofReal (hM_bound x hx)
            rwa [ENNReal.ofReal_sum_of_nonneg fun k _ ↦ abs_nonneg _] at hpt
      _ = ENNReal.ofReal M * volume (hypercube d γ) := setLIntegral_const _ _
  have hineq := hLHS.trans hRHS
  rw [volume_hypercube_eq_local d (by positivity : 0 ≤ γ / 2),
    volume_hypercube_eq_local d hγ.le,
    show (m : ENNReal) = ENNReal.ofReal (m : ℝ) from (ENNReal.ofReal_natCast m).symm,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg m), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hM_pos.le] at hineq
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hineq
  have hpow_eq : (2 * (γ / 2)) ^ d = γ ^ d := by congr 1; ring
  have hpow2 : (2 * γ) ^ d = (2 : ℝ) ^ d * γ ^ d := mul_pow 2 γ d
  rw [hpow_eq, hpow2] at hreal
  have hγd_pos : 0 < γ ^ d := pow_pos hγ d
  have hcancel : (9 / 10 : ℝ) * (m : ℝ) ≤ M * (2 : ℝ) ^ d := by
    have : (m : ℝ) * (9 / 10 : ℝ) * γ ^ d ≤ (M * (2 : ℝ) ^ d) * γ ^ d := by linarith
    nlinarith
  linarith

end NeuralNetwork
