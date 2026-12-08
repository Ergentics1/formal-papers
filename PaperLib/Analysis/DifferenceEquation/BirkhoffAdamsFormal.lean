module

public import PaperLib.Analysis.Asymptotics.GevreyBorel.BorelRitt
public import PaperLib.Analysis.Asymptotics.PoincareScale
public import PaperLib.Analysis.DifferenceEquation.Basic
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Birkhoff–Adams Formal Series, Borel–Ritt Ansätze, and Casoratian Asymptotics

Formal asymptotic series, Borel–Ritt realizations, super-polynomial residual bounds, and Casoratian
limits for $y(n + 2) + A(n)\,y(n + 1) + B(n)\,y(n) = 0$ with all-orders Poincaré expansions along
$n^{-k}$ and $b_0 \neq 0$.

## Main declarations

- **Scales & shift calculus**: `invNatScale`, `invSqrtNatScale`, `borelRittNat`, `borelRittSqrtNat`,
  `hasAllOrdersPoincareExpansion_of_hasFPowerSeriesAt`, `genBinom`, `baLogCoeff`,
  `hasAllOrdersPoincareExpansion_shift_invNat`, `baOpCoeff`,
  `hasAllOrdersPoincareExpansion_baPowerOp`, `baSubShiftFun`, `baSubShiftCoeff`, `baSubOpCoeff`,
  `hasAllOrdersPoincareExpansion_baSubOp`.
- **Distinct roots**: `baDistinctExp`, `baDistinctCoeff`, `baDistinctAnsatz`,
  `baDistinctAnsatz_residual_isBigO`, `baDistinctAnsatz_casoratian_tendsto`.
- **Subexponential double root**: `baSubExp`, `baSubCoeff`, `baSubCoeff_one`, `baSubAnsatz`,
  `baSubAnsatz_residual_isBigO`, `baSubAnsatz_casoratian_tendsto`.
- **Frobenius double root**: `baIndicial`, `baFrobCoeff`, `baFrobAnsatz`, `baLogForcingCoeff`,
  `baFrobLogConst`, `baFrobLogShiftCoeff`, `baFrobLogAnsatzPos`, `baFrobEqualCoeff`,
  `baFrobEqualAnsatzPos`, and their residual and Casoratian theorems. -/

public section
open Filter Finset Asymptotics
open scoped Topology BigOperators
namespace DifferenceEquation

/-! ### 1. Discrete Poincaré Scales and Analytic Shift Calculus -/
section DiscreteScales
/-- Complex inverse-power scale $\varphi_k(n) = (n^{-1})^k$ on $\mathbb{N}$. -/
@[expose] noncomputable def invNatScale (k n : ℕ) : ℂ := ((n : ℂ)⁻¹) ^ k
/-- Definitional formula for `invNatScale`. -/
lemma invNatScale_def : invNatScale = fun k n : ℕ ↦ ((n : ℂ)⁻¹) ^ k := rfl
/-- Evaluation formula for `invNatScale`. -/
@[simp, grind =] lemma invNatScale_apply (k n : ℕ) : invNatScale k n = ((n : ℂ)⁻¹) ^ k := rfl
/-- Complex inverse-square-root-power scale $\psi_k(n) = ((\sqrt{n})^{-1})^k$ on $\mathbb{N}$. -/
@[expose] noncomputable def invSqrtNatScale (k n : ℕ) : ℂ := ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) ^ k
/-- Definitional formula for `invSqrtNatScale`. -/
lemma invSqrtNatScale_def :
    invSqrtNatScale = fun k n : ℕ ↦ ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) ^ k := rfl
/-- Evaluation formula for `invSqrtNatScale`. -/
@[simp, grind =] lemma invSqrtNatScale_apply (k n : ℕ) :
    invSqrtNatScale k n = ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) ^ k := rfl
/-- Canonical Borel–Ritt realization evaluated at $n^{-1}$ for $n \in \mathbb{N}$. -/
@[expose] noncomputable def borelRittNat (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  Asymptotics.borelRittRealization c (n : ℝ)⁻¹
/-- Definitional formula for `borelRittNat`. -/
lemma borelRittNat_def (c : ℕ → ℂ) :
    borelRittNat c = fun n : ℕ ↦ Asymptotics.borelRittRealization c (n : ℝ)⁻¹ := rfl
/-- Evaluation formula for `borelRittNat`. -/
@[simp, grind =] lemma borelRittNat_apply (c : ℕ → ℂ) (n : ℕ) :
    borelRittNat c n = Asymptotics.borelRittRealization c (n : ℝ)⁻¹ := rfl
/-- Canonical Borel–Ritt realization evaluated at $(\sqrt{n})^{-1}$ for $n \in \mathbb{N}$. -/
@[expose] noncomputable def borelRittSqrtNat (c : ℕ → ℂ) (n : ℕ) : ℂ :=
  Asymptotics.borelRittRealization c (Real.sqrt (n : ℝ))⁻¹
/-- Definitional formula for `borelRittSqrtNat`. -/
lemma borelRittSqrtNat_def (c : ℕ → ℂ) :
    borelRittSqrtNat c = fun n : ℕ ↦ Asymptotics.borelRittRealization c (Real.sqrt (n : ℝ))⁻¹ := rfl
/-- Evaluation formula for `borelRittSqrtNat`. -/
@[simp, grind =] lemma borelRittSqrtNat_apply (c : ℕ → ℂ) (n : ℕ) :
    borelRittSqrtNat c n = Asymptotics.borelRittRealization c (Real.sqrt (n : ℝ))⁻¹ := rfl
private lemma nat_succ_ne_zero_complex (m : ℕ) : ((m + 1 : ℕ) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
private lemma tendsto_inv_of_tendsto_atTop {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun n ↦ (g n)⁻¹) atTop (𝓝[>] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero.comp hg,
    (hg.eventually_gt_atTop 0).mono fun _ h ↦ inv_pos.mpr h⟩
private lemma tendsto_inv_nat_complex_zero : Tendsto (fun n : ℕ ↦ (n : ℂ)⁻¹) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
private lemma tendsto_inv_sqrt_nat_complex_zero :
    Tendsto (fun n : ℕ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
  simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp
    (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
private lemma isLittleO_invNat_one : (fun n : ℕ ↦ (n : ℂ)⁻¹) =o[atTop] (fun _ : ℕ ↦ (1 : ℂ)) :=
  (isLittleO_one_iff (F := ℂ)).mpr tendsto_inv_nat_complex_zero
private lemma isLittleO_invSqrtNat_one :
    (fun n : ℕ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) =o[atTop] (fun _ : ℕ ↦ (1 : ℂ)) :=
  (isLittleO_one_iff (F := ℂ)).mpr tendsto_inv_sqrt_nat_complex_zero
/-- `invNatScale` is an asymptotic scale along `atTop`. -/
theorem isAsymptoticScale_invNatScale : IsAsymptoticScale atTop invNatScale :=
  (isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)).comp_tendsto tendsto_inv_nat_complex_zero
/-- `invSqrtNatScale` is an asymptotic scale along `atTop`. -/
theorem isAsymptoticScale_invSqrtNatScale : IsAsymptoticScale atTop invSqrtNatScale :=
  (isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)).comp_tendsto tendsto_inv_sqrt_nat_complex_zero
/-- Every gauge `invNatScale k` is eventually nonzero along `atTop`. -/
lemma invNatScale_eventually_ne_zero (k : ℕ) : ∀ᶠ n in atTop, invNatScale k n ≠ 0 :=
  (eventually_ge_atTop 1).mono fun _ hn ↦
    pow_ne_zero k (inv_ne_zero (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'))
/-- Every gauge `invSqrtNatScale k` is eventually nonzero along `atTop`. -/
lemma invSqrtNatScale_eventually_ne_zero (k : ℕ) : ∀ᶠ n in atTop, invSqrtNatScale k n ≠ 0 :=
  (eventually_ge_atTop 1).mono fun _ hn ↦ pow_ne_zero k (Complex.ofReal_ne_zero.mpr
    (inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp hn))).ne')
private lemma hasAllOrdersPoincareExpansion_borelRitt_comp {g : ℕ → ℝ}
    (hg : Tendsto g atTop (𝓝[>] (0 : ℝ))) (c : ℕ → ℂ) :
    HasAllOrdersPoincareExpansion atTop (fun k n ↦ (g n : ℂ) ^ k)
      (fun n ↦ Asymptotics.borelRittRealization c (g n)) c := fun N ↦
  isBigO_norm_right.mp <| (isBigO_norm_right.mpr
    ((Asymptotics.hasAllOrdersPoincareExpansion_borelRittRealization c N).comp_tendsto hg)).congr
    (fun _ ↦ congrArg (_ - ·) <| sum_congr rfl fun _ _ ↦ by
      rw [Complex.real_smul, Complex.ofReal_pow, smul_eq_mul])
    (fun _ ↦ by simp only [Function.comp_def, ← Complex.ofReal_pow, Complex.norm_real])
/-- `borelRittNat c` admits an all-orders Poincaré expansion with coefficients `c`. -/
theorem hasAllOrdersPoincareExpansion_borelRittNat (c : ℕ → ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale (borelRittNat c) c := fun N ↦
  (hasAllOrdersPoincareExpansion_borelRitt_comp
    (tendsto_inv_of_tendsto_atTop tendsto_natCast_atTop_atTop) c N).congr
    (fun _ ↦ by simp [borelRittNat, invNatScale]) (fun _ ↦ by simp [invNatScale])
/-- `borelRittSqrtNat c` admits an all-orders Poincaré expansion with coefficients `c`. -/
theorem hasAllOrdersPoincareExpansion_borelRittSqrtNat (c : ℕ → ℂ) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale (borelRittSqrtNat c) c :=
  hasAllOrdersPoincareExpansion_borelRitt_comp
    (tendsto_inv_of_tendsto_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)) c
/-- Any complex function admitting a formal power series `p` at `0` admits an all-orders Poincaré
expansion along `z ^ k` at `𝓝 0` with coefficients `k ↦ p k (fun _ ↦ 1)`. -/
theorem hasAllOrdersPoincareExpansion_of_hasFPowerSeriesAt {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) f (fun k ↦ p k (fun _ ↦ 1)) :=
  fun N ↦ isBigO_norm_right.mp <| (hp.isBigO_sub_partialSum_pow N).congr (fun z ↦ by
    simp only [zero_add, FormalMultilinearSeries.partialSum, smul_eq_mul]
    exact congrArg (f z - ·) <| sum_congr rfl fun k _ ↦ by
      rw [show (fun _ : Fin k ↦ z) = fun _ : Fin k ↦ z • (1 : ℂ) by ext _; simp,
        ContinuousMultilinearMap.map_smul_univ]; simp [smul_eq_mul]) fun z ↦ (norm_pow z N).symm
private lemma hasAllOrdersPoincareExpansion_of_analyticAt {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) f
      (fun k ↦ iteratedDeriv k f 0 / (Nat.factorial k : ℂ)) := fun N ↦
  (hasAllOrdersPoincareExpansion_of_hasFPowerSeriesAt hf.hasFPowerSeriesAt N).congr_coeff
    fun _ _ ↦ by simp [FormalMultilinearSeries.ofScalars]
private lemma hasAllOrdersPoincareExpansion_comp_invSqrtNat {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) f c) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale
      (fun n : ℕ ↦ f (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) c := fun N ↦
  (hf N).comp_tendsto tendsto_inv_sqrt_nat_complex_zero
private lemma invSqrtNatScale_two_mul (j n : ℕ) : invSqrtNatScale (2 * j) n = invNatScale j n := by
  simp only [invSqrtNatScale, invNatScale, pow_mul]; congr 1
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_natCast]
/-- Lifting an all-orders Poincaré expansion along `invNatScale` to `invSqrtNatScale`. -/
theorem hasAllOrdersPoincareExpansion_invNat_to_invSqrtNat {f a : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f a) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale f
      (fun k ↦ if Even k then a (k / 2) else 0) := fun N ↦ by
  let M : ℕ := (N + 1) / 2
  refine ((hf M).trans <| (isAsymptoticScale_invSqrtNatScale.isBigO_of_le
    (show N ≤ 2 * M by omega)).congr_left fun n ↦ invSqrtNatScale_two_mul M n).congr_left
    fun n ↦ congrArg (f n - ·) <| Eq.symm ?_
  dsimp only [M]; clear hf M; induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih]; by_cases h : Even N
    · rcases h with ⟨j, rfl⟩
      rw [show (j + j + 1 + 1) / 2 = j + 1 by omega, show (j + j + 1) / 2 = j by omega,
        sum_range_succ, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨j, rfl⟩ hn),
        show j + j = 2 * j by omega, show (2 * j) / 2 = j by omega, invSqrtNatScale_two_mul]
    · rw [ite_eq_right_iff.mpr (fun he ↦ absurd he h), smul_zero, add_zero,
        show (N + 1 + 1) / 2 = (N + 1) / 2 by rw [Nat.even_iff] at h; omega]
private lemma isBigO_of_allZero_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) (hc : ∀ k, c k = 0) (M : ℕ) :
    f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := isBigO_norm_right.mp ((isBigO_norm_right.mpr
  (hf M)).congr (fun _ ↦ by simp [hc]) (fun _ ↦ by simp [invNatScale]))
private lemma isBigO_of_allZero_invSqrtNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) (hc : ∀ k, c k = 0) (M : ℕ) :
    f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := isBigO_norm_right.mp ((isBigO_norm_right.mpr
  (hf (2 * M))).congr (fun _ ↦ by simp [hc])
    fun n ↦ by rw [invSqrtNatScale_two_mul]; simp [invNatScale])
private lemma sum_range_sub_swap (N : ℕ) (F : ℕ → ℕ → ℂ) :
    ∑ j ∈ range N, ∑ l ∈ range (N - j), F j l =
      ∑ s ∈ range N, ∑ j ∈ range (s + 1), F j (s - j) := by induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, ← ih, Nat.add_sub_cancel_left, sum_range_one,
      sum_range_succ]; simp only [Nat.sub_self, ← add_assoc]; congr 1; rw [← sum_add_distrib]
    exact sum_congr rfl fun j hj ↦ by
      rw [show N + 1 - j = (N - j) + 1 by have := mem_range.mp hj; omega, sum_range_succ]
private lemma hasAllOrdersPoincareExpansion_weighted_shift {ψ f c : ℕ → ℂ} (h : ℕ)
    {E K : ℕ → ℕ → ℂ} (hf : HasAllOrdersPoincareExpansion atTop (fun k n ↦ ψ n ^ k) f c)
    (hE : ∀ j : ℕ, HasAllOrdersPoincareExpansion atTop (fun k n ↦ ψ n ^ k) (E j) (K j))
    (hshift : ∀ N : ℕ, (fun n : ℕ ↦ ψ (n + h) ^ N) =O[atTop] (fun n : ℕ ↦ ψ n ^ N))
    (hcompat : ∀ j : ℕ, ∀ᶠ n in atTop, E 0 n * ψ (n + h) ^ j = ψ n ^ j * E j n) :
    HasAllOrdersPoincareExpansion atTop (fun k n ↦ ψ n ^ k) (fun n ↦ E 0 n * f (n + h))
      (fun s ↦ ∑ j ∈ range (s + 1), K j (s - j) * c j) := fun N ↦ by
  have hpart1 : (fun n : ℕ ↦ E 0 n * (f (n + h) - ∑ j ∈ range N, ψ (n + h) ^ j • c j)) =O[atTop]
      (fun n ↦ ψ n ^ N) := (((hasPoincareExpansion_zero.mp (hE 0 0)).congr_right fun _ ↦
    pow_zero _).mul (((hf N).comp_tendsto (tendsto_add_atTop_nat h)).trans (hshift N))).congr_right
    fun _ ↦ one_mul _
  have hpart2 : (fun n : ℕ ↦ ∑ j ∈ range N, ψ n ^ j * c j *
      (E j n - ∑ l ∈ range (N - j), ψ n ^ l * K j l)) =O[atTop] (fun n ↦ ψ n ^ N) :=
    IsBigO.fun_sum fun j hj ↦ ((((isBigO_refl (fun n ↦ ψ n ^ j) atTop).const_mul_left (c j)
      ).congr_left fun _ ↦ mul_comm _ _).mul (hE j (N - j))).congr (fun _ ↦ by simp [smul_eq_mul])
      (fun _ ↦ by rw [← pow_add, Nat.add_sub_of_le (mem_range.mp hj).le])
  refine (hpart1.add hpart2).congr' ?_ EventuallyEq.rfl
  filter_upwards [(eventually_all_finset (range N)).mpr fun j _ ↦ hcompat j] with n hn
  have hreidx : ∑ j ∈ range N, ∑ l ∈ range (N - j), ψ n ^ j * c j * (ψ n ^ l * K j l) =
      ∑ s ∈ range N, ψ n ^ s • ∑ j ∈ range (s + 1), K j (s - j) * c j := by
    rw [sum_range_sub_swap N (fun j l ↦ ψ n ^ j * c j * (ψ n ^ l * K j l))]
    refine sum_congr rfl fun s _ ↦ ?_; rw [smul_eq_mul, mul_sum]
    exact sum_congr rfl fun j hj ↦ by
      calc ψ n ^ j * c j * (ψ n ^ (s - j) * K j (s - j))
          = (ψ n ^ j * ψ n ^ (s - j)) * (K j (s - j) * c j) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  rw [mul_sub, show ∑ j ∈ range N, ψ n ^ j * c j * (E j n - ∑ l ∈ range (N - j), ψ n ^ l * K j l) =
      ∑ j ∈ range N, ψ n ^ j * c j * E j n -
        ∑ j ∈ range N, ∑ l ∈ range (N - j), ψ n ^ j * c j * (ψ n ^ l * K j l) by
      rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ ↦ by rw [mul_sub, mul_sum],
    show E 0 n * ∑ j ∈ range N, ψ (n + h) ^ j • c j = ∑ j ∈ range N, ψ n ^ j * c j * E j n by
      rw [mul_sum]; exact sum_congr rfl fun j hj ↦ by rw [smul_eq_mul, ← mul_assoc, hn j hj]; ring,
    hreidx]; ring
private lemma sum_antidiagonal_shift_swap (a c : ℕ → ℂ) (K : ℕ → ℕ → ℂ) (s : ℕ) :
    ∑ ij ∈ antidiagonal s, a ij.1 * (∑ j ∈ range (ij.2 + 1), K j (ij.2 - j) * c j) =
      ∑ j ∈ range (s + 1), (∑ l ∈ range (s - j + 1), K j l * a (s - j - l)) * c j := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; dsimp only
  rw [show s.succ = s + 1 from rfl, ← Finset.sum_range_reflect
    (fun k ↦ a k * ∑ j ∈ range (s - k + 1), K j (s - k - j) * c j) (s + 1)]
  trans ∑ j ∈ range (s + 1), ∑ l ∈ range (s + 1 - j), a (s - (j + l)) * (K j l * c j)
  · rw [sum_range_sub_swap (s + 1) (fun j l ↦ a (s - (j + l)) * (K j l * c j))]
    refine sum_congr rfl fun k hk ↦ ?_
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_sum]
    exact sum_congr rfl fun j hj ↦ by rw [Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  · refine sum_congr rfl fun j hj ↦ ?_
    rw [show s + 1 - j = s - j + 1 by have := mem_range.mp hj; omega, sum_mul]
    exact sum_congr rfl fun _ _ ↦ by rw [Nat.sub_add_eq]; ring
private lemma sum_antidiagonal_comm (b c : ℕ → ℂ) (s : ℕ) :
    ∑ ij ∈ antidiagonal s, b ij.1 * c ij.2 = ∑ j ∈ range (s + 1), b (s - j) * c j := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Finset.sum_range_reflect (fun j ↦ b (s - j) * c j) (s + 1)]
  exact sum_congr rfl fun _ hk ↦ by simp [Nat.sub_sub_self (Nat.lt_succ_iff.mp (mem_range.mp hk))]
end DiscreteScales
section BinomialLogAndShift
/-- Generalized complex binomial coefficient $\binom{\beta}{k}$. -/
@[expose] noncomputable def genBinom (β : ℂ) (k : ℕ) : ℂ :=
  (∏ i ∈ range k, (β - (i : ℂ))) / (Nat.factorial k : ℂ)
/-- Definitional formula for `genBinom`. -/
lemma genBinom_def (β : ℂ) (k : ℕ) :
    genBinom β k = (∏ i ∈ range k, (β - (i : ℂ))) / (Nat.factorial k : ℂ) := rfl
/-- Base value `genBinom β 0 = 1`. -/
@[simp, grind =] lemma genBinom_zero (β : ℂ) : genBinom β 0 = 1 := by simp [genBinom]
/-- First-order value `genBinom β 1 = β`. -/
@[simp, grind =] lemma genBinom_one (β : ℂ) : genBinom β 1 = β := by simp [genBinom]
/-- Second-order value `genBinom β 2 = β * (β - 1) / 2`. -/
lemma genBinom_two (β : ℂ) : genBinom β 2 = β * (β - 1) / 2 := by
  simp [genBinom, prod_range_succ, Nat.factorial]
private lemma genBinom_eq_ringChoose (β : ℂ) (k : ℕ) : genBinom β k = Ring.choose β k := by
  rw [genBinom, div_eq_iff (by exact_mod_cast Nat.factorial_ne_zero k), mul_comm, ← nsmul_eq_mul,
    ← Ring.descPochhammer_eq_factorial_smul_choose]; induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, descPochhammer_succ_right, Polynomial.smeval_mul,
      Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, ih]; simp
private lemma hasAllOrdersPoincareExpansion_comp_const_mul {f : ℂ → ℂ}
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt f p 0) (c : ℂ) :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) (fun z ↦ f (c * z))
      (fun k ↦ c ^ k * p k (fun _ ↦ 1)) := by
  let u : ℂ →L[ℂ] ℂ := c • ContinuousLinearMap.id ℂ ℂ
  have hps : HasFPowerSeriesAt (fun z : ℂ ↦ f (c * z)) (p.compContinuousLinearMap u) 0 := by
    have h0 : HasFPowerSeriesAt f p (u 0) := by simpa [u] using hp
    simpa [Function.comp_def, u] using h0.compContinuousLinearMap (u := u) (x := (0 : ℂ))
  exact fun N ↦ (hasAllOrdersPoincareExpansion_of_hasFPowerSeriesAt hps N).congr_coeff fun k _ ↦ by
    have hcomp : (u ∘ fun _ : Fin k ↦ (1 : ℂ)) = fun _ : Fin k ↦ c • (1 : ℂ) := by
      ext _; simp [u]
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply, hcomp,
      ContinuousMultilinearMap.map_smul_univ]; simp [smul_eq_mul]
private lemma hasAllOrdersPoincareExpansion_one_add_mul_cpow_nhds (c β : ℂ) :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k)
      (fun z ↦ (1 + c * z) ^ β) (fun k ↦ c ^ k * genBinom β k) := fun N ↦
  (hasAllOrdersPoincareExpansion_comp_const_mul
    (Complex.one_add_cpow_hasFPowerSeriesAt_zero (a := β)) c N).congr_coeff fun _ _ ↦ by
      rw [binomialSeries_apply, genBinom_eq_ringChoose]
      simp [List.ofFn_const, List.prod_replicate, smul_eq_mul]
/-- All-orders Poincaré expansion of `n ↦ (1 + h * n⁻¹) ^ β` along `invNatScale`. -/
theorem hasAllOrdersPoincareExpansion_one_add_cpow (h : ℕ) (β : ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ β) (fun k ↦ (h : ℂ) ^ k * genBinom β k) := fun N ↦
  (hasAllOrdersPoincareExpansion_one_add_mul_cpow_nhds (h : ℂ) β N).comp_tendsto
    tendsto_inv_nat_complex_zero
/-- Logarithmic expansion coefficients of $\log(1 + h z)$. -/
@[expose] noncomputable def baLogCoeff (h : ℕ) : ℕ → ℂ
  | 0 => 0 | k + 1 => (-1 : ℂ) ^ k * (h : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)
/-- Base value `baLogCoeff h 0 = 0`. -/
@[simp, grind =] lemma baLogCoeff_zero (h : ℕ) : baLogCoeff h 0 = 0 := rfl
/-- Successor value of `baLogCoeff`. -/
@[simp, grind =] lemma baLogCoeff_succ (h k : ℕ) :
    baLogCoeff h (k + 1) = (-1 : ℂ) ^ k * (h : ℂ) ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := rfl
/-- All-orders Poincaré expansion of `n ↦ Complex.log (1 + h * n⁻¹)` along `invNatScale`. -/
theorem hasAllOrdersPoincareExpansion_log_one_add (h : ℕ) :
    HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ Complex.log (1 + (h : ℂ) * (n : ℂ)⁻¹)) (baLogCoeff h) := fun N ↦
  ((hasAllOrdersPoincareExpansion_comp_const_mul hasFPowerSeriesAt_clog_one_add (h : ℂ) N
    ).congr_coeff fun k _ ↦ by
      simp only [FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.ofFn_const, List.prod_replicate,
        one_pow, smul_eq_mul, mul_one]
      rcases k with _ | k
      · simp
      · rw [baLogCoeff_succ, pow_succ]; ring).comp_tendsto tendsto_inv_nat_complex_zero
private lemma one_add_h_div_ne_zero (h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (1 + (h : ℂ) * (n : ℂ)⁻¹) ≠ 0 := by
  simpa using Complex.ofReal_ne_zero.mpr (by positivity : (0 : ℝ) < 1 + (h : ℝ) * (n : ℝ)⁻¹).ne'
private lemma cpow_add_h_div (h : ℕ) (α : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    ((n + h : ℕ) : ℂ) ^ α = (n : ℂ) ^ α * (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ α := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have hcp := Complex.mul_cpow_ofReal_nonneg hn0.le
    (by positivity : (0 : ℝ) ≤ 1 + (h : ℝ) * (n : ℝ)⁻¹) α
  rw [← Complex.ofReal_mul, ← show ((n + h : ℕ) : ℝ) = (n : ℝ) * (1 + (h : ℝ) * (n : ℝ)⁻¹) by
    push_cast; field_simp [hn0.ne']] at hcp; simpa using hcp
private lemma cpow_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) (α : ℂ) : (n : ℂ) ^ α ≠ 0 := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne')]
  exact Complex.exp_ne_zero _
/-- Shifted power expansion along `invNatScale`. -/
theorem hasAllOrdersPoincareExpansion_shift_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) (h : ℕ) (α : ℂ) :
    HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ α * f (n + h))
      (fun s ↦ ∑ j ∈ range (s + 1), (h : ℂ) ^ (s - j) * genBinom (α - (j : ℂ)) (s - j) * c j) := by
  refine (hasAllOrdersPoincareExpansion_weighted_shift h (ψ := fun n : ℕ ↦ (n : ℂ)⁻¹)
    (E := fun j n ↦ (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ (α - (j : ℂ)))
    (K := fun j l ↦ (h : ℂ) ^ l * genBinom (α - (j : ℂ)) l) hf
    (fun j ↦ hasAllOrdersPoincareExpansion_one_add_cpow h (α - (j : ℂ)))
    (fun N ↦ isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      simp only [norm_pow, norm_inv, Complex.norm_natCast, one_mul]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by exact_mod_cast Nat.succ_le_iff.mp hn)
        (by exact_mod_cast Nat.le_add_right n h)) N⟩)
    (fun j ↦ (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      rw [show ((n + h : ℕ) : ℂ)⁻¹ = (n : ℂ)⁻¹ * (1 + (h : ℂ) * (n : ℂ)⁻¹)⁻¹ by
          rw [← mul_inv]; congr 1; push_cast; field_simp [hn0],
        mul_pow, show ((1 + (h : ℂ) * (n : ℂ)⁻¹)⁻¹) ^ j = (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ (-(j : ℂ)) by
          rw [Complex.cpow_neg, Complex.cpow_natCast, inv_pow],
        sub_eq_add_neg α (j : ℂ), Complex.cpow_add _ _ (one_add_h_div_ne_zero h hn)]
      simp only [Nat.cast_zero, sub_zero]; ring)).congr_left (Eventually.of_forall fun _ ↦ by simp)
end BinomialLogAndShift
section PowerOperator
/-- Formal difference-operator coefficient for the power ansatz $r^n n^\beta$. -/
@[expose] noncomputable def baOpCoeff (a b : ℕ → ℂ) (r β : ℂ) (m : ℕ) : ℂ :=
  r ^ 2 * (2 : ℂ) ^ m * genBinom β m + r * (∑ l ∈ range (m + 1), genBinom β l * a (m - l)) + b m
/-- Definitional formula for `baOpCoeff`. -/
lemma baOpCoeff_def (a b : ℕ → ℂ) (r β : ℂ) (m : ℕ) : baOpCoeff a b r β m =
    r ^ 2 * (2 : ℂ) ^ m * genBinom β m +
      r * (∑ l ∈ range (m + 1), genBinom β l * a (m - l)) + b m := rfl
/-- Order-$0$ evaluation of `baOpCoeff`. -/
@[simp, grind =] lemma baOpCoeff_zero (a b : ℕ → ℂ) (r β : ℂ) :
    baOpCoeff a b r β 0 = r ^ 2 + a 0 * r + b 0 := by simp [baOpCoeff]; ring
/-- Order-$1$ evaluation of `baOpCoeff`. -/
lemma baOpCoeff_one (a b : ℕ → ℂ) (r β : ℂ) :
    baOpCoeff a b r β 1 = β * (2 * r ^ 2 + a 0 * r) + (a 1 * r + b 1) := by
  simp [baOpCoeff, sum_range_succ]; ring
/-- Order-$2$ evaluation of `baOpCoeff`. -/
lemma baOpCoeff_two (a b : ℕ → ℂ) (r β : ℂ) : baOpCoeff a b r β 2 =
    β * (β - 1) / 2 * (4 * r ^ 2 + a 0 * r) + (a 1 * β + a 2) * r + b 2 := by
  simp [baOpCoeff, sum_range_succ, genBinom_two]; ring
/-- Master power-operator expansion lemma along `invNatScale`. -/
theorem hasAllOrdersPoincareExpansion_baPowerOp {A B f a b c : ℕ → ℂ} {r α : ℂ} (hr : r ≠ 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦
        let y : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ α * f m
        (y (n + 2) + A n * y (n + 1) + B n * y n) / (r ^ n * (n : ℂ) ^ α))
      (fun s ↦ ∑ j ∈ range (s + 1), baOpCoeff a b r (α - (j : ℂ)) (s - j) * c j) := fun N ↦
  ((((((hasAllOrdersPoincareExpansion_shift_invNat hf 2 α).const_smul (r ^ 2)).add
    ((hA.mul_pow isLittleO_invNat_one
      (hasAllOrdersPoincareExpansion_shift_invNat hf 1 α)).const_smul r)).add
    (hB.mul_pow isLittleO_invNat_one hf)).congr_left ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hnc := cpow_nat_ne_zero hn α; have hrn := pow_ne_zero n hr
      simp only [Pi.add_apply, smul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [cpow_add_h_div 2 α hn, cpow_add_h_div 1 α hn]; push_cast
      simp only [pow_add]; field_simp [hrn, hnc])) N).congr_coeff fun s _ ↦ by
    simp only [Pi.add_apply, smul_eq_mul, Nat.cast_one, one_pow, one_mul]
    rw [sum_antidiagonal_shift_swap a c (fun j l ↦ genBinom (α - (j : ℂ)) l) s,
      sum_antidiagonal_comm b c s, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by simp only [baOpCoeff, Nat.cast_ofNat]; ring
end PowerOperator
section SubexponentialOperator
/-- Analytic shift kernel $\Phi_h(\gamma, \beta; z)$. -/
@[expose] noncomputable def baSubShiftFun (h : ℕ) (γ β z : ℂ) : ℂ :=
  Complex.exp (γ * (h : ℂ) * z / ((1 + (h : ℂ) * z ^ 2) ^ (1 / 2 : ℂ) + 1)) *
    (1 + (h : ℂ) * z ^ 2) ^ β
/-- Definitional formula for `baSubShiftFun`. -/
lemma baSubShiftFun_def (h : ℕ) (γ β z : ℂ) : baSubShiftFun h γ β z =
    Complex.exp (γ * (h : ℂ) * z / ((1 + (h : ℂ) * z ^ 2) ^ (1 / 2 : ℂ) + 1)) *
      (1 + (h : ℂ) * z ^ 2) ^ β := rfl
/-- `baSubShiftFun h γ β` is analytic at `z = 0`. -/
theorem analyticAt_baSubShiftFun (h : ℕ) (γ β : ℂ) : AnalyticAt ℂ (baSubShiftFun h γ β) 0 := by
  have hquad : AnalyticAt ℂ (fun z : ℂ ↦ 1 + (h : ℂ) * z ^ 2) 0 :=
    analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))
  have hslit : (1 : ℂ) + (h : ℂ) * (0 : ℂ) ^ 2 ∈ Complex.slitPlane := by simp
  exact (((((analyticAt_const.mul analyticAt_const).mul analyticAt_id).div
    ((hquad.cpow analyticAt_const hslit).add analyticAt_const) (by norm_num)).cexp).mul
    (hquad.cpow analyticAt_const hslit))
/-- Taylor coefficients of `baSubShiftFun h γ β` at `z = 0`. -/
@[expose] noncomputable def baSubShiftCoeff (h : ℕ) (γ β : ℂ) (k : ℕ) : ℂ :=
  iteratedDeriv k (baSubShiftFun h γ β) 0 / (Nat.factorial k : ℂ)
/-- Definitional formula for `baSubShiftCoeff`. -/
lemma baSubShiftCoeff_def (h : ℕ) (γ β : ℂ) (k : ℕ) :
    baSubShiftCoeff h γ β k = iteratedDeriv k (baSubShiftFun h γ β) 0 / (Nat.factorial k : ℂ) := rfl
/-- All-orders Poincaré expansion of `baSubShiftFun h γ β` at `𝓝 0`. -/
theorem hasAllOrdersPoincareExpansion_baSubShiftFun (h : ℕ) (γ β : ℂ) :
    HasAllOrdersPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k)
      (baSubShiftFun h γ β) (baSubShiftCoeff h γ β) :=
  hasAllOrdersPoincareExpansion_of_analyticAt (analyticAt_baSubShiftFun h γ β)
private lemma hasPoincareExpansion_one_add_mul_sq_cpow (h : ℕ) (β : ℂ) :
    HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) (fun z : ℂ ↦ (1 + (h : ℂ) * z ^ 2) ^ β)
      (fun k ↦ match k with
        | 0 => 1 | 1 => 0 | 2 => β * (h : ℂ) | 3 => 0 | _ => β * (β - 1) / 2 * (h : ℂ) ^ 2) 5 :=
  (((hasAllOrdersPoincareExpansion_one_add_mul_cpow_nhds (h : ℂ) β 3).comp_tendsto
    (by simpa using (continuous_pow 2).tendsto (0 : ℂ) : Tendsto (fun z : ℂ ↦ z ^ 2) (𝓝 0) (𝓝 0))
    ).trans <| ((isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)).isBigO_of_le (by omega : 5 ≤ 6)
    ).congr_left fun _ ↦ by dsimp only [Function.comp_def]; ring).congr_left fun _ ↦ by
      simp only [Function.comp_def, sum_range_succ, range_zero, sum_empty, zero_add, smul_eq_mul,
        genBinom_zero, genBinom_one, genBinom_two]; ring
private noncomputable def baSubShiftOrder5 (h : ℕ) (γ β : ℂ) : ℕ → ℂ
  | 0 => 1 | 1 => γ * (h : ℂ) / 2 | 2 => γ ^ 2 * (h : ℂ) ^ 2 / 8 + β * (h : ℂ)
  | 3 => γ ^ 3 * (h : ℂ) ^ 3 / 48 - γ * (h : ℂ) ^ 2 / 8 + γ * β * (h : ℂ) ^ 2 / 2
  | _ => γ ^ 4 * (h : ℂ) ^ 4 / 384 - γ ^ 2 * (h : ℂ) ^ 3 / 16 +
      γ ^ 2 * β * (h : ℂ) ^ 3 / 8 + β * (β - 1) * (h : ℂ) ^ 2 / 2
private lemma baSubShiftFun_order5_expansion (h : ℕ) (γ β : ℂ) :
    HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) (baSubShiftFun h γ β)
      (baSubShiftOrder5 h γ β) 5 := by
  let u : ℂ → ℂ := fun z ↦ (1 + (h : ℂ) * z ^ 2) ^ (1 / 2 : ℂ)
  let w : ℂ → ℂ := fun z ↦ γ * (h : ℂ) * z / (u z + 1)
  have hid1 : (fun z : ℂ ↦ z) =o[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (1 : ℂ)) :=
    (isLittleO_one_iff (F := ℂ)).mpr tendsto_id
  have hu4 : (fun z : ℂ ↦ u z - (1 + (h : ℂ) / 2 * z ^ 2)) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 4) :=
    IsBigO.congr_left ((hasPoincareExpansion_one_add_mul_sq_cpow h (1 / 2 : ℂ)).mono
      (isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)) (by omega : 4 ≤ 5)) fun _ ↦ by
      simp only [u, sum_range_succ, range_zero, sum_empty, zero_add, smul_eq_mul]; ring
  have hu_tend : Tendsto (fun z : ℂ ↦ u z + 1) (𝓝 0) (𝓝 (2 : ℂ)) := by
    have hcont : ContinuousAt u 0 := (AnalyticAt.cpow (analyticAt_const.add
      (analyticAt_const.mul (analyticAt_id.pow 2))) analyticAt_const (by simp)).continuousAt
    simpa [u, one_add_one_eq_two] using hcont.tendsto.add (tendsto_const_nhds (x := (1 : ℂ)))
  have hv4 : (fun z : ℂ ↦ (u z + 1)⁻¹ - (1 / 2 - (h : ℂ) / 8 * z ^ 2)) =O[𝓝 (0 : ℂ)]
      (fun z : ℂ ↦ z ^ 4) := ((((hu_tend.inv₀ (by norm_num)).isBigO_one ℂ).mul (((hu4.neg_left.mul
    (((continuous_const.sub (continuous_const.mul (continuous_pow 2))).tendsto 0).isBigO_one ℂ :
      (fun z : ℂ ↦ (1 / 2 : ℂ) - (h : ℂ) / 8 * z ^ 2) =O[𝓝 (0 : ℂ)] (fun _ : ℂ ↦ (1 : ℂ)))
    ).congr_right fun _ ↦ mul_one _).add ((isBigO_refl (fun z : ℂ ↦ z ^ 4) (𝓝 0)).const_mul_left
      ((h : ℂ) ^ 2 / 16)))).congr_right fun _ ↦ one_mul _).congr'
    (hu_tend.eventually_ne (by norm_num : (2 : ℂ) ≠ 0) |>.mono fun _ hz ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply]; field_simp [hz]; ring) EventuallyEq.rfl
  have hw_exp : HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) w
      (fun k ↦ match k with | 1 => γ * (h : ℂ) / 2 | 3 => -(γ * (h : ℂ) ^ 2 / 8) | _ => 0) 5 :=
    (((isBigO_refl (fun z : ℂ ↦ z) (𝓝 0)).const_mul_left (γ * (h : ℂ))).mul hv4).congr
      (fun _ ↦ by simp only [w, div_eq_mul_inv, sum_range_succ, range_zero, sum_empty, zero_add,
        smul_eq_mul]; ring) (fun _ ↦ by ring)
  have hw1 : w =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z) :=
    (hw_exp.mono (isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)) (by omega : 1 ≤ 5)).congr
      (fun _ ↦ by simp) (fun z ↦ pow_one z)
  have hexp_w : (fun z : ℂ ↦ Complex.exp (w z) -
      (1 + w z + w z ^ 2 / 2 + w z ^ 3 / 6 + w z ^ 4 / 24)) =O[𝓝 (0 : ℂ)] (fun z : ℂ ↦ z ^ 5) :=
    ((IsBigO.congr_left (hasAllOrdersPoincareExpansion_of_analyticAt analyticAt_cexp 5) fun _ ↦ by
      have hd : ∀ k : ℕ, iteratedDeriv k Complex.exp 0 = 1 := fun k ↦ by
        simpa using congrFun (iteratedDeriv_cexp_const_mul k 1) 0
      simp only [sum_range_succ, range_zero, sum_empty, zero_add, smul_eq_mul, hd,
        Nat.factorial]; ring :
      (fun t : ℂ ↦ Complex.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) =O[𝓝 (0 : ℂ)]
        (fun t : ℂ ↦ t ^ 5)).comp_tendsto
      ((isLittleO_one_iff (F := ℂ)).mp (hw1.trans_isLittleO hid1))).trans (hw1.pow 5)
  have hconst1 : HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) (fun _ : ℂ ↦ (1 : ℂ))
      (fun k ↦ if k = 0 then 1 else 0) 5 :=
    (isBigO_zero (fun z : ℂ ↦ z ^ 5) (𝓝 0)).congr_left fun _ ↦ by simp
  have hw2 := hw_exp.mul_pow hid1 hw_exp; have hw3 := hw2.mul_pow hid1 hw_exp
  have hpoly := (((hconst1.add hw_exp).add (hw2.const_smul (1 / 2 : ℂ))).add
    (hw3.const_smul (1 / 6 : ℂ))).add ((hw3.mul_pow hid1 hw_exp).const_smul (1 / 24 : ℂ))
  have hsub_add : ∀ {f g : ℂ → ℂ} {c : ℕ → ℂ}, (fun z ↦ f z - g z) =O[𝓝 (0 : ℂ)] (fun z ↦ z ^ 5) →
      HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) g c 5 →
      HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) f c 5 :=
    fun hfg hg ↦ (hfg.add hg).congr_left fun _ ↦ by abel
  have hexp_exp : HasPoincareExpansion (𝓝 (0 : ℂ)) (fun k z ↦ z ^ k) (fun z ↦ Complex.exp (w z))
      (fun k ↦ match k with
        | 0 => 1 | 1 => γ * (h : ℂ) / 2 | 2 => γ ^ 2 * (h : ℂ) ^ 2 / 8
        | 3 => γ ^ 3 * (h : ℂ) ^ 3 / 48 - γ * (h : ℂ) ^ 2 / 8
        | _ => γ ^ 4 * (h : ℂ) ^ 4 / 384 - γ ^ 2 * (h : ℂ) ^ 3 / 16) 5 :=
    (hsub_add (hexp_w.congr_left fun _ ↦ by simp only [Pi.add_apply, smul_eq_mul]; ring) hpoly
      ).congr_coeff fun k hk ↦ by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
          rfl | rfl | rfl | rfl | rfl <;>
          simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ] <;> ring
  exact (hexp_exp.mul_pow hid1 (hasPoincareExpansion_one_add_mul_sq_cpow h β)).congr_coeff
    fun k hk ↦ by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with
        rfl | rfl | rfl | rfl | rfl <;>
        simp [baSubShiftOrder5, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          sum_range_succ] <;> ring
private lemma baSubShiftCoeff_eq_of_order5 (h : ℕ) (γ β : ℂ) {k : ℕ} (hk : k ≤ 4) :
    baSubShiftCoeff h γ β k = baSubShiftOrder5 h γ β k := HasPoincareExpansion.coeff_unique
  ((isAsymptoticScale_pow_nhds_zero (𝕜 := ℂ)).mono nhdsWithin_le_nhds)
  (fun j _ ↦ eventually_nhdsWithin_of_forall fun _ hz ↦ pow_ne_zero j hz :
    ∀ j ≤ 4, ∀ᶠ z : ℂ in 𝓝[≠] (0 : ℂ), z ^ j ≠ 0)
  (IsBigO.mono (hasAllOrdersPoincareExpansion_baSubShiftFun h γ β 5) nhdsWithin_le_nhds)
  (IsBigO.mono (baSubShiftFun_order5_expansion h γ β) nhdsWithin_le_nhds) k hk
/-- Order-$0$ value `baSubShiftCoeff h γ β 0 = 1`. -/
@[simp, grind =] lemma baSubShiftCoeff_zero (h : ℕ) (γ β : ℂ) : baSubShiftCoeff h γ β 0 = 1 :=
  baSubShiftCoeff_eq_of_order5 h γ β (by omega)
/-- Order-$1$ value `baSubShiftCoeff h γ β 1 = γ * h / 2`. -/
lemma baSubShiftCoeff_one (h : ℕ) (γ β : ℂ) : baSubShiftCoeff h γ β 1 = γ * (h : ℂ) / 2 :=
  baSubShiftCoeff_eq_of_order5 h γ β (by omega)
/-- Order-$2$ value of `baSubShiftCoeff`. -/
lemma baSubShiftCoeff_two (h : ℕ) (γ β : ℂ) :
    baSubShiftCoeff h γ β 2 = γ ^ 2 * (h : ℂ) ^ 2 / 8 + β * (h : ℂ) :=
  baSubShiftCoeff_eq_of_order5 h γ β (by omega)
/-- Order-$3$ value of `baSubShiftCoeff`. -/
lemma baSubShiftCoeff_three (h : ℕ) (γ β : ℂ) : baSubShiftCoeff h γ β 3 =
    γ ^ 3 * (h : ℂ) ^ 3 / 48 - γ * (h : ℂ) ^ 2 / 8 + γ * β * (h : ℂ) ^ 2 / 2 :=
  baSubShiftCoeff_eq_of_order5 h γ β (by omega)
/-- Order-$4$ value of `baSubShiftCoeff`. -/
lemma baSubShiftCoeff_four (h : ℕ) (γ β : ℂ) : baSubShiftCoeff h γ β 4 =
    γ ^ 4 * (h : ℂ) ^ 4 / 384 - γ ^ 2 * (h : ℂ) ^ 3 / 16 +
      γ ^ 2 * β * (h : ℂ) ^ 3 / 8 + β * (β - 1) * (h : ℂ) ^ 2 / 2 :=
  baSubShiftCoeff_eq_of_order5 h γ β (by omega)
private lemma sqrt_nat_ne_zero {n : ℕ} (hn : 1 ≤ n) : (Real.sqrt (n : ℝ) : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Nat.succ_le_iff.mp hn)).ne'
private lemma cexp_sqrt_add (γ : ℂ) (h n : ℕ) :
    Complex.exp (γ * (Real.sqrt ((n + h : ℕ) : ℝ) : ℂ)) =
      Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) *
        Complex.exp (γ * ((Real.sqrt ((n + h : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) := by
  rw [← Complex.exp_add]; congr 1; ring
private lemma sqrt_add_h_eq (h : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt ((n + h : ℕ) : ℝ) = Real.sqrt (n : ℝ) * Real.sqrt (1 + (h : ℝ) * (n : ℝ)⁻¹) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  rw [← Real.sqrt_mul hn0.le]; congr 1; push_cast; field_simp [hn0.ne']
private lemma baSubShiftFun_eval_invSqrt (h : ℕ) (γ β : ℂ) {n : ℕ} (hn : 1 ≤ n) :
    baSubShiftFun h γ β (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) =
      Complex.exp (γ * ((Real.sqrt ((n + h : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) *
        (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ β := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have hsq : ((((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) ^ 2 = (n : ℂ)⁻¹ := by
    simpa [invSqrtNatScale, invNatScale] using invSqrtNatScale_two_mul 1 n
  have hsqrt_add : (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (1 + (h : ℝ) * (n : ℝ)⁻¹) : ℝ) : ℂ) := by
    have hcp := Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ 1 + (h : ℝ) * (n : ℝ)⁻¹) (1 / 2 : ℝ)
    rw [Real.sqrt_eq_rpow]; push_cast at hcp ⊢; exact hcp.symm
  have hrat : (h : ℝ) * (Real.sqrt (n : ℝ))⁻¹ / (Real.sqrt (1 + (h : ℝ) * (n : ℝ)⁻¹) + 1) =
      Real.sqrt ((n + h : ℕ) : ℝ) - Real.sqrt (n : ℝ) := by
    rw [sqrt_add_h_eq h hn,
      div_eq_iff (by positivity : (0 : ℝ) < Real.sqrt (1 + (h : ℝ) * (n : ℝ)⁻¹) + 1).ne']
    calc (h : ℝ) * (Real.sqrt (n : ℝ))⁻¹ = Real.sqrt (n : ℝ) * ((1 + (h : ℝ) * (n : ℝ)⁻¹) - 1) := by
          field_simp [(Real.sqrt_pos.mpr hn0).ne', hn0.ne']; rw [Real.sq_sqrt hn0.le]; ring
      _ = Real.sqrt (n : ℝ) * (Real.sqrt (1 + (h : ℝ) * (n : ℝ)⁻¹) ^ 2 - 1) := by
          rw [Real.sq_sqrt (by positivity)]
      _ = _ := by ring
  simp only [baSubShiftFun, hsq, hsqrt_add]; congr 2
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hrat
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_sub, Complex.ofReal_natCast] at hcast
  rw [mul_assoc, mul_div_assoc, hcast]
private lemma invSqrtNatScale_add_eq (h j : ℕ) {n : ℕ} (hn : 1 ≤ n) : invSqrtNatScale j (n + h) =
    invSqrtNatScale j n * (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ (-(j : ℂ) / 2) := by
  have h1 : (0 : ℝ) < 1 + (h : ℝ) * (n : ℝ)⁻¹ := by positivity
  simp only [invSqrtNatScale_apply, sqrt_add_h_eq h hn, mul_inv, Real.sqrt_eq_rpow (1 + _),
    ← Real.rpow_neg h1.le, Complex.ofReal_mul, mul_pow]
  congr 1; rw [← Complex.ofReal_pow, ← Real.rpow_mul_natCast h1.le]
  have hEq := Complex.ofReal_cpow h1.le (-(1 / 2 : ℝ) * (j : ℝ))
  push_cast at hEq ⊢; rw [hEq]; congr 1; ring
/-- Shifted subexponential expansion along `invSqrtNatScale`. -/
theorem hasAllOrdersPoincareExpansion_subShift_invSqrtNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) (h : ℕ) (γ α : ℂ) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale (fun n : ℕ ↦
        Complex.exp (γ * ((Real.sqrt ((n + h : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) *
          (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ α * f (n + h))
      (fun s ↦ ∑ j ∈ range (s + 1), baSubShiftCoeff h γ (α - (j : ℂ) / 2) (s - j) * c j) := by
  let E : ℕ → ℕ → ℂ := fun j n ↦
    Complex.exp (γ * ((Real.sqrt ((n + h : ℕ) : ℝ) : ℂ) - (Real.sqrt (n : ℝ) : ℂ))) *
      (1 + (h : ℂ) * (n : ℂ)⁻¹) ^ (α - (j : ℂ) / 2)
  refine (hasAllOrdersPoincareExpansion_weighted_shift h
    (ψ := fun n : ℕ ↦ (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ)) (E := E)
    (K := fun j l ↦ baSubShiftCoeff h γ (α - (j : ℂ) / 2) l) hf
    (fun j ↦ (hasAllOrdersPoincareExpansion_comp_invSqrtNat
      (hasAllOrdersPoincareExpansion_baSubShiftFun h γ (α - (j : ℂ) / 2))).congr_left <|
        (eventually_ge_atTop 1).mono fun _ hn ↦ baSubShiftFun_eval_invSqrt h γ _ hn)
    (fun N ↦ isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
      simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), one_mul]
      exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (Real.sqrt_pos.mpr
        (by exact_mod_cast Nat.succ_le_iff.mp hn))
        (Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_add_right n h))) N⟩)
    (fun j ↦ (eventually_ge_atTop 1).mono fun n hn ↦ by
      have hadd := invSqrtNatScale_add_eq h j hn; simp only [invSqrtNatScale_apply] at hadd
      simp only [E, Nat.cast_zero, zero_div, sub_zero, hadd]
      rw [show α - (j : ℂ) / 2 = α + (-(j : ℂ) / 2) by ring,
        Complex.cpow_add _ _ (one_add_h_div_ne_zero h hn)]; ring)).congr_left
      (Eventually.of_forall fun _ ↦ by simp [E])
/-- Formal difference-operator coefficient for the subexponential ansatz along $n^{-1/2}$. -/
@[expose] noncomputable def baSubOpCoeff (a b : ℕ → ℂ) (r γ β : ℂ) (m : ℕ) : ℂ :=
  r ^ 2 * baSubShiftCoeff 2 γ β m + r * (∑ l ∈ range (m + 1),
      baSubShiftCoeff 1 γ β l * (if Even (m - l) then a ((m - l) / 2) else 0)) +
    (if Even m then b (m / 2) else 0)
/-- Definitional formula for `baSubOpCoeff`. -/
lemma baSubOpCoeff_def (a b : ℕ → ℂ) (r γ β : ℂ) (m : ℕ) :
    baSubOpCoeff a b r γ β m = r ^ 2 * baSubShiftCoeff 2 γ β m + r * (∑ l ∈ range (m + 1),
        baSubShiftCoeff 1 γ β l * (if Even (m - l) then a ((m - l) / 2) else 0)) +
      (if Even m then b (m / 2) else 0) := rfl
/-- Order-$0$ evaluation of `baSubOpCoeff`. -/
@[simp, grind =] lemma baSubOpCoeff_zero (a b : ℕ → ℂ) (r γ β : ℂ) :
    baSubOpCoeff a b r γ β 0 = r ^ 2 + a 0 * r + b 0 := by simp [baSubOpCoeff]; ring
/-- Order-$1$ evaluation of `baSubOpCoeff`. -/
lemma baSubOpCoeff_one (a b : ℕ → ℂ) (r γ β : ℂ) :
    baSubOpCoeff a b r γ β 1 = γ * r * (2 * r + a 0) / 2 := by
  simp [baSubOpCoeff, sum_range_succ, baSubShiftCoeff_one]; ring
/-- Order-$2$ evaluation of `baSubOpCoeff` at a double root $a_0 = -2 r$. -/
lemma baSubOpCoeff_two (a b : ℕ → ℂ) {r : ℂ} (ha0 : a 0 = -2 * r) (γ β : ℂ) :
    baSubOpCoeff a b r γ β 2 = r ^ 2 * γ ^ 2 / 4 + a 1 * r + b 1 := by
  simp [baSubOpCoeff, sum_range_succ, baSubShiftCoeff_two, ha0]; ring
/-- Order-$3$ evaluation of `baSubOpCoeff` at a double root $a_0 = -2 r$. -/
lemma baSubOpCoeff_three (a b : ℕ → ℂ) {r : ℂ} (ha0 : a 0 = -2 * r) (γ β : ℂ) :
    baSubOpCoeff a b r γ β 3 =
      γ * (r ^ 2 * γ ^ 2 / 8 - r ^ 2 / 4 + β * r ^ 2 + a 1 * r / 2) := by
  simp [baSubOpCoeff, sum_range_succ, baSubShiftCoeff_one, baSubShiftCoeff_three, ha0,
    show ¬ Even 3 by decide]; ring
/-- Order-$4$ evaluation of `baSubOpCoeff` at a double root $a_0 = -2 r$. -/
lemma baSubOpCoeff_four (a b : ℕ → ℂ) {r : ℂ} (ha0 : a 0 = -2 * r) (γ β : ℂ) :
    baSubOpCoeff a b r γ β 4 =
      r ^ 2 * (7 * γ ^ 4 / 192 - 3 * γ ^ 2 / 8 + 3 * γ ^ 2 * β / 4 + β * (β - 1)) +
        r * a 1 * (γ ^ 2 / 8 + β) + r * a 2 + b 2 := by
  simp [baSubOpCoeff, sum_range_succ, baSubShiftCoeff_two, baSubShiftCoeff_four, ha0,
    show ¬ Even 3 by decide, show Even 4 by decide]; ring
/-- Master subexponential-operator expansion lemma along `invSqrtNatScale`. -/
theorem hasAllOrdersPoincareExpansion_baSubOp {A B f a b c : ℕ → ℂ} {r γ α : ℂ} (hr : r ≠ 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b)
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) :
    HasAllOrdersPoincareExpansion atTop invSqrtNatScale (fun n : ℕ ↦
        let y : ℕ → ℂ := fun m ↦ r ^ m * Complex.exp (γ * (Real.sqrt (m : ℝ) : ℂ)) *
          (m : ℂ) ^ α * f m
        (y (n + 2) + A n * y (n + 1) + B n * y n) /
          (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ α))
      (fun s ↦ ∑ j ∈ range (s + 1), baSubOpCoeff a b r γ (α - (j : ℂ) / 2) (s - j) * c j) :=
  fun N ↦ ((((((hasAllOrdersPoincareExpansion_subShift_invSqrtNat hf 2 γ α).const_smul (r ^ 2)).add
    (((hasAllOrdersPoincareExpansion_invNat_to_invSqrtNat hA).mul_pow isLittleO_invSqrtNat_one
      (hasAllOrdersPoincareExpansion_subShift_invSqrtNat hf 1 γ α)).const_smul r)).add
    ((hasAllOrdersPoincareExpansion_invNat_to_invSqrtNat hB).mul_pow isLittleO_invSqrtNat_one hf)
    ).congr_left ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hnc := cpow_nat_ne_zero hn α; have hrn := pow_ne_zero n hr
      have hexp := Complex.exp_ne_zero (γ * (Real.sqrt (n : ℝ) : ℂ))
      simp only [Pi.add_apply, smul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [cpow_add_h_div 2 α hn, cpow_add_h_div 1 α hn, cexp_sqrt_add γ 2 n, cexp_sqrt_add γ 1 n]
      push_cast; simp only [pow_add]; field_simp [hrn, hexp, hnc])) N).congr_coeff fun s _ ↦ by
    simp only [Pi.add_apply, smul_eq_mul]
    rw [sum_antidiagonal_shift_swap (fun k ↦ if Even k then a (k / 2) else 0) c
        (fun j l ↦ baSubShiftCoeff 1 γ (α - (j : ℂ) / 2) l) s,
      sum_antidiagonal_comm (fun k ↦ if Even k then b (k / 2) else 0) c s,
      mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ ↦ by simp only [baSubOpCoeff]; ring
end SubexponentialOperator
section AsymptoticRatioHelpers
private lemma tendsto_coeff_zero_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) : Tendsto f atTop (𝓝 (c 0)) := by
  simpa [invNatScale] using (hf 1).tendsto_inv_smul_sub_sum isAsymptoticScale_invNatScale
    (invNatScale_eventually_ne_zero 0)
private lemma tendsto_coeff_zero_invSqrtNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) : Tendsto f atTop (𝓝 (c 0)) := by
  simpa [invSqrtNatScale] using (hf 1).tendsto_inv_smul_sub_sum isAsymptoticScale_invSqrtNatScale
    (invSqrtNatScale_eventually_ne_zero 0)
private lemma tendsto_borelRittNat_one {c : ℕ → ℂ} (hc0 : c 0 = 1) :
    Tendsto (borelRittNat c) atTop (𝓝 1) :=
  hc0 ▸ tendsto_coeff_zero_invNat (hasAllOrdersPoincareExpansion_borelRittNat c)
private lemma tendsto_one_add_inv_cpow (α : ℂ) :
    Tendsto (fun n : ℕ ↦ (1 + (n : ℂ)⁻¹) ^ α) atTop (𝓝 1) := by
  simpa using tendsto_coeff_zero_invNat (hasAllOrdersPoincareExpansion_one_add_cpow 1 α)
private lemma isBigO_shift_sub_invNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) :
    (fun n : ℕ ↦ f (n + 1) - f n) =O[atTop] invNatScale 2 := by
  have hshift : HasAllOrdersPoincareExpansion atTop invNatScale (fun n ↦ f (n + 1))
      (fun s ↦ ∑ j ∈ range (s + 1), genBinom (0 - (j : ℂ)) (s - j) * c j) := fun N ↦
    ((hasAllOrdersPoincareExpansion_shift_invNat hf 1 0 N).congr_left
      (Eventually.of_forall fun _ ↦ by simp)).congr_coeff fun _ _ ↦ by simp
  exact IsBigO.congr_left ((hshift.sub hf) 2) fun _ ↦ by simp [Pi.sub_apply, sum_range_succ]
private lemma isBigO_shift_sub_invSqrtNat {f c : ℕ → ℂ}
    (hf : HasAllOrdersPoincareExpansion atTop invSqrtNatScale f c) :
    (fun n : ℕ ↦ f (n + 1) - f n) =O[atTop] invSqrtNatScale 2 := by
  have hshift : HasAllOrdersPoincareExpansion atTop invSqrtNatScale (fun n ↦ f (n + 1))
      (fun s ↦ ∑ j ∈ range (s + 1), baSubShiftCoeff 1 0 (0 - (j : ℂ) / 2) (s - j) * c j) :=
    (hasAllOrdersPoincareExpansion_subShift_invSqrtNat hf 1 0 0).congr_left
      (Eventually.of_forall fun _ ↦ by simp)
  exact IsBigO.congr_left ((hshift.sub hf) 2) fun _ ↦ by
    simp [Pi.sub_apply, sum_range_succ, baSubShiftCoeff_one]
private lemma isBigO_ratio_sub_one {f g : ℕ → ℂ} (hf1 : Tendsto f atTop (𝓝 1))
    (hdiff : (fun n : ℕ ↦ f (n + 1) - f n) =O[atTop] g) :
    (fun n : ℕ ↦ f (n + 1) / f n - 1) =O[atTop] g :=
  ((hdiff.mul ((hf1.inv₀ one_ne_zero).isBigO_one ℂ)).congr_right fun _ ↦ mul_one _).congr'
    (hf1.eventually_ne one_ne_zero |>.mono fun _ hm ↦ by field_simp [hm]) EventuallyEq.rfl
private lemma tendsto_nat_div_succ_real :
    Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 (1 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 + (n : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)).inv₀ (by norm_num)
  exact hinv.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    push_cast; field_simp [hn0])
private lemma tendsto_nat_div_succ :
    Tendsto (fun n : ℕ ↦ (n : ℂ) / ((n + 1 : ℕ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
  simpa [Function.comp_def] using
    (Complex.continuous_ofReal.tendsto 1).comp tendsto_nat_div_succ_real
private lemma tendsto_sqrt_div_succ :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) / (Real.sqrt ((n + 1 : ℕ) : ℝ) : ℂ))
      atTop (𝓝 (1 : ℂ)) := by
  have hsq : Tendsto (fun n : ℕ ↦ ((Real.sqrt ((n : ℝ) / ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto (Real.sqrt 1)).comp
      ((Real.continuous_sqrt.tendsto 1).comp tendsto_nat_div_succ_real)
  exact hsq.congr fun n ↦ by rw [Real.sqrt_div (Nat.cast_nonneg n), Complex.ofReal_div]
private lemma isLittleO_nat_mul_invNatSq :
    (fun m : ℕ ↦ (m : ℂ) * invNatScale 2 m) =o[atTop] (fun _ : ℕ ↦ (1 : ℂ)) :=
  isLittleO_invNat_one.congr' ((eventually_ge_atTop 1).mono fun m hm ↦ by
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
    simp only [invNatScale]; field_simp [hm0]) EventuallyEq.rfl
private lemma tendsto_nat_mul_ratio_sub {f c : ℕ → ℂ} (α : ℂ)
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) (hc0 : c 0 = 1) :
    Tendsto (fun m : ℕ ↦ (m : ℂ) * ((1 + (m : ℂ)⁻¹) ^ α * (f (m + 1) / f m) - 1)) atTop (𝓝 α) := by
  have hcomb : (fun m : ℕ ↦ (1 + (m : ℂ)⁻¹) ^ α * (f (m + 1) / f m) -
      (1 + α * (m : ℂ)⁻¹)) =O[atTop] invNatScale 2 :=
    (((((tendsto_one_add_inv_cpow α).isBigO_one ℂ).mul (isBigO_ratio_sub_one
      (hc0 ▸ tendsto_coeff_zero_invNat hf) (isBigO_shift_sub_invNat hf))).congr_right
      fun _ ↦ one_mul _).add (IsBigO.congr_left (hasAllOrdersPoincareExpansion_one_add_cpow 1 α 2)
      fun _ ↦ by simp [sum_range_succ, invNatScale]; ring :
      (fun m : ℕ ↦ (1 + (m : ℂ)⁻¹) ^ α - (1 + α * (m : ℂ)⁻¹)) =O[atTop] invNatScale 2)).congr_left
      fun _ ↦ by ring
  simpa using (((isLittleO_one_iff (F := ℂ)).mp ((((isBigO_refl (fun m : ℕ ↦ (m : ℂ)) atTop).mul
    hcomb).trans_isLittleO isLittleO_nat_mul_invNatSq).congr' ((eventually_ge_atTop 1).mono
    fun m hm ↦ by have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
                  field_simp [hm0]; ring) EventuallyEq.rfl :
    (fun m : ℕ ↦ (m : ℂ) * ((1 + (m : ℂ)⁻¹) ^ α * (f (m + 1) / f m) - 1) - α) =o[atTop]
      (fun _ : ℕ ↦ (1 : ℂ)))).add (tendsto_const_nhds (x := α)))
private lemma casoratian_power_tendsto {r α₁ α₂ : ℂ} {f₁ f₂ c₁ c₂ : ℕ → ℂ} (hr : r ≠ 0)
    (hf₁ : HasAllOrdersPoincareExpansion atTop invNatScale f₁ c₁) (hc₁ : c₁ 0 = 1)
    (hf₂ : HasAllOrdersPoincareExpansion atTop invNatScale f₂ c₂) (hc₂ : c₂ 0 = 1) :
    let y₁ : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ α₁ * f₁ m
    let y₂ : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ α₂ * f₂ m
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y₁ y₂ (n + 1) / (y₁ (n + 1) * y₂ (n + 1)))
      atTop (𝓝 (r * (α₂ - α₁))) := by
  intro y₁ y₂
  have hf₁1 : Tendsto f₁ atTop (𝓝 1) := hc₁ ▸ tendsto_coeff_zero_invNat hf₁
  have hf₂1 : Tendsto f₂ atTop (𝓝 1) := hc₂ ▸ tendsto_coeff_zero_invNat hf₂
  have hbase : Tendsto (fun m : ℕ ↦ (m : ℂ) * casoratian y₁ y₂ m / (y₁ m * y₂ m))
      atTop (𝓝 (r * (α₂ - α₁))) := (((tendsto_nat_mul_ratio_sub α₂ hf₂ hc₂).sub
    (tendsto_nat_mul_ratio_sub α₁ hf₁ hc₁)).const_mul r).congr' (by
      filter_upwards [eventually_ge_atTop 1, hf₁1.eventually_ne one_ne_zero,
        hf₂1.eventually_ne one_ne_zero] with m hm h1ne h2ne
      have hrm := pow_ne_zero m hr
      have ha1 := cpow_nat_ne_zero hm α₁; have ha2 := cpow_nat_ne_zero hm α₂
      simp only [casoratian_def, y₁, y₂, pow_succ, cpow_add_h_div 1 α₁ hm,
        cpow_add_h_div 1 α₂ hm, Nat.cast_one, one_mul]
      field_simp [hrm, ha1, ha2, h1ne, h2ne]; ring)
  have hshift := tendsto_nat_div_succ.mul (hbase.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hshift; exact hshift.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    have hn1 := nat_succ_ne_zero_complex n; simp only [Function.comp_def]; field_simp [hn1])
private lemma log_add_h_eq (h : ℕ) {n : ℕ} (hn : 1 ≤ n) : Complex.log ((n + h : ℕ) : ℂ) =
    Complex.log (n : ℂ) + Complex.log (1 + (h : ℂ) * (n : ℂ)⁻¹) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.succ_le_iff.mp hn
  have h1 : (0 : ℝ) < 1 + (h : ℝ) * (n : ℝ)⁻¹ := by positivity
  have hrl := Real.log_mul hn0.ne' h1.ne'
  rw [← show ((n + h : ℕ) : ℝ) = (n : ℝ) * (1 + (h : ℝ) * (n : ℝ)⁻¹) by
    push_cast; field_simp [hn0.ne']] at hrl
  have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hrl
  rw [Complex.ofReal_add, Complex.ofReal_log (by positivity), Complex.ofReal_log hn0.le,
    Complex.ofReal_log h1.le] at hc; simpa using hc
private lemma casoratian_power_log_tendsto {r α : ℂ} {f c : ℕ → ℂ} (hr : r ≠ 0)
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) (hc0 : c 0 = 1) :
    let y : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ α * f m
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian y (fun m ↦ y m * Complex.log (m : ℂ)) (n + 1) /
      (y (n + 1) * y (n + 1))) atTop (𝓝 r) := by
  intro y; have hf1 : Tendsto f atTop (𝓝 1) := hc0 ▸ tendsto_coeff_zero_invNat hf
  have hlog0 : Tendsto (fun n : ℕ ↦ (invNatScale 1 n)⁻¹ * Complex.log (1 + (n : ℂ)⁻¹))
      atTop (𝓝 1) := by simpa [baLogCoeff] using (hasAllOrdersPoincareExpansion_log_one_add 1 2
    ).tendsto_inv_smul_sub_sum isAsymptoticScale_invNatScale (invNatScale_eventually_ne_zero 1)
  have hlog1 : Tendsto (fun n : ℕ ↦ (n : ℂ) * Complex.log (1 + (n : ℂ)⁻¹)) atTop (𝓝 (1 : ℂ)) :=
    hlog0.congr' ((eventually_ge_atTop 1).mono fun _ _ ↦ by simp [invNatScale])
  have hlim : Tendsto (fun n : ℕ ↦ (((n : ℂ) / ((n + 1 : ℕ) : ℂ)) * (((n + 1 : ℕ) : ℂ) *
      Complex.log (1 + (((n + 1 : ℕ) : ℂ))⁻¹))) * (r * (1 + (((n + 1 : ℕ) : ℂ))⁻¹) ^ α *
      (f (n + 2) / f (n + 1)))) atTop (𝓝 r) := by
    simpa [Function.comp_def] using (tendsto_nat_div_succ.mul
      (hlog1.comp (tendsto_add_atTop_nat 1))).mul
      ((((tendsto_one_add_inv_cpow α).comp (tendsto_add_atTop_nat 1)).const_mul r).mul
        ((hf1.comp (tendsto_add_atTop_nat 2)).div (hf1.comp (tendsto_add_atTop_nat 1)) one_ne_zero))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_add_atTop_nat 1).eventually (hf1.eventually_ne one_ne_zero)] with n _ hfn
  have hm1 : 1 ≤ n + 1 := Nat.succ_le_succ (Nat.zero_le n)
  have hn1 := nat_succ_ne_zero_complex n; have hrm := pow_ne_zero (n + 1) hr
  have hna := cpow_nat_ne_zero hm1 α; have hlog := log_add_h_eq 1 hm1
  simp only [Nat.cast_one, one_mul] at hlog
  simp only [casoratian_def, y, show n + 1 + 1 = n + 2 by omega, hlog, pow_succ,
    cpow_add_h_div 1 α hm1, Nat.cast_one, one_mul]; field_simp [hn1, hrm, hna, hfn]; ring
private lemma isBigO_mul_log_nat {f : ℕ → ℂ} {M : ℕ}
    (hf : f =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ (M + 1))) :
    (fun n : ℕ ↦ f n * Complex.log (n : ℂ)) =O[atTop] (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  (hf.mul (isBigO_iff.mpr ⟨1, (eventually_ge_atTop 1).mono fun n hn ↦ by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hpos : (0 : ℝ) < (n : ℝ) := by linarith
    rw [← Complex.natCast_log, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg hn1),
      Real.norm_of_nonneg hpos.le, one_mul]; linarith [Real.log_le_sub_one_of_pos hpos]⟩ :
    (fun n : ℕ ↦ Complex.log (n : ℂ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ)))).congr' EventuallyEq.rfl
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
      dsimp only; rw [pow_succ, mul_assoc, inv_mul_cancel₀ hn0, mul_one])
private lemma cpow_div_eq_invNatScale {αp αm : ℂ} {k n : ℕ} (hn : 1 ≤ n)
    (hdiff : αp - αm = (k : ℂ)) : (n : ℂ) ^ αm / (n : ℂ) ^ αp = invNatScale k n := by
  have hnr : (n : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_ne_zero (by omega)).ne'
  rw [← Complex.cpow_sub _ _ hnr, show αm - αp = -(k : ℂ) by linear_combination -hdiff,
    Complex.cpow_neg, Complex.cpow_natCast, invNatScale_apply, inv_pow]
end AsymptoticRatioHelpers

/-! ### 2. Distinct Characteristic Roots -/
section DistinctRoots
/-- Power exponent $\alpha = \frac{a_1 r + b_1}{a_0 r + 2 b_0}$ for a simple root $r$. -/
@[expose] noncomputable def baDistinctExp (a b : ℕ → ℂ) (r : ℂ) : ℂ :=
  (a 1 * r + b 1) / (a 0 * r + 2 * b 0)
/-- Definitional formula for `baDistinctExp`. -/
lemma baDistinctExp_def (a b : ℕ → ℂ) (r : ℂ) :
    baDistinctExp a b r = (a 1 * r + b 1) / (a 0 * r + 2 * b 0) := rfl
/-- Formal series coefficients for a simple characteristic root $r$, with $c_0 = 1$. -/
@[expose] noncomputable def baDistinctCoeff (a b : ℕ → ℂ) (r : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => -(∑ j : Fin (m + 1), baOpCoeff a b r (baDistinctExp a b r - (j.1 : ℂ)) (m + 2 - j.1) *
      baDistinctCoeff a b r j.1) / (((m + 1 : ℕ) : ℂ) * (a 0 * r + 2 * b 0))
/-- Base value `baDistinctCoeff a b r 0 = 1`. -/
@[simp, grind =] lemma baDistinctCoeff_zero (a b : ℕ → ℂ) (r : ℂ) :
    baDistinctCoeff a b r 0 = 1 := by simp [baDistinctCoeff]
/-- Recursive step formula for `baDistinctCoeff`. -/
lemma baDistinctCoeff_succ (a b : ℕ → ℂ) (r : ℂ) (m : ℕ) : baDistinctCoeff a b r (m + 1) =
    -(∑ j ∈ range (m + 1), baOpCoeff a b r (baDistinctExp a b r - (j : ℂ)) (m + 2 - j) *
        baDistinctCoeff a b r j) / (((m + 1 : ℕ) : ℂ) * (a 0 * r + 2 * b 0)) := by
  rw [baDistinctCoeff, Fin.sum_univ_eq_sum_range (fun j ↦
    baOpCoeff a b r (baDistinctExp a b r - (j : ℂ)) (m + 2 - j) * baDistinctCoeff a b r j)]
/-- Formal recurrence identity satisfied by `baDistinctCoeff` at every order $s \in \mathbb{N}$. -/
theorem baDistinctCoeff_recurrence {a b : ℕ → ℂ} {r : ℂ} (hr_char : r ^ 2 + a 0 * r + b 0 = 0)
    (hden : a 0 * r + 2 * b 0 ≠ 0) (s : ℕ) : ∑ j ∈ range (s + 1),
      baOpCoeff a b r (baDistinctExp a b r - (j : ℂ)) (s - j) * baDistinctCoeff a b r j = 0 := by
  have hop1 : ∀ j : ℕ, baOpCoeff a b r (baDistinctExp a b r - (j : ℂ)) 1 =
      (j : ℂ) * (a 0 * r + 2 * b 0) := fun _ ↦ by
    rw [baOpCoeff_one, show 2 * r ^ 2 + a 0 * r = -(a 0 * r + 2 * b 0) by
      linear_combination 2 * hr_char, baDistinctExp, sub_mul, mul_neg, div_mul_cancel₀ _ hden]; ring
  match s with
  | 0 => simp [hr_char]
  | 1 => rw [sum_range_succ, sum_range_one]; simp [hr_char, show
      baOpCoeff a b r (baDistinctExp a b r) 1 = 0 by simpa using hop1 0]
  | m + 2 => rw [sum_range_succ, sum_range_succ]
             simp only [Nat.sub_self, baOpCoeff_zero, hr_char, zero_mul, add_zero,
               show m + 2 - (m + 1) = 1 by omega, hop1 (m + 1), baDistinctCoeff_succ]
             have hm1 := nat_succ_ne_zero_complex m; field_simp [hm1, hden]; ring
/-- Borel–Ritt ansatz $r^n n^\alpha f(n)$ for a simple characteristic root $r$. -/
@[expose] noncomputable def baDistinctAnsatz (a b : ℕ → ℂ) (r : ℂ) (n : ℕ) : ℂ :=
  r ^ n * (n : ℂ) ^ (baDistinctExp a b r) * borelRittNat (baDistinctCoeff a b r) n
/-- Definitional formula for `baDistinctAnsatz`. -/
lemma baDistinctAnsatz_def (a b : ℕ → ℂ) (r : ℂ) : baDistinctAnsatz a b r = fun n : ℕ ↦
    r ^ n * (n : ℂ) ^ (baDistinctExp a b r) * borelRittNat (baDistinctCoeff a b r) n := rfl
/-- Evaluation formula for `baDistinctAnsatz`. -/
@[simp, grind =] lemma baDistinctAnsatz_apply (a b : ℕ → ℂ) (r : ℂ) (n : ℕ) :
    baDistinctAnsatz a b r n =
      r ^ n * (n : ℂ) ^ (baDistinctExp a b r) * borelRittNat (baDistinctCoeff a b r) n := rfl
/-- Super-polynomial residual bound for `baDistinctAnsatz` at every order $M \in \mathbb{N}$. -/
theorem baDistinctAnsatz_residual_isBigO {A B a b : ℕ → ℂ} {r : ℂ} (hr : r ≠ 0)
    (hr_char : r ^ 2 + a 0 * r + b 0 = 0) (hden : a 0 * r + 2 * b 0 ≠ 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (M : ℕ) :
    (fun n : ℕ ↦ (baDistinctAnsatz a b r (n + 2) + A n * baDistinctAnsatz a b r (n + 1) +
        B n * baDistinctAnsatz a b r n) / (r ^ n * (n : ℂ) ^ (baDistinctExp a b r))) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  isBigO_of_allZero_invNat (hasAllOrdersPoincareExpansion_baPowerOp hr hA hB
    (hasAllOrdersPoincareExpansion_borelRittNat (baDistinctCoeff a b r)))
    (baDistinctCoeff_recurrence hr_char hden) M
/-- Casoratian limit for two distinct-root ansätze. -/
theorem baDistinctAnsatz_casoratian_tendsto {a b : ℕ → ℂ} {r₁ r₂ : ℂ}
    (hr₁ : r₁ ≠ 0) (hr₂ : r₂ ≠ 0) :
    Tendsto (fun n : ℕ ↦ casoratian (baDistinctAnsatz a b r₁) (baDistinctAnsatz a b r₂) (n + 1) /
        (baDistinctAnsatz a b r₁ (n + 1) * baDistinctAnsatz a b r₂ (n + 1)))
      atTop (𝓝 (r₂ - r₁)) := by
  have hf1 := fun r ↦ tendsto_borelRittNat_one (baDistinctCoeff_zero a b r)
  have hratio : ∀ r, r ≠ 0 →
      Tendsto (fun m : ℕ ↦ baDistinctAnsatz a b r (m + 1) / baDistinctAnsatz a b r m)
        atTop (𝓝 r) := fun r hr ↦ by
    have h0 : Tendsto (fun m : ℕ ↦ r * (1 + (m : ℂ)⁻¹) ^ (baDistinctExp a b r) *
        (borelRittNat (baDistinctCoeff a b r) (m + 1) /
          borelRittNat (baDistinctCoeff a b r) m)) atTop (𝓝 r) := by
      simpa using ((tendsto_one_add_inv_cpow (baDistinctExp a b r)).const_mul r).mul
        (((hf1 r).comp (tendsto_add_atTop_nat 1)).div (hf1 r) one_ne_zero)
    exact h0.congr' (by
      filter_upwards [eventually_ge_atTop 1, (hf1 r).eventually_ne one_ne_zero] with m hm hfne
      have hrm := pow_ne_zero m hr; have hma := cpow_nat_ne_zero hm (baDistinctExp a b r)
      simp only [baDistinctAnsatz_apply, pow_succ, cpow_add_h_div 1 _ hm, Nat.cast_one, one_mul]
      field_simp [hrm, hma, hfne])
  refine (((hratio r₂ hr₂).sub (hratio r₁ hr₁)).comp (tendsto_add_atTop_nat 1)).congr' ?_
  filter_upwards [(tendsto_add_atTop_nat 1).eventually ((hf1 r₁).eventually_ne one_ne_zero),
    (tendsto_add_atTop_nat 1).eventually ((hf1 r₂).eventually_ne one_ne_zero)] with n h1 h2
  have hy1 : baDistinctAnsatz a b r₁ (n + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr₁) (cpow_nat_ne_zero (by omega) _)) h1
  have hy2 : baDistinctAnsatz a b r₂ (n + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hr₂) (cpow_nat_ne_zero (by omega) _)) h2
  simp only [Function.comp_def, casoratian_def]; field_simp [hy1, hy2]
end DistinctRoots

/-! ### 3. Double Characteristic Root, Subexponential Regime -/
section SubexponentialRegime
/-- Power exponent $\widetilde{\alpha} = \frac{1}{4} + \frac{b_1}{2 b_0}$. -/
@[expose] noncomputable def baSubExp (b : ℕ → ℂ) : ℂ := (1 : ℂ) / 4 + b 1 / (2 * b 0)
/-- Definitional formula for `baSubExp`. -/
lemma baSubExp_def (b : ℕ → ℂ) : baSubExp b = (1 : ℂ) / 4 + b 1 / (2 * b 0) := rfl
/-- Formal $n^{-1/2}$-series coefficients in the double-root subexponential regime. -/
@[expose] noncomputable def baSubCoeff (a b : ℕ → ℂ) (r γ : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => (∑ j : Fin (m + 1), baSubOpCoeff a b r γ (baSubExp b - (j.1 : ℂ) / 2) (m + 4 - j.1) *
      baSubCoeff a b r γ j.1) / ((((m + 1 : ℕ) : ℂ) / 2) * γ * r ^ 2)
/-- Base value `baSubCoeff a b r γ 0 = 1`. -/
@[simp, grind =] lemma baSubCoeff_zero (a b : ℕ → ℂ) (r γ : ℂ) :
    baSubCoeff a b r γ 0 = 1 := by simp [baSubCoeff]
/-- Recursive step formula for `baSubCoeff`. -/
lemma baSubCoeff_succ (a b : ℕ → ℂ) (r γ : ℂ) (m : ℕ) : baSubCoeff a b r γ (m + 1) =
    (∑ j ∈ range (m + 1), baSubOpCoeff a b r γ (baSubExp b - (j : ℂ) / 2) (m + 4 - j) *
        baSubCoeff a b r γ j) / ((((m + 1 : ℕ) : ℂ) / 2) * γ * r ^ 2) := by
  rw [baSubCoeff, Fin.sum_univ_eq_sum_range (fun j ↦
    baSubOpCoeff a b r γ (baSubExp b - (j : ℂ) / 2) (m + 4 - j) * baSubCoeff a b r γ j)]
/-- Explicit closed form for the first subexponential coefficient `baSubCoeff a b r γ 1`. -/
theorem baSubCoeff_one {a b : ℕ → ℂ} {r γ : ℂ} (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2)
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) :
    baSubCoeff a b r γ 1 = (a 0 ^ 2 * a 1 ^ 2 - 24 * a 0 * a 1 * b 0 + 8 * a 0 * a 1 * b 1 -
      24 * a 0 * a 2 * b 0 - 9 * b 0 ^ 2 - 32 * b 1 ^ 2 + 24 * b 0 * b 1 +
      48 * b 0 * b 2) / (24 * b 0 ^ 2 * γ) := by
  rw [baSubCoeff_succ, sum_range_one]
  simp only [Nat.cast_zero, zero_div, sub_zero, Nat.sub_zero, baSubCoeff_zero, mul_one,
    baSubOpCoeff_four a b ha0, baSubExp, ha0, hb0]
  have hγ2' : γ ^ 2 = -4 * (a 1 * r + b 1) / r ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hr)]; linear_combination hγ2
  rw [show γ ^ 4 = (γ ^ 2) ^ 2 by ring, hγ2']; field_simp [hr, hγ]; ring
/-- Formal recurrence identity satisfied by `baSubCoeff` at every order $s \in \mathbb{N}$. -/
theorem baSubCoeff_recurrence {a b : ℕ → ℂ} {r γ : ℂ} (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2)
    (hr : r ≠ 0) (hγ : γ ≠ 0) (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0) (s : ℕ) :
    ∑ j ∈ range (s + 1),
      baSubOpCoeff a b r γ (baSubExp b - (j : ℂ) / 2) (s - j) * baSubCoeff a b r γ j = 0 := by
  have hop0 : ∀ β, baSubOpCoeff a b r γ β 0 = 0 := fun _ ↦ by rw [baSubOpCoeff_zero, ha0, hb0]; ring
  have hop1 : ∀ β, baSubOpCoeff a b r γ β 1 = 0 := fun _ ↦ by rw [baSubOpCoeff_one, ha0]; ring
  have hop2 : ∀ β, baSubOpCoeff a b r γ β 2 = 0 := fun _ ↦ by
    rw [baSubOpCoeff_two a b ha0]; linear_combination hγ2 / 4
  have hop3 : ∀ j : ℕ, baSubOpCoeff a b r γ (baSubExp b - (j : ℂ) / 2) 3 =
      -(((j : ℂ) / 2) * γ * r ^ 2) := fun _ ↦ by
    rw [baSubOpCoeff_three a b ha0, baSubExp, hb0, show r ^ 2 * γ ^ 2 = -4 * (a 1 * r + b 1) by
      linear_combination hγ2]; field_simp [hr]; ring
  match s with
  | 0 => simp [hop0]
  | 1 => rw [sum_range_succ, sum_range_one]; simp [hop0, hop1]
  | 2 => rw [sum_range_succ, sum_range_succ, sum_range_one]; simp [hop0, hop1, hop2]
  | 3 => rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
         simp [hop0, hop1, hop2, show baSubOpCoeff a b r γ (baSubExp b) 3 = 0 by simpa using hop3 0]
  | m + 4 => rw [sum_range_succ, sum_range_succ, sum_range_succ, sum_range_succ]
             simp only [Nat.sub_self, hop0, zero_mul, add_zero, show m + 4 - (m + 3) = 1 by omega,
               hop1, show m + 4 - (m + 2) = 2 by omega, hop2, show m + 4 - (m + 1) = 3 by omega,
               hop3 (m + 1), baSubCoeff_succ]
             have hm1 := nat_succ_ne_zero_complex m; field_simp [hm1, hγ, hr]; ring
/-- Borel–Ritt ansatz $r^n e^{\gamma \sqrt{n}} n^{\widetilde{\alpha}} f(n)$. -/
@[expose] noncomputable def baSubAnsatz (a b : ℕ → ℂ) (r γ : ℂ) (n : ℕ) : ℂ :=
  r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ (baSubExp b) *
    borelRittSqrtNat (baSubCoeff a b r γ) n
/-- Definitional formula for `baSubAnsatz`. -/
lemma baSubAnsatz_def (a b : ℕ → ℂ) (r γ : ℂ) :
    baSubAnsatz a b r γ = fun n : ℕ ↦ r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) *
      (n : ℂ) ^ (baSubExp b) * borelRittSqrtNat (baSubCoeff a b r γ) n := rfl
/-- Evaluation formula for `baSubAnsatz`. -/
@[simp, grind =] lemma baSubAnsatz_apply (a b : ℕ → ℂ) (r γ : ℂ) (n : ℕ) :
    baSubAnsatz a b r γ n = r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) *
      (n : ℂ) ^ (baSubExp b) * borelRittSqrtNat (baSubCoeff a b r γ) n := rfl
/-- Super-polynomial residual bound for `baSubAnsatz` at every order $M \in \mathbb{N}$. -/
theorem baSubAnsatz_residual_isBigO {A B a b : ℕ → ℂ} {r γ : ℂ} (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hγ : γ ≠ 0) (hγ2 : r ^ 2 * γ ^ 2 + 4 * (a 1 * r + b 1) = 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (M : ℕ) :
    (fun n : ℕ ↦ (baSubAnsatz a b r γ (n + 2) + A n * baSubAnsatz a b r γ (n + 1) +
        B n * baSubAnsatz a b r γ n) /
        (r ^ n * Complex.exp (γ * (Real.sqrt (n : ℝ) : ℂ)) * (n : ℂ) ^ (baSubExp b))) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  isBigO_of_allZero_invSqrtNat (hasAllOrdersPoincareExpansion_baSubOp hr hA hB
    (hasAllOrdersPoincareExpansion_borelRittSqrtNat (baSubCoeff a b r γ)))
    (baSubCoeff_recurrence ha0 hb0 hr hγ hγ2) M
/-- Casoratian limit in the double-root subexponential regime. -/
theorem baSubAnsatz_casoratian_tendsto {a b : ℕ → ℂ} {r γ : ℂ} (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ) : ℂ) *
        casoratian (baSubAnsatz a b r (-γ)) (baSubAnsatz a b r γ) (n + 1) /
        (baSubAnsatz a b r (-γ) (n + 1) * baSubAnsatz a b r γ (n + 1))) atTop (𝓝 (r * γ)) := by
  have hf1 : ∀ g, Tendsto (borelRittSqrtNat (baSubCoeff a b r g)) atTop (𝓝 1) := fun g ↦
    baSubCoeff_zero a b r g ▸
      tendsto_coeff_zero_invSqrtNat (hasAllOrdersPoincareExpansion_borelRittSqrtNat _)
  have hstep : ∀ g : ℂ, Tendsto (fun m : ℕ ↦
      (Real.sqrt (m : ℝ) : ℂ) * (baSubAnsatz a b r g (m + 1) / baSubAnsatz a b r g m - r))
      atTop (𝓝 (r * g / 2)) := fun g ↦ by
    let E : ℕ → ℂ := fun m ↦
      Complex.exp (g * ((Real.sqrt ((m + 1 : ℕ) : ℝ) : ℂ) - (Real.sqrt (m : ℝ) : ℂ))) *
        (1 + ((1 : ℕ) : ℂ) * (m : ℂ)⁻¹) ^ (baSubExp b)
    have hE : HasAllOrdersPoincareExpansion atTop invSqrtNatScale E
        (baSubShiftCoeff 1 g (baSubExp b)) := (hasAllOrdersPoincareExpansion_comp_invSqrtNat
      (hasAllOrdersPoincareExpansion_baSubShiftFun 1 g (baSubExp b))).congr_left
      ((eventually_ge_atTop 1).mono fun _ hm ↦ baSubShiftFun_eval_invSqrt 1 g (baSubExp b) hm)
    have hcomb : (fun m : ℕ ↦ E m * (borelRittSqrtNat (baSubCoeff a b r g) (m + 1) /
        borelRittSqrtNat (baSubCoeff a b r g) m) - (1 + g / 2 * invSqrtNatScale 1 m)) =O[atTop]
        invSqrtNatScale 2 :=
      ((((tendsto_coeff_zero_invSqrtNat hE).isBigO_one ℂ |>.mul (isBigO_ratio_sub_one (hf1 g)
        (isBigO_shift_sub_invSqrtNat (hasAllOrdersPoincareExpansion_borelRittSqrtNat _)))
        ).congr_right fun _ ↦ one_mul _).add (IsBigO.congr_left (hE 2) fun _ ↦ by
          simp [sum_range_succ, baSubShiftCoeff_one, invSqrtNatScale]; ring :
          (fun m : ℕ ↦ E m - (1 + g / 2 * invSqrtNatScale 1 m)) =O[atTop] invSqrtNatScale 2)
        ).congr_left fun _ ↦ by ring
    have hmul_o : (fun m : ℕ ↦ (Real.sqrt (m : ℝ) : ℂ) *
        (baSubAnsatz a b r g (m + 1) / baSubAnsatz a b r g m - r) - r * g / 2) =o[atTop]
        (fun _ : ℕ ↦ (1 : ℂ)) := by
      refine (((isBigO_refl (fun m : ℕ ↦ (Real.sqrt (m : ℝ) : ℂ)) atTop).mul
        (hcomb.const_mul_left r)).trans_isLittleO (isLittleO_invSqrtNat_one.congr'
        ((eventually_ge_atTop 1).mono fun m hm ↦ by
          have hsne := sqrt_nat_ne_zero hm
          simp only [invSqrtNatScale, pow_two, Complex.ofReal_inv]; field_simp [hsne])
        EventuallyEq.rfl)).congr' ?_ EventuallyEq.rfl
      filter_upwards [eventually_ge_atTop 1, (hf1 g).eventually_ne one_ne_zero] with m hm hfne
      have hsne := sqrt_nat_ne_zero hm; have hrm := pow_ne_zero m hr
      have hma := cpow_nat_ne_zero hm (baSubExp b)
      have hexp := Complex.exp_ne_zero (g * (Real.sqrt (m : ℝ) : ℂ))
      simp only [E, baSubAnsatz_apply, pow_succ, cpow_add_h_div 1 _ hm, cexp_sqrt_add g 1 m,
        invSqrtNatScale, Complex.ofReal_inv]; field_simp [hrm, hma, hexp, hfne, hsne]; ring
    simpa using (((isLittleO_one_iff (F := ℂ)).mp hmul_o).add (tendsto_const_nhds (x := r * g / 2)))
  have hsub := (hstep γ).sub (hstep (-γ))
  rw [show r * γ / 2 - r * (-γ) / 2 = r * γ by ring] at hsub
  have hdiff : Tendsto (fun m : ℕ ↦ (Real.sqrt (m : ℝ) : ℂ) *
      casoratian (baSubAnsatz a b r (-γ)) (baSubAnsatz a b r γ) m /
      (baSubAnsatz a b r (-γ) m * baSubAnsatz a b r γ m)) atTop (𝓝 (r * γ)) := hsub.congr' (by
    filter_upwards [eventually_ge_atTop 1, (hf1 (-γ)).eventually_ne one_ne_zero,
      (hf1 γ).eventually_ne one_ne_zero] with m hm h1 h2
    have hy : ∀ g, borelRittSqrtNat (baSubCoeff a b r g) m ≠ 0 → baSubAnsatz a b r g m ≠ 0 :=
      fun _ h ↦ mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero m hr) (Complex.exp_ne_zero _))
        (cpow_nat_ne_zero hm _)) h
    have hy1 := hy (-γ) h1; have hy2 := hy γ h2
    simp only [casoratian_def]; field_simp [hy1, hy2]; ring)
  have hshift := tendsto_sqrt_div_succ.mul (hdiff.comp (tendsto_add_atTop_nat 1))
  rw [one_mul] at hshift; exact hshift.congr' ((eventually_ge_atTop 1).mono fun n _ ↦ by
    have hs1 := sqrt_nat_ne_zero (show 1 ≤ n + 1 by omega)
    simp only [Function.comp_def]; field_simp [hs1])
end SubexponentialRegime

/-! ### 4. Double Characteristic Root, Frobenius Regimes -/
section FrobeniusRegimes
/-- Indicial quadratic $I(\beta) = \beta(\beta - 1) r^2 + (a_1 \beta + a_2) r + b_2$. -/
@[expose] def baIndicial (a b : ℕ → ℂ) (r β : ℂ) : ℂ :=
  β * (β - 1) * r ^ 2 + (a 1 * β + a 2) * r + b 2
/-- Definitional formula for `baIndicial`. -/
lemma baIndicial_def (a b : ℕ → ℂ) (r β : ℂ) :
    baIndicial a b r β = β * (β - 1) * r ^ 2 + (a 1 * β + a 2) * r + b 2 := rfl
/-- At a double root $a_0 = -2 r$, `baOpCoeff a b r β 2` equals `baIndicial a b r β`. -/
lemma baOpCoeff_two_of_doubleRoot {a b : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = -2 * r) (β : ℂ) :
    baOpCoeff a b r β 2 = baIndicial a b r β := by rw [baOpCoeff_two, baIndicial, ha0]; ring
private lemma baOpCoeff_zero_double {a b : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2)
    (β : ℂ) : baOpCoeff a b r β 0 = 0 := by rw [baOpCoeff_zero, ha0, hb0]; ring
private lemma baOpCoeff_one_double {a b : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = -2 * r)
    (hb1 : a 1 * r + b 1 = 0) (β : ℂ) : baOpCoeff a b r β 1 = 0 := by
  rw [baOpCoeff_one, ha0]; linear_combination hb1
/-- Regular Frobenius series coefficients for an indicial root $\alpha$. -/
@[expose] noncomputable def baFrobCoeff (a b : ℕ → ℂ) (r α : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 =>
    -(∑ j : Fin (m + 1), baOpCoeff a b r (α - (j.1 : ℂ)) (m + 3 - j.1) * baFrobCoeff a b r α j.1) /
      baIndicial a b r (α - ((m + 1 : ℕ) : ℂ))
/-- Base value `baFrobCoeff a b r α 0 = 1`. -/
@[simp, grind =] lemma baFrobCoeff_zero (a b : ℕ → ℂ) (r α : ℂ) : baFrobCoeff a b r α 0 = 1 := by
  simp [baFrobCoeff]
/-- Recursive step formula for `baFrobCoeff`. -/
lemma baFrobCoeff_succ (a b : ℕ → ℂ) (r α : ℂ) (m : ℕ) : baFrobCoeff a b r α (m + 1) =
    -(∑ j ∈ range (m + 1), baOpCoeff a b r (α - (j : ℂ)) (m + 3 - j) * baFrobCoeff a b r α j) /
      baIndicial a b r (α - ((m + 1 : ℕ) : ℂ)) := by
  rw [baFrobCoeff, Fin.sum_univ_eq_sum_range (fun j ↦
    baOpCoeff a b r (α - (j : ℂ)) (m + 3 - j) * baFrobCoeff a b r α j)]
/-- Formal recurrence identity for `baFrobCoeff`. -/
theorem baFrobCoeff_recurrence {a b : ℕ → ℂ} {r α : ℂ} (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2)
    (hb1 : a 1 * r + b 1 = 0) (hα : baIndicial a b r α = 0)
    (hnonres : ∀ m : ℕ, baIndicial a b r (α - ((m + 1 : ℕ) : ℂ)) ≠ 0) (s : ℕ) :
    ∑ j ∈ range (s + 1), baOpCoeff a b r (α - (j : ℂ)) (s - j) * baFrobCoeff a b r α j = 0 := by
  have h0 := baOpCoeff_zero_double ha0 hb0; have h1 := baOpCoeff_one_double ha0 hb1
  have h2 := baOpCoeff_two_of_doubleRoot (b := b) ha0
  match s with
  | 0 => simp [h0]
  | 1 => rw [sum_range_succ, sum_range_one]; simp [h0, h1]
  | 2 => rw [sum_range_succ, sum_range_succ, sum_range_one]; simp [h0, h1, h2, hα]
  | m + 3 =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, h0, zero_mul, add_zero, show m + 3 - (m + 2) = 1 by omega, h1,
      show m + 3 - (m + 1) = 2 by omega, h2, baFrobCoeff_succ]
    have hne := hnonres m; field_simp [hne]; ring
/-- Borel–Ritt Frobenius ansatz $r^n n^\alpha f(n)$. -/
@[expose] noncomputable def baFrobAnsatz (a b : ℕ → ℂ) (r α : ℂ) (n : ℕ) : ℂ :=
  r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobCoeff a b r α) n
/-- Definitional formula for `baFrobAnsatz`. -/
lemma baFrobAnsatz_def (a b : ℕ → ℂ) (r α : ℂ) : baFrobAnsatz a b r α =
    fun n : ℕ ↦ r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobCoeff a b r α) n := rfl
/-- Evaluation formula for `baFrobAnsatz`. -/
@[simp, grind =] lemma baFrobAnsatz_apply (a b : ℕ → ℂ) (r α : ℂ) (n : ℕ) :
    baFrobAnsatz a b r α n = r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobCoeff a b r α) n := rfl
/-- Super-polynomial residual bound for `baFrobAnsatz` at every order $M \in \mathbb{N}$. -/
theorem baFrobAnsatz_residual_isBigO {A B a b : ℕ → ℂ} {r α : ℂ} (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0) (hα : baIndicial a b r α = 0)
    (hnonres : ∀ m : ℕ, baIndicial a b r (α - ((m + 1 : ℕ) : ℂ)) ≠ 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (M : ℕ) :
    (fun n : ℕ ↦ (baFrobAnsatz a b r α (n + 2) + A n * baFrobAnsatz a b r α (n + 1) +
        B n * baFrobAnsatz a b r α n) / (r ^ n * (n : ℂ) ^ α)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) :=
  isBigO_of_allZero_invNat (hasAllOrdersPoincareExpansion_baPowerOp hr hA hB
    (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r α)))
    (baFrobCoeff_recurrence ha0 hb0 hb1 hα hnonres) M
/-- Casoratian limit for two regular Frobenius ansätze. -/
theorem baFrobAnsatz_casoratian_tendsto {a b : ℕ → ℂ} {r αm αp : ℂ} (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian (baFrobAnsatz a b r αm) (baFrobAnsatz a b r αp)
        (n + 1) / (baFrobAnsatz a b r αm (n + 1) * baFrobAnsatz a b r αp (n + 1)))
      atTop (𝓝 (r * (αp - αm))) := casoratian_power_tendsto hr
  (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r αm)) (baFrobCoeff_zero a b r αm)
  (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r αp)) (baFrobCoeff_zero a b r αp)
/-- Logarithmic forcing series coefficients. -/
@[expose] noncomputable def baLogForcingCoeff (a : ℕ → ℂ) (r α : ℂ) (c : ℕ → ℂ) (s : ℕ) : ℂ :=
  r ^ 2 * (∑ ij ∈ antidiagonal s, (∑ j ∈ range (ij.1 + 1),
    (2 : ℂ) ^ (ij.1 - j) * genBinom (α - (j : ℂ)) (ij.1 - j) * c j) * baLogCoeff 2 ij.2) +
  r * (∑ ij ∈ antidiagonal s, (∑ j ∈ range (ij.1 + 1),
    (∑ l ∈ range (ij.1 - j + 1), genBinom (α - (j : ℂ)) l * a (ij.1 - j - l)) * c j) *
      baLogCoeff 1 ij.2)
/-- Definitional formula for `baLogForcingCoeff`. -/
lemma baLogForcingCoeff_def (a : ℕ → ℂ) (r α : ℂ) (c : ℕ → ℂ) (s : ℕ) :
    baLogForcingCoeff a r α c s = r ^ 2 * (∑ ij ∈ antidiagonal s, (∑ j ∈ range (ij.1 + 1),
        (2 : ℂ) ^ (ij.1 - j) * genBinom (α - (j : ℂ)) (ij.1 - j) * c j) * baLogCoeff 2 ij.2) +
      r * (∑ ij ∈ antidiagonal s, (∑ j ∈ range (ij.1 + 1),
        (∑ l ∈ range (ij.1 - j + 1), genBinom (α - (j : ℂ)) l * a (ij.1 - j - l)) * c j) *
          baLogCoeff 1 ij.2) := rfl
/-- Order-$0$ evaluation `baLogForcingCoeff a r α c 0 = 0`. -/
@[simp, grind =] lemma baLogForcingCoeff_zero (a : ℕ → ℂ) (r α : ℂ) (c : ℕ → ℂ) :
    baLogForcingCoeff a r α c 0 = 0 := by simp [baLogForcingCoeff]
/-- Order-$1$ evaluation of `baLogForcingCoeff` at a double root $a_0 = -2 r$. -/
lemma baLogForcingCoeff_one {a : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = -2 * r) (α : ℂ) (c : ℕ → ℂ) :
    baLogForcingCoeff a r α c 1 = 0 := by
  simp [baLogForcingCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    baLogCoeff, ha0]; ring
/-- Order-$2$ evaluation of `baLogForcingCoeff` at a double root $a_0 = -2 r$ with $c_0 = 1$. -/
lemma baLogForcingCoeff_two {a : ℕ → ℂ} {r : ℂ} (ha0 : a 0 = -2 * r) (α : ℂ) {c : ℕ → ℂ}
    (hc0 : c 0 = 1) : baLogForcingCoeff a r α c 2 = r ^ 2 * (2 * α - 1) + a 1 * r := by
  simp [baLogForcingCoeff, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    baLogCoeff, ha0, hc0]; ring
private lemma baLogForcingCoeff_two_of_fac {a b : ℕ → ℂ} {r αp αm : ℂ} (ha0 : a 0 = -2 * r)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - αp) * (β - αm)) :
    baLogForcingCoeff a r αm (baFrobCoeff a b r αm) 2 = r ^ 2 * (αm - αp) := by
  rw [baLogForcingCoeff_two ha0 αm (baFrobCoeff_zero a b r αm)]
  have h0 := hfac 0; have h1 := hfac 1; simp only [baIndicial] at h0 h1; linear_combination h1 - h0
/-- All-orders Poincaré expansion of the logarithmic forcing term along `invNatScale`. -/
theorem hasAllOrdersPoincareExpansion_baLogForcing {A f a c : ℕ → ℂ} {r α : ℂ} (hr : r ≠ 0)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hf : HasAllOrdersPoincareExpansion atTop invNatScale f c) :
    HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦
        let y : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ α * f m
        (y (n + 2) * Complex.log (1 + (2 : ℂ) * (n : ℂ)⁻¹) +
          A n * y (n + 1) * Complex.log (1 + (1 : ℂ) * (n : ℂ)⁻¹)) / (r ^ n * (n : ℂ) ^ α))
      (baLogForcingCoeff a r α c) := fun N ↦ by
  have h1a : HasAllOrdersPoincareExpansion atTop invNatScale
      (fun n : ℕ ↦ A n * ((1 + ((1 : ℕ) : ℂ) * (n : ℂ)⁻¹) ^ α * f (n + 1)))
      (fun s ↦ ∑ j ∈ range (s + 1),
        (∑ l ∈ range (s - j + 1), genBinom (α - (j : ℂ)) l * a (s - j - l)) * c j) := fun M ↦
    (hA.mul_pow isLittleO_invNat_one (hasAllOrdersPoincareExpansion_shift_invNat hf 1 α) M
      ).congr_coeff fun s _ ↦ by simpa [Nat.cast_one, one_pow, one_mul] using
        sum_antidiagonal_shift_swap a c (fun j l ↦ genBinom (α - (j : ℂ)) l) s
  refine ((((((hasAllOrdersPoincareExpansion_shift_invNat hf 2 α).mul_pow isLittleO_invNat_one
    (hasAllOrdersPoincareExpansion_log_one_add 2)).const_smul (r ^ 2)).add
    ((h1a.mul_pow isLittleO_invNat_one (hasAllOrdersPoincareExpansion_log_one_add 1)).const_smul r)
    ).congr_left ((eventually_ge_atTop 1).mono fun n hn ↦ by
      have hnc := cpow_nat_ne_zero hn α; have hrn := pow_ne_zero n hr
      simp only [Pi.add_apply, smul_eq_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [cpow_add_h_div 2 α hn, cpow_add_h_div 1 α hn]; push_cast
      simp only [pow_add]; field_simp [hrn, hnc])) N).congr_coeff fun _ _ ↦ by
    simp [baLogForcingCoeff, Pi.add_apply, smul_eq_mul]
/-- Resonant logarithmic coupling constant $c$ for $\alpha_+ - \alpha_- = k \ge 1$. -/
@[expose] noncomputable def baFrobLogConst (a b : ℕ → ℂ) (r αp αm : ℂ) (k : ℕ) : ℂ :=
  -(∑ j ∈ range k, baOpCoeff a b r (αp - (j : ℂ)) (k + 2 - j) * baFrobCoeff a b r αp j) /
    (r ^ 2 * (αm - αp))
/-- Definitional formula for `baFrobLogConst`. -/
lemma baFrobLogConst_def (a b : ℕ → ℂ) (r αp αm : ℂ) (k : ℕ) : baFrobLogConst a b r αp αm k =
    -(∑ j ∈ range k, baOpCoeff a b r (αp - (j : ℂ)) (k + 2 - j) * baFrobCoeff a b r αp j) /
      (r ^ 2 * (αm - αp)) := rfl
/-- Shifted Frobenius series coefficients $d_s$ ($d_0 = 1$, $d_k = 0$) in the resonant case. -/
@[expose] noncomputable def baFrobLogShiftCoeff (a b : ℕ → ℂ) (r αp αm : ℂ) (k : ℕ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => if m + 1 = k then 0 else
      -((if k < m + 1 then baFrobLogConst a b r αp αm k *
            baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (m + 3 - k) else 0) +
        ∑ j : Fin (m + 1), baOpCoeff a b r (αp - (j.1 : ℂ)) (m + 3 - j.1) *
          baFrobLogShiftCoeff a b r αp αm k j.1) / baIndicial a b r (αp - ((m + 1 : ℕ) : ℂ))
/-- Base value `baFrobLogShiftCoeff a b r αp αm k 0 = 1`. -/
@[simp, grind =] lemma baFrobLogShiftCoeff_zero (a b : ℕ → ℂ) (r αp αm : ℂ) (k : ℕ) :
    baFrobLogShiftCoeff a b r αp αm k 0 = 1 := by simp [baFrobLogShiftCoeff]
/-- Normalization `baFrobLogShiftCoeff a b r αp αm k k = 0` for $k \ge 1$. -/
lemma baFrobLogShiftCoeff_self (a b : ℕ → ℂ) (r αp αm : ℂ) {k : ℕ} (hk : 1 ≤ k) :
    baFrobLogShiftCoeff a b r αp αm k k = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0) with ⟨_, rfl⟩; simp [baFrobLogShiftCoeff]
/-- Below the resonance index $j < k$, `baFrobLogShiftCoeff` agrees with `baFrobCoeff`. -/
lemma baFrobLogShiftCoeff_eq_baFrobCoeff_of_lt (a b : ℕ → ℂ) (r αp αm : ℂ) {k j : ℕ}
    (hjk : j < k) : baFrobLogShiftCoeff a b r αp αm k j = baFrobCoeff a b r αp j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _ | m
    · simp
    · rw [baFrobLogShiftCoeff, baFrobCoeff]
      simp only [show m + 1 ≠ k by omega, show ¬ k < m + 1 by omega, ↓reduceIte, zero_add]
      congr 2; exact sum_congr rfl fun i _ ↦ by rw [ih i.1 i.isLt (by omega)]
/-- Formal resonant recurrence identity for `baFrobLogShiftCoeff` at every order $s$. -/
theorem baFrobLogShiftCoeff_recurrence {a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - αp) * (β - αm))
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) (s : ℕ) : ∑ j ∈ range (s + 1),
        baOpCoeff a b r (αp - (j : ℂ)) (s - j) * baFrobLogShiftCoeff a b r αp αm k j +
      (if k ≤ s then baFrobLogConst a b r αp αm k *
          baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (s - k) else 0) = 0 := by
  have h0 := baOpCoeff_zero_double ha0 hb0; have h1 := baOpCoeff_one_double ha0 hb1
  have h2 := baOpCoeff_two_of_doubleRoot (b := b) ha0
  match s with
  | 0 => simp [h0, show ¬ k ≤ 0 by omega]
  | 1 => rw [sum_range_succ, sum_range_one]; split_ifs <;> simp [h0, h1, show 1 - k = 0 by omega]
  | 2 =>
    rw [sum_range_succ, sum_range_succ, sum_range_one]
    have hαp : baIndicial a b r αp = 0 := by rw [hfac]; ring
    split_ifs
    · rcases (show 2 - k = 0 ∨ 2 - k = 1 by omega) with h | h <;>
        simp [h0, h1, h2, hαp, h, baLogForcingCoeff_one ha0]
    · simp [h0, h1, h2, hαp]
  | m + 3 =>
    rw [sum_range_succ, sum_range_succ, sum_range_succ]
    simp only [Nat.sub_self, h0, zero_mul, add_zero, show m + 3 - (m + 2) = 1 by omega, h1,
      show m + 3 - (m + 1) = 2 by omega, h2]
    by_cases hmk : m + 1 = k
    · subst hmk
      have hαm : baIndicial a b r (αp - ((m + 1 : ℕ) : ℂ)) = 0 := by
        rw [hfac, show αp - ((m + 1 : ℕ) : ℂ) - αm = 0 by linear_combination hdiff]; ring
      have hsum_eq : ∑ j ∈ range (m + 1), baOpCoeff a b r (αp - (j : ℂ)) (m + 3 - j) *
            baFrobLogShiftCoeff a b r αp αm (m + 1) j =
          ∑ j ∈ range (m + 1), baOpCoeff a b r (αp - (j : ℂ)) (m + 3 - j) *
            baFrobCoeff a b r αp j := sum_congr rfl fun _ hj ↦ by
        rw [baFrobLogShiftCoeff_eq_baFrobCoeff_of_lt _ _ _ _ _ (mem_range.mp hj)]
      have hdm : αm - αp ≠ 0 := by
        rw [show αm - αp = -((m + 1 : ℕ) : ℂ) by linear_combination -hdiff]
        exact neg_ne_zero.mpr (nat_succ_ne_zero_complex m)
      simp only [hαm, zero_mul, add_zero, show m + 1 ≤ m + 3 by omega, ↓reduceIte,
        show m + 3 - (m + 1) = 2 by omega, baLogForcingCoeff_two_of_fac ha0 hfac, hsum_eq,
        baFrobLogConst]; field_simp [hr, hdm]; ring
    · have hind_ne : baIndicial a b r (αp - ((m + 1 : ℕ) : ℂ)) ≠ 0 := by
        rw [hfac, show αp - ((m + 1 : ℕ) : ℂ) - αp = -((m + 1 : ℕ) : ℂ) by ring,
          show αp - ((m + 1 : ℕ) : ℂ) - αm = (k : ℂ) - ((m + 1 : ℕ) : ℂ) by
            linear_combination hdiff]
        exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr)
          (neg_ne_zero.mpr (nat_succ_ne_zero_complex m)))
          (fun heq ↦ hmk (by exact_mod_cast (sub_eq_zero.mp heq).symm))
      rw [show (if k ≤ m + 3 then baFrobLogConst a b r αp αm k *
            baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (m + 3 - k) else 0) =
          (if k < m + 1 then baFrobLogConst a b r αp αm k *
            baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (m + 3 - k) else 0) by
        split_ifs
        · rfl
        · rcases (show m + 3 - k = 0 ∨ m + 3 - k = 1 by omega) with h | h <;>
            simp [h, baLogForcingCoeff_one ha0]
        · omega
        · rfl, baFrobLogShiftCoeff]
      simp only [hmk, ↓reduceIte]
      rw [Fin.sum_univ_eq_sum_range (fun j ↦ baOpCoeff a b r (αp - (j : ℂ)) (m + 3 - j) *
        baFrobLogShiftCoeff a b r αp αm k j)]; field_simp [hind_ne]; ring
/-- Second Borel–Ritt ansatz $z_n + c\,y_-(n)\log n$ in the resonant integer difference case. -/
@[expose] noncomputable def baFrobLogAnsatzPos (a b : ℕ → ℂ) (r αp αm : ℂ) (k n : ℕ) : ℂ :=
  r ^ n * (n : ℂ) ^ αp * borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
    baFrobLogConst a b r αp αm k * baFrobAnsatz a b r αm n * Complex.log (n : ℂ)
/-- Definitional formula for `baFrobLogAnsatzPos`. -/
lemma baFrobLogAnsatzPos_def (a b : ℕ → ℂ) (r αp αm : ℂ) (k : ℕ) :
    baFrobLogAnsatzPos a b r αp αm k = fun n : ℕ ↦
      r ^ n * (n : ℂ) ^ αp * borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
        baFrobLogConst a b r αp αm k * baFrobAnsatz a b r αm n * Complex.log (n : ℂ) := rfl
/-- Evaluation formula for `baFrobLogAnsatzPos`. -/
@[simp, grind =] lemma baFrobLogAnsatzPos_apply (a b : ℕ → ℂ) (r αp αm : ℂ) (k n : ℕ) :
    baFrobLogAnsatzPos a b r αp αm k n =
      r ^ n * (n : ℂ) ^ αp * borelRittNat (baFrobLogShiftCoeff a b r αp αm k) n +
        baFrobLogConst a b r αp αm k * baFrobAnsatz a b r αm n * Complex.log (n : ℂ) := rfl
/-- Super-polynomial residual bound for `baFrobLogAnsatzPos` at every order $M \in \mathbb{N}$. -/
theorem baFrobLogAnsatzPos_residual_isBigO {A B a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - αp) * (β - αm))
    (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ))
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (M : ℕ) :
    (fun n : ℕ ↦ (baFrobLogAnsatzPos a b r αp αm k (n + 2) +
        A n * baFrobLogAnsatzPos a b r αp αm k (n + 1) +
        B n * baFrobLogAnsatzPos a b r αp αm k n) / (r ^ n * (n : ℂ) ^ αp)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
  have hpow_k : HasAllOrdersPoincareExpansion atTop invNatScale (fun n : ℕ ↦ invNatScale k n)
      (fun s ↦ if s = k then 1 else 0) := fun N ↦ by
    by_cases hkN : k < N
    · exact (isBigO_zero (invNatScale N) atTop).congr_left fun _ ↦ by simp [Finset.sum_ite_eq', hkN]
    · exact (isAsymptoticScale_invNatScale.isBigO_of_le (not_lt.mp hkN)).congr_left fun _ ↦ by
        rw [sum_eq_zero fun s hs ↦ by simp [show s ≠ k by have := mem_range.mp hs; omega], sub_zero]
  have hmain := isBigO_of_allZero_invNat ((hasAllOrdersPoincareExpansion_baPowerOp (α := αp) hr hA
    hB (hasAllOrdersPoincareExpansion_borelRittNat (baFrobLogShiftCoeff a b r αp αm k))).add
    ((hpow_k.mul_pow isLittleO_invNat_one (hasAllOrdersPoincareExpansion_baLogForcing (α := αm) hr
      hA (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r αm)))).const_smul
      (baFrobLogConst a b r αp αm k))) (fun s ↦ by
    simp only [Pi.add_apply, smul_eq_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [show ∑ i ∈ range (s + 1), (if i = k then (1 : ℂ) else 0) *
        baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (s - i) =
        if k ≤ s then baLogForcingCoeff a r αm (baFrobCoeff a b r αm) (s - k) else 0 by
      split_ifs with hks
      · rw [sum_eq_single k (fun _ _ hik ↦ by simp [hik])
          (fun hk' ↦ absurd (mem_range.mpr (by omega)) hk')]; simp
      · exact sum_eq_zero fun i hi ↦ by simp [show i ≠ k by have := mem_range.mp hi; omega],
      mul_ite, mul_zero]; exact baFrobLogShiftCoeff_recurrence ha0 hb0 hr hb1 hfac hk hdiff s) M
  have hlog_rem := isBigO_mul_log_nat (((isBigO_norm_right.mp ((isBigO_norm_right.mpr
    (isAsymptoticScale_invNatScale.isBigO_of_le (Nat.zero_le k))).congr_right
      fun _ ↦ by simp [invNatScale] : invNatScale k =O[atTop] fun _ : ℕ ↦ ‖(1 : ℝ)‖)
    |>.const_mul_left (baFrobLogConst a b r αp αm k)).mul
    (baFrobAnsatz_residual_isBigO (α := αm) ha0 hb0 hr hb1 (by rw [hfac]; ring) (fun m ↦ by
      rw [hfac, show αm - ((m + 1 : ℕ) : ℂ) - αp = -(((k + m + 1 : ℕ) : ℂ)) by
          push_cast; linear_combination -hdiff,
        show αm - ((m + 1 : ℕ) : ℂ) - αm = -((m + 1 : ℕ) : ℂ) by ring]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr)
        (neg_ne_zero.mpr (nat_succ_ne_zero_complex (k + m))))
        (neg_ne_zero.mpr (nat_succ_ne_zero_complex m))) hA hB (M + 1))).congr_right
    fun _ ↦ one_mul _)
  refine (hmain.add hlog_rem).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) EventuallyEq.rfl
  have hrn := pow_ne_zero n hr; have hap := cpow_nat_ne_zero hn αp
  have ham := cpow_nat_ne_zero hn αm
  simp only [Pi.add_apply, smul_eq_mul, baFrobLogAnsatzPos_apply, baFrobAnsatz_apply,
    log_add_h_eq 2 hn, log_add_h_eq 1 hn, Nat.cast_ofNat, Nat.cast_one]
  rw [← cpow_div_eq_invNatScale hn hdiff]; field_simp [hrn, hap, ham]; ring
/-- Casoratian limit in the resonant integer difference case $\alpha_+ - \alpha_- = k \ge 1$. -/
theorem baFrobLogAnsatz_casoratian_tendsto {a b : ℕ → ℂ} {r αp αm : ℂ} {k : ℕ}
    (hr : r ≠ 0) (hk : 1 ≤ k) (hdiff : αp - αm = (k : ℂ)) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian (baFrobAnsatz a b r αm)
        (baFrobLogAnsatzPos a b r αp αm k) (n + 1) /
        (baFrobAnsatz a b r αm (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp)))
      atTop (𝓝 (r * (k : ℂ))) := by
  let g : ℕ → ℂ := borelRittNat (baFrobLogShiftCoeff a b r αp αm k)
  let z : ℕ → ℂ := fun m ↦ r ^ m * (m : ℂ) ^ αp * g m
  have hg1 := tendsto_borelRittNat_one (baFrobLogShiftCoeff_zero a b r αp αm k)
  have hf1 := tendsto_borelRittNat_one (baFrobCoeff_zero a b r αm)
  have hfm := hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r αm)
  have hp1_mul := (casoratian_power_tendsto (α₁ := αm) (α₂ := αp) hr hfm
    (baFrobCoeff_zero a b r αm) (hasAllOrdersPoincareExpansion_borelRittNat _)
    (baFrobLogShiftCoeff_zero a b r αp αm k)).mul (hg1.comp (tendsto_add_atTop_nat 1))
  rw [hdiff, mul_one] at hp1_mul
  have hp1 : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian (baFrobAnsatz a b r αm) z (n + 1) /
      (baFrobAnsatz a b r αm (n + 1) * (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp)))
      atTop (𝓝 (r * (k : ℂ))) := hp1_mul.congr' ((tendsto_add_atTop_nat 1).eventually
    (hg1.eventually_ne one_ne_zero) |>.mono fun _ hgn ↦ by
      simp only [Function.comp_def, z, g, baFrobAnsatz_def]; field_simp [hgn])
  have hp2_mul := ((casoratian_power_log_tendsto (α := αm) hr hfm
    (baFrobCoeff_zero a b r αm)).const_mul (baFrobLogConst a b r αp αm k)).mul
    ((hf1.comp (tendsto_add_atTop_nat 1)).mul
      ((tendsto_inv_nat_complex_zero.pow k).comp (tendsto_add_atTop_nat 1)))
  rw [zero_pow (by omega : k ≠ 0), mul_zero, mul_zero] at hp2_mul
  have hp2 : Tendsto (fun n : ℕ ↦ baFrobLogConst a b r αp αm k *
      ((n : ℂ) * casoratian (baFrobAnsatz a b r αm) (fun m ↦ baFrobAnsatz a b r αm m *
        Complex.log (m : ℂ)) (n + 1) / (baFrobAnsatz a b r αm (n + 1) *
          (r ^ (n + 1) * ((n + 1 : ℕ) : ℂ) ^ αp)))) atTop (𝓝 0) := hp2_mul.congr' (by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_add_atTop_nat 1).eventually (hf1.eventually_ne one_ne_zero)] with n _ hfn
    have hm1 : 1 ≤ n + 1 := by omega
    have hrm := pow_ne_zero (n + 1) hr; have hap := cpow_nat_ne_zero hm1 αp
    have ham := cpow_nat_ne_zero hm1 αm
    have hnk := cpow_div_eq_invNatScale hm1 hdiff; simp only [invNatScale_apply] at hnk
    simp only [Function.comp_def, baFrobAnsatz_def, ← hnk]; field_simp [hrm, hap, ham, hfn])
  have hsum := hp1.add hp2; rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by simp only [casoratian_def, baFrobLogAnsatzPos_apply, z, g]; ring
/-- Formal series coefficients $d_s$ ($d_0 = 0$) in the double indicial root case. -/
@[expose] noncomputable def baFrobEqualCoeff (a b : ℕ → ℂ) (r α : ℂ) : ℕ → ℂ
  | 0 => 0
  | m + 1 => -(baLogForcingCoeff a r α (baFrobCoeff a b r α) (m + 3) + ∑ j : Fin (m + 1),
      baOpCoeff a b r (α - (j.1 : ℂ)) (m + 3 - j.1) * baFrobEqualCoeff a b r α j.1) /
        (r ^ 2 * ((m + 1 : ℕ) : ℂ) ^ 2)
/-- Base value `baFrobEqualCoeff a b r α 0 = 0`. -/
@[simp, grind =] lemma baFrobEqualCoeff_zero (a b : ℕ → ℂ) (r α : ℂ) :
    baFrobEqualCoeff a b r α 0 = 0 := by simp [baFrobEqualCoeff]
/-- Recursive step formula for `baFrobEqualCoeff`. -/
lemma baFrobEqualCoeff_succ (a b : ℕ → ℂ) (r α : ℂ) (m : ℕ) : baFrobEqualCoeff a b r α (m + 1) =
    -(baLogForcingCoeff a r α (baFrobCoeff a b r α) (m + 3) + ∑ j ∈ range (m + 1),
      baOpCoeff a b r (α - (j : ℂ)) (m + 3 - j) * baFrobEqualCoeff a b r α j) /
        (r ^ 2 * ((m + 1 : ℕ) : ℂ) ^ 2) := by
  rw [baFrobEqualCoeff, Fin.sum_univ_eq_sum_range (fun j ↦
    baOpCoeff a b r (α - (j : ℂ)) (m + 3 - j) * baFrobEqualCoeff a b r α j)]
/-- Formal recurrence identity for `baFrobEqualCoeff` at every order $s \in \mathbb{N}$. -/
theorem baFrobEqualCoeff_recurrence {a b : ℕ → ℂ} {r α : ℂ} (ha0 : a 0 = -2 * r)
    (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) ^ 2) (s : ℕ) :
    baLogForcingCoeff a r α (baFrobCoeff a b r α) s + ∑ j ∈ range (s + 1),
      baOpCoeff a b r (α - (j : ℂ)) (s - j) * baFrobEqualCoeff a b r α j = 0 := by
  have h0 := baOpCoeff_zero_double ha0 hb0; have h1 := baOpCoeff_one_double ha0 hb1
  have hH2 : baLogForcingCoeff a r α (baFrobCoeff a b r α) 2 = 0 := by
    simpa using baLogForcingCoeff_two_of_fac ha0 (fun β ↦ by rw [hfac β]; ring :
      ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) * (β - α))
  match s with
  | 0 => simp [h0]
  | 1 => rw [sum_range_succ, sum_range_one]; simp [h0, h1, baLogForcingCoeff_one ha0]
  | 2 => rw [sum_range_succ, sum_range_succ, sum_range_one]; simp [h0, h1, hH2]
  | m + 3 => rw [sum_range_succ, sum_range_succ, sum_range_succ]
             simp only [Nat.sub_self, h0, zero_mul, add_zero, show m + 3 - (m + 2) = 1 by omega,
               h1, show m + 3 - (m + 1) = 2 by omega, baOpCoeff_two_of_doubleRoot ha0, hfac,
               baFrobEqualCoeff_succ]
             have hm1 := nat_succ_ne_zero_complex m
             rw [show α - ((m + 1 : ℕ) : ℂ) - α = -((m + 1 : ℕ) : ℂ) by ring]
             field_simp [hr, hm1]; ring
/-- Second Borel–Ritt ansatz $y_-(n)\log n + r^n n^\alpha g(n)$ for a double indicial root. -/
@[expose] noncomputable def baFrobEqualAnsatzPos (a b : ℕ → ℂ) (r α : ℂ) (n : ℕ) : ℂ :=
  baFrobAnsatz a b r α n * Complex.log (n : ℂ) +
    r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobEqualCoeff a b r α) n
/-- Definitional formula for `baFrobEqualAnsatzPos`. -/
lemma baFrobEqualAnsatzPos_def (a b : ℕ → ℂ) (r α : ℂ) : baFrobEqualAnsatzPos a b r α =
    fun n : ℕ ↦ baFrobAnsatz a b r α n * Complex.log (n : ℂ) +
      r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobEqualCoeff a b r α) n := rfl
/-- Evaluation formula for `baFrobEqualAnsatzPos`. -/
@[simp, grind =] lemma baFrobEqualAnsatzPos_apply (a b : ℕ → ℂ) (r α : ℂ) (n : ℕ) :
    baFrobEqualAnsatzPos a b r α n = baFrobAnsatz a b r α n * Complex.log (n : ℂ) +
      r ^ n * (n : ℂ) ^ α * borelRittNat (baFrobEqualCoeff a b r α) n := rfl
/-- Super-polynomial residual bound for `baFrobEqualAnsatzPos` at every order $M$. -/
theorem baFrobEqualAnsatzPos_residual_isBigO {A B a b : ℕ → ℂ} {r α : ℂ}
    (ha0 : a 0 = -2 * r) (hb0 : b 0 = r ^ 2) (hr : r ≠ 0) (hb1 : a 1 * r + b 1 = 0)
    (hfac : ∀ β : ℂ, baIndicial a b r β = r ^ 2 * (β - α) ^ 2)
    (hA : HasAllOrdersPoincareExpansion atTop invNatScale A a)
    (hB : HasAllOrdersPoincareExpansion atTop invNatScale B b) (M : ℕ) :
    (fun n : ℕ ↦ (baFrobEqualAnsatzPos a b r α (n + 2) +
        A n * baFrobEqualAnsatzPos a b r α (n + 1) +
        B n * baFrobEqualAnsatzPos a b r α n) / (r ^ n * (n : ℂ) ^ α)) =O[atTop]
      (fun n : ℕ ↦ ((n : ℝ)⁻¹) ^ M) := by
  have hres := isBigO_mul_log_nat (baFrobAnsatz_residual_isBigO (α := α) ha0 hb0 hr hb1
    (by rw [hfac]; ring) (fun m ↦ by
      rw [hfac, show α - ((m + 1 : ℕ) : ℂ) - α = -((m + 1 : ℕ) : ℂ) by ring]
      exact mul_ne_zero (pow_ne_zero 2 hr)
        (pow_ne_zero 2 (neg_ne_zero.mpr (nat_succ_ne_zero_complex m)))) hA hB (M + 1))
  have hmain := isBigO_of_allZero_invNat ((hasAllOrdersPoincareExpansion_baLogForcing (α := α) hr hA
    (hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r α))).add
    (hasAllOrdersPoincareExpansion_baPowerOp (α := α) hr hA hB
      (hasAllOrdersPoincareExpansion_borelRittNat (baFrobEqualCoeff a b r α))))
    (fun s ↦ by simpa [Pi.add_apply] using baFrobEqualCoeff_recurrence ha0 hb0 hr hb1 hfac s) M
  refine (hres.add hmain).congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_) EventuallyEq.rfl
  have hrn := pow_ne_zero n hr; have hna := cpow_nat_ne_zero hn α
  simp only [Pi.add_apply, baFrobEqualAnsatzPos_apply, baFrobAnsatz_apply, log_add_h_eq 2 hn,
    log_add_h_eq 1 hn, Nat.cast_ofNat, Nat.cast_one]; field_simp [hrn, hna]; ring
/-- Casoratian limit in the double indicial root case $\alpha_+ = \alpha_- = \alpha$. -/
theorem baFrobEqualAnsatz_casoratian_tendsto {a b : ℕ → ℂ} {r α : ℂ} (hr : r ≠ 0) :
    Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian (baFrobAnsatz a b r α)
        (baFrobEqualAnsatzPos a b r α) (n + 1) /
        (baFrobAnsatz a b r α (n + 1) * baFrobAnsatz a b r α (n + 1))) atTop (𝓝 r) := by
  let f : ℕ → ℂ := borelRittNat (baFrobCoeff a b r α)
  let g : ℕ → ℂ := borelRittNat (baFrobEqualCoeff a b r α)
  have hf_exp := hasAllOrdersPoincareExpansion_borelRittNat (baFrobCoeff a b r α)
  have hg_exp := hasAllOrdersPoincareExpansion_borelRittNat (baFrobEqualCoeff a b r α)
  have hf1 := tendsto_borelRittNat_one (baFrobCoeff_zero a b r α)
  have hg0 : Tendsto g atTop (𝓝 0) := by simpa [g] using tendsto_coeff_zero_invNat hg_exp
  have hfg : (fun m : ℕ ↦ f m * g (m + 1) - f (m + 1) * g m) =O[atTop] invNatScale 2 :=
    ((((hf1.isBigO_one ℂ).mul (isBigO_shift_sub_invNat hg_exp)).congr_right fun _ ↦ one_mul _
      ).sub (((isBigO_shift_sub_invNat hf_exp).mul (hg0.isBigO_one ℂ)).congr_right
      fun _ ↦ mul_one _)).congr_left fun _ ↦ by ring
  have hbig : (fun m : ℕ ↦ r * (1 + (m : ℂ)⁻¹) ^ α *
      (f m * g (m + 1) - f (m + 1) * g m) * (f m * f m)⁻¹) =O[atTop] invNatScale 2 :=
    ((((((tendsto_one_add_inv_cpow α).const_mul r).isBigO_one ℂ).mul hfg).congr_right
      fun _ ↦ one_mul _).mul (((hf1.mul hf1).inv₀ (by norm_num)).isBigO_one ℂ)).congr_right
      fun _ ↦ mul_one _
  have hlim0 := tendsto_nat_div_succ.mul (((isLittleO_one_iff (F := ℂ)).mp
    (((isBigO_refl (fun m : ℕ ↦ (m : ℂ)) atTop).mul hbig).trans_isLittleO
      isLittleO_nat_mul_invNatSq)).comp (tendsto_add_atTop_nat 1))
  rw [mul_zero] at hlim0
  have hp2 : Tendsto (fun n : ℕ ↦ (n : ℂ) * casoratian (baFrobAnsatz a b r α)
      (fun m ↦ r ^ m * (m : ℂ) ^ α * g m) (n + 1) /
      (baFrobAnsatz a b r α (n + 1) * baFrobAnsatz a b r α (n + 1))) atTop (𝓝 0) := hlim0.congr' (by
    filter_upwards [eventually_ge_atTop 1,
      (tendsto_add_atTop_nat 1).eventually (hf1.eventually_ne one_ne_zero)] with n _ hfn
    have hm1 : 1 ≤ n + 1 := by omega
    have hn1 := nat_succ_ne_zero_complex n; have hrm := pow_ne_zero (n + 1) hr
    have hna := cpow_nat_ne_zero hm1 α
    simp only [Function.comp_def, casoratian_def, baFrobAnsatz_apply, f, g, pow_succ,
      cpow_add_h_div 1 α hm1, Nat.cast_one, one_mul]; field_simp [hn1, hrm, hna, hfn])
  have hsum := (casoratian_power_log_tendsto (α := α) hr hf_exp (baFrobCoeff_zero a b r α)).add hp2
  rw [add_zero] at hsum
  exact hsum.congr fun _ ↦ by
    simp only [casoratian_def, baFrobEqualAnsatzPos_apply, baFrobAnsatz_def, g]; ring
end FrobeniusRegimes
end DifferenceEquation
