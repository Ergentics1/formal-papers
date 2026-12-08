module

public import PaperLib.Probability.Concentration.KmtRademacherQuantile
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian Bridges, Kernel Products, Hubbard–Stratonovich, and Geometric Parseval

This module provides shared building blocks for both Stage 1 (bounded even-odd permutation-averaged
KMT bridge) and Stage 2 (dyadic Gaussian-mixture Haar coupling):

* `PaperLib.Probability.Concentration.stdGaussPi` and `gaussBridge`: standard Gaussian vectors and
  zero-sum Gaussian bridges on `Fin n → ℝ`, together with exact `charFunDual` composition laws for
  root addition (`addRootVec`), odd splits (`combineOdd`), and even splits (`combineEven`).
* `measurable_measure_prod`: measurability of the product of two measurable Markov kernels.
* `lintegral_exp_sq_div_card_of_abs_le`: Hubbard–Stratonovich quadratic exponential moment bound
  for bounded zero-mean i.i.d. sums.
* `geom_parseval_sq_sum_le`: geometric Parseval inequality along any nested path whose block sizes
  halve at least every two levels.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PaperLib.Probability.Concentration

/-! ### Section 1: Standard Gaussian Vectors and Gaussian Bridges -/

/-- Product of `n` independent standard normal measures on `Fin n → ℝ`. -/
noncomputable def stdGaussPi (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

instance isProbabilityMeasure_stdGaussPi (n : ℕ) : IsProbabilityMeasure (stdGaussPi n) := by
  unfold stdGaussPi; infer_instance

/-- Centering map `g ↦ (g i - n⁻¹ ∑ j, g j)_i` projecting `Fin n → ℝ` onto zero-sum vectors. -/
noncomputable def centerVec (n : ℕ) (g : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ g i - (n : ℝ)⁻¹ * ∑ j : Fin n, g j

@[simp]
lemma centerVec_apply (n : ℕ) (g : Fin n → ℝ) (i : Fin n) :
    centerVec n g i = g i - (n : ℝ)⁻¹ * ∑ j : Fin n, g j := rfl

lemma sum_centerVec {n : ℕ} (hn : 1 ≤ n) (g : Fin n → ℝ) :
    ∑ i : Fin n, centerVec n g i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [centerVec_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hn0, one_mul, sub_self]

end PaperLib.Probability.Concentration

namespace ProbabilityTheory

open PaperLib.Probability.Concentration

section GaussBridge

/-- Continuous linear map version of `centerVec n`. -/
noncomputable def centerVecCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := centerVec n
      map_add' := fun x y ↦ by
        ext i; simp only [centerVec_apply, Pi.add_apply, Finset.sum_add_distrib]; ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [centerVec_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
          ← Finset.mul_sum]
        ring }

@[simp]
lemma centerVecCLM_apply (n : ℕ) (g : Fin n → ℝ) : centerVecCLM n g = centerVec n g := rfl

/-- Zero-sum Gaussian bridge measure on `Fin n → ℝ`, defined as the pushforward of `stdGaussPi n`
by `centerVec n`. -/
noncomputable def gaussBridge (n : ℕ) : Measure (Fin n → ℝ) :=
  (stdGaussPi n).map (centerVec n)

lemma gaussBridge_def (n : ℕ) : gaussBridge n = (stdGaussPi n).map (centerVec n) := rfl

instance isProbabilityMeasure_gaussBridge (n : ℕ) : IsProbabilityMeasure (gaussBridge n) := by
  unfold gaussBridge
  exact (Measure.isProbabilityMeasure_map_iff
    (centerVecCLM n).continuous.measurable.aemeasurable).mpr inferInstance

/-- Recombining a zero-sum bridge `z` with a total sum `w` via `z i + n⁻¹ * w`. -/
noncomputable def addRootVec (n : ℕ) (p : (Fin n → ℝ) × ℝ) : Fin n → ℝ :=
  fun i ↦ p.1 i + (n : ℝ)⁻¹ * p.2

@[simp]
lemma addRootVec_apply (n : ℕ) (p : (Fin n → ℝ) × ℝ) (i : Fin n) :
    addRootVec n p i = p.1 i + (n : ℝ)⁻¹ * p.2 := rfl

/-- Continuous linear map version of `addRootVec n`. -/
noncomputable def addRootVecCLM (n : ℕ) : ((Fin n → ℝ) × ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := addRootVec n
      map_add' := fun x y ↦ by
        ext i
        simp only [addRootVec_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
        ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [addRootVec_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        ring }

@[simp]
lemma addRootVecCLM_apply (n : ℕ) (p : (Fin n → ℝ) × ℝ) : addRootVecCLM n p = addRootVec n p := rfl

/-- Odd bridge combination map `(z_init, ζ) ↦ z` on `Fin (2 * k + 1) → ℝ`:
for `i < 2 * k`, `z i = z_init i + (2 * k)⁻¹ * ζ`; for `i = 2 * k`, `z i = -ζ` (when `k ≥ 1`,
and `0` when `k = 0`). -/
noncomputable def combineOdd (k : ℕ) (p : (Fin (2 * k) → ℝ) × ℝ) : Fin (2 * k + 1) → ℝ :=
  fun i ↦
    if k = 0 then 0
    else if hi : i.1 < 2 * k then p.1 ⟨i.1, hi⟩ + ((2 * k : ℝ)⁻¹) * p.2
    else -p.2

@[simp]
lemma combineOdd_zero (p : (Fin (2 * 0) → ℝ) × ℝ) (i : Fin 1) :
    combineOdd 0 p i = 0 := by simp [combineOdd]

lemma combineOdd_lt {k : ℕ} (hk : 1 ≤ k) (p : (Fin (2 * k) → ℝ) × ℝ) {i : Fin (2 * k + 1)}
    (hi : i.1 < 2 * k) :
    combineOdd k p i = p.1 ⟨i.1, hi⟩ + ((2 * k : ℝ)⁻¹) * p.2 := by
  have hk0 : k ≠ 0 := by omega
  simp [combineOdd, hk0, hi]

lemma combineOdd_last {k : ℕ} (hk : 1 ≤ k) (p : (Fin (2 * k) → ℝ) × ℝ) :
    combineOdd k p ⟨2 * k, by omega⟩ = -p.2 := by
  have hk0 : k ≠ 0 := by omega
  simp [combineOdd, hk0]

/-- Continuous linear map version of `combineOdd k`. -/
noncomputable def combineOddCLM (k : ℕ) : ((Fin (2 * k) → ℝ) × ℝ) →L[ℝ] (Fin (2 * k + 1) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := combineOdd k
      map_add' := fun x y ↦ by
        ext i; simp only [combineOdd, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [combineOdd, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

@[simp]
lemma combineOddCLM_apply (k : ℕ) (p : (Fin (2 * k) → ℝ) × ℝ) :
    combineOddCLM k p = combineOdd k p := rfl

/-- Even bridge combination map `((zL, zR), v) ↦ z` on `Fin (2 * k) → ℝ`:
for `i < k`, `z i = zL i + (2 * k)⁻¹ * v`; for `k ≤ i`, `z i = zR (i - k) - (2 * k)⁻¹ * v`. -/
noncomputable def combineEven (k : ℕ) (p : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) : Fin (2 * k) → ℝ :=
  fun i ↦
    if hi : i.1 < k then p.1.1 ⟨i.1, hi⟩ + ((2 * k : ℝ)⁻¹) * p.2
    else p.1.2 ⟨i.1 - k, by omega⟩ - ((2 * k : ℝ)⁻¹) * p.2

lemma combineEven_lt {k : ℕ} (p : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) {i : Fin (2 * k)}
    (hi : i.1 < k) :
    combineEven k p i = p.1.1 ⟨i.1, hi⟩ + ((2 * k : ℝ)⁻¹) * p.2 := by
  simp [combineEven, hi]

lemma combineEven_ge {k : ℕ} (p : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) {i : Fin (2 * k)}
    (hi : ¬ i.1 < k) :
    combineEven k p i = p.1.2 ⟨i.1 - k, by omega⟩ - ((2 * k : ℝ)⁻¹) * p.2 := by
  simp [combineEven, hi]

/-- Continuous linear map version of `combineEven k`. -/
noncomputable def combineEvenCLM (k : ℕ) :
    (((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) →L[ℝ] (Fin (2 * k) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := combineEven k
      map_add' := fun x y ↦ by
        ext i; simp only [combineEven, Pi.add_apply, Prod.fst_add, Prod.snd_add]
        split_ifs <;> ring
      map_smul' := fun c x ↦ by
        ext i
        simp only [combineEven, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
          RingHom.id_apply]
        split_ifs <;> ring }

@[simp]
lemma combineEvenCLM_apply (k : ℕ) (p : ((Fin k → ℝ) × (Fin k → ℝ)) × ℝ) :
    combineEvenCLM k p = combineEven k p := rfl

private lemma charFunDual_gaussianReal_zero (v : ℝ≥0) (L : StrongDual ℝ ℝ) :
    charFunDual (gaussianReal 0 v) L =
      Complex.exp (-((L 1 : ℂ) ^ 2 * (v : ℂ) / 2)) := by
  have h1 : charFunDual (gaussianReal 0 v) L = charFun (gaussianReal 0 v) (L 1) := by
    rw [charFunDual_apply, charFun_apply_real]
    congr 1; ext x
    have hLx : L x = x * L 1 := by
      have := L.map_smul x (1 : ℝ)
      simpa [smul_eq_mul] using this
    rw [hLx]
    push_cast; ring_nf
  rw [h1, charFun_gaussianReal]
  simp only [Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  ring_nf

private lemma charFunDual_stdGaussPi (n : ℕ) (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (stdGaussPi n) L =
      Complex.exp (-(∑ i : Fin n, ((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) / 2) := by
  rw [stdGaussPi, charFunDual_pi]
  have hterm (i : Fin n) :
      charFunDual (gaussianReal 0 1) (L.comp (ContinuousLinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i)) =
        Complex.exp (-(((L (Pi.single i 1) : ℝ) : ℂ) ^ 2 / 2)) := by
    rw [charFunDual_gaussianReal_zero]
    simp [ContinuousLinearMap.single_apply]
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  simp_rw [← neg_div]
  rw [← Finset.sum_div, ← Finset.sum_neg_distrib]

private lemma strongDual_apply_fin {n : ℕ} (L : StrongDual ℝ (Fin n → ℝ)) (v : Fin n → ℝ) :
    L v = ∑ i : Fin n, v i * L (Pi.single i 1) := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  simp [map_sum, map_smul, smul_eq_mul]

private lemma charFunDual_gaussBridge {n : ℕ} (hn : 1 ≤ n) (L : StrongDual ℝ (Fin n → ℝ)) :
    charFunDual (gaussBridge n) L =
      Complex.exp (-(((∑ i : Fin n, L (Pi.single i 1) ^ 2 -
        (∑ i : Fin n, L (Pi.single i 1)) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gaussBridge, show centerVec n = centerVecCLM n from rfl, charFunDual_map,
    charFunDual_stdGaussPi]
  congr 1
  set a : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  set S : ℝ := ∑ j : Fin n, a j
  have hcomp (i : Fin n) : (L.comp (centerVecCLM n)) (Pi.single i 1) = a i - (n : ℝ)⁻¹ * S := by
    rw [ContinuousLinearMap.comp_apply, centerVecCLM_apply, strongDual_apply_fin]
    have hsum1 : ∑ j : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) j = 1 := by
      simp [Pi.single_apply]
    simp only [centerVec_apply, hsum1, mul_one, sub_mul, Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin n, (Pi.single i (1 : ℝ) : Fin n → ℝ) j * a j = a i := by
      simp [Pi.single_apply]
    have h2 : ∑ j : Fin n, (n : ℝ)⁻¹ * a j = (n : ℝ)⁻¹ * S := (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
  simp_rw [hcomp]
  have hreal : ∑ i : Fin n, (a i - (n : ℝ)⁻¹ * S) ^ 2 =
      ∑ i : Fin n, a i ^ 2 - S ^ 2 / (n : ℝ) := by
    have hexp (i : Fin n) : (a i - (n : ℝ)⁻¹ * S) ^ 2 =
        a i ^ 2 - 2 * (n : ℝ)⁻¹ * S * a i + ((n : ℝ)⁻¹ * S) ^ 2 := by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change ∑ i : Fin n, a i ^ 2 - 2 * (n : ℝ)⁻¹ * S * S + (n : ℝ) * ((n : ℝ)⁻¹ * S) ^ 2 =
      ∑ i : Fin n, a i ^ 2 - S ^ 2 / (n : ℝ)
    field_simp [hn0]; ring
  have hcast : ∀ i : Fin n, (((a i - (n : ℝ)⁻¹ * S : ℝ) : ℂ) ^ 2) =
      (((a i - (n : ℝ)⁻¹ * S) ^ 2 : ℝ) : ℂ) := fun _ ↦ by push_cast; rfl
  simp_rw [hcast]
  rw [← Complex.ofReal_sum, hreal, neg_div]

/-- Adding an independent `gaussianReal 0 n` root sum to `gaussBridge n` recovers `stdGaussPi n`. -/
theorem map_addRootVec_gaussBridge {n : ℕ} (hn : 1 ≤ n) :
    ((gaussBridge n).prod (gaussianReal 0 (n : ℕ))).map (addRootVec n) = stdGaussPi n := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have _ : IsProbabilityMeasure (((gaussBridge n).prod (gaussianReal 0 (n : ℕ))).map
      (addRootVec n)) :=
    (Measure.isProbabilityMeasure_map_iff
      (addRootVecCLM n).continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [show addRootVec n = addRootVecCLM n from rfl, charFunDual_map, charFunDual_prod,
    charFunDual_gaussBridge hn, charFunDual_gaussianReal_zero, charFunDual_stdGaussPi,
    ← Complex.exp_add]
  congr 1
  set a : Fin n → ℝ := fun i ↦ L (Pi.single i 1)
  have hl (i : Fin n) :
      ((L.comp (addRootVecCLM n)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
        (Pi.single i 1) = a i := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, addRootVecCLM_apply,
      a]
    congr 1; ext j; simp [addRootVec]
  have hr : ((L.comp (addRootVecCLM n)).comp (ContinuousLinearMap.inr ℝ (Fin n → ℝ) ℝ)) 1 =
      (n : ℝ)⁻¹ * ∑ i : Fin n, a i := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, addRootVecCLM_apply, strongDual_apply_fin]
    simp only [addRootVec_apply, Pi.zero_apply, zero_add, mul_one, ← Finset.mul_sum, a]
  simp_rw [hl, hr]
  have hcast : ∀ i : Fin n, (((L (Pi.single i 1) : ℝ) : ℂ) ^ 2) = (((a i ^ 2 : ℝ) : ℂ)) :=
    fun _ ↦ by push_cast; rfl
  simp_rw [hcast]
  rw [← Complex.ofReal_sum]
  have hreal : -((∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2 / (n : ℝ)) / 2) +
      -(((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 * (n : ℝ) / 2) =
      -(∑ i : Fin n, a i ^ 2) / 2 := by
    field_simp [hn0]; ring
  calc -(((∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2 / (n : ℝ) : ℝ) : ℂ) / 2) +
        -((((n : ℝ)⁻¹ * ∑ i : Fin n, a i : ℝ) : ℂ) ^ 2 * ((n : ℕ) : ℝ≥0) / 2)
      = ((-((∑ i : Fin n, a i ^ 2 - (∑ i : Fin n, a i) ^ 2 / (n : ℝ)) / 2) +
          -(((n : ℝ)⁻¹ * ∑ i : Fin n, a i) ^ 2 * (n : ℝ) / 2) : ℝ) : ℂ) := by
        push_cast; ring
    _ = ((-(∑ i : Fin n, a i ^ 2) / 2 : ℝ) : ℂ) := by rw [hreal]
    _ = -(((∑ i : Fin n, a i ^ 2 : ℝ) : ℂ)) / 2 := by push_cast; ring

/-- Exact Gaussian bridge recursion for odd size `2 * k + 1` (`k ≥ 1`). -/
theorem map_combineOdd_gaussBridge {k : ℕ} (hk : 1 ≤ k) :
    ((gaussBridge (2 * k)).prod
      (gaussianReal 0 (⟨(2 * k : ℝ) / (2 * k + 1 : ℝ), by positivity⟩ : ℝ≥0))).map
        (combineOdd k) =
      gaussBridge (2 * k + 1) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
  set vOdd : ℝ≥0 := ⟨(2 * k : ℝ) / (2 * k + 1 : ℝ), by positivity⟩
  have _ : IsProbabilityMeasure (((gaussBridge (2 * k)).prod (gaussianReal 0 vOdd)).map
      (combineOdd k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (combineOddCLM k).continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [show combineOdd k = combineOddCLM k from rfl, charFunDual_map, charFunDual_prod,
    charFunDual_gaussBridge (by omega : 1 ≤ 2 * k), charFunDual_gaussianReal_zero,
    charFunDual_gaussBridge (by omega : 1 ≤ 2 * k + 1), ← Complex.exp_add]
  congr 1
  set a : Fin (2 * k + 1) → ℝ := fun i ↦ L (Pi.single i 1)
  set aI : Fin (2 * k) → ℝ := fun i ↦ a ⟨i.1, by omega⟩
  set aLast : ℝ := a ⟨2 * k, by omega⟩
  have hl (i : Fin (2 * k)) :
      ((L.comp (combineOddCLM k)).comp (ContinuousLinearMap.inl ℝ (Fin (2 * k) → ℝ) ℝ))
        (Pi.single i 1) = aI i := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inl_apply, combineOddCLM_apply]
    have heq : combineOdd k (Pi.single i (1 : ℝ), 0) = Pi.single ⟨i.1, by omega⟩ (1 : ℝ) := by
      ext j
      by_cases hj : j.1 < 2 * k
      · rw [combineOdd_lt hk _ hj, mul_zero, add_zero]
        simp only [Pi.single_apply, Fin.ext_iff]
      · have hjlast : j = ⟨2 * k, by omega⟩ := Fin.ext (show j.1 = 2 * k by have := j.isLt; omega)
        rw [hjlast, combineOdd_last hk]
        simp only [neg_zero, Pi.single_apply, Fin.ext_iff]
        split_ifs with h
        · exfalso; have : 2 * k = i.1 := h; omega
        · rfl
    rw [heq]
  have hr : ((L.comp (combineOddCLM k)).comp (ContinuousLinearMap.inr ℝ (Fin (2 * k) → ℝ) ℝ)) 1 =
      (2 * (k : ℝ))⁻¹ * (∑ i : Fin (2 * k), aI i) - aLast := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, combineOddCLM_apply, strongDual_apply_fin,
      Fin.sum_univ_castSucc]
    have hinit : ∑ i : Fin (2 * k), combineOdd k (0, 1) i.castSucc * a i.castSucc =
        (2 * (k : ℝ))⁻¹ * ∑ i : Fin (2 * k), aI i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [combineOdd_lt hk _ i.isLt]
      simp only [Pi.zero_apply, zero_add, mul_one, aI]
      rfl
    have hlast : combineOdd k (0, 1) (Fin.last (2 * k)) * a (Fin.last (2 * k)) = -aLast := by
      change combineOdd k (0, 1) ⟨2 * k, by omega⟩ * a ⟨2 * k, by omega⟩ = -aLast
      rw [combineOdd_last hk]; ring
    rw [hinit, hlast, sub_eq_add_neg]
  simp_rw [hl, hr]
  have hsum_all : ∑ i : Fin (2 * k + 1), a i = (∑ i : Fin (2 * k), aI i) + aLast := by
    rw [Fin.sum_univ_castSucc]; rfl
  have hsum_sq : ∑ i : Fin (2 * k + 1), a i ^ 2 = (∑ i : Fin (2 * k), aI i ^ 2) + aLast ^ 2 := by
    rw [Fin.sum_univ_castSucc]; rfl
  rw [hsum_all, hsum_sq]
  have hvOdd_coe : ((vOdd : ℝ) : ℂ) = (((2 * (k : ℝ)) / (2 * (k : ℝ) + 1) : ℝ) : ℂ) := rfl
  have hreal :
      -((∑ i : Fin (2 * k), aI i ^ 2 - (∑ i : Fin (2 * k), aI i) ^ 2 / (2 * (k : ℝ))) / 2) +
      -((((2 * (k : ℝ))⁻¹ * ∑ i : Fin (2 * k), aI i - aLast) ^ 2 *
          ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) / 2) =
      -((∑ i : Fin (2 * k), aI i ^ 2 + aLast ^ 2 -
          ((∑ i : Fin (2 * k), aI i) + aLast) ^ 2 / (2 * (k : ℝ) + 1)) / 2) := by
    field_simp [hk0, h2k1]; ring
  calc -(((∑ i : Fin (2 * k), aI i ^ 2 -
          (∑ i : Fin (2 * k), aI i) ^ 2 / ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) / 2) +
        -((((2 * (k : ℝ))⁻¹ * ∑ i : Fin (2 * k), aI i - aLast : ℝ) : ℂ) ^ 2 *
          ((vOdd : ℝ) : ℂ) / 2)
      = ((-((∑ i : Fin (2 * k), aI i ^ 2 - (∑ i : Fin (2 * k), aI i) ^ 2 / (2 * (k : ℝ))) / 2) +
          -((((2 * (k : ℝ))⁻¹ * ∑ i : Fin (2 * k), aI i - aLast) ^ 2 *
            ((2 * (k : ℝ)) / (2 * (k : ℝ) + 1))) / 2) : ℝ) : ℂ) := by
        rw [hvOdd_coe]; push_cast; ring
    _ = ((-((∑ i : Fin (2 * k), aI i ^ 2 + aLast ^ 2 -
          ((∑ i : Fin (2 * k), aI i) + aLast) ^ 2 / (2 * (k : ℝ) + 1)) / 2) : ℝ) : ℂ) := by
        rw [hreal]
    _ = -(((∑ i : Fin (2 * k), aI i ^ 2 + aLast ^ 2 -
          ((∑ i : Fin (2 * k), aI i) + aLast) ^ 2 / ((2 * k + 1 : ℕ) : ℝ) : ℝ) : ℂ) / 2) := by
        push_cast; ring

/-- Exact Gaussian bridge recursion for even size `2 * k` (`k ≥ 1`). -/
theorem map_combineEven_gaussBridge {k : ℕ} (hk : 1 ≤ k) :
    (((gaussBridge k).prod (gaussBridge k)).prod (gaussianReal 0 (2 * k : ℕ))).map
      (combineEven k) = gaussBridge (2 * k) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have _ : IsProbabilityMeasure ((((gaussBridge k).prod (gaussBridge k)).prod
      (gaussianReal 0 (2 * k : ℕ))).map (combineEven k)) :=
    (Measure.isProbabilityMeasure_map_iff
      (combineEvenCLM k).continuous.measurable.aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFunDual (funext fun L ↦ ?_)
  rw [show combineEven k = combineEvenCLM k from rfl, charFunDual_map, charFunDual_prod,
    charFunDual_prod, charFunDual_gaussBridge hk, charFunDual_gaussBridge hk,
    charFunDual_gaussianReal_zero, charFunDual_gaussBridge (by omega : 1 ≤ 2 * k),
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  set a : Fin (2 * k) → ℝ := fun i ↦ L (Pi.single i 1)
  set aL : Fin k → ℝ := fun i ↦ a ⟨i.1, by omega⟩
  set aR : Fin k → ℝ := fun i ↦ a ⟨k + i.1, by omega⟩
  have hll (i : Fin k) :
      (((L.comp (combineEvenCLM k)).comp
        (ContinuousLinearMap.inl ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ)).comp
        (ContinuousLinearMap.inl ℝ (Fin k → ℝ) (Fin k → ℝ))) (Pi.single i 1) = aL i := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, combineEvenCLM_apply]
    have heq : combineEven k ((Pi.single i (1 : ℝ), 0), 0) = Pi.single ⟨i.1, by omega⟩ (1 : ℝ) := by
      ext j
      by_cases hj : j.1 < k
      · rw [combineEven_lt _ hj, mul_zero, add_zero]
        simp only [Pi.single_apply, Fin.ext_iff]
      · rw [combineEven_ge _ hj, mul_zero, sub_zero]
        simp only [Pi.zero_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs with h
        · omega
        · rfl
    rw [heq]
  have hlr (i : Fin k) :
      (((L.comp (combineEvenCLM k)).comp
        (ContinuousLinearMap.inl ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ)).comp
        (ContinuousLinearMap.inr ℝ (Fin k → ℝ) (Fin k → ℝ))) (Pi.single i 1) = aR i := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearMap.inr_apply, combineEvenCLM_apply]
    have heq : combineEven k ((0, Pi.single i (1 : ℝ)), 0) =
        Pi.single ⟨k + i.1, by omega⟩ (1 : ℝ) := by
      ext j
      by_cases hj : j.1 < k
      · rw [combineEven_lt _ hj, mul_zero, add_zero]
        simp only [Pi.zero_apply, Pi.single_apply, Fin.ext_iff]
        split_ifs with h
        · omega
        · rfl
      · rw [combineEven_ge _ hj, mul_zero, sub_zero]
        simp only [Pi.single_apply, Fin.ext_iff]
        split_ifs with h1 h2
        · rfl
        · omega
        · omega
        · rfl
    rw [heq]
  have hr : ((L.comp (combineEvenCLM k)).comp
      (ContinuousLinearMap.inr ℝ ((Fin k → ℝ) × (Fin k → ℝ)) ℝ)) 1 =
      (2 * (k : ℝ))⁻¹ * ((∑ i : Fin k, aL i) - (∑ i : Fin k, aR i)) := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply, combineEvenCLM_apply, strongDual_apply_fin]
    have hsplit : ∀ f : Fin (2 * k) → ℝ,
        ∑ j : Fin (2 * k), f j =
          (∑ i : Fin k, f ⟨i.1, by omega⟩) + (∑ i : Fin k, f ⟨k + i.1, by omega⟩) := by
      intro f
      have h1 := Fin.sum_univ_add (a := k) (b := k) (f := fun j : Fin (k + k) ↦
        f ⟨j.1, by omega⟩)
      have hlhs : ∑ j : Fin (2 * k), f j = ∑ j : Fin (k + k), f ⟨j.1, by omega⟩ :=
        Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
      rw [hlhs, h1]
      congr 1
    rw [hsplit]
    have hL : ∑ i : Fin k, combineEven k ((0, 0), 1) ⟨i.1, by omega⟩ * aL i =
        (2 * (k : ℝ))⁻¹ * ∑ i : Fin k, aL i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [combineEven_lt _ i.isLt]
      simp [aL]
    have hR : ∑ i : Fin k, combineEven k ((0, 0), 1) ⟨k + i.1, by omega⟩ * aR i =
        -((2 * (k : ℝ))⁻¹ * ∑ i : Fin k, aR i) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hge : ¬ (⟨k + i.1, by omega⟩ : Fin (2 * k)).1 < k := by dsimp; omega
      rw [combineEven_ge _ hge]
      simp [aR]
    change (∑ i : Fin k, combineEven k ((0, 0), 1) ⟨i.1, by omega⟩ * aL i) +
        (∑ i : Fin k, combineEven k ((0, 0), 1) ⟨k + i.1, by omega⟩ * aR i) = _
    rw [hL, hR]; ring
  simp_rw [hll, hlr, hr]
  have hsplit_sum (f : Fin (2 * k) → ℝ) :
      ∑ j : Fin (2 * k), f j =
        (∑ i : Fin k, f ⟨i.1, by omega⟩) + (∑ i : Fin k, f ⟨k + i.1, by omega⟩) := by
    have h1 := Fin.sum_univ_add (a := k) (b := k) (f := fun j : Fin (k + k) ↦
      f ⟨j.1, by omega⟩)
    have hlhs : ∑ j : Fin (2 * k), f j = ∑ j : Fin (k + k), f ⟨j.1, by omega⟩ :=
      Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
    rw [hlhs, h1]
    congr 1
  rw [hsplit_sum a, hsplit_sum (fun j ↦ a j ^ 2)]
  change _ = -(((((∑ i : Fin k, aL i ^ 2) + ∑ i : Fin k, aR i ^ 2) -
      ((∑ i : Fin k, aL i) + ∑ i : Fin k, aR i) ^ 2 / ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) / 2)
  have hreal :
      -((∑ i : Fin k, aL i ^ 2 - (∑ i : Fin k, aL i) ^ 2 / (k : ℝ)) / 2) +
      -((∑ i : Fin k, aR i ^ 2 - (∑ i : Fin k, aR i) ^ 2 / (k : ℝ)) / 2) +
      -(((2 * (k : ℝ))⁻¹ * ((∑ i : Fin k, aL i) - ∑ i : Fin k, aR i)) ^ 2 *
          (2 * (k : ℝ)) / 2) =
      -((∑ i : Fin k, aL i ^ 2 + ∑ i : Fin k, aR i ^ 2 -
          ((∑ i : Fin k, aL i) + ∑ i : Fin k, aR i) ^ 2 / (2 * (k : ℝ))) / 2) := by
    field_simp [hk0]; ring
  calc -(((∑ i : Fin k, aL i ^ 2 - (∑ i : Fin k, aL i) ^ 2 / (k : ℝ) : ℝ) : ℂ) / 2) +
        -(((∑ i : Fin k, aR i ^ 2 - (∑ i : Fin k, aR i) ^ 2 / (k : ℝ) : ℝ) : ℂ) / 2) +
        -((((2 * (k : ℝ))⁻¹ * ((∑ i : Fin k, aL i) - ∑ i : Fin k, aR i) : ℝ) : ℂ) ^ 2 *
          (((2 * k : ℕ) : ℝ≥0) : ℂ) / 2)
      = ((-((∑ i : Fin k, aL i ^ 2 - (∑ i : Fin k, aL i) ^ 2 / (k : ℝ)) / 2) +
          -((∑ i : Fin k, aR i ^ 2 - (∑ i : Fin k, aR i) ^ 2 / (k : ℝ)) / 2) +
          -(((2 * (k : ℝ))⁻¹ * ((∑ i : Fin k, aL i) - ∑ i : Fin k, aR i)) ^ 2 *
            (2 * (k : ℝ)) / 2) : ℝ) : ℂ) := by
        push_cast; ring
    _ = ((-((∑ i : Fin k, aL i ^ 2 + ∑ i : Fin k, aR i ^ 2 -
          ((∑ i : Fin k, aL i) + ∑ i : Fin k, aR i) ^ 2 / (2 * (k : ℝ))) / 2) : ℝ) : ℂ) := by
        rw [hreal]
    _ = -(((((∑ i : Fin k, aL i ^ 2) + ∑ i : Fin k, aR i ^ 2) -
          ((∑ i : Fin k, aL i) + ∑ i : Fin k, aR i) ^ 2 / ((2 * k : ℕ) : ℝ) : ℝ) : ℂ) / 2) := by
        push_cast; ring

end GaussBridge

/-! ### Section 2: Measurability of Kernel Products -/

section KernelMeasurability

/-- Product of two measurable probability-measure-valued kernels is measurable. -/
lemma measurable_measure_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {f : α → Measure β} {g : α → Measure γ}
    [∀ a, IsProbabilityMeasure (f a)] [∀ a, IsProbabilityMeasure (g a)]
    (hf : Measurable f) (hg : Measurable g) :
    Measurable fun a ↦ (f a).prod (g a) := by
  refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure
    (S := {t : Set (β × γ) | ∃ s₁ s₂, MeasurableSet s₁ ∧ MeasurableSet s₂ ∧ t = s₁ ×ˢ s₂})
    ?_ ?_ ?_
  · have hC : IsCountablySpanning {s : Set β | MeasurableSet s} :=
      ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, Set.iUnion_const _⟩
    have hD : IsCountablySpanning {s : Set γ | MeasurableSet s} :=
      ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, Set.iUnion_const _⟩
    have hgen := generateFrom_prod_eq hC hD
    rw [MeasurableSpace.generateFrom_measurableSet,
      MeasurableSpace.generateFrom_measurableSet] at hgen
    rw [hgen]
    congr 1; ext t; simp only [Set.mem_image2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩; exact ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    · rintro ⟨s₁, s₂, hs₁, hs₂, rfl⟩; exact ⟨s₁, hs₁, s₂, hs₂, rfl⟩
  · rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩ _ ⟨t₁, t₂, ht₁, ht₂, rfl⟩ _
    refine ⟨s₁ ∩ t₁, s₂ ∩ t₂, hs₁.inter ht₁, hs₂.inter ht₂, Set.prod_inter_prod⟩
  · rintro _ ⟨s₁, s₂, hs₁, hs₂, rfl⟩
    have heq : (fun a ↦ ((f a).prod (g a)) (s₁ ×ˢ s₂)) = fun a ↦ f a s₁ * g a s₂ := by
      ext a; exact Measure.prod_prod s₁ s₂
    rw [heq]
    exact ((Measure.measurable_coe hs₁).comp hf).mul ((Measure.measurable_coe hs₂).comp hg)

end KernelMeasurability

/-! ### Section 3: Hubbard–Stratonovich Bounded Quadratic Exponential Moment -/

section HubbardStratonovich

/-- Hoeffding MGF bound for a centered probability measure supported on `[-B, B]`. -/
lemma lintegral_exp_mul_le_of_abs_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 < B) (hsupp : ∀ᵐ x ∂ν, |x| ≤ B) (hmean : ∫ x, x ∂ν = 0) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t * x)) ∂ν ≤
      ENNReal.ofReal (Real.exp (B ^ 2 * t ^ 2 / 2)) := by
  have hint_id : Integrable (fun x : ℝ ↦ x) ν := by
    refine Integrable.of_bound aestronglyMeasurable_id B ?_
    filter_upwards [hsupp] with x hx
    simpa [Real.norm_eq_abs] using hx
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := by
    refine Integrable.of_bound (by fun_prop) (Real.exp (|t| * B)) ?_
    filter_upwards [hsupp] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    calc t * x ≤ |t * x| := le_abs_self _
      _ = |t| * |x| := abs_mul t x
      _ ≤ |t| * B := mul_le_mul_of_nonneg_left hx (abs_nonneg t)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hconv : ∀ x : ℝ, |x| ≤ B →
      Real.exp (t * x) ≤
        ((B - x) / (2 * B)) * Real.exp (-t * B) + ((B + x) / (2 * B)) * Real.exp (t * B) := by
    intro x hx
    have h1 := abs_le.mp hx
    have hwa : 0 ≤ (B - x) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hwb : 0 ≤ (B + x) / (2 * B) := div_nonneg (by linarith) (by positivity)
    have hwsum : (B - x) / (2 * B) + (B + x) / (2 * B) = 1 := by field_simp [hB.ne']; ring
    have harg : (B - x) / (2 * B) * (-t * B) + (B + x) / (2 * B) * (t * B) = t * x := by
      field_simp [hB.ne']; ring
    have hc := convexOn_exp.2 (Set.mem_univ (-t * B)) (Set.mem_univ (t * B)) hwa hwb hwsum
    simpa only [smul_eq_mul, harg] using hc
  have hint_rhs : Integrable (fun x : ℝ ↦
      ((B - x) / (2 * B)) * Real.exp (-t * B) + ((B + x) / (2 * B)) * Real.exp (t * B)) ν :=
    (((integrable_const B).sub hint_id).div_const (2 * B)).mul_const _ |>.add
      ((((integrable_const B).add hint_id).div_const (2 * B)).mul_const _)
  have hint_le : ∫ x, Real.exp (t * x) ∂ν ≤
      ∫ x, (((B - x) / (2 * B)) * Real.exp (-t * B) +
        ((B + x) / (2 * B)) * Real.exp (t * B)) ∂ν :=
    integral_mono_ae hint_exp hint_rhs (hsupp.mono hconv)
  have hrhs_eq : ∫ x, (((B - x) / (2 * B)) * Real.exp (-t * B) +
        ((B + x) / (2 * B)) * Real.exp (t * B)) ∂ν = Real.cosh (t * B) := by
    have hlin (x : ℝ) : ((B - x) / (2 * B)) * Real.exp (-t * B) +
        ((B + x) / (2 * B)) * Real.exp (t * B) =
        Real.cosh (t * B) + x * ((Real.exp (t * B) - Real.exp (-t * B)) / (2 * B)) := by
      rw [Real.cosh_eq, neg_mul]; field_simp [hB.ne']; ring
    simp_rw [hlin]
    rw [integral_add (integrable_const _) (hint_id.mul_const _), integral_mul_const, hmean,
      zero_mul, add_zero, integral_const, probReal_univ, one_smul]
  rw [hrhs_eq] at hint_le
  exact hint_le.trans (by
    simpa only [mul_pow, mul_comm (B ^ 2) (t ^ 2)] using cosh_le_exp_half_sq (t * B))

/-- Hubbard–Stratonovich identity: `exp (s ^ 2 / 2) = ∫⁻ g, exp (s * g) ∂(gaussianReal 0 1)`. -/
lemma ofReal_exp_half_sq_eq_lintegral_gaussianReal (s : ℝ) :
    ENNReal.ofReal (Real.exp (s ^ 2 / 2)) =
      ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (s * g)) ∂(gaussianReal 0 1) := by
  have hint : Integrable (fun g : ℝ ↦ Real.exp (s * g)) (gaussianReal 0 1) := by
    simpa [mul_comm] using integrable_exp_mul_gaussianReal (μ := (0 : ℝ)) (v := 1) s
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
  congr 1
  have hmgf := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := 1)) s
  simp only [mgf, id_eq, NNReal.coe_one, one_mul] at hmgf
  rw [zero_mul, zero_add] at hmgf
  exact hmgf.symm

/-- Factorization of `lintegral` of a product over a finite `Measure.pi`. -/
lemma lintegral_pi_prod_fin {α : Type*} [MeasurableSpace α] :
    ∀ {m : ℕ} (μ : Fin m → Measure α) [∀ i, IsProbabilityMeasure (μ i)]
      (f : Fin m → α → ℝ≥0∞), (∀ i, Measurable (f i)) →
      ∫⁻ x : Fin m → α, (∏ i : Fin m, f i (x i)) ∂(Measure.pi μ) =
        ∏ i : Fin m, ∫⁻ y : α, f i y ∂(μ i)
  | 0, μ, _, f, _ => by simp [measure_univ]
  | m + 1, μ, _, f, hf => by
    have hmp := measurePreserving_piFinSuccAbove μ 0
    have heq : (fun x : Fin (m + 1) → α ↦ ∏ i : Fin (m + 1), f i (x i)) =
        (fun p : α × (Fin m → α) ↦ f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i)) ∘
          MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0 := by
      ext x
      simp [Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove_apply, Fin.tail]
    rw [heq]
    have h1 := hmp.lintegral_comp_emb
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0).measurableEmbedding
      (fun p : α × (Fin m → α) ↦ f 0 p.1 * ∏ i : Fin m, f i.succ (p.2 i))
    change ∫⁻ a, f 0 ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0) a).1 *
        ∏ i : Fin m, f i.succ
          (((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0) a).2 i)
        ∂Measure.pi μ = _
    rw [h1]
    have hg : Measurable (fun y : Fin m → α ↦ ∏ i : Fin m, f i.succ (y i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    rw [lintegral_prod_mul (f := f 0) (g := fun y : Fin m → α ↦ ∏ i : Fin m, f i.succ (y i))
        (hf 0).aemeasurable hg.aemeasurable]
    have hμ : (fun j : Fin m ↦ μ (Fin.succAbove 0 j)) = fun i : Fin m ↦ μ i.succ := by
      ext j; rfl
    rw [hμ, lintegral_pi_prod_fin (fun i : Fin m ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ),
      Fin.prod_univ_succ]

/-- Quadratic exponential moment bound for i.i.d. bounded centered variables via
Hubbard–Stratonovich and Hoeffding's lemma. -/
theorem lintegral_exp_sq_div_card_of_abs_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {B : ℝ} (hB : 0 < B) (hsupp : ∀ᵐ x ∂ν, |x| ≤ B) (hmean : ∫ x, x ∂ν = 0)
    {m : ℕ} (hm : 1 ≤ m) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ (4 * B ^ 2)⁻¹) :
    ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp (α * (∑ i : Fin m, x i) ^ 2 / (m : ℝ)))
        ∂(Measure.pi fun _ : Fin m ↦ ν) ≤ ENNReal.ofReal 2 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := Real.sqrt (2 * α / (m : ℝ))
  have hc2 : c ^ 2 = 2 * α / (m : ℝ) := Real.sq_sqrt (by positivity)
  have hrewrite (x : Fin m → ℝ) :
      ENNReal.ofReal (Real.exp (α * (∑ i : Fin m, x i) ^ 2 / (m : ℝ))) =
        ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp ((c * g) * ∑ i : Fin m, x i))
          ∂(gaussianReal 0 1) := by
    have harg : α * (∑ i : Fin m, x i) ^ 2 / (m : ℝ) = (c * ∑ i : Fin m, x i) ^ 2 / 2 := by
      rw [mul_pow, hc2]; ring
    rw [harg, ofReal_exp_half_sq_eq_lintegral_gaussianReal]
    congr 1; ext g; congr 2; ring
  simp_rw [hrewrite]
  rw [lintegral_lintegral_swap (by fun_prop)]
  have hinner (g : ℝ) :
      ∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp ((c * g) * ∑ i : Fin m, x i))
          ∂(Measure.pi fun _ : Fin m ↦ ν) ≤
        ENNReal.ofReal (Real.exp (g ^ 2 / (4 * ((1 : ℕ) : ℝ)))) := by
    have hprod_eq (x : Fin m → ℝ) :
        ENNReal.ofReal (Real.exp ((c * g) * ∑ i : Fin m, x i)) =
          ∏ i : Fin m, ENNReal.ofReal (Real.exp ((c * g) * x i)) := by
      rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    simp_rw [hprod_eq]
    rw [lintegral_pi_prod_fin (fun _ : Fin m ↦ ν)
      (fun _ y ↦ ENNReal.ofReal (Real.exp ((c * g) * y))) (fun _ ↦ by fun_prop)]
    calc ∏ _i : Fin m, ∫⁻ y : ℝ, ENNReal.ofReal (Real.exp ((c * g) * y)) ∂ν
        ≤ ∏ _i : Fin m, ENNReal.ofReal (Real.exp (B ^ 2 * (c * g) ^ 2 / 2)) :=
          Finset.prod_le_prod fun _ _ ↦ lintegral_exp_mul_le_of_abs_le hB hsupp hmean (c * g)
      _ = ENNReal.ofReal (Real.exp (B ^ 2 * α * g ^ 2)) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
          congr 2
          rw [mul_pow, hc2]
          field_simp [hm_pos.ne']
      _ ≤ ENNReal.ofReal (Real.exp (g ^ 2 / (4 * ((1 : ℕ) : ℝ)))) := by
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have hBa : B ^ 2 * α ≤ 1 / 4 := by
            have h1 := mul_le_mul_of_nonneg_left hα1 (sq_nonneg B)
            have h2 : B ^ 2 * (4 * B ^ 2)⁻¹ = 1 / 4 := by field_simp [hB.ne']
            linarith
          simp only [Nat.cast_one, mul_one]
          nlinarith [sq_nonneg g]
  calc ∫⁻ g : ℝ, (∫⁻ x : Fin m → ℝ, ENNReal.ofReal (Real.exp ((c * g) * ∑ i : Fin m, x i))
          ∂(Measure.pi fun _ : Fin m ↦ ν)) ∂(gaussianReal 0 1)
      ≤ ∫⁻ g : ℝ, ENNReal.ofReal (Real.exp (g ^ 2 / (4 * ((1 : ℕ) : ℝ))))
          ∂(gaussianReal 0 1) := lintegral_mono hinner
    _ ≤ ENNReal.ofReal 2 := by
        simpa using lintegral_exp_sq_div_four_mul_gaussianReal (m := 1) le_rfl

end HubbardStratonovich

/-! ### Section 4: Geometric Parseval Inequality on Halving Paths -/

section GeomParseval

private lemma sum_inv_sqrt_two_pow_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((2 : ℝ) ^ (-(j : ℝ) / 2)) ≤ 4 := by
  have hgeom : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((Real.sqrt 2)⁻¹) ^ j ≤ 4 := fun k ↦ by
    have hr0 : (0 : ℝ) ≤ (Real.sqrt 2)⁻¹ := by positivity
    have hr1 : (Real.sqrt 2)⁻¹ < 1 := by
      rw [inv_lt_one₀ (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.lt_sqrt_of_sq_lt (by norm_num)
    have hden : (1 / 4 : ℝ) ≤ 1 - (Real.sqrt 2)⁻¹ := by
      have hs : (4 / 3 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
      have hinv : (Real.sqrt 2)⁻¹ ≤ 3 / 4 := by
        rw [inv_le_comm₀ (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)]
        linarith
      linarith
    calc ∑ j ∈ Finset.range k, ((Real.sqrt 2)⁻¹) ^ j
        ≤ (1 - (Real.sqrt 2)⁻¹)⁻¹ := by
          have h1 : (1 - ((Real.sqrt 2)⁻¹) ^ k) / (1 - (Real.sqrt 2)⁻¹) ≤
              1 / (1 - (Real.sqrt 2)⁻¹) :=
            div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) (by linarith)
          rw [one_div] at h1
          have h2 := geom_sum_eq hr1.ne k
          have h3 : (1 - ((Real.sqrt 2)⁻¹) ^ k) / (1 - (Real.sqrt 2)⁻¹) =
              (((Real.sqrt 2)⁻¹) ^ k - 1) / ((Real.sqrt 2)⁻¹ - 1) := by
            rw [← neg_div_neg_eq]; congr 1 <;> ring
          linarith
      _ ≤ 4 := by
          rw [inv_le_comm₀ (by linarith) (by norm_num)]
          linarith
  have heq (j : ℕ) : (2 : ℝ) ^ (-(j : ℝ) / 2) = ((Real.sqrt 2)⁻¹) ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  simp_rw [heq]
  exact hgeom m

private lemma sum_pair_biUnion_bound (n : ℕ) :
    ∑ d ∈ Finset.range n, (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) ≤ 8 := by
  have hsub : Finset.range n ⊆
      Finset.biUnion (Finset.range n) (fun q ↦ ({2 * q, 2 * q + 1} : Finset ℕ)) := by
    intro d hd
    rw [Finset.mem_biUnion]
    refine ⟨d / 2, Finset.mem_range.mpr (by have := Finset.mem_range.mp hd; omega), ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range n) : Set ℕ)
      (fun q ↦ ({2 * q, 2 * q + 1} : Finset ℕ)) := by
    intro q₁ _ q₂ _ hne
    change Disjoint ({2 * q₁, 2 * q₁ + 1} : Finset ℕ) ({2 * q₂, 2 * q₂ + 1} : Finset ℕ)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
    omega
  have hpair : ∑ d ∈ Finset.range n, (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) ≤
      2 * ∑ q ∈ Finset.range n, (2 : ℝ) ^ (-(q : ℝ) / 2) := by
    calc ∑ d ∈ Finset.range n, (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2)
        ≤ ∑ d ∈ Finset.biUnion (Finset.range n)
            (fun q ↦ ({2 * q, 2 * q + 1} : Finset ℕ)),
            (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ q ∈ Finset.range n,
            ∑ d ∈ ({2 * q, 2 * q + 1} : Finset ℕ), (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) :=
          Finset.sum_biUnion hdisj
      _ = 2 * ∑ q ∈ Finset.range n, (2 : ℝ) ^ (-(q : ℝ) / 2) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [Finset.sum_pair (by omega : 2 * q ≠ 2 * q + 1)]
          have hq1 : (2 * q) / 2 = q := by omega
          have hq2 : (2 * q + 1) / 2 = q := by omega
          rw [hq1, hq2, two_mul]
  linarith [hpair, sum_inv_sqrt_two_pow_le n]

/-- **Geometric Parseval inequality**: if block sizes `W r` are antitone and halve at least every
two steps (`2 * W (r + 2) ≤ W r`), with piece sizes `0 < w s ≤ W s`, then the cumulative tail sums
`S r = ∑ s ∈ Finset.Icc r L, a s` satisfy `∑ r ≤ L, S r ^ 2 / W r ≤ 64 * ∑ s ≤ L, a s ^ 2 / w s`. -/
theorem geom_parseval_sq_sum_le (L : ℕ) (a w W : ℕ → ℝ)
    (hw_pos : ∀ s ≤ L, 0 < w s) (hw_le : ∀ s ≤ L, w s ≤ W s)
    (hW_anti : ∀ r₁ r₂, r₁ ≤ r₂ → r₂ ≤ L → W r₂ ≤ W r₁)
    (hW_halve : ∀ r, r + 2 ≤ L → 2 * W (r + 2) ≤ W r) :
    ∑ r ∈ Finset.range (L + 1),
        (∑ s ∈ Finset.Icc r L, a s) ^ 2 / W r ≤
      64 * ∑ s ∈ Finset.range (L + 1), a s ^ 2 / w s := by
  have hW_pos : ∀ r ≤ L, 0 < W r := fun r hr ↦ lt_of_lt_of_le (hw_pos r hr) (hw_le r hr)
  have hW_step : ∀ r k, r + 2 * k ≤ L → (2 : ℝ) ^ k * W (r + 2 * k) ≤ W r := by
    intro r k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := hW_halve (r + 2 * k) (by omega)
      calc (2 : ℝ) ^ (k + 1) * W (r + 2 * (k + 1))
          = (2 : ℝ) ^ k * (2 * W ((r + 2 * k) + 2)) := by rw [pow_succ]; ring_nf
        _ ≤ (2 : ℝ) ^ k * W (r + 2 * k) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ ≤ W r := h1
  have hW_sqrt_ratio : ∀ r s, r ≤ s → s ≤ L →
      Real.sqrt (W s) ≤ (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) * Real.sqrt (W r) := by
    intro r s hrs hsL
    set q := (s - r) / 2
    have hle : W s ≤ W (r + 2 * q) := hW_anti (r + 2 * q) s (by omega) hsL
    have hpow : (2 : ℝ) ^ q * W s ≤ W r :=
      (mul_le_mul_of_nonneg_left hle (by positivity)).trans (hW_step r q (by omega))
    have hsq : W s ≤ (2 : ℝ) ^ (-(q : ℝ)) * W r := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_mul_eq_div,
        le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ q)]
      linarith
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by positivity)] at hsqrt
    have hrpow : Real.sqrt ((2 : ℝ) ^ (-(q : ℝ))) = (2 : ℝ) ^ (-(q : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by norm_num)]; congr 1; ring
    rwa [hrpow] at hsqrt
  have hsum_down : ∀ r ≤ L,
      ∑ s ∈ Finset.Icc r L, Real.sqrt (w s) ≤ 8 * Real.sqrt (W r) := by
    intro r hrL
    have h1 : ∑ s ∈ Finset.Icc r L, Real.sqrt (w s) ≤
        ∑ s ∈ Finset.Icc r L, ((2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) * Real.sqrt (W r)) :=
      Finset.sum_le_sum fun s hs ↦ by
        have hsr := Finset.mem_Icc.mp hs
        exact (Real.sqrt_le_sqrt (hw_le s hsr.2)).trans (hW_sqrt_ratio r s hsr.1 hsr.2)
    rw [← Finset.sum_mul] at h1
    have h2 : ∑ s ∈ Finset.Icc r L, (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) ≤ 8 := by
      have hshift : ∑ s ∈ Finset.Icc r L, (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) =
          ∑ d ∈ Finset.range (L - r + 1), (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) := by
        refine Finset.sum_nbij' (fun s ↦ s - r) (fun d ↦ r + d) ?_ ?_ ?_ ?_ ?_
        · intro s hs; simp only [Finset.mem_Icc] at hs; simp only [Finset.mem_range]; omega
        · intro d hd; simp only [Finset.mem_range] at hd; simp only [Finset.mem_Icc]; omega
        · intro s hs; simp only [Finset.mem_Icc] at hs; omega
        · intro d _; omega
        · intro s _; rfl
      rw [hshift]
      exact sum_pair_biUnion_bound (L - r + 1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _))
  have hsum_up : ∀ s ≤ L,
      ∑ r ∈ Finset.range (s + 1), (Real.sqrt (W r))⁻¹ ≤ 8 * (Real.sqrt (w s))⁻¹ := by
    intro s hsL
    have h1 : ∑ r ∈ Finset.range (s + 1), (Real.sqrt (W r))⁻¹ ≤
        ∑ r ∈ Finset.range (s + 1),
          ((2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) * (Real.sqrt (w s))⁻¹) :=
      Finset.sum_le_sum fun r hr ↦ by
        have hrs : r ≤ s := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
        have hws_pos : 0 < Real.sqrt (w s) := Real.sqrt_pos.mpr (hw_pos s hsL)
        have hWr_pos : 0 < Real.sqrt (W r) := Real.sqrt_pos.mpr (hW_pos r (hrs.trans hsL))
        have hratio := (Real.sqrt_le_sqrt (hw_le s hsL)).trans (hW_sqrt_ratio r s hrs hsL)
        have hdiv : (Real.sqrt (W r))⁻¹ * Real.sqrt (w s) ≤
            (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) := by
          rw [inv_mul_eq_div, div_le_iff₀ hWr_pos]; exact hratio
        calc (Real.sqrt (W r))⁻¹
            = ((Real.sqrt (W r))⁻¹ * Real.sqrt (w s)) * (Real.sqrt (w s))⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hws_pos.ne', mul_one]
          _ ≤ (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) * (Real.sqrt (w s))⁻¹ :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
    rw [← Finset.sum_mul] at h1
    have h2 : ∑ r ∈ Finset.range (s + 1), (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) ≤ 8 := by
      have hshift : ∑ r ∈ Finset.range (s + 1), (2 : ℝ) ^ (-(((s - r) / 2 : ℕ) : ℝ) / 2) =
          ∑ d ∈ Finset.range (s + 1), (2 : ℝ) ^ (-((d / 2 : ℕ) : ℝ) / 2) := by
        refine Finset.sum_nbij' (fun r ↦ s - r) (fun d ↦ s - d) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr ⊢; omega
        · intro d hd; simp only [Finset.mem_range] at hd ⊢; omega
        · intro r hr; simp only [Finset.mem_range] at hr; omega
        · intro d hd; simp only [Finset.mem_range] at hd; omega
        · intro r _; rfl
      rw [hshift]
      exact sum_pair_biUnion_bound (s + 1)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  -- Cauchy–Schwarz on each tail sum `S r` with weights `w s ^ (1/4)`
  have hcs (r : ℕ) (hr : r ∈ Finset.range (L + 1)) :
      (∑ s ∈ Finset.Icc r L, a s) ^ 2 / W r ≤
        8 * (Real.sqrt (W r))⁻¹ * ∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s) := by
    have hrL : r ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hWr_pos : 0 < W r := hW_pos r hrL
    have hsWr_pos : 0 < Real.sqrt (W r) := Real.sqrt_pos.mpr hWr_pos
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc r L)
      (fun s ↦ a s / (Real.sqrt (Real.sqrt (w s)))) (fun s ↦ Real.sqrt (Real.sqrt (w s)))
    have hlhs : ∑ s ∈ Finset.Icc r L,
        (a s / Real.sqrt (Real.sqrt (w s))) * Real.sqrt (Real.sqrt (w s)) =
        ∑ s ∈ Finset.Icc r L, a s := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hpos : 0 < Real.sqrt (Real.sqrt (w s)) :=
        Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (hw_pos s (Finset.mem_Icc.mp hs).2))
      exact div_mul_cancel₀ _ hpos.ne'
    have hrhs1 : ∑ s ∈ Finset.Icc r L, (a s / Real.sqrt (Real.sqrt (w s))) ^ 2 =
        ∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s) := by
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [div_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have hrhs2 : ∑ s ∈ Finset.Icc r L, (Real.sqrt (Real.sqrt (w s))) ^ 2 =
        ∑ s ∈ Finset.Icc r L, Real.sqrt (w s) := by
      refine Finset.sum_congr rfl fun s _ ↦ Real.sq_sqrt (Real.sqrt_nonneg _)
    rw [hlhs, hrhs1, hrhs2] at h1
    have h2 : (∑ s ∈ Finset.Icc r L, a s) ^ 2 ≤
        (∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) * (8 * Real.sqrt (W r)) :=
      h1.trans (mul_le_mul_of_nonneg_left (hsum_down r hrL)
        (Finset.sum_nonneg fun s _ ↦ div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)))
    rw [div_le_iff₀ hWr_pos]
    have hcan : (Real.sqrt (W r))⁻¹ * W r = Real.sqrt (W r) := by
      calc (Real.sqrt (W r))⁻¹ * W r
          = (Real.sqrt (W r))⁻¹ * (Real.sqrt (W r) * Real.sqrt (W r)) := by
            rw [Real.mul_self_sqrt hWr_pos.le]
        _ = Real.sqrt (W r) := by rw [← mul_assoc, inv_mul_cancel₀ hsWr_pos.ne', one_mul]
    calc (∑ s ∈ Finset.Icc r L, a s) ^ 2
        ≤ (∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) * (8 * Real.sqrt (W r)) := h2
      _ = 8 * (∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) * Real.sqrt (W r) := by ring
      _ = 8 * (∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) *
            ((Real.sqrt (W r))⁻¹ * W r) := by rw [hcan]
      _ = 8 * (Real.sqrt (W r))⁻¹ * (∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) * W r := by
          ring
  -- Swap sums over `r ≤ s ≤ L` and apply `hsum_up`
  calc ∑ r ∈ Finset.range (L + 1), (∑ s ∈ Finset.Icc r L, a s) ^ 2 / W r
      ≤ ∑ r ∈ Finset.range (L + 1),
          (8 * (Real.sqrt (W r))⁻¹ * ∑ s ∈ Finset.Icc r L, a s ^ 2 / Real.sqrt (w s)) :=
        Finset.sum_le_sum hcs
    _ = 8 * ∑ r ∈ Finset.range (L + 1),
          ∑ s ∈ Finset.Icc r L, (Real.sqrt (W r))⁻¹ * (a s ^ 2 / Real.sqrt (w s)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [mul_assoc, Finset.mul_sum]
    _ = 8 * ∑ s ∈ Finset.range (L + 1),
          (∑ r ∈ Finset.range (s + 1), (Real.sqrt (W r))⁻¹) * (a s ^ 2 / Real.sqrt (w s)) := by
        congr 1
        simp_rw [Finset.sum_mul]
        have hswap : ∀ f : ℕ → ℕ → ℝ,
            ∑ r ∈ Finset.range (L + 1), ∑ s ∈ Finset.Icc r L, f r s =
              ∑ s ∈ Finset.range (L + 1), ∑ r ∈ Finset.range (s + 1), f r s := by
          intro f
          rw [Finset.sum_sigma', Finset.sum_sigma']
          refine Finset.sum_nbij' (fun p ↦ ⟨p.2, p.1⟩) (fun p ↦ ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
            omega
          · intro p hp
            simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_Icc] at hp ⊢
            omega
          · intro ⟨_, _⟩ _; rfl
          · intro ⟨_, _⟩ _; rfl
          · intro ⟨_, _⟩ _; rfl
        exact hswap _
    _ ≤ 8 * ∑ s ∈ Finset.range (L + 1),
          (8 * (Real.sqrt (w s))⁻¹) * (a s ^ 2 / Real.sqrt (w s)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s hs ↦ ?_) (by norm_num)
        exact mul_le_mul_of_nonneg_right (hsum_up s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)))
          (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
    _ = 64 * ∑ s ∈ Finset.range (L + 1), a s ^ 2 / w s := by
        rw [show (64 : ℝ) = 8 * 8 by norm_num, mul_assoc]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hws_pos : 0 < w s := hw_pos s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
        field_simp [(Real.sqrt_pos.mpr hws_pos).ne', hws_pos.ne']
        rw [Real.sq_sqrt hws_pos.le, mul_comm]

end GeomParseval

end ProbabilityTheory
