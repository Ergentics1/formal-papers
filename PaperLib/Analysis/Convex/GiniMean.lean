module

public import PaperLib.Analysis.Convex.PowerMean
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Weighted and Unweighted Gini Means

This module defines the weighted and unweighted two-parameter Gini means on finite index types
`ι : Type*` together with the associated Gini deviation kernel `Convex.giniChi`, develops their
basic algebraic, homogeneity, positivity, symmetry, and inversion properties, relates `s = 0` to
`Convex.weightedPowerMean`, establishes the deviation-kernel characterization and general
Minkowski subadditivity criteria, and records base-case bounds and counterexamples.

## Main declarations

* Weighted and unweighted Gini means: `Convex.weightedGiniMean`, `Convex.weightedGiniMean_def`,
  `Convex.weightedGiniMean_apply_of_ne`, `Convex.weightedGiniMean_apply_self`, `Convex.giniMean`,
  `Convex.giniMean_def`, `Convex.giniMean_apply_of_ne`, `Convex.giniMean_apply_self`,
  `Convex.giniMean_eq_weightedGiniMean_const`.
* Bridge, positivity, constant, scaling, symmetry, and parameter-inversion laws:
  `Convex.weightedGiniMean_zero_eq_weightedPowerMean`, `Convex.weightedGiniMean_pos`,
  `Convex.giniMean_pos`, `Convex.weightedGiniMean_const`, `Convex.giniMean_const`,
  `Convex.weightedGiniMean_smul`, `Convex.giniMean_smul`, `Convex.weightedGiniMean_comm`,
  `Convex.giniMean_comm`, `Convex.weightedGiniMean_neg_params`, `Convex.giniMean_neg_params`.
* Gini deviation kernel: `Convex.giniChi`, `Convex.giniChi_def`, `Convex.giniChi_apply_of_ne`,
  `Convex.giniChi_apply_self`, `Convex.giniChi_one`, `Convex.giniChi_comm`,
  `Convex.sum_giniChi_div_weightedGiniMean`, `Convex.weightedGiniMean_le_of_sum_giniChi_nonpos`.
* Minkowski subadditivity and counterexamples:
  `Convex.weightedGiniMean_le_add_of_giniChi_convex`, `Convex.giniMean_le_add_of_giniChi_convex`,
  `Convex.weightedGiniMean_one_zero_add`, `Convex.giniMean_one_zero_add`,
  `Convex.giniMean_one_zero_le_add`, `Convex.weightedGiniMean_two_zero_le_add`,
  `Convex.giniMean_two_zero_le_add`, `Convex.giniMean_two_zero_le_add_fin2`,
  `Convex.not_global_giniMean_minkowski_of_neg_param`,
  `Convex.not_global_giniMean_holder_of_zero_max`.
-/

public section

namespace Convex

/-! ### 1. Weighted and unweighted Gini means -/

section GiniMeanDef

variable {ι : Type*} [Fintype ι]

/-- The weighted Gini mean of orders `(r, s)` with weights `w : ι → ℝ` on `x : ι → ℝ`, defined
for `r ≠ s` as `((∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s)) ^ (1 / (r - s))` and for
`r = s` as `Real.exp ((∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r))`. -/
noncomputable def weightedGiniMean (r s : ℝ) (w : ι → ℝ) (x : ι → ℝ) : ℝ :=
  if r ≠ s then
    ((∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s)) ^ (1 / (r - s))
  else
    Real.exp ((∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r))

/-- Definitional expansion of `Convex.weightedGiniMean`. -/
theorem weightedGiniMean_def (r s : ℝ) (w x : ι → ℝ) :
    weightedGiniMean r s w x =
      if r ≠ s then
        ((∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s)) ^ (1 / (r - s))
      else
        Real.exp ((∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r)) := by
  rw [weightedGiniMean]

/-- Pointwise evaluation of `Convex.weightedGiniMean` when `r ≠ s`. -/
@[simp, grind =]
theorem weightedGiniMean_apply_of_ne {r s : ℝ} (hrs : r ≠ s) (w x : ι → ℝ) :
    weightedGiniMean r s w x =
      ((∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s)) ^ (1 / (r - s)) := by
  rw [weightedGiniMean_def, ite_eq_left_iff]
  intro h
  exact absurd hrs h

/-- Pointwise evaluation of `Convex.weightedGiniMean` on the diagonal `r = s`. -/
@[simp, grind =]
theorem weightedGiniMean_apply_self (r : ℝ) (w x : ι → ℝ) :
    weightedGiniMean r r w x =
      Real.exp ((∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r)) := by
  rw [weightedGiniMean_def, ite_eq_right_iff]
  intro h
  exact absurd rfl h

/-- The unweighted Gini mean of orders `(r, s)` on `x : ι → ℝ`, defined as
`Convex.weightedGiniMean r s (fun _ ↦ 1) x`. -/
noncomputable def giniMean (r s : ℝ) (x : ι → ℝ) : ℝ :=
  weightedGiniMean r s (fun _ ↦ 1) x

/-- Definitional expansion of `Convex.giniMean`. -/
theorem giniMean_def (r s : ℝ) (x : ι → ℝ) :
    giniMean r s x = weightedGiniMean r s (fun _ ↦ 1) x := by
  rw [giniMean]

/-- Pointwise evaluation of `Convex.giniMean` when `r ≠ s`. -/
@[simp, grind =]
theorem giniMean_apply_of_ne {r s : ℝ} (hrs : r ≠ s) (x : ι → ℝ) :
    giniMean r s x = ((∑ i, (x i) ^ r) / (∑ i, (x i) ^ s)) ^ (1 / (r - s)) := by
  simp [giniMean_def, weightedGiniMean_apply_of_ne hrs]

/-- Pointwise evaluation of `Convex.giniMean` on the diagonal `r = s`. -/
@[simp, grind =]
theorem giniMean_apply_self (r : ℝ) (x : ι → ℝ) :
    giniMean r r x = Real.exp ((∑ i, (x i) ^ r * Real.log (x i)) / (∑ i, (x i) ^ r)) := by
  simp [giniMean_def]

/-- Scaling uniform weights by any nonzero constant `c ≠ 0` preserves `Convex.weightedGiniMean`:
`Convex.giniMean r s x = Convex.weightedGiniMean r s (fun _ ↦ c) x`. -/
theorem giniMean_eq_weightedGiniMean_const (r s : ℝ) (x : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    giniMean r s x = weightedGiniMean r s (fun _ ↦ c) x := by
  by_cases hrs : r = s
  · subst hrs
    rw [giniMean_apply_self, weightedGiniMean_apply_self]
    have hnum : ∑ i, c * (x i) ^ r * Real.log (x i) = c * ∑ i, (x i) ^ r * Real.log (x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hden : ∑ i, c * (x i) ^ r = c * ∑ i, (x i) ^ r := by rw [Finset.mul_sum]
    rw [hnum, hden, mul_div_mul_left _ _ hc]
  · rw [giniMean_apply_of_ne hrs, weightedGiniMean_apply_of_ne hrs]
    have hr : ∑ i, c * (x i) ^ r = c * ∑ i, (x i) ^ r := by rw [Finset.mul_sum]
    have hs : ∑ i, c * (x i) ^ s = c * ∑ i, (x i) ^ s := by rw [Finset.mul_sum]
    rw [hr, hs, mul_div_mul_left _ _ hc]

end GiniMeanDef

/-! ### 2. Structural properties and relation to `Convex.weightedPowerMean` -/

section GiniMeanProps

variable {ι : Type*} [Fintype ι]

private lemma sum_weighted_rpow_pos [Nonempty ι] (t : ℝ) {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) : 0 < ∑ i, w i * (x i) ^ t :=
  Finset.sum_pos (fun i _ ↦ mul_pos (hw i) (Real.rpow_pos_of_pos (hx i) t))
    Finset.univ_nonempty

/-- When the weights satisfy `∑ i, w i = 1` and `r ≠ 0`, `Convex.weightedGiniMean r 0 w x`
agrees with `Convex.weightedPowerMean (1 / r) w x`. -/
theorem weightedGiniMean_zero_eq_weightedPowerMean {r : ℝ} {w x : ι → ℝ}
    (hw : ∑ i, w i = 1) (hr : r ≠ 0) :
    weightedGiniMean r 0 w x = weightedPowerMean (1 / r) w x := by
  rw [weightedGiniMean_apply_of_ne hr, weightedPowerMean_apply, sub_zero, one_div_one_div]
  have hden : ∑ i, w i * (x i) ^ (0 : ℝ) = 1 := by
    simpa only [Real.rpow_zero, mul_one] using hw
  rw [hden, div_one]

/-- Strict positivity of `Convex.weightedGiniMean` for strictly positive weights and coordinates
on a nonempty finite index type. -/
theorem weightedGiniMean_pos [Nonempty ι] {r s : ℝ} {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) : 0 < weightedGiniMean r s w x := by
  by_cases hrs : r = s
  · subst hrs
    rw [weightedGiniMean_apply_self]
    exact Real.exp_pos _
  · rw [weightedGiniMean_apply_of_ne hrs]
    exact Real.rpow_pos_of_pos
      (div_pos (sum_weighted_rpow_pos r hw hx) (sum_weighted_rpow_pos s hw hx)) _

/-- Strict positivity of `Convex.giniMean` for strictly positive coordinates on a nonempty finite
index type. -/
theorem giniMean_pos [Nonempty ι] {r s : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    0 < giniMean r s x :=
  weightedGiniMean_pos (fun _ ↦ zero_lt_one) hx

/-- Evaluation of `Convex.weightedGiniMean` on a positive constant vector `fun _ ↦ c` when the
total weight is nonzero. -/
theorem weightedGiniMean_const {r s c : ℝ} {w : ι → ℝ} (hw : ∑ i, w i ≠ 0) (hc : 0 < c) :
    weightedGiniMean r s w (fun _ ↦ c) = c := by
  by_cases hrs : r = s
  · subst hrs
    rw [weightedGiniMean_apply_self]
    have hnum : ∑ i, w i * c ^ r * Real.log c = (∑ i, w i) * (c ^ r * Real.log c) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hden : ∑ i, w i * c ^ r = (∑ i, w i) * c ^ r := by rw [← Finset.sum_mul]
    have hcr : c ^ r ≠ 0 := (Real.rpow_pos_of_pos hc r).ne'
    rw [hnum, hden, mul_div_mul_left _ _ hw, mul_div_cancel_left₀ _ hcr, Real.exp_log hc]
  · rw [weightedGiniMean_apply_of_ne hrs]
    have hr : ∑ i, w i * c ^ r = (∑ i, w i) * c ^ r := by rw [← Finset.sum_mul]
    have hs : ∑ i, w i * c ^ s = (∑ i, w i) * c ^ s := by rw [← Finset.sum_mul]
    rw [hr, hs, mul_div_mul_left _ _ hw, ← Real.rpow_sub hc, ← Real.rpow_mul hc.le,
      mul_one_div_cancel (sub_ne_zero.mpr hrs), Real.rpow_one]

/-- Evaluation of `Convex.giniMean` on a positive constant vector `fun _ ↦ c` on a nonempty finite
index type. -/
theorem giniMean_const [Nonempty ι] {r s c : ℝ} (hc : 0 < c) :
    giniMean r s (fun _ : ι ↦ c) = c := by
  have hcard : ∑ _ : ι, (1 : ℝ) ≠ 0 := by simp [Fintype.card_ne_zero]
  exact weightedGiniMean_const hcard hc

private lemma sum_weighted_rpow_smul (t p : ℝ) (ht : 0 ≤ t) {w x : ι → ℝ}
    (hx : ∀ i, 0 < x i) :
    ∑ i, w i * ((t • x) i) ^ p = t ^ p * ∑ i, w i * (x i) ^ p := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht (hx i).le]
  ring

/-- Positive `1`-homogeneity of `Convex.weightedGiniMean` for strictly positive weights and
coordinates on a nonempty finite index type. -/
theorem weightedGiniMean_smul [Nonempty ι] {r s t : ℝ} {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    weightedGiniMean r s w (t • x) = t * weightedGiniMean r s w x := by
  by_cases hrs : r = s
  · subst hrs
    rw [weightedGiniMean_apply_self, weightedGiniMean_apply_self]
    have hS_pos : 0 < ∑ i, w i * (x i) ^ r := sum_weighted_rpow_pos r hw hx
    have htr : t ^ r ≠ 0 := (Real.rpow_pos_of_pos ht r).ne'
    have hnum : ∑ i, w i * ((t • x) i) ^ r * Real.log ((t • x) i) =
        t ^ r * (Real.log t * ∑ i, w i * (x i) ^ r +
          ∑ i, w i * (x i) ^ r * Real.log (x i)) := by
      have hterm : ∀ i ∈ (Finset.univ : Finset ι),
          w i * ((t • x) i) ^ r * Real.log ((t • x) i) =
            t ^ r * (Real.log t * (w i * (x i) ^ r)) +
              t ^ r * (w i * (x i) ^ r * Real.log (x i)) := by
        intro i _
        rw [Pi.smul_apply, smul_eq_mul, Real.mul_rpow ht.le (hx i).le,
          Real.log_mul ht.ne' (hx i).ne']
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum, ← Finset.mul_sum, mul_add]
    rw [hnum, sum_weighted_rpow_smul t r ht.le hx, mul_div_mul_left _ _ htr, add_div,
      mul_div_cancel_right₀ _ hS_pos.ne', Real.exp_add, Real.exp_log ht]
  · rw [weightedGiniMean_apply_of_ne hrs, weightedGiniMean_apply_of_ne hrs]
    have hQ : 0 ≤ (∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s) :=
      div_nonneg (sum_weighted_rpow_pos r hw hx).le (sum_weighted_rpow_pos s hw hx).le
    rw [sum_weighted_rpow_smul t r ht.le hx, sum_weighted_rpow_smul t s ht.le hx,
      mul_div_mul_comm, ← Real.rpow_sub ht, Real.mul_rpow (Real.rpow_nonneg ht.le _) hQ,
      ← Real.rpow_mul ht.le, mul_one_div_cancel (sub_ne_zero.mpr hrs), Real.rpow_one]

/-- Positive `1`-homogeneity of `Convex.giniMean` for strictly positive coordinates on a nonempty
finite index type. -/
theorem giniMean_smul [Nonempty ι] {r s t : ℝ} {x : ι → ℝ} (hx : ∀ i, 0 < x i) (ht : 0 < t) :
    giniMean r s (t • x) = t * giniMean r s x :=
  weightedGiniMean_smul (fun _ ↦ zero_lt_one) hx ht

/-- Symmetry of `Convex.weightedGiniMean` in its order parameters `(r, s)`. -/
theorem weightedGiniMean_comm (r s : ℝ) (w x : ι → ℝ) :
    weightedGiniMean r s w x = weightedGiniMean s r w x := by
  by_cases hrs : r = s
  · subst hrs; rfl
  · rw [weightedGiniMean_apply_of_ne hrs, weightedGiniMean_apply_of_ne (Ne.symm hrs)]
    set A : ℝ := ∑ i, w i * (x i) ^ r
    set B : ℝ := ∑ i, w i * (x i) ^ s
    have hp : 1 / (s - r) = -(1 / (r - s)) := by
      have h1 : r - s ≠ 0 := sub_ne_zero.mpr hrs
      have h2 : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
      field_simp; ring
    rw [hp]
    by_cases hA : A = 0
    · simp [hA, sub_ne_zero.mpr hrs]
    · by_cases hB : B = 0
      · simp [hB, sub_ne_zero.mpr hrs]
      · have hBA : B / A = (A / B)⁻¹ := (inv_div A B).symm
        rw [hBA]
        rcases lt_trichotomy (A / B) 0 with hneg | hzero | hpos
        · rw [Real.rpow_def_of_neg (inv_lt_zero.mpr hneg), Real.rpow_def_of_neg hneg,
            Real.log_inv, neg_mul, mul_neg, neg_neg, neg_mul, Real.cos_neg]
        · exact absurd hzero (div_ne_zero hA hB)
        · rw [Real.inv_rpow hpos.le, Real.rpow_neg hpos.le, inv_inv]

/-- Symmetry of `Convex.giniMean` in its order parameters `(r, s)`. -/
theorem giniMean_comm (r s : ℝ) (x : ι → ℝ) : giniMean r s x = giniMean s r x :=
  weightedGiniMean_comm r s (fun _ ↦ 1) x

/-- Parameter negation paired with coordinatewise inversion inverts `Convex.weightedGiniMean`. -/
theorem weightedGiniMean_neg_params [Nonempty ι] (r s : ℝ) {w x : ι → ℝ}
    (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) :
    weightedGiniMean (-r) (-s) w (fun i ↦ (x i)⁻¹) = (weightedGiniMean r s w x)⁻¹ := by
  have hinv_pow : ∀ (t : ℝ) (i : ι), (x i)⁻¹ ^ (-t) = (x i) ^ t := fun t i ↦ by
    rw [Real.inv_rpow (hx i).le, Real.rpow_neg (hx i).le, inv_inv]
  by_cases hrs : r = s
  · subst hrs
    rw [weightedGiniMean_apply_self, weightedGiniMean_apply_self, ← Real.exp_neg]
    have hnum : ∑ i, w i * (x i)⁻¹ ^ (-r) * Real.log (x i)⁻¹ =
        -∑ i, w i * (x i) ^ r * Real.log (x i) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hinv_pow r i, Real.log_inv]
      ring
    have hden : ∑ i, w i * (x i)⁻¹ ^ (-r) = ∑ i, w i * (x i) ^ r :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hinv_pow r i]
    rw [hnum, hden, neg_div]
  · have hneg : -r ≠ -s := fun h ↦ hrs (neg_inj.mp h)
    rw [weightedGiniMean_apply_of_ne hneg, weightedGiniMean_apply_of_ne hrs]
    have hA_eq : ∑ i, w i * (x i)⁻¹ ^ (-r) = ∑ i, w i * (x i) ^ r :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hinv_pow r i]
    have hB_eq : ∑ i, w i * (x i)⁻¹ ^ (-s) = ∑ i, w i * (x i) ^ s :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hinv_pow s i]
    have hA_pos : 0 < ∑ i, w i * (x i) ^ r := sum_weighted_rpow_pos r hw hx
    have hB_pos : 0 < ∑ i, w i * (x i) ^ s := sum_weighted_rpow_pos s hw hx
    have hexp : 1 / (-r - -s) = -(1 / (r - s)) := by
      have h1 : r - s ≠ 0 := sub_ne_zero.mpr hrs
      have h2 : -r - -s ≠ 0 := sub_ne_zero.mpr hneg
      field_simp; ring
    rw [hA_eq, hB_eq, hexp, Real.rpow_neg (div_pos hA_pos hB_pos).le]

/-- Parameter negation paired with coordinatewise inversion inverts `Convex.giniMean`. -/
theorem giniMean_neg_params [Nonempty ι] (r s : ℝ) {x : ι → ℝ} (hx : ∀ i, 0 < x i) :
    giniMean (-r) (-s) (fun i ↦ (x i)⁻¹) = (giniMean r s x)⁻¹ :=
  weightedGiniMean_neg_params r s (fun _ ↦ zero_lt_one) hx

end GiniMeanProps

/-! ### 3. The Gini deviation kernel `Convex.giniChi` -/

section GiniChi

/-- The Gini deviation kernel `giniChi r s t`, equal to `(t ^ r - t ^ s) / (r - s)` when `r ≠ s`
and `t ^ r * Real.log t` when `r = s`. -/
noncomputable def giniChi (r s t : ℝ) : ℝ :=
  if r ≠ s then (t ^ r - t ^ s) / (r - s) else t ^ r * Real.log t

/-- Definitional expansion of `Convex.giniChi`. -/
theorem giniChi_def (r s t : ℝ) :
    giniChi r s t = if r ≠ s then (t ^ r - t ^ s) / (r - s) else t ^ r * Real.log t := by
  rw [giniChi]

/-- Pointwise evaluation of `Convex.giniChi` when `r ≠ s`. -/
@[simp, grind =]
theorem giniChi_apply_of_ne {r s : ℝ} (hrs : r ≠ s) (t : ℝ) :
    giniChi r s t = (t ^ r - t ^ s) / (r - s) := by
  rw [giniChi_def, ite_eq_left_iff]
  intro h
  exact absurd hrs h

/-- Pointwise evaluation of `Convex.giniChi` on the diagonal `r = s`. -/
@[simp, grind =]
theorem giniChi_apply_self (r t : ℝ) : giniChi r r t = t ^ r * Real.log t := by
  rw [giniChi_def, ite_eq_right_iff]
  intro h
  exact absurd rfl h

/-- Vanishing of `Convex.giniChi` at `t = 1`. -/
@[simp]
theorem giniChi_one (r s : ℝ) : giniChi r s 1 = 0 := by
  by_cases hrs : r = s
  · subst hrs; simp
  · simp [hrs]

/-- Symmetry of `Convex.giniChi` in its order parameters `(r, s)`. -/
theorem giniChi_comm (r s t : ℝ) : giniChi r s t = giniChi s r t := by
  by_cases hrs : r = s
  · subst hrs; rfl
  · rw [giniChi_apply_of_ne hrs, giniChi_apply_of_ne (Ne.symm hrs)]
    have h1 : r - s ≠ 0 := sub_ne_zero.mpr hrs
    have h2 : s - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hrs)
    field_simp; ring

end GiniChi

/-! ### 4. Deviation-kernel characterization, base Minkowski bounds, and sharpness -/

section BaseAndSharpness

private lemma sum_giniChi_div_eq {ι : Type*} [Fintype ι] {r s : ℝ} (hrs : r ≠ s)
    {w x : ι → ℝ} (hx : ∀ i, 0 < x i) {c : ℝ} (hc : 0 < c) :
    ∑ i, w i * giniChi r s (x i / c) =
      ((∑ i, w i * (x i) ^ r) / c ^ r - (∑ i, w i * (x i) ^ s) / c ^ s) / (r - s) := by
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      w i * giniChi r s (x i / c) =
        (w i * (x i) ^ r * (c ^ r)⁻¹ - w i * (x i) ^ s * (c ^ s)⁻¹) * (r - s)⁻¹ := by
    intro i _
    rw [giniChi_apply_of_ne hrs, Real.div_rpow (hx i).le hc.le,
      Real.div_rpow (hx i).le hc.le]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul]
  simp only [div_eq_mul_inv]

/-- The weighted Gini deviation sum vanishes at `c = Convex.weightedGiniMean r s w x`. -/
theorem sum_giniChi_div_weightedGiniMean {ι : Type*} [Fintype ι] [Nonempty ι]
    (r s : ℝ) {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) :
    ∑ i, w i * giniChi r s (x i / weightedGiniMean r s w x) = 0 := by
  set m : ℝ := weightedGiniMean r s w x
  have hm : 0 < m := weightedGiniMean_pos hw hx
  by_cases hrs : r = s
  · subst hrs
    have hS : 0 < ∑ i, w i * (x i) ^ r := sum_weighted_rpow_pos r hw hx
    have hlogm : Real.log m =
        (∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r) := by
      dsimp [m]; rw [weightedGiniMean_apply_self, Real.log_exp]
    have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        w i * giniChi r r (x i / m) =
          (m ^ r)⁻¹ * (w i * (x i) ^ r * Real.log (x i) - Real.log m * (w i * (x i) ^ r)) := by
      intro i _
      rw [giniChi_apply_self, Real.div_rpow (hx i).le hm.le, Real.log_div (hx i).ne' hm.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hlogm, div_mul_cancel₀ _ hS.ne', sub_self, mul_zero]
  · have hA_pos : 0 < ∑ i, w i * (x i) ^ r := sum_weighted_rpow_pos r hw hx
    have hB_pos : 0 < ∑ i, w i * (x i) ^ s := sum_weighted_rpow_pos s hw hx
    have hpow : m ^ (r - s) = (∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s) := by
      dsimp [m]; rw [weightedGiniMean_apply_of_ne hrs, ← Real.rpow_mul (div_pos hA_pos hB_pos).le,
        one_div_mul_cancel (sub_ne_zero.mpr hrs), Real.rpow_one]
    have hmr : m ^ r ≠ 0 := (Real.rpow_pos_of_pos hm r).ne'
    have hms : m ^ s ≠ 0 := (Real.rpow_pos_of_pos hm s).ne'
    have heq : (∑ i, w i * (x i) ^ r) / m ^ r = (∑ i, w i * (x i) ^ s) / m ^ s := by
      have hdiv : m ^ r / m ^ s = (∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s) := by
        rw [← Real.rpow_sub hm, hpow]
      rw [div_eq_div_iff hmr hms]
      have hcross := (div_eq_div_iff hms hB_pos.ne').mp hdiv
      linarith
    rw [sum_giniChi_div_eq hrs hx hm, heq, sub_self, zero_div]

/-- Upper-bound characterization of `Convex.weightedGiniMean` via the Gini deviation kernel:
if `∑ i, w i * giniChi r s (x i / c) ≤ 0` for `c > 0`, then `weightedGiniMean r s w x ≤ c`. -/
theorem weightedGiniMean_le_of_sum_giniChi_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    (r s : ℝ) {w x : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i)
    {c : ℝ} (hc : 0 < c) (hsum : ∑ i, w i * giniChi r s (x i / c) ≤ 0) :
    weightedGiniMean r s w x ≤ c := by
  have hcr : 0 < c ^ r := Real.rpow_pos_of_pos hc r
  have hcs : 0 < c ^ s := Real.rpow_pos_of_pos hc s
  have hA_pos : 0 < ∑ i, w i * (x i) ^ r := sum_weighted_rpow_pos r hw hx
  rcases lt_trichotomy r s with hlt | rfl | hgt
  · have hrs : r ≠ s := hlt.ne
    rw [sum_giniChi_div_eq hrs hx hc] at hsum
    have hnum_nonneg : 0 ≤ (∑ i, w i * (x i) ^ r) / c ^ r - (∑ i, w i * (x i) ^ s) / c ^ s := by
      by_contra! hneg
      linarith [div_pos_of_neg_of_neg hneg (sub_neg.mpr hlt)]
    have hB_pos : 0 < ∑ i, w i * (x i) ^ s := sum_weighted_rpow_pos s hw hx
    have hratio : c ^ (r - s) ≤ (∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s) := by
      rw [Real.rpow_sub hc, div_le_div_iff₀ hcs hB_pos]
      have hle : (∑ i, w i * (x i) ^ s) / c ^ s ≤ (∑ i, w i * (x i) ^ r) / c ^ r :=
        sub_nonneg.mp hnum_nonneg
      have hcross := (div_le_div_iff₀ hcs hcr).mp hle
      linarith
    have hq_pos : 0 < -(1 / (r - s)) :=
      neg_pos.mpr (div_neg_of_pos_of_neg zero_lt_one (sub_neg.mpr hlt))
    have hrpow : (c ^ (r - s)) ^ (-(1 / (r - s))) ≤
        ((∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s)) ^ (-(1 / (r - s))) :=
      Real.rpow_le_rpow (Real.rpow_pos_of_pos hc _).le hratio hq_pos.le
    rw [weightedGiniMean_apply_of_ne hrs]
    have hc_inv : c⁻¹ = (c ^ (r - s)) ^ (-(1 / (r - s))) := by
      rw [← Real.rpow_mul hc.le, mul_neg, mul_one_div_cancel (sub_ne_zero.mpr hrs),
        Real.rpow_neg_one]
    have hinv := inv_anti₀ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hc _) _) hrpow
    rw [← Real.rpow_neg (div_pos hA_pos hB_pos).le, neg_neg] at hinv
    rwa [← hc_inv, inv_inv] at hinv
  · have hterm : ∀ i ∈ (Finset.univ : Finset ι),
        w i * giniChi r r (x i / c) =
          (c ^ r)⁻¹ * (w i * (x i) ^ r * Real.log (x i) - Real.log c * (w i * (x i) ^ r)) := by
      intro i _
      rw [giniChi_apply_self, Real.div_rpow (hx i).le hc.le, Real.log_div (hx i).ne' hc.ne']
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
      ← Finset.mul_sum] at hsum
    have hsub : (∑ i, w i * (x i) ^ r * Real.log (x i)) -
        Real.log c * ∑ i, w i * (x i) ^ r ≤ 0 :=
      nonpos_of_mul_nonpos_right hsum (inv_pos.mpr hcr)
    have hdiv : (∑ i, w i * (x i) ^ r * Real.log (x i)) / (∑ i, w i * (x i) ^ r) ≤
        Real.log c :=
      (div_le_iff₀ hA_pos).mpr (by linarith)
    rw [weightedGiniMean_apply_self]
    exact (Real.exp_le_exp.mpr hdiv).trans_eq (Real.exp_log hc)
  · have hrs : r ≠ s := hgt.ne'
    rw [sum_giniChi_div_eq hrs hx hc] at hsum
    have hnum_nonpos : (∑ i, w i * (x i) ^ r) / c ^ r - (∑ i, w i * (x i) ^ s) / c ^ s ≤ 0 := by
      by_contra! hpos
      linarith [div_pos hpos (sub_pos.mpr hgt)]
    have hB_pos : 0 < ∑ i, w i * (x i) ^ s := sum_weighted_rpow_pos s hw hx
    have hratio : (∑ i, w i * (x i) ^ r) / (∑ i, w i * (x i) ^ s) ≤ c ^ (r - s) := by
      rw [Real.rpow_sub hc, div_le_div_iff₀ hB_pos hcs]
      have hle : (∑ i, w i * (x i) ^ r) / c ^ r ≤ (∑ i, w i * (x i) ^ s) / c ^ s :=
        sub_nonpos.mp hnum_nonpos
      have hcross := (div_le_div_iff₀ hcr hcs).mp hle
      linarith
    rw [weightedGiniMean_apply_of_ne hrs]
    have hq_pos : 0 < 1 / (r - s) := div_pos zero_lt_one (sub_pos.mpr hgt)
    have hrpow := Real.rpow_le_rpow (div_pos hA_pos hB_pos).le hratio hq_pos.le
    rwa [← Real.rpow_mul hc.le, mul_one_div_cancel (sub_ne_zero.mpr hrs), Real.rpow_one] at hrpow

/-- General Minkowski subadditivity criterion for `Convex.weightedGiniMean`: if the deviation
kernel `Convex.giniChi r s` is convex on `(0, ∞)`, then `Convex.weightedGiniMean r s w` is
subadditive on strictly positive vectors with strictly positive weights. -/
theorem weightedGiniMean_le_add_of_giniChi_convex {ι : Type*} [Fintype ι] [Nonempty ι]
    (r s : ℝ) (hconv : ConvexOn ℝ (Set.Ioi 0) (giniChi r s))
    {w x y : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    weightedGiniMean r s w (fun i ↦ x i + y i) ≤
      weightedGiniMean r s w x + weightedGiniMean r s w y := by
  set A : ℝ := weightedGiniMean r s w x
  set B : ℝ := weightedGiniMean r s w y
  have hA : 0 < A := weightedGiniMean_pos hw hx
  have hB : 0 < B := weightedGiniMean_pos hw hy
  have hAB : 0 < A + B := add_pos hA hB
  set a : ℝ := A / (A + B)
  set b : ℝ := B / (A + B)
  have ha : 0 ≤ a := div_nonneg hA.le hAB.le
  have hb : 0 ≤ b := div_nonneg hB.le hAB.le
  have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, div_self hAB.ne']
  have hchi_x : ∑ i, w i * giniChi r s (x i / A) = 0 :=
    sum_giniChi_div_weightedGiniMean r s hw hx
  have hchi_y : ∑ i, w i * giniChi r s (y i / B) = 0 :=
    sum_giniChi_div_weightedGiniMean r s hw hy
  have hsum : ∑ i, w i * giniChi r s ((x i + y i) / (A + B)) ≤ 0 := by
    calc ∑ i, w i * giniChi r s ((x i + y i) / (A + B))
        ≤ ∑ i, (a * (w i * giniChi r s (x i / A)) +
            b * (w i * giniChi r s (y i / B))) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hcomb : (x i + y i) / (A + B) = a * (x i / A) + b * (y i / B) := by
            dsimp [a, b]; field_simp
          have hle := hconv.2 (div_pos (hx i) hA) (div_pos (hy i) hB) ha hb hab
          simp only [smul_eq_mul] at hle
          rw [hcomb]
          have hmul := mul_le_mul_of_nonneg_left hle (hw i).le
          linarith
      _ = a * (∑ i, w i * giniChi r s (x i / A)) +
            b * (∑ i, w i * giniChi r s (y i / B)) := by
          rw [Finset.sum_add_distrib]
          congr 1 <;> rw [← Finset.mul_sum]
      _ = 0 := by rw [hchi_x, hchi_y, mul_zero, mul_zero, add_zero]
  exact weightedGiniMean_le_of_sum_giniChi_nonpos r s hw
    (fun i ↦ add_pos (hx i) (hy i)) hAB hsum

/-- General Minkowski subadditivity criterion for `Convex.giniMean`: if the deviation kernel
`Convex.giniChi r s` is convex on `(0, ∞)`, then `Convex.giniMean r s` is subadditive on strictly
positive vectors. -/
theorem giniMean_le_add_of_giniChi_convex {ι : Type*} [Fintype ι] [Nonempty ι]
    (r s : ℝ) (hconv : ConvexOn ℝ (Set.Ioi 0) (giniChi r s))
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    giniMean r s (fun i ↦ x i + y i) ≤ giniMean r s x + giniMean r s y :=
  weightedGiniMean_le_add_of_giniChi_convex r s hconv (fun _ ↦ zero_lt_one) hx hy

/-- Exact additivity of `Convex.weightedGiniMean 1 0` (the weighted arithmetic mean). -/
theorem weightedGiniMean_one_zero_add {ι : Type*} [Fintype ι] (w x y : ι → ℝ) :
    weightedGiniMean 1 0 w (fun i ↦ x i + y i) =
      weightedGiniMean 1 0 w x + weightedGiniMean 1 0 w y := by
  simp only [weightedGiniMean_apply_of_ne one_ne_zero, Real.rpow_one, Real.rpow_zero, mul_one,
    sub_zero, div_one]
  have hadd : ∑ i, w i * (x i + y i) = (∑ i, w i * x i) + ∑ i, w i * y i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ mul_add (w i) (x i) (y i)
  rw [hadd, add_div]

/-- Exact additivity of `Convex.giniMean 1 0` (the unweighted arithmetic mean). -/
theorem giniMean_one_zero_add {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    giniMean 1 0 (fun i ↦ x i + y i) = giniMean 1 0 x + giniMean 1 0 y :=
  weightedGiniMean_one_zero_add (fun _ ↦ 1) x y

/-- Minkowski subadditivity of `Convex.giniMean 1 0` on strictly positive vectors over a nonempty
finite index type. -/
theorem giniMean_one_zero_le_add {ι : Type*} [Fintype ι] [Nonempty ι] {x y : ι → ℝ}
    (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    giniMean 1 0 (fun i ↦ x i + y i) ≤ giniMean 1 0 x + giniMean 1 0 y := by
  refine giniMean_le_add_of_giniChi_convex 1 0 ?_ hx hy
  refine ⟨convex_Ioi 0, fun u _ v _ a b _ _ hab ↦ ?_⟩
  simp only [giniChi_apply_of_ne one_ne_zero, Real.rpow_one, Real.rpow_zero, sub_zero, div_one,
    smul_eq_mul]
  linarith

private lemma convexOn_giniChi_two_zero : ConvexOn ℝ (Set.Ioi 0) (giniChi 2 0) := by
  refine ⟨convex_Ioi 0, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have h20 : (2 : ℝ) ≠ 0 := by norm_num
  simp only [giniChi_apply_of_ne h20, Real.rpow_two, Real.rpow_zero, sub_zero, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  have hdiff : a * ((u ^ 2 - 1) / 2) + b * ((v ^ 2 - 1) / 2) -
      (((a * u + b * v) ^ 2 - 1) / 2) = a * b * (u - v) ^ 2 / 2 := by
    rw [hb']; ring
  linarith [div_nonneg (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v)))
    (by norm_num : (0 : ℝ) ≤ 2)]

/-- Minkowski subadditivity of `Convex.weightedGiniMean 2 0` on strictly positive vectors with
strictly positive weights over a nonempty finite index type. -/
theorem weightedGiniMean_two_zero_le_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {w x y : ι → ℝ} (hw : ∀ i, 0 < w i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    weightedGiniMean 2 0 w (fun i ↦ x i + y i) ≤
      weightedGiniMean 2 0 w x + weightedGiniMean 2 0 w y :=
  weightedGiniMean_le_add_of_giniChi_convex 2 0 convexOn_giniChi_two_zero hw hx hy

/-- Minkowski subadditivity of `Convex.giniMean 2 0` on strictly positive vectors over a nonempty
finite index type. -/
theorem giniMean_two_zero_le_add {ι : Type*} [Fintype ι] [Nonempty ι]
    {x y : ι → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    giniMean 2 0 (fun i ↦ x i + y i) ≤ giniMean 2 0 x + giniMean 2 0 y :=
  weightedGiniMean_two_zero_le_add (fun _ ↦ zero_lt_one) hx hy

/-- Minkowski subadditivity of `Convex.giniMean 2 0` on strictly positive pairs in `Fin 2 → ℝ`. -/
theorem giniMean_two_zero_le_add_fin2 {x₀ x₁ y₀ y₁ : ℝ}
    (hx₀ : 0 < x₀) (hx₁ : 0 < x₁) (hy₀ : 0 < y₀) (hy₁ : 0 < y₁) :
    giniMean 2 0 ![x₀ + y₀, x₁ + y₁] ≤ giniMean 2 0 ![x₀, x₁] + giniMean 2 0 ![y₀, y₁] := by
  have hx : ∀ i : Fin 2, 0 < (![x₀, x₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hy : ∀ i : Fin 2, 0 < (![y₀, y₁] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> assumption
  have hsum_eq : (fun i : Fin 2 ↦ ![x₀, x₁] i + ![y₀, y₁] i) = ![x₀ + y₀, x₁ + y₁] := by
    ext i; fin_cases i <;> rfl
  simpa only [hsum_eq] using giniMean_two_zero_le_add hx hy

/-- Sharpness counterexample showing that the cross-parameter Gini-mean Minkowski inequality
`giniMean 1 0 ![x 0 + x 1, y 0 + y 1] ≤ giniMean (-1) 0 ![x 0, y 0] + giniMean 1 0 ![x 1, y 1]`
fails on positive pairs `(x, y)` in `Fin 2 → ℝ`. -/
theorem not_global_giniMean_minkowski_of_neg_param :
    ¬ (∀ x y : Fin 2 → ℝ, (∀ j, 0 < x j) → (∀ j, 0 < y j) →
      giniMean 1 0 ![x 0 + x 1, y 0 + y 1] ≤
        giniMean (-1) 0 ![x 0, y 0] + giniMean 1 0 ![x 1, y 1]) := by
  intro hall
  let x : Fin 2 → ℝ := ![1, 1]
  let y : Fin 2 → ℝ := ![1 / 4, 1]
  have hx : ∀ j, 0 < x j := fun j ↦ by fin_cases j <;> norm_num [x]
  have hy : ∀ j, 0 < y j := fun j ↦ by fin_cases j <;> norm_num [y]
  have hineq := hall x y hx hy
  have hLHS : giniMean 1 0 ![x 0 + x 1, y 0 + y 1] = 13 / 8 := by
    rw [giniMean_apply_of_ne one_ne_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, y, Matrix.cons_val_zero, Matrix.cons_val_one, Real.rpow_one, Real.rpow_zero]
    norm_num
  have hRHS1 : giniMean (-1) 0 ![x 0, y 0] = 2 / 5 := by
    rw [giniMean_apply_of_ne (by norm_num : (-1 : ℝ) ≠ 0), Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, y, Matrix.cons_val_zero, Real.rpow_neg_one, Real.rpow_zero]
    norm_num [Real.rpow_neg_one]
  have hRHS2 : giniMean 1 0 ![x 1, y 1] = 1 := by
    rw [giniMean_apply_of_ne one_ne_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, y, Matrix.cons_val_one, Real.rpow_one, Real.rpow_zero]
    norm_num
  rw [hLHS, hRHS1, hRHS2] at hineq
  norm_num at hineq

/-- Sharpness counterexample showing that the Gini-mean Hölder-type inequality
`giniMean 1 0 (fun i ↦ ∏ j, x i j) ≤ giniMean 2 0 (fun i ↦ x i 0) * giniMean 0 0 (fun i ↦ x i 1)`
fails on positive `2 × 2` matrices. -/
theorem not_global_giniMean_holder_of_zero_max :
    ¬ (∀ x : Matrix (Fin 2) (Fin 2) ℝ, (∀ i j, 0 < x i j) →
      giniMean 1 0 (fun i ↦ ∏ j, x i j) ≤
        giniMean 2 0 (fun i ↦ x i 0) * giniMean 0 0 (fun i ↦ x i 1)) := by
  intro hall
  let x : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 / 16 else 1
  have hx : ∀ i j, 0 < x i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [x]
  have hineq := hall x hx
  have hLHS : giniMean 1 0 (fun i ↦ ∏ j, x i j) = 17 / 32 := by
    rw [giniMean_apply_of_ne one_ne_zero, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, Fin.prod_univ_two, Matrix.of_apply, Real.rpow_one, Real.rpow_zero]
    norm_num
  have hRHS1 : giniMean 2 0 (fun i ↦ x i 0) = 1 := by
    have hcol : (fun i ↦ x i 0) = fun _ ↦ 1 := by ext i; fin_cases i <;> norm_num [x]
    rw [hcol]
    exact giniMean_const zero_lt_one
  have hRHS2 : giniMean 0 0 (fun i ↦ x i 1) = 1 / 4 := by
    rw [giniMean_apply_self, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [x, Matrix.of_apply, Real.rpow_zero, one_mul]
    norm_num
    have hlog16 : Real.log (1 / 16 : ℝ) = 2 * Real.log (1 / 4 : ℝ) := by
      have hsq : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [hsq, Real.log_pow]; norm_num
    rw [hlog16, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log (by norm_num)]
  rw [hLHS, hRHS1, hRHS2] at hineq
  norm_num at hineq

end BaseAndSharpness

end Convex
