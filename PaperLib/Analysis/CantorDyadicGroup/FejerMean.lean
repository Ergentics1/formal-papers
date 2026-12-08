module

public import PaperLib.Analysis.CantorDyadicGroup.FejerKernel

import Mathlib.Data.Nat.Bitwise
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Walsh–Fejér Means, Dyadic Kernel Formulae, and Localized `L¹` Estimates

Extends `PaperLib.Analysis.CantorDyadicGroup.FejerKernel` with the binary-splitting recurrence
and explicit piecewise-constant formula of Gát for `fejerKernel (2 ^ n)`, the Rademacher-product
expansion and pointwise domination for `fejerKernel (2 ^ n - 1)`, Goginava–Tephnadze's localized
`L¹(haar)` estimate on dyadic subgroups, and Walsh–Fourier partial sums `walshPartialSum` and
Walsh–Fejér means `walshFejerMean` with their convolution representations and `L^∞` bound.

## Main declarations

* `CantorDyadicGroup.dirichletKernel_two_pow_nonneg`: nonnegativity of `dirichletKernel (2 ^ n)`.
* `CantorDyadicGroup.natCast_mul_fejerKernel`, `CantorDyadicGroup.fejerKernel_add_two_pow`,
  `CantorDyadicGroup.fejerKernel_two_pow_succ_step`: binary-splitting decomposition and dyadic
  recurrence for `fejerKernel`.
* `CantorDyadicGroup.fejerKernel_two_pow_of_mem_dyadicSubgroup`,
  `CantorDyadicGroup.fejerKernel_two_pow_of_mem_dyadicCoset_single`,
  `CantorDyadicGroup.fejerKernel_two_pow`, `CantorDyadicGroup.fejerKernel_two_pow_le`: Gát's
  explicit piecewise-constant formula for `fejerKernel (2 ^ n)` and pointwise upper bound.
* `CantorDyadicGroup.fejerKernel_two_pow_sub_one`,
  `CantorDyadicGroup.abs_mul_fejerKernel_two_pow_sub_one_le`: Rademacher-product expansion and
  domination for `fejerKernel (2 ^ n - 1)`.
* `CantorDyadicGroup.integral_dyadicSubgroup_abs_fejerKernel_le_of_lt`,
  `CantorDyadicGroup.integral_dyadicSubgroup_abs_fejerKernel_le`: Goginava–Tephnadze's localized
  `L¹(haar)` estimates on `dyadicSubgroup M`.
* `CantorDyadicGroup.walshPartialSum`, `CantorDyadicGroup.walshFejerMean`,
  `CantorDyadicGroup.walshPartialSum_eq_integral`, `CantorDyadicGroup.walshFejerMean_eq_integral`,
  `CantorDyadicGroup.abs_walshFejerMean_le_of_bdd`: Walsh–Fourier partial sums and Cesàro means.

## References

* F. Schipp, W. R. Wade, P. Simon, and J. Pál, *Walsh Series: An Introduction to Dyadic Harmonic
  Analysis*, Adam Hilger, 1990, Sections 1.4–1.5.
* B. I. Golubov, A. V. Efimov, and V. A. Skvortsov, *Walsh Series and Transforms*, Kluwer, 1991.
* G. Gát, *Investigation of certain operators with respect to the Vilenkin system*, Acta Math.
  Hungar. 61 (1993), 131–149.
* U. Goginava, *Maximal operators of Fejér means of double Walsh–Fourier series*, Acta Sci. Math.
  (Szeged) 74 (2008), 615–624.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

private theorem zmod2_eq_zero_or_one : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => .inl rfl
  | ⟨1, _⟩ => .inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private theorem walsh_two_pow_add_of_lt {m k : ℕ} (hk : k < 2 ^ m) (x : CantorDyadicGroup) :
    walsh (2 ^ m + k) x = walsh (2 ^ m) x * walsh k x := by
  have hlt : 2 ^ m + k < 2 ^ (m + 1) := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hlt x,
    walsh_eq_neg_one_pow_sum_of_lt_two_pow hk x, Finset.sum_range_succ, walsh_two_pow]
  have hlow : ∑ i ∈ Finset.range m, (((2 ^ m + k) / 2 ^ i) % 2) * (x i).val =
      ∑ i ∈ Finset.range m, ((k / 2 ^ i) % 2) * (x i).val := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    have hpow : 2 ^ m = (2 * 2 ^ (m - 1 - i)) * 2 ^ i := by
      rw [mul_assoc, ← pow_add, ← pow_succ']; congr 1; omega
    rw [add_comm (2 ^ m) k, hpow, Nat.add_mul_div_right _ _ (by positivity)]; congr 1; omega
  have htop : ((2 ^ m + k) / 2 ^ m) % 2 = 1 := by
    rw [show (2 ^ m + k) / 2 ^ m = 1 by
      rw [show 2 ^ m + k = k + 1 * 2 ^ m by ring, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt hk, zero_add]]
  rw [hlow, htop, one_mul, pow_add, mul_comm]

private theorem dirichletKernel_add_two_pow_of_le {m j : ℕ} (hj : j ≤ 2 ^ m)
    (x : CantorDyadicGroup) :
    dirichletKernel (2 ^ m + j) x =
      dirichletKernel (2 ^ m) x + walsh (2 ^ m) x * dirichletKernel j x := by
  simp only [dirichletKernel_def, Finset.sum_range_add, Finset.mul_sum]
  exact congrArg (∑ k ∈ Finset.range (2 ^ m), walsh k x + ·)
    (Finset.sum_congr rfl fun k hk ↦
      walsh_two_pow_add_of_lt ((Finset.mem_range.mp hk).trans_le hj) x)

/-! ### 1. Additional Dyadic Kernel Decompositions (`\label{thm:cdg-fm-fejer-decomp}`,
`\label{thm:cdg-fm-fejer-two-pow}`, `\label{prop:cdg-fm-fejer-two-pow-sub-one}`) -/

/-- The dyadic Walsh–Dirichlet kernel `dirichletKernel (2 ^ n)` is everywhere nonnegative. -/
theorem dirichletKernel_two_pow_nonneg (n : ℕ) (x : CantorDyadicGroup) :
    0 ≤ dirichletKernel (2 ^ n) x := by
  rw [dirichletKernel_two_pow]; split_ifs <;> positivity

/-- For `n ≥ 1`, `(n : ℝ) * fejerKernel n x` equals the sum of the first `n`
Paley–Walsh Dirichlet kernels `dirichletKernel (k + 1) x`. -/
theorem natCast_mul_fejerKernel {n : ℕ} (hn : 1 ≤ n) (x : CantorDyadicGroup) :
    (n : ℝ) * fejerKernel n x = ∑ k ∈ Finset.range n, dirichletKernel (k + 1) x := by
  rw [fejerKernel_eq_sum_range, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    one_mul]

private theorem sum_dirichlet_shift_two_pow {m r : ℕ} (hr : r ≤ 2 ^ m) (x : CantorDyadicGroup) :
    ∑ j ∈ Finset.range r, dirichletKernel (2 ^ m + j + 1) x =
      (r : ℝ) * dirichletKernel (2 ^ m) x +
        walsh (2 ^ m) x * ∑ j ∈ Finset.range r, dirichletKernel (j + 1) x := by
  have hterm : ∀ j ∈ Finset.range r, dirichletKernel (2 ^ m + j + 1) x =
      dirichletKernel (2 ^ m) x + walsh (2 ^ m) x * dirichletKernel (j + 1) x :=
    fun j hj ↦ by
      rw [add_assoc]
      exact dirichletKernel_add_two_pow_of_le
        ((Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hr) x
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum]

/-- Binary splitting identity for `fejerKernel (2 ^ m + r)` with `1 ≤ r < 2 ^ m`. -/
theorem fejerKernel_add_two_pow {m r : ℕ} (hr1 : 1 ≤ r) (hr2 : r < 2 ^ m)
    (x : CantorDyadicGroup) :
    ((2 ^ m + r : ℕ) : ℝ) * fejerKernel (2 ^ m + r) x =
      (2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
        (r : ℝ) * dirichletKernel (2 ^ m) x +
        walsh (2 ^ m) x * ((r : ℝ) * fejerKernel r x) := by
  rw [natCast_mul_fejerKernel (by omega), Finset.sum_range_add,
    sum_dirichlet_shift_two_pow hr2.le, ← natCast_mul_fejerKernel hr1, add_assoc]
  congr 2; simpa using (natCast_mul_fejerKernel Nat.one_le_two_pow x).symm

/-- Dyadic-power recurrence relating `fejerKernel (2 ^ (n + 1))` to `fejerKernel (2 ^ n)` and
`dirichletKernel (2 ^ n)`. -/
theorem fejerKernel_two_pow_succ_step (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel (2 ^ (n + 1)) x =
      ((1 + walsh (2 ^ n) x) / 2) * fejerKernel (2 ^ n) x +
        2⁻¹ * dirichletKernel (2 ^ n) x := by
  have hsum : ((2 ^ (n + 1) : ℕ) : ℝ) * fejerKernel (2 ^ (n + 1)) x =
      (1 + walsh (2 ^ n) x) * ((2 : ℝ) ^ n * fejerKernel (2 ^ n) x) +
        (2 : ℝ) ^ n * dirichletKernel (2 ^ n) x := by
    rw [natCast_mul_fejerKernel Nat.one_le_two_pow,
      show 2 ^ (n + 1) = 2 ^ n + 2 ^ n by ring, Finset.sum_range_add,
      sum_dirichlet_shift_two_pow le_rfl]
    have hk : ∑ k ∈ Finset.range (2 ^ n), dirichletKernel (k + 1) x =
        (2 : ℝ) ^ n * fejerKernel (2 ^ n) x := by
      simpa using (natCast_mul_fejerKernel Nat.one_le_two_pow x).symm
    rw [hk]; push_cast; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  rw [show ((2 ^ (n + 1) : ℕ) : ℝ) = 2 * (2 : ℝ) ^ n by push_cast; ring] at hsum
  calc fejerKernel (2 ^ (n + 1)) x
      = (2 * (2 : ℝ) ^ n * fejerKernel (2 ^ (n + 1)) x) / (2 * (2 : ℝ) ^ n) := by
          field_simp [hpos.ne']
    _ = ((1 + walsh (2 ^ n) x) / 2) * fejerKernel (2 ^ n) x +
          2⁻¹ * dirichletKernel (2 ^ n) x := by rw [hsum]; field_simp [hpos.ne']

/-- On `dyadicSubgroup n`, `fejerKernel (2 ^ n)` equals `((2 : ℝ) ^ n + 1) / 2`. -/
theorem fejerKernel_two_pow_of_mem_dyadicSubgroup {n : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ dyadicSubgroup n) : fejerKernel (2 ^ n) x = ((2 : ℝ) ^ n + 1) / 2 := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hxm : x m = 0 := mem_dyadicSubgroup_iff.mp hx m (Nat.lt_succ_self m)
    have hxsub : x ∈ dyadicSubgroup m := dyadicSubgroup_antitone (Nat.le_succ m) hx
    rw [fejerKernel_two_pow_succ_step, ih hxsub, walsh_two_pow, hxm,
      dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun h ↦ absurd hxsub h)]
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    rw [hv0, pow_zero, pow_succ']; ring

/-- For `t < n`, on the dyadic coset of the `t`-th unit vector, `fejerKernel (2 ^ n)` equals
`(2 : ℝ) ^ t / 2`. -/
theorem fejerKernel_two_pow_of_mem_dyadicCoset_single {n t : ℕ} (ht : t < n)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicCoset n (ofSeq fun i ↦ if i = t then 1 else 0)) :
    fejerKernel (2 ^ n) x = (2 : ℝ) ^ t / 2 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rw [fejerKernel_two_pow_succ_step, walsh_two_pow, dirichletKernel_two_pow]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ ht) with rfl | htm
    · have hxm : x t = 1 := by simpa using mem_dyadicCoset_iff.mp hx t (Nat.lt_succ_self t)
      have hxsub : x ∈ dyadicSubgroup t := mem_dyadicSubgroup_iff.mpr fun i hi ↦ by
        have := mem_dyadicCoset_iff.mp hx i (Nat.lt_succ_of_lt hi); simpa [hi.ne] using this
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hxm, hv1, pow_one, ite_eq_left_iff.mpr (fun h ↦ absurd hxsub h)]; ring
    · have hxm : x m = 0 := by
        have := mem_dyadicCoset_iff.mp hx m (Nat.lt_succ_self m); simpa [htm.ne'] using this
      have hxsub : x ∉ dyadicSubgroup m := fun h ↦ by
        have h1 := mem_dyadicCoset_iff.mp hx t (Nat.lt_succ_of_lt htm)
        have h0 := mem_dyadicSubgroup_iff.mp h t htm; simp [h0] at h1
      have hxt : x ∈ dyadicCoset m (ofSeq fun i ↦ if i = t then 1 else 0) :=
        mem_dyadicCoset_iff.mpr fun i hi ↦ mem_dyadicCoset_iff.mp hx i (Nat.lt_succ_of_lt hi)
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      rw [hxm, hv0, pow_zero, ih htm hxt, ite_eq_right_iff.mpr (fun h ↦ absurd h hxsub)]; ring

private theorem fejerKernel_two_pow_of_not_mem {n : ℕ} {x : CantorDyadicGroup}
    (h1 : x ∉ dyadicSubgroup n)
    (h2 : ¬ ∃ t < n, x ∈ dyadicCoset n (ofSeq fun i ↦ if i = t then 1 else 0)) :
    fejerKernel (2 ^ n) x = 0 := by
  induction n with
  | zero => simp at h1
  | succ m ih =>
    have hxsub : x ∉ dyadicSubgroup m := fun h ↦ by
      rcases zmod2_eq_zero_or_one (x m) with hxm | hxm
      · exact h1 (mem_dyadicSubgroup_iff.mpr fun i hi ↦
          (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun e ↦ e ▸ hxm)
            (mem_dyadicSubgroup_iff.mp h i))
      · refine h2 ⟨m, Nat.lt_succ_self m, mem_dyadicCoset_iff.mpr fun i hi ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
        · simp [hxm]
        · simp [mem_dyadicSubgroup_iff.mp h i him, him.ne]
    rw [fejerKernel_two_pow_succ_step, walsh_two_pow, dirichletKernel_two_pow,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hxsub)]
    rcases zmod2_eq_zero_or_one (x m) with hxm | hxm
    · have hex : ¬ ∃ t < m, x ∈ dyadicCoset m (ofSeq fun i ↦ if i = t then 1 else 0) := by
        rintro ⟨t, ht, hxt⟩
        refine h2 ⟨t, Nat.lt_succ_of_lt ht, mem_dyadicCoset_iff.mpr fun i hi ↦ ?_⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | him
        · simp [hxm, ht.ne']
        · exact mem_dyadicCoset_iff.mp hxt i him
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      rw [hxm, hv0, pow_zero, ih hxsub hex]; ring
    · have hv1 : (1 : ZMod 2).val = 1 := rfl
      rw [hxm, hv1, pow_one]; ring

/-- Gát's explicit closed form of `fejerKernel (2 ^ n) x`: it equals `(2 ^ n + 1) / 2` on
`dyadicSubgroup n`, `2 ^ t / 2` on the coset of the `t`-th unit vector (`t < n`), and `0`
elsewhere. -/
theorem fejerKernel_two_pow (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel (2 ^ n) x =
      if x ∈ dyadicSubgroup n then ((2 : ℝ) ^ n + 1) / 2
      else if h : ∃ t < n, x ∈ dyadicCoset n (ofSeq fun i ↦ if i = t then 1 else 0) then
        (2 : ℝ) ^ (Classical.choose h) / 2
      else 0 := by
  split_ifs with hsub hex
  · exact fejerKernel_two_pow_of_mem_dyadicSubgroup hsub
  · obtain ⟨ht, hxt⟩ := Classical.choose_spec hex
    exact fejerKernel_two_pow_of_mem_dyadicCoset_single ht hxt
  · exact fejerKernel_two_pow_of_not_mem hsub hex

/-- Pointwise upper bound `fejerKernel (2 ^ n) x ≤ ((2 : ℝ) ^ n + 1) / 2`. -/
theorem fejerKernel_two_pow_le (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel (2 ^ n) x ≤ ((2 : ℝ) ^ n + 1) / 2 := by
  rw [fejerKernel_two_pow]; split_ifs with hsub hex
  · exact le_rfl
  · obtain ⟨ht, _⟩ := Classical.choose_spec hex
    have : (2 : ℝ) ^ (Classical.choose hex) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) ht.le
    linarith
  · positivity

/-- Exact Rademacher-product expansion of `((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1)`
for `n ≥ 1`. -/
theorem fejerKernel_two_pow_sub_one {n : ℕ} (hn : 1 ≤ n) (x : CantorDyadicGroup) :
    ((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1) x =
      ∑ k ∈ Finset.range n,
        (∏ j ∈ Finset.Ico (k + 1) n, walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : 2 ^ (m + 1) ≥ 1 := Nat.one_le_two_pow
    have hdecomp : 2 ^ (m + 1 + 1) - 1 = 2 ^ (m + 1) + (2 ^ (m + 1) - 1) := by
      have : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) + 2 ^ (m + 1) := by ring
      omega
    rw [hdecomp, fejerKernel_add_two_pow (by omega) (by omega) x, ih (by omega),
      Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ, Finset.Ico_self, Finset.prod_empty, one_mul]
    have hsum_eq : ∑ k ∈ Finset.range (m + 1),
        walsh (2 ^ (m + 1)) x * ((∏ j ∈ Finset.Ico (k + 1) (m + 1), walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)) =
        ∑ k ∈ Finset.range (m + 1),
          (∏ j ∈ Finset.Ico (k + 1) (m + 1 + 1), walsh (2 ^ j) x) *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x) := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, Finset.prod_Ico_succ_top (Nat.succ_le_of_lt (Finset.mem_range.mp hk)),
        mul_comm (walsh (2 ^ (m + 1)) x)]
    rw [hsum_eq]; ring

private theorem abs_prod_Ico_walsh (a b : ℕ) (x : CantorDyadicGroup) :
    |∏ j ∈ Finset.Ico a b, walsh (2 ^ j) x| = 1 := by
  rw [Finset.abs_prod]; exact Finset.prod_eq_one fun j _ ↦ abs_walsh _ _

private theorem range_eq_union_Ico {a b : ℕ} (hab : a ≤ b) :
    Finset.range b = Finset.range a ∪ Finset.Ico a b := by
  ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega

private theorem disjoint_range_Ico (a b : ℕ) : Disjoint (Finset.range a) (Finset.Ico a b) :=
  Finset.disjoint_left.mpr fun m h1 h2 ↦ by
    simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega

private theorem sum_four_pow_sub_one (n : ℕ) :
    3 * ∑ k ∈ Finset.range n, (4 : ℝ) ^ k = (4 : ℝ) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring

private theorem sum_three_four_sub_two_pow (n : ℕ) :
    2 * ∑ k ∈ Finset.range n, ((3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) =
      ((4 : ℝ) ^ n - 1) - ((2 : ℝ) ^ n - 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ, pow_succ]; ring

private theorem sum_Ico_two_pow_sub_one_le {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (2 : ℝ) ^ (k - 1) ≤ (2 : ℝ) ^ (b - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a ≤ d + a := Nat.le_add_left a d
    rw [show d + 1 + a = (d + a) + 1 by omega, Finset.sum_Ico_succ_top h1, Nat.add_sub_cancel]
    rcases eq_or_ne (d + a) 0 with h0 | hne
    · simp [h0] at h1 ⊢
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have ih' := ih h1; rw [hm, Nat.succ_sub_one] at ih' ⊢
      rw [show (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m by rw [pow_succ']]
      linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]

private theorem sum_Ico_two_pow_sub_prev {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Ico a b, ((2 : ℝ) ^ m - (2 : ℝ) ^ (m - 1)) =
      (2 : ℝ) ^ (b - 1) - (2 : ℝ) ^ (a - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hab
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : a ≤ d + a := Nat.le_add_left a d
    rw [show d + 1 + a = (d + a) + 1 by omega, Finset.sum_Ico_succ_top h1,
      Nat.add_sub_cancel, ih h1]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : d + a ≠ 0) with ⟨m, hm⟩
    rw [hm, Nat.succ_sub_one, pow_succ']; ring

private theorem fejerKernel_two_pow_of_two_ones {n k l : ℕ} (hkl : k < l) (hln : l < n)
    {x : CantorDyadicGroup} (hxk : x k = 1) (hxl : x l = 1) :
    fejerKernel (2 ^ n) x = 0 := by
  refine fejerKernel_two_pow_of_not_mem (fun h ↦ ?_) ?_
  · have := mem_dyadicSubgroup_iff.mp h k (hkl.trans hln); simp [hxk] at this
  · rintro ⟨t, _, hxt⟩
    by_cases htk : t = k
    · subst htk; have := mem_dyadicCoset_iff.mp hxt l hln; simp [hxl, hkl.ne'] at this
    · have := mem_dyadicCoset_iff.mp hxt k (hkl.trans hln); simp [hxk, Ne.symm htk] at this

private theorem dirichletKernel_two_pow_of_one {n k : ℕ} (hkn : k < n)
    {x : CantorDyadicGroup} (hxk : x k = 1) : dirichletKernel (2 ^ n) x = 0 := by
  rw [dirichletKernel_two_pow]
  exact ite_eq_right_iff.mpr fun h ↦ by
    have := mem_dyadicSubgroup_iff.mp h k hkn; simp [hxk] at this

private theorem two_pow_fejer_add_dirichlet_of_le_zero {m k : ℕ} (hmk : m ≤ k)
    {x : CantorDyadicGroup} (hx : ∀ i < k, x i = 0) :
    (2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
      ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x =
    (3 * (4 : ℝ) ^ m - (2 : ℝ) ^ m) / 2 := by
  have hxsub : x ∈ dyadicSubgroup m := mem_dyadicSubgroup_iff.mpr fun i hi ↦ hx i (hi.trans_le hmk)
  rw [fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub, dirichletKernel_two_pow,
    ite_eq_left_iff.mpr (fun h ↦ absurd hxsub h), Nat.cast_sub Nat.one_le_two_pow]
  push_cast
  have h4 : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  linarith

private theorem two_pow_fejer_add_dirichlet_of_single {m k : ℕ} (hkm : k < m)
    {x : CantorDyadicGroup} (hxk : x k = 1)
    (hxcos : x ∈ dyadicCoset m (ofSeq fun i ↦ if i = k then 1 else 0)) :
    (2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
      ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x =
    (2 : ℝ) ^ (m - 1) * (2 : ℝ) ^ k := by
  rw [fejerKernel_two_pow_of_mem_dyadicCoset_single hkm hxcos,
    dirichletKernel_two_pow_of_one hkm hxk, mul_zero, add_zero]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkm
  rw [Nat.add_succ, Nat.succ_sub_one, pow_succ']; ring

private theorem prod_Ico_walsh_eq_one {a b : ℕ} {x : CantorDyadicGroup}
    (hx : ∀ j ∈ Finset.Ico a b, x j = 0) : ∏ j ∈ Finset.Ico a b, walsh (2 ^ j) x = 1 :=
  Finset.prod_eq_one fun j hj ↦ by rw [walsh_two_pow, hx j hj]; rfl

private theorem fejerKernel_two_pow_sub_one_eq_zero_of_two_ones {n k l : ℕ} (hkl : k < l)
    (hln : l < n) {x : CantorDyadicGroup} (hxk : x k = 1) (hxl : x l = 1)
    (hx0 : ∀ i ≤ l, i ≠ k → i ≠ l → x i = 0) :
    ((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1) x = 0 := by
  rw [fejerKernel_two_pow_sub_one (by omega) x]
  let term (m : ℕ) : ℝ := (∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x) *
    ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
      ((2 ^ m - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ m) x)
  change ∑ m ∈ Finset.range n, term m = 0
  have htrunc : ∑ m ∈ Finset.range n, term m = ∑ m ∈ Finset.range (l + 1), term m := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt hln)) fun m _ hm ↦ ?_
    have hlm : l < m := Nat.lt_of_succ_le (not_lt.mp (mt Finset.mem_range.mpr hm))
    simp only [term, fejerKernel_two_pow_of_two_ones hkl hlm hxk hxl,
      dirichletKernel_two_pow_of_one (hkl.trans hlm) hxk]; ring
  rw [htrunc]
  let σ : ℝ := ∏ j ∈ Finset.Ico (l + 1) n, walsh (2 ^ j) x
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  have hwl : walsh (2 ^ l) x = -1 := by rw [walsh_two_pow, hxl, hv1]; norm_num
  have hwk : walsh (2 ^ k) x = -1 := by rw [walsh_two_pow, hxk, hv1]; norm_num
  have hsign_mid : ∀ m, k ≤ m → m < l → ∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x = -σ := by
    intro m hkm hml
    rw [← Finset.prod_Ico_consecutive _ (by omega : m + 1 ≤ l) (by omega : l ≤ n),
      ← Finset.prod_Ico_consecutive _ (by omega : l ≤ l + 1) (by omega : l + 1 ≤ n),
      Finset.prod_Ico_succ_top (le_refl l), Finset.Ico_self, Finset.prod_empty, one_mul,
      hwl, prod_Ico_walsh_eq_one fun j hj ↦ ?_]
    · change 1 * (-1 * σ) = -σ; ring
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact hx0 j h2.le (by omega) h2.ne
  have hsign_low : ∀ m < k, ∏ j ∈ Finset.Ico (m + 1) n, walsh (2 ^ j) x = σ := by
    intro m hmk
    rw [← Finset.prod_Ico_consecutive _ (by omega : m + 1 ≤ k) (by omega : k ≤ n),
      ← Finset.prod_Ico_consecutive _ (by omega : k ≤ k + 1) (by omega : k + 1 ≤ n),
      Finset.prod_Ico_succ_top (le_refl k), Finset.Ico_self, Finset.prod_empty, one_mul,
      hwk, hsign_mid k le_rfl hkl, prod_Ico_walsh_eq_one fun j hj ↦ ?_]
    · ring
    · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hj; exact hx0 j (h2.le.trans hkl.le) h2.ne (by omega)
  have hx_lt_k : ∀ i < k, x i = 0 := fun i hi ↦ hx0 i (hi.le.trans hkl.le) hi.ne (by omega)
  have hcos : ∀ m ≤ l, x ∈ dyadicCoset m (ofSeq fun i ↦ if i = k then 1 else 0) :=
    fun m hml ↦ mem_dyadicCoset_iff.mpr fun i hi ↦ by
      by_cases hik : i = k
      · subst hik; simp [hxk]
      · simp [hik, hx0 i (hi.le.trans hml) hik (by omega)]
  have hico_kl : Finset.Ico k (l + 1) = insert k (insert l (Finset.Ico (k + 1) l)) := by
    ext j
    constructor <;> intro h <;> simp only [Finset.mem_Ico, Finset.mem_insert] at h ⊢ <;> omega
  rw [range_eq_union_Ico (by omega : k ≤ l + 1), Finset.sum_union (disjoint_range_Ico _ _),
    hico_kl, Finset.sum_insert (by simp [Finset.mem_Ico, hkl.ne]),
    Finset.sum_insert (by simp [Finset.mem_Ico])]
  have hs1 : ∑ m ∈ Finset.range k, term m = σ * (((4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) := by
    have hterm : ∀ m ∈ Finset.range k, term m = σ * ((3 * (4 : ℝ) ^ m - (2 : ℝ) ^ m) / 2) :=
      fun m hm ↦ by
        simp only [term, hsign_low m (Finset.mem_range.mp hm),
          two_pow_fejer_add_dirichlet_of_le_zero (Finset.mem_range.mp hm).le hx_lt_k]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have h34 := sum_three_four_sub_two_pow k
    calc σ * ∑ i ∈ Finset.range k, (3 * (4 : ℝ) ^ i - (2 : ℝ) ^ i) / 2
        = σ * ((2 * ∑ i ∈ Finset.range k, (3 * (4 : ℝ) ^ i - (2 : ℝ) ^ i) / 2) / 2) := by ring
      _ = σ * (((4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2) := by rw [h34]; ring
  have hs2 : ∑ m ∈ Finset.Ico (k + 1) l, term m =
      -σ * ((2 : ℝ) ^ (l - 1) - (2 : ℝ) ^ k) * (2 : ℝ) ^ k := by
    have hterm : ∀ m ∈ Finset.Ico (k + 1) l, term m =
        -σ * (2 : ℝ) ^ k * ((2 : ℝ) ^ m - (2 : ℝ) ^ (m - 1)) := fun m hm ↦ by
      obtain ⟨hkm, hml⟩ := Finset.mem_Ico.mp hm
      simp only [term, hsign_mid m (by omega) hml,
        two_pow_fejer_add_dirichlet_of_single hkm hxk (hcos m hml.le)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
      simp only [Nat.add_sub_cancel, pow_succ']; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
      sum_Ico_two_pow_sub_prev (by omega) (by omega), Nat.add_sub_cancel]; ring
  rw [hs1, hs2]
  simp only [term, hsign_mid k le_rfl hkl, two_pow_fejer_add_dirichlet_of_le_zero le_rfl hx_lt_k,
    two_pow_fejer_add_dirichlet_of_single hkl hxk (hcos l le_rfl)]
  dsimp only [σ]
  have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ k * (2 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  rw [h4k]; ring

/-- Pointwise domination of `((2 ^ n - 1) * K_{2 ^ n - 1})(x)` by `3 * (2 ^ n * K_{2 ^ n})(x)`. -/
theorem abs_mul_fejerKernel_two_pow_sub_one_le (n : ℕ) (x : CantorDyadicGroup) :
    |((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1) x| ≤
      3 * ((2 : ℝ) ^ n * fejerKernel (2 ^ n) x) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    by_cases hxsub : x ∈ dyadicSubgroup n
    · have hval : ((2 ^ n - 1 : ℕ) : ℝ) * fejerKernel (2 ^ n - 1) x =
          ∑ k ∈ Finset.range (2 ^ n - 1), ((k + 1 : ℕ) : ℝ) := by
        rw [natCast_mul_fejerKernel (by
          have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1; omega)]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hlt : k + 1 < 2 ^ n := by have := Finset.mem_range.mp hk; omega
        rw [dirichletKernel_def]
        have h1 : ∑ j ∈ Finset.range (k + 1), walsh j x =
            ∑ _j ∈ Finset.range (k + 1), (1 : ℝ) :=
          Finset.sum_congr rfl fun j hj ↦
            walsh_eq_one_of_mem_dyadicFirstCoset ((Finset.mem_range.mp hj).trans hlt) hxsub
        simp [h1]
      have hsum_le : ∑ k ∈ Finset.range (2 ^ n - 1), ((k + 1 : ℕ) : ℝ) ≤
          (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        calc ∑ k ∈ Finset.range (2 ^ n - 1), ((k + 1 : ℕ) : ℝ)
            ≤ ∑ _k ∈ Finset.range (2 ^ n - 1), (2 : ℝ) ^ n :=
              Finset.sum_le_sum fun k hk ↦ by
                exact_mod_cast (by have := Finset.mem_range.mp hk; omega : k + 1 ≤ 2 ^ n)
          _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right
                (by exact_mod_cast Nat.sub_le (2 ^ n) 1) (by positivity)
      rw [hval, fejerKernel_two_pow_of_mem_dyadicSubgroup hxsub,
        abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
      nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
    · by_cases hex : ∃ t < n, x ∈ dyadicCoset n (ofSeq fun i ↦ if i = t then 1 else 0)
      · obtain ⟨t, htn, hxt⟩ := hex
        rw [fejerKernel_two_pow_sub_one hn1 x,
          fejerKernel_two_pow_of_mem_dyadicCoset_single htn hxt]
        have hxt_val : x t = 1 := by simpa using mem_dyadicCoset_iff.mp hxt t htn
        have hx_lt_t : ∀ i < t, x i = 0 := fun i hi ↦ by
          have := mem_dyadicCoset_iff.mp hxt i (hi.trans htn); simpa [hi.ne] using this
        let term (k : ℕ) : ℝ := (∏ j ∈ Finset.Ico (k + 1) n, walsh (2 ^ j) x) *
          ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
            ((2 ^ k - 1 : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        calc |∑ k ∈ Finset.range n, term k|
            ≤ ∑ k ∈ Finset.range n, |term k| := Finset.abs_sum_le_sum_abs _ _
          _ = (∑ k ∈ Finset.range (t + 1), ((3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2)) +
              ∑ k ∈ Finset.Ico (t + 1) n, (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ t := by
              rw [range_eq_union_Ico (Nat.succ_le_of_lt htn),
                Finset.sum_union (disjoint_range_Ico _ _)]
              congr 1
              · refine Finset.sum_congr rfl fun k hk ↦ ?_
                have hle : (2 : ℝ) ^ k ≤ (4 : ℝ) ^ k :=
                  pow_le_pow_left₀ (by positivity) (by norm_num) k
                simp only [term, abs_mul, abs_prod_Ico_walsh, one_mul,
                  two_pow_fejer_add_dirichlet_of_le_zero
                    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) hx_lt_t]
                exact abs_of_nonneg (by linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity])
              · refine Finset.sum_congr rfl fun k hk ↦ ?_
                obtain ⟨htk, hkn⟩ := Finset.mem_Ico.mp hk
                have hxcos : x ∈ dyadicCoset k (ofSeq fun i ↦ if i = t then 1 else 0) :=
                  mem_dyadicCoset_iff.mpr fun i hi ↦ mem_dyadicCoset_iff.mp hxt i (hi.trans hkn)
                simp only [term, abs_mul, abs_prod_Ico_walsh, one_mul,
                  two_pow_fejer_add_dirichlet_of_single htk hxt_val hxcos]
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          _ ≤ 3 * ((2 : ℝ) ^ n * ((2 : ℝ) ^ t / 2)) := by
              have hs1 : ∑ k ∈ Finset.range (t + 1), (3 * (4 : ℝ) ^ k - (2 : ℝ) ^ k) / 2 =
                  2 * (4 : ℝ) ^ t - (2 : ℝ) ^ t := by
                have h34 := sum_three_four_sub_two_pow (t + 1)
                rw [pow_succ, pow_succ] at h34; linarith
              have hs2 : ∑ k ∈ Finset.Ico (t + 1) n, (2 : ℝ) ^ (k - 1) * (2 : ℝ) ^ t ≤
                  (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ t := by
                rw [← Finset.sum_mul]
                exact mul_le_mul_of_nonneg_right
                  (sum_Ico_two_pow_sub_one_le (Nat.succ_le_of_lt htn)) (by positivity)
              have h4t : (4 : ℝ) ^ t = (2 : ℝ) ^ t * (2 : ℝ) ^ t := by rw [← mul_pow]; norm_num
              have h2t_le : (2 : ℝ) ^ t ≤ (2 : ℝ) ^ (n - 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
                obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1; simp [pow_succ']
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ t by positivity]
      · classical
        have hx_ne : x ≠ 0 := fun h0 ↦ hxsub (h0 ▸ (dyadicSubgroup n).zero_mem)
        let k := firstNonzero x
        have hkn : k < n := by
          by_contra hge
          exact hxsub (mem_dyadicSubgroup_iff.mpr fun i hi ↦
            apply_eq_zero_of_lt_firstNonzero (hi.trans_le (not_lt.mp hge)))
        have hxk : x k = 1 := apply_firstNonzero_eq_one hx_ne
        have hex_second : ∃ j < n, k < j ∧ x j = 1 := by
          by_contra hall; push Not at hall
          refine hex ⟨k, hkn, mem_dyadicCoset_iff.mpr fun i hi ↦ ?_⟩
          rcases lt_trichotomy i k with hik | rfl | hki
          · simp [hik.ne, apply_eq_zero_of_lt_firstNonzero hik]
          · simp [hxk]
          · rcases zmod2_eq_zero_or_one (x i) with h0 | h1
            · simp [hki.ne', h0]
            · exact absurd h1 (hall i hi hki)
        let l := Nat.find hex_second
        obtain ⟨hln, hkl, hxl⟩ := Nat.find_spec hex_second
        have hx0 : ∀ i ≤ l, i ≠ k → i ≠ l → x i = 0 := by
          intro i hil hik hil'
          rcases lt_or_gt_of_ne hik with hik_lt | hki_gt
          · exact apply_eq_zero_of_lt_firstNonzero hik_lt
          · have hnot : ¬ (i < n ∧ k < i ∧ x i = 1) :=
              Nat.find_min hex_second (lt_of_le_of_ne hil hil')
            rcases zmod2_eq_zero_or_one (x i) with h0 | h1
            · exact h0
            · exact absurd ⟨hil.trans_lt hln, hki_gt, h1⟩ hnot
        rw [fejerKernel_two_pow_sub_one_eq_zero_of_two_ones hkl hln hxk hxl hx0, abs_zero]
        have := fejerKernel_two_pow_nonneg n x
        positivity

/-! ### 2. Localized Subgroup Estimate (`\label{thm:cdg-fm-fejer-localized}`) -/

private theorem abs_natCast_mul_fejerKernel_add_two_pow_le {m r : ℕ} (hr1 : 1 ≤ r)
    (hr2 : r < 2 ^ m) (x : CantorDyadicGroup) :
    |((2 ^ m + r : ℕ) : ℝ) * fejerKernel (2 ^ m + r) x| ≤
      (2 : ℝ) ^ m * fejerKernel (2 ^ m) x +
        (r : ℝ) * dirichletKernel (2 ^ m) x +
        |((r : ℕ) : ℝ) * fejerKernel r x| := by
  have h1 := abs_add_le
    ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x + (r : ℝ) * dirichletKernel (2 ^ m) x)
    (walsh (2 ^ m) x * ((r : ℝ) * fejerKernel r x))
  have h2 := abs_add_le
    ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x) ((r : ℝ) * dirichletKernel (2 ^ m) x)
  rw [fejerKernel_add_two_pow hr1 hr2 x]
  rw [abs_mul (walsh (2 ^ m) x) ((r : ℝ) * fejerKernel r x), abs_walsh, one_mul] at h1
  rw [abs_of_nonneg (mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg m x)),
    abs_of_nonneg (mul_nonneg (by positivity) (dirichletKernel_two_pow_nonneg m x))] at h2
  linarith

private theorem abs_natCast_mul_fejerKernel_le_sum_two_pow (y : CantorDyadicGroup)
    (N n : ℕ) (hn : n < 2 ^ N) :
    |((n : ℕ) : ℝ) * fejerKernel n y| ≤
      ∑ m ∈ Finset.range N,
        ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) := by
  induction N generalizing n with
  | zero =>
    have hn0 : n = 0 := by omega
    subst hn0; simp
  | succ N ih =>
    have hterm_nn : ∀ m : ℕ, 0 ≤
        (2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y :=
      fun m ↦ add_nonneg (mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg m y))
        (mul_nonneg (by positivity) (dirichletKernel_two_pow_nonneg m y))
    rw [Finset.sum_range_succ]
    by_cases hlt : n < 2 ^ N
    · exact (ih n hlt).trans (le_add_of_nonneg_right (hterm_nn N))
    · let r := n - 2 ^ N
      have hr_lt : r < 2 ^ N := by
        have : 2 ^ (N + 1) = 2 ^ N + 2 ^ N := by ring
        omega
      rw [show n = 2 ^ N + r from (Nat.add_sub_of_le (not_lt.mp hlt)).symm]
      rcases eq_or_ne r 0 with hr0 | hr_ne
      · rw [hr0, add_zero]
        have hle : |((2 ^ N : ℕ) : ℝ) * fejerKernel (2 ^ N) y| ≤
            (2 : ℝ) ^ N * fejerKernel (2 ^ N) y +
              (2 : ℝ) ^ N * dirichletKernel (2 ^ N) y := by
          push_cast
          rw [abs_of_nonneg (mul_nonneg (by positivity) (fejerKernel_two_pow_nonneg N y))]
          have := dirichletKernel_two_pow_nonneg N y
          nlinarith [show (0 : ℝ) < (2 : ℝ) ^ N by positivity]
        exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun m _ ↦ hterm_nn m))
      · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr_ne
        have htri := abs_natCast_mul_fejerKernel_add_two_pow_le hr1 hr_lt y
        have hdir : (r : ℝ) * dirichletKernel (2 ^ N) y ≤
            (2 : ℝ) ^ N * dirichletKernel (2 ^ N) y :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hr_lt.le)
            (dirichletKernel_two_pow_nonneg N y)
        have hih := ih r hr_lt
        linarith

private theorem two_pow_fejer_add_dirichlet_le_of_le {m k : ℕ} (hmk : m ≤ k)
    {y : CantorDyadicGroup} (hy0 : ∀ i < k, y i = 0) :
    (2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y ≤
      2 * (4 : ℝ) ^ m := by
  have hysub : y ∈ dyadicSubgroup m := mem_dyadicSubgroup_iff.mpr fun i hi ↦
    hy0 i (hi.trans_le hmk)
  have h1 : fejerKernel (2 ^ m) y ≤ (2 : ℝ) ^ m := by
    have := fejerKernel_two_pow_le m y
    have : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
    linarith
  have h1' : (2 : ℝ) ^ m * fejerKernel (2 ^ m) y ≤ (4 : ℝ) ^ m := by
    calc (2 : ℝ) ^ m * fejerKernel (2 ^ m) y
        ≤ (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y = (4 : ℝ) ^ m := by
    rw [dirichletKernel_two_pow, ite_eq_left_iff.mpr (fun h ↦ absurd hysub h), ← mul_pow]
    norm_num
  linarith

private theorem two_pow_fejer_add_dirichlet_le_of_first_one {m k : ℕ} (hkm : k < m)
    {y : CantorDyadicGroup} (hyk : y k = 1) :
    (2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y ≤
      (2 : ℝ) ^ (m + k - 1) := by
  rw [dirichletKernel_two_pow_of_one hkm hyk, mul_zero, add_zero]
  have hfejer : fejerKernel (2 ^ m) y ≤ (2 : ℝ) ^ k / 2 := by
    rw [fejerKernel_two_pow]
    split_ifs with hsub hex
    · have := mem_dyadicSubgroup_iff.mp hsub k hkm
      simp [hyk] at this
    · obtain ⟨_, hyt⟩ := Classical.choose_spec hex
      set t := Classical.choose hex
      have hk_eq : k = t := by simpa [hyk] using mem_dyadicCoset_iff.mp hyt k hkm
      rw [hk_eq]
    · positivity
  have hpow : (2 : ℝ) ^ m * ((2 : ℝ) ^ k / 2) = (2 : ℝ) ^ (m + k - 1) := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m + k)
    rw [hd, Nat.add_sub_cancel]
    have hadd : (2 : ℝ) ^ m * (2 : ℝ) ^ k = (2 : ℝ) ^ (d + 1) := by rw [← pow_add, hd]
    rw [pow_succ'] at hadd; linarith
  exact (mul_le_mul_of_nonneg_left hfejer (by positivity)).trans_eq hpow

private theorem sum_range_two_mul_four_pow_le {k l : ℕ} (hkl : k < l) :
    ∑ m ∈ Finset.range (k + 1), 2 * (4 : ℝ) ^ m ≤ 2 * (2 : ℝ) ^ (k + l) := by
  have h4 := sum_four_pow_sub_one (k + 1)
  have hsum4 : ∑ m ∈ Finset.range (k + 1), 2 * (4 : ℝ) ^ m =
      2 * ∑ m ∈ Finset.range (k + 1), (4 : ℝ) ^ m := by rw [Finset.mul_sum]
  have h4k : (4 : ℝ) ^ (k + 1) ≤ 2 * (2 : ℝ) ^ (k + l) := by
    have h4_eq : (4 : ℝ) ^ (k + 1) = (2 : ℝ) ^ (2 * k + 2) := by
      calc (4 : ℝ) ^ (k + 1) = ((2 : ℝ) ^ 2) ^ (k + 1) := by norm_num
        _ = (2 : ℝ) ^ (2 * k + 2) := by rw [← pow_mul]; ring
    have h2_eq : 2 * (2 : ℝ) ^ (k + l) = (2 : ℝ) ^ (k + l + 1) := by rw [pow_succ']
    rw [h4_eq, h2_eq]; exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + l) := by positivity
  linarith

private theorem sum_Ico_two_pow_add_le {k l : ℕ} (hkl : k ≤ l) :
    ∑ m ∈ Finset.Ico (k + 1) (l + 1), (2 : ℝ) ^ (m + k - 1) ≤ (2 : ℝ) ^ (k + l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hkl
  induction d with
  | zero => simp
  | succ d ih =>
    have h1 : k + 1 ≤ d + k + 1 := by omega
    rw [show d + 1 + k + 1 = (d + k + 1) + 1 by omega, Finset.sum_Ico_succ_top h1]
    have hsub : d + k + 1 + k - 1 = k + (d + k) := by omega
    have htop : k + (d + 1 + k) = (k + (d + k)) + 1 := by omega
    rw [hsub, htop, pow_succ']
    linarith [ih (by omega)]

private theorem abs_natCast_mul_fejerKernel_le_of_two_ones {n k l : ℕ} (hkl : k < l)
    {y : CantorDyadicGroup} (hyk : y k = 1) (hyl : y l = 1)
    (hy0 : ∀ i < k, y i = 0) :
    |((n : ℕ) : ℝ) * fejerKernel n y| ≤ 3 * (2 : ℝ) ^ (k + l) := by
  let N := max (n + 1) (l + 1)
  have hnN : n < 2 ^ N := (Nat.lt_succ_self n).trans_le
    ((le_max_left _ _).trans (Nat.le_of_lt (Nat.lt_two_pow_self)))
  have hlN : l + 1 ≤ N := le_max_right _ _
  have hbits := abs_natCast_mul_fejerKernel_le_sum_two_pow y N n hnN
  rw [range_eq_union_Ico hlN, Finset.sum_union (disjoint_range_Ico _ _),
    range_eq_union_Ico (by omega : k + 1 ≤ l + 1), Finset.sum_union (disjoint_range_Ico _ _)]
    at hbits
  have hlo : ∑ m ∈ Finset.range (k + 1),
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) ≤
      2 * (2 : ℝ) ^ (k + l) :=
    (Finset.sum_le_sum fun m hm ↦ two_pow_fejer_add_dirichlet_le_of_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hy0).trans
      (sum_range_two_mul_four_pow_le hkl)
  have hmid : ∑ m ∈ Finset.Ico (k + 1) (l + 1),
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) ≤
      (2 : ℝ) ^ (k + l) :=
    (Finset.sum_le_sum fun m hm ↦ two_pow_fejer_add_dirichlet_le_of_first_one
      (Finset.mem_Ico.mp hm).1 hyk).trans (sum_Ico_two_pow_add_le hkl.le)
  have hhi : ∑ m ∈ Finset.Ico (l + 1) N,
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ by
      have hlm : l < m := (Finset.mem_Ico.mp hm).1
      rw [fejerKernel_two_pow_of_two_ones hkl hlm hyk hyl,
        dirichletKernel_two_pow_of_one (hkl.trans hlm) hyk]; ring
  linarith

private theorem abs_fejerKernel_le_of_first_one {n k : ℕ} (hn : 2 ^ (k + 1) ≤ n)
    {y : CantorDyadicGroup} (hyk : y k = 1) (hy0 : ∀ i < k, y i = 0) :
    |fejerKernel n y| ≤ 3 * (2 : ℝ) ^ k := by
  have hn0 : n ≠ 0 := by have := Nat.one_le_two_pow (n := k + 1); omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
  let s := Nat.log 2 n
  have hs_le : 2 ^ s ≤ n := Nat.pow_log_le_self 2 hn0
  have hs_lt : n < 2 ^ (s + 1) := Nat.lt_pow_succ_log_self (by decide) n
  have hks : k < s := Nat.le_log_of_pow_le (by decide) hn
  have hbits := abs_natCast_mul_fejerKernel_le_sum_two_pow y (s + 1) n hs_lt
  rw [range_eq_union_Ico (by omega : k + 1 ≤ s + 1),
    Finset.sum_union (disjoint_range_Ico _ _)] at hbits
  have hlo : ∑ m ∈ Finset.range (k + 1),
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) ≤
      2 * (2 : ℝ) ^ (k + s) :=
    (Finset.sum_le_sum fun m hm ↦ two_pow_fejer_add_dirichlet_le_of_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hm)) hy0).trans
      (sum_range_two_mul_four_pow_le hks)
  have hhi : ∑ m ∈ Finset.Ico (k + 1) (s + 1),
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) y + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) y) ≤
      (2 : ℝ) ^ (k + s) :=
    (Finset.sum_le_sum fun m hm ↦ two_pow_fejer_add_dirichlet_le_of_first_one
      (Finset.mem_Ico.mp hm).1 hyk).trans (sum_Ico_two_pow_add_le hks.le)
  have hmul : (n : ℝ) * |fejerKernel n y| ≤ (n : ℝ) * (3 * (2 : ℝ) ^ k) := by
    rw [abs_mul, abs_of_pos hn_pos] at hbits
    have h2s : (2 : ℝ) ^ s ≤ (n : ℝ) := by exact_mod_cast hs_le
    have hpow : (2 : ℝ) ^ (k + s) = (2 : ℝ) ^ s * (2 : ℝ) ^ k := by rw [add_comm, pow_add]
    have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    nlinarith
  exact le_of_mul_le_mul_left hmul hn_pos

private theorem setIntegral_le_haarReal_mul {s : Set CantorDyadicGroup} (hs : MeasurableSet s)
    {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar) {C : ℝ} (hpt : ∀ t ∈ s, f t ≤ C) :
    ∫ t in s, f t ∂haar ≤ haar.real s * C :=
  (setIntegral_mono_on hf.integrableOn (integrableOn_const (by simp)) hs hpt).trans_eq
    (by rw [setIntegral_const, smul_eq_mul])

/-- Localized `L¹(haar)` estimate with `n⁻¹` decay for `fejerKernel n (x + ·)` on
`dyadicSubgroup M` when `x` lies in a dyadic coset carrying two flipped coordinates `k < l < M`. -/
theorem integral_dyadicSubgroup_abs_fejerKernel_le_of_lt {n M k l : ℕ}
    (hn : 1 ≤ n) (hkl : k < l) (hlM : l < M) {x : CantorDyadicGroup}
    (hx : x ∈ dyadicCoset (l + 1) (ofSeq fun i ↦ if i = k ∨ i = l then 1 else 0)) :
    ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar ≤
      3 * (n : ℝ)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hint_fn : Integrable (fun t ↦ |fejerKernel n (x + t)|) haar := by
    have hcomp : (fun t ↦ |fejerKernel n (x + t)|) =
        fun t ↦ |fejerKernel n (t + x)| := funext fun t ↦ by rw [add_comm]
    rw [hcomp]; exact (integrable_fejerKernel n).abs.comp_add_right x
  have hpt : ∀ t ∈ (dyadicSubgroup M : Set CantorDyadicGroup),
      |fejerKernel n (x + t)| ≤ 3 * (n : ℝ)⁻¹ * (2 : ℝ) ^ (k + l) := by
    intro t ht
    have hcoord : ∀ i < l + 1, (x + t) i = x i := fun i hi ↦ by
      simp [mem_dyadicSubgroup_iff.mp ht i (hi.trans_le hlM)]
    have hyk : (x + t) k = 1 := by
      rw [hcoord k (by omega)]; simpa using mem_dyadicCoset_iff.mp hx k (by omega)
    have hyl : (x + t) l = 1 := by
      rw [hcoord l (Nat.lt_succ_self l)]
      simpa using mem_dyadicCoset_iff.mp hx l (Nat.lt_succ_self l)
    have hy0 : ∀ i < k, (x + t) i = 0 := fun i hik ↦ by
      rw [hcoord i (by omega)]
      have := mem_dyadicCoset_iff.mp hx i (by omega)
      simpa [hik.ne, (hik.trans hkl).ne] using this
    have hmul := abs_natCast_mul_fejerKernel_le_of_two_ones (n := n) hkl hyk hyl hy0
    rw [abs_mul, abs_of_pos hn_pos] at hmul
    have hdiv := (le_div_iff₀' hn_pos).mpr hmul
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hdiv
  have hz : (2 : ℝ)⁻¹ ^ M * (2 : ℝ) ^ (k + l) = (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) := by
    rw [inv_pow, ← zpow_natCast (2 : ℝ) M, ← zpow_neg, ← zpow_natCast (2 : ℝ) (k + l),
      ← zpow_add₀ (by norm_num), sub_eq_add_neg, add_comm, Nat.cast_add]
  calc ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar
      ≤ haar.real (dyadicSubgroup M : Set CantorDyadicGroup) *
          (3 * (n : ℝ)⁻¹ * (2 : ℝ) ^ (k + l)) :=
        setIntegral_le_haarReal_mul (measurableSet_dyadicSubgroup M) hint_fn hpt
    _ = 3 * (n : ℝ)⁻¹ * ((2 : ℝ)⁻¹ ^ M * (2 : ℝ) ^ (k + l)) := by
        rw [← dyadicFirstCoset_def, haarReal_dyadicFirstCoset]; ring
    _ = 3 * (n : ℝ)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) := by rw [hz]

/-- Goginava–Tephnadze's localized `L¹(haar)` estimate for `fejerKernel n (x + ·)` on
`dyadicSubgroup M` (`2 ^ M ≤ n`) when `x` lies in a dyadic coset carrying two flipped coordinates
`k < l < M` or one flipped coordinate `k < l = M`. -/
theorem integral_dyadicSubgroup_abs_fejerKernel_le {n M k l : ℕ}
    (hn : 2 ^ M ≤ n) (hkl : k < l) (hlM : l ≤ M) {x : CantorDyadicGroup}
    (hx : (l < M ∧ x ∈ dyadicCoset (l + 1) (ofSeq fun i ↦ if i = k ∨ i = l then 1 else 0)) ∨
      (l = M ∧ x ∈ dyadicCoset M (ofSeq fun i ↦ if i = k then 1 else 0))) :
    ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar ≤
      3 * (2 : ℝ) ^ ((k + l : ℤ) - 2 * (M : ℤ)) := by
  rcases hx with ⟨hlM', hxc⟩ | ⟨rfl, hxc⟩
  · have hlt := integral_dyadicSubgroup_abs_fejerKernel_le_of_lt
      (Nat.one_le_two_pow.trans hn) hkl hlM' hxc
    have hinv : (n : ℝ)⁻¹ ≤ ((2 : ℝ) ^ M)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast hn)
    have hz : ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) =
        (2 : ℝ) ^ ((k + l : ℤ) - 2 * (M : ℤ)) := by
      rw [← zpow_natCast (2 : ℝ) M, ← zpow_neg, ← zpow_add₀ (by norm_num)]
      congr 1; ring
    calc ∫ t in (dyadicSubgroup M : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar
        ≤ 3 * (n : ℝ)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) := hlt
      _ ≤ 3 * ((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ)) := by gcongr
      _ = 3 * (((2 : ℝ) ^ M)⁻¹ * (2 : ℝ) ^ ((k + l : ℤ) - (M : ℤ))) := by ring
      _ = 3 * (2 : ℝ) ^ ((k + l : ℤ) - 2 * (M : ℤ)) := by rw [hz]
  · have hint_fn : Integrable (fun t ↦ |fejerKernel n (x + t)|) haar := by
      have hcomp : (fun t ↦ |fejerKernel n (x + t)|) =
          fun t ↦ |fejerKernel n (t + x)| := funext fun t ↦ by rw [add_comm]
      rw [hcomp]; exact (integrable_fejerKernel n).abs.comp_add_right x
    have hnk : 2 ^ (k + 1) ≤ n := (Nat.pow_le_pow_right (by decide) hkl).trans hn
    have hpt : ∀ t ∈ (dyadicSubgroup l : Set CantorDyadicGroup),
        |fejerKernel n (x + t)| ≤ 3 * (2 : ℝ) ^ k := by
      intro t ht
      have hcoord : ∀ i < l, (x + t) i = x i := fun i hi ↦ by
        simp [mem_dyadicSubgroup_iff.mp ht i hi]
      have hyk : (x + t) k = 1 := by
        rw [hcoord k hkl]; simpa using mem_dyadicCoset_iff.mp hxc k hkl
      have hy0 : ∀ i < k, (x + t) i = 0 := fun i hik ↦ by
        rw [hcoord i (hik.trans hkl)]
        have := mem_dyadicCoset_iff.mp hxc i (hik.trans hkl)
        simpa [hik.ne] using this
      exact abs_fejerKernel_le_of_first_one hnk hyk hy0
    have hz : (2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ k = (2 : ℝ) ^ ((k + l : ℤ) - 2 * (l : ℤ)) := by
      rw [inv_pow, ← zpow_natCast (2 : ℝ) l, ← zpow_neg, ← zpow_natCast (2 : ℝ) k,
        ← zpow_add₀ (by norm_num)]
      congr 1; ring
    calc ∫ t in (dyadicSubgroup l : Set CantorDyadicGroup), |fejerKernel n (x + t)| ∂haar
        ≤ haar.real (dyadicSubgroup l : Set CantorDyadicGroup) * (3 * (2 : ℝ) ^ k) :=
          setIntegral_le_haarReal_mul (measurableSet_dyadicSubgroup l) hint_fn hpt
      _ = 3 * ((2 : ℝ)⁻¹ ^ l * (2 : ℝ) ^ k) := by
          rw [← dyadicFirstCoset_def, haarReal_dyadicFirstCoset]; ring
      _ = 3 * (2 : ℝ) ^ ((k + l : ℤ) - 2 * (l : ℤ)) := by rw [hz]

/-! ### 3. Walsh Partial Sums and Walsh–Fejér Means
(`\label{def:cdg-fm-means}`, `\label{thm:cdg-fm-means}`) -/

/-- The `n`-th Walsh–Fourier partial sum `S_n f(x) = ∑_{k < n} \widehat{f}(k) w_k(x)`. -/
noncomputable def walshPartialSum (n : ℕ) (f : CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.range n, walshCoeff f k * walsh k x

theorem walshPartialSum_def (n : ℕ) (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshPartialSum n f x = ∑ k ∈ Finset.range n, walshCoeff f k * walsh k x := by
  rw [walshPartialSum]

@[simp] theorem walshPartialSum_zero (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshPartialSum 0 f x = 0 := by simp [walshPartialSum_def]

/-- Recurrence `S_{n + 1} f(x) = S_n f(x) + \widehat{f}(n) w_n(x)` for Walsh partial sums. -/
theorem walshPartialSum_succ (n : ℕ) (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshPartialSum (n + 1) f x = walshPartialSum n f x + walshCoeff f n * walsh n x := by
  simp [walshPartialSum_def, Finset.sum_range_succ]

/-- The `n`-th Walsh–Fejér (Cesàro) mean
`\sigma_n f(x) = n⁻¹ * ∑_{k < n} S_{k + 1} f(x)` (with `\sigma_0 f = 0`). -/
noncomputable def walshFejerMean (n : ℕ) (f : CantorDyadicGroup → ℝ)
    (x : CantorDyadicGroup) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, walshPartialSum (k + 1) f x

theorem walshFejerMean_def (n : ℕ) (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshFejerMean n f x = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, walshPartialSum (k + 1) f x := by
  rw [walshFejerMean]

@[simp] theorem walshFejerMean_zero (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshFejerMean 0 f x = 0 := by simp [walshFejerMean_def]

@[simp] theorem walshFejerMean_one (f : CantorDyadicGroup → ℝ) (x : CantorDyadicGroup) :
    walshFejerMean 1 f x = walshCoeff f 0 := by simp [walshFejerMean_def, walshPartialSum_def]

private theorem integrable_mul_walsh_elem {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (k : ℕ) : Integrable (fun t ↦ f t * walsh k t) haar := by
  simpa [mul_comm] using hf.bdd_mul (c := 1) (measurable_walsh k).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by simp)

private theorem integrable_mul_dirichletKernel {f : CantorDyadicGroup → ℝ}
    (hf : Integrable f haar) (n : ℕ) (x : CantorDyadicGroup) :
    Integrable (fun t ↦ f t * dirichletKernel n (x + t)) haar := by
  have heq : (fun t ↦ f t * dirichletKernel n (x + t)) =
      fun t ↦ ∑ k ∈ Finset.range n, walsh k x * (f t * walsh k t) := by
    funext t; simp only [dirichletKernel_def, walsh_add, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]; clear heq
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]; exact ih.add ((integrable_mul_walsh_elem hf m).const_mul _)

private theorem integrable_mul_fejerKernel {f : CantorDyadicGroup → ℝ}
    (hf : Integrable f haar) (n : ℕ) (x : CantorDyadicGroup) :
    Integrable (fun t ↦ f t * fejerKernel n (x + t)) haar := by
  have heq : (fun t ↦ f t * fejerKernel n (x + t)) =
      fun t ↦ (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, f t * dirichletKernel (k + 1) (x + t) := by
    funext t; simp only [fejerKernel_eq_sum_range, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]; clear heq
  refine Integrable.const_mul ?_ _
  induction n with
  | zero => simp
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]; exact ih.add (integrable_mul_dirichletKernel hf (m + 1) x)

/-- Kernel integral representation `S_n f(x) = ∫ t, f t * D_n(x + t) ∂haar` for `haar`-integrable
functions. -/
theorem walshPartialSum_eq_integral {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (n : ℕ) (x : CantorDyadicGroup) :
    walshPartialSum n f x = ∫ t, f t * dirichletKernel n (x + t) ∂haar := by
  calc walshPartialSum n f x
      = ∑ k ∈ Finset.range n, ∫ t, f t * (walsh k x * walsh k t) ∂haar := by
        rw [walshPartialSum_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [walshCoeff_def, ← integral_mul_const]
        exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by ring)
    _ = ∫ t, ∑ k ∈ Finset.range n, f t * (walsh k x * walsh k t) ∂haar := by
        rw [← integral_finsetSum]
        intro k _
        have hrew : (fun t ↦ f t * (walsh k x * walsh k t)) =
            fun t ↦ walsh k x * (f t * walsh k t) := funext fun t ↦ by ring
        rw [hrew]; exact (integrable_mul_walsh_elem hf k).const_mul _
    _ = ∫ t, f t * dirichletKernel n (x + t) ∂haar := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [← Finset.mul_sum, dirichletKernel_def, walsh_add]

/-- Kernel integral representation `\sigma_n f(x) = ∫ t, f t * K_n(x + t) ∂haar` for
`haar`-integrable functions. -/
theorem walshFejerMean_eq_integral {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    (n : ℕ) (x : CantorDyadicGroup) :
    walshFejerMean n f x = ∫ t, f t * fejerKernel n (x + t) ∂haar := by
  calc walshFejerMean n f x
      = (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n,
          ∫ t, f t * dirichletKernel (k + 1) (x + t) ∂haar := by
        simp_rw [walshFejerMean_def, walshPartialSum_eq_integral hf]
    _ = (n : ℝ)⁻¹ * ∫ t,
          ∑ k ∈ Finset.range n, f t * dirichletKernel (k + 1) (x + t) ∂haar := by
        rw [integral_finsetSum _ fun k _ ↦ integrable_mul_dirichletKernel hf (k + 1) x]
    _ = ∫ t, f t * fejerKernel n (x + t) ∂haar := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        simp only [← Finset.mul_sum, fejerKernel_eq_sum_range]; ring

/-- Uniform `L^∞` operator bound `|\sigma_n f(x)| ≤ 2 * C` whenever `|f| ≤ C`. -/
theorem abs_walshFejerMean_le_of_bdd {f : CantorDyadicGroup → ℝ} (hf : Integrable f haar)
    {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ x, |f x| ≤ C) {n : ℕ} (_hn : 1 ≤ n)
    (x : CantorDyadicGroup) :
    |walshFejerMean n f x| ≤ 2 * C := by
  rw [walshFejerMean_eq_integral hf]
  have hint_abs : Integrable (fun t ↦ |fejerKernel n (x + t)|) haar := by
    have hcomp : (fun t ↦ |fejerKernel n (x + t)|) =
        fun t ↦ |fejerKernel n (t + x)| := funext fun t ↦ by rw [add_comm]
    rw [hcomp]; exact (integrable_fejerKernel n).abs.comp_add_right x
  calc |∫ t, f t * fejerKernel n (x + t) ∂haar|
      ≤ ∫ t, |f t * fejerKernel n (x + t)| ∂haar := abs_integral_le_integral_abs
    _ ≤ ∫ t, C * |fejerKernel n (x + t)| ∂haar := by
        refine integral_mono_ae (integrable_mul_fejerKernel hf n x).abs
          (hint_abs.const_mul C) (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only; rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hbdd t) (abs_nonneg _)
    _ = C * ∫ t, |fejerKernel n (x + t)| ∂haar := integral_const_mul _ _
    _ = C * ∫ t, |fejerKernel n t| ∂haar := by
        congr 1
        have hcomm : (fun t ↦ |fejerKernel n (x + t)|) =
            fun t ↦ |fejerKernel n (t + x)| := funext fun t ↦ by rw [add_comm]
        rw [hcomm, integral_add_right_eq_self (fun t ↦ |fejerKernel n t|) x]
    _ ≤ C * 2 := mul_le_mul_of_nonneg_left (integral_abs_fejerKernel_le_two n) hC
    _ = 2 * C := mul_comm _ _

end CantorDyadicGroup
