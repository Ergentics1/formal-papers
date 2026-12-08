module

public import PaperLib.Topology.MetricSpace.ThompsonContraction.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Williams–Lau Contraction Factor and Positive Reciprocal-Linear Operators

This module develops the Williams–Lau logarithmic contraction factor `Real.mobiusLogFactor` and
proves Thompson-metric contraction and global convergence theorems for positive reciprocal-linear
operators `Metric.reciprocalLinearMap` on closed coordinate orthant boxes `Metric.piIccBox`,
verified under standard Lean axioms.

## Main definitions

- `Real.mobiusLogFactor`: the Williams–Lau contraction factor
  $\alpha(L, c) = \frac{\log((1 + c L) / (1 + c))}{\log L}$.
- `Metric.reciprocalLinearMap`: positive reciprocal-linear operator
  $T_{a, W}(x)_i = \frac{1}{a_i + \sum_k W_{i,k} x_k}$.

## Main results

- `Real.mobiusLogFactor_nonneg`, `Real.mobiusLogFactor_pos`, `Real.mobiusLogFactor_lt_one`,
  `Real.strictMonoOn_mobiusLogFactor_left`, `Real.strictMonoOn_mobiusLogFactor_right`: boundary
  values, positivity, sub-unit bound $\alpha(L, c) < 1$, and strict monotonicity in both
  arguments.
- `Real.log_one_add_mul_exp_div_le`: convexity secant inequality
  $\log\frac{1 + c e^\delta}{1 + c} \le \alpha(L, c)\, \delta$ for $L > 1$, $c \ge 0$, and
  $0 \le \delta \le \log L$.
- `Real.mobiusLogFactor_mul_lt_log_one_add_mul_exp_div`: strict reversal
  $\alpha(L, c)\, \delta < \log\frac{1 + c e^\delta}{1 + c}$ for $L > 1$, $c > 0$, and
  $\delta > \log L$, showing sharpness of the upper bound $\delta \le \log L$.
- `Metric.reciprocalLinearMap_mem_posOrthant`: positivity preservation on `Metric.PosOrthant`.
- `Metric.thompsonDist_reciprocalLinearMap_le`: Thompson-metric contraction bound on
  `Metric.piIccBox κ L U` with factor `Real.mobiusLogFactor (U / L) C`.
- `Metric.existsUnique_isFixedPt_reciprocalLinearMap`: global fixed-point uniqueness and
  convergence on `Metric.PosOrthant ι` via two-step box absorption.
- `Metric.reciprocalLinearMap_finTwo_witness`,
  `Metric.mobiusLogFactor_secant_gt_log_counterexample`: positive and negative witnesses on
  `Fin 2` and $\mathbb{R}$.

## References

- A. C. Thompson, *On Certain Contraction Mappings in a Partially Ordered Vector Space*,
  Proc. Amer. Math. Soc. **14** (1963), 438–443, `doi:10.1090/s0002-9939-1963-0149237-7`.
- Bas Lemmens and Roger Nussbaum, *Nonlinear Perron–Frobenius Theory*, Cambridge University
  Press, 2012, `doi:10.1017/cbo9781139026079`.
- Stéphane Gaubert and Zheng Qu, *The contraction rate in Thompson's part metric of
  order-preserving flows on a cone*, J. Differential Equations **256** (2014), 2902–2948,
  `doi:10.1016/j.jde.2014.01.024`.
- Ulrich Krause, *Positive Dynamical Systems in Discrete Time*, De Gruyter, Berlin, 2015,
  `doi:10.1515/9783110365696`.
-/

public section

open Filter Set
open scoped Topology

/-! ### Williams–Lau Logarithmic Contraction Factor -/

namespace Real

/-- The Williams–Lau logarithmic contraction factor
$\alpha(L, c) = \frac{\log((1 + c L) / (1 + c))}{\log L}$. -/
@[expose] noncomputable def mobiusLogFactor (L c : ℝ) : ℝ :=
  Real.log ((1 + c * L) / (1 + c)) / Real.log L

lemma mobiusLogFactor_def (L c : ℝ) :
    mobiusLogFactor L c = Real.log ((1 + c * L) / (1 + c)) / Real.log L :=
  rfl

@[simp, grind =]
lemma mobiusLogFactor_zero_right (L : ℝ) : mobiusLogFactor L 0 = 0 := by
  simp [mobiusLogFactor]

@[simp, grind =]
lemma mobiusLogFactor_one_left (c : ℝ) : mobiusLogFactor 1 c = 0 := by
  simp [mobiusLogFactor]

/-- Nonnegativity of `Real.mobiusLogFactor L c` for $L \ge 1$ and $c \ge 0$. -/
theorem mobiusLogFactor_nonneg {L c : ℝ} (hL : 1 ≤ L) (hc : 0 ≤ c) :
    0 ≤ mobiusLogFactor L c := by
  rcases eq_or_lt_of_le hL with rfl | hL_gt
  · simp
  · have hlogL : 0 < Real.log L := Real.log_pos hL_gt
    have hden : 0 < 1 + c := by linarith
    have hratio : 1 ≤ (1 + c * L) / (1 + c) :=
      (one_le_div hden).mpr (by nlinarith)
    exact div_nonneg (Real.log_nonneg hratio) hlogL.le

/-- Strict positivity of `Real.mobiusLogFactor L c` for $L > 1$ and $c > 0$. -/
theorem mobiusLogFactor_pos {L c : ℝ} (hL : 1 < L) (hc : 0 < c) :
    0 < mobiusLogFactor L c := by
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hden : 0 < 1 + c := by linarith
  have hratio : 1 < (1 + c * L) / (1 + c) :=
    (one_lt_div hden).mpr (by nlinarith)
  exact div_pos (Real.log_pos hratio) hlogL

/-- Sub-unit contraction bound `Real.mobiusLogFactor L c < 1` for $L > 1$ and $c \ge 0$. -/
theorem mobiusLogFactor_lt_one {L c : ℝ} (hL : 1 < L) (hc : 0 ≤ c) :
    mobiusLogFactor L c < 1 := by
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hL_pos : 0 < L := zero_lt_one.trans hL
  have hden : 0 < 1 + c := by linarith
  have hnum : 0 < 1 + c * L := add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hc hL_pos.le)
  have hlt : (1 + c * L) / (1 + c) < L := by
    rw [div_lt_iff₀ hden]
    linarith
  rw [mobiusLogFactor_def, div_lt_one hlogL]
  exact Real.log_lt_log (div_pos hnum hden) hlt

private lemma strictConvexOn_log_one_add_mul_exp {c : ℝ} (hc : 0 < c) :
    StrictConvexOn ℝ Set.univ (fun u ↦ Real.log (1 + c * Real.exp u)) := by
  let f : ℝ → ℝ := fun u ↦ Real.log (1 + c * Real.exp u)
  have hf_cont : Continuous f :=
    Real.continuousOn_log.comp_continuous (by fun_prop)
      fun u ↦ (by positivity : 0 < 1 + c * Real.exp u).ne'
  have hderiv1 : ∀ x : ℝ, HasDerivAt f ((c * Real.exp x) / (1 + c * Real.exp x)) x := by
    intro x
    have hinner : HasDerivAt (fun t ↦ 1 + c * Real.exp t) (c * Real.exp x) x := by
      simpa using ((Real.hasDerivAt_exp x).const_mul c).const_add 1
    exact hinner.log (by positivity)
  have hderiv_eq : deriv f = fun x ↦ (c * Real.exp x) / (1 + c * Real.exp x) :=
    funext fun x ↦ (hderiv1 x).deriv
  have hderiv2_pos : ∀ u ∈ (Set.univ : Set ℝ), 0 < (deriv^[2] f) u := by
    intro u _
    rw [Function.iterate_succ_apply', Function.iterate_one, hderiv_eq]
    have hnum : HasDerivAt (fun t ↦ c * Real.exp t) (c * Real.exp u) u :=
      (Real.hasDerivAt_exp u).const_mul c
    have hden : HasDerivAt (fun t ↦ 1 + c * Real.exp t) (c * Real.exp u) u := by
      simpa using hnum.const_add 1
    have hdiv := hnum.div hden (by positivity)
    have hval :
        ((c * Real.exp u) * (1 + c * Real.exp u) - (c * Real.exp u) * (c * Real.exp u)) /
            (1 + c * Real.exp u) ^ 2 =
          (c * Real.exp u) / (1 + c * Real.exp u) ^ 2 := by
      ring
    have hdiv_eq :
        deriv (fun x ↦ (c * Real.exp x) / (1 + c * Real.exp x)) u =
          ((c * Real.exp u) * (1 + c * Real.exp u) - (c * Real.exp u) * (c * Real.exp u)) /
            (1 + c * Real.exp u) ^ 2 :=
      hdiv.deriv
    rw [hdiv_eq, hval]
    positivity
  exact strictConvexOn_of_deriv2_pos' convex_univ hf_cont.continuousOn hderiv2_pos

/-- For fixed $c > 0$, $L \mapsto \mathrm{mobiusLogFactor}\;L\;c$ is strictly increasing on
$(1, \infty)$. -/
theorem strictMonoOn_mobiusLogFactor_left {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (fun L ↦ mobiusLogFactor L c) (Set.Ioi 1) := by
  intro L₁ hL₁ L₂ hL₂ h12
  have hL₁_gt : 1 < L₁ := hL₁
  have hL₂_gt : 1 < L₂ := hL₂
  have hL₁_pos : 0 < L₁ := zero_lt_one.trans hL₁_gt
  have hL₂_pos : 0 < L₂ := zero_lt_one.trans hL₂_gt
  let u₁ : ℝ := Real.log L₁
  let u₂ : ℝ := Real.log L₂
  have hu₁ : 0 < u₁ := Real.log_pos hL₁_gt
  have hu₂ : 0 < u₂ := Real.log_pos hL₂_gt
  have hu12 : u₁ < u₂ := Real.log_lt_log hL₁_pos h12
  have hconv := strictConvexOn_log_one_add_mul_exp hc
  have hsec := hconv.secant_strict_mono (Set.mem_univ 0) (Set.mem_univ u₁) (Set.mem_univ u₂)
    hu₁.ne' hu₂.ne' hu12
  have h0 : Real.log (1 + c * Real.exp 0) = Real.log (1 + c) := by simp
  have h1 : Real.log (1 + c * Real.exp u₁) - Real.log (1 + c) =
      Real.log ((1 + c * L₁) / (1 + c)) := by
    rw [Real.exp_log hL₁_pos, ← Real.log_div (by positivity) (by positivity)]
  have h2 : Real.log (1 + c * Real.exp u₂) - Real.log (1 + c) =
      Real.log ((1 + c * L₂) / (1 + c)) := by
    rw [Real.exp_log hL₂_pos, ← Real.log_div (by positivity) (by positivity)]
  rw [h0, sub_zero, sub_zero, h1, h2] at hsec
  simpa only [mobiusLogFactor_def] using hsec

/-- For fixed $L > 1$, $c \mapsto \mathrm{mobiusLogFactor}\;L\;c$ is strictly increasing on
$[0, \infty)$. -/
theorem strictMonoOn_mobiusLogFactor_right {L : ℝ} (hL : 1 < L) :
    StrictMonoOn (mobiusLogFactor L) (Set.Ici 0) := by
  intro c₁ (hc₁ : 0 ≤ c₁) c₂ _ h12
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hden₁ : 0 < 1 + c₁ := by linarith
  have hden₂ : 0 < 1 + c₂ := by linarith
  have hnum₁ : 0 < 1 + c₁ * L := by positivity
  have hratio_lt : (1 + c₁ * L) / (1 + c₁) < (1 + c₂ * L) / (1 + c₂) := by
    rw [div_lt_div_iff₀ hden₁ hden₂]
    have hdiff : (1 + c₂ * L) * (1 + c₁) - (1 + c₁ * L) * (1 + c₂) = (L - 1) * (c₂ - c₁) := by
      ring
    have hpos : 0 < (L - 1) * (c₂ - c₁) := mul_pos (by linarith) (by linarith)
    linarith [hdiff, hpos]
  rw [mobiusLogFactor_def, mobiusLogFactor_def]
  exact div_lt_div_of_pos_right (Real.log_lt_log (div_pos hnum₁ hden₁) hratio_lt) hlogL

/-- Convexity secant inequality for the Williams–Lau logarithmic contraction factor: for $L > 1$,
$c \ge 0$, and $0 \le \delta \le \log L$,
$\log\frac{1 + c e^\delta}{1 + c} \le \mathrm{mobiusLogFactor}\;L\;c \cdot \delta$. -/
theorem log_one_add_mul_exp_div_le {L c δ : ℝ} (hL : 1 < L) (hc : 0 ≤ c)
    (hδ0 : 0 ≤ δ) (hδL : δ ≤ Real.log L) :
    Real.log ((1 + c * Real.exp δ) / (1 + c)) ≤ mobiusLogFactor L c * δ := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · simp
  have hL_pos : 0 < L := zero_lt_one.trans hL
  let u : ℝ := Real.log L
  have hu_pos : 0 < u := Real.log_pos hL
  have hconv := (strictConvexOn_log_one_add_mul_exp hc_pos).convexOn
  have hsec := hconv.secant_mono (Set.mem_univ 0) (Set.mem_univ δ) (Set.mem_univ u)
    hδ_pos.ne' hu_pos.ne' hδL
  have h0 : Real.log (1 + c * Real.exp 0) = Real.log (1 + c) := by simp
  have hδ_eq : Real.log (1 + c * Real.exp δ) - Real.log (1 + c) =
      Real.log ((1 + c * Real.exp δ) / (1 + c)) :=
    (Real.log_div (by positivity) (by positivity)).symm
  have hu_eq : Real.log (1 + c * Real.exp u) - Real.log (1 + c) =
      Real.log ((1 + c * L) / (1 + c)) := by
    rw [Real.exp_log hL_pos, ← Real.log_div (by positivity) (by positivity)]
  rw [h0, sub_zero, sub_zero, hδ_eq, hu_eq] at hsec
  have hmul := mul_le_mul_of_nonneg_right hsec hδ0
  rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul

/-- Strict reversal of `Real.log_one_add_mul_exp_div_le` beyond the upper bound $\log L$: for
$L > 1$, $c > 0$, and $\delta > \log L$,
$\mathrm{mobiusLogFactor}\;L\;c \cdot \delta < \log\frac{1 + c e^\delta}{1 + c}$.
In particular, the upper bound $\delta \le \log L$ in `Real.log_one_add_mul_exp_div_le` is sharp
and cannot be dropped. -/
theorem mobiusLogFactor_mul_lt_log_one_add_mul_exp_div {L c δ : ℝ} (hL : 1 < L) (hc : 0 < c)
    (hδL : Real.log L < δ) :
    mobiusLogFactor L c * δ < Real.log ((1 + c * Real.exp δ) / (1 + c)) := by
  have hL_pos : 0 < L := zero_lt_one.trans hL
  let u : ℝ := Real.log L
  have hu_pos : 0 < u := Real.log_pos hL
  have hδ_pos : 0 < δ := hu_pos.trans hδL
  have hconv := strictConvexOn_log_one_add_mul_exp hc
  have hsec := hconv.secant_strict_mono (Set.mem_univ 0) (Set.mem_univ u) (Set.mem_univ δ)
    hu_pos.ne' hδ_pos.ne' hδL
  have h0 : Real.log (1 + c * Real.exp 0) = Real.log (1 + c) := by simp
  have hu_eq : Real.log (1 + c * Real.exp u) - Real.log (1 + c) =
      Real.log ((1 + c * L) / (1 + c)) := by
    rw [Real.exp_log hL_pos, ← Real.log_div (by positivity) (by positivity)]
  have hδ_eq : Real.log (1 + c * Real.exp δ) - Real.log (1 + c) =
      Real.log ((1 + c * Real.exp δ) / (1 + c)) :=
    (Real.log_div (by positivity) (by positivity)).symm
  rw [h0, sub_zero, sub_zero, hu_eq, hδ_eq] at hsec
  have hmul := mul_lt_mul_of_pos_right hsec hδ_pos
  rwa [div_mul_cancel₀ _ hδ_pos.ne'] at hmul

end Real

/-! ### Positive Reciprocal-Linear Operators on Orthant Boxes -/

namespace Metric

section ReciprocalLinear

variable {κ ι : Type*}

/-- Positive reciprocal-linear operator $T_{a, W}(x)_i = \frac{1}{a_i + \sum_k W_{i,k} x_k}$. -/
@[expose] noncomputable def reciprocalLinearMap [Fintype κ] (a : ι → ℝ) (W : ι → κ → ℝ)
    (x : κ → ℝ) : ι → ℝ :=
  fun i ↦ 1 / (a i + ∑ k, W i k * x k)

lemma reciprocalLinearMap_def [Fintype κ] (a : ι → ℝ) (W : ι → κ → ℝ) (x : κ → ℝ) :
    reciprocalLinearMap a W x = fun i ↦ 1 / (a i + ∑ k, W i k * x k) :=
  rfl

@[simp, grind =]
lemma reciprocalLinearMap_apply [Fintype κ] (a : ι → ℝ) (W : ι → κ → ℝ) (x : κ → ℝ) (i : ι) :
    reciprocalLinearMap a W x i = 1 / (a i + ∑ k, W i k * x k) :=
  rfl

private lemma sum_mul_le_const_mul_sum [Fintype κ] {w u v : κ → ℝ} {c : ℝ}
    (hw : ∀ k, 0 ≤ w k) (huv : ∀ k, u k ≤ c * v k) :
    ∑ k, w k * u k ≤ c * ∑ k, w k * v k := by
  calc
    ∑ k, w k * u k ≤ ∑ k, w k * (c * v k) :=
      Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (huv k) (hw k)
    _ = c * ∑ k, w k * v k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

private lemma sum_mul_le_mul_sum_of_le [Fintype κ] {w x : κ → ℝ} {U : ℝ}
    (hw : ∀ k, 0 ≤ w k) (hx : ∀ k, x k ≤ U) :
    ∑ k, w k * x k ≤ U * ∑ k, w k := by
  simpa using
    sum_mul_le_const_mul_sum hw (v := fun _ ↦ (1 : ℝ)) (c := U) (fun k ↦ by simpa using hx k)

private lemma reciprocalLinearMap_mem_posOrthant_of_nonneg [Fintype κ]
    {a : ι → ℝ} {W : ι → κ → ℝ} (ha : ∀ i, 0 < a i) (hW : ∀ i k, 0 ≤ W i k)
    {x : κ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    reciprocalLinearMap a W x ∈ PosOrthant ι := by
  intro i
  rw [reciprocalLinearMap_apply]
  have hsum : 0 ≤ ∑ k, W i k * x k :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW i k) (hx k)
  exact one_div_pos.mpr (add_pos_of_pos_of_nonneg (ha i) hsum)

/-- If $a_i > 0$ and $W_{i,k} \ge 0$ for all $i, k$, then `Metric.reciprocalLinearMap a W` maps
`Metric.PosOrthant κ` into `Metric.PosOrthant ι`. -/
theorem reciprocalLinearMap_mem_posOrthant [Fintype κ]
    {a : ι → ℝ} {W : ι → κ → ℝ} (ha : ∀ i, 0 < a i) (hW : ∀ i k, 0 ≤ W i k)
    {x : κ → ℝ} (hx : x ∈ PosOrthant κ) :
    reciprocalLinearMap a W x ∈ PosOrthant ι :=
  reciprocalLinearMap_mem_posOrthant_of_nonneg ha hW fun k ↦ (hx k).le

private lemma log_reciprocalLinearMap_ratio_le [Fintype κ]
    {L U : ℝ} (hL : 0 < L) (hLU : L < U)
    {a : ι → ℝ} {W : ι → κ → ℝ} (ha : ∀ i, 0 < a i) (hW : ∀ i k, 0 ≤ W i k)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ∀ x ∈ piIccBox κ L U, (∑ k, W i k * x k) / a i ≤ C)
    {u v : κ → ℝ} (hu : u ∈ piIccBox κ L U) (hv : v ∈ piIccBox κ L U) (i : ι) :
    Real.log (reciprocalLinearMap a W v i / reciprocalLinearMap a W u i) ≤
      Real.mobiusLogFactor (U / L) C * thompsonDist u v := by
  have hu_pos : u ∈ PosOrthant κ := piIccBox_subset_posOrthant hL hu
  have hv_pos : v ∈ PosOrthant κ := piIccBox_subset_posOrthant hL hv
  set δ : ℝ := thompsonDist u v
  have hδ0 : 0 ≤ δ := thompsonDist_nonneg hu_pos hv_pos
  have hδL : δ ≤ Real.log (U / L) :=
    thompsonDist_le_log_div_of_mem_piIccBox hL hLU.le hu hv
  have hmul_exp : ∀ k, u k ≤ Real.exp δ * v k := fun k ↦
    ((thompsonDist_le_iff_exp_mul hu_pos hv_pos hδ0).mp le_rfl k).2
  set Su : ℝ := ∑ k, W i k * u k
  set Sv : ℝ := ∑ k, W i k * v k
  have hSu_nn : 0 ≤ Su := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW i k) (hu_pos k).le
  have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW i k) (hv_pos k).le
  have hSu_le : Su ≤ Real.exp δ * Sv := sum_mul_le_const_mul_sum (hW i) hmul_exp
  have hai : 0 < a i := ha i
  set c : ℝ := Sv / a i
  have hc0 : 0 ≤ c := div_nonneg hSv_nn hai.le
  have hcC : c ≤ C := hbound i v hv
  have hratio_eq :
      reciprocalLinearMap a W v i / reciprocalLinearMap a W u i = (a i + Su) / (a i + Sv) := by
    change (1 / (a i + Sv)) / (1 / (a i + Su)) = (a i + Su) / (a i + Sv)
    field_simp
  have hratio_pos : 0 < (a i + Su) / (a i + Sv) :=
    div_pos (add_pos_of_pos_of_nonneg hai hSu_nn) (add_pos_of_pos_of_nonneg hai hSv_nn)
  have hstep1 : (a i + Su) / (a i + Sv) ≤ (1 + c * Real.exp δ) / (1 + c) := by
    rw [div_le_div_iff₀ (add_pos_of_pos_of_nonneg hai hSv_nn) (by linarith)]
    have h1 : (a i + Su) * (1 + c) = a i + Su + c * a i + c * Su := by ring
    have h2 : (1 + c * Real.exp δ) * (a i + Sv) =
        a i + Sv + c * Real.exp δ * a i + c * Real.exp δ * Sv := by ring
    have hca : c * a i = Sv := div_mul_cancel₀ Sv hai.ne'
    have hSu_le' : Su ≤ c * Real.exp δ * a i := by
      have htmp : c * Real.exp δ * a i = Real.exp δ * (c * a i) := by ring
      rw [htmp, hca]
      exact hSu_le
    have hcSu_le : c * Su ≤ c * Real.exp δ * Sv := by
      have htmp : c * Real.exp δ * Sv = c * (Real.exp δ * Sv) := by ring
      rw [htmp]
      exact mul_le_mul_of_nonneg_left hSu_le hc0
    linarith [h1, h2, hca, hSu_le', hcSu_le]
  have hstep2 : (1 + c * Real.exp δ) / (1 + c) ≤ (1 + C * Real.exp δ) / (1 + C) := by
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    have hdiff :
        (1 + C * Real.exp δ) * (1 + c) - (1 + c * Real.exp δ) * (1 + C) =
          (Real.exp δ - 1) * (C - c) := by ring
    have hnonneg : 0 ≤ (Real.exp δ - 1) * (C - c) :=
      mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ0)) (sub_nonneg.mpr hcC)
    linarith [hdiff, hnonneg]
  rw [hratio_eq]
  have hlog_le : Real.log ((a i + Su) / (a i + Sv)) ≤ Real.log ((1 + C * Real.exp δ) / (1 + C)) :=
    Real.log_le_log hratio_pos (hstep1.trans hstep2)
  have hUL : 1 < U / L := (one_lt_div hL).mpr hLU
  exact hlog_le.trans (Real.log_one_add_mul_exp_div_le hUL hC hδ0 hδL)

/-- Thompson-metric contraction bound for positive reciprocal-linear operators on closed orthant
boxes: for $0 < L < U$, $a_i > 0$, $W_{i,k} \ge 0$, and $C \ge 0$ bounding
$(\sum_k W_{i,k} x_k) / a_i \le C$ on `Metric.piIccBox κ L U`,
$d_T(T_{a, W}(x), T_{a, W}(z)) \le \mathrm{mobiusLogFactor}\;(U / L)\;C \cdot d_T(x, z)$ for all
$x, z \in \mathrm{piIccBox}\;\kappa\;L\;U$. -/
theorem thompsonDist_reciprocalLinearMap_le [Fintype κ] [Finite ι]
    {L U : ℝ} (hL : 0 < L) (hLU : L < U)
    {a : ι → ℝ} {W : ι → κ → ℝ} (ha : ∀ i, 0 < a i) (hW : ∀ i k, 0 ≤ W i k)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i, ∀ x ∈ piIccBox κ L U, (∑ k, W i k * x k) / a i ≤ C)
    {x z : κ → ℝ} (hx : x ∈ piIccBox κ L U) (hz : z ∈ piIccBox κ L U) :
    thompsonDist (reciprocalLinearMap a W x) (reciprocalLinearMap a W z) ≤
      Real.mobiusLogFactor (U / L) C * thompsonDist x z := by
  have hx_pos : x ∈ PosOrthant κ := piIccBox_subset_posOrthant hL hx
  have hz_pos : z ∈ PosOrthant κ := piIccBox_subset_posOrthant hL hz
  have hTx_pos : reciprocalLinearMap a W x ∈ PosOrthant ι :=
    reciprocalLinearMap_mem_posOrthant ha hW hx_pos
  have hTz_pos : reciprocalLinearMap a W z ∈ PosOrthant ι :=
    reciprocalLinearMap_mem_posOrthant ha hW hz_pos
  have hUL : 1 < U / L := (one_lt_div hL).mpr hLU
  have hmob_nn : 0 ≤ Real.mobiusLogFactor (U / L) C :=
    Real.mobiusLogFactor_nonneg hUL.le hC
  have hr : 0 ≤ Real.mobiusLogFactor (U / L) C * thompsonDist x z :=
    mul_nonneg hmob_nn (thompsonDist_nonneg hx_pos hz_pos)
  rw [thompsonDist_le_iff hTx_pos hTz_pos hr]
  intro i
  have hhi :
      Real.log (reciprocalLinearMap a W x i / reciprocalLinearMap a W z i) ≤
        Real.mobiusLogFactor (U / L) C * thompsonDist x z := by
    rw [thompsonDist_comm x z]
    exact log_reciprocalLinearMap_ratio_le hL hLU ha hW hC hbound hz hx i
  have hlo :
      -(Real.mobiusLogFactor (U / L) C * thompsonDist x z) ≤
        Real.log (reciprocalLinearMap a W x i / reciprocalLinearMap a W z i) := by
    have hrev := log_reciprocalLinearMap_ratio_le hL hLU ha hW hC hbound hx hz i
    rw [← inv_div, Real.log_inv] at hrev
    linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Global fixed-point uniqueness and convergence of positive reciprocal-linear self-maps
$T_{a, W}(x)_i = \frac{1}{a_i + \sum_k W_{i,k} x_k}$ on `Metric.PosOrthant ι` for finite $\iota$,
via two-step absorption into a closed coordinate box. -/
theorem existsUnique_isFixedPt_reciprocalLinearMap [Fintype ι]
    {a : ι → ℝ} {W : ι → ι → ℝ} (ha : ∀ i, 0 < a i) (hW : ∀ i k, 0 ≤ W i k) :
    ∃! x_star ∈ PosOrthant ι, reciprocalLinearMap a W x_star = x_star ∧
      ∀ x₀ ∈ PosOrthant ι,
        Tendsto (fun n ↦ (reciprocalLinearMap a W)^[n] x₀) atTop (𝓝 x_star) ∧
        Tendsto (fun n ↦ thompsonDist ((reciprocalLinearMap a W)^[n] x₀) x_star) atTop (𝓝 0) := by
  by_cases hne : Nonempty ι
  · -- Step 1: Construct an invariant, two-step absorbing box `K = [L, U]^ι` with `0 < L < U`.
    let U : ℝ := 2 * Finset.univ.sup' Finset.univ_nonempty (fun i ↦ 1 / a i)
    have hU_ge : ∀ i, 2 / a i ≤ U := fun i ↦ by
      have hle := Finset.le_sup' (f := fun j ↦ 1 / a j) (Finset.mem_univ i)
      calc
        2 / a i = 2 * (1 / a i) := by ring
        _ ≤ U := mul_le_mul_of_nonneg_left hle (by norm_num)
    have hU_pos : 0 < U := by
      obtain ⟨i₀⟩ := hne
      exact lt_of_lt_of_le (div_pos (by norm_num) (ha i₀)) (hU_ge i₀)
    let L : ℝ := (1 / 2) *
      Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 / (a i + U * ∑ k, W i k))
    have hden_pos : ∀ i, 0 < a i + U * ∑ k, W i k := fun i ↦
      add_pos_of_pos_of_nonneg (ha i)
        (mul_nonneg hU_pos.le (Finset.sum_nonneg fun k _ ↦ hW i k))
    have hL_pos : 0 < L := by
      have hinf_pos :
          0 < Finset.univ.inf' Finset.univ_nonempty (fun i ↦ 1 / (a i + U * ∑ k, W i k)) :=
        (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ one_div_pos.mpr (hden_pos i)
      exact mul_pos (by norm_num) hinf_pos
    have hL_le : ∀ i, L ≤ (1 / 2) * (1 / (a i + U * ∑ k, W i k)) := fun i ↦
      mul_le_mul_of_nonneg_left
        (Finset.inf'_le (f := fun j ↦ 1 / (a j + U * ∑ k, W j k)) (Finset.mem_univ i))
        (by norm_num)
    have hLU : L < U := by
      obtain ⟨i₀⟩ := hne
      have h1 : (1 / 2) * (1 / (a i₀ + U * ∑ k, W i₀ k)) ≤ (1 / 2) * (1 / a i₀) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact one_div_le_one_div_of_le (ha i₀)
          (le_add_of_nonneg_right (mul_nonneg hU_pos.le (Finset.sum_nonneg fun k _ ↦ hW i₀ k)))
      have h2 : (1 / 2) * (1 / a i₀) < 2 / a i₀ := by
        have hai₀ : 0 < a i₀ := ha i₀
        rw [show (1 / 2 : ℝ) * (1 / a i₀) = (1 / 2) / a i₀ by ring]
        exact div_lt_div_of_pos_right (by norm_num) hai₀
      exact (hL_le i₀).trans_lt (h1.trans_lt (h2.trans_le (hU_ge i₀)))
    let K : Set (ι → ℝ) := piIccBox ι L U
    let P : (ι → ℝ) → (ι → ℝ) := reciprocalLinearMap a W
    have hK_ne : K.Nonempty := nonempty_piIccBox hLU.le
    have hK_cl : IsClosed K := isClosed_piIccBox L U
    have hK_sub : K ⊆ PosOrthant ι := piIccBox_subset_posOrthant hL_pos
    -- Step 2: Prove invariance `P(K) ⊆ K` and two-step absorption `P^[2](PosOrthant ι) ⊆ K`.
    have hP_pos : MapsTo P (PosOrthant ι) (PosOrthant ι) :=
      fun _ hx ↦ reciprocalLinearMap_mem_posOrthant ha hW hx
    have hP_upper : ∀ y ∈ PosOrthant ι, ∀ i, P y i ≤ U := by
      intro y hy i
      have hsum_nn : 0 ≤ ∑ k, W i k * y k :=
        Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW i k) (hy k).le
      have h1 : P y i ≤ 1 / a i := by
        dsimp only [P]
        rw [reciprocalLinearMap_apply]
        exact one_div_le_one_div_of_le (ha i) (le_add_of_nonneg_right hsum_nn)
      have h2 : 1 / a i ≤ 2 / a i := div_le_div_of_nonneg_right (by norm_num) (ha i).le
      exact h1.trans (h2.trans (hU_ge i))
    have hP_mem_of_le_U : ∀ y ∈ PosOrthant ι, (∀ k, y k ≤ U) → P y ∈ K := by
      intro y hy hyU
      rw [mem_piIccBox_iff]
      intro i
      refine ⟨?_, hP_upper y hy i⟩
      have hsum_le : ∑ k, W i k * y k ≤ U * ∑ k, W i k :=
        sum_mul_le_mul_sum_of_le (hW i) hyU
      have h1 : (1 / 2) * (1 / (a i + U * ∑ k, W i k)) ≤ 1 / (a i + U * ∑ k, W i k) := by
        have hpos := one_div_pos.mpr (hden_pos i)
        linarith
      have h2 : 1 / (a i + U * ∑ k, W i k) ≤ P y i := by
        dsimp only [P]
        rw [reciprocalLinearMap_apply]
        exact one_div_le_one_div_of_le (add_pos_of_pos_of_nonneg (ha i)
          (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hW i k) (hy k).le)) (by linarith)
      exact (hL_le i).trans (h1.trans h2)
    have hP_maps : MapsTo P K K := fun x hx ↦
      hP_mem_of_le_U x (hK_sub hx) fun k ↦ ((mem_piIccBox_iff.mp hx) k).2
    have hP_absorb : ∃ m : ℕ, MapsTo (P^[m]) (PosOrthant ι) K := by
      refine ⟨2, fun x hx ↦ ?_⟩
      rw [Function.iterate_succ_apply', Function.iterate_one]
      exact hP_mem_of_le_U (P x) (hP_pos hx) (hP_upper x hx)
    -- Step 3: Establish the Williams–Lau Thompson contraction bound on `K`.
    let C : ℝ := max 0 (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (U * ∑ k, W i k) / a i))
    have hC : 0 ≤ C := le_max_left _ _
    have hbound : ∀ i, ∀ x ∈ K, (∑ k, W i k * x k) / a i ≤ C := by
      intro i x hx
      have hsum_le : ∑ k, W i k * x k ≤ U * ∑ k, W i k :=
        sum_mul_le_mul_sum_of_le (hW i) fun k ↦ ((mem_piIccBox_iff.mp hx) k).2
      have hdiv_le : (∑ k, W i k * x k) / a i ≤ (U * ∑ k, W i k) / a i :=
        div_le_div_of_nonneg_right hsum_le (ha i).le
      exact hdiv_le.trans ((Finset.le_sup' (f := fun j ↦ (U * ∑ k, W j k) / a j)
        (Finset.mem_univ i)).trans (le_max_right _ _))
    let c : ℝ := Real.mobiusLogFactor (U / L) C
    have hUL : 1 < U / L := (one_lt_div hL_pos).mpr hLU
    have hc_mem : c ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨Real.mobiusLogFactor_nonneg hUL.le hC, Real.mobiusLogFactor_lt_one hUL hC⟩
    have hcontract : ∀ x ∈ K, ∀ z ∈ K, thompsonDist (P x) (P z) ≤ c * thompsonDist x z :=
      fun x hx z hz ↦ thompsonDist_reciprocalLinearMap_le hL_pos hLU ha hW hC hbound hx hz
    -- Step 4: Apply eventual Thompson contraction; handle empty `ι` separately.
    obtain ⟨x_star, ⟨hx_pos, hx_fix, _, huniq_pos, hconv_pos, _⟩, _⟩ :=
      existsUnique_isFixedPt_of_thompson_eventually_contraction
        hK_ne hK_cl hK_sub hP_maps hc_mem hcontract hP_pos hP_absorb
    exact ⟨x_star, ⟨hx_pos, hx_fix, hconv_pos⟩,
      fun y ⟨hy_pos, hy_fix, _⟩ ↦ huniq_pos y hy_pos hy_fix⟩
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    refine ⟨1, ⟨one_mem_posOrthant, Subsingleton.elim _ _, fun x₀ _ ↦ ?_⟩,
      fun y _ ↦ Subsingleton.elim y 1⟩
    have hiter : ∀ n : ℕ, (reciprocalLinearMap a W)^[n] x₀ = 1 :=
      fun n ↦ Subsingleton.elim _ _
    simp only [hiter, thompsonDist_self one_mem_posOrthant]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩

end ReciprocalLinear

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Positive Williams–Lau witness on `Fin 2`: for $a = (2, 2)$ and the swap matrix
$W = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$, `Metric.reciprocalLinearMap a W` contracts
`Metric.thompsonDist` on `piIccBox (Fin 2) (1 / 3) (1 / 2)` with exact Williams–Lau factor
`Real.mobiusLogFactor (3 / 2) (1 / 4) = Real.log (11 / 10) / Real.log (3 / 2) < 1`, and converges
globally on `Metric.PosOrthant (Fin 2)` to a unique fixed point. -/
theorem reciprocalLinearMap_finTwo_witness :
    let a : Fin 2 → ℝ := ![2, 2]
    let W : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then 0 else 1
    let K : Set (Fin 2 → ℝ) := piIccBox (Fin 2) (1 / 3) (1 / 2)
    Real.mobiusLogFactor (3 / 2) (1 / 4) = Real.log (11 / 10) / Real.log (3 / 2) ∧
      Real.mobiusLogFactor (3 / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ x ∈ K, ∀ z ∈ K,
        thompsonDist (reciprocalLinearMap a W x) (reciprocalLinearMap a W z) ≤
          Real.mobiusLogFactor (3 / 2) (1 / 4) * thompsonDist x z) ∧
      (∃! x_star ∈ PosOrthant (Fin 2), reciprocalLinearMap a W x_star = x_star ∧
        ∀ x₀ ∈ PosOrthant (Fin 2),
          Tendsto (fun n ↦ (reciprocalLinearMap a W)^[n] x₀) atTop (𝓝 x_star) ∧
          Tendsto (fun n ↦ thompsonDist ((reciprocalLinearMap a W)^[n] x₀) x_star)
            atTop (𝓝 0)) := by
  intro a W K
  have hval : Real.mobiusLogFactor (3 / 2) (1 / 4) = Real.log (11 / 10) / Real.log (3 / 2) := by
    rw [Real.mobiusLogFactor_def]
    norm_num
  have hmem : Real.mobiusLogFactor (3 / 2) (1 / 4) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨Real.mobiusLogFactor_pos (by norm_num) (by norm_num),
      Real.mobiusLogFactor_lt_one (by norm_num) (by norm_num)⟩
  have ha : ∀ i : Fin 2, 0 < a i := fun i ↦ by fin_cases i <;> norm_num [a]
  have hW : ∀ i j : Fin 2, 0 ≤ W i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [W]
  have hbound : ∀ i : Fin 2, ∀ x ∈ K, (∑ k : Fin 2, W i k * x k) / a i ≤ (1 / 4 : ℝ) := by
    intro i x hx
    have hx0 := (mem_piIccBox_iff.mp hx) 0
    have hx1 := (mem_piIccBox_iff.mp hx) 1
    fin_cases i
    · simp only [Fin.sum_univ_two, W, a]
      norm_num
      linarith [hx1.2]
    · simp only [Fin.sum_univ_two, W, a]
      norm_num
      linarith [hx0.2]
  have hcontract : ∀ x ∈ K, ∀ z ∈ K,
      thompsonDist (reciprocalLinearMap a W x) (reciprocalLinearMap a W z) ≤
        Real.mobiusLogFactor (3 / 2) (1 / 4) * thompsonDist x z := by
    intro x hx z hz
    have hdiv : ((1 / 2 : ℝ) / (1 / 3 : ℝ)) = 3 / 2 := by norm_num
    have hle := thompsonDist_reciprocalLinearMap_le (L := 1 / 3) (U := 1 / 2)
      (by norm_num) (by norm_num) ha hW (by norm_num) hbound hx hz
    rwa [hdiv] at hle
  exact ⟨hval, hmem, hcontract, existsUnique_isFixedPt_reciprocalLinearMap ha hW⟩

/-- Concrete negative witness for `Real.log_one_add_mul_exp_div_le`: at $L = 2 > 1$, $c = 1 > 0$,
and $\delta = \log 4 > \log 2 > 0$, all hypotheses of `Real.log_one_add_mul_exp_div_le` except
$\delta \le \log L$ hold, `Real.mobiusLogFactor 2 1 ∈ Set.Ioo 0 1`, and yet
$\mathrm{mobiusLogFactor}\;2\;1 \cdot \log 4 = \log(9 / 4) < \log(5 / 2) =
\log\frac{1 + 1 \cdot e^{\log 4}}{1 + 1}$; hence the upper bound $\delta \le \log L$ cannot be
dropped. -/
theorem mobiusLogFactor_secant_gt_log_counterexample :
    (1 : ℝ) < 2 ∧ (0 : ℝ) ≤ 1 ∧ 0 ≤ Real.log 4 ∧ Real.log 2 < Real.log 4 ∧
      Real.mobiusLogFactor 2 1 ∈ Set.Ioo (0 : ℝ) 1 ∧
      Real.mobiusLogFactor 2 1 * Real.log 4 = Real.log (9 / 4) ∧
      Real.log ((1 + 1 * Real.exp (Real.log 4)) / (1 + 1)) = Real.log (5 / 2) ∧
      Real.mobiusLogFactor 2 1 * Real.log 4 <
        Real.log ((1 + 1 * Real.exp (Real.log 4)) / (1 + 1)) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt_log4 : Real.log 2 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have hlog4_eq : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hmul_eq : Real.mobiusLogFactor 2 1 * Real.log 4 = Real.log (9 / 4) := by
    rw [Real.mobiusLogFactor_def, hlog4_eq]
    have hdiv : Real.log ((1 + 1 * 2) / (1 + 1)) / Real.log 2 * (2 * Real.log 2) =
        2 * Real.log (3 / 2) := by
      have h32 : ((1 + 1 * 2 : ℝ) / (1 + 1)) = 3 / 2 := by norm_num
      rw [h32]
      field_simp [hlog2_pos.ne']
    rw [hdiv, show (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hlog_rhs : Real.log ((1 + 1 * Real.exp (Real.log 4)) / (1 + 1)) = Real.log (5 / 2) := by
    rw [Real.exp_log (by norm_num)]
    norm_num
  exact ⟨by norm_num, by norm_num, Real.log_nonneg (by norm_num), hlog2_lt_log4,
    ⟨Real.mobiusLogFactor_pos (by norm_num) (by norm_num),
      Real.mobiusLogFactor_lt_one (by norm_num) (by norm_num)⟩,
    hmul_eq, hlog_rhs,
    Real.mobiusLogFactor_mul_lt_log_one_add_mul_exp_div (by norm_num) (by norm_num)
      hlog2_lt_log4⟩

end Witnesses

end Metric

end
