module

public import PaperLib.Analysis.Vilenkin.AtomicDecomposition
public import PaperLib.Analysis.Vilenkin.MartingaleFourier
public import PaperLib.MeasureTheory.Function.LorentzSpace

import PaperLib.Analysis.Vilenkin.FejerKernelBound

/-!
# Weisz's Weak-Type $(H_{1/2}, L_{1/2, \infty})$ Theorem for Vilenkin Maximal Fejér Operators

Weak-type $(H_{1/2}(G_m), L_{1/2, \infty}(G_m))$ boundedness of the maximal Vilenkin martingale
Fejér operator $\sigma^* f = \sup_{n \in \mathbb{N}} |\sigma_n f|$ on bounded compact Vilenkin
groups $G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$ ($2 \le m_k \le B$): uniform single-atom
tail estimates via the disjoint single-jump / two-jump shell partition of $G_m \setminus I_N$ and
translated Fejér kernel tail bounds, followed by Weisz stopping-time atomic height splitting and
weak-Lorentz quasi-norm boundedness.

## Main declarations

* `VilenkinHarmonic.vilenkinAtomFejerConst`, `VilenkinHarmonic.vilenkinWeiszFejerConst`:
  explicit positive constants $C_1(B)$ and $C_{\mathrm{W}}(B)$ governing single simple
  $(1/2)$-atom tail decay and the global $(H_{1/2}, L_{1/2, \infty})$ bound on bounded Vilenkin
  groups.
* `VilenkinHarmonic.vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le_of_isSimpleVilenkinAtom`:
  uniform weak-$(1/2, \infty)$ superlevel bound
  $\mu(\{\sigma^* a > t\}) \le C_1(B)\,t^{-1/2}$ for every simple Vilenkin $(1/2)$-atom $a$ and
  $t > 0$.
* `VilenkinHarmonic.mul_vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le`,
  `VilenkinHarmonic.eLorentzNorm_vilenkinMartingaleFejerMax_le`,
  `VilenkinHarmonic.memLorentz_vilenkinMartingaleFejerMax`:
  Weisz's weak-type $(H_{1/2}(G_m), L_{1/2, \infty}(G_m))$ tail inequality, Lorentz $(1/2, \infty)$
  quasi-norm inequality $\|\sigma^* f\|_{L_{1/2, \infty}} \le C_{\mathrm{W}}(B)^2\,\|f\|_{H_{1/2}}$,
  and Lorentz space membership for every $f \in H_{1/2}(G_m)$.
* `VilenkinHarmonic.ternary_weisz_maximalFejer_check`:
  concrete non-vacuity benchmark on the ternary Vilenkin group $G_{(3, 3, \dots)}$ verifying
  mean-zero $(1/2)$-atom membership, $H_{1/2}$ membership, $L_{1/2, \infty}$ membership, explicit
  quasi-norm bound, and nontriviality of $\sigma^*$ on $\psi_1$.
-/

@[expose] public section

namespace VilenkinHarmonic

open MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Explicit Constants for Single-Atom and Global Weak-Type Bounds -/

/-- The explicit weak-$(1/2, \infty)$ constant $C_1(B)$ for simple Vilenkin $(1/2)$-atoms on a
bounded Vilenkin group with $m_k \le B$. -/
noncomputable def vilenkinAtomFejerConst (B : ℕ) : ℝ :=
  let cFej : ℝ := 9 / 4 * (B : ℝ) ^ 2 + 3 / 2
  let c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  cFej ^ (1 / 2 : ℝ) +
    (B : ℝ) * (c₀ * cFej) ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) +
    3 * (B : ℝ) ^ 2 * c₀ ^ (1 / 2 : ℝ)

/-- Unfolding equation for `vilenkinAtomFejerConst`. -/
theorem vilenkinAtomFejerConst_def (B : ℕ) : vilenkinAtomFejerConst B =
    (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) ^ (1 / 2 : ℝ) +
      (B : ℝ) * ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) *
        (9 / 4 * (B : ℝ) ^ 2 + 3 / 2)) ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) +
      3 * (B : ℝ) ^ 2 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) ^ (1 / 2 : ℝ) := rfl

/-- Uniform lower bound `1 ≤ vilenkinAtomFejerConst B` for every `B : ℕ`. -/
theorem one_le_vilenkinAtomFejerConst (B : ℕ) : 1 ≤ vilenkinAtomFejerConst B := by
  rw [vilenkinAtomFejerConst_def]
  have h24 : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have h1 : (1 : ℝ) ≤ (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) ^ (1 / 2 : ℝ) := by
    have hle : (1 : ℝ) ≤ 9 / 4 * (B : ℝ) ^ 2 + 3 / 2 := by
      have : (0 : ℝ) ≤ (B : ℝ) ^ 2 := sq_nonneg _; linarith
    simpa using Real.rpow_le_rpow zero_le_one hle (by positivity : (0 : ℝ) ≤ 1 / 2)
  have h2 : 0 ≤ (B : ℝ) * ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) *
      (9 / 4 * (B : ℝ) ^ 2 + 3 / 2)) ^ (1 / 4 : ℝ) / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) := by
    positivity
  have h3 : 0 ≤ 3 * (B : ℝ) ^ 2 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) ^ (1 / 2 : ℝ) := by positivity
  linarith

/-- Strict positivity of `vilenkinAtomFejerConst B` for every `B : ℕ`. -/
theorem vilenkinAtomFejerConst_pos (B : ℕ) : 0 < vilenkinAtomFejerConst B :=
  zero_lt_one.trans_le (one_le_vilenkinAtomFejerConst B)

/-- Weisz's weak-type $(H_{1/2}, L_{1/2, \infty})$ constant $C_{\mathrm{W}}(B)$ on bounded Vilenkin
groups with $m_k \le B$. -/
noncomputable def vilenkinWeiszFejerConst (B : ℕ) : ℝ :=
  (1 + 2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)) * vilenkinAtomFejerConst B *
    vilenkinAtomicConst (1 / 2) B ^ (1 / 2 : ℝ)

/-- Unfolding equation for `vilenkinWeiszFejerConst`. -/
theorem vilenkinWeiszFejerConst_def (B : ℕ) : vilenkinWeiszFejerConst B =
    (1 + 2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)) * vilenkinAtomFejerConst B *
      vilenkinAtomicConst (1 / 2) B ^ (1 / 2 : ℝ) := rfl

/-- Strict positivity of `vilenkinWeiszFejerConst B` for every `B : ℕ`. -/
theorem vilenkinWeiszFejerConst_pos (B : ℕ) : 0 < vilenkinWeiszFejerConst B := by
  rw [vilenkinWeiszFejerConst_def]
  have h2 : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hA := vilenkinAtomFejerConst_pos B
  have hAt := vilenkinAtomicConst_pos (by norm_num : (0 : ℝ) < 1 / 2) B
  positivity

/-! ### 2. Finite Geometric Modulus Sums and Shell Superlevel Helpers -/

private lemma sum_le_ofReal_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ≥0∞} {g : ι → ℝ}
    (hg : ∀ i ∈ s, 0 ≤ g i) (h : ∀ i ∈ s, f i ≤ ENNReal.ofReal (g i)) :
    ∑ i ∈ s, f i ≤ ENNReal.ofReal (∑ i ∈ s, g i) := by
  rw [ENNReal.ofReal_sum_of_nonneg hg]; exact Finset.sum_le_sum h

private lemma sum_range_half_pow_le_two (K : ℕ) :
    ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have heq : ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ (j + 1)) =
        (1 / 2 : ℝ) * ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ']
    rw [Finset.sum_range_succ', pow_zero, heq]; linarith

private lemma sum_inv_vilenkinModulus_le_two_div {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    (S : Finset ℕ) {L : ℝ} (hL : 0 < L) (hS : ∀ l ∈ S, L ≤ (vilenkinModulus m l : ℝ)) :
    ∑ l ∈ S, (vilenkinModulus m l : ℝ)⁻¹ ≤ 2 / L := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]; positivity
  · set l₀ := S.min' hne
    set K := S.max' hne - l₀ + 1
    have hterm : ∀ l ∈ S, (vilenkinModulus m l : ℝ)⁻¹ ≤
        (vilenkinModulus m l₀ : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ (l - l₀)) := fun l hl ↦ by
      have h2 : (2 : ℝ) ^ (l - l₀) * (vilenkinModulus m l₀ : ℝ) ≤ (vilenkinModulus m l : ℝ) := by
        exact_mod_cast two_pow_sub_mul_vilenkinModulus_le hm (Finset.min'_le S l hl)
      have hMl : (0 : ℝ) < (vilenkinModulus m l : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m l)
      have hMl₀ : (0 : ℝ) < (vilenkinModulus m l₀ : ℝ) :=
        Nat.cast_pos.mpr (vilenkinModulus_pos m l₀)
      rw [one_div, inv_pow, ← mul_inv, inv_le_inv₀ hMl (by positivity), mul_comm]; exact h2
    have himg : ∑ l ∈ S, ((1 / 2 : ℝ) ^ (l - l₀)) ≤ ∑ j ∈ Finset.range K, ((1 / 2 : ℝ) ^ j) := by
      rw [← Finset.sum_image (f := fun j ↦ (1 / 2 : ℝ) ^ j) (g := fun l ↦ l - l₀)
        (fun a ha b hb hab ↦ by
          dsimp only at hab
          have := Finset.min'_le S a ha; have := Finset.min'_le S b hb; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
        have := Finset.le_max' S l hl; exact Finset.mem_range.mpr (by omega))
        fun _ _ _ ↦ by positivity
    calc ∑ l ∈ S, (vilenkinModulus m l : ℝ)⁻¹
        ≤ ∑ l ∈ S, ((vilenkinModulus m l₀ : ℝ)⁻¹ * ((1 / 2 : ℝ) ^ (l - l₀))) :=
          Finset.sum_le_sum hterm
      _ = (vilenkinModulus m l₀ : ℝ)⁻¹ * ∑ l ∈ S, ((1 / 2 : ℝ) ^ (l - l₀)) := by
          rw [← Finset.mul_sum]
      _ ≤ (vilenkinModulus m l₀ : ℝ)⁻¹ * 2 := by
          gcongr; exact himg.trans (sum_range_half_pow_le_two K)
      _ ≤ L⁻¹ * 2 := by gcongr; exact hS l₀ (Finset.min'_mem S hne)
      _ = 2 / L := by ring

private lemma sum_vilenkinModulus_le_two_mul {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
    (S : Finset ℕ) {U : ℝ} (hU : 0 ≤ U) (hS : ∀ k ∈ S, (vilenkinModulus m k : ℝ) ≤ U) :
    ∑ k ∈ S, (vilenkinModulus m k : ℝ) ≤ 2 * U := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Finset.sum_empty]; positivity
  · set k₁ := S.max' hne
    have hterm : ∀ k ∈ S, (vilenkinModulus m k : ℝ) ≤
        (vilenkinModulus m k₁ : ℝ) * ((1 / 2 : ℝ) ^ (k₁ - k)) := fun k hk ↦ by
      have h2 : (2 : ℝ) ^ (k₁ - k) * (vilenkinModulus m k : ℝ) ≤ (vilenkinModulus m k₁ : ℝ) := by
        exact_mod_cast two_pow_sub_mul_vilenkinModulus_le hm (Finset.le_max' S k hk)
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have himg : ∑ k ∈ S, ((1 / 2 : ℝ) ^ (k₁ - k)) ≤
        ∑ j ∈ Finset.range (k₁ + 1), ((1 / 2 : ℝ) ^ j) := by
      rw [← Finset.sum_image (f := fun j ↦ (1 / 2 : ℝ) ^ j) (g := fun k ↦ k₁ - k)
        (fun a ha b hb hab ↦ by
          dsimp only at hab
          have := Finset.le_max' S a ha; have := Finset.le_max' S b hb; omega)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ by
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hj; exact Finset.mem_range.mpr (by omega))
        fun _ _ _ ↦ by positivity
    calc ∑ k ∈ S, (vilenkinModulus m k : ℝ)
        ≤ ∑ k ∈ S, ((vilenkinModulus m k₁ : ℝ) * ((1 / 2 : ℝ) ^ (k₁ - k))) :=
          Finset.sum_le_sum hterm
      _ = (vilenkinModulus m k₁ : ℝ) * ∑ k ∈ S, ((1 / 2 : ℝ) ^ (k₁ - k)) := by
          rw [← Finset.mul_sum]
      _ ≤ (vilenkinModulus m k₁ : ℝ) * 2 := by
          gcongr; exact himg.trans (sum_range_half_pow_le_two (k₁ + 1))
      _ ≤ U * 2 := by gcongr; exact hS k₁ (Finset.max'_mem S hne)
      _ = 2 * U := by ring

private lemma sum_range_rpow_quarter_sub_le (N : ℕ) :
    ∑ k ∈ Finset.range N, (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) ≤
      1 / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) := by
  set r : ℝ := (1 / 2 : ℝ) ^ (1 / 4 : ℝ)
  have h2pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) := by positivity
  have hsub : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hr_inv : r = ((2 : ℝ) ^ (1 / 4 : ℝ))⁻¹ := by
    dsimp only [r]; rw [one_div, Real.inv_rpow zero_le_two]
  induction N with
  | zero => positivity
  | succ N ih =>
    have hpull : ∑ k ∈ Finset.range N, r ^ (N + 1 - k) = r * ∑ k ∈ Finset.range N, r ^ (N - k) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkN := Finset.mem_range.mp hk
      rw [show N + 1 - k = (N - k) + 1 by omega, pow_succ']
    rw [Finset.sum_range_succ, Nat.add_sub_self_left, pow_one, hpull]
    calc r * ∑ k ∈ Finset.range N, r ^ (N - k) + r
        ≤ r * (1 / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1)) + r := by
          have : 0 ≤ r := by positivity
          gcongr
      _ = 1 / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) := by rw [hr_inv]; field_simp [h2pos.ne', hsub.ne']; ring

private lemma setLIntegral_indicator_one_le_ite {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ≥0∞} {J : Set α} (hJ : MeasurableSet J)
    {t U c : ℝ} (hpt : ∀ x ∈ J, F x ≤ ENNReal.ofReal U) (hμJ : μ J ≤ ENNReal.ofReal c) :
    ∫⁻ x in J, {y | ENNReal.ofReal t < F y}.indicator 1 x ∂μ ≤
      ENNReal.ofReal (if t < U then c else 0) := by
  classical
  split_ifs with hlt
  · refine (setLIntegral_mono' hJ fun x _ ↦
      Set.indicator_le_self' (fun _ _ ↦ zero_le) x).trans ?_
    simpa using hμJ
  · have hzero : EqOn ({y | ENNReal.ofReal t < F y}.indicator (1 : α → ℝ≥0∞)) 0 J :=
      fun x hx ↦ Set.indicator_of_notMem
        (not_lt.mpr ((hpt x hx).trans (ENNReal.ofReal_le_ofReal (not_lt.mp hlt)))) _
    rw [setLIntegral_congr_fun hJ hzero]; simp

private lemma setLIntegral_indicator_one_le_rpow {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : α → ℝ≥0∞} {J : Set α} (hJ : MeasurableSet J)
    {t U c p : ℝ} (ht : 0 < t) (hU : 0 ≤ U) (hc : 0 ≤ c) (hp : 0 ≤ p)
    (hpt : ∀ x ∈ J, F x ≤ ENNReal.ofReal U) (hμJ : μ J ≤ ENNReal.ofReal c) :
    ∫⁻ x in J, {y | ENNReal.ofReal t < F y}.indicator 1 x ∂μ ≤
      ENNReal.ofReal (c * (U / t) ^ p) := by
  classical
  refine (setLIntegral_indicator_one_le_ite hJ hpt hμJ).trans (ENNReal.ofReal_le_ofReal ?_)
  split_ifs with hlt
  · exact (mul_one c).symm.trans_le
      (mul_le_mul_of_nonneg_left (Real.one_le_rpow ((one_le_div ht).mpr hlt.le) hp) hc)
  · positivity

/-! ### 3. Step 1: Single Simple $(1/2)$-Atom Weak-Type Bound -/

private lemma norm_vilenkinFejerMean_le_mul_setIntegral_zeroInterval {m : ℕ → ℕ}
    [∀ k, NeZero (m k)] {N : ℕ} {a : VilenkinGroup m → ℂ}
    (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    (n : ℕ) (x : VilenkinGroup m) :
    ‖vilenkinFejerMean m n a x‖ ≤ (vilenkinModulus m N : ℝ) ^ 2 *
      ∫ u in vilenkinZeroInterval m N, ‖vilenkinFejerKernel m n (x - u)‖ ∂(vilenkinMeasure m) := by
  have hK : Integrable (fun u ↦ vilenkinFejerKernel m n (x - u)) (vilenkinMeasure m) :=
    ((measurePreserving_sub_left_vilenkinMeasure m x).integrable_comp
      (measurable_vilenkinFejerKernel m n).aestronglyMeasurable).mpr
      (integrable_vilenkinFejerKernel n)
  have hprod : Integrable (fun u ↦ a u * vilenkinFejerKernel m n (x - u)) (vilenkinMeasure m) :=
    (hK.norm.const_mul ((vilenkinModulus m N : ℝ) ^ 2)).mono'
      (ha_int.aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd u) (norm_nonneg _))
  rw [vilenkinFejerMean_eq_integral_fejerKernel n ha_int x,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ by rw [hsupp u hu, zero_mul],
    ← integral_const_mul]
  exact (norm_integral_le_integral_norm _).trans (setIntegral_mono_on hprod.norm.integrableOn
    (hK.norm.const_mul _).integrableOn (measurableSet_vilenkinZeroInterval m N) fun u _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbdd u) (norm_nonneg _))

private lemma fejerMax_le_on_singleJump {m : ℕ → ℕ} {B N k xk : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkN : k < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k)
    {a : VilenkinGroup m → ℂ} (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hmean : ∫ u in vilenkinZeroInterval m N, a u ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    {x : VilenkinGroup m} (hx : x ∈ vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k)) :
    (⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ) ≤
      ENNReal.ofReal ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) *
        (vilenkinModulus m N : ℝ) * (vilenkinModulus m k : ℝ)) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  refine iSup_le fun n ↦ ?_
  rcases le_or_gt n (vilenkinModulus m N) with hn | hn
  · rw [vilenkinZeroInterval_def] at hsupp hmean
    rw [vilenkinFejerMean_eq_zero_of_le_of_support_vilenkinInterval
      hn hsupp hmean x, eNorm_zero]; exact zero_le
  · rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) :=
      Nat.cast_pos.mpr (vilenkinModulus_pos m N)
    have htail := setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_singleJump
      hm hB hkN hxk_pos hxk_lt hx hn.le
    calc ‖vilenkinFejerMean m n a x‖
        ≤ (vilenkinModulus m N : ℝ) ^ 2 * ∫ u in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m n (x - u)‖ ∂(vilenkinMeasure m) :=
          norm_vilenkinFejerMean_le_mul_setIntegral_zeroInterval ha_int hsupp hbdd n x
      _ ≤ (vilenkinModulus m N : ℝ) ^ 2 *
            ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m k : ℝ) /
              (vilenkinModulus m N : ℝ)) := by gcongr
      _ = (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m N : ℝ) *
            (vilenkinModulus m k : ℝ) := by field_simp [hMN_pos.ne']

private lemma fejerMax_le_on_twoJump {m : ℕ → ℕ} {B N k l xk xl : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) (hkl : k < l) (hlN : l < N)
    (hxk_pos : 1 ≤ xk) (hxk_lt : xk < m k) (hxl_pos : 1 ≤ xl) (hxl_lt : xl < m l)
    {a : VilenkinGroup m → ℂ} (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hmean : ∫ u in vilenkinZeroInterval m N, a u ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    {x : VilenkinGroup m}
    (hx : x ∈ vilenkinInterval m (l + 1)
      ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l)) :
    (⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ) ≤
      ENNReal.ofReal ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) *
        (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ)) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  refine iSup_le fun n ↦ ?_
  rcases le_or_gt n (vilenkinModulus m N) with hn | hn
  · rw [vilenkinZeroInterval_def] at hsupp hmean
    rw [vilenkinFejerMean_eq_zero_of_le_of_support_vilenkinInterval
      hn hsupp hmean x, eNorm_zero]; exact zero_le
  · rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
    have hMN_pos : (0 : ℝ) < (vilenkinModulus m N : ℝ) :=
      Nat.cast_pos.mpr (vilenkinModulus_pos m N)
    have hn_pos : (0 : ℝ) < (n : ℝ) := hMN_pos.trans_le (by exact_mod_cast hn.le)
    have hMN_le_n : (vilenkinModulus m N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.le
    have htail := setIntegral_norm_vilenkinFejerKernel_sub_le_of_mem_twoJump
      hm hB hkl hlN hxk_pos hxk_lt hxl_pos hxl_lt hx hn.le
    calc ‖vilenkinFejerMean m n a x‖
        ≤ (vilenkinModulus m N : ℝ) ^ 2 * ∫ u in vilenkinZeroInterval m N,
            ‖vilenkinFejerKernel m n (x - u)‖ ∂(vilenkinMeasure m) :=
          norm_vilenkinFejerMean_le_mul_setIntegral_zeroInterval ha_int hsupp hbdd n x
      _ ≤ (vilenkinModulus m N : ℝ) ^ 2 *
            ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
              (vilenkinModulus m k : ℝ) / ((n : ℝ) * (vilenkinModulus m N : ℝ))) := by gcongr
      _ ≤ ((n : ℝ) * (vilenkinModulus m N : ℝ)) *
            ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
              (vilenkinModulus m k : ℝ) / ((n : ℝ) * (vilenkinModulus m N : ℝ))) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
      _ = (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) * (vilenkinModulus m l : ℝ) *
            (vilenkinModulus m k : ℝ) := mul_div_cancel₀ _ (mul_pos hn_pos hMN_pos).ne'

private lemma sum_twoJump_cutoff_le {m : ℕ → ℕ} {B N : ℕ}
    (hm : ∀ j, 2 ≤ m j) (hB : ∀ j, m j ≤ B) {t : ℝ} (ht : 0 < t) :
    let c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
    ∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
      (if t < c₀ * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ)
        then (2 * (vilenkinModulus m l : ℝ))⁻¹ else 0) ≤
      3 * (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
  classical
  intro c₀
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hB2 : 2 ≤ B := (hm 0).trans (hB 0)
  have hc₀ : 0 < c₀ := by dsimp only [c₀]; positivity
  set s : ℝ := (t / c₀) ^ (1 / 2 : ℝ)
  have hs : 0 < s := by positivity
  let fk : ℕ → ℝ := fun k ↦ ∑ l ∈ Finset.Ico (k + 1) N,
    if t < c₀ * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ)
      then (2 * (vilenkinModulus m l : ℝ))⁻¹ else 0
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N)
    (fun k ↦ (vilenkinModulus m k : ℝ) ≤ s) fk]
  have hlow : ∑ k ∈ (Finset.range N).filter (fun k ↦ (vilenkinModulus m k : ℝ) ≤ s), fk k ≤
      2 * c₀ ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    have hinner : ∀ k, fk k ≤ c₀ / t * (vilenkinModulus m k : ℝ) := fun k ↦ by
      have hMk : 0 < (vilenkinModulus m k : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m k)
      set Sl := (Finset.Ico (k + 1) N).filter
        (fun l ↦ t < c₀ * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ))
      dsimp only [fk]; rw [← Finset.sum_filter]
      change ∑ l ∈ Sl, (2 * (vilenkinModulus m l : ℝ))⁻¹ ≤ c₀ / t * (vilenkinModulus m k : ℝ)
      have hpull : ∑ l ∈ Sl, (2 * (vilenkinModulus m l : ℝ))⁻¹ =
          (1 / 2 : ℝ) * ∑ l ∈ Sl, (vilenkinModulus m l : ℝ)⁻¹ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull]
      have hgeom := sum_inv_vilenkinModulus_le_two_div hm Sl (div_pos ht (mul_pos hc₀ hMk))
        fun l hl ↦ by rw [div_le_iff₀ (mul_pos hc₀ hMk)]; linarith [(Finset.mem_filter.mp hl).2]
      calc (1 / 2 : ℝ) * ∑ l ∈ Sl, (vilenkinModulus m l : ℝ)⁻¹
          ≤ (1 / 2 : ℝ) * (2 / (t / (c₀ * (vilenkinModulus m k : ℝ)))) := by gcongr
        _ = c₀ / t * (vilenkinModulus m k : ℝ) := by field_simp [ht.ne', hc₀.ne', hMk.ne']
    set Sk_low := (Finset.range N).filter (fun k ↦ (vilenkinModulus m k : ℝ) ≤ s)
    have hsum_k := sum_vilenkinModulus_le_two_mul hm Sk_low hs.le
      fun k hk ↦ (Finset.mem_filter.mp hk).2
    refine (Finset.sum_le_sum fun k _ ↦ hinner k).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans_eq ?_
    dsimp only [s]; rw [Real.div_rpow ht.le hc₀.le]
    have hc₀_div : c₀ / c₀ ^ (1 / 2 : ℝ) = c₀ ^ (1 / 2 : ℝ) := by
      rw [div_eq_iff (by positivity), ← Real.rpow_add hc₀]; norm_num
    have ht_eq : t ^ (1 / 2 : ℝ) / t = t ^ (-(1 / 2 : ℝ)) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg_one t, ← Real.rpow_add ht]; norm_num
    calc c₀ / t * (2 * (t ^ (1 / 2 : ℝ) / c₀ ^ (1 / 2 : ℝ)))
        = 2 * (c₀ / c₀ ^ (1 / 2 : ℝ)) * (t ^ (1 / 2 : ℝ) / t) := by ring
      _ = _ := by rw [hc₀_div, ht_eq]
  have hhigh : ∑ k ∈ (Finset.range N).filter (fun k ↦ ¬(vilenkinModulus m k : ℝ) ≤ s), fk k ≤
      c₀ ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
    have hinner : ∀ k, fk k ≤ (1 / 2 : ℝ) * (vilenkinModulus m k : ℝ)⁻¹ := fun k ↦ by
      have hMk : 0 < (vilenkinModulus m k : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m k)
      have hle1 : fk k ≤ (1 / 2 : ℝ) * ∑ l ∈ Finset.Ico (k + 1) N,
          (vilenkinModulus m l : ℝ)⁻¹ := by
        dsimp only [fk]; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun l _ ↦ ?_
        split_ifs
        · exact le_of_eq (by ring)
        · positivity
      have hgeom := sum_inv_vilenkinModulus_le_two_div hm (Finset.Ico (k + 1) N)
        (mul_pos two_pos hMk) fun l hl ↦ by
          have h2 : 2 * vilenkinModulus m k ≤ vilenkinModulus m l :=
            (Nat.mul_le_mul_right _ (hm k)).trans ((vilenkinModulus_succ m k).symm.le.trans
              (vilenkinModulus_mono m (Finset.mem_Ico.mp hl).1))
          exact_mod_cast h2
      refine hle1.trans ((mul_le_mul_of_nonneg_left hgeom (by positivity)).trans_eq ?_)
      field_simp [hMk.ne']
    set Sk_hi := (Finset.range N).filter (fun k ↦ ¬(vilenkinModulus m k : ℝ) ≤ s)
    have hsum_k := sum_inv_vilenkinModulus_le_two_div hm Sk_hi hs
      fun k hk ↦ le_of_not_ge (Finset.mem_filter.mp hk).2
    refine (Finset.sum_le_sum fun k _ ↦ hinner k).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hsum_k (by positivity)).trans_eq ?_
    have hs_inv : (1 / 2 : ℝ) * (2 / s) = s⁻¹ := by field_simp [hs.ne']
    rw [hs_inv]; dsimp only [s]
    rw [Real.div_rpow ht.le hc₀.le, inv_div, div_eq_mul_inv, ← Real.rpow_neg ht.le]
  linarith

private lemma sum_twoJump_setLIntegral_le {m : ℕ → ℕ} {B N : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {a : VilenkinGroup m → ℂ} (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hmean : ∫ u in vilenkinZeroInterval m N, a u ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2) {t : ℝ} (ht : 0 < t) :
    let F : VilenkinGroup m → ℝ≥0∞ := fun x ↦ ⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ
    (∑ k ∈ Finset.range N, ∑ l ∈ Finset.Ico (k + 1) N,
      ∑ xk ∈ Finset.Ico 1 (m k), ∑ xl ∈ Finset.Ico 1 (m l),
        ∫⁻ x in vilenkinInterval m (l + 1)
          ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l),
          {y | ENNReal.ofReal t < F y}.indicator 1 x ∂(vilenkinMeasure m)) ≤
      ENNReal.ofReal (3 * (B : ℝ) ^ 2 *
        (11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
  classical
  intro F
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  set c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  let w : ℕ → ℕ → ℝ := fun k l ↦
    if t < c₀ * (vilenkinModulus m l : ℝ) * (vilenkinModulus m k : ℝ)
      then (2 * (vilenkinModulus m l : ℝ))⁻¹ else 0
  have hw_nn : ∀ k l, 0 ≤ w k l := fun _ _ ↦ by dsimp only [w]; split_ifs <;> positivity
  have hshell : ∀ k ∈ Finset.range N, ∀ l ∈ Finset.Ico (k + 1) N,
      ∀ xk ∈ Finset.Ico 1 (m k), ∀ xl ∈ Finset.Ico 1 (m l),
      ∫⁻ x in vilenkinInterval m (l + 1)
        ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l),
        {y | ENNReal.ofReal t < F y}.indicator 1 x ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal (w k l) := fun k _ l hl xk hxk xl hxl ↦ by
    have hMl_pos : 0 < (vilenkinModulus m l : ℝ) := Nat.cast_pos.mpr (vilenkinModulus_pos m l)
    have hmeas_le : vilenkinMeasure m (vilenkinInterval m (l + 1)
        ((xk : ℕ) • vilenkinBasisElem m k + (xl : ℕ) • vilenkinBasisElem m l)) ≤
        ENNReal.ofReal ((2 * (vilenkinModulus m l : ℝ))⁻¹) := by
      rw [vilenkinMeasure_vilenkinInterval, ENNReal.ofReal_inv_of_pos (mul_pos two_pos hMl_pos),
        ← Nat.cast_ofNat (R := ℝ), ← Nat.cast_mul, ENNReal.ofReal_natCast]
      exact ENNReal.inv_le_inv.mpr (Nat.cast_le.mpr
        (by rw [vilenkinModulus_succ]; exact Nat.mul_le_mul_right _ (hm l)))
    exact setLIntegral_indicator_one_le_ite (measurableSet_vilenkinInterval _ _ _)
      (fun x hx ↦ fejerMax_le_on_twoJump hm hB (Nat.lt_of_succ_le (Finset.mem_Ico.mp hl).1)
        (Finset.mem_Ico.mp hl).2 (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2
        (Finset.mem_Ico.mp hxl).1 (Finset.mem_Ico.mp hxl).2 ha_int hsupp hmean hbdd hx) hmeas_le
  refine (sum_le_ofReal_sum _ (fun k _ ↦ Finset.sum_nonneg fun l _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn k l) fun k hk ↦
    sum_le_ofReal_sum _ (fun l _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ hw_nn k l) fun l hl ↦
    sum_le_ofReal_sum _ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ hw_nn k l) fun xk hxk ↦
    sum_le_ofReal_sum _ (fun _ _ ↦ hw_nn k l) fun xl hxl ↦
      hshell k hk l hl xk hxk xl hxl).trans (ENNReal.ofReal_le_ofReal ?_)
  have hcard : ∀ k l, ∑ _xk ∈ Finset.Ico 1 (m k), ∑ _xl ∈ Finset.Ico 1 (m l), w k l ≤
      (B : ℝ) ^ 2 * w k l := fun k l ↦ by
    rw [Finset.sum_const, Finset.sum_const, Nat.card_Ico, Nat.card_Ico, nsmul_eq_mul,
      nsmul_eq_mul, ← mul_assoc]
    have hmk : ((m k - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le _ 1).trans (hB k)
    have hml : ((m l - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le _ 1).trans (hB l)
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul hmk hml (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans_eq (sq (B : ℝ)).symm)
      (hw_nn k l)
  refine (Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ hcard k l).trans ?_
  simp_rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (sum_twoJump_cutoff_le hm hB ht) (by positivity)).trans_eq
    (by ring)

private lemma sum_singleJump_setLIntegral_le {m : ℕ → ℕ} {B N : ℕ}
    (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {a : VilenkinGroup m → ℂ} (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hmean : ∫ u in vilenkinZeroInterval m N, a u ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2)
    {t : ℝ} (ht : 0 < t)
    (hMN_half : (vilenkinModulus m N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      (9 / 4 * (B : ℝ) ^ 2 + 3 / 2) ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) :
    let F : VilenkinGroup m → ℝ≥0∞ := fun x ↦ ⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ
    (∑ k ∈ Finset.range N, ∑ xk ∈ Finset.Ico 1 (m k),
      ∫⁻ x in vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k),
        {y | ENNReal.ofReal t < F y}.indicator 1 x ∂(vilenkinMeasure m)) ≤
      ENNReal.ofReal ((B : ℝ) * ((11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)) *
        (9 / 4 * (B : ℝ) ^ 2 + 3 / 2)) ^ (1 / 4 : ℝ) /
        ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) * t ^ (-(1 / 2 : ℝ))) := by
  intro F
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  set cFej : ℝ := 9 / 4 * (B : ℝ) ^ 2 + 3 / 2
  set c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  set MN : ℝ := (vilenkinModulus m N : ℝ)
  have hMN_pos : 0 < MN := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hcFej_pos : 0 < cFej := by positivity
  have hc₀_nn : 0 ≤ c₀ := by positivity
  let ws : ℕ → ℝ := fun k ↦ MN⁻¹ * ((c₀ * MN * (vilenkinModulus m k : ℝ) / t) ^ (1 / 4 : ℝ))
  have hws_nn : ∀ k, 0 ≤ ws k := fun _ ↦ by dsimp only [ws]; positivity
  have hshell : ∀ k ∈ Finset.range N, ∀ xk ∈ Finset.Ico 1 (m k),
      ∫⁻ x in vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k),
        {y | ENNReal.ofReal t < F y}.indicator 1 x ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal (ws k) := fun k hk xk hxk ↦ by
    have hmeas_eq : vilenkinMeasure m
        (vilenkinInterval m N ((xk : ℕ) • vilenkinBasisElem m k)) ≤ ENNReal.ofReal MN⁻¹ := by
      rw [vilenkinMeasure_vilenkinInterval, ENNReal.ofReal_inv_of_pos hMN_pos,
        ENNReal.ofReal_natCast]
    exact setLIntegral_indicator_one_le_rpow (measurableSet_vilenkinInterval _ _ _)
      ht (by positivity) (by positivity) (by positivity)
      (fun x hx ↦ fejerMax_le_on_singleJump hm hB (Finset.mem_range.mp hk)
        (Finset.mem_Ico.mp hxk).1 (Finset.mem_Ico.mp hxk).2 ha_int hsupp hmean hbdd hx) hmeas_eq
  refine (sum_le_ofReal_sum _ (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ hws_nn k) fun k hk ↦
    sum_le_ofReal_sum _ (fun _ _ ↦ hws_nn k) fun xk hxk ↦
      hshell k hk xk hxk).trans (ENNReal.ofReal_le_ofReal ?_)
  have hterm_k : ∀ k ∈ Finset.range N, ∑ _xk ∈ Finset.Ico 1 (m k), ws k ≤
      (B : ℝ) * c₀ ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * MN ^ (-(1 / 2 : ℝ)) *
        (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) := fun k hk ↦ by
    dsimp only [ws]; rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    have hmk : ((m k - 1 : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast (Nat.sub_le (m k) 1).trans (hB k)
    have hMk_le : (vilenkinModulus m k : ℝ) ≤ MN * ((1 / 2 : ℝ) ^ (N - k)) := by
      have h2 : (2 : ℝ) ^ (N - k) * (vilenkinModulus m k : ℝ) ≤ MN := by
        dsimp only [MN]; exact_mod_cast two_pow_sub_mul_vilenkinModulus_le hm
          (Finset.mem_range.mp hk).le
      rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]; linarith
    have hMN_4 : (MN ^ 2) ^ (1 / 4 : ℝ) = MN ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_two, ← Real.rpow_mul hMN_pos.le]; norm_num
    have h2_4 : ((1 / 2 : ℝ) ^ (N - k)) ^ (1 / 4 : ℝ) =
        (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) := by
      rw [← Real.rpow_natCast ((1 / 2 : ℝ)), ← Real.rpow_mul (by positivity),
        mul_comm ((N - k : ℕ) : ℝ), Real.rpow_mul (by positivity), Real.rpow_natCast]
    have hrpow_k : ((c₀ * MN * (vilenkinModulus m k : ℝ) / t) ^ (1 / 4 : ℝ)) ≤
        c₀ ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * MN ^ (1 / 2 : ℝ) *
          (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) := by
      calc (c₀ * MN * (vilenkinModulus m k : ℝ) / t) ^ (1 / 4 : ℝ)
          ≤ (c₀ * MN * (MN * ((1 / 2 : ℝ) ^ (N - k))) / t) ^ (1 / 4 : ℝ) := by gcongr
        _ = ((c₀ * (t⁻¹ * (MN ^ 2 * ((1 / 2 : ℝ) ^ (N - k)))))) ^ (1 / 4 : ℝ) := by congr 1; ring
        _ = _ := by
            rw [Real.mul_rpow hc₀_nn (by positivity), Real.mul_rpow (by positivity) (by positivity),
              Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow ht.le,
              ← Real.rpow_neg ht.le, hMN_4, h2_4]; ring
    have hMN_comb : MN⁻¹ * MN ^ (1 / 2 : ℝ) = MN ^ (-(1 / 2 : ℝ)) := by
      conv_lhs => rw [← Real.rpow_neg_one MN, ← Real.rpow_add hMN_pos]
      norm_num
    calc ((m k - 1 : ℕ) : ℝ) * (MN⁻¹ * ((c₀ * MN * (vilenkinModulus m k : ℝ) / t) ^ (1 / 4 : ℝ)))
        ≤ (B : ℝ) * (MN⁻¹ * (c₀ ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * MN ^ (1 / 2 : ℝ) *
            (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)))) := by gcongr
      _ = (B : ℝ) * c₀ ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) * (MN⁻¹ * MN ^ (1 / 2 : ℝ)) *
            (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) := by ring
      _ = _ := by rw [hMN_comb]
  have h24_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N, (((1 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ (N - k)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  refine (Finset.sum_le_sum hterm_k).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hMN_half (by positivity))
    (sum_range_rpow_quarter_sub_le N) hsum_nn (by positivity)).trans_eq ?_
  rw [Real.mul_rpow hc₀_nn hcFej_pos.le]
  have ht4 : t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ)) = t ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_add ht]; norm_num
  calc (B : ℝ) * c₀ ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) *
        (cFej ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ))) * (1 / ((2 : ℝ) ^ (1 / 4 : ℝ) - 1))
      = (B : ℝ) * (c₀ ^ (1 / 4 : ℝ) * cFej ^ (1 / 4 : ℝ)) /
          ((2 : ℝ) ^ (1 / 4 : ℝ) - 1) * (t ^ (-(1 / 4 : ℝ)) * t ^ (-(1 / 4 : ℝ))) := by ring
    _ = _ := by rw [ht4]

private lemma vilenkinMeasure_fejerMax_gt_le_of_zeroInterval_atom
    {m : ℕ → ℕ} {B N : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
    {a : VilenkinGroup m → ℂ} (ha_int : Integrable a (vilenkinMeasure m))
    (hsupp : ∀ u ∉ vilenkinZeroInterval m N, a u = 0)
    (hmean : ∫ u in vilenkinZeroInterval m N, a u ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ u, ‖a u‖ ≤ (vilenkinModulus m N : ℝ) ^ 2) {t : ℝ} (ht : 0 < t) :
    vilenkinMeasure m {x | ENNReal.ofReal t < ⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ} ≤
      ENNReal.ofReal (vilenkinAtomFejerConst B * t ^ (-(1 / 2 : ℝ))) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  set cFej : ℝ := 9 / 4 * (B : ℝ) ^ 2 + 3 / 2
  set c₀ : ℝ := 11 / 8 * (B : ℝ) ^ 2 + (B : ℝ)
  set MN : ℝ := (vilenkinModulus m N : ℝ)
  have hMN_pos : 0 < MN := Nat.cast_pos.mpr (vilenkinModulus_pos m N)
  have hcFej_pos : 0 < cFej := by positivity
  set F : VilenkinGroup m → ℝ≥0∞ := fun x ↦ ⨆ n : ℕ, ‖vilenkinFejerMean m n a x‖ₑ
  have hF_meas : Measurable F := .iSup fun n ↦ (measurable_vilenkinFejerMean m n a).eNorm
  have hF_top : ∀ x, F x ≤ ENNReal.ofReal (cFej * MN ^ 2) := fun x ↦ iSup_le fun n ↦ by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_vilenkinFejerMean_le_of_norm_le hm hB n ha_int hbdd x)
  rcases le_or_gt (cFej * MN ^ 2) t with ht_ge | ht_lt
  · have hempty : {x | ENNReal.ofReal t < F x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun x hx ↦ not_lt_of_ge ((hF_top x).trans (ENNReal.ofReal_le_ofReal ht_ge)) hx
    rw [hempty, measure_empty]; exact zero_le
  · have hMN_inv : MN⁻¹ ≤ cFej ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by
      have h1 : t ^ (1 / 2 : ℝ) ≤ cFej ^ (1 / 2 : ℝ) * MN := by
        refine (Real.rpow_le_rpow ht.le ht_lt.le (by positivity)).trans_eq ?_
        rw [Real.mul_rpow hcFej_pos.le (by positivity), ← Real.rpow_two,
          ← Real.rpow_mul hMN_pos.le]; norm_num
      have ht_cancel : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
        rw [← Real.rpow_add ht]; norm_num
      calc MN⁻¹ = MN⁻¹ * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by rw [ht_cancel, mul_one]
        _ ≤ MN⁻¹ * ((cFej ^ (1 / 2 : ℝ) * MN) * t ^ (-(1 / 2 : ℝ))) := by gcongr
        _ = cFej ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) := by field_simp [hMN_pos.ne']
    have hMN_half : MN ^ (-(1 / 2 : ℝ)) ≤ cFej ^ (1 / 4 : ℝ) * t ^ (-(1 / 4 : ℝ)) := by
      rw [Real.rpow_neg hMN_pos.le, ← Real.inv_rpow hMN_pos.le]
      refine (Real.rpow_le_rpow (by positivity) hMN_inv (by positivity)).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hcFej_pos.le, ← Real.rpow_mul ht.le]; norm_num
    set S : Set (VilenkinGroup m) := {x | ENNReal.ofReal t < F x}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hF_meas
    rw [← lintegral_indicator_one hS_meas,
      ← lintegral_add_compl _ (measurableSet_vilenkinZeroInterval m N),
      setLIntegral_compl_vilenkinZeroInterval_eq_sum]
    have h_on : ∫⁻ x in vilenkinZeroInterval m N, S.indicator 1 x ∂(vilenkinMeasure m) ≤
        ENNReal.ofReal (cFej ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) := by
      refine (setLIntegral_mono' (measurableSet_vilenkinZeroInterval m N) fun x _ ↦
        Set.indicator_le_self' (fun _ _ ↦ zero_le) x).trans ?_
      simp_rw [Pi.one_apply]
      rw [setLIntegral_one, vilenkinMeasure_vilenkinZeroInterval,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hMN_pos]
      exact ENNReal.ofReal_le_ofReal hMN_inv
    have h24_pos : 0 < (2 : ℝ) ^ (1 / 4 : ℝ) - 1 :=
      sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
    refine (add_le_add h_on (add_le_add
      (sum_twoJump_setLIntegral_le hm hB ha_int hsupp hmean hbdd ht)
      (sum_singleJump_setLIntegral_le hm hB ha_int hsupp hmean hbdd ht hMN_half))).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), vilenkinAtomFejerConst_def]
    congr 1; dsimp only [cFej, c₀]; ring

section BoundedVilenkin

variable {m : ℕ → ℕ} {B : ℕ} (hm : ∀ k, 2 ≤ m k) (hB : ∀ k, m k ≤ B)
include hm hB

/-- **Uniform weak-$(1/2, \infty)$ bound on simple Vilenkin $(1/2)$-atoms**:
for every simple $(1/2)$-atom `a` on a bounded Vilenkin group ($2 \le m_k \le B$) and every `t > 0`,
`vilenkinMeasure m {x | ENNReal.ofReal t < σ^* a(x)} ≤ C_1(B) * t ^ (-1 / 2)`. -/
theorem vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le_of_isSimpleVilenkinAtom
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleVilenkinAtom m (1 / 2) a)
    {t : ℝ} (ht : 0 < t) :
    vilenkinMeasure m {x | ENNReal.ofReal t <
        vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x} ≤
      ENNReal.ofReal (vilenkinAtomFejerConst B * t ^ (-(1 / 2 : ℝ))) := by
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨by have := hm k; omega⟩
  rcases (isSimpleVilenkinAtom_iff m (1 / 2) a).mp ha with ha_mz | rfl
  · obtain ⟨hma, N, z, hsupp, hmean, hbdd⟩ := (isMeanZeroVilenkinAtom_iff m (1 / 2) a).mp ha_mz
    obtain ⟨_, hsupp', hmean', hbdd'⟩ :=
      isMeanZeroVilenkinAtom_comp_add_of_support hma hsupp hmean hbdd
    have hbdd_sq : ∀ x, ‖a (x + z)‖ ≤ (vilenkinModulus m N : ℝ) ^ 2 := fun x ↦ by
      simpa [show (1 / (1 / 2 : ℝ)) = 2 by norm_num, Real.rpow_two] using hbdd' x
    set S' : Set (VilenkinGroup m) :=
      {y | ENNReal.ofReal t < ⨆ n : ℕ, ‖vilenkinFejerMean m n (fun u ↦ a (u + z)) y‖ₑ}
    have hS'_meas : MeasurableSet S' := measurableSet_lt measurable_const
      (.iSup fun n ↦ (measurable_vilenkinFejerMean m n _).eNorm)
    have hpre : {x | ENNReal.ofReal t <
          vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x} =
        (fun x ↦ -z + x) ⁻¹' S' := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, S',
        vilenkinMartingaleFejerMax_vilenkinIntervalAvg hm ha_mz.integrable x]
      have hshift : ∀ n, vilenkinFejerMean m n (fun u ↦ a (u + z)) (-z + x) =
          vilenkinFejerMean m n a x := fun n ↦ by
        rw [vilenkinFejerMean_comp_add_right n a z (-z + x)]; congr 1; abel
      simp_rw [hshift]
    rw [hpre, (measurePreserving_add_left_vilenkinMeasure m (-z)).measure_preimage
      hS'_meas.nullMeasurableSet]
    exact vilenkinMeasure_fejerMax_gt_le_of_zeroInterval_atom hm hB
      (ha_mz.comp_add_right z).integrable hsupp' hmean' hbdd_sq ht
  · simp_rw [vilenkinIntervalAvg_const]
    rcases le_or_gt 1 t with ht1 | ht1
    · have hempty : {x | ENNReal.ofReal t <
          vilenkinMartingaleFejerMax m (fun _ _ ↦ (1 : ℂ)) x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ not_lt_of_ge
          ((vilenkinMartingaleFejerMax_const_le hm 1 x).trans
            (by simpa using ENNReal.one_le_ofReal.mpr ht1)) hx
      rw [hempty, measure_empty]; exact zero_le
    · refine (prob_le_one : vilenkinMeasure m _ ≤ 1).trans ?_
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((mul_one (1 : ℝ)).symm.trans_le
        (mul_le_mul (one_le_vilenkinAtomFejerConst B)
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht ht1.le (by norm_num))
          zero_le_one (vilenkinAtomFejerConst_pos B).le))

/-! ### 4. Step 2: Atomic Height Splitting and Weak-Lorentz $(1/2, \infty)$ Boundedness -/

private lemma scaled_atom_measure_gt_le
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleVilenkinAtom m (1 / 2) a)
    (c : ℂ) {s : ℝ} (hs : 0 < s) :
    vilenkinMeasure m {x | ENNReal.ofReal s <
        ‖c‖ₑ * vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x} ≤
      ENNReal.ofReal (vilenkinAtomFejerConst B * s ^ (-(1 / 2 : ℝ)) * ‖c‖ ^ (1 / 2 : ℝ)) := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp [Real.zero_rpow]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc0
    have hset : {x | ENNReal.ofReal s <
          ‖c‖ₑ * vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x} =
        {x | ENNReal.ofReal (s / ‖c‖) <
          vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x} := by
      ext x; simp only [Set.mem_ofPred_eq, ← ofReal_norm]
      have hrew : ENNReal.ofReal s = ENNReal.ofReal ‖c‖ * ENNReal.ofReal (s / ‖c‖) := by
        rw [← ENNReal.ofReal_mul hc_pos.le, mul_div_cancel₀ _ hc_pos.ne']
      conv_lhs => rw [hrew]
      exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.mpr hc_pos).ne' ENNReal.ofReal_ne_top
    rw [hset]
    refine (vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le_of_isSimpleVilenkinAtom hm hB ha
      (div_pos hs hc_pos)).trans_eq ?_
    congr 1
    rw [Real.rpow_neg (div_pos hs hc_pos).le, Real.div_rpow hs.le hc_pos.le, inv_div,
      div_eq_mul_inv, ← Real.rpow_neg hs.le]; ring

private lemma lintegral_truncated_scaled_atom_le
    {a : VilenkinGroup m → ℂ} (ha : IsSimpleVilenkinAtom m (1 / 2) a)
    (c : ℂ) {t : ℝ} (ht : 0 < t) :
    let g : VilenkinGroup m → ℝ≥0∞ :=
      fun x ↦ ‖c‖ₑ * vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k a) x
    ∫⁻ x, {y | g y ≤ ENNReal.ofReal t}.indicator g x ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal (2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * vilenkinAtomFejerConst B *
        t ^ (1 / 2 : ℝ) * ‖c‖ ^ (1 / 2 : ℝ)) := by
  classical
  intro g
  have hC1_pos : 0 < vilenkinAtomFejerConst B := vilenkinAtomFejerConst_pos B
  have hg_meas : Measurable g := (measurable_vilenkinMartingaleFejerMax _ _).const_mul _
  let shell : ℕ → VilenkinGroup m → ℝ≥0∞ := fun r ↦
    {y | ENNReal.ofReal (t / (2 : ℝ) ^ (r + 1)) < g y}.indicator
      (fun _ ↦ ENNReal.ofReal (t / (2 : ℝ) ^ r))
  have hpt : ∀ x, {y | g y ≤ ENNReal.ofReal t}.indicator g x ≤ ∑' r : ℕ, shell r x := fun x ↦ by
    by_cases hx_le : g x ≤ ENNReal.ofReal t
    · rw [Set.indicator_of_mem hx_le]
      rcases eq_or_ne (g x) 0 with h0 | hne0
      · rw [h0]; exact zero_le
      · have hne_top : g x ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_le
        set v : ℝ := (g x).toReal
        have hv_pos : 0 < v := ENNReal.toReal_pos hne0 hne_top
        have hv_eq : ENNReal.ofReal v = g x := ENNReal.ofReal_toReal hne_top
        have hv_le_t : v ≤ t := by
          have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx_le
          rwa [ENNReal.toReal_ofReal ht.le] at this
        have hex : ∃ r : ℕ, t / (2 : ℝ) ^ (r + 1) < v := by
          refine ⟨⌈t / v⌉₊, ?_⟩
          have hpow : (⌈t / v⌉₊ : ℝ) < (2 : ℝ) ^ (⌈t / v⌉₊ + 1) := by
            have hcast : (⌈t / v⌉₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (⌈t / v⌉₊ + 1) := by
              exact_mod_cast Nat.lt_two_pow_self.le
            linarith
          rw [div_lt_iff₀ (by positivity), ← div_lt_iff₀' hv_pos]
          exact (Nat.le_ceil (t / v)).trans_lt hpow
        let r₀ : ℕ := Nat.find hex
        have hr₀_gt : t / (2 : ℝ) ^ (r₀ + 1) < v := Nat.find_spec hex
        have hr₀_le : v ≤ t / (2 : ℝ) ^ r₀ := by
          rcases eq_zero_or_pos r₀ with hr0 | hr_pos
          · rw [hr0, pow_zero, div_one]; exact hv_le_t
          · obtain ⟨k, hkr⟩ := Nat.exists_eq_succ_of_ne_zero hr_pos.ne'
            have hmin := Nat.find_min hex (hkr ▸ Nat.lt_succ_self k)
            rw [hkr]; exact not_lt.mp hmin
        refine (?_ : g x ≤ shell r₀ x).trans (le_tsum (fun r ↦ shell r x) r₀)
        dsimp only [shell]
        have hmem : ENNReal.ofReal (t / (2 : ℝ) ^ (r₀ + 1)) < g x := by
          rw [← hv_eq]; exact (ENNReal.ofReal_lt_ofReal_iff hv_pos).mpr hr₀_gt
        rw [Set.indicator_of_mem hmem, ← hv_eq]; exact ENNReal.ofReal_le_ofReal hr₀_le
    · rw [Set.indicator_of_notMem hx_le]; exact zero_le
  have hshell_meas : ∀ r : ℕ, Measurable (shell r) := fun r ↦
    measurable_const.indicator (measurableSet_lt measurable_const hg_meas)
  set s2 : ℝ := (2 : ℝ) ^ (1 / 2 : ℝ)
  have hs2_pos : 0 < s2 := by positivity
  have hs2_gt_one : 1 < s2 := Real.one_lt_rpow one_lt_two (by positivity)
  have hs2_sq : s2 ^ 2 = 2 := by
    dsimp only [s2]; rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]; norm_num
  have hterm_le : ∀ r : ℕ, ∫⁻ x, shell r x ∂(vilenkinMeasure m) ≤
      ENNReal.ofReal ((s2⁻¹) ^ r *
        (s2 * vilenkinAtomFejerConst B * t ^ (1 / 2 : ℝ) * ‖c‖ ^ (1 / 2 : ℝ))) := fun r ↦ by
    dsimp only [shell]; rw [lintegral_indicator_const (measurableSet_lt measurable_const hg_meas)]
    refine (mul_le_mul_right (scaled_atom_measure_gt_le hm hB ha c (by positivity)) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    have hpow2 : ∀ k : ℕ, (2 : ℝ) ^ k = s2 ^ (2 * k) := fun k ↦ by rw [← hs2_sq, ← pow_mul]
    have hrpow_den : ((2 : ℝ) ^ (r + 1)) ^ (1 / 2 : ℝ) = s2 ^ (r + 1) := by
      rw [hpow2 (r + 1), ← Real.rpow_natCast s2, ← Real.rpow_mul hs2_pos.le,
        show ((2 * (r + 1) : ℕ) : ℝ) * (1 / 2 : ℝ) = ((r + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    have ht_prod : t * t ^ (-(1 / 2 : ℝ)) = t ^ (1 / 2 : ℝ) := by
      nth_rw 1 [← Real.rpow_one t]; rw [← Real.rpow_add ht]; norm_num
    rw [Real.rpow_neg (by positivity), Real.div_rpow ht.le (by positivity), inv_div,
      hrpow_den, hpow2 r, pow_succ, two_mul, pow_add, inv_pow]
    calc t / (s2 ^ r * s2 ^ r) *
          (vilenkinAtomFejerConst B * (s2 ^ r * s2 / t ^ (1 / 2 : ℝ)) * ‖c‖ ^ (1 / 2 : ℝ))
        = (s2 ^ r)⁻¹ * (s2 * vilenkinAtomFejerConst B *
            (t * (t ^ (1 / 2 : ℝ))⁻¹) * ‖c‖ ^ (1 / 2 : ℝ)) := by
          field_simp [hs2_pos.ne', (pow_pos hs2_pos r).ne', (Real.rpow_pos_of_pos ht _).ne']
      _ = _ := by rw [← Real.rpow_neg ht.le, ht_prod]
  have hgeom_sum : Summable (fun r : ℕ ↦ (s2⁻¹) ^ r) :=
    summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs2_gt_one)
  have hgeom_tsum : ∑' r : ℕ, (s2⁻¹) ^ r = (1 - s2⁻¹)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hs2_gt_one)
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_tsum fun r ↦ (hshell_meas r).aemeasurable]
  refine (tsum_le_tsum hterm_le).trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hgeom_sum.mul_right _)]
  congr 1; rw [tsum_mul_right, hgeom_tsum]
  have h1inv : 1 - s2⁻¹ = (s2 - 1) / s2 := by field_simp [hs2_pos.ne']
  rw [h1inv, inv_div]
  calc s2 / (s2 - 1) * (s2 * vilenkinAtomFejerConst B * t ^ (1 / 2 : ℝ) * ‖c‖ ^ (1 / 2 : ℝ))
      = s2 ^ 2 / (s2 - 1) * vilenkinAtomFejerConst B * t ^ (1 / 2 : ℝ) * ‖c‖ ^ (1 / 2 : ℝ) := by
          ring
    _ = _ := by rw [hs2_sq]

/-- **Weisz's weak-type $(H_{1/2}, L_{1/2, \infty})$ tail inequality**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group ($2 \le m_k \le B$) and every
`t > 0`, `t ^ (1 / 2) * μ {x | t < σ^* f(x)} ≤ C_{\mathrm{W}}(B) * ‖f‖_{H_{1/2}} ^ (1 / 2)`. -/
theorem mul_vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f)
    {t : ℝ} (ht : 0 < t) :
    ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        vilenkinMeasure m {x | ENNReal.ofReal t < vilenkinMartingaleFejerMax m f x} ≤
      ENNReal.ofReal (vilenkinWeiszFejerConst B) *
        eVilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ) := by
  obtain ⟨a, μseq, ha, hμ, hμ_bound, hrep⟩ :=
    exists_isSimpleVilenkinAtom_tsum_of_memVilenkinHardy hm hB
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hf
  have hsub := vilenkinMartingaleFejerMax_le_tsum_of_isSimpleVilenkinAtom hm
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hμ ha hf.1 hrep
  let g : ℕ → VilenkinGroup m → ℝ≥0∞ :=
    fun j x ↦ ‖μseq j‖ₑ * vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k (a j)) x
  let U : ℕ → VilenkinGroup m → ℝ≥0∞ :=
    fun j ↦ {y | g j y ≤ ENNReal.ofReal t}.indicator (g j)
  let E : Set (VilenkinGroup m) := ⋃ j : ℕ, {x | ENNReal.ofReal t < g j x}
  have hg_meas : ∀ j, Measurable (g j) := fun j ↦
    (measurable_vilenkinMartingaleFejerMax _ _).const_mul _
  have hU_meas : ∀ j, Measurable (U j) := fun j ↦
    (hg_meas j).indicator (measurableSet_le (hg_meas j) measurable_const)
  have hsplit : {x | ENNReal.ofReal t < vilenkinMartingaleFejerMax m f x} ⊆
      E ∪ {x | ENNReal.ofReal t ≤ ∑' j, U j x} := fun x hx ↦ by
    by_cases hxE : x ∈ E
    · exact Or.inl hxE
    · right
      have hall : ∀ j, U j x = g j x := fun j ↦ by
        have hj_le : g j x ≤ ENNReal.ofReal t :=
          not_lt.mp fun (hgt : ENNReal.ofReal t < g j x) ↦ hxE (Set.mem_iUnion.mpr ⟨j, hgt⟩)
        exact Set.indicator_of_mem hj_le (g j)
      simp_rw [Set.mem_ofPred_eq, hall]; exact (hx.trans_le (hsub x)).le
  have hthalf_pos : 0 < t ^ (1 / 2 : ℝ) := by positivity
  have hC1_pos : 0 < vilenkinAtomFejerConst B := vilenkinAtomFejerConst_pos B
  have hs2_sub : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) - 1 :=
    sub_pos.mpr (Real.one_lt_rpow one_lt_two (by positivity))
  have hE_bound : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * vilenkinMeasure m E ≤
      ENNReal.ofReal (vilenkinAtomFejerConst B * ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ)) := by
    refine (mul_le_mul_right ((measure_iUnion_le _).trans
      (tsum_le_tsum fun j ↦ scaled_atom_measure_gt_le hm hB (ha j) (μseq j) ht)) _).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hμ.mul_left _),
      tsum_mul_left, ← ENNReal.ofReal_mul hthalf_pos.le]; congr 1
    have ht_cancel : t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [← Real.rpow_add ht]; norm_num
    calc t ^ (1 / 2 : ℝ) *
          (vilenkinAtomFejerConst B * t ^ (-(1 / 2 : ℝ)) * ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ))
        = vilenkinAtomFejerConst B * (t ^ (1 / 2 : ℝ) * t ^ (-(1 / 2 : ℝ))) *
            ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ) := by ring
      _ = _ := by rw [ht_cancel, mul_one]
  have hU_bound : ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        vilenkinMeasure m {x | ENNReal.ofReal t ≤ ∑' j, U j x} ≤
      ENNReal.ofReal (2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * vilenkinAtomFejerConst B *
        ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ)) := by
    have hU_tsum_meas : Measurable (fun x ↦ ∑' j, U j x) := by
      simp_rw [tsum_eq_iSup_sum]
      exact .iSup fun s ↦ Finset.measurable_sum s fun j _ ↦ hU_meas j
    have hmarkov := mul_meas_ge_le_lintegral₀ (μ := vilenkinMeasure m)
      hU_tsum_meas.aemeasurable (ENNReal.ofReal t)
    have ht_split : ENNReal.ofReal t =
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal (t ^ (1 / 2 : ℝ)) := by
      rw [← ENNReal.ofReal_mul hthalf_pos.le, ← Real.rpow_add ht]; norm_num
    nth_rw 1 [ht_split] at hmarkov
    rw [mul_assoc, lintegral_tsum fun j ↦ (hU_meas j).aemeasurable] at hmarkov
    have hsum_U : ∑' j, ∫⁻ x, U j x ∂(vilenkinMeasure m) ≤
        ENNReal.ofReal (t ^ (1 / 2 : ℝ)) * ENNReal.ofReal
          (2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1) * vilenkinAtomFejerConst B *
            ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ)) := by
      refine (tsum_le_tsum fun j ↦ lintegral_truncated_scaled_atom_le hm hB (ha j)
        (μseq j) ht).trans_eq ?_
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (hμ.mul_left _),
        tsum_mul_left, ← ENNReal.ofReal_mul hthalf_pos.le]; congr 1; ring
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hthalf_pos).ne'
      ENNReal.ofReal_ne_top).mp (hmarkov.trans hsum_U)
  have hμ_half : ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ) ≤
      vilenkinAtomicConst (1 / 2) B ^ (1 / 2 : ℝ) *
        vilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ) := by
    have hnn : 0 ≤ ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
    have hr := Real.rpow_le_rpow (by positivity) hμ_bound (by positivity : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hnn, show (1 / (1 / 2 : ℝ)) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one,
      Real.mul_rpow (vilenkinAtomicConst_pos (by norm_num) B).le
        (vilenkinHardyNorm_nonneg m (1 / 2) f)] at hr
  calc ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
        vilenkinMeasure m {x | ENNReal.ofReal t < vilenkinMartingaleFejerMax m f x}
      ≤ ENNReal.ofReal (t ^ (1 / 2 : ℝ)) *
          (vilenkinMeasure m E + vilenkinMeasure m {x | ENNReal.ofReal t ≤ ∑' j, U j x}) :=
        mul_le_mul_right ((measure_mono hsplit).trans (measure_union_le _ _)) _
    _ ≤ ENNReal.ofReal ((1 + 2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)) * vilenkinAtomFejerConst B *
          ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ)) := by
        rw [mul_add]; refine (add_le_add hE_bound hU_bound).trans_eq ?_
        have : 0 ≤ ∑' j, ‖μseq j‖ ^ (1 / 2 : ℝ) := tsum_nonneg fun _ ↦ by positivity
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal ((1 + 2 / ((2 : ℝ) ^ (1 / 2 : ℝ) - 1)) * vilenkinAtomFejerConst B *
          (vilenkinAtomicConst (1 / 2) B ^ (1 / 2 : ℝ) *
            vilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ))) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hμ_half (by positivity))
    _ = ENNReal.ofReal (vilenkinWeiszFejerConst B) *
          eVilenkinHardyNorm m (1 / 2) f ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← vilenkinWeiszFejerConst_def,
          ENNReal.ofReal_mul (vilenkinWeiszFejerConst_pos B).le,
          ← ENNReal.ofReal_rpow_of_nonneg (vilenkinHardyNorm_nonneg m (1 / 2) f) (by positivity),
          hf.ofReal_vilenkinHardyNorm]

/-- **Weisz's Lorentz $(1/2, \infty)$ quasi-norm bound**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group ($2 \le m_k \le B$),
`eLorentzNorm (σ^* f) (1 / 2) ∞ μ ≤ C_{\mathrm{W}}(B) ^ 2 * eVilenkinHardyNorm m (1 / 2) f`. -/
theorem eLorentzNorm_vilenkinMartingaleFejerMax_le
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) :
    eLorentzNorm (vilenkinMartingaleFejerMax m f) (ENNReal.ofReal (1 / 2)) ∞ (vilenkinMeasure m) ≤
      ENNReal.ofReal (vilenkinWeiszFejerConst B ^ 2) * eVilenkinHardyNorm m (1 / 2) f := by
  have hp0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
  have hexp : ((ENNReal.ofReal (1 / 2 : ℝ))⁻¹).toReal = 2 := by
    rw [ENNReal.toReal_inv, ENNReal.toReal_ofReal (by norm_num)]; norm_num
  rw [eLorentzNorm_top_right_eq_iSup_meas_lt _ hp0 ENNReal.ofReal_ne_top, hexp]
  simp_rw [eNorm_eq_self]; refine iSup₂_le fun t (ht : 0 < t) ↦ ?_
  have hsq := ENNReal.rpow_le_rpow
    (mul_vilenkinMeasure_vilenkinMartingaleFejerMax_gt_le hm hB hf ht) zero_le_two
  rw [ENNReal.mul_rpow_of_nonneg _ _ zero_le_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos ht _), ← Real.rpow_mul ht.le,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one,
    ENNReal.ofReal_rpow_of_pos (vilenkinWeiszFejerConst_pos B), Real.rpow_two,
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at hsq
  exact hsq

/-- **Lorentz $(1/2, \infty)$ space membership of `vilenkinMartingaleFejerMax`**:
for every martingale `f ∈ H_{1/2}(G_m)` on a bounded Vilenkin group ($2 \le m_k \le B$),
`vilenkinMartingaleFejerMax m f` belongs to `MemLorentz · (ENNReal.ofReal (1 / 2)) ∞ μ`. -/
theorem memLorentz_vilenkinMartingaleFejerMax
    {f : ℕ → VilenkinGroup m → ℂ} (hf : MemVilenkinHardy m (1 / 2) f) :
    MemLorentz (vilenkinMartingaleFejerMax m f) (ENNReal.ofReal (1 / 2)) ∞ (vilenkinMeasure m) :=
  memLorentz_iff.mpr ⟨(measurable_vilenkinMartingaleFejerMax m f).aestronglyMeasurable,
    (eLorentzNorm_vilenkinMartingaleFejerMax_le hm hB hf).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.2)⟩

end BoundedVilenkin

/-! ### 5. Concrete Benchmark Check on the Ternary Vilenkin Group -/

/-- Non-vacuity benchmark on the ternary Vilenkin group `m = fun _ ↦ 3` (`B = 3`):
the character `ψ_1 = vilenkinChar m₃ 1` is a genuine mean-zero `(1 / 2)`-atom whose interval-average
martingale belongs to `MemVilenkinHardy m₃ (1 / 2)`, maps under `vilenkinMartingaleFejerMax` into
`MemLorentz · (ENNReal.ofReal (1 / 2)) ∞ μ` with explicit quasi-norm bound
`≤ ENNReal.ofReal (vilenkinWeiszFejerConst 3 ^ 2)`, and satisfies `1 / 3 ≤ σ^* ψ_1(0)`. -/
theorem ternary_weisz_maximalFejer_check :
    let m₃ := fun _ : ℕ ↦ 3
    let f₁ : ℕ → VilenkinGroup m₃ → ℂ := fun k ↦ vilenkinIntervalAvg m₃ k (vilenkinChar m₃ 1)
    IsMeanZeroVilenkinAtom m₃ (1 / 2) (vilenkinChar m₃ 1) ∧
      MemVilenkinHardy m₃ (1 / 2) f₁ ∧
      MemLorentz (vilenkinMartingaleFejerMax m₃ f₁) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m₃) ∧
      eLorentzNorm (vilenkinMartingaleFejerMax m₃ f₁) (ENNReal.ofReal (1 / 2)) ∞
        (vilenkinMeasure m₃) ≤ ENNReal.ofReal (vilenkinWeiszFejerConst 3 ^ 2) ∧
      (1 / 3 : ℝ≥0∞) ≤ vilenkinMartingaleFejerMax m₃ f₁ 0 := by
  intro m₃ f₁
  have hm₃ : ∀ k : ℕ, 2 ≤ m₃ k := fun _ ↦ by norm_num
  have hB₃ : ∀ k : ℕ, m₃ k ≤ 3 := fun _ ↦ le_rfl
  have hatom : IsMeanZeroVilenkinAtom m₃ (1 / 2) (vilenkinChar m₃ 1) := by
    refine ⟨measurable_vilenkinChar m₃ 1, 0, 0, fun x hx ↦ ?_, ?_, fun _ ↦ ?_⟩
    · rw [vilenkinInterval_zero] at hx; exact (hx (Set.mem_univ x)).elim
    · rw [vilenkinInterval_zero, setIntegral_univ, integral_vilenkinChar hm₃ 1]; simp
    · rw [vilenkinModulus_zero, Nat.cast_one, Real.one_rpow, norm_vilenkinChar]
  have hf₁ : MemVilenkinHardy m₃ (1 / 2) f₁ :=
    memVilenkinHardy_vilenkinIntervalAvg_of_isMeanZeroVilenkinAtom m₃ (by norm_num) hatom
  have hnorm_le_one : eVilenkinHardyNorm m₃ (1 / 2) f₁ ≤ 1 :=
    eVilenkinHardyNorm_vilenkinIntervalAvg_le_one_of_isMeanZeroVilenkinAtom m₃ (by norm_num) hatom
  refine ⟨hatom, hf₁, memLorentz_vilenkinMartingaleFejerMax hm₃ hB₃ hf₁,
    (eLorentzNorm_vilenkinMartingaleFejerMax_le hm₃ hB₃ hf₁).trans
      ((mul_le_mul_right hnorm_le_one _).trans_eq (mul_one _)), ?_⟩
  have hc0 : vilenkinFourierCoeff m₃ (vilenkinChar m₃ 1) 0 = 0 := by
    rw [vilenkinFourierCoeff_def]; simpa using integral_vilenkinChar_mul_star hm₃ 1 0
  have hc1 : vilenkinFourierCoeff m₃ (vilenkinChar m₃ 1) 1 = 1 := by
    rw [vilenkinFourierCoeff_def]; simpa using integral_vilenkinChar_mul_star hm₃ 1 1
  have hmean2 : vilenkinFejerMean m₃ 2 (vilenkinChar m₃ 1) 0 = 1 / 2 := by
    rw [vilenkinFejerMean_def]; simp [Finset.sum_range_succ, vilenkinPartialSum_def, hc0, hc1]
  refine (?_ : (1 / 3 : ℝ≥0∞) ≤ ‖vilenkinMartingaleFejerMean m₃ 2 f₁ 0‖ₑ).trans
    (le_vilenkinMartingaleFejerMax m₃ f₁ 2 0)
  rw [vilenkinMartingaleFejerMean_vilenkinIntervalAvg hm₃ 2 hatom.integrable 0, hmean2,
    ← ofReal_norm, show ‖(1 / 2 : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num,
    ENNReal.ofReal_inv_of_pos (by positivity)]
  rw [one_div, show ENNReal.ofReal (2 : ℝ) = 2 by norm_num]
  exact ENNReal.inv_le_inv.mpr (by norm_num)

end VilenkinHarmonic
