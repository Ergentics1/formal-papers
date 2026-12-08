module

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import PaperLib.Probability.RandomMatrixUniversality.SelfConsistentResolvent

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Higher-Moment Large Deviations for Linear and Quadratic Forms

standard Lean axioms `2p`-th moment bounds for linear forms, centered diagonal quadratic forms,
and
off-diagonal quadratic forms of mutually independent centered complex random variables via
canonical pattern grouping and `Finset.powerset` decoupling.

## Main declarations

* `integral_norm_prod_le_of_pow_le`: `k`-fold Hölder inequality via AM-GM.
* `integral_norm_linear_sum_pow_le`: `2p`-th moment bound for linear forms of independent
  centered variables.
* `integral_norm_offDiagQuadForm_pow_le`: `2p`-th moment bound for off-diagonal quadratic forms
  via `Finset.powerset` decoupling.
* `centeredQuadForm`, `centeredQuadFormMomentConst`, `integral_norm_centeredQuadForm_pow_le`:
  `2p`-th moment bound for centered full quadratic forms.
-/

public section
noncomputable section

open Complex Filter Function MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal Matrix NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary `L^p` inequalities and combinatorial bounds -/

section LpHelpers

private lemma pow_le_one_add_pow_of_le {x : ℝ} (hx : 0 ≤ x) {k n : ℕ} (hkn : k ≤ n) :
    x ^ k ≤ 1 + x ^ n := by
  by_cases hx1 : x ≤ 1
  · exact (pow_le_one₀ hx hx1).trans (le_add_of_nonneg_right (pow_nonneg hx n))
  · push Not at hx1
    exact (pow_le_pow_right₀ hx1.le hkn).trans (le_add_of_nonneg_left zero_le_one)

private lemma sum_pow_le_sqrt_sum_sq_pow {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : ∀ i, 0 ≤ x i) {k : ℕ} (hk : 2 ≤ k) :
    ∑ i, x i ^ k ≤ (Real.sqrt (∑ i, x i ^ 2)) ^ k := by
  set R : ℝ := Real.sqrt (∑ i, x i ^ 2)
  have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i)
  have hR_sq : R ^ 2 = ∑ i, x i ^ 2 := Real.sq_sqrt hS
  have hle : ∀ i, x i ≤ R := fun i ↦ by
    have hi : x i ^ 2 ≤ R ^ 2 := hR_sq.symm ▸
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
    exact (Real.le_sqrt (hx i) hS).mpr (by rwa [← hR_sq])
  calc ∑ i, x i ^ k = ∑ i, x i ^ 2 * x i ^ (k - 2) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← pow_add, show 2 + (k - 2) = k by omega]
    _ ≤ ∑ i, x i ^ 2 * R ^ (k - 2) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx i) (hle i) _) (sq_nonneg _)
    _ = R ^ 2 * R ^ (k - 2) := by rw [← Finset.sum_mul, hR_sq]
    _ = R ^ k := by rw [← pow_add, show 2 + (k - 2) = k by omega]

/-- `k`-fold Hölder inequality via AM-GM for `k ≥ 1` complex random variables. -/
theorem integral_norm_prod_le_of_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {k : ℕ} (hk : 1 ≤ k) {F : Fin k → Ω → ℂ} {B : Fin k → ℝ} (hB : ∀ r, 0 < B r)
    (hmeas : ∀ r, AEStronglyMeasurable (F r) P)
    (hint : ∀ r, Integrable (fun ω ↦ ‖F r ω‖ ^ k) P)
    (hbd : ∀ r, ∫ ω, ‖F r ω‖ ^ k ∂P ≤ B r ^ k) :
    Integrable (fun ω ↦ ∏ r : Fin k, F r ω) P ∧
      ‖∫ ω, (∏ r : Fin k, F r ω) ∂P‖ ≤ ∏ r : Fin k, B r := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hBprod_pos : 0 < ∏ r : Fin k, B r := Finset.prod_pos fun r _ ↦ hB r
  have hpt (ω : Ω) : ‖∏ r : Fin k, F r ω‖ ≤
      (∏ r : Fin k, B r) * ((k : ℝ)⁻¹ * ∑ r : Fin k, (‖F r ω‖ / B r) ^ k) := by
    rw [norm_prod]
    have hdiv : (∏ r : Fin k, ‖F r ω‖) / (∏ r : Fin k, B r) = ∏ r : Fin k, (‖F r ω‖ / B r) := by
      rw [Finset.prod_div_distrib]
    have ham := Real.geom_mean_le_arith_mean_weighted Finset.univ
      (fun _ : Fin k ↦ (k : ℝ)⁻¹) (fun r : Fin k ↦ (‖F r ω‖ / B r) ^ k)
      (fun _ _ ↦ by positivity)
      (by simp [hkpos.ne'])
      (fun r _ ↦ pow_nonneg (div_nonneg (norm_nonneg _) (hB r).le) k)
    have hprod_eq : (∏ r : Fin k, ((‖F r ω‖ / B r) ^ k) ^ (k : ℝ)⁻¹) =
        ∏ r : Fin k, (‖F r ω‖ / B r) := by
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (norm_nonneg _) (hB r).le),
        mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
    rw [hprod_eq, ← Finset.mul_sum, ← hdiv, div_le_iff₀ hBprod_pos] at ham
    linarith
  have hterm_int (r : Fin k) : Integrable (fun ω ↦ (‖F r ω‖ / B r) ^ k) P := by
    simp only [div_pow]; exact (hint r).div_const (B r ^ k)
  have hdom_int : Integrable
      (fun ω ↦ (∏ r : Fin k, B r) * ((k : ℝ)⁻¹ * ∑ r : Fin k, (‖F r ω‖ / B r) ^ k)) P :=
    ((integrable_finsetSum Finset.univ fun r _ ↦ hterm_int r).const_mul (k : ℝ)⁻¹).const_mul _
  have hprod_meas : AEStronglyMeasurable (fun ω ↦ ∏ r : Fin k, F r ω) P :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun r _ ↦ hmeas r
  have hprod_int : Integrable (fun ω ↦ ∏ r : Fin k, F r ω) P :=
    hdom_int.mono' hprod_meas (ae_of_all P hpt)
  refine ⟨hprod_int, (norm_integral_le_integral_norm _).trans ?_⟩
  refine (integral_mono hprod_int.norm hdom_int hpt).trans ?_
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
  have hsum_le : ∑ r : Fin k, ∫ ω, (‖F r ω‖ / B r) ^ k ∂P ≤ (k : ℝ) := by
    calc ∑ r : Fin k, ∫ ω, (‖F r ω‖ / B r) ^ k ∂P
        ≤ ∑ _r : Fin k, (1 : ℝ) := Finset.sum_le_sum fun r _ ↦ by
          simp_rw [div_pow, integral_div]
          rw [div_le_one (pow_pos (hB r) k)]
          exact hbd r
      _ = (k : ℝ) := by simp
  have hmul : (k : ℝ)⁻¹ * ∑ r : Fin k, ∫ ω, (‖F r ω‖ / B r) ^ k ∂P ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_one hkpos]; exact hsum_le
  exact (mul_le_mul_of_nonneg_left hmul hBprod_pos.le).trans_eq (mul_one _)

private lemma integral_sum_nonneg_pow_le {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {p : ℕ} (hp : 1 ≤ p) {f : ι → Ω → ℝ} {B : ι → ℝ}
    (hf_nonneg : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) P)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ (f i ω) ^ p) P) (hB_pos : ∀ i ∈ s, 0 < B i)
    (hbd : ∀ i ∈ s, ∫ ω, (f i ω) ^ p ∂P ≤ B i ^ p) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ p) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ^ p ∂P ≤ (∑ i ∈ s, B i) ^ p := by
  by_cases hs : s = ∅
  · subst hs; simp [zero_pow (by omega : p ≠ 0)]
  have hs_ne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
  set S : ℝ := ∑ i ∈ s, B i
  have hS_pos : 0 < S := Finset.sum_pos hB_pos hs_ne
  have hpt (ω : Ω) : (∑ i ∈ s, f i ω) ^ p ≤
      S ^ p * ∑ i ∈ s, (B i / S) * (f i ω / B i) ^ p := by
    have hconv := (convexOn_pow (𝕜 := ℝ) p).map_sum_le (t := s)
      (w := fun i ↦ B i / S) (p := fun i ↦ f i ω / B i)
      (fun i hi ↦ div_nonneg (hB_pos i hi).le hS_pos.le)
      (by rw [← Finset.sum_div, div_self hS_pos.ne'])
      (fun i hi ↦ div_nonneg (hf_nonneg i hi ω) (hB_pos i hi).le)
    simp only [smul_eq_mul] at hconv
    have hlin : ∑ i ∈ s, B i / S * (f i ω / B i) = (∑ i ∈ s, f i ω) / S := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      field_simp [(hB_pos i hi).ne', hS_pos.ne']
    rw [hlin, div_pow, div_le_iff₀ (pow_pos hS_pos p)] at hconv
    linarith
  have hterm_int (i : ι) (hi : i ∈ s) : Integrable (fun ω ↦ (B i / S) * (f i ω / B i) ^ p) P := by
    simp only [div_pow]; exact ((hf_int i hi).div_const (B i ^ p)).const_mul (B i / S)
  have hdom_int : Integrable (fun ω ↦ S ^ p * ∑ i ∈ s, (B i / S) * (f i ω / B i) ^ p) P :=
    (integrable_finsetSum s hterm_int).const_mul (S ^ p)
  have hsum_meas : AEStronglyMeasurable (fun ω ↦ (∑ i ∈ s, f i ω) ^ p) P :=
    (Finset.aestronglyMeasurable_fun_sum s hf_meas).pow p
  have hsum_int : Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ p) P :=
    hdom_int.mono' hsum_meas (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (Finset.sum_nonneg fun i hi ↦ hf_nonneg i hi ω) p)]
      exact hpt ω)
  refine ⟨hsum_int, (integral_mono hsum_int hdom_int hpt).trans ?_⟩
  rw [integral_const_mul, integral_finsetSum s hterm_int]
  have hsum_le : ∑ i ∈ s, ∫ ω, B i / S * (f i ω / B i) ^ p ∂P ≤ 1 := by
    calc ∑ i ∈ s, ∫ ω, B i / S * (f i ω / B i) ^ p ∂P
        ≤ ∑ i ∈ s, B i / S := Finset.sum_le_sum fun i hi ↦ by
          simp_rw [div_pow, integral_const_mul, integral_div]
          exact mul_le_of_le_one_right (div_nonneg (hB_pos i hi).le hS_pos.le)
            ((div_le_one (pow_pos (hB_pos i hi) p)).mpr (hbd i hi))
      _ = 1 := by rw [← Finset.sum_div, div_self hS_pos.ne']
  exact (mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hS_pos.le p)).trans_eq (mul_one _)

private lemma integral_sum_nonneg_pow_le_zero {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ι} {p : ℕ} (hp : 1 ≤ p) {f : ι → Ω → ℝ} {B : ι → ℝ}
    (hf_nonneg : ∀ i ∈ s, ∀ ω, 0 ≤ f i ω) (hf_meas : ∀ i ∈ s, AEStronglyMeasurable (f i) P)
    (hf_int : ∀ i ∈ s, Integrable (fun ω ↦ (f i ω) ^ p) P) (hB_nonneg : ∀ i ∈ s, 0 ≤ B i)
    (hbd : ∀ i ∈ s, ∫ ω, (f i ω) ^ p ∂P ≤ B i ^ p) :
    Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ p) P ∧
      ∫ ω, (∑ i ∈ s, f i ω) ^ p ∂P ≤ (∑ i ∈ s, B i) ^ p := by
  have hstep (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun ω ↦ (∑ i ∈ s, f i ω) ^ p) P ∧
        ∫ ω, (∑ i ∈ s, f i ω) ^ p ∂P ≤ (∑ i ∈ s, (B i + ε)) ^ p :=
    integral_sum_nonneg_pow_le hp hf_nonneg hf_meas hf_int
      (fun i hi ↦ add_pos_of_nonneg_of_pos (hB_nonneg i hi) hε)
      (fun i hi ↦ (hbd i hi).trans (pow_le_pow_left₀ (hB_nonneg i hi) (by linarith) p))
  refine ⟨(hstep 1 zero_lt_one).1, ?_⟩
  have htend : Tendsto (fun ε : ℝ ↦ (∑ i ∈ s, (B i + ε)) ^ p) (𝓝[>] (0 : ℝ))
      (𝓝 ((∑ i ∈ s, B i) ^ p)) := by
    have hcont : Continuous fun ε : ℝ ↦ (∑ i ∈ s, (B i + ε)) ^ p := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun ε hε ↦ (hstep ε hε).2)

private lemma memLp_of_integral_norm_pow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} {k : ℕ} (hk : 1 ≤ k) (hm : AEStronglyMeasurable f P)
    (hint : Integrable (fun ω ↦ ‖f ω‖ ^ k) P) : MemLp f k P := by
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkt : (k : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top k
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hk0 hkt hm]
  have heq : ∀ ω : Ω, ‖f ω‖ₑ ^ (k : ℝ≥0∞).toReal = ‖‖f ω‖ ^ k‖ₑ := fun ω ↦ by
    rw [ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Real.eNorm_eq_ofReal (pow_nonneg (norm_nonneg _) _)]
  simp_rw [heq]
  exact hint.hasFiniteIntegral

private lemma integrable_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℂ} {m n : ℕ} (hmn : m ≤ n) (hf : MemLp f n P) :
    Integrable (fun ω ↦ ‖f ω‖ ^ m) P := by
  by_cases hm : m = 0
  · subst hm; simp
  exact (hf.mono_exponent (Nat.cast_le.mpr hmn)).integrable_norm_pow hm

end LpHelpers

/-! ### Step 1A: `2p`-th moment bound for linear forms of independent centered variables -/

section LinearMoment

private def conjIf (p : ℕ) (r : Fin (2 * p)) (z : ℂ) : ℂ :=
  if r.val < p then z else conj z

private lemma norm_conjIf (p : ℕ) (r : Fin (2 * p)) (z : ℂ) : ‖conjIf p r z‖ = ‖z‖ := by
  dsimp only [conjIf]; split_ifs <;> simp

private lemma integral_conjIf_eq_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℂ} (h0 : ∫ ω, f ω ∂P = 0) (p : ℕ) (r : Fin (2 * p)) :
    ∫ ω, conjIf p r (f ω) ∂P = 0 := by
  dsimp only [conjIf]; split_ifs
  · exact h0
  · rw [integral_conj, h0, map_zero]

private lemma norm_pow_two_mul_eq_sum {ι : Type*} [Fintype ι] (p : ℕ) (v : ι → ℂ) :
    ((‖∑ k : ι, v k‖ ^ (2 * p) : ℝ) : ℂ) =
      ∑ t : Fin (2 * p) → ι, ∏ r : Fin (2 * p), conjIf p r (v (t r)) := by
  have hsq : ((‖∑ k : ι, v k‖ ^ 2 : ℝ) : ℂ) = (∑ k : ι, v k) * (∑ k : ι, conj (v k)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum]
  calc ((‖∑ k : ι, v k‖ ^ (2 * p) : ℝ) : ℂ)
      = ((‖∑ k : ι, v k‖ ^ 2 : ℝ) : ℂ) ^ p := by rw [pow_mul, Complex.ofReal_pow]
    _ = (∑ k : ι, v k) ^ p * (∑ k : ι, conj (v k)) ^ p := by rw [hsq, mul_pow]
    _ = (∏ _r : Fin p, ∑ k : ι, v k) * (∏ _r : Fin p, ∑ k : ι, conj (v k)) := by simp
    _ = ∏ r : Fin (2 * p), ∑ k : ι, conjIf p r (v k) := by
        have hsplit : (∏ r : Fin (2 * p), ∑ k : ι, conjIf p r (v k)) =
            (∏ r : Fin p, ∑ k : ι, conjIf p ⟨r.val, by omega⟩ (v k)) *
              (∏ r : Fin p, ∑ k : ι, conjIf p ⟨p + r.val, by omega⟩ (v k)) := by
          let e : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
            finSumFinEquiv.trans (finCongr (by omega))
          rw [← Fintype.prod_equiv e (fun s ↦ ∑ k : ι, conjIf p (e s) (v k))
            (fun r ↦ ∑ k : ι, conjIf p r (v k)) (fun _ ↦ rfl),
            Fintype.prod_sum_type]
          refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun r _ ↦ ?_)
            (Finset.prod_congr rfl fun r _ ↦ ?_)
          · refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun u ↦ conjIf p u (v k)) ?_
            apply Fin.ext; simp [e, finSumFinEquiv]
          · refine Finset.sum_congr rfl fun k _ ↦ congrArg (fun u ↦ conjIf p u (v k)) ?_
            apply Fin.ext; simp [e, finSumFinEquiv, add_comm]
        rw [hsplit]
        congr 1 <;> refine Finset.prod_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        · simp [conjIf, r.isLt]
        · simp [conjIf]
    _ = ∑ t : Fin (2 * p) → ι, ∏ r : Fin (2 * p), conjIf p r (v (t r)) := Fintype.prod_sum _

private lemma continuous_conjIf (p : ℕ) (r : Fin (2 * p)) : Continuous (conjIf p r) := by
  by_cases hr : r.val < p
  · have h : conjIf p r = id := funext fun z ↦ by simp [conjIf, hr]
    rw [h]; exact continuous_id
  · have h : conjIf p r = conj := funext fun z ↦ by simp [conjIf, hr]
    rw [h]; exact Complex.continuous_conj

private def canonPattern {ι : Type*} [DecidableEq ι] {m : ℕ} (t : Fin m → ι) : Fin m → Fin m :=
  fun r ↦ (Finset.univ.filter fun s ↦ t s = t r).min' ⟨r, by simp⟩

private lemma canonPattern_eq_iff {ι : Type*} [DecidableEq ι] {m : ℕ} (t : Fin m → ι)
    (r s : Fin m) : canonPattern t r = canonPattern t s ↔ t r = t s := by
  constructor
  · intro h
    have hr : canonPattern t r ∈ Finset.univ.filter (fun u ↦ t u = t r) := Finset.min'_mem _ _
    have hs : canonPattern t s ∈ Finset.univ.filter (fun u ↦ t u = t s) := Finset.min'_mem _ _
    rw [h] at hr
    exact (Finset.mem_filter.mp hr).2.symm.trans (Finset.mem_filter.mp hs).2
  · intro h
    simp only [canonPattern, h]

private lemma canonPattern_idemp {ι : Type*} [DecidableEq ι] {m : ℕ} (t : Fin m → ι) (r : Fin m) :
    canonPattern t (canonPattern t r) = canonPattern t r :=
  (canonPattern_eq_iff t _ _).mpr
    ((Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun s ↦ t s = t r) ⟨r, by simp⟩)).2)

private lemma filter_canonPattern_eq {ι : Type*} [DecidableEq ι] {m : ℕ} (t : Fin m → ι)
    (r : Fin m) :
    Finset.univ.filter (fun s ↦ canonPattern t s = canonPattern t r) =
      Finset.univ.filter (fun s ↦ t s = t r) := by
  ext s; simp [canonPattern_eq_iff]

private lemma sum_comp_le_univ_of_injOn {α β : Type*} [Fintype β] {S : Finset α}
    {f : α → β} (hf : Set.InjOn f ↑S) {g : β → ℝ} (hg : ∀ y, 0 ≤ g y) :
    ∑ x ∈ S, g (f x) ≤ ∑ y : β, g y := by
  classical
  rw [← Finset.sum_image (f := g) (fun a ha b hb h ↦ hf ha hb h)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ ↦ hg y)

private lemma prod_sum_pow_le_sum_sq_pow {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι]
    {p : ℕ} {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) {c : κ → ℕ} (hc_ge2 : ∀ b, 2 ≤ c b)
    (hc_sum : ∑ b : κ, c b = 2 * p) :
    ∑ g : κ → ι, ∏ b : κ, x (g b) ^ c b ≤ (∑ i : ι, x i ^ 2) ^ p := by
  calc ∑ g : κ → ι, ∏ b : κ, x (g b) ^ c b
      = ∏ b : κ, ∑ i : ι, x i ^ c b := (Fintype.prod_sum (fun (b : κ) (i : ι) ↦ x i ^ c b)).symm
    _ ≤ ∏ b : κ, (Real.sqrt (∑ i : ι, x i ^ 2)) ^ c b :=
        Finset.prod_le_prod₀ (fun b _ ↦ Finset.sum_nonneg fun i _ ↦ pow_nonneg (hx i) _)
          (fun b _ ↦ sum_pow_le_sqrt_sum_sq_pow hx (hc_ge2 b))
    _ = (Real.sqrt (∑ i : ι, x i ^ 2)) ^ (∑ b : κ, c b) := by rw [Finset.prod_pow_eq_pow_sum]
    _ = (Real.sqrt (∑ i : ι, x i ^ 2)) ^ (2 * p) := by rw [hc_sum]
    _ = (∑ i : ι, x i ^ 2) ^ p := by
        rw [pow_mul, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg (x i))]

private lemma sum_prod_of_pattern_le {ι : Type*} [Fintype ι] [DecidableEq ι] {p : ℕ}
    {x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (φ : Fin (2 * p) → Fin (2 * p))
    (hidemp : ∀ r, φ (φ r) = φ r)
    (hge2 : ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ φ s = φ r).card)
    (B : Finset (Fin (2 * p))) (hB_mem : ∀ r, φ r ∈ B) (hB_src : ∀ b ∈ B, ∃ r, φ r = b)
    (S : Finset (Fin (2 * p) → ι)) (hS : ∀ t ∈ S, canonPattern t = φ) :
    ∑ t ∈ S, ∏ r : Fin (2 * p), x (t r) ≤ (∑ i : ι, x i ^ 2) ^ p := by
  obtain ⟨eB⟩ : Nonempty (Fin B.card ≃ B) := ⟨(Fintype.equivFinOfCardEq (Fintype.card_coe B)).symm⟩
  let fib (b : Fin (2 * p)) : Finset (Fin (2 * p)) := Finset.univ.filter fun r ↦ φ r = b
  obtain ⟨c, hc_def⟩ : ∃ c : Fin B.card → ℕ, ∀ j, c j = (fib (eB j).1).card := ⟨_, fun _ ↦ rfl⟩
  have hfib_ge2 : ∀ j : Fin B.card, 2 ≤ c j := fun j ↦ by
    rw [hc_def]; obtain ⟨r, hr⟩ := hB_src (eB j).1 (eB j).2; rw [← hr]; exact hge2 r
  have hcard_sum : ∑ j : Fin B.card, c j = 2 * p := by
    simp_rw [hc_def]
    rw [Fintype.sum_equiv eB (fun j ↦ (fib (eB j).1).card) (fun b : B ↦ (fib b.1).card)
      (fun _ ↦ rfl), Finset.sum_coe_sort B (fun b ↦ (fib b).card)]
    have h1 := Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin (2 * p))) B φ
    have h2 : Finset.univ.filter (fun r ↦ φ r ∈ B) = Finset.univ :=
      Finset.filter_true_of_mem fun r _ ↦ hB_mem r
    rw [h2, Finset.card_univ, Fintype.card_fin] at h1
    exact h1
  have hprod_eq : ∀ t ∈ S,
      ∏ r : Fin (2 * p), x (t r) = ∏ j : Fin B.card, x (t (eB j).1) ^ c j := by
    intro t ht
    have hφt : canonPattern t = φ := hS t ht
    rw [← Finset.prod_fiberwise_of_maps_to (g := φ) (t := B) (fun r _ ↦ hB_mem r),
      ← Finset.prod_coe_sort B,
      ← Fintype.prod_equiv eB (fun j ↦ ∏ r ∈ fib (eB j).1, x (t r))
        (fun b : B ↦ ∏ r ∈ fib b.1, x (t r)) (fun _ ↦ rfl)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hconst : ∀ r ∈ fib (eB j).1, x (t r) = x (t (eB j).1) := fun r hr ↦ by
      have hrb : φ r = (eB j).1 := (Finset.mem_filter.mp hr).2
      obtain ⟨u, hu⟩ := hB_src (eB j).1 (eB j).2
      have hφb : φ (eB j).1 = (eB j).1 := by rw [← hu, hidemp u]
      have htr : t r = t (eB j).1 := (canonPattern_eq_iff t r (eB j).1).mp (by rw [hφt, hrb, hφb])
      rw [htr]
    rw [Finset.prod_congr rfl hconst, Finset.prod_const, hc_def]
  have hinj : Set.InjOn (fun (t : Fin (2 * p) → ι) (j : Fin B.card) ↦ t (eB j).1) ↑S := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : canonPattern t₁ = φ := hS t₁ ht₁
    have h2 : canonPattern t₂ = φ := hS t₂ ht₂
    funext r
    have ht1 : t₁ r = t₁ (φ r) := (canonPattern_eq_iff t₁ r (φ r)).mp (by rw [h1, hidemp r])
    have ht2 : t₂ r = t₂ (φ r) := (canonPattern_eq_iff t₂ r (φ r)).mp (by rw [h2, hidemp r])
    have hval := congrFun heq (eB.symm ⟨φ r, hB_mem r⟩)
    dsimp only at hval
    rw [Equiv.apply_symm_apply] at hval
    rw [ht1, ht2]; exact hval
  calc ∑ t ∈ S, ∏ r : Fin (2 * p), x (t r)
      = ∑ t ∈ S, ∏ j : Fin B.card, x (t (eB j).1) ^ c j :=
        Finset.sum_congr rfl hprod_eq
    _ ≤ ∑ g : Fin B.card → ι, ∏ j : Fin B.card, x (g j) ^ c j :=
        sum_comp_le_univ_of_injOn (g := fun g : Fin B.card → ι ↦ ∏ j : Fin B.card, x (g j) ^ c j)
          hinj (fun g ↦ Finset.prod_nonneg fun j _ ↦ pow_nonneg (hx _) _)
    _ ≤ (∑ i : ι, x i ^ 2) ^ p := prod_sum_pow_le_sum_sq_pow hx hfib_ge2 hcard_sum

private lemma sum_prod_paired_le {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℕ) (x : ι → ℝ)
    (hx : ∀ i, 0 ≤ x i) :
    ∑ t ∈ Finset.univ.filter (fun t : Fin (2 * p) → ι ↦
        ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ t s = t r).card),
      ∏ r : Fin (2 * p), x (t r) ≤
      ((2 * p : ℝ) ^ (2 * p)) * (∑ i : ι, x i ^ 2) ^ p := by
  let paired : Finset (Fin (2 * p) → ι) := Finset.univ.filter fun t ↦
    ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ t s = t r).card
  let validPat : Finset (Fin (2 * p) → Fin (2 * p)) := Finset.univ.filter fun φ ↦
    (∀ r, φ (φ r) = φ r) ∧ ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ φ s = φ r).card
  have hmem_pat : ∀ t ∈ paired, canonPattern t ∈ validPat := fun t ht ↦ by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, canonPattern_idemp t, fun r ↦ ?_⟩
    rw [filter_canonPattern_eq]
    exact (Finset.mem_filter.mp ht).2 r
  change ∑ t ∈ paired, ∏ r : Fin (2 * p), x (t r) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hmem_pat]
  calc ∑ φ ∈ validPat, ∑ t ∈ paired.filter (fun t ↦ canonPattern t = φ),
          ∏ r : Fin (2 * p), x (t r)
      ≤ ∑ _φ ∈ validPat, (∑ i : ι, x i ^ 2) ^ p := by
          refine Finset.sum_le_sum fun φ hφ ↦ ?_
          rcases (Finset.mem_filter.mp hφ).2 with ⟨hidemp, hge2⟩
          exact sum_prod_of_pattern_le hx φ hidemp hge2 (Finset.univ.image φ)
            (fun r ↦ Finset.mem_image_of_mem φ (Finset.mem_univ r))
            (fun b hb ↦ by obtain ⟨r, -, hr⟩ := Finset.mem_image.mp hb; exact ⟨r, hr⟩)
            _ (fun t ht ↦ (Finset.mem_filter.mp ht).2)
    _ = (validPat.card : ℝ) * (∑ i : ι, x i ^ 2) ^ p := by simp
    _ ≤ ((2 * p : ℝ) ^ (2 * p)) * (∑ i : ι, x i ^ 2) ^ p := by
        refine mul_le_mul_of_nonneg_right ?_
          (pow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) p)
        have hcard : validPat.card ≤ Fintype.card (Fin (2 * p) → Fin (2 * p)) :=
          Finset.card_le_univ validPat
        rw [Fintype.card_fun, Fintype.card_fin] at hcard
        exact_mod_cast hcard

/-- **`2p`-th moment bound for linear forms** of mutually independent centered complex random
variables with uniform `L^{2p}` moments `≤ M`. -/
theorem integral_norm_linear_sum_pow_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℂ} {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M)
    (hindep : iIndepFun X P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hlp : ∀ k, MemLp (X k) ((2 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ k, ∫ ω, ‖X k ω‖ ^ (2 * p) ∂P ≤ M) (a : ι → ℂ) :
    ∫ ω, ‖∑ k, a k * X k ω‖ ^ (2 * p) ∂P ≤
      ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (∑ k, ‖a k‖ ^ 2) ^ p := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  have hterm_int (t : Fin (2 * p) → ι) :
      Integrable (fun ω ↦ ∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) P := by
    have hprod := integral_norm_prod_le_of_pow_le (k := 2 * p) (by omega)
      (F := fun r ω ↦ conjIf p r (a (t r) * X (t r) ω))
      (B := fun r ↦ ‖a (t r)‖ * (1 + M) + 1)
      (fun r ↦ by positivity)
      (fun r ↦ by
        by_cases hr : r.val < p <;> simp only [conjIf, hr, ↓reduceIte]
        · exact (hlp (t r)).aestronglyMeasurable.const_mul _
        · exact ((hlp (t r)).aestronglyMeasurable.const_mul _).star)
      (fun r ↦ by
        have h1 : Integrable (fun ω ↦ ‖X (t r) ω‖ ^ (2 * p)) P :=
          (hlp (t r)).integrable_norm_pow (by omega)
        simpa only [norm_conjIf, norm_mul, mul_pow] using h1.const_mul (‖a (t r)‖ ^ (2 * p)))
      (fun r ↦ by
        simp only [norm_conjIf, norm_mul, mul_pow]
        rw [integral_const_mul]
        calc ‖a (t r)‖ ^ (2 * p) * ∫ ω, ‖X (t r) ω‖ ^ (2 * p) ∂P
            ≤ ‖a (t r)‖ ^ (2 * p) * (1 + M) ^ (2 * p) :=
              mul_le_mul_of_nonneg_left ((hmom (t r)).trans
                ((le_add_of_nonneg_left zero_le_one).trans
                  (le_self_pow₀ (by linarith) (by omega)))) (pow_nonneg (norm_nonneg _) _)
          _ = (‖a (t r)‖ * (1 + M)) ^ (2 * p) := (mul_pow _ _ _).symm
          _ ≤ (‖a (t r)‖ * (1 + M) + 1) ^ (2 * p) :=
              pow_le_pow_left₀ (by positivity) (by linarith) _)
    exact hprod.1
  have hcomplex : ((∫ ω, ‖∑ k, a k * X k ω‖ ^ (2 * p) ∂P : ℝ) : ℂ) =
      ∑ t : Fin (2 * p) → ι, ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P := by
    rw [← integral_complex_ofReal]
    simp_rw [norm_pow_two_mul_eq_sum p (fun k ↦ a k * X k _)]
    exact integral_finsetSum Finset.univ fun t _ ↦ hterm_int t
  have hreal_eq : ∫ ω, ‖∑ k, a k * X k ω‖ ^ (2 * p) ∂P =
      ‖∑ t : Fin (2 * p) → ι,
        ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P‖ := by
    simpa [Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)] using
      congrArg norm hcomplex
  rw [hreal_eq]
  have hfactor (t : Fin (2 * p) → ι) :
      ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P =
        (∏ r : Fin (2 * p), conjIf p r (a (t r))) *
          ∏ i ∈ Finset.univ.image t,
            ∫ ω, (∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω)) ∂P := by
    have hsplit (ω : Ω) :
        ∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω) =
          (∏ r : Fin (2 * p), conjIf p r (a (t r))) *
            ∏ i ∈ Finset.univ.image t,
              ∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω) := by
      have hmul : ∀ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω) =
          conjIf p r (a (t r)) * conjIf p r (X (t r) ω) := fun r ↦ by
        dsimp only [conjIf]; split_ifs <;> simp
      simp_rw [hmul, Finset.prod_mul_distrib]
      congr 1
      rw [← Finset.prod_fiberwise_of_maps_to (g := t) (t := Finset.univ.image t)
        (fun r _ ↦ Finset.mem_image_of_mem t (Finset.mem_univ r))]
      refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun r hr ↦ ?_
      rw [(Finset.mem_filter.mp hr).2]
    simp_rw [hsplit]
    rw [integral_const_mul]; congr 1
    set S := Finset.univ.image t
    let g (i : S) (z : ℂ) : ℂ :=
      ∏ r ∈ Finset.univ.filter (fun s ↦ t s = i.1), conjIf p r z
    have hindS : iIndepFun (fun i : S ↦ X i.1) P := hindep.precomp Subtype.val_injective
    have hcomp := hindS.integral_fun_prod_comp (f := g)
      (fun i ↦ (hlp i.1).aestronglyMeasurable.aemeasurable)
      (fun i ↦ Finset.aestronglyMeasurable_fun_prod _ fun r _ ↦
        (continuous_conjIf p r).aestronglyMeasurable)
    have hprod_lhs : (fun ω ↦ ∏ i ∈ S, ∏ r ∈ Finset.univ.filter (fun s ↦ t s = i),
        conjIf p r (X i ω)) = fun ω ↦ ∏ x : S, g x (X x.1 ω) :=
      funext fun ω ↦ (Finset.prod_coe_sort S _).symm
    have hprod_rhs : (∏ i ∈ S, ∫ ω, ∏ r ∈ Finset.univ.filter (fun s ↦ t s = i),
        conjIf p r (X i ω) ∂P) = ∏ x : S, ∫ ω, g x (X x.1 ω) ∂P :=
      (Finset.prod_coe_sort S _).symm
    rw [hprod_lhs, hprod_rhs]; exact hcomp
  have hvanish (t : Fin (2 * p) → ι)
      (hsingle : ¬ ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ t s = t r).card) :
      ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P = 0 := by
    rw [hfactor t]
    push Not at hsingle
    obtain ⟨r₀, hr₀⟩ := hsingle
    have hmem : r₀ ∈ Finset.univ.filter (fun s ↦ t s = t r₀) := by simp
    have hcard1 : (Finset.univ.filter fun s ↦ t s = t r₀).card = 1 := by
      have hpos : 0 < (Finset.univ.filter fun s ↦ t s = t r₀).card := Finset.card_pos.mpr ⟨r₀, hmem⟩
      omega
    obtain ⟨r₁, hr₁⟩ := Finset.card_eq_one.mp hcard1
    have h0 : ∫ ω, (∏ r ∈ Finset.univ.filter (fun s ↦ t s = t r₀), conjIf p r (X (t r₀) ω)) ∂P =
        0 := by
      simp_rw [hr₁, Finset.prod_singleton]
      exact integral_conjIf_eq_zero (hmean (t r₀)) p r₁
    rw [Finset.prod_eq_zero (Finset.mem_image_of_mem t (Finset.mem_univ r₀)) h0, mul_zero]
  set paired : Finset (Fin (2 * p) → ι) := Finset.univ.filter fun t ↦
    ∀ r, 2 ≤ (Finset.univ.filter fun s ↦ t s = t r).card
  have hsum_restrict :
      (∑ t : Fin (2 * p) → ι, ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P) =
        ∑ t ∈ paired, ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P := by
    rw [← Finset.sum_subset (Finset.subset_univ paired)]
    intro t _ ht; exact hvanish t (by simpa [paired] using ht)
  rw [hsum_restrict]
  have hbd_term (t : Fin (2 * p) → ι) :
      ‖∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P‖ ≤
        (1 + M) ^ (2 * p) * ∏ r : Fin (2 * p), ‖a (t r)‖ := by
    rw [hfactor t, norm_mul, norm_prod, norm_prod, mul_comm]
    simp_rw [norm_conjIf]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    have hcard_le : (Finset.univ.image t).card ≤ 2 * p :=
      (Finset.card_image_le).trans (by simp)
    have hfac_le (i : ι) (_ : i ∈ Finset.univ.image t) :
        ‖∫ ω, (∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω)) ∂P‖ ≤ 1 + M := by
      set c := (Finset.univ.filter fun s ↦ t s = i).card
      have hc_le : c ≤ 2 * p := (Finset.card_le_univ _).trans (by simp)
      calc ‖∫ ω, (∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω)) ∂P‖
          ≤ ∫ ω, ‖∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω)‖ ∂P :=
            norm_integral_le_integral_norm _
        _ = ∫ ω, ‖X i ω‖ ^ c ∂P := by
            refine integral_congr_ae (.of_forall fun ω ↦ ?_)
            dsimp only
            rw [norm_prod]; simp_rw [norm_conjIf, Finset.prod_const]; rfl
        _ ≤ ∫ ω, (1 + ‖X i ω‖ ^ (2 * p)) ∂P :=
            integral_mono (integrable_pow_of_memLp hc_le (hlp i))
              ((integrable_const 1).add ((hlp i).integrable_norm_pow (by omega)))
              (fun ω ↦ pow_le_one_add_pow_of_le (norm_nonneg _) hc_le)
        _ = 1 + ∫ ω, ‖X i ω‖ ^ (2 * p) ∂P := by
            rw [integral_add (integrable_const 1) ((hlp i).integrable_norm_pow (by omega)),
              integral_const, probReal_univ, smul_eq_mul, mul_one]
        _ ≤ 1 + M := by linarith [hmom i]
    calc ∏ i ∈ Finset.univ.image t,
            ‖∫ ω, (∏ r ∈ Finset.univ.filter (fun s ↦ t s = i), conjIf p r (X i ω)) ∂P‖
        ≤ ∏ _i ∈ Finset.univ.image t, (1 + M) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) hfac_le
      _ = (1 + M) ^ (Finset.univ.image t).card := by rw [Finset.prod_const]
      _ ≤ (1 + M) ^ (2 * p) := pow_le_pow_right₀ (by linarith) hcard_le
  calc ‖∑ t ∈ paired, ∫ ω, (∏ r : Fin (2 * p), conjIf p r (a (t r) * X (t r) ω)) ∂P‖
      ≤ ∑ t ∈ paired, ((1 + M) ^ (2 * p) * ∏ r : Fin (2 * p), ‖a (t r)‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ ↦ hbd_term t)
    _ = (1 + M) ^ (2 * p) * ∑ t ∈ paired, ∏ r : Fin (2 * p), ‖a (t r)‖ := by rw [← Finset.mul_sum]
    _ ≤ (1 + M) ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p)) * (∑ k, ‖a k‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left (sum_prod_paired_le p (fun k ↦ ‖a k‖) fun _ ↦ norm_nonneg _)
          (pow_nonneg (by linarith) _)
    _ = ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) * (∑ k, ‖a k‖ ^ 2) ^ p := by ring

end LinearMoment

/-! ### Step 1B: `2p`-th moment bounds for off-diagonal and centered quadratic forms -/

section QuadraticMoment

private lemma card_powerset_mem_notMem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k l : ι} (hkl : k ≠ l) :
    4 * ((Finset.univ.powerset.filter fun I : Finset ι ↦ k ∈ I ∧ l ∉ I).card : ℝ) =
      (2 : ℝ) ^ Fintype.card ι := by
  set S : Finset ι := (Finset.univ.erase k).erase l
  have hkS : k ∉ S := by simp [S]
  have hlS : l ∉ S := by simp [S]
  have hcardS : S.card + 2 = Fintype.card ι := by
    have h1 : l ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hkl.symm, Finset.mem_univ l⟩
    have h2 : S.card + 1 = (Finset.univ.erase k).card := Finset.card_erase_add_one h1
    have h3 : (Finset.univ.erase k).card + 1 = (Finset.univ : Finset ι).card :=
      Finset.card_erase_add_one (Finset.mem_univ k)
    have h4 : (Finset.univ : Finset ι).card = Fintype.card ι := Finset.card_univ
    omega
  have hbij : (Finset.univ.powerset.filter fun I : Finset ι ↦ k ∈ I ∧ l ∉ I).card =
      S.powerset.card := by
    refine Finset.card_bij (fun I _ ↦ I.erase k) ?_ ?_ ?_
    · intro I hI
      rcases (Finset.mem_filter.mp hI).2 with ⟨_, hl⟩
      rw [Finset.mem_powerset]
      intro x hx
      have hx' := Finset.mem_erase.mp hx
      exact Finset.mem_erase.mpr ⟨fun hxl ↦ hl (hxl ▸ hx'.2),
        Finset.mem_erase.mpr ⟨hx'.1, Finset.mem_univ x⟩⟩
    · intro I₁ hI₁ I₂ hI₂ heq
      have h1 : k ∈ I₁ := (Finset.mem_filter.mp hI₁).2.1
      have h2 : k ∈ I₂ := (Finset.mem_filter.mp hI₂).2.1
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro J hJ
      have hJS : J ⊆ S := Finset.mem_powerset.mp hJ
      refine ⟨insert k J, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),
        Finset.mem_insert_self k J, fun hl ↦ ?_⟩, ?_⟩
      · rcases Finset.mem_insert.mp hl with hlk | hlJ
        · exact hkl hlk.symm
        · exact hlS (hJS hlJ)
      · exact Finset.erase_insert (fun hkJ ↦ hkS (hJS hkJ))
  rw [hbij, Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat, ← hcardS, pow_add]; ring

private lemma offDiagQuadForm_eq_average_powerset {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℂ) (X : ι → Ω → ℂ) (ω : Ω) :
    offDiagQuadForm B X ω =
      (((4 : ℝ) / (2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) *
        ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ∑ k ∈ I, ∑ l ∈ Iᶜ, star (X k ω) * B k l * X l ω := by
  rw [offDiagQuadForm_def]
  have hinner :
      (∑ I ∈ (Finset.univ : Finset ι).powerset,
          ∑ k ∈ I, ∑ l ∈ Iᶜ, star (X k ω) * B k l * X l ω) =
        ∑ k : ι, ∑ l ∈ Finset.univ.erase k,
          (((Finset.univ.powerset.filter fun I : Finset ι ↦ k ∈ I ∧ l ∉ I).card : ℝ) : ℂ) *
            (star (X k ω) * B k l * X l ω) := by
    have hrewrite (I : Finset ι) :
        (∑ k ∈ I, ∑ l ∈ Iᶜ, star (X k ω) * B k l * X l ω) =
          ∑ k : ι, ∑ l ∈ Finset.univ.erase k,
            if k ∈ I ∧ l ∉ I then star (X k ω) * B k l * X l ω else 0 := by
      rw [← Finset.sum_subset (Finset.subset_univ I)]
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        rw [← Finset.sum_subset (show Iᶜ ⊆ Finset.univ.erase k from fun l hl ↦
          Finset.mem_erase.mpr ⟨fun hlk ↦ (Finset.mem_compl.mp hl) (hlk ▸ hk), Finset.mem_univ l⟩)]
        · refine Finset.sum_congr rfl fun l hl ↦ by simp [hk, Finset.mem_compl.mp hl]
        · intro l _ hl; simp [not_not.mp (by simpa [Finset.mem_compl] using hl)]
      · intro k _ hk; simp [hk]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hkl : k ≠ l := (Finset.mem_erase.mp hl).1.symm
  have hc := card_powerset_mem_notMem hkl
  have hcC : (((4 : ℝ) / (2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) *
      (((Finset.univ.powerset.filter fun I : Finset ι ↦ k ∈ I ∧ l ∉ I).card : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_one]; congr 1
    rw [div_mul_eq_mul_div, hc, div_self (by positivity)]
  rw [← mul_assoc, hcC, one_mul]

/-- **`2p`-th moment bound for off-diagonal quadratic forms** of mutually independent centered
complex random variables via `Finset.powerset` decoupling. -/
theorem integral_norm_offDiagQuadForm_pow_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {P : Measure Ω} {X : ι → Ω → ℂ} {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M)
    (hindep : iIndepFun X P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hlp : ∀ k, MemLp (X k) ((2 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ k, ∫ ω, ‖X k ω‖ ^ (2 * p) ∂P ≤ M) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P ≤
      (4 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)) ^ 2) *
        (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p := by
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  set C₁ : ℝ := (2 * p : ℝ) ^ (2 * p) * (1 + M) ^ (2 * p)
  have hC₁_nonneg : 0 ≤ C₁ := by positivity
  -- Transfer to product space `Measure.pi (fun k ↦ P.map (X k))`
  let μ : ι → Measure ℂ := fun k ↦ P.map (X k)
  let _ : ∀ k, IsProbabilityMeasure (μ k) := fun k ↦
    (Measure.isProbabilityMeasure_map_iff
      (hlp k).aestronglyMeasurable.aemeasurable).mpr inferInstance
  let Pπ : Measure (ι → ℂ) := Measure.pi μ
  have hX_aem : AEMeasurable (fun ω k ↦ X k ω) P :=
    aemeasurable_pi_iff.mpr fun k ↦ (hlp k).aestronglyMeasurable.aemeasurable
  have hmap_eq : P.map (fun ω k ↦ X k ω) = Pπ :=
    hindep.map_fun_eq_pi_map fun k ↦ (hlp k).aestronglyMeasurable.aemeasurable
  have hmean_μ (k : ι) : ∫ z : ℂ, z ∂μ k = 0 := by
    have h := integral_map (hlp k).aestronglyMeasurable.aemeasurable
      (aestronglyMeasurable_id (μ := μ k))
    simpa only [id_eq] using h.trans (hmean k)
  have hlp_μ (k : ι) : MemLp (id : ℂ → ℂ) ((2 * p : ℕ) : ℝ≥0∞) (μ k) :=
    (memLp_map_measure_iff aestronglyMeasurable_id (hlp k).aestronglyMeasurable.aemeasurable).mpr
      (hlp k)
  have hmom_μ (k : ι) : ∫ z : ℂ, ‖z‖ ^ (2 * p) ∂μ k ≤ M := by
    have h := integral_map (hlp k).aestronglyMeasurable.aemeasurable
      ((continuous_norm.pow (2 * p)).aestronglyMeasurable (μ := μ k))
    exact h.trans_le (hmom k)
  -- Decoupled bound for a fixed subset `I : Finset ι`
  have hdecoupled (I : Finset ι) :
      Integrable (fun x : ι → ℂ ↦ ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p)) Pπ ∧
      ∫ x : ι → ℂ, ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) ∂Pπ ≤
        C₁ ^ 2 * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℂ) (fun k : ι ↦ k ∈ I)
    let μ₁ : Measure ({k : ι // k ∈ I} → ℂ) := Measure.pi fun k : {k : ι // k ∈ I} ↦ μ k.1
    let μ₂ : Measure ({l : ι // ¬ l ∈ I} → ℂ) := Measure.pi fun l : {l : ι // ¬ l ∈ I} ↦ μ l.1
    have hmpe : MeasurePreserving e Pπ (μ₁.prod μ₂) := by
      convert measurePreserving_piEquivPiSubtypeProd μ (fun k : ι ↦ k ∈ I)
    let a (y : {l : ι // ¬ l ∈ I} → ℂ) (k : {k : ι // k ∈ I}) : ℂ :=
      ∑ l : {l : ι // ¬ l ∈ I}, B k.1 l.1 * y l
    let F (u : ({k : ι // k ∈ I} → ℂ) × ({l : ι // ¬ l ∈ I} → ℂ)) : ℂ :=
      ∑ k : {k : ι // k ∈ I}, a u.2 k * star (u.1 k)
    have hFeq (x : ι → ℂ) :
        ∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l = F (e x) := by
      dsimp only [F, a, e]
      rw [← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      have hcompl : (Finset.univ : Finset {l : ι // ¬ l ∈ I}).map
          ⟨Subtype.val, Subtype.val_injective⟩ = Iᶜ := by
        ext l; simp [Finset.mem_compl]
      rw [← hcompl, Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ by
        simp [MeasurableEquiv.piEquivPiSubtypeProd]; ring
    have hind₁ : iIndepFun (fun k : {k : ι // k ∈ I} ↦ fun w : ({k : ι // k ∈ I} → ℂ) ↦ star (w k))
        μ₁ :=
      (iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id).comp
        (fun _ ↦ star) (fun _ ↦ Complex.continuous_conj.measurable)
    have hind₂ : iIndepFun (fun l : {l : ι // ¬ l ∈ I} ↦ fun y : ({l : ι // ¬ l ∈ I} → ℂ) ↦ y l)
        μ₂ :=
      iIndepFun_pi (X := fun _ ↦ (id : ℂ → ℂ)) fun _ ↦ aemeasurable_id
    have heval₁ (k : {k : ι // k ∈ I}) :=
      measurePreserving_eval (fun k : {k : ι // k ∈ I} ↦ μ k.1) k
    have heval₂ (l : {l : ι // ¬ l ∈ I}) :=
      measurePreserving_eval (fun l : {l : ι // ¬ l ∈ I} ↦ μ l.1) l
    have heval₁_int (k : {k : ι // k ∈ I}) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (g : ℂ → E) (hg : AEStronglyMeasurable g (μ k.1)) :
        ∫ w : ({k : ι // k ∈ I} → ℂ), g (w k) ∂μ₁ = ∫ z : ℂ, g z ∂μ k.1 := by
      rw [← (heval₁ k).map_eq]
      exact (integral_map (measurable_pi_apply k).aemeasurable
        (by rwa [(heval₁ k).map_eq])).symm
    have heval₂_int (l : {l : ι // ¬ l ∈ I}) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        (g : ℂ → E) (hg : AEStronglyMeasurable g (μ l.1)) :
        ∫ y : ({l : ι // ¬ l ∈ I} → ℂ), g (y l) ∂μ₂ = ∫ z : ℂ, g z ∂μ l.1 := by
      rw [← (heval₂ l).map_eq]
      exact (integral_map (measurable_pi_apply l).aemeasurable
        (by rwa [(heval₂ l).map_eq])).symm
    have hinner (y : {l : ι // ¬ l ∈ I} → ℂ) :
        ∫ w, ‖F (w, y)‖ ^ (2 * p) ∂μ₁ ≤ C₁ * (∑ k : {k : ι // k ∈ I}, ‖a y k‖ ^ 2) ^ p :=
      integral_norm_linear_sum_pow_le hp hM hind₁
        (fun k ↦ by
          simp only [Complex.star_def]
          rw [integral_conj, heval₁_int k (fun z : ℂ ↦ z) aestronglyMeasurable_id,
            hmean_μ k.1, map_zero])
        (fun k ↦ ((hlp_μ k.1).comp_measurePreserving (heval₁ k)).star)
        (fun k ↦ by
          simp only [norm_star]
          exact (heval₁_int k (fun z : ℂ ↦ ‖z‖ ^ (2 * p))
            ((continuous_norm.pow (2 * p)).aestronglyMeasurable)).trans_le (hmom_μ k.1))
        (a y)
    have ha_bd (k : {k : ι // k ∈ I}) :
        ∫ y, (‖a y k‖ ^ 2) ^ p ∂μ₂ ≤
          (C₁ ^ (1 / (p : ℝ)) * ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p := by
      have hlin := integral_norm_linear_sum_pow_le hp hM hind₂
        (fun l ↦ (heval₂_int l (fun z : ℂ ↦ z) aestronglyMeasurable_id).trans (hmean_μ l.1))
        (fun l ↦ (hlp_μ l.1).comp_measurePreserving (heval₂ l))
        (fun l ↦ (heval₂_int l (fun z : ℂ ↦ ‖z‖ ^ (2 * p))
          ((continuous_norm.pow (2 * p)).aestronglyMeasurable)).trans_le (hmom_μ l.1))
        (fun l ↦ B k.1 l.1)
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrhs : (C₁ ^ (1 / (p : ℝ)) * ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p =
          C₁ * (∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p := by
        rw [mul_pow, ← Real.rpow_natCast (C₁ ^ _), ← Real.rpow_mul hC₁_nonneg,
          one_div_mul_cancel hpne, Real.rpow_one]
      have hpow : ∀ y : {l : ι // ¬ l ∈ I} → ℂ, (‖a y k‖ ^ 2) ^ p = ‖a y k‖ ^ (2 * p) := fun y ↦ by
        rw [← pow_mul]
      rw [hrhs]; simp_rw [hpow]; exact hlin
    have ha_meas (k : {k : ι // k ∈ I}) : Measurable (fun y : ({l : ι // ¬ l ∈ I} → ℂ) ↦ a y k) :=
      Finset.measurable_sum Finset.univ fun l _ ↦ measurable_const.mul (measurable_pi_apply l)
    have ha_int (k : {k : ι // k ∈ I}) : Integrable (fun y ↦ (‖a y k‖ ^ 2) ^ p) μ₂ := by
      have hsum_lp : MemLp (fun y ↦ a y k) ((2 * p : ℕ) : ℝ≥0∞) μ₂ :=
        memLp_finsetSum Finset.univ fun l _ ↦
          ((hlp_μ l.1).comp_measurePreserving (heval₂ l)).const_mul (B k.1 l.1)
      have h2p := hsum_lp.integrable_norm_pow (by omega : 2 * p ≠ 0)
      simpa only [← pow_mul, mul_comm 2 p] using h2p
    have houter := integral_sum_nonneg_pow_le_zero hp
      (s := (Finset.univ : Finset {k : ι // k ∈ I}))
      (f := fun k y ↦ ‖a y k‖ ^ 2)
      (B := fun k ↦ C₁ ^ (1 / (p : ℝ)) * ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2)
      (fun _ _ _ ↦ sq_nonneg _)
      (fun k _ ↦ ((ha_meas k).norm.pow_const 2).aestronglyMeasurable)
      (fun k _ ↦ ha_int k)
      (fun k _ ↦ mul_nonneg (Real.rpow_nonneg hC₁_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      (fun k _ ↦ ha_bd k)
    have hF_meas : Measurable (fun u : ({k : ι // k ∈ I} → ℂ) × ({l : ι // ¬ l ∈ I} → ℂ) ↦
        ‖F u‖ ^ (2 * p)) := by
      refine (Finset.measurable_sum Finset.univ fun k _ ↦ ?_).norm.pow_const (2 * p)
      exact ((ha_meas k).comp measurable_snd).mul
        (Complex.continuous_conj.measurable.comp ((measurable_pi_apply k).comp measurable_fst))
    have hF_prod_int : Integrable (fun u ↦ ‖F u‖ ^ (2 * p)) (μ₁.prod μ₂) := by
      refine (integrable_prod_iff' hF_meas.aestronglyMeasurable).mpr ⟨ae_of_all _ fun y ↦ ?_, ?_⟩
      · have hlp1 : MemLp (fun w ↦ F (w, y)) ((2 * p : ℕ) : ℝ≥0∞) μ₁ :=
          memLp_finsetSum Finset.univ fun k _ ↦
            (((hlp_μ k.1).comp_measurePreserving (heval₁ k)).star).const_mul (a y k)
        exact hlp1.integrable_norm_pow (by omega : 2 * p ≠ 0)
      · have hsm : StronglyMeasurable
            (Function.uncurry fun (w : {k : ι // k ∈ I} → ℂ) (y : {l : ι // ¬ l ∈ I} → ℂ) ↦
              ‖‖F (w, y)‖ ^ (2 * p)‖) := hF_meas.norm.stronglyMeasurable
        refine (houter.1.const_mul C₁).mono' hsm.integral_prod_left.aestronglyMeasurable
          (ae_of_all _ fun y ↦ ?_)
        have hnn : ∀ w, ‖‖F (w, y)‖ ^ (2 * p)‖ = ‖F (w, y)‖ ^ (2 * p) := fun w ↦
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)
        simp_rw [hnn]
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ pow_nonneg (norm_nonneg _) _)]
        exact hinner y
    have hF_int_le : ∫ u, ‖F u‖ ^ (2 * p) ∂(μ₁.prod μ₂) ≤
        C₁ ^ 2 * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p := by
      rw [integral_prod_symm _ hF_prod_int]
      have h1 : ∫ y, ∫ w, ‖F (w, y)‖ ^ (2 * p) ∂μ₁ ∂μ₂ ≤
          ∫ y, C₁ * (∑ k : {k : ι // k ∈ I}, ‖a y k‖ ^ 2) ^ p ∂μ₂ :=
        integral_mono hF_prod_int.swap.integral_prod_left (houter.1.const_mul C₁) hinner
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have h2 : (∑ k : {k : ι // k ∈ I},
            C₁ ^ (1 / (p : ℝ)) * ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p =
          C₁ * (∑ k : {k : ι // k ∈ I}, ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p := by
        rw [← Finset.mul_sum, mul_pow, ← Real.rpow_natCast (C₁ ^ _), ← Real.rpow_mul hC₁_nonneg,
          one_div_mul_cancel hpne, Real.rpow_one]
      have hsum_sub : (∑ k : {k : ι // k ∈ I}, ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ≤
          ∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2 := by
        calc (∑ k : {k : ι // k ∈ I}, ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2)
            = ∑ k ∈ I, ∑ l : {l : ι // ¬ l ∈ I}, ‖B k l.1‖ ^ 2 :=
              Finset.sum_coe_sort I (fun k ↦ ∑ l : {l : ι // ¬ l ∈ I}, ‖B k l.1‖ ^ 2)
          _ ≤ ∑ k ∈ I, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
              have hsub : (Finset.univ : Finset {l : ι // ¬ l ∈ I}).map
                  ⟨Subtype.val, Subtype.val_injective⟩ ⊆ Finset.univ.erase k := fun l hl ↦ by
                obtain ⟨⟨l', hl'⟩, -, hl_eq⟩ := Finset.mem_map.mp hl
                dsimp only [Function.Embedding.coeFn_mk] at hl_eq
                subst hl_eq
                exact Finset.mem_erase.mpr ⟨fun hlk ↦ hl' (hlk ▸ hk), Finset.mem_univ l'⟩
              have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub
                (f := fun l : ι ↦ ‖B k l‖ ^ 2) (fun _ _ _ ↦ sq_nonneg _)
              simpa only [Finset.sum_map, Function.Embedding.coeFn_mk] using hle
          _ ≤ ∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2 :=
              Finset.sum_le_univ_sum_of_nonneg fun k ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      calc ∫ y, ∫ w, ‖F (w, y)‖ ^ (2 * p) ∂μ₁ ∂μ₂
          ≤ C₁ * ∫ y, (∑ k : {k : ι // k ∈ I}, ‖a y k‖ ^ 2) ^ p ∂μ₂ := by
            rwa [integral_const_mul] at h1
        _ ≤ C₁ * (C₁ * (∑ k : {k : ι // k ∈ I}, ∑ l : {l : ι // ¬ l ∈ I}, ‖B k.1 l.1‖ ^ 2) ^ p) :=
            mul_le_mul_of_nonneg_left (h2 ▸ houter.2) hC₁_nonneg
        _ ≤ C₁ ^ 2 * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p := by
            rw [← mul_assoc, ← sq]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
              (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hsum_sub p)
              (sq_nonneg C₁)
    simp_rw [hFeq]
    exact ⟨(hmpe.integrable_comp_emb e.measurableEmbedding).mpr hF_prod_int,
      (hmpe.integral_comp' (fun u ↦ ‖F u‖ ^ (2 * p))).trans_le hF_int_le⟩
  -- Combine over powerset via discrete Jensen
  have hlhs_meas :
      Measurable (fun x : ι → ℂ ↦ ‖offDiagQuadForm B (fun k x ↦ x k) x‖ ^ (2 * p)) := by
    simp only [offDiagQuadForm_def]
    refine (Finset.measurable_sum Finset.univ fun k _ ↦
      Finset.measurable_sum (Finset.univ.erase k) fun l _ ↦ ?_).norm.pow_const (2 * p)
    exact ((Complex.continuous_conj.measurable.comp (measurable_pi_apply k)).mul_const (B k l)).mul
      (measurable_pi_apply l)
  have hpush : ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P =
      ∫ x : ι → ℂ, ‖offDiagQuadForm B (fun k x ↦ x k) x‖ ^ (2 * p) ∂Pπ := by
    rw [← hmap_eq, integral_map hX_aem hlhs_meas.aestronglyMeasurable]
    simp only [offDiagQuadForm_def]
  rw [hpush]
  set Np : ℝ := (2 : ℝ) ^ Fintype.card ι
  have hNp_pos : 0 < Np := by positivity
  have hcard_pow : ((Finset.univ : Finset ι).powerset.card : ℝ) = Np := by
    simp [Np]
  have hpt (x : ι → ℂ) :
      ‖offDiagQuadForm B (fun k x ↦ x k) x‖ ^ (2 * p) ≤
        4 ^ (2 * p) * Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) := by
    rw [offDiagQuadForm_eq_average_powerset B (fun k x ↦ x k) x, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow, div_pow]
    have htri : ‖∑ I ∈ (Finset.univ : Finset ι).powerset,
        ∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ≤
        ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ := norm_sum_le _ _
    have hjensen := (convexOn_pow (𝕜 := ℝ) (2 * p)).map_sum_le
      (t := (Finset.univ : Finset ι).powerset)
      (w := fun _ ↦ Np⁻¹)
      (p := fun I ↦ ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖)
      (fun _ _ ↦ inv_nonneg.mpr hNp_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, hcard_pow, mul_inv_cancel₀ hNp_pos.ne'])
      (fun _ _ ↦ norm_nonneg _)
    simp only [smul_eq_mul, ← Finset.mul_sum] at hjensen
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri (2 * p)
    have hmul := mul_le_mul_of_nonneg_left hpow (pow_nonneg (inv_nonneg.mpr hNp_pos.le) (2 * p))
    rw [← mul_pow, ← mul_pow] at hmul
    have hcomb : (Np⁻¹) ^ (2 * p) *
        ‖∑ I ∈ (Finset.univ : Finset ι).powerset,
          ∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) ≤
        Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) := by
      rw [← mul_pow]; exact hmul.trans hjensen
    calc (4 : ℝ) ^ (2 * p) / Np ^ (2 * p) *
          ‖∑ I ∈ (Finset.univ : Finset ι).powerset,
            ∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p)
        = (4 : ℝ) ^ (2 * p) * ((Np⁻¹) ^ (2 * p) *
          ‖∑ I ∈ (Finset.univ : Finset ι).powerset,
            ∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p)) := by
            rw [div_eq_mul_inv, inv_pow]; ring
      _ ≤ (4 : ℝ) ^ (2 * p) * (Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
            ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p)) :=
          mul_le_mul_of_nonneg_left hcomb (by positivity)
      _ = 4 ^ (2 * p) * Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
            ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) := by ring
  have hrhs_int : Integrable (fun x : ι → ℂ ↦ 4 ^ (2 * p) * Np⁻¹ *
      ∑ I ∈ (Finset.univ : Finset ι).powerset,
        ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p)) Pπ :=
    (integrable_finsetSum _ fun I _ ↦ (hdecoupled I).1).const_mul _
  have hlhs_int : Integrable (fun x : ι → ℂ ↦ ‖offDiagQuadForm B (fun k x ↦ x k) x‖ ^ (2 * p)) Pπ :=
    hrhs_int.mono' hlhs_meas.aestronglyMeasurable (ae_of_all Pπ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt x)
  calc ∫ x : ι → ℂ, ‖offDiagQuadForm B (fun k x ↦ x k) x‖ ^ (2 * p) ∂Pπ
      ≤ ∫ x : ι → ℂ, 4 ^ (2 * p) * Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) ∂Pπ :=
        integral_mono hlhs_int hrhs_int hpt
    _ = 4 ^ (2 * p) * Np⁻¹ * ∑ I ∈ (Finset.univ : Finset ι).powerset,
          ∫ x : ι → ℂ, ‖∑ k ∈ I, ∑ l ∈ Iᶜ, star (x k) * B k l * x l‖ ^ (2 * p) ∂Pπ := by
        rw [integral_const_mul, integral_finsetSum _ fun I _ ↦ (hdecoupled I).1]
    _ ≤ 4 ^ (2 * p) * Np⁻¹ * ∑ _I ∈ (Finset.univ : Finset ι).powerset,
          (C₁ ^ 2 * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun I _ ↦ (hdecoupled I).2) (by positivity)
    _ = (4 ^ (2 * p) * C₁ ^ 2) * (∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2) ^ p := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard_pow]
        field_simp [hNp_pos.ne']

/-- Centered quadratic form `∑ k, ∑ l, star (X k) * B k l * X l - ∑ k, (∫ ‖X k‖²) * B k k`. -/
def centeredQuadForm {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (B : Matrix ι ι ℂ) (X : ι → Ω → ℂ) (ω : Ω) : ℂ :=
  randomQuadForm B X ω - ∑ k, ((∫ ω', ‖X k ω'‖ ^ 2 ∂P : ℝ) : ℂ) * B k k

/-- Definitional expansion of `ProbabilityTheory.centeredQuadForm`. -/
theorem centeredQuadForm_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (P : Measure Ω)
    (B : Matrix ι ι ℂ) (X : ι → Ω → ℂ) (ω : Ω) :
    centeredQuadForm P B X ω =
      randomQuadForm B X ω - ∑ k, ((∫ ω', ‖X k ω'‖ ^ 2 ∂P : ℝ) : ℂ) * B k k := (rfl)

@[simp, grind =] theorem centeredQuadForm_zero_left {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (P : Measure Ω) (X : ι → Ω → ℂ) (ω : Ω) :
    centeredQuadForm P (0 : Matrix ι ι ℂ) X ω = 0 := by simp [centeredQuadForm_def]

/-- Constant for the `2p`-th moment bound of `centeredQuadForm`. -/
def centeredQuadFormMomentConst (p : ℕ) (M : ℝ) : ℝ :=
  2 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + 2 ^ (2 * p) * (1 + 2 * M)) ^ (2 * p) +
    4 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + (1 + M)) ^ (2 * p)) ^ 2)

/-- Definitional expansion of `ProbabilityTheory.centeredQuadFormMomentConst`. -/
theorem centeredQuadFormMomentConst_def (p : ℕ) (M : ℝ) :
    centeredQuadFormMomentConst p M =
      2 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + 2 ^ (2 * p) * (1 + 2 * M)) ^ (2 * p) +
        4 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + (1 + M)) ^ (2 * p)) ^ 2) := (rfl)

theorem centeredQuadFormMomentConst_nonneg (p : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ centeredQuadFormMomentConst p M := by
  rw [centeredQuadFormMomentConst_def]; positivity

/-- **`2p`-th moment bound for centered full quadratic forms** of mutually independent centered
complex random variables with uniform `L^{4p}` moments `≤ M`. -/
theorem integral_norm_centeredQuadForm_pow_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} {X : ι → Ω → ℂ} {p : ℕ} (hp : 1 ≤ p) {M : ℝ} (hM : 0 ≤ M)
    (hindep : iIndepFun X P) (hmean : ∀ k, ∫ ω, X k ω ∂P = 0)
    (hlp : ∀ k, MemLp (X k) ((4 * p : ℕ) : ℝ≥0∞) P)
    (hmom : ∀ k, ∫ ω, ‖X k ω‖ ^ (4 * p) ∂P ≤ M) (B : Matrix ι ι ℂ) :
    ∫ ω, ‖centeredQuadForm P B X ω‖ ^ (2 * p) ∂P ≤
      centeredQuadFormMomentConst p M * (∑ k, ∑ l, ‖B k l‖ ^ 2) ^ p := by
  classical
  let _ : IsProbabilityMeasure P := hindep.isProbabilityMeasure
  let Y (k : ι) (ω : Ω) : ℂ := ((‖X k ω‖ ^ 2 - ∫ ω', ‖X k ω'‖ ^ 2 ∂P : ℝ) : ℂ)
  have hsplit (ω : Ω) : centeredQuadForm P B X ω =
      (∑ k, B k k * Y k ω) + offDiagQuadForm B X ω := by
    rw [centeredQuadForm_def, randomQuadForm_eq_sum_diag_add_offDiagQuadForm,
      sub_eq_add_neg, add_right_comm, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsq : star (X k ω) * X k ω = ((‖X k ω‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    simp only [Y, Complex.ofReal_sub]; linear_combination B k k * hsq
  have hlp2p (k : ι) : MemLp (X k) ((2 * p : ℕ) : ℝ≥0∞) P :=
    (hlp k).mono_exponent (Nat.cast_le.mpr (by omega))
  have hmom2p (k : ι) : ∫ ω, ‖X k ω‖ ^ (2 * p) ∂P ≤ 1 + M := by
    calc ∫ ω, ‖X k ω‖ ^ (2 * p) ∂P
        ≤ ∫ ω, (1 + ‖X k ω‖ ^ (4 * p)) ∂P :=
          integral_mono (integrable_pow_of_memLp (by omega : 2 * p ≤ 4 * p) (hlp k))
            ((integrable_const 1).add ((hlp k).integrable_norm_pow (by omega)))
            (fun ω ↦ pow_le_one_add_pow_of_le (norm_nonneg _) (by omega))
      _ = 1 + ∫ ω, ‖X k ω‖ ^ (4 * p) ∂P := by
          rw [integral_add (integrable_const 1) ((hlp k).integrable_norm_pow (by omega)),
            integral_const, probReal_univ, smul_eq_mul, mul_one]
      _ ≤ 1 + M := by linarith [hmom k]
  have hY_indep : iIndepFun Y P :=
    hindep.comp (fun k z ↦ ((‖z‖ ^ 2 - ∫ ω', ‖X k ω'‖ ^ 2 ∂P : ℝ) : ℂ))
      (fun k ↦ by fun_prop)
  have hY_mean (k : ι) : ∫ ω, Y k ω ∂P = 0 := by
    simp only [Y, integral_complex_ofReal]
    rw [integral_sub (integrable_pow_of_memLp (by omega : 2 ≤ 4 * p) (hlp k)) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self, Complex.ofReal_zero]
  have hY_int2p (k : ι) : Integrable (fun ω ↦ ‖Y k ω‖ ^ (2 * p)) P ∧
      ∫ ω, ‖Y k ω‖ ^ (2 * p) ∂P ≤ 2 ^ (2 * p) * (1 + 2 * M) := by
    set s := ∫ ω', ‖X k ω'‖ ^ 2 ∂P
    have hs_nn : 0 ≤ s := integral_nonneg fun _ ↦ sq_nonneg _
    have hpt (ω : Ω) : ‖Y k ω‖ ^ (2 * p) ≤ 2 ^ (2 * p) * (‖X k ω‖ ^ (4 * p) + s ^ (2 * p)) := by
      have h1 : ‖Y k ω‖ ≤ ‖X k ω‖ ^ 2 + s := by
        simp only [Y, Complex.norm_real, Real.norm_eq_abs]
        exact (abs_sub _ _).trans (by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg hs_nn])
      have hsum_le_max : ‖X k ω‖ ^ 2 + s ≤ 2 * max (‖X k ω‖ ^ 2) s := by
        linarith [le_max_left (‖X k ω‖ ^ 2) s, le_max_right (‖X k ω‖ ^ 2) s]
      have h2 : (‖X k ω‖ ^ 2 + s) ^ (2 * p) ≤
          2 ^ (2 * p) * ((‖X k ω‖ ^ 2) ^ (2 * p) + s ^ (2 * p)) := by
        calc (‖X k ω‖ ^ 2 + s) ^ (2 * p) ≤ (2 * max (‖X k ω‖ ^ 2) s) ^ (2 * p) :=
              pow_le_pow_left₀ (add_nonneg (sq_nonneg _) hs_nn) hsum_le_max _
          _ = 2 ^ (2 * p) * (max (‖X k ω‖ ^ 2) s) ^ (2 * p) := mul_pow _ _ _
          _ ≤ 2 ^ (2 * p) * ((‖X k ω‖ ^ 2) ^ (2 * p) + s ^ (2 * p)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases le_total (‖X k ω‖ ^ 2) s with hle | hle
              · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
              · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
      calc ‖Y k ω‖ ^ (2 * p) ≤ (‖X k ω‖ ^ 2 + s) ^ (2 * p) := pow_le_pow_left₀ (norm_nonneg _) h1 _
        _ ≤ 2 ^ (2 * p) * (‖X k ω‖ ^ (4 * p) + s ^ (2 * p)) := by
            rwa [← pow_mul, show 2 * (2 * p) = 4 * p by ring] at h2
    have hdom : Integrable (fun ω ↦ 2 ^ (2 * p) * (‖X k ω‖ ^ (4 * p) + s ^ (2 * p))) P :=
      (((hlp k).integrable_norm_pow (by omega)).add (integrable_const _)).const_mul _
    have hY_meas : AEStronglyMeasurable (Y k) P :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((hlp k).aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const)
    have hint : Integrable (fun ω ↦ ‖Y k ω‖ ^ (2 * p)) P :=
      hdom.mono' (hY_meas.norm.pow (2 * p)) (ae_of_all P fun ω ↦ by
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt ω)
    have hs_pow : s ^ (2 * p) ≤ 1 + M := by
      have hj := (convexOn_pow (𝕜 := ℝ) (2 * p)).map_integral_le (μ := P)
        (g := fun t : ℝ ↦ t ^ (2 * p)) (f := fun ω ↦ ‖X k ω‖ ^ 2)
        (continuousOn_pow (2 * p)) isClosed_Ici (ae_of_all P fun _ ↦ sq_nonneg _)
        (integrable_pow_of_memLp (by omega : 2 ≤ 4 * p) (hlp k))
        (by
          have h4 := (hlp k).integrable_norm_pow (by omega : 4 * p ≠ 0)
          simpa only [Function.comp_def, ← pow_mul, show 2 * (2 * p) = 4 * p by ring] using h4)
      simp only [← pow_mul, show 2 * (2 * p) = 4 * p by ring] at hj
      exact hj.trans ((hmom k).trans (le_add_of_nonneg_left zero_le_one))
    refine ⟨hint, (integral_mono hint hdom hpt).trans ?_⟩
    rw [integral_const_mul, integral_add ((hlp k).integrable_norm_pow (by omega))
      (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (by linarith [hmom k, hs_pow]) (by positivity)
  have hY_lp (k : ι) : MemLp (Y k) ((2 * p : ℕ) : ℝ≥0∞) P :=
    memLp_of_integral_norm_pow_le (by omega)
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        (((hlp k).aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const))
      (hY_int2p k).1
  have hdiag := integral_norm_linear_sum_pow_le hp (by positivity) hY_indep hY_mean hY_lp
    (fun k ↦ (hY_int2p k).2) (fun k ↦ B k k)
  have hoff := integral_norm_offDiagQuadForm_pow_le hp (by positivity) hindep hmean hlp2p hmom2p B
  have hpt_add (ω : Ω) : ‖centeredQuadForm P B X ω‖ ^ (2 * p) ≤
      2 ^ (2 * p) * (‖∑ k, B k k * Y k ω‖ ^ (2 * p) + ‖offDiagQuadForm B X ω‖ ^ (2 * p)) := by
    rw [hsplit ω]
    have h1 := norm_add_le (∑ k, B k k * Y k ω) (offDiagQuadForm B X ω)
    set u := ‖∑ k, B k k * Y k ω‖; set v := ‖offDiagQuadForm B X ω‖
    calc ‖(∑ k, B k k * Y k ω) + offDiagQuadForm B X ω‖ ^ (2 * p)
        ≤ (2 * max u v) ^ (2 * p) :=
          pow_le_pow_left₀ (norm_nonneg _)
            (h1.trans (by linarith [le_max_left u v, le_max_right u v])) _
      _ = 2 ^ (2 * p) * (max u v) ^ (2 * p) := mul_pow _ _ _
      _ ≤ 2 ^ (2 * p) * (u ^ (2 * p) + v ^ (2 * p)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases le_total u v with hle | hle
          · rw [max_eq_right hle]; exact le_add_of_nonneg_left (by positivity)
          · rw [max_eq_left hle]; exact le_add_of_nonneg_right (by positivity)
  have hdiag_int : Integrable (fun ω ↦ ‖∑ k, B k k * Y k ω‖ ^ (2 * p)) P :=
    (memLp_finsetSum Finset.univ fun k _ ↦
      (hY_lp k).const_mul (B k k)).integrable_norm_pow (by omega)
  have hoff_int : Integrable (fun ω ↦ ‖offDiagQuadForm B X ω‖ ^ (2 * p)) P := by
    have hprod_lp (k l : ι) :
        MemLp (fun ω ↦ star (X k ω) * B k l * X l ω) ((2 * p : ℕ) : ℝ≥0∞) P := by
      have : ENNReal.HolderTriple ((4 * p : ℕ) : ℝ≥0∞) ((4 * p : ℕ) : ℝ≥0∞)
          ((2 * p : ℕ) : ℝ≥0∞) := by
        refine .of_toReal ?_
        have h4 : (((4 * p : ℕ) : ℝ≥0∞)).toReal = (4 * p : ℝ) := by
          rw [ENNReal.toReal_natCast]; push_cast; ring
        have h2 : (((2 * p : ℕ) : ℝ≥0∞)).toReal = (2 * p : ℝ) := by
          rw [ENNReal.toReal_natCast]; push_cast; ring
        rw [Real.holderTriple_iff, h4, h2]
        have hp0 : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
        exact ⟨by field_simp; ring, by positivity, by positivity⟩
      have h1 : MemLp (fun ω ↦ star (X k ω) * X l ω) ((2 * p : ℕ) : ℝ≥0∞) P :=
        (hlp k).star.fun_mul (hlp l)
      simpa [mul_comm, mul_left_comm, mul_assoc] using h1.const_mul (B k l)
    have h := (memLp_finsetSum Finset.univ fun k _ ↦
      memLp_finsetSum (Finset.univ.erase k) fun l _ ↦ hprod_lp k l).integrable_norm_pow (by omega)
    simpa only [offDiagQuadForm_def] using h
  have hcent_int : Integrable (fun ω ↦ ‖centeredQuadForm P B X ω‖ ^ (2 * p)) P := by
    refine ((hdiag_int.add hoff_int).const_mul (2 ^ (2 * p))).mono' ?_ (ae_of_all P fun ω ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]; exact hpt_add ω)
    have hcm : AEStronglyMeasurable (centeredQuadForm P B X) P := by
      rw [show centeredQuadForm P B X = fun ω ↦ (∑ k, B k k * Y k ω) + offDiagQuadForm B X ω from
        funext hsplit]
      refine (Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
        (hY_lp k).aestronglyMeasurable.const_mul _).add ?_
      have hoff_m : AEStronglyMeasurable
          (fun ω ↦ ∑ k : ι, ∑ l ∈ Finset.univ.erase k, star (X k ω) * B k l * X l ω) P :=
        Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦
          Finset.aestronglyMeasurable_fun_sum _ fun l _ ↦
            (((hlp k).star.aestronglyMeasurable.mul_const _).mul (hlp l).aestronglyMeasurable)
      have hoff_eq : offDiagQuadForm B X =
          fun ω ↦ ∑ k : ι, ∑ l ∈ Finset.univ.erase k, star (X k ω) * B k l * X l ω :=
        funext fun ω ↦ offDiagQuadForm_def B X ω
      rw [hoff_eq]
      exact hoff_m
    exact hcm.norm.pow (2 * p)
  have hdiag_sum_le : ∑ k : ι, ‖B k k‖ ^ 2 ≤ ∑ k, ∑ l, ‖B k l‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖B k l‖) (Finset.mem_univ k)
  have hoff_sum_le : ∑ k, ∑ l ∈ Finset.univ.erase k, ‖B k l‖ ^ 2 ≤ ∑ k, ∑ l, ‖B k l‖ ^ 2 :=
    Finset.sum_le_sum fun k _ ↦
      Finset.sum_le_univ_sum_of_nonneg fun l ↦ sq_nonneg ‖B k l‖
  calc ∫ ω, ‖centeredQuadForm P B X ω‖ ^ (2 * p) ∂P
      ≤ 2 ^ (2 * p) * (∫ ω, ‖∑ k, B k k * Y k ω‖ ^ (2 * p) ∂P +
          ∫ ω, ‖offDiagQuadForm B X ω‖ ^ (2 * p) ∂P) := by
        rw [← integral_add hdiag_int hoff_int, ← integral_const_mul]
        exact integral_mono hcent_int ((hdiag_int.add hoff_int).const_mul _) hpt_add
    _ ≤ 2 ^ (2 * p) * (((2 * p : ℝ) ^ (2 * p) * (1 + 2 ^ (2 * p) * (1 + 2 * M)) ^ (2 * p)) *
            (∑ k, ∑ l, ‖B k l‖ ^ 2) ^ p +
          (4 ^ (2 * p) * ((2 * p : ℝ) ^ (2 * p) * (1 + (1 + M)) ^ (2 * p)) ^ 2) *
            (∑ k, ∑ l, ‖B k l‖ ^ 2) ^ p) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · exact hdiag.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdiag_sum_le p)
            (by positivity))
        · exact hoff.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              hoff_sum_le p) (by positivity))
    _ = centeredQuadFormMomentConst p M * (∑ k, ∑ l, ‖B k l‖ ^ 2) ^ p := by
        rw [centeredQuadFormMomentConst_def]; ring

end QuadraticMoment

end ProbabilityTheory
end
