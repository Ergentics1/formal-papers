module

public import PaperLib.Analysis.Vilenkin.MartingaleHardy.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Int.Log
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Weisz's Atomic Decomposition for Vilenkin Martingale Hardy Spaces $H_p(G_m)$

This module proves Weisz's atomic decomposition theorem for Vilenkin martingale Hardy spaces
`H_p(G_m)` (`0 < p ≤ 1`) on bounded Vilenkin groups:
- Sufficiency: every `\ell^p`-summable combination of `p`-atoms defines a martingale in
  `MemMartingaleHardy m hm p` with `\int (f^*)^p\,d\mu \le \sum_k \|\mu_k\|^p`.
- Necessity: via the predictable majorant and stopped martingales along dyadic level sets, there
  exists a uniform constant `C < ⊤` (depending only on `m` and `p`) such that every `f ∈ H_p(G_m)`
  admits a `p`-atomic decomposition `f_n = \sum_k \mu_k S_{M_n} a_k` with
  `\sum_k \|\mu_k\|^p \le C \int (f^*)^p\,d\mu` (and mean-zero `p`-atoms when `f_0 = 0`).

## Main declarations

- `Vilenkin.lintegral_martingaleMaximal_partialSum_radix_le_one`,
  `Vilenkin.memMartingaleHardy_of_atomic`, `Vilenkin.memMartingaleHardy_of_meanZeroAtomic`:
  atomic `H_p(G_m)` quasinorm bounds and sufficiency of `p`-atomic decompositions.
- `Vilenkin.exists_meanZeroAtomicDecomp_of_fzero`,
  `Vilenkin.exists_atomicDecomp_of_memMartingaleHardy`,
  `Vilenkin.memMartingaleHardy_iff_atomic`:
  Weisz's atomic decomposition theorem and characterization for $H_p(G_m)$ ($0 < p \le 1$).
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace MeasureTheory NNReal ProbabilityTheory

namespace Vilenkin

open PaperLib.Vilenkin

private lemma partialSum_radix_interval_atom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    (hp : 0 < p) {a : Group m → ℂ} (ha_int : Integrable a (haarMeasure m hm))
    {I : Set (Group m)} (hI : IsVilenkinInterval m I) (hsupp : ∀ x ∉ I, a x = 0)
    (hset : ∫ x in I, a x ∂haarMeasure m hm = 0)
    (hnorm : eLpNorm a ∞ (haarMeasure m hm) ≤ (haarMeasure m hm I) ^ (-(1 / p))) (n : ℕ) :
    (∀ z ∉ I, partialSum m hm (radix m n) a z = 0) ∧
      (∀ z, ‖partialSum m hm (radix m n) a z‖ₑ ≤ (haarMeasure m hm I) ^ (-(1 / p))) ∧
      (∀ z, ‖partialSum m hm (radix m n) a z‖ ≤ ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal) := by
  let ν := haarMeasure m hm
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  have hpow_ne_top : (ν I) ^ (-(1 / p)) ≠ ⊤ := by
    rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
    exact ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le)
      (ENNReal.inv_ne_top.2 (haarMeasure_pos_of_isVilenkinInterval hm hI).ne')
  have hmean := integral_eq_zero_of_support_subset hm hI hsupp hset
  obtain ⟨N, x₀, c, d, hcd, rfl⟩ := hI
  have hdich := isVilenkinInterval_cylinder_dichotomy m N x₀ c d
  by_cases hnN : n ≤ N
  · have h0 : ∀ z, partialSum m hm (radix m n) a z = 0 := fun z ↦
      partialSum_eq_zero_of_forall_fourierCoeff_eq_zero hm (fun j hj ↦
        fourierCoeff_eq_zero_of_subset_cylinder hm
          (fun y hy ↦ hsupp y fun hyI ↦ hy (hdich.1 n hnN hyI)) hmean hj) z
    exact ⟨fun z _ ↦ h0 z, fun z ↦ by simp [h0 z], fun z ↦ by simp [h0 z]⟩
  · have hnk : N < n := Nat.lt_of_not_ge hnN
    let C : ℝ := ((ν (interval m N x₀ (Finset.Ico c d))) ^ (-(1 / p))).toReal
    have hC_eq : ENNReal.ofReal C = (ν (interval m N x₀ (Finset.Ico c d))) ^ (-(1 / p)) :=
      ENNReal.ofReal_toReal hpow_ne_top
    have ha_ae : ∀ᵐ w ∂ν, ‖a w‖ ≤ C := (ae_le_eLpNormEssSup (f := a) (μ := ν)).mono fun w hw ↦
      (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).1
        (by rw [ofReal_norm, hC_eq]; exact hw.trans (eLpNormEssSup_le_eLpNorm_top.trans hnorm))
    have hen_le : ∀ z, ‖partialSum m hm (radix m n) a z‖ₑ ≤
        (ν (interval m N x₀ (Finset.Ico c d))) ^ (-(1 / p)) := fun z ↦ by
      rw [← hC_eq, ← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
      rw [partialSum_radix_eq_setAverage hm n ha_int z, norm_mul, Complex.norm_natCast]
      calc (radix m n : ℝ) * ‖∫ w in cylinder m n z, a w ∂ν‖
          ≤ (radix m n : ℝ) * ∫ w in cylinder m n z, ‖a w‖ ∂ν :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg _)
        _ ≤ (radix m n : ℝ) * ∫ _w in cylinder m n z, C ∂ν :=
            mul_le_mul_of_nonneg_left (setIntegral_mono_ae_restrict ha_int.integrableOn.norm
              integrableOn_const (ae_restrict_of_ae ha_ae)) (Nat.cast_nonneg _)
        _ = C := by rw [setIntegral_const, smul_eq_mul, haarMeasure_real_cylinder hm n z,
            ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 (radix_pos hmpos n).ne'), one_mul]
    have hI_ge : (radix m n : ℝ≥0∞)⁻¹ ≤ ν (interval m N x₀ (Finset.Ico c d)) := by
      rw [haarMeasure_interval hm N x₀ hcd.mem_range, div_eq_mul_inv]
      have hcard : (1 : ℝ≥0∞) ≤ ((Finset.Ico c d).card : ℝ≥0∞) := by
        exact_mod_cast hcd.nonempty_Ico.card_pos
      have hrad : (radix m (N + 1) : ℝ≥0∞) ≤ (radix m n : ℝ≥0∞) := by
        exact_mod_cast radix_le_radix hmpos (Nat.succ_le_of_lt hnk)
      exact (ENNReal.inv_le_inv.2 hrad).trans_eq (one_mul _).symm |>.trans (by gcongr)
    have hpow_le : (ν (interval m N x₀ (Finset.Ico c d))) ^ (-(1 / p)) ≤
        (radix m n : ℝ≥0∞) ^ (1 / p) := by
      rw [ENNReal.rpow_neg, ← ENNReal.inv_rpow]
      exact ENNReal.rpow_le_rpow ((ENNReal.inv_le_inv.2 hI_ge).trans_eq (inv_inv _))
        (one_div_nonneg.2 hp.le)
    refine ⟨fun z hz ↦ ?_, hen_le, fun z ↦ ?_⟩
    · rcases hdich.2 n hnk z with hsub | hdisj
      · exact absurd (hsub (mem_cylinder_self m n z)) hz
      · rw [partialSum_radix_eq_setAverage hm n ha_int z,
          setIntegral_eq_zero_of_forall_eq_zero fun w hw ↦ hsupp w (Set.disjoint_left.1 hdisj hw),
          mul_zero]
    · rw [← ENNReal.toReal_ofReal (norm_nonneg (partialSum m hm (radix m n) a z)), ofReal_norm]
      exact ENNReal.toReal_mono
        (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) (ENNReal.natCast_ne_top _))
        ((hen_le z).trans hpow_le)

/-- Every `p`-atom `a` (`0 < p`) satisfies `\int (S_{M_\bullet} a)^* ^ p \, d\mu \le 1`. -/
theorem lintegral_martingaleMaximal_partialSum_radix_le_one {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {p : ℝ} {a : Group m → ℂ} (ha : IsPAtom m hm p a) :
    ∫⁻ x, martingaleMaximal (fun n ↦ partialSum m hm (radix m n) a) x ^ p
      ∂haarMeasure m hm ≤ 1 := by
  let ν := haarMeasure m hm
  rcases ha with ⟨hp, ha_int, h1 | ⟨I, hI, hsupp, hset, hnorm⟩⟩
  · have hmax : ∀ x, martingaleMaximal (fun n ↦ partialSum m hm (radix m n) a) x = 1 := fun x ↦ by
      simp [martingaleMaximal_def, funext h1, partialSum_radix_const_one m hm]
    simp_rw [hmax, ENNReal.one_rpow, lintegral_one, measure_univ, le_rfl]
  · have hpt : ∀ x, martingaleMaximal (fun n ↦ partialSum m hm (radix m n) a) x ^ p ≤
        I.indicator (fun _ ↦ (ν I)⁻¹) x := fun x ↦ by
      by_cases hx : x ∈ I
      · rw [Set.indicator_of_mem hx]
        calc martingaleMaximal (fun n ↦ partialSum m hm (radix m n) a) x ^ p
            ≤ ((ν I) ^ (-(1 / p))) ^ p := ENNReal.rpow_le_rpow (iSup_le fun n ↦
                (partialSum_radix_interval_atom hm hp ha_int hI hsupp hset hnorm n).2.1 x) hp.le
          _ = (ν I)⁻¹ := by rw [← ENNReal.rpow_mul,
              show -(1 / p) * p = -1 by field_simp, ENNReal.rpow_neg_one]
      · have hmax0 : martingaleMaximal (fun n ↦ partialSum m hm (radix m n) a) x = 0 :=
          le_antisymm (iSup_le fun n ↦ by
            have h0 := (partialSum_radix_interval_atom hm hp ha_int hI hsupp hset hnorm n).1 x hx
            change ‖partialSum m hm (radix m n) a x‖ₑ ≤ 0; rw [h0, eNorm_zero]) bot_le
        rw [Set.indicator_of_notMem hx, hmax0, ENNReal.zero_rpow_of_pos hp]
    exact (lintegral_mono hpt).trans_eq (by
      rw [lintegral_indicator (measurableSet_of_isVilenkinInterval hI), setLIntegral_const,
        ENNReal.inv_mul_cancel (haarMeasure_pos_of_isVilenkinInterval hm hI).ne'
          (haarMeasure_lt_top_of_isVilenkinInterval hm hI).ne])

private lemma ennreal_tsum_rpow_le {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (u : ℕ → ℝ≥0∞) :
    (∑' k, u k) ^ p ≤ ∑' k, u k ^ p := by
  have h1 : ∀ K, (∑ k ∈ Finset.range K, u k) ^ p ≤ ∑' k, u k ^ p := fun K ↦ by
    refine le_trans ?_ (sum_le_tsum (Finset.range K))
    induction K with
    | zero => simp [ENNReal.zero_rpow_of_pos hp]
    | succ K ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (by gcongr)
  have h2 : ∑' k, u k ≤ (∑' k, u k ^ p) ^ (1 / p) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K ↦ ?_
    calc ∑ k ∈ Finset.range K, u k
        = ((∑ k ∈ Finset.range K, u k) ^ p) ^ (1 / p) := by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one]
      _ ≤ (∑' k, u k ^ p) ^ (1 / p) := ENNReal.rpow_le_rpow (h1 K) (one_div_nonneg.2 hp.le)
  exact (ENNReal.rpow_le_rpow h2 hp.le).trans_eq
    (by rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one])

private lemma summable_norm_of_tsum_enorm_rpow_lt_top {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {μ : ℕ → ℂ} (hμ : ∑' k, ‖μ k‖ₑ ^ p < ⊤) : Summable fun k ↦ ‖μ k‖ := by
  have hlt1 : ∀ᶠ k in cofinite, ‖μ k‖ₑ ^ p < 1 :=
    (ENNReal.tendsto_cofinite_zero_of_tsum_ne_top hμ.ne).eventually (gt_mem_nhds zero_lt_one)
  have hle : ∀ᶠ k in cofinite, ‖μ k‖ₑ ≤ ‖μ k‖ₑ ^ p := hlt1.mono fun k hk ↦ by
    have hk1 : ‖μ k‖ₑ ≤ 1 := by_contra fun hnot ↦
      (not_lt.2 hk.le) (ENNReal.one_lt_rpow (not_le.1 hnot) hp)
    simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_ge hk1 hp1
  have hs_fin : {k | ¬ ‖μ k‖ₑ ≤ ‖μ k‖ₑ ^ p}.Finite := eventually_cofinite.1 hle
  have htsum_ne_top : ∑' k, ‖μ k‖ₑ ≠ ⊤ := by
    rw [← sum_add_tsum_compl hs_fin.toFinset (fun k ↦ ‖μ k‖ₑ)]
    exact ENNReal.add_ne_top.2 ⟨(ENNReal.sum_lt_top.2 fun k _ ↦ eNorm_lt_top).ne,
      ne_top_of_le_ne_top hμ.ne ((tsum_le_tsum fun k ↦ not_not.1 fun hnot ↦
        k.2 (hs_fin.mem_toFinset.2 hnot)).trans
          (tsum_comp_le_tsum_of_injective Subtype.coe_injective _))⟩
  change Summable fun k ↦ (‖μ k‖₊ : ℝ)
  exact NNReal.summable_coe.2
    (ENNReal.tsum_coe_ne_top_iff_summable.1 (by simpa only [eNorm_eq_nnNorm] using htsum_ne_top))

private lemma norm_partialSum_radix_le_of_isPAtom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    {a : Group m → ℂ} (ha : IsPAtom m hm p a) (n : ℕ) (x : Group m) :
    ‖partialSum m hm (radix m n) a x‖ ≤ ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal := by
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  rcases ha with ⟨hp, ha_int, h1 | ⟨I, hI, hsupp, hset, hnorm⟩⟩
  · rw [funext h1, partialSum_radix_const_one m hm n x, norm_one]
    exact ENNReal.toReal_mono
      (ENNReal.rpow_ne_top_of_nonneg (one_div_nonneg.2 hp.le) (ENNReal.natCast_ne_top _))
      (ENNReal.one_le_rpow (by exact_mod_cast radix_pos hmpos n) (one_div_pos.2 hp))
  · exact (partialSum_radix_interval_atom hm hp ha_int hI hsupp hset hnorm n).2.2 x

/-- Sufficiency of Weisz's atomic decomposition for `H_p(G_m)` (`0 < p ≤ 1`): any `ℓ^p`-summable
combination of `p`-atoms defines a martingale in `MemMartingaleHardy m hm p` with
`\int (f^*)^p\,d\mu \le \sum_k \|\mu_k\|^p`. -/
theorem memMartingaleHardy_of_atomic {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) {a : ℕ → Group m → ℂ} (ha : ∀ k, IsPAtom m hm p (a k)) {μ : ℕ → ℂ}
    (hμ : ∑' k, ‖μ k‖ₑ ^ p < ⊤) :
    MemMartingaleHardy m hm p (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) ∧
      ∫⁻ x, martingaleMaximal
          (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) x ^ p
        ∂haarMeasure m hm ≤ ∑' k, ‖μ k‖ₑ ^ p := by
  let ν := haarMeasure m hm
  let f : ℕ → Group m → ℂ := fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x
  have hμ_sum : Summable fun k ↦ ‖μ k‖ := summable_norm_of_tsum_enorm_rpow_lt_top hp hp1 hμ
  have hmart : Martingale f (cylinderFiltration m) ν := by
    refine martingale_cylinderFiltration_of_setIntegral_succ hm
      (fun n _ _ hxy ↦ tsum_congr fun k ↦ by rw [dependsOn_partialSum hm le_rfl (a k) hxy])
      fun n z ↦ ?_
    have hexch : ∀ r, ∫ x in cylinder m n z, f r x ∂ν =
        ∑' k, μ k * ∫ x in cylinder m n z, partialSum m hm (radix m r) (a k) x ∂ν := fun r ↦ by
      let g : ℕ → Group m → ℂ :=
        fun k x ↦ (cylinder m n z).indicator (fun y ↦ μ k * partialSum m hm (radix m r) (a k) y) x
      have hg_int : ∀ k, Integrable (g k) ν := fun k ↦
        ((integrable_partialSum m hm (radix m r) (a k)).const_mul (μ k)).indicator
          (measurableSet_cylinder m n z)
      have hg_sum : Summable fun k ↦ ∫ x, ‖g k x‖ ∂ν :=
        (hμ_sum.mul_right ((radix m r : ℝ≥0∞) ^ (1 / p)).toReal).of_nonneg_of_le
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦
            (integral_mono (hg_int k).norm (integrable_const _) fun x ↦ by
              by_cases hx : x ∈ cylinder m n z
              · simpa [g, hx] using mul_le_mul_of_nonneg_left
                  (norm_partialSum_radix_le_of_isPAtom hm (ha k) r x) (norm_nonneg _)
              · simp only [g, Set.indicator_of_notMem hx, norm_zero]; positivity).trans_eq (by simp)
      have hpt_ind : (cylinder m n z).indicator (f r) = fun x ↦ ∑' k, g k x := by
        ext x; by_cases hx : x ∈ cylinder m n z
        · rw [Set.indicator_of_mem hx]
          exact tsum_congr fun k ↦ (Set.indicator_of_mem
            (f := fun y ↦ μ k * partialSum m hm (radix m r) (a k) y) hx).symm
        · simp [g, hx]
      rw [← integral_indicator (measurableSet_cylinder m n z), hpt_ind]
      dsimp only; rw [← integral_tsum_of_summable_integral_norm hg_int hg_sum]
      exact tsum_congr fun k ↦ by
        dsimp only [g]; rw [integral_indicator (measurableSet_cylinder m n z), integral_const_mul]
    rw [hexch (n + 1), hexch n]
    exact tsum_congr fun k ↦ by
      simpa [ν] using congrArg (μ k * ·)
        ((isMartingale_partialSum_radix hm (ha k).2.1).setIntegral_eq (Nat.le_succ n)
          (measurableSet_cylinder_fil m n z)).symm
  have hmax_le : ∀ x, martingaleMaximal f x ^ p ≤
      ∑' k, ‖μ k‖ₑ ^ p * martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x ^ p := by
    intro x
    have h1 : martingaleMaximal f x ≤
        ∑' k, ‖μ k‖ₑ * martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x :=
      iSup_le fun n ↦ eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun k ↦ by
        rw [eNorm_mul]; gcongr
        exact le_iSup (fun r ↦ ‖partialSum m hm (radix m r) (a k) x‖ₑ) n)
    calc martingaleMaximal f x ^ p
        ≤ (∑' k, ‖μ k‖ₑ *
            martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x) ^ p :=
          ENNReal.rpow_le_rpow h1 hp.le
      _ ≤ ∑' k, (‖μ k‖ₑ *
            martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x) ^ p :=
          ennreal_tsum_rpow_le hp hp1 _
      _ = ∑' k, ‖μ k‖ₑ ^ p *
            martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x ^ p :=
          tsum_congr fun k ↦ ENNReal.mul_rpow_of_nonneg _ _ hp.le
  have hmeas_k : ∀ k, Measurable (fun x ↦
      martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x ^ p) := fun k ↦
    (Measurable.iSup fun n ↦ (measurable_partialSum m hm (radix m n) (a k)).eNorm).pow_const p
  have hint_le : ∫⁻ x, martingaleMaximal f x ^ p ∂ν ≤ ∑' k, ‖μ k‖ₑ ^ p := by
    calc ∫⁻ x, martingaleMaximal f x ^ p ∂ν
        ≤ ∑' k, ‖μ k‖ₑ ^ p *
            ∫⁻ x, martingaleMaximal (fun n ↦ partialSum m hm (radix m n) (a k)) x ^ p ∂ν := by
          refine (lintegral_mono hmax_le).trans_eq ?_
          rw [lintegral_tsum fun k ↦ ((hmeas_k k).const_mul _).aemeasurable]
          exact tsum_congr fun k ↦ lintegral_const_mul _ (hmeas_k k)
      _ ≤ ∑' k, ‖μ k‖ₑ ^ p * 1 :=
          tsum_le_tsum fun k ↦ by
            gcongr; exact lintegral_martingaleMaximal_partialSum_radix_le_one hm (ha k)
      _ = ∑' k, ‖μ k‖ₑ ^ p := by simp
  exact ⟨⟨hp, hmart, hint_le.trans_lt hμ⟩, hint_le⟩

/-- Sufficiency of Weisz's atomic decomposition for mean-zero `p`-atoms (`0 < p ≤ 1`): the
resulting martingale also vanishes identically at `n = 0`. -/
theorem memMartingaleHardy_of_meanZeroAtomic {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) {a : ℕ → Group m → ℂ} (ha : ∀ k, IsMeanZeroPAtom m hm p (a k))
    {μ : ℕ → ℂ} (hμ : ∑' k, ‖μ k‖ₑ ^ p < ⊤) :
    MemMartingaleHardy m hm p (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) ∧
      (∀ x, (∑' k, μ k * partialSum m hm (radix m 0) (a k) x) = 0) ∧
      ∫⁻ x, martingaleMaximal
          (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) x ^ p
        ∂haarMeasure m hm ≤ ∑' k, ‖μ k‖ₑ ^ p := by
  obtain ⟨hmem, hle⟩ := memMartingaleHardy_of_atomic hm hp hp1 (fun k ↦ (ha k).isPAtom) hμ
  refine ⟨hmem, fun x ↦ ?_, hle⟩
  have h0 : ∀ k, μ k * partialSum m hm (radix m 0) (a k) x = 0 := fun k ↦ by
    obtain ⟨_, _, I, hI, hsupp, hset, _⟩ := ha k
    rw [show partialSum m hm (radix m 0) (a k) x = 0 by
      simpa [radix_zero, partialSum_def, fourierCoeff_def, vilenkinFun_zero] using
        integral_eq_zero_of_support_subset hm hI hsupp hset, mul_zero]
  simp_rw [h0, tsum_zero]

private noncomputable def predMajorant (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (k : ℕ) (x : Group m) : ℝ :=
  Finset.sup' (Finset.range (m k))
    ⟨0, Finset.mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩
    fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖

private lemma predMajorant_nonneg (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (k : ℕ) (x : Group m) : 0 ≤ predMajorant m hm g k x :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
      (Finset.mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))))

private lemma dependsOn_predMajorant {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} {k : ℕ} (hg : DependsOn (g (k + 1)) (Finset.range (k + 1))) :
    DependsOn (predMajorant m hm g k) (Finset.range k) := fun _ _ hxy ↦
  Finset.sup'_congr
    (H := ⟨0, Finset.mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩)
    rfl fun c _ ↦ congrArg norm (hg fun r hr ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.1 (Finset.mem_range.1 (Finset.mem_coe.1 hr)) with hrk | rfl
      · rw [Function.update_of_ne hrk.ne, Function.update_of_ne hrk.ne]
        exact hxy r (Finset.mem_coe.2 (Finset.mem_range.2 hrk))
      · rw [Function.update_self, Function.update_self])

private lemma norm_succ_le_predMajorant (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (k : ℕ) (x : Group m) : ‖g (k + 1) x‖ ≤ predMajorant m hm g k x := by
  have : NeZero (m k) := ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm k))⟩
  have hupd : Function.update x k ((x k).val : ZMod (m k)) = x := by
    ext r; by_cases hr : r = k <;> simp [hr]
  calc ‖g (k + 1) x‖
      = ‖g (k + 1) (Function.update x k ((x k).val : ZMod (m k)))‖ := by rw [hupd]
    _ ≤ predMajorant m hm g k x :=
        Finset.le_sup' (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
          (Finset.mem_range.2 (ZMod.val_lt (x k)))

private lemma exists_cylinder_succ_predMajorant {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} {k : ℕ} (hg : DependsOn (g (k + 1)) (Finset.range (k + 1)))
    (x : Group m) :
    ∃ y : Group m, cylinder m (k + 1) y ⊆ cylinder m k x ∧
      ∀ z ∈ cylinder m (k + 1) y, ‖g (k + 1) z‖ = predMajorant m hm g k x := by
  let H : (Finset.range (m k)).Nonempty :=
    ⟨0, Finset.mem_range.2 (lt_of_lt_of_le (by norm_num : (0 : ℕ) < 2) (hm k))⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (m k)) H
    (fun c : ℕ ↦ ‖g (k + 1) (Function.update x k (c : ZMod (m k)))‖)
  refine ⟨Function.update x k (c : ZMod (m k)), fun z hz r hr ↦ ?_, fun z hz ↦ ?_⟩
  · have hzk := mem_cylinder_iff.1 hz r (Nat.lt_succ_of_lt hr)
    rwa [Function.update_of_ne hr.ne] at hzk
  · dsimp only [predMajorant]; rw [hc]
    exact congrArg norm (hg fun r hr ↦ mem_cylinder_iff.1 hz r
      (Finset.mem_range.1 (Finset.mem_coe.1 hr)))

private noncomputable def stoppedMartingale (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (j : ℤ) : ℕ → Group m → ℂ
  | 0, x => g 0 x
  | n + 1, x =>
    if ∀ r ≤ n, predMajorant m hm g r x ≤ (2 : ℝ) ^ j then g (n + 1) x
    else stoppedMartingale m hm g j n x

private lemma norm_stoppedMartingale_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hg0 : ∀ x, g 0 x = 0) (j : ℤ) (n : ℕ) (x : Group m) :
    ‖stoppedMartingale m hm g j n x‖ ≤ (2 : ℝ) ^ j := by
  induction n with
  | zero => simp only [stoppedMartingale, hg0 x, norm_zero]; exact (zpow_pos (by norm_num) j).le
  | succ n ih =>
    simp only [stoppedMartingale]; split_ifs with h
    · exact (norm_succ_le_predMajorant m hm g n x).trans (h n le_rfl)
    · exact ih

private lemma dependsOn_stoppedMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ) (n : ℕ) :
    DependsOn (stoppedMartingale m hm g j n) (Finset.range n) := by
  induction n with
  | zero => exact hdep 0
  | succ n ih =>
    intro x y hxy
    have hxy_n : ∀ r ∈ (Finset.range n : Set ℕ), x r = y r := fun r hr ↦
      hxy r (Finset.mem_coe.2 (Finset.mem_range.2
        (Nat.lt_succ_of_lt (Finset.mem_range.1 (Finset.mem_coe.1 hr)))))
    have hpred : ∀ r ≤ n, predMajorant m hm g r x = predMajorant m hm g r y := fun r hr ↦
      dependsOn_predMajorant hm (hdep (r + 1)) fun u hu ↦
        hxy_n u (Finset.mem_coe.2 (Finset.mem_range.2
          (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 hu)) hr)))
    simp only [stoppedMartingale]
    by_cases hx : ∀ r ≤ n, predMajorant m hm g r x ≤ (2 : ℝ) ^ j
    · rw [ite_eq_left hx, ite_eq_left fun r hr ↦ (hpred r hr).symm ▸ hx r hr]
      exact hdep (n + 1) hxy
    · rw [ite_eq_right hx, ite_eq_right fun hy' ↦ hx fun r hr ↦ (hpred r hr) ▸ hy' r hr]
      exact ih hxy_n

private lemma martingale_stoppedMartingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hg : Martingale g (cylinderFiltration m) (haarMeasure m hm)) (j : ℤ) :
    Martingale (stoppedMartingale m hm g j) (cylinderFiltration m) (haarMeasure m hm) := by
  have hdep : ∀ n, DependsOn (g n) (Finset.range n) := fun n ↦
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (g n)).1 (hg.stronglyMeasurable n)
  refine martingale_cylinderFiltration_of_setIntegral_succ hm
    (dependsOn_stoppedMartingale hm hdep j) fun n z ↦ ?_
  have hpred : ∀ x ∈ cylinder m n z, ∀ r ≤ n, predMajorant m hm g r x = predMajorant m hm g r z :=
    fun x hx r hr ↦ dependsOn_predMajorant hm (hdep (r + 1)) fun u hu ↦
      mem_cylinder_iff.1 hx u (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 hu)) hr)
  by_cases hz : ∀ r ≤ n, predMajorant m hm g r z ≤ (2 : ℝ) ^ j
  · have hcon_n : Set.EqOn (stoppedMartingale m hm g j n) (g n) (cylinder m n z) := fun x hx ↦ by
      induction n with
      | zero => rfl
      | succ k _ =>
        have hk : ∀ r ≤ k, predMajorant m hm g r z ≤ (2 : ℝ) ^ j :=
          fun r hr ↦ hz r (Nat.le_succ_of_le hr)
        simp only [stoppedMartingale]
        rw [ite_eq_left (fun r hr ↦ (hpred x hx r (Nat.le_succ_of_le hr)) ▸ hk r hr)]
    rw [setIntegral_congr_fun (measurableSet_cylinder m n z) (fun x hx ↦ by
          simp only [stoppedMartingale]; rw [ite_eq_left fun r hr ↦ (hpred x hx r hr) ▸ hz r hr]),
      setIntegral_congr_fun (measurableSet_cylinder m n z) hcon_n]
    exact (hg.setIntegral_eq (Nat.le_succ n) (measurableSet_cylinder_fil m n z)).symm
  · exact setIntegral_congr_fun (measurableSet_cylinder m n z) fun x hx ↦ by
      simp only [stoppedMartingale]
      rw [ite_eq_right fun hx'' ↦ hz fun r hr ↦ (hpred x hx r hr).symm ▸ hx'' r hr]

private lemma stoppedMartingale_eq_of_forall_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (j : ℤ) {n : ℕ} {x : Group m}
    (h : ∀ r < n, predMajorant m hm g r x ≤ (2 : ℝ) ^ j) :
    stoppedMartingale m hm g j n x = g n x := by
  induction n with
  | zero => rfl
  | succ n _ =>
    simp only [stoppedMartingale]; rw [ite_eq_left fun r hr ↦ h r (Nat.lt_succ_of_le hr)]

private lemma stoppedMartingale_eq_of_first_gt {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (j : ℤ) {k n : ℕ} {x : Group m}
    (hkn : k < n) (hk : (2 : ℝ) ^ j < predMajorant m hm g k x)
    (hprev : ∀ r < k, predMajorant m hm g r x ≤ (2 : ℝ) ^ j) :
    stoppedMartingale m hm g j n x = g k x := by
  induction n, hkn using Nat.le_induction with
  | base =>
    simp only [stoppedMartingale]; rw [ite_eq_right (fun h ↦ (not_le.2 hk) (h k le_rfl))]
    exact stoppedMartingale_eq_of_forall_le hm j hprev
  | succ m' hm' ih =>
    simp only [stoppedMartingale]
    rw [ite_eq_right (fun h ↦ (not_le.2 hk) (h k (Nat.le_of_succ_le hm')))]
    exact ih

private lemma sum_Ico_sub_int (F : ℤ → ℂ) {a b : ℤ} (hab : a ≤ b) :
    ∑ j ∈ Finset.Ico a b, (F (j + 1) - F j) = F b - F a := by
  obtain ⟨k, rfl⟩ := Int.exists_add_of_le hab; clear hab
  induction k with
  | zero => simp
  | succ k ih =>
    have hset : Finset.Ico a (a + (k : ℤ) + 1) =
        insert (a + (k : ℤ)) (Finset.Ico a (a + (k : ℤ))) := by
      ext z; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [Nat.cast_succ, ← add_assoc, hset, Finset.sum_insert (by simp), ih]; ring

private lemma tsum_stoppedMartingale_sub {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hg0 : ∀ x, g 0 x = 0) (n : ℕ) (x : Group m) :
    Set.Finite (Function.support fun j : ℤ ↦
      stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x) ∧
    ∑' j : ℤ, (stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x) = g n x := by
  let M : ℝ := Finset.sup' (Finset.range (n + 1)) ⟨0, Finset.mem_range.2 (Nat.zero_lt_succ n)⟩
    (fun r ↦ predMajorant m hm g r x)
  obtain ⟨J₂, hJ₂⟩ : ∃ J₂ : ℤ, M ≤ (2 : ℝ) ^ J₂ :=
    ⟨Int.clog 2 M, Int.self_le_zpow_clog (by norm_num : 1 < 2) M⟩
  have htop : ∀ j : ℤ, J₂ ≤ j → stoppedMartingale m hm g j n x = g n x := fun j hj ↦
    stoppedMartingale_eq_of_forall_le hm j fun r hr ↦
      (Finset.le_sup' (fun u ↦ predMajorant m hm g u x)
        (Finset.mem_range.2 (Nat.lt_succ_of_lt hr))).trans
        (hJ₂.trans (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj))
  obtain ⟨J₁, hJ₁_le, hbot⟩ : ∃ J₁ : ℤ, J₁ ≤ J₂ ∧
      ∀ j : ℤ, j ≤ J₁ → stoppedMartingale m hm g j n x = 0 := by
    by_cases hpos : ∃ r < n, 0 < predMajorant m hm g r x
    · let S := (Finset.range n).filter (fun r ↦ 0 < predMajorant m hm g r x)
      have hS : S.Nonempty := by
        obtain ⟨r, hr, hrpos⟩ := hpos; exact ⟨r, Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hrpos⟩⟩
      let δ : ℝ := S.inf' hS (fun r ↦ predMajorant m hm g r x)
      have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hS).2 fun r hr ↦ (Finset.mem_filter.1 hr).2
      refine ⟨min J₂ (Int.clog 2 δ - 1), min_le_left _ _, fun j hj ↦ ?_⟩
      have hj_lt_δ : (2 : ℝ) ^ j < δ :=
        (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hj.trans (min_le_right _ _))).trans_lt
          (Int.zpow_pred_clog_lt_self (by norm_num : 1 < 2) hδ_pos)
      have hex_gt : ∃ r < n, (2 : ℝ) ^ j < predMajorant m hm g r x := by
        obtain ⟨r, hr, hrpos⟩ := hpos
        exact ⟨r, hr, hj_lt_δ.trans_le
          (Finset.inf'_le _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 hr, hrpos⟩))⟩
      obtain ⟨k, hk_lt, hk_gt, hk_min⟩ :
          ∃ k < n, (2 : ℝ) ^ j < predMajorant m hm g k x ∧
            ∀ r < k, predMajorant m hm g r x ≤ (2 : ℝ) ^ j :=
        ⟨Nat.find hex_gt, (Nat.find_spec hex_gt).1, (Nat.find_spec hex_gt).2,
          fun r hr ↦ by_contra fun hnot ↦
            Nat.find_min hex_gt hr ⟨hr.trans (Nat.find_spec hex_gt).1, not_le.1 hnot⟩⟩
      rw [stoppedMartingale_eq_of_first_gt hm j hk_lt hk_gt hk_min]
      cases k with
      | zero => exact hg0 x
      | succ k' =>
        exact norm_le_zero_iff.1 ((norm_succ_le_predMajorant m hm g k' x).trans_eq
          (le_antisymm (not_lt.1 fun hpos' ↦ (not_lt.2 (hk_min k' (Nat.lt_succ_self k')))
            (hj_lt_δ.trans_le (Finset.inf'_le _
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_trans (Nat.lt_succ_self k') hk_lt),
                hpos'⟩))))
            (predMajorant_nonneg m hm g k' x)))
    · push Not at hpos
      have hall0 : ∀ r < n, predMajorant m hm g r x = 0 := fun r hr ↦
        le_antisymm (hpos r hr) (predMajorant_nonneg m hm g r x)
      have hgn0 : g n x = 0 := by
        rcases n with _ | n'
        · exact hg0 x
        · exact norm_le_zero_iff.1
            ((norm_succ_le_predMajorant m hm g n' x).trans_eq (hall0 n' (Nat.lt_succ_self n')))
      refine ⟨J₂, le_rfl, fun j _ ↦ ?_⟩
      rw [stoppedMartingale_eq_of_forall_le hm j (fun r hr ↦ by
        rw [hall0 r hr]; exact (zpow_pos (by norm_num : (0 : ℝ) < 2) j).le), hgn0]
  have hsupp : Function.support (fun j : ℤ ↦
      stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x) ⊆
      (Finset.Ico J₁ J₂ : Set ℤ) := fun j hj ↦ by
    rw [Finset.mem_coe, Finset.mem_Ico]; by_contra hnot
    rw [not_and_or, not_le, not_lt] at hnot; apply hj; dsimp only
    rcases hnot with hj1 | hj2
    · rw [hbot (j + 1) (by omega), hbot j (by omega), sub_zero]
    · rw [htop (j + 1) (by omega), htop j hj2, sub_self]
  refine ⟨(Finset.Ico J₁ J₂).finite_toSet.subset hsupp, ?_⟩
  have hsum :
      (∑' j : ℤ, (stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x)) =
      ∑ j ∈ Finset.Ico J₁ J₂,
        (stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x) :=
    tsum_eq_sum fun j hj ↦ by_contra fun hne ↦ hj (Finset.mem_coe.1 (hsupp hne))
  rw [hsum, sum_Ico_sub_int (fun j ↦ stoppedMartingale m hm g j n x) hJ₁_le,
    htop J₂ le_rfl, hbot J₁ le_rfl, sub_zero]

private def embedPrefix (m : ℕ → ℕ) (k : ℕ) (w : ∀ r : Finset.range k, ZMod (m r)) : Group m :=
  Function.updateFinset 0 (Finset.range k) w

private def stopPred (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k) (g : ℕ → Group m → ℂ)
    (j : ℤ) (k : ℕ) (x : Group m) : Prop :=
  (2 : ℝ) ^ j < predMajorant m hm g k x ∧ ∀ r < k, predMajorant m hm g r x ≤ (2 : ℝ) ^ j

private lemma stopPred_dependsOn {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n))
    (j : ℤ) (k : ℕ) {x y : Group m} (hxy : ∀ r < k, x r = y r) :
    stopPred m hm g j k x ↔ stopPred m hm g j k y := by
  have hpred : ∀ r ≤ k, predMajorant m hm g r x = predMajorant m hm g r y := fun r hr ↦
    dependsOn_predMajorant hm (hdep (r + 1)) fun u hu ↦
      hxy u (lt_of_lt_of_le (Finset.mem_range.1 (Finset.mem_coe.1 hu)) hr)
  simp only [stopPred, hpred k le_rfl]
  exact and_congr Iff.rfl (forall₂_congr fun r hr ↦ by rw [hpred r hr.le])

private noncomputable def stopCylinders (m : ℕ → ℕ) (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (j : ℤ) (k : ℕ) : Finset (∀ r : Finset.range k, ZMod (m r)) := by
  classical
  have : ∀ r, NeZero (m r) := fun r ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm r))⟩
  exact Finset.univ.filter fun w ↦ stopPred m hm g j k (embedPrefix m k w)

private lemma mem_stopCylinders {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (g : ℕ → Group m → ℂ) (j : ℤ) (k : ℕ) (w : ∀ r : Finset.range k, ZMod (m r)) :
    w ∈ stopCylinders m hm g j k ↔ stopPred m hm g j k (embedPrefix m k w) := by
  classical
  have : ∀ r, NeZero (m r) := fun r ↦ ⟨Nat.ne_of_gt (lt_of_lt_of_le (by norm_num) (hm r))⟩
  simp [stopCylinders]

private lemma stopPred_of_mem_cylinder_stopCylinders {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n))
    (j : ℤ) (k : ℕ) {w : ∀ r : Finset.range k, ZMod (m r)}
    (hw : w ∈ stopCylinders m hm g j k) {x : Group m}
    (hx : x ∈ cylinder m k (embedPrefix m k w)) : stopPred m hm g j k x :=
  (stopPred_dependsOn hm hdep j k fun r hr ↦ (mem_cylinder_iff.1 hx r hr).symm).1
    ((mem_stopCylinders hm g j k w).1 hw)

private lemma stoppedMartingale_sub_eq_zero_of_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n))
    {j : ℤ} {k n : ℕ} {w : ∀ r : Finset.range k, ZMod (m r)}
    (hw : w ∈ stopCylinders m hm g j k) {x : Group m}
    (hx : x ∈ cylinder m k (embedPrefix m k w)) (hnk : n ≤ k) :
    stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x = 0 := by
  have hs := stopPred_of_mem_cylinder_stopCylinders hm hdep j k hw hx
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  rw [stoppedMartingale_eq_of_forall_le hm (j + 1)
      (fun r hr ↦ (hs.2 r (lt_of_lt_of_le hr hnk)).trans h2j),
    stoppedMartingale_eq_of_forall_le hm j (fun r hr ↦ hs.2 r (lt_of_lt_of_le hr hnk)), sub_self]

private lemma disjoint_stopCylinders {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n)) (j : ℤ)
    {k₁ k₂ : ℕ} {w₁ : ∀ r : Finset.range k₁, ZMod (m r)}
    {w₂ : ∀ r : Finset.range k₂, ZMod (m r)}
    (hw₁ : w₁ ∈ stopCylinders m hm g j k₁) (hw₂ : w₂ ∈ stopCylinders m hm g j k₂)
    (hne : (⟨k₁, w₁⟩ : Σ k, ∀ r : Finset.range k, ZMod (m r)) ≠ ⟨k₂, w₂⟩) :
    Disjoint (cylinder m k₁ (embedPrefix m k₁ w₁)) (cylinder m k₂ (embedPrefix m k₂ w₂)) := by
  refine Set.disjoint_left.2 fun x hx₁ hx₂ ↦ ?_
  have hs₁ := stopPred_of_mem_cylinder_stopCylinders hm hdep j k₁ hw₁ hx₁
  have hs₂ := stopPred_of_mem_cylinder_stopCylinders hm hdep j k₂ hw₂ hx₂
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (not_lt.2 (hs₂.2 k₁ hlt)) hs₁.1
  · apply hne; congr 1; ext ⟨r, hr⟩
    have hrk : r < k₁ := Finset.mem_range.1 hr
    have he1 : embedPrefix m k₁ w₁ r = w₁ ⟨r, hr⟩ := by
      simp [embedPrefix, Function.updateFinset, hr]
    have he2 : embedPrefix m k₁ w₂ r = w₂ ⟨r, hr⟩ := by
      simp [embedPrefix, Function.updateFinset, hr]
    rw [← he1, ← he2, ← mem_cylinder_iff.1 hx₁ r hrk, ← mem_cylinder_iff.1 hx₂ r hrk]
  · exact (not_lt.2 (hs₁.2 k₂ hgt)) hs₂.1

private lemma stoppedMartingale_sub_eq_sum {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {g : ℕ → Group m → ℂ} (hdep : ∀ n, DependsOn (g n) (Finset.range n))
    (j : ℤ) (n : ℕ) (x : Group m) :
    stoppedMartingale m hm g (j + 1) n x - stoppedMartingale m hm g j n x =
      ∑ k ∈ Finset.range n, ∑ w ∈ stopCylinders m hm g j k,
        (cylinder m k (embedPrefix m k w)).indicator
          (fun y ↦ stoppedMartingale m hm g (j + 1) n y - stoppedMartingale m hm g j n y) x := by
  have h2j : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ (j + 1) :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  by_cases hex : ∃ k < n, (2 : ℝ) ^ j < predMajorant m hm g k x
  · let k₀ := Nat.find hex
    have hk₀ : k₀ < n ∧ (2 : ℝ) ^ j < predMajorant m hm g k₀ x := Nat.find_spec hex
    let w₀ : ∀ r : Finset.range k₀, ZMod (m r) := (Finset.range k₀).restrict x
    have hx_mem : x ∈ cylinder m k₀ (embedPrefix m k₀ w₀) := fun r hr ↦ by
      simp [embedPrefix, Function.updateFinset, Finset.mem_range.2 hr, w₀]
    have hw₀_mem : w₀ ∈ stopCylinders m hm g j k₀ := (mem_stopCylinders hm g j k₀ w₀).2
      ((stopPred_dependsOn hm hdep j k₀ fun r hr ↦ (mem_cylinder_iff.1 hx_mem r hr).symm).2
        ⟨hk₀.2, fun r hr ↦ by_contra fun hnot ↦
          Nat.find_min hex hr ⟨hr.trans hk₀.1, not_le.1 hnot⟩⟩)
    rw [Finset.sum_eq_single k₀ (fun k _ hkk₀ ↦ Finset.sum_eq_zero fun w hw ↦
        Set.indicator_of_notMem (Set.disjoint_right.1
          (disjoint_stopCylinders hm hdep j hw hw₀_mem fun heq ↦ hkk₀ (by cases heq; rfl))
          hx_mem) _)
        (fun hnot ↦ absurd (Finset.mem_range.2 hk₀.1) hnot)]
    exact ((Finset.sum_eq_single w₀ (fun w hw hww₀ ↦ Set.indicator_of_notMem (Set.disjoint_right.1
      (disjoint_stopCylinders hm hdep j hw hw₀_mem fun heq ↦
        hww₀ (eq_of_heq (Sigma.ext_iff.1 heq).2)) hx_mem) _)
      (fun hnot ↦ absurd hw₀_mem hnot)).trans
        (Set.indicator_of_mem hx_mem
          (fun y ↦ stoppedMartingale m hm g (j + 1) n y - stoppedMartingale m hm g j n y))).symm
  · push Not at hex
    rw [stoppedMartingale_eq_of_forall_le hm (j + 1) (fun r hr ↦ (hex r hr).trans h2j),
      stoppedMartingale_eq_of_forall_le hm j hex, sub_self]
    refine (Finset.sum_eq_zero fun k hk ↦ Finset.sum_eq_zero fun w hw ↦ ?_).symm
    by_cases hx : x ∈ cylinder m k (embedPrefix m k w)
    · have hle : predMajorant m hm g k x ≤ (2 : ℝ) ^ j := hex k (Finset.mem_range.1 hk)
      exact absurd (stopPred_of_mem_cylinder_stopCylinders hm hdep j k hw hx).1 (not_lt.2 hle)
    · exact Set.indicator_of_notMem hx _

private lemma exists_atom_of_bounded_martingale {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {I : Set (Group m)} (hI : IsVilenkinInterval m I) {b_seq : ℕ → Group m → ℂ}
    (hb_mart : Martingale b_seq (cylinderFiltration m) (haarMeasure m hm))
    (hb_zero : ∀ x, b_seq 0 x = 0) (hb_supp : ∀ n, ∀ x ∉ I, b_seq n x = 0)
    {C : ℝ} (hC : 0 ≤ C) (hb_bdd : ∀ n x, ‖b_seq n x‖ ≤ C) :
    ∃ b : Group m → ℂ, Integrable b (haarMeasure m hm) ∧ (∀ x ∉ I, b x = 0) ∧
      (∫ x in I, b x ∂haarMeasure m hm = 0) ∧
      eLpNorm b ∞ (haarMeasure m hm) ≤ ENNReal.ofReal C ∧
      ∀ n x, partialSum m hm (radix m n) b x = b_seq n x := by
  let ν := haarMeasure m hm
  have hmeas : ∀ n, Measurable (b_seq n) := fun n ↦
    ((hb_mart.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable
  have hmem2 : ∀ n, MemLp (b_seq n) 2 ν := fun n ↦
    MemLp.of_bound (hmeas n).aestronglyMeasurable C (ae_of_all _ (hb_bdd n))
  let B : ℕ → Lp ℂ 2 ν := fun n ↦ (hmem2 n).toLp (b_seq n)
  let c : ℕ → ℂ := fun r ↦ martingaleFourierCoeff m hm b_seq r
  have hrepr : ∀ N r,
      (vilenkinHilbertBasis m hm).repr (B N) r = if r < radix m N then c r else 0 := fun N r ↦ by
    rw [vilenkinHilbertBasis_repr_apply, fourierCoeff_congr_ae hm (hmem2 N).coeFn_toLp]
    by_cases hr : r < radix m N
    · rw [ite_eq_left hr, martingaleFourierCoeff_eq_of_lt_radix hm hb_mart hr]
    · rw [ite_eq_right hr,
        ← funext fun x ↦ martingale_partialSum_radix_eq hm hb_mart (i := N) le_rfl x,
        fourierCoeff_partialSum hm (radix m N) (b_seq N) r, ite_eq_right hr]
  have hB_norm : ∀ N, ‖B N‖ ≤ C := fun N ↦ by
    rw [Lp.norm_def, eLpNorm_congr_ae (hmem2 N).coeFn_toLp]
    have he : eLpNorm (b_seq N) 2 ν ≤ eLpNorm (b_seq N) ∞ ν := by
      simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos (f := b_seq N) (μ := ν)
        le_top (by norm_num)
    have htop : eLpNorm (b_seq N) ∞ ν ≤ ENNReal.ofReal C := by
      simpa using eLpNorm_le_of_ae_bound (p := ∞) (hmeas N).aestronglyMeasurable
        (ae_of_all _ (hb_bdd N))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he.trans htop)).trans_eq
      (ENNReal.toReal_ofReal hC)
  have hc_sum : Summable fun r ↦ ‖c r‖ ^ 2 := by
    refine summable_of_sum_range_le (c := C ^ 2) (fun _ ↦ sq_nonneg _) fun M ↦ ?_
    have hM_lt : M < radix m M :=
      lt_of_lt_of_le (Nat.lt_pow_self (by norm_num : 1 < 2)) (two_pow_le_radix hm M)
    have hsq : ∑' r, ‖(vilenkinHilbertBasis m hm).repr (B M) r‖ ^ 2 = ‖B M‖ ^ 2 := by
      simpa [LinearIsometryEquiv.norm_map] using (lp.norm_rpow_eq_tsum
        (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) ((vilenkinHilbertBasis m hm).repr (B M))).symm
    have hsub : ∑ r ∈ Finset.range M, ‖c r‖ ^ 2 =
        ∑ r ∈ Finset.range M, ‖(vilenkinHilbertBasis m hm).repr (B M) r‖ ^ 2 :=
      Finset.sum_congr rfl fun r hr ↦ by
        rw [hrepr M r, ite_eq_left (lt_trans (Finset.mem_range.1 hr) hM_lt)]
    have hs2 : Summable fun r ↦ ‖(vilenkinHilbertBasis m hm).repr (B M) r‖ ^ 2 := by
      simpa using (lp.memℓp ((vilenkinHilbertBasis m hm).repr (B M))).summable (by norm_num)
    rw [hsub]
    exact (hs2.sum_le_tsum (Finset.range M) fun _ _ ↦ sq_nonneg _).trans
      (hsq.le.trans (pow_le_pow_left₀ (norm_nonneg _) (hB_norm M) 2))
  let c_lp2 : lp (fun _ : ℕ ↦ ℂ) 2 :=
    ⟨c, memℓp_gen (by simpa [Real.norm_eq_abs, sq_abs] using hc_sum)⟩
  let B_lim : Lp ℂ 2 ν := (vilenkinHilbertBasis m hm).repr.symm c_lp2
  have htend_Lp : Tendsto B atTop (𝓝 B_lim) := by
    rw [(vilenkinHilbertBasis m hm).repr.isometry.tendsto_nhds_iff,
      LinearIsometryEquiv.apply_symm_apply, tendsto_iff_norm_sub_tendsto_zero]
    have hsq_eq : ∀ N, ‖(vilenkinHilbertBasis m hm).repr (B N) - c_lp2‖ ^ 2 =
        (∑' r, ‖c r‖ ^ 2) - ∑ r ∈ Finset.range (radix m N), ‖c r‖ ^ 2 := fun N ↦ by
      have h2 := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)
        ((vilenkinHilbertBasis m hm).repr (B N) - c_lp2)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at h2
      have hpt : (fun r ↦ ‖(vilenkinHilbertBasis m hm).repr (B N) r - c r‖ ^ 2) =
          fun r ↦ if r < radix m N then 0 else ‖c r‖ ^ 2 := funext fun r ↦ by
        rw [hrepr N r]; split_ifs <;> simp
      let s : Set ℕ := {r : ℕ | radix m N ≤ r}
      let e : ℕ ≃ s :=
        ⟨fun k ↦ ⟨k + radix m N, Nat.le_add_left _ _⟩, fun r ↦ r.1 - radix m N,
          fun k ↦ by simp, fun r ↦ Subtype.ext (Nat.sub_add_cancel r.2)⟩
      have htail : ∑' r, (if r < radix m N then (0 : ℝ) else ‖c r‖ ^ 2) =
          ∑' k, ‖c (k + radix m N)‖ ^ 2 :=
        calc ∑' r, (if r < radix m N then (0 : ℝ) else ‖c r‖ ^ 2)
            = ∑' r, s.indicator (fun r ↦ ‖c r‖ ^ 2) r := tsum_congr fun r ↦ by
                by_cases hr : r < radix m N <;> simp [s, hr, not_le.2, not_lt.1]
          _ = ∑' r : s, ‖c r‖ ^ 2 := (tsum_subtype s (fun r ↦ ‖c r‖ ^ 2)).symm
          _ = ∑' k, ‖c (k + radix m N)‖ ^ 2 := (e.tsum_eq (fun r : s ↦ ‖c r‖ ^ 2)).symm
      rw [h2, hpt, htail]; linarith [hc_sum.sum_add_tsum_nat_add (radix m N)]
    have hsq_tend : Tendsto (fun N ↦ ‖(vilenkinHilbertBasis m hm).repr (B N) - c_lp2‖ ^ 2)
        atTop (𝓝 0) := by
      simp_rw [hsq_eq]; rw [← sub_self (∑' r, ‖c r‖ ^ 2)]
      exact tendsto_const_nhds.sub (hc_sum.hasSum.tendsto_sum_nat.comp
        (tendsto_atTop_mono (fun N ↦ le_trans (Nat.le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2)))
          (two_pow_le_radix hm N)) tendsto_id))
    simpa using hsq_tend.sqrt
  obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend_Lp).exists_seq_tendsto_ae
  have hae_lim : ∀ᵐ x ∂ν, Tendsto (fun q ↦ b_seq (φ q) x) atTop (𝓝 ((B_lim : Group m → ℂ) x)) :=
    hφ_ae.mp ((ae_all_iff.2 fun q ↦ (hmem2 (φ q)).coeFn_toLp).mono fun x hx2 hx1 ↦ hx1.congr hx2)
  let b : Group m → ℂ := I.indicator (B_lim : Group m → ℂ)
  have hb_ae : b =ᵐ[ν] (B_lim : Group m → ℂ) := hae_lim.mono fun x hx ↦ by
    dsimp only [b]; by_cases hxI : x ∈ I
    · exact Set.indicator_of_mem hxI _
    · rw [Set.indicator_of_notMem hxI]
      exact (tendsto_nhds_unique hx (tendsto_const_nhds.congr'
        (Eventually.of_forall fun q ↦ (hb_supp (φ q) x hxI).symm))).symm
  have hb_top : eLpNorm b ∞ ν ≤ ENNReal.ofReal C := by
    rw [eLpNorm_congr_ae hb_ae]
    simpa using eLpNorm_le_of_ae_bound (p := ∞) (Lp.memLp B_lim).aestronglyMeasurable
      (hae_lim.mono fun x hx ↦ le_of_tendsto hx.norm (Eventually.of_forall fun q ↦ hb_bdd (φ q) x))
  have hps_b : ∀ n x, partialSum m hm (radix m n) b x = b_seq n x := fun n x ↦ by
    have hfc : ∀ r < radix m n,
        fourierCoeff m hm (B_lim : Group m → ℂ) r = fourierCoeff m hm (b_seq n) r := fun r hr ↦ by
      rw [← vilenkinHilbertBasis_repr_apply, LinearIsometryEquiv.apply_symm_apply]
      exact (martingaleFourierCoeff_eq_of_lt_radix hm hb_mart hr).symm
    rw [partialSum_congr_ae hm (radix m n) hb_ae x, partialSum_def,
      Finset.sum_congr rfl fun r hr ↦ by rw [hfc r (Finset.mem_range.1 hr)], ← partialSum_def]
    exact martingale_partialSum_radix_eq hm hb_mart le_rfl x
  have hset_b : ∫ x in I, b x ∂ν = 0 := by
    have hb_ind : I.indicator b = b := Set.indicator_eq_self.2 fun x hx ↦
      by_contra fun hnot ↦ hx (Set.indicator_of_notMem hnot _)
    have hb0 : ∫ x, b x ∂ν = partialSum m hm (radix m 0) b 0 := by
      simp [ν, partialSum_def, fourierCoeff_def, vilenkinFun_zero]
    rw [← integral_indicator (measurableSet_of_isVilenkinInterval hI), hb_ind, hb0, hps_b 0 0,
      hb_zero 0]
  exact ⟨b, ((Lp.memLp B_lim).integrable one_le_two).congr hb_ae.symm,
    fun x hx ↦ Set.indicator_of_notMem hx _, hset_b, hb_top, hps_b⟩

private lemma ennreal_ofReal_two_zpow (j : ℤ) :
    ENNReal.ofReal ((2 : ℝ) ^ j) = (2 : ℝ≥0∞) ^ j := by
  have h : (2 : ℝ) ^ j = (2 : ℝ) ^ (j : ℝ) := (Real.rpow_intCast 2 j).symm
  rw [h, ← ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat,
    ENNReal.rpow_intCast]

private lemma ennreal_two_zpow_rpow (j : ℤ) (p : ℝ) :
    ((2 : ℝ≥0∞) ^ j) ^ p = ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) := by
  rw [← ennreal_ofReal_two_zpow j, ENNReal.ofReal_rpow_of_pos (zpow_pos (by norm_num) j)]

private lemma dyadic_shell_tsum_rpow_le {p : ℝ} (hp : 0 < p) (t : ℝ≥0∞) :
    ∑' j : ℤ, (if (2 : ℝ≥0∞) ^ j < t then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ≤
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * t ^ p := by
  have h2p_lt : (2 : ℝ) ^ (-p) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (neg_lt_zero.2 hp)
  have h2p_nn : 0 ≤ (2 : ℝ) ^ (-p) := Real.rpow_nonneg (by norm_num) _
  have hgeom_pos : 0 < (1 - (2 : ℝ) ^ (-p))⁻¹ := inv_pos.2 (sub_pos.2 h2p_lt)
  rcases eq_or_ne t 0 with rfl | ht0; · simp
  rcases eq_or_ne t ⊤ with rfl | ht_top
  · rw [ENNReal.top_rpow_of_pos hp, ENNReal.mul_top (ENNReal.ofReal_pos.2 hgeom_pos).ne']
    exact le_top
  have hr : 0 < t.toReal := ENNReal.toReal_pos ht0 ht_top
  have ht_eq : t = ENNReal.ofReal t.toReal := (ENNReal.ofReal_toReal ht_top).symm
  let M : ℤ := Int.clog 2 t.toReal - 1
  have hM_lt : (2 : ℝ) ^ M < t.toReal := Int.zpow_pred_clog_lt_self (by norm_num : 1 < 2) hr
  have hiff : ∀ j : ℤ, ((2 : ℝ≥0∞) ^ j < t) = (j ≤ M) := fun j ↦ propext <| by
    rw [ht_eq, ← ennreal_ofReal_two_zpow j, ENNReal.ofReal_lt_ofReal_iff hr]
    have hclog : (2 : ℝ) ^ j < t.toReal ↔ j < Int.clog 2 t.toReal :=
      Int.zpow_lt_iff_lt_clog (by norm_num : (1 : ℕ) < 2) hr
    rw [hclog]; dsimp only [M]; omega
  simp_rw [hiff, ennreal_two_zpow_rpow _ p]
  let s : Set ℤ := {j : ℤ | j ≤ M}
  let e : ℕ ≃ s :=
    ⟨fun n ↦ ⟨M - (n : ℤ), Int.sub_le_self M (Int.natCast_nonneg n)⟩,
      fun j ↦ (M - j.1).toNat,
      fun n ↦ by dsimp only; rw [show M - (M - (n : ℤ)) = (n : ℤ) by ring, Int.toNat_natCast],
      fun j ↦ Subtype.ext (by dsimp only; rw [Int.toNat_of_nonneg (sub_nonneg.2 j.2)]; ring)⟩
  have hbij :
      ∑' j : ℤ, (if j ≤ M then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0) =
        ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (M - (n : ℤ))) ^ p) :=
    calc ∑' j : ℤ, (if j ≤ M then ENNReal.ofReal (((2 : ℝ) ^ j) ^ p) else 0)
        = ∑' j : ℤ, s.indicator (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p)) j :=
          tsum_congr fun j ↦ by by_cases hj : j ≤ M <;> simp [s, hj]
      _ = ∑' j : s, ENNReal.ofReal (((2 : ℝ) ^ j.1) ^ p) :=
          (tsum_subtype s (fun j ↦ ENNReal.ofReal (((2 : ℝ) ^ j) ^ p))).symm
      _ = ∑' n : ℕ, ENNReal.ofReal (((2 : ℝ) ^ (M - (n : ℤ))) ^ p) :=
          (e.tsum_eq (fun j : s ↦ ENNReal.ofReal (((2 : ℝ) ^ j.1) ^ p))).symm
  have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos (by norm_num) M
  have hreal_eq : ∀ n : ℕ,
      ((2 : ℝ) ^ (M - (n : ℤ))) ^ p = ((2 : ℝ) ^ M) ^ p * ((2 : ℝ) ^ (-p)) ^ n := fun n ↦ by
    have hpow : (2 : ℝ) ^ (M - (n : ℤ)) = (2 : ℝ) ^ M * ((2 : ℝ) ^ (-1 : ℝ)) ^ n := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_neg, zpow_natCast, ← inv_pow,
        ← Real.rpow_neg_one 2]
    have h1 : ((2 : ℝ) ^ (-1 : ℝ)) ^ (n : ℝ) = (2 : ℝ) ^ (-(n : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), neg_one_mul]
    have h2 : ((2 : ℝ) ^ (-(n : ℝ))) ^ p = (2 : ℝ) ^ ((-p) * (n : ℝ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; congr 1; ring
    have h3 : ((2 : ℝ) ^ (-p)) ^ n = (2 : ℝ) ^ ((-p) * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-p)) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hpow, Real.mul_rpow h2M_pos.le (pow_nonneg (Real.rpow_nonneg (by norm_num) _) n),
      ← Real.rpow_natCast ((2 : ℝ) ^ (-1 : ℝ)) n, h1, h2, h3]
  rw [hbij]; simp_rw [hreal_eq]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ mul_nonneg (Real.rpow_nonneg h2M_pos.le p)
      (pow_nonneg h2p_nn n)) ((summable_geometric_of_lt_one h2p_nn h2p_lt).mul_left _),
    tsum_mul_left, tsum_geometric_of_lt_one h2p_nn h2p_lt,
    mul_comm, ENNReal.ofReal_mul hgeom_pos.le]
  gcongr
  rw [ht_eq, ENNReal.ofReal_rpow_of_pos hr]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow h2M_pos.le hM_lt.le hp.le)

private lemma exists_localized_pAtom {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {p : ℝ} (hp : 0 < p)
    {f : ℕ → Group m → ℂ} (hf_mart : Martingale f (cylinderFiltration m) (haarMeasure m hm))
    (hf0 : ∀ x, f 0 x = 0) (j : ℤ) (k : ℕ) {w : ∀ r : Finset.range k, ZMod (m r)}
    (hw : w ∈ stopCylinders m hm f j k) :
    ∃ (a_i : Group m → ℂ) (μ_i : ℝ), IsMeanZeroPAtom m hm p a_i ∧ 0 < μ_i ∧
      ‖(μ_i : ℂ)‖ₑ ^ p = ENNReal.ofReal (3 ^ p) * ((2 : ℝ≥0∞) ^ j) ^ p *
        haarMeasure m hm (cylinder m k (embedPrefix m k w)) ∧
      ∀ n x, (μ_i : ℂ) * partialSum m hm (radix m n) a_i x =
        (cylinder m k (embedPrefix m k w)).indicator
          (fun y ↦ stoppedMartingale m hm f (j + 1) n y - stoppedMartingale m hm f j n y) x := by
  let ν := haarMeasure m hm
  let I := cylinder m k (embedPrefix m k w)
  have hI : IsVilenkinInterval m I := isVilenkinInterval_cylinder hm k (embedPrefix m k w)
  have hdep_f : ∀ n, DependsOn (f n) (Finset.range n) := fun n ↦
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (f n)).1 (hf_mart.stronglyMeasurable n)
  let b_seq : ℕ → Group m → ℂ := fun n x ↦
    I.indicator (fun y ↦ stoppedMartingale m hm f (j + 1) n y - stoppedMartingale m hm f j n y) x
  have hb_zero : ∀ x, b_seq 0 x = 0 := fun x ↦ by
    by_cases hx : x ∈ I <;> simp [b_seq, hx, stoppedMartingale, hf0 x]
  have hb_bdd : ∀ n x, ‖b_seq n x‖ ≤ 3 * (2 : ℝ) ^ j := fun n x ↦ by
    dsimp only [b_seq]; by_cases hx : x ∈ I
    · rw [Set.indicator_of_mem hx]
      exact (norm_sub_le _ _).trans ((add_le_add (norm_stoppedMartingale_le hm hf0 (j + 1) n x)
        (norm_stoppedMartingale_le hm hf0 j n x)).trans_eq
        (by rw [zpow_add₀ (by norm_num), zpow_one]; ring))
    · rw [Set.indicator_of_notMem hx, norm_zero]
      exact mul_nonneg (by norm_num) (zpow_pos (by norm_num) j).le
  have hb_le : ∀ n ≤ k, ∀ u, b_seq n u = 0 := fun n hn u ↦ by
    dsimp only [b_seq]; by_cases hu : u ∈ I
    · rw [Set.indicator_of_mem hu]; exact stoppedMartingale_sub_eq_zero_of_le hm hdep_f hw hu hn
    · exact Set.indicator_of_notMem hu _
  have hb_dep : ∀ n, DependsOn (b_seq n) (Finset.range n) := fun n x y hxy ↦ by
    by_cases hnk : n ≤ k
    · rw [hb_le n hnk x, hb_le n hnk y]
    · have hkn : k < n := Nat.lt_of_not_ge hnk
      have hmem : x ∈ I ↔ y ∈ I := by
        simp only [I, mem_cylinder_iff]
        exact ⟨fun hx r hr ↦ (hxy r (Finset.mem_coe.2 (Finset.mem_range.2
            (lt_trans hr hkn)))).symm.trans (hx r hr),
          fun hy r hr ↦ (hxy r (Finset.mem_coe.2 (Finset.mem_range.2
            (lt_trans hr hkn)))).trans (hy r hr)⟩
      dsimp only [b_seq]; by_cases hx : x ∈ I
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.1 hx),
          dependsOn_stoppedMartingale hm hdep_f (j + 1) n hxy,
          dependsOn_stoppedMartingale hm hdep_f j n hxy]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hmem.2 hx)]
  have hb_mart : Martingale b_seq (cylinderFiltration m) ν := by
    refine martingale_cylinderFiltration_of_setIntegral_succ hm hb_dep fun n z ↦ ?_
    have hd_mart := (martingale_stoppedMartingale hm hf_mart (j + 1)).sub
      (martingale_stoppedMartingale hm hf_mart j)
    by_cases hnk : n < k
    · rw [setIntegral_congr_fun (measurableSet_cylinder m n z) (fun x _ ↦ hb_le (n + 1) hnk x),
        setIntegral_congr_fun (measurableSet_cylinder m n z) (fun x _ ↦ hb_le n hnk.le x)]
    · have hkn : k ≤ n := Nat.le_of_not_lt hnk
      rcases cylinder_eq_cylinder_or_disjoint m k z (embedPrefix m k w) with heq | hdisj
      · have hsub : cylinder m n z ⊆ I := (cylinder_anti hkn z).trans heq.le
        rw [setIntegral_congr_fun (measurableSet_cylinder m n z)
            (fun x hx ↦ Set.indicator_of_mem (hsub hx) _),
          setIntegral_congr_fun (measurableSet_cylinder m n z)
            (fun x hx ↦ Set.indicator_of_mem (hsub hx) _)]
        exact (hd_mart.setIntegral_eq (Nat.le_succ n) (measurableSet_cylinder_fil m n z)).symm
      · have hdisj' : Disjoint (cylinder m n z) I := hdisj.mono_left (cylinder_anti hkn z)
        rw [setIntegral_congr_fun (measurableSet_cylinder m n z)
            (fun x hx ↦ Set.indicator_of_notMem (Set.disjoint_left.1 hdisj' hx) _),
          setIntegral_congr_fun (measurableSet_cylinder m n z)
            (fun x hx ↦ Set.indicator_of_notMem (Set.disjoint_left.1 hdisj' hx) _)]
  let Cj : ℝ := 3 * (2 : ℝ) ^ j
  have hCj_pos : 0 < Cj := mul_pos (by norm_num) (zpow_pos (by norm_num) j)
  obtain ⟨b, hb_int, hb_supp, hb_set, hb_top, hb_ps⟩ :=
    exists_atom_of_bounded_martingale hm hI hb_mart hb_zero
      (fun n x hx ↦ Set.indicator_of_notMem hx _) hCj_pos.le hb_bdd
  have hpow_ne_top : (ν I) ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg
    (one_div_nonneg.2 hp.le) (haarMeasure_lt_top_of_isVilenkinInterval hm hI).ne
  let M : ℝ := ((ν I) ^ (1 / p)).toReal
  have hM_pos : 0 < M := ENNReal.toReal_pos (ENNReal.rpow_pos
    (haarMeasure_pos_of_isVilenkinInterval hm hI)
    (haarMeasure_lt_top_of_isVilenkinInterval hm hI).ne).ne' hpow_ne_top
  have hM_eq : ENNReal.ofReal M = (ν I) ^ (1 / p) := ENNReal.ofReal_toReal hpow_ne_top
  let μ_i : ℝ := Cj * M
  have hμ_pos : 0 < μ_i := mul_pos hCj_pos hM_pos
  let a_i : Group m → ℂ := ((μ_i : ℂ)⁻¹) • b
  refine ⟨a_i, μ_i, ⟨hp, hb_int.smul _, I, hI, fun x hx ↦ by simp [a_i, hb_supp x hx],
    by simp [a_i, Pi.smul_def, integral_const_mul, hb_set], ?_⟩, hμ_pos, ?_, fun n x ↦ ?_⟩
  · rw [eLpNorm_const_smul]
    have hnorm_inv : ‖(μ_i : ℂ)⁻¹‖ₑ = ENNReal.ofReal (μ_i⁻¹) := by
      rw [← ofReal_norm, norm_inv, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
    calc ‖(μ_i : ℂ)⁻¹‖ₑ * eLpNorm b ∞ ν
        ≤ ENNReal.ofReal (μ_i⁻¹) * ENNReal.ofReal Cj := mul_le_mul' hnorm_inv.le hb_top
      _ = (ν I) ^ (-(1 / p)) := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.2 hμ_pos.le),
            show μ_i⁻¹ * Cj = M⁻¹ by dsimp only [μ_i]; field_simp,
            ENNReal.ofReal_inv_of_pos hM_pos, hM_eq, ← ENNReal.rpow_neg]
  · have hnorm_mu : ‖(μ_i : ℂ)‖ₑ = ENNReal.ofReal 3 * (2 : ℝ≥0∞) ^ j * (ν I) ^ (1 / p) := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hμ_pos.le]
      dsimp only [μ_i, Cj]
      rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) (zpow_pos (by norm_num) j).le),
        ENNReal.ofReal_mul (by norm_num), ennreal_ofReal_two_zpow j, hM_eq]
    rw [hnorm_mu, ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
      ← ENNReal.ofReal_rpow_of_pos (by norm_num), ← ENNReal.rpow_mul,
      one_div_mul_cancel hp.ne', ENNReal.rpow_one]
  · dsimp only [a_i]
    rw [partialSum_smul, ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hμ_pos.ne'),
      one_mul, hb_ps n x]

private lemma tsum_stopCylinders_eq_f {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    {f : ℕ → Group m → ℂ} (hdep_f : ∀ n, DependsOn (f n) (Finset.range n))
    (hf0 : ∀ x, f 0 x = 0) (n : ℕ) (x : Group m) :
    ∑' idx : (Σ j : ℤ, Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) //
        w ∈ stopCylinders m hm f j k}),
      (cylinder m idx.2.1 (embedPrefix m idx.2.1 idx.2.2.1)).indicator
        (fun y ↦ stoppedMartingale m hm f (idx.1 + 1) n y -
          stoppedMartingale m hm f idx.1 n y) x = f n x := by
  classical
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by norm_num) (hm k)).ne'⟩
  obtain ⟨hJ_fin, hJ_tsum⟩ := tsum_stoppedMartingale_sub hm hf0 n x
  let S_all : Finset (Σ j : ℤ, Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) //
      w ∈ stopCylinders m hm f j k}) :=
    hJ_fin.toFinset.sigma fun j ↦ (Finset.range n).sigma fun k ↦ (stopCylinders m hm f j k).attach
  have hvanish : ∀ idx ∉ S_all, (cylinder m idx.2.1 (embedPrefix m idx.2.1 idx.2.2.1)).indicator
      (fun y ↦ stoppedMartingale m hm f (idx.1 + 1) n y -
        stoppedMartingale m hm f idx.1 n y) x = 0 := by
    rintro ⟨j, k, ⟨w, hw⟩⟩ hnot; by_cases hx : x ∈ cylinder m k (embedPrefix m k w)
    · rw [Set.indicator_of_mem hx]; by_cases hkn : k < n
      · exact by_contra fun hdiff ↦ hnot (Finset.mem_sigma.2 ⟨hJ_fin.mem_toFinset.2 hdiff,
          Finset.mem_sigma.2 ⟨Finset.mem_range.2 hkn, Finset.mem_attach _ ⟨w, hw⟩⟩⟩)
      · exact stoppedMartingale_sub_eq_zero_of_le hm hdep_f hw hx (Nat.le_of_not_lt hkn)
    · exact Set.indicator_of_notMem hx _
  have hinner : ∀ j ∈ hJ_fin.toFinset,
      (∑ p ∈ (Finset.range n).sigma fun k ↦ (stopCylinders m hm f j k).attach,
        (cylinder m p.1 (embedPrefix m p.1 p.2.1)).indicator
          (fun y ↦ stoppedMartingale m hm f (j + 1) n y - stoppedMartingale m hm f j n y) x) =
        stoppedMartingale m hm f (j + 1) n x - stoppedMartingale m hm f j n x := fun j _ ↦ by
    rw [Finset.sum_sigma, stoppedMartingale_sub_eq_sum hm hdep_f j n x]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_attach (stopCylinders m hm f j k)
      (fun w ↦ (cylinder m k (embedPrefix m k w)).indicator
        (fun y ↦ stoppedMartingale m hm f (j + 1) n y - stoppedMartingale m hm f j n y) x)
  have hsum1 :
      (∑' idx : (Σ j : ℤ, Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) //
          w ∈ stopCylinders m hm f j k}),
        (cylinder m idx.2.1 (embedPrefix m idx.2.1 idx.2.2.1)).indicator
          (fun y ↦ stoppedMartingale m hm f (idx.1 + 1) n y -
            stoppedMartingale m hm f idx.1 n y) x) =
      ∑ idx ∈ S_all,
        (cylinder m idx.2.1 (embedPrefix m idx.2.1 idx.2.2.1)).indicator
          (fun y ↦ stoppedMartingale m hm f (idx.1 + 1) n y -
            stoppedMartingale m hm f idx.1 n y) x :=
    tsum_eq_sum hvanish
  have hsum2 :
      (∑' j : ℤ, (stoppedMartingale m hm f (j + 1) n x - stoppedMartingale m hm f j n x)) =
      ∑ j ∈ hJ_fin.toFinset,
        (stoppedMartingale m hm f (j + 1) n x - stoppedMartingale m hm f j n x) :=
    tsum_eq_sum fun j hj ↦ by_contra fun hne ↦ hj (hJ_fin.mem_toFinset.2 hne)
  rw [hsum1, Finset.sum_sigma, Finset.sum_congr rfl hinner, ← hsum2]
  exact hJ_tsum

private lemma stopCylinders_measure_le {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) {B : ℕ}
    (hB : ∀ k, m k ≤ B) {f : ℕ → Group m → ℂ}
    (hdep_f : ∀ n, DependsOn (f n) (Finset.range n)) (j : ℤ) :
    (∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k,
        haarMeasure m hm (cylinder m k (embedPrefix m k w))) ≤
      (B : ℝ≥0∞) * haarMeasure m hm {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
  let ν := haarMeasure m hm
  have hmpos : ∀ k, 0 < m k := fun k ↦ lt_of_lt_of_le (by norm_num) (hm k)
  let P := Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) // w ∈ stopCylinders m hm f j k}
  choose y_child hy_sub hy_eq using fun p : P ↦
    exists_cylinder_succ_predMajorant hm (hdep_f (p.1 + 1)) (embedPrefix m p.1 p.2.1)
  have hy_mem_level : ∀ p_idx : P, cylinder m (p_idx.1 + 1) (y_child p_idx) ⊆
      {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
    rintro ⟨k, ⟨w, hw⟩⟩ z hz; rw [Set.mem_ofPred_eq]
    have hgt : (2 : ℝ) ^ j < ‖f (k + 1) z‖ := by
      rw [hy_eq ⟨k, ⟨w, hw⟩⟩ z hz]; exact ((mem_stopCylinders hm f j k w).1 hw).1
    have hen_gt : (2 : ℝ≥0∞) ^ j < ‖f (k + 1) z‖ₑ := by
      rw [← ennreal_ofReal_two_zpow j, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff ((zpow_pos (by norm_num) j).trans hgt)).2 hgt
    exact hen_gt.trans_le (le_iSup (fun n ↦ ‖f n z‖ₑ) (k + 1))
  have hy_disj : Pairwise fun p₁ p₂ : P ↦
      Disjoint (cylinder m (p₁.1 + 1) (y_child p₁)) (cylinder m (p₂.1 + 1) (y_child p₂)) := by
    rintro ⟨k₁, ⟨w₁, hw₁⟩⟩ ⟨k₂, ⟨w₂, hw₂⟩⟩ hne
    exact (disjoint_stopCylinders hm hdep_f j hw₁ hw₂ (fun heq ↦ hne (by cases heq; rfl))).mono
      (hy_sub ⟨k₁, ⟨w₁, hw₁⟩⟩) (hy_sub ⟨k₂, ⟨w₂, hw₂⟩⟩)
  have hmeas_cyl : ∀ p_idx : P, ν (cylinder m p_idx.1 (embedPrefix m p_idx.1 p_idx.2.1)) ≤
      (B : ℝ≥0∞) * ν (cylinder m (p_idx.1 + 1) (y_child p_idx)) := fun ⟨k, ⟨w, _⟩⟩ ↦ by
    rw [haarMeasure_cylinder hm k _, haarMeasure_cylinder hm (k + 1) _, radix_succ,
      Nat.cast_mul, ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _)), ← mul_assoc]
    have hmB : (1 : ℝ≥0∞) ≤ (B : ℝ≥0∞) * (m k : ℝ≥0∞)⁻¹ := by
      rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_pos.2 (hmpos k)).ne')
        (Or.inl (ENNReal.natCast_ne_top _)), one_mul]
      exact Nat.cast_le.2 (hB k)
    exact (one_mul _).symm.trans_le (by gcongr)
  calc (∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w)))
      = ∑' p_idx : P, ν (cylinder m p_idx.1 (embedPrefix m p_idx.1 p_idx.2.1)) := by
          rw [tsum_sigma']
          refine tsum_congr fun k ↦ ?_
          rw [tsum_fintype, Finset.sum_coe_sort (stopCylinders m hm f j k)
            (fun w ↦ ν (cylinder m k (embedPrefix m k w)))]
    _ ≤ ∑' p_idx : P, (B : ℝ≥0∞) * ν (cylinder m (p_idx.1 + 1) (y_child p_idx)) :=
        tsum_le_tsum hmeas_cyl
    _ = (B : ℝ≥0∞) * ν (⋃ p_idx : P, cylinder m (p_idx.1 + 1) (y_child p_idx)) := by
        rw [ENNReal.tsum_mul_left, measure_iUnion hy_disj fun _ ↦ measurableSet_cylinder m _ _]
    _ ≤ (B : ℝ≥0∞) * ν {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
        gcongr; exact Set.iUnion_subset hy_mem_level

/-- Necessity of Weisz's atomic decomposition for martingales vanishing at `0` on bounded
Vilenkin groups (`0 < p`): there exists a uniform constant `C < ⊤` (depending only on `m` and `p`)
such that every `f ∈ H_p(G_m)` with `f_0 = 0` admits a mean-zero `p`-atomic decomposition
`f_n = \sum_k \mu_k S_{M_n} a_k` with `\sum_k \mu_k^p \le C \int (f^*)^p\,d\mu`. -/
theorem exists_meanZeroAtomicDecomp_of_fzero {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp : 0 < p) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm p f → (∀ x, f 0 x = 0) →
        ∃ (a : ℕ → Group m → ℂ) (μ : ℕ → ℝ),
          (∀ k, IsMeanZeroPAtom m hm p (a k)) ∧ (∀ k, 0 ≤ μ k) ∧
            (∑' k, ‖(μ k : ℂ)‖ₑ ^ p ≤ C * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm) ∧
            (∑' k, ‖(μ k : ℂ)‖ₑ ^ p < ⊤) ∧
            ∀ n x, ∑' k, (μ k : ℂ) * partialSum m hm (radix m n) (a k) x = f n x := by
  let ν := haarMeasure m hm
  have : ∀ k, NeZero (m k) := fun k ↦ ⟨(lt_of_lt_of_le (by norm_num) (hm k)).ne'⟩
  obtain ⟨B, hB⟩ := (isBounded_iff m).1 hbdd
  let C : ℝ≥0∞ :=
    ENNReal.ofReal (3 ^ p) * (B : ℝ≥0∞) * ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹)
  have hC_lt : C < ⊤ := ENNReal.mul_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top B)) ENNReal.ofReal_lt_top
  refine ⟨C, hC_lt, fun {f} hf hf0 ↦ ?_⟩
  rcases hf with ⟨_, hf_mart, hf_lint⟩
  have hdep_f : ∀ n, DependsOn (f n) (Finset.range n) := fun n ↦
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m n (f n)).1 (hf_mart.stronglyMeasurable n)
  let Idx := Σ j : ℤ, Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) //
    w ∈ stopCylinders m hm f j k}
  choose a_idx μ_idx ha_idx hμ_idx_pos hnorm_idx hrecon_idx using
    fun idx : Idx ↦ exists_localized_pAtom hm hp hf_mart hf0 idx.1 idx.2.1 idx.2.2.2
  have : Encodable Idx := Encodable.ofCountable Idx
  let a : ℕ → Group m → ℂ :=
    fun q ↦ @Option.elim Idx (Group m → ℂ) (Encodable.decode₂ Idx q) 0 a_idx
  let μ : ℕ → ℝ := fun q ↦ @Option.elim Idx ℝ (Encodable.decode₂ Idx q) 0 μ_idx
  have ha_atom : ∀ q, IsMeanZeroPAtom m hm p (a q) := fun q ↦ by
    rcases hdec : Encodable.decode₂ Idx q with _ | idx
    · dsimp only [a]; rw [hdec]; exact IsMeanZeroPAtom.zero m hm hp
    · dsimp only [a]; rw [hdec]; exact ha_idx idx
  have hμ_nn : ∀ q, 0 ≤ μ q := fun q ↦ by
    rcases hdec : Encodable.decode₂ Idx q with _ | idx
    · dsimp only [μ]; rw [hdec]; exact le_rfl
    · dsimp only [μ]; rw [hdec]; exact (hμ_idx_pos idx).le
  have hbij_en : ∑' q : ℕ, ‖(μ q : ℂ)‖ₑ ^ p = ∑' idx : Idx, ‖(μ_idx idx : ℂ)‖ₑ ^ p := by
    have hsupp : Function.support (fun q ↦ ‖(μ q : ℂ)‖ₑ ^ p) ⊆
        Set.range (Encodable.encode (α := Idx)) := fun q hq ↦ by
      by_contra hnot
      cases hdec : Encodable.decode₂ Idx q with
      | none => apply hq; dsimp only [μ]; rw [hdec]; simp [hp]
      | some idx => exact hnot ⟨idx, Encodable.decode₂_eq_some.1 hdec⟩
    rw [← (Encodable.encode_injective (α := Idx)).tsum_eq hsupp]
    exact tsum_congr fun idx ↦ by dsimp only [μ]; rw [Encodable.decode₂_encode]; rfl
  have hmeas_max : Measurable (martingaleMaximal f) := Measurable.iSup fun n ↦
    ((hf_mart.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable.eNorm
  have hmeas_shell : ∀ j : ℤ, Measurable (fun z : Group m ↦
      if (2 : ℝ≥0∞) ^ j < martingaleMaximal f z then ((2 : ℝ≥0∞) ^ j) ^ p else 0) := fun j ↦
    Measurable.ite (measurableSet_lt measurable_const hmeas_max) measurable_const measurable_const
  have h1_inner : ∀ j : ℤ,
      (∑' k : ℕ, ∑' w : {w : ∀ r : Finset.range k, ZMod (m r) // w ∈ stopCylinders m hm f j k},
        ENNReal.ofReal (3 ^ p) * ((2 : ℝ≥0∞) ^ j) ^ p * ν (cylinder m k (embedPrefix m k w.1))) =
      ENNReal.ofReal (3 ^ p) * (((2 : ℝ≥0∞) ^ j) ^ p *
        ∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w))) := by
    intro j; rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [← Finset.sum_coe_sort (stopCylinders m hm f j k)
      (fun w ↦ ν (cylinder m k (embedPrefix m k w))), Finset.mul_sum, Finset.mul_sum, tsum_fintype]
    exact Finset.sum_congr rfl fun w _ ↦ by ring
  have hsig : ∀ j : ℤ,
      (∑' q : (Σ k : ℕ, {w : ∀ r : Finset.range k, ZMod (m r) // w ∈ stopCylinders m hm f j k}),
        ENNReal.ofReal (3 ^ p) * ((2 : ℝ≥0∞) ^ j) ^ p *
          ν (cylinder m q.1 (embedPrefix m q.1 q.2.1))) =
      ENNReal.ofReal (3 ^ p) * (((2 : ℝ≥0∞) ^ j) ^ p *
        ∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w))) :=
    fun j ↦ (tsum_sigma' _).trans (h1_inner j)
  have h1 : (∑' q : ℕ, ‖(μ q : ℂ)‖ₑ ^ p) = ENNReal.ofReal (3 ^ p) * ∑' j : ℤ,
      ((2 : ℝ≥0∞) ^ j) ^ p *
        (∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w))) := by
    rw [hbij_en.trans (tsum_congr hnorm_idx), tsum_sigma', tsum_congr hsig, ← ENNReal.tsum_mul_left]
  have h2 : (∑' j : ℤ, ((2 : ℝ≥0∞) ^ j) ^ p *
        (∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w)))) ≤
      (B : ℝ≥0∞) * ∫⁻ z, ∑' j : ℤ,
        (if (2 : ℝ≥0∞) ^ j < martingaleMaximal f z then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ∂ν := by
    calc (∑' j : ℤ, ((2 : ℝ≥0∞) ^ j) ^ p *
          (∑' k : ℕ, ∑ w ∈ stopCylinders m hm f j k, ν (cylinder m k (embedPrefix m k w))))
        ≤ ∑' j : ℤ, ((2 : ℝ≥0∞) ^ j) ^ p *
            ((B : ℝ≥0∞) * ν {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z}) :=
          tsum_le_tsum fun j ↦ by gcongr; exact stopCylinders_measure_le hm hB hdep_f j
      _ = (B : ℝ≥0∞) * ∑' j : ℤ, ((2 : ℝ≥0∞) ^ j) ^ p *
            ν {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z} := by
          rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun j ↦ by ring
      _ = (B : ℝ≥0∞) * ∑' j : ℤ, ∫⁻ z,
            (if (2 : ℝ≥0∞) ^ j < martingaleMaximal f z then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ∂ν := by
          congr 1; exact tsum_congr fun j ↦ by
            rw [← setLIntegral_const {z : Group m | (2 : ℝ≥0∞) ^ j < martingaleMaximal f z}
                (((2 : ℝ≥0∞) ^ j) ^ p),
              ← lintegral_indicator (measurableSet_lt measurable_const hmeas_max)]
            exact lintegral_congr fun z ↦ by simp [Set.indicator_apply]
      _ = (B : ℝ≥0∞) * ∫⁻ z, ∑' j : ℤ,
            (if (2 : ℝ≥0∞) ^ j < martingaleMaximal f z then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ∂ν := by
          rw [lintegral_tsum fun j ↦ (hmeas_shell j).aemeasurable]
  have hbound : ∑' q : ℕ, ‖(μ q : ℂ)‖ₑ ^ p ≤ C * ∫⁻ z, martingaleMaximal f z ^ p ∂ν := by
    calc ∑' q : ℕ, ‖(μ q : ℂ)‖ₑ ^ p
        ≤ ENNReal.ofReal (3 ^ p) * ((B : ℝ≥0∞) * ∫⁻ z, ∑' j : ℤ,
            (if (2 : ℝ≥0∞) ^ j < martingaleMaximal f z then ((2 : ℝ≥0∞) ^ j) ^ p else 0) ∂ν) := by
          rw [h1]; gcongr
      _ ≤ ENNReal.ofReal (3 ^ p) * ((B : ℝ≥0∞) * ∫⁻ z,
            ENNReal.ofReal ((1 - (2 : ℝ) ^ (-p))⁻¹) * martingaleMaximal f z ^ p ∂ν) := by
          gcongr; exact dyadic_shell_tsum_rpow_le hp _
      _ = C * ∫⁻ z, martingaleMaximal f z ^ p ∂ν := by
          rw [lintegral_const_mul _ (hmeas_max.pow_const p), ← mul_assoc, ← mul_assoc]
  have htsum_eq : ∀ n x, ∑' q : ℕ, (μ q : ℂ) * partialSum m hm (radix m n) (a q) x = f n x := by
    intro n x
    have hsupp2 : Function.support (fun q ↦ (μ q : ℂ) * partialSum m hm (radix m n) (a q) x) ⊆
        Set.range (Encodable.encode (α := Idx)) := fun q hq ↦ by
      by_contra hnot
      cases hdec : Encodable.decode₂ Idx q with
      | none => apply hq; dsimp only [μ]; rw [hdec]; simp
      | some idx => exact hnot ⟨idx, Encodable.decode₂_eq_some.1 hdec⟩
    rw [← (Encodable.encode_injective (α := Idx)).tsum_eq hsupp2]
    have hterm : ∀ idx : Idx,
        (μ (Encodable.encode idx) : ℂ) *
          partialSum m hm (radix m n) (a (Encodable.encode idx)) x =
        (cylinder m idx.2.1 (embedPrefix m idx.2.1 idx.2.2.1)).indicator
          (fun y ↦ stoppedMartingale m hm f (idx.1 + 1) n y -
            stoppedMartingale m hm f idx.1 n y) x := fun idx ↦ by
      dsimp only [a, μ]; rw [Encodable.decode₂_encode]; exact hrecon_idx idx n x
    simp_rw [hterm]; exact tsum_stopCylinders_eq_f hm hdep_f hf0 n x
  exact ⟨a, μ, ha_atom, hμ_nn, hbound, hbound.trans_lt (ENNReal.mul_lt_top hC_lt hf_lint), htsum_eq⟩

private lemma ennreal_tsum_nat_succ (u : ℕ → ℝ≥0∞) : ∑' k, u k = u 0 + ∑' k, u (k + 1) := by
  rw [ENNReal.tsum_eq_iSup_nat, ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
  refine le_antisymm (iSup_le fun K ↦ ?_) (iSup_le fun K ↦ ?_)
  · cases K with
    | zero => simp
    | succ K =>
      rw [Finset.sum_range_succ', add_comm _ (u 0)]
      exact le_iSup (fun n ↦ u 0 + ∑ k ∈ Finset.range n, u (k + 1)) K
  · rw [add_comm (u 0), ← Finset.sum_range_succ']
    exact le_iSup (fun n ↦ ∑ k ∈ Finset.range n, u k) (K + 1)

/-- Necessity of Weisz's atomic decomposition for general martingales in `H_p(G_m)` on bounded
Vilenkin groups (`0 < p ≤ 1`), with uniform two-sided quasinorm bounds: there exists `C < ⊤`
(depending only on `m` and `p`) such that every `f ∈ H_p(G_m)` admits a `p`-atomic decomposition
`f_n = \sum_k \mu_k S_{M_n} a_k` with
`\int (f^*)^p\,d\mu \le \sum_k \|\mu_k\|^p \le C \int (f^*)^p\,d\mu`. -/
theorem exists_atomicDecomp_of_memMartingaleHardy {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k)
    (hbdd : IsBounded m) {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ {f : ℕ → Group m → ℂ},
      MemMartingaleHardy m hm p f →
        ∃ (a : ℕ → Group m → ℂ) (μ : ℕ → ℂ),
          (∀ k, IsPAtom m hm p (a k)) ∧
            (∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm ≤ ∑' k, ‖μ k‖ₑ ^ p) ∧
            (∑' k, ‖μ k‖ₑ ^ p ≤ C * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm) ∧
            (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
            ∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x := by
  obtain ⟨C₁, hC₁_lt, hdecomp₁⟩ := exists_meanZeroAtomicDecomp_of_fzero hm hbdd hp
  let C : ℝ≥0∞ := 1 + C₁ * (2 : ℝ≥0∞) ^ p
  have hC_lt : C < ⊤ := ENNReal.add_lt_top.2 ⟨ENNReal.one_lt_top,
    ENNReal.mul_lt_top hC₁_lt (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top)⟩
  refine ⟨C, hC_lt, fun {f} hf ↦ ?_⟩
  rcases hf with ⟨_, hf_mart, hf_lint⟩
  have hdep0 : DependsOn (f 0) (Finset.range 0) :=
    (stronglyMeasurable_cylinderFiltration_iff_dependsOn m 0 (f 0)).1 (hf_mart.stronglyMeasurable 0)
  let c₀ : ℂ := f 0 0
  have hf0_const : ∀ x, f 0 x = c₀ := fun x ↦ hdep0 (by simp)
  let g : ℕ → Group m → ℂ := fun n x ↦ f n x - c₀
  have hg_max_le : ∀ x, martingaleMaximal g x ≤ 2 * martingaleMaximal f x := fun x ↦
    iSup_le fun n ↦ by
      have h1 : ‖g n x‖ₑ ≤ ‖f n x‖ₑ + ‖c₀‖ₑ := by
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
          ← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      exact h1.trans (add_le_add (le_iSup (fun k ↦ ‖f k x‖ₑ) n)
        (hf0_const x ▸ le_iSup (fun k ↦ ‖f k x‖ₑ) 0)) |>.trans_eq (two_mul _).symm
  have hmeas_f : Measurable (martingaleMaximal f) := Measurable.iSup fun n ↦
    ((hf_mart.stronglyMeasurable n).mono (cylinderFiltration_le m n)).measurable.eNorm
  have hg_lint : ∫⁻ x, martingaleMaximal g x ^ p ∂haarMeasure m hm ≤
      (2 : ℝ≥0∞) ^ p * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm :=
    (lintegral_mono fun x ↦ (ENNReal.rpow_le_rpow (hg_max_le x) hp.le).trans_eq
      (ENNReal.mul_rpow_of_nonneg 2 (martingaleMaximal f x) hp.le)).trans_eq
      (lintegral_const_mul _ (hmeas_f.pow_const p))
  have hg_mem : MemMartingaleHardy m hm p g :=
    ⟨hp, hf_mart.sub (martingale_const (cylinderFiltration m) (haarMeasure m hm) c₀),
      hg_lint.trans_lt (ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg hp.le ENNReal.ofNat_ne_top) hf_lint)⟩
  obtain ⟨a', μ', ha', _, hbound', htsum_lt', hrecon'⟩ :=
    hdecomp₁ hg_mem fun x ↦ sub_eq_zero.2 (hf0_const x)
  obtain ⟨a, ha0, has⟩ : ∃ a : ℕ → Group m → ℂ, a 0 = (fun _ ↦ 1) ∧ ∀ k, a (k + 1) = a' k :=
    ⟨fun k ↦ if k = 0 then (fun _ ↦ 1) else a' (k - 1), ite_eq_left rfl, fun k ↦ by simp⟩
  obtain ⟨μ, hμ0, hμs⟩ : ∃ μ : ℕ → ℂ, μ 0 = c₀ ∧ ∀ k, μ (k + 1) = (μ' k : ℂ) :=
    ⟨fun k ↦ if k = 0 then c₀ else (μ' (k - 1) : ℂ), ite_eq_left rfl, fun k ↦ by simp⟩
  have ha_atom : ∀ k, IsPAtom m hm p (a k) := fun k ↦ by
    cases k with
    | zero => rw [ha0]; exact IsPAtom.const_one m hm hp
    | succ k => rw [has k]; exact (ha' k).isPAtom
  have hμ'_sum : Summable fun k ↦ ‖(μ' k : ℂ)‖ :=
    summable_norm_of_tsum_enorm_rpow_lt_top hp hp1 htsum_lt'
  have hrecon : ∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x := fun n x ↦ by
    have hsum_all : Summable fun k ↦ μ k * partialSum m hm (radix m n) (a k) x :=
      (summable_nat_add_iff 1).1 (Summable.of_norm_bounded
        (hμ'_sum.mul_right ((radix m n : ℝ≥0∞) ^ (1 / p)).toReal) fun k ↦ by
          rw [hμs k, has k, norm_mul]
          exact mul_le_mul_of_nonneg_left
            (norm_partialSum_radix_le_of_isPAtom hm (ha' k).isPAtom n x)
            (norm_nonneg (μ' k : ℂ)))
    rw [hsum_all.tsum_eq_zero_add, hμ0, ha0, partialSum_radix_const_one m hm n x, mul_one]
    simp_rw [hμs, has, hrecon' n x]; exact add_sub_cancel c₀ (f n x)
  have hc₀_le : ‖c₀‖ₑ ^ p ≤ ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
    calc ‖c₀‖ₑ ^ p = ∫⁻ _, ‖c₀‖ₑ ^ p ∂haarMeasure m hm := by
          rw [lintegral_const, measure_univ, mul_one]
      _ ≤ ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := lintegral_mono fun x ↦
          ENNReal.rpow_le_rpow (hf0_const x ▸ le_iSup (fun n ↦ ‖f n x‖ₑ) 0) hp.le
  have hup1 : ‖c₀‖ₑ ^ p + ∑' k, ‖(μ' k : ℂ)‖ₑ ^ p ≤
      ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm +
        C₁ * ∫⁻ x, martingaleMaximal g x ^ p ∂haarMeasure m hm :=
    add_le_add hc₀_le hbound'
  have hup2 : ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm +
        C₁ * ∫⁻ x, martingaleMaximal g x ^ p ∂haarMeasure m hm ≤
      ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm +
        C₁ * ((2 : ℝ≥0∞) ^ p * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm) :=
    add_le_add (le_refl _) (mul_le_mul' (le_refl C₁) hg_lint)
  have hup3 : ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm +
        C₁ * ((2 : ℝ≥0∞) ^ p * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm) =
      C * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
    dsimp only [C]; rw [add_mul, one_mul, mul_assoc]
  have hupper : ∑' k, ‖μ k‖ₑ ^ p ≤ C * ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm := by
    rw [ennreal_tsum_nat_succ, hμ0]; simp_rw [hμs]; exact (hup1.trans hup2).trans_eq hup3
  have htsum_lt : ∑' k, ‖μ k‖ₑ ^ p < ⊤ := hupper.trans_lt (ENNReal.mul_lt_top hC_lt hf_lint)
  have hmax_eq : martingaleMaximal f =
      martingaleMaximal (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) :=
    funext fun x ↦ iSup_congr fun n ↦ congrArg ENorm.eNorm (hrecon n x).symm
  have hlower : ∫⁻ x, martingaleMaximal f x ^ p ∂haarMeasure m hm ≤ ∑' k, ‖μ k‖ₑ ^ p :=
    hmax_eq ▸ (memMartingaleHardy_of_atomic hm hp hp1 ha_atom htsum_lt).2
  exact ⟨a, μ, ha_atom, hlower, hupper, htsum_lt, hrecon⟩

/-- Characterization of `MemMartingaleHardy m hm p` (`0 < p ≤ 1`) on bounded Vilenkin groups via
`p`-atomic decompositions. -/
theorem memMartingaleHardy_iff_atomic {m : ℕ → ℕ} (hm : ∀ k, 2 ≤ m k) (hbdd : IsBounded m)
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (f : ℕ → Group m → ℂ) :
    MemMartingaleHardy m hm p f ↔
      ∃ (μ : ℕ → ℂ) (a : ℕ → Group m → ℂ),
        (∀ k, IsPAtom m hm p (a k)) ∧ (∑' k, ‖μ k‖ₑ ^ p < ⊤) ∧
        ∀ n x, ∑' k, μ k * partialSum m hm (radix m n) (a k) x = f n x := by
  constructor
  · intro hf
    obtain ⟨_, _, hdecomp⟩ := exists_atomicDecomp_of_memMartingaleHardy hm hbdd hp hp1
    obtain ⟨a, μ, ha, _, _, htsum_lt, hrecon⟩ := hdecomp hf
    exact ⟨μ, a, ha, htsum_lt, hrecon⟩
  · rintro ⟨μ, a, ha, hμ, hrecon⟩
    have hf_eq : (fun n x ↦ ∑' k, μ k * partialSum m hm (radix m n) (a k) x) = f :=
      funext fun n ↦ funext fun x ↦ hrecon n x
    exact hf_eq ▸ (memMartingaleHardy_of_atomic hm hp hp1 ha hμ).1

end Vilenkin
