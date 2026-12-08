module

public import PaperLib.Analysis.WalshSeries.Atomic

/-!
# Fejér Mean Atomic Subadditivity and Weisz Sublinear Operator Criterion

Atomic $H_p(G) \to L^p(G)$ ($0 < p \le 1$) boundedness tools for Walsh–Fejér means and general
countably $p$-subadditive operators on `MeasureTheory.DyadicMartingale`:

1. **Fejér mean atomic commutation & $p$-subadditivity**: termwise `HasSum` commutation
   `MeasureTheory.DyadicMartingale.hasSum_fejerMean_of_atomic`, Lebesgue-integral $p$-subadditivity
   `MeasureTheory.DyadicMartingale.lintegral_fejerMean_rpow_le_of_atomic`, and Bochner-integral
   $p$-subadditivity `MeasureTheory.DyadicMartingale.integral_abs_fejerMean_rpow_le_of_atomic`.
2. **Weisz sublinear operator criterion**:
   `MeasureTheory.DyadicMartingale.exists_uniform_eLpNorm_le_hardyENNorm_of_atomic_subadditive`
   and `MeasureTheory.DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_atomic_subadditive`,
   showing that any Borel-measurable, countably $p$-subadditive operator controlled in $L^p$ on
   the constant atom, in $L^2$ on zero-mean atom supports, and in $L^p$ off atom supports is
   bounded from $H_p(G)$ to $L^p(G)$ for $0 < p \le 1$ with a uniform constant.

## Main declarations

* `MeasureTheory.DyadicMartingale.hasSum_fejerMean_of_atomic`,
  `MeasureTheory.DyadicMartingale.lintegral_fejerMean_rpow_le_of_atomic`,
  `MeasureTheory.DyadicMartingale.integral_abs_fejerMean_rpow_le_of_atomic`,
  `MeasureTheory.DyadicMartingale.exists_uniform_eLpNorm_le_hardyENNorm_of_atomic_subadditive`,
  `MeasureTheory.DyadicMartingale.exists_eLpNorm_le_hardyENNorm_of_atomic_subadditive`.
-/

public section

open Filter Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace MeasureTheory

namespace DyadicMartingale

private lemma finset_sum_rpow_le_sum_rpow' {ι : Type*} (s : Finset ι) (u : ι → ℝ≥0∞) {p : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) : (∑ k ∈ s, u k) ^ p ≤ ∑ k ∈ s, u k ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ENNReal.zero_rpow_of_pos hp]
  | insert i t hit ih =>
    rw [Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ENNReal.rpow_add_le_add_rpow _ _ hp.le hp1).trans (add_le_add_right ih _)

private lemma ennreal_tsum_rpow_le' {ι : Type*} (u : ι → ℝ≥0∞) {p : ℝ} (hp : 0 < p)
    (hp1 : p ≤ 1) : (∑' k, u k) ^ p ≤ ∑' k, u k ^ p := by
  rw [tsum_eq_iSup_sum, ENNReal.iSup_rpow_of_pos hp]
  exact iSup_le fun s ↦ (finset_sum_rpow_le_sum_rpow' s u hp hp1).trans (sum_le_tsum s)

private lemma walshFejerMean_walshPartialSum_two_pow (m : ℕ) (f : CantorGroup → ℝ)
    (x : CantorGroup) :
    walshFejerMean m f x = walshFejerMean m (walshPartialSum (2 ^ m) f) x := by
  have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  simp_rw [walshFejerMean_def]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
  rw [walshPartialSum_walshPartialSum, min_eq_left ((Finset.mem_Icc.mp hj).2.trans hm_le)]

private lemma abs_walshFejerMean_le_of_atom {p : ℝ} (hp : 0 < p) {f : CantorGroup → ℝ}
    (hf : IsSimpleDyadicAtom p f) (m : ℕ) (x : CantorGroup) :
    |walshFejerMean m f x| ≤ 2 * (2 : ℝ) ^ ((m : ℝ) / p) := by
  rw [walshFejerMean_walshPartialSum_two_pow m f x,
    walshFejerMean_eq_integral_add_fejer m (integrable_walshPartialSum (2 ^ m) f) x]
  have hint_prod : Integrable
      (fun y ↦ walshPartialSum (2 ^ m) f (x + y) * walshFejerKernel m y) cantorMeasure :=
    Integrable.mono'
      ((integrable_walshFejerKernel m).abs.const_mul ((2 : ℝ) ^ ((m : ℝ) / p)))
      (((measurable_walshPartialSum (2 ^ m) f).comp (measurable_const_add x)).mul
        (measurable_walshFejerKernel m)).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hf.abs_walshPartialSum_two_pow_le hp m _)
          (abs_nonneg _))
  calc |∫ y, walshPartialSum (2 ^ m) f (x + y) * walshFejerKernel m y ∂cantorMeasure|
      ≤ ∫ y, |walshPartialSum (2 ^ m) f (x + y) * walshFejerKernel m y|
          ∂cantorMeasure := abs_integral_le_integral_abs
    _ ≤ ∫ y, (2 : ℝ) ^ ((m : ℝ) / p) * |walshFejerKernel m y| ∂cantorMeasure :=
        integral_mono hint_prod.abs ((integrable_walshFejerKernel m).abs.const_mul _)
          fun y ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_right (hf.abs_walshPartialSum_two_pow_le hp m _)
              (abs_nonneg _)
    _ = (2 : ℝ) ^ ((m : ℝ) / p) * ∫ y, |walshFejerKernel m y| ∂cantorMeasure :=
        integral_const_mul _ _
    _ ≤ (2 : ℝ) ^ ((m : ℝ) / p) * 2 :=
        mul_le_mul_of_nonneg_left (integral_abs_walshFejerKernel_le_two m) (by positivity)
    _ = 2 * (2 : ℝ) ^ ((m : ℝ) / p) := mul_comm _ _

/-- Termwise `HasSum` commutation for Walsh–Fejér means of an atomic decomposition: if
$F_n(x) = \sum_{k=0}^\infty \mu_k (S_{2^n} a_k)(x)$ ($0 < p \le 1$), then for every $m \in
\mathbb{N}$ and $x \in G$, $\sigma_m F(x) = \sum_{k=0}^\infty \mu_k (\sigma_m a_k)(x)$. -/
theorem hasSum_fejerMean_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (m : ℕ) (x : CantorGroup) :
    HasSum (fun k ↦ μ_seq k * walshFejerMean m (a k) x) (F.fejerMean m x) := by
  have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hsum1 := summable_abs_of_summable_rpow hp hp1 hμ
  have hbound : ∀ k y, |μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y)| ≤
      (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)) * |walshFejerKernel m (x + y)| := fun k y ↦ by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((ha k).abs_walshPartialSum_two_pow_le hp m y) (abs_nonneg _)) (abs_nonneg _)
  have hint_ker : Integrable (fun y ↦ |walshFejerKernel m (x + y)|) cantorMeasure :=
    (measurePreserving_add_left_cantorMeasure x).integrable_comp_of_integrable
      (integrable_walshFejerKernel m).abs
  have hint_term : ∀ k, Integrable
      (fun y ↦ μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y))
      cantorMeasure := fun k ↦
    Integrable.mono' (hint_ker.const_mul (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)))
      (((measurable_walshPartialSum (2 ^ m) (a k)).const_mul _).mul
        ((measurable_walshFejerKernel m).comp (measurable_const_add x))).aestronglyMeasurable
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hbound k y)
  have hnorm_summable : Summable (fun k ↦ ∫ y,
      ‖μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y)‖ ∂cantorMeasure) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
      ((hsum1.mul_right ((2 : ℝ) ^ ((m : ℝ) / p))).mul_right
        (∫ y, |walshFejerKernel m (x + y)| ∂cantorMeasure))
    calc ∫ y, ‖μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y)‖
            ∂cantorMeasure
        ≤ ∫ y, (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)) * |walshFejerKernel m (x + y)|
            ∂cantorMeasure := integral_mono (hint_term k).norm
              (hint_ker.const_mul _) fun y ↦ by simpa [Real.norm_eq_abs] using hbound k y
      _ = (|μ_seq k| * (2 : ℝ) ^ ((m : ℝ) / p)) *
            ∫ y, |walshFejerKernel m (x + y)| ∂cantorMeasure := integral_const_mul _ _
  have hhasSum_int := hasSum_integral_of_summable_integral_norm hint_term hnorm_summable
  have hsum_fn : ∀ y,
      (∑' k, μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y)) =
      F m y * walshFejerKernel m (x + y) := fun y ↦
    ((hF m y).mul_right (walshFejerKernel m (x + y))).tsum_eq
  have hfejer_F : F.fejerMean m x =
      ∫ y, (∑' k, μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y))
        ∂cantorMeasure := by
    rw [F.fejerMean_eq_walshFejerMean_of_le hm_le,
      walshFejerMean_eq_integral_fejer m (F.integrable m) x]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ (hsum_fn y).symm)
  have hfejer_ak : ∀ k, μ_seq k * walshFejerMean m (a k) x =
      ∫ y, μ_seq k * walshPartialSum (2 ^ m) (a k) y * walshFejerKernel m (x + y)
        ∂cantorMeasure := fun k ↦ by
    rw [walshFejerMean_walshPartialSum_two_pow m (a k) x,
      walshFejerMean_eq_integral_fejer m (integrable_walshPartialSum (2 ^ m) (a k)) x,
      ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; ring)
  simpa only [← hfejer_F, ← hfejer_ak] using hhasSum_int

/-- Lebesgue-integral $p$-subadditivity of Fejér means along an atomic decomposition
($0 < p \le 1$):
$\int_G |\sigma_m F|^p \, d\mu \le \sum_{k=0}^\infty |\mu_k|^p \int_G |\sigma_m a_k|^p \, d\mu$.
-/
theorem lintegral_fejerMean_rpow_le_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (m : ℕ) :
    ∫⁻ x, ‖F.fejerMean m x‖ₑ ^ p ∂cantorMeasure ≤
      ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
        ∫⁻ x, ‖walshFejerMean m (a k) x‖ₑ ^ p ∂cantorMeasure := by
  have hpt : ∀ x, ‖F.fejerMean m x‖ₑ ^ p ≤
      ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖walshFejerMean m (a k) x‖ₑ ^ p := fun x ↦ by
    have hsum := hasSum_fejerMean_of_atomic hp hp1 ha hμ hF m x
    have hsum1 := summable_abs_of_summable_rpow hp hp1 hμ
    have habs_sum : Summable (fun k ↦ |μ_seq k * walshFejerMean m (a k) x|) :=
      Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        (fun k ↦ by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_walshFejerMean_le_of_atom hp (ha k) m x)
            (abs_nonneg _))
        (hsum1.mul_right (2 * (2 : ℝ) ^ ((m : ℝ) / p)))
    have habs : |F.fejerMean m x| ≤ ∑' k, |μ_seq k * walshFejerMean m (a k) x| := by
      have hts := hsum.tsum_eq
      change ‖F.fejerMean m x‖ ≤ ∑' k, ‖μ_seq k * walshFejerMean m (a k) x‖
      rw [← hts]
      exact norm_tsum_le_tsum_norm habs_sum
    have hle_enorm : ‖F.fejerMean m x‖ₑ ≤
        ∑' k, ‖μ_seq k‖ₑ * ‖walshFejerMean m (a k) x‖ₑ := by
      calc ‖F.fejerMean m x‖ₑ
          = ENNReal.ofReal |F.fejerMean m x| := Real.eNorm_eq_ofReal_abs _
        _ ≤ ENNReal.ofReal (∑' k, |μ_seq k * walshFejerMean m (a k) x|) :=
            ENNReal.ofReal_le_ofReal habs
        _ = ∑' k, ENNReal.ofReal |μ_seq k * walshFejerMean m (a k) x| :=
            ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ abs_nonneg _) habs_sum
        _ = ∑' k, ‖μ_seq k‖ₑ * ‖walshFejerMean m (a k) x‖ₑ :=
            tsum_congr fun k ↦ by rw [← Real.eNorm_eq_ofReal_abs, eNorm_mul]
    calc ‖F.fejerMean m x‖ₑ ^ p
        ≤ (∑' k, ‖μ_seq k‖ₑ * ‖walshFejerMean m (a k) x‖ₑ) ^ p :=
          ENNReal.rpow_le_rpow hle_enorm hp.le
      _ ≤ ∑' k, (‖μ_seq k‖ₑ * ‖walshFejerMean m (a k) x‖ₑ) ^ p := ennreal_tsum_rpow_le' _ hp hp1
      _ = ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖walshFejerMean m (a k) x‖ₑ ^ p := by
          refine tsum_congr fun k ↦ ?_
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, Real.eNorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  calc ∫⁻ x, ‖F.fejerMean m x‖ₑ ^ p ∂cantorMeasure
      ≤ ∫⁻ x, (∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖walshFejerMean m (a k) x‖ₑ ^ p)
          ∂cantorMeasure := lintegral_mono hpt
    _ = ∑' k, ∫⁻ x, ENNReal.ofReal (|μ_seq k| ^ p) * ‖walshFejerMean m (a k) x‖ₑ ^ p
          ∂cantorMeasure := lintegral_tsum fun k ↦
            ((measurable_walshFejerMean m (a k)).eNorm.pow_const p |>.const_mul _).aemeasurable
    _ = ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
          ∫⁻ x, ‖walshFejerMean m (a k) x‖ₑ ^ p ∂cantorMeasure := by
        refine tsum_congr fun k ↦ ?_
        exact lintegral_const_mul _ ((measurable_walshFejerMean m (a k)).eNorm.pow_const p)

/-- Bochner-integral $p$-subadditivity of Fejér means along an atomic decomposition ($0 < p \le 1$):
$\int_G |\sigma_m F|^p \, d\mu \le \sum_{k=0}^\infty |\mu_k|^p \int_G |\sigma_m a_k|^p \, d\mu$.
-/
theorem integral_abs_fejerMean_rpow_le_of_atomic {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    {a : ℕ → CantorGroup → ℝ} (ha : ∀ k, IsSimpleDyadicAtom p (a k)) {μ_seq : ℕ → ℝ}
    (hμ : Summable (fun k ↦ |μ_seq k| ^ p)) {F : DyadicMartingale}
    (hF : ∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x))
    (m : ℕ) :
    ∫ x, |F.fejerMean m x| ^ p ∂cantorMeasure ≤
      ∑' k, |μ_seq k| ^ p * ∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure := by
  have hm_le : m ≤ 2 ^ m := Nat.lt_two_pow_self.le
  have hF_meas := F.measurable_fejerMean m
  have hF_int_p : Integrable (fun x ↦ |F.fejerMean m x| ^ p) cantorMeasure := by
    obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace
      (F.measurable_dyadicMeasurableSpace_fejerMean hm_le)
    exact Integrable.of_bound ((hF_meas.norm).pow_const p).aestronglyMeasurable (M ^ p)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact Real.rpow_le_rpow (abs_nonneg _) (hM x) hp.le)
  have hF_lint : ∫⁻ x, ‖F.fejerMean m x‖ₑ ^ p ∂cantorMeasure =
      ENNReal.ofReal (∫ x, |F.fejerMean m x| ^ p ∂cantorMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hF_int_p (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have ha_int_p : ∀ k, Integrable (fun x ↦ |walshFejerMean m (a k) x| ^ p) cantorMeasure :=
    fun k ↦ by
      have hm_meas : Measurable[dyadicMeasurableSpace m] (walshFejerMean m (a k)) := by
        simpa using (regular (a k)).measurable_dyadicMeasurableSpace_fejerMean hm_le
      obtain ⟨M, -, hM⟩ := exists_abs_le_of_measurable_dyadicMeasurableSpace hm_meas
      exact Integrable.of_bound
        (((measurable_walshFejerMean m (a k)).norm).pow_const p).aestronglyMeasurable (M ^ p)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          exact Real.rpow_le_rpow (abs_nonneg _) (hM x) hp.le)
  have ha_lint : ∀ k, ∫⁻ x, ‖walshFejerMean m (a k) x‖ₑ ^ p ∂cantorMeasure =
      ENNReal.ofReal (∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure) := fun k ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (ha_int_p k)
      (Eventually.of_forall fun _ ↦ by positivity)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have ha_ub : ∀ k, ∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure ≤
      (2 * (2 : ℝ) ^ ((m : ℝ) / p)) ^ p := fun k ↦ by
    calc ∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure
        ≤ ∫ _, (2 * (2 : ℝ) ^ ((m : ℝ) / p)) ^ p ∂cantorMeasure :=
          integral_mono (ha_int_p k) (integrable_const _) fun x ↦
            Real.rpow_le_rpow (abs_nonneg _) (abs_walshFejerMean_le_of_atom hp (ha k) m x) hp.le
      _ = (2 * (2 : ℝ) ^ ((m : ℝ) / p)) ^ p := by simp
  have hsum_rhs : Summable (fun k ↦ |μ_seq k| ^ p * ∫ x, |walshFejerMean m (a k) x| ^ p
      ∂cantorMeasure) :=
    Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))
      (fun k ↦ mul_le_mul_of_nonneg_left (ha_ub k) (by positivity))
      (hμ.mul_right _)
  have hle_lint := lintegral_fejerMean_rpow_le_of_atomic hp hp1 ha hμ hF m
  rw [hF_lint] at hle_lint
  simp_rw [ha_lint] at hle_lint
  have hrhs_eq : (∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
      ENNReal.ofReal (∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure)) =
      ENNReal.ofReal (∑' k, |μ_seq k| ^ p * ∫ x, |walshFejerMean m (a k) x| ^ p ∂cantorMeasure) :=
    by
    rw [ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity)) hsum_rhs]
    exact tsum_congr fun k ↦ (ENNReal.ofReal_mul (by positivity)).symm
  rw [hrhs_eq] at hle_lint
  exact (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun k ↦
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ by positivity))).mp hle_lint

/-- Uniform Weisz atomic criterion for $H_p(G) \to L^p(G)$ ($0 < p \le 1$) boundedness of sublinear
operators: for any $0 < p \le 1$ and $A, B \ge 0$, there exists a uniform constant $C > 0$ depending
only on $(p, A, B)$ such that for every operator
$T : \mathrm{DyadicMartingale} \to (G \to \mathbb{R})$ producing Borel measurable functions,
countably $p$-subadditive along atomic series
$|T(F)(x)|^p \le \sum_{k=0}^\infty |\mu_k|^p |T(\mathrm{regular}(a_k))(x)|^p$, bounded on the
constant atom by $\|T(\mathrm{regular}(1))\|_{L^p(G)} \le A$, and satisfying on every zero-mean
dyadic $p$-atom $a$ supported in $I = I_m(x_0)$ the support $L^2$-bound
$\int_I |T(\mathrm{regular}(a))|^2 \, d\mu \le A^2 \mu(I)^{1 - 2/p}$ and off-support $L^p$-tail
bound $\int_{I^c} |T(\mathrm{regular}(a))|^p \, d\mu \le B$, one has
$\|T(F)\|_{L^p(G)} \le C \|F\|_{H_p(G)}$ for every dyadic martingale $F$. -/
theorem exists_uniform_eLpNorm_le_hardyENNorm_of_atomic_subadditive
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C > 0, ∀ (T : DyadicMartingale → CantorGroup → ℝ),
      (∀ F, Measurable (T F)) →
      (∀ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ) (F : DyadicMartingale),
        (∀ k, IsSimpleDyadicAtom p (a k)) → Summable (fun k ↦ |μ_seq k| ^ p) →
        (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) →
        ∀ x, ENNReal.ofReal (|T F x| ^ p) ≤
          ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ENNReal.ofReal (|T (regular (a k)) x| ^ p)) →
      eLpNorm (T (regular (fun _ ↦ 1))) (ENNReal.ofReal p) cantorMeasure ≤ ENNReal.ofReal A →
      (∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
        IsZeroMeanDyadicAtom p m x₀ a →
        ∫⁻ x in dyadicCylinder m x₀, ‖T (regular a) x‖ₑ ^ 2 ∂cantorMeasure ≤
          ENNReal.ofReal (A ^ 2 * cantorMeasure.real (dyadicCylinder m x₀) ^ (1 - 2 / p))) →
      (∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
        IsZeroMeanDyadicAtom p m x₀ a →
        ∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (regular a) x‖ₑ ^ p ∂cantorMeasure ≤
          ENNReal.ofReal B) →
      ∀ F : DyadicMartingale,
        eLpNorm (T F) (ENNReal.ofReal p) cantorMeasure ≤ ENNReal.ofReal C * F.hardyENNorm p := by
  obtain ⟨C_p, hC_p_pos, hex⟩ := exists_atomic_decomp_of_memHardy hp hp1
  let K₀ : ℝ := max 1 (A ^ p + B)
  have hK₀_pos : 0 < K₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let C : ℝ := (K₀ * C_p) ^ (1 / p)
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (mul_pos hK₀_pos hC_p_pos) _
  refine ⟨C, hC_pos, fun T hT_meas hT_sub hT_const hT_atom_L2 hT_atom_compl F ↦ ?_⟩
  by_cases hF : F.MemHardy p
  · obtain ⟨a, μ_seq, ha, hμ, hsum, hbound⟩ := hex F hF
    have h_atom : ∀ k, ∫⁻ x, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure ≤ ENNReal.ofReal K₀ := by
      intro k
      rcases (isSimpleDyadicAtom_def p (a k)).mp (ha k) with h1 | ⟨m, x₀, hz⟩
      · have ha1 : regular (a k) = regular (fun _ ↦ 1) := by congr 1; exact funext h1
        rw [ha1]
        have hl := hT_const
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
          ENNReal.ofReal_ne_top (hT_meas _).aestronglyMeasurable,
          ENNReal.toReal_ofReal hp.le] at hl
        have hr := ENNReal.rpow_le_rpow hl hp.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
          ENNReal.ofReal_rpow_of_nonneg hA hp.le] at hr
        exact hr.trans (ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right hB).trans
          (le_max_right _ _)))
      · have hsplit : ∫⁻ x, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure =
            (∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure) +
            (∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure) := by
          rw [← lintegral_add_compl _ (measurableSet_dyadicCylinder m x₀)]
        have h_in : ∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure ≤
            ENNReal.ofReal (A ^ p) := by
          let ν := cantorMeasure.restrict (dyadicCylinder m x₀)
          have hp_le_2 : ENNReal.ofReal p ≤ 2 := by
            rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
            exact ENNReal.ofReal_le_ofReal (hp1.trans (by norm_num))
          have hcomp := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp_le_2
            ((hT_meas (regular (a k))).aestronglyMeasurable (μ := ν))
          have hν_univ : ν Set.univ = cantorMeasure (dyadicCylinder m x₀) := by simp [ν]
          have heLp_p : eLpNorm (T (regular (a k))) (ENNReal.ofReal p) ν =
              (∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure) ^
                (1 / p) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
              ENNReal.ofReal_ne_top (hT_meas _).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
          have heLp_2 : eLpNorm (T (regular (a k))) 2 ν =
              (∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ 2 ∂cantorMeasure) ^
                (1 / 2 : ℝ) := by
            rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
              (hT_meas _).aestronglyMeasurable]
            simp [ν]
          rw [heLp_p, heLp_2, hν_univ, ENNReal.toReal_ofReal hp.le,
            show (2 : ℝ≥0∞).toReal = 2 by simp] at hcomp
          have hcomp_p := ENNReal.rpow_le_rpow hcomp hp.le
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
            ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
            at hcomp_p
          have hl2 := ENNReal.rpow_le_rpow (hT_atom_L2 m x₀ (a k) hz)
            (by positivity : 0 ≤ (1 / 2 : ℝ) * p)
          have hm_pos : 0 < cantorMeasure.real (dyadicCylinder m x₀) := by
            rw [cantorMeasure_real_dyadicCylinder]; positivity
          have hmeas_eq : cantorMeasure (dyadicCylinder m x₀) =
              ENNReal.ofReal (cantorMeasure.real (dyadicCylinder m x₀)) := by
            rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
          have hexp_nn : 0 ≤ (1 / p - 1 / 2) * p := by
            have : (1 / p - 1 / 2) * p = 1 - p / 2 := by field_simp [hp.ne']
            linarith
          calc ∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure
              ≤ (∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ 2 ∂cantorMeasure) ^
                    ((1 / 2 : ℝ) * p) *
                  cantorMeasure (dyadicCylinder m x₀) ^ ((1 / p - 1 / 2) * p) := hcomp_p
            _ ≤ ENNReal.ofReal (A ^ 2 * cantorMeasure.real (dyadicCylinder m x₀) ^ (1 - 2 / p)) ^
                    ((1 / 2 : ℝ) * p) *
                  cantorMeasure (dyadicCylinder m x₀) ^ ((1 / p - 1 / 2) * p) :=
                  mul_le_mul_of_nonneg_right hl2 zero_le
            _ = ENNReal.ofReal (A ^ p) := by
                  rw [hmeas_eq, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
                    ENNReal.ofReal_rpow_of_nonneg hm_pos.le hexp_nn,
                    ← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  rw [Real.mul_rpow (sq_nonneg A) (by positivity), ← Real.rpow_natCast A 2,
                    ← Real.rpow_mul hA, ← Real.rpow_mul hm_pos.le,
                    show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) * p) = p by norm_num; ring,
                    mul_assoc (A ^ p), ← Real.rpow_add hm_pos]
                  have hexp : (1 - 2 / p) * ((1 / 2 : ℝ) * p) + (1 / p - 1 / 2) * p = 0 := by
                    field_simp [hp.ne']; ring
                  rw [hexp, Real.rpow_zero, mul_one]
        have h_out := hT_atom_compl m x₀ (a k) hz
        rw [hsplit]
        calc (∫⁻ x in dyadicCylinder m x₀, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure) +
                (∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure)
            ≤ ENNReal.ofReal (A ^ p) + ENNReal.ofReal B := add_le_add h_in h_out
          _ = ENNReal.ofReal (A ^ p + B) := (ENNReal.ofReal_add (by positivity) hB).symm
          _ ≤ ENNReal.ofReal K₀ := ENNReal.ofReal_le_ofReal (le_max_right _ _)
    have hlint_le : ∫⁻ x, ‖T F x‖ₑ ^ p ∂cantorMeasure ≤
        ENNReal.ofReal (C ^ p) * F.hardyENNorm p ^ p := by
      have hpt : ∀ x, ‖T F x‖ₑ ^ p ≤
          ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖T (regular (a k)) x‖ₑ ^ p := fun x ↦ by
        have hsub := hT_sub a μ_seq F ha hμ hsum x
        simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
        exact hsub
      calc ∫⁻ x, ‖T F x‖ₑ ^ p ∂cantorMeasure
          ≤ ∫⁻ x, (∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ‖T (regular (a k)) x‖ₑ ^ p)
              ∂cantorMeasure := lintegral_mono hpt
        _ = ∑' k, ∫⁻ x, ENNReal.ofReal (|μ_seq k| ^ p) * ‖T (regular (a k)) x‖ₑ ^ p
              ∂cantorMeasure :=
              lintegral_tsum fun k ↦ ((hT_meas _).eNorm.pow_const p |>.const_mul _).aemeasurable
        _ = ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) *
              ∫⁻ x, ‖T (regular (a k)) x‖ₑ ^ p ∂cantorMeasure := by
              refine tsum_congr fun k ↦ lintegral_const_mul _ ((hT_meas _).eNorm.pow_const p)
        _ ≤ ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ENNReal.ofReal K₀ :=
              tsum_le_tsum fun k ↦ mul_le_mul_of_nonneg_left (h_atom k) zero_le
        _ = ENNReal.ofReal K₀ * ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) := by
              rw [ENNReal.tsum_mul_right, mul_comm]
        _ = ENNReal.ofReal K₀ * ENNReal.ofReal (∑' k, |μ_seq k| ^ p) := by
              rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hμ]
        _ ≤ ENNReal.ofReal K₀ * ENNReal.ofReal (C_p * F.hardyNorm p ^ p) :=
              mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hbound) zero_le
        _ = ENNReal.ofReal (C ^ p) * F.hardyENNorm p ^ p := by
              have hF_nn : 0 ≤ F.hardyNorm p := by rw [hardyNorm_def]; positivity
              rw [← ENNReal.ofReal_mul hK₀_pos.le,
                show K₀ * (C_p * F.hardyNorm p ^ p) = (K₀ * C_p) * F.hardyNorm p ^ p by ring,
                ENNReal.ofReal_mul (mul_nonneg hK₀_pos.le hC_p_pos.le),
                ← ENNReal.ofReal_rpow_of_nonneg hF_nn hp.le, ofReal_hardyNorm hF]
              congr 2; dsimp only [C]
              rw [← Real.rpow_mul (mul_nonneg hK₀_pos.le hC_p_pos.le),
                one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
      ENNReal.ofReal_ne_top (hT_meas F).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
    have h1 := ENNReal.rpow_le_rpow hlint_le (one_div_nonneg.mpr hp.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hp.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hp.le),
      ← Real.rpow_mul hC_pos.le, mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  · have htop : F.hardyENNorm p = ⊤ := by
      rw [memHardy_iff, not_lt, top_le_iff] at hF
      exact hF
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top

/-- Single-operator specialization of
`MeasureTheory.DyadicMartingale.exists_uniform_eLpNorm_le_hardyENNorm_of_atomic_subadditive`: if
$T : \mathrm{DyadicMartingale} \to (G \to \mathbb{R})$ produces Borel measurable functions, is
countably $p$-subadditive along atomic series
$|T(F)(x)|^p \le \sum_{k=0}^\infty |\mu_k|^p |T(\mathrm{regular}(a_k))(x)|^p$, satisfies
$\|T(\mathrm{regular}(1))\|_{L^p(G)} \le A$, and on every zero-mean dyadic $p$-atom $a$ supported
in $I = I_m(x_0)$ satisfies $\int_I |T(\mathrm{regular}(a))|^2 \, d\mu \le A^2 \mu(I)^{1 - 2/p}$
and $\int_{I^c} |T(\mathrm{regular}(a))|^p \, d\mu \le B$, then there exists $C > 0$ such that
$\|T(F)\|_{L^p(G)} \le C \|F\|_{H_p(G)}$ for all $F \in H_p(G)$. -/
theorem exists_eLpNorm_le_hardyENNorm_of_atomic_subadditive
    {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (T : DyadicMartingale → CantorGroup → ℝ)
    (hT_meas : ∀ F, Measurable (T F))
    (hT_sub : ∀ (a : ℕ → CantorGroup → ℝ) (μ_seq : ℕ → ℝ) (F : DyadicMartingale),
      (∀ k, IsSimpleDyadicAtom p (a k)) → Summable (fun k ↦ |μ_seq k| ^ p) →
      (∀ n x, HasSum (fun k ↦ μ_seq k * walshPartialSum (2 ^ n) (a k) x) (F n x)) →
      ∀ x, ENNReal.ofReal (|T F x| ^ p) ≤
        ∑' k, ENNReal.ofReal (|μ_seq k| ^ p) * ENNReal.ofReal (|T (regular (a k)) x| ^ p))
    {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hT_const : eLpNorm (T (regular (fun _ ↦ 1))) (ENNReal.ofReal p) cantorMeasure ≤
      ENNReal.ofReal A)
    (hT_atom_L2 : ∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
      IsZeroMeanDyadicAtom p m x₀ a →
      ∫⁻ x in dyadicCylinder m x₀, ‖T (regular a) x‖ₑ ^ 2 ∂cantorMeasure ≤
        ENNReal.ofReal (A ^ 2 * cantorMeasure.real (dyadicCylinder m x₀) ^ (1 - 2 / p)))
    (hT_atom_compl : ∀ (m : ℕ) (x₀ : CantorGroup) (a : CantorGroup → ℝ),
      IsZeroMeanDyadicAtom p m x₀ a →
      ∫⁻ x in (dyadicCylinder m x₀)ᶜ, ‖T (regular a) x‖ₑ ^ p ∂cantorMeasure ≤ ENNReal.ofReal B) :
    ∃ C > 0, ∀ F : DyadicMartingale, F.MemHardy p →
      eLpNorm (T F) (ENNReal.ofReal p) cantorMeasure ≤ ENNReal.ofReal C * F.hardyENNorm p := by
  obtain ⟨C, hC_pos, hC⟩ :=
    exists_uniform_eLpNorm_le_hardyENNorm_of_atomic_subadditive hp hp1 hA hB
  exact ⟨C, hC_pos, fun F _ ↦ hC T hT_meas hT_sub hT_const hT_atom_L2 hT_atom_compl F⟩

end DyadicMartingale

end MeasureTheory
