module

public import PaperLib.Analysis.Vilenkin.Filtration
public import PaperLib.Analysis.Vilenkin.Fourier

/-!
# Vilenkin Martingale Fourier Series, Fejér Means, and Atomic Commutation

Harmonic analysis of Vilenkin martingales on the compact Vilenkin group
$G_m = \prod_{k \in \mathbb{N}} \mathbb{Z}_{m_k}$ equipped with normalized Haar probability measure
`vilenkinMeasure m` and the Vilenkin filtration `vilenkinFiltration m`: identification of modulus
partial sums $S_{M_n} f$ with interval averages, stabilization of Fourier coefficients along
Vilenkin martingales, martingale partial sums $S_n f$, Fejér means $\sigma_n f$, and maximal Fejér
operator $\sigma^* f$, exact recovery $S_{M_k} f = f^{(k)}$, $L^1$ agreement, low-frequency
vanishing and translation equivariance for Vilenkin $p$-atoms, and termwise commutation on simple
$p$-atomic series.

## Main declarations

* `VilenkinHarmonic.vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg`,
  `VilenkinHarmonic.martingale_vilenkinPartialSum_vilenkinModulus`: bridge identifying $S_{M_n} f$
  with `vilenkinIntervalAvg m n f` and its martingale property.
* `VilenkinHarmonic.measurable_vilenkinMeasurableSpace_vilenkinChar_of_lt`,
  `VilenkinHarmonic.vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt`,
  `VilenkinHarmonic.vilenkinMartingale_vilenkinFourierCoeff_eq_of_lt`: $\mathcal{F}_k$-measurability
  of $\psi_i$ for $i < M_k$ and stabilization of martingale Fourier coefficients.
* `VilenkinHarmonic.vilenkinMartingaleFourierCoeff`,
  `VilenkinHarmonic.vilenkinMartingalePartialSum`,
  `VilenkinHarmonic.vilenkinMartingaleFejerMean`, `VilenkinHarmonic.vilenkinMartingaleFejerMax`:
  martingale Fourier coefficients $\widehat{f}(i)$, partial sums $S_n f$, Fejér means $\sigma_n f$,
  and maximal Fejér operator $\sigma^* f$, together with stabilization, exact recovery
  $S_{M_k} f = f^{(k)}$, linearity, $L^1$ agreement, and constant-martingale evaluations.
* `VilenkinHarmonic.vilenkinFourierCoeff_eq_zero_of_lt_of_support_vilenkinInterval`,
  `VilenkinHarmonic.vilenkinPartialSum_eq_zero_of_le_of_support_vilenkinInterval`,
  `VilenkinHarmonic.vilenkinFejerMean_eq_zero_of_le_of_support_vilenkinInterval`,
  `VilenkinHarmonic.vilenkinPartialSum_comp_add_right`,
  `VilenkinHarmonic.vilenkinFejerMean_comp_add_right`,
  `VilenkinHarmonic.isMeanZeroVilenkinAtom_comp_add_of_support`: low-frequency vanishing and
  translation equivariance of Fourier operators and mean-zero $p$-atoms.
* `VilenkinHarmonic.summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.vilenkinMartingalePartialSum_eq_tsum_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.summable_mul_vilenkinFejerMean_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.vilenkinMartingaleFejerMean_eq_tsum_of_isSimpleVilenkinAtom`,
  `VilenkinHarmonic.vilenkinMartingaleFejerMax_le_tsum_of_isSimpleVilenkinAtom`: termwise
  commutation and $\sigma$-sublinearity on simple $p$-atomic series ($0 < p \le 1$).
-/

@[expose] public section

namespace VilenkinHarmonic

open MeasureTheory Measure Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology Function

/-! ### 1. Dirichlet-Modulus / Interval-Average Bridge -/

/-- At generalized modulus `M_n = vilenkinModulus m n`, the Vilenkin–Fourier partial sum of an
integrable function coincides pointwise with its level-`n` Vilenkin interval average. -/
theorem vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (n : ℕ) {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m))
    (x : VilenkinGroup m) :
    vilenkinPartialSum m (vilenkinModulus m n) f x = vilenkinIntervalAvg m n f x := by
  rw [vilenkinPartialSum_vilenkinModulus n hf x, ← vilenkinIntervalAvg_def]

/-- For integrable `f`, `fun n ↦ vilenkinPartialSum m (vilenkinModulus m n) f` is a martingale. -/
theorem martingale_vilenkinPartialSum_vilenkinModulus {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    {f : VilenkinGroup m → ℂ} (hf : Integrable f (vilenkinMeasure m)) :
    Martingale (fun n ↦ vilenkinPartialSum m (vilenkinModulus m n) f)
      (vilenkinFiltration m) (vilenkinMeasure m) := by
  rw [show (fun n ↦ vilenkinPartialSum m (vilenkinModulus m n) f) =
    fun n ↦ vilenkinIntervalAvg m n f from
    funext fun n ↦ funext (vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg n hf)]
  exact martingale_vilenkinIntervalAvg m hf

/-! ### 2. Character Filtration Measurability and Martingale Coefficient Stabilization -/

private lemma integrable_mul_star_vilenkinChar {m : ℕ → ℕ} {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (i : ℕ) :
    Integrable (fun x ↦ g x * star (vilenkinChar m i x)) (vilenkinMeasure m) :=
  hg.mono (hg.aestronglyMeasurable.mul
      (continuous_star.measurable.comp (measurable_vilenkinChar m i)).aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ by rw [norm_mul, norm_star, norm_vilenkinChar, mul_one])

/-- For `i < M_k`, `vilenkinChar m i` is `vilenkinMeasurableSpace m k`-measurable. -/
theorem measurable_vilenkinMeasurableSpace_vilenkinChar_of_lt {m : ℕ → ℕ} {i k : ℕ}
    (hi : i < vilenkinModulus m k) : Measurable[vilenkinMeasurableSpace m k] (vilenkinChar m i) :=
  measurable_vilenkinMeasurableSpace_of_const_on_interval fun _ _ hy ↦
    vilenkinChar_eq_of_mem_vilenkinInterval hi hy

/-- For `i < M_k`, `vilenkinChar m i` is strongly measurable wrt `vilenkinFiltration m k`. -/
theorem stronglyMeasurable_vilenkinFiltration_vilenkinChar_of_lt {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {i k : ℕ} (hi : i < vilenkinModulus m k) :
    StronglyMeasurable[vilenkinFiltration m k] (vilenkinChar m i) :=
  stronglyMeasurable_vilenkinMeasurableSpace_of_const_on_interval m k fun _ _ hy ↦
    vilenkinChar_eq_of_mem_vilenkinInterval hi hy

/-- Level-`k` interval averaging preserves Vilenkin–Fourier coefficients at `i < M_k`. -/
theorem vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {i k : ℕ} (hi : i < vilenkinModulus m k) {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) :
    vilenkinFourierCoeff m (vilenkinIntervalAvg m k g) i = vilenkinFourierCoeff m g i := by
  have hmul : (fun x ↦ vilenkinIntervalAvg m k g x * star (vilenkinChar m i x)) =
      vilenkinIntervalAvg m k (fun t ↦ g t * star (vilenkinChar m i t)) := by
    ext x; rw [vilenkinIntervalAvg_def, vilenkinIntervalAvg_def, mul_assoc, ← integral_mul_const]
    exact congrArg _ (setIntegral_congr_fun (measurableSet_vilenkinInterval m k x) fun t ht ↦ by
      rw [vilenkinChar_eq_of_mem_vilenkinInterval hi ht])
  rw [vilenkinFourierCoeff_def, vilenkinFourierCoeff_def, hmul, ← setIntegral_univ,
    setIntegral_vilenkinIntervalAvg m k (integrable_mul_star_vilenkinChar hg i)
      (@MeasurableSet.univ _ (vilenkinMeasurableSpace m k)), setIntegral_univ]

/-- Stabilization `(f l)ˆ(i) = (f k)ˆ(i)` for `k ≤ l` and `i < M_k` along a Vilenkin martingale. -/
theorem vilenkinMartingale_vilenkinFourierCoeff_eq_of_lt {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {f : ℕ → VilenkinGroup m → ℂ} (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    {i k l : ℕ} (hi : i < vilenkinModulus m k) (hkl : k ≤ l) :
    vilenkinFourierCoeff m (f l) i = vilenkinFourierCoeff m (f k) i := by
  rw [funext (vilenkinMartingale_eq_vilenkinIntervalAvg_of_le hf hkl),
    vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt hi (hf.integrable l)]

/-! ### 3. Martingale Fourier Coefficients, Partial Sums, Fejér Means, and Maximal Fejér Operator -/

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℂ} (hg : ∀ i ∈ s, Continuous (g i)) : Continuous (fun x ↦ ∑ i ∈ s, g i x) := by
  classical induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

/-- The `i`-th Vilenkin martingale Fourier coefficient `lim_{k → ∞} (f k)ˆ(i)`. -/
noncomputable def vilenkinMartingaleFourierCoeff (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (i : ℕ) : ℂ :=
  limUnder atTop (fun k ↦ vilenkinFourierCoeff m (f k) i)

theorem vilenkinMartingaleFourierCoeff_def (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m f i =
      limUnder atTop (fun k ↦ vilenkinFourierCoeff m (f k) i) := rfl

@[simp, grind =] theorem vilenkinMartingaleFourierCoeff_zero (m : ℕ → ℕ) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m 0 i = 0 := by
  simpa [vilenkinMartingaleFourierCoeff_def] using
    (tendsto_const_nhds (x := (0 : ℂ)) (f := atTop)).limUnder_eq

/-- The `n`-th Vilenkin martingale Fourier partial sum `S_n f(x) = ∑ i < n, f̂(i) * ψ_i(x)`. -/
noncomputable def vilenkinMartingalePartialSum (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℂ :=
  ∑ i ∈ Finset.range n, vilenkinMartingaleFourierCoeff m f i * vilenkinChar m i x

theorem vilenkinMartingalePartialSum_def (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n f x =
      ∑ i ∈ Finset.range n, vilenkinMartingaleFourierCoeff m f i * vilenkinChar m i x := rfl

@[simp, grind =] theorem vilenkinMartingalePartialSum_zero (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m 0 f x = 0 := by simp [vilenkinMartingalePartialSum_def]

@[simp, grind =] theorem vilenkinMartingalePartialSum_zero_fun (m : ℕ → ℕ) (n : ℕ)
    (x : VilenkinGroup m) : vilenkinMartingalePartialSum m n 0 x = 0 := by
  simp [vilenkinMartingalePartialSum_def]

/-- Recurrence `S_{n + 1} f(x) = S_n f(x) + f̂(n) * ψ_n(x)` for martingale partial sums. -/
theorem vilenkinMartingalePartialSum_succ (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m (n + 1) f x = vilenkinMartingalePartialSum m n f x +
      vilenkinMartingaleFourierCoeff m f n * vilenkinChar m n x := Finset.sum_range_succ _ n

/-- Continuity of `vilenkinMartingalePartialSum m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinMartingalePartialSum (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Continuous (vilenkinMartingalePartialSum m n f) :=
  continuous_sum_finset _ fun i _ ↦ continuous_const.mul (continuous_vilenkinChar m i)

/-- Measurability of `vilenkinMartingalePartialSum m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMartingalePartialSum (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinMartingalePartialSum m n f) :=
  Finset.measurable_sum _ fun i _ ↦ (measurable_vilenkinChar m i).const_mul _

/-- The `n`-th Vilenkin martingale Fejér mean
`σ_n f(x) = n⁻¹ * ∑ k ∈ range n, S_{k + 1} f(x) = n⁻¹ * ∑_{k = 1}^n S_k f(x)`. -/
noncomputable def vilenkinMartingaleFejerMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℂ :=
  (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, vilenkinMartingalePartialSum m (k + 1) f x

theorem vilenkinMartingaleFejerMean_def (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : vilenkinMartingaleFejerMean m n f x =
      (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, vilenkinMartingalePartialSum m (k + 1) f x := rfl

@[simp, grind =] theorem vilenkinMartingaleFejerMean_zero (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m 0 f x = 0 := by simp [vilenkinMartingaleFejerMean_def]

@[simp, grind =] theorem vilenkinMartingaleFejerMean_one (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m 1 f x = vilenkinMartingaleFourierCoeff m f 0 := by
  simp [vilenkinMartingaleFejerMean_def, vilenkinMartingalePartialSum_def]

@[simp, grind =] theorem vilenkinMartingaleFejerMean_zero_fun (m : ℕ → ℕ) (n : ℕ)
    (x : VilenkinGroup m) : vilenkinMartingaleFejerMean m n 0 x = 0 := by
  simp [vilenkinMartingaleFejerMean_def]

/-- Continuity of `vilenkinMartingaleFejerMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem continuous_vilenkinMartingaleFejerMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Continuous (vilenkinMartingaleFejerMean m n f) :=
  continuous_const.mul
    (continuous_sum_finset _ fun k _ ↦ continuous_vilenkinMartingalePartialSum m (k + 1) f)

/-- Measurability of `vilenkinMartingaleFejerMean m n f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMartingaleFejerMean (m : ℕ → ℕ) (n : ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinMartingaleFejerMean m n f) :=
  (Finset.measurable_sum _ fun k _ ↦
    measurable_vilenkinMartingalePartialSum m (k + 1) f).const_mul _

/-- The maximal Vilenkin martingale Fejér operator `σ^* f(x) = ⨆ n : ℕ, ‖σ_n f(x)‖ₑ`. -/
noncomputable def vilenkinMartingaleFejerMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) : ℝ≥0∞ :=
  ⨆ n : ℕ, ‖vilenkinMartingaleFejerMean m n f x‖ₑ

theorem vilenkinMartingaleFejerMax_def (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) :
    vilenkinMartingaleFejerMax m f = fun x ↦ ⨆ n : ℕ, ‖vilenkinMartingaleFejerMean m n f x‖ₑ := rfl

@[simp, grind =] theorem vilenkinMartingaleFejerMax_apply (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m f x = ⨆ n : ℕ, ‖vilenkinMartingaleFejerMean m n f x‖ₑ := rfl

@[simp] theorem vilenkinMartingaleFejerMax_zero (m : ℕ → ℕ) :
    vilenkinMartingaleFejerMax m 0 = 0 := by ext x; simp

/-- Each Fejér mean norm `‖σ_n f(x)‖ₑ` is bounded by `vilenkinMartingaleFejerMax m f x`. -/
theorem le_vilenkinMartingaleFejerMax (m : ℕ → ℕ) (f : ℕ → VilenkinGroup m → ℂ) (n : ℕ)
    (x : VilenkinGroup m) :
    ‖vilenkinMartingaleFejerMean m n f x‖ₑ ≤ vilenkinMartingaleFejerMax m f x :=
  le_iSup (fun k ↦ ‖vilenkinMartingaleFejerMean m k f x‖ₑ) n

/-- Measurability of `vilenkinMartingaleFejerMax m f` on `VilenkinGroup m`. -/
@[fun_prop] theorem measurable_vilenkinMartingaleFejerMax (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) : Measurable (vilenkinMartingaleFejerMax m f) :=
  .iSup fun n ↦ (measurable_vilenkinMartingaleFejerMean m n f).eNorm

/-- Since `σ_0 f = 0`, the supremum in `vilenkinMartingaleFejerMax` agrees with `⨆ n ≥ 1`. -/
theorem vilenkinMartingaleFejerMax_eq_iSup_Ici_one (m : ℕ → ℕ)
    (f : ℕ → VilenkinGroup m → ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m f x = ⨆ n ≥ 1, ‖vilenkinMartingaleFejerMean m n f x‖ₑ := by
  refine le_antisymm (iSup_le fun n ↦ ?_) (iSup₂_le fun n _ ↦ le_vilenkinMartingaleFejerMax m f n x)
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · exact le_iSup₂ (f := fun k _ ↦ ‖vilenkinMartingaleFejerMean m k f x‖ₑ) n (Nat.pos_of_ne_zero hn)

/-! ### 4. Stabilization, Exact Recovery, Linearity, and $L^1$ Agreement -/

section MartingaleStabilization

variable {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j)
include hm

/-- Evaluation of `vilenkinMartingaleFourierCoeff m f i` at level `k` when `i < M_k`. -/
theorem vilenkinMartingaleFourierCoeff_eq_of_lt {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) {i k : ℕ}
    (hi : i < vilenkinModulus m k) :
    vilenkinMartingaleFourierCoeff m f i = vilenkinFourierCoeff m (f k) i := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [vilenkinMartingaleFourierCoeff_def, (tendsto_atTop_of_eventually_const fun l hkl ↦
    vilenkinMartingale_vilenkinFourierCoeff_eq_of_lt hf hi hkl).limUnder_eq]

/-- Convergence `(f k)ˆ(i) → vilenkinMartingaleFourierCoeff m f i` along a Vilenkin martingale. -/
theorem tendsto_vilenkinFourierCoeff_martingale {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (i : ℕ) :
    Tendsto (fun k ↦ vilenkinFourierCoeff m (f k) i) atTop
      (𝓝 (vilenkinMartingaleFourierCoeff m f i)) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm hf hi]
  exact tendsto_atTop_of_eventually_const fun l hil ↦
    vilenkinMartingale_vilenkinFourierCoeff_eq_of_lt hf hi hil

/-- For `n ≤ M_k`, the martingale partial sum `S_n f` equals `S_n (f k)`. -/
theorem vilenkinMartingalePartialSum_eq_of_le {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) {n k : ℕ}
    (hn : n ≤ vilenkinModulus m k) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n f x = vilenkinPartialSum m n (f k) x :=
  Finset.sum_congr rfl fun _ hi ↦ by
    rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm hf ((Finset.mem_range.mp hi).trans_le hn)]

/-- For `n ≤ M_k`, the martingale Fejér mean `σ_n f` equals `σ_n (f k)`. -/
theorem vilenkinMartingaleFejerMean_eq_of_le {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) {n k : ℕ}
    (hn : n ≤ vilenkinModulus m k) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n f x = vilenkinFejerMean m n (f k) x :=
  congrArg _ (Finset.sum_congr rfl fun _ hj ↦
    vilenkinMartingalePartialSum_eq_of_le hm hf
      ((Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hn) x)

/-- Exact martingale recovery at generalized moduli: `S_{M_k} f = f k` everywhere on `G_m`. -/
theorem vilenkinMartingalePartialSum_vilenkinModulus {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (k : ℕ)
    (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m (vilenkinModulus m k) f x = f k x := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [vilenkinMartingalePartialSum_eq_of_le hm hf le_rfl x,
    vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg k (hf.integrable k) x,
    ← vilenkinMartingale_eq_vilenkinIntervalAvg_of_le hf le_rfl x]

/-- Additivity of `vilenkinMartingaleFourierCoeff` on Vilenkin martingales. -/
theorem vilenkinMartingaleFourierCoeff_add {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (f + g) i =
      vilenkinMartingaleFourierCoeff m f i + vilenkinMartingaleFourierCoeff m g i := by
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm (hf.add hg) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt hm hf hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt hm hg hi]
  exact vilenkinFourierCoeff_add (hf.integrable i) (hg.integrable i) i

/-- Scalar linearity of `vilenkinMartingaleFourierCoeff` on Vilenkin martingales. -/
theorem vilenkinMartingaleFourierCoeff_smul (c : ℂ) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (c • f) i = c * vilenkinMartingaleFourierCoeff m f i := by
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm (vilenkinMartingale_const_smul_complex c hf) hi,
    vilenkinMartingaleFourierCoeff_eq_of_lt hm hf hi]
  exact vilenkinFourierCoeff_smul m c (f i) i

/-- Subtractive linearity of `vilenkinMartingaleFourierCoeff` on Vilenkin martingales. -/
theorem vilenkinMartingaleFourierCoeff_sub {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (f - g) i =
      vilenkinMartingaleFourierCoeff m f i - vilenkinMartingaleFourierCoeff m g i := by
  rw [sub_eq_add_neg, show -g = (-1 : ℂ) • g by ext; simp,
    vilenkinMartingaleFourierCoeff_add hm hf (vilenkinMartingale_const_smul_complex (-1) hg),
    vilenkinMartingaleFourierCoeff_smul hm (-1) hg]; ring

/-- Additivity of `vilenkinMartingalePartialSum` on Vilenkin martingales. -/
theorem vilenkinMartingalePartialSum_add (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (f + g) x =
      vilenkinMartingalePartialSum m n f x + vilenkinMartingalePartialSum m n g x := by
  simp only [vilenkinMartingalePartialSum_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [vilenkinMartingaleFourierCoeff_add hm hf hg i, add_mul]

/-- Subtractive linearity of `vilenkinMartingalePartialSum` on Vilenkin martingales. -/
theorem vilenkinMartingalePartialSum_sub (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (f - g) x =
      vilenkinMartingalePartialSum m n f x - vilenkinMartingalePartialSum m n g x := by
  simp only [vilenkinMartingalePartialSum_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [vilenkinMartingaleFourierCoeff_sub hm hf hg i, sub_mul]

/-- Scalar linearity of `vilenkinMartingalePartialSum` on Vilenkin martingales. -/
theorem vilenkinMartingalePartialSum_smul (n : ℕ) (c : ℂ) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (c • f) x = c * vilenkinMartingalePartialSum m n f x := by
  simp only [vilenkinMartingalePartialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [vilenkinMartingaleFourierCoeff_smul hm c hf i, mul_assoc]

/-- Additivity of `vilenkinMartingaleFejerMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleFejerMean_add (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (f + g) x =
      vilenkinMartingaleFejerMean m n f x + vilenkinMartingaleFejerMean m n g x := by
  simp only [vilenkinMartingaleFejerMean_def, ← mul_add, ← Finset.sum_add_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
    vilenkinMartingalePartialSum_add hm (k + 1) hf hg x)

/-- Subtractive linearity of `vilenkinMartingaleFejerMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleFejerMean_sub (n : ℕ) {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (f - g) x =
      vilenkinMartingaleFejerMean m n f x - vilenkinMartingaleFejerMean m n g x := by
  simp only [vilenkinMartingaleFejerMean_def, ← mul_sub, ← Finset.sum_sub_distrib]
  exact congrArg _ (Finset.sum_congr rfl fun k _ ↦
    vilenkinMartingalePartialSum_sub hm (k + 1) hf hg x)

/-- Scalar linearity of `vilenkinMartingaleFejerMean` on Vilenkin martingales. -/
theorem vilenkinMartingaleFejerMean_smul (n : ℕ) (c : ℂ) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (c • f) x = c * vilenkinMartingaleFejerMean m n f x := by
  simp only [vilenkinMartingaleFejerMean_def, vilenkinMartingalePartialSum_smul hm _ c hf,
    ← Finset.mul_sum]; ring

/-- Pointwise subadditivity of `vilenkinMartingaleFejerMax` on Vilenkin martingales. -/
theorem vilenkinMartingaleFejerMax_add_le {f g : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hg : Martingale g (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m (f + g) x ≤
      vilenkinMartingaleFejerMax m f x + vilenkinMartingaleFejerMax m g x :=
  iSup_le fun n ↦ by
    rw [vilenkinMartingaleFejerMean_add hm n hf hg x]
    exact (eNorm_add_le _ _).trans
      (add_le_add (le_vilenkinMartingaleFejerMax m f n x) (le_vilenkinMartingaleFejerMax m g n x))

/-- Complex scalar homogeneity of `vilenkinMartingaleFejerMax` on Vilenkin martingales. -/
theorem vilenkinMartingaleFejerMax_smul (c : ℂ) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m (c • f) x = ‖c‖ₑ * vilenkinMartingaleFejerMax m f x := by
  simp only [vilenkinMartingaleFejerMax_apply, vilenkinMartingaleFejerMean_smul hm _ c hf,
    eNorm_mul, ENNReal.mul_iSup]

@[simp] theorem vilenkinMartingaleFourierCoeff_vilenkinIntervalAvg {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (fun k ↦ vilenkinIntervalAvg m k g) i =
      vilenkinFourierCoeff m g i := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm (martingale_vilenkinIntervalAvg m hg) hi,
    vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt hi hg]

@[simp] theorem vilenkinMartingalePartialSum_vilenkinIntervalAvg (n : ℕ) {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (fun k ↦ vilenkinIntervalAvg m k g) x =
      vilenkinPartialSum m n g x := by
  simp [vilenkinMartingalePartialSum_def, vilenkinPartialSum_def, hm, hg]

@[simp] theorem vilenkinMartingaleFejerMean_vilenkinIntervalAvg (n : ℕ) {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (fun k ↦ vilenkinIntervalAvg m k g) x =
      vilenkinFejerMean m n g x := by
  simp [vilenkinMartingaleFejerMean_def, vilenkinFejerMean_def, hm, hg]

/-- Agreement of `vilenkinMartingaleFejerMax` on `fun k ↦ vilenkinIntervalAvg m k g` with
`σ^* g`. -/
theorem vilenkinMartingaleFejerMax_vilenkinIntervalAvg {g : VilenkinGroup m → ℂ}
    (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k g) x =
      ⨆ n : ℕ, ‖vilenkinFejerMean m n g x‖ₑ := by simp [hm, hg]

@[simp] theorem vilenkinMartingaleFourierCoeff_vilenkinPartialSum_vilenkinModulus
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) i =
      vilenkinFourierCoeff m g i := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  rw [show (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) =
      fun k ↦ vilenkinIntervalAvg m k g from
      funext fun k ↦ funext (vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg k hg),
    vilenkinMartingaleFourierCoeff_vilenkinIntervalAvg hm hg i]

@[simp] theorem vilenkinMartingalePartialSum_vilenkinPartialSum_vilenkinModulus (n : ℕ)
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) x =
      vilenkinPartialSum m n g x := by
  simp [vilenkinMartingalePartialSum_def, vilenkinPartialSum_def, hm, hg]

@[simp] theorem vilenkinMartingaleFejerMean_vilenkinPartialSum_vilenkinModulus (n : ℕ)
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) x =
      vilenkinFejerMean m n g x := by
  simp [vilenkinMartingaleFejerMean_def, vilenkinFejerMean_def, hm, hg]

/-- Agreement of `vilenkinMartingaleFejerMax` on `fun k ↦ S_{M_k} g` with `σ^* g`. -/
theorem vilenkinMartingaleFejerMax_vilenkinPartialSum_vilenkinModulus
    {g : VilenkinGroup m → ℂ} (hg : Integrable g (vilenkinMeasure m)) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m (fun k ↦ vilenkinPartialSum m (vilenkinModulus m k) g) x =
      ⨆ n : ℕ, ‖vilenkinFejerMean m n g x‖ₑ := by simp [hm, hg]

/-- Fourier coefficients of the constant Vilenkin martingale `fun _ _ ↦ c`. -/
theorem vilenkinMartingaleFourierCoeff_const (c : ℂ) (i : ℕ) :
    vilenkinMartingaleFourierCoeff m (fun _ _ ↦ c) i = if i = 0 then c else 0 := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hchar : ∫ t, star (vilenkinChar m i t) ∂(vilenkinMeasure m) = if i = 0 then 1 else 0 := by
    simpa [eq_comm] using integral_vilenkinChar_mul_star hm 0 i
  rw [← funext fun k ↦ vilenkinIntervalAvg_const m k c,
    vilenkinMartingaleFourierCoeff_vilenkinIntervalAvg hm (integrable_const c) i,
    vilenkinFourierCoeff_def, integral_const_mul, hchar]
  split_ifs <;> simp

/-- Partial sums of the constant Vilenkin martingale `fun _ _ ↦ c` equal `c` for `1 ≤ n`. -/
theorem vilenkinMartingalePartialSum_const {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n (fun _ _ ↦ c) x = c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [vilenkinMartingalePartialSum_def, Finset.sum_range_succ',
    vilenkinMartingaleFourierCoeff_const hm c 0]
  have h0 : ∑ k ∈ Finset.range d,
      vilenkinMartingaleFourierCoeff m (fun _ _ ↦ c) (k + 1) * vilenkinChar m (k + 1) x = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [vilenkinMartingaleFourierCoeff_const hm c (k + 1), ite_eq_right (Nat.succ_ne_zero k),
        zero_mul]
  rw [h0, zero_add, ite_eq_left rfl, vilenkinChar_zero, mul_one]

/-- Fejér means of the constant Vilenkin martingale `fun _ _ ↦ c` equal `c` for `1 ≤ n`. -/
theorem vilenkinMartingaleFejerMean_const {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n (fun _ _ ↦ c) x = c := by
  rw [vilenkinMartingaleFejerMean_def]
  have hsum : ∑ k ∈ Finset.range n,
      vilenkinMartingalePartialSum m (k + 1) (fun _ _ ↦ c) x = (n : ℂ) * c := by
    simp_rw [vilenkinMartingalePartialSum_const hm (Nat.le_add_left 1 _) c x]; simp
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hsum, inv_mul_cancel_left₀ hn0]

/-- Maximal Fejér bound `σ^*(c)(x) ≤ ‖c‖ₑ` for any constant Vilenkin martingale. -/
theorem vilenkinMartingaleFejerMax_const_le (c : ℂ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMax m (fun _ _ ↦ c) x ≤ ‖c‖ₑ :=
  iSup_le fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [vilenkinMartingaleFejerMean_const hm (Nat.pos_of_ne_zero hn0) c x]

end MartingaleStabilization

/-! ### 5. Atom Low-Frequency Vanishing, Translation Equivariance, and Atomic Commutation -/

/-- Vanishing of `aˆ(i)` for `i < M_N` when `a` is supported in `I_N(z)` with mean zero. -/
theorem vilenkinFourierCoeff_eq_zero_of_lt_of_support_vilenkinInterval {m : ℕ → ℕ} {i N : ℕ}
    (hi : i < vilenkinModulus m N) {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0) :
    vilenkinFourierCoeff m a i = 0 := by
  rw [vilenkinFourierCoeff_def,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hsupp x hx, zero_mul],
    setIntegral_congr_fun (measurableSet_vilenkinInterval m N z) fun x hx ↦ by
      rw [vilenkinChar_eq_of_mem_vilenkinInterval hi hx],
    integral_mul_const, hmean, zero_mul]

/-- Vanishing of `S_k a` for `k ≤ M_N` when `a` is supported in `I_N(z)` with mean zero. -/
theorem vilenkinPartialSum_eq_zero_of_le_of_support_vilenkinInterval {m : ℕ → ℕ} {k N : ℕ}
    (hk : k ≤ vilenkinModulus m N) {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0)
    (x : VilenkinGroup m) : vilenkinPartialSum m k a x = 0 :=
  Finset.sum_eq_zero fun _ hi ↦ by
    rw [vilenkinFourierCoeff_eq_zero_of_lt_of_support_vilenkinInterval
      ((Finset.mem_range.mp hi).trans_le hk) hsupp hmean, zero_mul]

/-- Vanishing of `σ_n a` for `n ≤ M_N` when `a` is supported in `I_N(z)` with mean zero. -/
theorem vilenkinFejerMean_eq_zero_of_le_of_support_vilenkinInterval {m : ℕ → ℕ} {n N : ℕ}
    (hn : n ≤ vilenkinModulus m N) {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ}
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0)
    (x : VilenkinGroup m) : vilenkinFejerMean m n a x = 0 := by
  rw [vilenkinFejerMean_def, Finset.sum_eq_zero fun k hk ↦
    vilenkinPartialSum_eq_zero_of_le_of_support_vilenkinInterval
      ((Nat.succ_le_of_lt (Finset.mem_range.mp hk)).trans hn) hsupp hmean x, mul_zero]

private lemma measurableAdd_vilenkinGroup (m : ℕ → ℕ) : MeasurableAdd (VilenkinGroup m) where
  measurable_const_add z := Measurable.of_eval fun j ↦
    (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ z j + u)).comp (measurable_pi_apply j)
  measurable_add_const z := Measurable.of_eval fun j ↦
    (Measurable.of_discrete (f := fun u : ZMod (m j) ↦ u + z j)).comp (measurable_pi_apply j)

private lemma measurePreserving_add_right_vilenkinMeasure {m : ℕ → ℕ} [∀ k, NeZero (m k)]
    (z : VilenkinGroup m) :
    MeasurePreserving (fun t ↦ t + z) (vilenkinMeasure m) (vilenkinMeasure m) := by
  rw [show (fun t : VilenkinGroup m ↦ t + z) = fun t ↦ z + t from funext fun t ↦ add_comm t z]
  exact measurePreserving_add_left_vilenkinMeasure m z

/-- Translation modulation `(f(· + z))ˆ(k) = fˆ(k) * ψ_k(z)`. -/
theorem vilenkinFourierCoeff_comp_add_right {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    (f : VilenkinGroup m → ℂ) (z : VilenkinGroup m) (k : ℕ) :
    vilenkinFourierCoeff m (fun t ↦ f (t + z)) k =
      vilenkinFourierCoeff m f k * vilenkinChar m k z := by
  have := measurableAdd_vilenkinGroup m
  rw [vilenkinFourierCoeff_def, vilenkinFourierCoeff_def, ← integral_mul_const,
    ← (measurePreserving_add_right_vilenkinMeasure z).integral_comp (measurableEmbedding_addRight z)
      (fun u ↦ f u * star (vilenkinChar m k u) * vilenkinChar m k z)]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_); dsimp only
  have h1 : star (vilenkinChar m k z) * vilenkinChar m k z = 1 := by
    rw [Complex.star_def, RCLike.conj_mul, norm_vilenkinChar]; norm_num
  rw [vilenkinChar_add, star_mul, mul_assoc,
    mul_right_comm (star (vilenkinChar m k z)) (star (vilenkinChar m k t)), h1, one_mul]

/-- Right-translation equivariance `S_n (f(· + z))(x) = S_n f(x + z)`. -/
theorem vilenkinPartialSum_comp_add_right {m : ℕ → ℕ} [∀ j, NeZero (m j)] (n : ℕ)
    (f : VilenkinGroup m → ℂ) (z x : VilenkinGroup m) :
    vilenkinPartialSum m n (fun t ↦ f (t + z)) x = vilenkinPartialSum m n f (x + z) :=
  Finset.sum_congr rfl fun k _ ↦ by
    rw [vilenkinFourierCoeff_comp_add_right f z k, mul_assoc, ← vilenkinChar_add, add_comm z x]

/-- Right-translation equivariance `σ_n (f(· + z))(x) = σ_n f(x + z)`. -/
theorem vilenkinFejerMean_comp_add_right {m : ℕ → ℕ} [∀ j, NeZero (m j)] (n : ℕ)
    (f : VilenkinGroup m → ℂ) (z x : VilenkinGroup m) :
    vilenkinFejerMean m n (fun t ↦ f (t + z)) x = vilenkinFejerMean m n f (x + z) := by
  simp only [vilenkinFejerMean_def, vilenkinPartialSum_comp_add_right _ f z x]

/-- Right translation preserves mean-zero atom support, integral, and $L^\infty$ bounds. -/
theorem isMeanZeroVilenkinAtom_comp_add_right_of_support {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {p : ℝ} {N : ℕ} {z w : VilenkinGroup m} {a : VilenkinGroup m → ℂ} (hma : Measurable a)
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) :
    Measurable (fun t ↦ a (t + w)) ∧ (∀ x ∉ vilenkinInterval m N (z - w), a (x + w) = 0) ∧
      ∫ x in vilenkinInterval m N (z - w), a (x + w) ∂(vilenkinMeasure m) = 0 ∧
      ∀ x, ‖a (x + w)‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p) := by
  have := measurableAdd_vilenkinGroup m
  have hpre : (fun t : VilenkinGroup m ↦ t + w) ⁻¹' vilenkinInterval m N z =
      vilenkinInterval m N (z - w) := by
    rw [show (fun t : VilenkinGroup m ↦ t + w) = fun t ↦ w + t from funext fun t ↦ add_comm t w,
      preimage_add_left_vilenkinInterval]
  refine ⟨hma.comp (measurable_add_const w), fun x hx ↦ hsupp (x + w) fun hxw ↦
    hx (hpre ▸ show x ∈ (fun t : VilenkinGroup m ↦ t + w) ⁻¹' vilenkinInterval m N z from hxw), ?_,
    fun x ↦ hbdd (x + w)⟩
  have hint := (measurePreserving_add_right_vilenkinMeasure w).setIntegral_preimage_emb
    (measurableEmbedding_addRight w) a (vilenkinInterval m N z)
  rwa [hpre, hmean] at hint

/-- Translating a mean-zero atom supported on `I_N(z)` by `+ z` centers its support at `I_N`. -/
theorem isMeanZeroVilenkinAtom_comp_add_of_support {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {p : ℝ} {N : ℕ} {z : VilenkinGroup m} {a : VilenkinGroup m → ℂ} (hma : Measurable a)
    (hsupp : ∀ x ∉ vilenkinInterval m N z, a x = 0)
    (hmean : ∫ x in vilenkinInterval m N z, a x ∂(vilenkinMeasure m) = 0)
    (hbdd : ∀ x, ‖a x‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p)) :
    Measurable (fun t ↦ a (t + z)) ∧ (∀ x ∉ vilenkinZeroInterval m N, a (x + z) = 0) ∧
      ∫ x in vilenkinZeroInterval m N, a (x + z) ∂(vilenkinMeasure m) = 0 ∧
      ∀ x, ‖a (x + z)‖ ≤ (vilenkinModulus m N : ℝ) ^ (1 / p) := by
  simpa [sub_self, ← vilenkinZeroInterval_def] using
    isMeanZeroVilenkinAtom_comp_add_right_of_support (w := z) hma hsupp hmean hbdd

/-- Right translation preserves `IsMeanZeroVilenkinAtom m p`. -/
theorem IsMeanZeroVilenkinAtom.comp_add_right {m : ℕ → ℕ} [∀ j, NeZero (m j)]
    {p : ℝ} {a : VilenkinGroup m → ℂ} (ha : IsMeanZeroVilenkinAtom m p a)
    (w : VilenkinGroup m) : IsMeanZeroVilenkinAtom m p (fun t ↦ a (t + w)) := by
  rw [isMeanZeroVilenkinAtom_iff] at ha ⊢; obtain ⟨hma, N, z, hsupp, hmean, hbdd⟩ := ha
  obtain ⟨hm', hs', hi', hb'⟩ :=
    isMeanZeroVilenkinAtom_comp_add_right_of_support (w := w) hma hsupp hmean hbdd
  exact ⟨hm', N, z - w, hs', hi', hb'⟩

section AtomicCommutation

variable {m : ℕ → ℕ} (hm : ∀ j, 2 ≤ m j) {p : ℝ} (hp₀ : 0 < p) (hp₁ : p ≤ 1)
include hm hp₀ hp₁

private lemma summable_norm_of_summable_rpow_le_one {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) : Summable (fun j : ℕ ↦ ‖μseq j‖) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hc : Summable (fun j : ℕ ↦ (‖μseq j‖ : ℂ) * vilenkinIntervalAvg m 0 (fun _ ↦ 1) 0) :=
    summable_mul_vilenkinIntervalAvg_of_isSimpleVilenkinAtom m hp₀ hp₁
      (by simpa [Real.rpow_nonneg] using hμ) (fun _ ↦ isSimpleVilenkinAtom_const_one m p) 0 0
  rw [vilenkinIntervalAvg_const] at hc; simpa using Complex.reCLM.summable hc

private lemma summable_mul_vilenkinFourierCoeff_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) (i : ℕ) :
    Summable (fun j : ℕ ↦ μseq j * vilenkinFourierCoeff m (a j) i) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hl1 := summable_norm_of_summable_rpow_le_one hm hp₀ hp₁ hμ
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  refine Summable.of_norm_bounded (hl1.mul_right ((vilenkinModulus m i : ℝ) ^ (1 / p))) fun j ↦ ?_
  rw [norm_mul, ← vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt hi (ha j).integrable,
    vilenkinFourierCoeff_def]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hbound : ∀ t : VilenkinGroup m,
      ‖vilenkinIntervalAvg m i (a j) t * star (vilenkinChar m i t)‖ ≤
        (vilenkinModulus m i : ℝ) ^ (1 / p) := fun t ↦ by
    rw [norm_mul, norm_star, norm_vilenkinChar, mul_one]
    exact norm_vilenkinIntervalAvg_le_of_isSimpleVilenkinAtom m hp₀ (ha j) i t
  exact (norm_integral_le_of_norm_le_const (Eventually.of_forall hbound)).trans_eq
    (by rw [probReal_univ, mul_one])

private lemma hasSum_vilenkinMartingaleFourierCoeff_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x) (i : ℕ) :
    HasSum (fun j ↦ μseq j * vilenkinFourierCoeff m (a j) i)
      (vilenkinMartingaleFourierCoeff m f i) := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  have hl1 := summable_norm_of_summable_rpow_le_one hm hp₀ hp₁ hμ
  have hi := Nat.lt_two_pow_self.trans_le (two_pow_le_vilenkinModulus hm i)
  let F : ℕ → VilenkinGroup m → ℂ := fun j x ↦
    μseq j * (vilenkinIntervalAvg m i (a j) x * star (vilenkinChar m i x))
  have hF_int : ∀ j, Integrable (F j) (vilenkinMeasure m) := fun j ↦
    (integrable_mul_star_vilenkinChar (integrable_vilenkinIntervalAvg m i (a j)) i).const_mul _
  have hF_sum : Summable fun j ↦ ∫ x, ‖F j x‖ ∂(vilenkinMeasure m) := by
    refine Summable.of_nonneg_of_le (fun j ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      (hl1.mul_right ((vilenkinModulus m i : ℝ) ^ (1 / p)))
    have hbound : ∀ x : VilenkinGroup m,
        ‖(‖F j x‖ : ℝ)‖ ≤ ‖μseq j‖ * (vilenkinModulus m i : ℝ) ^ (1 / p) := fun x ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul, norm_star, norm_vilenkinChar,
        mul_one]
      exact mul_le_mul_of_nonneg_left
        (norm_vilenkinIntervalAvg_le_of_isSimpleVilenkinAtom m hp₀ (ha j) i x) (norm_nonneg _)
    exact (Real.le_norm_self _).trans ((norm_integral_le_of_norm_le_const
      (Eventually.of_forall hbound)).trans_eq (by rw [probReal_univ, mul_one]))
  have htsum_eq : vilenkinMartingaleFourierCoeff m f i =
      ∑' j, μseq j * vilenkinFourierCoeff m (a j) i := by
    rw [vilenkinMartingaleFourierCoeff_eq_of_lt hm hf hi, vilenkinFourierCoeff_def,
      show (fun x ↦ f i x * star (vilenkinChar m i x)) = fun x ↦ ∑' j, F j x by
        ext x; rw [hrep i x, ← tsum_mul_right]; exact tsum_congr fun j ↦ mul_assoc _ _ _,
      ← integral_tsum_of_summable_integral_norm hF_int hF_sum]
    refine tsum_congr fun j ↦ ?_; dsimp only [F]
    rw [integral_const_mul, ← vilenkinFourierCoeff_def,
      vilenkinFourierCoeff_vilenkinIntervalAvg_eq_of_lt hi (ha j).integrable]
  rw [htsum_eq]
  exact (summable_mul_vilenkinFourierCoeff_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha i).hasSum

/-- Summability of `∑' j, μseq j * S_n (a j)(x)` for simple `p`-atoms (`0 < p ≤ 1`). -/
theorem summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) (n : ℕ) (x : VilenkinGroup m) :
    Summable (fun j : ℕ ↦ μseq j * vilenkinPartialSum m n (a j) x) := by
  rw [show (fun j ↦ μseq j * vilenkinPartialSum m n (a j) x) = fun j ↦ ∑ i ∈ Finset.range n,
      (μseq j * vilenkinFourierCoeff m (a j) i) * vilenkinChar m i x by
    ext j; rw [vilenkinPartialSum_def, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm]
  exact summable_sum fun i _ ↦
    (summable_mul_vilenkinFourierCoeff_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha i).mul_right _

/-- Termwise partial-sum commutation `S_n f(x) = ∑' j, μseq j * S_n (a j)(x)` (`0 < p ≤ 1`). -/
theorem vilenkinMartingalePartialSum_eq_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (n : ℕ) (x : VilenkinGroup m) :
    vilenkinMartingalePartialSum m n f x = ∑' j, μseq j * vilenkinPartialSum m n (a j) x := by
  refine ((hasSum_sum (s := Finset.range n) fun i _ ↦
    (hasSum_vilenkinMartingaleFourierCoeff_of_isSimpleVilenkinAtom
      hm hp₀ hp₁ hμ ha hf hrep i).mul_right (vilenkinChar m i x)).congr_fun fun j ↦ ?_).tsum_eq.symm
  rw [vilenkinPartialSum_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (mul_assoc _ _ _).symm

/-- Summability of `∑' j, μseq j * σ_n (a j)(x)` for simple `p`-atoms (`0 < p ≤ 1`). -/
theorem summable_mul_vilenkinFejerMean_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) (n : ℕ) (x : VilenkinGroup m) :
    Summable (fun j : ℕ ↦ μseq j * vilenkinFejerMean m n (a j) x) := by
  rw [show (fun j ↦ μseq j * vilenkinFejerMean m n (a j) x) =
      fun j ↦ (n : ℂ)⁻¹ * ∑ k ∈ Finset.range n, μseq j * vilenkinPartialSum m (k + 1) (a j) x by
    ext j; rw [vilenkinFejerMean_def, ← mul_assoc, mul_comm (μseq j) (n : ℂ)⁻¹, mul_assoc,
      Finset.mul_sum]]
  exact (summable_sum fun k _ ↦
    summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom
      hm hp₀ hp₁ hμ ha (k + 1) x).mul_left _

/-- Termwise Fejér-mean commutation `σ_n f(x) = ∑' j, μseq j * σ_n (a j)(x)` (`0 < p ≤ 1`). -/
theorem vilenkinMartingaleFejerMean_eq_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (n : ℕ) (x : VilenkinGroup m) :
    vilenkinMartingaleFejerMean m n f x = ∑' j, μseq j * vilenkinFejerMean m n (a j) x := by
  have hpart : ∀ k, HasSum (fun j ↦ μseq j * vilenkinPartialSum m k (a j) x)
      (vilenkinMartingalePartialSum m k f x) := fun k ↦ by
    rw [vilenkinMartingalePartialSum_eq_tsum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha hf hrep k x]
    exact (summable_mul_vilenkinPartialSum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha k x).hasSum
  refine (((hasSum_sum (s := Finset.range n) fun k _ ↦ hpart (k + 1)).mul_left (n : ℂ)⁻¹).congr_fun
    fun j ↦ ?_).tsum_eq.symm
  rw [vilenkinFejerMean_def, ← mul_assoc, mul_comm (μseq j) (n : ℂ)⁻¹, mul_assoc, Finset.mul_sum]

/-- Pointwise $\sigma$-sublinearity of `vilenkinMartingaleFejerMax` on simple `p`-atomic series. -/
theorem vilenkinMartingaleFejerMax_le_tsum_of_isSimpleVilenkinAtom {μseq : ℕ → ℂ}
    (hμ : Summable (fun j : ℕ ↦ ‖μseq j‖ ^ p)) {a : ℕ → VilenkinGroup m → ℂ}
    (ha : ∀ j, IsSimpleVilenkinAtom m p (a j)) {f : ℕ → VilenkinGroup m → ℂ}
    (hf : Martingale f (vilenkinFiltration m) (vilenkinMeasure m))
    (hrep : ∀ k x, f k x = ∑' j, μseq j * vilenkinIntervalAvg m k (a j) x)
    (x : VilenkinGroup m) : vilenkinMartingaleFejerMax m f x ≤
      ∑' j, ‖μseq j‖ₑ * vilenkinMartingaleFejerMax m (fun k ↦ vilenkinIntervalAvg m k (a j)) x := by
  have : ∀ j, NeZero (m j) := fun j ↦ ⟨by have := hm j; omega⟩
  refine iSup_le fun n ↦ ?_
  rw [vilenkinMartingaleFejerMean_eq_tsum_of_isSimpleVilenkinAtom hm hp₀ hp₁ hμ ha hf hrep n x]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun j ↦ ?_)
  rw [eNorm_mul, ← vilenkinMartingaleFejerMean_vilenkinIntervalAvg hm n (ha j).integrable x]
  gcongr; exact le_vilenkinMartingaleFejerMax m _ n x

end AtomicCommutation

/-! ### 6. Concrete Benchmark Checks (Walsh–Paley and Ternary Vilenkin) -/

/-- Benchmark check on the Walsh–Paley (`m ≡ 2`) and ternary Vilenkin (`m ≡ 3`) groups:
exact dyadic martingale recovery `S_{2^k} f = f k`, maximal Fejér bound `σ^*(1) ≤ 1`, and
low-frequency vanishing (`S_3 a = 0`, `σ_3 a = 0`) vs exact recovery (`S_9 a(0) = 1`) for a
supported ternary level-`1` mean-zero atom `a`. -/
theorem walshPaley_and_ternary_martingaleFourier_check
    {f : ℕ → VilenkinGroup (fun _ : ℕ ↦ 2) → ℂ}
    (hf : Martingale f (vilenkinFiltration (fun _ ↦ 2)) (vilenkinMeasure (fun _ ↦ 2)))
    (k : ℕ) (x : VilenkinGroup (fun _ : ℕ ↦ 2)) (y : VilenkinGroup (fun _ : ℕ ↦ 3)) :
    let m₃ := fun _ : ℕ ↦ 3
    let a : VilenkinGroup m₃ → ℂ :=
      fun u ↦ if u 0 = 0 then (if u 1 = 0 then 1 else if u 1 = 1 then -1 else 0) else 0
    vilenkinMartingalePartialSum (fun _ ↦ 2) (2 ^ k) f x = f k x ∧
      vilenkinMartingaleFejerMax (fun _ ↦ 2) (fun _ _ ↦ (1 : ℂ)) x ≤ 1 ∧
      vilenkinPartialSum m₃ 3 a y = 0 ∧ vilenkinFejerMean m₃ 3 a y = 0 ∧
      vilenkinPartialSum m₃ 9 a 0 = 1 := by
  intro m₃ a; have hm₂ : ∀ j : ℕ, 2 ≤ (fun _ : ℕ ↦ 2) j := fun _ ↦ le_rfl
  have ha_const2 : ∀ u v : VilenkinGroup m₃, v ∈ vilenkinInterval m₃ 2 u → a v = a u :=
    fun _ _ hv ↦ by
      dsimp only [a]
      rw [mem_vilenkinInterval.mp hv 0 (by decide), mem_vilenkinInterval.mp hv 1 (by decide)]
  have ha_meas : Measurable a :=
    (measurable_vilenkinMeasurableSpace_of_const_on_interval ha_const2).mono
      (vilenkinMeasurableSpace_le m₃ 2) le_rfl
  have ha_int : Integrable a (vilenkinMeasure m₃) :=
    Integrable.of_bound ha_meas.aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by dsimp only [a]; split_ifs <;> norm_num)
  have ha_supp : ∀ u ∉ vilenkinInterval m₃ 1 0, a u = 0 := fun u hu ↦ by
    have hu0 : u 0 ≠ 0 := fun h0 ↦ hu fun j hj ↦ by
      obtain rfl : j = 0 := by omega
      exact h0
    dsimp only [a]; rw [ite_eq_right hu0]
  have ha_mean : ∫ u in vilenkinInterval m₃ 1 0, a u ∂(vilenkinMeasure m₃) = 0 := by
    rw [vilenkinInterval_eq_iUnion_update m₃ 1 0,
      integral_iUnion_fintype (fun j ↦ measurableSet_vilenkinInterval m₃ 2 _)
        (pairwise_disjoint_vilenkinInterval_update m₃ 1 0) (fun _ ↦ ha_int.integrableOn)]
    have hterm : ∀ j : ZMod 3,
        ∫ u in vilenkinInterval m₃ 2 (Function.update (0 : VilenkinGroup m₃) 1 j),
          a u ∂(vilenkinMeasure m₃) = (9 : ℂ)⁻¹ * a (Function.update 0 1 j) := fun j ↦ by
      rw [setIntegral_congr_fun (measurableSet_vilenkinInterval m₃ 2 _)
          (fun u hu ↦ ha_const2 _ u hu),
        setIntegral_const, Measure.real, vilenkinMeasure_vilenkinInterval, ternary_vilenkinModulus,
        ENNReal.toReal_inv, Complex.real_smul]; push_cast; norm_num
    simp_rw [hterm, ← Finset.mul_sum]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} by decide]
    simp [a, Finset.sum_insert, (by decide : (0 : ZMod 3) ≠ 1), (by decide : (0 : ZMod 3) ≠ 2),
      (by decide : (1 : ZMod 3) ≠ 2), (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (2 : ZMod 3) ≠ 1)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← walshPaley_vilenkinModulus k]
    exact vilenkinMartingalePartialSum_vilenkinModulus hm₂ hf k x
  · simpa using vilenkinMartingaleFejerMax_const_le hm₂ 1 x
  · exact vilenkinPartialSum_eq_zero_of_le_of_support_vilenkinInterval
      (by rw [ternary_vilenkinModulus]; norm_num) ha_supp ha_mean y
  · exact vilenkinFejerMean_eq_zero_of_le_of_support_vilenkinInterval
      (by rw [ternary_vilenkinModulus]; norm_num) ha_supp ha_mean y
  · rw [show (9 : ℕ) = vilenkinModulus m₃ 2 by rw [ternary_vilenkinModulus]; norm_num,
      vilenkinPartialSum_vilenkinModulus_eq_vilenkinIntervalAvg 2 ha_int 0,
      vilenkinIntervalAvg_eq_self_of_const_on_interval m₃ 2 ha_const2 0]; simp [a]

end VilenkinHarmonic
