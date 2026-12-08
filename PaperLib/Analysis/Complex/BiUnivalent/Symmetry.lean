module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.UnivalentFunctions.LogarithmicCoeff

import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# $m$-Fold Symmetric Analytic, Carathéodory, and Univalent Functions

Develops $m$-fold symmetric holomorphic function classes on `Metric.ball (0 : ℂ) 1` for $m \ge 1$:
(1) $\mathcal{A}^{(m)}$ (`PaperLib.Complex.IsMFoldSymmetricAnalytic`), $\mathcal{S}^{(m)}$
(`PaperLib.Complex.IsMFoldSymmetricSchlicht`), and $\mathcal{P}^{(m)}$
(`PaperLib.Complex.IsMFoldSymmetricCaratheodory`); (2) rotational equivariance, $m$-gap Taylor
series on `Metric.ball (0 : ℂ) 1`, and $m = 1$ identifications; (3) local-inverse symmetry and
initial inverse Taylor coefficients $b_{m+1}, b_{2m+1}, b_{3m+1}$ uniformly across $m \ge 1$;
(4) canonical $m$-th root pullback `PaperLib.Complex.mFoldPullback` on $\mathcal{S}$ with
uniqueness, and the $m$-fold binomial family `PaperLib.Complex.mFoldBinomialFun` with local inverse
$f_{m,-c}$ and Taylor coefficient formulas and bounds.

## Main definitions

- `PaperLib.Complex.IsMFoldSymmetricAnalytic`: the class $\mathcal{A}^{(m)}$ of $m$-fold symmetric
  normalized analytic functions on the unit disc.
- `PaperLib.Complex.IsMFoldSymmetricSchlicht`: the class $\mathcal{S}^{(m)}$ of $m$-fold symmetric
  univalent (schlicht) functions on the unit disc.
- `PaperLib.Complex.IsMFoldSymmetricCaratheodory`: the class $\mathcal{P}^{(m)}$ of $m$-fold
  symmetric normalized Carathéodory functions on the unit disc.
- `PaperLib.Complex.mFoldPullback`: canonical $m$-th root pullback $z \mapsto (f(z^m))^{1/m}$ on
  $\mathcal{S}$.
- `PaperLib.Complex.mFoldBinomialFun`: the $m$-fold symmetric binomial extremal family
  $z \mapsto z (1 - c z^m)^{-1/m}$.

## Main results

- `PaperLib.Complex.isMFoldSymmetricAnalytic_iff_exp_mul`,
  `PaperLib.Complex.isMFoldSymmetricAnalytic_iff_rotational`,
  `PaperLib.Complex.isMFoldSymmetricAnalytic_iff_hasSum_ball`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.hasSum_ball`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.hasSum_sub_id_ball`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.dslope_mul_of_pow_eq_one`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.dslope_exp_mul`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.exists_differentiableOn_mul_comp_pow`,
  `PaperLib.Complex.isMFoldSymmetricCaratheodory_iff_exp_mul`,
  `PaperLib.Complex.isMFoldSymmetricCaratheodory_iff_rotational`,
  `PaperLib.Complex.isMFoldSymmetricCaratheodory_iff_hasSum_ball`,
  `PaperLib.Complex.IsMFoldSymmetricCaratheodory.hasSum_ball`
- `PaperLib.Complex.IsMFoldSymmetricAnalytic.of_isLocalInverseAtZero`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.eventuallyEq_localInv_mul_of_pow_eq_one`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.eventuallyEq_localInv_exp_mul`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_of_forall_ne`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_one`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_add_one`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_two_mul_add_one`,
  `PaperLib.Complex.IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_three_mul_add_one`
- `PaperLib.Complex.isMFoldSymmetricSchlicht_mFoldPullback`,
  `PaperLib.Complex.mFoldPullback_pow`, `PaperLib.Complex.eqOn_mFoldPullback_of_pow_eq`,
  `PaperLib.Complex.isMFoldSymmetricSchlicht_mFoldBinomialFun`,
  `PaperLib.Complex.mFoldBinomialFun_pow`,
  `PaperLib.Complex.isLocalInverseAtZero_mFoldBinomialFun`,
  `PaperLib.Complex.hasSum_mFoldBinomialFun`,
  `PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_mul_add_one`,
  `PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_one`,
  `PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_add_one`,
  `PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_two_mul_add_one`,
  `PaperLib.Complex.taylorCoeffZero_mFoldBinomialFun_three_mul_add_one`,
  `PaperLib.Complex.norm_taylorCoeffZero_mFoldBinomialFun_mul_add_one`,
  `PaperLib.Complex.norm_taylorCoeffZero_mFoldBinomialFun_le`,
  `PaperLib.Complex.norm_taylorCoeffZero_mFoldBinomialFun_le_one`

## References

- James A. Jenkins, *Univalent Functions and Conformal Mapping*, Springer, 1958.
  DOI: 10.1007/978-3-642-88563-1.
- E. Netanyahu, *The minimal distance of the image boundary from the origin and the second
  coefficient of a univalent function in |z| < 1*, Archive for Rational Mechanics and Analysis
  32 (1969), no. 2, 100–112. DOI: 10.1007/bf00247676.
- Marvin Rosenblum and James Rovnyak, *Topics in Hardy Classes and Univalent Functions*,
  Birkhäuser, 1994. DOI: 10.1007/978-3-0348-8520-1.
- Grigore Ştefan Sălăgean, *Subclasses of univalent functions*, Lecture Notes in Mathematics,
  Springer, 1983, pp. 362–372. DOI: 10.1007/bfb0066543.
- Glenn Schober, *Univalent Functions—Selected Topics*, Lecture Notes in Mathematics, vol. 478,
  Springer, 1975. DOI: 10.1007/bfb0077279.
-/

public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

namespace PaperLib.Complex

open _root_.Complex
private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma le_radius_ofScalars_of_forall_summable {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
  have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (ha _ hmem).tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := le_radius_ofScalars_of_forall_summable fun _ hz ↦ (hsum _ hz).summable
  r_pos := zero_lt_one
  hasSum {y} hy := by
    rw [eball_zero_one_eq_ball] at hy; rw [zero_add]
    exact (hsum y hy).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

private lemma taylorCoeffZero_congr_nhds {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) (n : ℕ) :
    taylorCoeffZero f₁ n = taylorCoeffZero f₂ n := by
  rw [taylorCoeffZero_def, taylorCoeffZero_def, h.iteratedDeriv_eq n]

private lemma pow_mem_ball_zero_one {m : ℕ} (hm : 1 ≤ m) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z ^ m ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hz ⊢
  simpa [norm_pow] using pow_lt_one₀ (norm_nonneg z) hz (by omega)

private lemma hasSum_full_of_hasSum_mul_pow {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℂ} {g : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ d k * z ^ (m * k)) (g z)) :
    let a : ℕ → ℂ := fun n ↦ if m ∣ n then d (n / m) else 0
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z)) ∧
      ∀ n : ℕ, taylorCoeffZero g n = a n := by
  intro a
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦
    Nat.mul_left_cancel (by omega : 0 < m) h
  have hfull : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (g z) := fun z hz ↦ by
    refine (hinj.hasSum_iff ?_).mp ((hsum z hz).congr_fun fun k ↦ ?_)
    · intro n hn; have hndvd : ¬ (m ∣ n) := fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩; simp [a, hndvd]
    · simp [a, Nat.mul_div_right _ (by omega : 0 < m)]
  exact ⟨hfull, fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hfull n⟩

private lemma hasSum_full_of_hasSum_gap {m : ℕ} (hm : 1 ≤ m) {d : ℕ → ℂ} {f : ℂ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ d k * z ^ (m * k + 1)) (f z)) :
    let a : ℕ → ℂ := fun n ↦ if 1 ≤ n ∧ m ∣ (n - 1) then d ((n - 1) / m) else 0
    (∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) ∧
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧ ∀ n : ℕ, taylorCoeffZero f n = a n := by
  intro a
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + 1) := fun _ _ h ↦
    Nat.mul_left_cancel (by omega : 0 < m) (Nat.add_right_cancel h)
  have hfull : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) := fun z hz ↦ by
    refine (hinj.hasSum_iff ?_).mp ((hsum z hz).congr_fun fun k ↦ ?_)
    · intro n hn
      have hnot : ¬ (1 ≤ n ∧ m ∣ (n - 1)) := fun ⟨_, k, _⟩ ↦ hn ⟨k, by dsimp only; omega⟩
      simp [a, hnot]
    · dsimp only [Function.comp_apply, a]; rw [ite_eq_left ⟨by omega, ⟨k, by omega⟩⟩]
      simp [Nat.mul_div_right k (by omega : 0 < m)]
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum hfull).analyticOnNhd.differentiableOn
  exact ⟨hfull, hdiff, fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball hfull n⟩

private noncomputable def primUnitRoot (m : ℕ) : ℂ :=
  _root_.Complex.exp (2 * Real.pi * I / (m : ℂ))

private lemma primUnitRoot_pow {m : ℕ} (hm : 1 ≤ m) : primUnitRoot m ^ m = 1 := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [primUnitRoot, ← _root_.Complex.exp_nat_mul]
  rw [show (m : ℂ) * (2 * ↑Real.pi * I / (m : ℂ)) = 2 * ↑Real.pi * I by field_simp [hm_ne],
    _root_.Complex.exp_two_pi_mul_I]

private lemma dvd_of_primUnitRoot_pow_eq_one {m d : ℕ} (hm : 1 ≤ m)
    (hd : primUnitRoot m ^ d = 1) : m ∣ d := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2pi : (2 : ℂ) * Real.pi * I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (_root_.Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero
  rw [primUnitRoot, ← _root_.Complex.exp_nat_mul, _root_.Complex.exp_eq_one_iff] at hd
  obtain ⟨k, hk⟩ := hd
  have hmul : (d : ℂ) * (2 * ↑Real.pi * I) = ((m : ℂ) * (k : ℂ)) * (2 * ↑Real.pi * I) := by
    calc (d : ℂ) * (2 * ↑Real.pi * I)
        = (m : ℂ) * ((d : ℂ) * (2 * ↑Real.pi * I / (m : ℂ))) := by field_simp [hm_ne]
      _ = ((m : ℂ) * (k : ℂ)) * (2 * ↑Real.pi * I) := by rw [hk]; ring
  have hint : (d : ℤ) = (m : ℤ) * k := by exact_mod_cast mul_right_cancel₀ h2pi hmul
  have hk0 : 0 ≤ k := by
    nlinarith [Int.natCast_nonneg d, (by omega : (0 : ℤ) < m)]
  refine ⟨k.natAbs, ?_⟩
  rw [← Int.natAbs_of_nonneg hk0, ← Int.natCast_mul] at hint; exact Int.ofNat.inj hint

/-! ### Section 1: $m$-fold symmetric analytic, schlicht, and Carathéodory classes -/

section Classes

/-- The class $\mathcal{A}^{(m)}$ of `m`-fold symmetric normalized analytic functions on `ball 0 1`.
-/
def IsMFoldSymmetricAnalytic (m : ℕ) (f : ℂ → ℂ) : Prop :=
  1 ≤ m ∧ IsNormalizedAnalytic f ∧ ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0

/-- Unfolded characterization of `PaperLib.Complex.IsMFoldSymmetricAnalytic`. -/
theorem isMFoldSymmetricAnalytic_def {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic m f ↔ 1 ≤ m ∧ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0 := Iff.rfl

/-- Characterization of `PaperLib.Complex.IsMFoldSymmetricAnalytic`. -/
@[grind =] theorem isMFoldSymmetricAnalytic_iff {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic m f ↔ 1 ≤ m ∧ IsNormalizedAnalytic f ∧
      ∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero f n = 0 := Iff.rfl

/-- Every `f ∈ IsMFoldSymmetricAnalytic m` satisfies `1 ≤ m`. -/
theorem IsMFoldSymmetricAnalytic.one_le {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldSymmetricAnalytic m f) :
    1 ≤ m := hf.1

/-- Every `f ∈ IsMFoldSymmetricAnalytic m` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsMFoldSymmetricAnalytic.isNormalizedAnalytic {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) : IsNormalizedAnalytic f := hf.2.1

/-- Vanishing of off-progression Taylor coefficients for `IsMFoldSymmetricAnalytic m f`. -/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_eq_zero {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) {n : ℕ} (hn : ∀ k : ℕ, n ≠ m * k + 1) :
    taylorCoeffZero f n = 0 := hf.2.2 n hn

/-- Membership in `PaperLib.Complex.IsMFoldSymmetricAnalytic m` is preserved by agreement on
`ball 0 1`. -/
theorem IsMFoldSymmetricAnalytic.congr {m : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsMFoldSymmetricAnalytic m f₂ := by
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  exact ⟨hf.one_le, hf.isNormalizedAnalytic.congr heq, fun n hn ↦ by
    rw [← taylorCoeffZero_congr_nhds hev n]; exact hf.taylorCoeffZero_eq_zero hn⟩

/-- For every `1 ≤ m`, the identity map belongs to `PaperLib.Complex.IsMFoldSymmetricAnalytic m`.
-/
theorem isMFoldSymmetricAnalytic_id {m : ℕ} (hm : 1 ≤ m) : IsMFoldSymmetricAnalytic m id := by
  refine ⟨hm, isNormalizedAnalytic_id, fun n hn ↦ ?_⟩
  rcases n with _ | _ | n
  · simp
  · exact absurd (by simp : 1 = m * 0 + 1) (hn 0)
  · rw [taylorCoeffZero_def, iteratedDeriv_succ', show deriv (id : ℂ → ℂ) = fun _ ↦ 1 from
      funext deriv_id, iteratedDeriv_const]; simp

/-- No function belongs to `PaperLib.Complex.IsMFoldSymmetricAnalytic 0`. -/
theorem not_isMFoldSymmetricAnalytic_zero_left (f : ℂ → ℂ) : ¬ IsMFoldSymmetricAnalytic 0 f :=
  fun hf ↦ Nat.not_succ_le_zero 0 hf.one_le

/-- Negative witness: `z ↦ z + z ^ 2` does not belong to
`PaperLib.Complex.IsMFoldSymmetricAnalytic 2`. -/
theorem not_isMFoldSymmetricAnalytic_two_add_sq :
    ¬ IsMFoldSymmetricAnalytic 2 (fun z : ℂ ↦ z + z ^ 2) := by
  intro hf; have h0 := hf.taylorCoeffZero_eq_zero (n := 2) (by omega)
  have hd1 : deriv (fun z : ℂ ↦ z + z ^ 2) = fun z : ℂ ↦ 1 + 2 * z := funext fun z ↦
    ((hasDerivAt_id z).add (hasDerivAt_pow 2 z)).deriv.trans (by ring)
  have hd2 : deriv (fun z : ℂ ↦ 1 + 2 * z) 0 = 2 := by simp
  rw [taylorCoeffZero_def, iteratedDeriv_succ', iteratedDeriv_one, hd1, hd2] at h0; norm_num at h0

/-- The class $\mathcal{S}^{(m)}$ of `m`-fold symmetric schlicht functions on `ball 0 1`. -/
def IsMFoldSymmetricSchlicht (m : ℕ) (f : ℂ → ℂ) : Prop :=
  IsMFoldSymmetricAnalytic m f ∧ IsSchlicht f

/-- Unfolded characterization of `PaperLib.Complex.IsMFoldSymmetricSchlicht`. -/
theorem isMFoldSymmetricSchlicht_def {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldSymmetricSchlicht m f ↔ IsMFoldSymmetricAnalytic m f ∧ IsSchlicht f := Iff.rfl

/-- Characterization of `PaperLib.Complex.IsMFoldSymmetricSchlicht`. -/
@[grind =] theorem isMFoldSymmetricSchlicht_iff {m : ℕ} {f : ℂ → ℂ} :
    IsMFoldSymmetricSchlicht m f ↔ IsMFoldSymmetricAnalytic m f ∧ IsSchlicht f := Iff.rfl

/-- Every `f ∈ IsMFoldSymmetricSchlicht m` belongs to
`PaperLib.Complex.IsMFoldSymmetricAnalytic m`. -/
theorem IsMFoldSymmetricSchlicht.isMFoldSymmetricAnalytic {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricSchlicht m f) : IsMFoldSymmetricAnalytic m f := hf.1

/-- Every `f ∈ IsMFoldSymmetricSchlicht m` belongs to `Complex.IsSchlicht`. -/
theorem IsMFoldSymmetricSchlicht.isSchlicht {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricSchlicht m f) : IsSchlicht f := hf.2

/-- Membership in `PaperLib.Complex.IsMFoldSymmetricSchlicht m` is preserved by agreement on
`ball 0 1`. -/
theorem IsMFoldSymmetricSchlicht.congr {m : ℕ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsMFoldSymmetricSchlicht m f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsMFoldSymmetricSchlicht m f₂ :=
  ⟨hf.isMFoldSymmetricAnalytic.congr heq, hf.isSchlicht.congr heq⟩

/-- For every `1 ≤ m`, the identity map belongs to `PaperLib.Complex.IsMFoldSymmetricSchlicht m`.
-/
theorem isMFoldSymmetricSchlicht_id {m : ℕ} (hm : 1 ≤ m) : IsMFoldSymmetricSchlicht m id :=
  ⟨isMFoldSymmetricAnalytic_id hm, isSchlicht_id⟩

/-- The class $\mathcal{P}^{(m)}$ of `m`-fold symmetric normalized Carathéodory functions. -/
def IsMFoldSymmetricCaratheodory (m : ℕ) (h : ℂ → ℂ) : Prop :=
  1 ≤ m ∧ IsNormalizedCaratheodory h ∧ ∀ n : ℕ, ¬ (m ∣ n) → taylorCoeffZero h n = 0

/-- Unfolded characterization of `PaperLib.Complex.IsMFoldSymmetricCaratheodory`. -/
theorem isMFoldSymmetricCaratheodory_def {m : ℕ} {h : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory m h ↔
      1 ≤ m ∧ IsNormalizedCaratheodory h ∧ ∀ n : ℕ, ¬ (m ∣ n) → taylorCoeffZero h n = 0 := Iff.rfl

/-- Characterization of `PaperLib.Complex.IsMFoldSymmetricCaratheodory`. -/
@[grind =] theorem isMFoldSymmetricCaratheodory_iff {m : ℕ} {h : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory m h ↔
      1 ≤ m ∧ IsNormalizedCaratheodory h ∧ ∀ n : ℕ, ¬ (m ∣ n) → taylorCoeffZero h n = 0 := Iff.rfl

/-- Every `h ∈ IsMFoldSymmetricCaratheodory m` satisfies `1 ≤ m`. -/
theorem IsMFoldSymmetricCaratheodory.one_le {m : ℕ} {h : ℂ → ℂ}
    (hh : IsMFoldSymmetricCaratheodory m h) : 1 ≤ m := hh.1

/-- Every `h ∈ IsMFoldSymmetricCaratheodory m` belongs to `Complex.IsNormalizedCaratheodory`. -/
theorem IsMFoldSymmetricCaratheodory.isNormalizedCaratheodory {m : ℕ} {h : ℂ → ℂ}
    (hh : IsMFoldSymmetricCaratheodory m h) : IsNormalizedCaratheodory h := hh.2.1

/-- Vanishing of non-multiple Taylor coefficients for `IsMFoldSymmetricCaratheodory m h`. -/
theorem IsMFoldSymmetricCaratheodory.taylorCoeffZero_eq_zero {m : ℕ} {h : ℂ → ℂ}
    (hh : IsMFoldSymmetricCaratheodory m h) {n : ℕ} (hn : ¬ (m ∣ n)) :
    taylorCoeffZero h n = 0 := hh.2.2 n hn

/-- Membership in `IsMFoldSymmetricCaratheodory m` is preserved by agreement on `ball 0 1`. -/
theorem IsMFoldSymmetricCaratheodory.congr {m : ℕ} {h₁ h₂ : ℂ → ℂ}
    (hh : IsMFoldSymmetricCaratheodory m h₁) (heq : Set.EqOn h₁ h₂ (Metric.ball 0 1)) :
    IsMFoldSymmetricCaratheodory m h₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hev := heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)
  have hcar₁ := isNormalizedCaratheodory_iff.mp hh.isNormalizedCaratheodory
  have hdisc₁ := isCaratheodoryOnDisc_iff.mp hcar₁.1
  have hcar₂ : IsNormalizedCaratheodory h₂ := isNormalizedCaratheodory_iff.mpr
    ⟨isCaratheodoryOnDisc_iff.mpr
      ⟨hdisc₁.1.congr heq.symm, fun z hz ↦ by rw [← heq hz]; exact hdisc₁.2 z hz⟩,
      (heq h0).symm.trans hcar₁.2⟩
  exact ⟨hh.one_le, hcar₂, fun n hn ↦ by
    rw [← taylorCoeffZero_congr_nhds hev n]; exact hh.taylorCoeffZero_eq_zero hn⟩

/-- For every `1 ≤ m`, the constant function `1` belongs to `IsMFoldSymmetricCaratheodory m`. -/
theorem isMFoldSymmetricCaratheodory_const_one {m : ℕ} (hm : 1 ≤ m) :
    IsMFoldSymmetricCaratheodory m (fun _ ↦ 1) := by
  refine ⟨hm, isNormalizedCaratheodory_iff.mpr ⟨isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_const 1, fun _ _ ↦ by simp⟩, rfl⟩, fun n hn ↦ ?_⟩
  rcases n with _ | n
  · exact absurd (dvd_zero m) hn
  · rw [taylorCoeffZero_def, iteratedDeriv_const]; simp

/-- For `1 ≤ m` and `p ∈ IsNormalizedCaratheodory`, `z ↦ p (z ^ m)` belongs to
`PaperLib.Complex.IsMFoldSymmetricCaratheodory m`. -/
theorem isMFoldSymmetricCaratheodory_comp_pow {m : ℕ} (hm : 1 ≤ m) {p : ℂ → ℂ}
    (hp : IsNormalizedCaratheodory p) : IsMFoldSymmetricCaratheodory m (fun z ↦ p (z ^ m)) := by
  have hp_car := isNormalizedCaratheodory_iff.mp hp
  have hp_disc := isCaratheodoryOnDisc_iff.mp hp_car.1
  have hcar : IsNormalizedCaratheodory (fun z ↦ p (z ^ m)) := isNormalizedCaratheodory_iff.mpr
    ⟨hp_car.1.comp_mapsTo (differentiableOn_id.pow m) fun _ hz ↦ pow_mem_ball_zero_one hm hz,
      by simp [zero_pow (by omega : m ≠ 0), hp_car.2]⟩
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ taylorCoeffZero p k * z ^ (m * k)) (p (z ^ m)) := fun z hz ↦
    (hasSum_taylorCoeffZero_mul_pow hp_disc.1 (pow_mem_ball_zero_one hm hz)).congr_fun fun _ ↦ by
      rw [← pow_mul]
  obtain ⟨_, hcoeff⟩ := hasSum_full_of_hasSum_mul_pow hm hsum
  exact ⟨hm, hcar, fun n hn ↦ by rw [hcoeff n]; simp [hn]⟩
end Classes

/-! ### Section 2: Rotational equivariance, gap series, and $m = 1$ identifications -/

section EquivarianceAndSeries

/-- Convergent $m$-gap Taylor series of `f ∈ IsMFoldSymmetricAnalytic m` on `ball 0 1`. -/
theorem IsMFoldSymmetricAnalytic.hasSum_ball {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffZero f (m * k + 1) * z ^ (m * k + 1)) (f z) := by
  have hinj : Function.Injective (fun k : ℕ ↦ m * k + 1) := fun _ _ h ↦
    Nat.mul_left_cancel hf.one_le (Nat.add_right_cancel h)
  refine (hinj.hasSum_iff ?_).mpr
    (hasSum_taylorCoeffZero_mul_pow hf.isNormalizedAnalytic.differentiableOn hz)
  intro n hn; rw [hf.taylorCoeffZero_eq_zero fun k hk ↦ hn ⟨k, hk.symm⟩, zero_mul]

/-- Shifted $m$-gap Taylor series for `f z - z` on `ball 0 1`. -/
theorem IsMFoldSymmetricAnalytic.hasSum_sub_id_ball {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffZero f (m * (k + 1) + 1) * z ^ (m * (k + 1) + 1)) (f z - z) := by
  simpa [Finset.sum_range_one, hf.isNormalizedAnalytic.deriv_zero] using
    (hasSum_nat_add_iff' 1).mpr (hf.hasSum_ball hz)

private lemma mul_mem_ball_of_pow_eq_one {m : ℕ} (hm : 1 ≤ m) {ζ z : ℂ} (hζ : ζ ^ m = 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ζ * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, _root_.Complex.norm_eq_one_of_pow_eq_one hζ (by omega), one_mul]
  exact mem_ball_zero_iff.mp hz

/-- **Generator equivariance characterization of $\mathcal{A}^{(m)}$.** For `1 ≤ m`,
`f ∈ IsMFoldSymmetricAnalytic m` if and only if `f ∈ IsNormalizedAnalytic` and
`f (exp (2 * π * I / m) * z) = exp (2 * π * I / m) * f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem isMFoldSymmetricAnalytic_iff_exp_mul {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic m f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        f (_root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * z) =
          _root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * f z := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun z hz ↦ ?_⟩, fun ⟨hf, hrot⟩ ↦ ?_⟩
  · set ζ : ℂ := primUnitRoot m
    have hζ : ζ ^ m = 1 := primUnitRoot_pow hm
    refine (hf.hasSum_ball (mul_mem_ball_of_pow_eq_one hm hζ hz)).unique
      (((hf.hasSum_ball hz).mul_left ζ).congr_fun fun _ ↦ ?_)
    rw [mul_pow, pow_add, pow_mul, hζ, one_pow, one_mul, pow_one]; ring
  · refine ⟨hm, hf, fun n hn ↦ ?_⟩
    rcases n with _ | d
    · simp [hf.map_zero]
    · set ζ : ℂ := primUnitRoot m; have hζm : ζ ^ m = 1 := primUnitRoot_pow hm
      let g : ℂ → ℂ := fun z ↦ ζ * f z
      have hsum₁ : ∀ z ∈ ball (0 : ℂ) 1,
          HasSum (fun j : ℕ ↦ (taylorCoeffZero f j * ζ ^ j) * z ^ j) (g z) := fun z hz ↦ by
        rw [show g z = f (ζ * z) from (hrot z hz).symm]
        exact (hasSum_taylorCoeffZero_mul_pow hf.differentiableOn
          (mul_mem_ball_of_pow_eq_one hm hζm hz)).congr_fun fun _ ↦ by rw [mul_pow]; ring
      have hsum₂ : ∀ z ∈ ball (0 : ℂ) 1,
          HasSum (fun j : ℕ ↦ (ζ * taylorCoeffZero f j) * z ^ j) (g z) := fun z hz ↦
        ((hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz).mul_left ζ).congr_fun fun _ ↦ by
          ring
      have heq := (taylorCoeffZero_eq_of_hasSum_on_ball hsum₁ (d + 1)).symm.trans
        (taylorCoeffZero_eq_of_hasSum_on_ball hsum₂ (d + 1))
      have hfac : taylorCoeffZero f (d + 1) * ζ * (ζ ^ d - 1) = 0 := by
        rw [pow_succ] at heq; linear_combination heq
      rcases mul_eq_zero.mp hfac with hc0 | hroot
      · exact (mul_eq_zero.mp hc0).resolve_right (_root_.Complex.exp_ne_zero _)
      · obtain ⟨k, hk⟩ := dvd_of_primUnitRoot_pow_eq_one hm (sub_eq_zero.mp hroot)
        exact absurd (by omega : d + 1 = m * k + 1) (hn k)

/-- **Rotational equivariance characterization of $\mathcal{A}^{(m)}$.** -/
theorem isMFoldSymmetricAnalytic_iff_rotational {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic m f ↔ IsNormalizedAnalytic f ∧
      ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ Metric.ball (0 : ℂ) 1, f (ζ * z) = ζ * f z := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun ζ hζ z hz ↦ ?_⟩, fun ⟨hf, hrot⟩ ↦
    (isMFoldSymmetricAnalytic_iff_exp_mul hm).mpr ⟨hf, hrot _ (primUnitRoot_pow hm)⟩⟩
  refine (hf.hasSum_ball (mul_mem_ball_of_pow_eq_one hm hζ hz)).unique
    (((hf.hasSum_ball hz).mul_left ζ).congr_fun fun _ ↦ ?_)
  rw [mul_pow, pow_add, pow_mul, hζ, one_pow, one_mul, pow_one]; ring

/-- **Gap-series characterization of $\mathcal{A}^{(m)}$.** For `1 ≤ m`,
`f ∈ IsMFoldSymmetricAnalytic m` if and only if `f ∈ IsNormalizedAnalytic` and `f` equals its
$m$-gap Taylor series on `Metric.ball (0 : ℂ) 1`. -/
theorem isMFoldSymmetricAnalytic_iff_hasSum_ball {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic m f ↔ IsNormalizedAnalytic f ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ taylorCoeffZero f (m * k + 1) * z ^ (m * k + 1)) (f z) := by
  refine ⟨fun hf ↦ ⟨hf.isNormalizedAnalytic, fun _ hz ↦ hf.hasSum_ball hz⟩,
    fun ⟨hf, hsum⟩ ↦ ?_⟩
  obtain ⟨_, _, hcoeff⟩ := hasSum_full_of_hasSum_gap hm hsum
  refine ⟨hm, hf, fun n hn ↦ ?_⟩
  rw [hcoeff n]
  exact ite_eq_right fun ⟨_, k, _⟩ ↦ hn k (by omega)

/-- Rotational invariance of the difference quotient `dslope f 0` for
`f ∈ IsMFoldSymmetricAnalytic m` under multiplication by any `m`-th root of unity. -/
theorem IsMFoldSymmetricAnalytic.dslope_mul_of_pow_eq_one {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) {ζ : ℂ} (hζ : ζ ^ m = 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 (ζ * z) = dslope f 0 z := by
  have hm := hf.one_le
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by omega)] at hζ; exact zero_ne_one hζ
  by_cases hz0 : z = 0
  · subst hz0; simp
  · have hrot := ((isMFoldSymmetricAnalytic_iff_rotational hm).mp hf).2 ζ hζ z hz
    rw [hf.isNormalizedAnalytic.dslope_eq_div (mul_ne_zero hζ_ne hz0),
      hf.isNormalizedAnalytic.dslope_eq_div hz0, hrot, mul_div_mul_left _ _ hζ_ne]

/-- Rotational invariance of the difference quotient `dslope f 0` for
`f ∈ IsMFoldSymmetricAnalytic m` under multiplication by `exp (2 * π * I / m)`. -/
theorem IsMFoldSymmetricAnalytic.dslope_exp_mul {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope f 0 (_root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * z) = dslope f 0 z :=
  hf.dslope_mul_of_pow_eq_one (primUnitRoot_pow hf.one_le) hz

private noncomputable def reducedAnalytic (m : ℕ) (f : ℂ → ℂ) (u : ℂ) : ℂ :=
  ∑' k : ℕ, taylorCoeffZero f (m * k + 1) * u ^ k

private lemma reducedAnalytic_spec {m : ℕ} {f : ℂ → ℂ} (hf : IsMFoldSymmetricAnalytic m f) :
    DifferentiableOn ℂ (reducedAnalytic m f) (Metric.ball 0 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, z * reducedAnalytic m f (z ^ m) = f z) ∧
      ∀ k : ℕ, taylorCoeffZero (reducedAnalytic m f) k = taylorCoeffZero f (m * k + 1) := by
  have hm := hf.one_le; let a : ℕ → ℂ := fun k ↦ taylorCoeffZero f (m * k + 1)
  have hsum : ∀ u ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * u ^ k) (reducedAnalytic m f u) := fun u hu ↦ by
    refine Summable.hasSum ?_
    by_cases hu0 : u = 0
    · subst hu0; exact summable_of_ne_finset_zero (s := {0}) fun k hk ↦ by
        simp [zero_pow (Finset.notMem_singleton.mp hk)]
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
      let r : ℝ := ‖u‖ ^ (1 / (m : ℝ)); have hr0 : 0 < r := Real.rpow_pos_of_pos hu_pos _
      have hr1 : r < 1 := Real.rpow_lt_one hu_pos.le (mem_ball_zero_iff.mp hu) (by positivity)
      have hrm : r ^ m = ‖u‖ := by
        rw [← Real.rpow_natCast r m, ← Real.rpow_mul hu_pos.le,
          one_div_mul_cancel hm_pos.ne', Real.rpow_one]
      have hr_mem : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0.le]; exact hr1
      refine Summable.of_norm
        (((hf.hasSum_ball hr_mem).summable.norm.mul_left r⁻¹).congr fun _ ↦ ?_)
      dsimp only [a]; rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr0.le, pow_add,
        pow_mul, hrm, pow_one, norm_mul, norm_pow]; field_simp [hr0.ne']
  have hdiff : DifferentiableOn ℂ (reducedAnalytic m f) (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum hsum).analyticOnNhd.differentiableOn
  refine ⟨hdiff, fun z hz ↦ ?_, fun k ↦ taylorCoeffZero_eq_of_hasSum_on_ball hsum k⟩
  exact (((hsum (z ^ m) (pow_mem_ball_zero_one hm hz)).mul_left z).congr_fun fun _ ↦ by
    dsimp only [a]; rw [← pow_mul, pow_succ]; ring).unique (hf.hasSum_ball hz)

/-- Reduced holomorphic factor on `Metric.ball (0 : ℂ) 1` for `f ∈ IsMFoldSymmetricAnalytic m`:
there exists a holomorphic `ψ` on `Metric.ball (0 : ℂ) 1` with `ψ 0 = 1`, Taylor series
`ψ u = ∑' k, taylorCoeffZero f (m * k + 1) * u ^ k`, and `f z = z * ψ (z ^ m)` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsMFoldSymmetricAnalytic.exists_differentiableOn_mul_comp_pow {m : ℕ} {f : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (Metric.ball 0 1) ∧ ψ 0 = 1 ∧
      (∀ u ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ taylorCoeffZero f (m * k + 1) * u ^ k) (ψ u)) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, f z = z * ψ (z ^ m) := by
  obtain ⟨hdiff, hmul, hcoeff⟩ := reducedAnalytic_spec hf
  refine ⟨reducedAnalytic m f, hdiff, ?_, fun u hu ↦ ?_, fun z hz ↦ (hmul z hz).symm⟩
  · simpa [hf.isNormalizedAnalytic.deriv_zero] using hcoeff 0
  · exact (hasSum_taylorCoeffZero_mul_pow hdiff hu).congr_fun fun k ↦ by rw [hcoeff k]

/-- Convergent $m$-gap Taylor series of `h ∈ IsMFoldSymmetricCaratheodory m` on `ball 0 1`. -/
theorem IsMFoldSymmetricCaratheodory.hasSum_ball {m : ℕ} {h : ℂ → ℂ}
    (hh : IsMFoldSymmetricCaratheodory m h) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun k : ℕ ↦ taylorCoeffZero h (m * k) * z ^ (m * k)) (h z) := by
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hh.isNormalizedCaratheodory).1).1
  have hinj : Function.Injective (fun k : ℕ ↦ m * k) := fun _ _ h ↦ Nat.mul_left_cancel hh.one_le h
  refine (hinj.hasSum_iff ?_).mpr (hasSum_taylorCoeffZero_mul_pow hh_diff hz)
  intro n hn; rw [hh.taylorCoeffZero_eq_zero fun ⟨k, hk⟩ ↦ hn ⟨k, hk.symm⟩, zero_mul]

/-- **Generator invariance characterization of $\mathcal{P}^{(m)}$.** For `1 ≤ m`,
`p ∈ IsMFoldSymmetricCaratheodory m` if and only if `p ∈ IsNormalizedCaratheodory` and
`p (exp (2 * π * I / m) * z) = p z` on `Metric.ball (0 : ℂ) 1`. -/
theorem isMFoldSymmetricCaratheodory_iff_exp_mul {m : ℕ} (hm : 1 ≤ m) {p : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory m p ↔ IsNormalizedCaratheodory p ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        p (_root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * z) = p z := by
  refine ⟨fun hp ↦ ⟨hp.isNormalizedCaratheodory, fun z hz ↦ ?_⟩, fun ⟨hp, hrot⟩ ↦ ?_⟩
  · set ζ : ℂ := primUnitRoot m
    have hζ : ζ ^ m = 1 := primUnitRoot_pow hm
    refine (hp.hasSum_ball (mul_mem_ball_of_pow_eq_one hm hζ hz)).unique
      ((hp.hasSum_ball hz).congr_fun fun _ ↦ ?_)
    rw [mul_pow, pow_mul, hζ, one_pow, one_mul]
  · refine ⟨hm, hp, fun n hn ↦ ?_⟩
    have hp_diff : DifferentiableOn ℂ p (Metric.ball 0 1) :=
      (isCaratheodoryOnDisc_iff.mp (isNormalizedCaratheodory_iff.mp hp).1).1
    set ζ : ℂ := primUnitRoot m; have hζm : ζ ^ m = 1 := primUnitRoot_pow hm
    have hsum₁ : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ (taylorCoeffZero p j * ζ ^ j) * z ^ j) (p z) := fun z hz ↦ by
      rw [← hrot z hz]
      exact (hasSum_taylorCoeffZero_mul_pow hp_diff
        (mul_mem_ball_of_pow_eq_one hm hζm hz)).congr_fun fun _ ↦ by rw [mul_pow]; ring
    have heq := taylorCoeffZero_eq_of_hasSum_on_ball hsum₁ n
    have hfac : taylorCoeffZero p n * (ζ ^ n - 1) = 0 := by linear_combination -heq
    exact (mul_eq_zero.mp hfac).resolve_right fun hroot ↦
      hn (dvd_of_primUnitRoot_pow_eq_one hm (sub_eq_zero.mp hroot))

/-- **Rotational invariance characterization of $\mathcal{P}^{(m)}$.** -/
theorem isMFoldSymmetricCaratheodory_iff_rotational {m : ℕ} (hm : 1 ≤ m) {h : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory m h ↔ IsNormalizedCaratheodory h ∧
      ∀ ζ : ℂ, ζ ^ m = 1 → ∀ z ∈ Metric.ball (0 : ℂ) 1, h (ζ * z) = h z := by
  refine ⟨fun hh ↦ ⟨hh.isNormalizedCaratheodory, fun ζ hζ z hz ↦ ?_⟩, fun ⟨hh, hrot⟩ ↦
    (isMFoldSymmetricCaratheodory_iff_exp_mul hm).mpr ⟨hh, hrot _ (primUnitRoot_pow hm)⟩⟩
  refine (hh.hasSum_ball (mul_mem_ball_of_pow_eq_one hm hζ hz)).unique
    ((hh.hasSum_ball hz).congr_fun fun _ ↦ ?_)
  rw [mul_pow, pow_mul, hζ, one_pow, one_mul]

/-- **Gap-series characterization of $\mathcal{P}^{(m)}$.** For `1 ≤ m`,
`p ∈ IsMFoldSymmetricCaratheodory m` if and only if `p ∈ IsNormalizedCaratheodory` and `p` equals
its $m$-gap Taylor series on `Metric.ball (0 : ℂ) 1`. -/
theorem isMFoldSymmetricCaratheodory_iff_hasSum_ball {m : ℕ} (hm : 1 ≤ m) {p : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory m p ↔ IsNormalizedCaratheodory p ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun k : ℕ ↦ taylorCoeffZero p (m * k) * z ^ (m * k)) (p z) := by
  refine ⟨fun hp ↦ ⟨hp.isNormalizedCaratheodory, fun _ hz ↦ hp.hasSum_ball hz⟩,
    fun ⟨hp, hsum⟩ ↦ ?_⟩
  obtain ⟨_, hcoeff⟩ := hasSum_full_of_hasSum_mul_pow hm hsum
  exact ⟨hm, hp, fun n hn ↦ by rw [hcoeff n]; exact ite_eq_right hn⟩

/-- At `m = 1`, `IsMFoldSymmetricAnalytic 1` coincides with `IsNormalizedAnalytic`. -/
theorem isMFoldSymmetricAnalytic_one_iff {f : ℂ → ℂ} :
    IsMFoldSymmetricAnalytic 1 f ↔ IsNormalizedAnalytic f := by
  refine ⟨IsMFoldSymmetricAnalytic.isNormalizedAnalytic, fun hf ↦ ⟨le_rfl, hf, fun n hn ↦ ?_⟩⟩
  rcases n with _ | k
  · simp [hf.map_zero]
  · exact absurd (by omega : k + 1 = 1 * k + 1) (hn k)

/-- At `m = 1`, `IsMFoldSymmetricSchlicht 1` coincides with `IsSchlicht`. -/
theorem isMFoldSymmetricSchlicht_one_iff {f : ℂ → ℂ} :
    IsMFoldSymmetricSchlicht 1 f ↔ IsSchlicht f := by
  rw [isMFoldSymmetricSchlicht_iff, isMFoldSymmetricAnalytic_one_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.isNormalizedAnalytic, h⟩⟩

/-- At `m = 1`, `IsMFoldSymmetricCaratheodory 1` coincides with `IsNormalizedCaratheodory`. -/
theorem isMFoldSymmetricCaratheodory_one_iff {h : ℂ → ℂ} :
    IsMFoldSymmetricCaratheodory 1 h ↔ IsNormalizedCaratheodory h :=
  ⟨IsMFoldSymmetricCaratheodory.isNormalizedCaratheodory,
    fun hh ↦ ⟨le_rfl, hh, fun n hn ↦ absurd (one_dvd n) hn⟩⟩
end EquivarianceAndSeries
/-! ### Section 3: Local-inverse symmetry and $m$-fold inverse Taylor coefficients -/
section LocalInverse
/-- Rotational equivariance in a neighborhood of `0` for any local holomorphic inverse `g` of
`f ∈ IsMFoldSymmetricAnalytic m` under multiplication by an `m`-th root of unity. -/
theorem IsMFoldSymmetricAnalytic.eventuallyEq_localInv_mul_of_pow_eq_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) {ζ : ℂ}
    (hζ : ζ ^ m = 1) : (fun w ↦ g (ζ * w)) =ᶠ[𝓝 (0 : ℂ)] (fun w ↦ ζ * g w) := by
  have hm := hf.one_le
  obtain ⟨hf_norm, hf_rot⟩ := (isMFoldSymmetricAnalytic_iff_rotational hm).mp hf
  obtain ⟨hg0_diff, hg0_zero, hfg_ev⟩ := isLocalInverseAtZero_iff.mp hinv
  have hζ_norm : ‖ζ‖ = 1 := _root_.Complex.norm_eq_one_of_pow_eq_one hζ (by omega)
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hζ_norm; exact zero_ne_one hζ_norm
  have hζ_inv : (ζ⁻¹) ^ m = 1 := by rw [inv_pow, hζ, inv_one]
  let gζ : ℂ → ℂ := fun u ↦ ζ⁻¹ * g (ζ * u)
  have hgζ_inv : IsLocalInverseAtZero f gζ := by
    refine isLocalInverseAtZero_iff.mpr ⟨?_, by simp [gζ, hg0_zero], ?_⟩
    · have hgd : DifferentiableAt ℂ g (ζ * 0) := by simpa using hg0_diff
      exact (hgd.comp 0 (differentiableAt_id.const_mul ζ)).const_mul ζ⁻¹
    · have hg_ball : ∀ᶠ u in 𝓝 (0 : ℂ), g u ∈ Metric.ball (0 : ℂ) 1 :=
        hg0_diff.continuousAt.eventually (isOpen_ball.mem_nhds (by simp [hg0_zero]))
      have htend : Tendsto (fun u : ℂ ↦ ζ * u) (𝓝 0) (𝓝 0) := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul ζ).continuousAt.tendsto
      filter_upwards [htend.eventually (Filter.inter_mem hfg_ev hg_ball)] with u ⟨hfg_u, hgb_u⟩
      simp only [Function.comp_apply, id_eq] at hfg_u ⊢
      dsimp only [gζ]; rw [hf_rot ζ⁻¹ hζ_inv (g (ζ * u)) hgb_u, hfg_u, inv_mul_cancel_left₀ hζ_ne]
  have hev_gζ := hf_norm.eq_eventuallyEq_of_isLocalInverseAtZero hinv hgζ_inv
  exact hev_gζ.mono fun u hu ↦ by dsimp only; dsimp [gζ] at hu; rw [hu, mul_inv_cancel_left₀ hζ_ne]

/-- Rotational equivariance in a neighborhood of `0` for any local holomorphic inverse `g` of
`f ∈ IsMFoldSymmetricAnalytic m` under multiplication by `exp (2 * π * I / m)`. -/
theorem IsMFoldSymmetricAnalytic.eventuallyEq_localInv_exp_mul {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    (fun w ↦ g (_root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * w)) =ᶠ[𝓝 (0 : ℂ)]
      (fun w ↦ _root_.Complex.exp (2 * Real.pi * I / (m : ℂ)) * g w) :=
  hf.eventuallyEq_localInv_mul_of_pow_eq_one hinv (primUnitRoot_pow hf.one_le)

/-- **Preservation of $m$-fold symmetry under local holomorphic inversion.** -/
theorem IsMFoldSymmetricAnalytic.of_isLocalInverseAtZero {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hg : DifferentiableOn ℂ g (Metric.ball 0 1))
    (hinv : IsLocalInverseAtZero f g) : IsMFoldSymmetricAnalytic m g := by
  have hm := hf.one_le
  obtain ⟨_, hg0_zero, _⟩ := isLocalInverseAtZero_iff.mp hinv
  have hg_norm := isNormalizedAnalytic_iff.mpr
    ⟨hg, hg0_zero, hf.isNormalizedAnalytic.deriv_localInv_zero hinv⟩
  refine (isMFoldSymmetricAnalytic_iff_rotational hm).mpr ⟨hg_norm, fun ζ hζ w hw ↦ ?_⟩
  have hmul_maps : Set.MapsTo (fun u : ℂ ↦ ζ * u) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun _ hu ↦ mul_mem_ball_of_pow_eq_one hm hζ hu
  have han₁ :=
    (hg.comp ((differentiableOn_const ζ).mul differentiableOn_id) hmul_maps).analyticOnNhd
      isOpen_ball
  have han₂ := ((differentiableOn_const ζ).mul hg).analyticOnNhd isOpen_ball
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ (convex_ball 0 1).isPreconnected
    (mem_ball_self one_pos) (hf.eventuallyEq_localInv_mul_of_pow_eq_one hinv hζ) hw

private lemma exists_pow_eq_of_mem_ball {m : ℕ} (hm : 1 ≤ m) {δ : ℝ} (hδ : 0 < δ) {v : ℂ}
    (hv : v ∈ Metric.ball (0 : ℂ) (δ ^ m)) : ∃ w ∈ Metric.ball (0 : ℂ) δ, w ^ m = v := by
  by_cases hv0 : v = 0
  · exact ⟨0, mem_ball_self hδ, by rw [hv0, zero_pow (by omega)]⟩
  · let w : ℂ := _root_.Complex.exp (_root_.Complex.log v / (m : ℂ))
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hwm : w ^ m = v := by
      rw [← _root_.Complex.exp_nat_mul,
        show (m : ℂ) * (_root_.Complex.log v / (m : ℂ)) = _root_.Complex.log v by
          field_simp [hm_ne],
        _root_.Complex.exp_log hv0]
    refine ⟨w, mem_ball_zero_iff.mpr (lt_of_pow_lt_pow_left₀ m hδ.le ?_), hwm⟩
    rw [← norm_pow, hwm]; exact mem_ball_zero_iff.mp hv

private lemma reducedAnalytic_mul_comp_eventuallyEq_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hg : IsMFoldSymmetricAnalytic m g)
    (hinv : IsLocalInverseAtZero f g) :
    (fun v ↦ reducedAnalytic m g v *
      reducedAnalytic m f (v * reducedAnalytic m g v ^ m)) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 1 := by
  have hm := hf.one_le
  obtain ⟨_, hF_eq, hF_coeff⟩ := reducedAnalytic_spec hf
  obtain ⟨_, hG_eq, hG_coeff⟩ := reducedAnalytic_spec hg
  set F := reducedAnalytic m f; set G := reducedAnalytic m g
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 : F 0 = 1 := by simpa [hf.isNormalizedAnalytic.deriv_zero] using hF_coeff 0
  have hG0 : G 0 = 1 := by simpa [hg.isNormalizedAnalytic.deriv_zero] using hG_coeff 0
  obtain ⟨_, hg0_zero, hfg_ev⟩ := isLocalInverseAtZero_iff.mp hinv
  have hg_ball : ∀ᶠ w in 𝓝 (0 : ℂ), g w ∈ Metric.ball (0 : ℂ) 1 :=
    (hg.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds h0)).continuousAt.eventually (isOpen_ball.mem_nhds (by simp [hg0_zero]))
  obtain ⟨δ₀, hδ₀, hsub⟩ := Metric.eventually_nhds_iff.mp
    (Filter.inter_mem (isOpen_ball.mem_nhds h0) (Filter.inter_mem hg_ball hfg_ev))
  let δ : ℝ := min (1 / 2) (δ₀ / 2); have hδ : 0 < δ := lt_min (by norm_num) (half_pos hδ₀)
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (pow_pos hδ m))] with v hv
  obtain ⟨w, hwδ, rfl⟩ := exists_pow_eq_of_mem_ball hm hδ hv
  by_cases hw0 : w = 0
  · subst hw0; simp [zero_pow (by omega : m ≠ 0), hG0, hF0]
  · obtain ⟨hwb, hgwb, hfgw⟩ :=
      hsub ((mem_ball.mp hwδ).trans ((min_le_right _ _).trans_lt (half_lt_self hδ₀)))
    have heq1 : w * G (w ^ m) = g w := hG_eq w hwb
    have heq2 : w = w * (G (w ^ m) * F (w ^ m * G (w ^ m) ^ m)) :=
      hfgw.symm.trans ((hF_eq (g w) hgwb).symm.trans (by rw [← heq1, mul_pow, mul_assoc]))
    exact mul_left_cancel₀ hw0 (heq2.symm.trans (mul_one w).symm)

private lemma deriv_two_three_eq_taylorCoeffZero {F : ℂ → ℂ} :
    deriv (deriv F) 0 = 2 * taylorCoeffZero F 2 ∧
      deriv (deriv (deriv F)) 0 = 6 * taylorCoeffZero F 3 := by
  constructor <;> {
    rw [taylorCoeffZero_def]; simp only [iteratedDeriv_succ, iteratedDeriv_zero, Nat.factorial]
    norm_num; ring }

private def localInvCoeffFormulas (m : ℕ) (f g : ℂ → ℂ) : Prop :=
  taylorCoeffZero g (m + 1) = -taylorCoeffZero f (m + 1) ∧
    taylorCoeffZero g (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * (taylorCoeffZero f (m + 1)) ^ 2 - taylorCoeffZero f (2 * m + 1) ∧
    taylorCoeffZero g (3 * m + 1) =
      -((1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) * ((3 * m + 2 : ℕ) : ℂ) *
            (taylorCoeffZero f (m + 1)) ^ 3 -
          ((3 * m + 2 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * taylorCoeffZero f (2 * m + 1) +
          taylorCoeffZero f (3 * m + 1))

private lemma global_inv_coeffs {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hg : IsMFoldSymmetricAnalytic m g)
    (hinv : IsLocalInverseAtZero f g) : localInvCoeffFormulas m f g := by
  have hm := hf.one_le
  obtain ⟨hF_diff, _, hF_coeff⟩ := reducedAnalytic_spec hf
  obtain ⟨hG_diff, _, hG_coeff⟩ := reducedAnalytic_spec hg
  set F := reducedAnalytic m f; set G := reducedAnalytic m g
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hF0 : F 0 = 1 := by simpa [hf.isNormalizedAnalytic.deriv_zero] using hF_coeff 0
  have hG0 : G 0 = 1 := by simpa [hg.isNormalizedAnalytic.deriv_zero] using hG_coeff 0
  let ψ : ℂ → ℂ := fun v ↦ G v ^ m; let φ : ℂ → ℂ := fun v ↦ v * ψ v
  have hψ_diff : DifferentiableOn ℂ ψ (Metric.ball 0 1) := hG_diff.pow m
  have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1) := differentiableOn_id.mul hψ_diff
  have hψ0 : ψ 0 = 1 := by simp [ψ, hG0]
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hrel_ev := reducedAnalytic_mul_comp_eventuallyEq_one hf hg hinv
  have hd : ∀ {H : ℂ → ℂ}, DifferentiableOn ℂ H (Metric.ball 0 1) →
      ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt H (deriv H z) z :=
    fun hH _ hz ↦ (hH.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hG1 := hG_diff.deriv isOpen_ball; have hG2 := hG1.deriv isOpen_ball
  have hF1 := hF_diff.deriv isOpen_ball; have hF2 := hF1.deriv isOpen_ball
  have hψ1 := hψ_diff.deriv isOpen_ball; have hψ2 := hψ1.deriv isOpen_ball
  have hψ_ode : ∀ v ∈ Metric.ball (0 : ℂ) 1, G v * deriv ψ v = (m : ℂ) * ψ v * deriv G v :=
    fun v hv ↦ by
      have hdψ : deriv ψ v = (m : ℂ) * G v ^ (m - 1) * deriv G v := ((hd hG_diff v hv).pow m).deriv
      have hpow : G v * G v ^ (m - 1) = G v ^ m := by rw [← pow_succ', Nat.sub_add_cancel hm]
      dsimp only [ψ]; rw [hdψ]; linear_combination (m : ℂ) * deriv G v * hpow
  have hψ'0 : deriv ψ 0 = (m : ℂ) * deriv G 0 := by simpa [hG0, hψ0] using hψ_ode 0 h0
  have hψ''0 : deriv (deriv ψ) 0 =
      ((m : ℂ) ^ 2 - (m : ℂ)) * (deriv G 0) ^ 2 + (m : ℂ) * deriv (deriv G) 0 := by
    have hev_ode : (fun v ↦ G v * deriv ψ v) =ᶠ[𝓝 (0 : ℂ)] fun v ↦ (m : ℂ) * ψ v * deriv G v :=
      Filter.eventually_of_mem (isOpen_ball.mem_nhds h0) hψ_ode
    have hEq := ((hd hG_diff 0 h0).fun_mul (hd hψ1 0 h0)).deriv.symm.trans
      (hev_ode.deriv_eq.trans (((hd hψ_diff 0 h0).const_mul (m : ℂ)).fun_mul (hd hG1 0 h0)).deriv)
    rw [hG0, hψ0, hψ'0] at hEq; linear_combination hEq
  have hφ1_ev : deriv φ =ᶠ[𝓝 (0 : ℂ)] fun v ↦ ψ v + v * deriv ψ v := by
    filter_upwards [isOpen_ball.mem_nhds h0] with v hv
    simpa [φ, one_mul] using ((hasDerivAt_id' v).fun_mul (hd hψ_diff v hv)).deriv
  have hφ2_ev : deriv (deriv φ) =ᶠ[𝓝 (0 : ℂ)] fun v ↦ 2 * deriv ψ v + v * deriv (deriv ψ) v := by
    filter_upwards [isOpen_ball.mem_nhds h0, hφ1_ev.eventuallyEq_nhds] with v hv hev
    linear_combination hev.deriv_eq.trans
      ((hd hψ_diff v hv).fun_add ((hasDerivAt_id' v).fun_mul (hd hψ1 v hv))).deriv
  have hφ'0 : deriv φ 0 = 1 := by simpa [hψ0] using hφ1_ev.self_of_nhds
  have hφ''0 : deriv (deriv φ) 0 = 2 * (m : ℂ) * deriv G 0 := by
    have h := hφ2_ev.self_of_nhds; simp only [zero_mul, add_zero, hψ'0] at h; linear_combination h
  have hφ'''0 : deriv (deriv (deriv φ)) 0 = 3 * deriv (deriv ψ) 0 := by
    have hEq := hφ2_ev.deriv_eq.trans
      (((hd hψ1 0 h0).const_mul 2).fun_add ((hasDerivAt_id' (0 : ℂ)).fun_mul (hd hψ2 0 h0))).deriv
    simp only [one_mul, zero_mul, add_zero] at hEq; linear_combination hEq
  let K : ℂ → ℂ := F ∘ φ; have hφ1 := hφ_diff.deriv isOpen_ball; have hφ2 := hφ1.deriv isOpen_ball
  have hφ_ball : ∀ᶠ v in 𝓝 (0 : ℂ), φ v ∈ Metric.ball (0 : ℂ) 1 :=
    (hd hφ_diff 0 h0).continuousAt.eventually (isOpen_ball.mem_nhds (by simp [hφ0]))
  have hK1_ev : deriv K =ᶠ[𝓝 (0 : ℂ)] fun v ↦ deriv F (φ v) * deriv φ v := by
    filter_upwards [isOpen_ball.mem_nhds h0, hφ_ball] with v hv hφv
    exact ((hd hF_diff _ hφv).comp v (hd hφ_diff v hv)).deriv
  have hK2_ev : deriv (deriv K) =ᶠ[𝓝 (0 : ℂ)]
      fun v ↦ deriv (deriv F) (φ v) * (deriv φ v) ^ 2 + deriv F (φ v) * deriv (deriv φ) v := by
    filter_upwards [isOpen_ball.mem_nhds h0, hφ_ball, hK1_ev.eventuallyEq_nhds] with v hv hφv hev
    have hEq := hev.deriv_eq.trans
      (((hd hF1 _ hφv).comp v (hd hφ_diff v hv)).mul (hd hφ1 v hv)).deriv
    dsimp only [Function.comp_apply] at hEq; linear_combination hEq
  have hK0 : K 0 = 1 := by simp [K, hφ0, hF0]
  have hK'0 : deriv K 0 = deriv F 0 := by
    have h := hK1_ev.self_of_nhds; dsimp only at h; rwa [hφ0, hφ'0, mul_one] at h
  have hK''0 : deriv (deriv K) 0 = deriv (deriv F) 0 + 2 * (m : ℂ) * deriv F 0 * deriv G 0 := by
    have h := hK2_ev.self_of_nhds; dsimp only at h; rw [hφ0, hφ'0, hφ''0] at h; linear_combination h
  have hK'''0 : deriv (deriv (deriv K)) 0 = deriv (deriv (deriv F)) 0 +
      6 * (m : ℂ) * deriv (deriv F) 0 * deriv G 0 + 3 * deriv F 0 * deriv (deriv ψ) 0 := by
    have ht1 := ((hφ0.symm ▸ hd hF2 0 h0).comp 0 (hd hφ_diff 0 h0)).mul ((hd hφ1 0 h0).pow 2)
    have ht2 := ((hφ0.symm ▸ hd hF1 0 h0).comp 0 (hd hφ_diff 0 h0)).mul (hd hφ2 0 h0)
    have hEq := hK2_ev.deriv_eq.trans (ht1.add ht2).deriv
    simp only [Function.comp_apply, Pi.pow_apply, hφ0, hφ'0, hφ''0, hφ'''0, one_pow, mul_one,
      Nat.cast_ofNat] at hEq; linear_combination hEq
  have hK_an : AnalyticAt ℂ K 0 := (hF_diff.analyticAt (isOpen_ball.mem_nhds (by simp [hφ0]))).comp
    (hφ_diff.analyticAt (isOpen_ball.mem_nhds h0))
  have hH1_ev : (fun v ↦ deriv G v * K v + G v * deriv K v) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hK_an.eventually_analyticAt, hrel_ev.eventuallyEq_nhds]
      with v hv hKa hev
    exact ((hd hG_diff v hv).fun_mul hKa.differentiableAt.hasDerivAt).deriv.symm.trans
      (hev.deriv_eq.trans (deriv_const v (1 : ℂ)))
  have hH2_ev : (fun v ↦ deriv (deriv G) v * K v + 2 * deriv G v * deriv K v +
      G v * deriv (deriv K) v) =ᶠ[𝓝 (0 : ℂ)] fun _ ↦ 0 := by
    filter_upwards [isOpen_ball.mem_nhds h0, hK_an.eventually_analyticAt, hH1_ev.eventuallyEq_nhds]
      with v hv hKa hev
    have hL := ((hd hG1 v hv).fun_mul hKa.differentiableAt.hasDerivAt).fun_add
      ((hd hG_diff v hv).fun_mul hKa.deriv.differentiableAt.hasDerivAt)
    linear_combination hL.deriv.symm.trans (hev.deriv_eq.trans (deriv_const v (0 : ℂ)))
  have hb1_raw : deriv G 0 = -deriv F 0 := by
    have h := hH1_ev.self_of_nhds; dsimp only at h
    rw [hK0, hG0, hK'0, mul_one, one_mul] at h; linear_combination h
  have hb2_raw : deriv (deriv G) 0 = 2 * ((m : ℂ) + 1) * (deriv F 0) ^ 2 - deriv (deriv F) 0 := by
    have h := hH2_ev.self_of_nhds; dsimp only at h
    rw [hK0, hG0, hK'0, hK''0, hb1_raw] at h; linear_combination h
  have hb3_raw : deriv (deriv (deriv G)) 0 + 3 * deriv (deriv G) 0 * deriv K 0 +
      3 * deriv G 0 * deriv (deriv K) 0 + deriv (deriv (deriv K)) 0 = 0 := by
    have ht1 := (hd hG2 0 h0).fun_mul hK_an.differentiableAt.hasDerivAt
    have ht2 := ((hd hG1 0 h0).const_mul 2).fun_mul hK_an.deriv.differentiableAt.hasDerivAt
    have ht3 := (hd hG_diff 0 h0).fun_mul hK_an.deriv.deriv.differentiableAt.hasDerivAt
    have hEq := ((ht1.fun_add ht2).fun_add ht3).deriv.symm.trans
      (hH2_ev.deriv_eq.trans (deriv_const (0 : ℂ) (0 : ℂ)))
    simp only [hK0, hG0, mul_one, one_mul] at hEq; linear_combination hEq
  set a₁ := taylorCoeffZero f (m + 1); set a₂ := taylorCoeffZero f (2 * m + 1)
  set a₃ := taylorCoeffZero f (3 * m + 1); set b₁ := taylorCoeffZero g (m + 1)
  set b₂ := taylorCoeffZero g (2 * m + 1); set b₃ := taylorCoeffZero g (3 * m + 1)
  have ha1 : deriv F 0 = a₁ := by simpa [a₁] using hF_coeff 1
  have hb1_c : deriv G 0 = b₁ := by simpa [b₁] using hG_coeff 1
  have ha2 : deriv (deriv F) 0 = 2 * a₂ := by
    rw [deriv_two_three_eq_taylorCoeffZero.1, hF_coeff 2]; dsimp [a₂]; rw [mul_comm m 2]
  have hb2_c : deriv (deriv G) 0 = 2 * b₂ := by
    rw [deriv_two_three_eq_taylorCoeffZero.1, hG_coeff 2]; dsimp [b₂]; rw [mul_comm m 2]
  have ha3 : deriv (deriv (deriv F)) 0 = 6 * a₃ := by
    rw [deriv_two_three_eq_taylorCoeffZero.2, hF_coeff 3]; dsimp [a₃]; rw [mul_comm m 3]
  have hb3_c : deriv (deriv (deriv G)) 0 = 6 * b₃ := by
    rw [deriv_two_three_eq_taylorCoeffZero.2, hG_coeff 3]; dsimp [b₃]; rw [mul_comm m 3]
  have res1 : b₁ = -a₁ := by rw [← hb1_c, ← ha1]; exact hb1_raw
  have res2 : b₂ = ((m + 1 : ℕ) : ℂ) * a₁ ^ 2 - a₂ := by
    rw [hb2_c, ha1, ha2] at hb2_raw; push_cast; linear_combination hb2_raw / 2
  refine ⟨res1, res2, ?_⟩
  rw [hb3_c, hb2_c, hb1_c, hK'0, hK''0, hK'''0, hψ''0, ha1, ha2, ha3, hb1_c, hb2_c, res1,
    res2] at hb3_raw; push_cast at hb3_raw ⊢; linear_combination hb3_raw / 6

private lemma rescaled_taylorCoeffZero {h : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball 0 r)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ (r : ℂ)⁻¹ * h ((r : ℂ) * z)) (n + 1) =
      (r : ℂ) ^ n * taylorCoeffZero h (n + 1) := by
  have hr_ne : (r : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hr.ne'
  have hball : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 r) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hz hr).trans_eq (mul_one r)
  let H : ℂ → ℂ := fun z ↦ h ((r : ℂ) * z)
  have hsum_H : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((r : ℂ) ^ k * taylorCoeffZero h k) * z ^ k) (H z) := fun z hz ↦
    (_root_.Complex.hasSum_taylorSeries_on_ball hh (hball hz)).congr_fun fun _ ↦ by
      simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, mul_pow, div_eq_inv_mul]; ring
  have hsum_scaled : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((r : ℂ)⁻¹ * ((r : ℂ) ^ k * taylorCoeffZero h k)) * z ^ k)
        ((r : ℂ)⁻¹ * H z) := fun z hz ↦ ((hsum_H z hz).mul_left (r : ℂ)⁻¹).congr_fun fun _ ↦ by ring
  rw [taylorCoeffZero_eq_of_hasSum_on_ball hsum_scaled (n + 1), pow_succ]; field_simp [hr_ne]

private def localInvSummary (m : ℕ) (f g : ℂ → ℂ) : Prop :=
  (∀ n : ℕ, (∀ k : ℕ, n ≠ m * k + 1) → taylorCoeffZero g n = 0) ∧
    localInvCoeffFormulas m f g

private lemma local_inv_coeffs {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    localInvSummary m f g := by
  have hm := hf.one_le; have hf_norm := hf.isNormalizedAnalytic
  have hf_an := hf_norm.differentiableOn.analyticAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hd : deriv f 0 ≠ 0 := by rw [hf_norm.deriv_zero]; exact one_ne_zero
  let g₀ : ℂ → ℂ := hf_an.hasStrictDerivAt.localInverse f (deriv f 0) 0 hd
  have hg₀_an : AnalyticAt ℂ g₀ 0 := by
    have := hf_an.analyticAt_localInverse hd; rwa [hf_norm.map_zero] at this
  have hg₀_inv : IsLocalInverseAtZero f g₀ := by
    refine isLocalInverseAtZero_iff.mpr ⟨hg₀_an.differentiableAt, ?_, ?_⟩
    · simpa [g₀, HasStrictDerivAt.localInverse, hf_norm.map_zero] using
        HasStrictFDerivAt.localInverse_apply_image
          (hf_an.hasStrictDerivAt.hasStrictFDerivAt_equiv hd)
    · have := hf_an.hasStrictDerivAt.eventually_right_inverse hd; rwa [hf_norm.map_zero] at this
  have hev_gg₀ := hf_norm.eq_eventuallyEq_of_isLocalInverseAtZero hinv hg₀_inv
  obtain ⟨r₀, hr₀, hball_g₀⟩ := Metric.eventually_nhds_iff.mp hg₀_an.eventually_analyticAt
  let r : ℝ := min (1 / 2) (r₀ / 2); have hr : 0 < r := lt_min (by norm_num) (half_pos hr₀)
  have hr1 : r < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hr_ne : (r : ℂ) ≠ 0 := _root_.Complex.ofReal_ne_zero.mpr hr.ne'
  have hg₀_diff_r : DifferentiableOn ℂ g₀ (Metric.ball 0 r) := fun _ hz ↦
    (hball_g₀ ((mem_ball.mp hz).trans
      ((min_le_right _ _).trans_lt (half_lt_self hr₀)))).differentiableAt.differentiableWithinAt
  have hf_diff_r := hf_norm.differentiableOn.mono (ball_subset_ball hr1.le)
  let fr : ℂ → ℂ := fun z ↦ (r : ℂ)⁻¹ * f ((r : ℂ) * z)
  let gr : ℂ → ℂ := fun w ↦ (r : ℂ)⁻¹ * g₀ ((r : ℂ) * w)
  have hrmap : Set.MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (Metric.ball 0 1) (Metric.ball 0 r) :=
    fun z hz ↦ by
      rw [mem_ball_zero_iff] at hz ⊢; rw [norm_mul, norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_lt_mul_of_pos_left hz hr).trans_eq (mul_one r)
  have hfr_symm : IsMFoldSymmetricAnalytic m fr := by
    obtain ⟨_, hf_rot⟩ := (isMFoldSymmetricAnalytic_iff_rotational hm).mp hf
    have hfr_diff : DifferentiableOn ℂ fr (ball 0 1) := (differentiableOn_const (r : ℂ)⁻¹).mul
      (hf_diff_r.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hrmap)
    have hfr_d0 : deriv fr 0 = 1 := by
      have hf_d0 : HasDerivAt f 1 ((r : ℂ) * 0) := by
        simpa [hf_norm.deriv_zero] using (hf_norm.differentiableOn.differentiableAt
          (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
      simpa [fr, Function.comp_def, hr_ne] using ((hf_d0.comp (0 : ℂ)
        ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ))).const_mul (r : ℂ)⁻¹).deriv
    refine (isMFoldSymmetricAnalytic_iff_rotational hm).mpr
      ⟨isNormalizedAnalytic_iff.mpr ⟨hfr_diff, by simp [fr, hf_norm.map_zero], hfr_d0⟩,
        fun ζ hζ z hz ↦ ?_⟩
    dsimp [fr]; rw [show (r : ℂ) * (ζ * z) = ζ * ((r : ℂ) * z) by ring,
      hf_rot ζ hζ ((r : ℂ) * z) (ball_subset_ball hr1.le (hrmap hz))]; ring
  have hgr_diff : DifferentiableOn ℂ gr (ball 0 1) := (differentiableOn_const (r : ℂ)⁻¹).mul
    (hg₀_diff_r.comp ((differentiableOn_const (r : ℂ)).mul differentiableOn_id) hrmap)
  have hinv_r : IsLocalInverseAtZero fr gr := by
    obtain ⟨_, hg₀_0, hfg₀_ev⟩ := isLocalInverseAtZero_iff.mp hg₀_inv
    refine isLocalInverseAtZero_iff.mpr ⟨?_, by simp [gr, hg₀_0], ?_⟩
    · exact ((hg₀_diff_r.differentiableAt (isOpen_ball.mem_nhds (by simp [hr]))).comp 0
        (differentiableAt_id.const_mul (r : ℂ))).const_mul (r : ℂ)⁻¹
    · have htend : Tendsto (fun w : ℂ ↦ (r : ℂ) * w) (𝓝 0) (𝓝 0) := by
        simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (r : ℂ)).continuousAt.tendsto
      filter_upwards [htend.eventually hfg₀_ev] with w hw
      simp only [Function.comp_apply, id_eq] at hw ⊢
      dsimp [fr, gr]; rw [mul_inv_cancel_left₀ hr_ne, hw, inv_mul_cancel_left₀ hr_ne]
  have hgr_symm : IsMFoldSymmetricAnalytic m gr :=
    hfr_symm.of_isLocalInverseAtZero hgr_diff hinv_r
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rcases n with _ | d
    · simp [(isLocalInverseAtZero_iff.mp hinv).2.1]
    · rw [taylorCoeffZero_congr_nhds hev_gg₀ (d + 1)]
      have h0 := hgr_symm.taylorCoeffZero_eq_zero hn
      rw [rescaled_taylorCoeffZero hr hg₀_diff_r d] at h0
      exact mul_left_cancel₀ (pow_ne_zero d hr_ne) (by simpa using h0)
  · rw [localInvCoeffFormulas, taylorCoeffZero_congr_nhds hev_gg₀ (m + 1),
      taylorCoeffZero_congr_nhds hev_gg₀ (2 * m + 1),
      taylorCoeffZero_congr_nhds hev_gg₀ (3 * m + 1)]
    obtain ⟨hc1, hc2, hc3⟩ := global_inv_coeffs hfr_symm hgr_symm hinv_r
    rw [rescaled_taylorCoeffZero hr hg₀_diff_r m, rescaled_taylorCoeffZero hr hf_diff_r m] at hc1
    rw [rescaled_taylorCoeffZero hr hg₀_diff_r (2 * m), rescaled_taylorCoeffZero hr hf_diff_r m,
      rescaled_taylorCoeffZero hr hf_diff_r (2 * m)] at hc2
    rw [rescaled_taylorCoeffZero hr hg₀_diff_r (3 * m), rescaled_taylorCoeffZero hr hf_diff_r m,
      rescaled_taylorCoeffZero hr hf_diff_r (2 * m),
      rescaled_taylorCoeffZero hr hf_diff_r (3 * m)] at hc3
    refine ⟨mul_left_cancel₀ (pow_ne_zero m hr_ne) (by linear_combination hc1),
      mul_left_cancel₀ (pow_ne_zero (2 * m) hr_ne) (by
        have hpow2 : ((r : ℂ) ^ m) ^ 2 = (r : ℂ) ^ (2 * m) := by rw [← pow_mul, mul_comm]
        linear_combination hc2 + ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) ^ 2 * hpow2),
      mul_left_cancel₀ (pow_ne_zero (3 * m) hr_ne) (by
        have hpow3 : ((r : ℂ) ^ m) ^ 3 = (r : ℂ) ^ (3 * m) := by rw [← pow_mul, mul_comm]
        have hpow12 : (r : ℂ) ^ m * (r : ℂ) ^ (2 * m) = (r : ℂ) ^ (3 * m) := by
          rw [← pow_add]; congr 1; omega
        linear_combination hc3 - (1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) * ((3 * m + 2 : ℕ) : ℂ) *
            taylorCoeffZero f (m + 1) ^ 3 * hpow3 +
          ((3 * m + 2 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) *
            taylorCoeffZero f (2 * m + 1) * hpow12)⟩

/-- Vanishing of off-progression Taylor coefficients `b_n = 0` ($n \not\equiv 1 \pmod m$) for
any local holomorphic inverse `g` of `f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_of_forall_ne {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) {n : ℕ}
    (hn : ∀ k : ℕ, n ≠ m * k + 1) : taylorCoeffZero g n = 0 :=
  (local_inv_coeffs hf hinv).1 n hn

/-- First Taylor coefficient $b_1 = 1$ for any local holomorphic inverse `g` of
`f ∈ IsMFoldSymmetricAnalytic m`. -/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    taylorCoeffZero g 1 = 1 := by
  rw [taylorCoeffZero_one, hf.isNormalizedAnalytic.deriv_localInv_zero hinv]

/-- First nontrivial $m$-fold inverse Taylor coefficient $b_{m+1} = -a_{m+1}$. -/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    taylorCoeffZero g (m + 1) = -taylorCoeffZero f (m + 1) := (local_inv_coeffs hf hinv).2.1

/-- Second nontrivial $m$-fold inverse Taylor coefficient $b_{2m+1} = (m + 1) a_{m+1}^2 - a_{2m+1}$.
-/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_two_mul_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    taylorCoeffZero g (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * (taylorCoeffZero f (m + 1)) ^ 2 - taylorCoeffZero f (2 * m + 1) :=
  (local_inv_coeffs hf hinv).2.2.1

/-- Third nontrivial $m$-fold inverse Taylor coefficient
$b_{3m+1} = -\bigl(\frac{1}{2}(m+1)(3m+2) a_{m+1}^3 - (3m+2) a_{m+1} a_{2m+1} + a_{3m+1}\bigr)$.
-/
theorem IsMFoldSymmetricAnalytic.taylorCoeffZero_localInv_three_mul_add_one {m : ℕ} {f g : ℂ → ℂ}
    (hf : IsMFoldSymmetricAnalytic m f) (hinv : IsLocalInverseAtZero f g) :
    taylorCoeffZero g (3 * m + 1) =
      -((1 / 2 : ℂ) * ((m + 1 : ℕ) : ℂ) * ((3 * m + 2 : ℕ) : ℂ) *
            (taylorCoeffZero f (m + 1)) ^ 3 -
          ((3 * m + 2 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * taylorCoeffZero f (2 * m + 1) +
          taylorCoeffZero f (3 * m + 1)) := (local_inv_coeffs hf hinv).2.2.2
end LocalInverse

/-! ### Section 4: Root-pullback construction $(f(z^m))^{1/m}$ and $m$-fold binomial family -/

section PullbackAndBinomial

/-- Canonical $m$-th root pullback $z \mapsto (f(z^m))^{1/m}$ of `f : ℂ → ℂ` (realized via
`IsSchlicht.exists_holomorphic_half_log_dslope` when `IsSchlicht f`, and defaulting to `id`). -/
noncomputable def mFoldPullback (m : ℕ) (f : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical exact if hf : IsSchlicht f then
    z * _root_.Complex.exp ((2 / (m : ℂ)) * hf.exists_holomorphic_half_log_dslope.choose (z ^ m))
  else z

/-- Definitional formula for `PaperLib.Complex.mFoldPullback`. -/
theorem mFoldPullback_def (m : ℕ) (f : ℂ → ℂ) (z : ℂ) :
    mFoldPullback m f z = @dite ℂ (IsSchlicht f) (Classical.propDecidable (IsSchlicht f))
      (fun hf ↦
        z * _root_.Complex.exp
          ((2 / (m : ℂ)) * hf.exists_holomorphic_half_log_dslope.choose (z ^ m)))
      (fun _ ↦ z) := by rw [mFoldPullback]

/-- Evaluation of `PaperLib.Complex.mFoldPullback m f` when `IsSchlicht f`. -/
theorem mFoldPullback_of_isSchlicht (m : ℕ) {f : ℂ → ℂ} (hf : IsSchlicht f) (z : ℂ) :
    mFoldPullback m f z =
      z * _root_.Complex.exp
        ((2 / (m : ℂ)) * hf.exists_holomorphic_half_log_dslope.choose (z ^ m)) := by
  rw [mFoldPullback]; split_ifs; rfl

/-- For `1 ≤ m` and `f ∈ IsSchlicht`, `(mFoldPullback m f z) ^ m = f (z ^ m)` on `ball 0 1`. -/
theorem mFoldPullback_pow {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ} (hf : IsSchlicht f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : (mFoldPullback m f z) ^ m = f (z ^ m) := by
  obtain ⟨_, _, hL_exp, _⟩ := hf.exists_holomorphic_half_log_dslope.choose_spec
  set L := hf.exists_holomorphic_half_log_dslope.choose
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mFoldPullback_of_isSchlicht m hf z, mul_pow, ← _root_.Complex.exp_nat_mul,
    show (m : ℂ) * ((2 / (m : ℂ)) * L (z ^ m)) = 2 * L (z ^ m) by field_simp [hm_ne],
    hL_exp (z ^ m) (pow_mem_ball_zero_one hm hz), ← hf.isNormalizedAnalytic.eq_mul_dslope (z ^ m)]

/-- **Root-pullback construction in $\mathcal{S}^{(m)}$.** For `1 ≤ m` and `f ∈ IsSchlicht`,
`PaperLib.Complex.mFoldPullback m f` belongs to `PaperLib.Complex.IsMFoldSymmetricSchlicht m`. -/
theorem isMFoldSymmetricSchlicht_mFoldPullback {m : ℕ} (hm : 1 ≤ m) {f : ℂ → ℂ}
    (hf : IsSchlicht f) : IsMFoldSymmetricSchlicht m (mFoldPullback m f) := by
  obtain ⟨hL_diff, hL0, _, _⟩ := hf.exists_holomorphic_half_log_dslope.choose_spec
  let ψ : ℂ → ℂ := fun z ↦
    _root_.Complex.exp ((2 / (m : ℂ)) * hf.exists_holomorphic_half_log_dslope.choose (z ^ m))
  have hg_eq : mFoldPullback m f = fun z ↦ z * ψ z := funext (mFoldPullback_of_isSchlicht m hf)
  have hψ_diff : DifferentiableOn ℂ ψ (ball 0 1) := ((differentiableOn_const (2 / (m : ℂ))).mul
    (hL_diff.comp (differentiableOn_id.pow m) fun _ hz ↦ pow_mem_ball_zero_one hm hz)).cexp
  have hg_diff : DifferentiableOn ℂ (mFoldPullback m f) (ball 0 1) := by
    rw [hg_eq]; exact differentiableOn_id.mul hψ_diff
  have hg_d0 : deriv (mFoldPullback m f) 0 = 1 := by
    rw [hg_eq]; simpa [ψ, zero_pow (by omega : m ≠ 0), hL0] using ((hasDerivAt_id' (0 : ℂ)).fun_mul
      (hψ_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt).deriv
  have hg_norm := isNormalizedAnalytic_iff.mpr ⟨hg_diff, by simp [hg_eq], hg_d0⟩
  have hg_symm := (isMFoldSymmetricAnalytic_iff_rotational hm).mpr ⟨hg_norm, fun ζ hζ z _ ↦ by
    simp only [mFoldPullback_of_isSchlicht m hf, mul_pow, hζ, one_mul]; ring⟩
  have hg_inj : Set.InjOn (mFoldPullback m f) (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hpow : z₁ ^ m = z₂ ^ m := hf.injOn (pow_mem_ball_zero_one hm hz₁)
      (pow_mem_ball_zero_one hm hz₂)
      (by rw [← mFoldPullback_pow hm hf hz₁, ← mFoldPullback_pow hm hf hz₂, heq])
    rw [mFoldPullback_of_isSchlicht m hf z₁, mFoldPullback_of_isSchlicht m hf z₂, hpow] at heq
    exact mul_right_cancel₀ (_root_.Complex.exp_ne_zero _) heq
  exact ⟨hg_symm, isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hg_norm, hg_inj⟩⟩

/-- **Uniqueness of the normalized $m$-th root pullback.** For `1 ≤ m` and `f ∈ IsSchlicht`, any
`h : ℂ → ℂ` complex differentiable on `Metric.ball (0 : ℂ) 1` with `deriv h 0 = 1` and
`(h z) ^ m = f (z ^ m)` on `Metric.ball (0 : ℂ) 1` agrees with
`PaperLib.Complex.mFoldPullback m f` on `Metric.ball (0 : ℂ) 1`. -/
theorem eqOn_mFoldPullback_of_pow_eq {m : ℕ} (hm : 1 ≤ m) {f h : ℂ → ℂ} (hf : IsSchlicht f)
    (hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1)) (hh_deriv : deriv h 0 = 1)
    (hpow : ∀ z ∈ Metric.ball (0 : ℂ) 1, (h z) ^ m = f (z ^ m)) :
    Set.EqOn h (mFoldPullback m f) (Metric.ball 0 1) := by
  have hm_ne : m ≠ 0 := by omega
  have hh0 : h 0 = 0 := by
    by_contra h0
    exact pow_ne_zero m h0 (by
      simpa [zero_pow hm_ne, hf.map_zero] using hpow 0 (mem_ball_self one_pos))
  have hh : IsNormalizedAnalytic h := isNormalizedAnalytic_iff.mpr ⟨hh_diff, hh0, hh_deriv⟩
  set g := mFoldPullback m f
  have hg_norm : IsNormalizedAnalytic g :=
    (isMFoldSymmetricSchlicht_mFoldPullback hm hf).isSchlicht.isNormalizedAnalytic
  have hds_g_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope g 0 z ≠ 0 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [hg_norm.dslope_zero]; exact one_ne_zero
    · rw [hg_norm.dslope_eq_div hz0]; dsimp only [g]
      rw [mFoldPullback_of_isSchlicht m hf z, mul_div_cancel_left₀ _ hz0]
      exact _root_.Complex.exp_ne_zero _
  let q : ℂ → ℂ := fun z ↦ dslope h 0 z / dslope g 0 z
  have hq_diff : DifferentiableOn ℂ q (ball 0 1) :=
    hh.differentiableOn_dslope.div hg_norm.differentiableOn_dslope hds_g_ne
  have hq0 : q 0 = 1 := by dsimp [q]; rw [hh.dslope_zero, hg_norm.dslope_zero, div_one]
  have hq_pow : ∀ z ∈ Metric.ball (0 : ℂ) 1, q z ^ m = 1 := fun z hz ↦ by
    by_cases hz0 : z = 0
    · subst hz0; simp [hq0]
    · have h1 : h z ^ m = g z ^ m := (hpow z hz).trans (mFoldPullback_pow hm hf hz).symm
      rw [hh.eq_mul_dslope z, hg_norm.eq_mul_dslope z, mul_pow, mul_pow] at h1
      dsimp [q]; rw [div_pow, mul_left_cancel₀ (pow_ne_zero m hz0) h1,
        div_self (pow_ne_zero m (hds_g_ne z hz))]
  have hq_deriv : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv q z = 0 := fun z hz ↦ by
    have hd1 : HasDerivAt (fun w ↦ q w ^ m) ((m : ℂ) * q z ^ (m - 1) * deriv q z) z :=
      ((hq_diff.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).pow m
    have hd2 := (hasDerivAt_const z (1 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hq_pow)
    have hmul : (m : ℂ) * q z ^ m * deriv q z = 0 := by
      have h := congrArg (fun x ↦ q z * x) (hd1.unique hd2)
      rwa [mul_zero, ← mul_assoc, ← mul_assoc, mul_comm (q z) (m : ℂ), mul_assoc (m : ℂ),
        ← pow_succ', Nat.sub_add_cancel hm] at h
    rw [hq_pow z hz, mul_one, mul_eq_zero] at hmul
    exact hmul.resolve_left (Nat.cast_ne_zero.mpr (by omega))
  intro z hz
  have hqz : q z = 1 := (isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 1).isPreconnected
    hq_diff hq_deriv hz (mem_ball_self one_pos)).trans hq0
  rw [hh.eq_mul_dslope z, (div_eq_one_iff_eq (hds_g_ne z hz)).mp hqz, ← hg_norm.eq_mul_dslope z]

/-- The $m$-fold binomial extremal function $f_{m,c}(z) = z (1 - c z^m)^{-1/m}$. -/
noncomputable def mFoldBinomialFun (m : ℕ) (c z : ℂ) : ℂ := z * (1 - c * z ^ m) ^ (-(1 / (m : ℂ)))

/-- Definitional formula for `PaperLib.Complex.mFoldBinomialFun`. -/
theorem mFoldBinomialFun_def (m : ℕ) (c : ℂ) :
    mFoldBinomialFun m c = fun z ↦ z * (1 - c * z ^ m) ^ (-(1 / (m : ℂ))) := by
  ext z; rw [mFoldBinomialFun]

/-- Evaluation formula for `PaperLib.Complex.mFoldBinomialFun`. -/
@[grind =] theorem mFoldBinomialFun_apply (m : ℕ) (c z : ℂ) :
    mFoldBinomialFun m c z = z * (1 - c * z ^ m) ^ (-(1 / (m : ℂ))) := by rw [mFoldBinomialFun]

private lemma mul_pow_mem_ball_of_norm_le_one {m : ℕ} (hm : 1 ≤ m) {c z : ℂ} (hc : ‖c‖ ≤ 1)
    (hz : z ∈ ball (0 : ℂ) 1) : c * z ^ m ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt
    (mem_ball_zero_iff.mp (pow_mem_ball_zero_one hm hz))

private lemma cpow_neg_one_div_pow {m : ℕ} (hm : 1 ≤ m) {u : ℂ} (hu : u ≠ 0) :
    (u ^ (-(1 / (m : ℂ)))) ^ m = u⁻¹ := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [_root_.Complex.cpow_def_of_ne_zero hu, ← _root_.Complex.exp_nat_mul,
    show (m : ℂ) * (_root_.Complex.log u * -(1 / (m : ℂ))) = -_root_.Complex.log u by
      field_simp [hm_ne],
    _root_.Complex.exp_neg, _root_.Complex.exp_log hu]

/-- Power identity `mFoldBinomialFun m c z ^ m = z ^ m / (1 - c * z ^ m)` for `1 ≤ m`,
`‖c‖ ≤ 1`, and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem mFoldBinomialFun_pow {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mFoldBinomialFun m c z ^ m = z ^ m / (1 - c * z ^ m) := by
  have hne : 1 - c * z ^ m ≠ 0 := (isUnit_one_sub_of_norm_lt_one
    (mem_ball_zero_iff.mp (mul_pow_mem_ball_of_norm_le_one hm hc hz))).ne_zero
  rw [mFoldBinomialFun_apply, mul_pow, cpow_neg_one_div_pow hm hne, div_eq_mul_inv]

/-- Convergent $m$-gap binomial Taylor series of `mFoldBinomialFun m c` on `Metric.ball (0 : ℂ) 1`
for `1 ≤ m` and `‖c‖ ≤ 1`. -/
theorem hasSum_mFoldBinomialFun {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : HasSum (fun k : ℕ ↦
      ((((ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ) : ℝ) : ℂ) * c ^ k) *
        z ^ (m * k + 1)) (mFoldBinomialFun m c z) := by
  have hs := hasSum_one_sub_cpow_neg_ofReal (1 / (m : ℝ))
    (mul_pow_mem_ball_of_norm_le_one hm hc hz)
  rw [show -(((1 / (m : ℝ) : ℝ) : ℂ)) = -(1 / (m : ℂ)) by push_cast; rfl] at hs
  rw [mFoldBinomialFun_apply]
  exact (hs.mul_left z).congr_fun fun _ ↦ by rw [mul_pow, ← pow_mul, pow_succ]; ring

/-- General $m$-gap Taylor coefficient formula
`taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1) = ((1 / m)_k / k!) * c ^ k` for `1 ≤ m` and
`‖c‖ ≤ 1`. -/
theorem taylorCoeffZero_mFoldBinomialFun_mul_add_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    (hc : ‖c‖ ≤ 1) (k : ℕ) : taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1) =
      (((ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ) : ℝ) : ℂ) * c ^ k := by
  obtain ⟨_, _, hcoeff⟩ :=
    hasSum_full_of_hasSum_gap hm (fun _ hz ↦ hasSum_mFoldBinomialFun hm hc hz)
  rw [hcoeff (m * k + 1)]; dsimp only; rw [ite_eq_left ⟨by omega, ⟨k, by omega⟩⟩]
  simp [Nat.mul_div_right k (by omega : 0 < m)]

/-- **Membership of the $m$-fold binomial family in $\mathcal{S}^{(m)}$.** -/
theorem isMFoldSymmetricSchlicht_mFoldBinomialFun {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsMFoldSymmetricSchlicht m (mFoldBinomialFun m c) := by
  obtain ⟨_, hdiff, hcoeff⟩ :=
    hasSum_full_of_hasSum_gap hm (fun _ hz ↦ hasSum_mFoldBinomialFun hm hc hz)
  have hnorm : IsNormalizedAnalytic (mFoldBinomialFun m c) := by
    refine isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [mFoldBinomialFun_apply], ?_⟩
    rw [← taylorCoeffZero_one]
    simpa using taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc 0
  have hsymm : IsMFoldSymmetricAnalytic m (mFoldBinomialFun m c) := ⟨hm, hnorm, fun n hn ↦ by
    rw [hcoeff n]; simp [show ¬ (1 ≤ n ∧ m ∣ (n - 1)) from fun ⟨_, k, _⟩ ↦ hn k (by omega)]⟩
  have hinj : Set.InjOn (mFoldBinomialFun m c) (ball 0 1) := fun z₁ hz₁ z₂ hz₂ heq ↦ by
    have hne₁ := (isUnit_one_sub_of_norm_lt_one
      (mem_ball_zero_iff.mp (mul_pow_mem_ball_of_norm_le_one hm hc hz₁))).ne_zero
    have hne₂ := (isUnit_one_sub_of_norm_lt_one
      (mem_ball_zero_iff.mp (mul_pow_mem_ball_of_norm_le_one hm hc hz₂))).ne_zero
    have hpow_eq := congrArg (fun w : ℂ ↦ w ^ m) heq
    rw [mFoldBinomialFun_pow hm hc hz₁, mFoldBinomialFun_pow hm hc hz₂,
      div_eq_div_iff hne₁ hne₂] at hpow_eq
    have hzm : z₁ ^ m = z₂ ^ m := by linear_combination hpow_eq
    rw [mFoldBinomialFun_apply, mFoldBinomialFun_apply, hzm] at heq
    exact mul_right_cancel₀ (fun h0 ↦ by
      have h1 := inv_ne_zero hne₂
      rw [← cpow_neg_one_div_pow hm hne₂, h0, zero_pow (by omega)] at h1; exact h1 rfl) heq
  exact ⟨hsymm, isSchlicht_iff_isNormalizedAnalytic_and_injOn.mpr ⟨hnorm, hinj⟩⟩

/-- **Explicit local inverse of `mFoldBinomialFun`:** `mFoldBinomialFun m (-c)` at `0`. -/
theorem isLocalInverseAtZero_mFoldBinomialFun {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    IsLocalInverseAtZero (mFoldBinomialFun m c) (mFoldBinomialFun m (-c)) := by
  have hg_diff : DifferentiableAt ℂ (mFoldBinomialFun m (-c)) 0 :=
    (isMFoldSymmetricSchlicht_mFoldBinomialFun hm
      (by simpa using hc)).isSchlicht.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  refine isLocalInverseAtZero_iff.mpr ⟨hg_diff, by simp [mFoldBinomialFun_apply], ?_⟩
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self one_pos)] with w hw
  simp only [Function.comp_apply, id_eq]; let u : ℂ := 1 + c * w ^ m
  have hnorm_lt : ‖c * w ^ m‖ < 1 := mem_ball_zero_iff.mp (mul_pow_mem_ball_of_norm_le_one hm hc hw)
  have hu_re : 0 < u.re := by
    have hle : -(c * w ^ m).re ≤ ‖c * w ^ m‖ :=
      (neg_le_abs _).trans (_root_.Complex.abs_re_le_norm _)
    change 0 < (1 + c * w ^ m).re; rw [add_re, one_re]; linarith
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, zero_re] at hu_re; exact lt_irrefl 0 hu_re
  have harg : u.arg ≠ Real.pi := fun hpi ↦ by linarith [(_root_.Complex.arg_eq_pi_iff.mp hpi).1]
  have hgw_eq : mFoldBinomialFun m (-c) w = w * u ^ (-(1 / (m : ℂ))) := by
    rw [mFoldBinomialFun_apply]; congr 3; dsimp [u]; ring
  have hgw_pow : (mFoldBinomialFun m (-c) w) ^ m = w ^ m * u⁻¹ := by
    rw [hgw_eq, mul_pow, cpow_neg_one_div_pow hm hu_ne]
  have hcw : c * w ^ m = u - 1 := by dsimp [u]; ring
  have h1sub : 1 - c * (mFoldBinomialFun m (-c) w) ^ m = u⁻¹ := by
    rw [hgw_pow, ← mul_assoc, hcw]
    calc 1 - (u - 1) * u⁻¹ = u * u⁻¹ - (u - 1) * u⁻¹ := by rw [mul_inv_cancel₀ hu_ne]
      _ = u⁻¹ := by ring
  rw [mFoldBinomialFun_apply, h1sub, hgw_eq, mul_assoc,
    _root_.Complex.cpow_def_of_ne_zero hu_ne,
    _root_.Complex.cpow_def_of_ne_zero (inv_ne_zero hu_ne),
    _root_.Complex.log_inv u harg, ← _root_.Complex.exp_add]
  rw [show _root_.Complex.log u * -(1 / (m : ℂ)) + -_root_.Complex.log u * -(1 / (m : ℂ)) = 0 by
      ring,
    _root_.Complex.exp_zero, mul_one]

/-- First Taylor coefficient $a_1 = 1$ of `mFoldBinomialFun m c` for `1 ≤ m` and `‖c‖ ≤ 1`. -/
theorem taylorCoeffZero_mFoldBinomialFun_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    taylorCoeffZero (mFoldBinomialFun m c) 1 = 1 := by
  simpa using taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc 0

/-- First nontrivial Taylor coefficient $a_{m+1} = c / m$ of `mFoldBinomialFun m c`. -/
theorem taylorCoeffZero_mFoldBinomialFun_add_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1) :
    taylorCoeffZero (mFoldBinomialFun m c) (m + 1) = c / (m : ℂ) := by
  have h := taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc 1
  simp only [mul_one, ascPochhammer_one, Polynomial.eval_X, Nat.factorial_one, Nat.cast_one,
    div_one, ofReal_div, ofReal_one, ofReal_natCast, pow_one] at h; rw [h]; ring

/-- Second nontrivial Taylor coefficient $a_{2m+1} = \frac{(m + 1) c^2}{2 m^2}$ of
`mFoldBinomialFun m c`. -/
theorem taylorCoeffZero_mFoldBinomialFun_two_mul_add_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : taylorCoeffZero (mFoldBinomialFun m c) (2 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * c ^ 2 / (2 * (m : ℂ) ^ 2) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc 2; rw [mul_comm m 2] at h
  have hp : (ascPochhammer ℝ 2).eval (1 / (m : ℝ)) / (Nat.factorial 2 : ℝ) =
      (1 / (m : ℝ)) * (1 / (m : ℝ) + 1) / 2 := by
    rw [Nat.factorial_two, show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval,
      ascPochhammer_one, Polynomial.eval_X]; norm_num
  rw [h, hp]; push_cast; field_simp [hm_ne]; ring

/-- Third nontrivial Taylor coefficient
$a_{3m+1} = \frac{(m + 1)(2 m + 1) c^3}{6 m^3}$ of `mFoldBinomialFun m c`. -/
theorem taylorCoeffZero_mFoldBinomialFun_three_mul_add_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    (hc : ‖c‖ ≤ 1) : taylorCoeffZero (mFoldBinomialFun m c) (3 * m + 1) =
      ((m + 1 : ℕ) : ℂ) * ((2 * m + 1 : ℕ) : ℂ) * c ^ 3 / (6 * (m : ℂ) ^ 3) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc 3; rw [mul_comm m 3] at h
  have hp : (ascPochhammer ℝ 3).eval (1 / (m : ℝ)) / (Nat.factorial 3 : ℝ) =
      (1 / (m : ℝ)) * (1 / (m : ℝ) + 1) * (1 / (m : ℝ) + 2) / 6 := by
    rw [show Nat.factorial 3 = 6 by decide, show (3 : ℕ) = 2 + 1 from rfl,
      ascPochhammer_succ_eval, show (2 : ℕ) = 1 + 1 from rfl, ascPochhammer_succ_eval,
      ascPochhammer_one, Polynomial.eval_X]
    norm_num
  rw [h, hp]; push_cast; field_simp [hm_ne]; ring

private lemma ascPochhammer_one_div_le_factorial {m : ℕ} (hm : 1 ≤ m) (k : ℕ) :
    0 ≤ (ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ) ∧
      (ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ) ≤ 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m from hm)
  have ha_le : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hm) hm_pos.le
  induction k with
  | zero => simp
  | succ k ih =>
    have hfac : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hstep : (ascPochhammer ℝ (k + 1)).eval (1 / (m : ℝ)) / (((k + 1).factorial : ℕ) : ℝ) =
        ((ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ)) *
          ((1 / (m : ℝ) + (k : ℝ)) / ((k + 1 : ℕ) : ℝ)) := by
      rw [ascPochhammer_succ_eval, hfac]; ring
    have hratio_pos : 0 ≤ (1 / (m : ℝ) + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) := by positivity
    have hratio_le : (1 / (m : ℝ) + (k : ℝ)) / ((k + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    rw [hstep]; exact ⟨mul_nonneg ih.1 hratio_pos,
      (mul_le_mul ih.2 hratio_le hratio_pos zero_le_one).trans_eq (one_mul 1)⟩

/-- Exact coefficient norm identity
`‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ = ((1 / m)_k / k!) * ‖c‖ ^ k`. -/
theorem norm_taylorCoeffZero_mFoldBinomialFun_mul_add_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ}
    (hc : ‖c‖ ≤ 1) (k : ℕ) :
    ‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ =
      ((ascPochhammer ℝ k).eval (1 / (m : ℝ)) / (k.factorial : ℝ)) * ‖c‖ ^ k := by
  rw [taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc k, norm_mul, norm_pow, norm_real]
  obtain ⟨h0, _⟩ := ascPochhammer_one_div_le_factorial hm k
  rw [Real.norm_of_nonneg h0]

/-- Coefficient norm bound `‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ ≤ ‖c‖ ^ k`. -/
theorem norm_taylorCoeffZero_mFoldBinomialFun_le {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (k : ℕ) : ‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ ≤ ‖c‖ ^ k := by
  rw [norm_taylorCoeffZero_mFoldBinomialFun_mul_add_one hm hc k]
  exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg c) k)
    (ascPochhammer_one_div_le_factorial hm k).2

/-- Unit coefficient norm bound `‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ ≤ 1`. -/
theorem norm_taylorCoeffZero_mFoldBinomialFun_le_one {m : ℕ} (hm : 1 ≤ m) {c : ℂ} (hc : ‖c‖ ≤ 1)
    (k : ℕ) : ‖taylorCoeffZero (mFoldBinomialFun m c) (m * k + 1)‖ ≤ 1 :=
  (norm_taylorCoeffZero_mFoldBinomialFun_le hm hc k).trans (pow_le_one₀ (norm_nonneg c) hc)
end PullbackAndBinomial
end PaperLib.Complex
