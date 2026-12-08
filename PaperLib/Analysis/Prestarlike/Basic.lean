module

public import PaperLib.Analysis.UnivalentFunctions.Subordination
public import Mathlib.Analysis.Analytic.Binomial

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import TauCeti.Analysis.Analytic.OfScalars

/-!
# Foundations of Prestarlike and Universally Prestarlike Functions

Foundational geometric function theory on `Metric.ball (0 : ℂ) 1` and
$\mathbb{\Lambda} = \mathbb{C} \setminus [1, \infty)$: `Complex.slitPlaneOne`,
`Complex.IsNormalizedHolomorphicOn`, `Complex.taylorCoeffZero`, `Complex.hadamardProd`,
`Complex.ruscheweyhKernel`, `Complex.ruscheweyhOp`, `Complex.logDerivNormalized`,
`Complex.IsStarlikeOfOrder`, `Complex.IsPrestarlikeOfOrder`, `Complex.universalMoebius`, and
`Complex.IsUniversallyPrestarlikeOfOrder`.

## Main declarations

- `Complex.slitPlaneOne`, `Complex.IsNormalizedHolomorphicOn`, `Complex.taylorCoeffZero`,
  `Complex.hadamardProd`, `Complex.ruscheweyhKernel`, `Complex.ruscheweyhOp`.
- `Complex.ruscheweyhOp_add_one_eq`, `Complex.ruscheweyhOp_add_one_div_eq`,
  `Complex.ruscheweyhOp_integral_geometric`.
- `Complex.logDerivNormalized`, `Complex.IsStarlikeOfOrder`, `Complex.IsPrestarlikeOfOrder`,
  `Complex.universalMoebius`, `Complex.IsUniversallyPrestarlikeOfOrder`.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Nat NNReal

namespace Complex
private lemma eball_zero_one_eq_ball : Metric.eball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_ofReal (x := (0 : ℂ)) (ε := 1))

private lemma dslope_congr_on {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω) {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ Ω) : Set.EqOn (dslope f₁ 0) (dslope f₂ 0) Ω := fun z hz ↦ by
  by_cases hz0 : z = 0
  · subst hz0; rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (hΩ.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

/-- The slit-at-one domain $\mathbb{\Lambda} = \mathbb{C} \setminus [1, \infty)$. -/
def slitPlaneOne : Set ℂ := {z : ℂ | z.im ≠ 0 ∨ z.re < 1}

theorem slitPlaneOne_def : slitPlaneOne = {z : ℂ | z.im ≠ 0 ∨ z.re < 1} := rfl

@[simp, grind =] theorem mem_slitPlaneOne_iff {z : ℂ} :
    z ∈ slitPlaneOne ↔ z.im ≠ 0 ∨ z.re < 1 := Iff.rfl

/-- `1 - z` lies in `Complex.slitPlane` if and only if `z ∈ Complex.slitPlaneOne`. -/
@[simp, grind =] theorem one_sub_mem_slitPlane_iff {z : ℂ} :
    1 - z ∈ slitPlane ↔ z ∈ slitPlaneOne := by
  rw [mem_slitPlane_iff, mem_slitPlaneOne_iff]
  simp only [sub_re, one_re, sub_im, one_im, zero_sub, neg_ne_zero, sub_pos, or_comm]

/-- `Complex.slitPlaneOne` is the complement in `ℂ` of the real ray `[1, ∞)`. -/
theorem slitPlaneOne_eq_compl_Ici :
    slitPlaneOne = ((fun x : ℝ ↦ (x : ℂ)) '' Set.Ici (1 : ℝ))ᶜ := by
  ext z; simp only [mem_slitPlaneOne_iff, mem_compl_iff, mem_image, mem_Ici]
  refine ⟨fun hz ⟨x, hx, hxz⟩ ↦ ?_, fun h ↦ ?_⟩
  · subst hxz; simp only [ofReal_im, ne_eq, not_true_eq_false, ofReal_re, false_or] at hz; linarith
  · by_cases him : z.im = 0
    · exact Or.inr (lt_of_not_ge fun hge ↦ h ⟨z.re, hge, Complex.ext rfl (by simp [him])⟩)
    · exact Or.inl him

/-- `Complex.slitPlaneOne` is an open subset of `ℂ`. -/
theorem isOpen_slitPlaneOne : IsOpen slitPlaneOne := by
  rw [show slitPlaneOne = (fun z : ℂ ↦ 1 - z) ⁻¹' slitPlane from
    Set.ext fun _ ↦ one_sub_mem_slitPlane_iff.symm]
  exact isOpen_slitPlane.preimage (continuous_const.sub continuous_id)

/-- The origin `0` belongs to `Complex.slitPlaneOne`. -/
theorem zero_mem_slitPlaneOne : (0 : ℂ) ∈ slitPlaneOne := Or.inr (by norm_num)

/-- The branch point `1` does not belong to `Complex.slitPlaneOne`. -/
theorem not_mem_slitPlaneOne_one : (1 : ℂ) ∉ slitPlaneOne := by simp [mem_slitPlaneOne_iff]

/-- The open unit disc `Metric.ball (0 : ℂ) 1` is contained in `Complex.slitPlaneOne`. -/
theorem ball_zero_one_subset_slitPlaneOne : Metric.ball (0 : ℂ) 1 ⊆ slitPlaneOne :=
  fun z hz ↦ Or.inr ((re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))

/-- `Complex.slitPlaneOne` is star-convex with respect to `0`. -/
theorem starConvex_zero_slitPlaneOne : StarConvex ℝ (0 : ℂ) slitPlaneOne := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add, Complex.real_smul, mem_slitPlaneOne_iff, mul_im, ofReal_re,
    ofReal_im, zero_mul, add_zero, mul_re, sub_zero]
  rcases eq_or_lt_of_le hb with rfl | hbpos
  · exact Or.inr (by norm_num)
  · exact hz.imp (mul_ne_zero hbpos.ne') fun _ ↦ by nlinarith

/-- `Complex.slitPlaneOne` is a connected subset of `ℂ`. -/
theorem isConnected_slitPlaneOne : IsConnected slitPlaneOne :=
  (starConvex_zero_slitPlaneOne.isPathConnected zero_mem_slitPlaneOne).isConnected

/-- Normalized holomorphic class $\mathcal{H}_1(\Omega)$: complex differentiable on `Ω` with
`f 0 = 0` and `deriv f 0 = 1`. -/
def IsNormalizedHolomorphicOn (Ω : Set ℂ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f Ω ∧ f 0 = 0 ∧ deriv f 0 = 1

theorem isNormalizedHolomorphicOn_def {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsNormalizedHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ f 0 = 0 ∧ deriv f 0 = 1 := Iff.rfl

@[simp, grind =] theorem isNormalizedHolomorphicOn_iff {Ω : Set ℂ} {f : ℂ → ℂ} :
    IsNormalizedHolomorphicOn Ω f ↔ DifferentiableOn ℂ f Ω ∧ f 0 = 0 ∧ deriv f 0 = 1 := Iff.rfl

/-- Monotonicity of `Complex.IsNormalizedHolomorphicOn` under domain restriction. -/
theorem IsNormalizedHolomorphicOn.mono {Ω Ω' : Set ℂ} {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn Ω f) (hsub : Ω' ⊆ Ω) : IsNormalizedHolomorphicOn Ω' f :=
  ⟨hf.1.mono hsub, hf.2⟩

/-- Congruence of `Complex.IsNormalizedHolomorphicOn` on an open neighborhood of `0`. -/
theorem IsNormalizedHolomorphicOn.congr {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f₁ f₂ : ℂ → ℂ} (hf : IsNormalizedHolomorphicOn Ω f₁) (heq : Set.EqOn f₁ f₂ Ω) :
    IsNormalizedHolomorphicOn Ω f₂ :=
  ⟨hf.1.congr heq.symm, (heq h0).symm.trans hf.2.1,
    (heq.eventuallyEq_of_mem (hΩ.mem_nhds h0)).deriv_eq.symm.trans hf.2.2⟩

/-- On `Metric.ball 0 1`, `IsNormalizedHolomorphicOn` coincides with `IsNormalizedAnalytic`. -/
theorem isNormalizedHolomorphicOn_ball_iff {f : ℂ → ℂ} :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) f ↔ IsNormalizedAnalytic f := by
  rw [isNormalizedHolomorphicOn_iff, isNormalizedAnalytic_iff]

/-- The identity map belongs to `Complex.IsNormalizedHolomorphicOn Ω` for every `Ω`. -/
theorem isNormalizedHolomorphicOn_id (Ω : Set ℂ) : IsNormalizedHolomorphicOn Ω id :=
  ⟨differentiableOn_id, rfl, deriv_id 0⟩

/-- The `n`-th Taylor coefficient `f^{(n)}(0) / n!` of `f : ℂ → ℂ` at the origin. -/
def taylorCoeffZero (f : ℂ → ℂ) (n : ℕ) : ℂ := iteratedDeriv n f 0 / (n.factorial : ℂ)

theorem taylorCoeffZero_def (f : ℂ → ℂ) (n : ℕ) :
    taylorCoeffZero f n = iteratedDeriv n f 0 / (n.factorial : ℂ) := rfl

@[simp] theorem taylorCoeffZero_zero (f : ℂ → ℂ) : taylorCoeffZero f 0 = f 0 := by
  simp [taylorCoeffZero_def]

@[simp] theorem taylorCoeffZero_one (f : ℂ → ℂ) : taylorCoeffZero f 1 = deriv f 0 := by
  simp [taylorCoeffZero_def]

/-- Convergent Taylor series of a holomorphic function on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffZero_mul_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f n * z ^ n) (f z) :=
  (hasSum_taylorSeries_on_ball hf hz).congr_fun fun _ ↦ by
    simp only [taylorCoeffZero_def, sub_zero, smul_eq_mul, div_eq_inv_mul]; ring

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

/-- Scalar power series representation of any holomorphic `f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasFPowerSeriesOnBall_taylorCoeffZero {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ (taylorCoeffZero f)) 0 1 :=
  hasFPowerSeriesOnBall_ofScalars_of_hasSum fun _ hz ↦ hasSum_taylorCoeffZero_mul_pow hf hz

/-- Uniqueness of Taylor coefficients on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_eq_of_hasSum_on_ball {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) (n : ℕ) :
    taylorCoeffZero f n = a n := by
  have hrad := zero_lt_one.trans_le (hasFPowerSeriesOnBall_ofScalars_of_hasSum hsum).r_le
  have hev : f =ᶠ[𝓝 (0 : ℂ)] FormalMultilinearSeries.ofScalarsSum (E := ℂ) a :=
    Filter.eventually_of_mem (ball_mem_nhds 0 one_pos) fun z hz ↦ by
      rw [FormalMultilinearSeries.ofScalars_sum_eq]; exact (hsum z hz).tsum_eq.symm
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq,
    FormalMultilinearSeries.iteratedDeriv_ofScalarsSum_zero a hrad n,
    mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- The Hadamard (coefficientwise) product `f ⊙ g` of `f, g : ℂ → ℂ`. -/
def hadamardProd (f g : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, taylorCoeffZero f n * taylorCoeffZero g n * z ^ n

theorem hadamardProd_def (f g : ℂ → ℂ) :
    hadamardProd f g = fun z ↦ ∑' n : ℕ, taylorCoeffZero f n * taylorCoeffZero g n * z ^ n := rfl

@[simp, grind =] theorem hadamardProd_apply (f g : ℂ → ℂ) (z : ℂ) :
    hadamardProd f g z = ∑' n : ℕ, taylorCoeffZero f n * taylorCoeffZero g n * z ^ n := rfl

/-- Commutativity of the Hadamard product. -/
theorem hadamardProd_comm (f g : ℂ → ℂ) : hadamardProd f g = hadamardProd g f := by
  ext z; simp only [hadamardProd_apply]; congr 1 with n; ring

private lemma radius_ofScalars_mul_ge_one {a b : ℕ → ℂ}
    (ha : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius)
    (hb : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ b).radius) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ a n * b n)).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hρ1 : (ρ : ℝ) < 1 := by exact_mod_cast hρ
  let r' : ℝ≥0 := ⟨Real.sqrt ρ, Real.sqrt_nonneg ρ⟩
  have hr'_lt : (r' : ℝ≥0∞) < 1 := by
    exact_mod_cast (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hρ1)
  obtain ⟨C₁, -, hC₁⟩ := (FormalMultilinearSeries.ofScalars ℂ a).norm_mul_pow_le_of_lt_radius
    (hr'_lt.trans_le ha)
  obtain ⟨C₂, -, hC₂⟩ := (FormalMultilinearSeries.ofScalars ℂ b).norm_mul_pow_le_of_lt_radius
    (hr'_lt.trans_le hb)
  refine FormalMultilinearSeries.le_radius_of_bound _ (C₁ * C₂) fun n ↦ ?_
  have h1 := hC₁ n; have h2 := hC₂ n
  rw [FormalMultilinearSeries.ofScalars_norm] at h1 h2 ⊢
  have hsq : (ρ : ℝ) = (r' : ℝ) * (r' : ℝ) := (Real.mul_self_sqrt ρ.coe_nonneg).symm
  calc ‖a n * b n‖ * (ρ : ℝ) ^ n
      = (‖a n‖ * (r' : ℝ) ^ n) * (‖b n‖ * (r' : ℝ) ^ n) := by rw [norm_mul, hsq, mul_pow]; ring
    _ ≤ C₁ * C₂ := mul_le_mul h1 h2 (mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg n))
        ((mul_nonneg (norm_nonneg _) (pow_nonneg r'.coe_nonneg n)).trans h1)

/-- Formal power series of `hadamardProd f g` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasFPowerSeriesOnBall_hadamardProd {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    HasFPowerSeriesOnBall (hadamardProd f g)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ taylorCoeffZero f n * taylorCoeffZero g n))
      0 1 := by
  let c : ℕ → ℂ := fun n ↦ taylorCoeffZero f n * taylorCoeffZero g n
  have hrad := radius_ofScalars_mul_ge_one (hasFPowerSeriesOnBall_taylorCoeffZero hf).r_le
    (hasFPowerSeriesOnBall_taylorCoeffZero hg).r_le
  refine (((FormalMultilinearSeries.ofScalars ℂ c).hasFPowerSeriesOnBall
    (zero_lt_one.trans_le hrad)).mono zero_lt_one hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z = hadamardProd f g z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, hadamardProd_apply]; rfl

/-- Convergent Hadamard series on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_hadamardProd {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f n * taylorCoeffZero g n * z ^ n)
      (hadamardProd f g z) := by
  rw [← eball_zero_one_eq_ball] at hz
  have hs := (hasFPowerSeriesOnBall_hadamardProd hf hg).hasSum hz; rw [zero_add] at hs
  exact hs.congr_fun fun n ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `hadamardProd f g` is analytic on `Metric.ball (0 : ℂ) 1` for holomorphic `f, g`. -/
theorem analyticOnNhd_hadamardProd {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (hadamardProd f g) (Metric.ball 0 1) := by
  rw [← eball_zero_one_eq_ball]; exact (hasFPowerSeriesOnBall_hadamardProd hf hg).analyticOnNhd

/-- `hadamardProd f g` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_hadamardProd {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    DifferentiableOn ℂ (hadamardProd f g) (Metric.ball 0 1) :=
  (analyticOnNhd_hadamardProd hf hg).differentiableOn

/-- Coefficient multiplicativity of `hadamardProd` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_hadamardProd {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (hadamardProd f g) n = taylorCoeffZero f n * taylorCoeffZero g n :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_hadamardProd hf hg hz) n

/-- Associativity of `hadamardProd` for holomorphic functions on `Metric.ball (0 : ℂ) 1`. -/
theorem hadamardProd_assoc {f g h : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    hadamardProd (hadamardProd f g) h = hadamardProd f (hadamardProd g h) := by
  ext z; simp only [hadamardProd_apply, taylorCoeffZero_hadamardProd hf hg,
    taylorCoeffZero_hadamardProd hg hh]; congr 1 with n; ring

/-- Closure of `IsNormalizedHolomorphicOn (Metric.ball 0 1)` under `hadamardProd`. -/
theorem IsNormalizedHolomorphicOn.hadamardProd {f g : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f)
    (hg : IsNormalizedHolomorphicOn (Metric.ball 0 1) g) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) (hadamardProd f g) :=
  ⟨differentiableOn_hadamardProd hf.1 hg.1,
    by simpa [hf.2.1] using taylorCoeffZero_hadamardProd hf.1 hg.1 0,
    by simpa [hf.2.2, hg.2.2] using taylorCoeffZero_hadamardProd hf.1 hg.1 1⟩

/-- The binomial extremal function $b_a(z) = z (1 - z)^{-a}$ for $a \in \mathbb{R}$. -/
def ruscheweyhKernel (a : ℝ) (z : ℂ) : ℂ := z * (1 - z) ^ (-(a : ℂ))

theorem ruscheweyhKernel_def (a : ℝ) :
    ruscheweyhKernel a = fun z ↦ z * (1 - z) ^ (-(a : ℂ)) := rfl

@[simp, grind =] theorem ruscheweyhKernel_apply (a : ℝ) (z : ℂ) :
    ruscheweyhKernel a z = z * (1 - z) ^ (-(a : ℂ)) := rfl

theorem ruscheweyhKernel_zero (a : ℝ) : ruscheweyhKernel a 0 = 0 := by
  simp [ruscheweyhKernel_apply]

/-- `Complex.ruscheweyhKernel a` is normalized holomorphic on `Complex.slitPlaneOne`. -/
theorem isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel (a : ℝ) :
    IsNormalizedHolomorphicOn slitPlaneOne (ruscheweyhKernel a) := by
  have hd : ∀ z ∈ slitPlaneOne, HasDerivAt (ruscheweyhKernel a)
      ((1 - z) ^ (-(a : ℂ)) + z * ((a : ℂ) * (1 - z) ^ (-(a : ℂ) - 1))) z := fun z hz ↦ by
    have hsub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
      simpa using (hasDerivAt_id' z).const_sub (1 : ℂ)
    exact ((hasDerivAt_id' z).fun_mul
      (hsub.cpow_const (one_sub_mem_slitPlane_iff.mpr hz))).congr_deriv (by ring)
  exact ⟨fun _ hz ↦ (hd _ hz).differentiableAt.differentiableWithinAt, ruscheweyhKernel_zero a,
    by simpa using (hd 0 zero_mem_slitPlaneOne).deriv⟩

/-- `Complex.ruscheweyhKernel a` is normalized holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem isNormalizedHolomorphicOn_ball_ruscheweyhKernel (a : ℝ) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) (ruscheweyhKernel a) :=
  (isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel a).mono ball_zero_one_subset_slitPlaneOne

private lemma ring_choose_eq_ascPochhammer_div_factorial (a : ℝ) (n : ℕ) :
    Ring.choose ((a : ℂ) + n - 1) n =
      (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) := by
  have hdesc : (descPochhammer ℤ n).smeval ((a : ℂ) + n - 1) =
      (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hcomp : ((descPochhammer ℤ n).comp (Polynomial.X - 1)).smeval
          ((a : ℂ) + ↑(n + 1) - 1) = (descPochhammer ℤ n).smeval ((a : ℂ) + n - 1) := by
        rw [Polynomial.smeval_comp, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_one]; congr 1; push_cast; ring
      rw [descPochhammer_succ_left, Polynomial.smeval_mul, Polynomial.smeval_X, hcomp, ih,
        ascPochhammer_succ_eval]; push_cast; ring
  rw [ofReal_div, ofReal_natCast, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
    mul_comm, ← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose, hdesc]

/-- Binomial series expansion of `(1 - z) ^ (-a)` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_one_sub_cpow_neg_ofReal (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ n)
      ((1 - z) ^ (-(a : ℂ))) := by
  rw [← eball_zero_one_eq_ball] at hz
  have h := (one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum hz
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, zero_add, one_div, ← cpow_neg] at h
  exact h.congr_fun fun n ↦ by rw [ring_choose_eq_ascPochhammer_div_factorial, smul_eq_mul]

/-- Binomial series for `Complex.ruscheweyhKernel a` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_ruscheweyhKernel (a : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) * z ^ (n + 1))
      (ruscheweyhKernel a z) :=
  ((hasSum_one_sub_cpow_neg_ofReal a hz).mul_left z).congr_fun fun n ↦ by rw [pow_succ]; ring

/-- Vanishing `0`-th Taylor coefficient of `Complex.ruscheweyhKernel a`. -/
theorem taylorCoeffZero_ruscheweyhKernel_zero (a : ℝ) :
    taylorCoeffZero (ruscheweyhKernel a) 0 = 0 := by simp [taylorCoeffZero_zero]

private lemma taylorCoeffZero_succ_of_hasSum_shift {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ (n + 1)) (f z)) (n : ℕ) :
    taylorCoeffZero f (n + 1) = c n := by
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | m + 1 => c m
  exact taylorCoeffZero_eq_of_hasSum_on_ball (a := a) (fun z hz ↦
    (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hsum z hz)) (n + 1)

/-- The `(n + 1)`-th Taylor coefficient at `0` of `Complex.ruscheweyhKernel a`. -/
@[simp] theorem taylorCoeffZero_ruscheweyhKernel_succ (a : ℝ) (n : ℕ) :
    taylorCoeffZero (ruscheweyhKernel a) (n + 1) =
      (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) :=
  taylorCoeffZero_succ_of_hasSum_shift (fun _ hz ↦ hasSum_ruscheweyhKernel a hz) n

/-- The Ruscheweyh convolution operator $\Delta^a f = b_a \odot f$ of real order `a`. -/
def ruscheweyhOp (a : ℝ) (f : ℂ → ℂ) : ℂ → ℂ := hadamardProd (ruscheweyhKernel a) f

theorem ruscheweyhOp_def (a : ℝ) (f : ℂ → ℂ) :
    ruscheweyhOp a f = hadamardProd (ruscheweyhKernel a) f := rfl

@[simp, grind =] theorem ruscheweyhOp_apply (a : ℝ) (f : ℂ → ℂ) (z : ℂ) :
    ruscheweyhOp a f z = hadamardProd (ruscheweyhKernel a) f z := rfl

private lemma ruscheweyhOp_congr (a : ℝ) {f₁ f₂ : ℂ → ℂ} (h : f₁ =ᶠ[𝓝 (0 : ℂ)] f₂) :
    ruscheweyhOp a f₁ = ruscheweyhOp a f₂ := by
  ext z; simp only [ruscheweyhOp_apply, hadamardProd_apply]; congr 1 with n
  rw [taylorCoeffZero_def f₁, taylorCoeffZero_def f₂, h.iteratedDeriv_eq]

/-- Series representation of `Complex.ruscheweyhOp a f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_ruscheweyhOp (a : ℝ) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) *
        taylorCoeffZero f (n + 1) * z ^ (n + 1)) (ruscheweyhOp a f z) := by
  have h := hasSum_hadamardProd (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).1 hf hz
  rw [← hasSum_nat_add_iff' 1] at h
  simpa [Finset.sum_range_one, taylorCoeffZero_ruscheweyhKernel_zero,
    taylorCoeffZero_ruscheweyhKernel_succ] using h

/-- `Complex.ruscheweyhOp a f` is analytic on `Metric.ball (0 : ℂ) 1` for holomorphic `f`. -/
theorem analyticOnNhd_ruscheweyhOp (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    AnalyticOnNhd ℂ (ruscheweyhOp a f) (Metric.ball 0 1) :=
  analyticOnNhd_hadamardProd (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).1 hf

/-- `Complex.ruscheweyhOp a f` is complex differentiable on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_ruscheweyhOp (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    DifferentiableOn ℂ (ruscheweyhOp a f) (Metric.ball 0 1) :=
  (analyticOnNhd_ruscheweyhOp a hf).differentiableOn

/-- Vanishing `0`-th Taylor coefficient of `Complex.ruscheweyhOp a f` for holomorphic `f`. -/
theorem taylorCoeffZero_ruscheweyhOp_zero (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    taylorCoeffZero (ruscheweyhOp a f) 0 = 0 := by
  rw [ruscheweyhOp_def, taylorCoeffZero_hadamardProd
    (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).1 hf,
    taylorCoeffZero_ruscheweyhKernel_zero, zero_mul]

/-- The `(n + 1)`-th Taylor coefficient at `0` of `Complex.ruscheweyhOp a f`. -/
theorem taylorCoeffZero_ruscheweyhOp_succ (a : ℝ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (ruscheweyhOp a f) (n + 1) =
      (((ascPochhammer ℝ n).eval a / (n.factorial : ℝ) : ℝ) : ℂ) *
        taylorCoeffZero f (n + 1) := by
  rw [ruscheweyhOp_def, taylorCoeffZero_hadamardProd
    (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).1 hf, taylorCoeffZero_ruscheweyhKernel_succ]

/-- `Complex.IsNormalizedHolomorphicOn (Metric.ball 0 1)` is preserved by `ruscheweyhOp a`. -/
theorem IsNormalizedHolomorphicOn.ruscheweyhOp (a : ℝ) {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn (Metric.ball 0 1) f) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1) (ruscheweyhOp a f) :=
  (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).hadamardProd hf

/-- Special case `a = 1`: `ruscheweyhOp 1 f` agrees with `f` on `Metric.ball 0 1` when `f 0 = 0`. -/
theorem ruscheweyhOp_one_eqOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hf0 : f 0 = 0) : Set.EqOn (ruscheweyhOp 1 f) f (Metric.ball 0 1) := fun z hz ↦ by
  have h2 := hasSum_taylorCoeffZero_mul_pow hf hz; rw [← hasSum_nat_add_iff' 1] at h2
  simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf0, zero_mul, sub_zero] at h2
  exact (hasSum_ruscheweyhOp 1 hf hz).unique (h2.congr_fun fun n ↦ by
    rw [ascPochhammer_eval_one, div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      ofReal_one, one_mul])

private lemma ascPochhammer_eval_two_div_factorial (n : ℕ) :
    (ascPochhammer ℝ n).eval (2 : ℝ) / (n.factorial : ℝ) = ((n + 1 : ℕ) : ℝ) := by
  have hpoch : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n + 1).factorial : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (n + 1)]; push_cast; ring
  rw [hpoch, Nat.factorial_succ, Nat.cast_mul,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Special case `a = 2`: `ruscheweyhOp 2 f` agrees with `z ↦ z * deriv f z` on `Metric.ball 0 1`.
-/
theorem ruscheweyhOp_two_eqOn {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) :
    Set.EqOn (ruscheweyhOp 2 f) (fun z ↦ z * deriv f z) (Metric.ball 0 1) := fun z hz ↦ by
  have hsum_d : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n)
      (deriv f z) :=
    (hasSum_taylorCoeffZero_mul_pow (hf.deriv isOpen_ball) hz).congr_fun fun n ↦ by
      rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
        Nat.cast_mul]
      field_simp [show ((n + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)]
  have hmul : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ (n + 1))
      (z * deriv f z) := (hsum_d.mul_left z).congr_fun fun _ ↦ by rw [pow_succ]; ring
  exact (hasSum_ruscheweyhOp 2 hf hz).unique (hmul.congr_fun fun n ↦ by
    rw [ascPochhammer_eval_two_div_factorial, ofReal_natCast])

/-- `Complex.ruscheweyhOp a` commutes with `hadamardProd` on `Metric.ball (0 : ℂ) 1`. -/
theorem ruscheweyhOp_hadamardProd_eqOn (a : ℝ) {f g : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) :
    Set.EqOn (ruscheweyhOp a (hadamardProd f g)) (hadamardProd (ruscheweyhOp a f) g)
      (Metric.ball 0 1) := fun _ _ ↦ by
  rw [ruscheweyhOp_apply, ruscheweyhOp_def,
    hadamardProd_assoc (isNormalizedHolomorphicOn_ball_ruscheweyhKernel a).1 hf hg]

/-- Differential recurrence for `Complex.ruscheweyhOp` on `Metric.ball (0 : ℂ) 1`. -/
theorem ruscheweyhOp_add_one_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ruscheweyhOp (c + 1) f z =
      ruscheweyhOp c f z + (c : ℂ)⁻¹ * (z * deriv (ruscheweyhOp c f) z - ruscheweyhOp c f z) := by
  have hgc := differentiableOn_ruscheweyhOp c hf; have h1 := hasSum_ruscheweyhOp c hf hz
  have h2 : HasSum (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * (((ascPochhammer ℝ n).eval c / (n.factorial : ℝ) : ℝ) : ℂ) *
        taylorCoeffZero f (n + 1) * z ^ (n + 1)) (z * deriv (ruscheweyhOp c f) z) := by
    have heq : z * deriv (ruscheweyhOp c f) z = ruscheweyhOp 2 (ruscheweyhOp c f) z :=
      (ruscheweyhOp_two_eqOn hgc hz).symm
    rw [heq]; exact (hasSum_ruscheweyhOp 2 hgc hz).congr_fun fun n ↦ by
      rw [taylorCoeffZero_ruscheweyhOp_succ c hf n, ascPochhammer_eval_two_div_factorial,
        ofReal_natCast]; ring
  refine (hasSum_ruscheweyhOp (c + 1) hf hz).unique
    ((h1.add ((h2.sub h1).mul_left (c : ℂ)⁻¹)).congr_fun fun n ↦ ?_)
  have hL : c * (ascPochhammer ℝ n).eval (c + 1) = (ascPochhammer ℝ (n + 1)).eval c := by
    rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  have hdiv : (ascPochhammer ℝ n).eval (c + 1) / (n.factorial : ℝ) =
      (ascPochhammer ℝ n).eval c / (n.factorial : ℝ) * (1 + (n : ℝ) / c) := by
    field_simp [hc, show (n.factorial : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
    linarith [ascPochhammer_succ_eval n c]
  rw [hdiv]; push_cast; field_simp [ofReal_ne_zero.mpr hc]; ring

/-- Quotient identity for `Complex.ruscheweyhOp` where `ruscheweyhOp c f z ≠ 0`. -/
theorem ruscheweyhOp_add_one_div_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hne : ruscheweyhOp c f z ≠ 0) :
    ruscheweyhOp (c + 1) f z / ruscheweyhOp c f z =
      1 + (c : ℂ)⁻¹ * (z * deriv (ruscheweyhOp c f) z / ruscheweyhOp c f z - 1) := by
  rw [ruscheweyhOp_add_one_eq hc hf hz]; field_simp [hne]

/-- Difference-quotient form of the Ruscheweyh differential recurrence on `Metric.ball (0 : ℂ) 1`.
-/
theorem dslope_ruscheweyhOp_add_one_eq {c : ℝ} (hc : c ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    dslope (ruscheweyhOp (c + 1) f) 0 z =
      dslope (ruscheweyhOp c f) 0 z +
        (c : ℂ)⁻¹ * (z * deriv (dslope (ruscheweyhOp c f) 0) z) := by
  have hg := differentiableOn_ruscheweyhOp c hf
  have hg0 : ruscheweyhOp c f 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero c hf
  have hg1 : ruscheweyhOp (c + 1) f 0 = 0 := by
    simpa [taylorCoeffZero_zero] using taylorCoeffZero_ruscheweyhOp_zero (c + 1) hf
  by_cases hz0 : z = 0
  · subst hz0; simp only [dslope_same, zero_mul, mul_zero, add_zero]
    have hL := taylorCoeffZero_ruscheweyhOp_succ (c + 1) hf 0
    have hR := taylorCoeffZero_ruscheweyhOp_succ c hf 0
    simp only [zero_add, taylorCoeffZero_one, ascPochhammer_zero, Polynomial.eval_one,
      Nat.factorial_zero, Nat.cast_one, div_one, ofReal_one, one_mul] at hL hR
    exact hL.trans hR.symm
  · have hd := (differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hg
    have hfeq : (fun w ↦ w * dslope (ruscheweyhOp c f) 0 w) = ruscheweyhOp c f := funext fun w ↦ by
      have hs := sub_smul_dslope (ruscheweyhOp c f) 0 w
      rwa [sub_zero, smul_eq_mul, hg0, sub_zero] at hs
    have hprod := (hasDerivAt_id' z).fun_mul
      ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt)
    rw [hfeq, one_mul] at hprod
    rw [dslope_of_ne _ hz0, slope_def_field, hg1, sub_zero, sub_zero,
      ruscheweyhOp_add_one_eq hc hf hz, hprod.deriv, dslope_of_ne _ hz0, slope_def_field, hg0,
      sub_zero, sub_zero]
    field_simp [hz0]; ring

private lemma hasSum_integral_coef_mul_pow (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) {b : ℕ → ℂ} {z : ℂ}
    (hb : Summable (fun n : ℕ ↦ ‖b n‖ * ‖z‖ ^ n)) :
    HasSum (fun n : ℕ ↦ (b n * z ^ n) * ∫ y : ℝ, (y : ℂ) ^ n ∂ν)
      (∫ y : ℝ, (∑' n : ℕ, b n * (z * (y : ℂ)) ^ n) ∂ν) := by
  have hny : ∀ᵐ y : ℝ ∂ν, ‖(y : ℂ)‖ ≤ 1 := hν.mono fun y hy ↦ by
    rw [norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  have hsplit : ∀ n : ℕ, (fun y : ℝ ↦ b n * (z * (y : ℂ)) ^ n) =
      fun y : ℝ ↦ (b n * z ^ n) * (y : ℂ) ^ n := fun n ↦ funext fun _ ↦ by rw [mul_pow]; ring
  have hpow : ∀ n : ℕ, Integrable (fun y : ℝ ↦ ((y : ℂ) ^ n)) ν := fun n ↦
    Integrable.mono' (integrable_const (1 : ℝ)) (continuous_ofReal.pow n).aestronglyMeasurable
      (hny.mono fun y hy ↦ by simp only [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hy)
  have hint : ∀ n : ℕ, Integrable (fun y : ℝ ↦ b n * (z * (y : ℂ)) ^ n) ν := fun n ↦ by
    rw [hsplit n]; exact (hpow n).const_mul _
  have hsum_int : Summable (fun n : ℕ ↦ ∫ y : ℝ, ‖b n * (z * (y : ℂ)) ^ n‖ ∂ν) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ (integral_mono_ae (hint n).norm (integrable_const (‖b n‖ * ‖z‖ ^ n))
        (hny.mono fun _ hy ↦ by
          dsimp only; rw [norm_mul, norm_pow, norm_mul, mul_pow, ← mul_assoc]
          exact mul_le_of_le_one_right
            (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n))
            (pow_le_one₀ (norm_nonneg _) hy))).trans_eq (by simp [integral_const, smul_eq_mul]))
      (hb.mul_left (ν.real Set.univ))
  exact (hasSum_integral_of_summable_integral_norm hint hsum_int).congr_fun fun n ↦ by
    rw [hsplit n, integral_const_mul]

/-- Action of `Complex.ruscheweyhOp` on Cauchy–Stieltjes geometric kernels supported in `[0, 1]`.
-/
theorem ruscheweyhOp_integral_geometric (ν : Measure ℝ) [IsFiniteMeasure ν]
    (hν : ∀ᵐ y ∂ν, y ∈ Set.Icc (0 : ℝ) 1) (c : ℝ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ruscheweyhOp c (fun w : ℂ ↦ w * ∫ y : ℝ, (1 - w * (y : ℂ))⁻¹ ∂ν) z =
      z * ∫ y : ℝ, (1 - z * (y : ℂ)) ^ (-(c : ℂ)) ∂ν := by
  let H : ℂ → ℂ := fun w ↦ w * ∫ y : ℝ, (1 - w * (y : ℂ))⁻¹ ∂ν
  have hny : ∀ᵐ y : ℝ ∂ν, ‖(y : ℂ)‖ ≤ 1 := hν.mono fun y hy ↦ by
    rw [norm_real, Real.norm_of_nonneg hy.1]; exact hy.2
  have hH_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (∫ y : ℝ, (y : ℂ) ^ n ∂ν) * w ^ (n + 1)) (H w) := fun w hw ↦ by
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have hs := hasSum_integral_coef_mul_pow ν hν (b := fun _ ↦ 1) (z := w)
      (by simpa using summable_geometric_of_lt_one (norm_nonneg w) hw1)
    rw [integral_congr_ae (hny.mono fun _ hy ↦ by
      simpa using (hasSum_geometric_of_norm_lt_one (by
        rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg w) hy).trans_lt hw1)).tsum_eq)]
      at hs
    exact (hs.mul_left w).congr_fun fun _ ↦ by rw [pow_succ]; ring
  let a : ℕ → ℂ := fun k ↦ match k with | 0 => 0 | n + 1 => ∫ y : ℝ, (y : ℂ) ^ n ∂ν
  have hH_diff : DifferentiableOn ℂ H (Metric.ball 0 1) := by
    rw [← eball_zero_one_eq_ball]
    exact (hasFPowerSeriesOnBall_ofScalars_of_hasSum (a := a) fun w hw ↦
      (hasSum_nat_add_iff' (f := fun k ↦ a k * w ^ k) 1).mp
        (by simpa [a] using hH_sum w hw)).analyticOnNhd.differentiableOn
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let coef : ℕ → ℂ := fun n ↦ (((ascPochhammer ℝ n).eval c / (n.factorial : ℝ) : ℝ) : ℂ)
  have hrad := le_radius_ofScalars_of_forall_summable fun _ hw ↦
    (hasSum_one_sub_cpow_neg_ofReal c hw).summable
  have hcoef : Summable (fun n : ℕ ↦ ‖coef n‖ * ‖z‖ ^ n) := by
    simpa [FormalMultilinearSeries.ofScalars_norm] using
      (FormalMultilinearSeries.ofScalars ℂ coef).summable_norm_mul_pow
        ((show (‖z‖₊ : ℝ≥0∞) < 1 by exact_mod_cast hz1).trans_le hrad)
  have hswap := (hasSum_integral_coef_mul_pow ν hν hcoef).mul_left z
  rw [integral_congr_ae (hny.mono fun _ hy ↦ (hasSum_one_sub_cpow_neg_ofReal c (by
    rw [mem_ball_zero_iff, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg z) hy).trans_lt hz1)).tsum_eq)] at hswap
  exact (hasSum_ruscheweyhOp c hH_diff hz).unique (hswap.congr_fun fun n ↦ by
    rw [taylorCoeffZero_succ_of_hasSum_shift hH_sum n, pow_succ]; dsimp only [coef]; ring)

/-- The normalized logarithmic derivative `1 + z * (dslope f 0)'(z) / (dslope f 0)(z)` of `f`. -/
def logDerivNormalized (f : ℂ → ℂ) (z : ℂ) : ℂ := 1 + z * deriv (dslope f 0) z / dslope f 0 z

theorem logDerivNormalized_def (f : ℂ → ℂ) (z : ℂ) :
    logDerivNormalized f z = 1 + z * deriv (dslope f 0) z / dslope f 0 z := rfl

/-- At `z = 0`, `Complex.logDerivNormalized f 0 = 1`. -/
@[simp] theorem logDerivNormalized_zero (f : ℂ → ℂ) : logDerivNormalized f 0 = 1 := by
  simp [logDerivNormalized_def]

/-- Away from `0`, `logDerivNormalized f z = z * deriv f z / f z` when `f 0 = 0` and `f z ≠ 0`. -/
theorem logDerivNormalized_eq_mul_deriv_div {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z)
    (hf0 : f 0 = 0) (hz : z ≠ 0) (hfz : f z ≠ 0) :
    logDerivNormalized f z = z * deriv f z / f z := by
  have hev : dslope f 0 =ᶠ[𝓝 z] fun w ↦ f w / w := by
    filter_upwards [isOpen_ne.mem_nhds hz] with w hw
    rw [dslope_of_ne _ hw, slope_def_field, hf0, sub_zero, sub_zero]
  rw [logDerivNormalized_def, hev.deriv_eq, (hf.hasDerivAt.fun_div (hasDerivAt_id' z) hz).deriv,
    mul_one, dslope_of_ne _ hz, slope_def_field, hf0, sub_zero, sub_zero]
  field_simp [hz, hfz]; ring

/-- `Complex.logDerivNormalized f` is complex differentiable where `dslope f 0` is nonzero. -/
theorem differentiableOn_logDerivNormalized {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hne : ∀ z ∈ Ω, dslope f 0 z ≠ 0) :
    DifferentiableOn ℂ (logDerivNormalized f) Ω := by
  have hd := (differentiableOn_dslope (hΩ.mem_nhds h0)).mpr hf
  exact (differentiableOn_const (1 : ℂ)).add ((differentiableOn_id.mul (hd.deriv hΩ)).div hd hne)

private lemma logDerivNormalized_congr {Ω : Set ℂ} (hΩ : IsOpen Ω) (h0 : (0 : ℂ) ∈ Ω)
    {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ Ω) {z : ℂ} (hz : z ∈ Ω) :
    logDerivNormalized f₁ z = logDerivNormalized f₂ z := by
  have hd := dslope_congr_on hΩ h0 heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (hΩ.mem_nhds hz)).deriv_eq]

/-- The class $\mathcal{S}_\alpha$ of starlike functions of order $\alpha$ on `Metric.ball 0 1`. -/
def IsStarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
    (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (logDerivNormalized f z).re

theorem isStarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (logDerivNormalized f z).re := Iff.rfl

@[simp, grind =] theorem isStarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsStarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1, α < (logDerivNormalized f z).re := Iff.rfl

/-- Every `f ∈ IsStarlikeOfOrder α` forces `α < 1` via evaluation at `0`. -/
theorem IsStarlikeOfOrder.lt_one {α : ℝ} {f : ℂ → ℂ} (hf : IsStarlikeOfOrder α f) : α < 1 := by
  simpa [logDerivNormalized_zero] using hf.2.2 0 (mem_ball_self one_pos)

/-- Congruence of `Complex.IsStarlikeOfOrder` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsStarlikeOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsStarlikeOfOrder α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsStarlikeOfOrder α f₂ := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  exact ⟨hf.1.congr isOpen_ball h0 heq,
    fun z hz ↦ dslope_congr_on isOpen_ball h0 heq hz ▸ hf.2.1 z hz,
    fun z hz ↦ logDerivNormalized_congr isOpen_ball h0 heq hz ▸ hf.2.2 z hz⟩

/-- Every starlike function of order `α` yields a normalized Carathéodory function. -/
theorem IsStarlikeOfOrder.isNormalizedCaratheodory {α : ℝ} {f : ℂ → ℂ}
    (hf : IsStarlikeOfOrder α f) :
    IsNormalizedCaratheodory (fun z ↦ (logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  have h1α : 0 < 1 - α := sub_pos.mpr hf.lt_one
  have hdiff :=
    differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos) hf.1.1 hf.2.1
  rw [isNormalizedCaratheodory_iff, isCaratheodoryOnDisc_iff]
  refine ⟨⟨(hdiff.sub (differentiableOn_const _)).div_const _, fun z hz ↦ ?_⟩, ?_⟩
  · rw [div_ofReal_re, sub_re, ofReal_re]
    exact div_nonneg (sub_nonneg.mpr (hf.2.2 z hz).le) h1α.le
  · simp only [logDerivNormalized_zero, ofReal_sub, ofReal_one]
    exact div_self (by exact_mod_cast h1α.ne')

/-- Carathéodory characterization of `Complex.IsStarlikeOfOrder` for `α < 1`. -/
theorem isStarlikeOfOrder_iff_isNormalizedCaratheodory {α : ℝ} (hα : α < 1) {f : ℂ → ℂ} :
    IsStarlikeOfOrder α f ↔
      IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
        (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        IsNormalizedCaratheodory
          (fun z ↦ (logDerivNormalized f z - (α : ℂ)) / ((1 - α : ℝ) : ℂ)) := by
  refine ⟨fun hf ↦ ⟨hf.1, hf.2.1, hf.isNormalizedCaratheodory⟩, fun ⟨hf1, hne, hcar⟩ ↦ ?_⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  refine ⟨hf1, hne, fun z hz ↦ ?_⟩
  have hpos := hcar.re_pos hz
  rw [div_ofReal_re, sub_re, ofReal_re, div_pos_iff_of_pos_right h1α] at hpos; linarith

/-- The class $\mathcal{R}_\alpha$ of prestarlike functions of order $\alpha$. -/
def IsPrestarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
    IsStarlikeOfOrder α (ruscheweyhOp (2 * (1 - α)) f)

theorem isPrestarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsPrestarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
      IsStarlikeOfOrder α (ruscheweyhOp (2 * (1 - α)) f) := Iff.rfl

@[simp, grind =] theorem isPrestarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsPrestarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn (Metric.ball 0 1) f ∧
      IsStarlikeOfOrder α (ruscheweyhOp (2 * (1 - α)) f) := Iff.rfl

/-- Every `f ∈ IsPrestarlikeOfOrder α` forces `α < 1`. -/
theorem IsPrestarlikeOfOrder.lt_one {α : ℝ} {f : ℂ → ℂ} (hf : IsPrestarlikeOfOrder α f) :
    α < 1 := hf.2.lt_one

/-- Congruence of `Complex.IsPrestarlikeOfOrder` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsPrestarlikeOfOrder.congr {α : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsPrestarlikeOfOrder α f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsPrestarlikeOfOrder α f₂ :=
  ⟨hf.1.congr isOpen_ball (mem_ball_self one_pos) heq,
    ruscheweyhOp_congr (2 * (1 - α))
      (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds (mem_ball_self one_pos))) ▸ hf.2⟩

/-- At order `α = 1 / 2`, prestarlike functions coincide with starlike functions of order `1 / 2`.
-/
theorem isPrestarlikeOfOrder_half_iff {f : ℂ → ℂ} :
    IsPrestarlikeOfOrder (1 / 2) f ↔ IsStarlikeOfOrder (1 / 2) f := by
  have h2 : (2 : ℝ) * (1 - 1 / 2) = 1 := by norm_num
  refine ⟨fun ⟨hf, hs⟩ ↦ ?_, fun hs ↦ ⟨hs.1, ?_⟩⟩
  · rw [h2] at hs; exact hs.congr (ruscheweyhOp_one_eqOn hf.1 hf.2.1)
  · rw [h2]; exact hs.congr (ruscheweyhOp_one_eqOn hs.1.1 hs.1.2.1).symm

/-- The Möbius map $\omega_{\gamma, t}(z) = \gamma z / (1 - t z)$. -/
def universalMoebius (γ : ℂ) (t : ℝ) (z : ℂ) : ℂ := γ * z / (1 - (t : ℂ) * z)

theorem universalMoebius_def (γ : ℂ) (t : ℝ) :
    universalMoebius γ t = fun z ↦ γ * z / (1 - (t : ℂ) * z) := rfl

@[simp, grind =] theorem universalMoebius_apply (γ : ℂ) (t : ℝ) (z : ℂ) :
    universalMoebius γ t z = γ * z / (1 - (t : ℂ) * z) := rfl

theorem universalMoebius_zero (γ : ℂ) (t : ℝ) : universalMoebius γ t 0 = 0 := by
  simp [universalMoebius_apply]

/-- Complex differentiability of `universalMoebius γ t` on `Metric.ball 0 1` for `t ∈ Icc 0 1`. -/
theorem differentiableOn_universalMoebius (γ : ℂ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (universalMoebius γ t) (Metric.ball 0 1) :=
  ((differentiableOn_const γ).mul differentiableOn_id).div
    ((differentiableOn_const (1 : ℂ)).sub ((differentiableOn_const (t : ℂ)).mul
      differentiableOn_id)) fun z hz ↦ (isUnit_one_sub_of_norm_lt_one (by
        rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
        exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt
          (mem_ball_zero_iff.mp hz))).ne_zero

/-- For `t ∈ Set.Icc (0 : ℝ) 1` and `‖γ + t‖ ≤ 1`, `universalMoebius γ t` maps `Metric.ball 0 1`
into `Complex.slitPlaneOne`. -/
theorem mapsTo_universalMoebius_slitPlaneOne {γ : ℂ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hγt : ‖γ + (t : ℂ)‖ ≤ 1) :
    Set.MapsTo (universalMoebius γ t) (Metric.ball 0 1) slitPlaneOne := by
  intro z hz
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : 1 - (t : ℂ) * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz1)).ne_zero
  rw [slitPlaneOne_eq_compl_Ici, mem_compl_iff]; rintro ⟨r, hr, hreq⟩
  have hr1 : 1 ≤ r := mem_Ici.mp hr; have hrpos : 0 < r := by linarith
  have hreq' : γ * z / (1 - (t : ℂ) * z) = (r : ℂ) := hreq.symm
  have hmul : (γ + (r : ℂ) * (t : ℂ)) * z = (r : ℂ) := by
    rw [div_eq_iff hden] at hreq'; linear_combination hreq'
  have hns : ‖γ + (r : ℂ) * (t : ℂ)‖ ≤ r := by
    rw [show γ + (r : ℂ) * (t : ℂ) = (γ + (t : ℂ)) + (((r - 1) * t : ℝ) : ℂ) by push_cast; ring]
    calc ‖(γ + (t : ℂ)) + (((r - 1) * t : ℝ) : ℂ)‖
        ≤ ‖γ + (t : ℂ)‖ + ‖(((r - 1) * t : ℝ) : ℂ)‖ := norm_add_le _ _
      _ = ‖γ + (t : ℂ)‖ + (r - 1) * t := by
          rw [norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr hr1) ht.1)]
      _ ≤ 1 + (r - 1) * 1 := add_le_add hγt (mul_le_mul_of_nonneg_left ht.2 (sub_nonneg.mpr hr1))
      _ = r := by ring
  have hneq := congrArg norm hmul
  rw [norm_mul, norm_real, Real.norm_of_nonneg hrpos.le] at hneq; nlinarith [norm_nonneg z]

/-- Normalized Möbius pullback of `f ∈ IsNormalizedHolomorphicOn slitPlaneOne`. -/
theorem IsNormalizedHolomorphicOn.comp_universalMoebius {f : ℂ → ℂ}
    (hf : IsNormalizedHolomorphicOn slitPlaneOne f) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {γ : ℂ} (hγ : γ ≠ 0) (hγt : ‖γ + (t : ℂ)‖ ≤ 1) :
    IsNormalizedHolomorphicOn (Metric.ball 0 1)
      (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) := by
  refine ⟨(differentiableOn_const γ⁻¹).mul (hf.1.comp (differentiableOn_universalMoebius γ ht)
    (mapsTo_universalMoebius_slitPlaneOne ht hγt)), by simp [hf.2.1], ?_⟩
  have hnum : HasDerivAt (fun z : ℂ ↦ γ * z) γ 0 := by
    simpa using (hasDerivAt_id' (0 : ℂ)).const_mul γ
  have hden : HasDerivAt (fun z : ℂ ↦ 1 - (t : ℂ) * z) (-(t : ℂ)) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul (t : ℂ)).const_sub 1
  have hdω : HasDerivAt (universalMoebius γ t) γ 0 :=
    (hnum.fun_div hden (by norm_num)).congr_deriv (by simp)
  have hdf : HasDerivAt f 1 (universalMoebius γ t 0) := by
    rw [universalMoebius_zero, ← hf.2.2]
    exact (hf.1.differentiableAt (isOpen_slitPlaneOne.mem_nhds zero_mem_slitPlaneOne)).hasDerivAt
  have hcomp : HasDerivAt (fun z ↦ f (universalMoebius γ t z)) (1 * γ) 0 := hdf.comp 0 hdω
  rw [(hcomp.const_mul γ⁻¹).deriv, one_mul, inv_mul_cancel₀ hγ]

/-- The class $\mathcal{R}_\alpha^{(\mathrm{u})}$ of universally prestarlike functions of order
$\alpha$ on `Complex.slitPlaneOne`. -/
def IsUniversallyPrestarlikeOfOrder (α : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedHolomorphicOn slitPlaneOne f ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℂ, γ ≠ 0 → ‖γ + (t : ℂ)‖ ≤ 1 →
      IsPrestarlikeOfOrder α (fun z ↦ γ⁻¹ * f (universalMoebius γ t z))

theorem isUniversallyPrestarlikeOfOrder_def {α : ℝ} {f : ℂ → ℂ} :
    IsUniversallyPrestarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn slitPlaneOne f ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℂ, γ ≠ 0 → ‖γ + (t : ℂ)‖ ≤ 1 →
        IsPrestarlikeOfOrder α (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) := Iff.rfl

@[simp, grind =] theorem isUniversallyPrestarlikeOfOrder_iff {α : ℝ} {f : ℂ → ℂ} :
    IsUniversallyPrestarlikeOfOrder α f ↔ IsNormalizedHolomorphicOn slitPlaneOne f ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ γ : ℂ, γ ≠ 0 → ‖γ + (t : ℂ)‖ ≤ 1 →
        IsPrestarlikeOfOrder α (fun z ↦ γ⁻¹ * f (universalMoebius γ t z)) := Iff.rfl

/-- Specialization at `t = 0, γ = 1`: universally prestarlike functions are prestarlike. -/
theorem IsUniversallyPrestarlikeOfOrder.isPrestarlikeOfOrder {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) : IsPrestarlikeOfOrder α f :=
  (hf.2 0 ⟨le_rfl, zero_le_one⟩ 1 one_ne_zero (by simp)).congr fun _ _ ↦ by
    simp [universalMoebius_apply]

/-- Every `f ∈ IsUniversallyPrestarlikeOfOrder α` forces `α < 1`. -/
theorem IsUniversallyPrestarlikeOfOrder.lt_one {α : ℝ} {f : ℂ → ℂ}
    (hf : IsUniversallyPrestarlikeOfOrder α f) : α < 1 := hf.isPrestarlikeOfOrder.lt_one

private lemma isPrestarlikeOfOrder_div_one_sub_mul {α : ℝ} (hα : α < 1) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    IsPrestarlikeOfOrder α (fun z : ℂ ↦ z / (1 - w * z)) ∧
      IsStarlikeOfOrder α (fun z : ℂ ↦ z * (1 - w * z) ^ (-((2 * (1 - α) : ℝ) : ℂ))) := by
  let c : ℝ := 2 * (1 - α); let h : ℂ → ℂ := fun z ↦ z * (1 - w * z) ^ (-(c : ℂ))
  have hwz : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖w * z‖ < 1 := fun z hz ↦ by
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg z) hw).trans_lt (mem_ball_zero_iff.mp hz)
  have hslit : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - w * z ∈ slitPlane := fun z hz ↦
    one_sub_mem_slitPlane_iff.mpr
      (ball_zero_one_subset_slitPlaneOne (mem_ball_zero_iff.mpr (hwz z hz)))
  have hne : ∀ z ∈ Metric.ball (0 : ℂ) 1, 1 - w * z ≠ 0 := fun z hz ↦ slitPlane_ne_zero (hslit z hz)
  have hsub : ∀ z : ℂ, HasDerivAt (fun u : ℂ ↦ 1 - w * u) (-w) z := fun z ↦ by
    simpa using ((hasDerivAt_id' z).const_mul w).const_sub 1
  have hh_at : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasDerivAt h
      ((1 - w * z) ^ (-(c : ℂ)) + z * ((c : ℂ) * w * (1 - w * z) ^ (-(c : ℂ) - 1))) z :=
    fun z hz ↦ ((hasDerivAt_id' z).fun_mul
      ((hsub z).cpow_const (c := -(c : ℂ)) (hslit z hz))).congr_deriv (by ring)
  have hh_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) h :=
    ⟨fun z hz ↦ (hh_at z hz).differentiableAt.differentiableWithinAt, by simp [h],
      by simpa using (hh_at 0 (mem_ball_self one_pos)).deriv⟩
  have hd_eq : Set.EqOn (dslope h 0) (fun z ↦ (1 - w * z) ^ (-(c : ℂ))) (Metric.ball 0 1) :=
    fun z _ ↦ by
      by_cases hz0 : z = 0
      · subst hz0; rw [dslope_same, hh_norm.2.2]; simp
      · rw [dslope_of_ne _ hz0, slope_def_field, hh_norm.2.1, sub_zero, sub_zero]
        simp [h, mul_div_cancel_left₀ _ hz0]
  have hh_star : IsStarlikeOfOrder α h := by
    refine ⟨hh_norm, fun z hz h0 ↦
      hne z hz ((cpow_eq_zero_iff _ _).mp ((hd_eq hz).symm.trans h0)).1, fun z hz ↦ ?_⟩
    have hpow_ne : (1 - w * z) ^ (-(c : ℂ)) ≠ 0 :=
      fun h0 ↦ hne z hz ((cpow_eq_zero_iff _ _).mp h0).1
    have hderiv : deriv (dslope h 0) z = (c : ℂ) * w * (1 - w * z) ^ (-(c : ℂ) - 1) := by
      rw [(hd_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq,
        ((hsub z).cpow_const (c := -(c : ℂ)) (hslit z hz)).deriv]; ring
    have hsimp : z * ((c : ℂ) * w * ((1 - w * z) ^ (-(c : ℂ)) * (1 - w * z)⁻¹)) /
        (1 - w * z) ^ (-(c : ℂ)) = (c : ℂ) * w * z / (1 - w * z) := by
      rw [div_eq_iff hpow_ne, div_eq_mul_inv]; ring
    have hlog : logDerivNormalized h z =
        (α : ℂ) + ((1 - α : ℝ) : ℂ) * cayleyCaratheodoryKernel (w * z) := by
      rw [logDerivNormalized_def, hderiv, hd_eq hz,
        show -(c : ℂ) - 1 = -(c : ℂ) + (-1 : ℂ) by ring, cpow_add _ _ (hne z hz), cpow_neg_one,
        hsimp, cayleyCaratheodoryKernel_apply, show (c : ℂ) = 2 * (1 - (α : ℂ)) by simp [c]]
      push_cast; field_simp [hne z hz]; ring
    rw [hlog, add_re, ofReal_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    nlinarith [sub_pos.mpr hα, isNormalizedCaratheodory_cayleyCaratheodoryKernel.re_pos
      (mem_ball_zero_iff.mpr (hwz z hz))]
  let g : ℂ → ℂ := fun z ↦ z / (1 - w * z)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    differentiableOn_id.div ((differentiableOn_const (1 : ℂ)).sub
      ((differentiableOn_const w).mul differentiableOn_id)) hne
  have hg_norm : IsNormalizedHolomorphicOn (Metric.ball 0 1) g :=
    ⟨hg_diff, by simp [g],
      (((hasDerivAt_id' (0 : ℂ)).fun_div (hsub 0) (by norm_num)).congr_deriv (by simp)).deriv⟩
  have hg_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ w ^ n * z ^ (n + 1)) (g z) := fun z hz ↦
    ((show HasSum (fun n : ℕ ↦ z * (w * z) ^ n) (g z) by
      simpa [g, div_eq_mul_inv] using
        (hasSum_geometric_of_norm_lt_one (hwz z hz)).mul_left z)).congr_fun
      fun _ ↦ by rw [mul_pow, pow_succ]; ring
  refine ⟨⟨hg_norm, hh_star.congr fun z hz ↦ ?_⟩, hh_star⟩
  exact ((hasSum_ruscheweyhOp c hg_diff hz).unique
    (((hasSum_one_sub_cpow_neg_ofReal c (mem_ball_zero_iff.mpr (hwz z hz))).mul_left z).congr_fun
      fun n ↦ by rw [taylorCoeffZero_succ_of_hasSum_shift hg_sum n, mul_pow, pow_succ]; ring)).symm

/-- Positive witness: `id` is starlike of every order `α < 1`. -/
theorem isStarlikeOfOrder_id {α : ℝ} (hα : α < 1) : IsStarlikeOfOrder α id :=
  (isPrestarlikeOfOrder_div_one_sub_mul hα (w := 0) (by norm_num)).2.congr fun _ _ ↦ by simp

/-- Positive witness: `ruscheweyhKernel (2 * (1 - α))` is starlike of order `α` for `α < 1`. -/
theorem isStarlikeOfOrder_ruscheweyhKernel {α : ℝ} (hα : α < 1) :
    IsStarlikeOfOrder α (ruscheweyhKernel (2 * (1 - α))) :=
  (isPrestarlikeOfOrder_div_one_sub_mul hα (w := 1) (by norm_num)).2.congr fun _ _ ↦ by
    simp [ruscheweyhKernel_apply]

/-- Positive witness: `id` is prestarlike of every order `α < 1`. -/
theorem isPrestarlikeOfOrder_id {α : ℝ} (hα : α < 1) : IsPrestarlikeOfOrder α id :=
  (isPrestarlikeOfOrder_div_one_sub_mul hα (w := 0) (by norm_num)).1.congr fun _ _ ↦ by simp

/-- Positive witness: `ruscheweyhKernel 1` is prestarlike of every order `α < 1`. -/
theorem isPrestarlikeOfOrder_ruscheweyhKernel_one {α : ℝ} (hα : α < 1) :
    IsPrestarlikeOfOrder α (ruscheweyhKernel 1) :=
  (isPrestarlikeOfOrder_div_one_sub_mul hα (w := 1) (by norm_num)).1.congr fun _ _ ↦ by
    simp [ruscheweyhKernel_apply, div_eq_mul_inv, cpow_neg_one]

/-- Positive witness: `id` is universally prestarlike of every order `α < 1`. -/
theorem isUniversallyPrestarlikeOfOrder_id {α : ℝ} (hα : α < 1) :
    IsUniversallyPrestarlikeOfOrder α id := by
  refine ⟨isNormalizedHolomorphicOn_id slitPlaneOne, fun t ht γ hγ _ ↦ ?_⟩
  have htw : ‖(t : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg ht.1]; exact ht.2
  exact (isPrestarlikeOfOrder_div_one_sub_mul hα htw).1.congr fun z _ ↦ by
    simp only [id_eq, universalMoebius_apply]; field_simp [hγ]

/-- Positive witness: `ruscheweyhKernel 1` is universally prestarlike of every order `α < 1`. -/
theorem isUniversallyPrestarlikeOfOrder_ruscheweyhKernel_one {α : ℝ} (hα : α < 1) :
    IsUniversallyPrestarlikeOfOrder α (ruscheweyhKernel 1) := by
  refine ⟨isNormalizedHolomorphicOn_slitPlaneOne_ruscheweyhKernel 1, fun t ht γ hγ hγt ↦ ?_⟩
  refine (isPrestarlikeOfOrder_div_one_sub_mul hα hγt).1.congr fun z hz ↦ ?_
  have hden1 : 1 - (t : ℂ) * z ≠ 0 := (isUnit_one_sub_of_norm_lt_one (by
    rw [norm_mul, norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.mp hz))).ne_zero
  have hsub_eq : 1 - γ * z / (1 - (t : ℂ) * z) =
      (1 - (γ + (t : ℂ)) * z) / (1 - (t : ℂ) * z) := by
    rw [eq_div_iff hden1, sub_mul, one_mul, div_mul_cancel₀ _ hden1]; ring
  dsimp only [ruscheweyhKernel_apply, universalMoebius_apply]
  rw [ofReal_one, cpow_neg_one, ← div_eq_mul_inv, hsub_eq, div_div_div_cancel_right₀ hden1,
    ← mul_div_assoc, inv_mul_cancel_left₀ hγ]

/-- Negative witness: `z ↦ z + 2 * z ^ 2` is not starlike of any order `α : ℝ`. -/
theorem not_isStarlikeOfOrder_add_two_mul_sq (α : ℝ) :
    ¬ IsStarlikeOfOrder α (fun z : ℂ ↦ z + 2 * z ^ 2) := fun hs ↦ by
  have hne := hs.2.1 (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
  rw [dslope_of_ne _ (by norm_num), slope_def_field] at hne; exact hne (by ring)

/-- Negative witness: `z ↦ z + 2 * z ^ 2` is not prestarlike of any order `α : ℝ`. -/
theorem not_isPrestarlikeOfOrder_add_two_mul_sq (α : ℝ) :
    ¬ IsPrestarlikeOfOrder α (fun z : ℂ ↦ z + 2 * z ^ 2) := by
  intro hp; let c : ℝ := 2 * (1 - α)
  have hc : 0 < c := by dsimp [c]; linarith [hp.lt_one]
  let f : ℂ → ℂ := fun z ↦ z + 2 * z ^ 2
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const 2).mul (differentiableOn_id.pow 2))
  let b : ℕ → ℂ := fun n ↦ match n with | 0 => 1 | 1 => 2 | _ + 2 => 0
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ b n * z ^ (n + 1)) (f z) :=
    fun z _ ↦ by
      have h0 : HasSum (fun n : ℕ ↦ b n * z ^ (n + 1)) (∑ n ∈ Finset.range 2, b n * z ^ (n + 1)) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
          simp [b, show 2 + m = m + 2 by omega]
      simpa [Finset.sum_range_succ, b, f] using h0
  have hcoeff := taylorCoeffZero_succ_of_hasSum_shift hf_sum
  have hR_eq : Set.EqOn (ruscheweyhOp c f) (fun z ↦ z + (2 * (c : ℂ)) * z ^ 2)
      (Metric.ball 0 1) := fun z hz ↦ by
    have h0 : HasSum (fun n : ℕ ↦ (((ascPochhammer ℝ n).eval c / (n.factorial : ℝ) : ℝ) : ℂ) *
        taylorCoeffZero f (n + 1) * z ^ (n + 1))
        (∑ n ∈ Finset.range 2, (((ascPochhammer ℝ n).eval c / (n.factorial : ℝ) : ℝ) : ℂ) *
          taylorCoeffZero f (n + 1) * z ^ (n + 1)) :=
      hasSum_sum_of_ne_finset_zero fun n hn ↦ by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hn))
        rw [hcoeff (2 + m)]; simp [b, show 2 + m = m + 2 by omega]
    rw [(hasSum_ruscheweyhOp c hf_diff hz).unique h0]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hcoeff, b,
      ascPochhammer_zero, ascPochhammer_one, Polynomial.eval_one, Polynomial.eval_X,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, div_one, ofReal_one, one_mul, pow_one]
    ring
  have hs := hp.2.congr hR_eq
  by_cases hc1 : 1 ≤ c
  · have h2c : (2 * (c : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr hc.ne')
    have hz0 : (-(2 * (c : ℂ))⁻¹) ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h2c)
    have hne := hs.2.1 (-(2 * (c : ℂ))⁻¹) (by
      rw [mem_ball_zero_iff, norm_neg, norm_inv, norm_mul, norm_ofNat, norm_real,
        Real.norm_of_nonneg hc.le, inv_lt_one_iff₀]; exact Or.inr (by linarith))
    rw [dslope_of_ne _ hz0, slope_def_field] at hne; exact hne (by field_simp [hz0, h2c]; ring)
  · push Not at hc1
    have hlt := hs.2.2 (-1 / 2) (by rw [mem_ball_zero_iff]; norm_num)
    have hd_eq : dslope (fun z : ℂ ↦ z + (2 * (c : ℂ)) * z ^ 2) 0 =
        fun z ↦ 1 + (2 * (c : ℂ)) * z := funext fun z ↦ by
      by_cases hz : z = 0
      · subst hz; rw [dslope_same, hs.1.2.2]; simp
      · rw [dslope_of_ne _ hz, slope_def_field]; field_simp [hz]; ring
    have hderiv : deriv (dslope (fun z : ℂ ↦ z + (2 * (c : ℂ)) * z ^ 2) 0) (-1 / 2) =
        2 * (c : ℂ) := by
      rw [hd_eq]; exact (by simpa using ((hasDerivAt_id' (-1 / 2 : ℂ)).const_mul
        (2 * (c : ℂ))).const_add 1 : HasDerivAt _ _ _).deriv
    rw [logDerivNormalized_def, hderiv, hd_eq] at hlt; dsimp only at hlt
    have h1c : (1 - (c : ℂ)) ≠ 0 := by exact_mod_cast (sub_pos.mpr hc1).ne'
    have hval : (1 + (-1 / 2 : ℂ) * (2 * (c : ℂ)) / (1 + (2 * (c : ℂ)) * (-1 / 2))) =
        ((1 - c / (1 - c) : ℝ) : ℂ) := by
      rw [show 1 + 2 * (c : ℂ) * (-1 / 2) = 1 - (c : ℂ) by ring]; push_cast; field_simp [h1c]; ring
    rw [hval, ofReal_re, show α = 1 - c / 2 by dsimp [c]; ring] at hlt
    have hcontra : c / (1 - c) < c / 2 := by linarith
    rw [div_lt_div_iff₀ (sub_pos.mpr hc1) two_pos] at hcontra; nlinarith

/-- Negative witness: `z ↦ z + 2 * z ^ 2` is not universally prestarlike of any order `α : ℝ`. -/
theorem not_isUniversallyPrestarlikeOfOrder_add_two_mul_sq (α : ℝ) :
    ¬ IsUniversallyPrestarlikeOfOrder α (fun z : ℂ ↦ z + 2 * z ^ 2) := fun h ↦
  not_isPrestarlikeOfOrder_add_two_mul_sq α h.isPrestarlikeOfOrder

end Complex
