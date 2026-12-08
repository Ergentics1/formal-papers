module

public import PaperLib.Geometry.GeometricFlowsMinMax.GeodesicInterpolation
public import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal
public import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
public import TauCeti.Geometry.Manifold.Riemannian.Section
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Jet
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Matrix.PosDef

/-!
# Coordinate Estimates for Metric Families with Exponentially Decaying Derivatives

This file provides analytical and chart-coordinate estimates for studying 1-parameter families of
Riemannian metrics `g(τ)` with exponentially decaying time derivatives `h(τ) = ∂_τ g(τ)`:

1. **Exponential Gronwall & Cauchy bounds**: 1D normed-space Gronwall
   (`norm_le_of_norm_deriv_le_exp`), Cauchy (`norm_sub_le_of_norm_deriv_le_exp`), and uniform
   convergence (`tendstoUniformlyOn_of_norm_deriv_le_exp`) estimates for functions with
   exponentially decaying derivatives.
2. **Coordinate derivative bounds**: iterated Fréchet derivative bounds on open sets for
   directional derivatives, finite sums and products, reciprocals, symmetric matrix determinant
   lower bounds (`det_ge_pow_of_quadratic_ge`), and commutation of `∂_τ` with spatial
   `iteratedFDeriv` (`hasDerivAt_iteratedFDeriv_prod_right`).
3. **Metric equivalence & chart coordinate formulas**: global uniform metric equivalence on
   `[τ₀, ∞) × M` (`metric_equiv_of_exp_decay_deriv`), the coordinate formula for `covFormDeriv`
   in a chart frame (`fderiv_covForm_chart_comp`), and iterated derivative bounds for matrix
   inverses and Christoffel jets (`christoffel_jet_deriv_bounds`).
-/

public noncomputable section

open Bundle CovariantDerivative FiberBundle Filter Function Manifold Matrix Module Set Topology
open scoped ContDiff InnerProductSpace Manifold Nat RealInnerProductSpace TauCeti Topology

namespace TauCeti.Manifold

/-! ### 1. Exponential Gronwall and Cauchy Estimates -/

section ExpGronwall

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **Integrable exponential Gronwall bound** in an arbitrary normed space `W`:
if `f : ℝ → W` satisfies `HasDerivAt f (f' τ) τ` and
`‖f' τ‖ ≤ a exp(-α τ) + b exp(-β τ) ‖f τ‖` for all `τ ≥ τ₀` (`a, b ≥ 0`, `α, β > 0`),
then `‖f τ‖` is uniformly bounded on `[τ₀, ∞)` by an explicit constant depending only on
`‖f τ₀‖, a, b, α, β, τ₀`. -/
theorem norm_le_of_norm_deriv_le_exp {f f' : ℝ → W} {τ₀ a b α β : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ τ ≥ τ₀, HasDerivAt f (f' τ) τ)
    (hbd : ∀ τ ≥ τ₀,
      ‖f' τ‖ ≤ a * Real.exp (-α * τ) + b * Real.exp (-β * τ) * ‖f τ‖)
    {τ : ℝ} (hτ : τ₀ ≤ τ) :
    ‖f τ‖ ≤
      gronwallBound ‖f τ₀‖ (b * Real.exp (-(β - min α β) * τ₀))
        (a * Real.exp (-(α - min α β) * τ₀))
        ((min α β)⁻¹ * Real.exp (-min α β * τ₀)) := by
  let γ : ℝ := min α β
  have hγ : 0 < γ := lt_min hα hβ
  have hγα : γ ≤ α := min_le_left α β
  have hγβ : γ ≤ β := min_le_right α β
  let E₀ : ℝ := Real.exp (-γ * τ₀)
  have hE₀ : 0 < E₀ := Real.exp_pos _
  let s_end : ℝ := γ⁻¹ * (E₀ - Real.exp (-γ * τ))
  have hs_nn : 0 ≤ s_end := by
    dsimp only [s_end, E₀]
    have hle : Real.exp (-γ * τ) ≤ Real.exp (-γ * τ₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (sub_nonneg.mpr hle)
  have hs_le : s_end ≤ γ⁻¹ * E₀ := by
    dsimp only [s_end]
    have hpos : 0 < Real.exp (-γ * τ) := Real.exp_pos _
    exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hγ.le)
  let σ : ℝ → ℝ := fun s ↦ -γ⁻¹ * Real.log (E₀ - γ * s)
  have hden_pos (s : ℝ) (hs : s ≤ s_end) : 0 < E₀ - γ * s := by
    have h1 : γ * s ≤ γ * s_end := mul_le_mul_of_nonneg_left hs hγ.le
    have h2 : γ * s_end = E₀ - Real.exp (-γ * τ) := by
      dsimp only [s_end]; field_simp [hγ.ne']
    linarith [Real.exp_pos (-γ * τ)]
  have hσ_ge (s : ℝ) (hs : s ∈ Icc 0 s_end) : τ₀ ≤ σ s := by
    have hdp : 0 < E₀ - γ * s := hden_pos s hs.2
    have hle : E₀ - γ * s ≤ E₀ := by nlinarith [hs.1]
    have hlog : Real.log (E₀ - γ * s) ≤ Real.log E₀ := Real.log_le_log hdp hle
    have hlogE : Real.log E₀ = -γ * τ₀ := Real.log_exp _
    rw [hlogE] at hlog
    dsimp only [σ]
    have hmul : (-γ⁻¹) * (-γ * τ₀) ≤ (-γ⁻¹) * Real.log (E₀ - γ * s) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hγ.le))
    have hsimp : (-γ⁻¹) * (-γ * τ₀) = τ₀ := by field_simp [hγ.ne']
    linarith
  have hσ_deriv (s : ℝ) (hs : s ∈ Icc 0 s_end) :
      HasDerivAt σ (Real.exp (γ * σ s)) s := by
    have hdp : 0 < E₀ - γ * s := hden_pos s hs.2
    have hlin : HasDerivAt (fun r : ℝ ↦ E₀ - γ * r) (-γ) s := by
      have h1 : HasDerivAt (fun r : ℝ ↦ E₀ - γ * r) (0 - γ * 1) s :=
        (hasDerivAt_const s E₀).fun_sub ((hasDerivAt_id' s).const_mul γ)
      exact h1.congr_deriv (by ring)
    have hlog := hlin.log hdp.ne'
    have hmul := hlog.const_mul (-γ⁻¹)
    refine hmul.congr_deriv ?_
    have hexp : Real.exp (γ * σ s) = (E₀ - γ * s)⁻¹ := by
      dsimp only [σ]
      have harg : γ * (-γ⁻¹ * Real.log (E₀ - γ * s)) = -Real.log (E₀ - γ * s) := by
        field_simp [hγ.ne']
      rw [harg, Real.exp_neg, Real.exp_log hdp]
    rw [hexp]; field_simp [hγ.ne', hdp.ne']
  let g : ℝ → W := fun s ↦ f (σ s)
  let g' : ℝ → W := fun s ↦ Real.exp (γ * σ s) • f' (σ s)
  let K : ℝ := b * Real.exp (-(β - γ) * τ₀)
  let ε : ℝ := a * Real.exp (-(α - γ) * τ₀)
  have hg_deriv (s : ℝ) (hs : s ∈ Icc 0 s_end) : HasDerivAt g (g' s) s := by
    have h1 := (hf (σ s) (hσ_ge s hs)).scomp s (hσ_deriv s hs)
    simpa only [g, g', Function.comp_def] using h1
  have hg_cont : ContinuousOn g (Icc 0 s_end) :=
    fun s hs ↦ (hg_deriv s hs).continuousAt.continuousWithinAt
  have hg_norm_le (s : ℝ) (hs : s ∈ Ico 0 s_end) : ‖g' s‖ ≤ K * ‖g s‖ + ε := by
    have hs_cc : s ∈ Icc 0 s_end := ⟨hs.1, hs.2.le⟩
    have hge : τ₀ ≤ σ s := hσ_ge s hs_cc
    have hexp_pos : 0 < Real.exp (γ * σ s) := Real.exp_pos _
    rw [show ‖g' s‖ = Real.exp (γ * σ s) * ‖f' (σ s)‖ by
      dsimp only [g']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp_pos]]
    have h1 := mul_le_mul_of_nonneg_left (hbd (σ s) hge) hexp_pos.le
    have hα_exp :
        Real.exp (γ * σ s) * Real.exp (-α * σ s) ≤ Real.exp (-(α - γ) * τ₀) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hβ_exp :
        Real.exp (γ * σ s) * Real.exp (-β * σ s) ≤ Real.exp (-(β - γ) * τ₀) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (γ * σ s) * ‖f' (σ s)‖
        ≤ Real.exp (γ * σ s) * (a * Real.exp (-α * σ s) +
            b * Real.exp (-β * σ s) * ‖f (σ s)‖) := h1
      _ = a * (Real.exp (γ * σ s) * Real.exp (-α * σ s)) +
            b * (Real.exp (γ * σ s) * Real.exp (-β * σ s)) * ‖g s‖ := by
          dsimp only [g]; ring
      _ ≤ a * Real.exp (-(α - γ) * τ₀) + b * Real.exp (-(β - γ) * τ₀) * ‖g s‖ := by
          gcongr
      _ = K * ‖g s‖ + ε := by dsimp only [K, ε]; ring
  have hg0 : ‖g 0‖ ≤ ‖f τ₀‖ := by
    have hσ0 : σ 0 = τ₀ := by
      dsimp only [σ, E₀]; rw [mul_zero, sub_zero, Real.log_exp]; field_simp [hγ.ne']
    simp only [g, hσ0, le_rfl]
  have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
    (f := g) (f' := g') (δ := ‖f τ₀‖) (K := K) (ε := ε) (a := 0) (b := s_end)
    hg_cont
    (fun s hs ↦ (hg_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
    hg0 hg_norm_le s_end (right_mem_Icc.mpr hs_nn)
  have hσ_end : σ s_end = τ := by
    dsimp only [σ, s_end]
    have hsub : E₀ - γ * (γ⁻¹ * (E₀ - Real.exp (-γ * τ))) = Real.exp (-γ * τ) := by
      field_simp [hγ.ne']; ring
    rw [hsub, Real.log_exp]; field_simp [hγ.ne']
  rw [show g s_end = f τ by simp only [g, hσ_end], sub_zero] at hgron
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hmono :
      gronwallBound ‖f τ₀‖ K ε s_end ≤ gronwallBound ‖f τ₀‖ K ε (γ⁻¹ * E₀) := by
    rcases eq_or_lt_of_le hK_nn with hK0 | hKpos
    · rw [← hK0, gronwallBound_K0]
      dsimp only; nlinarith
    · rw [gronwallBound_of_K_ne_0 hKpos.ne']
      dsimp only
      have hexp : Real.exp (K * s_end) ≤ Real.exp (K * (γ⁻¹ * E₀)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs_le hKpos.le)
      have h1 : 0 ≤ ‖f τ₀‖ := norm_nonneg _
      have h2 : 0 ≤ ε / K := div_nonneg hε_nn hKpos.le
      nlinarith
  exact le_trans hgron hmono

/-- **Exponential Cauchy bound**: if `‖f' τ‖ ≤ A exp(-α τ)` for all `τ ≥ τ₀` (`A ≥ 0`, `α > 0`),
then `‖f τ₂ - f τ₁‖ ≤ (A / α) exp(-α τ₁)` for all `τ₀ ≤ τ₁ ≤ τ₂`. -/
theorem norm_sub_le_of_norm_deriv_le_exp {f f' : ℝ → W} {τ₀ A α : ℝ}
    (hA : 0 ≤ A) (hα : 0 < α)
    (hf : ∀ τ ≥ τ₀, HasDerivAt f (f' τ) τ)
    (hbd : ∀ τ ≥ τ₀, ‖f' τ‖ ≤ A * Real.exp (-α * τ))
    {τ₁ τ₂ : ℝ} (hτ₁ : τ₀ ≤ τ₁) (h12 : τ₁ ≤ τ₂) :
    ‖f τ₂ - f τ₁‖ ≤ (A / α) * Real.exp (-α * τ₁) := by
  let u₁ : ℝ := -α⁻¹ * Real.exp (-α * τ₁)
  let u₂ : ℝ := -α⁻¹ * Real.exp (-α * τ₂)
  have hu12 : u₁ ≤ u₂ := by
    dsimp only [u₁, u₂]
    have hle : Real.exp (-α * τ₂) ≤ Real.exp (-α * τ₁) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact mul_le_mul_of_nonpos_left hle (neg_nonpos.mpr (inv_nonneg.mpr hα.le))
  let σ : ℝ → ℝ := fun u ↦ -α⁻¹ * Real.log (-α * u)
  have hneg_pos (u : ℝ) (hu : u ∈ Icc u₁ u₂) : 0 < -α * u := by
    have h1 : -α * u₂ ≤ -α * u := mul_le_mul_of_nonpos_left hu.2 (neg_nonpos.mpr hα.le)
    have h2 : -α * u₂ = Real.exp (-α * τ₂) := by dsimp only [u₂]; field_simp [hα.ne']
    linarith [Real.exp_pos (-α * τ₂)]
  have hσ_ge (u : ℝ) (hu : u ∈ Icc u₁ u₂) : τ₀ ≤ σ u := by
    have hnp : 0 < -α * u := hneg_pos u hu
    have hle : -α * u ≤ -α * u₁ := mul_le_mul_of_nonpos_left hu.1 (neg_nonpos.mpr hα.le)
    have h1 : -α * u₁ = Real.exp (-α * τ₁) := by dsimp only [u₁]; field_simp [hα.ne']
    rw [h1] at hle
    have hlog := Real.log_le_log hnp hle
    rw [Real.log_exp] at hlog
    have hmul : (-α⁻¹) * (-α * τ₁) ≤ (-α⁻¹) * Real.log (-α * u) :=
      mul_le_mul_of_nonpos_left hlog (neg_nonpos.mpr (inv_nonneg.mpr hα.le))
    have hsimp : (-α⁻¹) * (-α * τ₁) = τ₁ := by field_simp [hα.ne']
    dsimp only [σ]; linarith
  have hσ_deriv (u : ℝ) (hu : u ∈ Icc u₁ u₂) : HasDerivAt σ (Real.exp (α * σ u)) u := by
    have hnp : 0 < -α * u := hneg_pos u hu
    have hlin : HasDerivAt (fun r : ℝ ↦ -α * r) (-α) u := by
      simpa using (hasDerivAt_id' u).const_mul (-α)
    have hmul := (hlin.log hnp.ne').const_mul (-α⁻¹)
    refine hmul.congr_deriv ?_
    have hexp : Real.exp (α * σ u) = (-α * u)⁻¹ := by
      dsimp only [σ]
      have harg : α * (-α⁻¹ * Real.log (-α * u)) = -Real.log (-α * u) := by
        field_simp [hα.ne']
      rw [harg, Real.exp_neg, Real.exp_log hnp]
    rw [hexp]; field_simp [hα.ne', hnp.ne']
  let g : ℝ → W := fun u ↦ f (σ u)
  let g' : ℝ → W := fun u ↦ Real.exp (α * σ u) • f' (σ u)
  have hg_deriv (u : ℝ) (hu : u ∈ Icc u₁ u₂) :
      HasDerivWithinAt g (g' u) (Icc u₁ u₂) u := by
    have h1 := (hf (σ u) (hσ_ge u hu)).scomp u (hσ_deriv u hu)
    simpa only [g, g', Function.comp_def] using h1.hasDerivWithinAt
  have hg_bd (u : ℝ) (hu : u ∈ Icc u₁ u₂) : ‖g' u‖ ≤ A := by
    have hexp_pos : 0 < Real.exp (α * σ u) := Real.exp_pos _
    rw [show ‖g' u‖ = Real.exp (α * σ u) * ‖f' (σ u)‖ by
      dsimp only [g']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hexp_pos]]
    calc Real.exp (α * σ u) * ‖f' (σ u)‖
        ≤ Real.exp (α * σ u) * (A * Real.exp (-α * σ u)) :=
          mul_le_mul_of_nonneg_left (hbd (σ u) (hσ_ge u hu)) hexp_pos.le
      _ = A * (Real.exp (α * σ u) * Real.exp (-α * σ u)) := by ring
      _ = A := by rw [← Real.exp_add]; simp
  have hmvt := (convex_Icc u₁ u₂).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bd
    (left_mem_Icc.mpr hu12) (right_mem_Icc.mpr hu12)
  have hσ1 : σ u₁ = τ₁ := by
    dsimp only [σ, u₁]
    have hmul : -α * (-α⁻¹ * Real.exp (-α * τ₁)) = Real.exp (-α * τ₁) := by
      field_simp [hα.ne']
    rw [hmul, Real.log_exp]; field_simp [hα.ne']
  have hσ2 : σ u₂ = τ₂ := by
    dsimp only [σ, u₂]
    have hmul : -α * (-α⁻¹ * Real.exp (-α * τ₂)) = Real.exp (-α * τ₂) := by
      field_simp [hα.ne']
    rw [hmul, Real.log_exp]; field_simp [hα.ne']
  have hgu2 : g u₂ = f τ₂ := by simp only [g, hσ2]
  have hgu1 : g u₁ = f τ₁ := by simp only [g, hσ1]
  rw [hgu2, hgu1] at hmvt
  have hdist : ‖u₂ - u₁‖ ≤ α⁻¹ * Real.exp (-α * τ₁) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu12)]
    dsimp only [u₁, u₂]
    have hpos : 0 < α⁻¹ * Real.exp (-α * τ₂) := by positivity
    linarith
  calc ‖f τ₂ - f τ₁‖ ≤ A * ‖u₂ - u₁‖ := hmvt
    _ ≤ A * (α⁻¹ * Real.exp (-α * τ₁)) := mul_le_mul_of_nonneg_left hdist hA
    _ = (A / α) * Real.exp (-α * τ₁) := by ring

/-- Uniform convergence on `K` as `τ → ∞` for a family with uniformly exponentially decaying
time derivative valued in a complete normed space `W`. -/
theorem tendstoUniformlyOn_of_norm_deriv_le_exp [CompleteSpace W] {X : Type*} {K : Set X}
    {F F' : ℝ → X → W} {τ₀ A α : ℝ} (hA : 0 ≤ A) (hα : 0 < α)
    (hF : ∀ z ∈ K, ∀ τ ≥ τ₀, HasDerivAt (fun s ↦ F s z) (F' τ z) τ)
    (hbd : ∀ z ∈ K, ∀ τ ≥ τ₀, ‖F' τ z‖ ≤ A * Real.exp (-α * τ)) :
    ∃ L : X → W, TendstoUniformlyOn F L atTop K := by
  have hcauchy : ∀ z ∈ K, CauchySeq (fun n : ℕ ↦ F (τ₀ + (n : ℝ)) z) := by
    intro z hz
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ (A / α) * Real.exp (-α * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (A / α)
    obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (max T τ₀ - τ₀)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [dist_eq_norm]
    wlog hmn : m ≤ n generalizing m n
    · rw [norm_sub_rev]; exact this n hn m hm (le_of_not_ge hmn)
    have hτ₁ : τ₀ ≤ τ₀ + (m : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg m)
    have h12 : τ₀ + (m : ℝ) ≤ τ₀ + (n : ℝ) := by gcongr
    have hsub := norm_sub_le_of_norm_deriv_le_exp hA hα (hF z hz) (hbd z hz) hτ₁ h12
    have hgeT : T ≤ τ₀ + (m : ℝ) := by
      have hmN : (N : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
      linarith [le_max_left T τ₀]
    have hlt := hT (τ₀ + (m : ℝ)) hgeT
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
    rw [norm_sub_rev]
    exact lt_of_le_of_lt hsub hlt
  have hex : ∀ z ∈ K, ∃ l : W, Tendsto (fun τ ↦ F τ z) atTop (𝓝 l) := by
    intro z hz
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (hcauchy z hz)
    refine ⟨l, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hlim : Tendsto (fun t : ℝ ↦ (A / α) * Real.exp (-α * t)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (A / α)
    obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hl) (ε / 2) (half_pos hε)
    let T : ℝ := max (max T₁ τ₀) (τ₀ + (N : ℝ))
    refine ⟨T, fun τ hτ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max (τ - τ₀) (N : ℝ))
    have hnN : N ≤ n := Nat.le_of_lt (Nat.cast_lt.mp (lt_of_le_of_lt (le_max_right _ _) hn))
    have hτn : τ ≤ τ₀ + (n : ℝ) := by linarith [le_max_left (τ - τ₀) (N : ℝ)]
    have hτge : τ₀ ≤ τ := le_trans (le_trans (le_max_right T₁ τ₀) (le_max_left _ _)) hτ
    have hτT₁ : T₁ ≤ τ := le_trans (le_trans (le_max_left T₁ τ₀) (le_max_left _ _)) hτ
    have h1 := norm_sub_le_of_norm_deriv_le_exp hA hα (hF z hz) (hbd z hz) hτge hτn
    have h2 := hT₁ τ hτT₁
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    have h3 := hN n hnN
    rw [dist_eq_norm] at h3 ⊢
    let fn := F (τ₀ + (n : ℝ)) z
    calc ‖F τ z - l‖ = ‖(F τ z - fn) + (fn - l)‖ := by congr 1; abel
      _ ≤ ‖F τ z - fn‖ + ‖fn - l‖ := norm_add_le _ _
      _ = ‖fn - F τ z‖ + ‖fn - l‖ := by rw [norm_sub_rev]
      _ < ε / 2 + ε / 2 := add_lt_add (lt_of_le_of_lt h1 h2) h3
      _ = ε := add_halves ε
  classical
  let L : X → W := fun z ↦ if hz : z ∈ K then (hex z hz).choose else 0
  refine ⟨L, ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun t : ℝ ↦ (A / α) * Real.exp (-α * t)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ -α * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hα) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (A / α)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine Filter.eventually_atTop.mpr ⟨max T₁ τ₀, fun τ hτ z hz ↦ ?_⟩
  have hτge : τ₀ ≤ τ := le_trans (le_max_right T₁ τ₀) hτ
  have hτT₁ : T₁ ≤ τ := le_trans (le_max_left T₁ τ₀) hτ
  have hLz : Tendsto (fun s ↦ F s z) atTop (𝓝 (L z)) := by
    simpa only [L, dite_eq_left hz] using (hex z hz).choose_spec
  have hbd_lim : ‖L z - F τ z‖ ≤ (A / α) * Real.exp (-α * τ) := by
    have ht : Tendsto (fun s ↦ ‖F s z - F τ z‖) atTop (𝓝 ‖L z - F τ z‖) :=
      (hLz.sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (Filter.eventually_atTop.mpr ⟨τ, fun s hs ↦
      norm_sub_le_of_norm_deriv_le_exp hA hα (hF z hz) (hbd z hz) hτge hs⟩)
  have h2 := hT₁ τ hτT₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
  rw [dist_eq_norm]
  linarith

end ExpGronwall

/-! ### 2. Open-Set Iterated Derivative Bounds and Commuting Time/Space Derivatives -/

section IteratedFDerivTools

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open set `V`, iterated derivatives commute with a fixed directional derivative. -/
theorem iteratedFDeriv_fderiv_apply_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V) {f : E → F} (hf : ContDiffOn ℝ ∞ f V)
    (i : ℕ) (v : E) {x : E} (hx : x ∈ V) :
    iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) x =
      fderiv ℝ (iteratedFDeriv ℝ i f) x v := by
  induction i generalizing x with
  | zero =>
    ext m
    simp [iteratedFDeriv_zero_eq_comp, LinearIsometryEquiv.comp_fderiv]
  | succ i ih =>
    have hg : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ i f) V := fun y hy ↦
      ((hf.contDiffAt (hV.mem_nhds hy)).iteratedFDeriv_right (m := ∞) (by simp)).contDiffWithinAt
    have hD : DifferentiableAt ℝ (fderiv ℝ (iteratedFDeriv ℝ i f)) x :=
      ((hg.fderiv_of_isOpen (m := ∞) hV (by simp)).contDiffAt
        (hV.mem_nhds hx)).differentiableAt (by simp)
    have hfun : iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (iteratedFDeriv ℝ i f) y v :=
      Filter.eventually_of_mem (hV.mem_nhds hx) fun y hy ↦ ih hy
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      hfun.fderiv_eq]
    have hcomp := LinearIsometryEquiv.comp_fderiv (𝕜 := ℝ)
      (iso := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (i + 1) => E) F).symm)
      (f := fderiv ℝ (iteratedFDeriv ℝ i f)) (x := x)
    rw [hcomp, ContinuousLinearMap.comp_apply]
    simp only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    congr 1
    ext w : 1
    rw [TauCeti.fderiv_clm_apply_const_apply hD]
    exact (hg.contDiffAt (hV.mem_nhds hx)).isSymmSndFDerivAt (by simp) w v

/-- On an open set `V`, `‖D^i (y ↦ Df(y) v) x‖ ≤ ‖D^{i+1} f x‖ * ‖v‖`. -/
theorem norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V) {f : E → F} (hf : ContDiffOn ℝ ∞ f V)
    (i : ℕ) (v : E) {x : E} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ i (fun y ↦ fderiv ℝ f y v) x‖ ≤
      ‖iteratedFDeriv ℝ (i + 1) f x‖ * ‖v‖ := by
  rw [iteratedFDeriv_fderiv_apply_of_contDiffOn hV hf i v hx, ← norm_fderiv_iteratedFDeriv]
  exact (fderiv ℝ (iteratedFDeriv ℝ i f) x).le_opNorm v

/-- On an open set `V`, `‖D^{r+1} f x‖` is controlled by the `D^r` norms of the coordinate
partial derivatives `y ↦ Df(y) (b i)` in any finite basis `b` of `E`. -/
theorem norm_iteratedFDeriv_succ_le_sum_basis {ι : Type*} [Fintype ι] [FiniteDimensional ℝ E]
    (b : Module.Basis ι ℝ E) {V : Set E} (hV : IsOpen V) {f : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (r : ℕ) {x : E} (hx : x ∈ V) :
    ‖iteratedFDeriv ℝ (r + 1) f x‖ ≤
      ∑ i : ι, ‖(b.coord i).toContinuousLinearMap‖ *
        ‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ f y (b i)) x‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg fun i _ ↦ by positivity)
    fun m ↦ ?_
  have hstep : iteratedFDeriv ℝ (r + 1) f x m =
      fderiv ℝ (iteratedFDeriv ℝ r f) x (m 0) (Fin.tail m) := by
    rw [iteratedFDeriv_succ_eq_comp_left]; rfl
  rw [hstep, ← b.sum_repr (m 0), map_sum]
  simp only [sum_apply, map_smul, smul_apply, smul_eq_mul]
  let g (i : ι) := fderiv ℝ (iteratedFDeriv ℝ r f) x (b i) (Fin.tail m)
  calc ‖∑ i : ι, (b.repr (m 0) i) * g i‖
      ≤ ∑ i : ι, ‖(b.repr (m 0) i) * g i‖ := norm_sum_le _ _
    _ ≤ ∑ i : ι, (‖(b.coord i).toContinuousLinearMap‖ * ‖m 0‖) *
          (‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ f y (b i)) x‖ *
            ∏ j : Fin r, ‖Fin.tail m j‖) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        dsimp only [g]
        rw [norm_mul, ← iteratedFDeriv_fderiv_apply_of_contDiffOn hV hf r (b i) hx]
        refine mul_le_mul ?_ (ContinuousMultilinearMap.le_opNorm _ _)
          (norm_nonneg _) (by positivity)
        exact (b.coord i).toContinuousLinearMap.le_opNorm (m 0)
    _ = (∑ i : ι, ‖(b.coord i).toContinuousLinearMap‖ *
          ‖iteratedFDeriv ℝ r (fun y ↦ fderiv ℝ f y (b i)) x‖) *
          ∏ j : Fin (r + 1), ‖m j‖ := by
        rw [Fin.prod_univ_succ, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [Fin.tail]; ring

/-- Open-set version of `norm_iteratedFDeriv_mul_le`: product bound at `x ∈ V` (`IsOpen V`). -/
theorem norm_iteratedFDeriv_mul_le_of_isOpen {V : Set E} (hV : IsOpen V) {f g : E → ℝ}
    (hf : ContDiffOn ℝ ∞ f V) (hg : ContDiffOn ℝ ∞ g V) {x : E} (hx : x ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
        ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  have h := norm_iteratedFDerivWithin_mul_le hf hg hV.uniqueDiffOn hx (n := n) (by simp)
  simpa only [iteratedFDerivWithin_of_isOpen _ hV hx] using h

/-- Open-set reciprocal bound: if `p : E → ℝ` is `C^∞` on open `V`, `0 < ε ≤ 1`, `ε ≤ p x`,
`1 ≤ C`, and `‖D^i p x‖ ≤ C` for `1 ≤ i ≤ k`, then `‖D^k (p⁻¹) x‖ ≤ (k!)² C^k / ε^(k+1)`. -/
theorem norm_iteratedFDeriv_inv_le_of_isOpen {V : Set E} (hV : IsOpen V) {p : E → ℝ}
    (hp : ContDiffOn ℝ ∞ p V) {x : E} (hx : x ∈ V) {k : ℕ} {ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hpx : ε ≤ p x) (hC : 1 ≤ C)
    (hD : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i p x‖ ≤ C) :
    ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖ ≤
      (k ! : ℝ) ^ 2 * C ^ k / ε ^ (k + 1) := by
  let s : Set E := V ∩ p ⁻¹' Ioi 0
  have hsopen : IsOpen s := hV.inter (hp.continuousOn.isOpen_inter_preimage hV isOpen_Ioi)
    |> fun h ↦ by simpa [s, inter_assoc, inter_self] using h
  have hxs : x ∈ s := ⟨hx, lt_of_lt_of_le hε hpx⟩
  have hps : ContDiffOn ℝ k p s := (hp.mono inter_subset_left).of_le (by simp)
  have hinv : ContDiffOn ℝ k (fun y : ℝ ↦ y⁻¹) (Ioi 0) :=
    contDiffOn_id.inv fun y hy ↦ (mem_Ioi.mp hy).ne'
  have hbound : ∀ i, i ≤ k →
      ‖iteratedFDerivWithin ℝ i (fun y : ℝ ↦ y⁻¹) (Ioi 0) (p x)‖ ≤
        (k ! : ℝ) / ε ^ (k + 1) := by
    intro i hi
    rw [iteratedFDerivWithin_of_isOpen i isOpen_Ioi hxs.2, TauCeti.norm_iteratedFDeriv_inv,
      Real.norm_of_nonneg (le_of_lt hxs.2)]
    calc (i ! : ℝ) / p x ^ (i + 1) ≤ (i ! : ℝ) / ε ^ (i + 1) := by gcongr
      _ ≤ (k ! : ℝ) / ε ^ (i + 1) := by gcongr
      _ ≤ (k ! : ℝ) / ε ^ (k + 1) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_of_le_one hε.le hε₁ (by omega))
  have hpow : ∀ i, 1 ≤ i → i ≤ k → ‖iteratedFDerivWithin ℝ i p s x‖ ≤ C ^ i := by
    intro i hi₁ hi
    rw [iteratedFDerivWithin_of_isOpen i hsopen hxs]
    exact (hD i hi₁ hi).trans (le_self_pow₀ hC (by omega))
  have h := norm_iteratedFDerivWithin_comp_le hinv hps le_rfl (uniqueDiffOn_Ioi 0)
    hsopen.uniqueDiffOn (fun y hy ↦ hy.2) hxs hbound hpow
  rw [iteratedFDerivWithin_of_isOpen k hsopen hxs] at h
  calc ‖iteratedFDeriv ℝ k (fun y ↦ (p y)⁻¹) x‖
      ≤ k ! * (k ! / ε ^ (k + 1)) * C ^ k := h
    _ = (k ! : ℝ) ^ 2 * C ^ k / ε ^ (k + 1) := by ring

/-- Open-set finite-sum bound for `iteratedFDeriv`. -/
theorem norm_iteratedFDeriv_sum_le_of_isOpen {ι : Type*} (s : Finset ι) {V : Set E}
    (hV : IsOpen V) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) V)
    {x : E} (hx : x ∈ V) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i ∈ s, f i y) x‖ ≤
      ∑ i ∈ s, ‖iteratedFDeriv ℝ n (f i) x‖ := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      have h0 : iteratedFDeriv ℝ n (fun _ : E ↦ (0 : ℝ)) x = 0 := by
        cases n with
        | zero => ext _; simp
        | succ m =>
            exact congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) (n := m) (c := (0 : ℝ))) x
      rw [h0, norm_zero]
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hfa : ContDiffAt ℝ ∞ (f a) x := (hf a (Finset.mem_insert_self a s)).contDiffAt
        (hV.mem_nhds hx)
      have hfs : ContDiffAt ℝ ∞ (fun y ↦ ∑ i ∈ s, f i y) x :=
        ContDiffAt.sum fun i hi ↦ (hf i (Finset.mem_insert_of_mem hi)).contDiffAt (hV.mem_nhds hx)
      rw [show (fun y ↦ f a y + ∑ i ∈ s, f i y) = f a + (fun y ↦ ∑ i ∈ s, f i y) from rfl,
        iteratedFDeriv_add_apply (hfa.of_le (by simp)) (hfs.of_le (by simp))]
      exact (norm_add_le _ _).trans
        (add_le_add le_rfl (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- Smoothness of a finite product of `C^∞` real functions on an open set `V`. -/
theorem contDiffOn_finset_prod {ι : Type*} (s : Finset ι) {V : Set E}
    {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) V) :
    ContDiffOn ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) V := by
  classical
  induction s using Finset.induction with
  | empty => simpa using contDiffOn_const (c := (1 : ℝ))
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Open-set finite-product bound: if `‖D^j (f i) x‖ ≤ B` (`1 ≤ B`) for `i ∈ s` and `j ≤ n`,
then `‖D^n (∏ i ∈ s, f i) x‖ ≤ (max s.card 1)^n * B^(s.card)`. -/
theorem norm_iteratedFDeriv_prod_le_of_isOpen {ι : Type*} (s : Finset ι) {V : Set E}
    (hV : IsOpen V) {f : ι → E → ℝ} (hf : ∀ i ∈ s, ContDiffOn ℝ ∞ (f i) V)
    {x : E} (hx : x ∈ V) {B : ℝ} (hB : 1 ≤ B) {n : ℕ}
    (hbd : ∀ i ∈ s, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (f i) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ∏ i ∈ s, f i y) x‖ ≤
      (max s.card 1 : ℝ) ^ n * B ^ s.card := by
  classical
  induction s using Finset.induction generalizing n with
  | empty =>
      simp only [Finset.prod_empty, Finset.card_empty, pow_zero, mul_one]
      cases n with
      | zero => simp
      | succ m =>
          have h0 : iteratedFDeriv ℝ (m + 1) (fun _ : E ↦ (1 : ℝ)) x = 0 :=
            congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) (n := m) (c := (1 : ℝ))) x
          rw [h0, norm_zero]
          positivity
  | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
      have hfa : ContDiffOn ℝ ∞ (f a) V := hf a (Finset.mem_insert_self a s)
      have hfs : ContDiffOn ℝ ∞ (fun y ↦ ∏ i ∈ s, f i y) V :=
        contDiffOn_finset_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have hmul := norm_iteratedFDeriv_mul_le_of_isOpen hV hfa hfs hx n
      have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
      have hstep :
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f a) x‖ *
            ‖iteratedFDeriv ℝ (n - i) (fun y ↦ ∏ j ∈ s, f j y) x‖ ≤
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
            ((max s.card 1 : ℝ) ^ (n - i) * B ^ (s.card + 1)) := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have h1 := hbd a (Finset.mem_insert_self a s) i hin
        have h2 := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
          (fun j hj k hk ↦ hbd j (Finset.mem_insert_of_mem hj) k (le_trans hk (Nat.sub_le n i)))
        calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (f a) x‖ *
              ‖iteratedFDeriv ℝ (n - i) (fun y ↦ ∏ j ∈ s, f j y) x‖
            ≤ (n.choose i : ℝ) * B * ((max s.card 1 : ℝ) ^ (n - i) * B ^ s.card) := by
              gcongr
          _ = (n.choose i : ℝ) * ((max s.card 1 : ℝ) ^ (n - i) * B ^ (s.card + 1)) := by
              rw [pow_succ]; ring
      have hbinom :
          ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (max s.card 1 : ℝ) ^ (n - i) =
          (1 + (max s.card 1 : ℝ)) ^ n := by
        have h := add_pow (1 : ℝ) (max s.card 1 : ℝ) n
        rw [h]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, one_mul]; ring
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp only [Finset.prod_empty, mul_one, Finset.card_empty, Nat.zero_add, pow_one,
          max_self, Nat.cast_one, one_pow, one_mul]
        exact hbd a (Finset.mem_insert_self a ∅) n le_rfl
      · have hpos : 1 ≤ s.card := Finset.card_pos.mpr hne
        have hmax1 : (max (s.card : ℝ) 1) = (s.card : ℝ) :=
          max_eq_left (by exact_mod_cast hpos)
        have hmax2 : (max ((s.card + 1 : ℕ) : ℝ) 1) = (s.card : ℝ) + 1 := by
          push_cast; exact max_eq_left (by linarith [show (0 : ℝ) ≤ (s.card : ℝ) by positivity])
        calc ‖iteratedFDeriv ℝ n (fun y ↦ f a y * ∏ i ∈ s, f i y) x‖
            ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ((max s.card 1 : ℝ) ^ (n - i) * B ^ (s.card + 1)) := le_trans hmul hstep
          _ = (∑ i ∈ Finset.range (n + 1),
                (n.choose i : ℝ) * (max s.card 1 : ℝ) ^ (n - i)) *
                B ^ (s.card + 1) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          _ = (1 + (max (s.card : ℝ) 1)) ^ n * B ^ (s.card + 1) := by rw [hbinom]
          _ = (max ((s.card + 1 : ℕ) : ℝ) 1) ^ n * B ^ (s.card + 1) := by
              rw [hmax1, hmax2]; ring

/-- Lower bound on determinant of a symmetric real matrix from a quadratic form lower bound. -/
theorem det_ge_pow_of_quadratic_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hsym : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hquad : ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v)) :
    c ^ Fintype.card ι ≤ A.det := by
  rw [hsym.det_eq_prod_eigenvalues]
  have heig : ∀ i : ι, c ≤ hsym.eigenvalues i := fun i ↦ by
    let u := hsym.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hsym.eigenvectorBasis.orthonormal.1 i
    have hdot : (u.ofLp) ⬝ᵥ (u.ofLp) = 1 := by
      have h1 : inner ℝ u u = 1 := by rw [real_inner_self_eq_norm_sq, hnorm, one_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa only [star_trivial, dotProduct_comm] using h1
    have hmul : A *ᵥ u.ofLp = hsym.eigenvalues i • u.ofLp := hsym.mulVec_eigenvectorBasis i
    have hq := hquad u.ofLp
    rw [hmul, dotProduct_smul, smul_eq_mul, hdot, mul_one, mul_one] at hq
    exact hq
  calc c ^ Fintype.card ι = ∏ _ : ι, c := by simp
    _ ≤ ∏ i : ι, hsym.eigenvalues i := by
        gcongr with i _
        exact heig i

/-- Commutation of time derivative `∂_τ` with spatial `iteratedFDeriv ℝ m` for a jointly smooth
map `F : ℝ × E → ℝ` on a product of open sets `U ×ˢ V`. -/
theorem hasDerivAt_iteratedFDeriv_prod_right {U : Set ℝ} {V : Set E} (hU : IsOpen U)
    (hV : IsOpen V) {F : ℝ × E → ℝ} (hF : ContDiffOn ℝ ∞ F (U ×ˢ V)) {H : ℝ × E → ℝ}
    (hderiv : ∀ t ∈ U, ∀ z ∈ V, HasDerivAt (fun s ↦ F (s, z)) (H (t, z)) t)
    (m : ℕ) {t : ℝ} (ht : t ∈ U) {z : E} (hz : z ∈ V) :
    HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (fun y ↦ F (s, y)) z)
      (iteratedFDeriv ℝ m (fun y ↦ H (t, y)) z) t := by
  have hlin_fderiv (s : ℝ) (y : E) :
      HasFDerivAt (fun r : ℝ ↦ (r, y))
        ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) s :=
    (hasFDerivAt_id s).prodMk (hasFDerivAt_const y s)
  have hH_eq : ∀ p ∈ U ×ˢ V, H p = fderiv ℝ F p (1, 0) := by
    rintro ⟨s, y⟩ ⟨hs, hy⟩
    have hF' := ((hF.contDiffAt ((hU.prod hV).mem_nhds ⟨hs, hy⟩)).differentiableAt
      (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun r ↦ F (r, y)) (fderiv ℝ F (s, y) (1, 0)) s := by
      have hcomp := (hF'.comp s (hlin_fderiv s y)).hasDerivAt
      exact hcomp.congr_deriv (by simp)
    exact (hderiv s hs y hy).unique h1
  let R : ((ℝ × E) [×m]→L[ℝ] ℝ) →L[ℝ] (E [×m]→L[ℝ] ℝ) :=
    ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin m ↦ ContinuousLinearMap.inr ℝ ℝ E)
  have hslice (s : ℝ) (hs : s ∈ U) :
      iteratedFDeriv ℝ m (fun y ↦ F (s, y)) z = R (iteratedFDeriv ℝ m F (s, z)) := by
    have h1 := hF.iteratedFDerivWithin_prod_right (hU.prod hV).uniqueDiffOn m (by simp) hs hz
    rw [iteratedFDerivWithin_of_isOpen m hV hz,
      iteratedFDerivWithin_of_isOpen m (hU.prod hV) ⟨hs, hz⟩] at h1
    exact h1
  have hDF : ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m F) (U ×ˢ V) := fun p hp ↦
    ((hF.contDiffAt ((hU.prod hV).mem_nhds hp)).iteratedFDeriv_right (m := ∞)
      (by simp)).contDiffWithinAt
  have hd_total : HasDerivAt (fun s ↦ R (iteratedFDeriv ℝ m F (s, z)))
      (R (fderiv ℝ (iteratedFDeriv ℝ m F) (t, z) (1, 0))) t := by
    have hDF' := ((hDF.contDiffAt (x := (t, z)) ((hU.prod hV).mem_nhds ⟨ht, hz⟩)).differentiableAt
      (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun s ↦ iteratedFDeriv ℝ m F (s, z))
        (fderiv ℝ (iteratedFDeriv ℝ m F) (t, z) (1, 0)) t :=
      (hDF'.comp t (hlin_fderiv t z)).hasDerivAt.congr_deriv (by simp)
    exact R.hasFDerivAt.comp_hasDerivAt t h1
  have hd_slice : HasDerivAt (fun s ↦ iteratedFDeriv ℝ m (fun y ↦ F (s, y)) z)
      (R (fderiv ℝ (iteratedFDeriv ℝ m F) (t, z) (1, 0))) t :=
    hd_total.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hU.mem_nhds ht) fun s hs ↦ hslice s hs)
  refine hd_slice.congr_deriv ?_
  have hcomm := iteratedFDeriv_fderiv_apply_of_contDiffOn (hU.prod hV) hF m ((1 : ℝ), (0 : E))
    (x := (t, z)) ⟨ht, hz⟩
  rw [← hcomm]
  have hD10 : ContDiffOn ℝ ∞ (fun p : ℝ × E ↦ fderiv ℝ F p (1, 0)) (U ×ˢ V) :=
    (hF.fderiv_of_isOpen (m := ∞) (hU.prod hV) (by simp)).clm_apply contDiffOn_const
  have hsliceH := hD10.iteratedFDerivWithin_prod_right (hU.prod hV).uniqueDiffOn m (by simp) ht hz
  rw [iteratedFDerivWithin_of_isOpen m hV hz,
    iteratedFDerivWithin_of_isOpen m (hU.prod hV) ⟨ht, hz⟩] at hsliceH
  change (iteratedFDeriv ℝ m (fun y ↦ fderiv ℝ F y (1, 0)) (t, z)).compContinuousLinearMap
      (fun _ ↦ ContinuousLinearMap.inr ℝ ℝ E) = _
  rw [← hsliceH]
  have hev : (fun y ↦ fderiv ℝ F (t, y) (1, 0)) =ᶠ[𝓝 z] fun y ↦ H (t, y) :=
    Filter.eventually_of_mem (hV.mem_nhds hz) fun y hy ↦ (hH_eq (t, y) ⟨ht, hy⟩).symm
  exact (hev.iteratedFDeriv ℝ m).self_of_nhds

end IteratedFDerivTools

/-! ### 3. Global Metric Equivalence and Chart Coordinate Formulas -/

section ChartBootstrap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- **Global uniform metric equivalence**: if `∂_τ g(τ) = h(τ)` on `[τ₀, ∞)` and
`|h(τ)|²_{g(τ)} ≤ C₀ exp(-δ₀ τ)` everywhere on `[τ₀, ∞) × M`, then `g(τ)` is uniformly
equivalent to `g(τ₀)` on all of `[τ₀, ∞) × M`:
`exp(-L) g(τ₀)(v, v) ≤ g(τ)(v, v) ≤ exp(L) g(τ₀)(v, v)` with `L = (2 √C₀ / δ₀) exp(-δ₀ τ₀ / 2)`. -/
theorem metric_equiv_of_exp_decay_deriv
    {g : ℝ → ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x)}
    {h : ℝ → Π x : M, CovForm I M 1 x} {τ₀ C₀ δ₀ : ℝ}
    (hC₀ : 0 < C₀) (hδ₀ : 0 < δ₀)
    (hderiv : ∀ τ ≥ τ₀, ∀ (x : M) (u v : TangentSpace I x),
      HasDerivAt (fun s ↦ (g s).inner x u v) (h τ x u v) τ)
    (hbd : ∀ τ ≥ τ₀, ∀ x : M,
      metricCovFormNormSq (g τ) 1 (h τ) x ≤ C₀ * Real.exp (-δ₀ * τ))
    {τ : ℝ} (hτ : τ₀ ≤ τ) (x : M) (v : TangentSpace I x) :
    Real.exp (-((2 * Real.sqrt C₀ / δ₀) * Real.exp (-(δ₀ / 2) * τ₀))) *
        (g τ₀).inner x v v ≤ (g τ).inner x v v ∧
    (g τ).inner x v v ≤
      Real.exp ((2 * Real.sqrt C₀ / δ₀) * Real.exp (-(δ₀ / 2) * τ₀)) *
        (g τ₀).inner x v v := by
  by_cases hv : v = 0
  · subst hv; simp
  let ψ : ℝ → ℝ := fun s ↦ (g s).inner x v v
  have hψ_pos (s : ℝ) : 0 < ψ s := (g s).pos x v hv
  have hlog_d (s : ℝ) (hs : τ₀ ≤ s) :
      HasDerivAt (fun r ↦ Real.log (ψ r)) (h s x v v / ψ s) s :=
    (hderiv s hs x v v).log (hψ_pos s).ne'
  have hlog_bd (s : ℝ) (hs : τ₀ ≤ s) :
      ‖h s x v v / ψ s‖ ≤ Real.sqrt C₀ * Real.exp (-(δ₀ / 2) * s) := by
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (hψ_pos s), div_le_iff₀ (hψ_pos s)]
    let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨(g s).toRiemannianMetric⟩
    have hcs := abs_evalCov_le 1 (h s x) (fun _ : Fin 2 ↦ v)
    have hprod : ∏ _ : Fin 2, ‖v‖ = ψ s := by
      rw [Fin.prod_univ_two, ← sq, ← real_inner_self_eq_norm_sq]; rfl
    have hev : evalCov I M 1 (h s x) (fun _ : Fin 2 ↦ v) = h s x v v := by
      rw [evalCov_succ, evalCov_zero]; rfl
    have hsq : Real.sqrt (covFormNormSq I M 1 (h s x)) ≤
        Real.sqrt C₀ * Real.exp (-(δ₀ / 2) * s) := by
      have hbd' := hbd s hs x
      rw [metricCovFormNormSq_eq] at hbd'
      have h1 := Real.sqrt_le_sqrt hbd'
      rw [Real.sqrt_mul hC₀.le, ← Real.exp_half] at h1
      have harg : -δ₀ * s / 2 = -(δ₀ / 2) * s := by ring
      rwa [harg] at h1
    rw [hev, hprod] at hcs
    exact le_trans hcs (mul_le_mul_of_nonneg_right hsq (hψ_pos s).le)
  have hsub := norm_sub_le_of_norm_deriv_le_exp (Real.sqrt_nonneg C₀) (half_pos hδ₀)
    hlog_d hlog_bd le_rfl hτ
  rw [Real.norm_eq_abs] at hsub
  let L : ℝ := (2 * Real.sqrt C₀ / δ₀) * Real.exp (-(δ₀ / 2) * τ₀)
  have hL_eq : Real.sqrt C₀ / (δ₀ / 2) * Real.exp (-(δ₀ / 2) * τ₀) = L := by
    dsimp only [L]; field_simp [hδ₀.ne']
  rw [hL_eq] at hsub
  have habs := abs_le.mp hsub
  have hlow : Real.exp (-L) * ψ τ₀ ≤ ψ τ := by
    have h1 : Real.log (ψ τ₀) - L ≤ Real.log (ψ τ) := by linarith [habs.1]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_sub, Real.exp_log (hψ_pos τ₀), Real.exp_log (hψ_pos τ),
      div_eq_mul_inv, ← Real.exp_neg, mul_comm] at h2
  have hhi : ψ τ ≤ Real.exp L * ψ τ₀ := by
    have h1 : Real.log (ψ τ) ≤ L + Real.log (ψ τ₀) := by linarith [habs.2]
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_add, Real.exp_log (hψ_pos τ₀), Real.exp_log (hψ_pos τ)] at h2
  exact ⟨hlow, hhi⟩

omit [FiniteDimensional ℝ E] in
/-- Smoothness of `evalCov` applied to locally smooth vector fields. -/
theorem contMDiffAt_evalCov_of_contMDiffAt {p : ℕ} {T : Π x : M, CovForm I M p x} {x : M}
    (hT : ContMDiffAt I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T) x)
    {W : Fin (p + 1) → Π y : M, TangentSpace I y}
    (hW : ∀ k, ContMDiffAt I I.tangent ∞ (T% (W k)) x) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ evalCov I M p (T y) (fun k ↦ W k y)) x := by
  induction p with
  | zero =>
      have h1 := hT.clm_bundle_apply (F₁ := E) (F₂ := ℝ) (E₂ := Bundle.Trivial M ℝ) (hW 0)
      have h2 := ((contMDiffAt_totalSpace_iff (F := ℝ) (E := Bundle.Trivial M ℝ)).1 h1).2
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [evalCov_zero]
      rfl
  | succ p ih =>
      have h1 := hT.clm_bundle_apply (F₁ := E) (F₂ := CovFormModel E p)
        (E₂ := CovForm I M p) (hW 0)
      have h2 := ih (T := fun y ↦ T y (W 0 y)) h1 (fun k ↦ hW k.succ)
      refine h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [evalCov_succ]; rfl

/-- **Coordinate formula for the covariant derivative of a `(0, p+1)`-form in a chart**:
for any smooth `(0, p+1)`-form `T`, chart `x₀`, basis `b`, and `z ∈ (extChartAt I x₀).target`,
the partial derivative along `b i` of the coordinate component `T_σ` satisfies
`∂_i T_σ(z) = (∇ T)_{i, σ}(z) + ∑ s, ∑ a, Γ^a_{i, σ s}(z) * T_{update σ s a}(z)`. -/
theorem fderiv_covForm_chart_comp [I.Boundaryless]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} [Fintype ι] (b : Module.Basis ι ℝ E)
    (x₀ : M) {p : ℕ} {T : Π x : M, CovForm I M p x}
    (hT : ContMDiff I (I.prod 𝓘(ℝ, CovFormModel E p)) ∞ (covFormSection I M p T))
    {z : E} (hz : z ∈ (extChartAt I x₀).target) (i : ι) (σ : Fin (p + 1) → ι) :
    let e := trivializationAt E (TangentSpace I) x₀
    let y : E → M := (extChartAt I x₀).symm
    let Tcomp : (Fin (p + 1) → ι) → E → ℝ := fun τ w ↦
      evalCov I M p (T (y w)) (fun k ↦ e.localFrame b (τ k) (y w))
    fderiv ℝ (Tcomp σ) z (b i) =
      evalCov I M (p + 1) (covFormDeriv I M p T (y z))
        (fun k ↦ e.localFrame b (Fin.cons (α := fun _ ↦ ι) i σ k) (y z)) +
      ∑ s : Fin (p + 1), ∑ a : ι,
        christoffelSymbol I b e (leviCivitaConnection I M) i (σ s) a (y z) *
          Tcomp (Function.update σ s a) z := by
  classical
  intro e y Tcomp
  have hy_src : y z ∈ (extChartAt I x₀).source := (extChartAt I x₀).map_target hz
  have hy_base : y z ∈ e.baseSet := by simpa [e] using hy_src
  have hz_eq : extChartAt I x₀ (y z) = z := (extChartAt I x₀).right_inv hz
  have hV_open : IsOpen (extChartAt I x₀).target := isOpen_extChartAt_target x₀
  have hfr_md (j : ι) : MDiffAt (T% (e.localFrame b j)) (y z) :=
    ((e.contMDiffOn_localFrame_baseSet ∞ b j).contMDiffAt
      (e.open_baseSet.mem_nhds hy_base)).mdifferentiableAt (by simp)
  have h1 := evalCov_covFormConnOfCov I M (leviCivitaConnection I M) p
    ((hT (y z)).mdifferentiableAt (by simp)) (fun k ↦ hfr_md (σ k)) (e.localFrame b i (y z))
  have hphi_eq :
      (fun x' ↦ evalCov I M p (T x') (fun k ↦ e.localFrame b (σ k) x')) =ᶠ[𝓝 (y z)]
        (Tcomp σ) ∘ extChartAt I x₀ := by
    filter_upwards [(isOpen_extChartAt_source (I := I) x₀).mem_nhds hy_src] with x' hx'
    dsimp only [Tcomp, Function.comp_apply, y]
    rw [(extChartAt I x₀).left_inv hx']
  have hTcomp_diff : DifferentiableAt ℝ (Tcomp σ) z := by
    have hcomp : ContMDiffAt I 𝓘(ℝ) ∞
        (fun q ↦ evalCov I M p (T q) (fun k ↦ e.localFrame b (σ k) q)) (y z) :=
      contMDiffAt_evalCov_of_contMDiffAt (hT (y z)) fun k ↦
        (e.contMDiffOn_localFrame_baseSet ∞ b (σ k)).contMDiffAt
          (e.open_baseSet.mem_nhds hy_base)
    have hchart : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ) ∞ (Tcomp σ) z :=
      hcomp.comp z ((contMDiffOn_extChartAt_symm x₀ z hz).contMDiffAt (hV_open.mem_nhds hz))
    exact (hchart.mdifferentiableAt (by simp)).differentiableAt
  have hloc_inv :
      ((Tcomp σ) ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 z] Tcomp σ :=
    Filter.eventually_of_mem (hV_open.mem_nhds hz) fun w hw ↦ by
      simp only [Function.comp_apply, (extChartAt I x₀).right_inv hw]
  have hmvf : mvfderiv I (fun x' ↦ evalCov I M p (T x') (fun k ↦ e.localFrame b (σ k) x'))
      (y z) (e.localFrame b i (y z)) = fderiv ℝ (Tcomp σ) z (b i) := by
    have hcomp_diff : DifferentiableAt ℝ ((Tcomp σ ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
        (extChartAt I x₀ (y z)) := by
      rw [hz_eq]; exact hTcomp_diff.congr_of_eventuallyEq hloc_inv
    rw [hphi_eq.mvfderiv_eq, mvfderiv_apply_eq_mfderiv_apply,
      TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy_src hcomp_diff]
    change fderiv ℝ ((Tcomp σ ∘ extChartAt I x₀) ∘ (extChartAt I x₀).symm)
      (extChartAt I x₀ (y z))
      (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) (y z) (e.localFrame b i (y z))) =
      fderiv ℝ (Tcomp σ) z (b i)
    rw [mfderiv_extChartAt_localFrame_trivializationAt b x₀ hy_src i, hz_eq, hloc_inv.fderiv_eq]
  have hterm (s : Fin (p + 1)) :
      evalCov I M p (T (y z)) (Function.update (fun k ↦ e.localFrame b (σ k) (y z)) s
        (leviCivitaConnection I M (e.localFrame b (σ s)) (y z) (e.localFrame b i (y z)))) =
      ∑ a : ι, christoffelSymbol I b e (leviCivitaConnection I M) i (σ s) a (y z) *
        Tcomp (Function.update σ s a) z := by
    have hcov_eq :
        leviCivitaConnection I M (e.localFrame b (σ s)) (y z) (e.localFrame b i (y z)) =
        ∑ a : ι, christoffelSymbol I b e (leviCivitaConnection I M) i (σ s) a (y z) •
          e.localFrame b a (y z) := by
      have hrepr := (e.basisAt b hy_base).sum_repr
        (leviCivitaConnection I M (e.localFrame b (σ s)) (y z) (e.localFrame b i (y z)))
      rw [← hrepr]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← e.localFrame_apply_of_mem_baseSet b hy_base]
      congr 1
      have hcoeff := e.localFrameCoeff_apply_of_mem_baseSet (I := I) b hy_base
        (s := fun q ↦ leviCivitaConnection I M (e.localFrame b (σ s)) q (e.localFrame b i q))
        (i := a)
      rw [← hcoeff]
      exact (christoffelSymbol_apply (I := I) (b := b) (e := e)
        (cov := leviCivitaConnection I M) i (σ s) a).symm
    rw [hcov_eq]
    have hsum_upd : ∀ t : Finset ι,
        evalCov I M p (T (y z)) (Function.update (fun k ↦ e.localFrame b (σ k) (y z)) s
          (∑ a ∈ t, christoffelSymbol I b e (leviCivitaConnection I M) i (σ s) a (y z) •
            e.localFrame b a (y z))) =
        ∑ a ∈ t, christoffelSymbol I b e (leviCivitaConnection I M) i (σ s) a (y z) *
          Tcomp (Function.update σ s a) z := by
      intro t
      induction t using Finset.induction with
      | empty =>
          simp only [Finset.sum_empty]
          have h0v :
              (0 : TangentSpace I (y z)) = (0 : ℝ) • (0 : TangentSpace I (y z)) := by simp
          rw [h0v, evalCov_update_smul, zero_mul]
      | insert a t hat ih =>
          rw [Finset.sum_insert hat, Finset.sum_insert hat, evalCov_update_add,
            evalCov_update_smul, ih]
          congr 2
          dsimp only [Tcomp]
          congr 1; ext k
          by_cases hks : k = s
          · subst hks; simp
          · simp [hks]
    exact hsum_upd Finset.univ
  have hcons : evalCov I M (p + 1) (covFormDeriv I M p T (y z))
      (fun k ↦ e.localFrame b (Fin.cons (α := fun _ ↦ ι) i σ k) (y z)) =
      evalCov I M p (covFormConnOfCov I M (leviCivitaConnection I M) p T (y z)
        (e.localFrame b i (y z))) (fun k ↦ e.localFrame b (σ k) (y z)) := by
    have harg : (fun k ↦ e.localFrame b (Fin.cons (α := fun _ ↦ ι) i σ k) (y z)) =
        Fin.cons (e.localFrame b i (y z)) (fun k ↦ e.localFrame b (σ k) (y z)) := by
      ext k; refine Fin.cases rfl (fun _ ↦ rfl) k
    rw [harg, evalCov_cons, covFormDeriv_apply, covFormConn_def]
  rw [hcons, h1, hmvf]
  simp_rw [hterm]
  ring

omit [FiniteDimensional ℝ E] in
/-- Helper: given uniform `D^j` bounds on `G : E → Matrix ι ι ℝ` up to order `m` and a uniform
lower bound `c_det ≤ det(G z)`, all `D^j` (`j ≤ m`) of `G⁻¹`, all `D^r` (`r < m`) of the
Christoffel jet `Γ`, and an affine bound on `D^m Γ` in terms of `D^{m+1} G` follow with constants
depending only on `b, c_det, B, m`. -/
theorem christoffel_jet_deriv_bounds
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℝ E)
    {V : Set E} (hV : IsOpen V)
    {G : ι → ι → E → ℝ} (hG_sm : ∀ i j, ContDiffOn ℝ ∞ (G i j) V)
    {z : E} (hz : z ∈ V) {c_det B : ℝ}
    (hc : 0 < c_det) (hc1 : c_det ≤ 1) (hB : 1 ≤ B)
    (hdet_ge : c_det ≤ (Matrix.of fun i j ↦ G i j z).det)
    (hdet_pos_V : ∀ w ∈ V, 0 < (Matrix.of fun i j ↦ G i j w).det)
    (m : ℕ) (hG_bd : ∀ j ≤ m, ∀ i l, ‖iteratedFDeriv ℝ j (G i l) z‖ ≤ B) :
    let Gmat : E → Matrix ι ι ℝ := fun w ↦ Matrix.of fun i j ↦ G i j w
    let Ginv : ι → ι → E → ℝ := fun i j w ↦ (Gmat w)⁻¹ i j
    let Γ : ι → ι → ι → E → ℝ := fun i j k w ↦
      christoffelOfJet (Gmat w) (fun q u v ↦ fderiv ℝ (G u v) w (b q)) i j k
    let M_b : ℝ := 1 + ∑ q : ι, ‖b q‖
    let B_det : ℝ :=
      max 1 ((Fintype.card (Equiv.Perm ι) : ℝ) * (max (Fintype.card ι) 1 : ℝ) ^ m *
        B ^ Fintype.card ι)
    let B_inv : ℝ := ((m ! : ℝ) ^ 2 * B_det ^ m / c_det ^ (m + 1))
    let B_ginv : ℝ := (2 : ℝ) ^ m * B_inv * B_det
    (∀ j ≤ m, ∀ i l, ‖iteratedFDeriv ℝ j (Ginv i l) z‖ ≤ B_ginv) ∧
    (∀ r < m, ∀ i j k,
      ‖iteratedFDeriv ℝ r (Γ i j k) z‖ ≤
        (Fintype.card ι : ℝ) * (2 : ℝ) ^ m * B_ginv * (3 * M_b * B)) ∧
    (∀ i j k,
      ‖iteratedFDeriv ℝ m (Γ i j k) z‖ ≤
        (Fintype.card ι : ℝ) * (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) +
        (2 + (Fintype.card ι : ℝ)) * B_ginv * M_b *
          (∑ u : ι, ∑ v : ι, ‖iteratedFDeriv ℝ (m + 1) (G u v) z‖)) := by
  intro Gmat Ginv Γ M_b B_det B_inv B_ginv
  have hMb_pos : 0 < M_b := by
    have hnn : 0 ≤ ∑ q : ι, ‖b q‖ := Finset.sum_nonneg fun q _ ↦ norm_nonneg (b q)
    dsimp only [M_b]; linarith
  have hbi_le (q : ι) : ‖b q‖ ≤ M_b := by
    have h1 : ‖b q‖ ≤ ∑ r : ι, ‖b r‖ :=
      Finset.single_le_sum (fun r _ ↦ norm_nonneg (b r)) (Finset.mem_univ q)
    dsimp only [M_b]; linarith
  have hBdet_ge1 : 1 ≤ B_det := le_max_left _ _
  have hBinv_nn : 0 ≤ B_inv := by dsimp only [B_inv]; positivity
  have hBginv_nn : 0 ≤ B_ginv := by dsimp only [B_ginv]; positivity
  have hdet_aux : ∀ (A : ι → ι → E → ℝ), (∀ u v, ContDiffOn ℝ ∞ (A u v) V) →
      (∀ j ≤ m, ∀ u v, ‖iteratedFDeriv ℝ j (A u v) z‖ ≤ B) →
      ContDiffOn ℝ ∞ (fun w ↦ (Matrix.of fun u v ↦ A u v w).det) V ∧
      ∀ j ≤ m,
        ‖iteratedFDeriv ℝ j (fun w ↦ (Matrix.of fun u v ↦ A u v w).det) z‖ ≤ B_det := by
    intro A hA_sm hA_bd
    have heq : (fun w ↦ (Matrix.of fun u v ↦ A u v w).det) =
        fun w ↦ ∑ ρ : Equiv.Perm ι,
          (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, A (ρ q) q w := by
      ext w; rw [Matrix.det_apply]
      refine Finset.sum_congr rfl fun ρ _ ↦ ?_
      simp [Units.smul_def, zsmul_eq_mul]
    rw [heq]
    have hterm_sm (ρ : Equiv.Perm ι) :
        ContDiffOn ℝ ∞ (fun w ↦ (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, A (ρ q) q w) V :=
      contDiffOn_const.mul (contDiffOn_finset_prod Finset.univ fun q _ ↦ hA_sm (ρ q) q)
    refine ⟨ContDiffOn.sum fun ρ _ ↦ hterm_sm ρ, fun j hj ↦ ?_⟩
    have hsum := norm_iteratedFDeriv_sum_le_of_isOpen Finset.univ hV
      (fun ρ _ ↦ hterm_sm ρ) hz j
    have hterm_bd (ρ : Equiv.Perm ι) :
        ‖iteratedFDeriv ℝ j
            (fun w ↦ (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, A (ρ q) q w) z‖ ≤
          (max (Fintype.card ι) 1 : ℝ) ^ m * B ^ Fintype.card ι := by
      have hprod_sm : ContDiffOn ℝ ∞ (fun w ↦ ∏ q : ι, A (ρ q) q w) V :=
        contDiffOn_finset_prod Finset.univ fun q _ ↦ hA_sm (ρ q) q
      rw [show (fun w ↦ (Equiv.Perm.sign ρ : ℝ) * ∏ q : ι, A (ρ q) q w) =
            (Equiv.Perm.sign ρ : ℝ) • (fun w ↦ ∏ q : ι, A (ρ q) q w) from rfl,
        iteratedFDeriv_const_smul_apply ((hprod_sm.contDiffAt (hV.mem_nhds hz)).of_le (by simp)),
        norm_smul, Real.norm_eq_abs]
      have hsign : |(Equiv.Perm.sign ρ : ℝ)| = 1 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign ρ) with h1 | h1 <;> simp [h1]
      rw [hsign, one_mul]
      have hp := norm_iteratedFDeriv_prod_le_of_isOpen Finset.univ hV
        (fun q _ ↦ hA_sm (ρ q) q) hz hB (n := j)
        fun q _ l hl ↦ hA_bd l (le_trans hl hj) (ρ q) q
      have hpow : (max (Fintype.card ι) 1 : ℝ) ^ j ≤ (max (Fintype.card ι) 1 : ℝ) ^ m := by
        have h1 : (1 : ℝ) ≤ (max (Fintype.card ι) 1 : ℝ) := by simp
        exact pow_le_pow_right₀ h1 hj
      simp only [Finset.card_univ] at hp
      exact le_trans hp (mul_le_mul_of_nonneg_right hpow (by positivity))
    calc ‖iteratedFDeriv ℝ j (fun w ↦ ∑ ρ : Equiv.Perm ι, (Equiv.Perm.sign ρ : ℝ) *
            ∏ q : ι, A (ρ q) q w) z‖
        ≤ ∑ ρ : Equiv.Perm ι,
            ‖iteratedFDeriv ℝ j (fun w ↦ (Equiv.Perm.sign ρ : ℝ) *
              ∏ q : ι, A (ρ q) q w) z‖ := hsum
      _ ≤ ∑ _ : Equiv.Perm ι, (max (Fintype.card ι) 1 : ℝ) ^ m * B ^ Fintype.card ι :=
          Finset.sum_le_sum fun ρ _ ↦ hterm_bd ρ
      _ = (Fintype.card (Equiv.Perm ι) : ℝ) * (max (Fintype.card ι) 1 : ℝ) ^ m *
            B ^ Fintype.card ι := by
          simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
      _ ≤ B_det := le_max_right _ _
  have ⟨hdet_sm, hdet_bd⟩ := hdet_aux G hG_sm hG_bd
  have hinvdet_sm : ContDiffOn ℝ ∞ (fun w ↦ (Gmat w).det⁻¹) V :=
    hdet_sm.inv fun w hw ↦ (hdet_pos_V w hw).ne'
  have hinvdet_bd (j : ℕ) (hj : j ≤ m) :
      ‖iteratedFDeriv ℝ j (fun w ↦ (Gmat w).det⁻¹) z‖ ≤ B_inv := by
    have h1 := norm_iteratedFDeriv_inv_le_of_isOpen hV hdet_sm hz hc hc1 hdet_ge hBdet_ge1
      (k := j) fun l _ hl ↦ hdet_bd l (le_trans hl hj)
    have hfac : (j ! : ℝ) ^ 2 ≤ (m ! : ℝ) ^ 2 := by gcongr
    have hpow1 : B_det ^ j ≤ B_det ^ m := pow_le_pow_right₀ hBdet_ge1 hj
    have hpow2 : c_det ^ (m + 1) ≤ c_det ^ (j + 1) :=
      pow_le_pow_of_le_one hc.le hc1 (by omega)
    calc ‖iteratedFDeriv ℝ j (fun w ↦ (Gmat w).det⁻¹) z‖
        ≤ (j ! : ℝ) ^ 2 * B_det ^ j / c_det ^ (j + 1) := h1
      _ ≤ (m ! : ℝ) ^ 2 * B_det ^ m / c_det ^ (m + 1) :=
          div_le_div₀ (by positivity) (mul_le_mul hfac hpow1 (by positivity) (by positivity))
            (by positivity) hpow2
  have hadj_sm_bd (k l : ι) :
      ContDiffOn ℝ ∞ (fun w ↦ (Gmat w).adjugate k l) V ∧
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun w ↦ (Gmat w).adjugate k l) z‖ ≤ B_det := by
    let A : ι → ι → E → ℝ :=
      fun u v w ↦ if u = l then Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) v else G u v w
    have hA_eq : (fun w ↦ (Gmat w).adjugate k l) =
        fun w ↦ (Matrix.of fun u v ↦ A u v w).det := by
      ext w; rw [Matrix.adjugate_apply]; congr 1; ext u v
      by_cases hu : u = l
      · subst hu; simp [A]
      · simp [A, hu, Gmat]
    rw [hA_eq]
    refine hdet_aux A (fun u v ↦ ?_) (fun j hj u v ↦ ?_)
    · by_cases hu : u = l
      · simp only [A, hu, ↓reduceIte]; exact contDiffOn_const
      · simp only [A, hu, ↓reduceIte]; exact hG_sm u v
    · by_cases hu : u = l
      · simp only [A, hu, ↓reduceIte]
        cases j with
        | zero =>
            rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
            by_cases hvk : v = k
            · subst hvk; simp [hB]
            · simp [Pi.single_eq_of_ne hvk]; linarith
        | succ r =>
            have h0 : iteratedFDeriv ℝ (r + 1)
                (fun _ : E ↦ Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) v) z = 0 :=
              congrFun (iteratedFDeriv_succ_const (𝕜 := ℝ) (n := r)
                (c := Pi.single (M := fun _ ↦ ℝ) k (1 : ℝ) v)) z
            rw [h0, norm_zero]; linarith
      · simp only [A, hu, ↓reduceIte]; exact hG_bd j hj u v
  have hGinv_eq (k l : ι) :
      EqOn (Ginv k l) (fun w ↦ (Gmat w).det⁻¹ * (Gmat w).adjugate k l) V :=
    fun w _ ↦ by
      dsimp only [Ginv]
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  have hGinv_sm (k l : ι) : ContDiffOn ℝ ∞ (Ginv k l) V :=
    (hinvdet_sm.mul (hadj_sm_bd k l).1).congr (hGinv_eq k l)
  have hGinv_bd (j : ℕ) (hj : j ≤ m) (k l : ι) :
      ‖iteratedFDeriv ℝ j (Ginv k l) z‖ ≤ B_ginv := by
    have hev : Ginv k l =ᶠ[𝓝 z] fun w ↦ (Gmat w).det⁻¹ * (Gmat w).adjugate k l :=
      Filter.eventually_of_mem (hV.mem_nhds hz) fun w hw ↦ hGinv_eq k l hw
    rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
    have hmul := norm_iteratedFDeriv_mul_le_of_isOpen hV hinvdet_sm (hadj_sm_bd k l).1 hz j
    have hstep : ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) *
          ‖iteratedFDeriv ℝ q (fun w ↦ (Gmat w).det⁻¹) z‖ *
          ‖iteratedFDeriv ℝ (j - q) (fun w ↦ (Gmat w).adjugate k l) z‖ ≤
        ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) * (B_inv * B_det) := by
      refine Finset.sum_le_sum fun q hq ↦ ?_
      have hqj : q ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      have h1 := hinvdet_bd q (le_trans hqj hj)
      have h2 := (hadj_sm_bd k l).2 (j - q) (le_trans (Nat.sub_le j q) hj)
      calc (j.choose q : ℝ) * ‖iteratedFDeriv ℝ q (fun w ↦ (Gmat w).det⁻¹) z‖ *
            ‖iteratedFDeriv ℝ (j - q) (fun w ↦ (Gmat w).adjugate k l) z‖
          ≤ (j.choose q : ℝ) * B_inv * B_det := by gcongr
        _ = (j.choose q : ℝ) * (B_inv * B_det) := by ring
    have hsum_choose : ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) = (2 : ℝ) ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have h2pow : (2 : ℝ) ^ j ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hj
    calc ‖iteratedFDeriv ℝ j (fun w ↦ (Gmat w).det⁻¹ * (Gmat w).adjugate k l) z‖
        ≤ ∑ q ∈ Finset.range (j + 1), (j.choose q : ℝ) * (B_inv * B_det) :=
          le_trans hmul hstep
      _ = (2 : ℝ) ^ j * (B_inv * B_det) := by rw [← Finset.sum_mul, hsum_choose]
      _ ≤ (2 : ℝ) ^ m * (B_inv * B_det) := mul_le_mul_of_nonneg_right h2pow (by positivity)
      _ = B_ginv := by dsimp only [B_ginv]; ring
  let comb (i j l : ι) (w : E) : ℝ :=
    fderiv ℝ (G j l) w (b i) + fderiv ℝ (G i l) w (b j) - fderiv ℝ (G i j) w (b l)
  have hcomb_sm (i j l : ι) : ContDiffOn ℝ ∞ (comb i j l) V :=
    (((hG_sm j l).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
      (contDiffOn_const (c := b i)) |>.add
      (((hG_sm i l).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
        (contDiffOn_const (c := b j)))).sub
      (((hG_sm i j).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
        (contDiffOn_const (c := b l)))
  have hcomb_bd (i j l : ι) (q : ℕ) :
      ‖iteratedFDeriv ℝ q (comb i j l) z‖ ≤
        M_b * (‖iteratedFDeriv ℝ (q + 1) (G j l) z‖ +
          ‖iteratedFDeriv ℝ (q + 1) (G i l) z‖ +
          ‖iteratedFDeriv ℝ (q + 1) (G i j) z‖) := by
    have h1 := ((hG_sm j l).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
      (contDiffOn_const (c := b i))
    have h2 := ((hG_sm i l).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
      (contDiffOn_const (c := b j))
    have h3 := ((hG_sm i j).fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
      (contDiffOn_const (c := b l))
    have hca1 := (h1.contDiffAt (hV.mem_nhds hz)).of_le (m := (q : ℕ∞)) (by simp)
    have hca2 := (h2.contDiffAt (hV.mem_nhds hz)).of_le (m := (q : ℕ∞)) (by simp)
    have hca3 := (h3.contDiffAt (hV.mem_nhds hz)).of_le (m := (q : ℕ∞)) (by simp)
    have hsub : iteratedFDeriv ℝ q (comb i j l) z =
        iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G j l) w (b i)) z +
        iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i l) w (b j)) z -
        iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i j) w (b l)) z := by
      have hcf1 : comb i j l =
          (fun w ↦ fderiv ℝ (G j l) w (b i) + fderiv ℝ (G i l) w (b j)) -
          (fun w ↦ fderiv ℝ (G i j) w (b l)) := rfl
      have hcf2 : (fun w ↦ fderiv ℝ (G j l) w (b i) + fderiv ℝ (G i l) w (b j)) =
          (fun w ↦ fderiv ℝ (G j l) w (b i)) + (fun w ↦ fderiv ℝ (G i l) w (b j)) := rfl
      rw [hcf1, iteratedFDeriv_sub_apply (hca1.add hca2) hca3, hcf2,
        iteratedFDeriv_add_apply hca1 hca2]
    rw [hsub]
    have hn1 := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn hV (hG_sm j l) q (b i) hz
    have hn2 := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn hV (hG_sm i l) q (b j) hz
    have hn3 := norm_iteratedFDeriv_fderiv_apply_le_of_contDiffOn hV (hG_sm i j) q (b l) hz
    have htri : ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G j l) w (b i)) z +
          iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i l) w (b j)) z -
          iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i j) w (b l)) z‖ ≤
        ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G j l) w (b i)) z‖ +
        ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i l) w (b j)) z‖ +
        ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i j) w (b l)) z‖ := by
      calc _ ≤ ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G j l) w (b i)) z +
              iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i l) w (b j)) z‖ +
            ‖iteratedFDeriv ℝ q (fun w ↦ fderiv ℝ (G i j) w (b l)) z‖ := norm_sub_le _ _
        _ ≤ _ := add_le_add (norm_add_le _ _) le_rfl
    have hbi := hbi_le i; have hbj := hbi_le j; have hbl := hbi_le l
    nlinarith [norm_nonneg (iteratedFDeriv ℝ (q + 1) (G j l) z),
      norm_nonneg (iteratedFDeriv ℝ (q + 1) (G i l) z),
      norm_nonneg (iteratedFDeriv ℝ (q + 1) (G i j) z)]
  have hcomb_le_3 (i j l : ι) {q : ℕ} (hq : q + 1 ≤ m) :
      ‖iteratedFDeriv ℝ q (comb i j l) z‖ ≤ 3 * M_b * B := by
    have h1 := hcomb_bd i j l q
    have ha := hG_bd (q + 1) hq j l
    have hb := hG_bd (q + 1) hq i l
    have hc' := hG_bd (q + 1) hq i j
    nlinarith
  have hΓ_eq (i j k : ι) : Γ i j k =
      (2⁻¹ : ℝ) • (fun w ↦ ∑ l : ι, Ginv k l w * comb i j l w) := funext fun w ↦ by
    simp only [Γ, christoffelOfJet_def, Ginv, comb, Pi.smul_apply, smul_eq_mul]
  refine ⟨hGinv_bd, fun r hr i j k ↦ ?_, fun i j k ↦ ?_⟩
  · rw [hΓ_eq]
    have hsum_sm : ContDiffOn ℝ ∞ (fun w ↦ ∑ l : ι, Ginv k l w * comb i j l w) V :=
      ContDiffOn.sum fun l _ ↦ (hGinv_sm k l).mul (hcomb_sm i j l)
    rw [iteratedFDeriv_const_smul_apply ((hsum_sm.contDiffAt (hV.mem_nhds hz)).of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have hsum := norm_iteratedFDeriv_sum_le_of_isOpen Finset.univ hV
      (fun l _ ↦ (hGinv_sm k l).mul (hcomb_sm i j l)) hz r
    have hterm (l : ι) : ‖iteratedFDeriv ℝ r (fun w ↦ Ginv k l w * comb i j l w) z‖ ≤
        (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) := by
      have hmul := norm_iteratedFDeriv_mul_le_of_isOpen hV (hGinv_sm k l) (hcomb_sm i j l) hz r
      have hstep : ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) *
            ‖iteratedFDeriv ℝ q (Ginv k l) z‖ *
            ‖iteratedFDeriv ℝ (r - q) (comb i j l) z‖ ≤
          ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) * (B_ginv * (3 * M_b * B)) := by
        refine Finset.sum_le_sum fun q hq ↦ ?_
        have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        have h1 := hGinv_bd q (by omega) k l
        have h2 := hcomb_le_3 i j l (q := r - q) (by omega)
        calc (r.choose q : ℝ) * ‖iteratedFDeriv ℝ q (Ginv k l) z‖ *
              ‖iteratedFDeriv ℝ (r - q) (comb i j l) z‖
            ≤ (r.choose q : ℝ) * B_ginv * (3 * M_b * B) := by gcongr
          _ = (r.choose q : ℝ) * (B_ginv * (3 * M_b * B)) := by ring
      have hsum_choose : ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) = (2 : ℝ) ^ r := by
        exact_mod_cast Nat.sum_range_choose r
      have h2pow : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hr.le
      calc ‖iteratedFDeriv ℝ r (fun w ↦ Ginv k l w * comb i j l w) z‖
          ≤ ∑ q ∈ Finset.range (r + 1), (r.choose q : ℝ) * (B_ginv * (3 * M_b * B)) :=
            le_trans hmul hstep
        _ = (2 : ℝ) ^ r * (B_ginv * (3 * M_b * B)) := by rw [← Finset.sum_mul, hsum_choose]
        _ ≤ (2 : ℝ) ^ m * (B_ginv * (3 * M_b * B)) :=
            mul_le_mul_of_nonneg_right h2pow (by positivity)
        _ = (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) := by ring
    have htot := le_trans hsum (Finset.sum_le_sum fun l _ ↦ hterm l)
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at htot
    have hnn :
        0 ≤ (Fintype.card ι : ℝ) * ((2 : ℝ) ^ m * B_ginv * (3 * M_b * B)) := by positivity
    nlinarith
  · rw [hΓ_eq]
    have hsum_sm : ContDiffOn ℝ ∞ (fun w ↦ ∑ l : ι, Ginv k l w * comb i j l w) V :=
      ContDiffOn.sum fun l _ ↦ (hGinv_sm k l).mul (hcomb_sm i j l)
    rw [iteratedFDeriv_const_smul_apply ((hsum_sm.contDiffAt (hV.mem_nhds hz)).of_le (by simp)),
      norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
    have hsum := norm_iteratedFDeriv_sum_le_of_isOpen Finset.univ hV
      (fun l _ ↦ (hGinv_sm k l).mul (hcomb_sm i j l)) hz m
    let S : ℝ := ∑ u : ι, ∑ v : ι, ‖iteratedFDeriv ℝ (m + 1) (G u v) z‖
    have hS_ge (u v : ι) : ‖iteratedFDeriv ℝ (m + 1) (G u v) z‖ ≤ S := by
      have h1 : ‖iteratedFDeriv ℝ (m + 1) (G u v) z‖ ≤
          ∑ v' : ι, ‖iteratedFDeriv ℝ (m + 1) (G u v') z‖ :=
        Finset.single_le_sum (f := fun v' ↦ ‖iteratedFDeriv ℝ (m + 1) (G u v') z‖)
          (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ v)
      exact le_trans h1 (Finset.single_le_sum
        (f := fun u' ↦ ∑ v' : ι, ‖iteratedFDeriv ℝ (m + 1) (G u' v') z‖)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ u))
    have hterm (l : ι) : ‖iteratedFDeriv ℝ m (fun w ↦ Ginv k l w * comb i j l w) z‖ ≤
        (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) +
        B_ginv * M_b * (‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ +
          ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ +
          ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖) := by
      have hmul := norm_iteratedFDeriv_mul_le_of_isOpen hV (hGinv_sm k l) (hcomb_sm i j l) hz m
      rw [Finset.sum_range_succ'] at hmul
      simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero] at hmul
      have h0 :
          ‖iteratedFDeriv ℝ 0 (Ginv k l) z‖ * ‖iteratedFDeriv ℝ m (comb i j l) z‖ ≤
          B_ginv * M_b * (‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ +
            ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ +
            ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖) := by
        have h1 := hGinv_bd 0 (Nat.zero_le m) k l
        have h2 := hcomb_bd i j l m
        calc ‖iteratedFDeriv ℝ 0 (Ginv k l) z‖ * ‖iteratedFDeriv ℝ m (comb i j l) z‖
            ≤ B_ginv * (M_b * (‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ +
                ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ +
                ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖)) := by gcongr
          _ = _ := by ring
      have hrest : ∑ q ∈ Finset.range m, (m.choose (q + 1) : ℝ) *
            ‖iteratedFDeriv ℝ (q + 1) (Ginv k l) z‖ *
            ‖iteratedFDeriv ℝ (m - (q + 1)) (comb i j l) z‖ ≤
          (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) := by
        have hstep : ∑ q ∈ Finset.range m, (m.choose (q + 1) : ℝ) *
              ‖iteratedFDeriv ℝ (q + 1) (Ginv k l) z‖ *
              ‖iteratedFDeriv ℝ (m - (q + 1)) (comb i j l) z‖ ≤
            ∑ q ∈ Finset.range m, (m.choose (q + 1) : ℝ) * (B_ginv * (3 * M_b * B)) := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          have hqm : q < m := Finset.mem_range.mp hq
          have h1 := hGinv_bd (q + 1) hqm k l
          have h2 := hcomb_le_3 i j l (q := m - (q + 1)) (by omega)
          calc (m.choose (q + 1) : ℝ) * ‖iteratedFDeriv ℝ (q + 1) (Ginv k l) z‖ *
                ‖iteratedFDeriv ℝ (m - (q + 1)) (comb i j l) z‖
              ≤ (m.choose (q + 1) : ℝ) * B_ginv * (3 * M_b * B) := by gcongr
            _ = (m.choose (q + 1) : ℝ) * (B_ginv * (3 * M_b * B)) := by ring
        have hch : ∑ q ∈ Finset.range m, (m.choose (q + 1) : ℝ) ≤ (2 : ℝ) ^ m := by
          have htot : ∑ q ∈ Finset.range (m + 1), (m.choose q : ℝ) = (2 : ℝ) ^ m := by
            exact_mod_cast Nat.sum_range_choose m
          rw [Finset.sum_range_succ'] at htot
          linarith [show (0 : ℝ) ≤ (m.choose 0 : ℝ) by positivity]
        calc _ ≤ ∑ q ∈ Finset.range m,
                (m.choose (q + 1) : ℝ) * (B_ginv * (3 * M_b * B)) := hstep
          _ = (∑ q ∈ Finset.range m, (m.choose (q + 1) : ℝ)) * (B_ginv * (3 * M_b * B)) := by
              rw [Finset.sum_mul]
          _ ≤ (2 : ℝ) ^ m * (B_ginv * (3 * M_b * B)) :=
              mul_le_mul_of_nonneg_right hch (by positivity)
          _ = (2 : ℝ) ^ m * B_ginv * (3 * M_b * B) := by ring
      linarith
    have hsum_l : ∑ l : ι, (‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ +
        ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ + ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖) ≤
        (2 + (Fintype.card ι : ℝ)) * S := by
      have h1 : ∑ l : ι, ‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ ≤ S :=
        Finset.single_le_sum
          (f := fun u' ↦ ∑ l : ι, ‖iteratedFDeriv ℝ (m + 1) (G u' l) z‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
      have h2 : ∑ l : ι, ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ ≤ S :=
        Finset.single_le_sum
          (f := fun u' ↦ ∑ l : ι, ‖iteratedFDeriv ℝ (m + 1) (G u' l) z‖)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i)
      have h3 :
          ∑ l : ι, ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖ ≤ (Fintype.card ι : ℝ) * S := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_left (hS_ge i j) (Nat.cast_nonneg _)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      linarith
    have htot := le_trans hsum (Finset.sum_le_sum fun l _ ↦ hterm l)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum] at htot
    have hS_nn : 0 ≤ S :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have hmul_S : B_ginv * M_b * ∑ l : ι, (‖iteratedFDeriv ℝ (m + 1) (G j l) z‖ +
        ‖iteratedFDeriv ℝ (m + 1) (G i l) z‖ + ‖iteratedFDeriv ℝ (m + 1) (G i j) z‖) ≤
        (2 + (Fintype.card ι : ℝ)) * B_ginv * M_b * S := by
      calc B_ginv * M_b * _ ≤ B_ginv * M_b * ((2 + (Fintype.card ι : ℝ)) * S) :=
            mul_le_mul_of_nonneg_left hsum_l (by positivity)
        _ = (2 + (Fintype.card ι : ℝ)) * B_ginv * M_b * S := by ring
    have hnn1 :
        0 ≤ (Fintype.card ι : ℝ) * ((2 : ℝ) ^ m * B_ginv * (3 * M_b * B)) := by positivity
    have hnn2 : 0 ≤ (2 + (Fintype.card ι : ℝ)) * B_ginv * M_b * S := by positivity
    nlinarith

end ChartBootstrap

end TauCeti.Manifold
