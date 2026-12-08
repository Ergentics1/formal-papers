module

public import PaperLib.Analysis.PDE.ParabolicCapacity.Defs

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Parabolic Capacity A Priori Estimate, Factorization, and Steady-State Bridge

This module establishes the core analytic estimates for the nonlinear parabolic capacity method
applied to global weak solutions of $\partial_t u - \Delta_x u = |u|^p + w(x)$ in
$(0, \infty) \times E$, where $p > 1$, $w \in L^1_{\mathrm{loc}}(E)$, and $E$ is a
finite-dimensional real inner product space:

1. **Null-set compatibility and a priori forcing bound**: finiteness of $J_1(\varphi)$ or
   $J_2(\varphi)$ forces $\partial_t \varphi = 0$ or $\Delta_x \varphi = 0$ almost everywhere on
   $\{\varphi = 0\}$, and combining Young's inequality with the weak formulation yields
   $$\iint_{(0,\infty)\times E} w(x)\,\varphi(t,x)\,dx\,dt
     \le c_p\bigl(J_1(\varphi) + J_2(\varphi)\bigr).$$
2. **Product capacity factorization**: for separable test functions $\eta \otimes \phi$,
   $J_1(\eta \otimes \phi) = I_1(\eta)\,K_0(\phi)$ and
   $J_2(\eta \otimes \phi) = I_0(\eta)\,K_2(\phi)$, yielding the separated forcing estimate
   $$\int_E w(x)\,\phi(x)\,dx
     \le c_p\left(\frac{I_1(\eta)}{I_0(\eta)}\,K_0(\phi) + K_2(\phi)\right).$$
3. **Green's second identity and steady-state bridge**: integration by parts against $C_c^2(E)$
   test functions shows that every $C^2(E)$ steady-state solution of $-\Delta v = |v|^p + w$ a.e.
   lifts to a global weak solution $u(t, x) = v(x)$ of $\partial_t u - \Delta_x u = |u|^p + w$.

## Main declarations

* `TauCeti.PDE.parabolicTimeDeriv_ae_eq_zero_of_J1_lt_top`: a.e. vanishing of
  `parabolicTimeDeriv φ` on `{φ = 0}` when `parabolicTimeCapJ1 p φ < ⊤`.
* `TauCeti.PDE.parabolicSpatialLaplacian_ae_eq_zero_of_J2_lt_top`: a.e. vanishing of
  `parabolicSpatialLaplacian φ` on `{φ = 0}` when `parabolicSpaceCapJ2 p φ < ⊤`.
* `TauCeti.PDE.IsGlobalWeakSemilinearHeat.integral_forcing_mul_le`: the general parabolic capacity
  a priori forcing estimate.
* `TauCeti.PDE.parabolicTimeCapJ1_separableTest`, `TauCeti.PDE.parabolicSpaceCapJ2_separableTest`:
  factorization of $J_1(\eta \otimes \phi)$ and $J_2(\eta \otimes \phi)$.
* `TauCeti.PDE.IsGlobalWeakSemilinearHeat.integral_forcing_mul_le_separable`: the separable
  a priori forcing estimate on $E$.
* `TauCeti.PDE.integral_mul_laplacian_eq_integral_laplacian_mul`: Green's second identity
  `∫ v Δψ = ∫ (Δv) ψ` for `v ∈ C^2(E)` and `ψ ∈ C_c^2(E)`.
* `TauCeti.PDE.isGlobalWeakSemilinearHeat_of_steady`: steady-state bridge lifting classical
  `C^2(E)` solutions of `-Δv = |v|^p + w` a.e. to global weak solutions on `(0, ∞) × E`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient Laplacian

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.ParabolicCapacity

section CapacityAPriori

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `1 < p` and the parabolic time capacity `parabolicTimeCapJ1 p φ` is finite,
`parabolicTimeDeriv φ` vanishes almost everywhere on `{φ = 0}` inside `(0, ∞) × E`. -/
theorem parabolicTimeDeriv_ae_eq_zero_of_J1_lt_top {p : ℝ} (hp : 1 < p) {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) (hJ1 : parabolicTimeCapJ1 p φ < ⊤) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)),
      φ q = 0 → parabolicTimeDeriv φ q = 0 := by
  have hlt : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)),
      parabolicTimeCapDensity p φ q < ⊤ := by
    refine ae_lt_top hφ.measurable_capDensity.1 ?_
    simpa only [parabolicTimeCapJ1_def] using hJ1.ne
  refine hlt.mono fun q hq hφ0 ↦ ?_
  by_contra hd0
  rw [parabolicTimeCapDensity_def, capDensity_eq_top_of_nonpos hp hd0 hφ0.le] at hq
  exact lt_irrefl (⊤ : ℝ≥0∞) hq

/-- When `1 < p` and the parabolic spatial capacity `parabolicSpaceCapJ2 p φ` is finite,
`parabolicSpatialLaplacian φ` vanishes almost everywhere on `{φ = 0}` inside `(0, ∞) × E`. -/
theorem parabolicSpatialLaplacian_ae_eq_zero_of_J2_lt_top {p : ℝ} (hp : 1 < p) {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) (hJ2 : parabolicSpaceCapJ2 p φ < ⊤) :
    ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)),
      φ q = 0 → parabolicSpatialLaplacian φ q = 0 := by
  have hlt : ∀ᵐ q ∂((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)),
      parabolicSpaceCapDensity p φ q < ⊤ := by
    refine ae_lt_top hφ.measurable_capDensity.2 ?_
    simpa only [parabolicSpaceCapJ2_def] using hJ2.ne
  refine hlt.mono fun q hq hφ0 ↦ ?_
  by_contra hd0
  rw [parabolicSpaceCapDensity_def, capDensity_eq_top_of_nonpos hp hd0 hφ0.le] at hq
  exact lt_irrefl (⊤ : ℝ≥0∞) hq

private lemma young_capDensity_ineq {p : ℝ} (hp : 1 < p) (uval d φval : ℝ)
    (hφ : 0 ≤ φval) (hd : capDensity p d φval < ⊤) :
    |uval| * |d| ≤ (1 / 2 : ℝ) * |uval| ^ p * φval +
      youngCapacityConst p * (capDensity p d φval).toReal := by
  rcases hφ.eq_or_lt with rfl | hφ_pos
  · have hd0 : d = 0 := by
      by_contra hne
      rw [capDensity_eq_top_of_nonpos hp hne le_rfl] at hd
      exact lt_irrefl (⊤ : ℝ≥0∞) hd
    subst hd0
    simp [hp]
  · have hconj : p.HolderConjugate (Real.conjExponent p) := Real.HolderConjugate.conjExponent hp
    have hp_pos : 0 < p := zero_lt_one.trans hp
    have hp_sub : p - 1 ≠ 0 := sub_ne_zero.mpr hp.ne'
    have hp'_sub : Real.conjExponent p / p = Real.conjExponent p - 1 := by
      rw [Real.conjExponent]
      field_simp [hp_pos.ne', hp_sub]
      ring
    let A : ℝ := (p / 2) ^ (1 / p) * |uval| * φval ^ (1 / p)
    let B : ℝ := (2 / p) ^ (1 / p) * |d| * φval ^ (-(1 / p))
    have hA_nonneg : 0 ≤ A := by positivity
    have hB_nonneg : 0 ≤ B := by positivity
    have hyoung := Real.young_inequality_of_nonneg hA_nonneg hB_nonneg hconj
    have hAB : A * B = |uval| * |d| := by
      have h1 : (p / 2) ^ (1 / p) * (2 / p) ^ (1 / p) = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]
        have hmul : p / 2 * (2 / p) = 1 := by field_simp [hp_pos.ne']
        rw [hmul, Real.one_rpow]
      have h2 : φval ^ (1 / p) * φval ^ (-(1 / p)) = 1 := by
        rw [← Real.rpow_add hφ_pos, add_neg_cancel, Real.rpow_zero]
      calc
        A * B = ((p / 2) ^ (1 / p) * (2 / p) ^ (1 / p)) * (|uval| * |d|) *
            (φval ^ (1 / p) * φval ^ (-(1 / p))) := by
          dsimp [A, B]
          ring
        _ = |uval| * |d| := by rw [h1, h2, one_mul, mul_one]
    have hAp : A ^ p / p = (1 / 2 : ℝ) * |uval| ^ p * φval := by
      have hbase1 : ((p / 2) ^ (1 / p)) ^ p = p / 2 := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hbase2 : (φval ^ (1 / p)) ^ p = φval := by
        rw [← Real.rpow_mul hφ_pos.le, one_div_mul_cancel hp_pos.ne', Real.rpow_one]
      have hAp_eq : A ^ p = ((p / 2) ^ (1 / p) * |uval|) ^ p * (φval ^ (1 / p)) ^ p := by
        dsimp [A]
        exact Real.mul_rpow (by positivity) (by positivity)
      rw [hAp_eq, Real.mul_rpow (by positivity) (abs_nonneg _), hbase1, hbase2]
      field_simp [hp_pos.ne']
    have hBp' : B ^ Real.conjExponent p / Real.conjExponent p =
        youngCapacityConst p * (capDensity p d φval).toReal := by
      have hbase1 : ((2 / p) ^ (1 / p)) ^ Real.conjExponent p =
          (2 / p) ^ (Real.conjExponent p - 1) := by
        rw [← Real.rpow_mul (by positivity), one_div, mul_comm, ← div_eq_mul_inv, hp'_sub]
      have hbase2 : (φval ^ (-(1 / p))) ^ Real.conjExponent p =
          φval ^ (-(Real.conjExponent p - 1)) := by
        rw [← Real.rpow_mul hφ_pos.le, neg_mul, one_div, mul_comm, ← div_eq_mul_inv, hp'_sub]
      have hBp_eq : B ^ Real.conjExponent p =
          ((2 / p) ^ (1 / p) * |d|) ^ Real.conjExponent p *
            (φval ^ (-(1 / p))) ^ Real.conjExponent p := by
        dsimp [B]
        exact Real.mul_rpow (by positivity) (by positivity)
      rw [hBp_eq, Real.mul_rpow (by positivity) (abs_nonneg _), hbase1, hbase2,
        capDensity_of_pos hp hφ_pos,
        ENNReal.toReal_ofReal (div_nonneg (by positivity) (by positivity)),
        youngCapacityConst_def, Real.rpow_neg hφ_pos.le, div_eq_mul_inv]
      ring
    rw [← hAB, ← hAp, ← hBp']
    exact hyoung

/-- **A priori parabolic capacity estimate**: for any global weak solution `u` of
$\partial_t u - \Delta_x u = |u|^p + w(x)$ and any nonnegative test function
$\varphi \in C_c^{1,2}((0, \infty) \times E)$ with $J_1(\varphi) + J_2(\varphi) < \infty$,
$$\iint_{(0, \infty) \times E} w(x)\,\varphi(t, x)\,dx\,dt
  \le c_p\bigl(J_1(\varphi) + J_2(\varphi)\bigr).$$ -/
theorem IsGlobalWeakSemilinearHeat.integral_forcing_mul_le {p : ℝ} {w : E → ℝ} {u : ℝ × E → ℝ}
    (hu : IsGlobalWeakSemilinearHeat p w u) {φ : ℝ × E → ℝ} (hφ : IsParabolicTestFun φ)
    (hφ_nonneg : ∀ q, 0 ≤ φ q)
    (hcap : parabolicTimeCapJ1 p φ + parabolicSpaceCapJ2 p φ < ⊤) :
    ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) ≤
      youngCapacityConst p * (parabolicTimeCapJ1 p φ + parabolicSpaceCapJ2 p φ).toReal := by
  obtain ⟨hp, hw, hu_mem, hweak⟩ := (isGlobalWeakSemilinearHeat_iff.mp hu)
  have hJ1_lt : parabolicTimeCapJ1 p φ < ⊤ := lt_of_le_of_lt le_self_add hcap
  have hJ2_lt : parabolicSpaceCapJ2 p φ < ⊤ := lt_of_le_of_lt le_add_self hcap
  let μ : Measure (ℝ × E) :=
    ((volume : Measure ℝ).prod (volume : Measure E)).restrict
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))
  have hweak_eq := hweak φ hφ hφ_nonneg
  have hterms := integrable_weak_terms_of_isParabolicTestFun hp hw hu_mem hφ
  have hup_int : Integrable (fun q ↦ |u q| ^ p * φ q) μ := hterms.1.integrableOn
  have hdt_int : Integrable (fun q ↦ u q * parabolicTimeDeriv φ q) μ := hterms.2.2.1.integrableOn
  have hΔ_int : Integrable (fun q ↦ u q * parabolicSpatialLaplacian φ q) μ :=
    hterms.2.2.2.integrableOn
  have hmeas := hφ.measurable_capDensity (p := p)
  have hq1_lt : ∀ᵐ q ∂μ, parabolicTimeCapDensity p φ q < ⊤ :=
    ae_lt_top hmeas.1 (by simpa only [parabolicTimeCapJ1_def] using hJ1_lt.ne)
  have hq2_lt : ∀ᵐ q ∂μ, parabolicSpaceCapDensity p φ q < ⊤ :=
    ae_lt_top hmeas.2 (by simpa only [parabolicSpaceCapJ2_def] using hJ2_lt.ne)
  let q1 : ℝ × E → ℝ := fun q ↦ (parabolicTimeCapDensity p φ q).toReal
  let q2 : ℝ × E → ℝ := fun q ↦ (parabolicSpaceCapDensity p φ q).toReal
  have hq1_int : Integrable q1 μ :=
    integrable_toReal_of_lintegral_ne_top hmeas.1.aemeasurable
      (by simpa only [parabolicTimeCapJ1_def] using hJ1_lt.ne)
  have hq2_int : Integrable q2 μ :=
    integrable_toReal_of_lintegral_ne_top hmeas.2.aemeasurable
      (by simpa only [parabolicSpaceCapJ2_def] using hJ2_lt.ne)
  have hq1_eval : ∫ q, q1 q ∂μ = (parabolicTimeCapJ1 p φ).toReal := by
    rw [integral_toReal hmeas.1.aemeasurable hq1_lt, parabolicTimeCapJ1_def]
  have hq2_eval : ∫ q, q2 q ∂μ = (parabolicSpaceCapJ2 p φ).toReal := by
    rw [integral_toReal hmeas.2.aemeasurable hq2_lt, parabolicSpaceCapJ2_def]
  have hptwise : ∀ᵐ q ∂μ,
      |u q| * |parabolicTimeDeriv φ q| + |u q| * |parabolicSpatialLaplacian φ q| ≤
        |u q| ^ p * φ q + youngCapacityConst p * (q1 q + q2 q) := by
    filter_upwards [hq1_lt, hq2_lt] with q h1 h2
    have hy1 := young_capDensity_ineq hp (u q) (parabolicTimeDeriv φ q) (φ q) (hφ_nonneg q)
      (by simpa only [parabolicTimeCapDensity_def] using h1)
    have hy2 := young_capDensity_ineq hp (u q) (parabolicSpatialLaplacian φ q) (φ q)
      (hφ_nonneg q) (by simpa only [parabolicSpaceCapDensity_def] using h2)
    have hq1_eq : (capDensity p (parabolicTimeDeriv φ q) (φ q)).toReal = q1 q := by
      simp only [q1, parabolicTimeCapDensity_def]
    have hq2_eq : (capDensity p (parabolicSpatialLaplacian φ q) (φ q)).toReal = q2 q := by
      simp only [q2, parabolicSpaceCapDensity_def]
    rw [hq1_eq] at hy1
    rw [hq2_eq] at hy2
    linarith
  have habs_dt : ∫ q, |u q * parabolicTimeDeriv φ q| ∂μ =
      ∫ q, |u q| * |parabolicTimeDeriv φ q| ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun q ↦ abs_mul _ _)
  have habs_Δ : ∫ q, |u q * parabolicSpatialLaplacian φ q| ∂μ =
      ∫ q, |u q| * |parabolicSpatialLaplacian φ q| ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun q ↦ abs_mul _ _)
  have hneg_dt : -(∫ q, u q * parabolicTimeDeriv φ q ∂μ) ≤
      ∫ q, |u q| * |parabolicTimeDeriv φ q| ∂μ := by
    rw [← habs_dt]
    calc
      -(∫ q, u q * parabolicTimeDeriv φ q ∂μ)
          ≤ ‖-(∫ q, u q * parabolicTimeDeriv φ q ∂μ)‖ := le_abs_self _
      _ = ‖∫ q, u q * parabolicTimeDeriv φ q ∂μ‖ := norm_neg _
      _ ≤ ∫ q, ‖u q * parabolicTimeDeriv φ q‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ q, |u q * parabolicTimeDeriv φ q| ∂μ := rfl
  have hneg_Δ : -(∫ q, u q * parabolicSpatialLaplacian φ q ∂μ) ≤
      ∫ q, |u q| * |parabolicSpatialLaplacian φ q| ∂μ := by
    rw [← habs_Δ]
    calc
      -(∫ q, u q * parabolicSpatialLaplacian φ q ∂μ)
          ≤ ‖-(∫ q, u q * parabolicSpatialLaplacian φ q ∂μ)‖ := le_abs_self _
      _ = ‖∫ q, u q * parabolicSpatialLaplacian φ q ∂μ‖ := norm_neg _
      _ ≤ ∫ q, ‖u q * parabolicSpatialLaplacian φ q‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ q, |u q * parabolicSpatialLaplacian φ q| ∂μ := rfl
  have hdt_abs_int : Integrable (fun q ↦ |u q| * |parabolicTimeDeriv φ q|) μ := by
    simpa only [← abs_mul] using hdt_int.abs
  have hΔ_abs_int : Integrable (fun q ↦ |u q| * |parabolicSpatialLaplacian φ q|) μ := by
    simpa only [← abs_mul] using hΔ_int.abs
  have hbound : ∫ q, (|u q| * |parabolicTimeDeriv φ q| +
        |u q| * |parabolicSpatialLaplacian φ q|) ∂μ ≤
      ∫ q, |u q| ^ p * φ q ∂μ +
        youngCapacityConst p * (parabolicTimeCapJ1 p φ + parabolicSpaceCapJ2 p φ).toReal := by
    calc
      ∫ q, (|u q| * |parabolicTimeDeriv φ q| + |u q| * |parabolicSpatialLaplacian φ q|) ∂μ
          ≤ ∫ q, (|u q| ^ p * φ q + youngCapacityConst p * (q1 q + q2 q)) ∂μ :=
        integral_mono_ae (hdt_abs_int.add hΔ_abs_int)
          (hup_int.add ((hq1_int.add hq2_int).const_mul (youngCapacityConst p))) hptwise
      _ = ∫ q, |u q| ^ p * φ q ∂μ +
          youngCapacityConst p * (∫ q, q1 q ∂μ + ∫ q, q2 q ∂μ) := by
        have hsumq : Integrable (fun q ↦ youngCapacityConst p * (q1 q + q2 q)) μ :=
          (hq1_int.add hq2_int).const_mul (youngCapacityConst p)
        rw [integral_add hup_int hsumq, integral_const_mul, integral_add hq1_int hq2_int]
      _ = ∫ q, |u q| ^ p * φ q ∂μ +
          youngCapacityConst p * (parabolicTimeCapJ1 p φ + parabolicSpaceCapJ2 p φ).toReal := by
        rw [hq1_eval, hq2_eval, ENNReal.toReal_add hJ1_lt.ne hJ2_lt.ne]
  have hsum_int : ∫ q, (|u q| * |parabolicTimeDeriv φ q| +
      |u q| * |parabolicSpatialLaplacian φ q|) ∂μ =
      (∫ q, |u q| * |parabolicTimeDeriv φ q| ∂μ) +
        ∫ q, |u q| * |parabolicSpatialLaplacian φ q| ∂μ :=
    integral_add hdt_abs_int hΔ_abs_int
  change ∫ q, |u q| ^ p * φ q ∂μ + ∫ q, w q.2 * φ q ∂μ =
      -(∫ q, u q * parabolicTimeDeriv φ q ∂μ) -
        ∫ q, u q * parabolicSpatialLaplacian φ q ∂μ at hweak_eq
  change ∫ q, w q.2 * φ q ∂μ ≤
    youngCapacityConst p * (parabolicTimeCapJ1 p φ + parabolicSpaceCapJ2 p φ).toReal
  linarith

end CapacityAPriori

section ProductCapacity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma capDensity_mul_right {p d φval c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) :
    capDensity p (d * c) (φval * c) = capDensity p d φval * ENNReal.ofReal c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [hp]
  rcases le_or_gt φval 0 with hφ | hφ
  · by_cases hd : d = 0
    · subst hd
      simp [hp]
    · rw [capDensity_eq_top_of_nonpos hp (mul_ne_zero hd hc_pos.ne')
          (mul_nonpos_of_nonpos_of_nonneg hφ hc_pos.le),
        capDensity_eq_top_of_nonpos hp hd hφ,
        ENNReal.top_mul (ENNReal.ofReal_pos.mpr hc_pos).ne']
  · rw [capDensity_of_pos hp (mul_pos hφ hc_pos), capDensity_of_pos hp hφ,
      ← ENNReal.ofReal_mul (div_nonneg (by positivity) (by positivity))]
    congr 1
    rw [abs_mul, abs_of_pos hc_pos, Real.mul_rpow (abs_nonneg d) hc_pos.le,
      Real.mul_rpow hφ.le hc_pos.le]
    have hpow : c ^ Real.conjExponent p / c ^ (Real.conjExponent p - 1) = c := by
      rw [← Real.rpow_sub hc_pos, sub_sub_cancel, Real.rpow_one]
    calc
      |d| ^ Real.conjExponent p * c ^ Real.conjExponent p /
          (φval ^ (Real.conjExponent p - 1) * c ^ (Real.conjExponent p - 1))
          = (|d| ^ Real.conjExponent p / φval ^ (Real.conjExponent p - 1)) *
              (c ^ Real.conjExponent p / c ^ (Real.conjExponent p - 1)) := by ring
      _ = |d| ^ Real.conjExponent p / φval ^ (Real.conjExponent p - 1) * c := by rw [hpow]

/-- Product factorization of the parabolic time capacity functional:
$J_1(\eta \otimes \phi) = I_1(\eta)\,K_0(\phi)$ for $p > 1$, $\eta \in C^1(\mathbb{R})$, and
nonnegative compactly supported continuous $\phi \colon E \to \mathbb{R}$. -/
theorem parabolicTimeCapJ1_separableTest {p : ℝ} (hp : 1 < p) {η : ℝ → ℝ} (hη_cd : ContDiff ℝ 1 η)
    {φ : E → ℝ} (hφ_cont : Continuous φ) (hφ_cs : HasCompactSupport φ)
    (hφ_nonneg : ∀ x, 0 ≤ φ x) :
    parabolicTimeCapJ1 p (separableTest η φ) =
      timeProfileCapI1 p η * ENNReal.ofReal (spaceProfileCapK0 φ) := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ capDensity p (deriv η t) (η t)
  let g : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hf_meas : Measurable f :=
    measurable_capDensity (hη_cd.continuous_deriv le_rfl) hη_cd.continuous
  have hg_meas : Measurable g := ENNReal.continuous_ofReal.measurable.comp hφ_cont.measurable
  have hprod_meas : AEMeasurable (fun q : ℝ × E ↦ f q.1 * g q.2)
      (((volume : Measure ℝ).prod (volume : Measure E)).restrict
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))) :=
    ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aemeasurable
  have hpt : ∀ q : ℝ × E, parabolicTimeCapDensity p (separableTest η φ) q = f q.1 * g q.2 := by
    intro q
    rw [parabolicTimeCapDensity_def,
      parabolicTimeDeriv_separableTest (hη_cd.differentiable one_ne_zero), separableTest_apply]
    exact capDensity_mul_right hp (hφ_nonneg q.2)
  have hK0 : ENNReal.ofReal (spaceProfileCapK0 φ) = ∫⁻ x : E, g x := by
    rw [spaceProfileCapK0_def]
    exact ofReal_integral_eq_lintegral_ofReal
      (hφ_cont.integrable_of_hasCompactSupport hφ_cs) (ae_of_all _ hφ_nonneg)
  rw [parabolicTimeCapJ1_def]
  simp_rw [hpt]
  rw [setLIntegral_prod (fun q : ℝ × E ↦ f q.1 * g q.2) hprod_meas]
  simp_rw [Measure.restrict_univ, lintegral_const_mul _ hg_meas]
  rw [lintegral_mul_const _ hf_meas, timeProfileCapI1_def, ← hK0]

/-- Product factorization of the parabolic spatial capacity functional:
$J_2(\eta \otimes \phi) = I_0(\eta)\,K_2(\phi)$ for $p > 1$, nonnegative compactly supported
continuous $\eta \colon \mathbb{R} \to \mathbb{R}$, and $\phi \in C^2(E)$. -/
theorem parabolicSpaceCapJ2_separableTest {p : ℝ} (hp : 1 < p) {η : ℝ → ℝ}
    (hη_cont : Continuous η) (hη_cs : HasCompactSupport η) (hη_nonneg : ∀ t, 0 ≤ η t)
    {φ : E → ℝ} (hφ_cd : ContDiff ℝ 2 φ) :
    parabolicSpaceCapJ2 p (separableTest η φ) =
      ENNReal.ofReal (timeProfileCapI0 η) * spaceProfileCapK2 p φ := by
  let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (η t)
  let g : E → ℝ≥0∞ := fun x ↦ capDensity p (Δ φ x) (φ x)
  have hf_meas : Measurable f := ENNReal.continuous_ofReal.measurable.comp hη_cont.measurable
  have hg_meas : Measurable g :=
    measurable_capDensity hφ_cd.continuous_laplacian hφ_cd.continuous
  have hprod_meas : AEMeasurable (fun q : ℝ × E ↦ f q.1 * g q.2)
      (((volume : Measure ℝ).prod (volume : Measure E)).restrict
        (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E))) :=
    ((hf_meas.comp measurable_fst).mul (hg_meas.comp measurable_snd)).aemeasurable
  have hpt : ∀ q : ℝ × E, parabolicSpaceCapDensity p (separableTest η φ) q = f q.1 * g q.2 := by
    intro q
    rw [parabolicSpaceCapDensity_def,
      parabolicSpatialLaplacian_separableTest η q hφ_cd.contDiffAt, separableTest_apply,
      mul_comm (η q.1) (Δ φ q.2), mul_comm (η q.1) (φ q.2),
      capDensity_mul_right hp (hη_nonneg q.1), mul_comm]
  have hI0 : ENNReal.ofReal (timeProfileCapI0 η) = ∫⁻ t in Set.Ioi (0 : ℝ), f t := by
    rw [timeProfileCapI0_def]
    exact ofReal_integral_eq_lintegral_ofReal
      (hη_cont.integrable_of_hasCompactSupport hη_cs).integrableOn (ae_of_all _ hη_nonneg)
  rw [parabolicSpaceCapJ2_def]
  simp_rw [hpt]
  rw [setLIntegral_prod (fun q : ℝ × E ↦ f q.1 * g q.2) hprod_meas]
  simp_rw [Measure.restrict_univ, lintegral_const_mul _ hg_meas]
  rw [lintegral_mul_const _ hf_meas, spaceProfileCapK2_def, ← hI0]

/-- Separable parabolic capacity a priori bound: testing a global weak solution against
$\eta \otimes \phi$ with $I_0(\eta) > 0$, $I_1(\eta) < \infty$, and $K_2(\phi) < \infty$ yields
$$\int_E w(x)\,\phi(x)\,dx
  \le c_p\left(\frac{I_1(\eta)}{I_0(\eta)}\,K_0(\phi) + K_2(\phi)\right).$$ -/
theorem IsGlobalWeakSemilinearHeat.integral_forcing_mul_le_separable {p : ℝ} {w : E → ℝ}
    {u : ℝ × E → ℝ} (hu : IsGlobalWeakSemilinearHeat p w u) {η : ℝ → ℝ}
    (hη_cd : ContDiff ℝ 1 η) (hη_cs : HasCompactSupport η) (hη_supp : tsupport η ⊆ Set.Ioi 0)
    (hη_nonneg : ∀ t, 0 ≤ η t) {φ : E → ℝ} (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_cs : HasCompactSupport φ) (hφ_nonneg : ∀ x, 0 ≤ φ x)
    (hI0 : 0 < timeProfileCapI0 η) (hI1 : timeProfileCapI1 p η < ⊤)
    (hK2 : spaceProfileCapK2 p φ < ⊤) :
    ∫ x : E, w x * φ x ≤
      youngCapacityConst p *
        ((timeProfileCapI1 p η).toReal / timeProfileCapI0 η * spaceProfileCapK0 φ +
          (spaceProfileCapK2 p φ).toReal) := by
  obtain ⟨hp, hw, -, -⟩ := (isGlobalWeakSemilinearHeat_iff.mp hu)
  have hψ : IsParabolicTestFun (separableTest η φ) :=
    isParabolicTestFun_separableTest hη_cd hη_cs hη_supp hφ_cd hφ_cs
  have hψ_nonneg : ∀ q, 0 ≤ separableTest η φ q := separableTest_nonneg hη_nonneg hφ_nonneg
  have hJ1_eq := parabolicTimeCapJ1_separableTest hp hη_cd hφ_cd.continuous hφ_cs hφ_nonneg
  have hJ2_eq := parabolicSpaceCapJ2_separableTest hp hη_cd.continuous hη_cs hη_nonneg hφ_cd
  have hJ1_lt : parabolicTimeCapJ1 p (separableTest η φ) < ⊤ :=
    hJ1_eq ▸ ENNReal.mul_lt_top hI1 ENNReal.ofReal_lt_top
  have hJ2_lt : parabolicSpaceCapJ2 p (separableTest η φ) < ⊤ :=
    hJ2_eq ▸ ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK2
  have hcap : parabolicTimeCapJ1 p (separableTest η φ) +
      parabolicSpaceCapJ2 p (separableTest η φ) < ⊤ :=
    ENNReal.add_lt_top.mpr ⟨hJ1_lt, hJ2_lt⟩
  have hbound := hu.integral_forcing_mul_le hψ hψ_nonneg hcap
  have hI0_eq : ∫ t : ℝ, η t = timeProfileCapI0 η := by
    rw [timeProfileCapI0_def]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    exact image_eq_zero_of_notMem_tsupport fun hmem ↦ ht (hη_supp hmem)
  have hlhs : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * separableTest η φ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      timeProfileCapI0 η * ∫ x : E, w x * φ x := by
    rw [setIntegral_forcing_separableTest hw hη_cd.continuous hη_cs hη_supp hφ_cd.continuous hφ_cs,
      hI0_eq]
  have hK0_nonneg : 0 ≤ spaceProfileCapK0 φ := by
    rw [spaceProfileCapK0_def]
    exact integral_nonneg hφ_nonneg
  have hrhs : (parabolicTimeCapJ1 p (separableTest η φ) +
      parabolicSpaceCapJ2 p (separableTest η φ)).toReal =
      (timeProfileCapI1 p η).toReal * spaceProfileCapK0 φ +
        timeProfileCapI0 η * (spaceProfileCapK2 p φ).toReal := by
    rw [ENNReal.toReal_add hJ1_lt.ne hJ2_lt.ne, hJ1_eq, hJ2_eq, ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hK0_nonneg, ENNReal.toReal_ofReal hI0.le]
  rw [hlhs, hrhs] at hbound
  refine le_of_mul_le_mul_left ?_ hI0
  calc
    timeProfileCapI0 η * ∫ x : E, w x * φ x
        ≤ youngCapacityConst p *
            ((timeProfileCapI1 p η).toReal * spaceProfileCapK0 φ +
              timeProfileCapI0 η * (spaceProfileCapK2 p φ).toReal) := hbound
    _ = timeProfileCapI0 η *
          (youngCapacityConst p *
            ((timeProfileCapI1 p η).toReal / timeProfileCapI0 η * spaceProfileCapK0 φ +
              (spaceProfileCapK2 p φ).toReal)) := by
      field_simp [hI0.ne']

end ProductCapacity

section SteadyTestHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma hasCompactSupport_slice_of_isParabolicTestFun {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) (t : ℝ) : HasCompactSupport (fun x ↦ φ (t, x)) := by
  refine HasCompactSupport.of_support_subset_isCompact (hφ.2.1.isCompact.image continuous_snd) ?_
  intro x hx
  exact ⟨(t, x), subset_tsupport φ hx, rfl⟩

private lemma integral_parabolicTimeDeriv_eq_zero {φ : ℝ × E → ℝ}
    (hφ : IsParabolicTestFun φ) (x : E) :
    ∫ t in Set.Ioi (0 : ℝ), parabolicTimeDeriv φ (t, x) = 0 := by
  obtain ⟨_, b, _, ha, hab, _, hbox⟩ := hφ.exists_box_tsupport
  have h0_zero : φ (0, x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    exact (lt_self_iff_false (0 : ℝ)).mp (hφ.2.2.1 hmem).1
  have hb_zero : φ (b + 1, x) = 0 := by
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hle : b + 1 ≤ b := (hbox hmem).1.2
    linarith
  have houtside : ∀ t : ℝ, b + 1 < t → parabolicTimeDeriv φ (t, x) = 0 := by
    intro t ht
    refine parabolicTimeDeriv_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    have hle : t ≤ b := (hbox hmem).1.2
    linarith
  have hind : Set.indicator (Set.Ioi (0 : ℝ)) (fun t ↦ parabolicTimeDeriv φ (t, x)) =
      Set.indicator (Set.Ioc (0 : ℝ) (b + 1)) (fun t ↦ parabolicTimeDeriv φ (t, x)) := by
    ext t
    by_cases ht1 : 0 < t
    · by_cases ht2 : t ≤ b + 1
      · simp [Set.mem_Ioi.mpr ht1, Set.mem_Ioc, ht1, ht2]
      · have hgt : b + 1 < t := lt_of_not_ge ht2
        simp [Set.mem_Ioi.mpr ht1, Set.mem_Ioc, ht2, houtside t hgt]
    · simp [Set.mem_Ioi, ht1, Set.mem_Ioc]
  have hIoc : ∫ t in Set.Ioi (0 : ℝ), parabolicTimeDeriv φ (t, x) =
      ∫ t in Set.Ioc (0 : ℝ) (b + 1), parabolicTimeDeriv φ (t, x) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc, hind]
  have hb_nonneg : (0 : ℝ) ≤ b + 1 := by
    have : 0 < b := lt_of_lt_of_le ha hab
    linarith
  have hcont : ContinuousOn (fun s ↦ φ (s, x)) (Set.Icc 0 (b + 1)) :=
    (hφ.1.comp (continuous_id.prodMk continuous_const)).continuousOn
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) (b + 1),
      HasDerivAt (fun r ↦ φ (r, x)) (parabolicTimeDeriv φ (s, x)) s := by
    intro s hs
    have hdiff := hφ.2.2.2.1 (s, x) ⟨hs.1, trivial⟩
    simpa only [parabolicTimeDeriv_def] using hdiff.hasDerivAt
  have hint : IntervalIntegrable (fun s ↦ parabolicTimeDeriv φ (s, x)) volume 0 (b + 1) :=
    (hφ.continuous_timeDeriv.comp (continuous_id.prodMk continuous_const)).intervalIntegrable 0
      (b + 1)
  rw [hIoc, ← intervalIntegral.integral_of_le hb_nonneg,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb_nonneg hcont hderiv hint,
    hb_zero, h0_zero, sub_self]

end SteadyTestHelpers

section SteadyStateBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Green's second identity for $C^2(E) \times C_c^2(E)$**: if $v \in C^2(E)$ and
$\psi \in C_c^2(E)$, then $\int_E v(x)\,\Delta\psi(x)\,dx = \int_E \Delta v(x)\,\psi(x)\,dx$. -/
theorem integral_mul_laplacian_eq_integral_laplacian_mul {v ψ : E → ℝ}
    (hv : ContDiff ℝ 2 v) (hψ : ContDiff ℝ 2 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∫ x : E, v x * Δ ψ x = ∫ x : E, Δ v x * ψ x := by
  obtain ⟨χ, hχ_cd, -, hχ_one, hχ_cs, -⟩ :=
    hψ_cs.exists_contDiff_cutoff_eventuallyEq_one isOpen_univ (Set.subset_univ _)
  let u : E → ℝ := fun x ↦ χ x * v x
  have hu_cd : ContDiff ℝ 1 u := (hχ_cd.of_le (by simp)).mul (hv.of_le one_le_two)
  have hu_cs : HasCompactSupport u := hχ_cs.mul_right
  have h1 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := (volume : Measure E)) hv (hψ.of_le one_le_two) hψ_cs
  have h2 := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian
    (μ := (volume : Measure E)) hψ hu_cd hu_cs
  have hgrad : ∀ x : E, ⟪∇ ψ x, ∇ u x⟫_ℝ = ⟪∇ v x, ∇ ψ x⟫_ℝ := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have huv : u =ᶠ[𝓝 x] v := by
        filter_upwards [hχ_one x hx] with y hy
        simp [u, hy]
      have hgrad_eq : ∇ u x = ∇ v x := by
        simp [_root_.gradient, huv.fderiv_eq]
      rw [hgrad_eq, real_inner_comm]
    · have hψ0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hgrad_ψ : ∇ ψ x = 0 := by
        simp [_root_.gradient, hψ0.fderiv_eq]
      simp [hgrad_ψ]
  have hval : ∀ x : E, u x * Δ ψ x = v x * Δ ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · simp [u, (hχ_one x hx).self_of_nhds]
    · have hψ0 : ψ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx
      have hΔ_ψ : Δ ψ x = 0 := by
        simpa [Pi.zero_def, InnerProductSpace.laplacian_const] using
          (InnerProductSpace.laplacian_congr_nhds hψ0).eq_of_nhds
      simp [hΔ_ψ]
  simp_rw [hgrad] at h2
  simp_rw [hval] at h2
  have hlhs : ∫ x : E, ψ x * Δ v x = ∫ x : E, Δ v x * ψ x :=
    integral_congr_ae (ae_of_all _ fun x ↦ mul_comm _ _)
  linarith

/-- **Steady-state bridge**: if $p > 1$, $w \in L^1_{\mathrm{loc}}(E)$, and $v \in C^2(E)$ satisfies
$-\Delta v(x) = |v(x)|^p + w(x)$ almost everywhere on $E$, then $u(t, x) \coloneqq v(x)$ is a
global weak solution of $\partial_t u - \Delta_x u = |u|^p + w(x)$ in $(0, \infty) \times E$. -/
theorem isGlobalWeakSemilinearHeat_of_steady {p : ℝ} (hp : 1 < p) {w : E → ℝ}
    (hw : LocallyIntegrable w (volume : Measure E)) {v : E → ℝ} (hv : ContDiff ℝ 2 v)
    (heq : ∀ᵐ x : E, -Δ v x = |v x| ^ p + w x) :
    IsGlobalWeakSemilinearHeat p w (fun q : ℝ × E ↦ v q.2) := by
  have hu_mem : MeasureTheory.MemLpLoc (fun q : ℝ × E ↦ v q.2) (ENNReal.ofReal p)
      (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E)) ((volume : Measure ℝ).prod (volume : Measure E)) :=
    (hv.continuous.comp continuous_snd).continuousOn.memLpLoc_of_isFiniteMeasureOnCompacts
  refine isGlobalWeakSemilinearHeat_iff.mpr ⟨hp, hw, hu_mem, fun φ hφ _ ↦ ?_⟩
  have hterms := integrable_weak_terms_of_isParabolicTestFun hp hw hu_mem hφ
  have hsupp_φ : ∀ t x, t ≤ 0 → φ (t, x) = 0 := by
    intro t x ht
    refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
    exact ht.not_gt (hφ.2.2.1 hmem).1
  have hsupp_dt : ∀ t x, t ≤ 0 → v x * parabolicTimeDeriv φ (t, x) = 0 := by
    intro t x ht
    have hdt0 : parabolicTimeDeriv φ (t, x) = 0 :=
      parabolicTimeDeriv_eq_zero_of_notMem_tsupport fun hmem ↦ ht.not_gt (hφ.2.2.1 hmem).1
    simp [hdt0]
  have hsupp_Δ : ∀ t x, t ≤ 0 → v x * parabolicSpatialLaplacian φ (t, x) = 0 := by
    intro t x ht
    have hΔ0 : parabolicSpatialLaplacian φ (t, x) = 0 :=
      parabolicSpatialLaplacian_eq_zero_of_notMem_tsupport fun hmem ↦ ht.not_gt (hφ.2.2.1 hmem).1
    simp [hΔ0]
  have htime_zero : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      v q.2 * parabolicTimeDeriv φ q ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    rw [(setIntegral_Ioi_prod_eq_iterated hterms.2.2.1 hsupp_dt).2]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    change ∫ t in Set.Ioi (0 : ℝ), v x * parabolicTimeDeriv φ (t, x) = 0
    rw [integral_const_mul, integral_parabolicTimeDeriv_eq_zero hφ x, mul_zero]
  have hlap_iter : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      v q.2 * parabolicSpatialLaplacian φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : E, v x * Δ (fun y ↦ φ (t, y)) x := by
    rw [(setIntegral_Ioi_prod_eq_iterated hterms.2.2.2 hsupp_Δ).1]
    simp_rw [parabolicSpatialLaplacian_def]
  have hslice_eq : ∀ t ∈ Set.Ioi (0 : ℝ),
      -(∫ x : E, v x * Δ (fun y ↦ φ (t, y)) x) =
        (∫ x : E, |v x| ^ p * φ (t, x)) + ∫ x : E, w x * φ (t, x) := by
    intro t ht
    have hφt_cd : ContDiff ℝ 2 (fun y ↦ φ (t, y)) := hφ.2.2.2.2.2.1 t ht
    have hφt_cs : HasCompactSupport (fun y ↦ φ (t, y)) :=
      hasCompactSupport_slice_of_isParabolicTestFun hφ t
    have hgreen := integral_mul_laplacian_eq_integral_laplacian_mul hv hφt_cd hφt_cs
    have hv_int : Integrable (fun x : E ↦ |v x| ^ p * φ (t, x)) :=
      ((hv.continuous.abs.rpow_const fun _ ↦ Or.inr (zero_lt_one.trans hp).le).mul
        hφt_cd.continuous).integrable_of_hasCompactSupport hφt_cs.mul_left
    have hw_int : Integrable (fun x : E ↦ w x * φ (t, x)) := by
      simpa [mul_comm] using hw.integrable_smul_left_of_hasCompactSupport hφt_cd.continuous hφt_cs
    have hae : (fun x : E ↦ -(Δ v x * φ (t, x))) =ᵐ[volume]
        fun x : E ↦ |v x| ^ p * φ (t, x) + w x * φ (t, x) := by
      refine heq.mono fun x hx ↦ ?_
      calc
        -(Δ v x * φ (t, x)) = (-Δ v x) * φ (t, x) := by ring
        _ = (|v x| ^ p + w x) * φ (t, x) := by rw [hx]
        _ = |v x| ^ p * φ (t, x) + w x * φ (t, x) := by ring
    rw [hgreen, ← integral_neg, integral_congr_ae hae, integral_add hv_int hw_int]
  have h1_iter : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |v q.2| ^ p * φ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : E, |v x| ^ p * φ (t, x) :=
    (setIntegral_Ioi_prod_eq_iterated hterms.1
      (fun t x ht ↦ by simp [hsupp_φ t x ht])).1
  have h2_iter : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      ∫ t in Set.Ioi (0 : ℝ), ∫ x : E, w x * φ (t, x) :=
    (setIntegral_Ioi_prod_eq_iterated hterms.2.1
      (fun t x ht ↦ by simp [hsupp_φ t x ht])).1
  have h1_t : IntegrableOn (fun t ↦ ∫ x : E, |v x| ^ p * φ (t, x)) (Set.Ioi (0 : ℝ)) :=
    (hterms.1.integral_prod_left).integrableOn
  have h2_t : IntegrableOn (fun t ↦ ∫ x : E, w x * φ (t, x)) (Set.Ioi (0 : ℝ)) :=
    (hterms.2.1.integral_prod_left).integrableOn
  rw [htime_zero, neg_zero, zero_sub, hlap_iter, ← integral_neg]
  have hneg_t : (∫ t in Set.Ioi (0 : ℝ), -(∫ x : E, v x * Δ (fun y ↦ φ (t, y)) x)) =
      ∫ t in Set.Ioi (0 : ℝ),
        ((∫ x : E, |v x| ^ p * φ (t, x)) + ∫ x : E, w x * φ (t, x)) :=
    setIntegral_congr_fun measurableSet_Ioi hslice_eq
  rw [hneg_t, integral_add h1_t h2_t, ← h1_iter, ← h2_iter]

end SteadyStateBridge

end TauCeti.PDE
