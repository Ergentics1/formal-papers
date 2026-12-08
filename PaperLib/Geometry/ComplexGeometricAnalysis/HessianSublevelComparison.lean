/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.HessianMixedWedge
public import PaperLib.Geometry.ComplexGeometricAnalysis.KHessianPotential

import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejComparison
import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Geometry.Manifold.DeRham.DegreeZero
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.BoundarylessStokes
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Cohomological Mass Invariance, Sublevel Comparison, and Uniqueness for Complex $k$-Hessians

Global integral comparison and uniqueness results for smooth complex $k$-Hessian equations on a
compact Kähler manifold $(M, \sigma)$ of complex dimension $n$:

1. **Cohomological mass invariance**:
   `TauCeti.integral_wedgePowerRatio_closed_perturbedForm_eq`:
   $\int_M F_k(\omega_0 + i\partial\bar\partial \varphi)\,d\mu_\sigma =
   \int_M F_k(\omega_0)\,d\mu_\sigma$ for every closed $J_M$-invariant smooth $2$-form $\omega_0$.
2. **Smooth sublevel comparison principle**:
   `TauCeti.integral_wedgePowerRatio_le_of_le`:
   $\int_{\{v \le w\}} F_k(\omega_0 + i\partial\bar\partial w)\,d\mu_\sigma \le
   \int_{\{v \le w\}} F_k(\omega_0 + i\partial\bar\partial v)\,d\mu_\sigma$ whenever
   $\omega_0 + i\partial\bar\partial v$ and $\omega_0 + i\partial\bar\partial w$ are both
   $k$-positive with respect to $\sigma$ ($1 \le k \le n$).
3. **Uniqueness**:
   `TauCeti.eq_const_of_wedgePowerRatio_perturbedForm_eq` (modulo additive constants) and
   `TauCeti.eq_of_wedgePowerRatio_perturbedForm_eq_of_sSup_eq_zero` (supremum-normalized).
4. **Non-vacuity witness**:
   `OnePoint.fubiniStudy_sublevel_comparison_witness` on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$.

## Main declarations

* `TauCeti.integral_wedgePowerRatio_closed_perturbedForm_eq`
* `TauCeti.integral_wedgePowerRatio_le_of_le`
* `TauCeti.eq_const_of_wedgePowerRatio_perturbedForm_eq`
* `TauCeti.eq_of_wedgePowerRatio_perturbedForm_eq_of_sSup_eq_zero`
* `OnePoint.fubiniStudy_sublevel_comparison_witness`
-/

@[expose] public section
noncomputable section

open Bundle Filter Finset MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

section CohomologyAndComparison

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

private lemma continuous_finset_sum_of_mem {α : Type*} [TopologicalSpace α] {ι : Type*}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M] in
private lemma mixedWedgeRatio_realIDelDelBar_add_smul_eq_sum (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (α : SmoothTwoForm 𝓘(ℝ, E) M) (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (s : ℝ) (x : M) :
    mixedWedgeRatio hσ hn (realIDelDelBar E u) (α + s • realIDelDelBar E u) k x =
      (k : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : ℝ) * ((r : ℝ) * s ^ (r - 1)) *
          kahlerFormRatio hσ hn (mixedBinomTopForm σ α (realIDelDelBar E u) hkn r) x := by
  have hd1 : HasDerivAt
      (fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • realIDelDelBar E u) k x)
      ((k : ℝ) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
        (α + s • realIDelDelBar E u) k x) s := by
    have h1 := hasDerivAt_wedgePowerRatio_add_smul hσ hn hk1 hkn
      (α + s • realIDelDelBar E u) (realIDelDelBar E u) x
    have hsub0 : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
      simpa using (hasDerivAt_id s).sub_const s
    have h1' : HasDerivAt
        (fun t : ℝ ↦ wedgePowerRatio hσ hn
          (α + s • realIDelDelBar E u + t • realIDelDelBar E u) k x)
        ((k : ℝ) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          (α + s • realIDelDelBar E u) k x) (s - s) := by
      rwa [sub_self]
    have hcomp := h1'.comp (h := fun t : ℝ ↦ t - s) s hsub0
    have hcomp_fn : ((fun t : ℝ ↦ wedgePowerRatio hσ hn
          (α + s • realIDelDelBar E u + t • realIDelDelBar E u) k x) ∘
          (fun t : ℝ ↦ t - s)) =
        fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • realIDelDelBar E u) k x := by
      funext t; dsimp only [Function.comp_apply]; rw [add_assoc, ← add_smul, add_sub_cancel]
    rwa [hcomp_fn, mul_one] at hcomp
  have hd2 : HasDerivAt
      (fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • realIDelDelBar E u) k x)
      (∑ r ∈ Finset.range (k + 1),
        (Nat.choose k r : ℝ) * ((r : ℝ) * s ^ (r - 1)) *
          kahlerFormRatio hσ hn (mixedBinomTopForm σ α (realIDelDelBar E u) hkn r) x) s := by
    have hpoly : (fun t : ℝ ↦ wedgePowerRatio hσ hn (α + t • realIDelDelBar E u) k x) =
        fun t : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * t ^ r *
            kahlerFormRatio hσ hn (mixedBinomTopForm σ α (realIDelDelBar E u) hkn r) x :=
      funext fun t ↦ wedgePowerRatio_add_smul_eq_sum hσ hn hkn α (realIDelDelBar E u) t x
    rw [hpoly]
    convert HasDerivAt.sum fun r _ ↦
      (((hasDerivAt_pow r s).const_mul (Nat.choose k r : ℝ)).mul_const
        (kahlerFormRatio hσ hn (mixedBinomTopForm σ α (realIDelDelBar E u) hkn r) x)) using 1
    ext t; simp [Finset.sum_apply]
  have heq_d := hd1.unique hd2
  have hk_ne : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk1).ne'
  rw [← heq_d, inv_mul_cancel_left₀ hk_ne]

omit [T2Space M] in
private lemma integral_wedgePowerRatio_sub_eq_of_perturbation (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (ω₀ : SmoothTwoForm 𝓘(ℝ, E) M)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (g : M → ℝ) (hg : Continuous g) :
    ∫ x, g x * (wedgePowerRatio hσ hn (ω₀ + realIDelDelBar E u) k x -
        wedgePowerRatio hσ hn ω₀ k x) ∂hσ.kahlerVolMeasure =
      (k : ℝ) * ∫ s in (0 : ℝ)..1,
        ∫ x, g x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          (ω₀ + s • realIDelDelBar E u) k x ∂hσ.kahlerVolMeasure := by
  have hftc (x : M) :
      wedgePowerRatio hσ hn (ω₀ + realIDelDelBar E u) k x - wedgePowerRatio hσ hn ω₀ k x =
        (k : ℝ) * ∫ s in (0 : ℝ)..1,
          mixedWedgeRatio hσ hn (realIDelDelBar E u) (ω₀ + s • realIDelDelBar E u) k x := by
    let F : ℝ → ℝ := fun s ↦ wedgePowerRatio hσ hn (ω₀ + s • realIDelDelBar E u) k x
    let F' : ℝ → ℝ := fun s ↦
      (k : ℝ) * mixedWedgeRatio hσ hn (realIDelDelBar E u) (ω₀ + s • realIDelDelBar E u) k x
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' s) s := fun s _ ↦ by
      have hd := hasDerivAt_wedgePowerRatio_add_smul hσ hn hk1 hkn
        (ω₀ + s • realIDelDelBar E u) (realIDelDelBar E u) x
      have hsub0 : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
        simpa using (hasDerivAt_id s).sub_const s
      have hd' : HasDerivAt
          (fun t : ℝ ↦ wedgePowerRatio hσ hn
            (ω₀ + s • realIDelDelBar E u + t • realIDelDelBar E u) k x)
          (F' s) (s - s) := by
        rwa [sub_self]
      have hcomp := hd'.comp (h := fun t : ℝ ↦ t - s) s hsub0
      have hcomp_fn : ((fun t : ℝ ↦ wedgePowerRatio hσ hn
            (ω₀ + s • realIDelDelBar E u + t • realIDelDelBar E u) k x) ∘
            (fun t : ℝ ↦ t - s)) = F := by
        funext t; dsimp only [F, Function.comp_apply]; rw [add_assoc, ← add_smul, add_sub_cancel]
      rwa [hcomp_fn, mul_one] at hcomp
    have hF'_cont : Continuous F' := by
      dsimp only [F']
      refine continuous_const.mul ?_
      simp_rw [mixedWedgeRatio_realIDelDelBar_add_smul_eq_sum hσ hn hk1 hkn ω₀ u _ x]
      refine continuous_const.mul (continuous_finset_sum_of_mem _ _ fun r _ ↦ ?_)
      exact (continuous_const.mul (continuous_const.mul (continuous_pow (r - 1)))).mul
        continuous_const
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hF'_cont.intervalIntegrable 0 1)
    dsimp only [F, F'] at hint
    rw [one_smul, zero_smul, add_zero] at hint
    rw [← hint, intervalIntegral.integral_const_mul]
  let _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  have hjoint_cont : Continuous (fun p : M × ℝ ↦
      g p.1 * mixedWedgeRatio hσ hn (realIDelDelBar E u)
        (ω₀ + p.2 • realIDelDelBar E u) k p.1) := by
    let c_r (r : ℕ) : M → ℝ :=
      kahlerFormRatio hσ hn (mixedBinomTopForm σ ω₀ (realIDelDelBar E u) hkn r)
    have hcoeff_cont : ∀ r : ℕ, Continuous (c_r r) := fun _ ↦
      (contMDiff_kahlerFormRatio hσ hn _).continuous
    have hfun : (fun p : M × ℝ ↦ g p.1 * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          (ω₀ + p.2 • realIDelDelBar E u) k p.1) =
        fun p : M × ℝ ↦ g p.1 * ((k : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
          (Nat.choose k r : ℝ) * ((r : ℝ) * p.2 ^ (r - 1)) * c_r r p.1) :=
      funext fun p ↦ by
        rw [mixedWedgeRatio_realIDelDelBar_add_smul_eq_sum hσ hn hk1 hkn ω₀ u p.2 p.1]
    rw [hfun]
    exact (hg.comp continuous_fst).mul (continuous_const.mul
      (continuous_finset_sum_of_mem _ _ fun r _ ↦
        (continuous_const.mul (continuous_const.mul
          (continuous_pow (r - 1) |>.comp continuous_snd))).mul
          ((hcoeff_cont r).comp continuous_fst)))
  have hint_prod : Integrable
      (Function.uncurry fun x s ↦ g x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
        (ω₀ + s • realIDelDelBar E u) k x)
      (hσ.kahlerVolMeasure.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    have hcomp : IsCompact ((Set.univ : Set M) ×ˢ Set.Icc (0 : ℝ) 1) :=
      isCompact_univ.prod isCompact_Icc
    obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hjoint_cont.continuousOn
    let _ : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
      rw [isFiniteMeasure_iff, Measure.restrict_apply_univ, Real.volume_Ioc]
      exact ENNReal.ofReal_lt_top
    refine Integrable.mono' (integrable_const C) hjoint_cont.aestronglyMeasurable ?_
    have hmeas_set : MeasurableSet {p : M × ℝ |
        ‖Function.uncurry (fun x s ↦ g x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          (ω₀ + s • realIDelDelBar E u) k x) p‖ ≤ C} :=
      isClosed_le (continuous_norm.comp hjoint_cont) continuous_const |>.measurableSet
    rw [Measure.ae_prod_iff_ae_ae hmeas_set]
    refine ae_of_all _ fun x ↦ ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine ae_of_all _ fun s hs ↦ ?_
    exact hC (x, s) ⟨Set.mem_univ x, Set.Ioc_subset_Icc_self hs⟩
  have hrewrite :
      (∫ x, g x * (wedgePowerRatio hσ hn (ω₀ + realIDelDelBar E u) k x -
          wedgePowerRatio hσ hn ω₀ k x) ∂hσ.kahlerVolMeasure) =
        (k : ℝ) * ∫ x, (∫ s in (0 : ℝ)..1,
          g x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
            (ω₀ + s • realIDelDelBar E u) k x) ∂hσ.kahlerVolMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hftc x, intervalIntegral.integral_const_mul]
    ring
  rw [hrewrite]
  congr 1
  simp_rw [intervalIntegral.integral_of_le (μ := volume) zero_le_one]
  exact integral_integral_swap hint_prod

/-- **Cohomological mass invariance** (`thm:cga-k-hessian-cohom-and-comparison(i)`): for every
closed `J_M`-invariant smooth `2`-form `ω₀`, every `k : ℕ`, and every smooth real potential `φ`,
`∫ x, wedgePowerRatio hσ hn (ω₀.perturbedForm φ) k x ∂hσ.kahlerVolMeasure =
∫ x, wedgePowerRatio hσ hn ω₀ k x ∂hσ.kahlerVolMeasure`. -/
theorem integral_wedgePowerRatio_closed_perturbedForm_eq (hσ : σ.IsKahlerForm E) {n : ℕ}
    (hn : Module.finrank ℂ E = n) (k : ℕ)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₀_closed : ω₀.IsClosed)
    (φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) :
    ∫ x, wedgePowerRatio hσ hn (ω₀.perturbedForm φ) k x ∂hσ.kahlerVolMeasure =
      ∫ x, wedgePowerRatio hσ hn ω₀ k x ∂hσ.kahlerVolMeasure := by
  let _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk1
  · simp [wedgePowerRatio_zero]
  · by_cases hkn : k ≤ n
    · have hsub := integral_wedgePowerRatio_sub_eq_of_perturbation hσ hn hk1 hkn ω₀ φ
        (fun _ ↦ 1) continuous_const
      simp only [one_mul] at hsub
      have hzero : ∫ s in (0 : ℝ)..1,
          ∫ x, mixedWedgeRatio hσ hn (realIDelDelBar E φ)
            (ω₀ + s • realIDelDelBar E φ) k x ∂hσ.kahlerVolMeasure = 0 := by
        refine intervalIntegral.integral_zero_ae (ae_of_all _ fun s _ ↦ ?_)
        exact integral_mixedWedgeRatio_realIDelDelBar_eq_zero hσ hn hk1 hkn
          (hω₀_closed.add ((isClosed_realIDelDelBar φ).smul s)) φ
      rw [hzero, mul_zero] at hsub
      have hint1 : Integrable (wedgePowerRatio hσ hn (ω₀ + realIDelDelBar E φ) k)
          hσ.kahlerVolMeasure :=
        (contMDiff_wedgePowerRatio hσ hn _ k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (wedgePowerRatio hσ hn ω₀ k) hσ.kahlerVolMeasure :=
        (contMDiff_wedgePowerRatio hσ hn _ k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_sub hint1 hint2] at hsub
      rw [SmoothTwoForm.perturbedForm_def]; linarith
    · have h0 : ∀ α : SmoothTwoForm 𝓘(ℝ, E) M,
          wedgePowerRatio hσ hn α k = fun _ ↦ 0 := fun α ↦ funext fun x ↦ by
        simp [wedgePowerRatio_def, hkn]
      simp [h0]

/-- **Smooth sublevel comparison principle for complex $k$-Hessian equations**
(`thm:cga-k-hessian-cohom-and-comparison(ii)`): for `1 ≤ k ≤ n`, any closed `J_M`-invariant
smooth `2`-form `ω₀`, and any `v, w : C^∞(M, ℝ)` such that `ω₀ + i∂∂̄ v` and `ω₀ + i∂∂̄ w` are
both `k`-positive with respect to `σ`,
`∫ x in {y | v y ≤ w y}, F_k(ω₀ + i∂∂̄ w)(x) ∂μ_σ ≤
  ∫ x in {y | v y ≤ w y}, F_k(ω₀ + i∂∂̄ v)(x) ∂μ_σ`.
-/
theorem integral_wedgePowerRatio_le_of_le (hσ : σ.IsKahlerForm E) {n k : ℕ}
    (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₀_closed : ω₀.IsClosed)
    {v w : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hv : IsKPositive hσ hn k (ω₀.perturbedForm v))
    (hw : IsKPositive hσ hn k (ω₀.perturbedForm w)) :
    ∫ x in {y : M | v y ≤ w y},
        wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x ∂hσ.kahlerVolMeasure ≤
      ∫ x in {y : M | v y ≤ w y},
        wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x ∂hσ.kahlerVolMeasure := by
  let _ := kahlerRiemannianBundle hσ
  let _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := w - v
  have hωw_eq : ω₀.perturbedForm w = (ω₀.perturbedForm v) + realIDelDelBar E u := by
    dsimp only [u]; simp only [SmoothTwoForm.perturbedForm_def, map_sub]; module
  have hdelta (δ : ℝ) (hδ : 0 < δ) :
      ∫ x in {y : M | v y ≤ w y},
        wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x ∂hσ.kahlerVolMeasure ≤
      ∫ x in {y : M | v y ≤ w y + δ},
        wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x ∂hσ.kahlerVolMeasure := by
    have hδ4 : 0 < δ / 4 := by linarith
    let fδ : ℝ → ℝ := fun t ↦ regMax (δ / 4) (t + δ / 2)
    have hfδ_cd : ContDiff ℝ ∞ fδ :=
      (contDiff_regMax (δ / 4)).comp (contDiff_id.add contDiff_const)
    have hfδ_d1 : ∀ t : ℝ, deriv fδ t = deriv (regMax (δ / 4)) (t + δ / 2) := fun t ↦ by
      have h1 := ((contDiff_regMax (δ / 4)).differentiable (by simp) (t + δ / 2)).hasDerivAt
      have h2 : HasDerivAt fδ (deriv (regMax (δ / 4)) (t + δ / 2)) t := by
        convert h1.comp t ((hasDerivAt_id' t).add_const (δ / 2)) using 1
        · rfl
        · ring
      exact h2.deriv
    have hfδ_conv : ∀ t : ℝ, 0 ≤ deriv (deriv fδ) t := fun t ↦ by
      rw [show deriv fδ = fun r ↦ deriv (regMax (δ / 4)) (r + δ / 2) from funext hfδ_d1]
      have hcd1 : ContDiff ℝ ∞ (deriv (regMax (δ / 4))) :=
        (contDiff_infty_iff_deriv.mp (contDiff_regMax (δ / 4))).2
      have h1 := (hcd1.differentiable (by simp) (t + δ / 2)).hasDerivAt
      have h2 : HasDerivAt (fun r ↦ deriv (regMax (δ / 4)) (r + δ / 2))
          (deriv (deriv (regMax (δ / 4))) (t + δ / 2)) t := by
        convert h1.comp t ((hasDerivAt_id' t).add_const (δ / 2)) using 1
        · rfl
        · ring
      rw [h2.deriv]; exact deriv_deriv_regMax_nonneg hδ4 (t + δ / 2)
    let fg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fδ ∘ u, hfδ_cd.contMDiff.comp u.contMDiff⟩
    let θδ : M → ℝ := fun x ↦ deriv (regMax (δ / 4)) (u x + δ / 2)
    have hθδ_cont : Continuous θδ :=
      (contDiff_infty_iff_deriv.mp (contDiff_regMax (δ / 4))).2.continuous.comp
        (u.contMDiff.continuous.add continuous_const)
    have hθδ_mem (x : M) : θδ x ∈ Set.Icc (0 : ℝ) 1 :=
      deriv_regMax_mem_Icc (δ / 4) (u x + δ / 2)
    have hθδ_one {x : M} (hx : v x ≤ w x) : θδ x = 1 := by
      have hgt : δ / 4 < u x + δ / 2 := by
        change δ / 4 < (w x - v x) + δ / 2; linarith
      have hev : regMax (δ / 4) =ᶠ[𝓝 (u x + δ / 2)] id := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        exact regMax_eq_id_of_ge hδ4 (le_of_lt hy)
      dsimp only [θδ]
      rw [hev.deriv_eq, deriv_id]
    have hθδ_zero {x : M} (hx : ¬ v x ≤ w x + δ) : θδ x = 0 := by
      have hlt : u x + δ / 2 < -(δ / 4) := by
        change (w x - v x) + δ / 2 < -(δ / 4); linarith
      have hev : regMax (δ / 4) =ᶠ[𝓝 (u x + δ / 2)] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        exact regMax_eq_zero_of_le_neg hδ4 (le_of_lt hy)
      dsimp only [θδ]
      rw [hev.deriv_eq, deriv_const']
    have hpt_s (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (x : M) :
        θδ x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          ((ω₀.perturbedForm v) + s • realIDelDelBar E u) k x ≤
        mixedWedgeRatio hσ hn (realIDelDelBar E fg)
          ((ω₀.perturbedForm v) + s • realIDelDelBar E u) k x := by
      have hαs_eq : (ω₀.perturbedForm v) + s • realIDelDelBar E u =
          (1 - s) • (ω₀.perturbedForm v) + s • (ω₀.perturbedForm w) := by
        rw [hωw_eq]; module
      have hαs_kpos : IsKPositive hσ hn k ((ω₀.perturbedForm v) + s • realIDelDelBar E u) := by
        rw [hαs_eq]; exact isKPositive_convexCombo hσ hn hk1 hkn hv hw hs
      obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hαs_kpos.1 x
      rw [mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn (realIDelDelBar E u) _ x b.toBasis hσd hαd,
        mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn (realIDelDelBar E fg) _ x b.toBasis hσd hαd,
        ← mul_assoc, mul_comm (θδ x), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hw_pos := (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hαs_kpos x b.toBasis hσd hαd i).le
      have hconv := realIDelDelBar_comp_ge_of_convex hfδ_cd hfδ_conv u x (b.toBasis (i, 0))
      rw [hfδ_d1] at hconv
      rw [show b.toBasis (i, 1) = J x (b.toBasis (i, 0)) from hbJ i]
      calc θδ x * (esymmDel (k - 1) lam i *
              (realIDelDelBar E u).eval₂ x (b.toBasis (i, 0)) (J x (b.toBasis (i, 0))))
          = esymmDel (k - 1) lam i *
              (θδ x * (realIDelDelBar E u).eval₂ x (b.toBasis (i, 0))
                (J x (b.toBasis (i, 0)))) := by ring
        _ ≤ esymmDel (k - 1) lam i *
              (realIDelDelBar E fg).eval₂ x (b.toBasis (i, 0)) (J x (b.toBasis (i, 0))) :=
            mul_le_mul_of_nonneg_left hconv hw_pos
    have hsub := integral_wedgePowerRatio_sub_eq_of_perturbation hσ hn hk1 hkn
      (ω₀.perturbedForm v) u θδ hθδ_cont
    rw [← hωw_eq] at hsub
    have hnonpos : ∫ x, θδ x * (wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x -
        wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x) ∂hσ.kahlerVolMeasure ≤ 0 := by
      rw [hsub]
      refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg k) ?_
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_nonneg zero_le_one fun s hs ↦ neg_nonneg.mpr ?_
      have hint_lhs : Integrable (fun x : M ↦ θδ x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
            ((ω₀.perturbedForm v) + s • realIDelDelBar E u) k x) hσ.kahlerVolMeasure :=
        (hθδ_cont.mul
          (contMDiff_mixedWedgeRatio hσ hn _ _ k).continuous).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_rhs : Integrable (fun x : M ↦ mixedWedgeRatio hσ hn (realIDelDelBar E fg)
            ((ω₀.perturbedForm v) + s • realIDelDelBar E u) k x) hσ.kahlerVolMeasure :=
        (contMDiff_mixedWedgeRatio hσ hn _ _ k).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hv_closed : (ω₀.perturbedForm v).IsClosed := by
        rw [SmoothTwoForm.perturbedForm_def]
        exact hω₀_closed.add (isClosed_realIDelDelBar v)
      have hstokes := integral_mixedWedgeRatio_realIDelDelBar_eq_zero hσ hn hk1 hkn
        (hv_closed.add ((isClosed_realIDelDelBar u).smul s)) fg
      exact (integral_mono hint_lhs hint_rhs (hpt_s s hs)).trans_eq hstokes
    have hFw_cont : Continuous (wedgePowerRatio hσ hn (ω₀.perturbedForm w) k) :=
      (contMDiff_wedgePowerRatio hσ hn _ k).continuous
    have hFv_cont : Continuous (wedgePowerRatio hσ hn (ω₀.perturbedForm v) k) :=
      (contMDiff_wedgePowerRatio hσ hn _ k).continuous
    have hFw_nn : ∀ x : M, 0 ≤ wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x := fun x ↦
      (hw.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
    have hFv_nn : ∀ x : M, 0 ≤ wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x := fun x ↦
      (hv.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
    have hint_w : Integrable (fun x : M ↦ θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x)
        hσ.kahlerVolMeasure :=
      (hθδ_cont.mul hFw_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint_v : Integrable (fun x : M ↦ θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x)
        hσ.kahlerVolMeasure :=
      (hθδ_cont.mul hFv_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsplit : ∫ x, θδ x * (wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x -
          wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x) ∂hσ.kahlerVolMeasure =
        (∫ x, θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x ∂hσ.kahlerVolMeasure) -
          ∫ x, θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x ∂hσ.kahlerVolMeasure := by
      rw [← integral_sub hint_w hint_v]
      exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [hsplit] at hnonpos
    let S₀ : Set M := {y : M | v y ≤ w y}
    let Sδ : Set M := {y : M | v y ≤ w y + δ}
    have hS₀_meas : MeasurableSet S₀ :=
      (isClosed_le v.contMDiff.continuous w.contMDiff.continuous).measurableSet
    have hSδ_meas : MeasurableSet Sδ :=
      (isClosed_le v.contMDiff.continuous
        (w.contMDiff.continuous.add continuous_const)).measurableSet
    have hlow : ∫ x in S₀, wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x ∂hσ.kahlerVolMeasure ≤
        ∫ x, θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm w) k x ∂hσ.kahlerVolMeasure := by
      rw [← integral_indicator hS₀_meas]
      refine integral_mono ((hFw_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hS₀_meas) hint_w fun x ↦ ?_
      by_cases hx : x ∈ S₀
      · rw [indicator_of_mem hx, hθδ_one hx, one_mul]
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (hθδ_mem x).1 (hFw_nn x)
    have hhigh : ∫ x, θδ x * wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x ∂hσ.kahlerVolMeasure ≤
        ∫ x in Sδ, wedgePowerRatio hσ hn (ω₀.perturbedForm v) k x ∂hσ.kahlerVolMeasure := by
      rw [← integral_indicator hSδ_meas]
      refine integral_mono hint_v ((hFv_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hSδ_meas) fun x ↦ ?_
      by_cases hx : x ∈ Sδ
      · rw [indicator_of_mem hx]
        exact mul_le_of_le_one_left (hFv_nn x) (hθδ_mem x).2
      · rw [indicator_of_notMem hx, hθδ_zero hx, zero_mul]
    exact hlow.trans ((sub_nonpos.mp hnonpos).trans hhigh)
  let S₀ : Set M := {y : M | v y ≤ w y}
  let S (m : ℕ) : Set M := {y : M | v y ≤ w y + 1 / ((m : ℝ) + 1)}
  have hS₀_meas : MeasurableSet S₀ :=
    (isClosed_le v.contMDiff.continuous w.contMDiff.continuous).measurableSet
  have hS_meas (m : ℕ) : MeasurableSet (S m) :=
    (isClosed_le v.contMDiff.continuous (w.contMDiff.continuous.add continuous_const)).measurableSet
  let Fv : M → ℝ := wedgePowerRatio hσ hn (ω₀.perturbedForm v) k
  have hFv_int : Integrable Fv hσ.kahlerVolMeasure :=
    (contMDiff_wedgePowerRatio hσ hn _ k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFv_nn : ∀ x : M, 0 ≤ Fv x := fun x ↦
    (hv.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  have hlim : Tendsto
      (fun m : ℕ ↦ ∫ x in S m, Fv x ∂hσ.kahlerVolMeasure)
      atTop (𝓝 (∫ x in S₀, Fv x ∂hσ.kahlerVolMeasure)) := by
    simp_rw [← integral_indicator (hS_meas _), ← integral_indicator hS₀_meas]
    refine tendsto_integral_filter_of_dominated_convergence Fv
      (Filter.Eventually.of_forall fun m ↦ hFv_int.aestronglyMeasurable.indicator (hS_meas m))
      (Filter.Eventually.of_forall fun m ↦ ae_of_all _ fun x ↦ ?_)
      hFv_int (ae_of_all _ fun x ↦ ?_)
    · by_cases hx : x ∈ S m
      · rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg (hFv_nn x)]
      · rw [indicator_of_notMem hx, norm_zero]; exact hFv_nn x
    · by_cases hx : x ∈ S₀
      · have hall : ∀ m : ℕ, (S m).indicator Fv x = Fv x := fun m ↦ by
          refine Set.indicator_of_mem (s := S m) ?_ Fv
          change v x ≤ w x + 1 / ((m : ℝ) + 1)
          have : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1) := by positivity
          linarith [show v x ≤ w x from hx]
        rw [indicator_of_mem hx]
        simp_rw [hall]; exact tendsto_const_nhds
      · rw [indicator_of_notMem hx]
        have hlt : w x < v x := lt_of_not_ge hx
        have ht : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hev : ∀ᶠ m : ℕ in atTop, (S m).indicator Fv x = 0 := by
          filter_upwards [ht.eventually (gt_mem_nhds (sub_pos.mpr hlt))] with m hm
          refine Set.indicator_of_notMem (s := S m) (fun hxS ↦ ?_) Fv
          change v x ≤ w x + 1 / ((m : ℝ) + 1) at hxS
          linarith
        exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
  exact ge_of_tendsto' hlim fun m ↦ hdelta (1 / ((m : ℝ) + 1)) (by positivity)

end CohomologyAndComparison

section Uniqueness

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Uniqueness modulo global additive constants** (`thm:cga-k-hessian-cohom-and-comparison(iii)`):
on a compact connected Hausdorff Kähler manifold `(M, σ)` of complex dimension `n`, if `1 ≤ k ≤ n`,
`ω₀` is closed and `J_M`-invariant, and `φ₁, φ₂ ∈ C^∞(M, ℝ)` have `k`-positive
`ω₀ + i∂∂̄ φ_i` with `F_k(ω₀ + i∂∂̄ φ₁) = F_k(ω₀ + i∂∂̄ φ₂)`, then `φ₁ - φ₂` is constant on `M`.
-/
theorem eq_const_of_wedgePowerRatio_perturbedForm_eq
    [CompactSpace M] [T2Space M] [ConnectedSpace M]
    (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₀_closed : ω₀.IsClosed)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : IsKPositive hσ hn k (ω₀.perturbedForm φ₁))
    (hφ₂ : IsKPositive hσ hn k (ω₀.perturbedForm φ₂))
    (heq : ∀ x : M,
      wedgePowerRatio hσ hn (ω₀.perturbedForm φ₁) k x =
        wedgePowerRatio hσ hn (ω₀.perturbedForm φ₂) k x) :
    (constDiffSetoid E M).r φ₁ φ₂ := by
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  let _ := kahlerRiemannianBundle hσ
  let _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
  let u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ - φ₂
  have hω₁_eq : ω₀.perturbedForm φ₁ = (ω₀.perturbedForm φ₂) + realIDelDelBar E u := by
    dsimp only [u]; simp only [SmoothTwoForm.perturbedForm_def, map_sub]; module
  have hφ₂_closed : (ω₀.perturbedForm φ₂).IsClosed := by
    rw [SmoothTwoForm.perturbedForm_def]
    exact hω₀_closed.add (isClosed_realIDelDelBar φ₂)
  have hsub := integral_wedgePowerRatio_sub_eq_of_perturbation hσ hn hk1 hkn
    (ω₀.perturbedForm φ₂) u (fun x ↦ -u x) u.contMDiff.continuous.neg
  rw [← hω₁_eq] at hsub
  have hlhs0 : ∫ x, (-u x) * (wedgePowerRatio hσ hn (ω₀.perturbedForm φ₁) k x -
      wedgePowerRatio hσ hn (ω₀.perturbedForm φ₂) k x) ∂hσ.kahlerVolMeasure = 0 := by
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    simp only [Pi.zero_apply, heq x, sub_self, mul_zero]
  rw [hlhs0] at hsub
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hint_zero : ∫ s in (0 : ℝ)..1,
      ∫ x, (-u x) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
        ((ω₀.perturbedForm φ₂) + s • realIDelDelBar E u) k x ∂hσ.kahlerVolMeasure = 0 :=
    (mul_eq_zero.mp hsub.symm).resolve_left hk_pos.ne'
  let E_s : ℝ → ℝ := fun s ↦
    ∫ x, (-u x) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
      ((ω₀.perturbedForm φ₂) + s • realIDelDelBar E u) k x ∂hσ.kahlerVolMeasure
  have hEs_nn : ∀ s ∈ Set.Icc (0 : ℝ) 1, 0 ≤ E_s s := fun s hs ↦ by
    have hαs_eq : (ω₀.perturbedForm φ₂) + s • realIDelDelBar E u =
        (1 - s) • (ω₀.perturbedForm φ₂) + s • (ω₀.perturbedForm φ₁) := by
      rw [hω₁_eq]; module
    have hαs_kpos : IsKPositive hσ hn k ((ω₀.perturbedForm φ₂) + s • realIDelDelBar E u) := by
      rw [hαs_eq]; exact isKPositive_convexCombo hσ hn hk1 hkn hφ₂ hφ₁ hs
    have hαs_closed : ((ω₀.perturbedForm φ₂) + s • realIDelDelBar E u).IsClosed :=
      hφ₂_closed.add ((isClosed_realIDelDelBar u).smul s)
    have hneg_eq : E_s s =
        -(∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u)
          ((ω₀.perturbedForm φ₂) + s • realIDelDelBar E u) k x ∂hσ.kahlerVolMeasure) := by
      dsimp only [E_s]; rw [← integral_neg]; congr 1; ext x; ring
    rw [hneg_eq]
    exact neg_integral_mul_mixedWedgeRatio_nonneg hσ hn hk1 hkn hαs_closed hαs_kpos u
  have hEs_cont : Continuous E_s := by
    let α₂ := ω₀.perturbedForm φ₂
    let c_r (r : ℕ) : M → ℝ :=
      kahlerFormRatio hσ hn (mixedBinomTopForm σ α₂ (realIDelDelBar E u) hkn r)
    have hc_cont : ∀ r : ℕ, Continuous (c_r r) := fun r ↦
      (contMDiff_kahlerFormRatio hσ hn _).continuous
    have hmw_poly (s : ℝ) (x : M) :
        mixedWedgeRatio hσ hn (realIDelDelBar E u) (α₂ + s • realIDelDelBar E u) k x =
          (k : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
            (Nat.choose k r : ℝ) * ((r : ℝ) * s ^ (r - 1)) * c_r r x := by
      have hd1 : HasDerivAt
          (fun t : ℝ ↦ wedgePowerRatio hσ hn (α₂ + t • realIDelDelBar E u) k x)
          ((k : ℝ) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
            (α₂ + s • realIDelDelBar E u) k x) s := by
        have h1 := hasDerivAt_wedgePowerRatio_add_smul hσ hn hk1 hkn
          (α₂ + s • realIDelDelBar E u) (realIDelDelBar E u) x
        have hsub0 : HasDerivAt (fun t : ℝ ↦ t - s) 1 s := by
          simpa using (hasDerivAt_id s).sub_const s
        have h1' : HasDerivAt
            (fun t : ℝ ↦ wedgePowerRatio hσ hn
              (α₂ + s • realIDelDelBar E u + t • realIDelDelBar E u) k x)
            ((k : ℝ) * mixedWedgeRatio hσ hn (realIDelDelBar E u)
              (α₂ + s • realIDelDelBar E u) k x) (s - s) := by
          rwa [sub_self]
        have hcomp := h1'.comp (h := fun t : ℝ ↦ t - s) s hsub0
        have hcomp_fn : ((fun t : ℝ ↦ wedgePowerRatio hσ hn
              (α₂ + s • realIDelDelBar E u + t • realIDelDelBar E u) k x) ∘
              (fun t : ℝ ↦ t - s)) =
            fun t : ℝ ↦ wedgePowerRatio hσ hn (α₂ + t • realIDelDelBar E u) k x := by
          funext t; dsimp only [Function.comp_apply]; rw [add_assoc, ← add_smul, add_sub_cancel]
        rwa [hcomp_fn, mul_one] at hcomp
      have hd2 : HasDerivAt
          (fun t : ℝ ↦ wedgePowerRatio hσ hn (α₂ + t • realIDelDelBar E u) k x)
          (∑ r ∈ Finset.range (k + 1),
            (Nat.choose k r : ℝ) * ((r : ℝ) * s ^ (r - 1)) * c_r r x) s := by
        have hpoly : (fun t : ℝ ↦ wedgePowerRatio hσ hn (α₂ + t • realIDelDelBar E u) k x) =
            fun t : ℝ ↦ ∑ r ∈ Finset.range (k + 1),
              (Nat.choose k r : ℝ) * t ^ r * c_r r x :=
          funext fun t ↦ wedgePowerRatio_add_smul_eq_sum hσ hn hkn α₂ (realIDelDelBar E u) t x
        rw [hpoly]
        convert HasDerivAt.sum fun r _ ↦
          (((hasDerivAt_pow r s).const_mul (Nat.choose k r : ℝ)).mul_const (c_r r x)) using 1
        ext t; simp [Finset.sum_apply]
      have heq_d := hd1.unique hd2
      rw [← heq_d, inv_mul_cancel_left₀ hk_pos.ne']
    have hsum_cont : ∀ S : Finset ℕ, Continuous (fun p : ℝ × M ↦
        ∑ r ∈ S, (Nat.choose k r : ℝ) * ((r : ℝ) * p.1 ^ (r - 1)) * c_r r p.2) := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact continuous_const
      | @insert a S ha ih =>
        simp_rw [Finset.sum_insert ha]
        exact ((continuous_const.mul (continuous_const.mul
          ((continuous_pow (a - 1)).comp continuous_fst))).mul
          ((hc_cont a).comp continuous_snd)).add ih
    have hjoint : Continuous (fun p : ℝ × M ↦ (-u p.2) *
        mixedWedgeRatio hσ hn (realIDelDelBar E u) (α₂ + p.1 • realIDelDelBar E u) k p.2) := by
      have hfun : (fun p : ℝ × M ↦ (-u p.2) *
            mixedWedgeRatio hσ hn (realIDelDelBar E u) (α₂ + p.1 • realIDelDelBar E u) k p.2) =
          fun p : ℝ × M ↦ (-u p.2) * ((k : ℝ)⁻¹ * ∑ r ∈ Finset.range (k + 1),
            (Nat.choose k r : ℝ) * ((r : ℝ) * p.1 ^ (r - 1)) * c_r r p.2) :=
        funext fun p ↦ by rw [hmw_poly p.1 p.2]
      rw [hfun]
      exact (u.contMDiff.continuous.neg.comp continuous_snd).mul
        (continuous_const.mul (hsum_cont (Finset.range (k + 1))))
    rw [continuous_iff_continuousAt]
    intro s₀
    obtain ⟨M_bnd, hM_bnd⟩ :=
      (isCompact_closedBall s₀ 1 |>.prod isCompact_univ).exists_bound_of_continuousOn
        hjoint.continuousOn
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M_bnd)
      (Filter.Eventually.of_forall fun s ↦
        (hjoint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ?_ (integrable_const M_bnd)
      (ae_of_all _ fun x ↦ (hjoint.comp (continuous_id.prodMk continuous_const)).tendsto s₀)
    filter_upwards [Metric.ball_mem_nhds s₀ zero_lt_one] with s hs
    refine ae_of_all _ fun x ↦ ?_
    exact hM_bnd (s, x) ⟨Metric.ball_subset_closedBall hs, Set.mem_univ x⟩
  have hEs0 : E_s 0 = 0 := by
    by_contra hne
    have hpos : 0 < E_s 0 :=
      lt_of_le_of_ne (hEs_nn 0 (Set.left_mem_Icc.mpr zero_le_one)) (Ne.symm hne)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hEs_cont.continuousAt (x := 0)) (E_s 0 / 2)
      (half_pos hpos)
    let b : ℝ := min 1 (δ / 2)
    have hb_pos : 0 < b := lt_min zero_lt_one (half_pos hδ)
    have hb_le1 : b ≤ 1 := min_le_left _ _
    rw [intervalIntegral.integral_of_le zero_le_one] at hint_zero
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ hEs_nn s (Set.Ioc_subset_Icc_self hs))
      hEs_cont.integrableOn_Ioc).mp hint_zero
    have hsub_meas : (volume.restrict (Set.Ioc 0 1)) (Set.Ioc (0 : ℝ) b) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_right hb_le1), Real.volume_Ioc]
      exact (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hsub_ne : Set.Ioc (0 : ℝ) b ⊆ {s : ℝ | E_s s ≠ 0} := by
      intro s hsIoc
      have hs_dist : dist s 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_pos hsIoc.1]
        exact hsIoc.2.trans_lt (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ))
      have hs_val := hball hs_dist
      rw [Real.dist_eq, abs_lt] at hs_val
      intro hzero
      linarith
    exact hsub_meas (measure_mono_null hsub_ne (ae_iff.mp hae))
  dsimp only [E_s] at hEs0
  rw [zero_smul, add_zero] at hEs0
  have hneg_eq :
      -(∫ x, u x * mixedWedgeRatio hσ hn (realIDelDelBar E u) (ω₀.perturbedForm φ₂) k x
        ∂hσ.kahlerVolMeasure) = 0 := by
    rw [← integral_neg]
    convert hEs0 using 2
    ext x; ring
  have hquad0 :
      ∫ x, mixedWedgeRatio hσ hn
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u))
        (ω₀.perturbedForm φ₂) k x ∂hσ.kahlerVolMeasure = 0 := by
    rw [← neg_integral_mul_mixedWedgeRatio_eq hσ hn hk1 hkn hφ₂_closed u, hneg_eq]
  let β := SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction u)) (realHalfDC E u)
  have hβ_cont : Continuous (mixedWedgeRatio hσ hn β (ω₀.perturbedForm φ₂) k) :=
    (contMDiff_mixedWedgeRatio hσ hn β (ω₀.perturbedForm φ₂) k).continuous
  have hae := (integral_eq_zero_iff_of_nonneg
    (mixedWedgeRatio_du_wedge_realHalfDC_nonneg hσ hn hk1 hkn hφ₂ u)
    (hβ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hquad0
  have hall : ∀ x : M, mixedWedgeRatio hσ hn β (ω₀.perturbedForm φ₂) k x = 0 :=
    congrFun ((hβ_cont.ae_eq_iff_eq _ continuous_zero).mp hae)
  have hu_const : ∃ c : ℝ, ∀ x : M, u x = c := by
    suffices hclosed : SmoothForm.ofFunction u ∈ closedForms 𝓘(ℝ, E) M 0 by
      have hlc := (mem_closedForms_zero_iff 𝓘(ℝ, E) (SmoothForm.ofFunction u)).mp hclosed
      have hlc' : IsLocallyConstant (fun x ↦ u x) := by
        simpa only [SmoothForm.coe_ofFunction, RoughForm.ofFunction_apply] using hlc
      obtain ⟨c, hc⟩ := hlc'.exists_eq_const
      exact ⟨c, fun x ↦ congrFun hc x⟩
    rw [mem_closedForms]
    ext x v
    obtain ⟨b, lam, hbJ, hσd, hαd, _⟩ := exists_unitaryBasis_isDiag hσ hn hφ₂.1 x
    have hgx := hall x
    rw [mixedWedgeRatio_eq_sum_esymmDel hσ hn hk1 hkn β (ω₀.perturbedForm φ₂) x b.toBasis hσd hαd]
      at hgx
    have hcpos : (0 : ℝ) < 1 / ((k : ℝ) * (Nat.choose n k : ℝ)) := by
      have : 0 < Nat.choose n k := Nat.choose_pos hkn
      positivity
    have hsum0 : ∑ i : Fin n, esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
      (mul_eq_zero.mp hgx).resolve_left hcpos.ne'
    have hdu_eval (w : TangentSpace 𝓘(ℝ, E) x) :
        β.eval₂ x w (SmoothAlmostComplexStructure.ofComplexManifold E M x w) =
          (2⁻¹ : ℝ) * (mvfderiv 𝓘(ℝ, E) u x w ^ 2 +
            mvfderiv 𝓘(ℝ, E) u x
              (SmoothAlmostComplexStructure.ofComplexManifold E M x w) ^ 2) := by
      let J := SmoothAlmostComplexStructure.ofComplexManifold E M
      rw [SmoothBundleForm.eval₂_apply, SmoothForm.coe_wedge, RoughForm.wedge_apply_one_one,
        mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
        realHalfDC_apply, realHalfDC_apply, J.apply_apply, map_neg]
      simp only [ContinuousAlternatingMap.ofSubsingleton_apply_apply, Matrix.cons_val_zero]
      ring
    have hterm_nn (i : Fin n) :
        0 ≤ esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) := by
      refine mul_nonneg (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hφ₂ x b.toBasis hσd hαd i).le ?_
      rw [hbJ i, hdu_eval]; positivity
    have hterm0 (i : Fin n) : esymmDel (k - 1) lam i * β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ hterm_nn r).mp hsum0 i (Finset.mem_univ i)
    have hderiv_b (p : Fin n × Fin 2) : mvfderiv 𝓘(ℝ, E) u x (b p) = 0 := by
      rcases p with ⟨i, a⟩
      have hβ0 : β.eval₂ x (b (i, 0)) (b (i, 1)) = 0 :=
        (mul_eq_zero.mp (hterm0 i)).resolve_left
          (esymmDel_pos_of_isKPositive hσ hn hk1 hkn hφ₂ x b.toBasis hσd hαd i).ne'
      rw [hbJ i, hdu_eval] at hβ0
      have hsq0 : mvfderiv 𝓘(ℝ, E) u x (b (i, 0)) ^ 2 +
          mvfderiv 𝓘(ℝ, E) u x (SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))) ^ 2
          = 0 := (mul_eq_zero.mp hβ0).resolve_left (by norm_num)
      have h0a := sq_nonneg (mvfderiv 𝓘(ℝ, E) u x (b (i, 0)))
      have h0b := sq_nonneg
        (mvfderiv 𝓘(ℝ, E) u x (SmoothAlmostComplexStructure.ofComplexManifold E M x (b (i, 0))))
      fin_cases a
      · change mvfderiv 𝓘(ℝ, E) u x (b (i, 0)) = 0; exact sq_eq_zero_iff.mp (by linarith)
      · change mvfderiv 𝓘(ℝ, E) u x (b (i, 1)) = 0
        rw [hbJ i]; exact sq_eq_zero_iff.mp (by linarith)
    rw [SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
      ContinuousAlternatingMap.ofSubsingleton_apply_apply]
    change mvfderiv 𝓘(ℝ, E) u x (v 0) = 0
    have hv_eq : v 0 = ∑ p : Fin n × Fin 2, (b.toBasis.repr (v 0) p) • b p :=
      (b.toBasis.sum_repr (v 0)).symm
    rw [hv_eq, map_sum]
    exact Finset.sum_eq_zero fun p _ ↦ by rw [map_smul, hderiv_b p, smul_zero]
  obtain ⟨c, hc⟩ := hu_const
  exact ⟨c, fun x ↦ by simpa [u] using hc x⟩

/-- **Supremum-normalized uniqueness** (`thm:cga-k-hessian-cohom-and-comparison(iii)`): under the
hypotheses of `eq_const_of_wedgePowerRatio_perturbedForm_eq` with `Nonempty M`, if
`sSup (Set.range φ₁) = 0` and `sSup (Set.range φ₂) = 0`, then `φ₁ = φ₂`. -/
theorem eq_of_wedgePowerRatio_perturbedForm_eq_of_sSup_eq_zero
    [CompactSpace M] [T2Space M] [ConnectedSpace M] [Nonempty M]
    (hσ : σ.IsKahlerForm E) {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {ω₀ : SmoothTwoForm 𝓘(ℝ, E) M} (hω₀_closed : ω₀.IsClosed)
    {φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ₁ : IsKPositive hσ hn k (ω₀.perturbedForm φ₁))
    (hφ₂ : IsKPositive hσ hn k (ω₀.perturbedForm φ₂))
    (heq : ∀ x : M,
      wedgePowerRatio hσ hn (ω₀.perturbedForm φ₁) k x =
        wedgePowerRatio hσ hn (ω₀.perturbedForm φ₂) k x)
    (hsup₁ : sSup (Set.range φ₁) = 0) (hsup₂ : sSup (Set.range φ₂) = 0) :
    φ₁ = φ₂ := by
  obtain ⟨c, hc⟩ :=
    eq_const_of_wedgePowerRatio_perturbedForm_eq hσ hn hk1 hkn hω₀_closed hφ₁ hφ₂ heq
  have hrange : Set.range φ₁ = (fun y : ℝ ↦ y + c) '' Set.range φ₂ := by
    ext z; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨x, hx⟩ ↦ ⟨φ₂ x, ⟨x, rfl⟩, by linarith [hc x]⟩,
      fun ⟨y, ⟨x, hx⟩, hyc⟩ ↦ ⟨x, by linarith [hc x]⟩⟩
  have hbdd₂ : BddAbove (Set.range φ₂) := by
    rw [← Set.image_univ]
    exact (isCompact_univ.image φ₂.contMDiff.continuous).bddAbove
  have hbdd_shift : BddAbove ((fun z ↦ z + c) '' Set.range φ₂) :=
    ⟨sSup (Set.range φ₂) + c, by
      rintro _ ⟨y, hy, rfl⟩
      linarith [le_csSup hbdd₂ hy]⟩
  have hsup_eq : sSup (Set.range φ₁) = sSup (Set.range φ₂) + c := by
    rw [hrange]
    refine le_antisymm ?_ ?_
    · refine csSup_le ((Set.range_nonempty φ₂).image _) ?_
      rintro _ ⟨y, hy, rfl⟩
      linarith [le_csSup hbdd₂ hy]
    · have hle_y : ∀ y ∈ Set.range φ₂, y ≤ sSup ((fun z ↦ z + c) '' Set.range φ₂) - c := by
        intro y hy
        rw [le_sub_iff_add_le]
        exact le_csSup hbdd_shift ⟨y, hy, rfl⟩
      linarith [csSup_le (Set.range_nonempty φ₂) hle_y]
  have hc0 : c = 0 := by linarith
  ext x
  linarith [hc x]

end Uniqueness

end TauCeti

/-! ### Non-Vacuity Witness on $\mathbb{CP}^1$ -/

section KHessianSublevelWitness

open TauCeti

/-- **Projective sublevel comparison witness on `(OnePoint ℂ, OnePoint.fubiniStudyForm)`**
(`prop:cga-k-hessian-sublevel-witness`): every pair of smooth `1`-Hessian potentials
`v, w ∈ TauCeti.kHessianPotentials OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) 1`
satisfies the sublevel comparison inequality on `{y | v y ≤ w y}`. -/
theorem OnePoint.fubiniStudy_sublevel_comparison_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    ∀ v w : C^∞⟮𝓘(ℝ, ℂ), OnePoint ℂ; 𝓘(ℝ, ℝ), ℝ⟯,
      v ∈ TauCeti.kHessianPotentials OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) 1 →
      w ∈ TauCeti.kHessianPotentials OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ) 1 →
      ∫ x in {y : OnePoint ℂ | v y ≤ w y},
        TauCeti.wedgePowerRatio OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)
          (OnePoint.fubiniStudyForm.perturbedForm w) 1 x
        ∂OnePoint.isKahler_fubiniStudyForm.kahlerVolMeasure ≤
      ∫ x in {y : OnePoint ℂ | v y ≤ w y},
        TauCeti.wedgePowerRatio OnePoint.isKahler_fubiniStudyForm (Module.finrank_self ℂ)
          (OnePoint.fubiniStudyForm.perturbedForm v) 1 x
        ∂OnePoint.isKahler_fubiniStudyForm.kahlerVolMeasure := by
  intro _ v w hv hw
  have : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  exact TauCeti.integral_wedgePowerRatio_le_of_le OnePoint.isKahler_fubiniStudyForm
    (Module.finrank_self ℂ) le_rfl (by simp)
    OnePoint.isKahler_fubiniStudyForm.isClosed hv hw

end KHessianSublevelWitness
