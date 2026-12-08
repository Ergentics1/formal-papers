module

public import PaperLib.Analysis.PDE.ParabolicCapacity.Cutoffs
public import PaperLib.Analysis.PDE.ParabolicCapacity.Estimate

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Positive and Negative Global Weak-Solution Witnesses for Semilinear Heat Equations

Explicit global weak-solution and nonexistence witnesses for the inhomogeneous semilinear heat
equation
$$\partial_t u - \Delta_x u = |u|^p + w(x) \qquad \text{in } (0, \infty) \times E$$
on a finite-dimensional real inner product space `E`:

1. **Divergence-free Laplacian integral**: for every $\psi \in C_c^2(E)$,
   $\int_E \Delta \psi(x)\,dx = 0$.
2. **Positive steady witnesses**:
   * the trivial solution $(w, u) = (0, 0)$ for $p > 1$;
   * constant negative forcings $w \equiv -c$ ($c \ge 0$) with steady solutions
     $u \equiv \pm c^{1/p}$;
   * a compactly supported negative-mass forcing $w \in C_c(E)$ with $\int_E w < 0$ admitting a
     compactly supported smooth steady global weak solution;
   * in dimension $N \ge 3$ and supercritical exponent $p > N / (N - 2)$, the radial profile
     $v_0(x) = (1 + |x|^2)^{-(N - 2)/2}$ with $-\Delta v_0 \in L^1(E)$, $v_0^p \in L^1(E)$, and
     continuous integrable positive-mass forcings $w_\varepsilon = \varepsilon(-\Delta v_0) -
     |\varepsilon v_0|^p$ ($\int_E w_\varepsilon > 0$ for small $\varepsilon > 0$) admitting global
     weak solutions $u_\varepsilon(t, x) = \varepsilon v_0(x)$.
3. **Negative witnesses**:
   * for $w \equiv 0$, the constant $u \equiv 1$ is not a global weak solution for any $p > 1$;
   * for any $w \in L^1_{\mathrm{loc}}(E)$ with $w \ge 0$ a.e. and $w \not\equiv 0$ a.e. (in
     particular $w \equiv c > 0$), $u \equiv 0$ is not a global weak solution for any $p > 1$.

## Main declarations

* `TauCeti.PDE.integral_laplacian_eq_zero_of_hasCompactSupport`: vanishing of $\int_E \Delta\psi$
  for $\psi \in C_c^2(E)$.
* `TauCeti.PDE.isGlobalWeakSemilinearHeat_zero`,
  `TauCeti.PDE.isGlobalWeakSemilinearHeat_const_neg_pos`,
  `TauCeti.PDE.isGlobalWeakSemilinearHeat_const_neg_neg`: trivial and constant negative forcing
  global weak solutions.
* `TauCeti.PDE.bumpSpatialTest`, `TauCeti.PDE.negMassSteadyForcing`,
  `TauCeti.PDE.integral_negMassSteadyForcing_neg`,
  `TauCeti.PDE.isGlobalWeakSemilinearHeat_negMassSteadyForcing`: compactly supported negative-mass
  steady forcing and global weak solution.
* `TauCeti.PDE.supercriticalSteadyProfile`, `TauCeti.PDE.supercriticalSteadyForcing`,
  `TauCeti.PDE.laplacian_supercriticalSteadyProfile`,
  `TauCeti.PDE.integrable_one_add_norm_sq_rpow_neg`,
  `TauCeti.PDE.integral_supercriticalSteadyForcing_pos`,
  `TauCeti.PDE.isGlobalWeakSemilinearHeat_supercriticalSteadyForcing`,
  `TauCeti.PDE.exists_supercritical_positiveMass_globalWeakSemilinearHeat`: supercritical steady
  positive-mass global weak solutions when $N \ge 3$ and $p > N / (N - 2)$.
* `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_const_one_zero`,
  `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_of_ae_nonneg_of_not_ae_zero`,
  `TauCeti.PDE.not_isGlobalWeakSemilinearHeat_zero_const_pos`: negative global weak-solution
  witnesses.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Laplacian

namespace TauCeti.PDE

open PaperLib.Analysis.PDE.ParabolicCapacity

/-! ### 1. Laplacian Integral and Constant Witnesses -/

section LaplacianAndConstWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The integral of the Laplacian of any compactly supported `C^2` function on `E` vanishes. -/
theorem integral_laplacian_eq_zero_of_hasCompactSupport {ψ : E → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_cs : HasCompactSupport ψ) : ∫ x : E, Δ ψ x = 0 := by
  have h := integral_mul_laplacian_eq_integral_laplacian_mul
    (contDiff_const (c := (1 : ℝ))) hψ hψ_cs
  simpa [laplacian_const] using h

/-- For any `p > 1`, `u ≡ 0` is a global weak solution of `∂_t u - Δ u = |u|^p + 0`. -/
theorem isGlobalWeakSemilinearHeat_zero {p : ℝ} (hp : 1 < p) :
    IsGlobalWeakSemilinearHeat (E := E) p (0 : E → ℝ) 0 := by
  refine isGlobalWeakSemilinearHeat_of_steady hp continuous_zero.locallyIntegrable
    contDiff_const (ae_of_all _ fun x ↦ ?_)
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  rw [laplacian_const]
  change -(0 : ℝ) = |(0 : ℝ)| ^ p + (0 : ℝ)
  simp [Real.zero_rpow hp0]

/-- For `p > 1` and `c ≥ 0`, `u(t, x) ≡ c ^ (1 / p)` is a global weak solution for constant
negative forcing `w ≡ -c`. -/
theorem isGlobalWeakSemilinearHeat_const_neg_pos {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) :
    IsGlobalWeakSemilinearHeat (E := E) p (fun _ : E ↦ -c) (fun _ : ℝ × E ↦ c ^ (1 / p)) := by
  refine isGlobalWeakSemilinearHeat_of_steady hp continuous_const.locallyIntegrable
    contDiff_const (ae_of_all _ fun x ↦ ?_)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpow : |c ^ (1 / p)| ^ p = c := by
    rw [abs_of_nonneg (Real.rpow_nonneg hc _), ← Real.rpow_mul hc,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [laplacian_const, Pi.zero_apply, neg_zero, hpow, add_neg_cancel]

/-- For `p > 1` and `c ≥ 0`, `u(t, x) ≡ -(c ^ (1 / p))` is a global weak solution for constant
negative forcing `w ≡ -c`. -/
theorem isGlobalWeakSemilinearHeat_const_neg_neg {p c : ℝ} (hp : 1 < p) (hc : 0 ≤ c) :
    IsGlobalWeakSemilinearHeat (E := E) p (fun _ : E ↦ -c) (fun _ : ℝ × E ↦ -(c ^ (1 / p))) := by
  refine isGlobalWeakSemilinearHeat_of_steady hp continuous_const.locallyIntegrable
    contDiff_const (ae_of_all _ fun x ↦ ?_)
  have hp_pos : 0 < p := zero_lt_one.trans hp
  have hpow : |-(c ^ (1 / p))| ^ p = c := by
    rw [abs_neg, abs_of_nonneg (Real.rpow_nonneg hc _), ← Real.rpow_mul hc,
      one_div_mul_cancel hp_pos.ne', Real.rpow_one]
  rw [laplacian_const, Pi.zero_apply, neg_zero, hpow, add_neg_cancel]

end LaplacianAndConstWitnesses

/-! ### 2. Compactly Supported Negative-Mass Steady Witness -/

section BumpSpatialTest

/-- Smooth compactly supported radial spatial bump `x ↦ parabolicCapBumpUnit (‖x‖^2 + 3/2)`
positive at the origin and vanishing outside `ball 0 (1 / 2)`. -/
def bumpSpatialTest (E : Type*) [NormedAddCommGroup E] (x : E) : ℝ :=
  parabolicCapBumpUnit (‖x‖ ^ 2 + 3 / 2)

variable {E : Type*} [NormedAddCommGroup E]

lemma bumpSpatialTest_def :
    bumpSpatialTest E = fun x : E ↦ parabolicCapBumpUnit (‖x‖ ^ 2 + 3 / 2) :=
  rfl

@[simp, grind =]
theorem bumpSpatialTest_apply (x : E) :
    bumpSpatialTest E x = parabolicCapBumpUnit (‖x‖ ^ 2 + 3 / 2) :=
  rfl

/-- `bumpSpatialTest E` is everywhere nonnegative. -/
theorem bumpSpatialTest_nonneg (x : E) : 0 ≤ bumpSpatialTest E x :=
  parabolicCapBumpUnit_nonneg _

/-- `bumpSpatialTest E` is strictly positive at the origin. -/
theorem bumpSpatialTest_zero_pos : 0 < bumpSpatialTest E 0 := by
  simpa [bumpSpatialTest_apply] using parabolicCapBumpUnit_three_halves_pos

/-- `bumpSpatialTest E` vanishes when `1 / 2 ≤ ‖x‖`. -/
theorem bumpSpatialTest_eq_zero_of_le_norm {x : E} (hx : 1 / 2 ≤ ‖x‖) :
    bumpSpatialTest E x = 0 := by
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg x]) hx
  exact parabolicCapBumpUnit_eq_zero_of_ge (by linarith)

/-- `tsupport (bumpSpatialTest E)` is contained in `closedBall (0 : E) (1 / 2)`. -/
theorem tsupport_bumpSpatialTest_subset_closedBall :
    tsupport (bumpSpatialTest E) ⊆ Metric.closedBall (0 : E) (1 / 2) := by
  refine closure_minimal (fun x hx ↦ ?_) isClosed_closedBall
  rw [Function.mem_support] at hx
  rw [mem_closedBall_zero_iff]
  exact le_of_not_gt fun hgt ↦ hx (bumpSpatialTest_eq_zero_of_le_norm hgt.le)

/-- `bumpSpatialTest E` has compact support in any proper normed space. -/
theorem hasCompactSupport_bumpSpatialTest [ProperSpace E] :
    HasCompactSupport (bumpSpatialTest E) :=
  (isCompact_closedBall (0 : E) (1 / 2)).of_isClosed_subset (isClosed_tsupport _)
    tsupport_bumpSpatialTest_subset_closedBall

end BumpSpatialTest

section NegMassWitness

/-- Compactly supported steady forcing `w(x) = -Δ (bumpSpatialTest E) x - |bumpSpatialTest E x|^p`
for which `bumpSpatialTest E` is a steady global weak solution with strictly negative mass. -/
def negMassSteadyForcing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℝ) (x : E) : ℝ :=
  -Δ (bumpSpatialTest E) x - |bumpSpatialTest E x| ^ p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `bumpSpatialTest E` is infinitely smooth on any real inner product space. -/
theorem contDiff_bumpSpatialTest {n : ℕ∞} : ContDiff ℝ n (bumpSpatialTest E) :=
  contDiff_parabolicCapBumpUnit.comp ((contDiff_norm_sq ℝ).add contDiff_const)

variable [FiniteDimensional ℝ E]

lemma negMassSteadyForcing_def (p : ℝ) :
    negMassSteadyForcing E p = fun x : E ↦ -Δ (bumpSpatialTest E) x - |bumpSpatialTest E x| ^ p :=
  rfl

@[simp, grind =]
theorem negMassSteadyForcing_apply (p : ℝ) (x : E) :
    negMassSteadyForcing E p x = -Δ (bumpSpatialTest E) x - |bumpSpatialTest E x| ^ p :=
  rfl

/-- `negMassSteadyForcing E p` is continuous on `E` for all `0 ≤ p`. -/
theorem continuous_negMassSteadyForcing {p : ℝ} (hp : 0 ≤ p) :
    Continuous (negMassSteadyForcing E p) := by
  have h1 : Continuous (fun x : E ↦ -Δ (bumpSpatialTest E) x) :=
    (contDiff_bumpSpatialTest (E := E) (n := 2)).continuous_laplacian.neg
  have h2 : Continuous (fun x : E ↦ |bumpSpatialTest E x| ^ p) :=
    (contDiff_bumpSpatialTest (E := E) (n := 0)).continuous.abs.rpow_const fun _ ↦ Or.inr hp
  simpa only [negMassSteadyForcing_def, Pi.sub_def] using h1.sub h2

/-- `negMassSteadyForcing E p` has compact support on `E` for all `0 < p`. -/
theorem hasCompactSupport_negMassSteadyForcing {p : ℝ} (hp : 0 < p) :
    HasCompactSupport (negMassSteadyForcing E p) := by
  have hcs1 : HasCompactSupport (fun x : E ↦ -Δ (bumpSpatialTest E) x) :=
    (hasCompactSupport_bumpSpatialTest (E := E)).laplacian.neg
  have hcs2 : HasCompactSupport (fun x : E ↦ |bumpSpatialTest E x| ^ p) := by
    refine (hasCompactSupport_bumpSpatialTest (E := E)).mono' fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine subset_tsupport _ fun h0 ↦ hx ?_
    rw [h0, abs_zero, Real.zero_rpow hp.ne']
  simpa only [negMassSteadyForcing_def, Pi.sub_def] using hcs1.sub hcs2

variable [MeasurableSpace E] [BorelSpace E]

/-- `negMassSteadyForcing E p` is integrable on `E` for all `0 < p`. -/
theorem integrable_negMassSteadyForcing {p : ℝ} (hp : 0 < p) :
    Integrable (negMassSteadyForcing E p) :=
  (continuous_negMassSteadyForcing hp.le).integrable_of_hasCompactSupport
    (hasCompactSupport_negMassSteadyForcing hp)

/-- The total spatial mass `∫ x : E, negMassSteadyForcing E p x` is strictly negative for `0 < p`.
-/
theorem integral_negMassSteadyForcing_neg {p : ℝ} (hp : 0 < p) :
    ∫ x : E, negMassSteadyForcing E p x < 0 := by
  let f1 : E → ℝ := fun x ↦ -Δ (bumpSpatialTest E) x
  let f2 : E → ℝ := fun x ↦ |bumpSpatialTest E x| ^ p
  have hf1_int : Integrable f1 :=
    (contDiff_bumpSpatialTest (E := E) (n := 2)).continuous_laplacian.neg
      |>.integrable_of_hasCompactSupport
        (hasCompactSupport_bumpSpatialTest (E := E)).laplacian.neg
  have hf2_cont : Continuous f2 :=
    (contDiff_bumpSpatialTest (E := E) (n := 0)).continuous.abs.rpow_const fun _ ↦ Or.inr hp.le
  have hf2_cs : HasCompactSupport f2 := by
    refine (hasCompactSupport_bumpSpatialTest (E := E)).mono' fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    refine subset_tsupport _ fun h0 ↦ hx ?_
    dsimp only [f2]
    rw [h0, abs_zero, Real.zero_rpow hp.ne']
  have hf2_int : Integrable f2 := hf2_cont.integrable_of_hasCompactSupport hf2_cs
  have hlap0 : ∫ x : E, f1 x = 0 := by
    dsimp [f1]
    rw [integral_neg,
      integral_laplacian_eq_zero_of_hasCompactSupport (contDiff_bumpSpatialTest (E := E))
        (hasCompactSupport_bumpSpatialTest (E := E)),
      neg_zero]
  have hf2_pos : 0 < ∫ x : E, f2 x :=
    hf2_cont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hf2_cs
      (fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (x := (0 : E))
      (Real.rpow_pos_of_pos (abs_pos.mpr (bumpSpatialTest_zero_pos (E := E)).ne') _).ne'
  have heq : negMassSteadyForcing E p = fun x ↦ f1 x - f2 x := rfl
  rw [heq, integral_sub hf1_int hf2_int, hlap0, zero_sub]
  exact neg_lt_zero.mpr hf2_pos

/-- For `1 < p`, `u(t, x) = bumpSpatialTest E x` is a global weak solution for the compactly
supported negative-mass forcing `negMassSteadyForcing E p`. -/
theorem isGlobalWeakSemilinearHeat_negMassSteadyForcing {p : ℝ} (hp : 1 < p) :
    IsGlobalWeakSemilinearHeat p (negMassSteadyForcing E p)
      (fun q : ℝ × E ↦ bumpSpatialTest E q.2) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  refine isGlobalWeakSemilinearHeat_of_steady hp
    (continuous_negMassSteadyForcing hp0).locallyIntegrable
    (contDiff_bumpSpatialTest (E := E)) (ae_of_all _ fun x ↦ ?_)
  rw [negMassSteadyForcing_apply]
  ring

end NegMassWitness

/-! ### 3. Supercritical Steady Positive-Mass Witness (`N ≥ 3`, `p > N / (N - 2)`) -/

section SupercriticalProfileNormed

/-- Radial steady profile `v₀(x) = (1 + ‖x‖^2)^(-(N - 2)/2)` in dimension `N = finrank ℝ E`. -/
def supercriticalSteadyProfile (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x : E) : ℝ :=
  (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma supercriticalSteadyProfile_def :
    supercriticalSteadyProfile E =
      fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) :=
  rfl

@[simp, grind =]
theorem supercriticalSteadyProfile_apply (x : E) :
    supercriticalSteadyProfile E x =
      (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) - 2) / 2)) :=
  rfl

/-- `supercriticalSteadyProfile E` is strictly positive everywhere on `E`. -/
theorem supercriticalSteadyProfile_pos (x : E) : 0 < supercriticalSteadyProfile E x :=
  Real.rpow_pos_of_pos (by positivity) _

end SupercriticalProfileNormed

section SupercriticalIntegrability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For every `δ > 0`, `(1 + ‖x‖^2)^(-(N + δ)/2)` belongs to `L^1(E, μ)` for any additive Haar
measure `μ`, where `N = finrank ℝ E`. -/
theorem integrable_one_add_norm_sq_rpow_neg {μ : Measure E} [μ.IsAddHaarMeasure]
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + δ) / 2))) μ := by
  set N := Module.finrank ℝ E
  let f : E → ℝ := fun x ↦ (1 + ‖x‖ ^ 2) ^ (-(((N : ℝ) + δ) / 2))
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_norm.pow 2)).rpow_const fun x ↦
      Or.inl (by positivity : (0 : ℝ) < 1 + ‖x‖ ^ 2).ne'
  have hf_nonneg : ∀ x : E, 0 ≤ f x := fun x ↦ Real.rpow_nonneg (by positivity) _
  rcases subsingleton_or_nontrivial E with _ | _
  · exact integrableOn_univ.mp
      (hf_cont.continuousOn.integrableOn_compact Set.finite_univ.isCompact)
  · have hN1 : 1 ≤ N := Module.finrank_pos
    let φ : ℝ → ℝ := fun r ↦ r ^ (N - 1) * (1 + r ^ 2) ^ (-(((N : ℝ) + δ) / 2))
    have hφ_cont : Continuous φ :=
      (continuous_id.pow (N - 1)).mul
        ((continuous_const.add (continuous_id.pow 2)).rpow_const fun r ↦
          Or.inl (by positivity : (0 : ℝ) < 1 + r ^ 2).ne')
    have hφ_Ioc : IntegrableOn φ (Set.Ioc (0 : ℝ) 1) :=
      hφ_cont.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hpow_int : IntegrableOn (fun r : ℝ ↦ r ^ (-1 - δ)) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hφ_Ioi1 : IntegrableOn φ (Set.Ioi (1 : ℝ)) := by
      refine hpow_int.mono' hφ_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr1 : 1 < r := hr
      have hr0 : 0 < r := zero_lt_one.trans hr1
      have hφ_nn : 0 ≤ φ r := mul_nonneg (pow_nonneg hr0.le _) (Real.rpow_nonneg (by positivity) _)
      rw [Real.norm_of_nonneg hφ_nn]
      have hexp_neg : -(((N : ℝ) + δ) / 2) ≤ 0 := by
        have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
      have hsq_le : (1 + r ^ 2) ^ (-(((N : ℝ) + δ) / 2)) ≤
          (r ^ 2) ^ (-(((N : ℝ) + δ) / 2)) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hr0) (by linarith) hexp_neg
      have hr2 : (r ^ 2) ^ (-(((N : ℝ) + δ) / 2)) = r ^ (-((N : ℝ) + δ)) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr0.le, Nat.cast_ofNat]
        congr 1
        ring
      have hr_pre : r ^ (N - 1) = r ^ ((N : ℝ) - 1) := by
        rw [← Real.rpow_natCast r (N - 1), Nat.cast_sub hN1, Nat.cast_one]
      calc
        φ r ≤ r ^ (N - 1) * (r ^ 2) ^ (-(((N : ℝ) + δ) / 2)) :=
          mul_le_mul_of_nonneg_left hsq_le (pow_nonneg hr0.le _)
        _ = r ^ ((N : ℝ) - 1) * r ^ (-((N : ℝ) + δ)) := by rw [hr2, hr_pre]
        _ = r ^ (-1 - δ) := by
          rw [← Real.rpow_add hr0]
          congr 1
          ring
    have hIoi_eq : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) 1 ∪ Set.Ioi (1 : ℝ) := by
      ext r
      simp only [mem_Ioi, mem_union, mem_Ioc]
      constructor
      · intro h
        rcases le_or_gt r 1 with hle | hgt
        · exact Or.inl ⟨h, hle⟩
        · exact Or.inr hgt
      · intro h
        exact h.elim And.left zero_lt_one.trans
    have hφ_Ioi : IntegrableOn φ (Set.Ioi (0 : ℝ)) := by
      rw [hIoi_eq]
      exact hφ_Ioc.union hφ_Ioi1
    have hφ_lint : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ r)) < ⊤ := by
      have hfin := hφ_Ioi.hasFiniteIntegral
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) hfin
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := hr
      have hφ_nn : 0 ≤ φ r := mul_nonneg (pow_nonneg hr0.le _) (Real.rpow_nonneg (by positivity) _)
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hφ_nn]
    have hg_meas : Measurable (fun x : E ↦ ENNReal.ofReal (f x)) :=
      ENNReal.continuous_ofReal.measurable.comp hf_cont.measurable
    have hpol := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := μ) hg_meas
    have hray : ∀ u : sphere (0 : E) 1,
        (∫⁻ r in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (N - 1)) * ENNReal.ofReal (f (r • (u : E)))) =
        ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (φ r) := by
      intro u
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hr0 : 0 < r := hr
      have hnorm : ‖r • (u : E)‖ = r := by
        rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
      rw [← ENNReal.ofReal_mul (pow_nonneg hr0.le _)]
      dsimp only [f, φ]
      rw [hnorm]
    have hlint_lt : (∫⁻ x : E, ENNReal.ofReal (f x) ∂μ) < ⊤ := by
      rw [hpol, lintegral_congr fun u ↦ hray u, lintegral_const]
      exact ENNReal.mul_lt_top hφ_lint (measure_lt_top _ _)
    refine ⟨hf_cont.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    convert hlint_lt using 2
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf_nonneg x)]

end SupercriticalIntegrability

section SupercriticalProfileInner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `supercriticalSteadyProfile E` is of class `C^n` for every `n : WithTop ℕ∞` on `E`. -/
theorem contDiff_supercriticalSteadyProfile {n : WithTop ℕ∞} :
    ContDiff ℝ n (supercriticalSteadyProfile E) :=
  (contDiff_const.add (contDiff_norm_sq ℝ)).rpow_const_of_ne fun x ↦ by positivity

variable [FiniteDimensional ℝ E]

/-- Exact Laplacian of `supercriticalSteadyProfile E`:
`Δ v₀(x) = -N (N - 2) (1 + ‖x‖^2)^(-(N + 2)/2)`. -/
theorem laplacian_supercriticalSteadyProfile (x : E) :
    Δ (supercriticalSteadyProfile E) x =
      -((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2)) *
        (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2) / 2)) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := -((N - 2) / 2)
  let σ : ℝ → ℝ := fun s ↦ 1 + s * Real.smoothTransition (4 * s + 2)
  let ρ : ℝ → ℝ := fun s ↦ σ s ^ α
  have hσ_eq : ∀ s : ℝ, -(1 / 4 : ℝ) ≤ s → σ s = 1 + s := fun s hs ↦ by
    have htr : Real.smoothTransition (4 * s + 2) = 1 :=
      Real.smoothTransition.eq_one_iff_one_le.mpr (by linarith)
    simp [σ, htr]
  have hσ_pos : ∀ s : ℝ, 0 < σ s := by
    intro s
    rcases le_or_gt s (-(1 / 2 : ℝ)) with hs | hs
    · have htr : Real.smoothTransition (4 * s + 2) = 0 :=
        Real.smoothTransition.zero_iff_nonpos.mpr (by linarith)
      simp [σ, htr]
    · rcases le_or_gt 0 s with hs0 | hs0
      · have hprod : 0 ≤ s * Real.smoothTransition (4 * s + 2) :=
          mul_nonneg hs0 (Real.smoothTransition.nonneg _)
        dsimp [σ]
        linarith
      · have hle : s * 1 ≤ s * Real.smoothTransition (4 * s + 2) :=
          mul_le_mul_of_nonpos_left (Real.smoothTransition.le_one _) hs0.le
        dsimp [σ]
        linarith
  have hσ_cd : ContDiff ℝ 2 σ :=
    contDiff_const.add
      (contDiff_id.mul (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).add contDiff_const)))
  have hρ_cd : ContDiff ℝ 2 ρ := hσ_cd.rpow_const_of_ne fun s ↦ (hσ_pos s).ne'
  have hprof_eq : supercriticalSteadyProfile E = fun y : E ↦ ρ (‖y‖ ^ 2) := by
    ext y
    rw [supercriticalSteadyProfile_apply]
    dsimp [ρ]
    rw [hσ_eq (‖y‖ ^ 2) (by linarith [sq_nonneg ‖y‖])]
  have hd_fun : ∀ s : ℝ, -(1 / 4 : ℝ) < s →
      HasDerivAt (fun t : ℝ ↦ (1 + t) ^ α) (α * (1 + s) ^ (α - 1)) s := by
    intro s hs
    have hpos : 0 < 1 + s := by linarith
    simpa using ((hasDerivAt_id s).const_add 1).rpow_const (Or.inl hpos.ne')
  have hd_ρ : deriv ρ =ᶠ[𝓝 (‖x‖ ^ 2)] fun s : ℝ ↦ α * (1 + s) ^ (α - 1) := by
    have hnhds : Set.Ioi (-(1 / 4 : ℝ)) ∈ 𝓝 (‖x‖ ^ 2) :=
      Ioi_mem_nhds (by linarith [sq_nonneg ‖x‖])
    filter_upwards [hnhds] with s hs
    have hnhds_s : Set.Ioi (-(1 / 4 : ℝ)) ∈ 𝓝 s := Ioi_mem_nhds hs
    have hev_s : ρ =ᶠ[𝓝 s] fun t : ℝ ↦ (1 + t) ^ α := by
      filter_upwards [hnhds_s] with t ht
      dsimp [ρ]
      rw [hσ_eq t ht.le]
    rw [hev_s.deriv_eq]
    exact (hd_fun s hs).deriv
  have hd1_val : deriv ρ (‖x‖ ^ 2) = α * (1 + ‖x‖ ^ 2) ^ (α - 1) := hd_ρ.eq_of_nhds
  have hd2_val : deriv (deriv ρ) (‖x‖ ^ 2) = α * (α - 1) * (1 + ‖x‖ ^ 2) ^ (α - 2) := by
    rw [hd_ρ.deriv_eq]
    have hpos : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hd2 : HasDerivAt (fun s : ℝ ↦ α * (1 + s) ^ (α - 1))
        (α * ((α - 1) * (1 + ‖x‖ ^ 2) ^ (α - 2))) (‖x‖ ^ 2) := by
      have h := (HasDerivAt.rpow_const ((hasDerivAt_id (‖x‖ ^ 2)).const_add 1) (p := α - 1)
        (Or.inl hpos.ne')).const_mul α
      simpa [show α - 1 - 1 = α - 2 by ring, mul_assoc] using h
    rw [hd2.deriv, mul_assoc]
  have hbase_pos : 0 < 1 + ‖x‖ ^ 2 := by positivity
  have hexp1 : α - 1 = -(N / 2) := by dsimp [α]; ring
  have hexp2 : α - 2 = -((N + 2) / 2) := by dsimp [α]; ring
  have hpow_rel : (1 + ‖x‖ ^ 2) ^ (-(N / 2)) =
      (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ^ (-((N + 2) / 2)) := by
    conv_lhs => rw [show -(N / 2) = 1 + -((N + 2) / 2) by ring, Real.rpow_add hbase_pos,
      Real.rpow_one]
  rw [hprof_eq, hρ_cd.laplacian_comp_norm_sq x, hd1_val, hd2_val, hexp1, hexp2, hpow_rel]
  dsimp [α]
  ring

/-- When `3 ≤ finrank ℝ E`, `-Δ (supercriticalSteadyProfile E)` is strictly positive everywhere. -/
theorem neg_laplacian_supercriticalSteadyProfile_pos (hN : 3 ≤ Module.finrank ℝ E) (x : E) :
    0 < -Δ (supercriticalSteadyProfile E) x := by
  rw [laplacian_supercriticalSteadyProfile x, neg_mul_eq_neg_mul, neg_neg]
  have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
  have hc_pos : 0 < (Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2) := by nlinarith
  exact mul_pos hc_pos (Real.rpow_pos_of_pos (by positivity) _)

variable [MeasurableSpace E] [BorelSpace E]

/-- `-Δ (supercriticalSteadyProfile E)` belongs to `L^1(E)`. -/
theorem integrable_neg_laplacian_supercriticalSteadyProfile :
    Integrable (fun x : E ↦ -Δ (supercriticalSteadyProfile E) x) := by
  have heq : (fun x : E ↦ -Δ (supercriticalSteadyProfile E) x) =
      fun x : E ↦ ((Module.finrank ℝ E : ℝ) * ((Module.finrank ℝ E : ℝ) - 2)) *
        (1 + ‖x‖ ^ 2) ^ (-(((Module.finrank ℝ E : ℝ) + 2) / 2)) := by
    ext x
    rw [laplacian_supercriticalSteadyProfile x]
    ring
  rw [heq]
  exact (integrable_one_add_norm_sq_rpow_neg (E := E) (δ := 2) zero_lt_two).const_mul _

/-- When `3 ≤ finrank ℝ E`, `0 < ∫ x : E, -Δ (supercriticalSteadyProfile E) x`. -/
theorem integral_neg_laplacian_supercriticalSteadyProfile_pos (hN : 3 ≤ Module.finrank ℝ E) :
    0 < ∫ x : E, -Δ (supercriticalSteadyProfile E) x :=
  integral_pos_of_integrable_nonneg_ne_zero
    (contDiff_supercriticalSteadyProfile (E := E) (n := 2)).continuous_laplacian.neg
    integrable_neg_laplacian_supercriticalSteadyProfile
    (fun x ↦ (neg_laplacian_supercriticalSteadyProfile_pos hN x).le)
    (x := (0 : E))
    (neg_laplacian_supercriticalSteadyProfile_pos hN 0).ne'

/-- When `N ≥ 3` and `p > N / (N - 2)`, `(supercriticalSteadyProfile E) ^ p ∈ L^1(E)`. -/
theorem integrable_supercriticalSteadyProfile_rpow (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) < p) :
    Integrable (fun x : E ↦ supercriticalSteadyProfile E x ^ p) := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hN3 : (3 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
  have hN2 : 0 < N - 2 := by linarith
  have hNp : N < p * (N - 2) := (div_lt_iff₀ hN2).mp hp
  set δ : ℝ := p * (N - 2) - N
  have hδ : 0 < δ := sub_pos.mpr hNp
  have heq : (fun x : E ↦ supercriticalSteadyProfile E x ^ p) =
      fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-((N + δ) / 2)) := by
    ext x
    rw [supercriticalSteadyProfile_apply, ← Real.rpow_mul (by positivity)]
    congr 1
    dsimp [N, δ]
    ring
  rw [heq]
  exact integrable_one_add_norm_sq_rpow_neg (E := E) hδ

/-- When `N ≥ 3` and `p > N / (N - 2)`, `0 < ∫ x : E, supercriticalSteadyProfile E x ^ p`. -/
theorem integral_supercriticalSteadyProfile_rpow_pos (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) < p) :
    0 < ∫ x : E, supercriticalSteadyProfile E x ^ p := by
  have hcont : Continuous (fun x : E ↦ supercriticalSteadyProfile E x ^ p) :=
    (contDiff_supercriticalSteadyProfile (E := E) (n := 0)).continuous.rpow_const fun x ↦
      Or.inl (supercriticalSteadyProfile_pos x).ne'
  exact integral_pos_of_integrable_nonneg_ne_zero hcont
    (integrable_supercriticalSteadyProfile_rpow hN hp)
    (fun x ↦ (Real.rpow_pos_of_pos (supercriticalSteadyProfile_pos x) p).le)
    (x := (0 : E))
    (Real.rpow_pos_of_pos (supercriticalSteadyProfile_pos (0 : E)) p).ne'

end SupercriticalProfileInner

section SupercriticalForcing

/-- Steady forcing `w_ε(x) = ε (-Δ v₀(x)) - |ε v₀(x)|^p` associated to the radial steady profile
`v₀ = supercriticalSteadyProfile E`. -/
def supercriticalSteadyForcing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (p ε : ℝ) (x : E) : ℝ :=
  ε * (-Δ (supercriticalSteadyProfile E) x) - |ε * supercriticalSteadyProfile E x| ^ p

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma supercriticalSteadyForcing_def (p ε : ℝ) :
    supercriticalSteadyForcing E p ε =
      fun x : E ↦ ε * (-Δ (supercriticalSteadyProfile E) x) -
        |ε * supercriticalSteadyProfile E x| ^ p :=
  rfl

@[simp, grind =]
theorem supercriticalSteadyForcing_apply (p ε : ℝ) (x : E) :
    supercriticalSteadyForcing E p ε x =
      ε * (-Δ (supercriticalSteadyProfile E) x) - |ε * supercriticalSteadyProfile E x| ^ p :=
  rfl

/-- `supercriticalSteadyForcing E p ε` is continuous on `E` for all `0 ≤ p`. -/
theorem continuous_supercriticalSteadyForcing {p : ℝ} (hp : 0 ≤ p) (ε : ℝ) :
    Continuous (supercriticalSteadyForcing E p ε) := by
  have h1 : Continuous (fun x : E ↦ ε * (-Δ (supercriticalSteadyProfile E) x)) :=
    continuous_const.mul
      (contDiff_supercriticalSteadyProfile (E := E) (n := 2)).continuous_laplacian.neg
  have h2 : Continuous (fun x : E ↦ |ε * supercriticalSteadyProfile E x| ^ p) :=
    ((continuous_const.mul
      (contDiff_supercriticalSteadyProfile (E := E) (n := 0)).continuous).abs).rpow_const
        fun _ ↦ Or.inr hp
  simpa only [supercriticalSteadyForcing_def, Pi.sub_def] using h1.sub h2

variable [MeasurableSpace E] [BorelSpace E]

/-- When `N ≥ 3` and `p > N / (N - 2)`, `supercriticalSteadyForcing E p ε` belongs to `L^1(E)` for
every `ε : ℝ`. -/
theorem integrable_supercriticalSteadyForcing (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) < p) (ε : ℝ) :
    Integrable (supercriticalSteadyForcing E p ε) := by
  have h1 : Integrable (fun x : E ↦ ε * (-Δ (supercriticalSteadyProfile E) x)) :=
    (integrable_neg_laplacian_supercriticalSteadyProfile (E := E)).const_mul ε
  have h2_eq : (fun x : E ↦ |ε * supercriticalSteadyProfile E x| ^ p) =
      fun x : E ↦ |ε| ^ p * supercriticalSteadyProfile E x ^ p := by
    ext x
    rw [abs_mul, abs_of_pos (supercriticalSteadyProfile_pos x),
      Real.mul_rpow (abs_nonneg _) (supercriticalSteadyProfile_pos x).le]
  have h2 : Integrable (fun x : E ↦ |ε * supercriticalSteadyProfile E x| ^ p) := by
    rw [h2_eq]
    exact (integrable_supercriticalSteadyProfile_rpow hN hp).const_mul (|ε| ^ p)
  simpa only [supercriticalSteadyForcing_def, Pi.sub_def] using h1.sub h2

/-- When `N ≥ 3`, `p > N / (N - 2)`, `0 < ε`, and
`ε ^ (p - 1) < (∫ -Δ v₀) / (∫ v₀^p)`, the forcing `supercriticalSteadyForcing E p ε` has strictly
positive mass `0 < ∫ x : E, supercriticalSteadyForcing E p ε x`. -/
theorem integral_supercriticalSteadyForcing_pos (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) < p)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε_lt : ε ^ (p - 1) < (∫ x : E, -Δ (supercriticalSteadyProfile E) x) /
      (∫ x : E, supercriticalSteadyProfile E x ^ p)) :
    0 < ∫ x : E, supercriticalSteadyForcing E p ε x := by
  set A₀ : ℝ := ∫ x : E, -Δ (supercriticalSteadyProfile E) x
  set B₀ : ℝ := ∫ x : E, supercriticalSteadyProfile E x ^ p
  have hA_int : Integrable (fun x : E ↦ -Δ (supercriticalSteadyProfile E) x) :=
    integrable_neg_laplacian_supercriticalSteadyProfile
  have hB_int : Integrable (fun x : E ↦ supercriticalSteadyProfile E x ^ p) :=
    integrable_supercriticalSteadyProfile_rpow hN hp
  have hB_pos : 0 < B₀ := integral_supercriticalSteadyProfile_rpow_pos hN hp
  have hw_eq : supercriticalSteadyForcing E p ε =
      fun x : E ↦ ε * (-Δ (supercriticalSteadyProfile E) x) -
        ε ^ p * supercriticalSteadyProfile E x ^ p := by
    ext x
    rw [supercriticalSteadyForcing_apply]
    have hmul : |ε * supercriticalSteadyProfile E x| ^ p =
        ε ^ p * supercriticalSteadyProfile E x ^ p := by
      rw [abs_of_pos (mul_pos hε_pos (supercriticalSteadyProfile_pos x)),
        Real.mul_rpow hε_pos.le (supercriticalSteadyProfile_pos x).le]
    rw [hmul]
  have hint_eq : ∫ x : E, supercriticalSteadyForcing E p ε x = ε * A₀ - ε ^ p * B₀ := by
    rw [hw_eq, integral_sub (hA_int.const_mul ε) (hB_int.const_mul (ε ^ p)),
      integral_const_mul, integral_const_mul]
  have hεp : ε ^ p = ε * ε ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hε_pos, Real.rpow_one]
  have hlt : ε ^ (p - 1) * B₀ < A₀ := (lt_div_iff₀ hB_pos).mp hε_lt
  rw [hint_eq, hεp]
  nlinarith

/-- For `1 < p` and any `ε : ℝ`, `u_ε(t, x) = ε * supercriticalSteadyProfile E x` is a global weak
solution of `∂_t u - Δ u = |u|^p + supercriticalSteadyForcing E p ε`. -/
theorem isGlobalWeakSemilinearHeat_supercriticalSteadyForcing {p : ℝ} (hp : 1 < p) (ε : ℝ) :
    IsGlobalWeakSemilinearHeat p (supercriticalSteadyForcing E p ε)
      (fun q : ℝ × E ↦ ε * supercriticalSteadyProfile E q.2) := by
  have hp0 : 0 ≤ p := (zero_lt_one.trans hp).le
  refine isGlobalWeakSemilinearHeat_of_steady hp
    (continuous_supercriticalSteadyForcing (E := E) hp0 ε).locallyIntegrable
    (contDiff_const.mul (contDiff_supercriticalSteadyProfile (E := E))) (ae_of_all _ fun x ↦ ?_)
  have hsmul : (fun y : E ↦ ε * supercriticalSteadyProfile E y) =
      ε • supercriticalSteadyProfile E := rfl
  have hlap : Δ (fun y : E ↦ ε * supercriticalSteadyProfile E y) x =
      ε * Δ (supercriticalSteadyProfile E) x := by
    rw [hsmul]
    simpa [smul_eq_mul] using InnerProductSpace.laplacian_smul ε
      (contDiff_supercriticalSteadyProfile (E := E) (n := 2)).contDiffAt (x := x)
  rw [hlap, supercriticalSteadyForcing_apply]
  ring

/-- When `N ≥ 3` and `p > N / (N - 2)`, there exists `ε₀ > 0` such that for every
`ε ∈ (0, ε₀)`, `supercriticalSteadyForcing E p ε` is continuous, integrable, and of strictly
positive mass while admitting the positive steady global weak solution
`u_ε(t, x) = ε * supercriticalSteadyProfile E x`. -/
theorem exists_supercritical_positiveMass_globalWeakSemilinearHeat
    (hN : 3 ≤ Module.finrank ℝ E)
    {p : ℝ} (hp : (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) < p) :
    ∃ ε₀ > 0, ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      Continuous (supercriticalSteadyForcing E p ε) ∧
        Integrable (supercriticalSteadyForcing E p ε) ∧
        0 < ∫ x : E, supercriticalSteadyForcing E p ε x ∧
        IsGlobalWeakSemilinearHeat p (supercriticalSteadyForcing E p ε)
          (fun q : ℝ × E ↦ ε * supercriticalSteadyProfile E q.2) := by
  have hN3 : (3 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hN
  have h1_lt_crit : (1 : ℝ) < (Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) - 2) := by
    rw [one_lt_div (by linarith)]
    linarith
  have hp1 : 1 < p := h1_lt_crit.trans hp
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  set A₀ : ℝ := ∫ x : E, -Δ (supercriticalSteadyProfile E) x
  set B₀ : ℝ := ∫ x : E, supercriticalSteadyProfile E x ^ p
  have hA_pos : 0 < A₀ := integral_neg_laplacian_supercriticalSteadyProfile_pos hN
  have hB_pos : 0 < B₀ := integral_supercriticalSteadyProfile_rpow_pos hN hp
  let ε₀ : ℝ := (A₀ / B₀) ^ (1 / (p - 1))
  have hε₀ : 0 < ε₀ := Real.rpow_pos_of_pos (div_pos hA_pos hB_pos) _
  refine ⟨ε₀, hε₀, fun ε hε_pos hε_lt ↦ ?_⟩
  have hε_rpow : ε ^ (p - 1) < A₀ / B₀ := by
    have hlt := Real.rpow_lt_rpow hε_pos.le hε_lt hp_sub
    have hrhs : ε₀ ^ (p - 1) = A₀ / B₀ := by
      dsimp [ε₀]
      rw [← Real.rpow_mul (div_pos hA_pos hB_pos).le, one_div_mul_cancel hp_sub.ne',
        Real.rpow_one]
    exact hrhs ▸ hlt
  exact ⟨continuous_supercriticalSteadyForcing (zero_lt_one.trans hp1).le ε,
    integrable_supercriticalSteadyForcing hN hp ε,
    integral_supercriticalSteadyForcing_pos hN hp hε_pos hε_rpow,
    isGlobalWeakSemilinearHeat_supercriticalSteadyForcing hp1 ε⟩

end SupercriticalForcing

/-! ### 4. Negative Global Weak-Solution Witnesses -/

section NegativeWitnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For `1 < p` and `w ≡ 0`, the constant `u ≡ 1` is not a global weak solution of
`∂_t u - Δ u = |u|^p`. -/
theorem not_isGlobalWeakSemilinearHeat_const_one_zero {p : ℝ} (hp : 1 < p) :
    ¬ IsGlobalWeakSemilinearHeat (E := E) p (0 : E → ℝ) 1 := by
  intro hu
  obtain ⟨-, hw, hu_mem, hweak⟩ := isGlobalWeakSemilinearHeat_iff.mp hu
  let η : ℝ → ℝ := parabolicCapBumpUnit
  let φE : E → ℝ := fun x ↦ radialCutoffProfile (‖x‖ ^ 2)
  have hη_cd : ContDiff ℝ 1 η := contDiff_parabolicCapBumpUnit
  have hη_cs : HasCompactSupport η := hasCompactSupport_parabolicCapBumpUnit
  have hη_supp : tsupport η ⊆ Set.Ioi 0 := tsupport_parabolicCapBumpUnit_subset_Ioi
  have hφE_cd : ContDiff ℝ 2 φE := contDiff_radialCutoffProfile.comp (contDiff_norm_sq ℝ)
  have hφE_cs : HasCompactSupport φE := by
    refine (isCompact_closedBall (0 : E) (Real.sqrt 2)).of_isClosed_subset
      (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_) isClosed_closedBall)
    rw [Function.mem_support] at hx
    rw [mem_closedBall_zero_iff]
    refine le_of_not_gt fun hgt ↦ hx ?_
    have h2 : 2 ≤ ‖x‖ ^ 2 := by
      calc
        (2 : ℝ) = Real.sqrt 2 ^ 2 := (Real.sq_sqrt zero_le_two).symm
        _ ≤ ‖x‖ ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg 2, norm_nonneg x]) hgt.le
    exact radialCutoffProfile_eq_zero_of_ge h2
  let ψ : ℝ × E → ℝ := separableTest η φE
  have hψ : IsParabolicTestFun ψ :=
    isParabolicTestFun_separableTest hη_cd hη_cs hη_supp hφE_cd hφE_cs
  have hψ_nn : ∀ q, 0 ≤ ψ q :=
    separableTest_nonneg parabolicCapBumpUnit_nonneg fun x ↦ radialCutoffProfile_nonneg (‖x‖ ^ 2)
  have hweak_eq := hweak ψ hψ hψ_nn
  have hterms := integrable_weak_terms_of_isParabolicTestFun hp hw hu_mem hψ
  have hdt_int : Integrable (fun q : ℝ × E ↦ (1 : ℝ × E → ℝ) q * parabolicTimeDeriv ψ q)
      ((volume : Measure ℝ).prod (volume : Measure E)) := hterms.2.2.1
  have hΔ_int : Integrable (fun q : ℝ × E ↦ (1 : ℝ × E → ℝ) q * parabolicSpatialLaplacian ψ q)
      ((volume : Measure ℝ).prod (volume : Measure E)) := hterms.2.2.2
  have hdt_supp : ∀ t x, t ≤ 0 → (1 : ℝ × E → ℝ) (t, x) * parabolicTimeDeriv ψ (t, x) = 0 := by
    intro t x ht
    have hdt0 : parabolicTimeDeriv ψ (t, x) = 0 :=
      parabolicTimeDeriv_eq_zero_of_notMem_tsupport fun hmem ↦ ht.not_gt (hψ.2.2.1 hmem).1
    simp [hdt0]
  have hΔ_supp : ∀ t x, t ≤ 0 →
      (1 : ℝ × E → ℝ) (t, x) * parabolicSpatialLaplacian ψ (t, x) = 0 := by
    intro t x ht
    have hΔ0 : parabolicSpatialLaplacian ψ (t, x) = 0 :=
      parabolicSpatialLaplacian_eq_zero_of_notMem_tsupport fun hmem ↦
        ht.not_gt (hψ.2.2.1 hmem).1
    simp [hΔ0]
  have hη_deriv_int : ∫ t in Set.Ioi (0 : ℝ), deriv η t = 0 := by
    have hzero_out : ∀ t : ℝ, t ∉ Set.Ioc (1 : ℝ) 2 → deriv η t = 0 := by
      intro t ht
      have hnt : t ∉ tsupport η := fun hmem ↦ by
        have hioo := tsupport_parabolicCapBumpUnit_subset_Ioo hmem
        exact ht ⟨hioo.1, hioo.2.le⟩
      simpa using (notMem_tsupport_iff_eventuallyEq.mp hnt).deriv_eq
    have hind : Set.indicator (Set.Ioi (0 : ℝ)) (deriv η) =
        Set.indicator (Set.Ioc (1 : ℝ) 2) (deriv η) := by
      ext t
      by_cases ht12 : t ∈ Set.Ioc (1 : ℝ) 2
      · have ht0 : t ∈ Set.Ioi (0 : ℝ) := zero_lt_one.trans ht12.1
        simp [Set.indicator_of_mem ht0, Set.indicator_of_mem ht12]
      · simp [Set.indicator, hzero_out t ht12]
    have hIoc : ∫ t in Set.Ioi (0 : ℝ), deriv η t = ∫ t in Set.Ioc (1 : ℝ) 2, deriv η t := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc, hind]
    have hderiv_diff : ∀ t ∈ Set.uIcc (1 : ℝ) 2, DifferentiableAt ℝ η t := fun t _ ↦
      (hη_cd.differentiable one_ne_zero) t
    have hderiv_int : IntervalIntegrable (deriv η) volume 1 2 :=
      (hη_cd.continuous_deriv le_rfl).intervalIntegrable 1 2
    have hη1 : η 1 = 0 := parabolicCapBumpUnit_eq_zero_of_le (by norm_num)
    have hη2 : η 2 = 0 := parabolicCapBumpUnit_eq_zero_of_ge (by norm_num)
    rw [hIoc, ← intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2),
      intervalIntegral.integral_deriv_eq_sub hderiv_diff hderiv_int, hη2, hη1, sub_zero]
  have hdt_zero : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      (1 : ℝ × E → ℝ) q * parabolicTimeDeriv ψ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    rw [(setIntegral_Ioi_prod_eq_iterated hdt_int hdt_supp).2]
    refine integral_eq_zero_of_ae (ae_of_all _ fun x ↦ ?_)
    have heq : (fun t : ℝ ↦ (1 : ℝ × E → ℝ) (t, x) * parabolicTimeDeriv ψ (t, x)) =
        fun t : ℝ ↦ deriv η t * φE x := by
      ext t
      simp [ψ, parabolicTimeDeriv_separableTest (hη_cd.differentiable one_ne_zero)]
    simp_rw [heq]
    rw [integral_mul_const, hη_deriv_int, zero_mul, Pi.zero_apply]
  have hΔ_zero : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      (1 : ℝ × E → ℝ) q * parabolicSpatialLaplacian ψ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    rw [(setIntegral_Ioi_prod_eq_iterated hΔ_int hΔ_supp).1]
    refine integral_eq_zero_of_ae (ae_of_all _ fun t ↦ ?_)
    have heq : (fun x : E ↦ (1 : ℝ × E → ℝ) (t, x) * parabolicSpatialLaplacian ψ (t, x)) =
        fun x : E ↦ η t * Δ φE x := by
      ext x
      simp [ψ, parabolicSpatialLaplacian_separableTest η (t, x) hφE_cd.contDiffAt]
    simp_rw [heq]
    rw [integral_const_mul,
      integral_laplacian_eq_zero_of_hasCompactSupport hφE_cd hφE_cs, mul_zero, Pi.zero_apply]
  have hw_zero : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), (0 : E → ℝ) q.2 * ψ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    simp
  have hlhs_eq : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |(1 : ℝ × E → ℝ) q| ^ p * ψ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      (∫ t : ℝ, η t) * ∫ x : E, φE x := by
    have h1 : (fun q : ℝ × E ↦ |(1 : ℝ × E → ℝ) q| ^ p * ψ q) =
        fun q : ℝ × E ↦ (fun _ : E ↦ (1 : ℝ)) q.2 * separableTest η φE q := by
      ext q
      simp [ψ]
    rw [h1, setIntegral_forcing_separableTest continuous_const.locallyIntegrable
      hη_cd.continuous hη_cs hη_supp hφE_cd.continuous hφE_cs]
    simp
  have hη_pos : 0 < ∫ t : ℝ, η t :=
    hη_cd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hη_cs
      parabolicCapBumpUnit_nonneg (x := (3 / 2 : ℝ)) parabolicCapBumpUnit_three_halves_pos.ne'
  have hφE_pos : 0 < ∫ x : E, φE x := by
    refine hφE_cd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hφE_cs
      (fun x ↦ radialCutoffProfile_nonneg (‖x‖ ^ 2)) (x := (0 : E)) ?_
    simp [φE, radialCutoffProfile_eq_one_of_le zero_le_one]
  rw [hlhs_eq, hw_zero, hdt_zero, hΔ_zero] at hweak_eq
  linarith [mul_pos hη_pos hφE_pos]

/-- For `1 < p` and any `w ∈ L^1_loc(E)` with `w ≥ 0` a.e. and `w ≢ 0` a.e., `u ≡ 0` is not a
global weak solution of `∂_t u - Δ u = |u|^p + w`. -/
theorem not_isGlobalWeakSemilinearHeat_zero_of_ae_nonneg_of_not_ae_zero {p : ℝ} (hp : 1 < p)
    {w : E → ℝ} (hw : LocallyIntegrable w (volume : Measure E))
    (hw_nn : 0 ≤ᵐ[(volume : Measure E)] w) (hw_ne : ¬ w =ᵐ[(volume : Measure E)] 0) :
    ¬ IsGlobalWeakSemilinearHeat p w 0 := by
  intro hu
  obtain ⟨-, -, -, hweak⟩ := isGlobalWeakSemilinearHeat_iff.mp hu
  have hball_pos : ∃ R : ℝ, 0 < R ∧ 0 < ∫ x in Metric.ball (0 : E) R, w x := by
    by_contra hno
    push Not at hno
    have hnull_ball : ∀ n : ℕ,
        volume ({x : E | w x ≠ 0} ∩ Metric.ball (0 : E) ((n : ℝ) + 1)) = 0 := by
      intro n
      have hR : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hint_on : IntegrableOn w (Metric.ball (0 : E) ((n : ℝ) + 1)) :=
        (hw.integrableOn_isCompact (isCompact_closedBall 0 _)).mono_set ball_subset_closedBall
      have hnn_on : 0 ≤ᵐ[(volume : Measure E).restrict (Metric.ball (0 : E) ((n : ℝ) + 1))] w :=
        ae_restrict_of_ae hw_nn
      have hle0 : ∫ x in Metric.ball (0 : E) ((n : ℝ) + 1), w x ≤ 0 := hno _ hR
      have hge0 : 0 ≤ ∫ x in Metric.ball (0 : E) ((n : ℝ) + 1), w x := integral_nonneg_of_ae hnn_on
      have heq0 : ∫ x in Metric.ball (0 : E) ((n : ℝ) + 1), w x = 0 := le_antisymm hle0 hge0
      have hae0 : w =ᵐ[(volume : Measure E).restrict (Metric.ball (0 : E) ((n : ℝ) + 1))] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnn_on hint_on).mp heq0
      rw [Filter.EventuallyEq, ae_iff] at hae0
      simp only [Pi.zero_apply] at hae0
      simpa only [Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet,
        Set.inter_comm] using hae0
    have hunion : {x : E | w x ≠ 0} =
        ⋃ n : ℕ, ({x : E | w x ≠ 0} ∩ Metric.ball (0 : E) ((n : ℝ) + 1)) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, mem_ball_zero_iff]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
        exact ⟨n, hx, by linarith⟩
      · rintro ⟨_, hx, _⟩
        exact hx
    have hzero : w =ᵐ[(volume : Measure E)] 0 := by
      rw [Filter.EventuallyEq, ae_iff]
      change volume {x : E | w x ≠ 0} = 0
      rw [hunion]
      exact measure_iUnion_null hnull_ball
    exact hw_ne hzero
  obtain ⟨R, hR, hball_int_pos⟩ := hball_pos
  let θ : E → ℝ := subcriticalRadialCutoff radialCutoffProfile 1 R
  have hθ_cd : ContDiff ℝ 2 θ := contDiff_subcriticalRadialCutoff contDiff_radialCutoffProfile 1 R
  have hθ_cs : HasCompactSupport θ :=
    hasCompactSupport_subcriticalRadialCutoff (fun _ h ↦ radialCutoffProfile_eq_zero_of_ge h)
      Nat.one_pos hR
  have hθ_nn : ∀ x : E, 0 ≤ θ x :=
    subcriticalRadialCutoff_nonneg radialCutoffProfile_nonneg 1 R
  have hθ_one : ∀ x ∈ Metric.ball (0 : E) R, θ x = 1 := fun x hx ↦
    subcriticalRadialCutoff_eq_one_of_norm_le
      (fun _ h ↦ radialCutoffProfile_eq_one_of_le h) 1 hR (mem_ball_zero_iff.mp hx).le
  have hwθ_int : Integrable (fun x : E ↦ w x * θ x) := by
    simpa [smul_eq_mul, mul_comm] using
      hw.integrable_smul_left_of_hasCompactSupport hθ_cd.continuous hθ_cs
  have hwθ_nn : 0 ≤ᵐ[(volume : Measure E)] fun x : E ↦ w x * θ x :=
    hw_nn.mono fun x hx ↦ mul_nonneg hx (hθ_nn x)
  have hball_eq : ∫ x in Metric.ball (0 : E) R, w x * θ x =
      ∫ x in Metric.ball (0 : E) R, w x :=
    setIntegral_congr_fun measurableSet_ball fun x hx ↦ by rw [hθ_one x hx, mul_one]
  have hwθ_pos : 0 < ∫ x : E, w x * θ x :=
    lt_of_lt_of_le hball_int_pos
      (hball_eq ▸ setIntegral_le_integral hwθ_int hwθ_nn)
  let η : ℝ → ℝ := parabolicCapBumpUnit
  have hη_cd : ContDiff ℝ 1 η := contDiff_parabolicCapBumpUnit
  have hη_cs : HasCompactSupport η := hasCompactSupport_parabolicCapBumpUnit
  have hη_supp : tsupport η ⊆ Set.Ioi 0 := tsupport_parabolicCapBumpUnit_subset_Ioi
  let φ : ℝ × E → ℝ := separableTest η θ
  have hφ : IsParabolicTestFun φ :=
    isParabolicTestFun_separableTest hη_cd hη_cs hη_supp hθ_cd hθ_cs
  have hφ_nn : ∀ q, 0 ≤ φ q := separableTest_nonneg parabolicCapBumpUnit_nonneg hθ_nn
  have hweak_eq := hweak φ hφ hφ_nn
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hlhs1 : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), |(0 : ℝ × E → ℝ) q| ^ p * φ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    simp [Real.zero_rpow hp0]
  have hrhs1 : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      (0 : ℝ × E → ℝ) q * parabolicTimeDeriv φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    simp
  have hrhs2 : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E),
      (0 : ℝ × E → ℝ) q * parabolicSpatialLaplacian φ q
        ∂((volume : Measure ℝ).prod (volume : Measure E)) = 0 := by
    simp
  have hlhs2 : ∫ q in Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set E), w q.2 * φ q
      ∂((volume : Measure ℝ).prod (volume : Measure E)) =
      (∫ t : ℝ, η t) * ∫ x : E, w x * θ x :=
    setIntegral_forcing_separableTest hw hη_cd.continuous hη_cs hη_supp hθ_cd.continuous hθ_cs
  have hη_pos : 0 < ∫ t : ℝ, η t :=
    hη_cd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hη_cs
      parabolicCapBumpUnit_nonneg (x := (3 / 2 : ℝ)) parabolicCapBumpUnit_three_halves_pos.ne'
  rw [hlhs1, hlhs2, hrhs1, hrhs2] at hweak_eq
  linarith [mul_pos hη_pos hwθ_pos]

/-- For `1 < p` and any constant `c > 0`, `u ≡ 0` is not a global weak solution of
`∂_t u - Δ u = |u|^p + c`. -/
theorem not_isGlobalWeakSemilinearHeat_zero_const_pos {p c : ℝ} (hp : 1 < p) (hc : 0 < c) :
    ¬ IsGlobalWeakSemilinearHeat (E := E) p (fun _ : E ↦ c) 0 :=
  not_isGlobalWeakSemilinearHeat_zero_of_ae_nonneg_of_not_ae_zero hp
    continuous_const.locallyIntegrable (ae_of_all _ fun _ ↦ hc.le)
    fun h ↦ by obtain ⟨_, hx⟩ := h.exists; exact hc.ne' hx

end NegativeWitnesses

end TauCeti.PDE
