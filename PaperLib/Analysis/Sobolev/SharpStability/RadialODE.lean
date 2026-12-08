module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Profile
public import PaperLib.Analysis.Sobolev.SharpStability.JacobiSecondGap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Radial Talenti ODEs and Sector `ℓ = 0` Ground-State Factorization

This module establishes the one-dimensional radial weights and angular-to-mass weight comparison,
the exact radial Euler–Lagrange and linearized `ℓ = 1` dipole Sturm–Liouville ODEs for the
critical `p`-Laplacian around `TauCeti.talentiProfile`, the weighted-energy tail decay at infinity,
and the `ℓ = 0` Picone / ground-state factorization on `(0, ∞)`.

The `ℓ = 1` dipole Picone factorization (`TauCeti.picone_sector_one`), the Talenti-to-Jacobi
change of variables `t(r) = r ^ p' / (1 + r ^ p')` (`p' = p / (p - 1)`), and the explicit strict
one-dimensional spectral gaps `TauCeti.talentiRadialGapZero`, `TauCeti.talentiRadialGapOne`,
`TauCeti.talentiRadialGapTwo` (`TauCeti.talenti_radial_sector_zero_gap`,
`TauCeti.talenti_radial_sector_one_gap`, `TauCeti.talenti_radial_sector_ge_two_gap`) reducing to
`TauCeti.jacobi_second_gap` and `TauCeti.jacobi_poincare` are developed in
`PaperLib.Analysis.Sobolev.SharpStability.RadialSectors`.

## Main declarations

* `TauCeti.talentiRadial`, `TauCeti.talentiRadialDeriv`, `TauCeti.talentiRadialWeight`,
  `TauCeti.talentiRadialMassWeight`:
  the 1D radial Talenti profile `V(r)`, its derivative `V'(r)`, and the linearized radial weights
  `r^{n-1} |V'(r)|^{p-2}` and `S^{-p} r^{n-1} V(r)^{p* - 2}` on `(0, ∞)`.
* `TauCeti.angular_weight_eq_mul_massWeight`, `TauCeti.angular_weight_ge_mul_massWeight`:
  exact pointwise ratio and uniform lower bound comparing `r^{-2} w(r)` to `M(r)` on `(0, ∞)`.
* `TauCeti.talenti_radial_el_ode`, `TauCeti.talentiDipoleDeriv`, `TauCeti.talenti_dipole_flux_eq`,
  `TauCeti.talenti_radial_dipole_ode`:
  the exact 1D radial Euler–Lagrange ODE and linearized `ℓ = 1` dipole ODE for `-V'(r)`.
* `TauCeti.tendsto_rpow_mul_sq_atTop_zero`, `TauCeti.picone_sector_zero`:
  tail decay `r^{(n - p) / (p - 1)} f(r)^2 → 0` at `∞` and the `ℓ = 0` Picone ground-state
  factorization on `(0, ∞)`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set Topology

namespace TauCeti

/-! ### 1. Radial Talenti profile, derivative, and weights on `(0, ∞)` -/

section RadialDefs

/-- The 1D radial Talenti profile `V(r) = κ_{n,p} (1 + r^{p/(p-1)})^{-(n-p)/p}`. -/
def talentiRadial (n : ℕ) (p r : ℝ) : ℝ :=
  talentiNormConst n p * talentiRaw n p r

/-- Unfolding lemma for `TauCeti.talentiRadial`. -/
theorem talentiRadial_def (n : ℕ) (p r : ℝ) :
    talentiRadial n p r = talentiNormConst n p * talentiRaw n p r := rfl

@[simp] theorem talentiRadial_zero (n : ℕ) {p : ℝ} (hp : 1 < p) :
    talentiRadial n p 0 = talentiNormConst n p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  simp [talentiRadial_def, talentiRaw_def, Real.zero_rpow (div_pos hp0 hp1).ne']

/-- The radial derivative `V'(r) = -κ_{n,p} ((n-p)/(p-1)) r^{1/(p-1)} (1 + r^{p/(p-1)})^{-n/p}`. -/
def talentiRadialDeriv (n : ℕ) (p r : ℝ) : ℝ :=
  -(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
    (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p))

/-- Unfolding lemma for `TauCeti.talentiRadialDeriv`. -/
theorem talentiRadialDeriv_def (n : ℕ) (p r : ℝ) :
    talentiRadialDeriv n p r =
      -(talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) := rfl

@[simp] theorem talentiRadialDeriv_zero (n : ℕ) {p : ℝ} (hp : 1 < p) :
    talentiRadialDeriv n p 0 = 0 := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  rw [talentiRadialDeriv_def, Real.zero_rpow (one_div_pos.mpr hp1).ne']
  simp

/-- The linearized radial stiffness weight `r^{n-1} |V'(r)|^{p-2}` on `(0, ∞)`. -/
def talentiRadialWeight (n : ℕ) (p r : ℝ) : ℝ :=
  r ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p r| ^ (p - 2)

/-- Unfolding lemma for `TauCeti.talentiRadialWeight`. -/
theorem talentiRadialWeight_def (n : ℕ) (p r : ℝ) :
    talentiRadialWeight n p r = r ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p r| ^ (p - 2) := rfl

/-- The linearized radial mass weight `S^{-p} r^{n-1} V(r)^{p* - 2}` on `(0, ∞)`. -/
def talentiRadialMassWeight (n : ℕ) (p r : ℝ) : ℝ :=
  sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
    talentiRadial n p r ^ (sobolevConjugate n p - 2)

/-- Unfolding lemma for `TauCeti.talentiRadialMassWeight`. -/
theorem talentiRadialMassWeight_def (n : ℕ) (p r : ℝ) :
    talentiRadialMassWeight n p r =
      sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
        talentiRadial n p r ^ (sobolevConjugate n p - 2) := rfl

/-- On any `y : EuclideanSpace ℝ (Fin n)`, `talentiProfile p y = talentiRadial n p ‖y‖`. -/
theorem talentiProfile_eq_talentiRadial {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    talentiProfile p y = talentiRadial n p ‖y‖ := rfl

private lemma radial_param_pos {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    0 < p ∧ (0 : ℝ) < n ∧ 0 < p - 1 ∧ 0 < (n : ℝ) - p ∧
      0 < talentiNormConst n p ∧ 0 < ((n : ℝ) - p) / (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  exact ⟨hp0, hp0.trans hpn, hp1, hnp, talentiNormConst_pos hp hpn, div_pos hnp hp1⟩

theorem talentiRadial_pos {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 ≤ r) :
    0 < talentiRadial n p r :=
  mul_pos (talentiNormConst_pos hp hpn) (talentiRaw_pos n p hr)

theorem talentiRadialDeriv_neg {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    talentiRadialDeriv n p r < 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hpos : 0 < 1 + r ^ (p / (p - 1)) := by positivity
  rw [talentiRadialDeriv_def]; linarith [show 0 < talentiNormConst n p *
    (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) by
      positivity]

theorem abs_talentiRadialDeriv_pos {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    0 < |talentiRadialDeriv n p r| :=
  abs_pos.mpr (talentiRadialDeriv_neg hp hpn hr).ne

theorem abs_talentiRadialDeriv_eq {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 ≤ r) :
    |talentiRadialDeriv n p r| =
      talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
        (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hnn : 0 ≤ talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * r ^ (1 / (p - 1)) *
      (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) := by positivity
  rw [talentiRadialDeriv_def, abs_neg, abs_of_nonneg hnn]

theorem talentiRadialWeight_pos {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    0 < talentiRadialWeight n p r :=
  mul_pos (Real.rpow_pos_of_pos hr _)
    (Real.rpow_pos_of_pos (abs_talentiRadialDeriv_pos hp hpn hr) _)

theorem talentiRadialMassWeight_pos {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    0 < talentiRadialMassWeight n p r := by
  have hS := sharpSobolevConst_pos hp hpn
  have hV := talentiRadial_pos hp hpn hr.le
  rw [talentiRadialMassWeight_def]; positivity

theorem continuousOn_talentiRadial (n : ℕ) (p : ℝ) :
    ContinuousOn (talentiRadial n p) (Ioi 0) := by
  have hbase : ContinuousOn (fun r : ℝ ↦ 1 + r ^ (p / (p - 1))) (Ioi 0) :=
    continuousOn_const.add (continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.ne')
  exact continuousOn_const.mul (hbase.rpow_const fun r hr ↦
    Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)).ne')

theorem continuousOn_talentiRadialDeriv (n : ℕ) (p : ℝ) :
    ContinuousOn (talentiRadialDeriv n p) (Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ (1 / (p - 1))) (Ioi 0) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.ne'
  have h2 : ContinuousOn (fun r : ℝ ↦ (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p)) (Ioi 0) :=
    (continuousOn_const.add
      (continuousOn_id.rpow_const fun r (hr : 0 < r) ↦ Or.inl hr.ne')).rpow_const
      fun r (hr : 0 < r) ↦
        Or.inl (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)).ne'
  exact ((continuousOn_const.mul h1).mul h2).neg

theorem continuousOn_talentiRadialWeight (n : ℕ) {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ContinuousOn (talentiRadialWeight n p) (Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.ne'
  have h2 : ContinuousOn (fun r : ℝ ↦ |talentiRadialDeriv n p r| ^ (p - 2)) (Ioi 0) :=
    (continuousOn_talentiRadialDeriv n p).abs.rpow_const fun r hr ↦
      Or.inl (abs_talentiRadialDeriv_pos hp hpn hr).ne'
  exact h1.mul h2

theorem continuousOn_talentiRadialMassWeight (n : ℕ) {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ContinuousOn (talentiRadialMassWeight n p) (Ioi 0) := by
  have h1 : ContinuousOn (fun r : ℝ ↦ r ^ ((n : ℝ) - 1)) (Ioi 0) :=
    continuousOn_id.rpow_const fun r hr ↦ Or.inl hr.ne'
  have h2 : ContinuousOn (fun r : ℝ ↦ talentiRadial n p r ^ (sobolevConjugate n p - 2)) (Ioi 0) :=
    (continuousOn_talentiRadial n p).rpow_const fun r hr ↦
      Or.inl (talentiRadial_pos hp hpn hr.le).ne'
  exact (continuousOn_const.mul h1).mul h2

/-- Pointwise derivative `HasDerivAt (talentiRadial n p) (talentiRadialDeriv n p r) r` (`r > 0`). -/
theorem hasDerivAt_talentiRadial {n : ℕ} {p r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    HasDerivAt (talentiRadial n p) (talentiRadialDeriv n p r) r := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp1 : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hpos : 0 < 1 + r ^ (p / (p - 1)) :=
    add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
  have hinner : HasDerivAt (fun s : ℝ ↦ 1 + s ^ (p / (p - 1)))
      ((p / (p - 1)) * r ^ (p / (p - 1) - 1)) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_add 1
  have houter : HasDerivAt (fun t : ℝ ↦ talentiNormConst n p * t ^ (-((n : ℝ) - p) / p))
      (talentiNormConst n p * (-((n : ℝ) - p) / p *
        (1 + r ^ (p / (p - 1))) ^ (-((n : ℝ) - p) / p - 1))) (1 + r ^ (p / (p - 1))) := by
    simpa [mul_comm] using (Real.hasDerivAt_rpow_const (p := -((n : ℝ) - p) / p)
      (Or.inl hpos.ne')).const_mul (talentiNormConst n p)
  refine (houter.comp r hinner).congr_deriv ?_
  rw [talentiRadialDeriv_def, show p / (p - 1) - 1 = 1 / (p - 1) by field_simp; ring,
    show -((n : ℝ) - p) / p - 1 = -(n : ℝ) / p by field_simp; ring]
  field_simp

/-- Constant identity `S^{-p} = n * ((n-p)/(p-1))^{p-1} * κ^{p - p*}` linking the sharp Sobolev
constant and the Talenti normalization constant. -/
theorem sharpSobolevConst_neg_rpow_eq {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    sharpSobolevConst n p ^ (-p) =
      (n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        talentiNormConst n p ^ (p - sobolevConjugate n p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hS : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hκ : 0 < talentiNormConst n p := talentiNormConst_pos hp hpn
  have hrel := sharpSobolevConst_rpow_mul_normConst_rpow hp hpn
  have hκp : talentiNormConst n p ^ p =
      talentiNormConst n p ^ (p - sobolevConjugate n p) *
        talentiNormConst n p ^ sobolevConjugate n p := by
    rw [← Real.rpow_add hκ]; ring_nf
  have hα_pos : 0 < ((n : ℝ) - p) / (p - 1) := div_pos hnp hp1
  have hαp : (((n : ℝ) - p) / (p - 1)) ^ p =
      (((n : ℝ) - p) / (p - 1)) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) := by
    rw [mul_comm, ← Real.rpow_add_one hα_pos.ne', sub_add_cancel]
  rw [Real.mul_rpow hκ.le hα_pos.le, hαp] at hrel
  have hSp : sharpSobolevConst n p ^ (-p) = (sharpSobolevConst n p ^ p)⁻¹ :=
    Real.rpow_neg hS.le p
  have hκs_pos : 0 < talentiNormConst n p ^ sobolevConjugate n p := Real.rpow_pos_of_pos hκ _
  rw [hSp, inv_eq_iff_eq_inv]
  have hcalc : sharpSobolevConst n p ^ p *
      ((n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
        talentiNormConst n p ^ (p - sobolevConjugate n p)) = 1 := by
    calc sharpSobolevConst n p ^ p *
          ((n : ℝ) * (((n : ℝ) - p) / (p - 1)) ^ (p - 1) *
            talentiNormConst n p ^ (p - sobolevConjugate n p))
        = sharpSobolevConst n p ^ p *
            (talentiNormConst n p ^ p * (((n : ℝ) - p) / (p - 1) *
              (((n : ℝ) - p) / (p - 1)) ^ (p - 1))) *
            ((n : ℝ) / (((n : ℝ) - p) / (p - 1))) *
            (talentiNormConst n p ^ sobolevConjugate n p)⁻¹ := by
          rw [hκp]; field_simp [hκs_pos.ne']
      _ = (((n : ℝ) - p) / ((n : ℝ) * (p - 1)) *
            talentiNormConst n p ^ sobolevConjugate n p) *
            ((n : ℝ) / (((n : ℝ) - p) / (p - 1))) *
            (talentiNormConst n p ^ sobolevConjugate n p)⁻¹ := by rw [hrel]
      _ = 1 := by field_simp [hn0.ne', hp1.ne', hnp.ne', hκs_pos.ne']
  exact eq_inv_of_mul_eq_one_left hcalc

/-- Explicit pointwise ratio of the angular weight `r^{-2} |V'|^{p-2}` to the mass weight
`S^{-p} V^{p* - 2}`:
`r^{-2} w(r) = ((p - 1) / (n * (n - p))) * ((1 + r^{p'})^2 / r^{p'}) * M(r)`. -/
theorem angular_weight_eq_mul_massWeight {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    r ^ (-2 : ℝ) * talentiRadialWeight n p r =
      ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
        ((1 + r ^ (p / (p - 1))) ^ 2 / r ^ (p / (p - 1))) *
        talentiRadialMassWeight n p r := by
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
  rw [talentiRadialWeight_def, talentiRadialMassWeight_def, abs_talentiRadialDeriv_eq hp hpn hr.le,
    talentiRadial_def, talentiRaw_def, sharpSobolevConst_neg_rpow_eq hp hpn]
  rw [Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hr.le _),
    Real.mul_rpow hκ.le hα_pos.le,
    Real.mul_rpow hκ.le (by positivity),
    ← Real.rpow_mul hr.le, ← Real.rpow_mul hpos.le, ← Real.rpow_mul hpos.le]
  have hκ_comb : talentiNormConst n p ^ (p - sobolevConjugate n p) *
      talentiNormConst n p ^ (sobolevConjugate n p - 2) = talentiNormConst n p ^ (p - 2) := by
    rw [← Real.rpow_add hκ]; congr 1; ring
  have hα_comb : α ^ (p - 1) = α * α ^ (p - 2) := by
    rw [mul_comm, ← Real.rpow_add_one hα_pos.ne']; congr 1; ring
  have hr_comb : r ^ (-2 : ℝ) * r ^ (1 / (p - 1) * (p - 2)) = (r ^ p')⁻¹ := by
    rw [← Real.rpow_add hr, ← Real.rpow_neg hr.le]; congr 1
    dsimp [p']; field_simp [hp1.ne']; ring
  have h1s_comb : (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 2)) =
      (1 + r ^ p') ^ 2 * (1 + r ^ p') ^ (-((n : ℝ) - p) / p * (sobolevConjugate n p - 2)) := by
    rw [← Real.rpow_natCast (1 + r ^ p') 2, ← Real.rpow_add hpos]
    congr 1; rw [sobolevConjugate_def]; push_cast; field_simp [hp0.ne', hnp.ne']; ring
  have hcoeff : ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) * (n : ℝ) * α = 1 := by
    dsimp [α]; field_simp [hn0.ne', hp1.ne', hnp.ne']
  change r ^ (-2 : ℝ) * (r ^ ((n : ℝ) - 1) *
      (talentiNormConst n p ^ (p - 2) * α ^ (p - 2) * r ^ (1 / (p - 1) * (p - 2)) *
        (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 2)))) =
    (p - 1) / ((n : ℝ) * ((n : ℝ) - p)) * ((1 + r ^ p') ^ 2 / r ^ p') *
      ((n : ℝ) * α ^ (p - 1) * talentiNormConst n p ^ (p - sobolevConjugate n p) *
        r ^ ((n : ℝ) - 1) * (talentiNormConst n p ^ (sobolevConjugate n p - 2) *
          (1 + r ^ p') ^ (-((n : ℝ) - p) / p * (sobolevConjugate n p - 2))))
  calc r ^ (-2 : ℝ) * (r ^ ((n : ℝ) - 1) *
        (talentiNormConst n p ^ (p - 2) * α ^ (p - 2) * r ^ (1 / (p - 1) * (p - 2)) *
          (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 2))))
      = r ^ ((n : ℝ) - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 2) *
          (r ^ (-2 : ℝ) * r ^ (1 / (p - 1) * (p - 2))) *
          (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 2)) := by ring
    _ = r ^ ((n : ℝ) - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 2) *
          (r ^ p')⁻¹ * ((1 + r ^ p') ^ 2 *
            (1 + r ^ p') ^ (-((n : ℝ) - p) / p * (sobolevConjugate n p - 2))) := by
        rw [hr_comb, h1s_comb]
    _ = (((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) * (n : ℝ) * α) *
          (((1 + r ^ p') ^ 2 / r ^ p') * (α ^ (p - 2) *
            (talentiNormConst n p ^ (p - sobolevConjugate n p) *
              talentiNormConst n p ^ (sobolevConjugate n p - 2)) *
            r ^ ((n : ℝ) - 1) *
            (1 + r ^ p') ^ (-((n : ℝ) - p) / p * (sobolevConjugate n p - 2)))) := by
        rw [hcoeff, hκ_comb, one_mul, div_eq_mul_inv]; ring
    _ = _ := by rw [hα_comb]; ring

/-- Lower bound on the angular weight in terms of the mass weight on `(0, ∞)`:
`4 * ((p - 1) / (n * (n - p))) * M(r) ≤ r^{-2} * w(r)`. -/
theorem angular_weight_ge_mul_massWeight {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) * talentiRadialMassWeight n p r ≤
      r ^ (-2 : ℝ) * talentiRadialWeight n p r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hn0 : (0 : ℝ) < n := hp0.trans hpn
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  have hM := talentiRadialMassWeight_pos hp hpn hr
  have hrp : 0 < r ^ (p / (p - 1)) := Real.rpow_pos_of_pos hr _
  have hamgm : 4 ≤ (1 + r ^ (p / (p - 1))) ^ 2 / r ^ (p / (p - 1)) := by
    rw [le_div_iff₀ hrp]; nlinarith [sq_nonneg (1 - r ^ (p / (p - 1)))]
  rw [angular_weight_eq_mul_massWeight hp hpn hr]
  have hmul : 4 * ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) ≤
      ((p - 1) / ((n : ℝ) * ((n : ℝ) - p))) *
        ((1 + r ^ (p / (p - 1))) ^ 2 / r ^ (p / (p - 1))) := by
    rw [mul_comm 4]
    exact mul_le_mul_of_nonneg_left hamgm (by positivity)
  exact mul_le_mul_of_nonneg_right hmul hM.le

end RadialDefs

/-! ### 2. Radial Euler–Lagrange ODE and linearized `ℓ = 1` ODE -/

section RadialODEs

/-- **Radial Euler–Lagrange ODE** for `V = talentiRadial n p` on `(0, ∞)`:
`d/dr [ r^{n-1} * |V'(r)|^{p-2} * V'(r) ] = - S^{-p} * r^{n-1} * V(r)^{p* - 1}`. -/
theorem talenti_radial_el_ode {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p s| ^ (p - 2) *
        talentiRadialDeriv n p s)
      (-(sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
        talentiRadial n p r ^ (sobolevConjugate n p - 1))) r := by
  obtain ⟨hp0, hn0, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  set C : ℝ := (talentiNormConst n p * α) ^ (p - 1)
  have hsimp : ∀ s ∈ Ioi (0 : ℝ),
      s ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s =
        -C * (s ^ (n : ℝ) * (1 + s ^ p') ^ (-(n : ℝ) * (p - 1) / p)) := fun s hs ↦ by
    have hV' := talentiRadialDeriv_neg hp hpn hs
    have habs : |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s =
        -(|talentiRadialDeriv n p s| ^ (p - 1)) := by
      calc |talentiRadialDeriv n p s| ^ (p - 2) * talentiRadialDeriv n p s
          = |talentiRadialDeriv n p s| ^ (p - 2) * (-|talentiRadialDeriv n p s|) := by
            rw [abs_of_neg hV', neg_neg]
        _ = -(|talentiRadialDeriv n p s| ^ (p - 2) * |talentiRadialDeriv n p s|) := mul_neg _ _
        _ = -(|talentiRadialDeriv n p s| ^ (p - 1)) := by
            rw [← Real.rpow_add_one (abs_pos.mpr hV'.ne).ne']; congr 2; ring
    rw [mul_assoc, habs, abs_talentiRadialDeriv_eq hp hpn hs.le]
    have h1 : (talentiNormConst n p * α * s ^ (1 / (p - 1)) *
        (1 + s ^ p') ^ (-(n : ℝ) / p)) ^ (p - 1) =
        C * s * (1 + s ^ p') ^ (-(n : ℝ) * (p - 1) / p) := by
      have h1s_pos : 0 < 1 + s ^ p' :=
        add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hs.le _)
      rw [Real.mul_rpow (mul_nonneg (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hs.le _))
          (Real.rpow_nonneg h1s_pos.le _),
        Real.mul_rpow (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hs.le _),
        ← Real.rpow_mul hs.le, ← Real.rpow_mul h1s_pos.le]
      have he1 : 1 / (p - 1) * (p - 1) = 1 := one_div_mul_cancel hp1.ne'
      have he2 : -(n : ℝ) / p * (p - 1) = -(n : ℝ) * (p - 1) / p := by ring
      rw [he1, Real.rpow_one, he2]
    rw [show talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * s ^ (1 / (p - 1)) *
        (1 + s ^ (p / (p - 1))) ^ (-(n : ℝ) / p) =
        talentiNormConst n p * α * s ^ (1 / (p - 1)) * (1 + s ^ p') ^ (-(n : ℝ) / p) by rfl]
    rw [h1]
    have hs_pow : s ^ ((n : ℝ) - 1) * s = s ^ (n : ℝ) := by
      rw [← Real.rpow_add_one hs.ne']; ring_nf
    calc s ^ ((n : ℝ) - 1) * -(C * s * (1 + s ^ p') ^ (-(n : ℝ) * (p - 1) / p))
        = -C * ((s ^ ((n : ℝ) - 1) * s) * (1 + s ^ p') ^ (-(n : ℝ) * (p - 1) / p)) := by ring
      _ = -C * (s ^ (n : ℝ) * (1 + s ^ p') ^ (-(n : ℝ) * (p - 1) / p)) := by rw [hs_pow]
  have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
  have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (n : ℝ)) ((n : ℝ) * r ^ ((n : ℝ) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have hd2_in : HasDerivAt (fun s : ℝ ↦ 1 + s ^ p') (p' * r ^ (p' - 1)) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_add 1
  have hd2_out : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) * (p - 1) / p))
      ((-(n : ℝ) * (p - 1) / p) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1)) (1 + r ^ p') :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hd2 := hd2_out.comp r hd2_in
  have hd_prod := (hd1.mul hd2).const_mul (-C)
  refine (hd_prod.congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) hsimp)).congr_deriv ?_
  have h1s_split : (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p) =
      (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1) * (1 + r ^ p') := by
    rw [← Real.rpow_add_one hpos.ne']; ring_nf
  have hr_split : r ^ (n : ℝ) * r ^ (p' - 1) = r ^ ((n : ℝ) - 1) * r ^ p' := by
    rw [← Real.rpow_add hr, ← Real.rpow_add hr]; congr 1; ring
  have hcoeff : (-(n : ℝ) * (p - 1) / p) * p' = -(n : ℝ) := by
    dsimp [p']; field_simp [hp0.ne', hp1.ne']
  have hexp : -(n : ℝ) * (p - 1) / p - 1 =
      -((n : ℝ) - p) / p * (sobolevConjugate n p - 1) := by
    rw [sobolevConjugate_def]; field_simp [hp0.ne', hnp.ne']; ring
  have hV_pow : talentiRadial n p r ^ (sobolevConjugate n p - 1) =
      talentiNormConst n p ^ (sobolevConjugate n p - 1) *
        (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1) := by
    rw [talentiRadial_def, talentiRaw_def, Real.mul_rpow hκ.le (by positivity),
      ← Real.rpow_mul hpos.le, hexp]
  have hS_eq := sharpSobolevConst_neg_rpow_eq hp hpn
  have hC_rel : C * (n : ℝ) =
      sharpSobolevConst n p ^ (-p) * talentiNormConst n p ^ (sobolevConjugate n p - 1) := by
    rw [hS_eq]
    have hκp_comb : talentiNormConst n p ^ (p - sobolevConjugate n p) *
        talentiNormConst n p ^ (sobolevConjugate n p - 1) =
        talentiNormConst n p ^ (p - 1) := by
      rw [← Real.rpow_add hκ]; congr 1; ring
    dsimp [C]; rw [Real.mul_rpow hκ.le hα_pos.le]
    calc talentiNormConst n p ^ (p - 1) * α ^ (p - 1) * (n : ℝ)
        = (n : ℝ) * α ^ (p - 1) * (talentiNormConst n p ^ (p - sobolevConjugate n p) *
            talentiNormConst n p ^ (sobolevConjugate n p - 1)) := by
          rw [hκp_comb]; ring
      _ = _ := by ring
  calc -C * (((n : ℝ) * r ^ ((n : ℝ) - 1)) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p) +
        r ^ (n : ℝ) * ((-(n : ℝ) * (p - 1) / p) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1) *
          (p' * r ^ (p' - 1))))
      = -C * ((n : ℝ) * r ^ ((n : ℝ) - 1) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1) *
          (1 + r ^ p') + ((-(n : ℝ) * (p - 1) / p) * p') * (r ^ (n : ℝ) * r ^ (p' - 1)) *
          (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1)) := by
        rw [h1s_split]; ring
    _ = -C * (n : ℝ) * r ^ ((n : ℝ) - 1) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 1) / p - 1) := by
        rw [hcoeff, hr_split]; ring
    _ = -(sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1)) := by
        rw [show -C * (n : ℝ) = -(C * (n : ℝ)) by ring, hC_rel, hV_pow]; ring

/-- Explicit derivative formula for `φ₁(r) := -talentiRadialDeriv n p r` on `(0, ∞)`. -/
def talentiDipoleDeriv (n : ℕ) (p r : ℝ) : ℝ :=
  talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * (1 / (p - 1)) *
      r ^ (1 / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) -
    talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ((n : ℝ) / (p - 1)) *
      r ^ (1 / (p - 1) + p / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1)

/-- Unfolding lemma for `TauCeti.talentiDipoleDeriv`. -/
theorem talentiDipoleDeriv_def (n : ℕ) (p r : ℝ) :
    talentiDipoleDeriv n p r =
      talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * (1 / (p - 1)) *
          r ^ (1 / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) -
        talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ((n : ℝ) / (p - 1)) *
          r ^ (1 / (p - 1) + p / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1) := rfl

/-- Pointwise derivative `HasDerivAt (fun s ↦ -V'(s)) (talentiDipoleDeriv n p r) r`. -/
theorem hasDerivAt_neg_talentiRadialDeriv {n : ℕ} {p r : ℝ}
    (hp : 1 < p) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ -talentiRadialDeriv n p s) (talentiDipoleDeriv n p r) r := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (1 / (p - 1))) ((1 / (p - 1)) * r ^ (1 / (p - 1) - 1)) r :=
    Real.hasDerivAt_rpow_const (Or.inl hr.ne')
  have h2_in : HasDerivAt (fun t : ℝ ↦ 1 + t ^ p') (p' * r ^ (p' - 1)) r :=
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_add 1
  have h2_out : HasDerivAt (fun u : ℝ ↦ u ^ (-(n : ℝ) / p))
      ((-(n : ℝ) / p) * (1 + r ^ p') ^ (-(n : ℝ) / p - 1)) (1 + r ^ p') :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have h2 := h2_out.comp r h2_in
  have hprod : HasDerivAt (fun s : ℝ ↦ -talentiRadialDeriv n p s)
      (talentiNormConst n p * α *
        (((1 / (p - 1)) * r ^ (1 / (p - 1) - 1)) * (1 + r ^ p') ^ (-(n : ℝ) / p) +
          r ^ (1 / (p - 1)) * ((-(n : ℝ) / p) * (1 + r ^ p') ^ (-(n : ℝ) / p - 1) *
            (p' * r ^ (p' - 1))))) r :=
    ((h1.mul h2).const_mul (talentiNormConst n p * α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t ↦ by
        simp only [talentiRadialDeriv, Pi.mul_apply, Function.comp_apply, neg_neg, α, p']; ring)
  refine hprod.congr_deriv ?_
  have hr_add : r ^ (1 / (p - 1)) * r ^ (p' - 1) = r ^ (1 / (p - 1) + p' - 1) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  dsimp [talentiDipoleDeriv, α, p']
  calc talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) *
        ((1 / (p - 1) * r ^ (1 / (p - 1) - 1)) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) +
          r ^ (1 / (p - 1)) * ((-(n : ℝ) / p * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1)) *
            (p / (p - 1) * r ^ (p / (p - 1) - 1))))
      = talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * (1 / (p - 1)) *
          r ^ (1 / (p - 1) - 1) * (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p) +
        talentiNormConst n p * (((n : ℝ) - p) / (p - 1)) * ((-(n : ℝ) / p) * (p / (p - 1))) *
          (r ^ (1 / (p - 1)) * r ^ (p / (p - 1) - 1)) *
          (1 + r ^ (p / (p - 1))) ^ (-(n : ℝ) / p - 1) := by ring
    _ = _ := by
        rw [show (-(n : ℝ) / p) * (p / (p - 1)) = -((n : ℝ) / (p - 1)) by
          field_simp [hp0.ne', hp1.ne'], hr_add]
        ring

/-- Exact flux identity on `(0, ∞)` connecting the radial EL equation to `φ₁ = -V'`:
`(p - 1) w(r) φ₁'(r) = S^{-p} r^{n-1} V^{p*-1} - (n - 1) r^{n-2} φ₁^{p-1}`. -/
theorem talenti_dipole_flux_eq {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    (p - 1) * talentiRadialWeight n p r * talentiDipoleDeriv n p r =
      sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1) -
        ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) * (-talentiRadialDeriv n p r) ^ (p - 1) := by
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have hφ_pos : ∀ s ∈ Ioi (0 : ℝ), 0 < -talentiRadialDeriv n p s := fun s hs ↦
    neg_pos.mpr (talentiRadialDeriv_neg hp hpn hs)
  have hd_el := (talenti_radial_el_ode hp hpn hr).neg
  have hrew : ∀ s ∈ Ioi (0 : ℝ),
      s ^ ((n : ℝ) - 1) * (-talentiRadialDeriv n p s) ^ (p - 1) =
        -(s ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p s| ^ (p - 2) *
          talentiRadialDeriv n p s) := fun s hs ↦ by
    have hneg := talentiRadialDeriv_neg hp hpn hs
    have hpos := hφ_pos s hs
    have habs : |talentiRadialDeriv n p s| = -talentiRadialDeriv n p s := abs_of_neg hneg
    have hmul : (-talentiRadialDeriv n p s) ^ (p - 2) * (-talentiRadialDeriv n p s) =
        (-talentiRadialDeriv n p s) ^ (p - 1) := by
      rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
    rw [habs, ← hmul]; ring
  have hd_lhs : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * (-talentiRadialDeriv n p s) ^ (p - 1))
      (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
        talentiRadial n p r ^ (sobolevConjugate n p - 1)) r := by
    have h1 := hd_el.congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ hrew s hs)
    simpa [neg_neg] using h1
  have hd_prod : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1) * (-talentiRadialDeriv n p s) ^ (p - 1))
      (((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) * (-talentiRadialDeriv n p r) ^ (p - 1) +
        (p - 1) * talentiRadialWeight n p r * talentiDipoleDeriv n p r) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1))
        (((n : ℝ) - 1) * r ^ ((n : ℝ) - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ (-talentiRadialDeriv n p s) ^ (p - 1))
        ((p - 1) * (-talentiRadialDeriv n p r) ^ ((p - 1) - 1) * talentiDipoleDeriv n p r) r :=
      ((hasDerivAt_neg_talentiRadialDeriv (n := n) hp hr).rpow_const
        (Or.inl (hφ_pos r hr).ne')).congr_deriv (by ring)
    refine (h1.mul h2).congr_deriv ?_
    rw [show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring, show p - 1 - 1 = p - 2 by ring,
      talentiRadialWeight_def, abs_of_neg (talentiRadialDeriv_neg hp hpn hr)]
    ring
  have heq := hd_lhs.unique hd_prod
  linarith

/-- **Linearized `ℓ = 1` dipole ODE** for `φ₁(r) := -V'(r)` on `(0, ∞)`:
`d/dr [ (p - 1) w(r) φ₁'(r) ] = (n - 1) r^{-2} w(r) φ₁(r) - (p* - 1) M(r) φ₁(r)`. -/
theorem talenti_radial_dipole_ode {n : ℕ} {p r : ℝ} (hp : 1 < p) (hpn : p < n) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ (p - 1) * talentiRadialWeight n p s * talentiDipoleDeriv n p s)
      (((n : ℝ) - 1) * r ^ (-2 : ℝ) * talentiRadialWeight n p r * (-talentiRadialDeriv n p r) -
        (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r *
          (-talentiRadialDeriv n p r)) r := by
  have hφ_pos : 0 < -talentiRadialDeriv n p r := neg_pos.mpr (talentiRadialDeriv_neg hp hpn hr)
  have hV_pos : 0 < talentiRadial n p r := talentiRadial_pos hp hpn hr.le
  -- Differentiate `S^{-p} s^{n-1} V(s)^{p*-1} - (n - 1) s^{n-2} φ₁(s)^{p-1}` directly!
  have hd_t1 : HasDerivAt
      (fun s : ℝ ↦ sharpSobolevConst n p ^ (-p) * s ^ ((n : ℝ) - 1) *
        talentiRadial n p s ^ (sobolevConjugate n p - 1))
      (sharpSobolevConst n p ^ (-p) * ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1) -
        (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r *
          (-talentiRadialDeriv n p r)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 1))
        (((n : ℝ) - 1) * r ^ ((n : ℝ) - 1 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ talentiRadial n p s ^ (sobolevConjugate n p - 1))
        ((sobolevConjugate n p - 1) * talentiRadial n p r ^ ((sobolevConjugate n p - 1) - 1) *
          talentiRadialDeriv n p r) r :=
      ((hasDerivAt_talentiRadial (n := n) hp hr).rpow_const
        (Or.inl hV_pos.ne')).congr_deriv (by ring)
    refine (((h1.mul h2).const_mul (sharpSobolevConst n p ^ (-p))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv ?_
    rw [show (n : ℝ) - 1 - 1 = (n : ℝ) - 2 by ring,
      show sobolevConjugate n p - 1 - 1 = sobolevConjugate n p - 2 by ring,
      talentiRadialMassWeight_def]
    ring
  have hd_t2 : HasDerivAt
      (fun s : ℝ ↦ ((n : ℝ) - 1) * s ^ ((n : ℝ) - 2) * (-talentiRadialDeriv n p s) ^ (p - 1))
      (((n : ℝ) - 1) * ((n : ℝ) - 2) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1) +
        ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) * ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) *
          talentiDipoleDeriv n p r)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ ((n : ℝ) - 2))
        (((n : ℝ) - 2) * r ^ ((n : ℝ) - 2 - 1)) r :=
      Real.hasDerivAt_rpow_const (Or.inl hr.ne')
    have h2 : HasDerivAt (fun s : ℝ ↦ (-talentiRadialDeriv n p s) ^ (p - 1))
        ((p - 1) * (-talentiRadialDeriv n p r) ^ ((p - 1) - 1) * talentiDipoleDeriv n p r) r :=
      ((hasDerivAt_neg_talentiRadialDeriv (n := n) hp hr).rpow_const
        (Or.inl hφ_pos.ne')).congr_deriv (by ring)
    refine (((h1.mul h2).const_mul ((n : ℝ) - 1)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; ring)).congr_deriv ?_
    rw [show (n : ℝ) - 2 - 1 = (n : ℝ) - 3 by ring, show p - 1 - 1 = p - 2 by ring]; ring
  have hsub := (hd_t1.sub hd_t2).congr_of_eventuallyEq
    (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun s hs ↦ by
      simp only [Pi.sub_apply]; exact talenti_dipole_flux_eq hp hpn hs)
  refine hsub.congr_deriv ?_
  have hflux := talenti_dipole_flux_eq hp hpn hr
  have hr_m1 : r ^ ((n : ℝ) - 2) * r = r ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  have hr_m2 : r ^ ((n : ℝ) - 3) * r = r ^ ((n : ℝ) - 2) := by
    rw [← Real.rpow_add_one hr.ne']; ring_nf
  have hr_m2b : r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1) = r ^ ((n : ℝ) - 3) := by
    rw [← Real.rpow_add hr]; congr 1; ring
  have hφ_pow : (-talentiRadialDeriv n p r) ^ (p - 2) * (-talentiRadialDeriv n p r) =
      (-talentiRadialDeriv n p r) ^ (p - 1) := by
    rw [← Real.rpow_add_one hφ_pos.ne']; congr 1; ring
  have hflux_div : r ^ ((n : ℝ) - 2) * ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) *
        talentiDipoleDeriv n p r) =
      sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 2) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1) -
        ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1) := by
    have hmul : r * (r ^ ((n : ℝ) - 2) * ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) *
          talentiDipoleDeriv n p r)) =
        r * (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 2) *
            talentiRadial n p r ^ (sobolevConjugate n p - 1) -
          ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1)) := by
      have h1 : r * (r ^ ((n : ℝ) - 2) * ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) *
            talentiDipoleDeriv n p r)) =
          (p - 1) * talentiRadialWeight n p r * talentiDipoleDeriv n p r := by
        rw [talentiRadialWeight_def, abs_of_neg (talentiRadialDeriv_neg hp hpn hr)]
        calc r * (r ^ ((n : ℝ) - 2) * ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) *
              talentiDipoleDeriv n p r))
            = (p - 1) * ((r ^ ((n : ℝ) - 2) * r) * (-talentiRadialDeriv n p r) ^ (p - 2)) *
                talentiDipoleDeriv n p r := by ring
          _ = _ := by rw [hr_m1]
      rw [h1, hflux]
      calc sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
              talentiRadial n p r ^ (sobolevConjugate n p - 1) -
            ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) * (-talentiRadialDeriv n p r) ^ (p - 1)
          = sharpSobolevConst n p ^ (-p) * (r ^ ((n : ℝ) - 2) * r) *
              talentiRadial n p r ^ (sobolevConjugate n p - 1) -
            ((n : ℝ) - 1) * (r ^ ((n : ℝ) - 3) * r) * (-talentiRadialDeriv n p r) ^ (p - 1) := by
            rw [hr_m1, hr_m2]
        _ = _ := by ring
    exact mul_left_cancel₀ hr.ne' hmul
  rw [talentiRadialWeight_def, abs_of_neg (talentiRadialDeriv_neg hp hpn hr)]
  have hflux_mul : ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) *
        ((p - 1) * (-talentiRadialDeriv n p r) ^ (p - 2) * talentiDipoleDeriv n p r) =
      ((n : ℝ) - 1) * (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 2) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1) -
        ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1)) := by
    rw [mul_assoc ((n : ℝ) - 1), hflux_div]
  rw [hflux_mul]
  calc sharpSobolevConst n p ^ (-p) * ((n : ℝ) - 1) * r ^ ((n : ℝ) - 2) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1) -
        (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r * (-talentiRadialDeriv n p r) -
        (((n : ℝ) - 1) * ((n : ℝ) - 2) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1) +
          ((n : ℝ) - 1) * (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 2) *
              talentiRadial n p r ^ (sobolevConjugate n p - 1) -
            ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1)))
      = ((n : ℝ) - 1) * r ^ ((n : ℝ) - 3) * (-talentiRadialDeriv n p r) ^ (p - 1) -
          (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r *
            (-talentiRadialDeriv n p r) := by
        ring
    _ = ((n : ℝ) - 1) * (r ^ (-2 : ℝ) * r ^ ((n : ℝ) - 1)) *
          ((-talentiRadialDeriv n p r) ^ (p - 2) * (-talentiRadialDeriv n p r)) -
        (sobolevConjugate n p - 1) * talentiRadialMassWeight n p r *
          (-talentiRadialDeriv n p r) := by
        rw [hr_m2b, hφ_pow]
    _ = _ := by ring

end RadialODEs

/-! ### 3. Boundary-vanishing Picone ground-state inequalities on `(0, ∞)` -/

section PiconeFactorization

/-- Tail decay bound: if `f` is `C¹` on `(0, ∞)` with `f(r) → 0` as `r → ∞` and
`∫_{(0, ∞)} talentiRadialWeight n p r * f'(r)^2 dr < ∞`, then
`r^{(n - p) / (p - 1)} * f(r)^2 → 0` as `r → ∞`. -/
theorem tendsto_rpow_mul_sq_atTop_zero {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0)) :
    Tendsto (fun r : ℝ ↦ r ^ (((n : ℝ) - p) / (p - 1)) * f r ^ 2) atTop (𝓝 0) := by
  obtain ⟨hp0, -, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  set γ : ℝ := 1 + α
  -- For `s ≥ 1`, `talentiRadialWeight n p s ≥ c_w * s ^ γ` where `γ = 1 + (n-p)/(p-1) > 1`.
  set c_w : ℝ := (talentiNormConst n p * α) ^ (p - 2) *
    min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p))
  have hcw_pos : 0 < c_w := by positivity
  have hw_lower : ∀ s : ℝ, 1 ≤ s → c_w * s ^ γ ≤ talentiRadialWeight n p s := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le hs
    have hsp_ge1 : 1 ≤ s ^ p' := Real.one_le_rpow hs (by positivity)
    have h1s_le : 1 + s ^ p' ≤ 2 * s ^ p' := by linarith
    have h1s_ge : s ^ p' ≤ 1 + s ^ p' := by linarith
    have hpos : 0 < 1 + s ^ p' := by positivity
    rw [talentiRadialWeight_def, abs_talentiRadialDeriv_eq hp hpn hs0.le]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (Real.rpow_nonneg hs0.le _),
      ← Real.rpow_mul hs0.le, ← Real.rpow_mul hpos.le]
    have hexp_eq : -(n : ℝ) / p * (p - 2) = -(n : ℝ) * (p - 2) / p := by ring
    have hpow_comb : min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p)) *
        s ^ (-(n : ℝ) * (p - 2) / (p - 1)) ≤ (1 + s ^ p') ^ (-(n : ℝ) / p * (p - 2)) := by
      rw [hexp_eq]
      rcases le_total 0 (p - 2) with hp2 | hp2
      · have hs_eq : (2 * s ^ p') ^ (-(n : ℝ) * (p - 2) / p) =
            (2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p) * s ^ (-(n : ℝ) * (p - 2) / (p - 1)) := by
          rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hs0.le _), ← Real.rpow_mul hs0.le]
          congr 2; dsimp [p']; field_simp [hp0.ne', hp1.ne']
        calc min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p)) * s ^ (-(n : ℝ) * (p - 2) / (p - 1))
            ≤ (2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p) * s ^ (-(n : ℝ) * (p - 2) / (p - 1)) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg hs0.le _)
          _ = (2 * s ^ p') ^ (-(n : ℝ) * (p - 2) / p) := hs_eq.symm
          _ ≤ (1 + s ^ p') ^ (-(n : ℝ) * (p - 2) / p) :=
              Real.rpow_le_rpow_of_nonpos hpos h1s_le (by
                have hnn : 0 ≤ (n : ℝ) * (p - 2) / p := by positivity
                have heq : -(n : ℝ) * (p - 2) / p = -((n : ℝ) * (p - 2) / p) := by ring
                linarith)
      · have hs_eq : (s ^ p') ^ (-(n : ℝ) * (p - 2) / p) =
            s ^ (-(n : ℝ) * (p - 2) / (p - 1)) := by
          rw [← Real.rpow_mul hs0.le]; congr 1; dsimp [p']; field_simp [hp0.ne', hp1.ne']
        calc min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p)) * s ^ (-(n : ℝ) * (p - 2) / (p - 1))
            ≤ 1 * s ^ (-(n : ℝ) * (p - 2) / (p - 1)) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hs0.le _)
          _ = (s ^ p') ^ (-(n : ℝ) * (p - 2) / p) := by rw [one_mul, hs_eq]
          _ ≤ (1 + s ^ p') ^ (-(n : ℝ) * (p - 2) / p) :=
              Real.rpow_le_rpow (Real.rpow_nonneg hs0.le _) h1s_ge (by
                have heq : -(n : ℝ) * (p - 2) / p = (n : ℝ) * (2 - p) / p := by ring
                have h2p : 0 ≤ 2 - p := by linarith
                rw [heq]; positivity)
    have hs_exp : s ^ ((n : ℝ) - 1) * s ^ (1 / (p - 1) * (p - 2)) *
        s ^ (-(n : ℝ) * (p - 2) / (p - 1)) = s ^ γ := by
      rw [← Real.rpow_add hs0, ← Real.rpow_add hs0]; congr 1
      dsimp [γ, α]; field_simp [hp1.ne']; ring
    have hcoeff_nn : 0 ≤ s ^ ((n : ℝ) - 1) * ((talentiNormConst n p * α) ^ (p - 2) *
        s ^ (1 / (p - 1) * (p - 2))) := by positivity
    calc c_w * s ^ γ
        = (talentiNormConst n p * α) ^ (p - 2) *
            min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p)) *
            (s ^ ((n : ℝ) - 1) * s ^ (1 / (p - 1) * (p - 2)) *
              s ^ (-(n : ℝ) * (p - 2) / (p - 1))) := by rw [hs_exp]
      _ = s ^ ((n : ℝ) - 1) * ((talentiNormConst n p * α) ^ (p - 2) *
            s ^ (1 / (p - 1) * (p - 2))) *
            (min 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p)) *
              s ^ (-(n : ℝ) * (p - 2) / (p - 1))) := by ring
      _ ≤ s ^ ((n : ℝ) - 1) * ((talentiNormConst n p * α) ^ (p - 2) *
            s ^ (1 / (p - 1) * (p - 2))) *
            (1 + s ^ p') ^ (-(n : ℝ) / p * (p - 2)) :=
          mul_le_mul_of_nonneg_left hpow_comb hcoeff_nn
      _ = s ^ ((n : ℝ) - 1) * ((talentiNormConst n p * α) ^ (p - 2) *
            s ^ (1 / (p - 1) * (p - 2)) * (1 + s ^ p') ^ (-(n : ℝ) / p * (p - 2))) := by ring
  -- Bound `f(r)^2` for `r ≥ 1` via Cauchy–Schwarz on `f(r) = -∫_r^∞ f'(s) ds`.
  have hQ_tail : Tendsto (fun r : ℝ ↦ ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2)
      atTop (𝓝 0) := by
    have hsub := hQ.mono_set (Ioi_subset_Ioi (zero_le_one : (0 : ℝ) ≤ 1))
    have h0 := tendsto_setIntegral_of_antitone
      (μ := volume) (f := fun s : ℝ ↦ talentiRadialWeight n p s * f' s ^ 2)
      (fun r ↦ measurableSet_Ioi) (fun r₁ r₂ h ↦ Ioi_subset_Ioi h)
      ⟨1, hsub⟩
    have hemp : (⋂ r : ℝ, Ioi r) = ∅ := by
      ext x; simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false, not_forall, not_lt]
      exact ⟨x, le_rfl⟩
    rw [hemp, setIntegral_empty] at h0
    exact h0
  have hbound : ∀ r : ℝ, 1 ≤ r →
      r ^ α * f r ^ 2 ≤ (c_w * α)⁻¹ * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
    intro r hr1
    have hr0 : 0 < r := zero_lt_one.trans_le hr1
    have hinv_int : IntegrableOn (fun s : ℝ ↦ s ^ (-γ)) (Ioi r) :=
      integrableOn_Ioi_rpow_of_lt (by dsimp [γ]; linarith) hr0
    have hQ_r : IntegrableOn (fun s : ℝ ↦ talentiRadialWeight n p s * f' s ^ 2) (Ioi r) :=
      hQ.mono_set (Ioi_subset_Ioi hr0.le)
    have hinv_val : ∫ s in Ioi r, s ^ (-γ) = r ^ (-α) / α := by
      rw [integral_Ioi_rpow_of_lt (by dsimp [γ]; linarith) hr0]
      have h1 : -γ + 1 = -α := by dsimp [γ]; ring
      rw [h1]; field_simp [hα_pos.ne']
    -- For every `R ≥ r`, `(f R - f r)^2 ≤ (c_w * α)⁻¹ * r^(-α) * ∫_{Ioi r} w * f'^2`.
    have hdiff_le : ∀ R : ℝ, r ≤ R →
        (f R - f r) ^ 2 ≤
          (c_w * α)⁻¹ * r ^ (-α) * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
      intro R hR
      have hIcc_sub : Icc r R ⊆ Ioi (0 : ℝ) := fun s hs ↦ hr0.trans_le hs.1
      have hftc : ∫ s in r..R, f' s = f R - f r :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ hf s (hIcc_sub (by rwa [uIcc_of_le hR] at hs)))
          ((hf'_cont.mono hIcc_sub).intervalIntegrable_of_Icc hR)
      rw [intervalIntegral.integral_of_le hR, integral_Ioc_eq_integral_Ioo] at hftc
      have hw_cont_Icc : ContinuousOn (talentiRadialWeight n p) (Icc r R) :=
        (continuousOn_talentiRadialWeight n hp hpn).mono hIcc_sub
      have hw_inv_cont_Icc : ContinuousOn (fun s : ℝ ↦ (talentiRadialWeight n p s)⁻¹) (Icc r R) :=
        hw_cont_Icc.inv₀ fun s hs ↦ (talentiRadialWeight_pos hp hpn (hIcc_sub hs)).ne'
      have hcs := sq_setIntegral_weighted_le measurableSet_Ioo
        (w := talentiRadialWeight n p)
        (f := fun s ↦ (talentiRadialWeight n p s)⁻¹) (g := f')
        (fun s hs ↦ (talentiRadialWeight_pos hp hpn (hr0.trans hs.1)).le)
        ((hw_cont_Icc.mul (hw_inv_cont_Icc.pow 2)).integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (hQ_r.mono_set Ioo_subset_Ioi_self)
        (((hw_cont_Icc.mul hw_inv_cont_Icc).mul (hf'_cont.mono hIcc_sub)).integrableOn_Icc.mono_set
          Ioo_subset_Icc_self)
      have hlhs_eq : ∫ s in Ioo r R,
          talentiRadialWeight n p s * (talentiRadialWeight n p s)⁻¹ * f' s = f R - f r := by
        rw [← hftc]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          rw [mul_inv_cancel₀ (talentiRadialWeight_pos hp hpn (hr0.trans hs.1)).ne', one_mul]
      have hinv_le : ∫ s in Ioo r R,
          talentiRadialWeight n p s * ((talentiRadialWeight n p s)⁻¹) ^ 2 ≤
          c_w⁻¹ * ∫ s in Ioi r, s ^ (-γ) := by
        have hpt : ∀ s ∈ Ioo r R,
            talentiRadialWeight n p s * ((talentiRadialWeight n p s)⁻¹) ^ 2 ≤
              c_w⁻¹ * s ^ (-γ) := fun s hs ↦ by
          have hs1 : 1 ≤ s := hr1.trans hs.1.le
          have hs0 : 0 < s := zero_lt_one.trans_le hs1
          have hw_pos := talentiRadialWeight_pos hp hpn hs0
          have hw := hw_lower s hs1
          have hsimp : talentiRadialWeight n p s * ((talentiRadialWeight n p s)⁻¹) ^ 2 =
              (talentiRadialWeight n p s)⁻¹ := by field_simp [hw_pos.ne']
          have hinv_s : (c_w * s ^ γ)⁻¹ = c_w⁻¹ * s ^ (-γ) := by
            rw [mul_inv, Real.rpow_neg hs0.le]
          rw [hsimp, ← hinv_s]
          exact inv_anti₀ (mul_pos hcw_pos (Real.rpow_pos_of_pos hs0 _)) hw
        have hstep1 : ∫ s in Ioo r R,
            talentiRadialWeight n p s * ((talentiRadialWeight n p s)⁻¹) ^ 2 ≤
            ∫ s in Ioo r R, c_w⁻¹ * s ^ (-γ) :=
          setIntegral_mono_on
            ((hw_cont_Icc.mul (hw_inv_cont_Icc.pow 2)).integrableOn_Icc.mono_set
              Ioo_subset_Icc_self)
            ((hinv_int.mono_set Ioo_subset_Ioi_self).const_mul c_w⁻¹)
            measurableSet_Ioo hpt
        have hstep2 : ∫ s in Ioo r R, c_w⁻¹ * s ^ (-γ) ≤
            c_w⁻¹ * ∫ s in Ioi r, s ^ (-γ) := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hinv_int
              (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
                Real.rpow_nonneg (hr0.trans hs).le _)
              (Eventually.of_forall Ioo_subset_Ioi_self))
            (inv_nonneg.mpr hcw_pos.le)
        exact hstep1.trans hstep2
      have hQ_le : ∫ s in Ioo r R, talentiRadialWeight n p s * f' s ^ 2 ≤
          ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 :=
        setIntegral_mono_set hQ_r
          (ae_restrict_of_forall_mem measurableSet_Ioi fun s hs ↦
            mul_nonneg (talentiRadialWeight_pos hp hpn (hr0.trans hs)).le (sq_nonneg _))
          (Eventually.of_forall Ioo_subset_Ioi_self)
      rw [hlhs_eq] at hcs
      have hnn_Q : 0 ≤ ∫ s in Ioo r R, talentiRadialWeight n p s * f' s ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun s hs ↦
          mul_nonneg (talentiRadialWeight_pos hp hpn (hr0.trans hs.1)).le (sq_nonneg _)
      have hnn_inv : 0 ≤ c_w⁻¹ * ∫ s in Ioi r, s ^ (-γ) :=
        mul_nonneg (inv_nonneg.mpr hcw_pos.le)
          (setIntegral_nonneg measurableSet_Ioi fun s hs ↦
            Real.rpow_nonneg (hr0.trans hs).le _)
      calc (f R - f r) ^ 2
          ≤ (∫ s in Ioo r R, talentiRadialWeight n p s * ((talentiRadialWeight n p s)⁻¹) ^ 2) *
              (∫ s in Ioo r R, talentiRadialWeight n p s * f' s ^ 2) := hcs
        _ ≤ (c_w⁻¹ * ∫ s in Ioi r, s ^ (-γ)) *
              (∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2) :=
            mul_le_mul hinv_le hQ_le hnn_Q hnn_inv
        _ = (c_w⁻¹ * (r ^ (-α) / α)) * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
            rw [hinv_val]
        _ = (c_w * α)⁻¹ * r ^ (-α) * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
            rw [div_eq_mul_inv]
            calc c_w⁻¹ * (r ^ (-α) * α⁻¹) * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2
                = (α⁻¹ * c_w⁻¹) * r ^ (-α) *
                    ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by ring
              _ = _ := by rw [← mul_inv_rev c_w α]
    have hfr_sq : f r ^ 2 ≤
        (c_w * α)⁻¹ * r ^ (-α) * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
      have hlim : Tendsto (fun R : ℝ ↦ (f R - f r) ^ 2) atTop (𝓝 ((0 - f r) ^ 2)) :=
        (hf_zero.sub tendsto_const_nhds).pow 2
      have hle := le_of_tendsto hlim (eventually_ge_atTop r |>.mono hdiff_le)
      simpa using hle
    have hrα_mul : r ^ α * r ^ (-α) = 1 := by
      rw [← Real.rpow_add hr0, add_neg_cancel, Real.rpow_zero]
    calc r ^ α * f r ^ 2
        ≤ r ^ α * ((c_w * α)⁻¹ * r ^ (-α) *
            ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2) :=
          mul_le_mul_of_nonneg_left hfr_sq (Real.rpow_nonneg hr0.le _)
      _ = (c_w * α)⁻¹ * (r ^ α * r ^ (-α)) *
            ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by ring
      _ = (c_w * α)⁻¹ * ∫ s in Ioi r, talentiRadialWeight n p s * f' s ^ 2 := by
          rw [hrα_mul, mul_one]
  refine squeeze_zero'
    (eventually_ge_atTop (1 : ℝ) |>.mono fun r hr ↦
      mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hr) _) (sq_nonneg _))
    (eventually_ge_atTop (1 : ℝ) |>.mono hbound)
    (by simpa [mul_zero] using hQ_tail.const_mul (c_w * α)⁻¹)

/-- **Sector `ℓ = 0` Picone / ground-state factorization** on `(0, ∞)`:
for `V(r) = talentiRadial n p r` and `f` `C¹` on `(0, ∞)` bounded near `0` and vanishing at `∞`,
the nonnegative quantity `(p - 1) * talentiRadialWeight n p r * (f'(r) - (V'(r)/V(r)) f(r))^2` is
integrable on `(0, ∞)` and bounded above by `Q₀(f) - (p - 1) * R(f)`. -/
theorem picone_sector_zero {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt f (f' r) r)
    (hf'_cont : ContinuousOn f' (Ioi 0))
    (hf_bdd : ∃ C : ℝ, ∀ r ∈ Ioo (0 : ℝ) 1, |f r| ≤ C)
    (hf_zero : Tendsto f atTop (𝓝 0))
    (hQ : IntegrableOn (fun r ↦ talentiRadialWeight n p r * f' r ^ 2) (Ioi 0))
    (hM : IntegrableOn (fun r ↦ talentiRadialMassWeight n p r * f r ^ 2) (Ioi 0)) :
    let q : ℝ → ℝ := fun r ↦ (p - 1) * talentiRadialWeight n p r *
      (f' r - (talentiRadialDeriv n p r / talentiRadial n p r) * f r) ^ 2
    IntegrableOn q (Ioi 0) ∧
      ∫ r in Ioi (0 : ℝ), q r ≤
        (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) -
          (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialMassWeight n p r * f r ^ 2) := by
  intro q
  obtain ⟨hp0, -, hp1, hnp, hκ, hα_pos⟩ := radial_param_pos hp hpn
  set α : ℝ := ((n : ℝ) - p) / (p - 1)
  set p' : ℝ := p / (p - 1)
  have hf_cont : ContinuousOn f (Ioi 0) := fun r hr ↦
    (hf r hr).continuousAt.continuousWithinAt
  -- Boundary term `B(r) = (p - 1) * talentiRadialWeight n p r * (V'(r) / V(r)) * f(r)^2`.
  set B : ℝ → ℝ := fun r ↦ (p - 1) * talentiRadialWeight n p r *
    (talentiRadialDeriv n p r / talentiRadial n p r) * f r ^ 2
  have hB_nonpos : ∀ r ∈ Ioi (0 : ℝ), B r ≤ 0 := fun r hr ↦ by
    have hV' := talentiRadialDeriv_neg hp hpn hr
    have hV := talentiRadial_pos hp hpn hr.le
    have hw := talentiRadialWeight_pos hp hpn hr
    have hdiv : talentiRadialDeriv n p r / talentiRadial n p r < 0 := div_neg_of_neg_of_pos hV' hV
    have h1 : (p - 1) * talentiRadialWeight n p r *
        (talentiRadialDeriv n p r / talentiRadial n p r) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp1.le hw.le) hdiv.le
    exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
  -- Differentiate `B` using `talenti_radial_el_ode`.
  have hB_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt B
      ((p - 1) * talentiRadialWeight n p r * f' r ^ 2 -
        (p - 1) * talentiRadialMassWeight n p r * f r ^ 2 - q r) r := fun r hr ↦ by
    have hV := talentiRadial_pos hp hpn hr.le
    have hd_flux := (talenti_radial_el_ode hp hpn hr).const_mul (p - 1)
    have hd_f2 : HasDerivAt (fun s : ℝ ↦ f s ^ 2) (2 * f r * f' r) r :=
      (((hf r hr).mul (hf r hr)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ sq (f s))).congr_deriv (by ring)
    have hd_quot : HasDerivAt (fun s : ℝ ↦ f s ^ 2 / talentiRadial n p s)
        ((2 * f r * f' r * talentiRadial n p r - f r ^ 2 * talentiRadialDeriv n p r) /
          talentiRadial n p r ^ 2) r :=
      hd_f2.div (hasDerivAt_talentiRadial hp hr) hV.ne'
    have hB_eq : ∀ s : ℝ,
        B s = ((p - 1) * (s ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p s| ^ (p - 2) *
          talentiRadialDeriv n p s)) * (f s ^ 2 / talentiRadial n p s) := fun s ↦ by
      dsimp [B]; rw [talentiRadialWeight_def]; ring
    refine ((hd_flux.mul hd_quot).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by
        simp only [Pi.mul_apply]; exact hB_eq s)).congr_deriv ?_
    have hVpow : talentiRadial n p r ^ (sobolevConjugate n p - 1) / talentiRadial n p r =
        talentiRadial n p r ^ (sobolevConjugate n p - 2) := by
      rw [div_eq_iff hV.ne', ← Real.rpow_add_one hV.ne']; congr 1; ring
    dsimp [q]
    rw [talentiRadialWeight_def, talentiRadialMassWeight_def]
    have hterm1 : (p - 1) * -(sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
          talentiRadial n p r ^ (sobolevConjugate n p - 1)) * (f r ^ 2 / talentiRadial n p r) =
        -(p - 1) * (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
          talentiRadial n p r ^ (sobolevConjugate n p - 2)) * f r ^ 2 := by
      calc (p - 1) * -(sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
              talentiRadial n p r ^ (sobolevConjugate n p - 1)) * (f r ^ 2 / talentiRadial n p r)
          = -(p - 1) * (sharpSobolevConst n p ^ (-p) * r ^ ((n : ℝ) - 1) *
              (talentiRadial n p r ^ (sobolevConjugate n p - 1) / talentiRadial n p r)) *
              f r ^ 2 := by ring
        _ = _ := by rw [hVpow]
    rw [hterm1]
    field_simp [hV.ne']; ring
  -- Continuity of `q` on `(0, ∞)`.
  have hq_cont : ContinuousOn q (Ioi 0) := by
    have hratio : ContinuousOn (fun r ↦ talentiRadialDeriv n p r / talentiRadial n p r) (Ioi 0) :=
      (continuousOn_talentiRadialDeriv n p).div (continuousOn_talentiRadial n p)
        fun r hr ↦ (talentiRadial_pos hp hpn hr.le).ne'
    exact (continuousOn_const.mul (continuousOn_talentiRadialWeight n hp hpn)).mul
      ((hf'_cont.sub (hratio.mul hf_cont)).pow 2)
  have hB_cont : ContinuousOn B (Ioi 0) := fun r hr ↦
    (hB_deriv r hr).continuousAt.continuousWithinAt
  -- Exact interval Picone identity on `[ε, R]` for `0 < ε ≤ R`.
  have hpicone_Ioo : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      ∫ r in Ioo ε R, q r =
        (p - 1) * (∫ r in Ioo ε R, talentiRadialWeight n p r * f' r ^ 2) -
          (p - 1) * (∫ r in Ioo ε R, talentiRadialMassWeight n p r * f r ^ 2) -
          (B R - B ε) := by
    intro ε R hε hεR
    have hsub : Icc ε R ⊆ Ioi (0 : ℝ) := fun r hr ↦ hε.trans_le hr.1
    have hcont1 : ContinuousOn (fun r ↦ (p - 1) * talentiRadialWeight n p r * f' r ^ 2) (Icc ε R) :=
      (continuousOn_const.mul ((continuousOn_talentiRadialWeight n hp hpn).mono hsub)).mul
        ((hf'_cont.mono hsub).pow 2)
    have hcont2 : ContinuousOn
        (fun r ↦ (p - 1) * talentiRadialMassWeight n p r * f r ^ 2) (Icc ε R) :=
      (continuousOn_const.mul ((continuousOn_talentiRadialMassWeight n hp hpn).mono hsub)).mul
        ((hf_cont.mono hsub).pow 2)
    have hcontq : ContinuousOn q (Icc ε R) := hq_cont.mono hsub
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεR (hB_cont.mono hsub)
      (fun r hr ↦ hB_deriv r (hsub ⟨hr.1.le, hr.2.le⟩))
      (((hcont1.sub hcont2).sub hcontq).intervalIntegrable_of_Icc (μ := volume) hεR)
    have hi1 := hcont1.intervalIntegrable_of_Icc (μ := volume) hεR
    have hi2 := hcont2.intervalIntegrable_of_Icc (μ := volume) hεR
    have hiq := hcontq.intervalIntegrable_of_Icc (μ := volume) hεR
    rw [intervalIntegral.integral_sub (hi1.sub hi2) hiq,
      intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hεR,
      intervalIntegral.integral_of_le hεR,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo] at hftc
    have hc1 : ∫ r in Ioo ε R, (p - 1) * talentiRadialWeight n p r * f' r ^ 2 =
        (p - 1) * ∫ r in Ioo ε R, talentiRadialWeight n p r * f' r ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    have hc2 : ∫ r in Ioo ε R, (p - 1) * talentiRadialMassWeight n p r * f r ^ 2 =
        (p - 1) * ∫ r in Ioo ε R, talentiRadialMassWeight n p r * f r ^ 2 := by
      rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ by ring
    rw [hc1, hc2] at hftc
    linarith
  -- Explicit formula for `|B(r)|` on `(0, ∞)`.
  have hB_abs_eq : ∀ r ∈ Ioi (0 : ℝ),
      |B r| = (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
        r ^ (n : ℝ) * (1 + r ^ p') ^ (-(n : ℝ) * (p - 2) / p - 1) * f r ^ 2 := fun r hr ↦ by
    have hV := talentiRadial_pos hp hpn hr.le
    have hpos : 0 < 1 + r ^ p' := add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg hr.le _)
    have h1 : |B r| = (p - 1) * (r ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p r| ^ (p - 1)) /
        talentiRadial n p r * f r ^ 2 := by
      have hw_pos : 0 < talentiRadialWeight n p r := talentiRadialWeight_pos hp hpn hr
      dsimp [B]
      rw [abs_mul, abs_mul, abs_mul, abs_div, abs_of_pos hp1, abs_of_pos hw_pos,
        abs_of_pos hV, abs_of_nonneg (sq_nonneg (f r)), talentiRadialWeight_def]
      have hp_add : |talentiRadialDeriv n p r| ^ (p - 2) * |talentiRadialDeriv n p r| =
          |talentiRadialDeriv n p r| ^ (p - 1) := by
        rw [← Real.rpow_add_one (abs_talentiRadialDeriv_pos hp hpn hr).ne']; congr 1; ring
      calc (p - 1) * (r ^ ((n : ℝ) - 1) * |talentiRadialDeriv n p r| ^ (p - 2)) *
              (|talentiRadialDeriv n p r| / talentiRadial n p r) * f r ^ 2
          = (p - 1) * (r ^ ((n : ℝ) - 1) * (|talentiRadialDeriv n p r| ^ (p - 2) *
              |talentiRadialDeriv n p r|)) / talentiRadial n p r * f r ^ 2 := by ring
        _ = _ := by rw [hp_add]
    rw [h1, abs_talentiRadialDeriv_eq hp hpn hr.le, talentiRadial_def, talentiRaw_def]
    rw [Real.mul_rpow (mul_nonneg (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr.le _))
        (Real.rpow_nonneg hpos.le _),
      Real.mul_rpow (mul_nonneg hκ.le hα_pos.le) (Real.rpow_nonneg hr.le _),
      Real.mul_rpow hκ.le hα_pos.le, ← Real.rpow_mul hr.le, ← Real.rpow_mul hpos.le]
    have he1 : 1 / (p - 1) * (p - 1) = 1 := one_div_mul_cancel hp1.ne'
    have hrn : r ^ ((n : ℝ) - 1) * r ^ (1 : ℝ) = r ^ (n : ℝ) := by
      rw [← Real.rpow_add hr]; congr 1; ring
    have hκdiv : talentiNormConst n p ^ (p - 1) / talentiNormConst n p =
        talentiNormConst n p ^ (p - 2) := by
      rw [div_eq_iff hκ.ne', ← Real.rpow_add_one hκ.ne']; congr 1; ring
    have h1sdiv : (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 1)) /
        (1 + r ^ p') ^ (-((n : ℝ) - p) / p) =
        (1 + r ^ p') ^ (-(n : ℝ) * (p - 2) / p - 1) := by
      rw [← Real.rpow_sub hpos]; congr 1; field_simp [hp0.ne']; ring
    rw [he1]
    calc (p - 1) * (r ^ ((n : ℝ) - 1) * (talentiNormConst n p ^ (p - 1) * α ^ (p - 1) *
            r ^ (1 : ℝ) * (1 + r ^ p') ^ (-(n : ℝ) / p * (p - 1)))) /
            (talentiNormConst n p * (1 + r ^ p') ^ (-((n : ℝ) - p) / p)) * f r ^ 2
        = (p - 1) * (talentiNormConst n p ^ (p - 1) / talentiNormConst n p) * α ^ (p - 1) *
            (r ^ ((n : ℝ) - 1) * r ^ (1 : ℝ)) *
            ((1 + r ^ p') ^ (-(n : ℝ) / p * (p - 1)) /
              (1 + r ^ p') ^ (-((n : ℝ) - p) / p)) * f r ^ 2 := by ring
      _ = _ := by rw [hκdiv, hrn, h1sdiv]
  -- `B(R) → 0` as `R → ∞` and `B(ε) → 0` as `ε → 0+`.
  have hB_atTop : Tendsto B atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    set C₀ : ℝ := (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
      max 1 ((2 : ℝ) ^ (-(n : ℝ) * (p - 2) / p - 1))
    have hdom : ∀ r : ℝ, 1 ≤ r → |B r| ≤ C₀ * (r ^ α * f r ^ 2) := fun r hr1 ↦ by
      have hr0 : 0 < r := zero_lt_one.trans_le hr1
      have hpos : 0 < 1 + r ^ p' := by positivity
      have hsp1 : 1 ≤ r ^ p' := Real.one_le_rpow hr1 (by positivity)
      have h1s_le : 1 + r ^ p' ≤ 2 * r ^ p' := by linarith
      have h1s_ge : r ^ p' ≤ 1 + r ^ p' := by linarith
      set e : ℝ := -(n : ℝ) * (p - 2) / p - 1
      have h1s_ub : (1 + r ^ p') ^ e ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) := by
        have hrpe : (r ^ p') ^ e = r ^ (p' * e) := (Real.rpow_mul hr0.le p' e).symm
        rcases le_total 0 e with he | he
        · have h2e : (2 * r ^ p') ^ e = (2 : ℝ) ^ e * r ^ (p' * e) := by
            rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hr0.le _), hrpe]
          calc (1 + r ^ p') ^ e ≤ (2 * r ^ p') ^ e := Real.rpow_le_rpow hpos.le h1s_le he
            _ = (2 : ℝ) ^ e * r ^ (p' * e) := h2e
            _ ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr0.le _)
        · calc (1 + r ^ p') ^ e ≤ (r ^ p') ^ e :=
              Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) h1s_ge he
            _ = 1 * r ^ (p' * e) := by rw [one_mul, hrpe]
            _ ≤ max 1 ((2 : ℝ) ^ e) * r ^ (p' * e) :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr0.le _)
      have hrexp : r ^ (n : ℝ) * r ^ (p' * e) = r ^ α := by
        rw [← Real.rpow_add hr0]; congr 1
        dsimp [p', e, α]; field_simp [hp0.ne', hp1.ne']; ring
      rw [hB_abs_eq r hr0]
      have hpref_nn : 0 ≤ (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
          r ^ (n : ℝ) := by positivity
      calc (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
            r ^ (n : ℝ) * (1 + r ^ p') ^ e * f r ^ 2
          ≤ (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
              r ^ (n : ℝ) * (max 1 ((2 : ℝ) ^ e) * r ^ (p' * e)) * f r ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1s_ub hpref_nn) (sq_nonneg _)
        _ = C₀ * ((r ^ (n : ℝ) * r ^ (p' * e)) * f r ^ 2) := by dsimp [C₀]; ring
        _ = C₀ * (r ^ α * f r ^ 2) := by rw [hrexp]
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_ge_atTop (1 : ℝ) |>.mono hdom)
      (by simpa [mul_zero] using
        (tendsto_rpow_mul_sq_atTop_zero hp hpn hf hf'_cont hf_zero hQ).const_mul C₀)
  have hB_zero : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    obtain ⟨C_f, hCf⟩ := hf_bdd
    set e : ℝ := -(n : ℝ) * (p - 2) / p - 1
    set C₁ : ℝ := (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
      max 1 ((2 : ℝ) ^ e) * max 0 C_f ^ 2
    have hdom : ∀ r ∈ Ioo (0 : ℝ) 1, |B r| ≤ C₁ * r ^ (n : ℝ) := fun r hr ↦ by
      have hsp_le1 : r ^ p' ≤ 1 := Real.rpow_le_one hr.1.le hr.2.le (by positivity)
      have h1s_ge1 : 1 ≤ 1 + r ^ p' := by linarith [Real.rpow_nonneg hr.1.le p']
      have h1s_le2 : 1 + r ^ p' ≤ 2 := by linarith
      have h1s_ub : (1 + r ^ p') ^ e ≤ max 1 ((2 : ℝ) ^ e) := by
        rcases le_total 0 e with he | he
        · exact (Real.rpow_le_rpow (by linarith) h1s_le2 he).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_nonpos zero_lt_one h1s_ge1 he).trans
            (by rw [Real.one_rpow]; exact le_max_left _ _)
      have hf2 : f r ^ 2 ≤ max 0 C_f ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) ((hCf r hr).trans (le_max_right _ _)) 2
      rw [hB_abs_eq r hr.1]
      have hr0 : 0 < r := hr.1
      have hpref_nn : 0 ≤ (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
          r ^ (n : ℝ) := by positivity
      calc (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
            r ^ (n : ℝ) * (1 + r ^ p') ^ e * f r ^ 2
          ≤ (p - 1) * talentiNormConst n p ^ (p - 2) * α ^ (p - 1) *
              r ^ (n : ℝ) * max 1 ((2 : ℝ) ^ e) * max 0 C_f ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1s_ub hpref_nn) hf2 (sq_nonneg _)
              (mul_nonneg hpref_nn (le_trans zero_le_one (le_max_left _ _)))
        _ = C₁ * r ^ (n : ℝ) := by dsimp [C₁]; ring
    have hrn_zero : Tendsto (fun r : ℝ ↦ C₁ * r ^ (n : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have hn0 : (0 : ℝ) < n := hp0.trans hpn
      have h0 : Tendsto (fun r : ℝ ↦ r ^ (n : ℝ)) (𝓝 0) (𝓝 0) := by
        simpa [Real.zero_rpow hn0.ne'] using
          (Real.continuous_rpow_const hn0.le).continuousAt.tendsto (x := (0 : ℝ))
      simpa [mul_zero] using (h0.mono_left nhdsWithin_le_nhds).const_mul C₁
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) hdom) hrn_zero
  -- Uniform bound on `∫_{Ioo ε R} q` yields `IntegrableOn q (Ioi 0)` and the global bound.
  have hq_nn : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ q r := fun r hr ↦
    mul_nonneg (mul_nonneg hp1.le (talentiRadialWeight_pos hp hpn hr).le) (sq_nonneg _)
  have hunion : (⋃ k : ℕ, Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2)) = Ioi (0 : ℝ) := by
    ext x; simp only [mem_iUnion, mem_Ioo, mem_Ioi]; constructor
    · rintro ⟨k, hx1, _⟩; exact lt_trans (by positivity) hx1
    · intro hx
      obtain ⟨k₁, hk₁⟩ := exists_nat_gt x⁻¹
      obtain ⟨k₂, hk₂⟩ := exists_nat_gt x
      refine ⟨max k₁ k₂, ?_, ?_⟩
      · rw [one_div_lt (by positivity) hx, one_div]
        calc x⁻¹ < (k₁ : ℝ) := hk₁
          _ ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_left k₁ k₂
          _ < ((max k₁ k₂ : ℕ) : ℝ) + 2 := by linarith
      · calc x < (k₂ : ℝ) := hk₂
          _ ≤ (max k₁ k₂ : ℕ) := by exact_mod_cast le_max_right k₁ k₂
          _ < ((max k₁ k₂ : ℕ) : ℝ) + 2 := by linarith
  have hR_top : Tendsto (fun k : ℕ ↦ (k : ℝ) + 2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hε_zero : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop hR_top)
      (Eventually.of_forall fun k ↦ by
        change (0 : ℝ) < (1 : ℝ) / ((k : ℝ) + 2); positivity)
  have hBR := hB_atTop.comp hR_top
  have hBε := hB_zero.comp hε_zero
  -- Prove `IntegrableOn q (Ioi 0)` via monotone convergence on `Ioo (1/(k+2)) (k+2)`!
  have hB_ev : ∀ᶠ k : ℕ in atTop, -B ((k : ℝ) + 2) ≤ 1 :=
    (by simpa using hBR.neg : Tendsto (fun k : ℕ ↦ -B ((k : ℝ) + 2)) atTop (𝓝 0)).eventually
      (gt_mem_nhds zero_lt_one) |>.mono fun _ h ↦ h.le
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hB_ev
  have hint_q : IntegrableOn q (Ioi 0) := by
    set C_q : ℝ := (p - 1) * (∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2) + 1
    have hint_k : ∀ k : ℕ, IntegrableOn q (Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2)) :=
      fun k ↦ (hq_cont.mono (fun r (hr : r ∈ Icc ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2)) ↦
        lt_of_lt_of_le (by positivity) hr.1)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hle_k : ∀ k : ℕ, K₀ ≤ k →
        ∫⁻ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), ‖q r‖ₑ ≤ ENNReal.ofReal C_q := by
      intro k hk
      have hε_pos : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      have hεR : (1 : ℝ) / ((k : ℝ) + 2) ≤ (k : ℝ) + 2 := by
        have hge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hge
          _ = 1 := one_div_one
          _ ≤ (k : ℝ) + 2 := hge
      rw [← ofReal_integral_norm_eq_lintegral_eNorm (hint_k k)]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq_norm : ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), ‖q r‖ =
          ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), q r :=
        setIntegral_congr_fun measurableSet_Ioo fun r hr ↦
          Real.norm_of_nonneg (hq_nn r (hε_pos.trans hr.1))
      rw [heq_norm, hpicone_Ioo _ _ hε_pos hεR]
      have hQ_le : ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
            talentiRadialWeight n p r * f' r ^ 2 ≤
          ∫ r in Ioi (0 : ℝ), talentiRadialWeight n p r * f' r ^ 2 :=
        setIntegral_mono_set hQ
          (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
            mul_nonneg (talentiRadialWeight_pos hp hpn hr).le (sq_nonneg _))
          (Eventually.of_forall fun r hr ↦ hε_pos.trans hr.1)
      have hM_nn : 0 ≤ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
          talentiRadialMassWeight n p r * f r ^ 2 :=
        setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          mul_nonneg (talentiRadialMassWeight_pos hp hpn (hε_pos.trans hr.1)).le (sq_nonneg _)
      have hBε_le : B ((1 : ℝ) / ((k : ℝ) + 2)) ≤ 0 := hB_nonpos _ hε_pos
      have hBR_le : -B ((k : ℝ) + 2) ≤ 1 := hK₀ k hk
      dsimp [C_q]; nlinarith
    have hfin : ∫⁻ r in Ioi (0 : ℝ), ‖q r‖ₑ < ⊤ := by
      have hlim_enorm : Tendsto
          (fun k : ℕ ↦ ∫⁻ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), ‖q r‖ₑ)
          atTop (𝓝 (∫⁻ r in Ioi (0 : ℝ), ‖q r‖ₑ)) := by
        have hcov : AECover (volume.restrict (Ioi (0 : ℝ))) atTop
            (fun k : ℕ ↦ Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2)) :=
          ⟨ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦ by
            have hmem : r ∈ ⋃ k : ℕ, Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2) := by
              rwa [hunion]
            obtain ⟨k₀, hk₀⟩ := mem_iUnion.mp hmem
            exact eventually_atTop.mpr ⟨k₀, fun k hk ↦ Ioo_subset_Ioo
              (one_div_le_one_div_of_le (by positivity) (by gcongr)) (by gcongr) hk₀⟩,
            fun _ ↦ measurableSet_Ioo⟩
        have h := hcov.lintegral_tendsto_of_countably_generated
          (hq_cont.aestronglyMeasurable measurableSet_Ioi).eNorm
        refine h.congr fun k ↦ ?_
        have hsub : Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2) ⊆ Ioi (0 : ℝ) :=
          fun r hr ↦ lt_trans (by positivity) hr.1
        rw [Measure.restrict_restrict measurableSet_Ioo, inter_eq_left.mpr hsub]
      have hle_lim : ∫⁻ r in Ioi (0 : ℝ), ‖q r‖ₑ ≤ ENNReal.ofReal C_q :=
        le_of_tendsto hlim_enorm (eventually_atTop.mpr ⟨K₀, hle_k⟩)
      exact lt_of_le_of_lt hle_lim ENNReal.ofReal_lt_top
    exact ⟨hq_cont.aestronglyMeasurable measurableSet_Ioi, hfin⟩
  refine ⟨hint_q, ?_⟩
  have hlim_seq : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioi 0) →
      Tendsto (fun k : ℕ ↦ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), g r)
        atTop (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := fun g hg ↦ by
    have h0 := tendsto_setIntegral_of_monotone (μ := volume) (f := g)
      (s := fun k : ℕ ↦ Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2))
      (fun k ↦ measurableSet_Ioo)
      (fun k₁ k₂ hk ↦ Ioo_subset_Ioo
        (one_div_le_one_div_of_le (by positivity) (by gcongr)) (by gcongr))
      (by rwa [hunion])
    rwa [hunion] at h0
  have h1 := hlim_seq q hint_q
  have h2 := (hlim_seq _ hQ).const_mul (p - 1)
  have h3 := (hlim_seq _ hM).const_mul (p - 1)
  have hrhs := ((h2.sub h3).sub (hBR.sub hBε))
  have heq_fn : (fun k : ℕ ↦ ∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2), q r) =
      fun k : ℕ ↦ (p - 1) * (∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
          talentiRadialWeight n p r * f' r ^ 2) -
        (p - 1) * (∫ r in Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2),
          talentiRadialMassWeight n p r * f r ^ 2) -
        (B ((k : ℝ) + 2) - B ((1 : ℝ) / ((k : ℝ) + 2))) := by
    ext k
    exact hpicone_Ioo ((1 : ℝ) / ((k : ℝ) + 2)) ((k : ℝ) + 2) (by positivity) (by
      have hge : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc (1 : ℝ) / ((k : ℝ) + 2) ≤ 1 / 1 := one_div_le_one_div_of_le zero_lt_one hge
        _ = 1 := one_div_one
        _ ≤ (k : ℝ) + 2 := hge)
  rw [heq_fn] at h1
  have heq := tendsto_nhds_unique h1 hrhs
  linarith

end PiconeFactorization

end TauCeti
