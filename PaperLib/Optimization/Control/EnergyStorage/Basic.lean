module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.Defs.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed

/-!
# Discrete-Time Energy Storage Dynamics and Optimization

Foundational model for discrete-time energy storage devices, finite- and infinite-horizon
schedules, complementarity-enforced state dynamics, schedule restriction and splicing,
finite-horizon compactness and optimal attainment, and infinite-horizon series convergence
under standard Lean axioms.

## Main declarations
- **Devices**: `EnergyStorage.Device`, `EnergyStorage.Device.Valid`,
  `EnergyStorage.Device.Valid.of_sMin_le_zero`, `EnergyStorage.Device.Valid.of_rho_eq_one`,
  `EnergyStorage.Device.roundTripEff`.
- **Schedules & feasibility**: `EnergyStorage.Schedule`, `EnergyStorage.InfiniteSchedule`,
  `EnergyStorage.Schedule.restrict`, `EnergyStorage.InfiniteSchedule.trunc`,
  `EnergyStorage.Schedule.splice`, `EnergyStorage.Schedule.ofNetRate`,
  `EnergyStorage.IsFeasibleFrom`, `EnergyStorage.IsFeasible`, `EnergyStorage.IsInfiniteFeasible`.
- **Objectives & theorems**: `EnergyStorage.objective`, `EnergyStorage.infinitePartialObj`,
  `EnergyStorage.infiniteSeriesObj`, `EnergyStorage.pCharge_eq_of_state_eq`,
  `EnergyStorage.pDischarge_eq_of_state_eq`, `EnergyStorage.state_eq_sum_between`,
  `EnergyStorage.state_last_eq_sum`, `EnergyStorage.isFeasibleFrom_splice_iff`,
  `EnergyStorage.objective_splice`, `EnergyStorage.isCompact_feasibleSet`,
  `EnergyStorage.exists_isMaxOn_objective`, `EnergyStorage.exists_isMaxOn_objective_fixedEnd`,
  `EnergyStorage.summable_infiniteObj_of_summable_price`,
  `EnergyStorage.continuousOn_infiniteSeriesObj_of_summable_price`,
  `EnergyStorage.isCompact_infiniteFeasibleSet`, `EnergyStorage.exists_isMaxOn_infiniteSeriesObj`.
-/

@[expose] public section

namespace EnergyStorage

/-! ### Storage device parameters and validity -/

/-- Parameters of a discrete-time energy storage device with step duration `dt`, state bounds
`[sMin, sMax]`, initial state `sInit`, maximum charge/discharge rates `pChargeMax` and
`pDischargeMax`, retention factor `rho`, and charging/discharging efficiencies `etaCharge` and
`etaDischarge`. -/
@[ext]
structure Device where
  /-- Time step duration. -/ dt : ℝ
  /-- Minimum stored energy bound. -/ sMin : ℝ
  /-- Maximum stored energy bound. -/ sMax : ℝ
  /-- Initial stored energy at time `0`. -/ sInit : ℝ
  /-- Maximum charging power. -/ pChargeMax : ℝ
  /-- Maximum discharging power. -/ pDischargeMax : ℝ
  /-- Per-step state retention factor. -/ rho : ℝ
  /-- Charging efficiency in `(0, 1]`. -/ etaCharge : ℝ
  /-- Discharging efficiency in `(0, 1]`. -/ etaDischarge : ℝ

/-- Physical and operational validity conditions for a storage `Device`, including positive step
size, consistent state bounds, positive power limits, efficiency bounds in `(0, 1]`, and
one-step boundary maintainability at `sMin` and `sMax`. -/
@[mk_iff]
structure Device.Valid (dev : Device) : Prop where
  /-- Positive step duration. -/ dt_pos : 0 < dev.dt
  /-- Lower state bound does not exceed upper state bound. -/ sMin_le_sMax : dev.sMin ≤ dev.sMax
  /-- Initial state respects the lower state bound. -/ sMin_le_sInit : dev.sMin ≤ dev.sInit
  /-- Initial state respects the upper state bound. -/ sInit_le_sMax : dev.sInit ≤ dev.sMax
  /-- Positive maximum charging rate. -/ pChargeMax_pos : 0 < dev.pChargeMax
  /-- Positive maximum discharging rate. -/ pDischargeMax_pos : 0 < dev.pDischargeMax
  /-- Positive retention factor. -/ rho_pos : 0 < dev.rho
  /-- Retention factor does not exceed `1`. -/ rho_le_one : dev.rho ≤ 1
  /-- Positive charging efficiency. -/ etaCharge_pos : 0 < dev.etaCharge
  /-- Charging efficiency does not exceed `1`. -/ etaCharge_le_one : dev.etaCharge ≤ 1
  /-- Positive discharging efficiency. -/ etaDischarge_pos : 0 < dev.etaDischarge
  /-- Discharging efficiency does not exceed `1`. -/ etaDischarge_le_one : dev.etaDischarge ≤ 1
  /-- Maximum charging suffices to maintain `sMin` against self-discharge. -/
  sMin_maintainable : (1 - dev.rho) * dev.sMin ≤ dev.dt * dev.etaCharge * dev.pChargeMax
  /-- Maximum discharging keeps `sMax` maintainable within `[sMin, sMax]`. -/
  sMax_maintainable :
    dev.rho * dev.sMax - (dev.dt / dev.etaDischarge) * dev.pDischargeMax ≤ dev.sMax

/-- Construct a valid `Device` when `dev.sMin ≤ 0 ≤ dev.sMax`. -/
theorem Device.Valid.of_sMin_le_zero {dev : Device} (hdt : 0 < dev.dt) (hsMin : dev.sMin ≤ 0)
    (hsMax : 0 ≤ dev.sMax) (hsInit1 : dev.sMin ≤ dev.sInit) (hsInit2 : dev.sInit ≤ dev.sMax)
    (hpC : 0 < dev.pChargeMax) (hpD : 0 < dev.pDischargeMax) (hrho1 : 0 < dev.rho)
    (hrho2 : dev.rho ≤ 1) (hetaC1 : 0 < dev.etaCharge) (hetaC2 : dev.etaCharge ≤ 1)
    (hetaD1 : 0 < dev.etaDischarge) (hetaD2 : dev.etaDischarge ≤ 1) : dev.Valid :=
  ⟨hdt, hsMin.trans hsMax, hsInit1, hsInit2, hpC, hpD, hrho1, hrho2, hetaC1, hetaC2, hetaD1,
    hetaD2, (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hrho2) hsMin).trans (by positivity),
    by linarith [mul_le_of_le_one_left hsMax hrho2,
      show (0 : ℝ) ≤ (dev.dt / dev.etaDischarge) * dev.pDischargeMax by positivity]⟩

/-- Construct a valid `Device` for lossless retention `dev.rho = 1`. -/
theorem Device.Valid.of_rho_eq_one {dev : Device} (hdt : 0 < dev.dt) (hs : dev.sMin ≤ dev.sMax)
    (hsInit1 : dev.sMin ≤ dev.sInit) (hsInit2 : dev.sInit ≤ dev.sMax) (hpC : 0 < dev.pChargeMax)
    (hpD : 0 < dev.pDischargeMax) (hrho : dev.rho = 1) (hetaC1 : 0 < dev.etaCharge)
    (hetaC2 : dev.etaCharge ≤ 1) (hetaD1 : 0 < dev.etaDischarge)
    (hetaD2 : dev.etaDischarge ≤ 1) : dev.Valid :=
  ⟨hdt, hs, hsInit1, hsInit2, hpC, hpD, hrho ▸ zero_lt_one, hrho ▸ le_rfl, hetaC1, hetaC2,
    hetaD1, hetaD2, by rw [hrho]; linarith [show (0 : ℝ) ≤ dev.dt * dev.etaCharge *
      dev.pChargeMax by positivity], by rw [hrho]; linarith [show (0 : ℝ) ≤
      (dev.dt / dev.etaDischarge) * dev.pDischargeMax by positivity]⟩

/-- Round-trip efficiency `dev.etaCharge * dev.etaDischarge` of a storage device. -/
def Device.roundTripEff (dev : Device) : ℝ := dev.etaCharge * dev.etaDischarge

/-- Definitional equation unfolding `Device.roundTripEff`. -/
theorem Device.roundTripEff_def (dev : Device) :
    dev.roundTripEff = dev.etaCharge * dev.etaDischarge := rfl

/-- The product of charging and discharging efficiencies is positive for a valid device. -/
theorem Device.Valid.etaCharge_mul_etaDischarge_pos {dev : Device} (h : dev.Valid) :
    0 < dev.etaCharge * dev.etaDischarge := mul_pos h.etaCharge_pos h.etaDischarge_pos

/-- The product of charging and discharging efficiencies is at most `1` for a valid device. -/
theorem Device.Valid.etaCharge_mul_etaDischarge_le_one {dev : Device} (h : dev.Valid) :
    dev.etaCharge * dev.etaDischarge ≤ 1 :=
  (mul_le_mul_of_nonneg_right h.etaCharge_le_one h.etaDischarge_pos.le).trans
    (by simpa using h.etaDischarge_le_one)

/-- Round-trip efficiency is positive for a valid device. -/
theorem Device.Valid.roundTripEff_pos {dev : Device} (h : dev.Valid) : 0 < dev.roundTripEff :=
  h.etaCharge_mul_etaDischarge_pos

/-- Round-trip efficiency is at most `1` for a valid device. -/
theorem Device.Valid.roundTripEff_le_one {dev : Device} (h : dev.Valid) : dev.roundTripEff ≤ 1 :=
  h.etaCharge_mul_etaDischarge_le_one

/-! ### Finite- and infinite-horizon schedules and structural operations -/

/-- A discrete-time storage schedule over a finite horizon of `T` steps, consisting of charging
rates `pCharge`, discharging rates `pDischarge`, and stored energy states `state`. -/
@[ext]
structure Schedule (T : ℕ) where
  /-- Charging power in each step `0, ..., T - 1`. -/ pCharge : Fin T → ℝ
  /-- Discharging power in each step `0, ..., T - 1`. -/ pDischarge : Fin T → ℝ
  /-- Stored energy at each boundary `0, ..., T`. -/ state : Fin (T + 1) → ℝ

/-- An infinite-horizon discrete-time storage schedule over `ℕ`. -/
@[ext]
structure InfiniteSchedule where
  /-- Charging power at step `t : ℕ`. -/ pCharge : ℕ → ℝ
  /-- Discharging power at step `t : ℕ`. -/ pDischarge : ℕ → ℝ
  /-- Stored energy at time `t : ℕ`. -/ state : ℕ → ℝ

/-- Restrict a finite-horizon schedule of length `T` to a prefix horizon `H ≤ T`. -/
def Schedule.restrict {T : ℕ} (H : ℕ) (hHT : H ≤ T) (x : Schedule T) : Schedule H where
  pCharge t := x.pCharge (Fin.castLE hHT t)
  pDischarge t := x.pDischarge (Fin.castLE hHT t)
  state t := x.state (Fin.castLE (Nat.add_le_add_right hHT 1) t)

/-- Definitional equation unfolding `Schedule.restrict`. -/
theorem Schedule.restrict_def {T : ℕ} (H : ℕ) (hHT : H ≤ T) (x : Schedule T) :
    x.restrict H hHT =
      ⟨fun t ↦ x.pCharge (Fin.castLE hHT t), fun t ↦ x.pDischarge (Fin.castLE hHT t),
        fun t ↦ x.state (Fin.castLE (Nat.add_le_add_right hHT 1) t)⟩ := rfl

@[simp, grind =] theorem Schedule.restrict_pCharge {T : ℕ} (H : ℕ) (hHT : H ≤ T) (x : Schedule T)
    (t : Fin H) : (x.restrict H hHT).pCharge t = x.pCharge (Fin.castLE hHT t) := rfl

@[simp, grind =] theorem Schedule.restrict_pDischarge {T : ℕ} (H : ℕ) (hHT : H ≤ T)
    (x : Schedule T) (t : Fin H) :
    (x.restrict H hHT).pDischarge t = x.pDischarge (Fin.castLE hHT t) := rfl

@[simp, grind =] theorem Schedule.restrict_state {T : ℕ} (H : ℕ) (hHT : H ≤ T) (x : Schedule T)
    (t : Fin (H + 1)) :
    (x.restrict H hHT).state t = x.state (Fin.castLE (Nat.add_le_add_right hHT 1) t) := rfl

@[simp] theorem Schedule.restrict_self {T : ℕ} (x : Schedule T) :
    x.restrict T le_rfl = x := by ext t <;> rfl

@[simp] theorem Schedule.restrict_restrict {T H₁ H₂ : ℕ} (h₁ : H₁ ≤ H₂) (h₂ : H₂ ≤ T)
    (x : Schedule T) :
    (x.restrict H₂ h₂).restrict H₁ h₁ = x.restrict H₁ (h₁.trans h₂) := by ext t <;> rfl

/-- Truncate an infinite-horizon schedule to a finite horizon `T`. -/
def InfiniteSchedule.trunc (T : ℕ) (x : InfiniteSchedule) : Schedule T where
  pCharge t := x.pCharge t.1
  pDischarge t := x.pDischarge t.1
  state t := x.state t.1

/-- Definitional equation unfolding `InfiniteSchedule.trunc`. -/
theorem InfiniteSchedule.trunc_def (T : ℕ) (x : InfiniteSchedule) :
    x.trunc T = ⟨fun t ↦ x.pCharge t.1, fun t ↦ x.pDischarge t.1, fun t ↦ x.state t.1⟩ := rfl

@[simp, grind =] theorem InfiniteSchedule.trunc_pCharge (T : ℕ) (x : InfiniteSchedule)
    (t : Fin T) : (x.trunc T).pCharge t = x.pCharge t.1 := rfl

@[simp, grind =] theorem InfiniteSchedule.trunc_pDischarge (T : ℕ) (x : InfiniteSchedule)
    (t : Fin T) : (x.trunc T).pDischarge t = x.pDischarge t.1 := rfl

@[simp, grind =] theorem InfiniteSchedule.trunc_state (T : ℕ) (x : InfiniteSchedule)
    (t : Fin (T + 1)) : (x.trunc T).state t = x.state t.1 := rfl

@[simp] theorem InfiniteSchedule.restrict_trunc {T : ℕ} (H : ℕ) (hHT : H ≤ T)
    (x : InfiniteSchedule) : (x.trunc T).restrict H hHT = x.trunc H := by ext t <;> rfl

/-- Splice two finite-horizon schedules `x₁ : Schedule T₁` (on `[0, T₁]`) and
`x₂ : Schedule T₂` (on `[T₁, T₁ + T₂]`) into a schedule over `T₁ + T₂` steps. -/
def Schedule.splice {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂) : Schedule (T₁ + T₂) where
  pCharge t := if h : t.1 < T₁ then x₁.pCharge ⟨t.1, h⟩ else x₂.pCharge ⟨t.1 - T₁, by omega⟩
  pDischarge t :=
    if h : t.1 < T₁ then x₁.pDischarge ⟨t.1, h⟩ else x₂.pDischarge ⟨t.1 - T₁, by omega⟩
  state t :=
    if h : t.1 ≤ T₁ then x₁.state ⟨t.1, Nat.lt_succ_of_le h⟩ else x₂.state ⟨t.1 - T₁, by omega⟩

/-- Definitional equation unfolding `Schedule.splice`. -/
theorem Schedule.splice_def {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂) :
    x₁.splice x₂ =
      ⟨fun t ↦ if h : t.1 < T₁ then x₁.pCharge ⟨t.1, h⟩ else x₂.pCharge ⟨t.1 - T₁, by omega⟩,
        fun t ↦ if h : t.1 < T₁ then x₁.pDischarge ⟨t.1, h⟩ else x₂.pDischarge ⟨t.1 - T₁, by omega⟩,
        fun t ↦ if h : t.1 ≤ T₁ then x₁.state ⟨t.1, Nat.lt_succ_of_le h⟩
          else x₂.state ⟨t.1 - T₁, by omega⟩⟩ := rfl

@[simp, grind =] theorem Schedule.splice_pCharge_castAdd {T₁ T₂ : ℕ} (x₁ : Schedule T₁)
    (x₂ : Schedule T₂) (t : Fin T₁) : (x₁.splice x₂).pCharge (Fin.castAdd T₂ t) = x₁.pCharge t :=
  dite_eq_left t.2

@[simp, grind =] theorem Schedule.splice_pCharge_natAdd {T₁ T₂ : ℕ} (x₁ : Schedule T₁)
    (x₂ : Schedule T₂) (t : Fin T₂) : (x₁.splice x₂).pCharge (Fin.natAdd T₁ t) = x₂.pCharge t := by
  simp [Schedule.splice, Fin.val_natAdd, show ¬ (T₁ + t.1 < T₁) by omega]

@[simp, grind =] theorem Schedule.splice_pDischarge_castAdd {T₁ T₂ : ℕ} (x₁ : Schedule T₁)
    (x₂ : Schedule T₂) (t : Fin T₁) :
    (x₁.splice x₂).pDischarge (Fin.castAdd T₂ t) = x₁.pDischarge t := dite_eq_left t.2

@[simp, grind =] theorem Schedule.splice_pDischarge_natAdd {T₁ T₂ : ℕ} (x₁ : Schedule T₁)
    (x₂ : Schedule T₂) (t : Fin T₂) :
    (x₁.splice x₂).pDischarge (Fin.natAdd T₁ t) = x₂.pDischarge t := by
  simp [Schedule.splice, Fin.val_natAdd, show ¬ (T₁ + t.1 < T₁) by omega]

@[simp] theorem Schedule.splice_state_zero {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂) :
    (x₁.splice x₂).state 0 = x₁.state 0 := by simp [Schedule.splice]

/-- Evaluate `(x₁.splice x₂).state` on the left segment `[0, T₁]`. -/
theorem Schedule.splice_state_left {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (t : Fin (T₁ + 1)) : (x₁.splice x₂).state ⟨t.1, by omega⟩ = x₁.state t :=
  dite_eq_left (Nat.lt_succ_iff.mp t.2)

/-- Evaluate `(x₁.splice x₂).state` on the right segment `[T₁, T₁ + T₂]` when the boundary
states match (`x₁.state (Fin.last T₁) = x₂.state 0`). -/
theorem Schedule.splice_state_add {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) (t : Fin (T₂ + 1)) :
    (x₁.splice x₂).state ⟨T₁ + t.1, by omega⟩ = x₂.state t := by
  simp only [Schedule.splice]; split_ifs with hle
  · have ht : t.1 = 0 := by omega
    rw [show (⟨T₁ + t.1, Nat.lt_succ_of_le hle⟩ : Fin (T₁ + 1)) = Fin.last T₁ from
      Fin.ext (by simp [ht]), show t = 0 from Fin.ext ht, hmatch]
  · rw [show (⟨T₁ + t.1 - T₁, by omega⟩ : Fin (T₂ + 1)) = t from Fin.ext (by simp)]

@[simp] theorem Schedule.restrict_splice_left {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂) :
    (x₁.splice x₂).restrict T₁ (Nat.le_add_right T₁ T₂) = x₁ := by
  ext t <;> [exact dite_eq_left t.2; exact dite_eq_left t.2;
    exact Schedule.splice_state_left x₁ x₂ t]

/-- Construct a finite-horizon schedule from an initial state `s0` and net storage power profile
`u : Fin T → ℝ`, setting `pCharge t = max (u t) 0 / dev.etaCharge`,
`pDischarge t = dev.etaDischarge * max (-u t) 0`, and propagating `state` recursively. -/
noncomputable def Schedule.ofNetRate (dev : Device) (T : ℕ) (s0 : ℝ) (u : Fin T → ℝ) :
    Schedule T where
  pCharge t := max (u t) 0 / dev.etaCharge
  pDischarge t := dev.etaDischarge * max (-u t) 0
  state t := Nat.rec s0 (fun k s ↦ if hk : k < T then
    dev.rho * s + dev.dt * (dev.etaCharge * (max (u ⟨k, hk⟩) 0 / dev.etaCharge) -
      (1 / dev.etaDischarge) * (dev.etaDischarge * max (-u ⟨k, hk⟩) 0)) else s) t.1

/-- Componentwise expansion of `Schedule.ofNetRate`, exposing its `pCharge` and `pDischarge`
fields. -/
theorem Schedule.ofNetRate_def (dev : Device) (T : ℕ) (s0 : ℝ) (u : Fin T → ℝ) :
    Schedule.ofNetRate dev T s0 u = ⟨fun t ↦ max (u t) 0 / dev.etaCharge,
      fun t ↦ dev.etaDischarge * max (-u t) 0, (Schedule.ofNetRate dev T s0 u).state⟩ := rfl

@[simp, grind =] theorem Schedule.ofNetRate_pCharge (dev : Device) (T : ℕ) (s0 : ℝ)
    (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T s0 u).pCharge t = max (u t) 0 / dev.etaCharge := rfl

@[simp, grind =] theorem Schedule.ofNetRate_pDischarge (dev : Device) (T : ℕ) (s0 : ℝ)
    (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T s0 u).pDischarge t = dev.etaDischarge * max (-u t) 0 := rfl

@[simp, grind =] theorem Schedule.ofNetRate_state_zero (dev : Device) (T : ℕ) (s0 : ℝ)
    (u : Fin T → ℝ) : (Schedule.ofNetRate dev T s0 u).state 0 = s0 := rfl

@[simp, grind =] theorem Schedule.ofNetRate_state_succ (dev : Device) (T : ℕ) (s0 : ℝ)
    (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T s0 u).state t.succ =
      dev.rho * (Schedule.ofNetRate dev T s0 u).state t.castSucc +
        dev.dt * (dev.etaCharge * (Schedule.ofNetRate dev T s0 u).pCharge t -
          (1 / dev.etaDischarge) * (Schedule.ofNetRate dev T s0 u).pDischarge t) :=
  dite_eq_left t.2

private lemma max_zero_mul_max_neg_zero (a : ℝ) : max a 0 * max (-a) 0 = 0 := by
  rcases le_total a 0 with ha | ha <;> simp [ha]

/-- `Schedule.ofNetRate` satisfies complementarity `pCharge t * pDischarge t = 0` at every step. -/
theorem Schedule.ofNetRate_complementarity (dev : Device) (T : ℕ) (s0 : ℝ)
    (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T s0 u).pCharge t *
      (Schedule.ofNetRate dev T s0 u).pDischarge t = 0 := by
  simp only [Schedule.ofNetRate_pCharge, Schedule.ofNetRate_pDischarge]
  rw [show (max (u t) 0 / dev.etaCharge) * (dev.etaDischarge * max (-u t) 0) =
    (dev.etaDischarge / dev.etaCharge) * (max (u t) 0 * max (-u t) 0) by ring,
    max_zero_mul_max_neg_zero, mul_zero]

/-- When `dev.etaCharge ≠ 0` and `dev.etaDischarge ≠ 0`, `Schedule.ofNetRate` satisfies the
linear state recursion `state t.succ = dev.rho * state t.castSucc + dev.dt * u t`. -/
theorem Schedule.ofNetRate_state_succ_of_ne_zero (dev : Device) (hc : dev.etaCharge ≠ 0)
    (hd : dev.etaDischarge ≠ 0) (T : ℕ) (s0 : ℝ) (u : Fin T → ℝ) (t : Fin T) :
    (Schedule.ofNetRate dev T s0 u).state t.succ =
      dev.rho * (Schedule.ofNetRate dev T s0 u).state t.castSucc + dev.dt * u t := by
  rw [Schedule.ofNetRate_state_succ, Schedule.ofNetRate_pCharge, Schedule.ofNetRate_pDischarge,
    mul_div_cancel₀ _ hc, ← mul_assoc, one_div_mul_cancel hd, one_mul,
    max_zero_sub_max_neg_zero_eq_self (u t)]

/-! ### Feasibility predicates and objective functionals -/

/-- A finite-horizon schedule `x : Schedule T` is feasible from initial state `s0` for device
`dev` if it starts at `s0`, obeys the linear storage state transition with asymmetric
efficiencies, satisfies state bounds `[dev.sMin, dev.sMax]` and charge/discharge box bounds, and
enforces complementarity `x.pCharge t * x.pDischarge t = 0` at every step. -/
@[mk_iff]
structure IsFeasibleFrom (dev : Device) (s0 : ℝ) (T : ℕ) (x : Schedule T) : Prop where
  /-- Initial state equals `s0`. -/ state_zero : x.state 0 = s0
  /-- Linear state transition equation at each step `t`. -/
  state_succ : ∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc +
    dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t)
  /-- Lower state bound at step `t + 1`. -/ sMin_le_state : ∀ t : Fin T, dev.sMin ≤ x.state t.succ
  /-- Upper state bound at step `t + 1`. -/ state_le_sMax : ∀ t : Fin T, x.state t.succ ≤ dev.sMax
  /-- Nonnegativity of charging power. -/ pCharge_nonneg : ∀ t : Fin T, 0 ≤ x.pCharge t
  /-- Upper bound on charging power. -/ pCharge_le_max : ∀ t : Fin T, x.pCharge t ≤ dev.pChargeMax
  /-- Nonnegativity of discharging power. -/ pDischarge_nonneg : ∀ t : Fin T, 0 ≤ x.pDischarge t
  /-- Upper bound on discharging power. -/
  pDischarge_le_max : ∀ t : Fin T, x.pDischarge t ≤ dev.pDischargeMax
  /-- Simultaneous charging and discharging is disallowed. -/
  complementarity : ∀ t : Fin T, x.pCharge t * x.pDischarge t = 0

/-- All states `x.state t` (including `t = 0`) satisfy `dev.sMin ≤ x.state t` when `x` is
feasible from `s0 ≥ dev.sMin`. -/
theorem IsFeasibleFrom.sMin_le_state_all {dev : Device} {s0 : ℝ} {T : ℕ} {x : Schedule T}
    (hx : IsFeasibleFrom dev s0 T x) (hs0 : dev.sMin ≤ s0) (t : Fin (T + 1)) :
    dev.sMin ≤ x.state t := Fin.cases (hx.state_zero.symm ▸ hs0) hx.sMin_le_state t

/-- All states `x.state t` (including `t = 0`) satisfy `x.state t ≤ dev.sMax` when `x` is
feasible from `s0 ≤ dev.sMax`. -/
theorem IsFeasibleFrom.state_le_sMax_all {dev : Device} {s0 : ℝ} {T : ℕ} {x : Schedule T}
    (hx : IsFeasibleFrom dev s0 T x) (hs0 : s0 ≤ dev.sMax) (t : Fin (T + 1)) :
    x.state t ≤ dev.sMax := Fin.cases (hx.state_zero.symm ▸ hs0) hx.state_le_sMax t

/-- Restricting a feasible schedule from `T` to `H ≤ T` preserves feasibility. -/
theorem IsFeasibleFrom.restrict {dev : Device} {s0 : ℝ} {T : ℕ} {x : Schedule T}
    (hx : IsFeasibleFrom dev s0 T x) (H : ℕ) (hHT : H ≤ T) :
    IsFeasibleFrom dev s0 H (x.restrict H hHT) :=
  ⟨hx.state_zero, fun t ↦ by simpa [Schedule.restrict] using hx.state_succ (Fin.castLE hHT t),
    fun t ↦ hx.sMin_le_state (Fin.castLE hHT t), fun t ↦ hx.state_le_sMax (Fin.castLE hHT t),
    fun t ↦ hx.pCharge_nonneg _, fun t ↦ hx.pCharge_le_max _, fun t ↦ hx.pDischarge_nonneg _,
    fun t ↦ hx.pDischarge_le_max _, fun t ↦ hx.complementarity _⟩

/-- A finite-horizon schedule `x : Schedule T` is feasible for `dev` if it is feasible from
`dev.sInit`. -/
def IsFeasible (dev : Device) (T : ℕ) (x : Schedule T) : Prop :=
  IsFeasibleFrom dev dev.sInit T x

/-- Definitional equation unfolding `IsFeasible`. -/
theorem isFeasible_def (dev : Device) (T : ℕ) (x : Schedule T) :
    IsFeasible dev T x ↔ IsFeasibleFrom dev dev.sInit T x := Iff.rfl

/-- Characterization of `IsFeasible dev T x` in terms of initial state, transitions, bounds,
and complementarity. -/
theorem isFeasible_iff (dev : Device) (T : ℕ) (x : Schedule T) :
    IsFeasible dev T x ↔
      x.state 0 = dev.sInit ∧
        (∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc +
          dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t)) ∧
        (∀ t : Fin T, dev.sMin ≤ x.state t.succ) ∧ (∀ t : Fin T, x.state t.succ ≤ dev.sMax) ∧
        (∀ t : Fin T, 0 ≤ x.pCharge t) ∧ (∀ t : Fin T, x.pCharge t ≤ dev.pChargeMax) ∧
        (∀ t : Fin T, 0 ≤ x.pDischarge t) ∧ (∀ t : Fin T, x.pDischarge t ≤ dev.pDischargeMax) ∧
        (∀ t : Fin T, x.pCharge t * x.pDischarge t = 0) :=
  isFeasibleFrom_iff dev dev.sInit T x

/-- Initial state projection for `IsFeasible`. -/
theorem IsFeasible.state_zero {dev : Device} {T : ℕ} {x : Schedule T}
    (hx : IsFeasible dev T x) : x.state 0 = dev.sInit := IsFeasibleFrom.state_zero hx

/-- State transition projection for `IsFeasible`. -/
theorem IsFeasible.state_succ {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t) :=
  IsFeasibleFrom.state_succ hx t

/-- Lower state bound projection for `IsFeasible`. -/
theorem IsFeasible.sMin_le_state {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : dev.sMin ≤ x.state t.succ := IsFeasibleFrom.sMin_le_state hx t

/-- Upper state bound projection for `IsFeasible`. -/
theorem IsFeasible.state_le_sMax {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : x.state t.succ ≤ dev.sMax := IsFeasibleFrom.state_le_sMax hx t

/-- Charging nonnegativity projection for `IsFeasible`. -/
theorem IsFeasible.pCharge_nonneg {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : 0 ≤ x.pCharge t := IsFeasibleFrom.pCharge_nonneg hx t

/-- Charging upper-bound projection for `IsFeasible`. -/
theorem IsFeasible.pCharge_le_max {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : x.pCharge t ≤ dev.pChargeMax := IsFeasibleFrom.pCharge_le_max hx t

/-- Discharging nonnegativity projection for `IsFeasible`. -/
theorem IsFeasible.pDischarge_nonneg {dev : Device} {T : ℕ} {x : Schedule T}
    (hx : IsFeasible dev T x) (t : Fin T) : 0 ≤ x.pDischarge t :=
  IsFeasibleFrom.pDischarge_nonneg hx t

/-- Discharging upper-bound projection for `IsFeasible`. -/
theorem IsFeasible.pDischarge_le_max {dev : Device} {T : ℕ} {x : Schedule T}
    (hx : IsFeasible dev T x) (t : Fin T) : x.pDischarge t ≤ dev.pDischargeMax :=
  IsFeasibleFrom.pDischarge_le_max hx t

/-- Complementarity projection for `IsFeasible`. -/
theorem IsFeasible.complementarity {dev : Device} {T : ℕ} {x : Schedule T} (hx : IsFeasible dev T x)
    (t : Fin T) : x.pCharge t * x.pDischarge t = 0 := IsFeasibleFrom.complementarity hx t

/-- An infinite-horizon schedule `x : InfiniteSchedule` is feasible for `dev` if it starts at
`dev.sInit` and satisfies the transition law, state bounds, charge/discharge box bounds, and
complementarity at every step `t : ℕ`. -/
@[mk_iff]
structure IsInfiniteFeasible (dev : Device) (x : InfiniteSchedule) : Prop where
  /-- Initial state equals `dev.sInit`. -/ state_zero : x.state 0 = dev.sInit
  /-- Linear state transition equation at each step `t`. -/
  state_succ : ∀ t : ℕ, x.state (t + 1) = dev.rho * x.state t +
    dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t)
  /-- Lower state bound at step `t + 1`. -/ sMin_le_state : ∀ t : ℕ, dev.sMin ≤ x.state (t + 1)
  /-- Upper state bound at step `t + 1`. -/ state_le_sMax : ∀ t : ℕ, x.state (t + 1) ≤ dev.sMax
  /-- Nonnegativity of charging power. -/ pCharge_nonneg : ∀ t : ℕ, 0 ≤ x.pCharge t
  /-- Upper bound on charging power. -/ pCharge_le_max : ∀ t : ℕ, x.pCharge t ≤ dev.pChargeMax
  /-- Nonnegativity of discharging power. -/ pDischarge_nonneg : ∀ t : ℕ, 0 ≤ x.pDischarge t
  /-- Upper bound on discharging power. -/
  pDischarge_le_max : ∀ t : ℕ, x.pDischarge t ≤ dev.pDischargeMax
  /-- Simultaneous charging and discharging is disallowed. -/
  complementarity : ∀ t : ℕ, x.pCharge t * x.pDischarge t = 0

/-- Truncating an infinite feasible schedule to any finite horizon `T` yields a feasible
finite-horizon schedule. -/
theorem IsInfiniteFeasible.trunc {dev : Device} {x : InfiniteSchedule}
    (hx : IsInfiniteFeasible dev x) (T : ℕ) : IsFeasible dev T (x.trunc T) :=
  ⟨hx.state_zero, fun t ↦ hx.state_succ t.1, fun t ↦ hx.sMin_le_state t.1,
    fun t ↦ hx.state_le_sMax t.1, fun t ↦ hx.pCharge_nonneg t.1, fun t ↦ hx.pCharge_le_max t.1,
    fun t ↦ hx.pDischarge_nonneg t.1, fun t ↦ hx.pDischarge_le_max t.1,
    fun t ↦ hx.complementarity t.1⟩

/-- An infinite schedule is feasible if and only if every finite-horizon truncation `x.trunc T`
is feasible. -/
theorem isInfiniteFeasible_iff_forall_trunc (dev : Device) (x : InfiniteSchedule) :
    IsInfiniteFeasible dev x ↔ ∀ T : ℕ, IsFeasible dev T (x.trunc T) :=
  ⟨fun hx T ↦ hx.trunc T, fun h ↦ ⟨(h 0).state_zero,
    fun t ↦ (h (t + 1)).state_succ (Fin.last t), fun t ↦ (h (t + 1)).sMin_le_state (Fin.last t),
    fun t ↦ (h (t + 1)).state_le_sMax (Fin.last t), fun t ↦ (h (t + 1)).pCharge_nonneg (Fin.last t),
    fun t ↦ (h (t + 1)).pCharge_le_max (Fin.last t),
    fun t ↦ (h (t + 1)).pDischarge_nonneg (Fin.last t),
    fun t ↦ (h (t + 1)).pDischarge_le_max (Fin.last t),
    fun t ↦ (h (t + 1)).complementarity (Fin.last t)⟩⟩

/-- Finite-horizon arbitrage revenue objective `∑ t, dev.dt * price t * (pDischarge t - pCharge t)`.
-/
def objective (dev : Device) (T : ℕ) (price : Fin T → ℝ) (x : Schedule T) : ℝ :=
  ∑ t : Fin T, dev.dt * price t * (x.pDischarge t - x.pCharge t)

/-- Definitional equation unfolding `objective`. -/
theorem objective_def (dev : Device) (T : ℕ) (price : Fin T → ℝ) (x : Schedule T) :
    objective dev T price x =
      ∑ t : Fin T, dev.dt * price t * (x.pDischarge t - x.pCharge t) := rfl

@[simp] theorem objective_zero (dev : Device) (price : Fin 0 → ℝ) (x : Schedule 0) :
    objective dev 0 price x = 0 := by simp [objective]

@[simp] theorem objective_succ (dev : Device) (T : ℕ) (price : Fin (T + 1) → ℝ)
    (x : Schedule (T + 1)) : objective dev (T + 1) price x =
      dev.dt * price 0 * (x.pDischarge 0 - x.pCharge 0) + objective dev T (fun t ↦ price t.succ)
        ⟨fun t ↦ x.pCharge t.succ, fun t ↦ x.pDischarge t.succ, fun t ↦ x.state t.succ⟩ := by
  simp [objective, Fin.sum_univ_succ]

/-- Finite partial sum of the infinite-horizon revenue objective over steps `0, ..., N - 1`. -/
def infinitePartialObj (dev : Device) (price : ℕ → ℝ) (N : ℕ) (x : InfiniteSchedule) : ℝ :=
  ∑ t ∈ Finset.range N, dev.dt * price t * (x.pDischarge t - x.pCharge t)

/-- Definitional equation unfolding `infinitePartialObj`. -/
theorem infinitePartialObj_def (dev : Device) (price : ℕ → ℝ) (N : ℕ) (x : InfiniteSchedule) :
    infinitePartialObj dev price N x =
      ∑ t ∈ Finset.range N, dev.dt * price t * (x.pDischarge t - x.pCharge t) := rfl

@[simp] theorem infinitePartialObj_zero (dev : Device) (price : ℕ → ℝ) (x : InfiniteSchedule) :
    infinitePartialObj dev price 0 x = 0 := by simp [infinitePartialObj]

@[simp] theorem infinitePartialObj_succ (dev : Device) (price : ℕ → ℝ) (N : ℕ)
    (x : InfiniteSchedule) : infinitePartialObj dev price (N + 1) x =
      infinitePartialObj dev price N x + dev.dt * price N * (x.pDischarge N - x.pCharge N) := by
  simp [infinitePartialObj, Finset.sum_range_succ]

/-- `infinitePartialObj` over `N` steps coincides with the finite-horizon `objective` evaluated on
`x.trunc N`. -/
theorem infinitePartialObj_eq_objective_trunc (dev : Device) (price : ℕ → ℝ) (N : ℕ)
    (x : InfiniteSchedule) :
    infinitePartialObj dev price N x = objective dev N (fun t ↦ price t.1) (x.trunc N) :=
  (Fin.sum_univ_eq_sum_range (fun t ↦ dev.dt * price t * (x.pDischarge t - x.pCharge t)) N).symm

/-- Infinite-horizon revenue series `∑' t : ℕ, dev.dt * price t * (pDischarge t - pCharge t)`. -/
noncomputable def infiniteSeriesObj (dev : Device) (price : ℕ → ℝ) (x : InfiniteSchedule) : ℝ :=
  ∑' t : ℕ, dev.dt * price t * (x.pDischarge t - x.pCharge t)

/-- Definitional equation unfolding `infiniteSeriesObj`. -/
theorem infiniteSeriesObj_def (dev : Device) (price : ℕ → ℝ) (x : InfiniteSchedule) :
    infiniteSeriesObj dev price x =
      ∑' t : ℕ, dev.dt * price t * (x.pDischarge t - x.pCharge t) := rfl

/-! ### Uniqueness of charge and discharge rates from consecutive states -/

private lemma pCharge_eq_max_net {etaC etaD pC pD : ℝ} (hc : 0 < etaC) (hd : 0 < etaD)
    (hpC : 0 ≤ pC) (hpD : 0 ≤ pD) (hcomp : pC * pD = 0) :
    pC = max (etaC * pC - (1 / etaD) * pD) 0 / etaC := by
  rcases mul_eq_zero.mp hcomp with rfl | rfl
  · rw [mul_zero, zero_sub, max_eq_right (neg_nonpos.mpr
      (mul_nonneg (one_div_nonneg.mpr hd.le) hpD)), zero_div]
  · rw [mul_zero, sub_zero, max_eq_left (mul_nonneg hc.le hpC), mul_div_cancel_left₀ _ hc.ne']

private lemma pDischarge_eq_max_neg_net {etaC etaD pC pD : ℝ} (hc : 0 < etaC) (hd : 0 < etaD)
    (hpC : 0 ≤ pC) (hpD : 0 ≤ pD) (hcomp : pC * pD = 0) :
    pD = etaD * max (-(etaC * pC - (1 / etaD) * pD)) 0 := by
  rcases mul_eq_zero.mp hcomp with rfl | rfl
  · rw [mul_zero, zero_sub, neg_neg, max_eq_left (mul_nonneg (one_div_nonneg.mpr hd.le) hpD),
      ← mul_assoc, mul_one_div_cancel hd.ne', one_mul]
  · rw [mul_zero, sub_zero, max_eq_right (neg_nonpos.mpr (mul_nonneg hc.le hpC)), mul_zero]

private lemma netRate_eq_of_state_eq (dev : Device) (hdt : dev.dt ≠ 0) {T : ℕ}
    (x y : Schedule T) (t : Fin T)
    (hx_up : x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    (hy_up : y.state t.succ = dev.rho * y.state t.castSucc +
      dev.dt * (dev.etaCharge * y.pCharge t - (1 / dev.etaDischarge) * y.pDischarge t))
    (h0 : x.state t.castSucc = y.state t.castSucc) (h1 : x.state t.succ = y.state t.succ) :
    dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t =
      dev.etaCharge * y.pCharge t - (1 / dev.etaDischarge) * y.pDischarge t :=
  mul_left_cancel₀ hdt (add_left_cancel (by rw [← hx_up, h1, hy_up, h0]))

/-- Under positive step duration, positive efficiencies, nonnegativity, and complementarity, two
schedules with identical consecutive states `state t.castSucc` and `state t.succ` must have
identical charging power `pCharge t`. -/
theorem pCharge_eq_of_state_eq (dev : Device) (hdt : dev.dt ≠ 0) (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) {T : ℕ} (x y : Schedule T) (t : Fin T)
    (hx_up : x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    (hy_up : y.state t.succ = dev.rho * y.state t.castSucc +
      dev.dt * (dev.etaCharge * y.pCharge t - (1 / dev.etaDischarge) * y.pDischarge t))
    (hxC : 0 ≤ x.pCharge t) (hxD : 0 ≤ x.pDischarge t) (hx_comp : x.pCharge t * x.pDischarge t = 0)
    (hyC : 0 ≤ y.pCharge t) (hyD : 0 ≤ y.pDischarge t) (hy_comp : y.pCharge t * y.pDischarge t = 0)
    (h0 : x.state t.castSucc = y.state t.castSucc) (h1 : x.state t.succ = y.state t.succ) :
    x.pCharge t = y.pCharge t := by
  rw [pCharge_eq_max_net hc hd hxC hxD hx_comp, pCharge_eq_max_net hc hd hyC hyD hy_comp,
    netRate_eq_of_state_eq dev hdt x y t hx_up hy_up h0 h1]

/-- Under positive step duration, positive efficiencies, nonnegativity, and complementarity, two
schedules with identical consecutive states `state t.castSucc` and `state t.succ` must have
identical discharging power `pDischarge t`. -/
theorem pDischarge_eq_of_state_eq (dev : Device) (hdt : dev.dt ≠ 0) (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) {T : ℕ} (x y : Schedule T) (t : Fin T)
    (hx_up : x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    (hy_up : y.state t.succ = dev.rho * y.state t.castSucc +
      dev.dt * (dev.etaCharge * y.pCharge t - (1 / dev.etaDischarge) * y.pDischarge t))
    (hxC : 0 ≤ x.pCharge t) (hxD : 0 ≤ x.pDischarge t) (hx_comp : x.pCharge t * x.pDischarge t = 0)
    (hyC : 0 ≤ y.pCharge t) (hyD : 0 ≤ y.pDischarge t) (hy_comp : y.pCharge t * y.pDischarge t = 0)
    (h0 : x.state t.castSucc = y.state t.castSucc) (h1 : x.state t.succ = y.state t.succ) :
    x.pDischarge t = y.pDischarge t := by
  rw [pDischarge_eq_max_neg_net hc hd hxC hxD hx_comp, pDischarge_eq_max_neg_net hc hd hyC hyD
    hy_comp, netRate_eq_of_state_eq dev hdt x y t hx_up hy_up h0 h1]

/-- For a valid device, two feasible schedules agreeing at consecutive states `t.castSucc` and
`t.succ` have equal charging power `pCharge t`. -/
theorem IsFeasibleFrom.pCharge_eq_of_state_eq {dev : Device} (hdev : dev.Valid)
    {s0 s1 : ℝ} {T : ℕ} {x y : Schedule T} (hx : IsFeasibleFrom dev s0 T x)
    (hy : IsFeasibleFrom dev s1 T y) (t : Fin T)
    (h0 : x.state t.castSucc = y.state t.castSucc) (h1 : x.state t.succ = y.state t.succ) :
    x.pCharge t = y.pCharge t :=
  EnergyStorage.pCharge_eq_of_state_eq dev hdev.dt_pos.ne' hdev.etaCharge_pos
    hdev.etaDischarge_pos x y t (hx.state_succ t) (hy.state_succ t) (hx.pCharge_nonneg t)
    (hx.pDischarge_nonneg t) (hx.complementarity t) (hy.pCharge_nonneg t)
    (hy.pDischarge_nonneg t) (hy.complementarity t) h0 h1

/-- For a valid device, two feasible schedules agreeing at consecutive states `t.castSucc` and
`t.succ` have equal discharging power `pDischarge t`. -/
theorem IsFeasibleFrom.pDischarge_eq_of_state_eq {dev : Device} (hdev : dev.Valid)
    {s0 s1 : ℝ} {T : ℕ} {x y : Schedule T} (hx : IsFeasibleFrom dev s0 T x)
    (hy : IsFeasibleFrom dev s1 T y) (t : Fin T)
    (h0 : x.state t.castSucc = y.state t.castSucc) (h1 : x.state t.succ = y.state t.succ) :
    x.pDischarge t = y.pDischarge t :=
  EnergyStorage.pDischarge_eq_of_state_eq dev hdev.dt_pos.ne' hdev.etaCharge_pos
    hdev.etaDischarge_pos x y t (hx.state_succ t) (hy.state_succ t) (hx.pCharge_nonneg t)
    (hx.pDischarge_nonneg t) (hx.complementarity t) (hy.pCharge_nonneg t)
    (hy.pDischarge_nonneg t) (hy.complementarity t) h0 h1

/-- For a valid device, a feasible schedule is uniquely determined by its state trajectory
`x.state`. -/
theorem IsFeasibleFrom.eq_of_state_eq {dev : Device} (hdev : dev.Valid)
    {s0 s1 : ℝ} {T : ℕ} {x y : Schedule T} (hx : IsFeasibleFrom dev s0 T x)
    (hy : IsFeasibleFrom dev s1 T y) (hstate : x.state = y.state) : x = y := by
  ext t <;> [exact hx.pCharge_eq_of_state_eq hdev hy t (congrFun hstate _) (congrFun hstate _);
    exact hx.pDischarge_eq_of_state_eq hdev hy t (congrFun hstate _) (congrFun hstate _);
    exact congrFun hstate t]

/-! ### Closed-form state propagation -/

/-- Closed-form geometric state propagation between any two indices `i ≤ j ≤ T` along a finite
schedule satisfying the linear state update equation. -/
theorem state_eq_sum_between (dev : Device) {T : ℕ} (x : Schedule T)
    (hstep : ∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ T) :
    x.state ⟨j, Nat.lt_succ_of_le hj⟩ =
      dev.rho ^ (j - i) * x.state ⟨i, Nat.lt_succ_of_le (hij.trans hj)⟩ +
        dev.dt * ∑ k ∈ Finset.Ico i j,
          if hk : k < T then dev.rho ^ (j - 1 - k) *
            (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
          else 0 := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ m him ih =>
    have hm : m ≤ T := Nat.le_of_succ_le hj; have hmT : m < T := hj
    change x.state (⟨m, hmT⟩ : Fin T).succ = _; rw [hstep ⟨m, hmT⟩]
    change dev.rho * x.state ⟨m, Nat.lt_succ_of_le hm⟩ + _ = _
    rw [ih hm, Finset.sum_Ico_succ_top him]
    have hsum : dev.rho * (∑ k ∈ Finset.Ico i m, if hk : k < T then dev.rho ^ (m - 1 - k) *
          (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
        else 0) = ∑ k ∈ Finset.Ico i m, if hk : k < T then dev.rho ^ (m + 1 - 1 - k) *
          (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
        else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      split_ifs with hkT
      · have := (Finset.mem_Ico.mp hk).2
        rw [← mul_assoc, ← pow_succ', show m - 1 - k + 1 = m + 1 - 1 - k by omega]
      · exact mul_zero _
    split_ifs
    rw [show dev.rho ^ (m + 1 - 1 - m) = 1 from by rw [show m + 1 - 1 - m = 0 by omega, pow_zero],
      one_mul, mul_add, ← mul_assoc, show dev.rho * dev.rho ^ (m - i) = dev.rho ^ (m + 1 - i) from
        by rw [← pow_succ', show m - i + 1 = m + 1 - i by omega],
      ← mul_assoc, mul_comm dev.rho dev.dt, mul_assoc, hsum]; ring

/-- Closed-form geometric state propagation from time `0` to any step `j ≤ T`. -/
theorem state_eq_sum (dev : Device) {T : ℕ} (x : Schedule T)
    (hstep : ∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    (j : ℕ) (hj : j ≤ T) :
    x.state ⟨j, Nat.lt_succ_of_le hj⟩ = dev.rho ^ j * x.state 0 +
      dev.dt * ∑ k ∈ Finset.range j, if hk : k < T then dev.rho ^ (j - 1 - k) *
        (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩)
      else 0 := by
  simpa [Nat.Ico_zero_eq_range] using state_eq_sum_between dev x hstep (Nat.zero_le j) hj

/-- Closed-form terminal state `x.state (Fin.last T)` expressed as a sum over `Fin T`. -/
theorem state_last_eq_sum (dev : Device) {T : ℕ} (x : Schedule T)
    (hstep : ∀ t : Fin T, x.state t.succ = dev.rho * x.state t.castSucc +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t)) :
    x.state (Fin.last T) = dev.rho ^ T * x.state 0 + dev.dt * ∑ k : Fin T,
      dev.rho ^ (T - 1 - k.1) *
        (dev.etaCharge * x.pCharge k - (1 / dev.etaDischarge) * x.pDischarge k) := by
  have h := state_eq_sum dev x hstep T le_rfl; change x.state (Fin.last T) = _ at h
  rw [h, ← Fin.sum_univ_eq_sum_range (fun k ↦ if hk : k < T then dev.rho ^ (T - 1 - k) *
    (dev.etaCharge * x.pCharge ⟨k, hk⟩ - (1 / dev.etaDischarge) * x.pDischarge ⟨k, hk⟩) else 0) T]
  congr 2; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- Closed-form geometric state propagation between any `i ≤ j` for an infinite-horizon schedule.
-/
theorem infiniteState_eq_sum_between (dev : Device) (x : InfiniteSchedule)
    (hstep : ∀ t : ℕ, x.state (t + 1) = dev.rho * x.state t +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    {i j : ℕ} (hij : i ≤ j) : x.state j = dev.rho ^ (j - i) * x.state i +
      dev.dt * ∑ k ∈ Finset.Ico i j, dev.rho ^ (j - 1 - k) *
        (dev.etaCharge * x.pCharge k - (1 / dev.etaDischarge) * x.pDischarge k) := by
  have h := state_eq_sum_between dev (x.trunc j) (fun t ↦ hstep t.1) hij le_rfl
  change x.state j = dev.rho ^ (j - i) * x.state i + dev.dt * ∑ k ∈ Finset.Ico i j,
    if hk : k < j then dev.rho ^ (j - 1 - k) *
      (dev.etaCharge * x.pCharge k - (1 / dev.etaDischarge) * x.pDischarge k) else 0 at h
  rw [h]; congr 2; exact Finset.sum_congr rfl fun k hk ↦ dite_eq_left (Finset.mem_Ico.mp hk).2

/-- Closed-form geometric state propagation from time `0` to `j : ℕ` for an infinite-horizon
schedule. -/
theorem infiniteState_eq_sum (dev : Device) (x : InfiniteSchedule)
    (hstep : ∀ t : ℕ, x.state (t + 1) = dev.rho * x.state t +
      dev.dt * (dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t))
    (j : ℕ) : x.state j = dev.rho ^ j * x.state 0 +
      dev.dt * ∑ k ∈ Finset.range j, dev.rho ^ (j - 1 - k) *
        (dev.etaCharge * x.pCharge k - (1 / dev.etaDischarge) * x.pDischarge k) := by
  simpa [Nat.Ico_zero_eq_range] using infiniteState_eq_sum_between dev x hstep (Nat.zero_le j)

/-! ### Splicing feasibility and objective additivity -/

private lemma splice_state_castAdd_castSucc {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (t₁ : Fin T₁) : (x₁.splice x₂).state (Fin.castAdd T₂ t₁).castSucc = x₁.state t₁.castSucc :=
  Schedule.splice_state_left x₁ x₂ t₁.castSucc

private lemma splice_state_castAdd_succ {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (t₁ : Fin T₁) : (x₁.splice x₂).state (Fin.castAdd T₂ t₁).succ = x₁.state t₁.succ :=
  Schedule.splice_state_left x₁ x₂ t₁.succ

private lemma splice_state_natAdd_castSucc {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) (t₂ : Fin T₂) :
    (x₁.splice x₂).state (Fin.natAdd T₁ t₂).castSucc = x₂.state t₂.castSucc := by
  rw [show (Fin.natAdd T₁ t₂).castSucc = ⟨T₁ + t₂.castSucc.1, by omega⟩ from
    Fin.ext (by simp [Fin.val_castSucc, Fin.val_natAdd])]
  exact Schedule.splice_state_add x₁ x₂ hmatch t₂.castSucc

private lemma splice_state_natAdd_succ {T₁ T₂ : ℕ} (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) (t₂ : Fin T₂) :
    (x₁.splice x₂).state (Fin.natAdd T₁ t₂).succ = x₂.state t₂.succ := by
  rw [show (Fin.natAdd T₁ t₂).succ = ⟨T₁ + t₂.succ.1, by omega⟩ from
    Fin.ext (by simp [Fin.val_succ, Fin.val_natAdd, Nat.add_assoc])]
  exact Schedule.splice_state_add x₁ x₂ hmatch t₂.succ

/-- A spliced schedule `x₁.splice x₂` with matching junction state
`x₁.state (Fin.last T₁) = x₂.state 0` is feasible from `s0` over `T₁ + T₂` steps if and only
if `x₁` is feasible from `s0` over `T₁` steps and `x₂` is feasible from `x₁.state (Fin.last T₁)`
over `T₂` steps. -/
theorem isFeasibleFrom_splice_iff (dev : Device) (s0 : ℝ) {T₁ T₂ : ℕ}
    (x₁ : Schedule T₁) (x₂ : Schedule T₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) :
    IsFeasibleFrom dev s0 (T₁ + T₂) (x₁.splice x₂) ↔
      IsFeasibleFrom dev s0 T₁ x₁ ∧ IsFeasibleFrom dev (x₁.state (Fin.last T₁)) T₂ x₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · have h1 := h.restrict T₁ (Nat.le_add_right T₁ T₂); rw [Schedule.restrict_splice_left] at h1
    refine ⟨h1, ⟨hmatch.symm, fun t ↦ by
      have hs := h.state_succ (Fin.natAdd T₁ t)
      rwa [splice_state_natAdd_castSucc x₁ x₂ hmatch, splice_state_natAdd_succ x₁ x₂ hmatch,
        Schedule.splice_pCharge_natAdd, Schedule.splice_pDischarge_natAdd] at hs,
      fun t ↦ by simpa [splice_state_natAdd_succ x₁ x₂ hmatch] using
        h.sMin_le_state (Fin.natAdd T₁ t),
      fun t ↦ by simpa [splice_state_natAdd_succ x₁ x₂ hmatch] using
        h.state_le_sMax (Fin.natAdd T₁ t),
      fun t ↦ by simpa using h.pCharge_nonneg (Fin.natAdd T₁ t),
      fun t ↦ by simpa using h.pCharge_le_max (Fin.natAdd T₁ t),
      fun t ↦ by simpa using h.pDischarge_nonneg (Fin.natAdd T₁ t),
      fun t ↦ by simpa using h.pDischarge_le_max (Fin.natAdd T₁ t),
      fun t ↦ by simpa using h.complementarity (Fin.natAdd T₁ t)⟩⟩
  · refine ⟨by simpa using h₁.state_zero,
      Fin.addCases (fun t₁ ↦ by
        rw [splice_state_castAdd_castSucc, splice_state_castAdd_succ,
          Schedule.splice_pCharge_castAdd, Schedule.splice_pDischarge_castAdd]
        exact h₁.state_succ t₁)
      (fun t₂ ↦ by
        rw [splice_state_natAdd_castSucc x₁ x₂ hmatch, splice_state_natAdd_succ x₁ x₂ hmatch,
          Schedule.splice_pCharge_natAdd, Schedule.splice_pDischarge_natAdd]
        exact h₂.state_succ t₂),
      Fin.addCases (fun t₁ ↦ by rw [splice_state_castAdd_succ]; exact h₁.sMin_le_state t₁)
        (fun t₂ ↦ by rw [splice_state_natAdd_succ x₁ x₂ hmatch]; exact h₂.sMin_le_state t₂),
      Fin.addCases (fun t₁ ↦ by rw [splice_state_castAdd_succ]; exact h₁.state_le_sMax t₁)
        (fun t₂ ↦ by rw [splice_state_natAdd_succ x₁ x₂ hmatch]; exact h₂.state_le_sMax t₂),
      Fin.addCases (by simpa using h₁.pCharge_nonneg) (by simpa using h₂.pCharge_nonneg),
      Fin.addCases (by simpa using h₁.pCharge_le_max) (by simpa using h₂.pCharge_le_max),
      Fin.addCases (by simpa using h₁.pDischarge_nonneg) (by simpa using h₂.pDischarge_nonneg),
      Fin.addCases (by simpa using h₁.pDischarge_le_max) (by simpa using h₂.pDischarge_le_max),
      Fin.addCases (by simpa using h₁.complementarity) (by simpa using h₂.complementarity)⟩

/-- Direct splicing feasibility constructor: if `x₁` is feasible from `s0`, `x₂` is feasible
from `x₁.state (Fin.last T₁)`, and `x₁.state (Fin.last T₁) = x₂.state 0`, then `x₁.splice x₂`
is feasible from `s0`. -/
theorem isFeasibleFrom_splice {dev : Device} {s0 : ℝ} {T₁ T₂ : ℕ}
    {x₁ : Schedule T₁} {x₂ : Schedule T₂} (hx₁ : IsFeasibleFrom dev s0 T₁ x₁)
    (hx₂ : IsFeasibleFrom dev (x₁.state (Fin.last T₁)) T₂ x₂)
    (hmatch : x₁.state (Fin.last T₁) = x₂.state 0) :
    IsFeasibleFrom dev s0 (T₁ + T₂) (x₁.splice x₂) :=
  (isFeasibleFrom_splice_iff dev s0 x₁ x₂ hmatch).mpr ⟨hx₁, hx₂⟩

/-- Additivity of the finite-horizon revenue objective under schedule splicing. -/
theorem objective_splice (dev : Device) {T₁ T₂ : ℕ} (price : Fin (T₁ + T₂) → ℝ)
    (x₁ : Schedule T₁) (x₂ : Schedule T₂) :
    objective dev (T₁ + T₂) price (x₁.splice x₂) =
      objective dev T₁ (fun t ↦ price (Fin.castAdd T₂ t)) x₁ +
        objective dev T₂ (fun t ↦ price (Fin.natAdd T₁ t)) x₂ := by
  simp only [objective, Fin.sum_univ_add]
  congr 1 <;> exact Finset.sum_congr rfl fun t _ ↦ by simp

/-! ### Product topologies, compactness, and optimal schedule attainment -/

/-- Product topology on finite-horizon schedules induced by
`(x.pCharge, x.pDischarge, x.state)`. -/
instance instTopologicalSpaceSchedule (T : ℕ) : TopologicalSpace (Schedule T) :=
  TopologicalSpace.induced (fun x : Schedule T ↦ (x.pCharge, x.pDischarge, x.state)) inferInstance

/-- Product topology on infinite-horizon schedules induced by
`(x.pCharge, x.pDischarge, x.state)`. -/
instance instTopologicalSpaceInfiniteSchedule : TopologicalSpace InfiniteSchedule :=
  TopologicalSpace.induced
    (fun x : InfiniteSchedule ↦ (x.pCharge, x.pDischarge, x.state)) inferInstance

private lemma continuous_schedule_proj {T : ℕ} :
    Continuous (fun x : Schedule T ↦ (x.pCharge, x.pDischarge, x.state)) := continuous_induced_dom

private lemma continuous_schedule_pCharge {T : ℕ} (t : Fin T) :
    Continuous (fun x : Schedule T ↦ x.pCharge t) :=
  (continuous_apply t).comp (continuous_fst.comp continuous_schedule_proj)

private lemma continuous_schedule_pDischarge {T : ℕ} (t : Fin T) :
    Continuous (fun x : Schedule T ↦ x.pDischarge t) :=
  (continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp continuous_schedule_proj))

private lemma continuous_schedule_state {T : ℕ} (t : Fin (T + 1)) :
    Continuous (fun x : Schedule T ↦ x.state t) :=
  (continuous_apply t).comp (continuous_snd.comp (continuous_snd.comp continuous_schedule_proj))

private lemma continuous_infiniteSchedule_proj :
    Continuous (fun x : InfiniteSchedule ↦ (x.pCharge, x.pDischarge, x.state)) :=
  continuous_induced_dom

private lemma continuous_infiniteSchedule_pCharge (t : ℕ) :
    Continuous (fun x : InfiniteSchedule ↦ x.pCharge t) :=
  (continuous_apply t).comp (continuous_fst.comp continuous_infiniteSchedule_proj)

private lemma continuous_infiniteSchedule_pDischarge (t : ℕ) :
    Continuous (fun x : InfiniteSchedule ↦ x.pDischarge t) :=
  (continuous_apply t).comp
    (continuous_fst.comp (continuous_snd.comp continuous_infiniteSchedule_proj))

private lemma continuous_infiniteSchedule_state (t : ℕ) :
    Continuous (fun x : InfiniteSchedule ↦ x.state t) :=
  (continuous_apply t).comp
    (continuous_snd.comp (continuous_snd.comp continuous_infiniteSchedule_proj))

/-- The finite-horizon objective functional `objective dev T price` is continuous on `Schedule T`.
-/
theorem continuous_objective (dev : Device) (T : ℕ) (price : Fin T → ℝ) :
    Continuous (objective dev T price) := by
  change Continuous
    (fun x : Schedule T ↦ ∑ t ∈ Finset.univ, dev.dt * price t * (x.pDischarge t - x.pCharge t))
  refine Finset.induction_on Finset.univ (by simp [continuous_const]) fun t _ hnot ih ↦ ?_
  simp_rw [Finset.sum_insert hnot]
  exact (continuous_const.mul
    ((continuous_schedule_pDischarge t).sub (continuous_schedule_pCharge t))).add ih

private lemma continuous_posPart_div (c : ℝ) : Continuous (fun r : ℝ ↦ max r 0 / c) :=
  (continuous_id.max continuous_const).div_const c

private lemma continuous_mul_negPart (c : ℝ) : Continuous (fun r : ℝ ↦ c * max (-r) 0) :=
  continuous_const.mul (continuous_neg.max continuous_const)

private lemma continuous_ofNetRate (dev : Device) (T : ℕ) (s0 : ℝ) :
    Continuous (Schedule.ofNetRate dev T s0) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk
    (continuous_pi fun t ↦ (continuous_posPart_div dev.etaCharge).comp (continuous_apply t))
    (Continuous.prodMk (continuous_pi fun t ↦ (continuous_mul_negPart dev.etaDischarge).comp
      (continuous_apply t)) (continuous_pi fun t ↦ ?_))
  induction t using Fin.induction with
  | zero => simp [Schedule.ofNetRate, continuous_const]
  | succ t ih =>
    simp_rw [Schedule.ofNetRate_state_succ, Schedule.ofNetRate_pCharge,
      Schedule.ofNetRate_pDischarge]
    exact (continuous_const.mul ih).add (continuous_const.mul ((continuous_const.mul
      ((continuous_posPart_div dev.etaCharge).comp (continuous_apply t))).sub
      (continuous_const.mul ((continuous_mul_negPart dev.etaDischarge).comp (continuous_apply t)))))

private lemma ofNetRate_eq_of_isFeasibleFrom {dev : Device} (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) {s0 : ℝ} {T : ℕ} {x : Schedule T}
    (hx : IsFeasibleFrom dev s0 T x) :
    Schedule.ofNetRate dev T s0
        (fun t ↦ dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t) = x := by
  ext t
  · exact (pCharge_eq_max_net hc hd (hx.pCharge_nonneg t) (hx.pDischarge_nonneg t)
      (hx.complementarity t)).symm
  · exact (pDischarge_eq_max_neg_net hc hd (hx.pCharge_nonneg t) (hx.pDischarge_nonneg t)
      (hx.complementarity t)).symm
  · induction t using Fin.induction with
    | zero => simpa using hx.state_zero.symm
    | succ t ih =>
      rw [Schedule.ofNetRate_state_succ_of_ne_zero dev hc.ne' hd.ne', ih, hx.state_succ t]

private lemma netRate_mem_Icc {etaC etaD pCMax pDMax pC pD : ℝ} (hc : 0 < etaC) (hd : 0 < etaD)
    (hpC1 : 0 ≤ pC) (hpC2 : pC ≤ pCMax) (hpD1 : 0 ≤ pD) (hpD2 : pD ≤ pDMax) :
    etaC * pC - (1 / etaD) * pD ∈ Set.Icc (-pDMax / etaD) (etaC * pCMax) :=
  ⟨by have := mul_le_mul_of_nonneg_left hpD2 (by positivity : 0 ≤ 1 / etaD)
      have := mul_nonneg hc.le hpC1; rw [show -pDMax / etaD = -((1 / etaD) * pDMax) by ring]
      linarith,
   by have := mul_le_mul_of_nonneg_left hpC2 hc.le
      have := mul_nonneg (by positivity : 0 ≤ 1 / etaD) hpD1; linarith⟩

private lemma isCompact_of_surjOn_netRate {ι Sched : Type*} [TopologicalSpace Sched] {a b : ℝ}
    (φ : (ι → Set.Icc a b) → Sched) (hφ : Continuous φ) {S : Set Sched} (hS : IsClosed S)
    (hsurj : ∀ x ∈ S, ∃ u, φ u = x) : IsCompact S := by
  rw [← show φ '' (φ ⁻¹' S) = S from Set.ext fun x ↦
    ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hx ↦ let ⟨u, hu⟩ := hsurj x hx; ⟨u, by simp [hu, hx], hu⟩⟩]
  exact (hS.preimage hφ).isCompact.image hφ

private lemma isClosed_storage_set {ι S : Type*} [TopologicalSpace S] (dev : Device) (initVal : ℝ)
    (s0 : S → ℝ) (hs0 : Continuous s0) (sPrev sNext pC pD : ι → S → ℝ)
    (hsPrev : ∀ t, Continuous (sPrev t)) (hsNext : ∀ t, Continuous (sNext t))
    (hpC : ∀ t, Continuous (pC t)) (hpD : ∀ t, Continuous (pD t)) :
    IsClosed {x : S | s0 x = initVal ∧
      (∀ t, sNext t x = dev.rho * sPrev t x +
        dev.dt * (dev.etaCharge * pC t x - (1 / dev.etaDischarge) * pD t x)) ∧
      (∀ t, dev.sMin ≤ sNext t x) ∧ (∀ t, sNext t x ≤ dev.sMax) ∧
      (∀ t, 0 ≤ pC t x) ∧ (∀ t, pC t x ≤ dev.pChargeMax) ∧
      (∀ t, 0 ≤ pD t x) ∧ (∀ t, pD t x ≤ dev.pDischargeMax) ∧
      (∀ t, pC t x * pD t x = 0)} := by
  rw [show {x : S | s0 x = initVal ∧
      (∀ t, sNext t x = dev.rho * sPrev t x +
        dev.dt * (dev.etaCharge * pC t x - (1 / dev.etaDischarge) * pD t x)) ∧
      (∀ t, dev.sMin ≤ sNext t x) ∧ (∀ t, sNext t x ≤ dev.sMax) ∧
      (∀ t, 0 ≤ pC t x) ∧ (∀ t, pC t x ≤ dev.pChargeMax) ∧
      (∀ t, 0 ≤ pD t x) ∧ (∀ t, pD t x ≤ dev.pDischargeMax) ∧ (∀ t, pC t x * pD t x = 0)} =
      {x : S | s0 x = initVal} ∩ (⋂ t, {x : S | sNext t x = dev.rho * sPrev t x +
        dev.dt * (dev.etaCharge * pC t x - (1 / dev.etaDischarge) * pD t x)}) ∩
      (⋂ t, {x : S | dev.sMin ≤ sNext t x}) ∩ (⋂ t, {x : S | sNext t x ≤ dev.sMax}) ∩
      (⋂ t, {x : S | 0 ≤ pC t x}) ∩ (⋂ t, {x : S | pC t x ≤ dev.pChargeMax}) ∩
      (⋂ t, {x : S | 0 ≤ pD t x}) ∩ (⋂ t, {x : S | pD t x ≤ dev.pDischargeMax}) ∩
      (⋂ t, {x : S | pC t x * pD t x = 0}) by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]; tauto]
  exact ((((((((isClosed_eq hs0 continuous_const).inter (isClosed_iInter fun t ↦
    isClosed_eq (hsNext t) ((continuous_const.mul (hsPrev t)).add (continuous_const.mul
      ((continuous_const.mul (hpC t)).sub (continuous_const.mul (hpD t))))))).inter
    (isClosed_iInter fun t ↦ isClosed_le continuous_const (hsNext t))).inter
    (isClosed_iInter fun t ↦ isClosed_le (hsNext t) continuous_const)).inter
    (isClosed_iInter fun t ↦ isClosed_le continuous_const (hpC t))).inter
    (isClosed_iInter fun t ↦ isClosed_le (hpC t) continuous_const)).inter
    (isClosed_iInter fun t ↦ isClosed_le continuous_const (hpD t))).inter
    (isClosed_iInter fun t ↦ isClosed_le (hpD t) continuous_const)).inter
    (isClosed_iInter fun t ↦ isClosed_eq ((hpC t).mul (hpD t)) continuous_const)

/-- The set of schedules feasible from `s0` is closed in the product topology on `Schedule T`. -/
theorem isClosed_feasibleFromSet (dev : Device) (s0 : ℝ) (T : ℕ) :
    IsClosed {x : Schedule T | IsFeasibleFrom dev s0 T x} := by
  simp_rw [isFeasibleFrom_iff]
  exact isClosed_storage_set dev s0 (fun x : Schedule T ↦ x.state 0) (continuous_schedule_state 0)
    (fun t (x : Schedule T) ↦ x.state t.castSucc) (fun t (x : Schedule T) ↦ x.state t.succ)
    (fun t (x : Schedule T) ↦ x.pCharge t) (fun t (x : Schedule T) ↦ x.pDischarge t)
    (fun t ↦ continuous_schedule_state t.castSucc) (fun t ↦ continuous_schedule_state t.succ)
    continuous_schedule_pCharge continuous_schedule_pDischarge

private lemma isCompact_image_of_closed_subset_feasibleFrom {dev : Device}
    (hc : 0 < dev.etaCharge) (hd : 0 < dev.etaDischarge) (s0 : ℝ) (T : ℕ)
    {S : Set (Schedule T)} (hS_closed : IsClosed S)
    (hS_sub : S ⊆ {x : Schedule T | IsFeasibleFrom dev s0 T x}) : IsCompact S := by
  refine isCompact_of_surjOn_netRate
    (fun u : Fin T → Set.Icc (-dev.pDischargeMax / dev.etaDischarge)
      (dev.etaCharge * dev.pChargeMax) ↦ Schedule.ofNetRate dev T s0 (fun t ↦ (u t).1))
    ((continuous_ofNetRate dev T s0).comp
      (continuous_pi fun t ↦ continuous_subtype_val.comp (continuous_apply t)))
    hS_closed fun x hxS ↦ ?_
  have hx := hS_sub hxS
  exact ⟨fun t ↦ ⟨dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t,
    netRate_mem_Icc hc hd (hx.pCharge_nonneg t) (hx.pCharge_le_max t)
      (hx.pDischarge_nonneg t) (hx.pDischarge_le_max t)⟩,
    ofNetRate_eq_of_isFeasibleFrom hc hd hx⟩

/-- For positive efficiencies, the set of schedules feasible from `s0` is compact in the product
topology on `Schedule T`. -/
theorem isCompact_feasibleFromSet {dev : Device} (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) (s0 : ℝ) (T : ℕ) :
    IsCompact {x : Schedule T | IsFeasibleFrom dev s0 T x} :=
  isCompact_image_of_closed_subset_feasibleFrom hc hd s0 T (isClosed_feasibleFromSet dev s0 T)
    Set.Subset.rfl

/-- For a valid device, the feasible schedule set `{x : Schedule T | IsFeasible dev T x}` is
compact. -/
theorem isCompact_feasibleSet {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    IsCompact {x : Schedule T | IsFeasible dev T x} :=
  isCompact_feasibleFromSet hdev.etaCharge_pos hdev.etaDischarge_pos dev.sInit T

/-- For positive efficiencies, the fixed-terminal-state feasible set
`{x : Schedule T | IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd}` is compact. -/
theorem isCompact_feasibleFromSet_fixedEnd {dev : Device} (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) (s0 sEnd : ℝ) (T : ℕ) :
    IsCompact {x : Schedule T | IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd} :=
  isCompact_image_of_closed_subset_feasibleFrom hc hd s0 T
    ((isClosed_feasibleFromSet dev s0 T).inter
      (isClosed_eq (continuous_schedule_state (Fin.last T)) continuous_const)) (fun _ hx ↦ hx.1)

private noncomputable def greedyMaintainStep (dev : Device) (s : ℝ) : ℝ :=
  max (-dev.pDischargeMax / dev.etaDischarge)
    (min (dev.etaCharge * dev.pChargeMax) ((dev.sMin - dev.rho * s) / dev.dt))

private lemma greedyMaintainStep_bounds {dev : Device} (hdev : dev.Valid) (s : ℝ) :
    -dev.pDischargeMax / dev.etaDischarge ≤ greedyMaintainStep dev s ∧
      greedyMaintainStep dev s ≤ dev.etaCharge * dev.pChargeMax :=
  ⟨le_max_left _ _, max_le ((div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hdev.pDischargeMax_pos.le) hdev.etaDischarge_pos.le).trans
    (mul_nonneg hdev.etaCharge_pos.le hdev.pChargeMax_pos.le)) (min_le_left _ _)⟩

private lemma greedyMaintainStep_next_state_mem {dev : Device} (hdev : dev.Valid) {s : ℝ}
    (hs1 : dev.sMin ≤ s) (hs2 : s ≤ dev.sMax) :
    dev.sMin ≤ dev.rho * s + dev.dt * greedyMaintainStep dev s ∧
      dev.rho * s + dev.dt * greedyMaintainStep dev s ≤ dev.sMax := by
  set uMin := -dev.pDischargeMax / dev.etaDischarge; set uMax := dev.etaCharge * dev.pChargeMax
  set z := (dev.sMin - dev.rho * s) / dev.dt
  have hdtz : dev.dt * z = dev.sMin - dev.rho * s := mul_div_cancel₀ _ hdev.dt_pos.ne'
  refine ⟨?_, ?_⟩
  · change dev.sMin ≤ dev.rho * s + dev.dt * max uMin (min uMax z)
    by_cases hz : z ≤ uMax
    · linarith [mul_le_mul_of_nonneg_left (show z ≤ max uMin (min uMax z) by
        rw [min_eq_right hz]; exact le_max_right _ _) hdev.dt_pos.le]
    · linarith [mul_le_mul_of_nonneg_left (show uMax ≤ max uMin (min uMax z) by
        rw [min_eq_left (le_of_not_ge hz)]; exact le_max_right _ _) hdev.dt_pos.le,
        mul_le_mul_of_nonneg_left hs1 hdev.rho_pos.le, hdev.sMin_maintainable]
  · change dev.rho * s + dev.dt * max uMin (min uMax z) ≤ dev.sMax
    by_cases hcase : min uMax z ≤ uMin
    · rw [max_eq_left hcase]
      have hdtu : dev.dt * uMin = -(dev.dt / dev.etaDischarge) * dev.pDischargeMax := by
        simp only [uMin]; ring
      linarith [mul_le_mul_of_nonneg_left hs2 hdev.rho_pos.le, hdev.sMax_maintainable]
    · rw [max_eq_right (le_of_not_ge hcase)]
      linarith [mul_le_mul_of_nonneg_left (min_le_right uMax z) hdev.dt_pos.le, hdev.sMin_le_sMax]

private noncomputable def greedyStateSeq (dev : Device) (s0 : ℝ) : ℕ → ℝ
  | 0 => s0
  | t + 1 =>
    dev.rho * greedyStateSeq dev s0 t + dev.dt * greedyMaintainStep dev (greedyStateSeq dev s0 t)

private lemma greedyStateSeq_bounds {dev : Device} (hdev : dev.Valid) {s0 : ℝ}
    (hs1 : dev.sMin ≤ s0) (hs2 : s0 ≤ dev.sMax) (t : ℕ) :
    dev.sMin ≤ greedyStateSeq dev s0 t ∧ greedyStateSeq dev s0 t ≤ dev.sMax := by
  induction t with
  | zero => exact ⟨hs1, hs2⟩
  | succ t ih => exact greedyMaintainStep_next_state_mem hdev ih.1 ih.2

private noncomputable def greedyInfiniteSchedule (dev : Device) (s0 : ℝ) : InfiniteSchedule where
  pCharge t := max (greedyMaintainStep dev (greedyStateSeq dev s0 t)) 0 / dev.etaCharge
  pDischarge t := dev.etaDischarge * max (-greedyMaintainStep dev (greedyStateSeq dev s0 t)) 0
  state := greedyStateSeq dev s0

private lemma greedyInfiniteSchedule_isInfiniteFeasible {dev : Device} (hdev : dev.Valid) :
    IsInfiniteFeasible dev (greedyInfiniteSchedule dev dev.sInit) := by
  have hc := hdev.etaCharge_pos; have hd := hdev.etaDischarge_pos
  refine ⟨rfl, fun t ↦ ?_,
    fun t ↦ (greedyStateSeq_bounds hdev hdev.sMin_le_sInit hdev.sInit_le_sMax (t + 1)).1,
    fun t ↦ (greedyStateSeq_bounds hdev hdev.sMin_le_sInit hdev.sInit_le_sMax (t + 1)).2,
    fun t ↦ div_nonneg (le_max_right _ _) hc.le, fun t ↦ ?_,
    fun t ↦ mul_nonneg hd.le (le_max_right _ _), fun t ↦ ?_, fun t ↦ ?_⟩
  · simp only [greedyInfiniteSchedule, greedyStateSeq]; rw [mul_div_cancel₀ _ hc.ne', ← mul_assoc,
      one_div_mul_cancel hd.ne', one_mul, max_zero_sub_max_neg_zero_eq_self]
  · simp only [greedyInfiniteSchedule]; rw [div_le_iff₀' hc]
    exact max_le (greedyMaintainStep_bounds hdev _).2 (mul_nonneg hc.le hdev.pChargeMax_pos.le)
  · simp only [greedyInfiniteSchedule]
    have hlb := (greedyMaintainStep_bounds hdev (greedyStateSeq dev dev.sInit t)).1
    exact (mul_le_mul_of_nonneg_left (max_le (by rw [neg_div] at hlb; linarith)
      (div_nonneg hdev.pDischargeMax_pos.le hd.le)) hd.le).trans_eq (mul_div_cancel₀ _ hd.ne')
  · simp only [greedyInfiniteSchedule]
    set u := greedyMaintainStep dev (greedyStateSeq dev dev.sInit t)
    rw [show (max u 0 / dev.etaCharge) * (dev.etaDischarge * max (-u) 0) =
      (dev.etaDischarge / dev.etaCharge) * (max u 0 * max (-u) 0) by ring,
      max_zero_mul_max_neg_zero, mul_zero]

/-- For a valid device, there always exists at least one infinite-horizon feasible schedule. -/
theorem nonempty_infiniteFeasibleSet {dev : Device} (hdev : dev.Valid) :
    {x : InfiniteSchedule | IsInfiniteFeasible dev x}.Nonempty :=
  ⟨greedyInfiniteSchedule dev dev.sInit, greedyInfiniteSchedule_isInfiniteFeasible hdev⟩

/-- For a valid device, there always exists at least one finite-horizon feasible schedule over any
horizon `T : ℕ`. -/
theorem nonempty_feasibleSet {dev : Device} (hdev : dev.Valid) (T : ℕ) :
    {x : Schedule T | IsFeasible dev T x}.Nonempty :=
  ⟨(greedyInfiniteSchedule dev dev.sInit).trunc T,
    (greedyInfiniteSchedule_isInfiniteFeasible hdev).trunc T⟩

/-- Attainment of an optimal finite-horizon schedule: for any valid storage device `dev`, horizon
`T`, and price vector `price`, there exists a feasible schedule `x` at which `objective dev T price`
attains its maximum on `{y : Schedule T | IsFeasible dev T y}`. -/
theorem exists_isMaxOn_objective (dev : Device) (hdev : dev.Valid) (T : ℕ) (price : Fin T → ℝ) :
    ∃ x : Schedule T, IsFeasible dev T x ∧
      IsMaxOn (objective dev T price) {y | IsFeasible dev T y} x :=
  (isCompact_feasibleSet hdev T).exists_isMaxOn (nonempty_feasibleSet hdev T)
    (continuous_objective dev T price).continuousOn

/-- Attainment of an optimal finite-horizon schedule with prescribed initial and terminal states:
for any valid storage device `dev`, horizon `T`, boundary states `s0, sEnd`, and price vector
`price`, whenever the fixed-endpoint feasible set
`{y : Schedule T | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd}` is nonempty,
there exists a schedule `x` in that set at which `objective dev T price` attains its maximum. -/
theorem exists_isMaxOn_objective_fixedEnd (dev : Device) (hdev : dev.Valid)
    (T : ℕ) (s0 sEnd : ℝ) (price : Fin T → ℝ)
    (hne : {x : Schedule T | IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd}.Nonempty) :
    ∃ x : Schedule T, IsFeasibleFrom dev s0 T x ∧ x.state (Fin.last T) = sEnd ∧
      IsMaxOn (objective dev T price)
        {y | IsFeasibleFrom dev s0 T y ∧ y.state (Fin.last T) = sEnd} x :=
  let ⟨x, ⟨hx, hxEnd⟩, hmax⟩ := (isCompact_feasibleFromSet_fixedEnd hdev.etaCharge_pos
    hdev.etaDischarge_pos s0 sEnd T).exists_isMaxOn hne
    (continuous_objective dev T price).continuousOn
  ⟨x, hx, hxEnd, hmax⟩

/-! ### Infinite-horizon summability, continuity, and attainment -/

private lemma norm_infiniteObj_term_le {dev : Device} (price : ℕ → ℝ) {x : InfiniteSchedule}
    (hx : IsInfiniteFeasible dev x) (t : ℕ) :
    ‖dev.dt * price t * (x.pDischarge t - x.pCharge t)‖ ≤
      |dev.dt| * (dev.pDischargeMax + dev.pChargeMax) * |price t| := by
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ((by rw [abs_of_nonneg
    (hx.pDischarge_nonneg t), abs_of_nonneg (hx.pCharge_nonneg t)] : |x.pDischarge t| +
    |x.pCharge t| = x.pDischarge t + x.pCharge t).trans_le (add_le_add (hx.pDischarge_le_max t)
    (hx.pCharge_le_max t)))) (by positivity)).trans_eq (by ring)

/-- If the price sequence is absolutely summable (`Summable fun t ↦ |price t|`), then the
infinite-horizon objective series is summable for every infinite-horizon feasible schedule `x`. -/
theorem summable_infiniteObj_of_summable_price (dev : Device) (price : ℕ → ℝ)
    (hprice : Summable (fun t ↦ |price t|)) {x : InfiniteSchedule}
    (hx : IsInfiniteFeasible dev x) :
    Summable (fun t ↦ dev.dt * price t * (x.pDischarge t - x.pCharge t)) :=
  Summable.of_norm_bounded (hprice.mul_left (|dev.dt| * (dev.pDischargeMax + dev.pChargeMax)))
    (norm_infiniteObj_term_le price hx)

/-- Under absolutely summable prices, the finite-horizon partial objectives `infinitePartialObj`
converge to `infiniteSeriesObj` as the horizon tends to infinity. -/
theorem tendsto_infinitePartialObj_of_summable_price (dev : Device) (price : ℕ → ℝ)
    (hprice : Summable (fun t ↦ |price t|)) {x : InfiniteSchedule}
    (hx : IsInfiniteFeasible dev x) :
    Filter.Tendsto (fun N ↦ infinitePartialObj dev price N x) Filter.atTop
      (nhds (infiniteSeriesObj dev price x)) :=
  (summable_infiniteObj_of_summable_price dev price hprice hx).tendsto_sum_tsum_nat

/-- Under absolutely summable prices, the infinite-horizon series objective `infiniteSeriesObj` is
continuous on the subtype `{x : InfiniteSchedule // IsInfiniteFeasible dev x}` equipped with the
subspace topology of the product space `InfiniteSchedule`. -/
theorem continuous_infiniteSeriesObj_of_summable_price (dev : Device) (price : ℕ → ℝ)
    (hprice : Summable (fun t ↦ |price t|)) :
    Continuous (fun x : {x : InfiniteSchedule // IsInfiniteFeasible dev x} ↦
      infiniteSeriesObj dev price x.1) := by
  have hf_cont : ∀ t : ℕ, Continuous (fun x : {x : InfiniteSchedule // IsInfiniteFeasible dev x} ↦
      dev.dt * price t * (x.1.pDischarge t - x.1.pCharge t)) := fun t ↦ continuous_const.mul
    (((continuous_infiniteSchedule_pDischarge t).comp continuous_subtype_val).sub
      ((continuous_infiniteSchedule_pCharge t).comp continuous_subtype_val))
  simpa only [infiniteSeriesObj] using continuous_tsum hf_cont
    (hprice.mul_left (|dev.dt| * (dev.pDischargeMax + dev.pChargeMax)))
    (fun t x ↦ norm_infiniteObj_term_le price x.2 t)

/-- Under absolutely summable prices, `infiniteSeriesObj dev price` is `ContinuousOn` the
infinite-horizon feasible set `{x : InfiniteSchedule | IsInfiniteFeasible dev x}`. -/
theorem continuousOn_infiniteSeriesObj_of_summable_price (dev : Device) (price : ℕ → ℝ)
    (hprice : Summable (fun t ↦ |price t|)) :
    ContinuousOn (infiniteSeriesObj dev price) {x : InfiniteSchedule | IsInfiniteFeasible dev x} :=
  continuousOn_iff_continuous_domRestrict.mpr
    (continuous_infiniteSeriesObj_of_summable_price dev price hprice)

private noncomputable def infiniteOfNetRate (dev : Device) (u : ℕ → ℝ) : InfiniteSchedule where
  pCharge t := max (u t) 0 / dev.etaCharge
  pDischarge t := dev.etaDischarge * max (-u t) 0
  state := Nat.rec dev.sInit (fun t s ↦ dev.rho * s + dev.dt *
    (dev.etaCharge * (max (u t) 0 / dev.etaCharge) -
      (1 / dev.etaDischarge) * (dev.etaDischarge * max (-u t) 0)))

private lemma continuous_infiniteOfNetRate (dev : Device) : Continuous (infiniteOfNetRate dev) := by
  rw [continuous_induced_rng]
  refine Continuous.prodMk
    (continuous_pi fun t ↦ (continuous_posPart_div dev.etaCharge).comp (continuous_apply t))
    (Continuous.prodMk (continuous_pi fun t ↦ (continuous_mul_negPart dev.etaDischarge).comp
      (continuous_apply t)) (continuous_pi fun t ↦ ?_))
  induction t with
  | zero => exact continuous_const
  | succ t ih => exact (continuous_const.mul ih).add (continuous_const.mul ((continuous_const.mul
    ((continuous_posPart_div dev.etaCharge).comp (continuous_apply t))).sub
    (continuous_const.mul ((continuous_mul_negPart dev.etaDischarge).comp (continuous_apply t)))))

/-- For positive efficiencies, the set of infinite-horizon feasible schedules is compact in the
product topology on `InfiniteSchedule`. -/
theorem isCompact_infiniteFeasibleSet {dev : Device} (hc : 0 < dev.etaCharge)
    (hd : 0 < dev.etaDischarge) :
    IsCompact {x : InfiniteSchedule | IsInfiniteFeasible dev x} := by
  refine isCompact_of_surjOn_netRate
    (fun u : ℕ → Set.Icc (-dev.pDischargeMax / dev.etaDischarge)
      (dev.etaCharge * dev.pChargeMax) ↦ infiniteOfNetRate dev (fun t ↦ (u t).1))
    ((continuous_infiniteOfNetRate dev).comp
      (continuous_pi fun t ↦ continuous_subtype_val.comp (continuous_apply t)))
    (by simp_rw [isInfiniteFeasible_iff]
        exact isClosed_storage_set dev dev.sInit (fun x : InfiniteSchedule ↦ x.state 0)
          (continuous_infiniteSchedule_state 0) (fun t (x : InfiniteSchedule) ↦ x.state t)
          (fun t (x : InfiniteSchedule) ↦ x.state (t + 1))
          (fun t (x : InfiniteSchedule) ↦ x.pCharge t)
          (fun t (x : InfiniteSchedule) ↦ x.pDischarge t) continuous_infiniteSchedule_state
          (fun t ↦ continuous_infiniteSchedule_state (t + 1))
          continuous_infiniteSchedule_pCharge continuous_infiniteSchedule_pDischarge)
    fun x hx ↦ ⟨fun t ↦ ⟨dev.etaCharge * x.pCharge t - (1 / dev.etaDischarge) * x.pDischarge t,
      netRate_mem_Icc hc hd (hx.pCharge_nonneg t) (hx.pCharge_le_max t)
        (hx.pDischarge_nonneg t) (hx.pDischarge_le_max t)⟩, ?_⟩
  ext t <;> [
    exact (pCharge_eq_max_net hc hd (hx.pCharge_nonneg t) (hx.pDischarge_nonneg t)
      (hx.complementarity t)).symm;
    exact (pDischarge_eq_max_neg_net hc hd (hx.pCharge_nonneg t) (hx.pDischarge_nonneg t)
      (hx.complementarity t)).symm;
    induction t with
    | zero => exact hx.state_zero.symm
    | succ t ih =>
      simp only [infiniteOfNetRate] at ih ⊢; rw [ih, mul_div_cancel₀ _ hc.ne', ← mul_assoc,
        one_div_mul_cancel hd.ne', one_mul, max_zero_sub_max_neg_zero_eq_self, hx.state_succ t]]

/-- Attainment of an optimal infinite-horizon schedule: for any valid storage device `dev` and
absolutely summable price sequence `price`, there exists an infinite-horizon feasible schedule `x`
at which `infiniteSeriesObj dev price` attains its maximum on
`{y : InfiniteSchedule | IsInfiniteFeasible dev y}`. -/
theorem exists_isMaxOn_infiniteSeriesObj (dev : Device) (hdev : dev.Valid)
    (price : ℕ → ℝ) (hprice : Summable (fun t ↦ |price t|)) :
    ∃ x : InfiniteSchedule, IsInfiniteFeasible dev x ∧
      IsMaxOn (infiniteSeriesObj dev price) {y | IsInfiniteFeasible dev y} x :=
  (isCompact_infiniteFeasibleSet hdev.etaCharge_pos
    hdev.etaDischarge_pos).exists_isMaxOn (nonempty_infiniteFeasibleSet hdev)
    (continuousOn_infiniteSeriesObj_of_summable_price dev price hprice)

/-! ### Non-vacuity witness -/

/-- Non-vacuity witness: there exists a valid storage device with strictly positive `sMin < sMax`,
lossy retention `rho < 1`, asymmetric efficiencies `< 1`, nontrivial feasible finite- and
infinite-horizon schedules, and nonempty fixed-endpoint feasible sets. -/
theorem exists_valid_device_and_feasible_schedules :
    ∃ (dev : Device) (xFin : Schedule 2) (xInf : InfiniteSchedule),
      dev.Valid ∧ 0 < dev.sMin ∧ dev.sMin < dev.sMax ∧ dev.rho < 1 ∧
        dev.roundTripEff < 1 ∧ IsFeasible dev 2 xFin ∧ IsInfiniteFeasible dev xInf ∧
        {y : Schedule 2 | IsFeasibleFrom dev dev.sInit 2 y ∧
          y.state (Fin.last 2) = xFin.state (Fin.last 2)}.Nonempty := by
  let dev : Device := ⟨1, 10, 100, 50, 20, 25, 9 / 10, 4 / 5, 9 / 10⟩
  have hdev : dev.Valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [dev]
  obtain ⟨xInf, hxInf⟩ := nonempty_infiniteFeasibleSet hdev
  refine ⟨dev, xInf.trunc 2, xInf, hdev, ?_, ?_, ?_, ?_, hxInf.trunc 2, hxInf,
    ⟨xInf.trunc 2, hxInf.trunc 2, rfl⟩⟩ <;> norm_num [dev, Device.roundTripEff]

end EnergyStorage
