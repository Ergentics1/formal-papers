module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Complex.Basic

/-!
# Baseband Non-Orthogonal Multiple Access (NOMA) Channels and QoS Power Allocation

This module formalizes the baseband signal models, achievable rate calculus, successive
interference cancellation (SIC) sum-rate chain rules, exact downlink quality-of-service (QoS)
power-allocation thresholds, and multi-cluster energy efficiency for power-domain non-orthogonal
multiple access (NOMA) over complex fading channels. It distinguishes the **downlink** broadcast
channel (where desired signal and uncancelled interference at receiver `g` share the same channel
gain `g`, and SIC decodes weak-first) from the **uplink** multiple-access channel (where each
transmitter `u` traverses its own channel gain `g u` to the base station).

## Main declarations

- **Baseband superposition and achievable rates**:
  `PaperLib.InformationTheory.NomaChannel.superposedSignal` (uplink MAC),
  `PaperLib.InformationTheory.NomaChannel.downlinkSuperposedSignal` (downlink BC),
  `PaperLib.InformationTheory.NomaChannel.downlinkSuperposedSignal_eq_superposedSignal`,
  `PaperLib.InformationTheory.NomaChannel.normSq_receivedTerm_eq`,
  `PaperLib.InformationTheory.NomaChannel.omaRate`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate`,
  `PaperLib.InformationTheory.NomaChannel.nomaInterfRate` (downlink SINR),
  `PaperLib.InformationTheory.NomaChannel.uplinkNomaInterfRate` (uplink MAC SINR), together with
  zero-signal `@[simp]` identities, nonnegativity (`omaRate_nonneg`, `nomaCleanRate_nonneg`,
  `nomaInterfRate_nonneg`, `uplinkNomaInterfRate_nonneg`), monotonicity in power and channel
  norm-squared, and anti-monotonicity in interference and noise variance.
- **Downlink weak-first and uplink MAC SIC sum-rate chain rules and capacity dominance**:
  `PaperLib.InformationTheory.NomaChannel.nomaInterfRate_le_of_normSq_le`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_nomaInterfRate`,
  `PaperLib.InformationTheory.NomaChannel.le_nomaCleanRate_add_nomaInterfRate`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_nomaInterfRate_le`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_nomaInterfRate_strictMono_split`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_uplinkNomaInterfRate`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_uplinkNomaInterfRate_comm`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_uplinkNomaInterfRate_le`, and
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_add_uplinkNomaInterfRate_strictMono_split`.
- **Exact downlink QoS thresholds and convex-combination power allocation**:
  `PaperLib.InformationTheory.NomaChannel.qosThreshold`,
  `PaperLib.InformationTheory.NomaChannel.nomaCleanRate_ge_omaRate_iff`,
  `PaperLib.InformationTheory.NomaChannel.nomaInterfRate_ge_omaRate_iff`,
  `PaperLib.InformationTheory.NomaChannel.qosSplitFactor`,
  `PaperLib.InformationTheory.NomaChannel.qosSplitFactor_mem_Icc`,
  `PaperLib.InformationTheory.NomaChannel.qosSplitFactor_lt_half`,
  `PaperLib.InformationTheory.NomaChannel.qosSplitFactor_strictMono_beta2`,
  `PaperLib.InformationTheory.NomaChannel.sicWeakFirst_qos_of_qosSplitFactor`, and
  `PaperLib.InformationTheory.NomaChannel.not_nomaInterfRate_ge_omaRate_of_qosSplitFactor`.
- **Multi-cluster energy efficiency and swapped-SIC counterexample**:
  `PaperLib.InformationTheory.NomaChannel.clusterEnergyEfficiency`,
  `PaperLib.InformationTheory.NomaChannel.networkEnergyEfficiency`,
  `PaperLib.InformationTheory.NomaChannel.networkEnergyEfficiency_nonneg`,
  `PaperLib.InformationTheory.NomaChannel.networkEnergyEfficiency_le_of_power_ge`, and
  `PaperLib.InformationTheory.NomaChannel.sampleNomaPair_swappedSic_counterexample`.
-/

public section

namespace PaperLib.InformationTheory.NomaChannel

/-! ### 1. Baseband Superposition Signal and Achievable Rate Calculus -/

section BasebandRates

/-- Complex baseband received signal at the base station for uplink NOMA, formed by superposing
transmissions from users in `s` with per-user channel gains `g`, transmit powers `p`, baseband
symbols `sym`, and additive noise `noise`. -/
noncomputable def superposedSignal {ι : Type*} (s : Finset ι) (g : ι → ℂ) (p : ι → ℝ)
    (sym : ι → ℂ) (noise : ℂ) : ℂ :=
  (∑ u ∈ s, g u * ((Real.sqrt (p u) : ℝ) : ℂ) * sym u) + noise

/-- Definitional equation for `superposedSignal`. -/
theorem superposedSignal_def {ι : Type*} (s : Finset ι) (g : ι → ℂ) (p : ι → ℝ)
    (sym : ι → ℂ) (noise : ℂ) :
    superposedSignal s g p sym noise =
      (∑ u ∈ s, g u * ((Real.sqrt (p u) : ℝ) : ℂ) * sym u) + noise := by
  rfl

@[simp]
theorem superposedSignal_empty {ι : Type*} (g : ι → ℂ) (p : ι → ℝ) (sym : ι → ℂ) (noise : ℂ) :
    superposedSignal ∅ g p sym noise = noise := by
  simp [superposedSignal_def]

@[simp]
theorem superposedSignal_zero_power {ι : Type*} (s : Finset ι) (g : ι → ℂ) (sym : ι → ℂ)
    (noise : ℂ) :
    superposedSignal s g 0 sym noise = noise := by
  simp [superposedSignal_def]

@[simp]
theorem superposedSignal_zero_gain {ι : Type*} (s : Finset ι) (p : ι → ℝ) (sym : ι → ℂ)
    (noise : ℂ) :
    superposedSignal s 0 p sym noise = noise := by
  simp [superposedSignal_def]

@[simp]
theorem superposedSignal_zero_sym {ι : Type*} (s : Finset ι) (g : ι → ℂ) (p : ι → ℝ)
    (noise : ℂ) :
    superposedSignal s g p 0 noise = noise := by
  simp [superposedSignal_def]

/-- Inserting a fresh user `u ∉ s` into `superposedSignal` adds `u`'s faded symbol term. -/
theorem superposedSignal_insert {ι : Type*} [DecidableEq ι] {u : ι} {s : Finset ι}
    (hu : u ∉ s) (g : ι → ℂ) (p : ι → ℝ) (sym : ι → ℂ) (noise : ℂ) :
    superposedSignal (insert u s) g p sym noise =
      g u * ((Real.sqrt (p u) : ℝ) : ℂ) * sym u + superposedSignal s g p sym noise := by
  rw [superposedSignal_def, Finset.sum_insert hu, superposedSignal_def, add_assoc]

/-- Two-user specialization of `superposedSignal` for distinct users `u₁ ≠ u₂`. -/
theorem superposedSignal_pair {ι : Type*} [DecidableEq ι] {u₁ u₂ : ι} (hne : u₁ ≠ u₂)
    (g : ι → ℂ) (p : ι → ℝ) (sym : ι → ℂ) (noise : ℂ) :
    superposedSignal {u₁, u₂} g p sym noise =
      g u₁ * ((Real.sqrt (p u₁) : ℝ) : ℂ) * sym u₁ +
        g u₂ * ((Real.sqrt (p u₂) : ℝ) : ℂ) * sym u₂ + noise := by
  rw [superposedSignal_def, Finset.sum_pair hne, add_assoc]

/-- Complex baseband received signal at a downlink NOMA receiver with channel gain `g`, receiving
the base station's superposition of users in `s` with transmit powers `p`, baseband symbols `sym`,
and additive receiver noise `noise`. -/
noncomputable def downlinkSuperposedSignal {ι : Type*} (s : Finset ι) (g : ℂ) (p : ι → ℝ)
    (sym : ι → ℂ) (noise : ℂ) : ℂ :=
  g * (∑ u ∈ s, ((Real.sqrt (p u) : ℝ) : ℂ) * sym u) + noise

/-- Definitional equation for `downlinkSuperposedSignal`. -/
theorem downlinkSuperposedSignal_def {ι : Type*} (s : Finset ι) (g : ℂ) (p : ι → ℝ)
    (sym : ι → ℂ) (noise : ℂ) :
    downlinkSuperposedSignal s g p sym noise =
      g * (∑ u ∈ s, ((Real.sqrt (p u) : ℝ) : ℂ) * sym u) + noise := by
  rfl

/-- Downlink superposition equals `superposedSignal` with constant channel `fun _ ↦ g`, showing
why both desired and interfering user signals traverse the receiver's own channel gain `g`. -/
theorem downlinkSuperposedSignal_eq_superposedSignal {ι : Type*} (s : Finset ι) (g : ℂ)
    (p : ι → ℝ) (sym : ι → ℂ) (noise : ℂ) :
    downlinkSuperposedSignal s g p sym noise =
      superposedSignal s (fun _ ↦ g) p sym noise := by
  rw [downlinkSuperposedSignal_def, superposedSignal_def, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

/-- Instantaneous received signal power of a single user with nonnegative power `p` and
unit-energy baseband symbol `Complex.normSq sym = 1` equals `p * Complex.normSq g`. -/
theorem normSq_receivedTerm_eq (g sym : ℂ) {p : ℝ} (hp : 0 ≤ p)
    (hsym : Complex.normSq sym = 1) :
    Complex.normSq (g * ((Real.sqrt p : ℝ) : ℂ) * sym) = p * Complex.normSq g := by
  rw [Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hp,
    hsym, mul_one, mul_comm]

/-- Symmetric orthogonal multiple access (OMA) achievable rate (in bits per channel use) for a
user with transmit power `p`, complex channel gain `g`, and noise variance `noiseVar`. -/
noncomputable def omaRate (p : ℝ) (g : ℂ) (noiseVar : ℝ) : ℝ :=
  Real.logb 2 (1 + (p / noiseVar) * Complex.normSq g) / 2

/-- Definitional equation for `omaRate`. -/
theorem omaRate_def (p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    omaRate p g noiseVar = Real.logb 2 (1 + (p / noiseVar) * Complex.normSq g) / 2 := by
  rfl

/-- Interference-free NOMA achievable rate (in bits per channel use) for a user decoded after
successive interference cancellation with power fraction `δ`, total power `p`, channel gain `g`,
and noise variance `noiseVar`. -/
noncomputable def nomaCleanRate (δ p : ℝ) (g : ℂ) (noiseVar : ℝ) : ℝ :=
  Real.logb 2 (1 + (δ * p / noiseVar) * Complex.normSq g)

/-- Definitional equation for `nomaCleanRate`. -/
theorem nomaCleanRate_def (δ p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaCleanRate δ p g noiseVar = Real.logb 2 (1 + (δ * p / noiseVar) * Complex.normSq g) := by
  rfl

/-- Interference-limited downlink NOMA achievable rate (in bits per channel use) at a receiver
with channel gain `g`, decoding a signal of power fraction `δSig` in the presence of co-channel
uncancelled interference of power fraction `δInt` (which traverses the same channel `g`), with
total power `p` and noise variance `noiseVar`. -/
noncomputable def nomaInterfRate (δSig δInt p : ℝ) (g : ℂ) (noiseVar : ℝ) : ℝ :=
  Real.logb 2 (1 + (δSig * p * Complex.normSq g) / (δInt * p * Complex.normSq g + noiseVar))

/-- Definitional equation for `nomaInterfRate`. -/
theorem nomaInterfRate_def (δSig δInt p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaInterfRate δSig δInt p g noiseVar =
      Real.logb 2 (1 + (δSig * p * Complex.normSq g) /
        (δInt * p * Complex.normSq g + noiseVar)) := by
  rfl

/-- Interference-limited uplink NOMA (Gaussian MAC) achievable rate (in bits per channel use) at
the base station for a user with channel gain `gSig` and signal power fraction `δSig`, decoded
while treating an interfering user with channel gain `gInt` and power fraction `δInt` as noise,
with total power `p` and noise variance `noiseVar`. -/
noncomputable def uplinkNomaInterfRate (δSig δInt p : ℝ) (gSig gInt : ℂ)
    (noiseVar : ℝ) : ℝ :=
  Real.logb 2 (1 + (δSig * p * Complex.normSq gSig) /
    (δInt * p * Complex.normSq gInt + noiseVar))

/-- Definitional equation for `uplinkNomaInterfRate`. -/
theorem uplinkNomaInterfRate_def (δSig δInt p : ℝ) (gSig gInt : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig δInt p gSig gInt noiseVar =
      Real.logb 2 (1 + (δSig * p * Complex.normSq gSig) /
        (δInt * p * Complex.normSq gInt + noiseVar)) := by
  rfl

@[simp]
theorem omaRate_zero_power (g : ℂ) (noiseVar : ℝ) : omaRate 0 g noiseVar = 0 := by
  simp [omaRate_def]

@[simp]
theorem omaRate_zero_gain (p noiseVar : ℝ) : omaRate p 0 noiseVar = 0 := by
  simp [omaRate_def]

@[simp]
theorem nomaCleanRate_zero_fraction (p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaCleanRate 0 p g noiseVar = 0 := by
  simp [nomaCleanRate_def]

@[simp]
theorem nomaCleanRate_zero_power (δ : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaCleanRate δ 0 g noiseVar = 0 := by
  simp [nomaCleanRate_def]

@[simp]
theorem nomaCleanRate_zero_gain (δ p noiseVar : ℝ) : nomaCleanRate δ p 0 noiseVar = 0 := by
  simp [nomaCleanRate_def]

@[simp]
theorem nomaInterfRate_zero_sig (δInt p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaInterfRate 0 δInt p g noiseVar = 0 := by
  simp [nomaInterfRate_def]

@[simp]
theorem nomaInterfRate_zero_power (δSig δInt : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaInterfRate δSig δInt 0 g noiseVar = 0 := by
  simp [nomaInterfRate_def]

@[simp]
theorem nomaInterfRate_zero_gain (δSig δInt p noiseVar : ℝ) :
    nomaInterfRate δSig δInt p 0 noiseVar = 0 := by
  simp [nomaInterfRate_def]

@[simp]
theorem nomaInterfRate_zero_interf (δSig p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    nomaInterfRate δSig 0 p g noiseVar = nomaCleanRate δSig p g noiseVar := by
  simp [nomaInterfRate_def, nomaCleanRate_def, div_mul_eq_mul_div]

@[simp]
theorem uplinkNomaInterfRate_self (δSig δInt p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig δInt p g g noiseVar = nomaInterfRate δSig δInt p g noiseVar := by
  rfl

@[simp]
theorem uplinkNomaInterfRate_zero_sig (δInt p : ℝ) (gSig gInt : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate 0 δInt p gSig gInt noiseVar = 0 := by
  simp [uplinkNomaInterfRate_def]

@[simp]
theorem uplinkNomaInterfRate_zero_power (δSig δInt : ℝ) (gSig gInt : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig δInt 0 gSig gInt noiseVar = 0 := by
  simp [uplinkNomaInterfRate_def]

@[simp]
theorem uplinkNomaInterfRate_zero_sigGain (δSig δInt p : ℝ) (gInt : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig δInt p 0 gInt noiseVar = 0 := by
  simp [uplinkNomaInterfRate_def]

@[simp]
theorem uplinkNomaInterfRate_zero_interf (δSig p : ℝ) (gSig gInt : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig 0 p gSig gInt noiseVar = nomaCleanRate δSig p gSig noiseVar := by
  simp [uplinkNomaInterfRate_def, nomaCleanRate_def, div_mul_eq_mul_div]

@[simp]
theorem uplinkNomaInterfRate_zero_intGain (δSig δInt p : ℝ) (gSig : ℂ) (noiseVar : ℝ) :
    uplinkNomaInterfRate δSig δInt p gSig 0 noiseVar = nomaCleanRate δSig p gSig noiseVar := by
  simp [uplinkNomaInterfRate_def, nomaCleanRate_def, div_mul_eq_mul_div]

/-- Symmetric OMA achieves exactly half the full-power interference-free NOMA rate. -/
theorem omaRate_eq_half_nomaCleanRate (p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    omaRate p g noiseVar = nomaCleanRate 1 p g noiseVar / 2 := by
  rw [omaRate_def, nomaCleanRate_def, one_mul]

private lemma logb2_one_add_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.logb 2 (1 + x) :=
  Real.logb_nonneg (by norm_num) (le_add_of_nonneg_right hx)

private lemma logb2_one_add_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    Real.logb 2 (1 + x) ≤ Real.logb 2 (1 + y) :=
  Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)

private lemma div_linear_le_div_linear {c d N x y : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hN : 0 < N)
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    (c * x) / (d * x + N) ≤ (c * y) / (d * y + N) := by
  have hy : 0 ≤ y := hx.trans hxy
  have hden₁ : 0 < d * x + N := by positivity
  have hden₂ : 0 < d * y + N := by positivity
  rw [div_le_div_iff₀ hden₁ hden₂]
  have hdiff : c * y * (d * x + N) - c * x * (d * y + N) = c * N * (y - x) := by ring
  nlinarith [mul_nonneg (mul_nonneg hc hN.le) (sub_nonneg.mpr hxy)]

/-- Nonnegativity of `omaRate` for nonnegative power and positive noise variance. -/
theorem omaRate_nonneg {p : ℝ} {g : ℂ} {noiseVar : ℝ} (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    0 ≤ omaRate p g noiseVar := by
  rw [omaRate_def]
  exact div_nonneg (logb2_one_add_nonneg (mul_nonneg (div_nonneg hp hN.le)
    (Complex.normSq_nonneg g))) (by norm_num)

/-- Nonnegativity of `nomaCleanRate` for nonnegative power fraction, power, and positive noise. -/
theorem nomaCleanRate_nonneg {δ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    0 ≤ nomaCleanRate δ p g noiseVar := by
  rw [nomaCleanRate_def]
  exact logb2_one_add_nonneg (mul_nonneg (div_nonneg (mul_nonneg hδ hp) hN.le)
    (Complex.normSq_nonneg g))

/-- Nonnegativity of `nomaInterfRate` for nonnegative fractions, power, and positive noise. -/
theorem nomaInterfRate_nonneg {δSig δInt p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    0 ≤ nomaInterfRate δSig δInt p g noiseVar := by
  rw [nomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq g :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg g)
  have hden : 0 ≤ δInt * p * Complex.normSq g + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg g)
    linarith
  exact logb2_one_add_nonneg (div_nonneg hnum hden)

/-- Monotonicity of `omaRate` in transmit power `p` on `[0, ∞)`. -/
theorem omaRate_mono_power {p₁ p₂ : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hN : 0 < noiseVar) :
    omaRate p₁ g noiseVar ≤ omaRate p₂ g noiseVar := by
  rw [omaRate_def, omaRate_def]
  refine div_le_div_of_nonneg_right (logb2_one_add_le ?_ ?_) (by norm_num)
  · exact mul_nonneg (div_nonneg hp₁ hN.le) (Complex.normSq_nonneg g)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hp hN.le)
      (Complex.normSq_nonneg g)

/-- Monotonicity of `omaRate` in channel gain norm-squared `Complex.normSq g`. -/
theorem omaRate_mono_normSq {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hp : 0 ≤ p) (hg : Complex.normSq g₁ ≤ Complex.normSq g₂) (hN : 0 < noiseVar) :
    omaRate p g₁ noiseVar ≤ omaRate p g₂ noiseVar := by
  rw [omaRate_def, omaRate_def]
  refine div_le_div_of_nonneg_right (logb2_one_add_le ?_ ?_) (by norm_num)
  · exact mul_nonneg (div_nonneg hp hN.le) (Complex.normSq_nonneg g₁)
  · exact mul_le_mul_of_nonneg_left hg (div_nonneg hp hN.le)

/-- Anti-monotonicity of `omaRate` in positive receiver noise variance `noiseVar`. -/
theorem omaRate_anti_noiseVar {p : ℝ} {g : ℂ} {noiseVar₁ noiseVar₂ : ℝ}
    (hp : 0 ≤ p) (hN₁ : 0 < noiseVar₁) (hN : noiseVar₁ ≤ noiseVar₂) :
    omaRate p g noiseVar₂ ≤ omaRate p g noiseVar₁ := by
  rw [omaRate_def, omaRate_def]
  refine div_le_div_of_nonneg_right (logb2_one_add_le ?_ ?_) (by norm_num)
  · exact mul_nonneg (div_nonneg hp (hN₁.trans_le hN).le) (Complex.normSq_nonneg g)
  · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hp hN₁ hN)
      (Complex.normSq_nonneg g)

/-- Monotonicity of `nomaCleanRate` in power fraction `δ` on `[0, ∞)`. -/
theorem nomaCleanRate_mono_fraction {δ₁ δ₂ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ : δ₁ ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    nomaCleanRate δ₁ p g noiseVar ≤ nomaCleanRate δ₂ p g noiseVar := by
  rw [nomaCleanRate_def, nomaCleanRate_def]
  refine logb2_one_add_le (mul_nonneg (div_nonneg (mul_nonneg hδ₁ hp) hN.le)
    (Complex.normSq_nonneg g)) ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hδ hp) hN.le)
    (Complex.normSq_nonneg g)

/-- Monotonicity of `nomaCleanRate` in total power `p` on `[0, ∞)`. -/
theorem nomaCleanRate_mono_power {δ p₁ p₂ : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδ : 0 ≤ δ) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hN : 0 < noiseVar) :
    nomaCleanRate δ p₁ g noiseVar ≤ nomaCleanRate δ p₂ g noiseVar := by
  rw [nomaCleanRate_def, nomaCleanRate_def]
  refine logb2_one_add_le (mul_nonneg (div_nonneg (mul_nonneg hδ hp₁) hN.le)
    (Complex.normSq_nonneg g)) ?_
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp hδ) hN.le)
    (Complex.normSq_nonneg g)

/-- Monotonicity of `nomaCleanRate` in channel gain norm-squared `Complex.normSq g`. -/
theorem nomaCleanRate_mono_normSq {δ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hg : Complex.normSq g₁ ≤ Complex.normSq g₂) (hN : 0 < noiseVar) :
    nomaCleanRate δ p g₁ noiseVar ≤ nomaCleanRate δ p g₂ noiseVar := by
  rw [nomaCleanRate_def, nomaCleanRate_def]
  have hsn : 0 ≤ δ * p / noiseVar := div_nonneg (mul_nonneg hδ hp) hN.le
  exact logb2_one_add_le (mul_nonneg hsn (Complex.normSq_nonneg g₁))
    (mul_le_mul_of_nonneg_left hg hsn)

/-- Anti-monotonicity of `nomaCleanRate` in positive receiver noise variance `noiseVar`. -/
theorem nomaCleanRate_anti_noiseVar {δ p : ℝ} {g : ℂ} {noiseVar₁ noiseVar₂ : ℝ}
    (hδ : 0 ≤ δ) (hp : 0 ≤ p) (hN₁ : 0 < noiseVar₁) (hN : noiseVar₁ ≤ noiseVar₂) :
    nomaCleanRate δ p g noiseVar₂ ≤ nomaCleanRate δ p g noiseVar₁ := by
  rw [nomaCleanRate_def, nomaCleanRate_def]
  refine logb2_one_add_le (mul_nonneg (div_nonneg (mul_nonneg hδ hp) (hN₁.trans_le hN).le)
    (Complex.normSq_nonneg g)) ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (mul_nonneg hδ hp) hN₁ hN)
    (Complex.normSq_nonneg g)

/-- Monotonicity of `nomaInterfRate` in signal power fraction `δSig` on `[0, ∞)`. -/
theorem nomaInterfRate_mono_sig {δSig₁ δSig₂ δInt p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδSig₁ : 0 ≤ δSig₁) (hδSig : δSig₁ ≤ δSig₂) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hN : 0 < noiseVar) :
    nomaInterfRate δSig₁ δInt p g noiseVar ≤ nomaInterfRate δSig₂ δInt p g noiseVar := by
  rw [nomaInterfRate_def, nomaInterfRate_def]
  have hden : 0 ≤ δInt * p * Complex.normSq g + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg g)
    linarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig₁ hp) (Complex.normSq_nonneg g)) hden) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδSig hp) (Complex.normSq_nonneg g))
    hden

/-- Anti-monotonicity of `nomaInterfRate` in interference power fraction `δInt` on `[0, ∞)`. -/
theorem nomaInterfRate_anti_interf {δSig δInt₁ δInt₂ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt₁ : 0 ≤ δInt₁) (hδInt : δInt₁ ≤ δInt₂) (hp : 0 ≤ p)
    (hN : 0 < noiseVar) :
    nomaInterfRate δSig δInt₂ p g noiseVar ≤ nomaInterfRate δSig δInt₁ p g noiseVar := by
  rw [nomaInterfRate_def, nomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq g :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg g)
  have hden₁ : 0 < δInt₁ * p * Complex.normSq g + noiseVar := by
    have h1 : 0 ≤ δInt₁ * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg hδInt₁ hp) (Complex.normSq_nonneg g)
    linarith
  have hden₂ : 0 ≤ δInt₂ * p * Complex.normSq g + noiseVar := by
    have h1 : 0 ≤ δInt₂ * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg (hδInt₁.trans hδInt) hp) (Complex.normSq_nonneg g)
    linarith
  refine logb2_one_add_le (div_nonneg hnum hden₂) ?_
  refine div_le_div_of_nonneg_left hnum hden₁ ?_
  nlinarith [mul_nonneg hp (Complex.normSq_nonneg g)]

/-- Monotonicity of `nomaInterfRate` in total power `p` on `[0, ∞)`. -/
theorem nomaInterfRate_mono_power {δSig δInt p₁ p₂ : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hN : 0 < noiseVar) :
    nomaInterfRate δSig δInt p₁ g noiseVar ≤ nomaInterfRate δSig δInt p₂ g noiseVar := by
  rw [nomaInterfRate_def, nomaInterfRate_def]
  have hc : 0 ≤ δSig * Complex.normSq g := mul_nonneg hδSig (Complex.normSq_nonneg g)
  have hd : 0 ≤ δInt * Complex.normSq g := mul_nonneg hδInt (Complex.normSq_nonneg g)
  have hden₁ : 0 ≤ δInt * p₁ * Complex.normSq g + noiseVar := by nlinarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig hp₁) (Complex.normSq_nonneg g)) hden₁) ?_
  have hlin := div_linear_le_div_linear hc hd hN hp₁ hp
  have heq₁ : δSig * Complex.normSq g * p₁ / (δInt * Complex.normSq g * p₁ + noiseVar) =
      δSig * p₁ * Complex.normSq g / (δInt * p₁ * Complex.normSq g + noiseVar) := by ring
  have heq₂ : δSig * Complex.normSq g * p₂ / (δInt * Complex.normSq g * p₂ + noiseVar) =
      δSig * p₂ * Complex.normSq g / (δInt * p₂ * Complex.normSq g + noiseVar) := by ring
  rwa [heq₁, heq₂] at hlin

/-- Monotonicity of `nomaInterfRate` in channel gain norm-squared `Complex.normSq g`. -/
theorem nomaInterfRate_mono_normSq {δSig δInt p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hg : Complex.normSq g₁ ≤ Complex.normSq g₂) (hN : 0 < noiseVar) :
    nomaInterfRate δSig δInt p g₁ noiseVar ≤ nomaInterfRate δSig δInt p g₂ noiseVar := by
  rw [nomaInterfRate_def, nomaInterfRate_def]
  have hden₁ : 0 ≤ δInt * p * Complex.normSq g₁ + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq g₁ :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg g₁)
    linarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg g₁)) hden₁) ?_
  have hlin := div_linear_le_div_linear (mul_nonneg hδSig hp) (mul_nonneg hδInt hp) hN
    (Complex.normSq_nonneg g₁) hg
  simpa only [mul_assoc] using hlin

/-- Anti-monotonicity of `nomaInterfRate` in positive receiver noise variance `noiseVar`. -/
theorem nomaInterfRate_anti_noiseVar {δSig δInt p : ℝ} {g : ℂ} {noiseVar₁ noiseVar₂ : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p) (hN₁ : 0 < noiseVar₁)
    (hN : noiseVar₁ ≤ noiseVar₂) :
    nomaInterfRate δSig δInt p g noiseVar₂ ≤ nomaInterfRate δSig δInt p g noiseVar₁ := by
  rw [nomaInterfRate_def, nomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq g :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg g)
  have hden₁ : 0 < δInt * p * Complex.normSq g + noiseVar₁ := by
    have h1 : 0 ≤ δInt * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg g)
    linarith
  have hden₂ : 0 ≤ δInt * p * Complex.normSq g + noiseVar₂ := by linarith
  refine logb2_one_add_le (div_nonneg hnum hden₂) ?_
  exact div_le_div_of_nonneg_left hnum hden₁ (by linarith)

/-- Nonnegativity of `uplinkNomaInterfRate` for nonnegative fractions, power, and positive noise. -/
theorem uplinkNomaInterfRate_nonneg {δSig δInt p : ℝ} {gSig gInt : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    0 ≤ uplinkNomaInterfRate δSig δInt p gSig gInt noiseVar := by
  rw [uplinkNomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq gSig :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg gSig)
  have hden : 0 ≤ δInt * p * Complex.normSq gInt + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt)
    linarith
  exact logb2_one_add_nonneg (div_nonneg hnum hden)

/-- Monotonicity of `uplinkNomaInterfRate` in signal power fraction `δSig` on `[0, ∞)`. -/
theorem uplinkNomaInterfRate_mono_sig {δSig₁ δSig₂ δInt p : ℝ} {gSig gInt : ℂ} {noiseVar : ℝ}
    (hδSig₁ : 0 ≤ δSig₁) (hδSig : δSig₁ ≤ δSig₂) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hN : 0 < noiseVar) :
    uplinkNomaInterfRate δSig₁ δInt p gSig gInt noiseVar ≤
      uplinkNomaInterfRate δSig₂ δInt p gSig gInt noiseVar := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hden : 0 ≤ δInt * p * Complex.normSq gInt + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt)
    linarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig₁ hp) (Complex.normSq_nonneg gSig)) hden) ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hδSig hp) (Complex.normSq_nonneg gSig))
    hden

/-- Anti-monotonicity of `uplinkNomaInterfRate` in interference fraction `δInt` on `[0, ∞)`. -/
theorem uplinkNomaInterfRate_anti_interf {δSig δInt₁ δInt₂ p : ℝ} {gSig gInt : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt₁ : 0 ≤ δInt₁) (hδInt : δInt₁ ≤ δInt₂) (hp : 0 ≤ p)
    (hN : 0 < noiseVar) :
    uplinkNomaInterfRate δSig δInt₂ p gSig gInt noiseVar ≤
      uplinkNomaInterfRate δSig δInt₁ p gSig gInt noiseVar := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq gSig :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg gSig)
  have hden₁ : 0 < δInt₁ * p * Complex.normSq gInt + noiseVar := by
    have h1 : 0 ≤ δInt₁ * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg hδInt₁ hp) (Complex.normSq_nonneg gInt)
    linarith
  have hden₂ : 0 ≤ δInt₂ * p * Complex.normSq gInt + noiseVar := by
    have h1 : 0 ≤ δInt₂ * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg (hδInt₁.trans hδInt) hp) (Complex.normSq_nonneg gInt)
    linarith
  refine logb2_one_add_le (div_nonneg hnum hden₂) ?_
  refine div_le_div_of_nonneg_left hnum hden₁ ?_
  nlinarith [mul_nonneg hp (Complex.normSq_nonneg gInt)]

/-- Monotonicity of `uplinkNomaInterfRate` in total power `p` on `[0, ∞)`. -/
theorem uplinkNomaInterfRate_mono_power {δSig δInt p₁ p₂ : ℝ} {gSig gInt : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp₁ : 0 ≤ p₁) (hp : p₁ ≤ p₂) (hN : 0 < noiseVar) :
    uplinkNomaInterfRate δSig δInt p₁ gSig gInt noiseVar ≤
      uplinkNomaInterfRate δSig δInt p₂ gSig gInt noiseVar := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hc : 0 ≤ δSig * Complex.normSq gSig := mul_nonneg hδSig (Complex.normSq_nonneg gSig)
  have hd : 0 ≤ δInt * Complex.normSq gInt := mul_nonneg hδInt (Complex.normSq_nonneg gInt)
  have hden₁ : 0 ≤ δInt * p₁ * Complex.normSq gInt + noiseVar := by nlinarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig hp₁) (Complex.normSq_nonneg gSig)) hden₁) ?_
  have hlin := div_linear_le_div_linear hc hd hN hp₁ hp
  have heq₁ : δSig * Complex.normSq gSig * p₁ / (δInt * Complex.normSq gInt * p₁ + noiseVar) =
      δSig * p₁ * Complex.normSq gSig / (δInt * p₁ * Complex.normSq gInt + noiseVar) := by ring
  have heq₂ : δSig * Complex.normSq gSig * p₂ / (δInt * Complex.normSq gInt * p₂ + noiseVar) =
      δSig * p₂ * Complex.normSq gSig / (δInt * p₂ * Complex.normSq gInt + noiseVar) := by ring
  rwa [heq₁, heq₂] at hlin

/-- Monotonicity of `uplinkNomaInterfRate` in desired channel norm-squared `Complex.normSq gSig`. -/
theorem uplinkNomaInterfRate_mono_sigNormSq {δSig δInt p : ℝ} {gSig₁ gSig₂ gInt : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hg : Complex.normSq gSig₁ ≤ Complex.normSq gSig₂) (hN : 0 < noiseVar) :
    uplinkNomaInterfRate δSig δInt p gSig₁ gInt noiseVar ≤
      uplinkNomaInterfRate δSig δInt p gSig₂ gInt noiseVar := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hden : 0 ≤ δInt * p * Complex.normSq gInt + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt)
    linarith
  refine logb2_one_add_le
    (div_nonneg (mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg gSig₁)) hden) ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hg (mul_nonneg hδSig hp)) hden

/-- Anti-monotonicity of `uplinkNomaInterfRate` in interfering channel norm-squared
`Complex.normSq gInt`. -/
theorem uplinkNomaInterfRate_anti_intNormSq {δSig δInt p : ℝ} {gSig gInt₁ gInt₂ : ℂ} {noiseVar : ℝ}
    (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hg : Complex.normSq gInt₁ ≤ Complex.normSq gInt₂) (hN : 0 < noiseVar) :
    uplinkNomaInterfRate δSig δInt p gSig gInt₂ noiseVar ≤
      uplinkNomaInterfRate δSig δInt p gSig gInt₁ noiseVar := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq gSig :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg gSig)
  have hden₁ : 0 < δInt * p * Complex.normSq gInt₁ + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt₁ :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt₁)
    linarith
  have hden₂ : 0 ≤ δInt * p * Complex.normSq gInt₂ + noiseVar := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt₂ :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt₂)
    linarith
  refine logb2_one_add_le (div_nonneg hnum hden₂) ?_
  exact div_le_div_of_nonneg_left hnum hden₁
    (by linarith [mul_le_mul_of_nonneg_left hg (mul_nonneg hδInt hp)])

/-- Anti-monotonicity of `uplinkNomaInterfRate` in positive receiver noise variance `noiseVar`. -/
theorem uplinkNomaInterfRate_anti_noiseVar {δSig δInt p : ℝ} {gSig gInt : ℂ}
    {noiseVar₁ noiseVar₂ : ℝ} (hδSig : 0 ≤ δSig) (hδInt : 0 ≤ δInt) (hp : 0 ≤ p)
    (hN₁ : 0 < noiseVar₁) (hN : noiseVar₁ ≤ noiseVar₂) :
    uplinkNomaInterfRate δSig δInt p gSig gInt noiseVar₂ ≤
      uplinkNomaInterfRate δSig δInt p gSig gInt noiseVar₁ := by
  rw [uplinkNomaInterfRate_def, uplinkNomaInterfRate_def]
  have hnum : 0 ≤ δSig * p * Complex.normSq gSig :=
    mul_nonneg (mul_nonneg hδSig hp) (Complex.normSq_nonneg gSig)
  have hden₁ : 0 < δInt * p * Complex.normSq gInt + noiseVar₁ := by
    have h1 : 0 ≤ δInt * p * Complex.normSq gInt :=
      mul_nonneg (mul_nonneg hδInt hp) (Complex.normSq_nonneg gInt)
    linarith
  have hden₂ : 0 ≤ δInt * p * Complex.normSq gInt + noiseVar₂ := by linarith
  refine logb2_one_add_le (div_nonneg hnum hden₂) ?_
  exact div_le_div_of_nonneg_left hnum hden₁ (by linarith)

end BasebandRates

/-! ### 2. Downlink and Uplink NOMA Sum-Rate Chain Rules and Capacity Dominance -/

section SumRateChainRule

private lemma snr_one_add_pos {α p : ℝ} (g : ℂ) {noiseVar : ℝ}
    (hα : 0 ≤ α) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    0 < 1 + (α * p / noiseVar) * Complex.normSq g := by
  have h1 : 0 ≤ (α * p / noiseVar) * Complex.normSq g :=
    mul_nonneg (div_nonneg (mul_nonneg hα hp) hN.le) (Complex.normSq_nonneg g)
  linarith

/-- Downlink weak-first SIC decodability: when `Complex.normSq g₂ ≤ Complex.normSq g₁`, the
strong user `g₁` can decode the weak user `g₂`'s message (treating `g₁`'s own signal as noise) at
least as fast as `g₂` itself, enabling error-free SIC at `g₁`. -/
theorem nomaInterfRate_le_of_normSq_le {δ₁ δ₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar)
    (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) :
    nomaInterfRate δ₂ δ₁ p g₂ noiseVar ≤ nomaInterfRate δ₂ δ₁ p g₁ noiseVar :=
  nomaInterfRate_mono_normSq hδ₂ hδ₁ hp hg hN

/-- Exact two-user downlink NOMA weak-first SIC sum-rate chain rule: when weak user `g₂` (power
fraction `δ₂`) is decoded first treating strong user `g₁` (power fraction `δ₁`) as interference
and user `g₁` is then decoded interference-free after SIC, their sum rate equals the single-user
`g₂` rate at combined power `(δ₁ + δ₂) * p` plus the logarithmic channel-disparity gain
`logb 2 ((1 + (δ₁ * p / noiseVar) * normSq g₁) / (1 + (δ₁ * p / noiseVar) * normSq g₂))`. -/
theorem nomaCleanRate_add_nomaInterfRate {δ₁ δ₂ p : ℝ} (g₁ g₂ : ℂ) {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    nomaCleanRate δ₁ p g₁ noiseVar + nomaInterfRate δ₂ δ₁ p g₂ noiseVar =
      Real.logb 2 (1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₂) +
        Real.logb 2 ((1 + (δ₁ * p / noiseVar) * Complex.normSq g₁) /
          (1 + (δ₁ * p / noiseVar) * Complex.normSq g₂)) := by
  rw [nomaCleanRate_def, nomaInterfRate_def]
  have hA₁ : 0 < 1 + (δ₁ * p / noiseVar) * Complex.normSq g₁ :=
    snr_one_add_pos g₁ hδ₁ hp hN
  have hA₂ : 0 < 1 + (δ₁ * p / noiseVar) * Complex.normSq g₂ :=
    snr_one_add_pos g₂ hδ₁ hp hN
  have hS₂ : 0 < 1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₂ :=
    snr_one_add_pos g₂ (add_nonneg hδ₁ hδ₂) hp hN
  have hden : δ₁ * p * Complex.normSq g₂ + noiseVar ≠ 0 := by
    have h1 : 0 ≤ δ₁ * p * Complex.normSq g₂ :=
      mul_nonneg (mul_nonneg hδ₁ hp) (Complex.normSq_nonneg g₂)
    linarith
  have hfrac : 1 + (δ₂ * p * Complex.normSq g₂) / (δ₁ * p * Complex.normSq g₂ + noiseVar) =
      (1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₂) /
        (1 + (δ₁ * p / noiseVar) * Complex.normSq g₂) := by
    rw [one_add_div hden, div_eq_div_iff hden hA₂.ne']
    field_simp [hN.ne']
    ring
  rw [hfrac, Real.logb_div hS₂.ne' hA₂.ne', Real.logb_div hA₁.ne' hA₂.ne']
  ring

/-- Weak-user single-user capacity lower bound for downlink weak-first NOMA: when
`Complex.normSq g₂ ≤ Complex.normSq g₁`, the achievable two-user weak-first SIC sum rate is at
least the single-user rate of `g₂` at combined power `(δ₁ + δ₂) * p`. -/
theorem le_nomaCleanRate_add_nomaInterfRate {δ₁ δ₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar)
    (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) :
    Real.logb 2 (1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₂) ≤
      nomaCleanRate δ₁ p g₁ noiseVar + nomaInterfRate δ₂ δ₁ p g₂ noiseVar := by
  rw [nomaCleanRate_add_nomaInterfRate g₁ g₂ hδ₁ hδ₂ hp hN]
  have hA₂ : 0 < 1 + (δ₁ * p / noiseVar) * Complex.normSq g₂ :=
    snr_one_add_pos g₂ hδ₁ hp hN
  have hA₂_le_A₁ : 1 + (δ₁ * p / noiseVar) * Complex.normSq g₂ ≤
      1 + (δ₁ * p / noiseVar) * Complex.normSq g₁ := by
    have hsn : 0 ≤ δ₁ * p / noiseVar := div_nonneg (mul_nonneg hδ₁ hp) hN.le
    linarith [mul_le_mul_of_nonneg_left hg hsn]
  have hlog : 0 ≤ Real.logb 2 ((1 + (δ₁ * p / noiseVar) * Complex.normSq g₁) /
      (1 + (δ₁ * p / noiseVar) * Complex.normSq g₂)) :=
    Real.logb_nonneg (by norm_num) ((one_le_div hA₂).mpr hA₂_le_A₁)
  linarith

/-- Strong-user single-user broadcast capacity bound for downlink weak-first NOMA: when
`Complex.normSq g₂ ≤ Complex.normSq g₁`, the achievable two-user weak-first SIC sum rate never
exceeds the single-user rate of `g₁` at combined power `(δ₁ + δ₂) * p`. -/
theorem nomaCleanRate_add_nomaInterfRate_le {δ₁ δ₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar)
    (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) :
    nomaCleanRate δ₁ p g₁ noiseVar + nomaInterfRate δ₂ δ₁ p g₂ noiseVar ≤
      Real.logb 2 (1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₁) := by
  have hdec : nomaInterfRate δ₂ δ₁ p g₂ noiseVar ≤ nomaInterfRate δ₂ δ₁ p g₁ noiseVar :=
    nomaInterfRate_le_of_normSq_le hδ₁ hδ₂ hp hN hg
  have hsame := nomaCleanRate_add_nomaInterfRate g₁ g₁ hδ₁ hδ₂ hp hN
  have hA₁ : 0 < 1 + (δ₁ * p / noiseVar) * Complex.normSq g₁ :=
    snr_one_add_pos g₁ hδ₁ hp hN
  rw [div_self hA₁.ne', Real.logb_one, add_zero] at hsame
  linarith

/-- Strict monotonicity of the achievable two-user downlink weak-first NOMA sum rate in the
strong-user power fraction `δ₁` on `Set.Icc 0 1` whenever `Complex.normSq g₂ < Complex.normSq g₁`,
`0 < p`, and `0 < noiseVar`. -/
theorem nomaCleanRate_add_nomaInterfRate_strictMono_split {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hg : Complex.normSq g₂ < Complex.normSq g₁) (hp : 0 < p) (hN : 0 < noiseVar) :
    StrictMonoOn
      (fun δ₁ ↦ nomaCleanRate δ₁ p g₁ noiseVar + nomaInterfRate (1 - δ₁) δ₁ p g₂ noiseVar)
      (Set.Icc 0 1) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 ≤ a := ha.1
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hb0 : 0 ≤ b := hb.1
  have hb1 : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  rw [nomaCleanRate_add_nomaInterfRate g₁ g₂ ha0 ha1 hp.le hN,
    nomaCleanRate_add_nomaInterfRate g₁ g₂ hb0 hb1 hp.le hN]
  have hsum_a : a + (1 - a) = 1 := by ring
  have hsum_b : b + (1 - b) = 1 := by ring
  rw [hsum_a, hsum_b]
  set den_a := 1 + (a * p / noiseVar) * Complex.normSq g₂
  set den_b := 1 + (b * p / noiseVar) * Complex.normSq g₂
  set num_a := 1 + (a * p / noiseVar) * Complex.normSq g₁
  set num_b := 1 + (b * p / noiseVar) * Complex.normSq g₁
  have hden_a : 0 < den_a := snr_one_add_pos g₂ ha0 hp.le hN
  have hden_b : 0 < den_b := snr_one_add_pos g₂ hb0 hp.le hN
  have hnum_a : 0 < num_a := snr_one_add_pos g₁ ha0 hp.le hN
  have hratio_pos : 0 < num_a / den_a := div_pos hnum_a hden_a
  have hratio_lt : num_a / den_a < num_b / den_b := by
    rw [div_lt_div_iff₀ hden_a hden_b]
    have hdiff : num_b * den_a - num_a * den_b =
        (b - a) * (p / noiseVar) * (Complex.normSq g₁ - Complex.normSq g₂) := by
      simp only [num_a, num_b, den_a, den_b]
      ring
    have hpos : 0 < (b - a) * (p / noiseVar) * (Complex.normSq g₁ - Complex.normSq g₂) :=
      mul_pos (mul_pos (sub_pos.mpr hab) (div_pos hp hN)) (sub_pos.mpr hg)
    linarith
  have hlog : Real.logb 2 (num_a / den_a) < Real.logb 2 (num_b / den_b) :=
    Real.logb_lt_logb (by norm_num) hratio_pos hratio_lt
  linarith

/-- Exact two-user uplink NOMA (Gaussian MAC) SIC sum-rate chain rule: when user `g₁` (power
fraction `δ₁`) is decoded first at the base station treating user `g₂` (power fraction `δ₂`,
channel `g₂`) as interference, and user `g₂` is then decoded interference-free, their sum rate
equals the exact Gaussian MAC sum capacity
`logb 2 (1 + (δ₁ * p * normSq g₁ + δ₂ * p * normSq g₂) / noiseVar)`. -/
theorem nomaCleanRate_add_uplinkNomaInterfRate {δ₁ δ₂ p : ℝ} (g₁ g₂ : ℂ) {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    nomaCleanRate δ₂ p g₂ noiseVar + uplinkNomaInterfRate δ₁ δ₂ p g₁ g₂ noiseVar =
      Real.logb 2 (1 + (δ₁ * p * Complex.normSq g₁ + δ₂ * p * Complex.normSq g₂) / noiseVar) := by
  rw [nomaCleanRate_def, uplinkNomaInterfRate_def]
  have hA₂ : 0 < 1 + (δ₂ * p / noiseVar) * Complex.normSq g₂ :=
    snr_one_add_pos g₂ hδ₂ hp hN
  have hnum₁ : 0 ≤ δ₁ * p * Complex.normSq g₁ :=
    mul_nonneg (mul_nonneg hδ₁ hp) (Complex.normSq_nonneg g₁)
  have hnum₂ : 0 ≤ δ₂ * p * Complex.normSq g₂ :=
    mul_nonneg (mul_nonneg hδ₂ hp) (Complex.normSq_nonneg g₂)
  have hS : 0 < 1 + (δ₁ * p * Complex.normSq g₁ + δ₂ * p * Complex.normSq g₂) / noiseVar := by
    have hq : 0 ≤ (δ₁ * p * Complex.normSq g₁ + δ₂ * p * Complex.normSq g₂) / noiseVar :=
      div_nonneg (add_nonneg hnum₁ hnum₂) hN.le
    linarith
  have hden : δ₂ * p * Complex.normSq g₂ + noiseVar ≠ 0 := by linarith
  have hfrac : 1 + (δ₁ * p * Complex.normSq g₁) / (δ₂ * p * Complex.normSq g₂ + noiseVar) =
      (1 + (δ₁ * p * Complex.normSq g₁ + δ₂ * p * Complex.normSq g₂) / noiseVar) /
        (1 + (δ₂ * p / noiseVar) * Complex.normSq g₂) := by
    rw [one_add_div hden, div_eq_div_iff hden hA₂.ne']
    field_simp [hN.ne']
    ring
  rw [hfrac, Real.logb_div hS.ne' hA₂.ne']
  ring

/-- Decoding-order invariance of the two-user uplink NOMA (Gaussian MAC) SIC sum rate: both SIC
corner points achieve the same MAC sum capacity. -/
theorem nomaCleanRate_add_uplinkNomaInterfRate_comm {δ₁ δ₂ p : ℝ} (g₁ g₂ : ℂ) {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    nomaCleanRate δ₂ p g₂ noiseVar + uplinkNomaInterfRate δ₁ δ₂ p g₁ g₂ noiseVar =
      nomaCleanRate δ₁ p g₁ noiseVar + uplinkNomaInterfRate δ₂ δ₁ p g₂ g₁ noiseVar := by
  rw [nomaCleanRate_add_uplinkNomaInterfRate g₁ g₂ hδ₁ hδ₂ hp hN,
    nomaCleanRate_add_uplinkNomaInterfRate g₂ g₁ hδ₂ hδ₁ hp hN,
    add_comm (δ₁ * p * Complex.normSq g₁)]

/-- Single-user capacity bound for two-user uplink NOMA: when
`Complex.normSq g₂ ≤ Complex.normSq g₁`, the uplink MAC sum rate never exceeds the single-user
rate of `g₁` at combined power `(δ₁ + δ₂) * p`. -/
theorem nomaCleanRate_add_uplinkNomaInterfRate_le {δ₁ δ₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) (hp : 0 ≤ p) (hN : 0 < noiseVar)
    (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) :
    nomaCleanRate δ₂ p g₂ noiseVar + uplinkNomaInterfRate δ₁ δ₂ p g₁ g₂ noiseVar ≤
      Real.logb 2 (1 + ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₁) := by
  rw [nomaCleanRate_add_uplinkNomaInterfRate g₁ g₂ hδ₁ hδ₂ hp hN]
  have hnum₁ : 0 ≤ δ₁ * p * Complex.normSq g₁ :=
    mul_nonneg (mul_nonneg hδ₁ hp) (Complex.normSq_nonneg g₁)
  have hnum₂ : 0 ≤ δ₂ * p * Complex.normSq g₂ :=
    mul_nonneg (mul_nonneg hδ₂ hp) (Complex.normSq_nonneg g₂)
  refine logb2_one_add_le (div_nonneg (add_nonneg hnum₁ hnum₂) hN.le) ?_
  have hmul : δ₂ * p * Complex.normSq g₂ ≤ δ₂ * p * Complex.normSq g₁ :=
    mul_le_mul_of_nonneg_left hg (mul_nonneg hδ₂ hp)
  have hrew : ((δ₁ + δ₂) * p / noiseVar) * Complex.normSq g₁ =
      (δ₁ * p * Complex.normSq g₁ + δ₂ * p * Complex.normSq g₁) / noiseVar := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right (by linarith) hN.le

/-- Strict monotonicity of the two-user uplink NOMA sum rate in the strong-user power fraction `δ₁`
on `Set.Icc 0 1` whenever `Complex.normSq g₂ < Complex.normSq g₁`, `0 < p`, and `0 < noiseVar`. -/
theorem nomaCleanRate_add_uplinkNomaInterfRate_strictMono_split {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hg : Complex.normSq g₂ < Complex.normSq g₁) (hp : 0 < p) (hN : 0 < noiseVar) :
    StrictMonoOn
      (fun δ₁ ↦ nomaCleanRate (1 - δ₁) p g₂ noiseVar +
        uplinkNomaInterfRate δ₁ (1 - δ₁) p g₁ g₂ noiseVar)
      (Set.Icc 0 1) := by
  intro a ha b hb hab
  dsimp only
  have ha0 : 0 ≤ a := ha.1
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2
  have hb0 : 0 ≤ b := hb.1
  have hb1 : 0 ≤ 1 - b := sub_nonneg.mpr hb.2
  rw [nomaCleanRate_add_uplinkNomaInterfRate g₁ g₂ ha0 ha1 hp.le hN,
    nomaCleanRate_add_uplinkNomaInterfRate g₁ g₂ hb0 hb1 hp.le hN]
  have hpos_a : 0 <
      1 + (a * p * Complex.normSq g₁ + (1 - a) * p * Complex.normSq g₂) / noiseVar := by
    have h1 : 0 ≤ a * p * Complex.normSq g₁ :=
      mul_nonneg (mul_nonneg ha0 hp.le) (Complex.normSq_nonneg g₁)
    have h2 : 0 ≤ (1 - a) * p * Complex.normSq g₂ :=
      mul_nonneg (mul_nonneg ha1 hp.le) (Complex.normSq_nonneg g₂)
    have hq : 0 ≤ (a * p * Complex.normSq g₁ + (1 - a) * p * Complex.normSq g₂) / noiseVar :=
      div_nonneg (add_nonneg h1 h2) hN.le
    linarith
  have hlt : 1 + (a * p * Complex.normSq g₁ + (1 - a) * p * Complex.normSq g₂) / noiseVar <
      1 + (b * p * Complex.normSq g₁ + (1 - b) * p * Complex.normSq g₂) / noiseVar := by
    have hdiff : (b * p * Complex.normSq g₁ + (1 - b) * p * Complex.normSq g₂) -
        (a * p * Complex.normSq g₁ + (1 - a) * p * Complex.normSq g₂) =
        (b - a) * p * (Complex.normSq g₁ - Complex.normSq g₂) := by ring
    have hnum_lt : a * p * Complex.normSq g₁ + (1 - a) * p * Complex.normSq g₂ <
        b * p * Complex.normSq g₁ + (1 - b) * p * Complex.normSq g₂ := by
      have hpos : 0 < (b - a) * p * (Complex.normSq g₁ - Complex.normSq g₂) :=
        mul_pos (mul_pos (sub_pos.mpr hab) hp) (sub_pos.mpr hg)
      linarith
    linarith [div_lt_div_of_pos_right hnum_lt hN]
  exact Real.logb_lt_logb (by norm_num) hpos_a hlt

end SumRateChainRule

/-! ### 3. Exact Downlink QoS Threshold Equivalences and Convex-Combination Power Allocation -/

section QosAllocation

/-- Minimum interference-free power fraction `1 / (1 + √(1 + (p / noiseVar) * normSq g))`
required for a user to match its symmetric OMA rate `omaRate p g noiseVar`. -/
noncomputable def qosThreshold (p : ℝ) (g : ℂ) (noiseVar : ℝ) : ℝ :=
  1 / (1 + Real.sqrt (1 + (p / noiseVar) * Complex.normSq g))

/-- Definitional equation for `qosThreshold`. -/
theorem qosThreshold_def (p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    qosThreshold p g noiseVar = 1 / (1 + Real.sqrt (1 + (p / noiseVar) * Complex.normSq g)) := by
  rfl

/-- At zero transmit power, `qosThreshold` equals `1 / 2`. -/
theorem qosThreshold_zero_power (g : ℂ) (noiseVar : ℝ) :
    qosThreshold 0 g noiseVar = 1 / 2 := by
  simp [qosThreshold_def]
  norm_num

/-- At zero channel gain, `qosThreshold` equals `1 / 2`. -/
theorem qosThreshold_zero_gain (p noiseVar : ℝ) :
    qosThreshold p 0 noiseVar = 1 / 2 := by
  simp [qosThreshold_def]
  norm_num

/-- Positivity of `qosThreshold`. -/
theorem qosThreshold_pos (p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    0 < qosThreshold p g noiseVar := by
  rw [qosThreshold_def]
  have hsqrt : 0 ≤ Real.sqrt (1 + (p / noiseVar) * Complex.normSq g) := Real.sqrt_nonneg _
  positivity

/-- Upper bound `qosThreshold p g noiseVar ≤ 1 / 2` for nonnegative power and positive noise. -/
theorem qosThreshold_le_half {p : ℝ} (g : ℂ) {noiseVar : ℝ} (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    qosThreshold p g noiseVar ≤ 1 / 2 := by
  rw [qosThreshold_def]
  have hsn : 1 ≤ 1 + (p / noiseVar) * Complex.normSq g :=
    le_add_of_nonneg_right (mul_nonneg (div_nonneg hp hN.le) (Complex.normSq_nonneg g))
  have hsqrt : 1 ≤ Real.sqrt (1 + (p / noiseVar) * Complex.normSq g) := by
    simpa using Real.sqrt_le_sqrt hsn
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- Strict upper bound `qosThreshold p g noiseVar < 1 / 2` when `0 < p`, `0 < Complex.normSq g`,
and `0 < noiseVar`. -/
theorem qosThreshold_lt_half {p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : 0 < Complex.normSq g) (hN : 0 < noiseVar) :
    qosThreshold p g noiseVar < 1 / 2 := by
  rw [qosThreshold_def]
  have hsn : 1 < 1 + (p / noiseVar) * Complex.normSq g := by
    have hpos : 0 < (p / noiseVar) * Complex.normSq g := mul_pos (div_pos hp hN) hg
    linarith
  have hsqrt : 1 < Real.sqrt (1 + (p / noiseVar) * Complex.normSq g) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one hsn
  exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)

/-- Anti-monotonicity of `qosThreshold` in `Complex.normSq g`. -/
theorem qosThreshold_anti_normSq {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hp : 0 ≤ p) (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) (hN : 0 < noiseVar) :
    qosThreshold p g₁ noiseVar ≤ qosThreshold p g₂ noiseVar := by
  rw [qosThreshold_def, qosThreshold_def]
  have hsn₂ : 0 ≤ 1 + (p / noiseVar) * Complex.normSq g₂ := by
    have h1 : 0 ≤ (p / noiseVar) * Complex.normSq g₂ :=
      mul_nonneg (div_nonneg hp hN.le) (Complex.normSq_nonneg g₂)
    linarith
  have hle : 1 + (p / noiseVar) * Complex.normSq g₂ ≤ 1 + (p / noiseVar) * Complex.normSq g₁ := by
    have h1 : 0 ≤ p / noiseVar := div_nonneg hp hN.le
    linarith [mul_le_mul_of_nonneg_left hg h1]
  have hsqrt : Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) ≤
      Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₁) := Real.sqrt_le_sqrt hle
  have hden₂ : 0 < 1 + Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) := by
    have hs : 0 ≤ Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) := Real.sqrt_nonneg _
    linarith
  exact one_div_le_one_div_of_le hden₂ (by linarith)

/-- Strict anti-monotonicity of `qosThreshold` in `Complex.normSq g` when `0 < p` and
`0 < noiseVar`. -/
theorem qosThreshold_strictAnti_normSq {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : Complex.normSq g₂ < Complex.normSq g₁) (hN : 0 < noiseVar) :
    qosThreshold p g₁ noiseVar < qosThreshold p g₂ noiseVar := by
  rw [qosThreshold_def, qosThreshold_def]
  have hsn₂ : 0 ≤ 1 + (p / noiseVar) * Complex.normSq g₂ := by
    have h1 : 0 ≤ (p / noiseVar) * Complex.normSq g₂ :=
      mul_nonneg (div_pos hp hN).le (Complex.normSq_nonneg g₂)
    linarith
  have hlt : 1 + (p / noiseVar) * Complex.normSq g₂ < 1 + (p / noiseVar) * Complex.normSq g₁ := by
    have h1 : 0 < p / noiseVar := div_pos hp hN
    linarith [mul_lt_mul_of_pos_left hg h1]
  have hsqrt : Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) <
      Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₁) := Real.sqrt_lt_sqrt hsn₂ hlt
  have hden₂ : 0 < 1 + Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) := by
    have hs : 0 ≤ Real.sqrt (1 + (p / noiseVar) * Complex.normSq g₂) := Real.sqrt_nonneg _
    linarith
  exact one_div_lt_one_div_of_lt hden₂ (by linarith)

private lemma clean_oma_factor {δ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : 0 < Complex.normSq g) (hN : 0 < noiseVar) (hδ : 0 ≤ δ) :
    let S := (p / noiseVar) * Complex.normSq g
    let r := Real.sqrt (1 + S)
    0 < 1 + r ∧
      0 < (r - 1) * (r + 1) * (1 + δ * (r - 1)) ∧
      (1 + δ * S) * (1 + δ * S) - (1 + S) =
        (r - 1) * (r + 1) * (1 + δ * (r - 1)) * (δ * (1 + r) - 1) := by
  intro S r
  have hS : 0 < S := mul_pos (div_pos hp hN) hg
  have hr : 1 < r := by simpa [r] using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + S)
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  have hr2 : 0 < r + 1 := by linarith
  have hr3 : 0 < 1 + δ * (r - 1) := by nlinarith
  refine ⟨by linarith, mul_pos (mul_pos hr1 hr2) hr3, ?_⟩
  have hsq : r * r = 1 + S := Real.mul_self_sqrt (by linarith)
  have hS_eq : S = (r - 1) * (r + 1) := by linarith
  rw [hS_eq]
  ring

/-- Exact QoS equivalence for interference-free NOMA decoding: for `0 < p`, `0 < Complex.normSq g`,
`0 < noiseVar`, and `0 ≤ δ`, `nomaCleanRate δ p g noiseVar` meets or exceeds `omaRate p g noiseVar`
if and only if `qosThreshold p g noiseVar ≤ δ`. -/
theorem nomaCleanRate_ge_omaRate_iff {δ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : 0 < Complex.normSq g) (hN : 0 < noiseVar) (hδ : 0 ≤ δ) :
    omaRate p g noiseVar ≤ nomaCleanRate δ p g noiseVar ↔ qosThreshold p g noiseVar ≤ δ := by
  rw [omaRate_def, nomaCleanRate_def, qosThreshold_def]
  set S := (p / noiseVar) * Complex.normSq g
  set r := Real.sqrt (1 + S)
  have hS_pos : 0 < S := mul_pos (div_pos hp hN) hg
  have h1S : 0 < 1 + S := by linarith
  have h1dS : 0 < 1 + δ * S := by nlinarith
  have hS_eq : (δ * p / noiseVar) * Complex.normSq g = δ * S := by simp only [S]; ring
  have hdiv_le : Real.logb 2 (1 + S) / 2 ≤ Real.logb 2 (1 + δ * S) ↔
      Real.logb 2 (1 + S) ≤ Real.logb 2 ((1 + δ * S) * (1 + δ * S)) := by
    rw [Real.logb_mul h1dS.ne' h1dS.ne']
    constructor <;> intro h <;> linarith
  rw [hS_eq, hdiv_le, Real.logb_le_logb (by norm_num) h1S (mul_pos h1dS h1dS)]
  obtain ⟨h1r, hpos_pre, hfac⟩ := clean_oma_factor hp hg hN hδ
  rw [← sub_nonneg, hfac, mul_nonneg_iff_of_pos_left hpos_pre, sub_nonneg, div_le_iff₀ h1r]

/-- Converse QoS equivalence for interference-free NOMA decoding: for `0 < p`,
`0 < Complex.normSq g`, `0 < noiseVar`, and `0 ≤ δ`, `nomaCleanRate δ p g noiseVar` is at most
`omaRate p g noiseVar` if and only if `δ ≤ qosThreshold p g noiseVar`. -/
theorem nomaCleanRate_le_omaRate_iff {δ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : 0 < Complex.normSq g) (hN : 0 < noiseVar) (hδ : 0 ≤ δ) :
    nomaCleanRate δ p g noiseVar ≤ omaRate p g noiseVar ↔ δ ≤ qosThreshold p g noiseVar := by
  rw [omaRate_def, nomaCleanRate_def, qosThreshold_def]
  set S := (p / noiseVar) * Complex.normSq g
  set r := Real.sqrt (1 + S)
  have hS_pos : 0 < S := mul_pos (div_pos hp hN) hg
  have h1S : 0 < 1 + S := by linarith
  have h1dS : 0 < 1 + δ * S := by nlinarith
  have hS_eq : (δ * p / noiseVar) * Complex.normSq g = δ * S := by simp only [S]; ring
  have hdiv_le : Real.logb 2 (1 + δ * S) ≤ Real.logb 2 (1 + S) / 2 ↔
      Real.logb 2 ((1 + δ * S) * (1 + δ * S)) ≤ Real.logb 2 (1 + S) := by
    rw [Real.logb_mul h1dS.ne' h1dS.ne']
    constructor <;> intro h <;> linarith
  rw [hS_eq, hdiv_le, Real.logb_le_logb (by norm_num) (mul_pos h1dS h1dS) h1S]
  obtain ⟨h1r, hpos_pre, hfac⟩ := clean_oma_factor hp hg hN hδ
  have hmul_nonpos : (r - 1) * (r + 1) * (1 + δ * (r - 1)) * (δ * (1 + r) - 1) ≤ 0 ↔
      δ * (1 + r) - 1 ≤ 0 :=
    ⟨fun h ↦ by nlinarith, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos_pre.le h⟩
  rw [← sub_nonpos, hfac, hmul_nonpos, sub_nonpos, le_div_iff₀ h1r]

/-- Identity relating the interference-limited downlink NOMA rate at split `(δ, 1 - δ)` to twice
the OMA rate minus the interference-free rate at complementary fraction `1 - δ`. -/
theorem nomaInterfRate_eq_two_mul_omaRate_sub {δ p : ℝ} (g : ℂ) {noiseVar : ℝ}
    (hδ : δ ∈ Set.Icc 0 1) (hp : 0 ≤ p) (hN : 0 < noiseVar) :
    nomaInterfRate δ (1 - δ) p g noiseVar =
      2 * omaRate p g noiseVar - nomaCleanRate (1 - δ) p g noiseVar := by
  rw [nomaInterfRate_def, omaRate_def, nomaCleanRate_def]
  have h1 : 0 < 1 + (p / noiseVar) * Complex.normSq g := by
    simpa only [one_mul] using snr_one_add_pos g zero_le_one hp hN
  have h2 : 0 < 1 + ((1 - δ) * p / noiseVar) * Complex.normSq g :=
    snr_one_add_pos g (sub_nonneg.mpr hδ.2) hp hN
  have hden : (1 - δ) * p * Complex.normSq g + noiseVar ≠ 0 := by
    have h0 : 0 ≤ (1 - δ) * p * Complex.normSq g :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hδ.2) hp) (Complex.normSq_nonneg g)
    linarith
  have hfrac : 1 + (δ * p * Complex.normSq g) / ((1 - δ) * p * Complex.normSq g + noiseVar) =
      (1 + (p / noiseVar) * Complex.normSq g) /
        (1 + ((1 - δ) * p / noiseVar) * Complex.normSq g) := by
    rw [one_add_div hden, div_eq_div_iff hden h2.ne']
    field_simp [hN.ne']
    ring
  rw [hfrac, Real.logb_div h1.ne' h2.ne']
  ring

/-- Exact QoS equivalence for interference-limited downlink NOMA decoding: for `0 < p`,
`0 < Complex.normSq g`, `0 < noiseVar`, and `δ ∈ Set.Icc 0 1`, `nomaInterfRate δ (1 - δ) p g`
meets or exceeds `omaRate p g noiseVar` if and only if `1 - qosThreshold p g noiseVar ≤ δ`. -/
theorem nomaInterfRate_ge_omaRate_iff {δ p : ℝ} {g : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg : 0 < Complex.normSq g) (hN : 0 < noiseVar) (hδ : δ ∈ Set.Icc 0 1) :
    omaRate p g noiseVar ≤ nomaInterfRate δ (1 - δ) p g noiseVar ↔
      1 - qosThreshold p g noiseVar ≤ δ := by
  rw [nomaInterfRate_eq_two_mul_omaRate_sub g hδ hp.le hN]
  have hclean := nomaCleanRate_le_omaRate_iff (δ := 1 - δ) hp hg hN (sub_nonneg.mpr hδ.2)
  have hiff : omaRate p g noiseVar ≤
      2 * omaRate p g noiseVar - nomaCleanRate (1 - δ) p g noiseVar ↔
      nomaCleanRate (1 - δ) p g noiseVar ≤ omaRate p g noiseVar :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [hiff, hclean, sub_le_comm]

/-- Convex-combination NOMA power-allocation fraction `β₁ * θ₁ + β₂ * θ₂` interpolating between
the individual OMA-matching QoS thresholds `θ₁ = qosThreshold p g₁ noiseVar` and
`θ₂ = qosThreshold p g₂ noiseVar`. -/
noncomputable def qosSplitFactor (β₁ β₂ p : ℝ) (g₁ g₂ : ℂ) (noiseVar : ℝ) : ℝ :=
  β₁ * qosThreshold p g₁ noiseVar + β₂ * qosThreshold p g₂ noiseVar

/-- Definitional equation for `qosSplitFactor`. -/
theorem qosSplitFactor_def (β₁ β₂ p : ℝ) (g₁ g₂ : ℂ) (noiseVar : ℝ) :
    qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar =
      β₁ * qosThreshold p g₁ noiseVar + β₂ * qosThreshold p g₂ noiseVar := by
  rfl

@[simp]
theorem qosSplitFactor_one_zero (p : ℝ) (g₁ g₂ : ℂ) (noiseVar : ℝ) :
    qosSplitFactor 1 0 p g₁ g₂ noiseVar = qosThreshold p g₁ noiseVar := by
  simp [qosSplitFactor_def]

@[simp]
theorem qosSplitFactor_zero_one (p : ℝ) (g₁ g₂ : ℂ) (noiseVar : ℝ) :
    qosSplitFactor 0 1 p g₁ g₂ noiseVar = qosThreshold p g₂ noiseVar := by
  simp [qosSplitFactor_def]

@[simp]
theorem qosSplitFactor_self (β₁ β₂ p : ℝ) (g : ℂ) (noiseVar : ℝ) :
    qosSplitFactor β₁ β₂ p g g noiseVar = (β₁ + β₂) * qosThreshold p g noiseVar := by
  rw [qosSplitFactor_def]
  ring

@[simp]
theorem qosSplitFactor_zero_power (β₁ β₂ : ℝ) (g₁ g₂ : ℂ) (noiseVar : ℝ) :
    qosSplitFactor β₁ β₂ 0 g₁ g₂ noiseVar = (β₁ + β₂) / 2 := by
  rw [qosSplitFactor_def, qosThreshold_zero_power, qosThreshold_zero_power]
  ring

/-- Unit-interval membership `qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar ∈ Set.Icc 0 1` for any convex
combination weights `0 ≤ β₁`, `0 ≤ β₂`, `β₁ + β₂ = 1` when `0 ≤ p` and `0 < noiseVar`. -/
theorem qosSplitFactor_mem_Icc {β₁ β₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hp : 0 ≤ p) (hN : 0 < noiseVar) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hsum : β₁ + β₂ = 1) :
    qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar ∈ Set.Icc 0 1 := by
  rw [qosSplitFactor_def]
  have hθ₁_pos : 0 < qosThreshold p g₁ noiseVar := qosThreshold_pos p g₁ noiseVar
  have hθ₂_pos : 0 < qosThreshold p g₂ noiseVar := qosThreshold_pos p g₂ noiseVar
  have hθ₁_le : qosThreshold p g₁ noiseVar ≤ 1 / 2 := qosThreshold_le_half g₁ hp hN
  have hθ₂_le : qosThreshold p g₂ noiseVar ≤ 1 / 2 := qosThreshold_le_half g₂ hp hN
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- Strict upper bound `qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar < 1 / 2` whenever both channels are
nonzero (`0 < Complex.normSq g₁`, `0 < Complex.normSq g₂`), `0 < p`, `0 < noiseVar`, and
`(β₁, β₂)` is a convex combination (`0 ≤ β₁`, `0 ≤ β₂`, `β₁ + β₂ = 1`). -/
theorem qosSplitFactor_lt_half {β₁ β₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hp : 0 < p) (hg₁ : 0 < Complex.normSq g₁) (hg₂ : 0 < Complex.normSq g₂)
    (hN : 0 < noiseVar) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hsum : β₁ + β₂ = 1) :
    qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar < 1 / 2 := by
  rw [qosSplitFactor_def]
  have hθ₁ : qosThreshold p g₁ noiseVar < 1 / 2 := qosThreshold_lt_half hp hg₁ hN
  have hθ₂ : qosThreshold p g₂ noiseVar < 1 / 2 := qosThreshold_lt_half hp hg₂ hN
  by_cases h0 : β₁ = 0
  · subst h0
    have h1 : β₂ = 1 := by linarith
    subst h1
    linarith
  · have hβ₁_pos : 0 < β₁ := lt_of_le_of_ne hβ₁ (Ne.symm h0)
    have hmul₁ : β₁ * qosThreshold p g₁ noiseVar < β₁ * (1 / 2) :=
      mul_lt_mul_of_pos_left hθ₁ hβ₁_pos
    have hmul₂ : β₂ * qosThreshold p g₂ noiseVar ≤ β₂ * (1 / 2) :=
      mul_le_mul_of_nonneg_left hθ₂.le hβ₂
    linarith

/-- Strict monotonicity of `fun β₂ ↦ qosSplitFactor (1 - β₂) β₂ p g₁ g₂ noiseVar` on `ℝ` when
`Complex.normSq g₂ < Complex.normSq g₁`, `0 < p`, and `0 < noiseVar`. -/
theorem qosSplitFactor_strictMono_beta2 {p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hg : Complex.normSq g₂ < Complex.normSq g₁) (hp : 0 < p) (hN : 0 < noiseVar) :
    StrictMono fun β₂ ↦ qosSplitFactor (1 - β₂) β₂ p g₁ g₂ noiseVar := by
  intro a b hab
  simp only [qosSplitFactor_def]
  have hθ : qosThreshold p g₁ noiseVar < qosThreshold p g₂ noiseVar :=
    qosThreshold_strictAnti_normSq hp hg hN
  have hdiff : (1 - b) * qosThreshold p g₁ noiseVar + b * qosThreshold p g₂ noiseVar -
      ((1 - a) * qosThreshold p g₁ noiseVar + a * qosThreshold p g₂ noiseVar) =
      (b - a) * (qosThreshold p g₂ noiseVar - qosThreshold p g₁ noiseVar) := by ring
  have hpos : 0 < (b - a) * (qosThreshold p g₂ noiseVar - qosThreshold p g₁ noiseVar) :=
    mul_pos (sub_pos.mpr hab) (sub_pos.mpr hθ)
  linarith

/-- Downlink weak-first SIC QoS guarantee: when user `g₂` is at most as strong as user `g₁`
(`Complex.normSq g₂ ≤ Complex.normSq g₁`, `0 < Complex.normSq g₂`) and weak user `g₂` is decoded
first treating `g₁` as interference while strong user `g₁` decodes `g₂` first (valid by
`nomaInterfRate_le_of_normSq_le`) and then decodes its own signal interference-free, any convex
split `δ₁ = qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar`, `δ₂ = 1 - δ₁` simultaneously meets or
exceeds both users' symmetric OMA rates. -/
theorem sicWeakFirst_qos_of_qosSplitFactor {β₁ β₂ p : ℝ} {g₁ g₂ : ℂ} {noiseVar : ℝ}
    (hg : Complex.normSq g₂ ≤ Complex.normSq g₁) (hg₂ : 0 < Complex.normSq g₂)
    (hp : 0 < p) (hN : 0 < noiseVar) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hsum : β₁ + β₂ = 1) :
    let δ₁ := qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar
    let δ₂ := 1 - δ₁
    omaRate p g₂ noiseVar ≤ nomaInterfRate δ₂ δ₁ p g₂ noiseVar ∧
      omaRate p g₁ noiseVar ≤ nomaCleanRate δ₁ p g₁ noiseVar := by
  intro δ₁ δ₂
  have hg₁ : 0 < Complex.normSq g₁ := lt_of_lt_of_le hg₂ hg
  have hθ_le : qosThreshold p g₁ noiseVar ≤ qosThreshold p g₂ noiseVar :=
    qosThreshold_anti_normSq hp.le hg hN
  have hδ₁_mem : δ₁ ∈ Set.Icc 0 1 := qosSplitFactor_mem_Icc hp.le hN hβ₁ hβ₂ hsum
  have hδ₂_mem : δ₂ ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr hδ₁_mem.2, by linarith [hδ₁_mem.1]⟩
  have hθ₁_le_δ₁ : qosThreshold p g₁ noiseVar ≤ δ₁ := by
    have h1 : (β₁ + β₂) * qosThreshold p g₁ noiseVar ≤
        β₁ * qosThreshold p g₁ noiseVar + β₂ * qosThreshold p g₂ noiseVar := by
      nlinarith
    rw [hsum, one_mul] at h1
    exact h1
  have hδ₁_le_θ₂ : δ₁ ≤ qosThreshold p g₂ noiseVar := by
    have h1 : β₁ * qosThreshold p g₁ noiseVar + β₂ * qosThreshold p g₂ noiseVar ≤
        (β₁ + β₂) * qosThreshold p g₂ noiseVar := by
      nlinarith
    rw [hsum, one_mul] at h1
    exact h1
  refine ⟨?_, ?_⟩
  · have hsub : 1 - δ₂ = δ₁ := by ring
    have hinterf := nomaInterfRate_ge_omaRate_iff (δ := δ₂) hp hg₂ hN hδ₂_mem
    rw [hsub] at hinterf
    exact hinterf.mpr (by linarith)
  · exact (nomaCleanRate_ge_omaRate_iff hp hg₁ hN hδ₁_mem.1).mpr hθ₁_le_δ₁

/-- Downlink swapped-order SIC failure: if co-channel interference is instead placed on user `g₁`
via `nomaInterfRate δ₁ δ₂ p g₁ noiseVar` under `δ₁ = qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar` and
`δ₂ = 1 - δ₁`, then `omaRate p g₁ noiseVar ≤ nomaInterfRate δ₁ δ₂ p g₁ noiseVar` is strictly
violated for every convex combination `(β₁, β₂)`. -/
theorem not_nomaInterfRate_ge_omaRate_of_qosSplitFactor {β₁ β₂ p : ℝ} {g₁ g₂ : ℂ}
    {noiseVar : ℝ} (hp : 0 < p) (hg₁ : 0 < Complex.normSq g₁) (hN : 0 < noiseVar)
    (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂) (hsum : β₁ + β₂ = 1) :
    let δ₁ := qosSplitFactor β₁ β₂ p g₁ g₂ noiseVar
    let δ₂ := 1 - δ₁
    ¬ (omaRate p g₁ noiseVar ≤ nomaInterfRate δ₁ δ₂ p g₁ noiseVar) := by
  intro δ₁ δ₂ hle
  have hδ₁_mem : δ₁ ∈ Set.Icc 0 1 := qosSplitFactor_mem_Icc hp.le hN hβ₁ hβ₂ hsum
  have hθ₁_lt : qosThreshold p g₁ noiseVar < 1 / 2 := qosThreshold_lt_half hp hg₁ hN
  have hθ₂_le : qosThreshold p g₂ noiseVar ≤ 1 / 2 := qosThreshold_le_half g₂ hp.le hN
  have hδ₁_le_half : δ₁ ≤ 1 / 2 := by
    have h1 : β₁ * qosThreshold p g₁ noiseVar + β₂ * qosThreshold p g₂ noiseVar ≤
        (β₁ + β₂) * (1 / 2) := by
      nlinarith
    rw [hsum, one_mul] at h1
    exact h1
  have hge := (nomaInterfRate_ge_omaRate_iff hp hg₁ hN hδ₁_mem).mp hle
  linarith

end QosAllocation

/-! ### 4. Multi-Cluster Energy Efficiency and Swapped-SIC Counterexample -/

section EnergyEfficiencyAndWitnesses

/-- Energy efficiency (in bits per Joule) of a two-user NOMA cluster with achievable user rates
`r₁`, `r₂` and total cluster power consumption `P`. -/
noncomputable def clusterEnergyEfficiency (r₁ r₂ P : ℝ) : ℝ :=
  (r₁ + r₂) / P

/-- Definitional equation for `clusterEnergyEfficiency`. -/
theorem clusterEnergyEfficiency_def (r₁ r₂ P : ℝ) :
    clusterEnergyEfficiency r₁ r₂ P = (r₁ + r₂) / P := by
  rfl

@[simp]
theorem clusterEnergyEfficiency_zero_rates (P : ℝ) :
    clusterEnergyEfficiency 0 0 P = 0 := by
  simp [clusterEnergyEfficiency_def]

/-- Aggregate network energy efficiency summed across a finite index set `s` of two-user NOMA
clusters with user rates `r₁`, `r₂` and cluster power consumptions `P`. -/
noncomputable def networkEnergyEfficiency {J : Type*} (s : Finset J) (r₁ r₂ P : J → ℝ) : ℝ :=
  ∑ j ∈ s, clusterEnergyEfficiency (r₁ j) (r₂ j) (P j)

/-- Definitional equation for `networkEnergyEfficiency`. -/
theorem networkEnergyEfficiency_def {J : Type*} (s : Finset J) (r₁ r₂ P : J → ℝ) :
    networkEnergyEfficiency s r₁ r₂ P =
      ∑ j ∈ s, clusterEnergyEfficiency (r₁ j) (r₂ j) (P j) := by
  rfl

@[simp]
theorem networkEnergyEfficiency_empty {J : Type*} (r₁ r₂ P : J → ℝ) :
    networkEnergyEfficiency ∅ r₁ r₂ P = 0 := by
  simp [networkEnergyEfficiency_def]

/-- Inserting a fresh cluster `j ∉ s` into `networkEnergyEfficiency` adds cluster `j`'s energy
efficiency. -/
theorem networkEnergyEfficiency_insert {J : Type*} [DecidableEq J] {j : J} {s : Finset J}
    (hj : j ∉ s) (r₁ r₂ P : J → ℝ) :
    networkEnergyEfficiency (insert j s) r₁ r₂ P =
      clusterEnergyEfficiency (r₁ j) (r₂ j) (P j) + networkEnergyEfficiency s r₁ r₂ P := by
  rw [networkEnergyEfficiency_def, Finset.sum_insert hj, networkEnergyEfficiency_def]

/-- Nonnegativity of `networkEnergyEfficiency` when every cluster in `s` has nonnegative sum rate
and positive power consumption. -/
theorem networkEnergyEfficiency_nonneg {J : Type*} (s : Finset J) (r₁ r₂ P : J → ℝ)
    (hr : ∀ j ∈ s, 0 ≤ r₁ j + r₂ j) (hP : ∀ j ∈ s, 0 < P j) :
    0 ≤ networkEnergyEfficiency s r₁ r₂ P := by
  rw [networkEnergyEfficiency_def]
  exact Finset.sum_nonneg fun j hj ↦ div_nonneg (hr j hj) (hP j hj).le

/-- Upper bound on `networkEnergyEfficiency` when every cluster `j ∈ s` consumes at least
`Pmin > 0` power and achieves nonnegative sum rate `0 ≤ r₁ j + r₂ j`. -/
theorem networkEnergyEfficiency_le_of_power_ge {J : Type*} (s : Finset J) (r₁ r₂ P : J → ℝ)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hr : ∀ j ∈ s, 0 ≤ r₁ j + r₂ j)
    (hP : ∀ j ∈ s, Pmin ≤ P j) :
    networkEnergyEfficiency s r₁ r₂ P ≤ (∑ j ∈ s, (r₁ j + r₂ j)) / Pmin := by
  rw [networkEnergyEfficiency_def, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [clusterEnergyEfficiency_def, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (hr j hj) hPmin (hP j hj)

private lemma sampleNomaPair_params {g₁ g₂ : ℂ} {p noiseVar : ℝ}
    (hg₁ : g₁ = ⟨2, 2⟩) (hg₂ : g₂ = ⟨2, 1⟩) (hp : p = 3) (hN : noiseVar = 1) :
    Complex.normSq g₁ = 8 ∧
    Complex.normSq g₂ = 5 ∧
    qosThreshold p g₁ noiseVar = 1 / 6 ∧
    qosThreshold p g₂ noiseVar = 1 / 5 ∧
    qosSplitFactor (1 / 2) (1 / 2) p g₁ g₂ noiseVar = 11 / 60 ∧
    1 - qosSplitFactor (1 / 2) (1 / 2) p g₁ g₂ noiseVar = 49 / 60 ∧
    omaRate p g₁ noiseVar = Real.logb 2 5 ∧
    omaRate p g₂ noiseVar = Real.logb 2 4 := by
  subst hg₁ hg₂ hp hN
  have hns₁ : Complex.normSq ⟨2, 2⟩ = 8 := by simp [Complex.normSq_apply]; norm_num
  have hns₂ : Complex.normSq ⟨2, 1⟩ = 5 := by simp [Complex.normSq_apply]; norm_num
  have h25 : Real.sqrt 25 = 5 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
    norm_num
  have h16 : Real.sqrt 16 = 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hθ₁ : qosThreshold 3 ⟨2, 2⟩ 1 = 1 / 6 := by
    rw [qosThreshold_def, hns₁]
    have h : 1 + ((3 : ℝ) / 1) * (8 : ℝ) = 25 := by norm_num
    rw [h, h25]
    norm_num
  have hθ₂ : qosThreshold 3 ⟨2, 1⟩ 1 = 1 / 5 := by
    rw [qosThreshold_def, hns₂]
    have h : 1 + ((3 : ℝ) / 1) * (5 : ℝ) = 16 := by norm_num
    rw [h, h16]
    norm_num
  have hδ₁ : qosSplitFactor (1 / 2) (1 / 2) 3 ⟨2, 2⟩ ⟨2, 1⟩ 1 = 11 / 60 := by
    simp only [qosSplitFactor_def, hθ₁, hθ₂]
    norm_num
  have hδ₂ : 1 - qosSplitFactor (1 / 2) (1 / 2) 3 ⟨2, 2⟩ ⟨2, 1⟩ 1 = 49 / 60 := by
    rw [hδ₁]
    norm_num
  have homa₁ : omaRate 3 ⟨2, 2⟩ 1 = Real.logb 2 5 := by
    rw [omaRate_def, hns₁]
    have harg : 1 + ((3 : ℝ) / 1) * (8 : ℝ) = 5 * 5 := by norm_num
    rw [harg, Real.logb_mul (by norm_num) (by norm_num)]
    ring
  have homa₂ : omaRate 3 ⟨2, 1⟩ 1 = Real.logb 2 4 := by
    rw [omaRate_def, hns₂]
    have harg : 1 + ((3 : ℝ) / 1) * (5 : ℝ) = 4 * 4 := by norm_num
    rw [harg, Real.logb_mul (by norm_num) (by norm_num)]
    ring
  exact ⟨hns₁, hns₂, hθ₁, hθ₂, hδ₁, hδ₂, homa₁, homa₂⟩

/-- Downlink swapped-SIC decoding counterexample on the benchmark pair `g₁ = 2 + 2i`, `g₂ = 2 + i`,
`p = 3`, `noiseVar = 1`, `β₁ = β₂ = 1 / 2`: decoding the stronger user `g₁` first with co-channel
interference from `g₂` yields `nomaInterfRate δ₁ δ₂ p g₁ noiseVar < omaRate p g₁ noiseVar`,
strictly violating `g₁`'s OMA QoS threshold. -/
theorem sampleNomaPair_swappedSic_counterexample :
    let g₁ : ℂ := ⟨2, 2⟩
    let g₂ : ℂ := ⟨2, 1⟩
    let p : ℝ := 3
    let noiseVar : ℝ := 1
    let δ₁ : ℝ := qosSplitFactor (1 / 2) (1 / 2) p g₁ g₂ noiseVar
    let δ₂ : ℝ := 1 - δ₁
    nomaInterfRate δ₁ δ₂ p g₁ noiseVar < omaRate p g₁ noiseVar ∧
    ¬ (omaRate p g₁ noiseVar ≤ nomaInterfRate δ₁ δ₂ p g₁ noiseVar) := by
  intro g₁ g₂ p noiseVar δ₁ δ₂
  obtain ⟨hns₁, _, _, _, hδ₁, hδ₂, homa₁, _⟩ := sampleNomaPair_params rfl rfl rfl rfl
  have hδ₁' : δ₁ = 11 / 60 := hδ₁
  have hδ₂' : δ₂ = 49 / 60 := hδ₂
  have hlt : nomaInterfRate δ₁ δ₂ p g₁ noiseVar < omaRate p g₁ noiseVar := by
    rw [homa₁, nomaInterfRate_def, hns₁, hδ₁', hδ₂']
    have harg : 1 + ((11 / 60 : ℝ) * p * 8) / ((49 / 60 : ℝ) * p * 8 + noiseVar) = 125 / 103 := by
      norm_num [p, noiseVar]
    rw [harg]
    exact Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  exact ⟨hlt, not_le_of_gt hlt⟩

end EnergyEfficiencyAndWitnesses

end PaperLib.InformationTheory.NomaChannel
