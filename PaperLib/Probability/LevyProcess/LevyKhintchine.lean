module

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ConvSemigroup
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.MeasureTheory.Measure.LevyConvergence
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.Filtration

/-!
# Lévy Measures, Lévy–Khintchine Semigroups, and Big-Jump Factorization

This module develops multivariate Lévy–Khintchine theory on $\mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), building on `PaperLib.Probability.LevyProcess.Basic`,
`PaperLib.Probability.LevyProcess.ConvSemigroup`, Mathlib's
`ProbabilityTheory.multivariateGaussian`, and
`TauCeti.exists_probabilityMeasure_of_tendsto_charFun`:

1. **Lévy measures** (extending `ProbabilityTheory.IsLevyMeasure` from
   `PaperLib.Probability.LevyProcess.Basic`): integrability of $z \mapsto \min(1, \|z\|^2)$,
   closure under restriction/addition/scaling, finiteness on $\{\|z\| \ge \varepsilon\}$
   ($\varepsilon > 0$), and automatic $\sigma$-finiteness.
2. **Jump truncation** (`ProbabilityTheory.bigJumpMeasure`, `ProbabilityTheory.smallJumpMeasure`):
   exact splitting $\nu = \nu_\varepsilon + \nu^\varepsilon$ into a finite big-jump measure and a
   residual small-jump Lévy measure.
3. **Lévy characteristic triplets** (`ProbabilityTheory.LevyTriplet`): $(b, Q, \nu)$ on
   $\mathbb{R}^d$ relative to $z \mapsto z / (1 + \|z\|^2)$, with Gaussian, compound Poisson,
   small-jump, and superposition constructors.
4. **Lévy–Khintchine exponent and semigroup** (`ProbabilityTheory.levyKhintchineKernel`,
   `ProbabilityTheory.levyKhintchineExponent`, `ProbabilityTheory.levyKhintchineSemigroup`):
   global continuity of $\Psi_\tau$, unconditional construction of $(P_t^\tau)_{t \ge 0}$ with
   $\widehat{P_t^\tau}(u) = \exp(t\,\Psi_\tau(u))$, Gaussian and compound Poisson identifications,
   and the **Big-Jump Factorization Theorem**
   $P_t^\tau = P_t^{\nu_\varepsilon} \ast P_t^{\tau_\varepsilon}$.
5. **Triplet-indexed Lévy processes** (`ProbabilityTheory.HasLevySemigroupLaw`,
   `ProbabilityTheory.IsLevyTripletProcess`): semigroup law matching, càdlàg stochastic processes
   with independent stationary increments prescribed by $\tau$, shifted convolution laws, and
   nontrivial positive and negative witnesses.

## Main declarations

* `ProbabilityTheory.IsLevyMeasure.integrable_min_one_norm_sq`,
  `ProbabilityTheory.IsLevyMeasure.isFiniteMeasure_restrict_norm_ge`,
  `ProbabilityTheory.IsLevyMeasure.sigmaFinite`.
* `ProbabilityTheory.bigJumpMeasure`, `ProbabilityTheory.smallJumpMeasure`,
  `ProbabilityTheory.bigJumpMeasure_add_smallJumpMeasure`,
  `ProbabilityTheory.isFiniteMeasure_bigJumpMeasure`.
* `ProbabilityTheory.LevyTriplet`, `ProbabilityTheory.LevyTriplet.gaussian`,
  `ProbabilityTheory.LevyTriplet.compoundPoisson`, `ProbabilityTheory.LevyTriplet.smallJump`,
  `ProbabilityTheory.LevyTriplet.add`.
* `ProbabilityTheory.levyKhintchineKernel`, `ProbabilityTheory.integrable_levyKhintchineKernel`,
  `ProbabilityTheory.levyKhintchineExponent`, `ProbabilityTheory.continuous_levyKhintchineExponent`.
* `ProbabilityTheory.levyKhintchineSemigroup`,
  `ProbabilityTheory.charFun_levyKhintchineSemigroup`,
  `ProbabilityTheory.isConvSemigroup_levyKhintchineSemigroup`,
  `ProbabilityTheory.levyKhintchineSemigroup_gaussian`,
  `ProbabilityTheory.levyKhintchineSemigroup_compoundPoisson`,
  `ProbabilityTheory.levyKhintchineSemigroup_eq_conv_bigJump`.
* `ProbabilityTheory.HasLevySemigroupLaw`, `ProbabilityTheory.IsLevyTripletProcess`,
  `ProbabilityTheory.IsLevyTripletProcess.hasLaw_const_add`,
  `ProbabilityTheory.exists_isLevyTripletProcess_compoundPoisson_unit`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### Lévy measures -/

section IsLevyMeasure

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- A Lévy measure puts no atom at the origin. -/
theorem IsLevyMeasure.measure_singleton_zero {ν : Measure E} (hν : IsLevyMeasure ν) :
    ν {0} = 0 := hν.1

/-- A Lévy measure integrates the truncated quadratic weight $z \mapsto \min(1, \|z\|^2)$. -/
theorem IsLevyMeasure.integrable_min_one_norm_sq [OpensMeasurableSpace E] {ν : Measure E}
    (hν : IsLevyMeasure ν) : Integrable (fun z : E ↦ min (1 : ℝ) (‖z‖ ^ 2)) ν := by
  refine ⟨(continuous_const.min (continuous_norm.pow 2)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun z ↦ ?_).trans_lt hν.2
  rw [Real.eNorm_eq_ofReal (le_min zero_le_one (sq_nonneg _)), min_comm]

/-- The zero measure is a Lévy measure. -/
theorem isLevyMeasure_zero : IsLevyMeasure (0 : Measure E) :=
  ⟨by simp, by simp⟩

/-- Every finite measure with no atom at zero is a Lévy measure. -/
theorem isLevyMeasure_of_isFiniteMeasure {ν : Measure E} [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) : IsLevyMeasure ν := by
  refine ⟨h0, (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt ?_⟩
  simp [measure_lt_top]

/-- A Dirac mass at any nonzero point is a Lévy measure. -/
theorem isLevyMeasure_dirac [OpensMeasurableSpace E] {x : E} (hx : x ≠ 0) :
    IsLevyMeasure (Measure.dirac x) := by
  refine isLevyMeasure_of_isFiniteMeasure ?_
  have hmem : x ∉ ({0} : Set E) := fun h ↦ hx (Set.mem_singleton_iff.mp h)
  rw [Measure.dirac_apply' x isClosed_singleton.measurableSet, Set.indicator_of_notMem hmem]

/-- Restricting a Lévy measure to any subset yields a Lévy measure. -/
theorem IsLevyMeasure.restrict {ν : Measure E} (hν : IsLevyMeasure ν) (s : Set E) :
    IsLevyMeasure (ν.restrict s) :=
  ⟨le_antisymm ((Measure.restrict_apply_le s {0}).trans_eq hν.1) bot_le,
    (setLIntegral_le_lintegral _ _).trans_lt hν.2⟩

/-- The sum of two Lévy measures is a Lévy measure. -/
theorem IsLevyMeasure.add {ν₁ ν₂ : Measure E} (hν₁ : IsLevyMeasure ν₁) (hν₂ : IsLevyMeasure ν₂) :
    IsLevyMeasure (ν₁ + ν₂) :=
  ⟨by simp [hν₁.1, hν₂.1],
    by rw [lintegral_add_measure]; exact ENNReal.add_lt_top.mpr ⟨hν₁.2, hν₂.2⟩⟩

/-- Scaling a Lévy measure by a finite nonnegative constant yields a Lévy measure. -/
theorem IsLevyMeasure.smul {ν : Measure E} (hν : IsLevyMeasure ν) (c : ℝ≥0) :
    IsLevyMeasure ((c : ℝ≥0∞) • ν) :=
  ⟨by simp [hν.1],
    by rw [lintegral_smul_measure]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top hν.2⟩

/-- Away from any positive radius $\varepsilon > 0$, a Lévy measure has finite total mass. -/
theorem IsLevyMeasure.isFiniteMeasure_restrict_norm_ge [OpensMeasurableSpace E] {ν : Measure E}
    (hν : IsLevyMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure (ν.restrict {z : E | ε ≤ ‖z‖}) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact hν.measure_norm_ge_lt_top hε⟩

/-- Every Lévy measure on a normed space with open sets measurable is $\sigma$-finite. -/
theorem IsLevyMeasure.sigmaFinite [OpensMeasurableSpace E] {ν : Measure E}
    (hν : IsLevyMeasure ν) : SigmaFinite ν :=
  sigmaFinite_of_isLevyMeasure hν

end IsLevyMeasure

/-! ### Big-jump and small-jump truncation -/

section JumpTruncation

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The big-jump component of a jump intensity measure $\nu$ at threshold $\varepsilon$: if $\nu$ is
finite, it is kept unchanged; otherwise it is restricted to $\{z : \|z\| \ge \varepsilon\}$. -/
def bigJumpMeasure (ν : Measure E) (ε : ℝ) : Measure E :=
  if ν Set.univ < ⊤ then ν else ν.restrict {z : E | ε ≤ ‖z‖}

/-- The residual small-jump component of a jump intensity measure $\nu$ at threshold $\varepsilon$:
zero when $\nu$ is finite, and $\nu|_{\{\|z\| < \varepsilon\}}$ otherwise. -/
def smallJumpMeasure (ν : Measure E) (ε : ℝ) : Measure E :=
  if ν Set.univ < ⊤ then 0 else ν.restrict {z : E | ‖z‖ < ε}

/-- Defining equation for `ProbabilityTheory.bigJumpMeasure`. -/
theorem bigJumpMeasure_def (ν : Measure E) (ε : ℝ) :
    bigJumpMeasure ν ε = if ν Set.univ < ⊤ then ν else ν.restrict {z : E | ε ≤ ‖z‖} := (rfl)

/-- Defining equation for `ProbabilityTheory.smallJumpMeasure`. -/
theorem smallJumpMeasure_def (ν : Measure E) (ε : ℝ) :
    smallJumpMeasure ν ε = if ν Set.univ < ⊤ then 0 else ν.restrict {z : E | ‖z‖ < ε} := (rfl)

@[simp, grind =]
theorem bigJumpMeasure_of_lt_top {ν : Measure E} (hν : ν Set.univ < ⊤) (ε : ℝ) :
    bigJumpMeasure ν ε = ν := by simp [bigJumpMeasure_def, hν]

@[simp, grind =]
theorem bigJumpMeasure_of_eq_top {ν : Measure E} (hν : ν Set.univ = ⊤) (ε : ℝ) :
    bigJumpMeasure ν ε = ν.restrict {z : E | ε ≤ ‖z‖} := by simp [bigJumpMeasure_def, hν]

@[simp, grind =]
theorem smallJumpMeasure_of_lt_top {ν : Measure E} (hν : ν Set.univ < ⊤) (ε : ℝ) :
    smallJumpMeasure ν ε = 0 := by simp [smallJumpMeasure_def, hν]

@[simp, grind =]
theorem smallJumpMeasure_of_eq_top {ν : Measure E} (hν : ν Set.univ = ⊤) (ε : ℝ) :
    smallJumpMeasure ν ε = ν.restrict {z : E | ‖z‖ < ε} := by simp [smallJumpMeasure_def, hν]

/-- The big-jump component of the zero measure is zero. -/
theorem bigJumpMeasure_zero (ε : ℝ) : bigJumpMeasure (0 : Measure E) ε = 0 := by simp

/-- The small-jump component of the zero measure is zero. -/
theorem smallJumpMeasure_zero (ε : ℝ) : smallJumpMeasure (0 : Measure E) ε = 0 := by simp

/-- Exact additive decomposition $\nu_\varepsilon + \nu^\varepsilon = \nu$ for every measure $\nu$
and threshold $\varepsilon \in \mathbb{R}$. -/
theorem bigJumpMeasure_add_smallJumpMeasure [OpensMeasurableSpace E] (ν : Measure E) (ε : ℝ) :
    bigJumpMeasure ν ε + smallJumpMeasure ν ε = ν := by
  by_cases hν : ν Set.univ < ⊤
  · simp [hν]
  · have htop : ν Set.univ = ⊤ := top_unique (not_lt.mp hν)
    have hcompl : {z : E | ‖z‖ < ε} = {z : E | ε ≤ ‖z‖}ᶜ := by ext z; simp [not_le]
    have hs : MeasurableSet {z : E | ε ≤ ‖z‖} :=
      (isClosed_le continuous_const continuous_norm).measurableSet
    rw [bigJumpMeasure_of_eq_top htop, smallJumpMeasure_of_eq_top htop, hcompl,
      Measure.restrict_add_restrict_compl hs]

/-- For every Lévy measure $\nu$ and threshold $\varepsilon > 0$, `bigJumpMeasure ν ε` is finite. -/
theorem isFiniteMeasure_bigJumpMeasure [OpensMeasurableSpace E] {ν : Measure E}
    (hν : IsLevyMeasure ν) {ε : ℝ} (hε : 0 < ε) :
    IsFiniteMeasure (bigJumpMeasure ν ε) := by
  by_cases hfin : ν Set.univ < ⊤
  · rw [bigJumpMeasure_of_lt_top hfin]; exact ⟨hfin⟩
  · rw [bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    exact hν.isFiniteMeasure_restrict_norm_ge hε

/-- The big-jump truncation of a Lévy measure is again a Lévy measure. -/
theorem isLevyMeasure_bigJumpMeasure {ν : Measure E} (hν : IsLevyMeasure ν) (ε : ℝ) :
    IsLevyMeasure (bigJumpMeasure ν ε) := by
  by_cases hfin : ν Set.univ < ⊤
  · rw [bigJumpMeasure_of_lt_top hfin]; exact hν
  · rw [bigJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    exact hν.restrict _

/-- The small-jump residual of a Lévy measure is again a Lévy measure. -/
theorem isLevyMeasure_smallJumpMeasure {ν : Measure E} (hν : IsLevyMeasure ν) (ε : ℝ) :
    IsLevyMeasure (smallJumpMeasure ν ε) := by
  by_cases hfin : ν Set.univ < ⊤
  · rw [smallJumpMeasure_of_lt_top hfin]; exact isLevyMeasure_zero
  · rw [smallJumpMeasure_of_eq_top (top_unique (not_lt.mp hfin))]
    exact hν.restrict _

end JumpTruncation

/-! ### Canonical Lévy characteristic triplets -/

section LevyTriplet

/-- A canonical Lévy characteristic triplet $(b, Q, \nu)$ on $\mathbb{R}^d$ relative to the smooth
truncation function $z \mapsto z / (1 + \|z\|^2)$. -/
@[ext]
structure LevyTriplet (d : ℕ) where
  /-- The drift vector $b \in \mathbb{R}^d$ relative to $z \mapsto z / (1 + \|z\|^2)$. -/
  drift : EuclideanSpace ℝ (Fin d)
  /-- The Gaussian covariance matrix $Q \in \mathbb{R}^{d \times d}$. -/
  cov : Matrix (Fin d) (Fin d) ℝ
  /-- Positive semidefiniteness of the Gaussian covariance matrix $Q$. -/
  cov_posSemidef : cov.PosSemidef
  /-- The Lévy jump intensity measure $\nu$ on $\mathbb{R}^d$. -/
  levyMeasure : Measure (EuclideanSpace ℝ (Fin d))
  /-- Proof that `levyMeasure` is a Lévy measure. -/
  isLevyMeasure : IsLevyMeasure levyMeasure

namespace LevyTriplet

variable {d : ℕ}

/-- The purely Gaussian Lévy triplet $(b, Q, 0)$ with drift $b$ and positive-semidefinite
covariance matrix $Q$. -/
def gaussian (b : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) : LevyTriplet d where
  drift := b
  cov := Q
  cov_posSemidef := hQ
  levyMeasure := 0
  isLevyMeasure := isLevyMeasure_zero

@[simp, grind =]
theorem gaussian_drift (b : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) : (gaussian b Q hQ).drift = b := (rfl)

@[simp, grind =]
theorem gaussian_cov (b : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) : (gaussian b Q hQ).cov = Q := (rfl)

@[simp, grind =]
theorem gaussian_levyMeasure (b : EuclideanSpace ℝ (Fin d)) (Q : Matrix (Fin d) (Fin d) ℝ)
    (hQ : Q.PosSemidef) : (gaussian b Q hQ).levyMeasure = 0 := (rfl)

/-- The compound Poisson Lévy triplet associated with a finite jump intensity $\nu$ having no atom
at zero; its drift $\int \frac{z}{1 + \|z\|^2}\,\mathrm{d}\nu(z)$ cancels the smooth truncation so
that its semigroup agrees with `compoundPoissonSemigroup ν`. -/
def compoundPoisson (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) : LevyTriplet d where
  drift := ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  levyMeasure := ν
  isLevyMeasure := isLevyMeasure_of_isFiniteMeasure h0

@[simp, grind =]
theorem compoundPoisson_drift (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) :
    (compoundPoisson ν h0).drift = ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν := (rfl)

@[simp, grind =]
theorem compoundPoisson_cov (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) : (compoundPoisson ν h0).cov = 0 := (rfl)

@[simp, grind =]
theorem compoundPoisson_levyMeasure (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (h0 : ν {0} = 0) : (compoundPoisson ν h0).levyMeasure = ν := (rfl)

/-- The residual small-jump Lévy triplet obtained from `τ` by removing the compound Poisson
component of intensity `bigJumpMeasure τ.levyMeasure ε` and its compensating drift. -/
def smallJump (τ : LevyTriplet d) (ε : ℝ) : LevyTriplet d where
  drift := τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(bigJumpMeasure τ.levyMeasure ε)
  cov := τ.cov
  cov_posSemidef := τ.cov_posSemidef
  levyMeasure := smallJumpMeasure τ.levyMeasure ε
  isLevyMeasure := isLevyMeasure_smallJumpMeasure τ.isLevyMeasure ε

@[simp, grind =]
theorem smallJump_drift (τ : LevyTriplet d) (ε : ℝ) :
    (τ.smallJump ε).drift =
      τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂(bigJumpMeasure τ.levyMeasure ε) := (rfl)

@[simp, grind =]
theorem smallJump_cov (τ : LevyTriplet d) (ε : ℝ) : (τ.smallJump ε).cov = τ.cov := (rfl)

@[simp, grind =]
theorem smallJump_levyMeasure (τ : LevyTriplet d) (ε : ℝ) :
    (τ.smallJump ε).levyMeasure = smallJumpMeasure τ.levyMeasure ε := (rfl)

/-- Componentwise superposition of two Lévy triplets on $\mathbb{R}^d$. -/
def add (τ₁ τ₂ : LevyTriplet d) : LevyTriplet d where
  drift := τ₁.drift + τ₂.drift
  cov := τ₁.cov + τ₂.cov
  cov_posSemidef := τ₁.cov_posSemidef.add τ₂.cov_posSemidef
  levyMeasure := τ₁.levyMeasure + τ₂.levyMeasure
  isLevyMeasure := τ₁.isLevyMeasure.add τ₂.isLevyMeasure

@[simp, grind =]
theorem add_drift (τ₁ τ₂ : LevyTriplet d) : (τ₁.add τ₂).drift = τ₁.drift + τ₂.drift := (rfl)

@[simp, grind =]
theorem add_cov (τ₁ τ₂ : LevyTriplet d) : (τ₁.add τ₂).cov = τ₁.cov + τ₂.cov := (rfl)

@[simp, grind =]
theorem add_levyMeasure (τ₁ τ₂ : LevyTriplet d) :
    (τ₁.add τ₂).levyMeasure = τ₁.levyMeasure + τ₂.levyMeasure := (rfl)

/-- At every threshold $\varepsilon > 0$, adding the big-jump compound Poisson triplet to the
residual small-jump triplet recovers `τ` identically. -/
theorem compoundPoisson_bigJump_add_smallJump (τ : LevyTriplet d) {ε : ℝ} (hε : 0 < ε) :
    have : IsFiniteMeasure (bigJumpMeasure τ.levyMeasure ε) :=
      isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure hε
    (compoundPoisson (bigJumpMeasure τ.levyMeasure ε)
      (isLevyMeasure_bigJumpMeasure τ.isLevyMeasure ε).measure_singleton_zero).add
        (τ.smallJump ε) = τ := by
  let := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure hε
  ext : 1
  · simp [add_sub_cancel]
  · simp
  · exact bigJumpMeasure_add_smallJumpMeasure τ.levyMeasure ε

end LevyTriplet

end LevyTriplet

/-! ### Lévy–Khintchine kernel and characteristic exponent -/

section LevyKhintchineExponent

variable {d : ℕ}

/-- The smoothly compensated Lévy–Khintchine jump kernel
$K(u, z) = e^{i \langle z, u \rangle} - 1 - \frac{i \langle z, u \rangle}{1 + \|z\|^2}$. -/
def levyKhintchineKernel (u z : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 -
    (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)

/-- Defining equation for `ProbabilityTheory.levyKhintchineKernel`. -/
theorem levyKhintchineKernel_def (u z : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineKernel u z =
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 -
        (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) := (rfl)

@[simp, grind =]
theorem levyKhintchineKernel_zero_left (z : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineKernel 0 z = 0 := by simp [levyKhintchineKernel_def]

@[simp, grind =]
theorem levyKhintchineKernel_zero_right (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineKernel u 0 = 0 := by simp [levyKhintchineKernel_def]

private lemma integrable_smoothTrunc (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] :
    Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / (1 + ‖z‖ ^ 2)) • z) ν := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / (1 + ‖z‖ ^ 2)) • z :=
    (continuous_const.div (continuous_const.add (continuous_norm.pow 2))
      fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne').smul continuous_id
  refine Integrable.of_bound hcont.aestronglyMeasurable (1 / 2) (ae_of_all _ fun z ↦ ?_)
  have hpos : 0 < 1 + ‖z‖ ^ 2 := by positivity
  rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_eq_div,
    div_le_div_iff₀ hpos zero_lt_two]
  nlinarith [sq_nonneg (‖z‖ - 1)]

private lemma integral_levyKhintchineKernel_of_isFiniteMeasure
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν] (u : EuclideanSpace ℝ (Fin d)) :
    (⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν, u⟫ : ℂ) * Complex.I +
        ∫ z, levyKhintchineKernel u z ∂ν =
      ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂ν := by
  have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ν := by
    refine Integrable.of_bound (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1).aestronglyMeasurable 2 (ae_of_all _ fun z ↦ ?_)
    have hexp : ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    calc
      ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [hexp, norm_one]; norm_num
  have hreal : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪z, u⟫ / (1 + ‖z‖ ^ 2)) ν := by
    have h := (innerSL ℝ (E := EuclideanSpace ℝ (Fin d)) u).integrable_comp
      (integrable_smoothTrunc ν)
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, one_div,
      inv_mul_eq_div] using h
  have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦
      (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)) ν := hreal.ofReal.mul_const Complex.I
  have hinner : ⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂ν, u⟫ = ∫ z, ⟪z, u⟫ / (1 + ‖z‖ ^ 2) ∂ν := by
    have hL := (innerSL ℝ (E := EuclideanSpace ℝ (Fin d)) u).integral_comp_comm
      (integrable_smoothTrunc ν)
    simpa [innerSL_apply_apply, real_inner_smul_right, real_inner_comm, one_div,
      inv_mul_eq_div] using hL.symm
  have hsplit : (∫ z, levyKhintchineKernel u z ∂ν) =
      (∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂ν) -
        ∫ z, (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) ∂ν := integral_sub h1 h2
  rw [hinner, hsplit, integral_mul_const, integral_complex_ofReal]
  ring

private lemma norm_cexp_mul_I_sub_one_sub_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖ ≤ 3 * θ ^ 2 := by
  by_cases hθ : |θ| ≤ 1
  · have hnorm : ‖(θ : ℂ) * Complex.I‖ ≤ 1 := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hθ
    have h1 := Complex.norm_exp_sub_one_sub_id_le hnorm
    have hsq : ‖(θ : ℂ) * Complex.I‖ ^ 2 = θ ^ 2 := by simp [Complex.norm_real, Real.norm_eq_abs]
    rw [hsq] at h1
    nlinarith [sq_nonneg θ]
  · have hgt : 1 < |θ| := not_le.mp hθ
    have hexp : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 := by simp [Complex.norm_exp_ofReal_mul_I]
    calc
      ‖Complex.exp ((θ : ℂ) * Complex.I) - 1 - (θ : ℂ) * Complex.I‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ + ‖(θ : ℂ) * Complex.I‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + |θ| := by
        refine add_le_add (norm_sub_le _ _) ?_
        simp [Complex.norm_real, Real.norm_eq_abs]
      _ = 2 + |θ| := by rw [hexp, norm_one]; ring
      _ ≤ 3 * θ ^ 2 := by nlinarith [sq_abs θ]

/-- Uniform domination bound for the compensated Lévy–Khintchine kernel:
$\|K(u, z)\| \le (2 + \|u\| + 3\|u\|^2)\,\min(1, \|z\|^2)$ for all $u, z \in \mathbb{R}^d$. -/
theorem norm_levyKhintchineKernel_le (u z : EuclideanSpace ℝ (Fin d)) :
    ‖levyKhintchineKernel u z‖ ≤ (2 + ‖u‖ + 3 * ‖u‖ ^ 2) * min (1 : ℝ) (‖z‖ ^ 2) := by
  have hcs : |⟪z, u⟫| ≤ ‖z‖ * ‖u‖ := abs_real_inner_le_norm z u
  have hden : 0 < 1 + ‖z‖ ^ 2 := by positivity
  by_cases hz : ‖z‖ ≤ 1
  · rw [min_eq_right (by nlinarith [norm_nonneg z]), levyKhintchineKernel_def]
    have hreal : ⟪z, u⟫ - ⟪z, u⟫ / (1 + ‖z‖ ^ 2) = ⟪z, u⟫ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) := by
      field_simp [hden.ne']; ring
    have hcast : ((⟪z, u⟫ : ℂ) - ((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ)) =
        ((⟪z, u⟫ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) := by exact_mod_cast hreal
    have hsplit : Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 -
        (((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) =
      (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 - (⟪z, u⟫ : ℂ) * Complex.I) +
        (((⟪z, u⟫ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I) := by
      linear_combination hcast * Complex.I
    rw [hsplit]
    have hterm1 : ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 - (⟪z, u⟫ : ℂ) * Complex.I‖ ≤
        3 * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by
      calc
        _ ≤ 3 * ⟪z, u⟫ ^ 2 := norm_cexp_mul_I_sub_one_sub_le ⟪z, u⟫
        _ = 3 * |⟪z, u⟫| ^ 2 := by rw [sq_abs]
        _ ≤ 3 * (‖z‖ * ‖u‖) ^ 2 := by gcongr
        _ = 3 * ‖u‖ ^ 2 * ‖z‖ ^ 2 := by ring
    have hterm2 : ‖(((⟪z, u⟫ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤
        ‖u‖ * ‖z‖ ^ 2 := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_div, abs_mul, abs_of_pos hden, abs_of_nonneg (sq_nonneg ‖z‖)]
      calc
        |⟪z, u⟫| * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) ≤ |⟪z, u⟫| * ‖z‖ ^ 2 :=
          div_le_self (mul_nonneg (abs_nonneg _) (sq_nonneg _)) (by linarith [sq_nonneg ‖z‖])
        _ ≤ (‖z‖ * ‖u‖) * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
        _ ≤ (1 * ‖u‖) * ‖z‖ ^ 2 := by gcongr
        _ = ‖u‖ * ‖z‖ ^ 2 := by ring
    calc
      _ ≤ ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1 - (⟪z, u⟫ : ℂ) * Complex.I‖ +
            ‖(((⟪z, u⟫ * ‖z‖ ^ 2 / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
      _ ≤ 3 * ‖u‖ ^ 2 * ‖z‖ ^ 2 + ‖u‖ * ‖z‖ ^ 2 := add_le_add hterm1 hterm2
      _ ≤ (2 + ‖u‖ + 3 * ‖u‖ ^ 2) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  · have hgt : 1 < ‖z‖ := not_le.mp hz
    rw [min_eq_left (by nlinarith), mul_one, levyKhintchineKernel_def]
    have hexp : ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)‖ = 1 := by
      simp [Complex.norm_exp_ofReal_mul_I]
    have hcomp : ‖(((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ ≤ ‖u‖ := by
      rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_div, abs_of_pos hden, div_le_iff₀ hden]
      nlinarith [sq_nonneg (‖z‖ - 1), norm_nonneg u]
    calc
      _ ≤ ‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1‖ +
            ‖(((⟪z, u⟫ / (1 + ‖z‖ ^ 2) : ℝ) : ℂ) * Complex.I)‖ := norm_sub_le _ _
      _ ≤ (‖Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖) + ‖u‖ :=
        add_le_add (norm_sub_le _ _) hcomp
      _ = 2 + ‖u‖ := by rw [hexp, norm_one]; ring
      _ ≤ 2 + ‖u‖ + 3 * ‖u‖ ^ 2 := by nlinarith [sq_nonneg ‖u‖]

/-- For every Lévy measure $\nu$ on $\mathbb{R}^d$ and frequency $u \in \mathbb{R}^d$, the
compensated Lévy–Khintchine kernel $z \mapsto K(u, z)$ is $\nu$-integrable. -/
theorem integrable_levyKhintchineKernel {ν : Measure (EuclideanSpace ℝ (Fin d))}
    (hν : IsLevyMeasure ν) (u : EuclideanSpace ℝ (Fin d)) :
    Integrable (levyKhintchineKernel u) ν := by
  have hcont : Continuous (levyKhintchineKernel u) := by
    unfold levyKhintchineKernel
    refine ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)).mul
        continuous_const)).sub continuous_const).sub
      ((Complex.continuous_ofReal.comp ((continuous_id.inner continuous_const).div
        (continuous_const.add (continuous_norm.pow 2))
        (fun z ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'))).mul continuous_const)
  refine (hν.integrable_min_one_norm_sq.const_mul (2 + ‖u‖ + 3 * ‖u‖ ^ 2)).mono'
    hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ norm_levyKhintchineKernel_le u z)

/-- The Lévy–Khintchine characteristic exponent $\Psi_\tau(u)$ of a Lévy triplet
$\tau = (b, Q, \nu)$ on $\mathbb{R}^d$. -/
def levyKhintchineExponent (τ : LevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) : ℂ :=
  (⟪τ.drift, u⟫ : ℂ) * Complex.I -
    (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) : ℝ) : ℂ) +
    ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure

/-- Defining equation for `ProbabilityTheory.levyKhintchineExponent`. -/
theorem levyKhintchineExponent_def (τ : LevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent τ u =
      (⟪τ.drift, u⟫ : ℂ) * Complex.I -
        (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) : ℝ) : ℂ) +
        ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure := (rfl)

@[simp, grind =]
theorem levyKhintchineExponent_zero (τ : LevyTriplet d) :
    levyKhintchineExponent τ 0 = 0 := by simp [levyKhintchineExponent_def]

/-- Evaluation of the Lévy–Khintchine exponent on a Gaussian triplet $(b, Q, 0)$. -/
theorem levyKhintchineExponent_gaussian (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (LevyTriplet.gaussian b Q hQ) u =
      (⟪b, u⟫ : ℂ) * Complex.I - (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ Q.mulVec u.ofLp) : ℝ) : ℂ) := by
  simp [levyKhintchineExponent_def]

/-- Evaluation of the Lévy–Khintchine exponent on a finite-activity compound Poisson triplet. -/
theorem levyKhintchineExponent_compoundPoisson (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (h0 : ν {0} = 0) (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (LevyTriplet.compoundPoisson ν h0) u =
      ∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂ν := by
  rw [levyKhintchineExponent_def, LevyTriplet.compoundPoisson_drift,
    LevyTriplet.compoundPoisson_cov, LevyTriplet.compoundPoisson_levyMeasure]
  simp only [Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero]
  exact integral_levyKhintchineKernel_of_isFiniteMeasure ν u

/-- Additivity of the Lévy–Khintchine exponent under superposition of triplets. -/
theorem levyKhintchineExponent_add (τ₁ τ₂ : LevyTriplet d) (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent (τ₁.add τ₂) u =
      levyKhintchineExponent τ₁ u + levyKhintchineExponent τ₂ u := by
  simp only [levyKhintchineExponent_def, LevyTriplet.add_drift, LevyTriplet.add_cov,
    LevyTriplet.add_levyMeasure, inner_add_left, Matrix.add_mulVec, dotProduct_add]
  rw [integral_add_measure (integrable_levyKhintchineKernel τ₁.isLevyMeasure u)
    (integrable_levyKhintchineKernel τ₂.isLevyMeasure u)]
  push_cast
  ring

/-- Splitting of the Lévy–Khintchine exponent into its finite-activity big-jump compound Poisson
exponent and its residual small-jump exponent at any threshold $\varepsilon > 0$. -/
theorem levyKhintchineExponent_eq_bigJump_add_smallJump (τ : LevyTriplet d) {ε : ℝ} (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin d)) :
    levyKhintchineExponent τ u =
      (∫ z, (Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1) ∂(bigJumpMeasure τ.levyMeasure ε)) +
        levyKhintchineExponent (τ.smallJump ε) u := by
  let := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure hε
  have hdecomp := LevyTriplet.compoundPoisson_bigJump_add_smallJump τ hε
  conv_lhs => rw [← hdecomp]
  rw [levyKhintchineExponent_add, levyKhintchineExponent_compoundPoisson]

/-- The Lévy–Khintchine characteristic exponent $\Psi_\tau : \mathbb{R}^d \to \mathbb{C}$ is
everywhere continuous. -/
@[fun_prop]
theorem continuous_levyKhintchineExponent (τ : LevyTriplet d) :
    Continuous (levyKhintchineExponent τ) := by
  unfold levyKhintchineExponent
  have h1 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦ (⟪τ.drift, u⟫ : ℂ) * Complex.I :=
    (Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul continuous_const
  have h2 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) : ℝ) : ℂ) := by
    have hq : ∀ u : EuclideanSpace ℝ (Fin d),
        u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) τ.cov u⟫ :=
      fun u ↦ by simp [Matrix.inner_toEuclideanCLM]
    simp_rw [hq]
    exact Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_id.inner (Matrix.toEuclideanCLM (𝕜 := ℝ) τ.cov).continuous))
  have h3 : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
      ∫ z, levyKhintchineKernel u z ∂τ.levyMeasure := by
    rw [continuous_iff_continuousAt]
    intro u₀
    set R : ℝ := ‖u₀‖ + 1
    set C : ℝ := 2 + R + 3 * R ^ 2
    refine MeasureTheory.continuousAt_of_dominated
      (bound := fun z ↦ C * min (1 : ℝ) (‖z‖ ^ 2))
      (Eventually.of_forall fun u ↦
        (integrable_levyKhintchineKernel τ.isLevyMeasure u).aestronglyMeasurable)
      (Filter.mem_of_superset (Metric.ball_mem_nhds u₀ zero_lt_one) fun u hu ↦
        ae_of_all _ fun z ↦ (norm_levyKhintchineKernel_le u z).trans <| by
          have hdist : ‖u - u₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
          have huR : ‖u‖ ≤ R := by linarith [norm_sub_norm_le u u₀]
          have hsq : ‖u‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg u) huR 2
          exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
            (le_min zero_le_one (sq_nonneg _)))
      (τ.isLevyMeasure.integrable_min_one_norm_sq.const_mul C)
      (ae_of_all _ fun z ↦ Continuous.continuousAt <| by
        unfold levyKhintchineKernel
        refine ((Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
            continuous_const)).sub continuous_const).sub
          ((Complex.continuous_ofReal.comp ((continuous_const.inner continuous_id).div
            continuous_const (fun _ ↦ (by positivity : (0 : ℝ) < 1 + ‖z‖ ^ 2).ne'))).mul
            continuous_const))
  exact (h1.sub h2).add h3

/-- Continuity of the Lévy–Khintchine characteristic exponent at the origin. -/
theorem continuousAt_levyKhintchineExponent_zero (τ : LevyTriplet d) :
    ContinuousAt (levyKhintchineExponent τ) 0 :=
  (continuous_levyKhintchineExponent τ).continuousAt

end LevyKhintchineExponent

/-! ### Unconditional Lévy–Khintchine convolution semigroup and big-jump factorization -/

section LevyKhintchineSemigroup

variable {d : ℕ}

private def levyApproxMeasure (τ : LevyTriplet d) (t : ℝ≥0) (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  let νn := τ.levyMeasure.restrict {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖}
  let cn := ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂νn
  multivariateGaussian ((t : ℝ) • (τ.drift - cn)) ((t : ℝ) • τ.cov) ∗
    compoundPoissonSemigroup νn t

private lemma isProbabilityMeasure_levyApproxMeasure (τ : LevyTriplet d) (t : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (levyApproxMeasure τ t n) := by
  let νn := τ.levyMeasure.restrict {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖}
  let := τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (ε := (1 : ℝ) / ((n : ℝ) + 1))
    (by positivity)
  exact inferInstanceAs (IsProbabilityMeasure
    (multivariateGaussian ((t : ℝ) • (τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂νn))
      ((t : ℝ) • τ.cov) ∗ compoundPoissonSemigroup νn t))

private lemma charFun_levyApproxMeasure (τ : LevyTriplet d) (t : ℝ≥0) (n : ℕ)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (levyApproxMeasure τ t n) u =
      Complex.exp ((t : ℂ) * ((⟪τ.drift, u⟫ : ℂ) * Complex.I -
        (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) : ℝ) : ℂ) +
        ∫ z in {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖},
          levyKhintchineKernel u z ∂τ.levyMeasure)) := by
  set s : Set (EuclideanSpace ℝ (Fin d)) :=
    {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖}
  set νn : Measure (EuclideanSpace ℝ (Fin d)) := τ.levyMeasure.restrict s
  let := τ.isLevyMeasure.isFiniteMeasure_restrict_norm_ge (ε := (1 : ℝ) / ((n : ℝ) + 1))
    (by positivity)
  have hQ : ((t : ℝ) • τ.cov).PosSemidef := τ.cov_posSemidef.smul t.coe_nonneg
  change charFun (multivariateGaussian ((t : ℝ) • (τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂νn))
      ((t : ℝ) • τ.cov) ∗ compoundPoissonSemigroup νn t) u = _
  rw [charFun_conv, charFun_multivariateGaussian hQ, charFun_compoundPoissonSemigroup νn t u,
    ← Complex.exp_add]
  congr 1
  have hcancel := integral_levyKhintchineKernel_of_isFiniteMeasure νn u
  have hinner : ⟪u, (t : ℝ) • (τ.drift - ∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂νn)⟫ =
      (t : ℝ) * (⟪τ.drift, u⟫ - ⟪∫ z, (1 / (1 + ‖z‖ ^ 2)) • z ∂νn, u⟫) := by
    rw [real_inner_smul_right, real_inner_comm, inner_sub_left]
  have hquad : u.ofLp ⬝ᵥ ((t : ℝ) • τ.cov).mulVec u.ofLp =
      (t : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hinner, hquad, ← hcancel]
  push_cast
  ring

private lemma tendsto_charFun_levyApproxMeasure (τ : LevyTriplet d) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun n : ℕ ↦ charFun (levyApproxMeasure τ t n) u) atTop
      (𝓝 (Complex.exp ((t : ℂ) * levyKhintchineExponent τ u))) := by
  simp_rw [charFun_levyApproxMeasure]
  have hint_tendsto :
      Tendsto (fun n : ℕ ↦
        ∫ z in {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖},
          levyKhintchineKernel u z ∂τ.levyMeasure)
        atTop (𝓝 (∫ z, levyKhintchineKernel u z ∂τ.levyMeasure)) := by
    have hmeas : ∀ n : ℕ, MeasurableSet
        {z : EuclideanSpace ℝ (Fin d) | (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖} := fun n ↦
      (isClosed_le continuous_const continuous_norm).measurableSet
    simp_rw [← integral_indicator (hmeas _)]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun z ↦ ‖levyKhintchineKernel u z‖)
      (fun n ↦ (integrable_levyKhintchineKernel τ.isLevyMeasure u).aestronglyMeasurable.indicator
        (hmeas n))
      (integrable_levyKhintchineKernel τ.isLevyMeasure u).norm
      (fun n ↦ ae_of_all _ fun z ↦ norm_indicator_le_norm_self _ _) ?_
    have hae : ∀ᵐ z ∂τ.levyMeasure, z ≠ 0 := by
      rw [ae_iff]
      simpa [not_not] using τ.isLevyMeasure.measure_singleton_zero
    filter_upwards [hae] with z hz
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (norm_pos_iff.mpr hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ ‖z‖ :=
      le_trans (one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hn 1)) hN.le
    exact (Set.indicator_of_mem hle _).symm
  rw [levyKhintchineExponent_def]
  have hcont : Continuous fun w : ℂ ↦
      Complex.exp ((t : ℂ) * ((⟪τ.drift, u⟫ : ℂ) * Complex.I -
        (((1 / 2 : ℝ) * (u.ofLp ⬝ᵥ τ.cov.mulVec u.ofLp) : ℝ) : ℂ) + w)) := by fun_prop
  exact (hcont.tendsto _).comp hint_tendsto

private lemma exists_levyKhintchineProbabilityMeasure (τ : LevyTriplet d) (t : ℝ≥0) :
    ∃! μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      charFun (μ₀ : Measure (EuclideanSpace ℝ (Fin d))) =
        (fun u ↦ Complex.exp ((t : ℂ) * levyKhintchineExponent τ u)) := by
  let μseq : ℕ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) :=
    fun n ↦ ⟨levyApproxMeasure τ t n, isProbabilityMeasure_levyApproxMeasure τ t n⟩
  have hcont : ContinuousAt (fun u ↦ Complex.exp ((t : ℂ) * levyKhintchineExponent τ u)) 0 :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_levyKhintchineExponent τ))).continuousAt
  obtain ⟨μ₀, ⟨hchar, _⟩, _⟩ :=
    TauCeti.exists_probabilityMeasure_of_tendsto_charFun (μ := μseq) hcont
      (tendsto_charFun_levyApproxMeasure τ t)
  exact ⟨μ₀, hchar, fun ν hν ↦
    ProbabilityMeasure.toMeasure_injective (Measure.ext_of_charFun (hν.trans hchar.symm))⟩

/-- The canonical Lévy–Khintchine convolution semigroup $(P_t^\tau)_{t \ge 0}$ associated with a
Lévy triplet $\tau = (b, Q, \nu)$ on $\mathbb{R}^d$, constructed unconditionally via Lévy's
continuity theorem. -/
def levyKhintchineSemigroup (τ : LevyTriplet d) (t : ℝ≥0) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  ((exists_levyKhintchineProbabilityMeasure τ t).exists.choose :
    Measure (EuclideanSpace ℝ (Fin d)))

/-- Every marginal of the Lévy–Khintchine semigroup is a probability measure. -/
instance isProbabilityMeasure_levyKhintchineSemigroup (τ : LevyTriplet d) (t : ℝ≥0) :
    IsProbabilityMeasure (levyKhintchineSemigroup τ t) :=
  ((exists_levyKhintchineProbabilityMeasure τ t).exists.choose).prop

/-- **Lévy–Khintchine characteristic function formula**:
$\widehat{P_t^\tau}(u) = \exp(t\,\Psi_\tau(u))$ for all $t \in \mathbb{R}_{\ge 0}$ and
$u \in \mathbb{R}^d$. -/
theorem charFun_levyKhintchineSemigroup (τ : LevyTriplet d) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (levyKhintchineSemigroup τ t) u =
      Complex.exp ((t : ℂ) * levyKhintchineExponent τ u) :=
  congrFun (exists_levyKhintchineProbabilityMeasure τ t).exists.choose_spec u

/-- Uniqueness characterization of `levyKhintchineSemigroup τ t` via characteristic functions. -/
theorem levyKhintchineSemigroup_eq_of_charFun {τ : LevyTriplet d} {t : ℝ≥0}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure μ]
    (hchar : ∀ u, charFun μ u = Complex.exp ((t : ℂ) * levyKhintchineExponent τ u)) :
    μ = levyKhintchineSemigroup τ t :=
  Measure.ext_of_charFun (funext fun u ↦ by rw [hchar u, charFun_levyKhintchineSemigroup])

@[simp, grind =]
theorem levyKhintchineSemigroup_zero_time (τ : LevyTriplet d) :
    levyKhintchineSemigroup τ 0 = Measure.dirac 0 :=
  (levyKhintchineSemigroup_eq_of_charFun fun u ↦ by simp [charFun_dirac]).symm

/-- Chapman–Kolmogorov convolution identity $P_{s+t}^\tau = P_s^\tau \ast P_t^\tau$. -/
theorem levyKhintchineSemigroup_add_time (τ : LevyTriplet d) (s t : ℝ≥0) :
    levyKhintchineSemigroup τ (s + t) =
      levyKhintchineSemigroup τ s ∗ levyKhintchineSemigroup τ t := by
  refine (levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_conv, charFun_levyKhintchineSemigroup, charFun_levyKhintchineSemigroup,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- For every Lévy triplet $\tau$ on $\mathbb{R}^d$, `levyKhintchineSemigroup τ` is a convolution
semigroup. -/
theorem isConvSemigroup_levyKhintchineSemigroup (τ : LevyTriplet d) :
    IsConvSemigroup (levyKhintchineSemigroup τ) :=
  (isConvSemigroup_iff _).mpr ⟨levyKhintchineSemigroup_zero_time τ,
    isProbabilityMeasure_levyKhintchineSemigroup τ, levyKhintchineSemigroup_add_time τ⟩

/-- Superposition of Lévy triplets corresponds to convolution of their semigroups. -/
theorem levyKhintchineSemigroup_add (τ₁ τ₂ : LevyTriplet d) (t : ℝ≥0) :
    levyKhintchineSemigroup (τ₁.add τ₂) t =
      levyKhintchineSemigroup τ₁ t ∗ levyKhintchineSemigroup τ₂ t := by
  refine (levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_conv, charFun_levyKhintchineSemigroup, charFun_levyKhintchineSemigroup,
    ← Complex.exp_add, levyKhintchineExponent_add]
  ring_nf

/-- For a Gaussian triplet $(b, Q, 0)$, the Lévy–Khintchine semigroup is $t \mapsto
\mathcal{N}(t b, t Q)$. -/
theorem levyKhintchineSemigroup_gaussian (b : EuclideanSpace ℝ (Fin d))
    (Q : Matrix (Fin d) (Fin d) ℝ) (hQ : Q.PosSemidef) (t : ℝ≥0) :
    levyKhintchineSemigroup (LevyTriplet.gaussian b Q hQ) t =
      multivariateGaussian ((t : ℝ) • b) ((t : ℝ) • Q) := by
  refine (levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_).symm
  rw [charFun_multivariateGaussian (hQ.smul t.coe_nonneg), levyKhintchineExponent_gaussian]
  congr 1
  have hinner : ⟪u, (t : ℝ) • b⟫ = (t : ℝ) * ⟪b, u⟫ := by
    rw [real_inner_smul_right, real_inner_comm]
  have hquad : u.ofLp ⬝ᵥ ((t : ℝ) • Q).mulVec u.ofLp = (t : ℝ) * (u.ofLp ⬝ᵥ Q.mulVec u.ofLp) := by
    simp [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hinner, hquad]
  push_cast
  ring

/-- For a finite jump intensity $\nu$ with $\nu(\{0\}) = 0$, the Lévy–Khintchine semigroup of
`LevyTriplet.compoundPoisson ν h0` coincides with `compoundPoissonSemigroup ν`. -/
theorem levyKhintchineSemigroup_compoundPoisson (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure ν] (h0 : ν {0} = 0) (t : ℝ≥0) :
    levyKhintchineSemigroup (LevyTriplet.compoundPoisson ν h0) t =
      compoundPoissonSemigroup ν t :=
  (levyKhintchineSemigroup_eq_of_charFun fun u ↦ by
    rw [charFun_compoundPoissonSemigroup, levyKhintchineExponent_compoundPoisson]).symm

/-- **Big-Jump Factorization Theorem**: for any Lévy triplet $\tau$, threshold $\varepsilon > 0$,
and time $t \in \mathbb{R}_{\ge 0}$,
$P_t^\tau = P_t^{\nu_\varepsilon} \ast P_t^{\tau_\varepsilon}$. -/
theorem levyKhintchineSemigroup_eq_conv_bigJump (τ : LevyTriplet d) {ε : ℝ} (hε : 0 < ε)
    (t : ℝ≥0) :
    levyKhintchineSemigroup τ t =
      compoundPoissonSemigroup (bigJumpMeasure τ.levyMeasure ε) t ∗
        levyKhintchineSemigroup (τ.smallJump ε) t := by
  let := isFiniteMeasure_bigJumpMeasure τ.isLevyMeasure hε
  have hdecomp := LevyTriplet.compoundPoisson_bigJump_add_smallJump τ hε
  conv_lhs => rw [← hdecomp]
  rw [levyKhintchineSemigroup_add, levyKhintchineSemigroup_compoundPoisson]

end LevyKhintchineSemigroup

/-! ### Lévy semigroup laws and Lévy processes -/

section LevyProcess

variable {d : ℕ}

/-- A family of Borel measures $(P_t)_{t \ge 0}$ on $\mathbb{R}^d$ has the Lévy semigroup law of
triplet $\tau$ if $P_t = P_t^\tau$ for every $t \in \mathbb{R}_{\ge 0}$. -/
def HasLevySemigroupLaw (τ : LevyTriplet d)
    (P : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t, P t = levyKhintchineSemigroup τ t

@[simp, grind =]
theorem hasLevySemigroupLaw_iff (τ : LevyTriplet d)
    (P : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))) :
    HasLevySemigroupLaw τ P ↔ ∀ t, P t = levyKhintchineSemigroup τ t := Iff.rfl

/-- The canonical Lévy–Khintchine semigroup satisfies `HasLevySemigroupLaw`. -/
theorem hasLevySemigroupLaw_self (τ : LevyTriplet d) :
    HasLevySemigroupLaw τ (levyKhintchineSemigroup τ) := fun _ ↦ rfl

/-- Any family having the Lévy semigroup law of `τ` is a convolution semigroup. -/
theorem HasLevySemigroupLaw.isConvSemigroup {τ : LevyTriplet d}
    {P : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLevySemigroupLaw τ P) :
    IsConvSemigroup P := by
  have hEq : P = levyKhintchineSemigroup τ := funext hP
  rw [hEq]
  exact isConvSemigroup_levyKhintchineSemigroup τ

/-- Characteristic function evaluation for a family satisfying `HasLevySemigroupLaw`. -/
theorem HasLevySemigroupLaw.charFun {τ : LevyTriplet d}
    {P : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLevySemigroupLaw τ P) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (P t) u = Complex.exp ((t : ℂ) * levyKhintchineExponent τ u) := by
  rw [hP t, charFun_levyKhintchineSemigroup]

/-- Big-jump factorization transferred to any family satisfying `HasLevySemigroupLaw`. -/
theorem HasLevySemigroupLaw.eq_conv_bigJump {τ : LevyTriplet d}
    {P : ℝ≥0 → Measure (EuclideanSpace ℝ (Fin d))} (hP : HasLevySemigroupLaw τ P) {ε : ℝ}
    (hε : 0 < ε) (t : ℝ≥0) :
    P t = compoundPoissonSemigroup (bigJumpMeasure τ.levyMeasure ε) t ∗
      levyKhintchineSemigroup (τ.smallJump ε) t := by
  rw [hP t, levyKhintchineSemigroup_eq_conv_bigJump τ hε t]

/-- A stochastic process $X : \mathbb{R}_{\ge 0} \to \Omega \to \mathbb{R}^d$ on $(\Omega, \mu)$ is
a càdlàg Lévy process with triplet $\tau$ if $X_0 = 0$ $\mu$-a.e., $X$ has independent increments
(`HasIndepIncrements X μ`), every sample path $t \mapsto X_t(\omega)$ is càdlàg on
$\mathbb{R}_{\ge 0}$, every marginal $X_t$ has law $P_t^\tau$, and every increment $X_{s+t} - X_s$
has stationary law $P_t^\tau$. -/
def IsLevyTripletProcess {Ω : Type*} [MeasurableSpace Ω] (τ : LevyTriplet d)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) : Prop :=
  X 0 =ᵐ[μ] 0 ∧
    HasIndepIncrements X μ ∧
    (∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) ∧
    (∀ t : ℝ≥0, HasLaw (X t) (levyKhintchineSemigroup τ t) μ) ∧
    (∀ s t : ℝ≥0, HasLaw (fun ω ↦ X (s + t) ω - X s ω) (levyKhintchineSemigroup τ t) μ)

@[simp, grind =]
theorem isLevyTripletProcess_iff {Ω : Type*} [MeasurableSpace Ω] (τ : LevyTriplet d)
    (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (μ : Measure Ω) :
    IsLevyTripletProcess τ X μ ↔
      X 0 =ᵐ[μ] 0 ∧
        HasIndepIncrements X μ ∧
        (∀ ω, IsCadlag (fun t : ℝ≥0 ↦ X t ω)) ∧
        (∀ t : ℝ≥0, HasLaw (X t) (levyKhintchineSemigroup τ t) μ) ∧
        (∀ s t : ℝ≥0, HasLaw (fun ω ↦ X (s + t) ω - X s ω) (levyKhintchineSemigroup τ t) μ) :=
  Iff.rfl

section IsLevyTripletProcessProps

variable {Ω : Type*} [MeasurableSpace Ω] {τ : LevyTriplet d}
  {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)} {μ : Measure Ω}

/-- A Lévy process vanishes almost everywhere at time $t = 0$. -/
theorem IsLevyTripletProcess.ae_zero (hX : IsLevyTripletProcess τ X μ) : X 0 =ᵐ[μ] 0 := hX.1

/-- A Lévy process has independent increments over all finite ordered time tuples. -/
theorem IsLevyTripletProcess.hasIndepIncrements (hX : IsLevyTripletProcess τ X μ) :
    HasIndepIncrements X μ := hX.2.1

/-- Every sample path of a Lévy process is càdlàg on $\mathbb{R}_{\ge 0}$. -/
theorem IsLevyTripletProcess.isCadlag (hX : IsLevyTripletProcess τ X μ) (ω : Ω) :
    IsCadlag (fun t : ℝ≥0 ↦ X t ω) := hX.2.2.1 ω

/-- Future increments $X_{s+t} - X_s$ of a Lévy process are independent of $X_s$. -/
theorem IsLevyTripletProcess.indepFun_increment (hX : IsLevyTripletProcess τ X μ) (s t : ℝ≥0) :
    IndepFun (X s) (fun ω ↦ X (s + t) ω - X s ω) μ :=
  hX.hasIndepIncrements.indepFun_eval_sub bot_le le_self_add hX.ae_zero

/-- The time-$t$ marginal of a Lévy process has law `levyKhintchineSemigroup τ t`. -/
theorem IsLevyTripletProcess.hasLaw (hX : IsLevyTripletProcess τ X μ) (t : ℝ≥0) :
    HasLaw (X t) (levyKhintchineSemigroup τ t) μ := hX.2.2.2.1 t

/-- The increment $X_{s+t} - X_s$ of a Lévy process has stationary law
`levyKhintchineSemigroup τ t`. -/
theorem IsLevyTripletProcess.hasLaw_increment (hX : IsLevyTripletProcess τ X μ) (s t : ℝ≥0) :
    HasLaw (fun ω ↦ X (s + t) ω - X s ω) (levyKhintchineSemigroup τ t) μ := hX.2.2.2.2 s t

/-- The underlying measure of any Lévy process is automatically a probability measure. -/
theorem IsLevyTripletProcess.isProbabilityMeasure (hX : IsLevyTripletProcess τ X μ) :
    IsProbabilityMeasure μ := (hX.hasLaw 0).isProbabilityMeasure

/-- The marginal pushforward family of a Lévy process satisfies `HasLevySemigroupLaw`. -/
theorem IsLevyTripletProcess.hasLevySemigroupLaw_map (hX : IsLevyTripletProcess τ X μ) :
    HasLevySemigroupLaw τ (fun t ↦ μ.map (X t)) := fun t ↦ (hX.hasLaw t).map_eq

/-- Characteristic function of the time-$t$ marginal of a Lévy process. -/
theorem IsLevyTripletProcess.charFun_map (hX : IsLevyTripletProcess τ X μ) (t : ℝ≥0)
    (u : EuclideanSpace ℝ (Fin d)) :
    charFun (μ.map (X t)) u = Complex.exp ((t : ℂ) * levyKhintchineExponent τ u) := by
  rw [(hX.hasLaw t).map_eq, charFun_levyKhintchineSemigroup]

/-- Starting a Lévy process from a deterministic state $x \in \mathbb{R}^d$ yields the shifted
transition law $\delta_x \ast P_t^\tau$ at every time $t \ge 0$. -/
theorem IsLevyTripletProcess.hasLaw_const_add (hX : IsLevyTripletProcess τ X μ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    HasLaw (fun ω ↦ x + X t ω) (Measure.dirac x ∗ levyKhintchineSemigroup τ t) μ where
  aemeasurable := (measurable_const_add x).comp_aemeasurable (hX.hasLaw t).aemeasurable
  map_eq := by
    rw [← Function.comp_def (fun y ↦ x + y),
      ← AEMeasurable.map_map_of_aemeasurable (measurable_const_add x).aemeasurable
        (hX.hasLaw t).aemeasurable,
      (hX.hasLaw t).map_eq, Measure.dirac_conv]

/-- Equivalent right-translated form of `IsLevyTripletProcess.hasLaw_const_add`. -/
theorem IsLevyTripletProcess.hasLaw_add_const (hX : IsLevyTripletProcess τ X μ)
    (x : EuclideanSpace ℝ (Fin d)) (t : ℝ≥0) :
    HasLaw (fun ω ↦ X t ω + x) (Measure.dirac x ∗ levyKhintchineSemigroup τ t) μ :=
  (hX.hasLaw_const_add x t).congr (ae_of_all _ fun _ ↦ add_comm _ _)

end IsLevyTripletProcessProps

end LevyProcess

/-! ### Non-vacuity and concrete witnesses -/

section Witnesses

/-- Positive witness for `IsLevyMeasure`: the Dirac mass at $1 \in \mathbb{R}$ is a Lévy measure. -/
theorem isLevyMeasure_dirac_one_real : IsLevyMeasure (Measure.dirac (1 : ℝ)) :=
  isLevyMeasure_dirac one_ne_zero

/-- Negative witness for `IsLevyMeasure`: the Dirac mass at $0 \in \mathbb{R}$ fails
$\nu(\{0\}) = 0$. -/
theorem not_isLevyMeasure_dirac_zero_real : ¬ IsLevyMeasure (Measure.dirac (0 : ℝ)) := by
  intro h
  have h0 := h.measure_singleton_zero
  simp at h0

/-- Negative witness for `IsLevyMeasure`: Lebesgue measure on $\mathbb{R}$ has no atom at $0$, yet
has infinite mass on $\{|x| \ge 1\}$. -/
theorem not_isLevyMeasure_volume_real : ¬ IsLevyMeasure (volume : Measure ℝ) := by
  intro h
  have hfin := h.isFiniteMeasure_restrict_norm_ge (ε := 1) zero_lt_one
  have hsub : Set.Ici (1 : ℝ) ⊆ {x : ℝ | (1 : ℝ) ≤ ‖x‖} := fun x (hx : 1 ≤ x) ↦ by
    simpa only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hx)] using hx
  have htop : (volume : Measure ℝ) {x : ℝ | (1 : ℝ) ≤ ‖x‖} = ⊤ :=
    top_unique (by simpa only [Real.volume_Ici] using measure_mono (μ := (volume : Measure ℝ)) hsub)
  have hlt : (volume : Measure ℝ) {x : ℝ | (1 : ℝ) ≤ ‖x‖} < ⊤ := by
    simpa only [Measure.restrict_apply_univ] using hfin.measure_univ_lt_top
  rw [htop] at hlt
  exact lt_irrefl ⊤ hlt

/-- Standard Gaussian witness: for $(0, I_d, 0)$, the time-$1$ marginal of the Lévy–Khintchine
semigroup is `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem levyKhintchineSemigroup_stdGaussian (d : ℕ) :
    levyKhintchineSemigroup
      (LevyTriplet.gaussian (0 : EuclideanSpace ℝ (Fin d)) 1 Matrix.PosSemidef.one) 1 =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [levyKhintchineSemigroup_gaussian]
  simp

private lemma hasIndepIncrements_poissonCountingProcess (r : ℝ≥0) :
    HasIndepIncrements (poissonCountingProcess r) unitExpSeqLaw := by
  let ℱ : Filtration ℝ≥0 inferInstance :=
    { seq := fun s ↦ TauCeti.Probability.blockSigma (poissonCountingProcess r) (Set.Iic s)
      mono' := fun _ _ hst ↦ TauCeti.Probability.blockSigma_mono (Set.Iic_subset_Iic.mpr hst)
      le' := fun s ↦ TauCeti.Probability.blockSigma_le _ fun u _ ↦
        measurable_poissonCountingProcess r u }
  refine MeasureTheory.Adapted.hasIndepIncrements (ℱ := ℱ)
    (fun s ↦ TauCeti.Probability.measurable_blockSigma_of_mem
      (Z := poissonCountingProcess r) (S := Set.Iic s) (Set.mem_Iic.mpr le_rfl))
    fun s t hst ↦ ?_
  dsimp only [ℱ]
  rw [TauCeti.Probability.blockSigma_eq_comap_restrict]
  exact indepFun_poissonCountingProcess_sub_history r hst

private lemma hasLaw_smul_single_of_poissonMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : Ω → ℕ} {t : ℝ≥0} (hN : HasLaw N (poissonMeasure t) μ)
    (v : EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0) :
    HasLaw (fun ω ↦ (N ω : ℝ) • v)
      (levyKhintchineSemigroup
        (LevyTriplet.compoundPoisson (Measure.dirac v)
          (isLevyMeasure_dirac hv).measure_singleton_zero) t) μ := by
  have hφ : Measurable fun k : ℕ ↦ (k : ℝ) • v := measurable_from_top
  refine ⟨hφ.comp_aemeasurable hN.aemeasurable, ?_⟩
  rw [← Function.comp_def (fun k : ℕ ↦ (k : ℝ) • v),
    ← AEMeasurable.map_map_of_aemeasurable hφ.aemeasurable hN.aemeasurable, hN.map_eq]
  let : IsProbabilityMeasure ((poissonMeasure t).map fun k : ℕ ↦ (k : ℝ) • v) :=
    (Measure.isProbabilityMeasure_map_iff hφ.aemeasurable).mpr inferInstance
  refine levyKhintchineSemigroup_eq_of_charFun fun u ↦ ?_
  rw [levyKhintchineExponent_compoundPoisson,
    integral_dirac' _ v (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 1) ↦
      Complex.exp ((⟪z, u⟫ : ℂ) * Complex.I) - 1).stronglyMeasurable]
  have hchar : charFun ((poissonMeasure t).map fun k : ℕ ↦ (k : ℝ) • v) u =
      charFun ((poissonMeasure t).map (Nat.cast : ℕ → ℝ)) ⟪v, u⟫ := by
    rw [charFun_apply, charFun_apply_real, integral_map hφ.aemeasurable (by fun_prop),
      integral_map (measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).aemeasurable
        (by fun_prop)]
    refine integral_congr_ae (ae_of_all _ fun k ↦ ?_)
    dsimp only
    rw [real_inner_smul_left, mul_comm (k : ℝ) ⟪v, u⟫]
    push_cast
    rfl
  rw [hchar, charFun_map_cast_poissonMeasure]

/-- Concrete nontrivial positive witness for `IsLevyTripletProcess`: embedding the canonical
unit-rate Poisson counting process along $e_0 \in \mathbb{R}^1$ yields a compound Poisson Lévy
process. -/
theorem exists_isLevyTripletProcess_compoundPoisson_unit :
    let v : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let hv : v ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
      simp [v] at h0
    let τ : LevyTriplet 1 :=
      LevyTriplet.compoundPoisson (Measure.dirac v) (isLevyMeasure_dirac hv).measure_singleton_zero
    ∃ X : ℝ≥0 → (ℕ → ℝ≥0) → EuclideanSpace ℝ (Fin 1),
      IsLevyTripletProcess τ X unitExpSeqLaw ∧
        unitExpSeqLaw {ω | X 1 ω = v} = ENNReal.ofReal (Real.exp (-1)) := by
  intro v hv τ
  let X : ℝ≥0 → (ℕ → ℝ≥0) → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ (poissonCountingProcess 1 t ω : ℝ) • v
  have hφ : Measurable fun k : ℕ ↦ (k : ℝ) • v := measurable_from_top
  refine ⟨X, ⟨ae_of_all _ fun ω ↦ by simp [X], ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro n t ht
    have hindN := hasIndepIncrements_poissonCountingProcess 1 n t ht
    refine (hindN.comp (fun _ k ↦ (k : ℝ) • v) (fun _ ↦ hφ)).congr fun i ↦
      ae_of_all _ fun ω ↦ ?_
    have hmono := monotone_poissonCountingProcess 1 ω (ht (Fin.castSucc_le_succ i))
    simp only [Function.comp_apply, X, Nat.cast_sub hmono, sub_smul]
  · intro ω
    change IsCadlag ((fun k : ℕ ↦ (k : ℝ) • v) ∘ fun t : ℝ≥0 ↦ poissonCountingProcess 1 t ω)
    exact (isCadlag_poissonCountingProcess 1 ω).continuous_comp continuous_of_discreteTopology
  · intro t
    exact hasLaw_smul_single_of_poissonMeasure
      (by simpa only [one_mul] using hasLaw_poissonCountingProcess 1 t) v hv
  · intro s t
    have hst : s ≤ s + t := le_self_add
    have hlaw : HasLaw (fun ω ↦ poissonCountingProcess 1 (s + t) ω - poissonCountingProcess 1 s ω)
        (poissonMeasure t) unitExpSeqLaw := by
      simpa only [one_mul, add_tsub_cancel_left] using hasLaw_poissonCountingProcess_sub 1 hst
    refine (hasLaw_smul_single_of_poissonMeasure hlaw v hv).congr (ae_of_all _ fun ω ↦ ?_)
    have hmono := monotone_poissonCountingProcess 1 ω hst
    simp only [X, Nat.cast_sub hmono, sub_smul]
  · have heq : {ω | X 1 ω = v} = {ω | poissonCountingProcess 1 1 ω = 1} := by
      ext ω
      simp only [Set.mem_ofPred_eq, X]
      constructor
      · intro h
        have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) h
        have hv0 : v 0 = 1 := by simp [v]
        simp only [PiLp.smul_apply, smul_eq_mul, hv0, mul_one] at h0
        exact_mod_cast h0
      · intro h; simp [h]
    rw [heq, unitExpSeqLaw_poissonCountingProcess_one_eq_one]

/-- Negative witness for `HasLevySemigroupLaw`: the constant Dirac family $t \mapsto \delta_0$
does not match the 1D standard Gaussian Lévy semigroup. -/
theorem not_hasLevySemigroupLaw_dirac_zero_stdGaussian :
    ¬ HasLevySemigroupLaw
      (LevyTriplet.gaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 Matrix.PosSemidef.one)
      (fun _ ↦ Measure.dirac 0) := by
  intro h
  let u : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hchar := h.charFun 1 u
  rw [charFun_dirac, levyKhintchineExponent_gaussian] at hchar
  have hnorm : u.ofLp ⬝ᵥ (1 : Matrix (Fin 1) (Fin 1) ℝ).mulVec u.ofLp = 1 := by
    simp [u, dotProduct]
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, hnorm, mul_one, zero_sub,
    NNReal.coe_one, Complex.ofReal_one, one_mul] at hchar
  have hre := congrArg Complex.re hchar
  have h1 : Complex.re (Complex.exp (0 : ℂ)) = 1 := by simp
  have h2 : Complex.re (Complex.exp (-(((1 / 2 : ℝ) : ℂ)))) = Real.exp (-(1 / 2 : ℝ)) := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_re]
  rw [h1, h2] at hre
  have hlt : Real.exp (-(1 / 2 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- Negative witness for `IsLevyTripletProcess`: the identically zero process on `unitExpSeqLaw`
is not a 1D standard Gaussian Lévy process. -/
theorem not_isLevyTripletProcess_zero_stdGaussian :
    ¬ IsLevyTripletProcess
      (LevyTriplet.gaussian (0 : EuclideanSpace ℝ (Fin 1)) 1 Matrix.PosSemidef.one)
      (fun _ (_ : ℕ → ℝ≥0) ↦ (0 : EuclideanSpace ℝ (Fin 1))) unitExpSeqLaw := by
  intro h
  refine not_hasLevySemigroupLaw_dirac_zero_stdGaussian fun t ↦ ?_
  have hm := (h.hasLaw t).map_eq
  simpa using hm

end Witnesses

end ProbabilityTheory
