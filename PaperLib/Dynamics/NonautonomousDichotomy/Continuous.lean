module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Continuous-Time Growth Rates, Evolution Families, and Nonautonomous $\mu$-Dichotomies

This module develops continuous-time growth rates on $[0, \infty)$ and $\mathbb{R}$, their
inverses and $C^1$ logarithmic/exponential time-change calculus (including Bochner interval-integral
substitution and Lebesgue null-set / quasi-measure-preserving properties), nonautonomous linear
evolution families and backward kernel-restriction inverses, nonuniform and uniform
$\mu$-dichotomies, generalized time-rescaling equivalences, shifted evolution families, and
nonuniform and uniform Sacker–Sell dichotomy spectra.

## Main declarations

- `Dynamics.IsHalfLineGrowthRate`, `Dynamics.IsWholeLineGrowthRate`,
  `Dynamics.halfLineGrowthInv`, `Dynamics.wholeLineGrowthInv`,
  `Dynamics.halfLineTimeChangeFromExp`, `Dynamics.wholeLineTimeChangeFromExp`:
  continuous-time growth rates, inverse growth rates, and exponential time-change maps, together
  with $C^1$ inverse-derivative, Bochner interval-integral substitution, and Lebesgue
  quasi-measure-preserving lemmas, plus concrete exponential and affine growth-rate instances.
- `Dynamics.IsEvolutionFamilyOn`, `Dynamics.IsHalfLineEvolutionFamily`,
  `Dynamics.IsWholeLineEvolutionFamily`, `Dynamics.rescaledHalfLineEvol`,
  `Dynamics.rescaledWholeLineEvol`: evolution families and time-rescaled evolution families.
- `Dynamics.RestrictsToKerEquiv`, `Dynamics.contEvolBack`: kernel-restriction continuous linear
  isomorphisms and the backward evolution operator on $\ker P(s)$.
- `Dynamics.HasContMuDichotomyOnWith`, `Dynamics.HasContMuDichotomyOn`,
  `Dynamics.HasUniformContMuDichotomyOn`, `Dynamics.hasContMuDichotomyOn_Ici_iff_rescaled`,
  `Dynamics.hasContMuDichotomyOn_univ_iff_rescaled`: continuous-time nonuniform and uniform
  $\mu$-dichotomies and generalized time-rescaling equivalences on $[0, \infty)$ and $\mathbb{R}$.
- `Dynamics.shiftedEvol`, `Dynamics.nonuniformDichotomySpectrum`,
  `Dynamics.uniformDichotomySpectrum`, `Dynamics.nonuniformDichotomySpectrum_Ici_eq_rescaled`,
  `Dynamics.uniformDichotomySpectrum_univ_eq_rescaled`: shifted evolution families and invariance
  of Sacker–Sell dichotomy spectra under time rescaling.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace Dynamics

/-! ### 1. Continuous-time growth rates and their inverses -/

section GrowthRates

/-- A continuous-time growth rate on the half-line $[0, \infty)$ is a continuous bijection
$\mu : [0, \infty) \to [1, \infty)$ satisfying $\mu(0) = 1$. -/
def IsHalfLineGrowthRate (μ : ℝ → ℝ) : Prop :=
  μ 0 = 1 ∧ ContinuousOn μ (Ici 0) ∧ BijOn μ (Ici 0) (Ici 1)

lemma isHalfLineGrowthRate_def (μ : ℝ → ℝ) :
    IsHalfLineGrowthRate μ = (μ 0 = 1 ∧ ContinuousOn μ (Ici 0) ∧ BijOn μ (Ici 0) (Ici 1)) := rfl

@[simp, grind =]
lemma isHalfLineGrowthRate_iff {μ : ℝ → ℝ} :
    IsHalfLineGrowthRate μ ↔ μ 0 = 1 ∧ ContinuousOn μ (Ici 0) ∧ BijOn μ (Ici 0) (Ici 1) := Iff.rfl

lemma IsHalfLineGrowthRate.apply_zero {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) : μ 0 = 1 := hμ.1

lemma IsHalfLineGrowthRate.continuousOn {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    ContinuousOn μ (Ici 0) := hμ.2.1

lemma IsHalfLineGrowthRate.bijOn {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    BijOn μ (Ici 0) (Ici 1) := hμ.2.2

lemma IsHalfLineGrowthRate.mapsTo {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    MapsTo μ (Ici 0) (Ici 1) := hμ.bijOn.mapsTo

lemma IsHalfLineGrowthRate.injOn {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    InjOn μ (Ici 0) := hμ.bijOn.injOn

lemma IsHalfLineGrowthRate.surjOn {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    SurjOn μ (Ici 0) (Ici 1) := hμ.bijOn.surjOn

/-- Every half-line growth rate satisfies $1 \le \mu(t)$ for all $t \ge 0$. -/
lemma IsHalfLineGrowthRate.one_le {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {t : ℝ} (ht : 0 ≤ t) :
    1 ≤ μ t := hμ.mapsTo ht

/-- Every half-line growth rate satisfies $0 < \mu(t)$ for all $t \ge 0$. -/
lemma IsHalfLineGrowthRate.pos {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {t : ℝ} (ht : 0 ≤ t) :
    0 < μ t := zero_lt_one.trans_le (hμ.one_le ht)

/-- Every continuous bijection $\mu : [0, \infty) \to [1, \infty)$ with $\mu(0) = 1$ is strictly
increasing on $[0, \infty)$. -/
theorem IsHalfLineGrowthRate.strictMonoOn {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    StrictMonoOn μ (Ici 0) := by
  intro a ha b hb hab
  have hsub : Icc 0 b ⊆ Ici 0 := Icc_subset_Ici_self
  have h0b : 0 ≤ b := le_trans ha hab.le
  have hfb : μ 0 ≤ μ b := by rw [hμ.apply_zero]; exact hμ.one_le h0b
  exact (ContinuousOn.strictMonoOn_of_injOn_Icc h0b hfb (hμ.continuousOn.mono hsub)
    (hμ.injOn.mono hsub)) ⟨ha, hab.le⟩ ⟨h0b, le_rfl⟩ hab

/-- Every half-line growth rate diverges to $+\infty$ as $t \to +\infty$. -/
theorem IsHalfLineGrowthRate.tendsto_atTop {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    Tendsto μ atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨t₀, ht₀, hbt₀⟩ := hμ.surjOn (le_max_left 1 b)
  refine ⟨t₀, fun t ht ↦ (le_max_right 1 b).trans ?_⟩
  rw [← hbt₀]
  exact hμ.strictMonoOn.monotoneOn ht₀ (ht₀.trans ht) ht

/-- A continuous-time growth rate on the whole line $\mathbb{R}$ is a continuous, strictly
increasing function $\mu : \mathbb{R} \to (0, \infty)$ satisfying $\mu(0) = 1$,
$\lim_{t \to +\infty} \mu(t) = +\infty$, and $\lim_{t \to -\infty} \mu(t) = 0$. -/
def IsWholeLineGrowthRate (μ : ℝ → ℝ) : Prop :=
  μ 0 = 1 ∧ Continuous μ ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)

lemma isWholeLineGrowthRate_def (μ : ℝ → ℝ) :
    IsWholeLineGrowthRate μ =
      (μ 0 = 1 ∧ Continuous μ ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0)) :=
  rfl

@[simp, grind =]
lemma isWholeLineGrowthRate_iff {μ : ℝ → ℝ} :
    IsWholeLineGrowthRate μ ↔
      μ 0 = 1 ∧ Continuous μ ∧ StrictMono μ ∧ Tendsto μ atTop atTop ∧ Tendsto μ atBot (𝓝 0) :=
  Iff.rfl

lemma IsWholeLineGrowthRate.apply_zero {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) : μ 0 = 1 := hμ.1

lemma IsWholeLineGrowthRate.continuous {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Continuous μ := hμ.2.1

lemma IsWholeLineGrowthRate.strictMono {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    StrictMono μ := hμ.2.2.1

lemma IsWholeLineGrowthRate.tendsto_atTop {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Tendsto μ atTop atTop := hμ.2.2.2.1

lemma IsWholeLineGrowthRate.tendsto_atBot {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Tendsto μ atBot (𝓝 0) := hμ.2.2.2.2

/-- Every whole-line growth rate takes strictly positive values everywhere on $\mathbb{R}$. -/
theorem IsWholeLineGrowthRate.pos {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (t : ℝ) :
    0 < μ t := by
  by_contra hle
  push Not at hle
  have hzero : μ t = 0 := le_antisymm hle <|
    le_of_tendsto hμ.tendsto_atBot ((eventually_lt_atBot t).mono fun _ hs ↦ (hμ.strictMono hs).le)
  have hms : μ (t - 1) < 0 := by simpa [hzero] using hμ.strictMono (sub_one_lt t)
  have hlim_s : 0 ≤ μ (t - 1) := le_of_tendsto hμ.tendsto_atBot
    ((eventually_le_atBot (t - 1)).mono fun _ hu ↦ hμ.strictMono.monotone hu)
  linarith

/-- Every whole-line growth rate maps $\mathbb{R}$ bijectively onto $(0, \infty)$. -/
theorem IsWholeLineGrowthRate.bijOn {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    BijOn μ univ (Ioi 0) := by
  refine ⟨fun t _ ↦ hμ.pos t, hμ.strictMono.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨a, ha⟩ := (hμ.tendsto_atBot.eventually (gt_mem_nhds hy)).exists
  obtain ⟨b, hb⟩ :=
    ((hμ.tendsto_atTop.eventually (eventually_gt_atTop y)).and (eventually_ge_atTop a)).exists
  obtain ⟨t, -, hyt⟩ :=
    intermediate_value_Icc hb.2 hμ.continuous.continuousOn ⟨ha.le, hb.1.le⟩
  exact ⟨t, mem_univ t, hyt⟩

/-- Restriction of a whole-line growth rate to $[0, \infty)$ is a half-line growth rate. -/
theorem IsWholeLineGrowthRate.isHalfLineGrowthRate {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    IsHalfLineGrowthRate μ := by
  refine ⟨hμ.apply_zero, hμ.continuous.continuousOn,
    fun t ht ↦ by rw [← hμ.apply_zero]; exact hμ.strictMono.monotone ht,
    hμ.strictMono.injective.injOn, fun y hy ↦ ?_⟩
  obtain ⟨t, -, rfl⟩ := hμ.bijOn.surjOn (zero_lt_one.trans_le hy)
  exact ⟨t, hμ.strictMono.le_iff_le.mp (hμ.apply_zero.symm ▸ hy), rfl⟩

/-- The inverse $\mu^{-1} : [1, \infty) \to [0, \infty)$ of a half-line growth rate $\mu$, defined
via `Function.invFunOn μ (Set.Ici 0)`. -/
noncomputable def halfLineGrowthInv (μ : ℝ → ℝ) : ℝ → ℝ := invFunOn μ (Ici 0)

lemma halfLineGrowthInv_def (μ : ℝ → ℝ) : halfLineGrowthInv μ = invFunOn μ (Ici 0) := rfl

/-- Right-inverse identity $\mu(\mu^{-1}(y)) = y$ for $y \ge 1$. -/
theorem halfLineGrowthInv_apply_inv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {y : ℝ}
    (hy : 1 ≤ y) : μ (halfLineGrowthInv μ y) = y := invFunOn_eq (hμ.surjOn hy)

/-- Left-inverse identity $\mu^{-1}(\mu(t)) = t$ for $t \ge 0$. -/
theorem halfLineGrowthInv_inv_apply {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {t : ℝ}
    (ht : 0 ≤ t) : halfLineGrowthInv μ (μ t) = t := hμ.injOn.leftInvOn_invFunOn ht

/-- Every half-line growth rate inverse maps $1$ to $0$. -/
lemma halfLineGrowthInv_one {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    halfLineGrowthInv μ 1 = 0 := by
  simpa [hμ.apply_zero] using halfLineGrowthInv_inv_apply hμ le_rfl

/-- The half-line inverse maps $[1, \infty)$ bijectively onto $[0, \infty)$. -/
theorem bijOn_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    BijOn (halfLineGrowthInv μ) (Ici 1) (Ici 0) :=
  hμ.bijOn.symm hμ.bijOn.invOn_invFunOn.symm

/-- The half-line inverse maps $[1, \infty)$ into $[0, \infty)$. -/
lemma mapsTo_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    MapsTo (halfLineGrowthInv μ) (Ici 1) (Ici 0) := (bijOn_halfLineGrowthInv hμ).mapsTo

lemma nonneg_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {y : ℝ} (hy : 1 ≤ y) :
    0 ≤ halfLineGrowthInv μ y := mapsTo_halfLineGrowthInv hμ hy

/-- The half-line inverse is strictly increasing on $[1, \infty)$. -/
theorem strictMonoOn_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    StrictMonoOn (halfLineGrowthInv μ) (Ici 1) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hnot
  have hm := hμ.strictMonoOn.monotoneOn (nonneg_halfLineGrowthInv hμ hy₂)
    (nonneg_halfLineGrowthInv hμ hy₁) (not_lt.mp hnot)
  rw [halfLineGrowthInv_apply_inv hμ hy₁, halfLineGrowthInv_apply_inv hμ hy₂] at hm
  exact not_lt_of_ge hm hy

private noncomputable def halfLineGrowthOrderIso {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    Ici (0 : ℝ) ≃o Ici (1 : ℝ) where
  toFun t := ⟨μ t.1, hμ.one_le t.2⟩
  invFun y := ⟨halfLineGrowthInv μ y.1, nonneg_halfLineGrowthInv hμ y.2⟩
  left_inv t := Subtype.ext (halfLineGrowthInv_inv_apply hμ t.2)
  right_inv y := Subtype.ext (halfLineGrowthInv_apply_inv hμ y.2)
  map_rel_iff' {t₁ t₂} := hμ.strictMonoOn.le_iff_le t₁.2 t₂.2

/-- The half-line inverse is continuous on $[1, \infty)$. -/
theorem continuousOn_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    ContinuousOn (halfLineGrowthInv μ) (Ici 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtype_val.comp (halfLineGrowthOrderIso hμ).symm.continuous

/-- The half-line inverse diverges to $+\infty$ as $y \to +\infty$. -/
theorem tendsto_halfLineGrowthInv_atTop {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    Tendsto (halfLineGrowthInv μ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨μ (max 0 b), fun y hy ↦ (le_max_right 0 b).trans ?_⟩
  have h1 : 1 ≤ μ (max 0 b) := hμ.one_le (le_max_left 0 b)
  rw [← halfLineGrowthInv_inv_apply hμ (le_max_left 0 b)]
  exact (strictMonoOn_halfLineGrowthInv hμ).monotoneOn h1 (h1.trans hy) hy

/-- The inverse $\mu^{-1} : (0, \infty) \to \mathbb{R}$ of a whole-line growth rate $\mu$, defined
via `Function.invFunOn μ Set.univ`. -/
noncomputable def wholeLineGrowthInv (μ : ℝ → ℝ) : ℝ → ℝ := invFunOn μ univ

lemma wholeLineGrowthInv_def (μ : ℝ → ℝ) : wholeLineGrowthInv μ = invFunOn μ univ := rfl

/-- Right-inverse identity $\mu(\mu^{-1}(y)) = y$ for $y > 0$. -/
theorem wholeLineGrowthInv_apply_inv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) {y : ℝ}
    (hy : 0 < y) : μ (wholeLineGrowthInv μ y) = y := invFunOn_eq (hμ.bijOn.surjOn hy)

/-- Left-inverse identity $\mu^{-1}(\mu(t)) = t$ for all $t \in \mathbb{R}$. -/
theorem wholeLineGrowthInv_inv_apply {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (t : ℝ) :
    wholeLineGrowthInv μ (μ t) = t := hμ.bijOn.injOn.leftInvOn_invFunOn (mem_univ t)

/-- Every whole-line growth rate inverse maps $1$ to $0$. -/
lemma wholeLineGrowthInv_one {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    wholeLineGrowthInv μ 1 = 0 := by
  simpa [hμ.apply_zero] using wholeLineGrowthInv_inv_apply hμ 0

/-- The whole-line inverse maps $(0, \infty)$ into $\mathbb{R}$. -/
lemma mapsTo_wholeLineGrowthInv (μ : ℝ → ℝ) : MapsTo (wholeLineGrowthInv μ) (Ioi 0) univ :=
  mapsTo_univ _ _

/-- The whole-line inverse maps $(0, \infty)$ bijectively onto $\mathbb{R}$. -/
theorem bijOn_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    BijOn (wholeLineGrowthInv μ) (Ioi 0) univ := hμ.bijOn.symm hμ.bijOn.invOn_invFunOn.symm

/-- The whole-line inverse is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    StrictMonoOn (wholeLineGrowthInv μ) (Ioi 0) := by
  intro y₁ hy₁ y₂ hy₂ hy
  by_contra hnot
  have hm := hμ.strictMono.monotone (not_lt.mp hnot)
  rw [wholeLineGrowthInv_apply_inv hμ hy₁, wholeLineGrowthInv_apply_inv hμ hy₂] at hm
  exact not_lt_of_ge hm hy

private noncomputable def wholeLineGrowthOrderIso {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    ℝ ≃o Ioi (0 : ℝ) where
  toFun t := ⟨μ t, hμ.pos t⟩
  invFun y := wholeLineGrowthInv μ y.1
  left_inv t := wholeLineGrowthInv_inv_apply hμ t
  right_inv y := Subtype.ext (wholeLineGrowthInv_apply_inv hμ y.2)
  map_rel_iff' := hμ.strictMono.le_iff_le

/-- Continuity of `wholeLineGrowthInv μ` at every $y > 0$. -/
theorem continuousAt_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) {y : ℝ}
    (hy : 0 < y) : ContinuousAt (wholeLineGrowthInv μ) y := by
  have hc : ContinuousOn (wholeLineGrowthInv μ) (Ioi 0) :=
    continuousOn_iff_continuous_domRestrict.mpr (wholeLineGrowthOrderIso hμ).symm.continuous
  exact hc.continuousAt (isOpen_Ioi.mem_nhds hy)

/-- The whole-line inverse is continuous on $(0, \infty)$. -/
theorem continuousOn_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    ContinuousOn (wholeLineGrowthInv μ) (Ioi 0) :=
  fun _ hy ↦ (continuousAt_wholeLineGrowthInv hμ hy).continuousWithinAt

/-- The whole-line inverse diverges to $+\infty$ as $y \to +\infty$. -/
theorem tendsto_wholeLineGrowthInv_atTop {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Tendsto (wholeLineGrowthInv μ) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨μ b, fun y hy ↦ ?_⟩
  rw [← wholeLineGrowthInv_inv_apply hμ b]
  exact (strictMonoOn_wholeLineGrowthInv hμ).monotoneOn (hμ.pos b) ((hμ.pos b).trans_le hy) hy

/-- As $y \to 0^+$, the whole-line inverse $\mu^{-1}(y)$ diverges to $-\infty$. -/
theorem tendsto_wholeLineGrowthInv_nhdsGT_zero {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Tendsto (wholeLineGrowthInv μ) (𝓝[>] 0) atBot := by
  rw [tendsto_atBot]
  intro b
  filter_upwards [Ioo_mem_nhdsGT (hμ.pos b)] with y hy
  rw [← wholeLineGrowthInv_inv_apply hμ b]
  exact (strictMonoOn_wholeLineGrowthInv hμ hy.1 (hμ.pos b) hy.2).le

/-- On $[1, \infty)$, the whole-line and half-line inverses of a whole-line growth rate agree. -/
lemma halfLineGrowthInv_eq_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) {y : ℝ}
    (hy : 1 ≤ y) : halfLineGrowthInv μ y = wholeLineGrowthInv μ y := by
  apply hμ.strictMono.injective
  rw [halfLineGrowthInv_apply_inv hμ.isHalfLineGrowthRate hy,
    wholeLineGrowthInv_apply_inv hμ (zero_lt_one.trans_le hy)]

end GrowthRates

/-! ### 1b. $C^1$ growth-rate calculus, Bochner substitution, and concrete growth rates -/

section C1GrowthRateCalculus

/-- Exponential time-change map $\varphi(z) = \mu^{-1}(e^z)$ on $[0, \infty)$ associated to a
half-line growth rate $\mu$. -/
noncomputable def halfLineTimeChangeFromExp (μ : ℝ → ℝ) (z : ℝ) : ℝ :=
  halfLineGrowthInv μ (Real.exp z)

lemma halfLineTimeChangeFromExp_def (μ : ℝ → ℝ) (z : ℝ) :
    halfLineTimeChangeFromExp μ z = halfLineGrowthInv μ (Real.exp z) := rfl

@[simp, grind =]
lemma halfLineTimeChangeFromExp_apply (μ : ℝ → ℝ) (z : ℝ) :
    halfLineTimeChangeFromExp μ z = halfLineGrowthInv μ (Real.exp z) := rfl

lemma halfLineTimeChangeFromExp_zero {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    halfLineTimeChangeFromExp μ 0 = 0 := by
  rw [halfLineTimeChangeFromExp_def, Real.exp_zero, halfLineGrowthInv_one hμ]

lemma nonneg_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {z : ℝ}
    (hz : 0 ≤ z) : 0 ≤ halfLineTimeChangeFromExp μ z :=
  nonneg_halfLineGrowthInv hμ (Real.one_le_exp hz)

lemma apply_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {z : ℝ}
    (hz : 0 ≤ z) : μ (halfLineTimeChangeFromExp μ z) = Real.exp z :=
  halfLineGrowthInv_apply_inv hμ (Real.one_le_exp hz)

lemma halfLineTimeChangeFromExp_log_apply {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) {t : ℝ}
    (ht : 0 ≤ t) : halfLineTimeChangeFromExp μ (Real.log (μ t)) = t := by
  rw [halfLineTimeChangeFromExp_def, Real.exp_log (hμ.pos ht), halfLineGrowthInv_inv_apply hμ ht]

theorem strictMonoOn_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    StrictMonoOn (halfLineTimeChangeFromExp μ) (Ici 0) := fun _ hz₁ _ hz₂ hz ↦
  strictMonoOn_halfLineGrowthInv hμ (Real.one_le_exp hz₁) (Real.one_le_exp hz₂)
    (Real.exp_lt_exp.mpr hz)

theorem continuousOn_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) :
    ContinuousOn (halfLineTimeChangeFromExp μ) (Ici 0) :=
  (continuousOn_halfLineGrowthInv hμ).comp Real.continuous_exp.continuousOn fun _ hz ↦
    Real.one_le_exp hz

/-- Exponential time-change map $\varphi(z) = \mu^{-1}(e^z)$ on $\mathbb{R}$ associated to a
whole-line growth rate $\mu$. -/
noncomputable def wholeLineTimeChangeFromExp (μ : ℝ → ℝ) (z : ℝ) : ℝ :=
  wholeLineGrowthInv μ (Real.exp z)

lemma wholeLineTimeChangeFromExp_def (μ : ℝ → ℝ) (z : ℝ) :
    wholeLineTimeChangeFromExp μ z = wholeLineGrowthInv μ (Real.exp z) := rfl

@[simp, grind =]
lemma wholeLineTimeChangeFromExp_apply (μ : ℝ → ℝ) (z : ℝ) :
    wholeLineTimeChangeFromExp μ z = wholeLineGrowthInv μ (Real.exp z) := rfl

lemma wholeLineTimeChangeFromExp_zero {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    wholeLineTimeChangeFromExp μ 0 = 0 := by
  rw [wholeLineTimeChangeFromExp_def, Real.exp_zero, wholeLineGrowthInv_one hμ]

lemma apply_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (z : ℝ) :
    μ (wholeLineTimeChangeFromExp μ z) = Real.exp z :=
  wholeLineGrowthInv_apply_inv hμ (Real.exp_pos z)

lemma wholeLineTimeChangeFromExp_log_apply {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (t : ℝ) :
    wholeLineTimeChangeFromExp μ (Real.log (μ t)) = t := by
  rw [wholeLineTimeChangeFromExp_def, Real.exp_log (hμ.pos t), wholeLineGrowthInv_inv_apply hμ t]

lemma log_apply_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (z : ℝ) :
    Real.log (μ (wholeLineTimeChangeFromExp μ z)) = z := by
  rw [apply_wholeLineTimeChangeFromExp hμ z, Real.log_exp]

theorem strictMono_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    StrictMono (wholeLineTimeChangeFromExp μ) := fun z₁ z₂ hz ↦
  strictMonoOn_wholeLineGrowthInv hμ (Real.exp_pos z₁) (Real.exp_pos z₂) (Real.exp_lt_exp.mpr hz)

theorem continuous_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) :
    Continuous (wholeLineTimeChangeFromExp μ) := continuous_iff_continuousAt.mpr fun z ↦
  (continuousAt_wholeLineGrowthInv hμ (Real.exp_pos z)).comp Real.continuous_exp.continuousAt

/-- Derivative of the inverse of a differentiable whole-line growth rate with positive
derivative. -/
theorem hasDerivAt_wholeLineGrowthInv {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hdiff : Differentiable ℝ μ) (hpos : ∀ t, 0 < deriv μ t) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (wholeLineGrowthInv μ) (deriv μ (wholeLineGrowthInv μ y))⁻¹ y := by
  refine HasDerivAt.of_local_left_inverse (continuousAt_wholeLineGrowthInv hμ hy)
    (hdiff (wholeLineGrowthInv μ y)).hasDerivAt (hpos _).ne' ?_
  filter_upwards [isOpen_Ioi.mem_nhds hy] with u hu
  exact wholeLineGrowthInv_apply_inv hμ hu

/-- Derivative of $\varphi(z) = \mu^{-1}(e^z)$ for a differentiable whole-line growth rate with
positive derivative. -/
theorem hasDerivAt_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hdiff : Differentiable ℝ μ) (hpos : ∀ t, 0 < deriv μ t) (z : ℝ) :
    HasDerivAt (wholeLineTimeChangeFromExp μ)
      (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) z := by
  rw [div_eq_inv_mul]
  exact HasDerivAt.comp z (hasDerivAt_wholeLineGrowthInv hμ hdiff hpos (Real.exp_pos z))
    (Real.hasDerivAt_exp z)

/-- Continuity of $z \mapsto \varphi'(z)$ for a $C^1$ whole-line growth rate with positive
derivative. -/
theorem continuous_deriv_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hc1 : ContDiff ℝ 1 μ) (hpos : ∀ t, 0 < deriv μ t) :
    Continuous (deriv (wholeLineTimeChangeFromExp μ)) := by
  obtain ⟨hdiff, hcont_deriv⟩ := contDiff_one_iff_deriv.mp hc1
  have heq : deriv (wholeLineTimeChangeFromExp μ) =
      fun z ↦ Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z) :=
    funext fun z ↦ (hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff hpos z).deriv
  rw [heq]
  exact Real.continuous_exp.div
    (hcont_deriv.comp (continuous_wholeLineTimeChangeFromExp hμ)) fun z ↦ (hpos _).ne'

/-- Derivative of $t \mapsto \ln(\mu(t))$ for a differentiable whole-line growth rate. -/
theorem hasDerivAt_log_comp_wholeLineGrowthRate {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hdiff : Differentiable ℝ μ) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.log (μ s)) (deriv μ t / μ t) t :=
  (hdiff t).hasDerivAt.log (hμ.pos t).ne'

/-- Within-derivative on $[1, \infty)$ of $\mu^{-1}$ for a half-line growth rate with positive
within-derivative on $[0, \infty)$. -/
theorem hasDerivWithinAt_halfLineGrowthInv {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ)
    (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) {y : ℝ} (hy : 1 ≤ y) :
    HasDerivWithinAt (halfLineGrowthInv μ)
      (derivWithin μ (Ici 0) (halfLineGrowthInv μ y))⁻¹ (Ici 1) y := by
  set g := halfLineGrowthInv μ
  have hgy : g y ∈ Ici (0 : ℝ) := nonneg_halfLineGrowthInv hμ hy
  have hst : Tendsto g (𝓝[Ici 1] y) (𝓝[Ici 0] (g y)) := tendsto_nhdsWithin_iff.mpr
    ⟨continuousOn_halfLineGrowthInv hμ y hy,
      eventually_nhdsWithin_of_forall fun _ hu ↦ nonneg_halfLineGrowthInv hμ hu⟩
  have hne : derivWithin μ (Ici 0) (g y) ≠ 0 := (hpos (g y) hgy).ne'
  have hfd := HasFDerivWithinAt.of_comp_of_leftInverse hst
    (hdiff (g y) hgy).hasDerivWithinAt.hasFDerivWithinAt
    (hasDerivWithinAt_id y (Ici 1)).hasFDerivWithinAt
    (eventually_nhdsWithin_of_forall fun u hu ↦ halfLineGrowthInv_apply_inv hμ hu)
    (f'symm := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (derivWithin μ (Ici 0) (g y))⁻¹)
    (fun v ↦ by simp [hne]) hy
  simpa using hfd.hasDerivWithinAt

/-- Within-derivative on $[0, \infty)$ of $\varphi(z) = \mu^{-1}(e^z)$ for a half-line growth rate
with positive within-derivative on $[0, \infty)$. -/
theorem hasDerivWithinAt_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ)
    (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) {z : ℝ} (hz : 0 ≤ z) :
    HasDerivWithinAt (halfLineTimeChangeFromExp μ)
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) (Ici 0) z := by
  rw [div_eq_inv_mul]
  exact HasDerivWithinAt.comp z
    (hasDerivWithinAt_halfLineGrowthInv hμ hdiff hpos (Real.one_le_exp hz))
    (Real.hasDerivAt_exp z).hasDerivWithinAt fun _ hu ↦ Real.one_le_exp hu

/-- Two-sided derivative at $z > 0$ of $\varphi(z) = \mu^{-1}(e^z)$ for a half-line growth rate
with positive derivative on $[0, \infty)$. -/
theorem hasDerivAt_halfLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ)
    (hdiff : DifferentiableOn ℝ μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) {z : ℝ} (hz : 0 < z) :
    HasDerivAt (halfLineTimeChangeFromExp μ)
      (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) z :=
  (hasDerivWithinAt_halfLineTimeChangeFromExp hμ hdiff hpos hz.le).hasDerivAt (Ici_mem_nhds hz)

/-- At interior points $t > 0$, `derivWithin μ (Ici 0) t = deriv μ t`. -/
lemma derivWithin_Ici_eq_deriv_of_pos {μ : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    derivWithin μ (Ici 0) t = deriv μ t := derivWithin_of_mem_nhds (Ici_mem_nhds ht)

/-- Continuity on $[0, \infty)$ of `derivWithin (halfLineTimeChangeFromExp μ) (Ici 0)` for a $C^1$
half-line growth rate with positive within-derivative. -/
theorem continuousOn_derivWithin_halfLineTimeChangeFromExp {μ : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) :
    ContinuousOn (derivWithin (halfLineTimeChangeFromExp μ) (Ici 0)) (Ici 0) := by
  obtain ⟨hdiff, hcont_deriv⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc1
  refine ContinuousOn.congr (Real.continuous_exp.continuousOn.div
    (hcont_deriv.comp (continuousOn_halfLineTimeChangeFromExp hμ) fun _ hz ↦
      nonneg_halfLineTimeChangeFromExp hμ hz)
    fun z hz ↦ (hpos _ (nonneg_halfLineTimeChangeFromExp hμ hz)).ne') fun z hz ↦
    (hasDerivWithinAt_halfLineTimeChangeFromExp hμ hdiff hpos hz).derivWithin
      (uniqueDiffOn_Ici 0 z hz)

/-- Bochner interval-integral substitution $r = \mu^{-1}(e^z)$ on $\mathbb{R}$ for any Banach space
$E$. -/
theorem intervalIntegral_comp_wholeLineTimeChangeFromExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ) (hc1 : ContDiff ℝ 1 μ)
    (hpos : ∀ t, 0 < deriv μ t) {F : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hF : ContinuousOn F (Icc (wholeLineTimeChangeFromExp μ a) (wholeLineTimeChangeFromExp μ b))) :
    ∫ r in wholeLineTimeChangeFromExp μ a..wholeLineTimeChangeFromExp μ b, F r =
      ∫ z in a..b,
        (Real.exp z / deriv μ (wholeLineTimeChangeFromExp μ z)) •
          F (wholeLineTimeChangeFromExp μ z) := by
  obtain ⟨hdiff, hcont_deriv⟩ := contDiff_one_iff_deriv.mp hc1
  set φ := wholeLineTimeChangeFromExp μ
  have himg : φ '' uIcc a b = Icc (φ a) (φ b) := by
    rw [uIcc_of_le hab]
    exact (continuous_wholeLineTimeChangeFromExp hμ).continuousOn.image_Icc_of_monotoneOn hab
      ((strictMono_wholeLineTimeChangeFromExp hμ).monotone.monotoneOn (Icc a b))
  refine (intervalIntegral.integral_deriv_smul_comp'
    (fun z _ ↦ hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff hpos z)
    (Real.continuous_exp.div (hcont_deriv.comp (continuous_wholeLineTimeChangeFromExp hμ))
      fun z ↦ (hpos (φ z)).ne').continuousOn ?_).symm
  rwa [himg]

/-- Bochner interval-integral substitution $r = \mu^{-1}(e^z)$ on $[0, \infty)$ for any Banach
space $E$. -/
theorem intervalIntegral_comp_halfLineTimeChangeFromExp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ) (hc1 : ContDiffOn ℝ 1 μ (Ici 0))
    (hpos : ∀ t ≥ 0, 0 < derivWithin μ (Ici 0) t) {F : ℝ → E} {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b)
    (hF : ContinuousOn F (Icc (halfLineTimeChangeFromExp μ a) (halfLineTimeChangeFromExp μ b))) :
    ∫ r in halfLineTimeChangeFromExp μ a..halfLineTimeChangeFromExp μ b, F r =
      ∫ z in a..b,
        (Real.exp z / derivWithin μ (Ici 0) (halfLineTimeChangeFromExp μ z)) •
          F (halfLineTimeChangeFromExp μ z) := by
  obtain ⟨hdiff, hcont_deriv⟩ := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp hc1
  set φ := halfLineTimeChangeFromExp μ
  have hsub_icc : Icc a b ⊆ Ici 0 := fun _ hz ↦ ha.trans hz.1
  have hsub : uIcc a b ⊆ Ici 0 := by rwa [uIcc_of_le hab]
  have himg : φ '' uIcc a b = Icc (φ a) (φ b) := by
    rw [uIcc_of_le hab]
    exact ((continuousOn_halfLineTimeChangeFromExp hμ).mono hsub_icc).image_Icc_of_monotoneOn hab
      ((strictMonoOn_halfLineTimeChangeFromExp hμ).monotoneOn.mono hsub_icc)
  refine (intervalIntegral.integral_deriv_smul_comp''
    ((continuousOn_halfLineTimeChangeFromExp hμ).mono hsub)
    (fun z hz ↦ by
      rw [min_eq_left hab, max_eq_right hab] at hz
      exact (hasDerivAt_halfLineTimeChangeFromExp hμ hdiff hpos
        (ha.trans_lt hz.1)).hasDerivWithinAt)
    ((Real.continuous_exp.continuousOn.div
      (hcont_deriv.comp (continuousOn_halfLineTimeChangeFromExp hμ) fun _ hz ↦
        nonneg_halfLineTimeChangeFromExp hμ hz)
      fun z hz ↦ (hpos _ (nonneg_halfLineTimeChangeFromExp hμ hz)).ne').mono hsub) ?_).symm
  rwa [himg]

/-- The exponential time-change $\varphi(z) = \mu^{-1}(e^z)$ is Lebesgue
`MeasureTheory.QuasiMeasurePreserving` for any differentiable whole-line growth rate $\mu$. -/
theorem quasiMeasurePreserving_wholeLineTimeChangeFromExp {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hdiff : Differentiable ℝ μ) :
    QuasiMeasurePreserving (wholeLineTimeChangeFromExp μ) volume volume := by
  have hmeas : Measurable (wholeLineTimeChangeFromExp μ) :=
    (continuous_wholeLineTimeChangeFromExp hμ).measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hsub : wholeLineTimeChangeFromExp μ ⁻¹' s ⊆ (fun t ↦ Real.log (μ t)) '' s :=
    fun z hz ↦ ⟨wholeLineTimeChangeFromExp μ z, hz, log_apply_wholeLineTimeChangeFromExp hμ z⟩
  have hdiff_log : Differentiable ℝ (fun t ↦ Real.log (μ t)) :=
    fun t ↦ (hasDerivAt_log_comp_wholeLineGrowthRate hμ hdiff t).differentiableAt
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hdiff_log.differentiableOn hvol)

/-- The logarithmic inverse $t \mapsto \ln(\mu(t))$ is Lebesgue
`MeasureTheory.QuasiMeasurePreserving` when $\mu$ is a differentiable whole-line growth rate with
strictly positive derivative. -/
theorem quasiMeasurePreserving_log_comp_wholeLineGrowthRate {μ : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hdiff : Differentiable ℝ μ) (hpos : ∀ t, 0 < deriv μ t) :
    QuasiMeasurePreserving (fun t ↦ Real.log (μ t)) volume volume := by
  have hdiff_φ : Differentiable ℝ (wholeLineTimeChangeFromExp μ) :=
    fun z ↦ (hasDerivAt_wholeLineTimeChangeFromExp hμ hdiff hpos z).differentiableAt
  have hmeas : Measurable (fun t ↦ Real.log (μ t)) :=
    (Continuous.log hμ.continuous fun t ↦ (hμ.pos t).ne').measurable
  refine ⟨hmeas.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hvol ↦ ?_⟩
  rw [Measure.map_apply hmeas hs]
  have hsub : (fun t ↦ Real.log (μ t)) ⁻¹' s ⊆ wholeLineTimeChangeFromExp μ '' s :=
    fun t ht ↦ ⟨Real.log (μ t), ht, wholeLineTimeChangeFromExp_log_apply hμ t⟩
  exact measure_mono_null hsub (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    volume hdiff_φ.differentiableOn hvol)

/-- Almost-everywhere transfer along $\varphi(z) = \mu^{-1}(e^z)$ for a differentiable whole-line
growth rate: if $P(t)$ holds for Lebesgue-a.e. $t \in \mathbb{R}$, then $P(\mu^{-1}(e^z))$ holds
for Lebesgue-a.e. $z \in \mathbb{R}$. -/
theorem ae_comp_wholeLineTimeChangeFromExp {μ : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hdiff : Differentiable ℝ μ) {P : ℝ → Prop} (hP : ∀ᵐ t ∂volume, P t) :
    ∀ᵐ z ∂volume, P (wholeLineTimeChangeFromExp μ z) :=
  (quasiMeasurePreserving_wholeLineTimeChangeFromExp hμ hdiff).ae hP

end C1GrowthRateCalculus

section ConcreteGrowthRates

/-- The exponential map $t \mapsto e^t$ is a continuous-time whole-line growth rate. -/
theorem isWholeLineGrowthRate_exp : IsWholeLineGrowthRate Real.exp :=
  ⟨Real.exp_zero, Real.continuous_exp, Real.exp_strictMono, Real.tendsto_exp_atTop,
    Real.tendsto_exp_atBot⟩

/-- The exponential map $t \mapsto e^t$ is a continuous-time half-line growth rate. -/
theorem isHalfLineGrowthRate_exp : IsHalfLineGrowthRate Real.exp :=
  isWholeLineGrowthRate_exp.isHalfLineGrowthRate

/-- Explicit inverse formula `wholeLineGrowthInv Real.exp y = Real.log y` for $y > 0$. -/
theorem wholeLineGrowthInv_exp {y : ℝ} (hy : 0 < y) :
    wholeLineGrowthInv Real.exp y = Real.log y := by
  apply Real.exp_injective
  rw [wholeLineGrowthInv_apply_inv isWholeLineGrowthRate_exp hy, Real.exp_log hy]

/-- Explicit inverse formula `halfLineGrowthInv Real.exp y = Real.log y` for $y \ge 1$. -/
theorem halfLineGrowthInv_exp {y : ℝ} (hy : 1 ≤ y) :
    halfLineGrowthInv Real.exp y = Real.log y := by
  rw [halfLineGrowthInv_eq_wholeLineGrowthInv isWholeLineGrowthRate_exp hy,
    wholeLineGrowthInv_exp (zero_lt_one.trans_le hy)]

lemma wholeLineTimeChangeFromExp_exp (z : ℝ) : wholeLineTimeChangeFromExp Real.exp z = z := by
  rw [wholeLineTimeChangeFromExp_def, wholeLineGrowthInv_exp (Real.exp_pos z), Real.log_exp]

lemma halfLineTimeChangeFromExp_exp {z : ℝ} (hz : 0 ≤ z) :
    halfLineTimeChangeFromExp Real.exp z = z := by
  rw [halfLineTimeChangeFromExp_def, halfLineGrowthInv_exp (Real.one_le_exp hz), Real.log_exp]

/-- The polynomial/affine growth rate $t \mapsto 1 + t$ is a continuous-time half-line growth rate
on $[0, \infty)$. -/
theorem isHalfLineGrowthRate_one_add : IsHalfLineGrowthRate (fun t : ℝ ↦ 1 + t) := by
  refine ⟨by ring, (continuous_const.add continuous_id).continuousOn,
    fun t (ht : 0 ≤ t) ↦ by change 1 ≤ 1 + t; linarith,
    fun _ _ _ _ h ↦ add_left_cancel h, fun y (hy : 1 ≤ y) ↦ ⟨y - 1, ?_, by ring⟩⟩
  change 0 ≤ y - 1; linarith

/-- Explicit inverse formula `halfLineGrowthInv (fun t ↦ 1 + t) y = y - 1` for $y \ge 1$. -/
theorem halfLineGrowthInv_one_add {y : ℝ} (hy : 1 ≤ y) :
    halfLineGrowthInv (fun t : ℝ ↦ 1 + t) y = y - 1 := by
  have h := halfLineGrowthInv_apply_inv isHalfLineGrowthRate_one_add hy
  linarith

lemma halfLineTimeChangeFromExp_one_add {z : ℝ} (hz : 0 ≤ z) :
    halfLineTimeChangeFromExp (fun t : ℝ ↦ 1 + t) z = Real.exp z - 1 :=
  halfLineGrowthInv_one_add (Real.one_le_exp hz)

end ConcreteGrowthRates

/-! ### 2. Evolution families and time rescaling -/

section EvolutionFamilies

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- A continuous-time linear evolution family on an interval/subset $I \subseteq \mathbb{R}$:
$T(t, t) = \mathrm{Id}$ for $t \in I$, $T(t, s) \circ T(s, r) = T(t, r)$ for $r \le s \le t$ in
$I$, and $t \mapsto T(t, s) v$ is continuous on $I \cap [s, \infty)$ for every $s \in I$ and
$v \in X$. -/
def IsEvolutionFamilyOn (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  (∀ t ∈ I, T t t = ContinuousLinearMap.id ℝ X) ∧
    (∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I, r ≤ s → s ≤ t → (T t s).comp (T s r) = T t r) ∧
    (∀ s ∈ I, ∀ v : X, ContinuousOn (fun t ↦ T t s v) (I ∩ Ici s))

lemma isEvolutionFamilyOn_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) :
    IsEvolutionFamilyOn I T =
      ((∀ t ∈ I, T t t = ContinuousLinearMap.id ℝ X) ∧
        (∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I, r ≤ s → s ≤ t → (T t s).comp (T s r) = T t r) ∧
        (∀ s ∈ I, ∀ v : X, ContinuousOn (fun t ↦ T t s v) (I ∩ Ici s))) :=
  rfl

@[simp, grind =]
lemma isEvolutionFamilyOn_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} :
    IsEvolutionFamilyOn I T ↔
      (∀ t ∈ I, T t t = ContinuousLinearMap.id ℝ X) ∧
        (∀ t ∈ I, ∀ s ∈ I, ∀ r ∈ I, r ≤ s → s ≤ t → (T t s).comp (T s r) = T t r) ∧
        (∀ s ∈ I, ∀ v : X, ContinuousOn (fun t ↦ T t s v) (I ∩ Ici s)) :=
  Iff.rfl

lemma IsEvolutionFamilyOn.diag {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsEvolutionFamilyOn I T) {t : ℝ} (ht : t ∈ I) :
    T t t = ContinuousLinearMap.id ℝ X := hT.1 t ht

lemma IsEvolutionFamilyOn.comp {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsEvolutionFamilyOn I T) {t s r : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hr : r ∈ I)
    (hrs : r ≤ s) (hst : s ≤ t) : (T t s).comp (T s r) = T t r :=
  hT.2.1 t ht s hs r hr hrs hst

lemma IsEvolutionFamilyOn.comp_apply {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsEvolutionFamilyOn I T) {t s r : ℝ} (ht : t ∈ I) (hs : s ∈ I) (hr : r ∈ I)
    (hrs : r ≤ s) (hst : s ≤ t) (v : X) : T t s (T s r v) = T t r v :=
  DFunLike.congr_fun (hT.comp ht hs hr hrs hst) v

lemma IsEvolutionFamilyOn.continuousOn {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsEvolutionFamilyOn I T) {s : ℝ} (hs : s ∈ I) (v : X) :
    ContinuousOn (fun t ↦ T t s v) (I ∩ Ici s) := hT.2.2 s hs v

/-- A continuous-time evolution family on the half-line $[0, \infty)$. -/
def IsHalfLineEvolutionFamily (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  IsEvolutionFamilyOn (Ici 0) T

lemma isHalfLineEvolutionFamily_def (T : ℝ → ℝ → X →L[ℝ] X) :
    IsHalfLineEvolutionFamily T = IsEvolutionFamilyOn (Ici 0) T := rfl

@[simp, grind =]
lemma isHalfLineEvolutionFamily_iff {T : ℝ → ℝ → X →L[ℝ] X} :
    IsHalfLineEvolutionFamily T ↔ IsEvolutionFamilyOn (Ici 0) T := Iff.rfl

/-- A continuous-time evolution family on the whole line $\mathbb{R}$. -/
def IsWholeLineEvolutionFamily (T : ℝ → ℝ → X →L[ℝ] X) : Prop :=
  IsEvolutionFamilyOn univ T

lemma isWholeLineEvolutionFamily_def (T : ℝ → ℝ → X →L[ℝ] X) :
    IsWholeLineEvolutionFamily T = IsEvolutionFamilyOn univ T := rfl

@[simp, grind =]
lemma isWholeLineEvolutionFamily_iff {T : ℝ → ℝ → X →L[ℝ] X} :
    IsWholeLineEvolutionFamily T ↔ IsEvolutionFamilyOn univ T := Iff.rfl

/-- Time-rescaled evolution family $T^{\mu, \eta}(t, s) = T(\mu^{-1}(\eta(t)), \mu^{-1}(\eta(s)))$
on $[0, \infty)$. -/
noncomputable def rescaledHalfLineEvol (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) :
    X →L[ℝ] X :=
  T (halfLineGrowthInv μ (η t)) (halfLineGrowthInv μ (η s))

lemma rescaledHalfLineEvol_def (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) :
    rescaledHalfLineEvol T μ η t s = T (halfLineGrowthInv μ (η t)) (halfLineGrowthInv μ (η s)) :=
  rfl

@[simp, grind =]
lemma rescaledHalfLineEvol_apply (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) (v : X) :
    rescaledHalfLineEvol T μ η t s v =
      T (halfLineGrowthInv μ (η t)) (halfLineGrowthInv μ (η s)) v := rfl

/-- Time-rescaling a half-line evolution family along growth rates $\mu, \eta$ yields a half-line
evolution family. -/
theorem IsHalfLineEvolutionFamily.rescaled {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsHalfLineEvolutionFamily T) {μ η : ℝ → ℝ} (hμ : IsHalfLineGrowthRate μ)
    (hη : IsHalfLineGrowthRate η) :
    IsHalfLineEvolutionFamily (rescaledHalfLineEvol T μ η) := by
  set φ := fun u ↦ halfLineGrowthInv μ (η u)
  have hφ_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ φ u := fun hu ↦ nonneg_halfLineGrowthInv hμ (hη.one_le hu)
  have hφ_mono : MonotoneOn φ (Ici 0) := fun u₁ hu₁ u₂ hu₂ hu ↦
    (strictMonoOn_halfLineGrowthInv hμ).monotoneOn (hη.one_le hu₁) (hη.one_le hu₂)
      (hη.strictMonoOn.monotoneOn hu₁ hu₂ hu)
  have hφ_cont : ContinuousOn φ (Ici 0) :=
    (continuousOn_halfLineGrowthInv hμ).comp hη.continuousOn fun _ hu ↦ hη.one_le hu
  exact ⟨fun t ht ↦ hT.diag (hφ_nonneg ht), fun t ht s hs r hr hrs hst ↦
    hT.comp (hφ_nonneg ht) (hφ_nonneg hs) (hφ_nonneg hr) (hφ_mono hr hs hrs) (hφ_mono hs ht hst),
    fun s hs v ↦ (hT.continuousOn (hφ_nonneg hs) v).comp (hφ_cont.mono inter_subset_left)
      fun t ht ↦ ⟨hφ_nonneg ht.1, hφ_mono hs ht.1 ht.2⟩⟩

/-- Inverse rescaling identity $T^{\mu, \eta}(\eta^{-1}(\mu(t)), \eta^{-1}(\mu(s))) = T(t, s)$ on
$[0, \infty)$. -/
theorem rescaledHalfLineEvol_inv (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rescaledHalfLineEvol T μ η (halfLineGrowthInv η (μ t)) (halfLineGrowthInv η (μ s)) = T t s := by
  rw [rescaledHalfLineEvol_def, halfLineGrowthInv_apply_inv hη (hμ.one_le ht),
    halfLineGrowthInv_apply_inv hη (hμ.one_le hs), halfLineGrowthInv_inv_apply hμ ht,
    halfLineGrowthInv_inv_apply hμ hs]

/-- Time-rescaled evolution family $T^{\mu, \eta}(t, s) = T(\mu^{-1}(\eta(t)), \mu^{-1}(\eta(s)))$
on $\mathbb{R}$. -/
noncomputable def rescaledWholeLineEvol (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) :
    X →L[ℝ] X := T (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s))

lemma rescaledWholeLineEvol_def (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) :
    rescaledWholeLineEvol T μ η t s =
      T (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s)) := rfl

@[simp, grind =]
lemma rescaledWholeLineEvol_apply (T : ℝ → ℝ → X →L[ℝ] X) (μ η : ℝ → ℝ) (t s : ℝ) (v : X) :
    rescaledWholeLineEvol T μ η t s v =
      T (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s)) v := rfl

/-- Time-rescaling a whole-line evolution family along growth rates $\mu, \eta$ yields a whole-line
evolution family. -/
theorem IsWholeLineEvolutionFamily.rescaled {T : ℝ → ℝ → X →L[ℝ] X}
    (hT : IsWholeLineEvolutionFamily T) {μ η : ℝ → ℝ} (hμ : IsWholeLineGrowthRate μ)
    (hη : IsWholeLineGrowthRate η) :
    IsWholeLineEvolutionFamily (rescaledWholeLineEvol T μ η) := by
  set φ := fun u ↦ wholeLineGrowthInv μ (η u)
  have hφ_mono : Monotone φ := fun u₁ u₂ hu ↦
    (strictMonoOn_wholeLineGrowthInv hμ).monotoneOn (hη.pos u₁) (hη.pos u₂)
      (hη.strictMono.monotone hu)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun u ↦
    (continuousAt_wholeLineGrowthInv hμ (hη.pos u)).comp hη.continuous.continuousAt
  exact ⟨fun t _ ↦ hT.diag (mem_univ _), fun t _ s _ r _ hrs hst ↦
    hT.comp (mem_univ _) (mem_univ _) (mem_univ _) (hφ_mono hrs) (hφ_mono hst),
    fun s _ v ↦ (hT.continuousOn (mem_univ _) v).comp hφ_cont.continuousOn
      fun t ht ↦ ⟨mem_univ _, hφ_mono ht.2⟩⟩

/-- Inverse rescaling identity $T^{\mu, \eta}(\eta^{-1}(\mu(t)), \eta^{-1}(\mu(s))) = T(t, s)$ on
$\mathbb{R}$. -/
theorem rescaledWholeLineEvol_inv (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) (t s : ℝ) :
    rescaledWholeLineEvol T μ η (wholeLineGrowthInv η (μ t)) (wholeLineGrowthInv η (μ s)) =
      T t s := by
  rw [rescaledWholeLineEvol_def, wholeLineGrowthInv_apply_inv hη (hμ.pos t),
    wholeLineGrowthInv_apply_inv hη (hμ.pos s), wholeLineGrowthInv_inv_apply hμ t,
    wholeLineGrowthInv_inv_apply hμ s]

end EvolutionFamilies

/-! ### 3. Kernel-restriction isomorphism and backward evolution inverse -/

section KerRestriction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private lemma idempotent_apply_self {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    P (P x) = P x := by
  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun hP.eq x

private lemma sub_idempotent_mem_ker {P : X →L[ℝ] X} (hP : IsIdempotentElem P) (x : X) :
    (ContinuousLinearMap.id ℝ X - P) x ∈ LinearMap.ker (P : X →ₗ[ℝ] X) := by
  simp [idempotent_apply_self hP x]

/-- `RestrictsToKerEquiv L P₁ P₂` states that $L : X \to X$ restricts to a continuous linear
equivalence from $\ker P_1$ onto $\ker P_2$. -/
def RestrictsToKerEquiv (L P₁ P₂ : X →L[ℝ] X) : Prop :=
  ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
    ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = L v

lemma restrictsToKerEquiv_def (L P₁ P₂ : X →L[ℝ] X) :
    RestrictsToKerEquiv L P₁ P₂ =
      ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = L v :=
  rfl

@[simp, grind =]
lemma restrictsToKerEquiv_iff {L P₁ P₂ : X →L[ℝ] X} :
    RestrictsToKerEquiv L P₁ P₂ ↔
      ∃ e : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X),
        ∀ v : LinearMap.ker (P₁ : X →ₗ[ℝ] X), (e v : X) = L v :=
  Iff.rfl

/-- Uniqueness of the kernel-restriction continuous linear equivalence witnessing
`RestrictsToKerEquiv L P₁ P₂`. -/
lemma restrictsToKerEquiv_unique {L P₁ P₂ : X →L[ℝ] X}
    {e₁ e₂ : LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X)}
    (he₁ : ∀ v, (e₁ v : X) = L v) (he₂ : ∀ v, (e₂ v : X) = L v) :
    e₁ = e₂ := by
  ext v
  exact (he₁ v).trans (he₂ v).symm

/-- The identity operator restricts to the identity equivalence on $\ker P$. -/
lemma restrictsToKerEquiv_id (P : X →L[ℝ] X) :
    RestrictsToKerEquiv (ContinuousLinearMap.id ℝ X) P P :=
  ⟨ContinuousLinearEquiv.refl ℝ _, fun _ ↦ rfl⟩

/-- Composition closure of `RestrictsToKerEquiv`. -/
lemma RestrictsToKerEquiv.comp {L₂ L₁ P₁ P₂ P₃ : X →L[ℝ] X}
    (h₂ : RestrictsToKerEquiv L₂ P₂ P₃) (h₁ : RestrictsToKerEquiv L₁ P₁ P₂) :
    RestrictsToKerEquiv (L₂.comp L₁) P₁ P₃ := by
  obtain ⟨e₂, he₂⟩ := h₂
  obtain ⟨e₁, he₁⟩ := h₁
  refine ⟨e₁.trans e₂, fun v ↦ ?_⟩
  simp [he₂ (e₁ v), he₁ v]

/-- Chosen continuous linear equivalence $\ker P_1 \simeq_L \ker P_2$ for `RestrictsToKerEquiv`. -/
noncomputable def RestrictsToKerEquiv.equiv {L P₁ P₂ : X →L[ℝ] X}
    (h : RestrictsToKerEquiv L P₁ P₂) :
    LinearMap.ker (P₁ : X →ₗ[ℝ] X) ≃L[ℝ] LinearMap.ker (P₂ : X →ₗ[ℝ] X) :=
  h.choose

lemma RestrictsToKerEquiv.coe_equiv_apply {L P₁ P₂ : X →L[ℝ] X}
    (h : RestrictsToKerEquiv L P₁ P₂) (v : LinearMap.ker (P₁ : X →ₗ[ℝ] X)) :
    (h.equiv v : X) = L v :=
  h.choose_spec v

/-- Backward evolution operator $T_{\mathrm{back}}(t, s) : X \to_L X$ along $\ker P$: when $P(s)$ is
idempotent and $T(s, t)$ restricts to $\ker P(t) \simeq_L \ker P(s)$, this applies
$(T(s, t)|_{\ker P(t)})^{-1} \circ (\mathrm{Id} - P(s))$; otherwise it returns $0$. -/
noncomputable def contEvolBack (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    X →L[ℝ] X := by
  classical
  exact if h : IsIdempotentElem (P s) ∧ RestrictsToKerEquiv (T s t) (P t) (P s) then
    (LinearMap.ker (P t : X →ₗ[ℝ] X)).subtypeL.comp
      ((RestrictsToKerEquiv.equiv h.2).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.id ℝ X - P s).codRestrict (LinearMap.ker (P s : X →ₗ[ℝ] X))
          fun x ↦ by
            have hid : P s (P s x) = P s x := by
              simpa only [mul_apply_eq_comp] using DFunLike.congr_fun h.1.eq x
            simp [hid]))
  else 0

lemma contEvolBack_def (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    contEvolBack T P t s = by
      classical
      exact if h : IsIdempotentElem (P s) ∧ RestrictsToKerEquiv (T s t) (P t) (P s) then
        (LinearMap.ker (P t : X →ₗ[ℝ] X)).subtypeL.comp
          ((RestrictsToKerEquiv.equiv h.2).symm.toContinuousLinearMap.comp
            ((ContinuousLinearMap.id ℝ X - P s).codRestrict (LinearMap.ker (P s : X →ₗ[ℝ] X))
              fun x ↦ by
                have hid : P s (P s x) = P s x := by
                  simpa only [mul_apply_eq_comp] using DFunLike.congr_fun h.1.eq x
                simp [hid]))
      else 0 :=
  rfl

/-- Every vector in the image of `contEvolBack T P t s` lies in $\ker P(t)$. -/
theorem contEvolBack_apply_mem_ker (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) (x : X) :
    contEvolBack T P t s x ∈ LinearMap.ker (P t : X →ₗ[ℝ] X) := by
  rw [contEvolBack_def]
  split
  · rename_i h
    exact ((RestrictsToKerEquiv.equiv h.2).symm _).2
  · simp

/-- `P t` annihilates `contEvolBack T P t s` on the left. -/
@[simp]
theorem proj_comp_contEvolBack (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    (P t).comp (contEvolBack T P t s) = 0 := by
  ext x; exact contEvolBack_apply_mem_ker T P t s x

@[simp]
lemma proj_apply_contEvolBack (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) (x : X) :
    P t (contEvolBack T P t s x) = 0 :=
  DFunLike.congr_fun (proj_comp_contEvolBack T P t s) x

/-- Forward-after-backward identity
$T(s, t)(T_{\mathrm{back}}(t, s) x) = (\mathrm{Id} - P(s)) x$. -/
theorem apply_contEvolBack {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hPs : IsIdempotentElem (P s)) (hker : RestrictsToKerEquiv (T s t) (P t) (P s)) (x : X) :
    T s t (contEvolBack T P t s x) = (ContinuousLinearMap.id ℝ X - P s) x := by
  rw [contEvolBack_def]
  split
  · rename_i h
    set w : LinearMap.ker (P s : X →ₗ[ℝ] X) := ⟨(ContinuousLinearMap.id ℝ X - P s) x,
      sub_idempotent_mem_ker h.1 x⟩
    change T s t ((RestrictsToKerEquiv.equiv h.2).symm w : X) = w.1
    rw [← RestrictsToKerEquiv.coe_equiv_apply h.2 ((RestrictsToKerEquiv.equiv h.2).symm w),
      (RestrictsToKerEquiv.equiv h.2).apply_symm_apply]
  · rename_i h; exact (h ⟨hPs, hker⟩).elim

/-- Uniqueness characterization of `contEvolBack`: if $y \in \ker P(t)$ satisfies
$T(s, t) y = (\mathrm{Id} - P(s)) x$, then $y = T_{\mathrm{back}}(t, s) x$. -/
theorem eq_contEvolBack_of_mem_ker {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hPs : IsIdempotentElem (P s)) (hker : RestrictsToKerEquiv (T s t) (P t) (P s))
    {x y : X} (hy : y ∈ LinearMap.ker (P t : X →ₗ[ℝ] X))
    (hTy : T s t y = (ContinuousLinearMap.id ℝ X - P s) x) :
    y = contEvolBack T P t s x := by
  have he : hker.equiv ⟨y, hy⟩ = hker.equiv ⟨contEvolBack T P t s x,
      contEvolBack_apply_mem_ker T P t s x⟩ := Subtype.ext <| by
    rw [hker.coe_equiv_apply, hker.coe_equiv_apply]
    exact hTy.trans (apply_contEvolBack hPs hker x).symm
  exact congrArg Subtype.val (hker.equiv.injective he)

/-- Backward-after-forward on $\ker P(t)$: if $v \in \ker P(t)$, then
$T_{\mathrm{back}}(t, s) (T(s, t) v) = v$. -/
theorem contEvolBack_apply_evol_of_mem_ker {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t s : ℝ}
    (hPs : IsIdempotentElem (P s)) (hker : RestrictsToKerEquiv (T s t) (P t) (P s))
    {v : X} (hv : v ∈ LinearMap.ker (P t : X →ₗ[ℝ] X)) :
    contEvolBack T P t s (T s t v) = v := by
  symm
  refine eq_contEvolBack_of_mem_ker hPs hker hv ?_
  have hPsv : P s (T s t v) = 0 := by
    change T s t v ∈ LinearMap.ker (P s : X →ₗ[ℝ] X)
    rw [← hker.coe_equiv_apply ⟨v, hv⟩]; exact (hker.equiv ⟨v, hv⟩).2
  simp [hPsv]

/-- `contEvolBack T P t s` annihilates `P s` on the right. -/
theorem contEvolBack_comp_proj {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t s : ℝ} :
    (contEvolBack T P t s).comp (P s) = 0 := by
  by_cases h : IsIdempotentElem (P s) ∧ RestrictsToKerEquiv (T s t) (P t) (P s)
  · ext x; symm
    exact eq_contEvolBack_of_mem_ker h.1 h.2 (zero_mem _) (by simp [idempotent_apply_self h.1 x])
  · have hcb : contEvolBack T P t s = 0 := by
      rw [contEvolBack_def]; split <;> [exact (h ‹_›).elim; rfl]
    rw [hcb, ContinuousLinearMap.zero_comp]

/-- `contEvolBack T P t s` absorbs `id - P s` on the right. -/
theorem contEvolBack_comp_id_sub_proj (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X) (t s : ℝ) :
    (contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ X - P s) = contEvolBack T P t s := by
  rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id, contEvolBack_comp_proj, sub_zero]

/-- Diagonal evaluation $T_{\mathrm{back}}(t, t) = \mathrm{Id} - P(t)$ when $T(t, t) = \mathrm{Id}$
and $P(t)$ is idempotent. -/
theorem contEvolBack_self {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t : ℝ}
    (hId : T t t = ContinuousLinearMap.id ℝ X) (hPt : IsIdempotentElem (P t)) :
    contEvolBack T P t t = ContinuousLinearMap.id ℝ X - P t := by
  have hker : RestrictsToKerEquiv (T t t) (P t) (P t) := hId ▸ restrictsToKerEquiv_id (P t)
  ext x; symm
  exact eq_contEvolBack_of_mem_ker hPt hker (sub_idempotent_mem_ker hPt x) (by rw [hId]; rfl)

/-- Backward cocycle composition $T_{\mathrm{back}}(r, s) \circ T_{\mathrm{back}}(s, t) =
T_{\mathrm{back}}(r, t)$ for $r \le s \le t$. -/
theorem contEvolBack_comp {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {r s t : ℝ}
    (hcomp : (T t s).comp (T s r) = T t r)
    (hPs : IsIdempotentElem (P s)) (hPt : IsIdempotentElem (P t))
    (hker_sr : RestrictsToKerEquiv (T s r) (P r) (P s))
    (hker_ts : RestrictsToKerEquiv (T t s) (P s) (P t)) :
    (contEvolBack T P r s).comp (contEvolBack T P s t) = contEvolBack T P r t := by
  have hker_tr : RestrictsToKerEquiv (T t r) (P r) (P t) := hcomp ▸ hker_ts.comp hker_sr
  ext x
  change contEvolBack T P r s (contEvolBack T P s t x) = contEvolBack T P r t x
  refine eq_contEvolBack_of_mem_ker hPt hker_tr (contEvolBack_apply_mem_ker T P r s _) ?_
  have h1 : T t r (contEvolBack T P r s (contEvolBack T P s t x)) =
      T t s (T s r (contEvolBack T P r s (contEvolBack T P s t x))) := by
    simpa only [ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun hcomp.symm (contEvolBack T P r s (contEvolBack T P s t x))
  rw [h1, apply_contEvolBack hPs hker_sr]
  have hsub : (ContinuousLinearMap.id ℝ X - P s) (contEvolBack T P s t x) =
      contEvolBack T P s t x := by simp [proj_apply_contEvolBack T P s t x]
  rw [hsub, apply_contEvolBack hPt hker_ts]

/-- Time-rescaling compatibility for `contEvolBack` on $[0, \infty)$: `contEvolBack` of
`rescaledHalfLineEvol T μ η` with rescaled projections `t ↦ P (μ⁻¹ (η t))` equals
`contEvolBack T P (μ⁻¹ (η t)) (μ⁻¹ (η s))`. -/
theorem contEvolBack_rescaledHalfLine (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (μ η : ℝ → ℝ) (t s : ℝ) :
    contEvolBack (rescaledHalfLineEvol T μ η) (fun u ↦ P (halfLineGrowthInv μ (η u))) t s =
      contEvolBack T P (halfLineGrowthInv μ (η t)) (halfLineGrowthInv μ (η s)) := rfl

/-- Time-rescaling compatibility for `contEvolBack` on $\mathbb{R}$: `contEvolBack` of
`rescaledWholeLineEvol T μ η` with rescaled projections `t ↦ P (μ⁻¹ (η t))` equals
`contEvolBack T P (μ⁻¹ (η t)) (μ⁻¹ (η s))`. -/
theorem contEvolBack_rescaledWholeLine (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (μ η : ℝ → ℝ) (t s : ℝ) :
    contEvolBack (rescaledWholeLineEvol T μ η) (fun u ↦ P (wholeLineGrowthInv μ (η u))) t s =
      contEvolBack T P (wholeLineGrowthInv μ (η t)) (wholeLineGrowthInv μ (η s)) := rfl

/-- Congruence of `contEvolBack` when two evolution families agree at `(s, t)`. -/
lemma contEvolBack_congr_evol {T₁ T₂ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {t s : ℝ}
    (h : T₁ s t = T₂ s t) : contEvolBack T₁ P t s = contEvolBack T₂ P t s := by
  by_cases hc : IsIdempotentElem (P s) ∧ RestrictsToKerEquiv (T₁ s t) (P t) (P s)
  · ext x
    exact eq_contEvolBack_of_mem_ker hc.1 (h ▸ hc.2) (contEvolBack_apply_mem_ker T₁ P t s x)
      (h ▸ apply_contEvolBack hc.1 hc.2 x)
  · have h1 : contEvolBack T₁ P t s = 0 := by
      rw [contEvolBack_def]; split <;> [exact (hc ‹_›).elim; rfl]
    have h2 : contEvolBack T₂ P t s = 0 := by
      rw [contEvolBack_def]; split <;> [exact (hc (h ▸ ‹_›)).elim; rfl]
    rw [h1, h2]

end KerRestriction

/-! ### 4. Continuous-time nonuniform $\mu$-dichotomy and time-rescaling equivalences -/

section Dichotomy

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma max_exp_inv_exp (s : ℝ) : max (Real.exp s) (Real.exp s)⁻¹ = Real.exp |s| := by
  rw [← Real.exp_neg, ← Real.exp_monotone.map_max, ← abs_eq_max_neg]

lemma max_exp_inv_exp_rpow (s ε : ℝ) :
    (max (Real.exp s) (Real.exp s)⁻¹) ^ ε = Real.exp (ε * |s|) := by
  rw [max_exp_inv_exp, ← Real.exp_mul, mul_comm]

/-- Continuous-time nonuniform $\mu$-dichotomy on $I \subseteq \mathbb{R}$ with projections $P$,
growth rate $\mu$, exponents $(\nu, \varepsilon)$ ($\nu > 0$, $\varepsilon \ge 0$), and constant
$N \ge 1$: $P(t)$ is idempotent for $t \in I$; $T(t, s) P(s) = P(t) T(t, s)$ and
$T(t, s)|_{\ker P(s)} : \ker P(s) \simeq_L \ker P(t)$ for $s \le t$ in $I$;
$\|T(t, s) P(s)\| \le N (\mu(t) / \mu(s))^{-\nu} \max(\mu(s), \mu(s)^{-1})^\varepsilon$ ($s \le t$);
$\|T_{\mathrm{back}}(t, s) (\mathrm{Id} - P(s))\| \le N (\mu(s) / \mu(t))^{-\nu}
\max(\mu(s), \mu(s)^{-1})^\varepsilon$ ($t \le s$). -/
def HasContMuDichotomyOnWith (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (μ : ℝ → ℝ) (ν ε N : ℝ) : Prop :=
  0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧ (∀ t ∈ I, IsIdempotentElem (P t)) ∧
    (∀ t ∈ I, ∀ s ∈ I, s ≤ t → (T t s).comp (P s) = (P t).comp (T t s)) ∧
    (∀ t ∈ I, ∀ s ∈ I, s ≤ t → RestrictsToKerEquiv (T t s) (P s) (P t)) ∧
    (∀ t ∈ I, ∀ s ∈ I, s ≤ t →
      ‖(T t s).comp (P s)‖ ≤ N * (μ t / μ s) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε) ∧
    (∀ t ∈ I, ∀ s ∈ I, t ≤ s →
      ‖(contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
        N * (μ s / μ t) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε)

lemma hasContMuDichotomyOnWith_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (P : ℝ → X →L[ℝ] X)
    (μ : ℝ → ℝ) (ν ε N : ℝ) :
    HasContMuDichotomyOnWith I T P μ ν ε N =
      (0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧ (∀ t ∈ I, IsIdempotentElem (P t)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t → (T t s).comp (P s) = (P t).comp (T t s)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t → RestrictsToKerEquiv (T t s) (P s) (P t)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t →
          ‖(T t s).comp (P s)‖ ≤ N * (μ t / μ s) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε) ∧
        (∀ t ∈ I, ∀ s ∈ I, t ≤ s →
          ‖(contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
            N * (μ s / μ t) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε)) :=
  rfl

@[simp, grind =]
lemma hasContMuDichotomyOnWith_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {μ : ℝ → ℝ} {ν ε N : ℝ} :
    HasContMuDichotomyOnWith I T P μ ν ε N ↔
      0 < ν ∧ 0 ≤ ε ∧ 1 ≤ N ∧ (∀ t ∈ I, IsIdempotentElem (P t)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t → (T t s).comp (P s) = (P t).comp (T t s)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t → RestrictsToKerEquiv (T t s) (P s) (P t)) ∧
        (∀ t ∈ I, ∀ s ∈ I, s ≤ t →
          ‖(T t s).comp (P s)‖ ≤ N * (μ t / μ s) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε) ∧
        (∀ t ∈ I, ∀ s ∈ I, t ≤ s →
          ‖(contEvolBack T P t s).comp (ContinuousLinearMap.id ℝ X - P s)‖ ≤
            N * (μ s / μ t) ^ (-ν) * (max (μ s) (μ s)⁻¹) ^ ε) :=
  Iff.rfl

/-- Continuous-time nonuniform $\mu$-dichotomy on $I \subseteq \mathbb{R}$ with exponents
$(\nu, \varepsilon)$. -/
def HasContMuDichotomyOn (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (ν ε : ℝ) : Prop :=
  ∃ (N : ℝ) (P : ℝ → X →L[ℝ] X), HasContMuDichotomyOnWith I T P μ ν ε N

lemma hasContMuDichotomyOn_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (ν ε : ℝ) :
    HasContMuDichotomyOn I T μ ν ε =
      ∃ (N : ℝ) (P : ℝ → X →L[ℝ] X), HasContMuDichotomyOnWith I T P μ ν ε N :=
  rfl

@[simp, grind =]
lemma hasContMuDichotomyOn_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {ν ε : ℝ} :
    HasContMuDichotomyOn I T μ ν ε ↔
      ∃ (N : ℝ) (P : ℝ → X →L[ℝ] X), HasContMuDichotomyOnWith I T P μ ν ε N :=
  Iff.rfl

/-- Continuous-time uniform $\mu$-dichotomy on $I \subseteq \mathbb{R}$: a nonuniform
$\mu$-dichotomy with nonuniformity exponent $\varepsilon = 0$ and some decay rate $\nu > 0$. -/
def HasUniformContMuDichotomyOn (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) : Prop :=
  ∃ ν : ℝ, HasContMuDichotomyOn I T μ ν 0

lemma hasUniformContMuDichotomyOn_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) :
    HasUniformContMuDichotomyOn I T μ = ∃ ν : ℝ, HasContMuDichotomyOn I T μ ν 0 :=
  rfl

@[simp, grind =]
lemma hasUniformContMuDichotomyOn_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} :
    HasUniformContMuDichotomyOn I T μ ↔ ∃ ν : ℝ, HasContMuDichotomyOn I T μ ν 0 :=
  Iff.rfl

/-- Congruence of `HasContMuDichotomyOnWith` when two evolution families agree on $I$. -/
lemma HasContMuDichotomyOnWith.congr_evol {I : Set ℝ} {T₁ T₂ : ℝ → ℝ → X →L[ℝ] X}
    {P : ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {ν ε N : ℝ}
    (h : HasContMuDichotomyOnWith I T₁ P μ ν ε N)
    (heq : ∀ t ∈ I, ∀ s ∈ I, T₁ t s = T₂ t s) :
    HasContMuDichotomyOnWith I T₂ P μ ν ε N := by
  rcases h with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  refine ⟨hν, hε, hN, hidem,
    fun t ht s hs hst ↦ by rw [← heq t ht s hs]; exact hcomm t ht s hs hst,
    fun t ht s hs hst ↦ by rw [← heq t ht s hs]; exact hker t ht s hs hst,
    fun t ht s hs hst ↦ by rw [← heq t ht s hs]; exact hfwd t ht s hs hst,
    fun t ht s hs hts ↦ by
      rw [← contEvolBack_congr_evol (heq s hs t ht)]
      exact hbwd t ht s hs hts⟩

/-- Transfer of `HasContMuDichotomyOnWith` on $[0, \infty)$ under generalized time rescaling from
growth rate $\mu$ to growth rate $\eta$. -/
theorem HasContMuDichotomyOnWith.rescaledHalfLine {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {μ η : ℝ → ℝ} {ν ε N : ℝ} (h : HasContMuDichotomyOnWith (Ici 0) T P μ ν ε N)
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) :
    HasContMuDichotomyOnWith (Ici 0) (rescaledHalfLineEvol T μ η)
      (fun t ↦ P (halfLineGrowthInv μ (η t))) η ν ε N := by
  rcases h with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  set φ := fun u ↦ halfLineGrowthInv μ (η u)
  have hφ_nonneg : ∀ {u}, 0 ≤ u → 0 ≤ φ u := fun hu ↦ nonneg_halfLineGrowthInv hμ (hη.one_le hu)
  have hφ_mono : ∀ {u v}, 0 ≤ u → 0 ≤ v → u ≤ v → φ u ≤ φ v := fun hu hv huv ↦
    (strictMonoOn_halfLineGrowthInv hμ).monotoneOn (hη.one_le hu) (hη.one_le hv)
      (hη.strictMonoOn.monotoneOn hu hv huv)
  refine ⟨hν, hε, hN, fun t ht ↦ hidem (φ t) (hφ_nonneg ht),
    fun t ht s hs hst ↦ hcomm (φ t) (hφ_nonneg ht) (φ s) (hφ_nonneg hs) (hφ_mono hs ht hst),
    fun t ht s hs hst ↦ hker (φ t) (hφ_nonneg ht) (φ s) (hφ_nonneg hs) (hφ_mono hs ht hst),
    fun t ht s hs hst ↦ ?_, fun t ht s hs hts ↦ ?_⟩
  · have hb := hfwd (φ t) (hφ_nonneg ht) (φ s) (hφ_nonneg hs) (hφ_mono hs ht hst)
    simpa only [φ, rescaledHalfLineEvol_def, halfLineGrowthInv_apply_inv hμ (hη.one_le ht),
      halfLineGrowthInv_apply_inv hμ (hη.one_le hs)] using hb
  · have hb := hbwd (φ t) (hφ_nonneg ht) (φ s) (hφ_nonneg hs) (hφ_mono ht hs hts)
    rw [contEvolBack_rescaledHalfLine]
    simpa only [φ, halfLineGrowthInv_apply_inv hμ (hη.one_le ht),
      halfLineGrowthInv_apply_inv hμ (hη.one_le hs)] using hb

/-- Equivalence of continuous-time nonuniform $\mu$-dichotomy for $T$ and nonuniform
$\eta$-dichotomy for $T^{\mu, \eta}$ on $[0, \infty)$. -/
theorem hasContMuDichotomyOn_Ici_iff_rescaled {T : ℝ → ℝ → X →L[ℝ] X} {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) {ν ε : ℝ} :
    HasContMuDichotomyOn (Ici 0) T μ ν ε ↔
      HasContMuDichotomyOn (Ici 0) (rescaledHalfLineEvol T μ η) η ν ε := by
  constructor
  · rintro ⟨N, P, h⟩
    exact ⟨N, fun t ↦ P (halfLineGrowthInv μ (η t)), h.rescaledHalfLine hμ hη⟩
  · rintro ⟨N, P, h⟩
    exact ⟨N, fun t ↦ P (halfLineGrowthInv η (μ t)),
      (h.rescaledHalfLine hη hμ).congr_evol fun t ht s hs ↦ by
        rw [rescaledHalfLineEvol_def, rescaledHalfLineEvol_inv T hμ hη ht hs]⟩

/-- Transfer of `HasContMuDichotomyOnWith` on $\mathbb{R}$ under generalized time rescaling from
growth rate $\mu$ to growth rate $\eta$. -/
theorem HasContMuDichotomyOnWith.rescaledWholeLine {T : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X}
    {μ η : ℝ → ℝ} {ν ε N : ℝ} (h : HasContMuDichotomyOnWith univ T P μ ν ε N)
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasContMuDichotomyOnWith univ (rescaledWholeLineEvol T μ η)
      (fun t ↦ P (wholeLineGrowthInv μ (η t))) η ν ε N := by
  rcases h with ⟨hν, hε, hN, hidem, hcomm, hker, hfwd, hbwd⟩
  set φ := fun u ↦ wholeLineGrowthInv μ (η u)
  have hφ_mono : Monotone φ := fun u v huv ↦
    (strictMonoOn_wholeLineGrowthInv hμ).monotoneOn (hη.pos u) (hη.pos v)
      (hη.strictMono.monotone huv)
  refine ⟨hν, hε, hN, fun t _ ↦ hidem (φ t) (mem_univ _),
    fun t _ s _ hst ↦ hcomm (φ t) (mem_univ _) (φ s) (mem_univ _) (hφ_mono hst),
    fun t _ s _ hst ↦ hker (φ t) (mem_univ _) (φ s) (mem_univ _) (hφ_mono hst),
    fun t _ s _ hst ↦ by
      simpa only [φ, rescaledWholeLineEvol_def, wholeLineGrowthInv_apply_inv hμ (hη.pos t),
        wholeLineGrowthInv_apply_inv hμ (hη.pos s)] using
        hfwd (φ t) (mem_univ _) (φ s) (mem_univ _) (hφ_mono hst),
    fun t _ s _ hts ↦ by
      rw [contEvolBack_rescaledWholeLine]
      simpa only [φ, wholeLineGrowthInv_apply_inv hμ (hη.pos t),
        wholeLineGrowthInv_apply_inv hμ (hη.pos s)] using
        hbwd (φ t) (mem_univ _) (φ s) (mem_univ _) (hφ_mono hts)⟩

/-- Equivalence of continuous-time nonuniform $\mu$-dichotomy for $T$ and nonuniform
$\eta$-dichotomy for $T^{\mu, \eta}$ on $\mathbb{R}$. -/
theorem hasContMuDichotomyOn_univ_iff_rescaled {T : ℝ → ℝ → X →L[ℝ] X} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) {ν ε : ℝ} :
    HasContMuDichotomyOn univ T μ ν ε ↔
      HasContMuDichotomyOn univ (rescaledWholeLineEvol T μ η) η ν ε := by
  constructor
  · rintro ⟨N, P, h⟩
    exact ⟨N, fun t ↦ P (wholeLineGrowthInv μ (η t)), h.rescaledWholeLine hμ hη⟩
  · rintro ⟨N, P, h⟩
    exact ⟨N, fun t ↦ P (wholeLineGrowthInv η (μ t)),
      (h.rescaledWholeLine hη hμ).congr_evol fun t _ s _ ↦ by
        rw [rescaledWholeLineEvol_def, rescaledWholeLineEvol_inv T hμ hη t s]⟩

/-- Equivalence of uniform $\mu$-dichotomy for $T$ and uniform $\eta$-dichotomy for
$T^{\mu, \eta}$ on $[0, \infty)$. -/
theorem hasUniformContMuDichotomyOn_Ici_iff_rescaled {T : ℝ → ℝ → X →L[ℝ] X} {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) :
    HasUniformContMuDichotomyOn (Ici 0) T μ ↔
      HasUniformContMuDichotomyOn (Ici 0) (rescaledHalfLineEvol T μ η) η :=
  exists_congr fun _ ↦ hasContMuDichotomyOn_Ici_iff_rescaled hμ hη

/-- Equivalence of uniform $\mu$-dichotomy for $T$ and uniform $\eta$-dichotomy for
$T^{\mu, \eta}$ on $\mathbb{R}$. -/
theorem hasUniformContMuDichotomyOn_univ_iff_rescaled {T : ℝ → ℝ → X →L[ℝ] X} {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    HasUniformContMuDichotomyOn univ T μ ↔
      HasUniformContMuDichotomyOn univ (rescaledWholeLineEvol T μ η) η :=
  exists_congr fun _ ↦ hasContMuDichotomyOn_univ_iff_rescaled hμ hη

end Dichotomy

/-! ### 5. Shifted evolution families and Sacker–Sell dichotomy spectra -/

section Spectrum

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Spectrally shifted evolution family $T_\lambda(t, s) = (\mu(t) / \mu(s))^{-\lambda} T(t, s)$. -/
noncomputable def shiftedEvol (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (lam t s : ℝ) : X →L[ℝ] X :=
  ((μ t / μ s) ^ (-lam)) • T t s

lemma shiftedEvol_def (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (lam t s : ℝ) :
    shiftedEvol T μ lam t s = ((μ t / μ s) ^ (-lam)) • T t s := rfl

@[simp, grind =]
lemma shiftedEvol_apply (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) (lam t s : ℝ) (v : X) :
    shiftedEvol T μ lam t s v = ((μ t / μ s) ^ (-lam)) • T t s v := rfl

/-- Nonuniform Sacker–Sell $\mu$-dichotomy spectrum on $I \subseteq \mathbb{R}$: the set of spectral
parameters $\lambda \in \mathbb{R}$ for which $T_\lambda$ fails to admit a nonuniform
$\mu$-dichotomy with exponents $(\nu, \varepsilon)$ satisfying $\varepsilon < \nu$. -/
def nonuniformDichotomySpectrum (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) : Set ℝ :=
  {lam : ℝ | ¬ ∃ ν ε : ℝ, ε < ν ∧ HasContMuDichotomyOn I (shiftedEvol T μ lam) μ ν ε}

lemma nonuniformDichotomySpectrum_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) :
    nonuniformDichotomySpectrum I T μ =
      {lam : ℝ | ¬ ∃ ν ε : ℝ, ε < ν ∧ HasContMuDichotomyOn I (shiftedEvol T μ lam) μ ν ε} := rfl

@[simp, grind =]
lemma mem_nonuniformDichotomySpectrum_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ}
    {lam : ℝ} :
    lam ∈ nonuniformDichotomySpectrum I T μ ↔
      ¬ ∃ ν ε : ℝ, ε < ν ∧ HasContMuDichotomyOn I (shiftedEvol T μ lam) μ ν ε := Iff.rfl

/-- Uniform Sacker–Sell $\mu$-dichotomy spectrum on $I \subseteq \mathbb{R}$: the set of spectral
parameters $\lambda \in \mathbb{R}$ for which $T_\lambda$ fails to admit a uniform
$\mu$-dichotomy. -/
def uniformDichotomySpectrum (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) : Set ℝ :=
  {lam : ℝ | ¬ HasUniformContMuDichotomyOn I (shiftedEvol T μ lam) μ}

lemma uniformDichotomySpectrum_def (I : Set ℝ) (T : ℝ → ℝ → X →L[ℝ] X) (μ : ℝ → ℝ) :
    uniformDichotomySpectrum I T μ =
      {lam : ℝ | ¬ HasUniformContMuDichotomyOn I (shiftedEvol T μ lam) μ} := rfl

@[simp, grind =]
lemma mem_uniformDichotomySpectrum_iff {I : Set ℝ} {T : ℝ → ℝ → X →L[ℝ] X} {μ : ℝ → ℝ} {lam : ℝ} :
    lam ∈ uniformDichotomySpectrum I T μ ↔
      ¬ HasUniformContMuDichotomyOn I (shiftedEvol T μ lam) μ := Iff.rfl

/-- Time-rescaling identity for `shiftedEvol` on $[0, \infty)$:
$(T_\lambda)^{\mu, \eta}(t, s) = (T^{\mu, \eta})_\lambda(t, s)$ for $t, s \ge 0$. -/
theorem shiftedEvol_rescaledHalfLine (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) (lam : ℝ) {t s : ℝ}
    (ht : 0 ≤ t) (hs : 0 ≤ s) :
    rescaledHalfLineEvol (shiftedEvol T μ lam) μ η t s =
      shiftedEvol (rescaledHalfLineEvol T μ η) η lam t s := by
  simp only [rescaledHalfLineEvol_def, shiftedEvol_def,
    halfLineGrowthInv_apply_inv hμ (hη.one_le ht),
    halfLineGrowthInv_apply_inv hμ (hη.one_le hs)]

/-- Time-rescaling identity for `shiftedEvol` on $\mathbb{R}$:
$(T_\lambda)^{\mu, \eta} = (T^{\mu, \eta})_\lambda$. -/
theorem shiftedEvol_rescaledWholeLine (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) (lam : ℝ) :
    rescaledWholeLineEvol (shiftedEvol T μ lam) μ η =
      shiftedEvol (rescaledWholeLineEvol T μ η) η lam := by
  ext t s v
  simp only [rescaledWholeLineEvol_def, shiftedEvol_def,
    wholeLineGrowthInv_apply_inv hμ (hη.pos t), wholeLineGrowthInv_apply_inv hμ (hη.pos s)]

/-- Invariance of the nonuniform Sacker–Sell dichotomy spectrum on $[0, \infty)$ under generalized
time rescaling between half-line growth rates $\mu$ and $\eta$. -/
theorem nonuniformDichotomySpectrum_Ici_eq_rescaled (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) :
    nonuniformDichotomySpectrum (Ici 0) T μ =
      nonuniformDichotomySpectrum (Ici 0) (rescaledHalfLineEvol T μ η) η := by
  ext lam
  simp only [mem_nonuniformDichotomySpectrum_iff]
  refine not_congr <| exists_congr fun ν ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  rw [hasContMuDichotomyOn_Ici_iff_rescaled hμ hη]
  exact ⟨fun ⟨N, P, h⟩ ↦ ⟨N, P, h.congr_evol fun _ ht _ hs ↦
      shiftedEvol_rescaledHalfLine T hμ hη lam ht hs⟩,
    fun ⟨N, P, h⟩ ↦ ⟨N, P, h.congr_evol fun _ ht _ hs ↦
      (shiftedEvol_rescaledHalfLine T hμ hη lam ht hs).symm⟩⟩

/-- Invariance of the nonuniform Sacker–Sell dichotomy spectrum on $\mathbb{R}$ under generalized
time rescaling between whole-line growth rates $\mu$ and $\eta$. -/
theorem nonuniformDichotomySpectrum_univ_eq_rescaled (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    nonuniformDichotomySpectrum univ T μ =
      nonuniformDichotomySpectrum univ (rescaledWholeLineEvol T μ η) η := by
  ext lam
  simp only [mem_nonuniformDichotomySpectrum_iff]
  refine not_congr <| exists_congr fun ν ↦ exists_congr fun ε ↦ and_congr_right fun _ ↦ ?_
  rw [hasContMuDichotomyOn_univ_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine T hμ hη lam]

/-- Invariance of the uniform Sacker–Sell dichotomy spectrum on $[0, \infty)$ under generalized
time rescaling between half-line growth rates $\mu$ and $\eta$. -/
theorem uniformDichotomySpectrum_Ici_eq_rescaled (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsHalfLineGrowthRate μ) (hη : IsHalfLineGrowthRate η) :
    uniformDichotomySpectrum (Ici 0) T μ =
      uniformDichotomySpectrum (Ici 0) (rescaledHalfLineEvol T μ η) η := by
  ext lam
  simp only [mem_uniformDichotomySpectrum_iff, hasUniformContMuDichotomyOn_iff]
  refine not_congr <| exists_congr fun ν ↦ ?_
  rw [hasContMuDichotomyOn_Ici_iff_rescaled hμ hη]
  exact ⟨fun ⟨N, P, h⟩ ↦ ⟨N, P, h.congr_evol fun _ ht _ hs ↦
      shiftedEvol_rescaledHalfLine T hμ hη lam ht hs⟩,
    fun ⟨N, P, h⟩ ↦ ⟨N, P, h.congr_evol fun _ ht _ hs ↦
      (shiftedEvol_rescaledHalfLine T hμ hη lam ht hs).symm⟩⟩

/-- Invariance of the uniform Sacker–Sell dichotomy spectrum on $\mathbb{R}$ under generalized
time rescaling between whole-line growth rates $\mu$ and $\eta$. -/
theorem uniformDichotomySpectrum_univ_eq_rescaled (T : ℝ → ℝ → X →L[ℝ] X) {μ η : ℝ → ℝ}
    (hμ : IsWholeLineGrowthRate μ) (hη : IsWholeLineGrowthRate η) :
    uniformDichotomySpectrum univ T μ =
      uniformDichotomySpectrum univ (rescaledWholeLineEvol T μ η) η := by
  ext lam
  simp only [mem_uniformDichotomySpectrum_iff, hasUniformContMuDichotomyOn_iff]
  refine not_congr <| exists_congr fun ν ↦ ?_
  rw [hasContMuDichotomyOn_univ_iff_rescaled hμ hη, shiftedEvol_rescaledWholeLine T hμ hη lam]

end Spectrum

/-! ### 6. Non-vacuity and separation witnesses on `[Nontrivial]` carriers -/

section NonVacuityWitnesses

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Exponential contraction evolution family $T(t, s) = e^{-(t - s)} \mathrm{Id}$ on $X$. -/
noncomputable def expContractionEvol (t s : ℝ) : X →L[ℝ] X :=
  Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ X

lemma expContractionEvol_def (t s : ℝ) :
    (expContractionEvol t s : X →L[ℝ] X) = Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ X := rfl

@[simp, grind =]
lemma expContractionEvol_apply (t s : ℝ) (v : X) :
    expContractionEvol t s v = Real.exp (-(t - s)) • v := rfl

/-- `expContractionEvol` is a continuous-time evolution family on $\mathbb{R}$. -/
theorem isWholeLineEvolutionFamily_expContractionEvol :
    IsWholeLineEvolutionFamily (expContractionEvol (X := X)) := by
  refine ⟨fun t _ ↦ by simp [expContractionEvol_def], fun t _ s _ r _ _ _ ↦ ?_, fun s _ v ↦ ?_⟩
  · ext v
    simp only [ContinuousLinearMap.comp_apply, expContractionEvol_apply, smul_smul, ← Real.exp_add]
    congr 2; ring
  · exact ((Real.continuous_exp.comp (continuous_id.sub continuous_const).neg).smul
      continuous_const).continuousOn

/-- Positive `[Nontrivial]` witness: `expContractionEvol` on any nontrivial normed space admits a
uniform exponential dichotomy on $\mathbb{R}$ with $P(t) = \mathrm{Id}$, $\nu = 1$,
$\varepsilon = 0$, and $N = 1$. -/
theorem hasContMuDichotomyOnWith_expContractionEvol :
    HasContMuDichotomyOnWith univ (expContractionEvol (X := X))
      (fun _ ↦ ContinuousLinearMap.id ℝ X) Real.exp 1 0 1 := by
  have hidem : IsIdempotentElem (ContinuousLinearMap.id ℝ X) := ContinuousLinearMap.id_comp _
  refine ⟨zero_lt_one, le_rfl, le_rfl, fun _ _ ↦ hidem,
    fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
    fun t _ s _ _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ ?_⟩,
    fun t _ s _ _ ↦ ?_, fun t _ s _ _ ↦ ?_⟩
  · have hv0 : (v : X) = 0 := by simpa using v.2
    change (v : X) = expContractionEvol t s (v : X)
    rw [expContractionEvol_apply, hv0, smul_zero]
  · rw [ContinuousLinearMap.comp_id, expContractionEvol_def, norm_smul, Real.norm_of_nonneg
      (Real.exp_nonneg _), Real.rpow_zero, mul_one, one_mul, ← Real.exp_sub,
      ← Real.exp_mul, mul_neg_one]
    exact mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le
  · rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity

/-- Positive `[Nontrivial]` existential witness for `HasContMuDichotomyOn` and
`IsWholeLineEvolutionFamily` on $\mathbb{R}$. -/
theorem exists_nontrivial_hasContMuDichotomyOn_univ :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : Nontrivial E)
      (T : ℝ → ℝ → E →L[ℝ] E),
      IsWholeLineEvolutionFamily T ∧ HasUniformContMuDichotomyOn univ T Real.exp :=
  ⟨ℝ, inferInstance, inferInstance, inferInstance, expContractionEvol,
    isWholeLineEvolutionFamily_expContractionEvol,
    ⟨1, 1, fun _ ↦ ContinuousLinearMap.id ℝ ℝ, hasContMuDichotomyOnWith_expContractionEvol⟩⟩

/-- Negative `[Nontrivial]` witness: on any nontrivial normed space $X$, the identity evolution
family $T(t, s) = \mathrm{Id}$ is a whole-line evolution family that fails to admit a nonuniform
exponential dichotomy with $\varepsilon < \nu$ on $[0, \infty)$ (hence $0$ lies in its nonuniform
and uniform dichotomy spectra). -/
theorem not_hasContMuDichotomyOn_id_of_lt [Nontrivial X] {ν ε : ℝ} (hlt : ε < ν) :
    ¬ HasContMuDichotomyOn (Ici 0) (fun _ _ ↦ ContinuousLinearMap.id ℝ X) Real.exp ν ε := by
  rintro ⟨N, P, hν, -, -, hidem, hcomm, -, hfwd, hbwd⟩
  have hP_const : ∀ t ≥ 0, P t = P 0 := fun t ht ↦ by
    simpa only [ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_id] using
      (hcomm t ht 0 le_rfl ht).symm
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  by_cases hPv : P 0 v = 0
  · have hback0 : ∀ s ≥ 0, contEvolBack (fun _ _ ↦ ContinuousLinearMap.id ℝ X) P 0 s =
        ContinuousLinearMap.id ℝ X - P 0 := fun s hs ↦ by
      have hker : RestrictsToKerEquiv (ContinuousLinearMap.id ℝ X) (P 0) (P s) := by
        rw [hP_const s hs]; exact restrictsToKerEquiv_id (P 0)
      ext x; symm
      exact eq_contEvolBack_of_mem_ker (hidem s hs) hker
        (sub_idempotent_mem_ker (hidem 0 le_rfl) x) (by simp [hP_const s hs])
    have hbound : ∀ s ≥ 0, ‖v‖ ≤ N * Real.exp ((ε - ν) * s) * ‖v‖ := fun s hs ↦ by
      have hb := hbwd 0 le_rfl s hs hs
      rw [hback0 s hs, hP_const s hs] at hb
      have hle := ContinuousLinearMap.le_opNorm
        ((ContinuousLinearMap.id ℝ X - P 0).comp (ContinuousLinearMap.id ℝ X - P 0)) v
      simp only [ContinuousLinearMap.comp_apply, sub_apply,
        ContinuousLinearMap.id_apply, hPv, sub_zero] at hle
      have hrhs : N * (Real.exp s / Real.exp 0) ^ (-ν) *
          (max (Real.exp s) (Real.exp s)⁻¹) ^ ε =
          N * Real.exp ((ε - ν) * s) := by
        rw [Real.exp_zero, div_one, ← Real.exp_mul, max_exp_inv_exp_rpow, abs_of_nonneg hs,
          mul_assoc, ← Real.exp_add]
        congr 2; ring
      rw [hrhs] at hb
      exact hle.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg v))
    have hlim : Tendsto (fun s : ℝ ↦ N * Real.exp ((ε - ν) * s) * ‖v‖) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (sub_neg.mpr hlt) tendsto_id)).const_mul N).mul_const ‖v‖
    have hle0 : ‖v‖ ≤ 0 :=
      ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun s hs ↦ hbound s hs)
    linarith [norm_pos_iff.mpr hv]
  · have hbound : ∀ t ≥ 0, ‖P 0 v‖ ≤ N * Real.exp (-ν * t) * ‖v‖ := fun t ht ↦ by
      have hf := hfwd t ht 0 le_rfl ht
      rw [ContinuousLinearMap.id_comp, Real.exp_zero, div_one, inv_one, max_self, Real.one_rpow,
        mul_one, ← Real.exp_mul, mul_comm t (-ν)] at hf
      exact (ContinuousLinearMap.le_opNorm (P 0) v).trans
        (mul_le_mul_of_nonneg_right hf (norm_nonneg v))
    have hlim : Tendsto (fun t : ℝ ↦ N * Real.exp (-ν * t) * ‖v‖) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hν) tendsto_id)).const_mul N).mul_const ‖v‖
    have hle0 : ‖P 0 v‖ ≤ 0 :=
      ge_of_tendsto hlim ((eventually_ge_atTop 0).mono fun t ht ↦ hbound t ht)
    linarith [norm_pos_iff.mpr hPv]

/-- Strictly nonuniform whole-line witness ($\varepsilon = 1 > 0$):
$T(t, s) = e^{-2(t - s) + |s|\sin^2 s - |t|\sin^2 t}\,\mathrm{Id}$ on $\mathbb{R}$. -/
theorem exists_hasContMuDichotomyOn_univ_pos_eps :
    ∃ T : ℝ → ℝ → X →L[ℝ] X,
      IsWholeLineEvolutionFamily T ∧ HasContMuDichotomyOn univ T Real.exp 2 1 := by
  let T : ℝ → ℝ → X →L[ℝ] X := fun t s ↦
    Real.exp (-2 * (t - s) + (|s| * Real.sin s ^ 2 - |t| * Real.sin t ^ 2)) •
      ContinuousLinearMap.id ℝ X
  refine ⟨T, ⟨fun t _ ↦ by simp [T], fun t _ s _ r _ _ _ ↦ by
      ext v; simp only [T, ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_smul, ← Real.exp_add]; congr 2; ring,
    fun s _ v ↦ (Continuous.smul (by fun_prop) continuous_const).continuousOn⟩,
    1, fun _ ↦ ContinuousLinearMap.id ℝ X, by norm_num, by norm_num, le_rfl,
    fun _ _ ↦ ContinuousLinearMap.id_comp _, fun _ _ _ _ _ ↦ by simp,
    fun t _ s _ _ ↦ ⟨ContinuousLinearEquiv.refl ℝ _, fun v ↦ by
      have hv : (v : X) = 0 := by simpa using v.2
      change (v : X) = T t s (v : X); simp [T, hv]⟩, fun t _ s _ _ ↦ ?_,
    fun _ _ _ _ _ ↦ by rw [sub_self, ContinuousLinearMap.comp_zero, norm_zero]; positivity⟩
  rw [ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), one_mul,
    ← Real.exp_sub, ← Real.exp_mul, max_exp_inv_exp_rpow, ← Real.exp_add]
  exact (mul_le_of_le_one_right (Real.exp_nonneg _) ContinuousLinearMap.norm_id_le).trans
    (Real.exp_le_exp.mpr <| by
      linarith [mul_nonneg (abs_nonneg t) (sq_nonneg (Real.sin t)),
        mul_le_of_le_one_right (abs_nonneg s) (Real.sin_sq_le_one s)])

end NonVacuityWitnesses

end Dynamics
