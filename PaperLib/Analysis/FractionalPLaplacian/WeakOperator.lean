module

public import PaperLib.Analysis.PDE.NonlocalPorousMedium.PowerNonlinearity
public import PaperLib.Analysis.Sobolev.GagliardoWsp

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Regional-Complement Fractional `p`-Laplacian Operator, Pairing, and Energy Monotonicity

Weak operator foundations for the regional-complement fractional `p`-Laplacian `(-Δ)_p^s` in
`W_0^{s,p}(Ω)` (`1 < p < ∞`, `0 < s < 1`) on finite-dimensional real inner product spaces `E`
equipped with Lebesgue volume `volume` (`n = Module.finrank ℝ E`), proved under standard Lean
axioms.

## Main declarations

* `MeasureTheory.nonlocalComplement`, `MeasureTheory.mem_nonlocalComplement`,
  `MeasureTheory.measurableSet_nonlocalComplement`,
  `MeasureTheory.setIntegral_nonlocalComplement_eq_integral`: nonlocal interaction domain
  `𝒞_Ω = (E × E) \ (Ωᶜ × Ωᶜ)` and whole-space integral reduction for `Ωᶜ`-vanishing pairs.
* `MeasureTheory.fracPDiffQuot`, `MeasureTheory.fracPLaplaceIntegrand`,
  `MeasureTheory.fracPLaplaceIntegrand_eq_porosityPhi`,
  `MeasureTheory.fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot`,
  `MeasureTheory.setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral`: symmetric
  fractional `(s, p)` difference quotient and weak `(-Δ)_p^s` pairing kernel.
* `MeasureTheory.gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot`,
  `MeasureTheory.memLp_fracPDiffQuot_iff`, `MeasureTheory.eLpNorm_fracPDiffQuot_toReal`,
  `MeasureTheory.integrable_fracPLaplaceIntegrand`,
  `MeasureTheory.integral_abs_fracPLaplaceIntegrand_le`,
  `MeasureTheory.abs_setIntegral_fracPLaplaceIntegrand_le`,
  `MeasureTheory.integral_fracPLaplaceIntegrand_self`: `L^p(E × E)` Gagliardo seminorm
  identification and Hölder integrability/pairing bounds.
* `MeasureTheory.memWspZero_aemeasurable`, `MeasureTheory.memWspZero_congr_ae`,
  `MeasureTheory.IsWeakFracPLaplaceSol`, `MeasureTheory.isWeakFracPLaplaceSol_iff`,
  `MeasureTheory.IsWeakFracPLaplaceSol.integral_eq`,
  `MeasureTheory.IsWeakFracPLaplaceSol.congr_ae`, `MeasureTheory.isWeakFracPLaplaceSol_zero`,
  `MeasureTheory.IsWeakFracPLaplaceSol.neg`: weak Dirichlet solution predicate and invariance.
* `MeasureTheory.hasDerivAt_lp_norm_rpow_div`,
  `MeasureTheory.fracPDiffQuot_rpow_div_add_fracPLaplaceIntegrand_sub_le`,
  `MeasureTheory.fracPLaplaceIntegrand_sub_posPart_nonneg`,
  `MeasureTheory.fracPLaplaceIntegrand_sub_posPart_eq_zero_iff`: Gateaux differentiability of the
  `L^p` energy, pointwise Young convexity, and strict two-point monotonicity on positive parts.
-/

public section

noncomputable section

namespace MeasureTheory

open Bornology Filter Function Metric Module PaperLib Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Nonlocal Complement Domain -/

section NonlocalComplementSet

variable {E : Type*}

/-- The nonlocal interaction domain `(Set.univ ×ˢ Set.univ) \ (Ωᶜ ×ˢ Ωᶜ)` on `E × E`, consisting
of pairs `(x, y)` with `x ∈ Ω` or `y ∈ Ω`. -/
def nonlocalComplement (Ω : Set E) : Set (E × E) := (Set.univ ×ˢ Set.univ) \ (Ωᶜ ×ˢ Ωᶜ)

/-- Definitional unfolding of `MeasureTheory.nonlocalComplement`. -/
theorem nonlocalComplement_def (Ω : Set E) :
    nonlocalComplement Ω = (Set.univ ×ˢ Set.univ) \ (Ωᶜ ×ˢ Ωᶜ) := by rfl

/-- Membership characterization `z ∈ nonlocalComplement Ω ↔ z.1 ∈ Ω ∨ z.2 ∈ Ω`. -/
@[simp, grind =]
theorem mem_nonlocalComplement {Ω : Set E} {z : E × E} :
    z ∈ nonlocalComplement Ω ↔ z.1 ∈ Ω ∨ z.2 ∈ Ω := by
  rw [nonlocalComplement_def]
  simp only [Set.mem_sdiff, mem_prod, mem_univ, mem_compl_iff]
  tauto

/-- `nonlocalComplement` of the whole space is `Set.univ`. -/
@[simp] theorem nonlocalComplement_univ : nonlocalComplement (Set.univ : Set E) = Set.univ := by
  ext z; simp

/-- `nonlocalComplement` of the empty set is `∅`. -/
@[simp] theorem nonlocalComplement_empty : nonlocalComplement (∅ : Set E) = ∅ := by ext z; simp

/-- Symmetry of `nonlocalComplement Ω` under `Prod.swap`. -/
@[grind =]
theorem swap_mem_nonlocalComplement {Ω : Set E} {z : E × E} :
    z.swap ∈ nonlocalComplement Ω ↔ z ∈ nonlocalComplement Ω := by
  rw [mem_nonlocalComplement, mem_nonlocalComplement]; exact or_comm

/-- Preimage invariance of `nonlocalComplement Ω` under `Prod.swap`. -/
@[simp] theorem preimage_swap_nonlocalComplement (Ω : Set E) :
    Prod.swap ⁻¹' nonlocalComplement Ω = nonlocalComplement Ω := by
  ext z; simp [or_comm]

/-- Image invariance of `nonlocalComplement Ω` under `Prod.swap`. -/
@[simp] theorem image_swap_nonlocalComplement (Ω : Set E) :
    Prod.swap '' nonlocalComplement Ω = nonlocalComplement Ω := by
  ext ⟨x, y⟩; simp [Prod.swap, eq_comm, or_comm]

/-- Measurability of `nonlocalComplement Ω` for measurable `Ω`. -/
theorem measurableSet_nonlocalComplement [MeasurableSpace E] {Ω : Set E}
    (hΩ : MeasurableSet Ω) : MeasurableSet (nonlocalComplement Ω) :=
  (MeasurableSet.univ.prod MeasurableSet.univ).diff (hΩ.compl.prod hΩ.compl)

end NonlocalComplementSet

section NonlocalComplementIntegral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem volume_qmp_fst : MeasureTheory.QuasiMeasurePreserving Prod.fst
    ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) :=
  Measure.quasiMeasurePreserving_fst

private theorem volume_qmp_snd : MeasureTheory.QuasiMeasurePreserving Prod.snd
    ((volume : Measure E).prod (volume : Measure E)) (volume : Measure E) :=
  Measure.quasiMeasurePreserving_snd

/-- If `u, v : E → ℝ` vanish `volume.restrict Ωᶜ`-a.e. and `F` vanishes when `u` and `v` vanish
at both coordinates, integrating `F` over `nonlocalComplement Ω` equals integrating over
`E × E`. -/
theorem setIntegral_nonlocalComplement_eq_integral {Ω : Set E} {u v : E → ℝ} {F : E × E → ℝ}
    (hu : ∀ᵐ x ∂volume.restrict Ωᶜ, u x = 0) (hv : ∀ᵐ x ∂volume.restrict Ωᶜ, v x = 0)
    (hF : ∀ z : E × E, u z.1 = 0 → u z.2 = 0 → v z.1 = 0 → v z.2 = 0 → F z = 0) :
    ∫ z in nonlocalComplement Ω, F z ∂(volume.prod volume) =
      ∫ z, F z ∂(volume.prod volume) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(volume_qmp_fst (E := E)).ae (ae_imp_of_ae_restrict hu),
    (volume_qmp_snd (E := E)).ae (ae_imp_of_ae_restrict hu),
    (volume_qmp_fst (E := E)).ae (ae_imp_of_ae_restrict hv),
    (volume_qmp_snd (E := E)).ae (ae_imp_of_ae_restrict hv)] with z hu1 hu2 hv1 hv2 hz
  rw [mem_nonlocalComplement, not_or] at hz
  exact hF z (hu1 hz.1) (hu2 hz.2) (hv1 hz.1) (hv2 hz.2)

end NonlocalComplementIntegral

/-! ### 2. Fractional `p`-Laplacian Integrand, Difference Quotient, and Hölder Pairing -/

section PointwiseIntegrand

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric fractional `(s, p)` difference quotient
`(u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) + p * s) / p)` on `E × E`. -/
def fracPDiffQuot (p s : ℝ) (u : E → ℝ) (z : E × E) : ℝ :=
  (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) + p * s) / p)

/-- Definitional unfolding of `MeasureTheory.fracPDiffQuot`. -/
theorem fracPDiffQuot_def (p s : ℝ) (u : E → ℝ) (z : E × E) :
    fracPDiffQuot p s u z =
      (u z.1 - u z.2) / ‖z.1 - z.2‖ ^ (((Module.finrank ℝ E : ℝ) + p * s) / p) := by rfl

/-- Pointwise evaluation of `MeasureTheory.fracPDiffQuot` on pairs. -/
@[simp, grind =]
theorem fracPDiffQuot_apply (p s : ℝ) (u : E → ℝ) (x y : E) :
    fracPDiffQuot p s u (x, y) =
      (u x - u y) / ‖x - y‖ ^ (((Module.finrank ℝ E : ℝ) + p * s) / p) := by rfl

/-- `fracPDiffQuot` of the zero function vanishes identically. -/
@[simp] theorem fracPDiffQuot_zero (p s : ℝ) (z : E × E) :
    fracPDiffQuot p s (0 : E → ℝ) z = 0 := by
  simp [fracPDiffQuot_def]

/-- Additivity of `MeasureTheory.fracPDiffQuot` in the function argument. -/
theorem fracPDiffQuot_add (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    fracPDiffQuot p s (u + v) z = fracPDiffQuot p s u z + fracPDiffQuot p s v z := by
  simp only [fracPDiffQuot_def, Pi.add_apply]; ring

/-- Subtraction compatibility of `MeasureTheory.fracPDiffQuot` in the function argument. -/
theorem fracPDiffQuot_sub (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    fracPDiffQuot p s (u - v) z = fracPDiffQuot p s u z - fracPDiffQuot p s v z := by
  simp only [fracPDiffQuot_def, Pi.sub_apply]; ring

/-- Real scalar homogeneity of `MeasureTheory.fracPDiffQuot` in the function argument. -/
theorem fracPDiffQuot_smul (p s c : ℝ) (u : E → ℝ) (z : E × E) :
    fracPDiffQuot p s (c • u) z = c * fracPDiffQuot p s u z := by
  simp only [fracPDiffQuot_def, Pi.smul_apply, smul_eq_mul]; ring

/-- Pointwise kernel integrand of the weak fractional `p`-Laplacian pairing:
`|u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2) * (v z.1 - v z.2) / ‖z.1 - z.2‖ ^ (n + p * s)`. -/
def fracPLaplaceIntegrand (p s : ℝ) (u v : E → ℝ) (z : E × E) : ℝ :=
  |u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2) * (v z.1 - v z.2) /
    ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s)

/-- Definitional unfolding of `MeasureTheory.fracPLaplaceIntegrand`. -/
theorem fracPLaplaceIntegrand_def (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u v z =
      |u z.1 - u z.2| ^ (p - 2) * (u z.1 - u z.2) * (v z.1 - v z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) := by rfl

/-- `fracPLaplaceIntegrand` vanishes when the first function argument is `0`. -/
@[simp] theorem fracPLaplaceIntegrand_zero_left (p s : ℝ) (v : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s 0 v z = 0 := by
  simp [fracPLaplaceIntegrand_def]

/-- `fracPLaplaceIntegrand` vanishes when the second function argument is `0`. -/
@[simp] theorem fracPLaplaceIntegrand_zero_right (p s : ℝ) (u : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u 0 z = 0 := by
  simp [fracPLaplaceIntegrand_def]

/-- Representation of `MeasureTheory.fracPLaplaceIntegrand` via
`PaperLib.PDE.porosityPhi (p - 1)`. -/
theorem fracPLaplaceIntegrand_eq_porosityPhi (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u v z =
      PDE.porosityPhi (p - 1) (u z.1 - u z.2) * (v z.1 - v z.2) /
        ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) := by
  rw [fracPLaplaceIntegrand_def, PDE.porosityPhi_def, show p - 1 - 1 = p - 2 by ring]

/-- Coordinate swap invariance of `MeasureTheory.fracPLaplaceIntegrand`. -/
@[simp] theorem fracPLaplaceIntegrand_swap (p s : ℝ) (u v : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u v z.swap = fracPLaplaceIntegrand p s u v z := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_eq_porosityPhi]
  simp only [Prod.fst_swap, Prod.snd_swap, show u z.2 - u z.1 = -(u z.1 - u z.2) by ring,
    show v z.2 - v z.1 = -(v z.1 - v z.2) by ring, PDE.porosityPhi_neg, neg_mul_neg,
    norm_sub_rev]

/-- Factorization of `fracPLaplaceIntegrand` into `PDE.porosityPhi (p - 1) (fracPDiffQuot p s u z)`
times `fracPDiffQuot p s v z` for `1 < p`. -/
theorem fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u v : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u v z =
      PDE.porosityPhi (p - 1) (fracPDiffQuot p s u z) * fracPDiffQuot p s v z := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hz : z.1 = z.2
  · simp [fracPLaplaceIntegrand_def, fracPDiffQuot_def, hz]
  · set r : ℝ := ‖z.1 - z.2‖
    have hr : 0 < r := norm_sub_pos_iff.mpr hz
    set β : ℝ := (Module.finrank ℝ E : ℝ) + p * s
    set c : ℝ := (r ^ (β / p))⁻¹
    have hc : 0 < c := inv_pos.mpr (Real.rpow_pos_of_pos hr _)
    have hpow : c ^ (p - 1) * c = (r ^ β)⁻¹ := by
      rw [← Real.rpow_add_one hc.ne', sub_add_cancel, Real.inv_rpow (Real.rpow_nonneg hr.le _),
        ← Real.rpow_mul hr.le, div_mul_cancel₀ β hp0.ne']
    rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPDiffQuot_def, fracPDiffQuot_def,
      div_eq_mul_inv (u z.1 - u z.2), div_eq_mul_inv (v z.1 - v z.2),
      PDE.porosityPhi_mul, PDE.porosityPhi_eq_rpow_of_pos hc, div_eq_mul_inv, ← hpow]
    ring

private theorem enorm_fracPDiffQuot_rpow {p : ℝ} (hp : 0 < p) (s : ℝ) (u : E → ℝ) (z : E × E) :
    ‖fracPDiffQuot p s u z‖ₑ ^ p =
      ‖u z.1 - u z.2‖ₑ ^ p / ‖z.1 - z.2‖ₑ ^ ((Module.finrank ℝ E : ℝ) + p * s) := by
  by_cases hz : z.1 = z.2
  · simp [fracPDiffQuot_def, hz, ENNReal.zero_rpow_of_pos hp]
  · set r : ℝ := ‖z.1 - z.2‖
    have hr : 0 < r := norm_sub_pos_iff.mpr hz
    set β : ℝ := (Module.finrank ℝ E : ℝ) + p * s
    have hrβ : 0 < r ^ (β / p) := Real.rpow_pos_of_pos hr _
    have hreal : ‖fracPDiffQuot p s u z‖ ^ p = |u z.1 - u z.2| ^ p / r ^ β := by
      rw [fracPDiffQuot_def, norm_div, Real.norm_eq_abs, Real.norm_of_nonneg hrβ.le,
        Real.div_rpow (abs_nonneg _) hrβ.le, ← Real.rpow_mul hr.le, div_mul_cancel₀ β hp.ne']
    rw [← ofReal_norm (fracPDiffQuot p s u z), ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
      hreal, ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hr β),
      ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le, ← Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_rpow_of_pos hr, ofReal_norm]

private theorem porosityPhi_sub_one_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    PDE.porosityPhi (p - 1) t * t = |t| ^ p := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · rw [PDE.porosityPhi_eq_neg_rpow_of_nonpos (sub_pos.mpr hp) ht.le, abs_of_neg ht]
    calc -((-t) ^ (p - 1)) * t = (-t) ^ (p - 1) * (-t) := by ring
      _ = (-t) ^ p := by rw [← Real.rpow_add_one (neg_pos.mpr ht).ne', sub_add_cancel]
  · simp [Real.zero_rpow (zero_lt_one.trans hp).ne']
  · rw [PDE.porosityPhi_eq_rpow_of_pos ht, abs_of_pos ht, ← Real.rpow_add_one ht.ne',
      sub_add_cancel]

/-- Pointwise diagonal identity `fracPLaplaceIntegrand p s u u z = |fracPDiffQuot p s u z| ^ p`
for `1 < p`. -/
theorem fracPLaplaceIntegrand_self_eq_abs_fracPDiffQuot_rpow {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u u z = |fracPDiffQuot p s u z| ^ p := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s u u z,
    porosityPhi_sub_one_mul_self hp]

/-- Pointwise diagonal kernel formula
`fracPLaplaceIntegrand p s u u z = |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ (n + p * s)`
for `1 < p`. -/
theorem fracPLaplaceIntegrand_self_eq_rpow_div {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u : E → ℝ) (z : E × E) :
    fracPLaplaceIntegrand p s u u z =
      |u z.1 - u z.2| ^ p / ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi p s u u z, porosityPhi_sub_one_mul_self hp]

end PointwiseIntegrand

section PairingAndHolder

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `v` vanishes `volume.restrict Ωᶜ`-a.e., integrating `fracPLaplaceIntegrand` over
`nonlocalComplement Ω` agrees with integrating over `E × E`. -/
theorem setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral (p s : ℝ) (Ω : Set E)
    (u : E → ℝ) {v : E → ℝ} (hv : ∀ᵐ x ∂volume.restrict Ωᶜ, v x = 0) :
    ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
      ∫ z, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [(volume_qmp_fst (E := E)).ae (ae_imp_of_ae_restrict hv),
    (volume_qmp_snd (E := E)).ae (ae_imp_of_ae_restrict hv)] with z hv1 hv2 hz
  rw [mem_nonlocalComplement, not_or] at hz
  simp [fracPLaplaceIntegrand_def, hv1 hz.1, hv2 hz.2]

/-- If `u : E → ℝ` is `volume`-a.e. measurable, `fracPDiffQuot p s u` is `volume.prod volume`-a.e.
measurable. -/
theorem aemeasurable_fracPDiffQuot (p s : ℝ) {u : E → ℝ} (hu : AEMeasurable u volume) :
    AEMeasurable (fracPDiffQuot p s u) (volume.prod volume) :=
  ((hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).sub
    (hu.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)).div
    (((measurable_fst.sub measurable_snd).norm).pow_const _).aemeasurable

/-- `volume`-a.e. congruence of functions implies `volume.prod volume`-a.e. congruence of
`fracPDiffQuot`. -/
theorem fracPDiffQuot_congr_ae {p s : ℝ} {u v : E → ℝ} (h : u =ᵐ[volume] v) :
    fracPDiffQuot p s u =ᵐ[volume.prod volume] fracPDiffQuot p s v := by
  filter_upwards [(volume_qmp_fst (E := E)).ae_eq_comp h,
    (volume_qmp_snd (E := E)).ae_eq_comp h] with z hz1 hz2
  simp only [fracPDiffQuot_def, Function.comp_apply] at hz1 hz2 ⊢; rw [hz1, hz2]

/-- Whole-space Gagliardo energy as the `L^p(E × E)` `lintegral` of `fracPDiffQuot` for `0 < p`. -/
theorem gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot {p : ℝ} (hp : 0 < p) (s : ℝ) {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    gagliardoEnergy p s Set.univ u =
      ∫⁻ z : E × E, ‖fracPDiffQuot p s u z‖ₑ ^ p ∂(volume.prod volume) := by
  rw [lintegral_prod _ ((aemeasurable_fracPDiffQuot p s hu).eNorm.pow_const p),
    gagliardoEnergy_def, Measure.restrict_univ]
  exact lintegral_congr fun x ↦ lintegral_congr fun y ↦
    (enorm_fracPDiffQuot_rpow hp s u (x, y)).symm

/-- For `0 < p` and a.e.-measurable `u`, `gagliardoEnergy p s Set.univ u ≠ ⊤` is equivalent to
`MemLp (fracPDiffQuot p s u) (ENNReal.ofReal p) (volume.prod volume)`. -/
theorem memLp_fracPDiffQuot_iff {p : ℝ} (hp : 0 < p) (s : ℝ) {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    MemLp (fracPDiffQuot p s u) (ENNReal.ofReal p) (volume.prod volume) ↔
      gagliardoEnergy p s Set.univ u ≠ ⊤ := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hsm := (aemeasurable_fracPDiffQuot p s hu).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hsm,
    ENNReal.toReal_ofReal hp.le, ← gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp s hu]
  refine ⟨fun hlt htop ↦ ?_, ENNReal.rpow_lt_top_of_nonneg (by positivity)⟩
  rw [htop, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp)] at hlt
  exact lt_irrefl ⊤ hlt

/-- The `L^p(E × E)` norm of `fracPDiffQuot p s u` equals `gagliardoSeminorm p s Set.univ u`. -/
theorem eLpNorm_fracPDiffQuot_toReal {p : ℝ} (hp : 0 < p) (s : ℝ) {u : E → ℝ}
    (hu : AEMeasurable u volume) :
    (eLpNorm (fracPDiffQuot p s u) (ENNReal.ofReal p) (volume.prod volume)).toReal =
      gagliardoSeminorm p s Set.univ u := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hsm := (aemeasurable_fracPDiffQuot p s hu).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hsm,
    ENNReal.toReal_ofReal hp.le, ← gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp s hu,
    ← ENNReal.toReal_rpow, gagliardoSeminorm_def]

private theorem memLp_porosityPhi_conjExponent {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) {D : α → ℝ} (hD : MemLp D (ENNReal.ofReal p) μ) :
    MemLp (fun z ↦ PDE.porosityPhi (p - 1) (D z))
        (ENNReal.conjExponent (ENNReal.ofReal p)) μ ∧
      (eLpNorm (fun z ↦ PDE.porosityPhi (p - 1) (D z))
          (ENNReal.conjExponent (ENNReal.ofReal p)) μ).toReal =
        (eLpNorm D (ENNReal.ofReal p) μ).toReal ^ (p - 1) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  set q' : ℝ≥0∞ := ENNReal.conjExponent q
  have hq1 : 1 < q := by rwa [ENNReal.one_lt_ofReal]
  have hFact_q : Fact (1 ≤ q) := ⟨hq1.le⟩
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : q.toReal = p := ENNReal.toReal_ofReal hp0.le
  have hq'0 : q' ≠ 0 := ENNReal.HolderConjugate.ne_zero q' q
  have hq'_top : q' ≠ ∞ := ((ENNReal.HolderConjugate.lt_top_iff_one_lt q' q).mpr hq1).ne
  have hq'_real : q'.toReal = p / (p - 1) := by
    have hc := (ENNReal.HolderConjugate.toReal (p := q) (q := q') (by rwa [hq_real])).conjugate_eq
    rwa [hq_real] at hc
  have hsm : AEStronglyMeasurable (fun z ↦ PDE.porosityPhi (p - 1) (D z)) μ :=
    (PDE.continuous_porosityPhi (sub_pos.mpr hp)).comp_aestronglyMeasurable hD.aestronglyMeasurable
  have hlint_eq : ∫⁻ z, ‖PDE.porosityPhi (p - 1) (D z)‖ₑ ^ q'.toReal ∂μ =
      ∫⁻ z, ‖D z‖ₑ ^ q.toReal ∂μ := by
    rw [hq_real]
    exact lintegral_congr fun z ↦ by
      rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs,
        PDE.abs_porosityPhi (sub_pos.mpr hp),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) ENNReal.toReal_nonneg,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, hq'_real,
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ (sub_pos.mpr hp).ne']
  have hmem : MemLp (fun z ↦ PDE.porosityPhi (p - 1) (D z)) q' μ := by
    rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 hq'_top hsm, hlint_eq]
    have hD_lt := hD.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hD.aestronglyMeasurable] at hD_lt
    refine ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr ENNReal.toReal_nonneg) fun htop ↦ ?_
    rw [htop, ENNReal.top_rpow_of_pos (by rw [hq_real]; positivity)] at hD_lt
    exact lt_irrefl ⊤ hD_lt
  refine ⟨hmem, ?_⟩
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 hq'_top hsm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hD.aestronglyMeasurable, hlint_eq,
    ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow, hq'_real, hq_real,
    ← Real.rpow_mul ENNReal.toReal_nonneg]
  congr 1; field_simp [hp0.ne', (sub_pos.mpr hp).ne']

/-- **Hölder integrability of `fracPLaplaceIntegrand` on `E × E`** (`1 < p`). -/
theorem integrable_fracPLaplaceIntegrand {p s : ℝ} (hp : 1 < p) {u v : E → ℝ}
    (hu_m : AEMeasurable u volume) (hv_m : AEMeasurable v volume)
    (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤) (hv_g : gagliardoEnergy p s Set.univ v ≠ ⊤) :
    Integrable (fracPLaplaceIntegrand p s u v) (volume.prod volume) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hFact_p : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  exact ((memLp_porosityPhi_conjExponent hp ((memLp_fracPDiffQuot_iff hp0 s hu_m).mpr hu_g)).1
    |>.integrable_mul ((memLp_fracPDiffQuot_iff hp0 s hv_m).mpr hv_g)).congr
    (Filter.Eventually.of_forall fun z ↦
      (fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s u v z).symm)

/-- **`L¹(E × E)` Hölder bound for `fracPLaplaceIntegrand`** (`1 < p`). -/
theorem integral_abs_fracPLaplaceIntegrand_le {p s : ℝ} (hp : 1 < p) {u v : E → ℝ}
    (hu_m : AEMeasurable u volume) (hv_m : AEMeasurable v volume)
    (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤) (hv_g : gagliardoEnergy p s Set.univ v ≠ ⊤) :
    ∫ z, |fracPLaplaceIntegrand p s u v z| ∂(volume.prod volume) ≤
      (gagliardoSeminorm p s Set.univ u) ^ (p - 1) * gagliardoSeminorm p s Set.univ v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hFact_q : Fact (1 ≤ q) :=
    ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.le⟩
  have hDu := (memLp_fracPDiffQuot_iff hp0 s hu_m).mpr hu_g
  have hDv := (memLp_fracPDiffQuot_iff hp0 s hv_m).mpr hv_g
  obtain ⟨hphi, hphi_norm⟩ := memLp_porosityPhi_conjExponent hp hDu
  have hint := integrable_fracPLaplaceIntegrand hp hu_m hv_m hu_g hv_g
  have heLp : eLpNorm (fracPLaplaceIntegrand p s u v) 1 (volume.prod volume) ≤
      eLpNorm (fun z ↦ PDE.porosityPhi (p - 1) (fracPDiffQuot p s u z))
        q.conjExponent (volume.prod volume) *
        eLpNorm (fracPDiffQuot p s v) q (volume.prod volume) := by
    rw [show fracPLaplaceIntegrand p s u v =
      ((fun z ↦ PDE.porosityPhi (p - 1) (fracPDiffQuot p s u z)) • fracPDiffQuot p s v) from
      funext fun z ↦ fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s u v z]
    exact eLpNorm_smul_le_mul_eLpNorm_of_pos (p := q.conjExponent) (q := q) zero_lt_one
  have hreal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top hphi.eLpNorm_lt_top.ne hDv.eLpNorm_lt_top.ne) heLp
  rw [ENNReal.toReal_mul, hphi_norm, eLpNorm_fracPDiffQuot_toReal hp0 s hu_m,
    eLpNorm_fracPDiffQuot_toReal hp0 s hv_m,
    eLpNorm_one_eq_lintegral_eNorm hint.aestronglyMeasurable,
    ← integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable] at hreal
  simpa only [Real.norm_eq_abs] using hreal

/-- **Hölder pairing bound on any interaction domain `S ⊆ E × E`**
(in particular `nonlocalComplement Ω` and `Set.univ`). -/
theorem abs_setIntegral_fracPLaplaceIntegrand_le {p s : ℝ} (hp : 1 < p) (S : Set (E × E))
    {u v : E → ℝ} (hu_m : AEMeasurable u volume) (hv_m : AEMeasurable v volume)
    (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤) (hv_g : gagliardoEnergy p s Set.univ v ≠ ⊤) :
    |∫ z in S, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume)| ≤
      (gagliardoSeminorm p s Set.univ u) ^ (p - 1) * gagliardoSeminorm p s Set.univ v := by
  have hint := integrable_fracPLaplaceIntegrand hp hu_m hv_m hu_g hv_g
  calc |∫ z in S, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume)|
      ≤ ∫ z in S, |fracPLaplaceIntegrand p s u v z| ∂(volume.prod volume) := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fracPLaplaceIntegrand p s u v)
    _ ≤ ∫ z, |fracPLaplaceIntegrand p s u v z| ∂(volume.prod volume) :=
        setIntegral_le_integral hint.abs (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
    _ ≤ (gagliardoSeminorm p s Set.univ u) ^ (p - 1) * gagliardoSeminorm p s Set.univ v :=
        integral_abs_fracPLaplaceIntegrand_le hp hu_m hv_m hu_g hv_g

/-- Diagonal evaluation `∫ fracPLaplaceIntegrand p s u u = [u]_{W^{s,p}(E)} ^ p` for `1 < p`. -/
theorem integral_fracPLaplaceIntegrand_self {p s : ℝ} (hp : 1 < p) {u : E → ℝ}
    (hu_m : AEMeasurable u volume) (hu_g : gagliardoEnergy p s Set.univ u ≠ ⊤) :
    ∫ z, fracPLaplaceIntegrand p s u u z ∂(volume.prod volume) =
      (gagliardoSeminorm p s Set.univ u) ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hDu := (memLp_fracPDiffQuot_iff hp0 s hu_m).mpr hu_g
  have hint_norm := hDu.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hp0.le] at hint_norm
  have hcongr : fracPLaplaceIntegrand p s u u = fun z ↦ ‖fracPDiffQuot p s u z‖ ^ p := by
    ext z; rw [fracPLaplaceIntegrand_self_eq_abs_fracPDiffQuot_rpow hp s u z, Real.norm_eq_abs]
  rw [hcongr, gagliardoSeminorm_def, ← Real.rpow_mul ENNReal.toReal_nonneg,
    one_div_mul_cancel hp0.ne', Real.rpow_one,
    gagliardoEnergy_univ_eq_lintegral_fracPDiffQuot hp0 s hu_m,
    show ∫⁻ z, ‖fracPDiffQuot p s u z‖ₑ ^ p ∂(volume.prod volume) =
      ENNReal.ofReal (∫ z, ‖fracPDiffQuot p s u z‖ ^ p ∂(volume.prod volume)) by
      rw [ofReal_integral_eq_lintegral_ofReal hint_norm
        (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]
      exact lintegral_congr fun z ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le],
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)]

end PairingAndHolder

/-! ### 3. Weak Solution Predicate and Congruence Invariance -/

section WeakSolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every `u ∈ W_0^{s,p}(Ω)` is `volume`-almost-everywhere measurable on `E`. -/
theorem memWspZero_aemeasurable {p s : ℝ} {Ω : Set E} {u : E → ℝ} (hu : MemWspZero p s Ω u) :
    AEMeasurable u volume := by
  simpa [Measure.restrict_univ] using hu.memWsp_univ.memLp.aestronglyMeasurable.aemeasurable

/-- `W_0^{s,p}(Ω)` membership is invariant under `volume`-almost-everywhere equality. -/
theorem memWspZero_congr_ae {p s : ℝ} {Ω : Set E} {u v : E → ℝ} (hu : MemWspZero p s Ω u)
    (h : u =ᵐ[volume] v) : MemWspZero p s Ω v :=
  (memWspZero_iff p s Ω v).mpr ⟨hu.memWsp_univ.congr_ae (by simpa using h),
    (hu.ae_eq_zero_compl.and h.restrict).mono fun _ ⟨h0, heq⟩ ↦ heq ▸ h0⟩

/-- Weak solution predicate for `(-Δ)_p^s u = f` in `Ω` with homogeneous exterior data `u = 0` on
`Ωᶜ`: `u ∈ W_0^{s,p}(Ω)` and, for all `v ∈ W_0^{s,p}(Ω)`, `f * v` is integrable on `Ω` and the
nonlocal pairing over `nonlocalComplement Ω` equals `∫ x in Ω, f x * v x ∂volume`. -/
def IsWeakFracPLaplaceSol (p s : ℝ) (Ω : Set E) (f u : E → ℝ) : Prop :=
  MemWspZero p s Ω u ∧ ∀ v : E → ℝ, MemWspZero p s Ω v →
    IntegrableOn (fun x ↦ f x * v x) Ω volume ∧
      ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
        ∫ x in Ω, f x * v x ∂volume

/-- Definitional unfolding of `MeasureTheory.IsWeakFracPLaplaceSol`. -/
theorem isWeakFracPLaplaceSol_def (p s : ℝ) (Ω : Set E) (f u : E → ℝ) :
    IsWeakFracPLaplaceSol p s Ω f u ↔
      MemWspZero p s Ω u ∧ ∀ v : E → ℝ, MemWspZero p s Ω v →
        IntegrableOn (fun x ↦ f x * v x) Ω volume ∧
          ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
            ∫ x in Ω, f x * v x ∂volume := by rfl

/-- Simp/grind characterization of `MeasureTheory.IsWeakFracPLaplaceSol`. -/
@[simp, grind =]
theorem isWeakFracPLaplaceSol_iff {p s : ℝ} {Ω : Set E} {f u : E → ℝ} :
    IsWeakFracPLaplaceSol p s Ω f u ↔
      MemWspZero p s Ω u ∧ ∀ v : E → ℝ, MemWspZero p s Ω v →
        IntegrableOn (fun x ↦ f x * v x) Ω volume ∧
          ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
            ∫ x in Ω, f x * v x ∂volume := by rfl

/-- Extraction of `MemWspZero p s Ω u` from `IsWeakFracPLaplaceSol p s Ω f u`. -/
theorem IsWeakFracPLaplaceSol.memWspZero {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) : MemWspZero p s Ω u := hu.1

/-- Integrability of `f * v` on `Ω` for any weak solution `u` and test function
`v ∈ W_0^{s,p}(Ω)`. -/
theorem IsWeakFracPLaplaceSol.integrableOn {p s : ℝ} {Ω : Set E} {f u v : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) (hv : MemWspZero p s Ω v) :
    IntegrableOn (fun x ↦ f x * v x) Ω volume := (hu.2 v hv).1

/-- Nonlocal-complement pairing identity for any weak solution `u` and test function
`v ∈ W_0^{s,p}(Ω)`. -/
theorem IsWeakFracPLaplaceSol.setIntegral_eq {p s : ℝ} {Ω : Set E} {f u v : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) (hv : MemWspZero p s Ω v) :
    ∫ z in nonlocalComplement Ω, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
      ∫ x in Ω, f x * v x ∂volume := (hu.2 v hv).2

/-- Whole-space integral form of the weak formulation for any `v ∈ W_0^{s,p}(Ω)`. -/
theorem IsWeakFracPLaplaceSol.integral_eq {p s : ℝ} {Ω : Set E} {f u v : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) (hv : MemWspZero p s Ω v) :
    ∫ z, fracPLaplaceIntegrand p s u v z ∂(volume.prod volume) =
      ∫ x in Ω, f x * v x ∂volume := by
  rw [← setIntegral_nonlocalComplement_fracPLaplaceIntegrand_eq_integral p s Ω u
    hv.ae_eq_zero_compl]
  exact hu.setIntegral_eq hv

/-- Almost-everywhere congruence invariance of `IsWeakFracPLaplaceSol` in `f` (on `Ω`) and `u`
(on `E`). -/
theorem IsWeakFracPLaplaceSol.congr_ae {p s : ℝ} {Ω : Set E} {f₁ f₂ u₁ u₂ : E → ℝ}
    (hsol : IsWeakFracPLaplaceSol p s Ω f₁ u₁) (hf : f₁ =ᵐ[volume.restrict Ω] f₂)
    (hu : u₁ =ᵐ[volume] u₂) : IsWeakFracPLaplaceSol p s Ω f₂ u₂ := by
  refine ⟨memWspZero_congr_ae hsol.1 hu, fun v hv ↦ ?_⟩
  have hfv : (fun x ↦ f₁ x * v x) =ᵐ[volume.restrict Ω] fun x ↦ f₂ x * v x :=
    hf.mono fun _ hx ↦ by dsimp only; rw [hx]
  have hu_prod : fracPLaplaceIntegrand p s u₁ v =ᵐ[volume.prod volume]
      fracPLaplaceIntegrand p s u₂ v := by
    filter_upwards [(volume_qmp_fst (E := E)).ae_eq_comp hu,
      (volume_qmp_snd (E := E)).ae_eq_comp hu] with z hz1 hz2
    simp only [fracPLaplaceIntegrand_def, Function.comp_apply] at hz1 hz2 ⊢; rw [hz1, hz2]
  exact ⟨((hsol.2 v hv).1).congr hfv, by
    rw [← integral_congr_ae hu_prod.restrict, (hsol.2 v hv).2, integral_congr_ae hfv]⟩

/-- Equivalence form of a.e. congruence invariance of `IsWeakFracPLaplaceSol` in `f` and `u`. -/
theorem isWeakFracPLaplaceSol_congr_ae {p s : ℝ} {Ω : Set E} {f₁ f₂ u₁ u₂ : E → ℝ}
    (hf : f₁ =ᵐ[volume.restrict Ω] f₂) (hu : u₁ =ᵐ[volume] u₂) :
    IsWeakFracPLaplaceSol p s Ω f₁ u₁ ↔ IsWeakFracPLaplaceSol p s Ω f₂ u₂ :=
  ⟨fun h ↦ h.congr_ae hf hu, fun h ↦ h.congr_ae hf.symm hu.symm⟩

/-- The zero function is a weak solution for zero right-hand side when `0 < p`. -/
theorem isWeakFracPLaplaceSol_zero {p : ℝ} (hp : 0 < p) (s : ℝ) (Ω : Set E) :
    IsWeakFracPLaplaceSol p s Ω 0 0 :=
  ⟨memWspZero_zero hp s Ω, fun _ _ ↦ ⟨by simp [IntegrableOn], by simp⟩⟩

/-- Negating both data `f` and solution `u` preserves `IsWeakFracPLaplaceSol`. -/
theorem IsWeakFracPLaplaceSol.neg {p s : ℝ} {Ω : Set E} {f u : E → ℝ}
    (hu : IsWeakFracPLaplaceSol p s Ω f u) : IsWeakFracPLaplaceSol p s Ω (-f) (-u) := by
  refine ⟨hu.1.neg, fun v hv ↦ ?_⟩
  have hfv : (fun x ↦ (-f) x * v x) = fun x ↦ -(f x * v x) := by ext x; simp
  have hint : fracPLaplaceIntegrand p s (-u) v = fun z ↦ -fracPLaplaceIntegrand p s u v z := by
    ext z
    rw [fracPLaplaceIntegrand_eq_porosityPhi p s (-u) v z,
      fracPLaplaceIntegrand_eq_porosityPhi p s u v z]
    simp only [Pi.neg_apply, show -u z.1 - -u z.2 = -(u z.1 - u z.2) by ring,
      PDE.porosityPhi_neg, neg_mul, neg_div]
  rw [hfv, hint, integral_neg, integral_neg]
  exact ⟨((hu.2 v hv).1).neg, congrArg Neg.neg (hu.2 v hv).2⟩

end WeakSolution

/-! ### 4. Gateaux Differentiability and Monotonicity of the Fractional `p`-Energy -/

section GateauxAndMonotonicity

private theorem hasDerivAt_abs_rpow_div {p : ℝ} (hp : 1 < p) (a b t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ |a + τ * b| ^ p / p)
      (PDE.porosityPhi (p - 1) (a + t * b) * b) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hid : ∀ x : ℝ, HasDerivAt (fun r : ℝ ↦ |r| ^ p / p) (PDE.porosityPhi (p - 1) x) x := by
    intro x
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · have hev : (fun r : ℝ ↦ |r| ^ p / p) =ᶠ[𝓝 x] fun r : ℝ ↦ (-r) ^ p / p := by
        filter_upwards [Iio_mem_nhds hx] with _ hr; rw [abs_of_neg hr]
      have hd1 : HasDerivAt (fun r : ℝ ↦ (-r) ^ p) (p * (-x) ^ (p - 1) * (-1)) x := by
        simpa [Function.comp_def] using
          HasDerivAt.comp x (Real.hasDerivAt_rpow_const (x := -x) (p := p)
            (Or.inl (neg_pos.mpr hx).ne')) (hasDerivAt_neg x)
      refine ((hd1.div_const p).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [PDE.porosityPhi_eq_neg_rpow_of_nonpos (sub_pos.mpr hp) hx.le]; field_simp [hp0.ne']
    · rw [PDE.porosityPhi_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun h : ℝ ↦ PDE.porosityPhi (p - 1) h / p) (𝓝[≠] 0) (𝓝 0) := by
        simpa [PDE.porosityPhi_zero] using
          (((PDE.continuous_porosityPhi (sub_pos.mpr hp)).div_const p).continuousAt
            (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
      rw [zero_add, abs_zero, Real.zero_rpow hp0.ne', zero_div, sub_zero, smul_eq_mul,
        ← porosityPhi_sub_one_mul_self hp h]
      field_simp [hh, hp0.ne']
    · have hev : (fun r : ℝ ↦ |r| ^ p / p) =ᶠ[𝓝 x] fun r : ℝ ↦ r ^ p / p := by
        filter_upwards [Ioi_mem_nhds hx] with _ hr; rw [abs_of_pos hr]
      refine (((Real.hasDerivAt_rpow_const (x := x) (p := p)
        (Or.inl hx.ne')).div_const p).congr_of_eventuallyEq hev).congr_deriv ?_
      rw [PDE.porosityPhi_eq_rpow_of_pos hx, mul_div_cancel_left₀ _ hp0.ne']
  have haff : HasDerivAt (fun τ : ℝ ↦ a + τ * b) b t := by
    simpa using ((hasDerivAt_id t).mul_const b).const_add a
  simpa [Function.comp_def] using HasDerivAt.comp t (hid (a + t * b)) haff

/-- **Gateaux derivative of the normalized `L^p` energy `(1 / p) * ‖D + t • H‖ ^ p`** (`1 < p`) at
`t = 0`, given by `∫ z, PDE.porosityPhi (p - 1) (D z) * H z ∂μ`. -/
theorem hasDerivAt_lp_norm_rpow_div {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 1 < p) [Fact (1 ≤ ENNReal.ofReal p)]
    (D H : Lp ℝ (ENNReal.ofReal p) μ) :
    HasDerivAt (fun t : ℝ ↦ (1 / p) * ‖D + t • H‖ ^ p)
      (∫ z, PDE.porosityPhi (p - 1) (D z) * H z ∂μ) 0 := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp0).ne'
  have hq_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hq_real : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  let F : ℝ → α → ℝ := fun t z ↦ |D z + t * H z| ^ p / p
  let F' : ℝ → α → ℝ := fun t z ↦ PDE.porosityPhi (p - 1) (D z + t * H z) * H z
  let bound : α → ℝ := fun z ↦ (|D z| + |H z|) ^ (p - 1) * |H z|
  have hline : (fun t : ℝ ↦ (1 / p) * ‖D + t • H‖ ^ p) = fun t : ℝ ↦ ∫ z, F t z ∂μ := by
    ext t
    have hnorm := Lp.integral_norm_rpow_eq_norm_rpow hq0 hq_top (D + t • H)
    rw [hq_real] at hnorm
    rw [one_div_mul_eq_div, ← hnorm, ← integral_div]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add D (t • H), Lp.coeFn_smul t H] with z hz1 hz2
    dsimp only [F]; rw [hz1, Pi.add_apply, hz2, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
  have hcont_F : Continuous (fun r : ℝ ↦ |r| ^ p / p) :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).div_const p
  have hF_meas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ :=
    Filter.Eventually.of_forall fun t ↦ hcont_F.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable D).add ((Lp.aestronglyMeasurable H).const_smul t))
  have hF_int : Integrable (F 0) μ := by
    have hi := (Lp.memLp D).integrable_norm_rpow hq0 hq_top
    rw [hq_real] at hi; simpa [F, Real.norm_eq_abs] using hi.div_const p
  have hF'_int : Integrable (F' 0) μ :=
    ((memLp_porosityPhi_conjExponent hp (Lp.memLp D)).1.integrable_mul (Lp.memLp H)).congr
      (Filter.Eventually.of_forall fun z ↦ by simp [F'])
  have hbound_int : Integrable bound μ := by
    have hsum : MemLp (fun z ↦ |D z| + |H z|) (ENNReal.ofReal p) μ :=
      ((Lp.memLp D).norm.add (Lp.memLp H).norm).ae_eq
        (Filter.Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    have hH_abs : MemLp (fun z ↦ |H z|) (ENNReal.ofReal p) μ :=
      (Lp.memLp H).norm.ae_eq (Filter.Eventually.of_forall fun z ↦ by simp [Real.norm_eq_abs])
    refine ((memLp_porosityPhi_conjExponent hp hsum).1.integrable_mul hH_abs).congr
      (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only [bound, Pi.mul_apply]
    rw [PDE.porosityPhi_eq_rpow_of_nonneg (sub_pos.mpr hp) (by positivity)]
  have hdiff : ∀ᵐ z ∂μ, ∀ t ∈ ball (0 : ℝ) 1, HasDerivAt (F · z) (F' t z) t :=
    Filter.Eventually.of_forall fun z t _ ↦ hasDerivAt_abs_rpow_div hp (D z) (H z) t
  have hbound : ∀ᵐ z ∂μ, ∀ t ∈ ball (0 : ℝ) 1, ‖F' t z‖ ≤ bound z :=
    Filter.Eventually.of_forall fun z t ht ↦ by
      have ht_le : |t| ≤ 1 := (mem_ball_zero_iff.mp ht).le
      rw [Real.norm_eq_abs, abs_mul, PDE.abs_porosityPhi (sub_pos.mpr hp)]
      refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) ?_ (sub_pos.mpr hp).le)
        (abs_nonneg _)
      exact (abs_add_le _ _).trans (by rw [abs_mul]; nlinarith [abs_nonneg (H z)])
  rw [hline]
  simpa [F'] using
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ball_mem_nhds (0 : ℝ) zero_lt_one)
      hF_meas hF_int hF'_int.aestronglyMeasurable hbound hbound_int hdiff).2

private theorem rpow_div_add_porosityPhi_mul_sub_le {p : ℝ} (hp : 1 < p) (a b : ℝ) :
    (1 / p) * |a| ^ p + PDE.porosityPhi (p - 1) a * (b - a) ≤ (1 / p) * |b| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hw1 : 0 ≤ (p - 1) / p := div_nonneg (sub_nonneg.mpr hp.le) hp0.le
  have hw2 : 0 ≤ 1 / p := (one_div_pos.mpr hp0).le
  have hw_sum : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
  have hyoung := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
    (Real.rpow_nonneg (abs_nonneg a) p) (Real.rpow_nonneg (abs_nonneg b) p) hw_sum
  have hexp_a : p * ((p - 1) / p) = p - 1 := by field_simp [hp0.ne']
  rw [← Real.rpow_mul (abs_nonneg a), hexp_a,
    ← Real.rpow_mul (abs_nonneg b), mul_one_div_cancel hp0.ne', Real.rpow_one] at hyoung
  have hab : PDE.porosityPhi (p - 1) a * b ≤ |a| ^ (p - 1) * |b| :=
    (le_abs_self _).trans_eq (by rw [abs_mul, PDE.abs_porosityPhi (sub_pos.mpr hp)])
  have hsplit : (p - 1) / p * |a| ^ p = |a| ^ p - (1 / p) * |a| ^ p := by
    field_simp [hp0.ne']
  rw [mul_sub, porosityPhi_sub_one_mul_self hp a]
  linarith

private theorem porosityPhi_sub_mul_posPart_sub {m : ℝ} (hm : 0 < m) (a₁ b₁ a₂ b₂ : ℝ) :
    0 ≤ (PDE.porosityPhi m (a₁ - b₁) - PDE.porosityPhi m (a₂ - b₂)) *
        (max (a₁ - a₂) 0 - max (b₁ - b₂) 0) ∧
      ((PDE.porosityPhi m (a₁ - b₁) - PDE.porosityPhi m (a₂ - b₂)) *
          (max (a₁ - a₂) 0 - max (b₁ - b₂) 0) = 0 ↔
        max (a₁ - a₂) 0 = max (b₁ - b₂) 0) := by
  have hsm := PDE.strictMono_porosityPhi hm
  rcases le_or_gt (a₁ - a₂) 0 with h1 | h1 <;> rcases le_or_gt (b₁ - b₂) 0 with h2 | h2
  · simp [max_eq_right h1, max_eq_right h2]
  · rw [max_eq_right h1, max_eq_left h2.le, zero_sub]
    have hprod : 0 < (PDE.porosityPhi m (a₁ - b₁) - PDE.porosityPhi m (a₂ - b₂)) * -(b₁ - b₂) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hsm (by linarith))) (neg_neg_of_pos h2)
    exact ⟨hprod.le, ⟨fun h0 ↦ absurd h0 hprod.ne', fun h0 ↦ absurd h0.symm h2.ne'⟩⟩
  · rw [max_eq_left h1.le, max_eq_right h2, sub_zero]
    have hprod : 0 < (PDE.porosityPhi m (a₁ - b₁) - PDE.porosityPhi m (a₂ - b₂)) * (a₁ - a₂) :=
      mul_pos (sub_pos.mpr (hsm (by linarith))) h1
    exact ⟨hprod.le, ⟨fun h0 ↦ absurd h0 hprod.ne', fun h0 ↦ absurd h0 h1.ne'⟩⟩
  · rw [max_eq_left h1.le, max_eq_left h2.le,
      show (a₁ - a₂) - (b₁ - b₂) = (a₁ - b₁) - (a₂ - b₂) by ring]
    rcases lt_trichotomy (a₁ - b₁) (a₂ - b₂) with hlt | heq | hgt
    · have hprod := mul_pos_of_neg_of_neg (sub_neg.mpr (hsm hlt)) (sub_neg.mpr hlt)
      exact ⟨hprod.le, ⟨fun h0 ↦ absurd h0 hprod.ne', fun h0 ↦ by linarith⟩⟩
    · simp [heq, show a₁ - a₂ = b₁ - b₂ by linarith]
    · have hprod := mul_pos (sub_pos.mpr (hsm hgt)) (sub_pos.mpr hgt)
      exact ⟨hprod.le, ⟨fun h0 ↦ absurd h0 hprod.ne', fun h0 ↦ by linarith⟩⟩

section EnergyPointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pointwise Young convexity inequality for the fractional `p`-energy density (`1 < p`). -/
theorem fracPDiffQuot_rpow_div_add_fracPLaplaceIntegrand_sub_le {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u φ : E → ℝ) (z : E × E) :
    (1 / p) * |fracPDiffQuot p s u z| ^ p + fracPLaplaceIntegrand p s u (φ - u) z ≤
      (1 / p) * |fracPDiffQuot p s φ z| ^ p := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi_fracPDiffQuot hp s u (φ - u) z, fracPDiffQuot_sub]
  exact rpow_div_add_porosityPhi_mul_sub_le hp (fracPDiffQuot p s u z) (fracPDiffQuot p s φ z)

/-- Pointwise nonnegativity of the `fracPLaplaceIntegrand` difference tested against the positive
part `fun x ↦ max (u₁ x - u₂ x) 0` (`1 < p`). -/
theorem fracPLaplaceIntegrand_sub_posPart_nonneg {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u₁ u₂ : E → ℝ) (z : E × E) :
    0 ≤ fracPLaplaceIntegrand p s u₁ (fun x ↦ max (u₁ x - u₂ x) 0) z -
      fracPLaplaceIntegrand p s u₂ (fun x ↦ max (u₁ x - u₂ x) 0) z := by
  rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_eq_porosityPhi, ← sub_div,
    ← sub_mul]
  exact div_nonneg (porosityPhi_sub_mul_posPart_sub (sub_pos.mpr hp)
    (u₁ z.1) (u₁ z.2) (u₂ z.1) (u₂ z.2)).1 (Real.rpow_nonneg (norm_nonneg _) _)

/-- Strict two-point monotonicity characterization off the diagonal `z.1 ≠ z.2`: the
`fracPLaplaceIntegrand` difference tested against `fun x ↦ max (u₁ x - u₂ x) 0` vanishes iff
`(u₁ - u₂)_+` takes equal values at `z.1` and `z.2` (`1 < p`). -/
theorem fracPLaplaceIntegrand_sub_posPart_eq_zero_iff {p : ℝ} (hp : 1 < p) (s : ℝ)
    (u₁ u₂ : E → ℝ) {z : E × E} (hz : z.1 ≠ z.2) :
    fracPLaplaceIntegrand p s u₁ (fun x ↦ max (u₁ x - u₂ x) 0) z -
        fracPLaplaceIntegrand p s u₂ (fun x ↦ max (u₁ x - u₂ x) 0) z = 0 ↔
      max (u₁ z.1 - u₂ z.1) 0 = max (u₁ z.2 - u₂ z.2) 0 := by
  have hr_pos : 0 < ‖z.1 - z.2‖ ^ ((Module.finrank ℝ E : ℝ) + p * s) :=
    Real.rpow_pos_of_pos (norm_sub_pos_iff.mpr hz) _
  rw [fracPLaplaceIntegrand_eq_porosityPhi, fracPLaplaceIntegrand_eq_porosityPhi, ← sub_div,
    ← sub_mul, div_eq_zero_iff, or_iff_left hr_pos.ne']
  exact (porosityPhi_sub_mul_posPart_sub (sub_pos.mpr hp)
    (u₁ z.1) (u₁ z.2) (u₂ z.1) (u₂ z.2)).2

end EnergyPointwise

end GateauxAndMonotonicity

end MeasureTheory
