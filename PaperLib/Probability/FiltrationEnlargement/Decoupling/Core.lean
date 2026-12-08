module

public import PaperLib.Probability.FiltrationEnlargement.Basic
public import PaperLib.Probability.Martingale.StrongOrthogonality
public import PaperLib.Probability.StochasticProcess.Optional.Cadlag
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Decoupling Probability Measures, Iterated Jump Brackets, and Covariation Decomposition

This module develops three core components of filtration enlargement and jump-martingale theory
(publicly re-exported by `PaperLib.Probability.FiltrationEnlargement.Decoupling`):
1. **Product and Amendinger decoupling probability measures**:
   `MeasureTheory.productDecouplingMeasure`, `MeasureTheory.HasJacodConditionalDensity`,
   `MeasureTheory.amendingerDecouplingMeasure` (defined from a Jacod conditional density `p` by
   `dQ/dP(ω) = (∫⁻ ω', p ω' (G ω) ∂P) / p ω (G ω)`), two-way absolute continuity, proved
   rectangle factorization and decoupling
   (`MeasureTheory.indep_and_eq_amendingerDecouplingMeasure`), marginal agreement on
   $\sigma$-algebras/filtrations, and martingale transfer under filtration-wise measure agreement
   and initial enlargement (`MeasureTheory.Martingale.of_measure_eq_on_filtration`,
   `MeasureTheory.Martingale.initialEnlargement_amendingerDecouplingMeasure`).
2. **Pure-jump and iterated jump brackets**: `MeasureTheory.pureJumpBracket`,
   `MeasureTheory.iteratedJumpBracket`, `MeasureTheory.pureJumpTripleBracket`,
   `MeasureTheory.jointIteratedJumpBracket`, conditional/strong orthogonality of distinct iterated
   jump brackets, and martingale permanence under `Filtration.joinᵢ`.
3. **Continuous-plus-pure-jump covariation decomposition**:
   `ProbabilityTheory.IsCovariationJumpDecomp` (linking `M, N` pathwise as càdlàg processes with
   `ΔM = jumpProcess M`, `ΔN = jumpProcess N`, and continuous part `contCovar`), initial vanishing
   and indistinguishability of `contCovar`, and pure-jump covariation reduction.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### 1. Product decoupling measures, Amendinger decoupling, and martingale transfer -/

namespace MeasureTheory

section ProductDecoupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Product-density decoupling measure `P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω))`. -/
def productDecouplingMeasure (P : Measure Ω) (L₁ L₂ : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω))

theorem productDecouplingMeasure_def (P : Measure Ω) (L₁ L₂ : Ω → ℝ) :
    productDecouplingMeasure P L₁ L₂ = P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω)) := rfl

@[simp, grind =] theorem productDecouplingMeasure_apply (P : Measure Ω) (L₁ L₂ : Ω → ℝ)
    {s : Set Ω} (hs : MeasurableSet s) :
    productDecouplingMeasure P L₁ L₂ s = ∫⁻ ω in s, ENNReal.ofReal (L₁ ω * L₂ ω) ∂P :=
  withDensity_apply _ hs

theorem productDecouplingMeasure_absolutelyContinuous (P : Measure Ω) (L₁ L₂ : Ω → ℝ) :
    productDecouplingMeasure P L₁ L₂ ≪ P := withDensity_absolutelyContinuous P _

/-- `P ≪ productDecouplingMeasure P L₁ L₂` when `L₁ * L₂` is a.e. measurable and `L₁, L₂ > 0`
`P`-a.e. -/
theorem absolutelyContinuous_productDecouplingMeasure {P : Measure Ω} {L₁ L₂ : Ω → ℝ}
    (hm : AEMeasurable (fun ω ↦ L₁ ω * L₂ ω) P)
    (hL₁ : ∀ᵐ ω ∂P, 0 < L₁ ω) (hL₂ : ∀ᵐ ω ∂P, 0 < L₂ ω) :
    P ≪ productDecouplingMeasure P L₁ L₂ :=
  absolutelyContinuous_withDensity_ofReal hm <| by
    filter_upwards [hL₁, hL₂] with ω h₁ h₂; exact mul_pos h₁ h₂

/-- `productDecouplingMeasure P L₁ L₂` is a probability measure when `0 ≤ L₁ * L₂` a.e.,
integrable, with integral `1`. -/
theorem isProbabilityMeasure_productDecouplingMeasure {P : Measure Ω} {L₁ L₂ : Ω → ℝ}
    (hnonneg : ∀ᵐ ω ∂P, 0 ≤ L₁ ω * L₂ ω) (hint : Integrable (fun ω ↦ L₁ ω * L₂ ω) P)
    (hone : ∫ ω, L₁ ω * L₂ ω ∂P = 1) :
    IsProbabilityMeasure (productDecouplingMeasure P L₁ L₂) :=
  ⟨by rw [productDecouplingMeasure_apply P L₁ L₂ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint hnonneg, hone, ENNReal.ofReal_one]⟩

private lemma productDecouplingMeasure_inter_eq {P : Measure Ω} {m₁ m₂ : MeasurableSpace Ω}
    (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) {A B : Set Ω} (hA : MeasurableSet[m₁] A)
    (hB : MeasurableSet[m₂] B) :
    productDecouplingMeasure P L₁ L₂ (A ∩ B) =
      (∫⁻ ω in A, ENNReal.ofReal (L₁ ω) ∂P) * ∫⁻ ω in B, ENNReal.ofReal (L₂ ω) ∂P := by
  have hAm : MeasurableSet[mΩ] A := hm₁ A hA
  have hBm : MeasurableSet[mΩ] B := hm₂ B hB
  have hae : (A ∩ B).indicator (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω)) =ᵐ[P]
      fun ω ↦ A.indicator (fun x ↦ ENNReal.ofReal (L₁ x)) ω *
        B.indicator (fun x ↦ ENNReal.ofReal (L₂ x)) ω :=
    hL₁_nn.mono fun ω h₁ ↦ by
      by_cases hωA : ω ∈ A <;> by_cases hωB : ω ∈ B <;> simp [hωA, hωB, ENNReal.ofReal_mul h₁]
  rw [productDecouplingMeasure_apply P L₁ L₂ (hAm.inter hBm), ← lintegral_indicator (hAm.inter hBm),
    lintegral_congr_ae hae,
    lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace hm₁ hm₂ hInd
      (hL₁m.ennreal_ofReal.indicator hA) (hL₂m.ennreal_ofReal.indicator hB),
    lintegral_indicator hAm, lintegral_indicator hBm]

/-- Under `Indep m₁ m₂ P` with nonnegative unit-mean `m₁`-measurable `L₁` and `m₂`-measurable `L₂`,
`productDecouplingMeasure P L₁ L₂` is a probability measure. -/
theorem isProbabilityMeasure_productDecouplingMeasure_of_indep {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₁_int : Integrable L₁ P) (hL₂_int : Integrable L₂ P)
    (hL₁_one : ∫ ω, L₁ ω ∂P = 1) (hL₂_one : ∫ ω, L₂ ω ∂P = 1) :
    IsProbabilityMeasure (productDecouplingMeasure P L₁ L₂) :=
  ⟨by simpa only [Set.inter_univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hL₁_int hL₁_nn,
        ← ofReal_integral_eq_lintegral_ofReal hL₂_int hL₂_nn,
        hL₁_one, hL₂_one, ENNReal.ofReal_one, one_mul] using
      productDecouplingMeasure_inter_eq hm₁ hm₂ hInd hL₁m hL₂m hL₁_nn
        MeasurableSet.univ MeasurableSet.univ⟩

/-- Set-integral factorization on measurable rectangles `A ∩ B` under `productDecouplingMeasure`. -/
theorem setIntegral_productDecouplingMeasure_inter {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ f g : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hfm : Measurable[m₁] f) (hgm : Measurable[m₂] g)
    {A B : Set Ω} (hA : MeasurableSet[m₁] A) (hB : MeasurableSet[m₂] B) :
    ∫ ω in A ∩ B, f ω * g ω ∂productDecouplingMeasure P L₁ L₂ =
      (∫ ω in A, L₁ ω * f ω ∂P) * ∫ ω in B, L₂ ω * g ω ∂P := by
  have hAm : MeasurableSet[mΩ] A := hm₁ A hA
  have hBm : MeasurableSet[mΩ] B := hm₂ B hB
  have hdens : Measurable[mΩ] (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω)) :=
    ((hL₁m.mono hm₁ le_rfl).mul (hL₂m.mono hm₂ le_rfl)).ennreal_ofReal
  have hset : ∫ ω in A ∩ B, f ω * g ω ∂P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω * L₂ ω)) =
      ∫ ω in A ∩ B, (ENNReal.ofReal (L₁ ω * L₂ ω)).toReal • (f ω * g ω) ∂P := by
    let : MeasurableSpace Ω := mΩ
    rw [restrict_withDensity (hAm.inter hBm),
      integral_withDensity_eq_integral_toReal_smul hdens (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rw [productDecouplingMeasure_def, hset, setIntegral_congr_ae (hAm.inter hBm) (by
    filter_upwards [hL₁_nn, hL₂_nn] with ω h₁ h₂ _
    rw [smul_eq_mul, ENNReal.toReal_ofReal (mul_nonneg h₁ h₂)])]
  let X : Ω → ℝ := A.indicator fun ω ↦ L₁ ω * f ω
  let Y : Ω → ℝ := B.indicator fun ω ↦ L₂ ω * g ω
  have hXm : Measurable[m₁] X := (hL₁m.mul hfm).indicator hA
  have hYm : Measurable[m₂] Y := (hL₂m.mul hgm).indicator hB
  have hXY_ind : X ⟂ᵢ[P] Y := indep_of_indep_of_le hInd hXm.comap_le hYm.comap_le
  rw [← integral_indicator (hAm.inter hBm),
    show (A ∩ B).indicator (fun ω ↦ L₁ ω * L₂ ω * (f ω * g ω)) = fun ω ↦ X ω * Y ω from
      funext fun ω ↦ by
        by_cases hA' : ω ∈ A <;> by_cases hB' : ω ∈ B <;> simp [X, Y, hA', hB']; ring,
    ← integral_indicator hAm, ← integral_indicator hBm]
  exact hXY_ind.integral_fun_mul_eq_mul_integral
    (hXm.mono hm₁ le_rfl).aestronglyMeasurable (hYm.mono hm₂ le_rfl).aestronglyMeasurable

/-- Product-density decoupling preserves independence of `m₁` and `m₂`. -/
theorem indep_productDecouplingMeasure_of_indep {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₁_int : Integrable L₁ P) (hL₂_int : Integrable L₂ P)
    (hL₁_one : ∫ ω, L₁ ω ∂P = 1) (hL₂_one : ∫ ω, L₂ ω ∂P = 1) :
    Indep m₁ m₂ (productDecouplingMeasure P L₁ L₂) := by
  have hI₁ : ∫⁻ ω, ENNReal.ofReal (L₁ ω) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL₁_int hL₁_nn, hL₁_one, ENNReal.ofReal_one]
  have hI₂ : ∫⁻ ω, ENNReal.ofReal (L₂ ω) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL₂_int hL₂_nn, hL₂_one, ENNReal.ofReal_one]
  rw [Indep_iff]; intro A B hA hB
  rw [productDecouplingMeasure_inter_eq hm₁ hm₂ hInd hL₁m hL₂m hL₁_nn hA hB,
    show productDecouplingMeasure P L₁ L₂ A = ∫⁻ ω in A, ENNReal.ofReal (L₁ ω) ∂P by
      simpa only [Set.inter_univ, Measure.restrict_univ, hI₂, mul_one] using
        productDecouplingMeasure_inter_eq hm₁ hm₂ hInd hL₁m hL₂m hL₁_nn hA MeasurableSet.univ,
    show productDecouplingMeasure P L₁ L₂ B = ∫⁻ ω in B, ENNReal.ofReal (L₂ ω) ∂P by
      simpa only [Set.univ_inter, Measure.restrict_univ, hI₁, one_mul] using
        productDecouplingMeasure_inter_eq hm₁ hm₂ hInd hL₁m hL₂m hL₁_nn MeasurableSet.univ hB]

/-- Marginal agreement on `m₁`: `productDecouplingMeasure P L₁ L₂` agrees with
`P.withDensity (ENNReal.ofReal ∘ L₁)` on every `A ∈ m₁`. -/
theorem productDecouplingMeasure_eq_withDensity_left {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₂_int : Integrable L₂ P) (hL₂_one : ∫ ω, L₂ ω ∂P = 1)
    {A : Set Ω} (hA : MeasurableSet[m₁] A) :
    productDecouplingMeasure P L₁ L₂ A = P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω)) A := by
  have hI₂ : ∫⁻ ω, ENNReal.ofReal (L₂ ω) ∂P = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hL₂_int hL₂_nn, hL₂_one, ENNReal.ofReal_one]
  rw [withDensity_apply _ (hm₁ A hA)]
  simpa only [Set.inter_univ, Measure.restrict_univ, hI₂, mul_one] using
    productDecouplingMeasure_inter_eq hm₁ hm₂ hInd hL₁m hL₂m hL₁_nn hA MeasurableSet.univ

/-- Marginal agreement on `m₂`: `productDecouplingMeasure P L₁ L₂` agrees with
`P.withDensity (ENNReal.ofReal ∘ L₂)` on every `B ∈ m₂`. -/
theorem productDecouplingMeasure_eq_withDensity_right {P : Measure Ω}
    {m₁ m₂ : MeasurableSpace Ω} (hm₁ : m₁ ≤ mΩ) (hm₂ : m₂ ≤ mΩ) (hInd : Indep m₁ m₂ P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[m₁] L₁) (hL₂m : Measurable[m₂] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₁_int : Integrable L₁ P) (hL₁_one : ∫ ω, L₁ ω ∂P = 1)
    {B : Set Ω} (hB : MeasurableSet[m₂] B) :
    productDecouplingMeasure P L₁ L₂ B = P.withDensity (fun ω ↦ ENNReal.ofReal (L₂ ω)) B := by
  rw [show productDecouplingMeasure P L₁ L₂ = productDecouplingMeasure P L₂ L₁ by
    simp only [productDecouplingMeasure_def, mul_comm]]
  exact productDecouplingMeasure_eq_withDensity_left hm₂ hm₁ hInd.symm hL₂m hL₁m hL₂_nn hL₁_nn
    hL₁_int hL₁_one hB

/-- Filtration-level left marginal agreement on `ℱ t` for `t ≤ T`. -/
theorem eq_withDensity_left_on_filtration {I : Type*} [Preorder I] {P : Measure Ω}
    {ℱ ℋ : Filtration I mΩ} {T : I} (hInd : Indep (ℱ T) (ℋ T) P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[ℱ T] L₁) (hL₂m : Measurable[ℋ T] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₂_int : Integrable L₂ P) (hL₂_one : ∫ ω, L₂ ω ∂P = 1)
    {t : I} (ht : t ≤ T) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    productDecouplingMeasure P L₁ L₂ A = P.withDensity (fun ω ↦ ENNReal.ofReal (L₁ ω)) A :=
  productDecouplingMeasure_eq_withDensity_left (ℱ.le T) (ℋ.le T) hInd hL₁m hL₂m hL₁_nn hL₂_nn
    hL₂_int hL₂_one (ℱ.mono ht A hA)

/-- Filtration-level right marginal agreement on `ℋ t` for `t ≤ T`. -/
theorem eq_withDensity_right_on_filtration {I : Type*} [Preorder I] {P : Measure Ω}
    {ℱ ℋ : Filtration I mΩ} {T : I} (hInd : Indep (ℱ T) (ℋ T) P)
    {L₁ L₂ : Ω → ℝ} (hL₁m : Measurable[ℱ T] L₁) (hL₂m : Measurable[ℋ T] L₂)
    (hL₁_nn : ∀ᵐ ω ∂P, 0 ≤ L₁ ω) (hL₂_nn : ∀ᵐ ω ∂P, 0 ≤ L₂ ω)
    (hL₁_int : Integrable L₁ P) (hL₁_one : ∫ ω, L₁ ω ∂P = 1)
    {t : I} (ht : t ≤ T) {B : Set Ω} (hB : MeasurableSet[ℋ t] B) :
    productDecouplingMeasure P L₁ L₂ B = P.withDensity (fun ω ↦ ENNReal.ofReal (L₂ ω)) B :=
  productDecouplingMeasure_eq_withDensity_right (ℱ.le T) (ℋ.le T) hInd hL₁m hL₂m hL₁_nn hL₂_nn
    hL₁_int hL₁_one (ℋ.mono ht B hB)

end ProductDecoupling

section AmendingerDecoupling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Jacod's conditional density hypothesis** for a random variable `G : Ω → E` given a
sub-$\sigma$-algebra `m₁ ≤ mΩ` with respect to a reference measure `η` on `E`:
`p : Ω → E → ℝ≥0∞` is jointly `(m₁ ⊗ mE)`-measurable and disintegrates the joint law of `(id, G)`
on `m₁ × mE`, i.e., `P (A ∩ G ⁻¹' B) = ∫⁻ ω in A, (∫⁻ x in B, p ω x ∂η) ∂P` for all `A ∈ m₁` and
`B ∈ mE`. -/
def HasJacodConditionalDensity {E : Type*} {mE : MeasurableSpace E} (P : Measure Ω)
    (m₁ : MeasurableSpace Ω) (G : Ω → E) (η : Measure E) (p : Ω → E → ℝ≥0∞) : Prop :=
  m₁ ≤ mΩ ∧ @Measurable Ω E mΩ mE G ∧
    @Measurable (Ω × E) ℝ≥0∞ (m₁.prod mE) _ (Function.uncurry p) ∧
    ∀ A B, MeasurableSet[m₁] A → MeasurableSet[mE] B →
      P (A ∩ G ⁻¹' B) = ∫⁻ ω in A, (∫⁻ x in B, p ω x ∂η) ∂P

@[simp, grind =] theorem hasJacodConditionalDensity_iff {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E} {p : Ω → E → ℝ≥0∞} :
    HasJacodConditionalDensity P m₁ G η p ↔
      m₁ ≤ mΩ ∧ @Measurable Ω E mΩ mE G ∧
        @Measurable (Ω × E) ℝ≥0∞ (m₁.prod mE) _ (Function.uncurry p) ∧
        ∀ A B, MeasurableSet[m₁] A → MeasurableSet[mE] B →
          P (A ∩ G ⁻¹' B) = ∫⁻ ω in A, (∫⁻ x in B, p ω x ∂η) ∂P := Iff.rfl

/-- **Amendinger's decoupling measure** associated with a random variable `G : Ω → E` and a Jacod
conditional density `p : Ω → E → ℝ≥0∞` under `P`:
`dQ/dP(ω) = (∫⁻ ω', p ω' (G ω) ∂P) / p ω (G ω)`.
When `p` is normalized with respect to `P.map G` (`∀ x, ∫⁻ ω', p ω' x ∂P = 1`), this reduces to
the classical Amendinger density `(p ω (G ω))⁻¹`. -/
def amendingerDecouplingMeasure {E : Type*} (P : Measure Ω) (G : Ω → E)
    (p : Ω → E → ℝ≥0∞) : Measure Ω :=
  P.withDensity fun ω ↦ (∫⁻ ω', p ω' (G ω) ∂P) / p ω (G ω)

theorem amendingerDecouplingMeasure_def {E : Type*} (P : Measure Ω) (G : Ω → E)
    (p : Ω → E → ℝ≥0∞) :
    amendingerDecouplingMeasure P G p =
      P.withDensity fun ω ↦ (∫⁻ ω', p ω' (G ω) ∂P) / p ω (G ω) := rfl

@[simp, grind =] theorem amendingerDecouplingMeasure_apply {E : Type*} (P : Measure Ω)
    (G : Ω → E) (p : Ω → E → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet s) :
    amendingerDecouplingMeasure P G p s =
      ∫⁻ ω in s, (∫⁻ ω', p ω' (G ω) ∂P) / p ω (G ω) ∂P := withDensity_apply _ hs

/-- When `p` is normalized against `P.map G` (`∫⁻ ω', p ω' x ∂P = 1`), `amendingerDecouplingMeasure`
simplifies to the reciprocal conditional density `P.withDensity (fun ω ↦ (p ω (G ω))⁻¹)`. -/
theorem amendingerDecouplingMeasure_eq_withDensity_inv {E : Type*} (P : Measure Ω) (G : Ω → E)
    (p : Ω → E → ℝ≥0∞) (hnorm : ∀ x, ∫⁻ ω', p ω' x ∂P = 1) :
    amendingerDecouplingMeasure P G p = P.withDensity fun ω ↦ (p ω (G ω))⁻¹ := by
  simp only [amendingerDecouplingMeasure_def, hnorm, one_div]

theorem amendingerDecouplingMeasure_absolutelyContinuous {E : Type*} (P : Measure Ω) (G : Ω → E)
    (p : Ω → E → ℝ≥0∞) : amendingerDecouplingMeasure P G p ≪ P :=
  withDensity_absolutelyContinuous P _

/-- Abstract decoupling criterion: if `Q (A ∩ B) = P A * P B` for all `A ∈ m₁` and `B ∈ m₂` with
`IsProbabilityMeasure P`, then `Indep m₁ m₂ Q` and `Q` agrees with `P` on `m₁` and `m₂`. -/
theorem indep_and_eq_of_measure_inter_eq_mul {P Q : Measure Ω} [IsProbabilityMeasure P]
    {m₁ m₂ : MeasurableSpace Ω}
    (hfac : ∀ A B, MeasurableSet[m₁] A → MeasurableSet[m₂] B → Q (A ∩ B) = P A * P B) :
    Indep m₁ m₂ Q ∧
      (∀ A, MeasurableSet[m₁] A → Q A = P A) ∧ (∀ B, MeasurableSet[m₂] B → Q B = P B) := by
  have hleft : ∀ A, MeasurableSet[m₁] A → Q A = P A := fun A hA ↦ by
    simpa only [Set.inter_univ, measure_univ, mul_one] using hfac A Set.univ hA MeasurableSet.univ
  have hright : ∀ B, MeasurableSet[m₂] B → Q B = P B := fun B hB ↦ by
    simpa only [Set.univ_inter, measure_univ, one_mul] using hfac Set.univ B MeasurableSet.univ hB
  exact ⟨(Indep_iff _ _ _).mpr fun A B hA hB ↦ by rw [hfac A B hA hB, hleft A hA, hright B hB],
    hleft, hright⟩

/-- Under `HasJacodConditionalDensity P m₁ G η p`, the joint pushforward of `(id, G)` onto
`(Ω, m₁) × (E, mE)` has density `Function.uncurry p` with respect to `(P.trim hm₁) ⊗ η`. -/
theorem HasJacodConditionalDensity.map_pair_eq_withDensity {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E}
    [SigmaFinite η] {p : Ω → E → ℝ≥0∞} (hJ : HasJacodConditionalDensity P m₁ G η p) :
    @Measure.map Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) P =
      (@Measure.prod Ω E m₁ mE (P.trim hJ.1) η).withDensity (Function.uncurry p) := by
  let ν₁ : @Measure Ω m₁ := P.trim hJ.1
  have hid : @Measurable Ω Ω mΩ m₁ id := fun _ hs ↦ hJ.1 _ hs
  have hπ : @Measurable Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) := hid.prodMk hJ.2.1
  have hfin : @IsFiniteMeasure (Ω × E) (m₁.prod mE)
      (@Measure.map Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) P) :=
    ⟨by rw [Measure.map_apply hπ MeasurableSet.univ]; simp⟩
  refine @Measure.ext_prod Ω E m₁ mE _ _ hfin fun {A B} hA hB ↦ ?_
  rw [Measure.map_apply hπ (hA.prod hB),
    @withDensity_apply (Ω × E) (m₁.prod mE) (@Measure.prod Ω E m₁ mE ν₁ η)
      (Function.uncurry p) _ (hA.prod hB),
    ← @lintegral_indicator (Ω × E) (m₁.prod mE) (@Measure.prod Ω E m₁ mE ν₁ η) _ (hA.prod hB),
    @lintegral_prod Ω E m₁ mE ν₁ η _ _
      (@Measurable.aemeasurable (Ω × E) ℝ≥0∞ (m₁.prod mE) _ _ _
        (hJ.2.2.1.indicator (hA.prod hB)))]
  have hinner : ∀ ω, ∫⁻ x, (A ×ˢ B).indicator (Function.uncurry p) (ω, x) ∂η =
      A.indicator (fun ω' ↦ ∫⁻ x in B, p ω' x ∂η) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← lintegral_indicator hB]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ B <;> simp [hω, hx]
    · rw [Set.indicator_of_notMem hω]
      simpa using (lintegral_congr fun x ↦ by simp [hω] :
        ∫⁻ x, (A ×ˢ B).indicator (Function.uncurry p) (ω, x) ∂η = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂η)
  simp_rw [hinner]
  have hm_int : Measurable[m₁] (fun ω ↦ ∫⁻ x in B, p ω x ∂η) :=
    @Measurable.lintegral_prod_right' Ω E m₁ mE (η.restrict B) _ _ hJ.2.2.1
  rw [@lintegral_indicator Ω m₁ ν₁ _ hA, setLIntegral_trim hJ.1 hm_int hA]
  exact hJ.2.2.2 A B hA hB

/-- Marginal law of `G` under `HasJacodConditionalDensity`:
`P.map G = η.withDensity (fun x ↦ ∫⁻ ω, p ω x ∂P)`. -/
theorem HasJacodConditionalDensity.map_eq_withDensity {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E}
    [SigmaFinite η] {p : Ω → E → ℝ≥0∞} (hJ : HasJacodConditionalDensity P m₁ G η p) :
    @Measure.map Ω E mΩ mE G P = η.withDensity fun x ↦ ∫⁻ ω, p ω x ∂P := by
  let ν₁ : @Measure Ω m₁ := P.trim hJ.1
  have : @IsProbabilityMeasure Ω m₁ ν₁ :=
    ⟨by rw [trim_measurableSet_eq hJ.1 (@MeasurableSet.univ Ω m₁), measure_univ]⟩
  refine Measure.ext fun B hB ↦ ?_
  rw [Measure.map_apply hJ.2.1 hB, withDensity_apply _ hB]
  have h1 := hJ.2.2.2 Set.univ B (@MeasurableSet.univ Ω m₁) hB
  rw [Set.univ_inter, Measure.restrict_univ] at h1
  rw [h1]
  have hm_r : Measurable[m₁] (fun ω ↦ ∫⁻ x in B, p ω x ∂η) :=
    @Measurable.lintegral_prod_right' Ω E m₁ mE (η.restrict B) _ _ hJ.2.2.1
  rw [← lintegral_trim hJ.1 hm_r,
    @lintegral_lintegral_swap Ω E m₁ mE ν₁ (η.restrict B) _ _ _ hJ.2.2.1.aemeasurable]
  refine setLIntegral_congr_fun hB fun x _ ↦ ?_
  have hm_x : Measurable[m₁] (fun ω ↦ p ω x) :=
    hJ.2.2.1.comp ((@measurable_id Ω m₁).prodMk (@measurable_const E Ω mE m₁ x))
  exact lintegral_trim hJ.1 hm_x

private lemma HasJacodConditionalDensity.measurable_marginal {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E}
    {p : Ω → E → ℝ≥0∞} (hJ : HasJacodConditionalDensity P m₁ G η p) :
    Measurable[mE] (fun x ↦ ∫⁻ ω, p ω x ∂P) := by
  let ν₁ : @Measure Ω m₁ := P.trim hJ.1
  have : @IsProbabilityMeasure Ω m₁ ν₁ :=
    ⟨by rw [trim_measurableSet_eq hJ.1 (@MeasurableSet.univ Ω m₁), measure_univ]⟩
  have heq : (fun x ↦ ∫⁻ ω, p ω x ∂P) = fun x ↦ ∫⁻ ω, p ω x ∂ν₁ := funext fun x ↦ by
    have hm_x : Measurable[m₁] (fun ω ↦ p ω x) :=
      hJ.2.2.1.comp ((@measurable_id Ω m₁).prodMk (@measurable_const E Ω mE m₁ x))
    exact (lintegral_trim hJ.1 hm_x).symm
  rw [heq]
  exact @Measurable.lintegral_prod_left' Ω E m₁ mE ν₁ _ (Function.uncurry p) hJ.2.2.1

/-- Under `HasJacodConditionalDensity`, the conditional density `p` is `(P.trim hm₁ ⊗ η)`-a.e.
finite. -/
theorem HasJacodConditionalDensity.ae_lt_top {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E}
    [SigmaFinite η] {p : Ω → E → ℝ≥0∞} (hJ : HasJacodConditionalDensity P m₁ G η p) :
    ∀ᵐ z ∂(@Measure.prod Ω E m₁ mE (P.trim hJ.1) η), p z.1 z.2 < ⊤ := by
  have hint : ∫⁻ z, Function.uncurry p z ∂(@Measure.prod Ω E m₁ mE (P.trim hJ.1) η) < ⊤ := by
    have h := congrArg (fun μ ↦ μ Set.univ) hJ.map_pair_eq_withDensity
    have hid : @Measurable Ω Ω mΩ m₁ id := fun _ hs ↦ hJ.1 _ hs
    have hπ : @Measurable Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) := hid.prodMk hJ.2.1
    rw [Measure.map_apply hπ MeasurableSet.univ,
      Set.preimage_univ, measure_univ,
      @withDensity_apply (Ω × E) (m₁.prod mE) _ _ _ MeasurableSet.univ,
      Measure.restrict_univ] at h
    rw [← h]; exact ENNReal.one_lt_top
  exact @MeasureTheory.ae_lt_top (Ω × E) (m₁.prod mE)
    (@Measure.prod Ω E m₁ mE (P.trim hJ.1) η) (Function.uncurry p) hJ.2.2.1 hint.ne

/-- Under `HasJacodConditionalDensity`, `P ≪ amendingerDecouplingMeasure P G p` automatically
holds (since both `p ω (G ω) < ⊤` and `0 < ∫⁻ ω', p ω' (G ω) ∂P` hold `P`-a.e.). -/
theorem HasJacodConditionalDensity.absolutelyContinuous_amendingerDecouplingMeasure
    {E : Type*} {mE : MeasurableSpace E} {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E} [SigmaFinite η] {p : Ω → E → ℝ≥0∞}
    (hJ : HasJacodConditionalDensity P m₁ G η p) :
    P ≪ amendingerDecouplingMeasure P G p := by
  let q : E → ℝ≥0∞ := fun x ↦ ∫⁻ ω', p ω' x ∂P
  have hqm : Measurable[mE] q := hJ.measurable_marginal
  have hid : @Measurable Ω Ω mΩ m₁ id := fun _ hs ↦ hJ.1 _ hs
  have hπ : @Measurable Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) := hid.prodMk hJ.2.1
  have hp_meas : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ p ω (G ω)) := hJ.2.2.1.comp hπ
  have hw_meas : @Measurable Ω ℝ≥0∞ mΩ _ (fun ω ↦ q (G ω) / p ω (G ω)) :=
    (hqm.comp hJ.2.1).div hp_meas
  have hq_pos : ∀ᵐ ω ∂P, q (G ω) ≠ 0 := by
    have hZ : MeasurableSet[mE] {x : E | q x = 0} := hqm (measurableSet_singleton 0)
    have h0 : P (G ⁻¹' {x : E | q x = 0}) = 0 := by
      rw [← Measure.map_apply hJ.2.1 hZ, hJ.map_eq_withDensity, withDensity_apply _ hZ]
      exact (setLIntegral_congr_fun hZ fun x hx ↦ hx).trans lintegral_zero
    exact ae_iff.mpr (by simpa [Set.preimage] using h0)
  have hp_lt_top : ∀ᵐ ω ∂P, p ω (G ω) ≠ ⊤ := by
    have hT : @MeasurableSet (Ω × E) (m₁.prod mE) {z : Ω × E | p z.1 z.2 = ⊤} :=
      hJ.2.2.1 (measurableSet_singleton ⊤)
    have hprod0 : (@Measure.prod Ω E m₁ mE (P.trim hJ.1) η) {z : Ω × E | p z.1 z.2 = ⊤} = 0 := by
      simpa only [ae_iff, not_lt, top_le_iff] using hJ.ae_lt_top
    have h0 : P ((fun ω ↦ (ω, G ω)) ⁻¹' {z : Ω × E | p z.1 z.2 = ⊤}) = 0 := by
      rw [← Measure.map_apply hπ hT, hJ.map_pair_eq_withDensity]
      exact @withDensity_absolutelyContinuous (Ω × E) (m₁.prod mE) _ _ _ hprod0
    exact ae_iff.mpr (by simpa [Set.preimage] using h0)
  refine @withDensity_absolutelyContinuous' Ω mΩ P _ hw_meas.aemeasurable ?_
  filter_upwards [hq_pos, hp_lt_top] with ω hq hp
  rw [div_eq_mul_inv]
  exact mul_ne_zero hq (ENNReal.inv_ne_zero.mpr hp)

/-- **Proved rectangle factorization** for Amendinger's decoupling measure: under
`HasJacodConditionalDensity P m₁ G η p` and strict positivity `0 < p` a.e. on `P.trim hm₁ ⊗ η`,
`amendingerDecouplingMeasure P G p (A ∩ B) = P A * P B` for all `A ∈ m₁` and `B ∈ σ(G)`. -/
theorem HasJacodConditionalDensity.amendingerDecouplingMeasure_inter_eq
    {E : Type*} {mE : MeasurableSpace E} {P : Measure Ω} [IsProbabilityMeasure P]
    {m₁ : MeasurableSpace Ω} {G : Ω → E} {η : Measure E} [SigmaFinite η] {p : Ω → E → ℝ≥0∞}
    (hJ : HasJacodConditionalDensity P m₁ G η p)
    (hpos : ∀ᵐ z ∂(@Measure.prod Ω E m₁ mE (P.trim hJ.1) η), 0 < p z.1 z.2)
    {A B : Set Ω} (hA : MeasurableSet[m₁] A)
    (hB : MeasurableSet[MeasurableSpace.comap G mE] B) :
    amendingerDecouplingMeasure P G p (A ∩ B) = P A * P B := by
  rcases hB with ⟨C, hC, rfl⟩
  let ν₁ : @Measure Ω m₁ := P.trim hJ.1
  let q : E → ℝ≥0∞ := fun x ↦ ∫⁻ ω', p ω' x ∂P
  have hqm : Measurable[mE] q := hJ.measurable_marginal
  have hid : @Measurable Ω Ω mΩ m₁ id := fun _ hs ↦ hJ.1 _ hs
  have hπ : @Measurable Ω (Ω × E) mΩ (m₁.prod mE) (fun ω ↦ (ω, G ω)) := hid.prodMk hJ.2.1
  have hf_meas : @Measurable (Ω × E) ℝ≥0∞ (m₁.prod mE) _
      ((A ×ˢ C).indicator fun z : Ω × E ↦ q z.2 / p z.1 z.2) :=
    ((hqm.comp measurable_snd).div hJ.2.2.1).indicator (hA.prod hC)
  have hcomp : (A ∩ G ⁻¹' C).indicator (fun ω ↦ q (G ω) / p ω (G ω)) =
      fun ω ↦ (A ×ˢ C).indicator (fun z : Ω × E ↦ q z.2 / p z.1 z.2) (ω, G ω) := funext fun ω ↦ by
    by_cases hωA : ω ∈ A <;> by_cases hωC : G ω ∈ C <;> simp [hωA, hωC]
  rw [amendingerDecouplingMeasure_apply P G p ((hJ.1 A hA).inter (hJ.2.1 hC)),
    ← lintegral_indicator ((hJ.1 A hA).inter (hJ.2.1 hC)), hcomp,
    ← @lintegral_map Ω (Ω × E) mΩ (m₁.prod mE) P _ (fun ω ↦ (ω, G ω)) hf_meas hπ,
    hJ.map_pair_eq_withDensity,
    @lintegral_withDensity_eq_lintegral_mul (Ω × E) (m₁.prod mE) (@Measure.prod Ω E m₁ mE ν₁ η)
      (Function.uncurry p) hJ.2.2.1 _ hf_meas]
  have hae : (fun z : Ω × E ↦ Function.uncurry p z *
        (A ×ˢ C).indicator (fun z' : Ω × E ↦ q z'.2 / p z'.1 z'.2) z)
        =ᵐ[@Measure.prod Ω E m₁ mE ν₁ η]
      fun z : Ω × E ↦ (A ×ˢ C).indicator (q ∘ Prod.snd) z := by
    filter_upwards [hpos, hJ.ae_lt_top] with z hzp hzt
    by_cases hz : z ∈ A ×ˢ C
    · simp only [Set.indicator_of_mem hz, div_eq_mul_inv]
      change p z.1 z.2 * (q z.2 * (p z.1 z.2)⁻¹) = q z.2
      rw [mul_left_comm, ENNReal.mul_inv_cancel hzp.ne' hzt.ne, mul_one]
    · simp [hz]
  simp_rw [Pi.mul_apply]
  rw [lintegral_congr_ae hae,
    @lintegral_prod Ω E m₁ mE ν₁ η _ _
      (@Measurable.aemeasurable (Ω × E) ℝ≥0∞ (m₁.prod mE) _ _ _
        ((hqm.comp measurable_snd).indicator (hA.prod hC)))]
  have hinner : ∀ ω, ∫⁻ x, (A ×ˢ C).indicator (q ∘ Prod.snd) (ω, x) ∂η =
      A.indicator (fun _ ↦ ∫⁻ x in C, q x ∂η) ω := fun ω ↦ by
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, ← lintegral_indicator hC]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ C <;> simp [hω, hx]
    · rw [Set.indicator_of_notMem hω]
      simpa using (lintegral_congr fun x ↦ by simp [hω] :
        ∫⁻ x, (A ×ˢ C).indicator (q ∘ Prod.snd) (ω, x) ∂η = ∫⁻ _ : E, (0 : ℝ≥0∞) ∂η)
  simp_rw [hinner]
  rw [@lintegral_indicator Ω m₁ ν₁ _ hA, lintegral_const,
    Measure.restrict_apply_univ, trim_measurableSet_eq hJ.1 hA, mul_comm,
    ← withDensity_apply q hC, ← hJ.map_eq_withDensity, Measure.map_apply hJ.2.1 hC]

/-- **Amendinger's decoupling theorem** (Amendinger 2000, Theorem 2.3): under Jacod's conditional
density hypothesis `HasJacodConditionalDensity P m₁ G η p` with strictly positive conditional
density `0 < p` a.e. on `P.trim hm₁ ⊗ η`, the measure `Q := amendingerDecouplingMeasure P G p` is
a probability measure equivalent to `P` (`Q ≪ P` and `P ≪ Q`) that decouples `m₁` and `σ(G)` while
preserving the `P`-marginals on both `m₁` and `σ(G)`. -/
theorem indep_and_eq_amendingerDecouplingMeasure {E : Type*} {mE : MeasurableSpace E}
    {P : Measure Ω} [IsProbabilityMeasure P] {m₁ : MeasurableSpace Ω}
    {G : Ω → E} {η : Measure E} [SigmaFinite η] {p : Ω → E → ℝ≥0∞}
    (hJ : HasJacodConditionalDensity P m₁ G η p)
    (hpos : ∀ᵐ z ∂(@Measure.prod Ω E m₁ mE (P.trim hJ.1) η), 0 < p z.1 z.2) :
    IsProbabilityMeasure (amendingerDecouplingMeasure P G p) ∧
      amendingerDecouplingMeasure P G p ≪ P ∧
      P ≪ amendingerDecouplingMeasure P G p ∧
      Indep m₁ (MeasurableSpace.comap G mE) (amendingerDecouplingMeasure P G p) ∧
      (∀ A, MeasurableSet[m₁] A → amendingerDecouplingMeasure P G p A = P A) ∧
      (∀ B, MeasurableSet[MeasurableSpace.comap G mE] B →
        amendingerDecouplingMeasure P G p B = P B) := by
  obtain ⟨hInd, hleft, hright⟩ := indep_and_eq_of_measure_inter_eq_mul (P := P)
    (Q := amendingerDecouplingMeasure P G p)
    (fun _ _ hA hB ↦ hJ.amendingerDecouplingMeasure_inter_eq hpos hA hB)
  exact ⟨⟨by rw [hleft Set.univ (@MeasurableSet.univ Ω m₁), measure_univ]⟩,
    amendingerDecouplingMeasure_absolutelyContinuous P G p,
    hJ.absolutelyContinuous_amendingerDecouplingMeasure, hInd, hleft, hright⟩

end AmendingerDecoupling

section MartingaleTransfer

/-- **Martingale preservation under filtration-wise measure agreement**: if `Q` agrees with `P` on
every `ℱ t`, then every `(ℱ, P)`-martingale is an `(ℱ, Q)`-martingale. -/
theorem Martingale.of_measure_eq_on_filtration {Ω I E : Type*} [Preorder I]
    {mΩ : MeasurableSpace Ω} {P Q : Measure Ω} {ℱ : Filtration I mΩ}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {M : I → Ω → E} (hM : Martingale M ℱ P)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) : Martingale M ℱ Q := by
  have htrim (t : I) : Q.trim (ℱ.le t) = P.trim (ℱ.le t) :=
    @Measure.ext Ω (ℱ t) _ _ fun A hA ↦ by
      rw [trim_measurableSet_eq (ℱ.le t) hA, trim_measurableSet_eq (ℱ.le t) hA, heq t A hA]
  have hintQ (t : I) : Integrable (M t) Q :=
    integrable_of_integrable_trim (ℱ.le t)
      (htrim t ▸ (hM.integrable t).trim (ℱ.le t) (hM.stronglyMeasurable t))
  rw [hM.stronglyAdapted.martingale_iff_setIntegral_eq hintQ]
  intro s t hst A hA
  rw [setIntegral_trim (ℱ.le t) (hM.stronglyMeasurable t) (ℱ.mono hst A hA), htrim t,
    ← setIntegral_trim (ℱ.le t) (hM.stronglyMeasurable t) (ℱ.mono hst A hA),
    setIntegral_trim (ℱ.le s) (hM.stronglyMeasurable s) hA, htrim s,
    ← setIntegral_trim (ℱ.le s) (hM.stronglyMeasurable s) hA, hM.setIntegral_eq hst hA]

/-- **Amendinger's initial-enlargement martingale theorem**: under Jacod's equivalence hypothesis
for `(⨆ t, ℱ t, G)`, every `(ℱ, P)`-martingale `M` becomes a martingale in the initially enlarged
filtration `t ↦ ℱ t ⊔ σ(G)` under `amendingerDecouplingMeasure P G p`. -/
theorem Martingale.initialEnlargement_amendingerDecouplingMeasure {Ω I E F : Type*} [Preorder I]
    {mΩ : MeasurableSpace Ω} {mE : MeasurableSpace E} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration I mΩ} {G : Ω → E} {η : Measure E} [SigmaFinite η] {p : Ω → E → ℝ≥0∞}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (hJ : HasJacodConditionalDensity P (⨆ t, ℱ t) G η p)
    (hpos : ∀ᵐ z ∂(@Measure.prod Ω E (⨆ t, ℱ t) mE (P.trim hJ.1) η), 0 < p z.1 z.2)
    {M : I → Ω → F} (hM : Martingale M ℱ P) :
    Martingale M
      (ℱ.join₂ ⟨fun _ ↦ MeasurableSpace.comap G mE, fun _ _ _ ↦ le_rfl, fun _ ↦ hJ.2.1.comap_le⟩)
      (amendingerDecouplingMeasure P G p) := by
  obtain ⟨hprob, _, _, hInd, hleft, _⟩ := indep_and_eq_amendingerDecouplingMeasure hJ hpos
  have : IsProbabilityMeasure (amendingerDecouplingMeasure P G p) := hprob
  have hMQ : Martingale M ℱ (amendingerDecouplingMeasure P G p) :=
    hM.of_measure_eq_on_filtration fun t A hA ↦ hleft A (le_iSup ℱ t A hA)
  refine hMQ.join₂_left_of_indep ?_
  exact indep_of_indep_of_le_right hInd (iSup_le fun _ ↦ le_rfl)

end MartingaleTransfer

/-! ### 2. Pure-jump brackets, iterated jump brackets, and strong orthogonality -/

section JumpBrackets

variable {Ω ι : Type*}

/-- Pure-jump quadratic covariation bracket `∑' s : ℝ≥0, if s ≤ t then ΔM s ω * ΔN s ω else 0`. -/
def pureJumpBracket (ΔM ΔN : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : ℝ≥0, if s ≤ t then ΔM s ω * ΔN s ω else 0

theorem pureJumpBracket_def (ΔM ΔN : ℝ≥0 → Ω → ℝ) :
    pureJumpBracket ΔM ΔN = fun t ω ↦ ∑' s : ℝ≥0, if s ≤ t then ΔM s ω * ΔN s ω else 0 := rfl

@[simp, grind =] theorem pureJumpBracket_apply (ΔM ΔN : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pureJumpBracket ΔM ΔN t ω = ∑' s : ℝ≥0, if s ≤ t then ΔM s ω * ΔN s ω else 0 := rfl

theorem pureJumpBracket_comm (ΔM ΔN : ℝ≥0 → Ω → ℝ) :
    pureJumpBracket ΔM ΔN = pureJumpBracket ΔN ΔM := by
  ext t ω; simp only [pureJumpBracket_apply, mul_comm]

@[simp] theorem pureJumpBracket_zero_left (ΔN : ℝ≥0 → Ω → ℝ) :
    pureJumpBracket (0 : ℝ≥0 → Ω → ℝ) ΔN = 0 := by ext t ω; simp [pureJumpBracket_apply]

@[simp] theorem pureJumpBracket_zero_right (ΔM : ℝ≥0 → Ω → ℝ) :
    pureJumpBracket ΔM (0 : ℝ≥0 → Ω → ℝ) = 0 := by ext t ω; simp [pureJumpBracket_apply]

theorem pureJumpBracket_zero_time {ΔM ΔN : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h0 : ΔM 0 ω = 0 ∨ ΔN 0 ω = 0) : pureJumpBracket ΔM ΔN 0 ω = 0 := by
  rw [pureJumpBracket_apply,
    show (fun s : ℝ≥0 ↦ if s ≤ 0 then ΔM s ω * ΔN s ω else 0) = fun _ ↦ 0 from funext fun s ↦ by
      by_cases hs : s ≤ 0
      · obtain rfl : s = 0 := le_bot_iff.mp hs; rcases h0 with h | h <;> simp [h]
      · simp [hs]]
  simp

/-- Iterated jump bracket `∑' s : ℝ≥0, if s ≤ t then ∏ i ∈ J, Δ i s ω else 0`. -/
def iteratedJumpBracket (Δ : ι → ℝ≥0 → Ω → ℝ) (J : Finset ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : ℝ≥0, if s ≤ t then ∏ i ∈ J, Δ i s ω else 0

theorem iteratedJumpBracket_def (Δ : ι → ℝ≥0 → Ω → ℝ) (J : Finset ι) :
    iteratedJumpBracket Δ J = fun t ω ↦ ∑' s : ℝ≥0, if s ≤ t then ∏ i ∈ J, Δ i s ω else 0 := rfl

@[simp, grind =] theorem iteratedJumpBracket_apply (Δ : ι → ℝ≥0 → Ω → ℝ) (J : Finset ι)
    (t : ℝ≥0) (ω : Ω) :
    iteratedJumpBracket Δ J t ω = ∑' s : ℝ≥0, if s ≤ t then ∏ i ∈ J, Δ i s ω else 0 := rfl

theorem iteratedJumpBracket_singleton (Δ : ι → ℝ≥0 → Ω → ℝ) (i : ι) (t : ℝ≥0) (ω : Ω) :
    iteratedJumpBracket Δ {i} t ω = ∑' s : ℝ≥0, if s ≤ t then Δ i s ω else 0 := by
  simp only [iteratedJumpBracket_apply, Finset.prod_singleton]

theorem iteratedJumpBracket_pair [DecidableEq ι] (Δ : ι → ℝ≥0 → Ω → ℝ) {i j : ι} (hij : i ≠ j) :
    iteratedJumpBracket Δ {i, j} = pureJumpBracket (Δ i) (Δ j) := by
  ext t ω; simp only [iteratedJumpBracket_apply, pureJumpBracket_apply, Finset.prod_pair hij]

theorem iteratedJumpBracket_zero_time {Δ : ι → ℝ≥0 → Ω → ℝ} {J : Finset ι} {ω : Ω}
    {i : ι} (hi : i ∈ J) (h0 : Δ i 0 ω = 0) : iteratedJumpBracket Δ J 0 ω = 0 := by
  rw [iteratedJumpBracket_apply,
    show (fun s : ℝ≥0 ↦ if s ≤ 0 then ∏ j ∈ J, Δ j s ω else 0) = fun _ ↦ 0 from funext fun s ↦ by
      by_cases hs : s ≤ 0
      · obtain rfl : s = 0 := le_bot_iff.mp hs
        simp [Finset.prod_eq_zero (f := fun j ↦ Δ j 0 ω) hi h0]
      · simp [hs]]
  simp

/-- Pure-jump triple bracket `pureJumpBracket (fun s ω ↦ Δ₁ s ω * Δ₂ s ω) Δ₃`. -/
def pureJumpTripleBracket (Δ₁ Δ₂ Δ₃ : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  pureJumpBracket (fun s ω ↦ Δ₁ s ω * Δ₂ s ω) Δ₃ t ω

theorem pureJumpTripleBracket_def (Δ₁ Δ₂ Δ₃ : ℝ≥0 → Ω → ℝ) :
    pureJumpTripleBracket Δ₁ Δ₂ Δ₃ = pureJumpBracket (fun s ω ↦ Δ₁ s ω * Δ₂ s ω) Δ₃ := rfl

@[simp, grind =] theorem pureJumpTripleBracket_apply (Δ₁ Δ₂ Δ₃ : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    pureJumpTripleBracket Δ₁ Δ₂ Δ₃ t ω =
      ∑' s : ℝ≥0, if s ≤ t then Δ₁ s ω * Δ₂ s ω * Δ₃ s ω else 0 := rfl

theorem iteratedJumpBracket_triple [DecidableEq ι] (Δ : ι → ℝ≥0 → Ω → ℝ) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    iteratedJumpBracket Δ {i, j, k} = pureJumpTripleBracket (Δ i) (Δ j) (Δ k) := by
  ext t ω; simp only [iteratedJumpBracket_apply, pureJumpTripleBracket_apply]
  congr 1 with s; by_cases hs : s ≤ t
  · have h1 : i ∉ ({j, k} : Finset ι) := by simp [hij, hik]
    simp only [hs, ↓reduceIte, Finset.prod_insert h1, Finset.prod_pair hjk, mul_assoc]
  · simp [hs]

/-- Joint iterated jump bracket of subsets `I, J : Finset ι`. -/
def jointIteratedJumpBracket (Δ : ι → ℝ≥0 → Ω → ℝ) (I J : Finset ι) (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑' s : ℝ≥0, if s ≤ t then (∏ i ∈ I, Δ i s ω) * ∏ j ∈ J, Δ j s ω else 0

theorem jointIteratedJumpBracket_def (Δ : ι → ℝ≥0 → Ω → ℝ) (I J : Finset ι) :
    jointIteratedJumpBracket Δ I J =
      fun t ω ↦ ∑' s : ℝ≥0, if s ≤ t then (∏ i ∈ I, Δ i s ω) * ∏ j ∈ J, Δ j s ω else 0 := rfl

@[simp, grind =] theorem jointIteratedJumpBracket_apply (Δ : ι → ℝ≥0 → Ω → ℝ) (I J : Finset ι)
    (t : ℝ≥0) (ω : Ω) :
    jointIteratedJumpBracket Δ I J t ω =
      ∑' s : ℝ≥0, if s ≤ t then (∏ i ∈ I, Δ i s ω) * ∏ j ∈ J, Δ j s ω else 0 := rfl

theorem jointIteratedJumpBracket_comm (Δ : ι → ℝ≥0 → Ω → ℝ) (I J : Finset ι) :
    jointIteratedJumpBracket Δ I J = jointIteratedJumpBracket Δ J I := by
  ext t ω; simp only [jointIteratedJumpBracket_apply, mul_comm]

theorem jointIteratedJumpBracket_eq_pureJumpBracket (Δ : ι → ℝ≥0 → Ω → ℝ) (I J : Finset ι) :
    jointIteratedJumpBracket Δ I J =
      pureJumpBracket (fun s ω ↦ ∏ i ∈ I, Δ i s ω) (fun s ω ↦ ∏ j ∈ J, Δ j s ω) := rfl

end JumpBrackets

section IteratedJumpOrthogonality

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω}

private lemma tsum_ite_le_sub {f : ℝ≥0 → ℝ} {u t : ℝ≥0} (hut : u ≤ t)
    (hsum : Summable fun s : ℝ≥0 ↦ if s ≤ t then f s else 0) :
    (∑' s : ℝ≥0, if s ≤ t then f s else 0) - (∑' s : ℝ≥0, if s ≤ u then f s else 0) =
      ∑' s : ℝ≥0, if u < s ∧ s ≤ t then f s else 0 := by
  have hsum_u : Summable fun s : ℝ≥0 ↦ if s ≤ u then f s else 0 :=
    Summable.of_norm_bounded (g := fun s : ℝ≥0 ↦ ‖if s ≤ t then f s else 0‖) hsum.norm fun s ↦ by
      by_cases hsu : s ≤ u
      · simp [hsu, hsu.trans hut]
      · simp [hsu]
  rw [← hsum.tsum_sub hsum_u]; congr 1 with s
  by_cases hsu : s ≤ u
  · simp [hsu, hsu.trans hut, not_lt.mpr hsu]
  · have hlt : u < s := lt_of_not_ge hsu; by_cases hst : s ≤ t <;> simp [hsu, hlt, hst]

private lemma tsum_eq_tsum_subtype_of_support_subset {f : ℝ≥0 → ℝ} {S : Set ℝ≥0}
    (hsupp : ∀ s, s ∉ S → f s = 0) : (∑' s : ℝ≥0, f s) = ∑' s : S, f s.1 := by
  rw [tsum_subtype S f]; congr 1 with s; by_cases hs : s ∈ S <;> simp [hs, hsupp s]

private lemma tendsto_partialSum_encodable {α : Type*} (e : Encodable α) {f : α → ℝ}
    (hsum : Summable f) :
    Tendsto (fun n ↦ ∑ k ∈ Finset.range n, Function.extend e.encode f 0 k)
      atTop (𝓝 (∑' a, f a)) :=
  ((Function.Injective.hasSum_iff e.encode_injective (f := Function.extend e.encode f 0)
    fun _ hn ↦ Function.extend_apply' _ _ _ hn).mp
    (hsum.hasSum.congr_fun fun a ↦ e.encode_injective.extend_apply f 0 a)).tendsto_sum_nat

private lemma stronglyMeasurable_tsum_countable {α : Type*} [Countable α]
    {m : MeasurableSpace Ω} {F : α → Ω → ℝ}
    (hFm : ∀ a, StronglyMeasurable[m] (F a)) (hsum : ∀ ω, Summable fun a ↦ F a ω) :
    StronglyMeasurable[m] (fun ω ↦ ∑' a, F a ω) := by
  let e : Encodable α := Encodable.ofCountable α
  refine stronglyMeasurable_of_tendsto atTop
    (f := fun n ω ↦ ∑ k ∈ Finset.range n, Function.extend e.encode (fun a ↦ F a ω) 0 k)
    (fun n ↦ Finset.stronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ by
      by_cases hk : k ∈ Set.range e.encode
      · rcases hk with ⟨a, rfl⟩; simpa [e.encode_injective.extend_apply] using hFm a
      · simpa [Function.extend_apply' _ _ _ hk] using
          (stronglyMeasurable_const : StronglyMeasurable[m] (fun _ : Ω ↦ (0 : ℝ))))
    (tendsto_pi_nhds.mpr fun ω ↦ tendsto_partialSum_encodable e (hsum ω))

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [Countable α]
    {P : Measure Ω} {F : α → Ω → ℝ} (hF : ∀ a, Integrable (F a) P)
    (hsum_pw : ∀ ω, Summable fun a ↦ F a ω) (hsum_int : Summable fun a ↦ ∫ ω, ‖F a ω‖ ∂P) :
    Integrable (fun ω ↦ ∑' a, F a ω) P := by
  let e : Encodable α := Encodable.ofCountable α
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω ↦ ∑ k ∈ Finset.range n, Function.extend e.encode (fun a ↦ F a ω) 0 k)
    (fun n ↦ Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ by
      by_cases hk : k ∈ Set.range e.encode
      · rcases hk with ⟨a, rfl⟩
        simpa [e.encode_injective.extend_apply] using (hF a).aestronglyMeasurable
      · simpa [Function.extend_apply' _ _ _ hk] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : Ω ↦ (0 : ℝ)) P))
    (.of_forall fun ω ↦ tendsto_partialSum_encodable e (hsum_pw ω)), ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hle : ∫⁻ ω, ‖∑' a, F a ω‖ₑ ∂P ≤ ∑' a, ∫⁻ ω, ‖F a ω‖ₑ ∂P :=
    (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm).trans_eq
      (lintegral_tsum fun a ↦ (hF a).aestronglyMeasurable.eNorm)
  have heq : (fun a ↦ ∫⁻ ω, ‖F a ω‖ₑ ∂P) = fun a ↦ ENNReal.ofReal (∫ ω, ‖F a ω‖ ∂P) :=
    funext fun a ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF a)).symm
  exact lt_of_le_of_lt hle (by rw [heq]; exact hsum_int.tsum_ofReal_lt_top)

private lemma integrable_finset_prod_of_iIndep {P : Measure Ω}
    {m : ι → MeasurableSpace Ω} (hm : ∀ i, m i ≤ mΩ) (hInd : iIndep m P)
    (K : Finset ι) {φ : ι → Ω → ℝ}
    (hφm : ∀ i ∈ K, StronglyMeasurable[m i] (φ i)) (hφint : ∀ i ∈ K, Integrable (φ i) P) :
    Integrable (fun ω ↦ ∏ i ∈ K, φ i ω) P := by
  classical
  refine ⟨(Finset.stronglyMeasurable_fun_prod K fun i hi ↦
    (hφm i hi).mono (hm i)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let ψ : ι → Ω → ℝ≥0∞ := fun i ω ↦ if i ∈ K then ‖φ i ω‖ₑ else 1
  have hψm : ∀ i, Measurable[m i] (ψ i) := fun i ↦ by
    by_cases hi : i ∈ K <;> simp only [ψ, hi, ↓reduceIte]
    · exact (hφm i hi).eNorm
    · exact measurable_const
  have hψ_ind : iIndepFun ψ P := by
    rw [iIndepFun_iff_iIndep]; exact iIndep_of_iIndep_of_le hInd fun i ↦ (hψm i).comap_le
  have hpt : (fun ω ↦ ‖∏ i ∈ K, φ i ω‖ₑ) = fun ω ↦ ∏ i ∈ K, ψ i ω := by
    ext ω
    have hmul : ∀ s : Finset ι, ‖∏ i ∈ s, φ i ω‖ₑ = ∏ i ∈ s, ‖φ i ω‖ₑ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih => simp [Finset.prod_insert ha, eNorm_mul, ih]
    rw [hmul K]; exact Finset.prod_congr rfl fun i hi ↦ by simp [ψ, hi]
  rw [hpt, lintegral_prod_eq_prod_lintegral_of_indepFun K ψ hψ_ind
    fun i ↦ (hψm i).mono (hm i) le_rfl]
  exact ENNReal.prod_lt_top fun i hi ↦ by
    simp only [ψ, hi, ↓reduceIte]
    exact hasFiniteIntegral_iff_eNorm.mp (hφint i hi).hasFiniteIntegral

private lemma integral_set_mul_prod_eq_zero_of_indep_condExp_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ι → Filtration ℝ≥0 mΩ}
    (hInd : iIndep (fun i ↦ ⨆ s, ℱ i s) P) {u s : ℝ≥0}
    {k₀ : ι} {φ : ι → Ω → ℝ} {K : Finset ι} (hk₀ : k₀ ∈ K)
    (hφm : ∀ i ∈ K, StronglyMeasurable[ℱ i s] (φ i))
    (hφint : ∀ i ∈ K, Integrable (φ i) P) (hzero : P[φ k₀ | ℱ k₀ u] =ᵐ[P] 0)
    {L : Finset ι} {B : ι → Set Ω} (hB : ∀ i ∈ L, MeasurableSet[ℱ i u] (B i)) :
    ∫ ω in ⋂ i ∈ L, B i, (∏ i ∈ K, φ i ω) ∂P = 0 := by
  classical
  let D : ι → Set Ω := fun i ↦ if i ∈ L then B i else Set.univ
  let g : ι → Ω → ℝ := fun i ↦ (D i).indicator fun ω ↦ if i ∈ K then φ i ω else 1
  have hDm : ∀ i, MeasurableSet[ℱ i u] (D i) := fun i ↦ by by_cases hi : i ∈ L <;> simp [D, hi, hB]
  have hgm : ∀ i, StronglyMeasurable[⨆ r, ℱ i r] (g i) := fun i ↦ by
    by_cases hi : i ∈ K <;> simp only [g, hi, ↓reduceIte]
    · exact ((hφm i hi).mono (le_iSup (ℱ i) s)).indicator (le_iSup (ℱ i) u _ (hDm i))
    · exact stronglyMeasurable_const.indicator (le_iSup (ℱ i) u _ (hDm i))
  have hg_ind : iIndepFun (fun i : (K ∪ L : Finset ι) ↦ g i.1) P := by
    rw [iIndepFun_iff_iIndep]
    exact iIndep_of_iIndep_of_le (hInd.precomp Subtype.val_injective)
      fun i ↦ (hgm i.1).measurable.comap_le
  have hpt : (⋂ i ∈ L, B i).indicator (fun ω ↦ ∏ i ∈ K, φ i ω) =
      fun ω ↦ ∏ i : (K ∪ L : Finset ι), g i.1 ω := by
    ext ω; rw [Finset.prod_coe_sort (K ∪ L) (fun i ↦ g i ω)]
    by_cases hω : ω ∈ ⋂ i ∈ L, B i
    · rw [Set.indicator_of_mem hω]
      have hcongr : ∏ i ∈ K ∪ L, g i ω = ∏ i ∈ K ∪ L, if i ∈ K then φ i ω else 1 :=
        Finset.prod_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ L <;> simp [g, D, hi, Set.mem_iInter₂.mp hω]
      rw [hcongr, Finset.prod_ite_mem, Finset.union_inter_cancel_left]
    · rw [Set.indicator_of_notMem hω]; simp only [Set.mem_iInter, not_forall] at hω
      obtain ⟨i, hi, hni⟩ := hω
      exact (Finset.prod_eq_zero (Finset.mem_union_right K hi) (by simp [g, D, hi, hni])).symm
  rw [← integral_indicator (Finset.measurableSet_biInter L fun i hi ↦ (ℱ i).le u _ (hB i hi)), hpt,
    hg_ind.integral_fun_prod_eq_prod_integral fun i ↦
      ((hgm i.1).mono (iSup_le (ℱ i.1).le)).aestronglyMeasurable]
  refine Finset.prod_eq_zero
    (Finset.mem_univ (⟨k₀, Finset.mem_union_left L hk₀⟩ : (K ∪ L : Finset ι))) ?_
  have hg_k₀ : ∫ ω, g k₀ ω ∂P = ∫ ω in D k₀, φ k₀ ω ∂P := by
    simp only [g, hk₀, ↓reduceIte]; exact integral_indicator ((ℱ k₀).le u _ (hDm k₀))
  rw [hg_k₀, ← setIntegral_condExp ((ℱ k₀).le u) (hφint k₀ hk₀) (hDm k₀),
    setIntegral_congr_ae ((ℱ k₀).le u _ (hDm k₀)) (hzero.mono fun _ hω _ ↦ hω)]
  simp

private lemma condExp_prod_eq_zero_of_indep_condExp_zero
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ι → Filtration ℝ≥0 mΩ}
    (hInd : iIndep (fun i ↦ ⨆ s, ℱ i s) P) {u s : ℝ≥0}
    {k₀ : ι} {φ : ι → Ω → ℝ} {K : Finset ι} (hk₀ : k₀ ∈ K)
    (hφm : ∀ i ∈ K, StronglyMeasurable[ℱ i s] (φ i))
    (hφint : ∀ i ∈ K, Integrable (φ i) P) (hzero : P[φ k₀ | ℱ k₀ u] =ᵐ[P] 0) :
    P[fun ω ↦ ∏ i ∈ K, φ i ω | Filtration.joinᵢ ℱ u] =ᵐ[P] 0 := by
  classical
  have hprod_int : Integrable (fun ω ↦ ∏ i ∈ K, φ i ω) P :=
    integrable_finset_prod_of_iIndep (fun i ↦ iSup_le (ℱ i).le) hInd K
      (fun i hi ↦ (hφm i hi).mono (le_iSup (ℱ i) s)) hφint
  have hrect : ∀ S, MeasurableSet[Filtration.joinᵢ ℱ u] S → ∫ ω in S, (∏ i ∈ K, φ i ω) ∂P = 0 := by
    have huniv : ∫ ω, (∏ i ∈ K, φ i ω) ∂P = 0 := by
      simpa only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ, setIntegral_univ]
        using integral_set_mul_prod_eq_zero_of_indep_condExp_zero hInd hk₀ hφm hφint hzero
          (L := ∅) (B := fun _ ↦ Set.univ) (fun _ h ↦ absurd h (Finset.notMem_empty _))
    refine MeasurableSpace.induction_on_inter (m := Filtration.joinᵢ ℱ u)
      (C := fun S _ ↦ ∫ ω in S, (∏ i ∈ K, φ i ω) ∂P = 0)
      (Filtration.joinᵢ_eq_generateFrom_measurableRectanglesᵢ ℱ u)
      (Filtration.isPiSystem_measurableRectanglesᵢ ℱ u) (by simp)
      (by rintro _ ⟨L, B, hB, rfl⟩
          exact integral_set_mul_prod_eq_zero_of_indep_condExp_zero hInd hk₀ hφm hφint hzero hB)
      (fun S hSm hS ↦ by linarith [integral_add_compl ((Filtration.joinᵢ ℱ).le u S hSm) hprod_int])
      (fun Sseq hdisj hSm hS ↦ by
        have hsum := hasSum_integral_iUnion (fun n ↦ (Filtration.joinᵢ ℱ).le u (Sseq n) (hSm n))
          hdisj hprod_int.integrableOn
        simp only [hS] at hsum; exact (hasSum_zero.unique hsum).symm)
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.joinᵢ ℱ).le u) hprod_int
    (fun _ _ _ ↦ integrableOn_zero) (fun S hS _ ↦ by
      simpa only [Pi.zero_apply, integral_zero] using (hrect S hS).symm)
    aestronglyMeasurable_zero).symm

/-- **Conditional orthogonality of distinct iterated jump brackets**:
for mutually independent filtrations `ℱ`, countable jump schedule `S`, and distinct subsets
`I ≠ J`, the increment of `jointIteratedJumpBracket Δ I J` over `(u, t]` has zero conditional
expectation given `Filtration.joinᵢ ℱ u`. -/
theorem condExp_jointIteratedJumpBracket_sub_ae_eq_zero_of_ne
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ι → Filtration ℝ≥0 mΩ}
    (hInd : iIndep (fun i ↦ ⨆ s, ℱ i s) P) {Δ : ι → ℝ≥0 → Ω → ℝ}
    {I J : Finset ι} (hne : I ≠ J) {S : Set ℝ≥0} (hS_count : S.Countable)
    (hsupp : ∀ s, s ∉ S → ∀ ω, (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) = 0)
    (hΔm : ∀ i s, StronglyMeasurable[ℱ i s] (Δ i s))
    (hΔint : ∀ i s, Integrable (Δ i s) P)
    (hΔsq_int : ∀ i, i ∈ I → i ∈ J → ∀ s, Integrable (fun ω ↦ Δ i s ω * Δ i s ω) P)
    (hjump0 : ∀ i u s, u < s → P[Δ i s | ℱ i u] =ᵐ[P] 0)
    {u t : ℝ≥0} (hut : u ≤ t)
    (hsum_pw : ∀ ω, Summable fun s : ℝ≥0 ↦
      if s ≤ t then (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) else 0)
    (hsum_int : Summable fun s : S ↦
      ∫ ω, ‖if u < s.1 ∧ s.1 ≤ t then (∏ i ∈ I, Δ i s.1 ω) * (∏ j ∈ J, Δ j s.1 ω) else 0‖ ∂P) :
    P[fun ω ↦ jointIteratedJumpBracket Δ I J t ω - jointIteratedJumpBracket Δ I J u ω |
        Filtration.joinᵢ ℱ u] =ᵐ[P] 0 := by
  classical
  have : Countable S := hS_count.to_subtype
  let K : Finset ι := I ∪ J
  let φ : ℝ≥0 → ι → Ω → ℝ := fun s i ω ↦ if i ∈ I ∧ i ∈ J then Δ i s ω * Δ i s ω else Δ i s ω
  have hprod_eq (s : ℝ≥0) (ω : Ω) :
      (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) = ∏ i ∈ K, φ s i ω := by
    have hI : ∏ i ∈ I, Δ i s ω = (∏ i ∈ I ∩ J, Δ i s ω) * ∏ i ∈ I \ J, Δ i s ω :=
      (Finset.prod_inter_mul_prod_sdiff I J _).symm
    have hJ : ∏ j ∈ J, Δ j s ω = (∏ j ∈ I ∩ J, Δ j s ω) * ∏ j ∈ J \ I, Δ j s ω := by
      rw [Finset.inter_comm]; exact (Finset.prod_inter_mul_prod_sdiff J I _).symm
    have hK_split : K = (I ∩ J) ∪ ((I \ J) ∪ (J \ I)) := by
      ext i; simp only [K, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
    have hdisj1 : Disjoint (I ∩ J) ((I \ J) ∪ (J \ I)) := Finset.disjoint_left.mpr fun i hi ↦ by
      simp only [Finset.mem_inter] at hi; simp [hi.1, hi.2]
    have hdisj2 : Disjoint (I \ J) (J \ I) := Finset.disjoint_left.mpr fun i hi h ↦
      (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp h).1
    have h1 : ∏ i ∈ I ∩ J, φ s i ω = (∏ i ∈ I ∩ J, Δ i s ω) * ∏ i ∈ I ∩ J, Δ i s ω := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by
        simp only [Finset.mem_inter] at hi; simp [φ, hi.1, hi.2]
    have h2 : ∏ i ∈ I \ J, φ s i ω = ∏ i ∈ I \ J, Δ i s ω :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [Finset.mem_sdiff] at hi; simp [φ, hi.2]
    have h3 : ∏ i ∈ J \ I, φ s i ω = ∏ i ∈ J \ I, Δ i s ω :=
      Finset.prod_congr rfl fun i hi ↦ by simp only [Finset.mem_sdiff] at hi; simp [φ, hi.2]
    rw [hK_split, Finset.prod_union hdisj1, Finset.prod_union hdisj2, hI, hJ, h1, h2, h3]; ring
  obtain ⟨k₀, hk₀_case⟩ : ∃ k₀, (k₀ ∈ I ∧ k₀ ∉ J) ∨ (k₀ ∈ J ∧ k₀ ∉ I) := by
    by_contra h; push Not at h
    exact hne (Finset.ext fun i ↦ ⟨fun hi ↦ (h i).1 hi, fun hj ↦ (h i).2 hj⟩)
  have hk₀_K : k₀ ∈ K := hk₀_case.elim (fun h ↦ Finset.mem_union_left J h.1)
    (fun h ↦ Finset.mem_union_right I h.1)
  have hφ_k₀ (s : ℝ≥0) : φ s k₀ = Δ k₀ s := funext fun ω ↦ by
    rcases hk₀_case with ⟨_, hJ⟩ | ⟨_, hI⟩
    · simp [φ, hJ]
    · simp [φ, hI]
  have hφm (s : ℝ≥0) (i : ι) : StronglyMeasurable[ℱ i s] (φ s i) := by
    by_cases hIJ : i ∈ I ∧ i ∈ J <;> simp only [φ, hIJ]
    · exact (hΔm i s).mul (hΔm i s)
    · exact hΔm i s
  have hφint (s : ℝ≥0) (i : ι) : Integrable (φ s i) P := by
    by_cases hIJ : i ∈ I ∧ i ∈ J <;> simp only [φ, hIJ]
    · exact hΔsq_int i hIJ.1 hIJ.2 s
    · exact hΔint i s
  let F : S → Ω → ℝ := fun s ω ↦
    if u < s.1 ∧ s.1 ≤ t then (∏ i ∈ I, Δ i s.1 ω) * (∏ j ∈ J, Δ j s.1 ω) else 0
  have hF_int (s : S) : Integrable (F s) P := by
    by_cases hs : u < s.1 ∧ s.1 ≤ t
    · rw [show F s = fun ω ↦ ∏ i ∈ K, φ s.1 i ω from
        funext fun ω ↦ by dsimp only [F]; rw [ite_eq_left hs, hprod_eq]]
      exact integrable_finset_prod_of_iIndep (fun i ↦ iSup_le (ℱ i).le) hInd K
        (fun i _ ↦ (hφm s.1 i).mono (le_iSup (ℱ i) s.1)) (fun i _ ↦ hφint s.1 i)
    · rw [show F s = 0 from funext fun ω ↦ by simp [F, hs]]; exact integrable_zero _ _ _
  have hF_ce0 (s : S) : P[F s | Filtration.joinᵢ ℱ u] =ᵐ[P] 0 := by
    by_cases hs : u < s.1 ∧ s.1 ≤ t
    · rw [show F s = fun ω ↦ ∏ i ∈ K, φ s.1 i ω from
        funext fun ω ↦ by dsimp only [F]; rw [ite_eq_left hs, hprod_eq]]
      exact condExp_prod_eq_zero_of_indep_condExp_zero hInd hk₀_K (fun i _ ↦ hφm s.1 i)
        (fun i _ ↦ hφint s.1 i) (by rw [hφ_k₀ s.1]; exact hjump0 k₀ u s.1 hs.1)
    · rw [show F s = 0 from funext fun ω ↦ by simp [F, hs], condExp_zero]
  have hF_sum_pw (ω : Ω) : Summable fun s : S ↦ F s ω := by
    have hsub : Summable fun s : ℝ≥0 ↦
        if u < s ∧ s ≤ t then (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) else 0 :=
      Summable.of_norm_bounded (g := fun s : ℝ≥0 ↦
          ‖if s ≤ t then (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) else 0‖)
        (hsum_pw ω).norm fun s ↦ by
          by_cases hst : s ≤ t
          · by_cases hus : u < s
            · simp [hst, hus]
            · simp only [hst, hus, false_and, ↓reduceIte, norm_zero, norm_nonneg]
          · simp [hst]
    exact hsub.comp_injective Subtype.val_injective
  have hdiff_eq :
      (fun ω ↦ jointIteratedJumpBracket Δ I J t ω - jointIteratedJumpBracket Δ I J u ω) =
        fun ω ↦ ∑' s : S, F s ω := funext fun ω ↦ by
    rw [jointIteratedJumpBracket_apply, jointIteratedJumpBracket_apply,
      tsum_ite_le_sub hut (hsum_pw ω)]
    exact tsum_eq_tsum_subtype_of_support_subset fun s hs ↦ by
      by_cases h : u < s ∧ s ≤ t <;> simp [h, hsupp s hs ω]
  rw [hdiff_eq]
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.joinᵢ ℱ).le u)
    (integrable_tsum_of_summable_integral_norm hF_int hF_sum_pw hsum_int)
    (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero).symm
  have hF_sum_A : Summable fun s : S ↦ ∫ ω, ‖F s ω‖ ∂(P.restrict A) :=
    Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun s ↦ setIntegral_le_integral (hF_int s).norm (.of_forall fun _ ↦ norm_nonneg _)) hsum_int
  rw [← integral_tsum_of_summable_integral_norm (fun s ↦ (hF_int s).integrableOn) hF_sum_A]
  simp only [integral_zero]
  rw [show (fun s : S ↦ ∫ ω in A, F s ω ∂P) = fun _ ↦ 0 from funext fun s ↦ by
    rw [← setIntegral_condExp ((Filtration.joinᵢ ℱ).le u) (hF_int s) hA,
      setIntegral_congr_ae ((Filtration.joinᵢ ℱ).le u A hA) ((hF_ce0 s).mono fun _ hω _ ↦ hω)]
    simp]; simp

/-- **Martingale property of `iteratedJumpBracket` under `Filtration.joinᵢ`**:
for any nonempty finite `J : Finset ι` of mutually independent filtrations `ℱ`, under countable
jump support `S` and dominated summability, `iteratedJumpBracket Δ J` is a
`(Filtration.joinᵢ ℱ, P)`-martingale. -/
theorem martingale_iteratedJumpBracket_joinᵢ
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ι → Filtration ℝ≥0 mΩ}
    (hInd : iIndep (fun i ↦ ⨆ s, ℱ i s) P) {Δ : ι → ℝ≥0 → Ω → ℝ}
    {J : Finset ι} (hJ : J.Nonempty) {S : Set ℝ≥0} (hS_count : S.Countable)
    (hsupp : ∀ s, s ∉ S → ∀ ω, ∏ i ∈ J, Δ i s ω = 0)
    (hΔm : ∀ i s, StronglyMeasurable[ℱ i s] (Δ i s))
    (hΔint : ∀ i s, Integrable (Δ i s) P)
    (hjump0 : ∀ i u s, u < s → P[Δ i s | ℱ i u] =ᵐ[P] 0)
    (hsum_pw : ∀ t ω, Summable fun s : ℝ≥0 ↦ if s ≤ t then ∏ i ∈ J, Δ i s ω else 0)
    (hsum_int : ∀ t, Summable fun s : S ↦
      ∫ ω, ‖if s.1 ≤ t then ∏ i ∈ J, Δ i s.1 ω else 0‖ ∂P) :
    Martingale (iteratedJumpBracket Δ J) (Filtration.joinᵢ ℱ) P := by
  classical
  have : Countable S := hS_count.to_subtype
  have hsub_eq (t : ℝ≥0) : iteratedJumpBracket Δ J t =
      fun ω ↦ ∑' s : S, if s.1 ≤ t then ∏ i ∈ J, Δ i s.1 ω else 0 := funext fun ω ↦ by
    rw [iteratedJumpBracket_apply]
    exact tsum_eq_tsum_subtype_of_support_subset fun s hs ↦ by
      by_cases h : s ≤ t <;> simp [h, hsupp s hs ω]
  have hadapt : StronglyAdapted (Filtration.joinᵢ ℱ) (iteratedJumpBracket Δ J) := fun t ↦ by
    rw [hsub_eq t]
    exact stronglyMeasurable_tsum_countable (fun s ↦ by
      by_cases hst : s.1 ≤ t <;> simp only [hst, ↓reduceIte]
      · exact Finset.stronglyMeasurable_fun_prod J fun i _ ↦
          ((hΔm i s.1).mono ((ℱ i).mono hst)).mono (Filtration.le_joinᵢ ℱ i t)
      · exact stronglyMeasurable_const)
      fun ω ↦ (hsum_pw t ω).comp_injective Subtype.val_injective
  have hterm_int (t : ℝ≥0) (s : S) :
      Integrable (fun ω ↦ if s.1 ≤ t then ∏ i ∈ J, Δ i s.1 ω else 0) P := by
    by_cases hst : s.1 ≤ t <;> simp only [hst, ↓reduceIte]
    · exact integrable_finset_prod_of_iIndep (fun i ↦ iSup_le (ℱ i).le) hInd J
        (fun i _ ↦ (hΔm i s.1).mono (le_iSup (ℱ i) s.1)) (fun i _ ↦ hΔint i s.1)
    · exact integrable_zero _ _ _
  have hint (t : ℝ≥0) : Integrable (iteratedJumpBracket Δ J t) P := by
    rw [hsub_eq t]
    exact integrable_tsum_of_summable_integral_norm (hterm_int t)
      (fun ω ↦ (hsum_pw t ω).comp_injective Subtype.val_injective) (hsum_int t)
  refine ⟨hadapt, fun u t hut ↦ ?_⟩
  have hzero : P[iteratedJumpBracket Δ J t - iteratedJumpBracket Δ J u |
      Filtration.joinᵢ ℱ u] =ᵐ[P] 0 := by
    have hEqJ : iteratedJumpBracket Δ J = jointIteratedJumpBracket Δ J ∅ :=
      funext fun _ ↦ funext fun _ ↦ by
        simp [iteratedJumpBracket_apply, jointIteratedJumpBracket_apply]
    change P[fun ω ↦ iteratedJumpBracket Δ J t ω - iteratedJumpBracket Δ J u ω |
        Filtration.joinᵢ ℱ u] =ᵐ[P] 0
    rw [hEqJ]
    refine condExp_jointIteratedJumpBracket_sub_ae_eq_zero_of_ne hInd hJ.ne_empty hS_count
      (fun s hs ω ↦ by simpa using hsupp s hs ω) hΔm hΔint
      (fun _ _ hi ↦ absurd hi (Finset.notMem_empty _)) hjump0 hut
      (fun ω ↦ by simpa using hsum_pw t ω) ?_
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun s ↦ integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hterm_int t s).norm
        (.of_forall fun ω ↦ by
          by_cases hst : s.1 ≤ t
          · by_cases hus : u < s.1
            · simp [hst, hus]
            · simp only [hst, hus, false_and, ↓reduceIte, norm_zero, norm_nonneg]
          · simp [hst])) (hsum_int t)
  have hsub := condExp_sub (hint t) (hint u) (Filtration.joinᵢ ℱ u)
  have hself := condExp_of_stronglyMeasurable ((Filtration.joinᵢ ℱ).le u) (hadapt u) (hint u)
  filter_upwards [hzero, hsub] with ω h0 hs
  simp only [Pi.sub_apply, Pi.zero_apply] at h0 hs; rw [hself] at hs; linarith

/-- **Strong orthogonality of distinct iterated jump brackets**:
if `I ≠ J` and `jointIteratedJumpBracket Δ I J` is a covariation bracket for the `L²`-martingales
`iteratedJumpBracket Δ I` and `iteratedJumpBracket Δ J` (at least one vanishing at `0`), then
they are strongly orthogonal martingales under `Filtration.joinᵢ ℱ`. -/
theorem isStronglyOrthogonalMartingales_iteratedJumpBracket_of_ne
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : ι → Filtration ℝ≥0 mΩ}
    (hInd : iIndep (fun i ↦ ⨆ s, ℱ i s) P) {Δ : ι → ℝ≥0 → Ω → ℝ}
    {I J : Finset ι} (hne : I ≠ J) {S : Set ℝ≥0} (hS_count : S.Countable)
    (hsupp : ∀ s, s ∉ S → ∀ ω, (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) = 0)
    (hΔm : ∀ i s, StronglyMeasurable[ℱ i s] (Δ i s))
    (hΔint : ∀ i s, Integrable (Δ i s) P)
    (hΔsq_int : ∀ i, i ∈ I → i ∈ J → ∀ s, Integrable (fun ω ↦ Δ i s ω * Δ i s ω) P)
    (hjump0 : ∀ i u s, u < s → P[Δ i s | ℱ i u] =ᵐ[P] 0)
    (hsum_pw : ∀ t ω, Summable fun s : ℝ≥0 ↦
      if s ≤ t then (∏ i ∈ I, Δ i s ω) * (∏ j ∈ J, Δ j s ω) else 0)
    (hsum_int : ∀ u t, u ≤ t → Summable fun s : S ↦
      ∫ ω, ‖if u < s.1 ∧ s.1 ≤ t then (∏ i ∈ I, Δ i s.1 ω) * (∏ j ∈ J, Δ j s.1 ω) else 0‖ ∂P)
    (hMI : IsL2Martingale (Filtration.joinᵢ ℱ) P (iteratedJumpBracket Δ I))
    (hMJ : IsL2Martingale (Filtration.joinᵢ ℱ) P (iteratedJumpBracket Δ J))
    (hcov : IsCovariationBracket (Filtration.joinᵢ ℱ) P 0
      (iteratedJumpBracket Δ I) (iteratedJumpBracket Δ J) (jointIteratedJumpBracket Δ I J))
    (hinit : iteratedJumpBracket Δ I 0 =ᵐ[P] 0 ∨ iteratedJumpBracket Δ J 0 =ᵐ[P] 0) :
    IsStronglyOrthogonalMartingales (Filtration.joinᵢ ℱ) P 0
      (iteratedJumpBracket Δ I) (iteratedJumpBracket Δ J) := by
  have hJ_mg : Martingale (jointIteratedJumpBracket Δ I J) (Filtration.joinᵢ ℱ) P :=
    ⟨hcov.1, fun u t hut ↦ by
      have hzero : P[jointIteratedJumpBracket Δ I J t - jointIteratedJumpBracket Δ I J u |
          Filtration.joinᵢ ℱ u] =ᵐ[P] 0 :=
        condExp_jointIteratedJumpBracket_sub_ae_eq_zero_of_ne hInd hne hS_count hsupp
          hΔm hΔint hΔsq_int hjump0 hut (hsum_pw t) (hsum_int u t hut)
      have hsub := condExp_sub (hcov.2.1 t) (hcov.2.1 u) (Filtration.joinᵢ ℱ u)
      have hself :=
        condExp_of_stronglyMeasurable ((Filtration.joinᵢ ℱ).le u) (hcov.1 u) (hcov.2.1 u)
      filter_upwards [hzero, hsub] with ω h0 hs
      simp only [Pi.sub_apply, Pi.zero_apply] at h0 hs; rw [hself] at hs; linarith⟩
  have hprod_mg : Martingale
      (fun t ω ↦ iteratedJumpBracket Δ I t ω * iteratedJumpBracket Δ J t ω -
        (0 : ℝ≥0 → Ω → ℝ) t ω) (Filtration.joinᵢ ℱ) P := by
    rw [show (fun t ω ↦ iteratedJumpBracket Δ I t ω * iteratedJumpBracket Δ J t ω -
          (0 : ℝ≥0 → Ω → ℝ) t ω) =
        (fun t ω ↦ iteratedJumpBracket Δ I t ω * iteratedJumpBracket Δ J t ω -
          jointIteratedJumpBracket Δ I J t ω) + jointIteratedJumpBracket Δ I J from
      funext fun _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, Pi.zero_apply, sub_zero, sub_add_cancel]]
    exact hcov.2.2.2.2.2.add hJ_mg
  exact (isStronglyOrthogonalMartingales_iff_isCovariationBracket_zero (fun _ ↦ bot_le) hinit).mpr
    ⟨hMI, hMJ, stronglyAdapted_zero ℝ _, fun _ ↦ integrable_zero _ _ _, EventuallyEq.rfl,
      hMI.2, hMJ.2, hprod_mg⟩

/-- **Martingale property of the multidimensional pure-jump triple bracket**:
for independent filtrations `ℱ, ℋ`, `ℱ`-adapted jump processes `Δ₁, Δ₂`, and an `ℋ`-adapted jump
process `Δ₃` with `P[Δ₃ s | ℋ u] =ᵐ[P] 0` for `u < s` supported on a countable jump schedule `S`
with dominated summability, `pureJumpTripleBracket Δ₁ Δ₂ Δ₃` is an `(ℱ.join₂ ℋ, P)`-martingale. -/
theorem martingale_pureJumpTripleBracket_join₂
    {ℱ ℋ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hInd : Indep (⨆ s, ℱ s) (⨆ s, ℋ s) P)
    {Δ₁ Δ₂ Δ₃ : ℝ≥0 → Ω → ℝ} {S : Set ℝ≥0} (hS_count : S.Countable)
    (hsupp : ∀ s, s ∉ S → ∀ ω, Δ₁ s ω * Δ₂ s ω * Δ₃ s ω = 0)
    (hΔ₁m : ∀ s, StronglyMeasurable[ℱ s] (Δ₁ s))
    (hΔ₂m : ∀ s, StronglyMeasurable[ℱ s] (Δ₂ s))
    (hΔ₃m : ∀ s, StronglyMeasurable[ℋ s] (Δ₃ s))
    (hΔ₁₂_int : ∀ s, Integrable (fun ω ↦ Δ₁ s ω * Δ₂ s ω) P)
    (hΔ₃_int : ∀ s, Integrable (Δ₃ s) P)
    (hjump0 : ∀ u s, u < s → P[Δ₃ s | ℋ u] =ᵐ[P] 0)
    (hsum_pw : ∀ t ω, Summable fun s : ℝ≥0 ↦ if s ≤ t then Δ₁ s ω * Δ₂ s ω * Δ₃ s ω else 0)
    (hsum_int : ∀ t, Summable fun s : S ↦
      ∫ ω, ‖if s.1 ≤ t then Δ₁ s.1 ω * Δ₂ s.1 ω * Δ₃ s.1 ω else 0‖ ∂P) :
    Martingale (pureJumpTripleBracket Δ₁ Δ₂ Δ₃) (ℱ.join₂ ℋ) P := by
  have : Countable S := hS_count.to_subtype
  let 𝒢 : Fin 2 → Filtration ℝ≥0 mΩ := ![ℱ, ℋ]
  have h𝒢_join : Filtration.joinᵢ 𝒢 = ℱ.join₂ ℋ := by
    refine Filtration.ext (funext fun t ↦ ?_)
    rw [Filtration.joinᵢ_apply, Filtration.join₂_apply]
    refine le_antisymm (iSup_le fun i ↦ by fin_cases i; exacts [le_sup_left, le_sup_right])
      (sup_le (le_iSup (fun i : Fin 2 ↦ 𝒢 i t) 0) (le_iSup (fun i : Fin 2 ↦ 𝒢 i t) 1))
  have hiInd : iIndep (fun i : Fin 2 ↦ ⨆ s, 𝒢 i s) P := by
    rw [iIndep_iff]
    intro S f hf
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · have hS : S = {0, 1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS
      rw [Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1),
        show (⋂ i ∈ ({0, 1} : Finset (Fin 2)), f i) = f 0 ∩ f 1 by ext x; simp]
      exact (Indep_iff _ _ _).mp hInd (f 0) (f 1) (hf 0 (by simp)) (hf 1 (by simp))
    · have hS : S = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
    · have hS : S = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      subst hS; simp
  let Δ : Fin 2 → ℝ≥0 → Ω → ℝ := ![fun s ω ↦ Δ₁ s ω * Δ₂ s ω, Δ₃]
  have hproc_eq : pureJumpTripleBracket Δ₁ Δ₂ Δ₃ = iteratedJumpBracket Δ Finset.univ := by
    ext t ω
    simp only [pureJumpTripleBracket_apply, iteratedJumpBracket_apply, Fin.prod_univ_two, Δ,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hproc_eq, ← h𝒢_join]
  have hsub_eq (t : ℝ≥0) : iteratedJumpBracket Δ Finset.univ t =
      fun ω ↦ ∑' s : S, if s.1 ≤ t then Δ₁ s.1 ω * Δ₂ s.1 ω * Δ₃ s.1 ω else 0 := funext fun ω ↦ by
    rw [← congrFun (congrFun hproc_eq t) ω, pureJumpTripleBracket_apply]
    exact tsum_eq_tsum_subtype_of_support_subset fun s hs ↦ by
      by_cases h : s ≤ t <;> simp [h, hsupp s hs ω]
  have hterm_int (s : ℝ≥0) : Integrable (fun ω ↦ Δ₁ s ω * Δ₂ s ω * Δ₃ s ω) P := by
    have hIF : IndepFun (fun ω ↦ Δ₁ s ω * Δ₂ s ω) (Δ₃ s) P :=
      indep_of_indep_of_le hInd
        (((hΔ₁m s).mul (hΔ₂m s)).mono (le_iSup ℱ s)).measurable.comap_le
        ((hΔ₃m s).mono (le_iSup ℋ s)).measurable.comap_le
    exact hIF.integrable_mul (hΔ₁₂_int s) (hΔ₃_int s)
  have hadapt : StronglyAdapted (Filtration.joinᵢ 𝒢) (iteratedJumpBracket Δ Finset.univ) :=
    fun t ↦ by
      rw [hsub_eq t, h𝒢_join]
      exact stronglyMeasurable_tsum_countable (fun s ↦ by
        by_cases hst : s.1 ≤ t <;> simp only [hst, ↓reduceIte]
        · exact ((((hΔ₁m s.1).mul (hΔ₂m s.1)).mono (ℱ.mono hst)).mono
              (Filtration.le_join₂_left ℱ ℋ t)).mul
            (((hΔ₃m s.1).mono (ℋ.mono hst)).mono (Filtration.le_join₂_right ℱ ℋ t))
        · exact stronglyMeasurable_const)
        fun ω ↦ (hsum_pw t ω).comp_injective Subtype.val_injective
  have hint (t : ℝ≥0) : Integrable (iteratedJumpBracket Δ Finset.univ t) P := by
    rw [hsub_eq t]
    exact integrable_tsum_of_summable_integral_norm (fun s ↦ by
      by_cases hst : s.1 ≤ t <;> simp only [hst, ↓reduceIte]
      · exact hterm_int s.1
      · exact integrable_zero _ _ _)
      (fun ω ↦ (hsum_pw t ω).comp_injective Subtype.val_injective) (hsum_int t)
  refine ⟨hadapt, fun u t hut ↦ ?_⟩
  let F : S → Ω → ℝ := fun s ω ↦
    if u < s.1 ∧ s.1 ≤ t then Δ₁ s.1 ω * Δ₂ s.1 ω * Δ₃ s.1 ω else 0
  have hF_int (s : S) : Integrable (F s) P := by
    by_cases hs : u < s.1 ∧ s.1 ≤ t <;> simp only [F, hs, ↓reduceIte]
    · exact hterm_int s.1
    · exact integrable_zero _ _ _
  have hF_ce0 (s : S) : P[F s | Filtration.joinᵢ 𝒢 u] =ᵐ[P] 0 := by
    by_cases hs : u < s.1 ∧ s.1 ≤ t
    · rw [show F s = fun ω ↦ ∏ i ∈ (Finset.univ : Finset (Fin 2)), Δ i s.1 ω from
        funext fun ω ↦ by simp [F, hs, Fin.prod_univ_two, Δ]]
      exact condExp_prod_eq_zero_of_indep_condExp_zero hiInd (k₀ := (1 : Fin 2)) (Finset.mem_univ 1)
        (fun i _ ↦ by fin_cases i; exacts [(hΔ₁m s.1).mul (hΔ₂m s.1), hΔ₃m s.1])
        (fun i _ ↦ by fin_cases i; exacts [hΔ₁₂_int s.1, hΔ₃_int s.1])
        (by simpa [Δ, 𝒢] using hjump0 u s.1 hs.1)
    · rw [show F s = 0 from funext fun ω ↦ by simp [F, hs], condExp_zero]
  have hF_sum : Summable fun s : S ↦ ∫ ω, ‖F s ω‖ ∂P := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun s ↦ ?_)
      (hsum_int t)
    refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) ?_ (.of_forall fun ω ↦ ?_)
    · by_cases hst : s.1 ≤ t <;> simp only [hst, ↓reduceIte]
      · exact (hterm_int s.1).norm
      · exact (integrable_zero _ _ _).norm
    · by_cases hst : s.1 ≤ t
      · by_cases hus : u < s.1
        · simp [F, hst, hus]
        · simp only [F, hst, hus, false_and, ↓reduceIte, norm_zero, norm_nonneg]
      · simp [F, hst]
  have hF_sum_pw (ω : Ω) : Summable fun s : S ↦ F s ω := by
    have hsub : Summable fun s : ℝ≥0 ↦
        if u < s ∧ s ≤ t then Δ₁ s ω * Δ₂ s ω * Δ₃ s ω else 0 :=
      Summable.of_norm_bounded (g := fun s : ℝ≥0 ↦
          ‖if s ≤ t then Δ₁ s ω * Δ₂ s ω * Δ₃ s ω else 0‖)
        (hsum_pw t ω).norm fun s ↦ by
          by_cases hst : s ≤ t
          · by_cases hus : u < s
            · simp [hst, hus]
            · simp only [hst, hus, false_and, ↓reduceIte, norm_zero, norm_nonneg]
          · simp [hst]
    exact hsub.comp_injective Subtype.val_injective
  have hdiff_eq :
      (iteratedJumpBracket Δ Finset.univ t - iteratedJumpBracket Δ Finset.univ u) =
        fun ω ↦ ∑' s : S, F s ω := funext fun ω ↦ by
    change iteratedJumpBracket Δ Finset.univ t ω - iteratedJumpBracket Δ Finset.univ u ω = _
    rw [← congrFun (congrFun hproc_eq t) ω, ← congrFun (congrFun hproc_eq u) ω,
      pureJumpTripleBracket_apply, pureJumpTripleBracket_apply, tsum_ite_le_sub hut (hsum_pw t ω)]
    exact tsum_eq_tsum_subtype_of_support_subset fun s hs ↦ by
      by_cases h : u < s ∧ s ≤ t <;> simp [h, hsupp s hs ω]
  have hdiff0 : P[iteratedJumpBracket Δ Finset.univ t -
      iteratedJumpBracket Δ Finset.univ u | Filtration.joinᵢ 𝒢 u] =ᵐ[P] 0 := by
    rw [hdiff_eq]
    refine (ae_eq_condExp_of_forall_setIntegral_eq ((Filtration.joinᵢ 𝒢).le u)
      (integrable_tsum_of_summable_integral_norm hF_int hF_sum_pw hF_sum)
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero).symm
    have hF_sum_A : Summable fun s : S ↦ ∫ ω, ‖F s ω‖ ∂(P.restrict A) :=
      Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun s ↦ setIntegral_le_integral (hF_int s).norm (.of_forall fun _ ↦ norm_nonneg _)) hF_sum
    rw [← integral_tsum_of_summable_integral_norm (fun s ↦ (hF_int s).integrableOn) hF_sum_A]
    simp only [integral_zero]
    rw [show (fun s : S ↦ ∫ ω in A, F s ω ∂P) = fun _ ↦ 0 from funext fun s ↦ by
      rw [← setIntegral_condExp ((Filtration.joinᵢ 𝒢).le u) (hF_int s) hA,
        setIntegral_congr_ae ((Filtration.joinᵢ 𝒢).le u A hA) ((hF_ce0 s).mono fun _ hω _ ↦ hω)]
      simp]; simp
  have hsub := condExp_sub (hint t) (hint u) (Filtration.joinᵢ 𝒢 u)
  have hu := condExp_of_stronglyMeasurable ((Filtration.joinᵢ 𝒢).le u) (hadapt u) (hint u)
  filter_upwards [hsub, hdiff0] with ω hs h0
  rw [Pi.sub_apply, hu] at hs; simp only [Pi.zero_apply] at h0; linarith

end IteratedJumpOrthogonality

end MeasureTheory

/-! ### 3. Continuous-plus-pure-jump covariation decomposition -/

namespace ProbabilityTheory

open MeasureTheory

section CovariationJumpDecomp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Continuous-plus-pure-jump covariation decomposition**: `covar` is a covariation bracket for
`(M, N)` starting at `0`, `M` and `N` are `P`-a.s. càdlàg, `contCovar` is `P`-a.s. continuous,
`ΔM` and `ΔN` coincide `P`-a.s. at every time with `jumpProcess M` and `jumpProcess N`, and
`covar t =ᵐ[P] contCovar t + pureJumpBracket ΔM ΔN t` for every `t : ℝ≥0`. -/
def IsCovariationJumpDecomp (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω)
    (M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCovariationBracket ℱ P 0 M N covar ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun t ↦ N t ω)) ∧
    (∀ᵐ ω ∂P, Continuous (fun t ↦ contCovar t ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ΔM t ω = jumpProcess M t ω) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ΔN t ω = jumpProcess N t ω) ∧
    ∀ t : ℝ≥0, covar t =ᵐ[P] fun ω ↦ contCovar t ω + pureJumpBracket ΔM ΔN t ω

@[simp, grind =] theorem isCovariationJumpDecomp_iff {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ} :
    IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN ↔
      IsCovariationBracket ℱ P 0 M N covar ∧
        (∀ᵐ ω ∂P, IsCadlag (fun t ↦ M t ω)) ∧
        (∀ᵐ ω ∂P, IsCadlag (fun t ↦ N t ω)) ∧
        (∀ᵐ ω ∂P, Continuous (fun t ↦ contCovar t ω)) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ΔM t ω = jumpProcess M t ω) ∧
        (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ΔN t ω = jumpProcess N t ω) ∧
        ∀ t : ℝ≥0, covar t =ᵐ[P] fun ω ↦ contCovar t ω + pureJumpBracket ΔM ΔN t ω := Iff.rfl

theorem IsCovariationJumpDecomp.symm {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN) :
    IsCovariationJumpDecomp ℱ P N M contCovar covar ΔN ΔM :=
  ⟨h.1.symm, h.2.2.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.1,
    fun t ↦ by rw [pureJumpBracket_comm]; exact h.2.2.2.2.2.2 t⟩

/-- The continuous covariation part `contCovar` automatically vanishes `P`-a.e. at `t = 0`. -/
theorem IsCovariationJumpDecomp.contCovar_zero_ae_eq {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN) :
    contCovar 0 =ᵐ[P] 0 := by
  filter_upwards [h.1.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2 0] with ω hc0 hΔM hdec
  have hM0 : ΔM 0 ω = 0 := (hΔM 0).trans (jumpProcess_bot M ω)
  have hj0 : pureJumpBracket ΔM ΔN 0 ω = 0 := pureJumpBracket_zero_time (Or.inl hM0)
  simp only [Pi.zero_apply] at hc0 ⊢
  linarith

/-- **Indistinguishability of the continuous covariation part**: any two decompositions of the same
`(M, N, covar)` have `P`-a.s. identical continuous covariation paths at every time `t : ℝ≥0`. -/
theorem IsCovariationJumpDecomp.contCovar_indistinguishable_of_eq {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {M N C₁ C₂ covar ΔM₁ ΔN₁ ΔM₂ ΔN₂ : ℝ≥0 → Ω → ℝ}
    (h₁ : IsCovariationJumpDecomp ℱ P M N C₁ covar ΔM₁ ΔN₁)
    (h₂ : IsCovariationJumpDecomp ℱ P M N C₂ covar ΔM₂ ΔN₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, C₁ t ω = C₂ t ω := by
  have hrat : ∀ q : ℚ, C₁ (Real.toNNReal (q : ℝ)) =ᵐ[P] C₂ (Real.toNNReal (q : ℝ)) := fun q ↦ by
    filter_upwards [h₁.2.2.2.2.1, h₁.2.2.2.2.2.1, h₂.2.2.2.2.1, h₂.2.2.2.2.2.1,
      h₁.2.2.2.2.2.2 (Real.toNNReal (q : ℝ)), h₂.2.2.2.2.2.2 (Real.toNNReal (q : ℝ))]
      with ω hM1 hN1 hM2 hN2 hd1 hd2
    have hpj : pureJumpBracket ΔM₁ ΔN₁ (Real.toNNReal (q : ℝ)) ω =
        pureJumpBracket ΔM₂ ΔN₂ (Real.toNNReal (q : ℝ)) ω := by
      simp only [pureJumpBracket_apply]
      refine tsum_congr fun s ↦ ?_
      by_cases hs : s ≤ Real.toNNReal (q : ℝ) <;> simp [hs, hM1 s, hN1 s, hM2 s, hN2 s]
    linarith
  have hdense : Dense (Set.range (fun q : ℚ ↦ Real.toNNReal (q : ℝ))) := by
    rw [dense_iff_inter_open]
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    rcases Metric.isOpen_iff.mp hU x hx with ⟨ε, hε, hball⟩
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (x : ℝ) hε)
    have hq_nn : (0 : ℝ) ≤ (q : ℝ) := le_trans (NNReal.coe_nonneg x) hq1.le
    refine ⟨Real.toNNReal (q : ℝ), hball ?_, ⟨q, rfl⟩⟩
    rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal (q : ℝ) hq_nn, abs_lt]
    constructor <;> linarith
  filter_upwards [h₁.2.2.2.1, h₂.2.2.2.1, ae_all_iff.mpr hrat] with ω hC1 hC2 hq t
  have hsub : Set.range (fun q : ℚ ↦ Real.toNNReal (q : ℝ)) ⊆ {s : ℝ≥0 | C₁ s ω = C₂ s ω} := by
    rintro _ ⟨q, rfl⟩; exact hq q
  exact (isClosed_eq hC1 hC2).closure_subset_iff.mpr hsub (by rw [hdense.closure_eq]; trivial)

/-- If `M` has `P`-a.s. continuous paths, `pureJumpBracket ΔM ΔN` vanishes identically `P`-a.s. -/
theorem IsCovariationJumpDecomp.pureJumpBracket_ae_eq_zero_of_continuous_left
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN)
    (hMcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, pureJumpBracket ΔM ΔN t ω = 0 := by
  filter_upwards [h.2.2.2.2.1, hMcont] with ω hΔM hcM t
  rw [pureJumpBracket_apply]
  refine (tsum_congr fun s ↦ ?_).trans tsum_zero
  by_cases hs : s ≤ t
  · rw [ite_eq_left hs, hΔM s, jumpProcess_eq_zero_of_continuousAt (hcM.continuousAt), zero_mul]
  · rw [ite_eq_right hs]

/-- If `M` has `P`-a.s. continuous paths, `covar` reduces to its continuous part `contCovar`. -/
theorem IsCovariationJumpDecomp.covar_ae_eq_contCovar_of_continuous_left
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN)
    (hMcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ M t ω)) (t : ℝ≥0) :
    covar t =ᵐ[P] contCovar t := by
  filter_upwards [h.2.2.2.2.2.2 t,
    h.pureJumpBracket_ae_eq_zero_of_continuous_left hMcont] with ω hdec hj0
  rw [hdec, hj0 t, add_zero]

/-- When `contCovar = 0` `P`-a.e., the covariation bracket reduces to `pureJumpBracket ΔM ΔN`. -/
theorem IsCovariationJumpDecomp.isCovariationBracket_pureJumpBracket
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN)
    (hcont0 : ∀ t : ℝ≥0, contCovar t =ᵐ[P] 0)
    (hjump_sa : StronglyAdapted ℱ (pureJumpBracket ΔM ΔN))
    (hMN_sa : ∀ t, StronglyMeasurable[ℱ t] (fun ω ↦ M t ω * N t ω)) :
    IsCovariationBracket ℱ P 0 M N (pureJumpBracket ΔM ΔN) :=
  h.1.congr hjump_sa (fun _ ↦ EventuallyEq.rfl) (fun _ ↦ EventuallyEq.rfl)
    (fun t ↦ by filter_upwards [h.2.2.2.2.2.2 t, hcont0 t] with ω hc h0
                simp only [Pi.zero_apply] at h0; rw [hc, h0, zero_add]) hMN_sa

/-- If `contCovar = 0` a.e. and `pureJumpBracket ΔM ΔN` is a martingale, `M` and `N` are strongly
orthogonal martingales. -/
theorem IsCovariationJumpDecomp.isStronglyOrthogonalMartingales_of_martingale_jump
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN)
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N)
    (hcont0 : ∀ t : ℝ≥0, contCovar t =ᵐ[P] 0)
    (hjump_mg : Martingale (pureJumpBracket ΔM ΔN) ℱ P)
    (hinit : M 0 =ᵐ[P] 0 ∨ N 0 =ᵐ[P] 0) :
    IsStronglyOrthogonalMartingales ℱ P 0 M N := by
  have hcov_j := h.isCovariationBracket_pureJumpBracket hcont0 hjump_mg.stronglyAdapted
    fun t ↦ (hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t)
  have hprod_mg : Martingale (fun t ω ↦ M t ω * N t ω - (0 : ℝ≥0 → Ω → ℝ) t ω) ℱ P := by
    have hEq : (fun t ω ↦ M t ω * N t ω - (0 : ℝ≥0 → Ω → ℝ) t ω) =
        (fun t ω ↦ M t ω * N t ω - pureJumpBracket ΔM ΔN t ω) + pureJumpBracket ΔM ΔN := by
      ext t ω; simp only [Pi.add_apply, Pi.zero_apply, sub_zero, sub_add_cancel]
    rw [hEq]; exact hcov_j.2.2.2.2.2.add hjump_mg
  exact (isStronglyOrthogonalMartingales_iff_isCovariationBracket_zero (fun _ ↦ bot_le) hinit).mpr
    ⟨hM, hN, stronglyAdapted_zero ℝ ℱ, fun _ ↦ integrable_zero _ _ _, EventuallyEq.rfl,
      hM.2, hN.2, hprod_mg⟩

/-- If both `contCovar` and `pureJumpBracket ΔM ΔN` vanish `P`-a.e., `M` and `N` are strongly
orthogonal martingales. -/
theorem IsCovariationJumpDecomp.isStronglyOrthogonalMartingales_of_zero_jump
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {M N contCovar covar ΔM ΔN : ℝ≥0 → Ω → ℝ}
    (h : IsCovariationJumpDecomp ℱ P M N contCovar covar ΔM ΔN)
    (hM : IsL2Martingale ℱ P M) (hN : IsL2Martingale ℱ P N)
    (hcont0 : ∀ t : ℝ≥0, contCovar t =ᵐ[P] 0)
    (hjump0 : ∀ t : ℝ≥0, pureJumpBracket ΔM ΔN t =ᵐ[P] 0)
    (hinit : M 0 =ᵐ[P] 0 ∨ N 0 =ᵐ[P] 0) :
    IsStronglyOrthogonalMartingales ℱ P 0 M N :=
  (isStronglyOrthogonalMartingales_iff_isCovariationBracket_zero (fun _ ↦ bot_le) hinit).mpr
    ⟨hM, hN, h.1.congr (stronglyAdapted_zero ℝ ℱ) (fun _ ↦ EventuallyEq.rfl)
      (fun _ ↦ EventuallyEq.rfl)
      (fun t ↦ by filter_upwards [h.2.2.2.2.2.2 t, hcont0 t, hjump0 t] with ω hc h0 hj
                  simp only [Pi.zero_apply] at h0 hj ⊢; rw [hc, h0, hj, add_zero]; rfl)
      (fun t ↦ (hM.1.stronglyMeasurable t).mul (hN.1.stronglyMeasurable t))⟩

end CovariationJumpDecomp

end ProbabilityTheory
