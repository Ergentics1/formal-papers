module

public import PaperLib.Probability.FiltrationEnlargement.Decoupling.Core

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Decoupling Probability Measures, Iterated Jump Brackets, and Filtration Multiplicity

This module publicly re-exports `PaperLib.Probability.FiltrationEnlargement.Decoupling.Core`
(product and Amendinger decoupling probability measures, Jacod conditional densities, martingale
transfer under initial enlargement, pure-jump and iterated jump brackets, and càdlàg/jump-linked
covariation decomposition) and develops:
1. **Davis–Varaiya martingale multiplicity and Duffie spanning number**:
   `ProbabilityTheory.IsMartingaleGeneratingFamily`,
   `ProbabilityTheory.davisVaraiyaMultiplicity`, `ProbabilityTheory.duffieSpanningNumber`,
   measure-agreement invariance, single-jump finite-space multiplicity, exact `2^d - 1` / `2^d`
   multiplicity of the `d`-coin simultaneous-jump join via iterated jump brackets, and
   simultaneous vs. sequential separation on `Fin 2 → Bool`.
2. **Concrete non-triviality and separation witnesses**: product and Amendinger decoupling on
   dependent laws, iterated-jump strong orthogonality, and positive/negative witnesses for
   `ProbabilityTheory.IsCovariationJumpDecomp`.
-/

@[expose] public section

noncomputable section

open Filter MeasurableSpace MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

namespace ProbabilityTheory

/-! ### 4. Davis–Varaiya multiplicity and Duffie spanning number -/

section MultiplicitySpanning

/-! #### Filtration-level martingale generating families, Davis–Varaiya multiplicity, and Duffie
spanning number -/

section GeneralMultiplicity

variable {Ω I κ : Type*} [Preorder I] {mΩ : MeasurableSpace Ω}

/-- A family `M : κ → I → Ω → ℝ` of centered `L²` `(ℱ, P)`-martingales starting at `t₀` is a
**martingale generating family** (Davis–Varaiya spanning basis) for `(ℱ, P, t₀)` if every centered
`L²` `(ℱ, P)`-martingale starting at `t₀` that is strongly orthogonal to every `M i` vanishes
`P`-a.e. at every time `t ≥ t₀`. -/
def IsMartingaleGeneratingFamily (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I)
    (M : κ → I → Ω → ℝ) : Prop :=
  (∀ i, IsCenteredL2Martingale ℱ P t₀ (M i)) ∧
    ∀ Y : I → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ Y →
      (∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ Y (M i)) →
      ∀ t : I, t₀ ≤ t → Y t =ᵐ[P] 0

@[simp, grind =] theorem isMartingaleGeneratingFamily_iff {ℱ : Filtration I mΩ} {P : Measure Ω}
    {t₀ : I} {M : κ → I → Ω → ℝ} :
    IsMartingaleGeneratingFamily ℱ P t₀ M ↔
      (∀ i, IsCenteredL2Martingale ℱ P t₀ (M i)) ∧
        ∀ Y : I → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ Y →
          (∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ Y (M i)) →
          ∀ t : I, t₀ ≤ t → Y t =ᵐ[P] 0 := Iff.rfl

/-- **Davis–Varaiya martingale multiplicity** of a filtered probability space `(ℱ, P)` starting at
`t₀`: the minimal cardinality in `ℕ∞` of a finite martingale generating family of centered `L²`
`(ℱ, P)`-martingales (and `⊤` if no finite generating family exists). -/
def davisVaraiyaMultiplicity (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧
    ∃ M : Fin m → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M}

theorem davisVaraiyaMultiplicity_def (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) :
    davisVaraiyaMultiplicity ℱ P t₀ =
      sInf {n : ℕ∞ | ∃ m : ℕ, (m : ℕ∞) = n ∧
        ∃ M : Fin m → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M} := rfl

/-- **Duffie spanning number** of a filtered probability space `(ℱ, P)` starting at `t₀`:
one plus the Davis–Varaiya martingale multiplicity (accounting for the initial risk-free coordinate
together with a minimal martingale generating family; Duffie–Huang 1985). -/
def duffieSpanningNumber (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) : ℕ∞ :=
  davisVaraiyaMultiplicity ℱ P t₀ + 1

theorem duffieSpanningNumber_def (ℱ : Filtration I mΩ) (P : Measure Ω) (t₀ : I) :
    duffieSpanningNumber ℱ P t₀ = davisVaraiyaMultiplicity ℱ P t₀ + 1 := rfl

/-- Adding the initial-value coordinate to the Davis–Varaiya multiplicity gives the Duffie
spanning number. -/
theorem davisVaraiyaMultiplicity_add_one_eq_duffieSpanningNumber (ℱ : Filtration I mΩ)
    (P : Measure Ω) (t₀ : I) :
    davisVaraiyaMultiplicity ℱ P t₀ + 1 = duffieSpanningNumber ℱ P t₀ := rfl

/-- Any finite martingale generating family of size `m` gives an upper bound
`davisVaraiyaMultiplicity ℱ P t₀ ≤ m`. -/
theorem davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily {ℱ : Filtration I mΩ}
    {P : Measure Ω} {t₀ : I} {m : ℕ} {M : Fin m → I → Ω → ℝ}
    (hM : IsMartingaleGeneratingFamily ℱ P t₀ M) :
    davisVaraiyaMultiplicity ℱ P t₀ ≤ m :=
  sInf_le ⟨m, rfl, M, hM⟩

/-- Any `Fintype`-indexed martingale generating family gives an upper bound
`davisVaraiyaMultiplicity ℱ P t₀ ≤ Fintype.card κ`. -/
theorem davisVaraiyaMultiplicity_le_card_of_isMartingaleGeneratingFamily [Fintype κ]
    {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I} {M : κ → I → Ω → ℝ}
    (hM : IsMartingaleGeneratingFamily ℱ P t₀ M) :
    davisVaraiyaMultiplicity ℱ P t₀ ≤ Fintype.card κ := by
  let e := (Fintype.equivFin κ).symm
  refine davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily (M := fun i ↦ M (e i)) ?_
  refine ⟨fun i ↦ hM.1 (e i), fun Y hY horth t ht ↦ hM.2 Y hY (fun k ↦ ?_) t ht⟩
  simpa only [e, Equiv.symm_apply_apply] using horth (Fintype.equivFin κ k)

/-- Lower-bound criterion: if every finite generating family has size at least `m`, then
`(m : ℕ∞) ≤ davisVaraiyaMultiplicity ℱ P t₀`. -/
theorem le_davisVaraiyaMultiplicity_of_forall {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I}
    {m : ℕ} (h : ∀ (k : ℕ) (M : Fin k → I → Ω → ℝ),
      IsMartingaleGeneratingFamily ℱ P t₀ M → m ≤ k) :
    (m : ℕ∞) ≤ davisVaraiyaMultiplicity ℱ P t₀ := by
  refine le_sInf ?_
  rintro _ ⟨k, rfl, M, hM⟩
  exact Nat.cast_le.mpr (h k M hM)

/-- Realization of finite multiplicity: if `davisVaraiyaMultiplicity ℱ P t₀ = m`, then there
exists a martingale generating family of exact cardinality `m`. -/
theorem exists_isMartingaleGeneratingFamily_of_davisVaraiyaMultiplicity_eq {ℱ : Filtration I mΩ}
    {P : Measure Ω} {t₀ : I} {m : ℕ} (h : davisVaraiyaMultiplicity ℱ P t₀ = (m : ℕ∞)) :
    ∃ M : Fin m → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M := by
  classical
  have hne : ∃ k : ℕ, ∃ M : Fin k → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M := by
    by_contra hemp
    have hset : {n : ℕ∞ | ∃ k : ℕ, (k : ℕ∞) = n ∧
        ∃ M : Fin k → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M} = ∅ := by
      ext n; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨k, _, M, hM⟩; exact hemp ⟨k, M, hM⟩
    rw [davisVaraiyaMultiplicity_def, hset, sInf_empty] at h
    exact ENat.top_ne_natCast m h
  let k₀ := Nat.find hne
  have hk₀ : ∃ M : Fin k₀ → I → Ω → ℝ, IsMartingaleGeneratingFamily ℱ P t₀ M := Nat.find_spec hne
  have hle : (m : ℕ∞) ≤ k₀ := h ▸ sInf_le ⟨k₀, rfl, hk₀⟩
  have hge : (k₀ : ℕ∞) ≤ m := by
    rw [← h]; refine le_sInf ?_; rintro _ ⟨k, rfl, M, hM⟩
    exact Nat.cast_le.mpr (Nat.find_min' hne ⟨M, hM⟩)
  have heq : k₀ = m := Nat.cast_injective (le_antisymm hge hle)
  exact heq ▸ hk₀

/-- Zero multiplicity characterizes trivial centered `L²` martingale spaces. -/
theorem davisVaraiyaMultiplicity_eq_zero_iff {ℱ : Filtration I mΩ} {P : Measure Ω} {t₀ : I} :
    davisVaraiyaMultiplicity ℱ P t₀ = 0 ↔
      ∀ Y : I → Ω → ℝ, IsCenteredL2Martingale ℱ P t₀ Y → ∀ t : I, t₀ ≤ t → Y t =ᵐ[P] 0 := by
  constructor
  · intro h0
    obtain ⟨M, hM⟩ := exists_isMartingaleGeneratingFamily_of_davisVaraiyaMultiplicity_eq
      (show davisVaraiyaMultiplicity ℱ P t₀ = ((0 : ℕ) : ℕ∞) from h0)
    exact fun Y hY t ht ↦ hM.2 Y hY (fun i ↦ Fin.elim0 i) t ht
  · intro htriv
    have hle : davisVaraiyaMultiplicity ℱ P t₀ ≤ ((0 : ℕ) : ℕ∞) :=
      davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily
        (M := fun i : Fin 0 ↦ Fin.elim0 i)
        ⟨fun i ↦ Fin.elim0 i, fun Y hY _ t ht ↦ htriv Y hY t ht⟩
    exact le_antisymm hle zero_le

/-- The trivial constant filtration `⊥` on a probability space has Davis–Varaiya multiplicity `0`
and Duffie spanning number `1`. -/
theorem davisVaraiyaMultiplicity_bot {P : Measure Ω} [IsProbabilityMeasure P] (t₀ : I) :
    davisVaraiyaMultiplicity (⊥ : Filtration I mΩ) P t₀ = 0 := by
  rw [davisVaraiyaMultiplicity_eq_zero_iff]
  intro Y hY t ht
  have hsm : StronglyMeasurable[⊥] (Y t) := hY.1.1.stronglyMeasurable t
  have hconst : ∃ c : ℝ, ∀ ω, Y t ω = c := by
    by_cases hΩ : Nonempty Ω
    · obtain ⟨ω₀⟩ := hΩ
      refine ⟨Y t ω₀, fun ω ↦ ?_⟩
      have hset : MeasurableSet[⊥] {x : Ω | Y t x = Y t ω₀} :=
        hsm.measurable (measurableSet_singleton (Y t ω₀))
      rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hemp | huniv
      · exact False.elim (by simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hemp) ω₀)
      · exact Set.ext_iff.mp huniv ω |>.mpr trivial
    · exact ⟨0, fun ω ↦ False.elim (hΩ ⟨ω⟩)⟩
  obtain ⟨c, hc⟩ := hconst
  have hint : ∫ ω, Y t ω ∂P = 0 := hY.integral_eq_zero ht
  have hc0 : c = 0 := by
    rw [show Y t = fun _ ↦ c from funext hc, integral_const, smul_eq_mul, probReal_univ,
      one_mul] at hint
    exact hint
  exact .of_forall fun ω ↦ by simp [hc ω, hc0]

theorem duffieSpanningNumber_bot {P : Measure Ω} [IsProbabilityMeasure P] (t₀ : I) :
    duffieSpanningNumber (⊥ : Filtration I mΩ) P t₀ = 1 := by
  rw [duffieSpanningNumber_def, davisVaraiyaMultiplicity_bot, zero_add]

private lemma memLp_two_of_measure_eq {P Q : @Measure Ω mΩ} {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (heq : ∀ A, MeasurableSet[m] A → Q A = P A) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (hfP : MemLp (m0 := mΩ) f 2 P) : MemLp (m0 := mΩ) f 2 Q := by
  have htrim : Q.trim hm = P.trim hm :=
    @Measure.ext Ω m _ _ fun A hA ↦ by
      rw [trim_measurableSet_eq hm hA, trim_measurableSet_eq hm hA, heq A hA]
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := Q) (by norm_num) (by norm_num)
    (hf.mono hm).aestronglyMeasurable]
  have hlt : eLpNorm f 2 P < ∞ := hfP
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (μ := P) (by norm_num) (by norm_num)
    (hf.mono hm).aestronglyMeasurable] at hlt
  have hme : Measurable[m] (fun ω ↦ ‖f ω‖ₑ ^ (2 : ℝ)) := hf.eNorm.pow_const (2 : ℝ)
  have hle : ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂Q = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂P := by
    rw [← lintegral_trim hm hme, htrim, lintegral_trim hm hme]
  simpa only [ENNReal.toReal_ofNat, hle] using hlt

private lemma ae_eq_zero_of_measure_eq {P Q : @Measure Ω mΩ} {m : MeasurableSpace Ω}
    (heq : ∀ A, MeasurableSet[m] A → Q A = P A) {f : Ω → ℝ} (hf : StronglyMeasurable[m] f)
    (h0 : f =ᵐ[P] 0) : f =ᵐ[Q] 0 := by
  have hset : MeasurableSet[m] {ω | f ω ≠ 0} := (hf.measurable (measurableSet_singleton 0)).compl
  exact (ae_iff (μ := Q)).mpr ((heq _ hset).trans ((ae_iff (μ := P)).mp h0))

private lemma isCenteredL2Martingale_of_measure_eq_on_filtration {P Q : Measure Ω}
    {ℱ : Filtration I mΩ} [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {t₀ : I} {M : I → Ω → ℝ} (hM : IsCenteredL2Martingale ℱ P t₀ M)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) : IsCenteredL2Martingale ℱ Q t₀ M :=
  ⟨⟨hM.1.1.of_measure_eq_on_filtration heq,
    fun t ↦ memLp_two_of_measure_eq (ℱ.le t) (heq t) (hM.1.1.stronglyMeasurable t) (hM.1.2 t)⟩,
    ae_eq_zero_of_measure_eq (heq t₀) (hM.1.1.stronglyMeasurable t₀) hM.2⟩

private lemma isStronglyOrthogonalMartingales_of_measure_eq_on_filtration {P Q : Measure Ω}
    {ℱ : Filtration I mΩ} [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {t₀ : I} {M N : I → Ω → ℝ} (hMN : IsStronglyOrthogonalMartingales ℱ P t₀ M N)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) :
    IsStronglyOrthogonalMartingales ℱ Q t₀ M N :=
  ⟨⟨hMN.1.1.of_measure_eq_on_filtration heq,
      fun t ↦ memLp_two_of_measure_eq (ℱ.le t) (heq t) (hMN.1.1.stronglyMeasurable t) (hMN.1.2 t)⟩,
    ⟨hMN.2.1.1.of_measure_eq_on_filtration heq,
      fun t ↦ memLp_two_of_measure_eq (ℱ.le t) (heq t) (hMN.2.1.1.stronglyMeasurable t)
        (hMN.2.1.2 t)⟩,
    hMN.2.2.of_measure_eq_on_filtration heq⟩

/-- **Invariance of martingale generating families under filtration-wise measure agreement**. -/
theorem IsMartingaleGeneratingFamily.of_measure_eq_on_filtration {P Q : Measure Ω}
    {ℱ : Filtration I mΩ} [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ]
    {t₀ : I} {M : κ → I → Ω → ℝ} (hM : IsMartingaleGeneratingFamily ℱ P t₀ M)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) :
    IsMartingaleGeneratingFamily ℱ Q t₀ M := by
  have heq' : ∀ t A, MeasurableSet[ℱ t] A → P A = Q A := fun t A hA ↦ (heq t A hA).symm
  refine ⟨fun i ↦ isCenteredL2Martingale_of_measure_eq_on_filtration (hM.1 i) heq,
    fun Y hY horth t ht ↦ ?_⟩
  have hYP := isCenteredL2Martingale_of_measure_eq_on_filtration hY heq'
  have horthP : ∀ i, IsStronglyOrthogonalMartingales ℱ P t₀ Y (M i) := fun i ↦
    isStronglyOrthogonalMartingales_of_measure_eq_on_filtration (horth i) heq'
  exact ae_eq_zero_of_measure_eq (heq t) (hY.1.1.stronglyMeasurable t) (hM.2 Y hYP horthP t ht)

/-- **Invariance of Davis–Varaiya multiplicity under filtration-wise measure agreement**:
if `Q` agrees with `P` on every `ℱ t` (as on the marginals of a decoupling measure), then
`davisVaraiyaMultiplicity ℱ Q t₀ = davisVaraiyaMultiplicity ℱ P t₀`. -/
theorem davisVaraiyaMultiplicity_eq_of_measure_eq_on_filtration {P Q : Measure Ω}
    {ℱ : Filtration I mΩ} [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ] (t₀ : I)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) :
    davisVaraiyaMultiplicity ℱ Q t₀ = davisVaraiyaMultiplicity ℱ P t₀ := by
  have heq' : ∀ t A, MeasurableSet[ℱ t] A → P A = Q A := fun t A hA ↦ (heq t A hA).symm
  simp only [davisVaraiyaMultiplicity_def]
  congr 1; ext n; simp only [Set.mem_ofPred_eq]
  exact exists_congr fun m ↦ and_congr_right fun _ ↦ exists_congr fun M ↦
    ⟨fun h ↦ h.of_measure_eq_on_filtration heq', fun h ↦ h.of_measure_eq_on_filtration heq⟩

/-- **Invariance of Duffie spanning number under filtration-wise measure agreement**. -/
theorem duffieSpanningNumber_eq_of_measure_eq_on_filtration {P Q : Measure Ω}
    {ℱ : Filtration I mΩ} [SigmaFiniteFiltration P ℱ] [SigmaFiniteFiltration Q ℱ] (t₀ : I)
    (heq : ∀ t A, MeasurableSet[ℱ t] A → Q A = P A) :
    duffieSpanningNumber ℱ Q t₀ = duffieSpanningNumber ℱ P t₀ := by
  simp only [duffieSpanningNumber_def,
    davisVaraiyaMultiplicity_eq_of_measure_eq_on_filtration t₀ heq]

end GeneralMultiplicity

/-! #### Single-jump finite-space multiplicity theorem -/

section SingleJumpMultiplicity

private lemma eq_zero_of_ae_eq_zero_of_pos_singleton {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hP : ∀ ω, 0 < P {ω}) {f : Ω → ℝ} (hf : f =ᵐ[P] 0) (ω : Ω) : f ω = 0 := by
  by_contra hne
  have hsub : ({ω} : Set Ω) ⊆ {x | ¬ f x = 0} := by
    intro x hx; rw [Set.mem_singleton_iff.mp hx]; exact hne
  have hle : P {ω} ≤ P {x | ¬ f x = 0} := measure_mono hsub
  have h0 : P {x | ¬ f x = 0} = 0 := ae_iff.mp hf
  rw [h0] at hle
  exact not_lt_of_ge hle (hP ω)

private lemma ae_eq_const_zero_of_measurable_bot {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hsm : StronglyMeasurable[⊥] f) (hint : ∫ ω, f ω ∂P = 0) : ∀ ω, f ω = 0 := by
  intro ω
  have hset : MeasurableSet[⊥] {x : Ω | f x = f ω} :=
    hsm.measurable (measurableSet_singleton (f ω))
  have hconst : ∀ x, f x = f ω := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hset with hemp | huniv
    · exact False.elim (by simpa [Set.ext_iff] using congrFun (congrArg Membership.mem hemp) ω)
    · exact fun x ↦ (Set.ext_iff.mp huniv x).mpr trivial
  rw [show f = fun _ ↦ f ω from funext hconst, integral_const, smul_eq_mul, probReal_univ,
    one_mul] at hint
  exact hint

private lemma isCenteredL2Martingale_singleJump {Ω : Type*} [Finite Ω] [mΩ : MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {t₁ : ℝ≥0} (ht₁ : 0 < t₁)
    (hbot : ∀ t < t₁, ℱ t = ⊥) (htop : ∀ t, t₁ ≤ t → ℱ t = mΩ)
    {y : Ω → ℝ} (hy0 : ∫ ω, y ω ∂P = 0) :
    IsCenteredL2Martingale ℱ P 0 (fun t ω ↦ if t₁ ≤ t then y ω else 0) := by
  have hadp : StronglyAdapted ℱ (fun t ω ↦ if t₁ ≤ t then y ω else 0) := fun t ↦ by
    by_cases ht : t₁ ≤ t
    · simp only [ht, ↓reduceIte]; rw [htop t ht]; exact Measurable.of_discrete.stronglyMeasurable
    · simp only [ht, ↓reduceIte]; exact stronglyMeasurable_const
  refine ⟨⟨⟨hadp, fun s t hst ↦ ?_⟩, fun _ ↦ MemLp.of_discrete⟩,
    .of_forall fun ω ↦ by simp [not_le.mpr ht₁]⟩
  by_cases hs : t₁ ≤ s
  · have ht : t₁ ≤ t := hs.trans hst
    simp only [hs, ht, ↓reduceIte]
    rw [condExp_of_stronglyMeasurable (ℱ.le s)
      (by rw [htop s hs]; exact Measurable.of_discrete.stronglyMeasurable) Integrable.of_finite]
  · simp only [hs, ↓reduceIte]
    rw [hbot s (lt_of_not_ge hs), condExp_bot]
    by_cases ht : t₁ ≤ t
    · simp only [ht, ↓reduceIte, hy0]; rfl
    · simp only [ht, ↓reduceIte, integral_zero]; rfl

private lemma isStronglyOrthogonal_singleJump_iff {Ω : Type*} [Finite Ω] [mΩ : MeasurableSpace Ω]
    [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hP : ∀ ω, 0 < P {ω}) {ℱ : Filtration ℝ≥0 mΩ} {t₁ : ℝ≥0} (_ht₁ : 0 < t₁)
    (hbot : ∀ t < t₁, ℱ t = ⊥) (htop : ∀ t, t₁ ≤ t → ℱ t = mΩ)
    {Y M : ℝ≥0 → Ω → ℝ} (hY : IsCenteredL2Martingale ℱ P 0 Y)
    (hM : IsCenteredL2Martingale ℱ P 0 M) :
    IsStronglyOrthogonalMartingales ℱ P 0 Y M ↔ ∫ ω, Y t₁ ω * M t₁ ω ∂P = 0 := by
  have hY_lt : ∀ s < t₁, Y s = 0 := fun s hs ↦ funext <|
    ae_eq_const_zero_of_measurable_bot (hbot s hs ▸ hY.1.1.stronglyMeasurable s)
      (hY.integral_eq_zero zero_le)
  have hM_lt : ∀ s < t₁, M s = 0 := fun s hs ↦ funext <|
    ae_eq_const_zero_of_measurable_bot (hbot s hs ▸ hM.1.1.stronglyMeasurable s)
      (hM.integral_eq_zero zero_le)
  have hY_ge : ∀ t, t₁ ≤ t → Y t = Y t₁ := fun t ht ↦ funext fun ω ↦ by
    have hce := hY.1.1.condExp_ae_eq ht
    rw [condExp_of_stronglyMeasurable (ℱ.le t₁)
      (by rw [htop t₁ le_rfl]; exact Measurable.of_discrete.stronglyMeasurable)
      Integrable.of_finite] at hce
    exact sub_eq_zero.mp (eq_zero_of_ae_eq_zero_of_pos_singleton hP (f := fun x ↦ Y t x - Y t₁ x)
      (hce.mono fun x hx ↦ sub_eq_zero.mpr hx) ω)
  have hM_ge : ∀ t, t₁ ≤ t → M t = M t₁ := fun t ht ↦ funext fun ω ↦ by
    have hce := hM.1.1.condExp_ae_eq ht
    rw [condExp_of_stronglyMeasurable (ℱ.le t₁)
      (by rw [htop t₁ le_rfl]; exact Measurable.of_discrete.stronglyMeasurable)
      Integrable.of_finite] at hce
    exact sub_eq_zero.mp (eq_zero_of_ae_eq_zero_of_pos_singleton hP (f := fun x ↦ M t x - M t₁ x)
      (hce.mono fun x hx ↦ sub_eq_zero.mpr hx) ω)
  constructor
  · intro horth
    have h0 := horth.martingaleL2Inner_eq_zero
      (hY.2.mono fun ω hω ↦ by simp [hω]) (T := t₁) zero_le
    simpa only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, mul_comm] using h0
  · intro hint
    have htfae := (hY.1.tfae_isStronglyOrthogonalMartingales hM.1 (fun _ ↦ zero_le)).out 1 4
    rw [htfae]
    intro s t hst A hA
    by_cases ht : t < t₁
    · simp [hY_lt t ht, hY_lt s (lt_of_le_of_lt hst ht)]
    · push Not at ht
      by_cases hs : t₁ ≤ s
      · simp [hY_ge t ht, hY_ge s hs]
      · push Not at hs
        rw [hbot s hs] at hA
        rcases MeasurableSpace.measurableSet_bot_iff.mp hA with rfl | rfl
        · simp
        · simp only [Measure.restrict_univ, hY_lt s hs, hM_lt s hs, hY_ge t ht, hM_ge t ht,
            Pi.zero_apply, sub_zero, hint]

/-- **Exact Davis–Varaiya multiplicity of a finite-state single-jump filtration**:
on a finite full-support probability space `(Ω, P)`, a filtration that is trivial before `t₁ > 0`
and reveals `Ω` at `t₁` has exact Davis–Varaiya multiplicity `Fintype.card Ω - 1`. -/
theorem davisVaraiyaMultiplicity_singleJump_eq_card_sub_one {Ω : Type*} [Fintype Ω]
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P {ω}) {ℱ : Filtration ℝ≥0 mΩ} {t₁ : ℝ≥0}
    (ht₁ : 0 < t₁) (hbot : ∀ t < t₁, ℱ t = ⊥) (htop : ∀ t, t₁ ≤ t → ℱ t = mΩ) :
    davisVaraiyaMultiplicity ℱ P 0 = ((Fintype.card Ω - 1 : ℕ) : ℕ∞) := by
  let meanMap : (Ω → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ ω, f ω ∂P
      map_add' := fun f g ↦ integral_add Integrable.of_finite Integrable.of_finite
      map_smul' := fun c f ↦ integral_smul c f }
  let V : Submodule ℝ (Ω → ℝ) := LinearMap.ker meanMap
  have hsurj : Function.Surjective meanMap := fun r ↦ ⟨fun _ ↦ r, by
    change ∫ _, r ∂P = r; rw [integral_const, smul_eq_mul, probReal_univ, one_mul]⟩
  have hfinrank_V : Module.finrank ℝ V = Fintype.card Ω - 1 := by
    have hr : 1 + Module.finrank ℝ V = Fintype.card Ω := by
      have h := LinearMap.finrank_range_add_finrank_ker meanMap
      rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
        Module.finrank_pi] at h
    omega
  refine le_antisymm ?_ ?_
  · let b : Module.Basis (Fin (Fintype.card Ω - 1)) ℝ V :=
      (Module.finBasis ℝ V).reindex (finCongr hfinrank_V)
    let M : Fin (Fintype.card Ω - 1) → ℝ≥0 → Ω → ℝ :=
      fun i t ω ↦ if t₁ ≤ t then (b i).1 ω else 0
    refine davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily (M := M) ⟨?_, ?_⟩
    · intro i
      exact isCenteredL2Martingale_singleJump ht₁ hbot htop (LinearMap.mem_ker.mp (b i).2)
    · intro Y hY horth t _
      have hY1_V : Y t₁ ∈ V := LinearMap.mem_ker.mpr (hY.integral_eq_zero zero_le)
      have horth_b : ∀ i, ∫ ω, Y t₁ ω * (b i).1 ω ∂P = 0 := fun i ↦ by
        have h1 := (isStronglyOrthogonal_singleJump_iff hP ht₁ hbot htop hY
          (isCenteredL2Martingale_singleJump ht₁ hbot htop (LinearMap.mem_ker.mp (b i).2))).mp
          (horth i)
        simpa [M] using h1
      let pairL : V →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ ∫ ω, Y t₁ ω * v.1 ω ∂P
          map_add' := fun u v ↦ by
            simp only [Submodule.coe_add, Pi.add_apply, mul_add]
            exact integral_add Integrable.of_finite Integrable.of_finite
          map_smul' := fun c u ↦ by
            simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            have : (fun ω ↦ Y t₁ ω * (c * u.1 ω)) = fun ω ↦ c * (Y t₁ ω * u.1 ω) := by
              ext ω; ring
            rw [this, integral_const_mul] }
      have hpair_zero : pairL ⟨Y t₁, hY1_V⟩ = 0 := by
        have hrepr := b.sum_repr ⟨Y t₁, hY1_V⟩
        rw [← hrepr, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [map_smul, show pairL (b i) = 0 from horth_b i, smul_zero]
      have hY1_sq : ∫ ω, ‖Y t₁ ω‖ ^ 2 ∂P = 0 := by
        simpa [pairL, Real.norm_eq_abs, sq_abs, sq] using hpair_zero
      have hY1_0 : Y t₁ =ᵐ[P] 0 :=
        (martingaleL2NormSq_eq_zero_iff (hY.1.2 t₁)).mp hY1_sq
      by_cases ht : t < t₁
      · exact .of_forall fun ω ↦
          ae_eq_const_zero_of_measurable_bot (hbot t ht ▸ hY.1.1.stronglyMeasurable t)
            (hY.integral_eq_zero zero_le) ω
      · push Not at ht
        have hce := hY.1.1.condExp_ae_eq ht
        rw [condExp_of_stronglyMeasurable (ℱ.le t₁)
          (by rw [htop t₁ le_rfl]; exact Measurable.of_discrete.stronglyMeasurable)
          Integrable.of_finite] at hce
        exact hce.trans hY1_0
  · refine le_davisVaraiyaMultiplicity_of_forall fun k M hM ↦ ?_
    by_contra hlt
    push Not at hlt
    let evalL : V →ₗ[ℝ] (Fin k → ℝ) :=
      { toFun := fun v i ↦ ∫ ω, v.1 ω * M i t₁ ω ∂P
        map_add' := fun u v ↦ funext fun i ↦ by
          simp only [Submodule.coe_add, Pi.add_apply, add_mul, Pi.add_apply]
          exact integral_add Integrable.of_finite Integrable.of_finite
        map_smul' := fun c u ↦ funext fun i ↦ by
          simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Pi.smul_apply, RingHom.id_apply]
          have : (fun ω ↦ c * u.1 ω * M i t₁ ω) = fun ω ↦ c * (u.1 ω * M i t₁ ω) := by
            ext ω; ring
          rw [this, integral_const_mul] }
    have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker evalL) := by
      have hr := LinearMap.finrank_range_add_finrank_ker evalL
      have hle : Module.finrank ℝ (LinearMap.range evalL) ≤ k := by
        calc Module.finrank ℝ (LinearMap.range evalL)
            ≤ Module.finrank ℝ (Fin k → ℝ) := Submodule.finrank_le _
          _ = k := by simp
      omega
    have hker_nt : Nontrivial (LinearMap.ker evalL) :=
      Module.nontrivial_of_finrank_pos hker_pos
    obtain ⟨⟨v, hv_ker⟩, hv_ne⟩ := exists_ne (0 : LinearMap.ker evalL)
    have hv_val_ne : v.1 ≠ 0 := fun h0 ↦ hv_ne (Subtype.ext (Subtype.ext h0))
    let Y : ℝ≥0 → Ω → ℝ := fun t ω ↦ if t₁ ≤ t then v.1 ω else 0
    have hY : IsCenteredL2Martingale ℱ P 0 Y :=
      isCenteredL2Martingale_singleJump ht₁ hbot htop (LinearMap.mem_ker.mp v.2)
    have horth : ∀ i, IsStronglyOrthogonalMartingales ℱ P 0 Y (M i) := fun i ↦ by
      rw [isStronglyOrthogonal_singleJump_iff hP ht₁ hbot htop hY (hM.1 i)]
      have hi := congrFun (LinearMap.mem_ker.mp hv_ker) i
      simpa [Y, evalL] using hi
    have hY0 : Y t₁ =ᵐ[P] 0 := hM.2 Y hY horth t₁ zero_le
    apply hv_val_ne; ext ω
    have := eq_zero_of_ae_eq_zero_of_pos_singleton hP hY0 ω
    simpa [Y] using this

/-- **Exact Duffie spanning number of a finite-state single-jump filtration**:
`duffieSpanningNumber ℱ P 0 = Fintype.card Ω`. -/
theorem duffieSpanningNumber_singleJump_eq_card {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    [mΩ : MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (hP : ∀ ω, 0 < P {ω}) {ℱ : Filtration ℝ≥0 mΩ} {t₁ : ℝ≥0}
    (ht₁ : 0 < t₁) (hbot : ∀ t < t₁, ℱ t = ⊥) (htop : ∀ t, t₁ ≤ t → ℱ t = mΩ) :
    duffieSpanningNumber ℱ P 0 = (Fintype.card Ω : ℕ∞) := by
  rw [duffieSpanningNumber_def,
    davisVaraiyaMultiplicity_singleJump_eq_card_sub_one hP ht₁ hbot htop]
  norm_cast
  exact Nat.sub_add_cancel Fintype.card_pos

end SingleJumpMultiplicity

/-! #### Exact `2^d - 1` / `2^d` multiplicity of `d` simultaneous independent coin filtrations
and separation from sequential jumps -/

section CoinMultiplicity

/-- Uniform product measure on `Fin d → Bool` of `d` independent fair Bernoulli coins. -/
def dCoinMeasure (d : ℕ) : Measure (Fin d → Bool) :=
  Measure.pi fun _ : Fin d ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩

instance isProbabilityMeasure_dCoinMeasure (d : ℕ) : IsProbabilityMeasure (dCoinMeasure d) := by
  unfold dCoinMeasure; infer_instance

/-- Coordinate filtration revealing coin `k : Fin d` at time `t = 1`. -/
def dCoinFiltration (d : ℕ) (k : Fin d) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin d → Bool)) where
  seq t := if t < 1 then ⊥ else MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance
  mono' s t hst := by
    dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact bot_le
    · exact absurd (lt_of_le_of_lt hst ht) hs
    · exact le_rfl
  le' t := by split_ifs; exacts [bot_le, (measurable_pi_apply k).comap_le]

/-- Rademacher jump process of coin `k : Fin d` at `t = 1`. -/
def dCoinJump (d : ℕ) (k : Fin d) (s : ℝ≥0) (ω : Fin d → Bool) : ℝ :=
  if s = 1 then (if ω k then 1 else -1) else 0

private lemma dCoinMeasure_singleton_pos (d : ℕ) (ω : Fin d → Bool) :
    0 < dCoinMeasure d {ω} := by
  have hsing : ({ω} : Set (Fin d → Bool)) = Set.univ.pi fun k ↦ {ω k} := by
    ext x; simp [funext_iff]
  rw [hsing, dCoinMeasure, Measure.pi_pi]
  refine pos_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun k _ ↦ ?_)
  cases ω k <;> simp [ProbabilityTheory.bernoulliMeasure, ← NNReal.coe_ne_zero]; norm_num

private lemma exists_eq_comp_eval {d : ℕ} (k : Fin d) {g : (Fin d → Bool) → ℝ}
    (hg : Measurable[MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance] g) :
    ∃ f : Bool → ℝ, ∀ ω, g ω = f (ω k) := by
  refine ⟨fun b ↦ g (fun _ ↦ b), fun ω ↦ ?_⟩
  obtain ⟨S, _, hS⟩ := hg (measurableSet_singleton (g (fun _ ↦ ω k)))
  have hmem : (fun _ : Fin d ↦ ω k) ∈ g ⁻¹' {g (fun _ ↦ ω k)} := rfl
  rw [← hS] at hmem
  have hmem' : ω ∈ (fun x : Fin d → Bool ↦ x k) ⁻¹' S := hmem
  rw [hS] at hmem'
  exact hmem'

private lemma iIndep_dCoinFiltration (d : ℕ) :
    iIndep (fun k : Fin d ↦ ⨆ s : ℝ≥0, dCoinFiltration d k s) (dCoinMeasure d) := by
  refine iIndep_of_iIndep_of_le ((iIndepFun_pi (μ := fun _ : Fin d ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).iIndep) fun k ↦ iSup_le fun t ↦ ?_
  change (if t < 1 then ⊥ else _) ≤ _; split_ifs; exacts [bot_le, le_rfl]

private lemma prod_dCoinJump_eq_zero {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty)
    {s : ℝ≥0} (hs : s ≠ 1) (ω : Fin d → Bool) : ∏ k ∈ J, dCoinJump d k s ω = 0 :=
  let ⟨k₀, hk₀⟩ := hJ
  Finset.prod_eq_zero (f := fun k ↦ dCoinJump d k s ω) hk₀ (by simp [dCoinJump, hs])

private lemma iteratedJumpBracket_dCoin {d : ℕ} {J : Finset (Fin d)} (hJ : J.Nonempty)
    (t : ℝ≥0) (ω : Fin d → Bool) :
    iteratedJumpBracket (dCoinJump d) J t ω =
      if 1 ≤ t then ∏ k ∈ J, (if ω k then (1 : ℝ) else -1) else 0 := by
  rw [iteratedJumpBracket_apply, tsum_eq_single (1 : ℝ≥0)]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [ht, dCoinJump]
  · intro s hs; simp [prod_dCoinJump_eq_zero hJ hs ω]

private lemma jointIteratedJumpBracket_dCoin {d : ℕ} {I J : Finset (Fin d)} (hI : I.Nonempty)
    (t : ℝ≥0) (ω : Fin d → Bool) :
    jointIteratedJumpBracket (dCoinJump d) I J t ω =
      if 1 ≤ t then
        (∏ k ∈ I, (if ω k then (1 : ℝ) else -1)) * ∏ k ∈ J, (if ω k then (1 : ℝ) else -1)
      else 0 := by
  rw [jointIteratedJumpBracket_apply, tsum_eq_single (1 : ℝ≥0)]
  · by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [ht, dCoinJump]
  · intro s hs; simp [prod_dCoinJump_eq_zero hI hs ω]

private lemma dCoinFiltration_joinᵢ_bot (d : ℕ) {t : ℝ≥0} (ht : t < 1) :
    Filtration.joinᵢ (dCoinFiltration d) t = ⊥ := by
  rw [Filtration.joinᵢ_apply]
  refine le_antisymm (iSup_le fun k ↦ ?_) bot_le
  change (if t < 1 then ⊥ else _) ≤ ⊥; simp [ht]

private lemma dCoinFiltration_joinᵢ_top (d : ℕ) {t : ℝ≥0} (ht : 1 ≤ t) :
    Filtration.joinᵢ (dCoinFiltration d) t = (inferInstance : MeasurableSpace (Fin d → Bool)) := by
  rw [Filtration.joinᵢ_apply]
  have h1 : ∀ k : Fin d, dCoinFiltration d k t =
      MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance := fun k ↦ by
    change (if t < 1 then ⊥ else _) = _; rw [ite_eq_right (not_lt.mpr ht)]
  simp_rw [h1]; rfl

/-- Each individual coordinate filtration `dCoinFiltration d k` has Davis–Varaiya multiplicity `1`.
-/
theorem davisVaraiyaMultiplicity_dCoinFiltration_factor (d : ℕ) (k : Fin d) :
    davisVaraiyaMultiplicity (dCoinFiltration d k) (dCoinMeasure d) 0 = 1 := by
  let M₀ : ℝ≥0 → (Fin d → Bool) → ℝ := fun t ω ↦ if 1 ≤ t then (if ω k then 1 else -1) else 0
  have hmap := (measurePreserving_eval (fun _ : Fin d ↦
    ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) k).map_eq
  have hint_eval (f : Bool → ℝ) :
      ∫ ω, f (ω k) ∂(dCoinMeasure d) = (1 / 2 : ℝ) * (f true + f false) := by
    change ∫ ω, f (Function.eval k ω) ∂(dCoinMeasure d) = _
    rw [← integral_map (measurable_pi_apply k).aemeasurable
        Measurable.of_discrete.aestronglyMeasurable,
      dCoinMeasure, hmap, ProbabilityTheory.integral_bernoulliMeasure]
    norm_num; ring
  have hM₀_mg : IsCenteredL2Martingale (dCoinFiltration d k) (dCoinMeasure d) 0 M₀ := by
    have hadp : StronglyAdapted (dCoinFiltration d k) M₀ := fun t ↦ by
      by_cases ht : 1 ≤ t
      · simp only [M₀, ht, ↓reduceIte]
        rw [show dCoinFiltration d k t =
            MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance by
              change (if t < 1 then ⊥ else _) = _; rw [ite_eq_right (not_lt.mpr ht)]]
        exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (comap_measurable _) |>.stronglyMeasurable
      · simp only [M₀, ht, ↓reduceIte]; exact stronglyMeasurable_const
    refine ⟨⟨⟨hadp, fun s t hst ↦ ?_⟩, fun _ ↦ MemLp.of_discrete⟩,
      .of_forall fun ω ↦ by simp [M₀]⟩
    by_cases hs : 1 ≤ s
    · have ht : 1 ≤ t := hs.trans hst
      simp only [M₀, hs, ht, ↓reduceIte]
      rw [condExp_of_stronglyMeasurable ((dCoinFiltration d k).le s)
        (by simpa [M₀, hs] using hadp s) Integrable.of_finite]
    · simp only [M₀, hs, ↓reduceIte]
      rw [show dCoinFiltration d k s = ⊥ by
        change (if s < 1 then ⊥ else _) = ⊥; rw [ite_eq_left (lt_of_not_ge hs)], condExp_bot]
      by_cases ht : 1 ≤ t
      · simp only [ht, ↓reduceIte, hint_eval (fun b ↦ if b then (1 : ℝ) else -1)]; norm_num
      · simp only [ht, ↓reduceIte, integral_zero]; rfl
  have hle : davisVaraiyaMultiplicity (dCoinFiltration d k) (dCoinMeasure d) 0 ≤ 1 := by
    refine davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily (m := 1) (M := fun _ ↦ M₀)
      ⟨fun _ ↦ hM₀_mg, fun Y hY horth t _ ↦ ?_⟩
    have hY1_sm : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : Fin d → Bool ↦ ω k) inferInstance] (Y 1) := by
      have h := hY.1.1.stronglyMeasurable 1
      rwa [show dCoinFiltration d k 1 =
        MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance by
          change (if (1 : ℝ≥0) < 1 then ⊥ else _) = _; rw [ite_eq_right (lt_irrefl _)]] at h
    obtain ⟨f, hf⟩ := exists_eq_comp_eval k hY1_sm.measurable
    have hsum0 : f true + f false = 0 := by
      have h0 := hY.integral_eq_zero (t := (1 : ℝ≥0)) zero_le
      rw [show Y 1 = fun ω ↦ f (ω k) from funext hf, hint_eval f] at h0; linarith
    have hdiff0 : f true - f false = 0 := by
      have h0 := (horth 0).martingaleL2Inner_eq_zero
        (hY.2.mono fun ω hω ↦ by simp [hω]) (T := (1 : ℝ≥0)) zero_le
      simp only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, M₀, le_refl,
        ↓reduceIte] at h0
      rw [show (fun ω ↦ (if ω k then (1 : ℝ) else -1) * Y 1 ω) =
        fun ω ↦ (if ω k then (1 : ℝ) else -1) * f (ω k) from funext fun ω ↦ by rw [hf ω],
        hint_eval (fun b ↦ (if b then (1 : ℝ) else -1) * f b)] at h0
      simp only [↓reduceIte, one_mul, Bool.false_eq_true, neg_mul] at h0; linarith
    have hf0 : ∀ b, f b = 0 := fun b ↦ by cases b <;> linarith
    have hY1_0 : Y 1 = 0 := funext fun ω ↦ by rw [hf ω, hf0 (ω k)]; rfl
    by_cases ht : t < 1
    · exact .of_forall fun ω ↦ ae_eq_const_zero_of_measurable_bot
        (by have h := hY.1.1.stronglyMeasurable t
            rwa [show dCoinFiltration d k t = ⊥ by
              change (if t < 1 then ⊥ else _) = ⊥; rw [ite_eq_left ht]] at h)
        (hY.integral_eq_zero zero_le) ω
    · push Not at ht
      have hce := hY.1.1.condExp_ae_eq ht
      have hsm_eq : dCoinFiltration d k t = dCoinFiltration d k 1 := by
        change (if t < 1 then ⊥ else _) = (if (1 : ℝ≥0) < 1 then ⊥ else _)
        rw [ite_eq_right (not_lt.mpr ht), ite_eq_right (lt_irrefl _)]
      rw [condExp_of_stronglyMeasurable ((dCoinFiltration d k).le 1)
        (hsm_eq ▸ hY.1.1.stronglyMeasurable t) Integrable.of_finite] at hce
      exact hce.trans (by rw [hY1_0])
  have hne0 : davisVaraiyaMultiplicity (dCoinFiltration d k) (dCoinMeasure d) 0 ≠ 0 := by
    intro h0
    have hM1 : M₀ 1 =ᵐ[dCoinMeasure d] 0 :=
      davisVaraiyaMultiplicity_eq_zero_iff.mp h0 M₀ hM₀_mg 1 zero_le
    have hpt := eq_zero_of_ae_eq_zero_of_pos_singleton (dCoinMeasure_singleton_pos d) hM1
      (fun _ ↦ true)
    simp [M₀] at hpt
  exact le_antisymm hle (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))

/-- Each individual coordinate filtration `dCoinFiltration d k` has Duffie spanning number `2`. -/
theorem duffieSpanningNumber_dCoinFiltration_factor (d : ℕ) (k : Fin d) :
    duffieSpanningNumber (dCoinFiltration d k) (dCoinMeasure d) 0 = 2 := by
  rw [duffieSpanningNumber_def, davisVaraiyaMultiplicity_dCoinFiltration_factor]; norm_num

/-- **Exact Davis–Varaiya multiplicity `2 ^ d - 1`** of the simultaneous independent join
`Filtration.joinᵢ (dCoinFiltration d)` of `d` multiplicity-1 filtrations. -/
theorem davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration (d : ℕ) :
    davisVaraiyaMultiplicity (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 =
      ((2 ^ d - 1 : ℕ) : ℕ∞) := by
  rw [davisVaraiyaMultiplicity_singleJump_eq_card_sub_one (dCoinMeasure_singleton_pos d)
    (by norm_num : (0 : ℝ≥0) < 1) (fun _ ht ↦ dCoinFiltration_joinᵢ_bot d ht)
    (fun _ ht ↦ dCoinFiltration_joinᵢ_top d ht)]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- **Exact Duffie spanning number `2 ^ d`** of `Filtration.joinᵢ (dCoinFiltration d)`. -/
theorem duffieSpanningNumber_joinᵢ_dCoinFiltration (d : ℕ) :
    duffieSpanningNumber (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 =
      ((2 ^ d : ℕ) : ℕ∞) := by
  rw [duffieSpanningNumber_singleJump_eq_card (dCoinMeasure_singleton_pos d)
    (by norm_num : (0 : ℝ≥0) < 1) (fun _ ht ↦ dCoinFiltration_joinᵢ_bot d ht)
    (fun _ ht ↦ dCoinFiltration_joinᵢ_top d ht)]
  simp [Fintype.card_bool, Fintype.card_fin]

/-- **Explicit iterated-jump orthogonal generating basis**: the `2 ^ d - 1` iterated jump brackets
`iteratedJumpBracket (dCoinJump d) J` indexed by nonempty `J : Finset (Fin d)` form a pairwise
strongly orthogonal martingale generating family for `Filtration.joinᵢ (dCoinFiltration d)`. -/
theorem isPairwiseStronglyOrthogonal_and_generating_iteratedJumpBracket_dCoin (d : ℕ) :
    IsPairwiseStronglyOrthogonal (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0
      (fun J : {J : Finset (Fin d) // J.Nonempty} ↦ iteratedJumpBracket (dCoinJump d) J.1) ∧
    IsMartingaleGeneratingFamily (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0
      (fun J : {J : Finset (Fin d) // J.Nonempty} ↦ iteratedJumpBracket (dCoinJump d) J.1) := by
  have hInd := iIndep_dCoinFiltration d
  have hΔm : ∀ (k : Fin d) (s : ℝ≥0), StronglyMeasurable[dCoinFiltration d k s]
      (dCoinJump d k s) := fun k s ↦ by
    by_cases hs : s = 1
    · subst hs
      rw [show dCoinFiltration d k 1 =
          MeasurableSpace.comap (fun ω : Fin d → Bool ↦ ω k) inferInstance by
            change (if (1 : ℝ≥0) < 1 then ⊥ else _) = _; rw [ite_eq_right (lt_irrefl _)],
        show dCoinJump d k 1 =
          (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∘ fun ω : Fin d → Bool ↦ ω k from
            funext fun ω ↦ by simp [dCoinJump]]
      exact (Measurable.of_discrete.comp (comap_measurable _)).stronglyMeasurable
    · rw [show dCoinJump d k s = 0 from funext fun ω ↦ by simp [dCoinJump, hs]]
      exact stronglyMeasurable_const
  have hjump0 : ∀ (k : Fin d) (u s : ℝ≥0), u < s →
      (dCoinMeasure d)[dCoinJump d k s | dCoinFiltration d k u] =ᵐ[dCoinMeasure d] 0 := by
    intro k u s hus
    by_cases hs : s = 1
    · subst hs
      rw [show dCoinFiltration d k u = ⊥ by
          change (if u < 1 then ⊥ else _) = ⊥; rw [ite_eq_left hus], condExp_bot]
      have hmap := (measurePreserving_eval (fun _ : Fin d ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) k).map_eq
      have hint0 : ∫ ω, dCoinJump d k 1 ω ∂(dCoinMeasure d) = 0 := by
        rw [show dCoinJump d k 1 = fun ω ↦ (fun b : Bool ↦ if b then (1 : ℝ) else -1)
              (Function.eval k ω) from funext fun ω ↦ by simp [dCoinJump],
          ← integral_map (measurable_pi_apply k).aemeasurable
            Measurable.of_discrete.aestronglyMeasurable, dCoinMeasure, hmap,
          ProbabilityTheory.integral_bernoulliMeasure]
        norm_num
      rw [hint0]; rfl
    · rw [show dCoinJump d k s = 0 from funext fun ω ↦ by simp [dCoinJump, hs], condExp_zero]
  have hL2 (J : Finset (Fin d)) (hJ : J.Nonempty) :
      IsCenteredL2Martingale (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0
        (iteratedJumpBracket (dCoinJump d) J) :=
    ⟨⟨martingale_iteratedJumpBracket_joinᵢ hInd hJ (Set.countable_singleton 1)
      (fun s hs ω ↦ prod_dCoinJump_eq_zero hJ (Set.mem_singleton_iff.not.mp hs) ω)
      hΔm (fun _ _ ↦ Integrable.of_finite) hjump0
      (fun t ω ↦ summable_of_ne_finset_zero (s := {(1 : ℝ≥0)}) fun s hs ↦ by
        simp [prod_dCoinJump_eq_zero hJ (Finset.mem_singleton.not.mp hs) ω])
      (fun _ ↦ (Set.finite_singleton (1 : ℝ≥0)).to_subtype |> fun _ ↦ hasSum_fintype _ |>.summable),
      fun _ ↦ MemLp.of_discrete⟩,
      .of_forall fun ω ↦ by rw [iteratedJumpBracket_dCoin hJ]; simp⟩
  have hcov_pair (I J : Finset (Fin d)) (hI : I.Nonempty) (hJ : J.Nonempty) :
      IsCovariationBracket (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0
        (iteratedJumpBracket (dCoinJump d) I) (iteratedJumpBracket (dCoinJump d) J)
        (jointIteratedJumpBracket (dCoinJump d) I J) := by
    have hmul_eq (t : ℝ≥0) : jointIteratedJumpBracket (dCoinJump d) I J t =
        fun ω ↦ iteratedJumpBracket (dCoinJump d) I t ω *
          iteratedJumpBracket (dCoinJump d) J t ω := funext fun ω ↦ by
      rw [iteratedJumpBracket_dCoin hI, iteratedJumpBracket_dCoin hJ,
        jointIteratedJumpBracket_dCoin hI]; split_ifs <;> simp
    refine ⟨fun t ↦ hmul_eq t ▸
        ((hL2 I hI).1.1.stronglyAdapted t).mul ((hL2 J hJ).1.1.stronglyAdapted t),
      fun _ ↦ Integrable.of_finite, .of_forall fun ω ↦ by
        rw [jointIteratedJumpBracket_dCoin hI]; simp,
      (hL2 I hI).1.2, (hL2 J hJ).1.2,
      (show (fun t ω ↦ iteratedJumpBracket (dCoinJump d) I t ω *
          iteratedJumpBracket (dCoinJump d) J t ω -
          jointIteratedJumpBracket (dCoinJump d) I J t ω) = 0 from
        funext fun t ↦ funext fun ω ↦ by rw [hmul_eq t]; exact sub_self _) ▸ martingale_zero ℝ _ _⟩
  have hpair : IsPairwiseStronglyOrthogonal (Filtration.joinᵢ (dCoinFiltration d))
      (dCoinMeasure d) 0
      (fun J : {J : Finset (Fin d) // J.Nonempty} ↦ iteratedJumpBracket (dCoinJump d) J.1) := by
    intro I J hne
    exact isStronglyOrthogonalMartingales_iteratedJumpBracket_of_ne hInd
      (Subtype.coe_ne_coe.mpr hne)
      (Set.countable_singleton 1)
      (fun s hs ω ↦ by simp [prod_dCoinJump_eq_zero I.2 (Set.mem_singleton_iff.not.mp hs) ω])
      hΔm (fun _ _ ↦ Integrable.of_finite) (fun _ _ _ _ ↦ Integrable.of_finite) hjump0
      (fun t ω ↦ summable_of_ne_finset_zero (s := {(1 : ℝ≥0)}) fun s hs ↦ by
        simp [prod_dCoinJump_eq_zero I.2 (Finset.mem_singleton.not.mp hs) ω])
      (fun _ _ _ ↦ (Set.finite_singleton (1 : ℝ≥0)).to_subtype |> fun _ ↦
        hasSum_fintype _ |>.summable)
      (hL2 I.1 I.2).1 (hL2 J.1 J.2).1 (hcov_pair I.1 J.1 I.2 J.2) (Or.inl (hL2 I.1 I.2).2)
  refine ⟨hpair, fun J ↦ hL2 J.1 J.2, fun Y hY horth t _ ↦ ?_⟩
  let meanMap : ((Fin d → Bool) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ ω, f ω ∂(dCoinMeasure d)
      map_add' := fun f g ↦ integral_add Integrable.of_finite Integrable.of_finite
      map_smul' := fun c f ↦ integral_smul c f }
  let V : Submodule ℝ ((Fin d → Bool) → ℝ) := LinearMap.ker meanMap
  have hsurj : Function.Surjective meanMap := fun r ↦ ⟨fun _ ↦ r, by
    change ∫ _, r ∂(dCoinMeasure d) = r; rw [integral_const, smul_eq_mul, probReal_univ, one_mul]⟩
  have hfinrank_V : Module.finrank ℝ V = 2 ^ d - 1 := by
    have hr : 1 + Module.finrank ℝ V = 2 ^ d := by
      have h := LinearMap.finrank_range_add_finrank_ker meanMap
      rwa [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, Module.finrank_pi,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h
    omega
  let v : {J : Finset (Fin d) // J.Nonempty} → V := fun J ↦
    ⟨iteratedJumpBracket (dCoinJump d) J.1 1,
      LinearMap.mem_ker.mpr ((hL2 J.1 J.2).integral_eq_zero zero_le)⟩
  have hv_norm (J : {J : Finset (Fin d) // J.Nonempty}) :
      ∫ ω, (v J).1 ω * (v J).1 ω ∂(dCoinMeasure d) = 1 := by
    have hpt (ω : Fin d → Bool) : (v J).1 ω * (v J).1 ω = 1 := by
      simp only [v, iteratedJumpBracket_dCoin J.2, le_refl, ↓reduceIte, ← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun k _ ↦ by cases ω k <;> norm_num
    simp_rw [hpt, integral_const, smul_eq_mul, probReal_univ, one_mul]
  have hv_orth {I J : {J : Finset (Fin d) // J.Nonempty}} (hne : I ≠ J) :
      ∫ ω, (v I).1 ω * (v J).1 ω ∂(dCoinMeasure d) = 0 := by
    have h0 := (hpair hne).martingaleL2Inner_eq_zero
      ((hL2 I.1 I.2).2.mono fun ω hω ↦ show
        iteratedJumpBracket (dCoinJump d) I.1 0 ω *
          iteratedJumpBracket (dCoinJump d) J.1 0 ω = 0 by
        rw [show iteratedJumpBracket (dCoinJump d) I.1 0 ω = 0 from hω, zero_mul])
      (T := (1 : ℝ≥0)) zero_le
    simpa only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, mul_comm, v] using h0
  have hv_li : LinearIndependent ℝ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hsum J
    have h0 : ∫ ω, (∑ I, c I • (v I).1) ω * (v J).1 ω ∂(dCoinMeasure d) = 0 := by
      have hval : (∑ I, c I • (v I).1) = 0 := by
        simpa [Submodule.coe_sum] using congrArg Subtype.val hsum
      rw [hval]; simp
    have hexp : ∫ ω, (∑ I, c I • (v I).1) ω * (v J).1 ω ∂(dCoinMeasure d) =
        ∑ I, c I * ∫ ω, (v I).1 ω * (v J).1 ω ∂(dCoinMeasure d) := by
      have hpt : (fun ω ↦ (∑ I, c I • (v I).1) ω * (v J).1 ω) =
          ∑ I, c I • fun ω ↦ (v I).1 ω * (v J).1 ω := funext fun ω ↦ by
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]
      change meanMap (fun ω ↦ (∑ I, c I • (v I).1) ω * (v J).1 ω) = _
      rw [hpt, map_sum]
      exact Finset.sum_congr rfl fun I _ ↦ by
        simp only [map_smul, smul_eq_mul]; rfl
    rw [hexp, Finset.sum_eq_single J (fun I _ hIJ ↦ by rw [hv_orth hIJ, mul_zero])
      (fun hJ ↦ absurd (Finset.mem_univ J) hJ), hv_norm J, mul_one] at h0
    exact h0
  have hcard : Fintype.card {J : Finset (Fin d) // J.Nonempty} = Module.finrank ℝ V := by
    have hfilt : (Finset.univ.filter fun J : Finset (Fin d) ↦ J.Nonempty) =
        (Finset.univ : Finset (Fin d)).powerset.erase ∅ := by
      ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_powerset, Finset.subset_univ, and_true, Finset.nonempty_iff_ne_empty]
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin, hfinrank_V]
  have hspan_top : Submodule.span ℝ (Set.range v) = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hv_li, hcard])
  have hY1_V : Y 1 ∈ V := LinearMap.mem_ker.mpr (hY.integral_eq_zero zero_le)
  let pairL : V →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ ω, Y 1 ω * u.1 ω ∂(dCoinMeasure d)
      map_add' := fun u w ↦ by
        simp only [Submodule.coe_add, Pi.add_apply, mul_add]
        exact integral_add Integrable.of_finite Integrable.of_finite
      map_smul' := fun c u ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have : (fun ω ↦ Y 1 ω * (c * u.1 ω)) = fun ω ↦ c * (Y 1 ω * u.1 ω) := by ext ω; ring
        rw [this, integral_const_mul] }
  have hpair_zero : pairL ⟨Y 1, hY1_V⟩ = 0 := by
    have hmem : (⟨Y 1, hY1_V⟩ : V) ∈ Submodule.span ℝ (Set.range v) := by
      rw [hspan_top]; trivial
    refine Submodule.span_induction ?_ (map_zero pairL)
      (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
      (fun a x _ hx ↦ by rw [map_smul, hx, smul_zero]) hmem
    rintro _ ⟨J, rfl⟩
    have h0 := (horth J).martingaleL2Inner_eq_zero
      (hY.2.mono fun ω hω ↦ show
        Y 0 ω * iteratedJumpBracket (dCoinJump d) J.1 0 ω = 0 by
        rw [show Y 0 ω = 0 from hω, zero_mul])
      (T := (1 : ℝ≥0)) zero_le
    simpa only [pairL, LinearMap.coe_mk, AddHom.coe_mk, v, martingaleL2Inner_apply,
      RCLike.inner_apply, conj_trivial, mul_comm] using h0
  have hY1_0 : Y 1 =ᵐ[dCoinMeasure d] 0 :=
    (martingaleL2NormSq_eq_zero_iff (hY.1.2 1)).mp (by
      simpa [pairL, Real.norm_eq_abs, sq_abs, sq] using hpair_zero)
  by_cases ht : t < 1
  · exact .of_forall fun ω ↦ ae_eq_const_zero_of_measurable_bot
      (dCoinFiltration_joinᵢ_bot d ht ▸ hY.1.1.stronglyMeasurable t)
      (hY.integral_eq_zero zero_le) ω
  · push Not at ht
    have hce := hY.1.1.condExp_ae_eq ht
    rw [condExp_of_stronglyMeasurable ((Filtration.joinᵢ (dCoinFiltration d)).le 1)
      (by rw [dCoinFiltration_joinᵢ_top d le_rfl]; exact Measurable.of_discrete.stronglyMeasurable)
      Integrable.of_finite] at hce
    exact hce.trans hY1_0

/-- Combinatorial correspondence: `davisVaraiyaMultiplicity` of
`Filtration.joinᵢ (dCoinFiltration d)` equals the number of nonempty subsets of `Fin d` and the
binomial sum `∑ k ∈ Icc 1 d, d.choose k`. -/
theorem davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration_eq_card_and_sum (d : ℕ) :
    davisVaraiyaMultiplicity (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 =
        (Fintype.card {J : Finset (Fin d) // J.Nonempty} : ℕ∞) ∧
      davisVaraiyaMultiplicity (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 =
        ((∑ k ∈ Finset.Icc 1 d, Nat.choose d k : ℕ) : ℕ∞) := by
  have hfilt : (Finset.univ.filter fun J : Finset (Fin d) ↦ J.Nonempty) =
      (Finset.univ : Finset (Fin d)).powerset.erase ∅ := by
    ext J; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
      Finset.mem_powerset, Finset.subset_univ, and_true, Finset.nonempty_iff_ne_empty]
  have hcard : Fintype.card {J : Finset (Fin d) // J.Nonempty} = 2 ^ d - 1 := by
    rw [Fintype.card_subtype, hfilt, Finset.card_erase_of_mem (Finset.empty_mem_powerset _),
      Finset.card_powerset, Finset.card_univ, Fintype.card_fin]
  have hsum : ∑ k ∈ Finset.Icc 1 d, Nat.choose d k = 2 ^ d - 1 := by
    have hfull : ∑ k ∈ Finset.range (d + 1), Nat.choose d k = 2 ^ d := Nat.sum_range_choose d
    rw [Finset.sum_range_eq_add_Ico _ (Nat.zero_lt_succ d), Nat.choose_zero_right] at hfull
    change 1 + ∑ k ∈ Finset.Icc 1 d, Nat.choose d k = 2 ^ d at hfull
    omega
  rw [davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration, hcard, hsum]; exact ⟨rfl, rfl⟩

/-- **Concrete `d = 3` witness**: joining `3` independent multiplicity-1 coin filtrations produces
Davis–Varaiya multiplicity `7 ≠ 3` and Duffie spanning number `8`. -/
theorem exists_davisVaraiyaMultiplicity_and_duffieSpanningNumber_witness :
    ∃ d : ℕ, 1 < d ∧
      (∀ k : Fin d, davisVaraiyaMultiplicity (dCoinFiltration d k) (dCoinMeasure d) 0 = 1) ∧
      davisVaraiyaMultiplicity (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 = 7 ∧
      duffieSpanningNumber (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 = 8 ∧
      Fintype.card {J : Finset (Fin d) // J.Nonempty} = 7 ∧
      davisVaraiyaMultiplicity (Filtration.joinᵢ (dCoinFiltration d)) (dCoinMeasure d) 0 ≠ d := by
  refine ⟨3, by decide, fun k ↦ davisVaraiyaMultiplicity_dCoinFiltration_factor 3 k, ?_, ?_, ?_, ?_⟩
  · rw [davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration]; norm_num
  · rw [duffieSpanningNumber_joinᵢ_dCoinFiltration]; norm_num
  · have h := (davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration_eq_card_and_sum 3).1
    rw [davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration] at h
    exact (Nat.cast_injective h).symm
  · rw [davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration]; norm_num

private def seqCoinFiltration1 :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool)) where
  seq t := if t < 2 then ⊥ else MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance
  mono' s t hst := by
    dsimp only; split_ifs with hs ht ht
    · exact le_rfl
    · exact bot_le
    · exact absurd (lt_of_le_of_lt hst ht) hs
    · exact le_rfl
  le' t := by split_ifs; exacts [bot_le, (measurable_pi_apply (1 : Fin 2)).comap_le]

/-- **Simultaneous vs. sequential jump-time separation witness** on
`(Fin 2 → Bool, dCoinMeasure 2)`:
two independent multiplicity-1 coin filtrations joined simultaneously (`t = 1` and `t = 1`) have
Davis–Varaiya multiplicity `3` and Duffie spanning number `4`, whereas the same two independent
coins revealed sequentially (`t = 1` and `t = 2`) have Davis–Varaiya multiplicity `1` and Duffie
spanning number `2`. -/
theorem exists_simultaneous_vs_sequential_multiplicity_witness :
    ∃ (ℱsim ℱseq : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool))),
      davisVaraiyaMultiplicity ℱsim (dCoinMeasure 2) 0 = 3 ∧
      duffieSpanningNumber ℱsim (dCoinMeasure 2) 0 = 4 ∧
      davisVaraiyaMultiplicity ℱseq (dCoinMeasure 2) 0 = 1 ∧
      duffieSpanningNumber ℱseq (dCoinMeasure 2) 0 = 2 := by
  let P := dCoinMeasure 2
  let ℱ₀ := dCoinFiltration 2 0
  let ℱ₁ := seqCoinFiltration1
  let ℱseq := ℱ₀.join₂ ℱ₁
  have hP_eq : P = fairCoinPairMeasure := by rfl
  have hint (f : (Fin 2 → Bool) → ℝ) :
      ∫ ω, f ω ∂P = (1 / 4 : ℝ) * (f ![true, true] + f ![true, false] + f ![false, true] +
        f ![false, false]) := by
    let b := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
    have hcomp := ((measurePreserving_finTwoArrow b).symm.integral_comp' f).symm
    rw [hP_eq, fairCoinPairMeasure_def, hcomp, integral_prod _ Integrable.of_finite]
    simp only [b, ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul,
      show ∀ a c : Bool, MeasurableEquiv.finTwoArrow.symm (a, c) = ![a, c] from
        fun a c ↦ funext fun j ↦ by fin_cases j <;> rfl]
    norm_num; ring
  have hInd : Indep (⨆ s, ℱ₀ s) (⨆ s, ℱ₁ s) P := by
    have hi := ((iIndepFun_pi (μ := fun _ : Fin 2 ↦
      ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).iIndep).indep
      (by decide : (0 : Fin 2) ≠ 1)
    refine indep_of_indep_of_le hi (iSup_le fun t ↦ ?_) (iSup_le fun t ↦ ?_)
    · change (if t < 1 then ⊥ else _) ≤ _; split_ifs; exacts [bot_le, le_rfl]
    · change (if t < 2 then ⊥ else _) ≤ _; split_ifs; exacts [bot_le, le_rfl]
  have hseq_lt1 : ∀ t < (1 : ℝ≥0), ℱseq t = ⊥ := fun t ht ↦ by
    have ht2 : t < 2 := lt_trans ht (by norm_num)
    change (if t < 1 then ⊥ else _) ⊔ (if t < 2 then ⊥ else _) = ⊥
    simp [ht, ht2]
  have hseq_Ico : ∀ t : ℝ≥0, 1 ≤ t → t < 2 →
      ℱseq t = MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance := by
    intro t ht1 ht2
    change (if t < 1 then ⊥ else _) ⊔ (if t < 2 then ⊥ else _) = _
    simp [not_lt.mpr ht1, ht2]
  have hseq_ge2 : ∀ t : ℝ≥0, 2 ≤ t →
      ℱseq t = (inferInstance : MeasurableSpace (Fin 2 → Bool)) := fun t ht2 ↦ by
    have ht1 : ¬ t < 1 := not_lt.mpr (le_trans (by norm_num) ht2)
    change (if t < 1 then ⊥ else _) ⊔ (if t < 2 then ⊥ else _) = _
    rw [ite_eq_right ht1, ite_eq_right (not_lt.mpr ht2)]
    refine le_antisymm (sup_le (measurable_pi_apply 0).comap_le (measurable_pi_apply 1).comap_le) ?_
    change (⨆ k : Fin 2, MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω k) inferInstance) ≤ _
    exact iSup_le fun k ↦ by fin_cases k; exacts [le_sup_left, le_sup_right]
  let M₀ : ℝ≥0 → (Fin 2 → Bool) → ℝ := fun t ω ↦ if 1 ≤ t then (if ω 0 then 1 else -1) else 0
  let M₁ : ℝ≥0 → (Fin 2 → Bool) → ℝ := fun t ω ↦ if 2 ≤ t then (if ω 1 then 1 else -1) else 0
  have hM₀_ℱ₀ : Martingale M₀ ℱ₀ P := by
    have hadp : StronglyAdapted ℱ₀ M₀ := fun t ↦ by
      by_cases ht : 1 ≤ t
      · simp only [M₀, ht, ↓reduceIte]
        rw [show ℱ₀ t = MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 0) inferInstance by
          change (if t < 1 then ⊥ else _) = _; rw [ite_eq_right (not_lt.mpr ht)]]
        exact ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (comap_measurable _)).stronglyMeasurable
      · simp only [M₀, ht, ↓reduceIte]; exact stronglyMeasurable_const
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    by_cases hs : 1 ≤ s
    · have ht : 1 ≤ t := hs.trans hst
      simp only [M₀, hs, ht, ↓reduceIte]
      rw [condExp_of_stronglyMeasurable (ℱ₀.le s) (by simpa [M₀, hs] using hadp s)
        Integrable.of_finite]
    · simp only [M₀, hs, ↓reduceIte]
      rw [show ℱ₀ s = ⊥ by change (if s < 1 then ⊥ else _) = ⊥; rw [ite_eq_left (lt_of_not_ge hs)],
        condExp_bot]
      by_cases ht : 1 ≤ t
      · simp only [ht, ↓reduceIte, hint]; norm_num
      · simp only [ht, ↓reduceIte, integral_zero]; rfl
  have hM₁_ℱ₁ : Martingale M₁ ℱ₁ P := by
    have hadp : StronglyAdapted ℱ₁ M₁ := fun t ↦ by
      by_cases ht : 2 ≤ t
      · simp only [M₁, ht, ↓reduceIte]
        rw [show ℱ₁ t = MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance by
          change (if t < 2 then ⊥ else _) = _; rw [ite_eq_right (not_lt.mpr ht)]]
        exact ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1)).comp
          (comap_measurable _)).stronglyMeasurable
      · simp only [M₁, ht, ↓reduceIte]; exact stronglyMeasurable_const
    refine ⟨hadp, fun s t hst ↦ ?_⟩
    by_cases hs : 2 ≤ s
    · have ht : 2 ≤ t := hs.trans hst
      simp only [M₁, hs, ht, ↓reduceIte]
      rw [condExp_of_stronglyMeasurable (ℱ₁.le s) (by simpa [M₁, hs] using hadp s)
        Integrable.of_finite]
    · simp only [M₁, hs, ↓reduceIte]
      rw [show ℱ₁ s = ⊥ by change (if s < 2 then ⊥ else _) = ⊥; rw [ite_eq_left (lt_of_not_ge hs)],
        condExp_bot]
      by_cases ht : 2 ≤ t
      · simp only [ht, ↓reduceIte, hint]; norm_num
      · simp only [ht, ↓reduceIte, integral_zero]; rfl
  let M : ℝ≥0 → (Fin 2 → Bool) → ℝ := M₀ + M₁
  have hM_c : IsCenteredL2Martingale ℱseq P 0 M :=
    ⟨⟨(hM₀_ℱ₀.join₂_left_of_indep hInd).add (hM₁_ℱ₁.join₂_right_of_indep hInd),
      fun _ ↦ MemLp.of_discrete⟩,
      .of_forall fun ω ↦ by simp [M, M₀, M₁]⟩
  have hle1 : davisVaraiyaMultiplicity ℱseq P 0 ≤ 1 := by
    refine davisVaraiyaMultiplicity_le_of_isMartingaleGeneratingFamily (m := 1) (M := fun _ ↦ M)
      ⟨fun _ ↦ hM_c, fun Y hY horth t _ ↦ ?_⟩
    have hY1_factor : ∃ f : Bool → ℝ, ∀ ω, Y 1 ω = f (ω 0) := by
      have hsm := hY.1.1.stronglyMeasurable 1
      rw [hseq_Ico 1 le_rfl (by norm_num)] at hsm
      exact exists_eq_comp_eval 0 hsm.measurable
    obtain ⟨f, hf⟩ := hY1_factor
    have hf_sum : f true + f false = 0 := by
      have h0 := hY.integral_eq_zero (t := (1 : ℝ≥0)) zero_le
      rw [show Y 1 = fun ω ↦ f (ω 0) from funext hf, hint] at h0; simp at h0; linarith
    have hf_diff : f true - f false = 0 := by
      have h0 := (horth 0).martingaleL2Inner_eq_zero
        (hY.2.mono fun ω hω ↦ show Y 0 ω * M 0 ω = 0 by
          rw [show Y 0 ω = 0 from hω, zero_mul]) (T := (1 : ℝ≥0)) zero_le
      simp only [martingaleL2Inner_apply, RCLike.inner_apply, conj_trivial, M, Pi.add_apply, M₀,
        M₁, le_refl, ↓reduceIte, show ¬ ((2 : ℝ≥0) ≤ 1) by norm_num, add_zero] at h0
      rw [show (fun ω ↦ (if ω 0 then (1 : ℝ) else -1) * Y 1 ω) =
        fun ω ↦ (if ω 0 then (1 : ℝ) else -1) * f (ω 0) from funext fun ω ↦ by rw [hf ω],
        hint] at h0
      simp at h0; linarith
    have hY1_0 : ∀ ω, Y 1 ω = 0 := fun ω ↦ by rw [hf ω]; cases ω 0 <;> linarith
    have hY2_0 : ∀ ω, Y 2 ω = 0 := by
      have horth4 := ((hY.1.tfae_isStronglyOrthogonalMartingales hM_c.1
        (fun _ ↦ zero_le)).out 1 4).mp (horth 0)
      have hfiber (b : Bool) : Y 2 ![b, true] = 0 ∧ Y 2 ![b, false] = 0 := by
        let A : Set (Fin 2 → Bool) := {ω | ω 0 = b}
        have hA : MeasurableSet[ℱseq 1] A := by
          rw [hseq_Ico 1 le_rfl (by norm_num)]
          exact ⟨{b}, measurableSet_singleton b, rfl⟩
        have hmg := hY.1.1.setIntegral_eq (by norm_num : (1 : ℝ≥0) ≤ 2) hA
        have hso := horth4 1 2 (by norm_num : (1 : ℝ≥0) ≤ 2) A hA
        have h10 : ∫ ω in A, Y 1 ω ∂P = 0 := by simp [hY1_0]
        rw [h10, ← integral_indicator MeasurableSet.of_discrete, hint] at hmg
        rw [← integral_indicator MeasurableSet.of_discrete, hint] at hso
        have hMdiff (ω : Fin 2 → Bool) : M 2 ω - M 1 ω = if ω 1 then 1 else -1 := by
          simp [M, M₀, M₁, show (1 : ℝ≥0) ≤ 2 by norm_num, show ¬ ((2 : ℝ≥0) ≤ 1) by norm_num]
        simp_rw [hY1_0, sub_zero, hMdiff] at hso
        cases b
        · simp [A, Set.indicator_apply] at hmg hso; constructor <;> linarith
        · simp [A, Set.indicator_apply] at hmg hso; constructor <;> linarith
      intro ω
      have hω : ω = ![ω 0, ω 1] := funext fun j ↦ by fin_cases j <;> rfl
      rw [hω]; cases h1 : ω 1
      · exact (hfiber (ω 0)).2
      · exact (hfiber (ω 0)).1
    by_cases ht1 : t < 1
    · exact .of_forall fun ω ↦ ae_eq_const_zero_of_measurable_bot
        (hseq_lt1 t ht1 ▸ hY.1.1.stronglyMeasurable t) (hY.integral_eq_zero zero_le) ω
    · push Not at ht1
      by_cases ht2 : t < 2
      · have hce := hY.1.1.condExp_ae_eq ht1
        have hsm_eq : ℱseq t = ℱseq 1 := by
          rw [hseq_Ico t ht1 ht2, hseq_Ico 1 le_rfl (by norm_num)]
        rw [condExp_of_stronglyMeasurable (ℱseq.le 1) (hsm_eq ▸ hY.1.1.stronglyMeasurable t)
          Integrable.of_finite] at hce
        exact hce.trans (.of_forall fun ω ↦ hY1_0 ω)
      · push Not at ht2
        have hce := hY.1.1.condExp_ae_eq ht2
        rw [condExp_of_stronglyMeasurable (ℱseq.le 2)
          (by rw [hseq_ge2 2 le_rfl]; exact Measurable.of_discrete.stronglyMeasurable)
          Integrable.of_finite] at hce
        exact hce.trans (.of_forall fun ω ↦ hY2_0 ω)
  have hne0 : davisVaraiyaMultiplicity ℱseq P 0 ≠ 0 := by
    intro h0
    have hM1 := davisVaraiyaMultiplicity_eq_zero_iff.mp h0 M hM_c 1 zero_le
    have hpt := eq_zero_of_ae_eq_zero_of_pos_singleton (dCoinMeasure_singleton_pos 2) hM1
      ![true, true]
    simp [M, M₀, M₁, show ¬ ((2 : ℝ≥0) ≤ 1) by norm_num] at hpt
  have hseq1 : davisVaraiyaMultiplicity ℱseq P 0 = 1 :=
    le_antisymm hle1 (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne0))
  refine ⟨Filtration.joinᵢ (dCoinFiltration 2), ℱseq, ?_, ?_, hseq1, ?_⟩
  · rw [davisVaraiyaMultiplicity_joinᵢ_dCoinFiltration]; norm_num
  · rw [duffieSpanningNumber_joinᵢ_dCoinFiltration]; norm_num
  · rw [duffieSpanningNumber_def, hseq1]; norm_num

end CoinMultiplicity

end MultiplicitySpanning

end ProbabilityTheory

/-! ### 5. Non-vacuity and sharpness witnesses -/

namespace MeasureTheory

section DecouplingWitnesses

private def coinDensityLeft (ω : Fin 2 → Bool) : ℝ := if ω 0 then 3 / 2 else 1 / 2

private def coinDensityRight (ω : Fin 2 → Bool) : ℝ := if ω 1 then 1 / 2 else 3 / 2

private lemma integral_fairCoinPairMeasure (f : (Fin 2 → Bool) → ℝ) :
    ∫ ω, f ω ∂fairCoinPairMeasure =
      (1 / 4 : ℝ) * (f ![true, true] + f ![true, false] + f ![false, true] +
        f ![false, false]) := by
  let b := ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hcomp := ((measurePreserving_finTwoArrow b).symm.integral_comp' f).symm
  rw [fairCoinPairMeasure_def, hcomp, integral_prod _ Integrable.of_finite]
  simp only [b, ProbabilityTheory.integral_bernoulliMeasure, smul_eq_mul,
    show ∀ a c : Bool, MeasurableEquiv.finTwoArrow.symm (a, c) = ![a, c] from
      fun a c ↦ funext fun j ↦ by fin_cases j <;> rfl]
  norm_num; ring

/-- Positive and negative witnesses on `Fin 2 → Bool` for `productDecouplingMeasure`: non-constant
product densities preserve independence and measure equivalence, whereas a correlated density
breaks independence. -/
theorem exists_productDecouplingMeasure_indep_and_not_indep :
    (∃ (L₁ L₂ : (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure (productDecouplingMeasure fairCoinPairMeasure L₁ L₂) ∧
      Indep (coinCoordFiltration 0 1) (coinCoordFiltration 1 1)
        (productDecouplingMeasure fairCoinPairMeasure L₁ L₂) ∧
      productDecouplingMeasure fairCoinPairMeasure L₁ L₂ ≪ fairCoinPairMeasure ∧
      fairCoinPairMeasure ≪ productDecouplingMeasure fairCoinPairMeasure L₁ L₂ ∧
      L₁ ![true, false] ≠ L₁ ![false, false]) ∧
    (∃ (w : (Fin 2 → Bool) → ℝ≥0∞),
      IsProbabilityMeasure (fairCoinPairMeasure.withDensity w) ∧
      ¬ Indep (coinCoordFiltration 0 1) (coinCoordFiltration 1 1)
        (fairCoinPairMeasure.withDensity w)) := by
  have hInd0 : Indep (coinCoordFiltration 0 1) (coinCoordFiltration 1 1) fairCoinPairMeasure :=
    ((iIndepFun_pi (μ := fun _ : Fin 2 ↦
        ProbabilityTheory.bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
        (X := fun _ b ↦ b) fun _ ↦ measurable_id.aemeasurable).iIndep).indep (by decide)
  have hL₁m : Measurable[coinCoordFiltration 0 1] coinDensityLeft :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (3 / 2 : ℝ) else 1 / 2)).comp
      (comap_measurable _)
  have hL₂m : Measurable[coinCoordFiltration 1 1] coinDensityRight :=
    (Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 / 2 : ℝ) else 3 / 2)).comp
      (comap_measurable _)
  have hL₁_pos : ∀ᵐ ω ∂fairCoinPairMeasure, 0 < coinDensityLeft ω :=
    .of_forall fun ω ↦ by dsimp [coinDensityLeft]; split_ifs <;> norm_num
  have hL₂_pos : ∀ᵐ ω ∂fairCoinPairMeasure, 0 < coinDensityRight ω :=
    .of_forall fun ω ↦ by dsimp [coinDensityRight]; split_ifs <;> norm_num
  have hL₁_one : ∫ ω, coinDensityLeft ω ∂fairCoinPairMeasure = 1 := by
    rw [integral_fairCoinPairMeasure]; simp [coinDensityLeft]; norm_num
  have hL₂_one : ∫ ω, coinDensityRight ω ∂fairCoinPairMeasure = 1 := by
    rw [integral_fairCoinPairMeasure]; simp [coinDensityRight]; norm_num
  refine ⟨⟨coinDensityLeft, coinDensityRight,
    isProbabilityMeasure_productDecouplingMeasure_of_indep (coinCoordFiltration 0 |>.le 1)
      (coinCoordFiltration 1 |>.le 1) hInd0 hL₁m hL₂m (hL₁_pos.mono fun _ h ↦ h.le)
      (hL₂_pos.mono fun _ h ↦ h.le) Integrable.of_finite Integrable.of_finite hL₁_one hL₂_one,
    indep_productDecouplingMeasure_of_indep (coinCoordFiltration 0 |>.le 1)
      (coinCoordFiltration 1 |>.le 1) hInd0 hL₁m hL₂m (hL₁_pos.mono fun _ h ↦ h.le)
      (hL₂_pos.mono fun _ h ↦ h.le) Integrable.of_finite Integrable.of_finite hL₁_one hL₂_one,
    productDecouplingMeasure_absolutelyContinuous _ _ _,
    absolutelyContinuous_productDecouplingMeasure Measurable.of_discrete.aemeasurable
      hL₁_pos hL₂_pos, by simp [coinDensityLeft]; norm_num⟩, ?_⟩
  let wR : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 = ω 1 then 2 else 0
  let w : (Fin 2 → Bool) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (wR ω)
  have heval (S : Set (Fin 2 → Bool)) :
      fairCoinPairMeasure.withDensity w S =
        ENNReal.ofReal ((1 / 4 : ℝ) *
          (S.indicator wR ![true, true] + S.indicator wR ![true, false] +
            S.indicator wR ![false, true] + S.indicator wR ![false, false])) := by
    rw [withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete,
      show S.indicator w = fun ω ↦ ENNReal.ofReal (S.indicator wR ω) from
        funext fun ω ↦ by by_cases hω : ω ∈ S <;> simp [w, hω],
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ S <;> simp [wR, hω]; split_ifs <;> norm_num),
      integral_fairCoinPairMeasure]
  refine ⟨w, ⟨by
    have h := heval Set.univ
    rw [h, show (1 / 4 : ℝ) * (Set.univ.indicator wR ![true, true] +
      Set.univ.indicator wR ![true, false] + Set.univ.indicator wR ![false, true] +
      Set.univ.indicator wR ![false, false]) = 1 by simp [wR]; norm_num, ENNReal.ofReal_one]⟩,
    fun hInd ↦ ?_⟩
  let A : Set (Fin 2 → Bool) := {ω | ω 0 = true}
  let B : Set (Fin 2 → Bool) := {ω | ω 1 = false}
  have hmul := (Indep_iff _ _ _).mp hInd A B ⟨{true}, measurableSet_singleton true, rfl⟩
    ⟨{false}, measurableSet_singleton false, rfl⟩
  rw [heval (A ∩ B), heval A, heval B] at hmul
  have hval : (A ∩ B).indicator wR ![true, true] + (A ∩ B).indicator wR ![true, false] +
        (A ∩ B).indicator wR ![false, true] + (A ∩ B).indicator wR ![false, false] = 0 ∧
      A.indicator wR ![true, true] + A.indicator wR ![true, false] +
        A.indicator wR ![false, true] + A.indicator wR ![false, false] = 2 ∧
      B.indicator wR ![true, true] + B.indicator wR ![true, false] +
        B.indicator wR ![false, true] + B.indicator wR ![false, false] = 2 := by
    simp [A, B, wR, Set.indicator_apply]
  rw [hval.1, hval.2.1, hval.2.2] at hmul
  have hreal := congrArg ENNReal.toReal hmul; norm_num at hreal

/-- **Genuine Amendinger decoupling witness on a correlated distribution**:
on `Fin 2 → Bool` under the correlated law `P` with `P ![true, true] = P ![false, false] = 3/8`
and `P ![true, false] = P ![false, true] = 1/8`, the two coordinates are *not* independent under
`P`, yet `HasJacodConditionalDensity` holds with strictly positive conditional density `p` and
`amendingerDecouplingMeasure P (fun ω ↦ ω 1) p` produces an equivalent probability measure
decoupling `coinCoordFiltration 0 1` and `σ(ω ↦ ω 1)` while preserving both marginals. -/
theorem exists_amendingerDecouplingMeasure_decouples_dependent :
    ∃ (P : Measure (Fin 2 → Bool)) (p : (Fin 2 → Bool) → Bool → ℝ≥0∞),
      IsProbabilityMeasure P ∧
      ¬ Indep (coinCoordFiltration 0 1)
          (MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance) P ∧
      HasJacodConditionalDensity P (coinCoordFiltration 0 1) (fun ω : Fin 2 → Bool ↦ ω 1)
        (P.map fun ω : Fin 2 → Bool ↦ ω 1) p ∧
      IsProbabilityMeasure (amendingerDecouplingMeasure P (fun ω ↦ ω 1) p) ∧
      amendingerDecouplingMeasure P (fun ω ↦ ω 1) p ≪ P ∧
      P ≪ amendingerDecouplingMeasure P (fun ω ↦ ω 1) p ∧
      Indep (coinCoordFiltration 0 1)
        (MeasurableSpace.comap (fun ω : Fin 2 → Bool ↦ ω 1) inferInstance)
        (amendingerDecouplingMeasure P (fun ω ↦ ω 1) p) := by
  let corrR : (Fin 2 → Bool) → ℝ := fun ω ↦ if ω 0 = ω 1 then 3 / 2 else 1 / 2
  let P : Measure (Fin 2 → Bool) :=
    fairCoinPairMeasure.withDensity fun ω ↦ ENNReal.ofReal (corrR ω)
  let G : (Fin 2 → Bool) → Bool := fun ω ↦ ω 1
  let pR : (Fin 2 → Bool) → Bool → ℝ := fun ω b ↦ if ω 0 = b then 3 / 2 else 1 / 2
  let p : (Fin 2 → Bool) → Bool → ℝ≥0∞ := fun ω b ↦ ENNReal.ofReal (pR ω b)
  have hP_eval (S : Set (Fin 2 → Bool)) :
      P S = ENNReal.ofReal ((1 / 4 : ℝ) *
        (S.indicator corrR ![true, true] + S.indicator corrR ![true, false] +
          S.indicator corrR ![false, true] + S.indicator corrR ![false, false])) := by
    rw [show P S = ∫⁻ ω in S, ENNReal.ofReal (corrR ω) ∂fairCoinPairMeasure from
        withDensity_apply _ MeasurableSet.of_discrete,
      ← lintegral_indicator MeasurableSet.of_discrete,
      show S.indicator (fun ω ↦ ENNReal.ofReal (corrR ω)) =
        fun ω ↦ ENNReal.ofReal (S.indicator corrR ω) from
        funext fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω],
      ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite (.of_forall fun ω ↦ by
        by_cases hω : ω ∈ S <;> simp [corrR, hω]; split_ifs <;> norm_num),
      integral_fairCoinPairMeasure]
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [hP_eval Set.univ]
    rw [show (1 / 4 : ℝ) * (Set.univ.indicator corrR ![true, true] +
      Set.univ.indicator corrR ![true, false] + Set.univ.indicator corrR ![false, true] +
      Set.univ.indicator corrR ![false, false]) = 1 by simp [corrR]; norm_num, ENNReal.ofReal_one]⟩
  have hnotInd : ¬ Indep (coinCoordFiltration 0 1)
      (MeasurableSpace.comap G inferInstance) P := by
    intro hInd
    let A : Set (Fin 2 → Bool) := {ω | ω 0 = true}
    let B : Set (Fin 2 → Bool) := {ω | ω 1 = true}
    have hmul := (Indep_iff _ _ _).mp hInd A B ⟨{true}, measurableSet_singleton true, rfl⟩
      ⟨{true}, measurableSet_singleton true, rfl⟩
    rw [hP_eval (A ∩ B), hP_eval A, hP_eval B] at hmul
    have hv : (A ∩ B).indicator corrR ![true, true] + (A ∩ B).indicator corrR ![true, false] +
          (A ∩ B).indicator corrR ![false, true] + (A ∩ B).indicator corrR ![false, false] = 3 / 2 ∧
        A.indicator corrR ![true, true] + A.indicator corrR ![true, false] +
          A.indicator corrR ![false, true] + A.indicator corrR ![false, false] = 2 ∧
        B.indicator corrR ![true, true] + B.indicator corrR ![true, false] +
          B.indicator corrR ![false, true] + B.indicator corrR ![false, false] = 2 := by
      simp [A, B, corrR, Set.indicator_apply]; norm_num
    rw [hv.1, hv.2.1, hv.2.2] at hmul
    have hreal := congrArg ENNReal.toReal hmul; norm_num at hreal
  have hPmap_bool (b : Bool) : P.map G {b} = ENNReal.ofReal (1 / 2) := by
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton b), hP_eval]
    congr 1; cases b <;> simp [G, corrR] <;> norm_num
  have hlint_P (f : (Fin 2 → Bool) → ℝ≥0∞) :
      ∫⁻ ω, f ω ∂P =
        ENNReal.ofReal (3 / 8) * f ![true, true] + ENNReal.ofReal (1 / 8) * f ![true, false] +
        ENNReal.ofReal (1 / 8) * f ![false, true] + ENNReal.ofReal (3 / 8) * f ![false, false] := by
    rw [lintegral_fintype]
    have hpts : ∀ ω : Fin 2 → Bool,
        f ω * P {ω} = P {ω} * f ω := fun _ ↦ mul_comm _ _
    simp_rw [hpts]
    have hs1 : P {![true, true]} = ENNReal.ofReal (3 / 8) := by
      rw [hP_eval]; congr 1; simp [corrR]; norm_num
    have hs2 : P {![true, false]} = ENNReal.ofReal (1 / 8) := by
      rw [hP_eval]; congr 1; simp [corrR]; norm_num
    have hs3 : P {![false, true]} = ENNReal.ofReal (1 / 8) := by
      rw [hP_eval]; congr 1; simp [corrR]; norm_num
    have hs4 : P {![false, false]} = ENNReal.ofReal (3 / 8) := by
      rw [hP_eval]; congr 1; simp [corrR]; norm_num
    have huniv : (Finset.univ : Finset (Fin 2 → Bool)) =
        {![true, true], ![true, false], ![false, true], ![false, false]} := by
      ext ω; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hω : ω = ![ω 0, ω 1] := funext fun j ↦ by fin_cases j <;> rfl
      rw [hω]; cases ω 0 <;> cases ω 1 <;> simp
    rw [huniv]; simp [hs1, hs2, hs3, hs4, add_assoc]
  have hJ : HasJacodConditionalDensity P (coinCoordFiltration 0 1) G (P.map G) p := by
    refine ⟨(coinCoordFiltration 0).le 1, Measurable.of_discrete, ?_, fun A B hA _ ↦ ?_⟩
    · have hpair : Function.uncurry p =
          (fun q : Bool × Bool ↦ ENNReal.ofReal (if q.1 = q.2 then 3 / 2 else 1 / 2)) ∘
            fun z : (Fin 2 → Bool) × Bool ↦ (z.1 0, z.2) := rfl
      rw [hpair]
      have hfst : @Measurable ((Fin 2 → Bool) × Bool) Bool
          ((coinCoordFiltration 0 1).prod inferInstance) inferInstance (fun z ↦ z.1 0) :=
        (comap_measurable (f := fun ω : Fin 2 → Bool ↦ ω 0)).comp
          (@measurable_fst (Fin 2 → Bool) Bool (coinCoordFiltration 0 1) inferInstance)
      exact Measurable.of_discrete.comp
        (hfst.prodMk (@measurable_snd (Fin 2 → Bool) Bool (coinCoordFiltration 0 1) inferInstance))
    · rcases hA with ⟨A₀, _, rfl⟩
      classical
      rw [← lintegral_indicator MeasurableSet.of_discrete, hlint_P]
      have hinner (ω : Fin 2 → Bool) :
          ∫⁻ x in B, p ω x ∂(P.map G) =
            ENNReal.ofReal (1 / 2) * (B.indicator (p ω) true + B.indicator (p ω) false) := by
        rw [← lintegral_indicator MeasurableSet.of_discrete, lintegral_fintype,
          Fintype.sum_bool, hPmap_bool true, hPmap_bool false]
        ring
      simp_rw [hinner]
      have hP_AB : P ((fun ω : Fin 2 → Bool ↦ ω 0) ⁻¹' A₀ ∩ G ⁻¹' B) =
          ENNReal.ofReal (3 / 8) *
            ((if true ∈ A₀ ∧ true ∈ B then (1 : ℝ≥0∞) else 0)) +
          ENNReal.ofReal (1 / 8) *
            ((if true ∈ A₀ ∧ false ∈ B then (1 : ℝ≥0∞) else 0)) +
          ENNReal.ofReal (1 / 8) *
            ((if false ∈ A₀ ∧ true ∈ B then (1 : ℝ≥0∞) else 0)) +
          ENNReal.ofReal (3 / 8) *
            ((if false ∈ A₀ ∧ false ∈ B then (1 : ℝ≥0∞) else 0)) := by
        rw [hP_eval]
        by_cases hAt : true ∈ A₀ <;> by_cases hAf : false ∈ A₀ <;>
          by_cases hBt : true ∈ B <;> by_cases hBf : false ∈ B <;>
          simp only [hAt, hAf, hBt, hBf, Set.indicator_apply, Set.mem_inter_iff, Set.mem_preimage,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, G, corrR,
            and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] <;>
          rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)] <;>
          simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_ofReal'] <;>
          norm_num
      rw [hP_AB]
      by_cases hAt : true ∈ A₀ <;> by_cases hAf : false ∈ A₀ <;>
        by_cases hBt : true ∈ B <;> by_cases hBf : false ∈ B <;>
        simp only [hAt, hAf, hBt, hBf, Set.indicator_apply, Set.mem_preimage,
          Matrix.cons_val_zero, p, pR,
          and_self, and_false, false_and, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add,
          Bool.false_eq_true, Bool.true_eq_false] <;>
        rw [← ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)] <;>
        simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal'] <;>
        norm_num
  have hpos : ∀ᵐ z ∂(@Measure.prod (Fin 2 → Bool) Bool (coinCoordFiltration 0 1) inferInstance
      (P.trim hJ.1) (P.map G)), 0 < p z.1 z.2 :=
    .of_forall fun z ↦ by dsimp [p, pR]; split_ifs <;> norm_num
  obtain ⟨hQprob, hQP, hPQ, hIndQ, _, _⟩ := indep_and_eq_amendingerDecouplingMeasure hJ hpos
  exact ⟨P, p, hP_prob, hnotInd, hJ, hQprob, hQP, hPQ, hIndQ⟩

/-- Positive and negative witnesses on `Fin 3 → Bool` for `iteratedJumpBracket`,
`IsStronglyOrthogonalMartingales`, and `IsCovariationJumpDecomp`:
distinct nonempty subsets `{0}`, `{0, 1}`, and `{0, 1, 2}` produce strongly orthogonal
`L²`-martingales under `Filtration.joinᵢ`, whereas `{0, 1}` is not strongly orthogonal to itself.
-/
theorem exists_iteratedJumpBracket_stronglyOrthogonal_and_not_self :
    ∃ (P : Measure (Fin 3 → Bool))
      (ℱ : Fin 3 → Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 3 → Bool)))
      (Δ : Fin 3 → ℝ≥0 → (Fin 3 → Bool) → ℝ),
      IsProbabilityMeasure P ∧ iIndep (fun k ↦ ⨆ s, ℱ k s) P ∧
      IsStronglyOrthogonalMartingales (Filtration.joinᵢ ℱ) P 0
        (iteratedJumpBracket Δ {0}) (iteratedJumpBracket Δ {0, 1}) ∧
      IsStronglyOrthogonalMartingales (Filtration.joinᵢ ℱ) P 0
        (iteratedJumpBracket Δ {0, 1}) (iteratedJumpBracket Δ {0, 1, 2}) ∧
      ¬ IsStronglyOrthogonalMartingales (Filtration.joinᵢ ℱ) P 0
        (iteratedJumpBracket Δ {0, 1}) (iteratedJumpBracket Δ {0, 1}) := by
  have hpair := (isPairwiseStronglyOrthogonal_and_generating_iteratedJumpBracket_dCoin 3).1
  refine ⟨dCoinMeasure 3, dCoinFiltration 3, dCoinJump 3, inferInstance, iIndep_dCoinFiltration 3,
    hpair (i := ⟨{0}, by decide⟩) (j := ⟨{0, 1}, by decide⟩) (by decide),
    hpair (i := ⟨{0, 1}, by decide⟩) (j := ⟨{0, 1, 2}, by decide⟩) (by decide), fun hself ↦ ?_⟩
  have hinner := hself.martingaleL2Inner_eq_zero (.of_forall fun ω ↦ by
      change iteratedJumpBracket (dCoinJump 3) {0, 1} 0 ω *
        iteratedJumpBracket (dCoinJump 3) {0, 1} 0 ω = 0
      rw [iteratedJumpBracket_dCoin (by decide : ({0, 1} : Finset (Fin 3)).Nonempty)]
      simp [show ¬ ((1 : ℝ≥0) ≤ 0) by norm_num]) (bot_le : (0 : ℝ≥0) ≤ 1)
  rw [martingaleL2Inner_self, martingaleL2NormSq_apply] at hinner
  have hsq (ω : Fin 3 → Bool) :
      ‖iteratedJumpBracket (dCoinJump 3) {0, 1} 1 ω‖ ^ 2 = 1 := by
    rw [iteratedJumpBracket_dCoin (by decide : ({0, 1} : Finset (Fin 3)).Nonempty)]
    simp only [le_refl, ↓reduceIte, Real.norm_eq_abs, sq_abs,
      Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
    cases ω 0 <;> cases ω 1 <;> norm_num
  simp_rw [hsq, integral_const, smul_eq_mul, probReal_univ, one_mul] at hinner; norm_num at hinner

private lemma isCadlag_step_one (c : ℝ) : IsCadlag (fun t : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ t then c else 0) :=
  ⟨fun t ↦ by
    by_cases ht : (1 : ℝ≥0) ≤ t
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [le_trans ht (le_of_lt hs), ht]
    · push Not at ht
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs
      simp [not_le.mpr hs.2, not_le.mpr ht],
   fun t ↦ by
    by_cases ht : (1 : ℝ≥0) < t
    · refine ⟨c, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs
      simp [le_of_lt hs.1]
    · push Not at ht
      refine ⟨0, tendsto_const_nhds.congr' ?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (not_le.mpr (lt_of_lt_of_le hs ht))).symm⟩

private lemma jumpProcess_step_one (c : ℝ) (t : ℝ≥0) :
    jumpProcess (fun s (_ : Unit) ↦ if (1 : ℝ≥0) ≤ s then c else 0) t () =
      if t = 1 then c else 0 := by
  rw [jumpProcess_apply, leftLimProcess_apply]
  by_cases ht : t = 1
  · subst ht
    have hll : Function.leftLim (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) 1 = 0 := by
      have : (𝓝[<] (1 : ℝ≥0)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, by norm_num⟩
      refine tendsto_nhds_unique (isCadlag_step_one c |>.tendsto_nhdsLT_leftLim 1) ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (ite_eq_right (not_le.mpr hs)).symm
    simp [hll]
  · simp only [ht, ↓reduceIte]
    have hcont : ContinuousAt (fun s : ℝ≥0 ↦ if (1 : ℝ≥0) ≤ s then c else 0) t := by
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
        filter_upwards [Iio_mem_nhds hlt] with s hs
        exact (ite_eq_right (not_le.mpr (show s < (1 : ℝ≥0) from hs))).symm
      · refine (continuousAt_const (y := c)).congr ?_
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        exact (ite_eq_left (le_of_lt (show (1 : ℝ≥0) < s from hs))).symm
    rw [hcont.continuousWithinAt.leftLim_eq, sub_self]

/-- **Positive and negative witnesses for `IsCovariationJumpDecomp`**:
for the single-jump martingale `M = iteratedJumpBracket (dCoinJump 2) {0}` with self-covariation
`covar = jointIteratedJumpBracket (dCoinJump 2) {0} {0}`, `(0, jumpProcess M, jumpProcess M)` is a
valid `IsCovariationJumpDecomp`, whereas the bogus surrogate `(covar, 0, 0)` fails
`IsCovariationJumpDecomp` because `covar` is discontinuous and `0 ≠ jumpProcess M`. -/
theorem exists_isCovariationJumpDecomp_and_not_continuous_surrogate :
    ∃ (P : Measure (Fin 2 → Bool))
      (ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (Fin 2 → Bool)))
      (M covar : ℝ≥0 → (Fin 2 → Bool) → ℝ),
      IsProbabilityMeasure P ∧
      IsCovariationJumpDecomp ℱ P M M 0 covar (jumpProcess M) (jumpProcess M) ∧
      ¬ IsCovariationJumpDecomp ℱ P M M covar covar 0 0 := by
  let P := dCoinMeasure 2
  let ℱ := Filtration.joinᵢ (dCoinFiltration 2)
  let M := iteratedJumpBracket (dCoinJump 2) {0}
  let covar := jointIteratedJumpBracket (dCoinJump 2) {0} {0}
  have hM_eq (t : ℝ≥0) (ω : Fin 2 → Bool) :
      M t ω = if 1 ≤ t then (if ω 0 then 1 else -1) else 0 := by
    rw [show M t ω = _ from iteratedJumpBracket_dCoin (d := 2)
      (by decide : ({0} : Finset (Fin 2)).Nonempty) t ω]
    simp
  have hcov_eq (t : ℝ≥0) (ω : Fin 2 → Bool) : covar t ω = if 1 ≤ t then 1 else 0 := by
    rw [show covar t ω = _ from jointIteratedJumpBracket_dCoin (d := 2)
      (by decide : ({0} : Finset (Fin 2)).Nonempty) t ω]
    by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [ht]
    cases ω 0 <;> norm_num
  have hM_cad : ∀ ω, IsCadlag (fun t ↦ M t ω) := fun ω ↦ by
    simpa only [hM_eq] using isCadlag_step_one (if ω 0 then (1 : ℝ) else -1)
  have hM_jump (t : ℝ≥0) (ω : Fin 2 → Bool) :
      jumpProcess M t ω = if t = 1 then (if ω 0 then 1 else -1) else 0 := by
    have h1 := jumpProcess_step_one (if ω 0 then (1 : ℝ) else -1) t
    simpa [jumpProcess_apply, leftLimProcess_apply, hM_eq] using h1
  have hL2 := (isPairwiseStronglyOrthogonal_and_generating_iteratedJumpBracket_dCoin 2).2.1
    ⟨{0}, by decide⟩
  have hcov_br : IsCovariationBracket ℱ P 0 M M covar := by
    have hmul (t : ℝ≥0) (ω : Fin 2 → Bool) : M t ω * M t ω = covar t ω := by
      rw [hM_eq, hcov_eq]; split_ifs <;> cases ω 0 <;> norm_num
    refine ⟨fun t ↦ by
        have : covar t = fun ω ↦ M t ω * M t ω := funext fun ω ↦ (hmul t ω).symm
        rw [this]; exact (hL2.1.1.stronglyAdapted t).mul (hL2.1.1.stronglyAdapted t),
      fun _ ↦ Integrable.of_finite, .of_forall fun ω ↦ by rw [hcov_eq]; simp,
      hL2.1.2, hL2.1.2,
      (show (fun t ω ↦ M t ω * M t ω - covar t ω) = 0 from
        funext fun t ↦ funext fun ω ↦ by rw [hmul]; exact sub_self _) ▸ martingale_zero ℝ _ _⟩
  refine ⟨P, ℱ, M, covar, inferInstance, ?_, ?_⟩
  · refine ⟨hcov_br, .of_forall hM_cad, .of_forall hM_cad, .of_forall fun _ ↦ continuous_const,
      .of_forall fun _ _ ↦ rfl, .of_forall fun _ _ ↦ rfl, fun t ↦ .of_forall fun ω ↦ ?_⟩
    change covar t ω = 0 + pureJumpBracket (jumpProcess M) (jumpProcess M) t ω
    rw [zero_add, hcov_eq, pureJumpBracket_apply, tsum_eq_single (1 : ℝ≥0)]
    · rw [hM_jump]
      by_cases ht : (1 : ℝ≥0) ≤ t <;> simp [ht]
      cases ω 0 <;> norm_num
    · intro s hs; rw [hM_jump]; simp [hs]
  · intro hbad
    have hzero : (fun ω ↦ (0 : ℝ)) =ᵐ[P] fun ω ↦ jumpProcess M 1 ω :=
      hbad.2.2.2.2.1.mono fun ω hω ↦ hω 1
    have hpt : jumpProcess M 1 ![true, true] = 0 :=
      eq_zero_of_ae_eq_zero_of_pos_singleton (dCoinMeasure_singleton_pos 2)
        hzero.symm ![true, true]
    rw [hM_jump] at hpt
    simp at hpt

end DecouplingWitnesses

end MeasureTheory
