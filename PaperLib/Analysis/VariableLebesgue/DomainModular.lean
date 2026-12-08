/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.VariableLebesgue.Basic
public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Domain Variable Modulars and Luxemburg Norms

Extended conjugate exponents, essential extrema on subsets $E \subseteq \mathbb{R}^n$, and domain
variable modulars and Luxemburg norms for $L^{p(\cdot)}(E)$, including convexity, subadditivity,
homogeneity, faithfulness, Fatou's lemma, and the unit-ball modular equivalence.

## Main declarations

- `MeasureTheory.VariableLebesgue.ennConj`, `MeasureTheory.VariableLebesgue.domInfSet`,
  `MeasureTheory.VariableLebesgue.domFinSet`, `MeasureTheory.VariableLebesgue.domEssInf`,
  `MeasureTheory.VariableLebesgue.domEssSup`, `MeasureTheory.VariableLebesgue.IsDomExponent`,
  `MeasureTheory.VariableLebesgue.domEssInf_ennConj`,
  `MeasureTheory.VariableLebesgue.domEssSup_ennConj`.
- `MeasureTheory.VariableLebesgue.domModularENNReal`,
  `MeasureTheory.VariableLebesgue.domModular`,
  `MeasureTheory.VariableLebesgue.domLpNormENNReal`,
  `MeasureTheory.VariableLebesgue.domLpNorm`, `MeasureTheory.VariableLebesgue.MemDomVarLp`.
- `MeasureTheory.VariableLebesgue.domModularENNReal_convex`,
  `MeasureTheory.VariableLebesgue.domLpNorm_add_le`,
  `MeasureTheory.VariableLebesgue.domLpNorm_smul`,
  `MeasureTheory.VariableLebesgue.domLpNorm_eq_zero_iff`,
  `MeasureTheory.VariableLebesgue.domModularENNReal_liminf_le`,
  `MeasureTheory.VariableLebesgue.domLpNorm_le_one_iff_domModular_le_one`.
-/

@[expose] public section

namespace MeasureTheory.VariableLebesgue

open Filter MeasureTheory Set
open scoped ENNReal Topology

/-! ### Extended conjugate exponents and domain extrema -/

section ExtendedConjugate

/-- Extended Hölder conjugate exponent $q' = (1 - q^{-1})^{-1}$ on $\mathbb{R}_{\ge 0}^\infty$,
with $1' = \infty$ and $\infty' = 1$. -/
noncomputable def ennConj (q : ℝ≥0∞) : ℝ≥0∞ :=
  (1 - q⁻¹)⁻¹

/-- Definitional unfolding of `ennConj`. -/
lemma ennConj_def (q : ℝ≥0∞) : ennConj q = (1 - q⁻¹)⁻¹ := rfl

@[simp, grind =]
lemma ennConj_one : ennConj 1 = ⊤ := by
  simp [ennConj]

@[simp, grind =]
lemma ennConj_top : ennConj ⊤ = 1 := by
  simp [ennConj]

@[simp]
lemma ennConj_zero : ennConj 0 = ⊤ := by
  simp [ennConj]

/-- Reciprocal of the extended conjugate exponent: $(q')^{-1} = 1 - q^{-1}$. -/
lemma inv_ennConj (q : ℝ≥0∞) : (ennConj q)⁻¹ = 1 - q⁻¹ := by
  rw [ennConj_def, inv_inv]

/-- Every extended conjugate exponent satisfies $1 \le q'$. -/
lemma one_le_ennConj (q : ℝ≥0∞) : 1 ≤ ennConj q := by
  rw [ennConj_def, ← ENNReal.inv_le_one, inv_inv]
  exact tsub_le_self

/-- Reciprocal Hölder identity $q^{-1} + (q')^{-1} = 1$ for $1 \le q \le \infty$. -/
theorem inv_add_inv_ennConj {q : ℝ≥0∞} (hq : 1 ≤ q) : q⁻¹ + (ennConj q)⁻¹ = 1 := by
  rw [inv_ennConj, add_tsub_cancel_of_le (ENNReal.inv_le_one.mpr hq)]

/-- Involution property $(q')' = q$ for all $1 \le q \le \infty$. -/
theorem ennConj_ennConj {q : ℝ≥0∞} (hq : 1 ≤ q) : ennConj (ennConj q) = q := by
  apply inv_injective
  rw [inv_ennConj, inv_ennConj, ENNReal.sub_sub_cancel ENNReal.one_ne_top
    (ENNReal.inv_le_one.mpr hq)]

/-- Antitonicity of `ennConj` on $\mathbb{R}_{\ge 0}^\infty$. -/
theorem ennConj_antitone : Antitone ennConj := fun _ _ h ↦
  ENNReal.inv_le_inv.mpr (tsub_le_tsub_left (ENNReal.inv_le_inv.mpr h) 1)

/-- Monotonicity reversal $q_2' \le q_1'$ whenever $q_1 \le q_2$. -/
lemma ennConj_le_ennConj {q₁ q₂ : ℝ≥0∞} (h : q₁ ≤ q₂) : ennConj q₂ ≤ ennConj q₁ :=
  ennConj_antitone h

/-- Strict lower bound $1 < q'$ iff $q < \infty$. -/
lemma one_lt_ennConj_iff {q : ℝ≥0∞} : 1 < ennConj q ↔ q < ⊤ := by
  rw [ennConj_def, ← ENNReal.inv_lt_inv, inv_inv, inv_one,
    ENNReal.sub_lt_self_iff ENNReal.one_ne_top]
  simp [ENNReal.inv_pos, lt_top_iff_ne_top]

/-- Finiteness $q' < \infty$ iff $1 < q$. -/
lemma ennConj_lt_top_iff {q : ℝ≥0∞} : ennConj q < ⊤ ↔ 1 < q := by
  rw [ennConj_def, ENNReal.inv_lt_top, tsub_pos_iff_lt, ENNReal.inv_lt_one]

/-- Borel measurability of `ennConj`. -/
lemma measurable_ennConj : Measurable ennConj :=
  ennConj_antitone.measurable

/-- Galois-type equivalence $c \le q' \iff q \le c'$ on $\mathbb{R}_{\ge 0}^\infty$. -/
lemma le_ennConj_iff {c q : ℝ≥0∞} : c ≤ ennConj q ↔ q ≤ ennConj c := by
  constructor <;> intro h
  · rw [← ENNReal.inv_le_inv, inv_ennConj]
    have h1 : (ennConj q)⁻¹ ≤ c⁻¹ := ENNReal.inv_le_inv.mpr h
    rw [inv_ennConj, tsub_le_iff_right, add_comm] at h1
    exact tsub_le_iff_right.mpr h1
  · rw [← ENNReal.inv_le_inv, inv_ennConj]
    have h1 : (ennConj c)⁻¹ ≤ q⁻¹ := ENNReal.inv_le_inv.mpr h
    rw [inv_ennConj, tsub_le_iff_right, add_comm] at h1
    exact tsub_le_iff_right.mpr h1

/-- Galois-type equivalence $q' \le d \iff d' \le q$ for $1 \le d < \infty$. -/
lemma ennConj_le_iff {d q : ℝ≥0∞} (hd1 : 1 ≤ d) (hdtop : d < ⊤) :
    ennConj q ≤ d ↔ ennConj d ≤ q := by
  constructor
  · intro h
    have hq1 : 1 ≤ q := by
      by_contra! hlt
      have hq' : ennConj q = ⊤ := by
        rw [ennConj_def, tsub_eq_zero_of_le (ENNReal.one_le_inv.mpr hlt.le), ENNReal.inv_zero]
      exact hdtop.ne (top_le_iff.mp (hq' ▸ h))
    simpa only [ennConj_ennConj hq1] using ennConj_antitone h
  · intro h
    simpa only [ennConj_ennConj hd1] using ennConj_antitone h

/-- Real-valued formula $(q')_{\mathbb{R}} = q_{\mathbb{R}} / (q_{\mathbb{R}} - 1)$ for
$1 < q < \infty$. -/
theorem toReal_ennConj {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q < ⊤) :
    (ennConj q).toReal = q.toReal / (q.toReal - 1) := by
  have hq1r : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop.ne).mpr hq1
  have hsub : q.toReal - 1 ≠ 0 := sub_ne_zero.mpr hq1r.ne'
  rw [ennConj_def, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le
    (ENNReal.inv_le_one.mpr hq1.le) ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_inv]
  field_simp

/-- Product identity $(q_{\mathbb{R}} - 1)((q')_{\mathbb{R}} - 1) = 1$ for $1 < q < \infty$. -/
theorem mul_sub_one_toReal_ennConj {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q < ⊤) :
    (q.toReal - 1) * ((ennConj q).toReal - 1) = 1 := by
  have hq1r : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop.ne).mpr hq1
  have hsub : q.toReal - 1 ≠ 0 := sub_ne_zero.mpr hq1r.ne'
  rw [toReal_ennConj hq1 hqtop]
  field_simp
  ring

/-- `Real.HolderConjugate` relation between `q.toReal` and `(ennConj q).toReal` for
$1 < q < \infty$. -/
lemma holderConjugate_toReal_ennConj {q : ℝ≥0∞} (hq1 : 1 < q) (hqtop : q < ⊤) :
    q.toReal.HolderConjugate (ennConj q).toReal := by
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq1r : 1 < q.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hqtop.ne).mpr hq1
  have hq'1 : 1 < ennConj q := one_lt_ennConj_iff.mpr hqtop
  refine Real.holderConjugate_iff.mpr ⟨hq1r, ?_⟩
  rw [← ENNReal.toReal_inv, ← ENNReal.toReal_inv, ← ENNReal.toReal_add
    (ENNReal.inv_ne_top.mpr hq0) (ENNReal.inv_ne_top.mpr (zero_lt_one.trans hq'1).ne'),
    inv_add_inv_ennConj hq1.le, ENNReal.toReal_one]

end ExtendedConjugate

section DomainExtrema

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}

/-- The subset $\{x \in E : p(x) = \infty\}$ where the exponent takes the value $\infty$. -/
def domInfSet (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (E : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ E | p x = ⊤}

/-- Definitional unfolding of `domInfSet`. -/
lemma domInfSet_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    domInfSet p E = {x ∈ E | p x = ⊤} := rfl

@[simp, grind =]
lemma mem_domInfSet {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ domInfSet p E ↔ x ∈ E ∧ p x = ⊤ := Iff.rfl

/-- Inclusion `domInfSet p E ⊆ E`. -/
lemma domInfSet_subset : domInfSet p E ⊆ E := fun _ hx ↦ hx.1

/-- The subset $\{x \in E : p(x) < \infty\}$ where the exponent is finite. -/
def domFinSet (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (E : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x ∈ E | p x ≠ ⊤}

/-- Definitional unfolding of `domFinSet`. -/
lemma domFinSet_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    domFinSet p E = {x ∈ E | p x ≠ ⊤} := rfl

@[simp, grind =]
lemma mem_domFinSet {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ domFinSet p E ↔ x ∈ E ∧ p x ≠ ⊤ := Iff.rfl

/-- Inclusion `domFinSet p E ⊆ E`. -/
lemma domFinSet_subset : domFinSet p E ⊆ E := fun _ hx ↦ hx.1

/-- Essential infimum $p_-(E) = \mathrm{ess\,inf}_E p$ with respect to Lebesgue measure
restricted to `E`. -/
noncomputable def domEssInf (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  essInf p (volume.restrict E)

/-- Definitional unfolding of `domEssInf`. -/
lemma domEssInf_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    domEssInf p E = essInf p (volume.restrict E) := rfl

/-- Essential supremum $p_+(E) = \mathrm{ess\,sup}_E p$ with respect to Lebesgue measure
restricted to `E`. -/
noncomputable def domEssSup (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ≥0∞ :=
  essSup p (volume.restrict E)

/-- Definitional unfolding of `domEssSup`. -/
lemma domEssSup_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    domEssSup p E = essSup p (volume.restrict E) := rfl

/-- Admissibility predicate for a domain exponent $p : \mathbb{R}^n \to [0, \infty]$ on $E$:
$p$ is `volume.restrict E`-a.e. measurable and satisfies $1 \le p(x)$ `volume.restrict E`-a.e. -/
def IsDomExponent (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : Prop :=
  AEMeasurable p (volume.restrict E) ∧ ∀ᵐ x ∂(volume.restrict E), 1 ≤ p x

/-- Definitional unfolding of `IsDomExponent`. -/
lemma isDomExponent_def (E : Set (EuclideanSpace ℝ (Fin n)))
    (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    IsDomExponent E p =
      (AEMeasurable p (volume.restrict E) ∧ ∀ᵐ x ∂(volume.restrict E), 1 ≤ p x) := rfl

@[simp, grind =]
lemma isDomExponent_iff :
    IsDomExponent E p ↔
      AEMeasurable p (volume.restrict E) ∧ ∀ᵐ x ∂(volume.restrict E), 1 ≤ p x := Iff.rfl

/-- Almost-everywhere measurability of an admissible domain exponent. -/
lemma IsDomExponent.aemeasurable (hp : IsDomExponent E p) :
    AEMeasurable p (volume.restrict E) := hp.1

/-- Almost-everywhere lower bound $1 \le p(x)$ of an admissible domain exponent. -/
lemma IsDomExponent.ae_one_le (hp : IsDomExponent E p) :
    ∀ᵐ x ∂(volume.restrict E), 1 ≤ p x := hp.2

/-- Closure of `IsDomExponent E` under pointwise extended conjugation `ennConj`. -/
theorem IsDomExponent.ennConj (hp : IsDomExponent E p) :
    IsDomExponent E (VariableLebesgue.ennConj ∘ p) :=
  ⟨measurable_ennConj.comp_aemeasurable hp.1,
    ae_of_all _ fun x ↦ one_le_ennConj (p x)⟩

/-- Restriction of `IsDomExponent` to a subset $E_1 \subseteq E_2$. -/
lemma IsDomExponent.mono_set {E₁ E₂ : Set (EuclideanSpace ℝ (Fin n))} (hE : E₁ ⊆ E₂)
    (hp : IsDomExponent E₂ p) : IsDomExponent E₁ p :=
  ⟨hp.1.mono_measure (Measure.restrict_mono hE le_rfl),
    hp.2.filter_mono (ae_mono (Measure.restrict_mono hE le_rfl))⟩

/-- Any a.e. measurable exponent with $1 < p_-(E)$ satisfies `IsDomExponent E p`. -/
lemma isDomExponent_of_one_lt_domEssInf (hm : AEMeasurable p (volume.restrict E))
    (hinf : 1 < domEssInf p E) : IsDomExponent E p :=
  ⟨hm, (ae_lt_of_lt_essInf hinf).mono fun _ hx ↦ hx.le⟩

private lemma restrict_inter_eq_restrict_mk (hm : AEMeasurable p (volume.restrict E))
    {S : Set ℝ≥0∞} (hS : MeasurableSet S) :
    volume.restrict (E ∩ p ⁻¹' S) = (volume.restrict E).restrict (hm.mk p ⁻¹' S) := by
  have hmk_meas : MeasurableSet (hm.mk p ⁻¹' S) := hS.preimage hm.measurable_mk
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hm.ae_eq_mk)
  rw [Measure.restrict_restrict hmk_meas]
  refine Measure.restrict_congr_set ?_
  change ∀ᵐ x ∂volume, x ∈ E ∩ p ⁻¹' S ↔ x ∈ hm.mk p ⁻¹' S ∩ E
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) ((Measure.restrict_apply hN_meas).symm.trans hN_zero)
  simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage] at hx ⊢
  by_contra hxN
  have h1 : p x = hm.mk p x := not_not.mp (fun h ↦ hxN ⟨hN_sub h, by tauto⟩)
  exact hx (by simp [h1, and_comm])

/-- Almost-everywhere finiteness of `p` on `domFinSet p E`. -/
lemma ae_lt_top_domFinSet (hm : AEMeasurable p (volume.restrict E)) :
    ∀ᵐ x ∂(volume.restrict (domFinSet p E)), p x < ⊤ := by
  rw [show domFinSet p E = E ∩ p ⁻¹' {⊤}ᶜ from rfl,
    restrict_inter_eq_restrict_mk hm (measurableSet_singleton ⊤).compl]
  have hmk_meas : MeasurableSet (hm.mk p ⁻¹' {⊤}ᶜ) :=
    (measurableSet_singleton (⊤ : ℝ≥0∞)).compl.preimage hm.measurable_mk
  have hae1 : ∀ᵐ x ∂((volume.restrict E).restrict (hm.mk p ⁻¹' {⊤}ᶜ)),
      hm.mk p x ≠ ⊤ := ae_restrict_mem hmk_meas
  have hae2 : p =ᵐ[(volume.restrict E).restrict (hm.mk p ⁻¹' {⊤}ᶜ)] hm.mk p :=
    hm.ae_eq_mk.filter_mono (ae_mono Measure.restrict_le_self)
  filter_upwards [hae1, hae2] with x h1 h2
  exact lt_top_iff_ne_top.mpr (h2 ▸ h1)

/-- Decomposition of `volume.restrict E` into the finite and infinite exponent parts when `p`
is a.e. measurable on `E`. -/
lemma restrict_domFinSet_add_restrict_domInfSet (hm : AEMeasurable p (volume.restrict E)) :
    volume.restrict (domFinSet p E) + volume.restrict (domInfSet p E) = volume.restrict E := by
  have hF_eq : volume.restrict (domFinSet p E) =
      (volume.restrict E).restrict (hm.mk p ⁻¹' {⊤})ᶜ :=
    restrict_inter_eq_restrict_mk hm (measurableSet_singleton ⊤).compl
  have hI_eq : volume.restrict (domInfSet p E) =
      (volume.restrict E).restrict (hm.mk p ⁻¹' {⊤}) :=
    restrict_inter_eq_restrict_mk hm (measurableSet_singleton ⊤)
  have hI_meas : MeasurableSet (hm.mk p ⁻¹' {⊤}) :=
    (measurableSet_singleton (⊤ : ℝ≥0∞)).preimage hm.measurable_mk
  rw [hF_eq, hI_eq, add_comm, Measure.restrict_add_restrict_compl hI_meas]

/-- Splitting `volume.restrict E`-a.e. statements into `domFinSet p E` and `domInfSet p E`. -/
lemma ae_domFinSet_and_domInfSet (hm : AEMeasurable p (volume.restrict E))
    {P : EuclideanSpace ℝ (Fin n) → Prop} :
    (∀ᵐ x ∂(volume.restrict E), P x) ↔
      (∀ᵐ x ∂(volume.restrict (domFinSet p E)), P x) ∧
        (∀ᵐ x ∂(volume.restrict (domInfSet p E)), P x) := by
  conv_lhs => rw [← restrict_domFinSet_add_restrict_domInfSet hm]
  exact ae_add_measure_iff

/-- When `domEssSup p E < ⊤`, the infinite exponent locus `domInfSet p E` has zero measure. -/
lemma restrict_domInfSet_eq_zero_of_domEssSup_lt_top (hm : AEMeasurable p (volume.restrict E))
    (hsup : domEssSup p E < ⊤) : volume.restrict (domInfSet p E) = 0 := by
  have hae_pm : ∀ᵐ x ∂(volume.restrict E), hm.mk p x ≠ ⊤ := by
    filter_upwards [hm.ae_eq_mk, ae_lt_of_essSup_lt hsup] with x h1 h2
    exact h1 ▸ h2.ne
  rw [show domInfSet p E = E ∩ p ⁻¹' {⊤} from rfl,
    restrict_inter_eq_restrict_mk hm (measurableSet_singleton ⊤), Measure.restrict_eq_zero]
  simpa [preimage, not_ne_iff] using ae_iff.mp hae_pm

/-- Essential infimum of the pointwise extended conjugate exponent:
$\mathrm{ess\,inf}_E (p') = (\mathrm{ess\,sup}_E p)'$. -/
theorem domEssInf_ennConj (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) :
    domEssInf (VariableLebesgue.ennConj ∘ p) E = VariableLebesgue.ennConj (domEssSup p E) := by
  rw [domEssInf_def, domEssSup_def]
  refine le_antisymm ?_ (le_essInf_of_ae_le _
    ((ENNReal.ae_le_essSup p).mono fun x hx ↦ ennConj_antitone hx))
  refine le_ennConj_iff.mpr (essSup_le_of_ae_le _ ?_)
  exact (ae_essInf_le (f := VariableLebesgue.ennConj ∘ p)).mono fun x hx ↦
    le_ennConj_iff.mp hx

/-- Essential supremum of the pointwise extended conjugate exponent on a set of nonzero
Lebesgue measure: $\mathrm{ess\,sup}_E (p') = (\mathrm{ess\,inf}_E p)'$. -/
theorem domEssSup_ennConj (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    {E : Set (EuclideanSpace ℝ (Fin n))} (hE : volume E ≠ 0) :
    domEssSup (VariableLebesgue.ennConj ∘ p) E = VariableLebesgue.ennConj (domEssInf p E) := by
  have hμ : volume.restrict E ≠ 0 := by
    intro h0
    apply hE
    rw [← Measure.restrict_apply_univ, h0]
    rfl
  rw [domEssSup_def, domEssInf_def]
  refine le_antisymm
    (essSup_le_of_ae_le _ ((ae_essInf_le (f := p)).mono fun x hx ↦ ennConj_antitone hx)) ?_
  set d := essSup (VariableLebesgue.ennConj ∘ p) (volume.restrict E)
  rcases eq_top_or_lt_top d with htop | hlt
  · rw [htop]; exact le_top
  · have hd1 : 1 ≤ d := by
      calc (1 : ℝ≥0∞) = essSup (fun _ ↦ (1 : ℝ≥0∞)) (volume.restrict E) := (essSup_const 1 hμ).symm
        _ ≤ d := essSup_mono_ae (ae_of_all _ fun x ↦ one_le_ennConj (p x))
    have hae : ∀ᵐ x ∂(volume.restrict E), VariableLebesgue.ennConj d ≤ p x :=
      (ENNReal.ae_le_essSup (VariableLebesgue.ennConj ∘ p)).mono fun _ hx ↦
        (ennConj_le_iff hd1 hlt).mp hx
    calc VariableLebesgue.ennConj (essInf p (volume.restrict E))
        ≤ VariableLebesgue.ennConj (VariableLebesgue.ennConj d) :=
          ennConj_antitone (le_essInf_of_ae_le _ hae)
      _ = d := ennConj_ennConj hd1

/-- Strict lower bound $1 < (p')_-(E)$ whenever $p_+(E) < \infty$. -/
lemma one_lt_domEssInf_ennConj (hsup : domEssSup p E < ⊤) :
    1 < domEssInf (VariableLebesgue.ennConj ∘ p) E := by
  rw [domEssInf_ennConj]
  exact one_lt_ennConj_iff.mpr hsup

/-- Finiteness $(p')_+(E) < \infty$ whenever $1 < p_-(E)$. -/
lemma domEssSup_ennConj_lt_top (hinf : 1 < domEssInf p E) :
    domEssSup (VariableLebesgue.ennConj ∘ p) E < ⊤ := by
  by_cases hE : volume E = 0
  · have hμ : volume.restrict E = 0 := Measure.restrict_eq_zero.mpr hE
    rw [domEssSup_def, hμ, essSup_measure_zero]
    exact ENNReal.zero_lt_top
  · rw [domEssSup_ennConj p hE, ennConj_lt_top_iff]
    exact hinf

/-- Almost-everywhere real lower bound $(p_-(E))_{\mathbb{R}} \le p(x)_{\mathbb{R}}$ when
$p_+(E) < \infty$. -/
lemma ae_domEssInf_le_toReal (hsup : domEssSup p E < ⊤) :
    ∀ᵐ x ∂(volume.restrict E), (domEssInf p E).toReal ≤ (p x).toReal := by
  filter_upwards [ae_essInf_le (f := p), ae_lt_of_essSup_lt hsup] with x h1 h2
  exact ENNReal.toReal_mono h2.ne h1

/-- Almost-everywhere real upper bound $p(x)_{\mathbb{R}} \le (p_+(E))_{\mathbb{R}}$ when
$p_+(E) < \infty$. -/
lemma ae_toReal_le_domEssSup (hsup : domEssSup p E < ⊤) :
    ∀ᵐ x ∂(volume.restrict E), (p x).toReal ≤ (domEssSup p E).toReal := by
  filter_upwards [ENNReal.ae_le_essSup p] with x hx
  exact ENNReal.toReal_mono hsup.ne hx

end DomainExtrema

/-! ### Domain modular and Luxemburg norm -/

section DomainModularNorm

variable {n : ℕ} {p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {E : Set (EuclideanSpace ℝ (Fin n))}

/-- Extended domain variable modular
$\varrho_{p(\cdot), E}(g) = \int_{E_{\mathrm{fin}}} g(x)^{p(x)_{\mathbb{R}}}\,dx
+ \mathrm{ess\,sup}_{E_{\infty}} g$. -/
noncomputable def domModularENNReal (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  (∫⁻ x in domFinSet p E, g x ^ (p x).toReal) + essSup g (volume.restrict (domInfSet p E))

/-- Definitional unfolding of `domModularENNReal`. -/
lemma domModularENNReal_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    domModularENNReal p E g =
      (∫⁻ x in domFinSet p E, g x ^ (p x).toReal) +
        essSup g (volume.restrict (domInfSet p E)) := rfl

/-- Real domain variable modular $\varrho_{p(\cdot), E}(f) = \varrho_{p(\cdot), E}(|f|)$. -/
noncomputable def domModular (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  domModularENNReal p E (fun x ↦ ENNReal.ofReal |f x|)

/-- Definitional unfolding of `domModular`. -/
lemma domModular_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domModular p E f = domModularENNReal p E (fun x ↦ ENNReal.ofReal |f x|) := rfl

/-- Extended domain variable Luxemburg norm
$\|g\|_{L^{p(\cdot)}(E)} = \inf \{ \eta \in (0, \infty) :
\varrho_{p(\cdot), E}(g / \eta) \le 1 \}$. -/
noncomputable def domLpNormENNReal (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ domModularENNReal p E (fun x ↦ g x / η) ≤ 1}

/-- Definitional unfolding of `domLpNormENNReal`. -/
lemma domLpNormENNReal_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    domLpNormENNReal p E g =
      sInf {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ domModularENNReal p E (fun x ↦ g x / η) ≤ 1} := rfl

/-- Real domain variable Luxemburg norm $\|f\|_{L^{p(\cdot)}(E)}$. -/
noncomputable def domLpNorm (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  domLpNormENNReal p E (fun x ↦ ENNReal.ofReal |f x|)

/-- Definitional unfolding of `domLpNorm`. -/
lemma domLpNorm_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domLpNorm p E f = domLpNormENNReal p E (fun x ↦ ENNReal.ofReal |f x|) := rfl

/-- Membership predicate for the domain variable exponent Lebesgue space $L^{p(\cdot)}(E)$. -/
def MemDomVarLp (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable f (volume.restrict E) ∧ domLpNorm p E f < ⊤

/-- Definitional unfolding of `MemDomVarLp`. -/
lemma memDomVarLp_def (p : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (E : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemDomVarLp p E f =
      (AEStronglyMeasurable f (volume.restrict E) ∧ domLpNorm p E f < ⊤) := rfl

@[simp, grind =]
lemma memDomVarLp_iff {f : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemDomVarLp p E f ↔ AEStronglyMeasurable f (volume.restrict E) ∧ domLpNorm p E f < ⊤ :=
  Iff.rfl

/-- Pointwise monotonicity of `domModularENNReal`. -/
lemma domModularENNReal_mono {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ x, g₁ x ≤ g₂ x) : domModularENNReal p E g₁ ≤ domModularENNReal p E g₂ :=
  add_le_add (lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (h x) ENNReal.toReal_nonneg)
    (essSup_mono_ae (ae_of_all _ h))

/-- Almost-everywhere monotonicity of `domModularENNReal` on `E`. -/
lemma domModularENNReal_mono_ae {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ᵐ x ∂(volume.restrict E), g₁ x ≤ g₂ x) :
    domModularENNReal p E g₁ ≤ domModularENNReal p E g₂ := by
  have hF : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), g₁ x ≤ g₂ x :=
    h.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
  have hI : ∀ᵐ x ∂(volume.restrict (domInfSet p E)), g₁ x ≤ g₂ x :=
    h.filter_mono (ae_mono (Measure.restrict_mono domInfSet_subset le_rfl))
  exact add_le_add
    (lintegral_mono_ae (hF.mono fun _ hx ↦ ENNReal.rpow_le_rpow hx ENNReal.toReal_nonneg))
    (essSup_mono_ae hI)

/-- Pointwise monotonicity of `domModular`. -/
lemma domModular_mono {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ x, |f₁ x| ≤ |f₂ x|) : domModular p E f₁ ≤ domModular p E f₂ :=
  domModularENNReal_mono fun x ↦ ENNReal.ofReal_le_ofReal (h x)

/-- Almost-everywhere congruence invariance of `domModularENNReal` on `E`. -/
lemma domModularENNReal_congr_ae {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : g₁ =ᵐ[volume.restrict E] g₂) : domModularENNReal p E g₁ = domModularENNReal p E g₂ :=
  le_antisymm (domModularENNReal_mono_ae h.le) (domModularENNReal_mono_ae h.symm.le)

/-- Almost-everywhere congruence invariance of `domModular` on `E`. -/
lemma domModular_congr_ae {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f₁ =ᵐ[volume.restrict E] f₂) : domModular p E f₁ = domModular p E f₂ :=
  domModularENNReal_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Vanishing of `domModularENNReal p E 0` under `IsDomExponent E p`. -/
lemma domModularENNReal_zero (hp : IsDomExponent E p) : domModularENNReal p E 0 = 0 := by
  rw [domModularENNReal_def]
  have hF : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), (0 : ℝ≥0∞) ^ (p x).toReal = 0 := by
    have h1 : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), 1 ≤ p x :=
      hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
    filter_upwards [h1, ae_lt_top_domFinSet hp.1] with x hx hfin
    have hpos : 0 < (p x).toReal := zero_lt_one.trans_le
      (by simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hx)
    exact ENNReal.zero_rpow_of_pos hpos
  have hess :
      essSup (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) (volume.restrict (domInfSet p E)) = 0 := by
    simp
  simp only [Pi.zero_apply]
  rw [lintegral_congr_ae hF, lintegral_zero, hess, zero_add]

/-- Vanishing of `domModular p E 0` under `IsDomExponent E p`. -/
lemma domModular_zero (hp : IsDomExponent E p) : domModular p E 0 = 0 := by
  rw [domModular_def]
  simpa [Pi.zero_def] using domModularENNReal_zero hp

/-- Negation invariance `domModular p E (-f) = domModular p E f`. -/
@[simp]
lemma domModular_neg (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domModular p E (-f) = domModular p E f := by
  simp [domModular_def]

/-- When `domEssSup p E < ⊤`, `domModularENNReal` reduces to the finite-set integral. -/
lemma domModularENNReal_eq_lintegral_of_domEssSup_lt_top
    (hm : AEMeasurable p (volume.restrict E)) (hsup : domEssSup p E < ⊤)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    domModularENNReal p E g = ∫⁻ x in domFinSet p E, g x ^ (p x).toReal := by
  rw [domModularENNReal_def, restrict_domInfSet_eq_zero_of_domEssSup_lt_top hm hsup,
    essSup_measure_zero, bot_eq_zero', add_zero]

/-- When `domEssSup p E < ⊤`, `domModular` reduces to the finite-set integral. -/
lemma domModular_eq_lintegral_of_domEssSup_lt_top
    (hm : AEMeasurable p (volume.restrict E)) (hsup : domEssSup p E < ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domModular p E f = ∫⁻ x in domFinSet p E, ENNReal.ofReal |f x| ^ (p x).toReal :=
  domModularENNReal_eq_lintegral_of_domEssSup_lt_top hm hsup _

/-- Pointwise monotonicity of `domLpNormENNReal`. -/
lemma domLpNormENNReal_mono {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ x, g₁ x ≤ g₂ x) : domLpNormENNReal p E g₁ ≤ domLpNormENNReal p E g₂ := by
  refine sInf_le_sInf fun η ⟨h0, htop, hle⟩ ↦ ⟨h0, htop, le_trans ?_ hle⟩
  exact domModularENNReal_mono fun x ↦ ENNReal.div_le_div_right (h x) η

/-- Almost-everywhere monotonicity of `domLpNormENNReal` on `E`. -/
lemma domLpNormENNReal_mono_ae {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : ∀ᵐ x ∂(volume.restrict E), g₁ x ≤ g₂ x) :
    domLpNormENNReal p E g₁ ≤ domLpNormENNReal p E g₂ := by
  refine sInf_le_sInf fun η ⟨h0, htop, hle⟩ ↦ ⟨h0, htop, le_trans ?_ hle⟩
  exact domModularENNReal_mono_ae (h.mono fun _ hx ↦ ENNReal.div_le_div_right hx η)

/-- Pointwise monotonicity of `domLpNorm`. -/
lemma domLpNorm_mono {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : ∀ x, |f₁ x| ≤ |f₂ x|) : domLpNorm p E f₁ ≤ domLpNorm p E f₂ :=
  domLpNormENNReal_mono fun x ↦ ENNReal.ofReal_le_ofReal (h x)

/-- Almost-everywhere congruence invariance of `domLpNormENNReal` on `E`. -/
lemma domLpNormENNReal_congr_ae {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h : g₁ =ᵐ[volume.restrict E] g₂) : domLpNormENNReal p E g₁ = domLpNormENNReal p E g₂ :=
  le_antisymm (domLpNormENNReal_mono_ae h.le) (domLpNormENNReal_mono_ae h.symm.le)

/-- Almost-everywhere congruence invariance of `domLpNorm` on `E`. -/
lemma domLpNorm_congr_ae {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : f₁ =ᵐ[volume.restrict E] f₂) : domLpNorm p E f₁ = domLpNorm p E f₂ :=
  domLpNormENNReal_congr_ae (h.mono fun _ hx ↦ by dsimp only; rw [hx])

/-- Vanishing of `domLpNormENNReal p E 0` under `IsDomExponent E p`. -/
lemma domLpNormENNReal_zero (hp : IsDomExponent E p) : domLpNormENNReal p E 0 = 0 := by
  refine le_antisymm ?_ bot_le
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  rw [zero_add]
  refine sInf_le ⟨ENNReal.coe_pos.mpr hε, ENNReal.coe_lt_top, ?_⟩
  have hzero : (fun x : EuclideanSpace ℝ (Fin n) ↦
      (0 : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) x / (ε : ℝ≥0∞)) = 0 := by
    ext; simp
  rw [hzero, domModularENNReal_zero hp]
  exact zero_le_one

/-- Vanishing of `domLpNorm p E 0` under `IsDomExponent E p`. -/
lemma domLpNorm_zero (hp : IsDomExponent E p) : domLpNorm p E 0 = 0 := by
  rw [domLpNorm_def]
  simpa [Pi.zero_def] using domLpNormENNReal_zero hp

/-- Negation invariance `domLpNorm p E (-f) = domLpNorm p E f`. -/
@[simp]
lemma domLpNorm_neg (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domLpNorm p E (-f) = domLpNorm p E f := by
  simp [domLpNorm_def]

/-- Upper bound on `domLpNormENNReal` from a finite scale `η > 0` with modular `≤ 1`. -/
lemma domLpNormENNReal_le_of_domModularENNReal_le_one
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} {η : ℝ≥0∞} (h0 : 0 < η) (htop : η < ⊤)
    (hle : domModularENNReal p E (fun x ↦ g x / η) ≤ 1) :
    domLpNormENNReal p E g ≤ η :=
  sInf_le ⟨h0, htop, hle⟩

/-- Upper bound on `domLpNorm` from a positive real scale `η > 0` with modular `≤ 1`. -/
lemma domLpNorm_le_of_domModular_le_one
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {η : ℝ} (h0 : 0 < η)
    (hle : domModular p E (fun x ↦ f x / η) ≤ 1) :
    domLpNorm p E f ≤ ENNReal.ofReal η := by
  refine domLpNormENNReal_le_of_domModularENNReal_le_one (ENNReal.ofReal_pos.mpr h0)
    ENNReal.ofReal_lt_top ?_
  refine (le_of_eq ?_).trans hle
  congr 1; ext x
  rw [abs_div, abs_of_pos h0, ENNReal.ofReal_div_of_pos h0]

private lemma ennreal_rpow_convex_pointwise {t₁ t₂ a b : ℝ≥0∞} (ht : t₁ + t₂ = 1)
    {q : ℝ} (hq : 1 ≤ q) :
    (t₁ * a + t₂ * b) ^ q ≤ t₁ * a ^ q + t₂ * b ^ q := by
  rcases eq_or_ne t₁ 0 with rfl | ht1
  · simp only [zero_add] at ht; rw [ht]; simp
  rcases eq_or_ne t₂ 0 with rfl | ht2
  · simp only [add_zero] at ht; rw [ht]; simp
  have ht1_top : t₁ ≠ ⊤ := fun h ↦ by simp [h] at ht
  have ht2_top : t₂ ≠ ⊤ := fun h ↦ by simp [h] at ht
  rcases eq_or_ne a ⊤ with rfl | ha
  · calc (t₁ * ⊤ + t₂ * b) ^ q ≤ ⊤ := le_top
      _ = t₁ * ⊤ ^ q + t₂ * b ^ q := by
        rw [ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hq), ENNReal.mul_top ht1, top_add]
  rcases eq_or_ne b ⊤ with rfl | hb
  · calc (t₁ * a + t₂ * ⊤) ^ q ≤ ⊤ := le_top
      _ = t₁ * a ^ q + t₂ * ⊤ ^ q := by
        rw [ENNReal.top_rpow_of_pos (zero_lt_one.trans_le hq), ENNReal.mul_top ht2, add_top]
  set t₁' := t₁.toNNReal
  set t₂' := t₂.toNNReal
  set a' := a.toNNReal
  set b' := b.toNNReal
  have ht₁' : (t₁' : ℝ≥0∞) = t₁ := ENNReal.coe_toNNReal ht1_top
  have ht₂' : (t₂' : ℝ≥0∞) = t₂ := ENNReal.coe_toNNReal ht2_top
  have ha' : (a' : ℝ≥0∞) = a := ENNReal.coe_toNNReal ha
  have hb' : (b' : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb
  rw [← ht₁', ← ht₂'] at ht
  rw [← ht₁', ← ht₂', ← ha', ← hb']
  have ht_real : (t₁' : ℝ) + (t₂' : ℝ) = 1 := by exact_mod_cast ht
  have hconv := (convexOn_rpow hq).2 (show (a' : ℝ) ∈ Set.Ici (0 : ℝ) from a'.coe_nonneg)
    (show (b' : ℝ) ∈ Set.Ici (0 : ℝ) from b'.coe_nonneg) t₁'.coe_nonneg t₂'.coe_nonneg ht_real
  simp only [smul_eq_mul] at hconv
  rw [← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hq),
    ← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hq),
    ← ENNReal.coe_rpow_of_nonneg _ (zero_le_one.trans hq),
    ← ENNReal.coe_mul, ← ENNReal.coe_mul, ← ENNReal.coe_add,
    ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  exact hconv

/-- Convexity of the extended domain modular `domModularENNReal` under `IsDomExponent E p`. -/
theorem domModularENNReal_convex (hp : IsDomExponent E p)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg₁ : AEMeasurable g₁ (volume.restrict E)) (hg₂ : AEMeasurable g₂ (volume.restrict E))
    {t₁ t₂ : ℝ≥0∞} (ht : t₁ + t₂ = 1) :
    domModularENNReal p E (fun x ↦ t₁ * g₁ x + t₂ * g₂ x) ≤
      t₁ * domModularENNReal p E g₁ + t₂ * domModularENNReal p E g₂ := by
  have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
    hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hg₁F : AEMeasurable g₁ (volume.restrict (domFinSet p E)) :=
    hg₁.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hg₂F : AEMeasurable g₂ (volume.restrict (domFinSet p E)) :=
    hg₂.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hr₁ : AEMeasurable (fun x ↦ g₁ x ^ (p x).toReal) (volume.restrict (domFinSet p E)) :=
    hg₁F.pow hpF.ennreal_toReal
  have hr₂ : AEMeasurable (fun x ↦ g₂ x ^ (p x).toReal) (volume.restrict (domFinSet p E)) :=
    hg₂F.pow hpF.ennreal_toReal
  have hp1F : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), 1 ≤ p x :=
    hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
  have hpt : ∀ᵐ x ∂(volume.restrict (domFinSet p E)),
      (t₁ * g₁ x + t₂ * g₂ x) ^ (p x).toReal ≤
        t₁ * g₁ x ^ (p x).toReal + t₂ * g₂ x ^ (p x).toReal := by
    filter_upwards [hp1F] with x hx
    rcases eq_or_ne (p x) ⊤ with htop | hfin
    · simp only [htop, ENNReal.toReal_top, ENNReal.rpow_zero, mul_one]
      exact ht.ge
    · have hq : 1 ≤ (p x).toReal := by
        simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin).mpr hx
      exact ennreal_rpow_convex_pointwise ht hq
  have hint : ∫⁻ x in domFinSet p E, (t₁ * g₁ x + t₂ * g₂ x) ^ (p x).toReal ≤
      t₁ * (∫⁻ x in domFinSet p E, g₁ x ^ (p x).toReal) +
        t₂ * (∫⁻ x in domFinSet p E, g₂ x ^ (p x).toReal) := by
    calc ∫⁻ x in domFinSet p E, (t₁ * g₁ x + t₂ * g₂ x) ^ (p x).toReal
        ≤ ∫⁻ x in domFinSet p E, (t₁ * g₁ x ^ (p x).toReal + t₂ * g₂ x ^ (p x).toReal) :=
          lintegral_mono_ae hpt
      _ = (∫⁻ x in domFinSet p E, t₁ * g₁ x ^ (p x).toReal) +
            (∫⁻ x in domFinSet p E, t₂ * g₂ x ^ (p x).toReal) :=
          lintegral_add_left' (hr₁.const_mul t₁) _
      _ = t₁ * (∫⁻ x in domFinSet p E, g₁ x ^ (p x).toReal) +
            t₂ * (∫⁻ x in domFinSet p E, g₂ x ^ (p x).toReal) := by
          rw [lintegral_const_mul'' t₁ hr₁, lintegral_const_mul'' t₂ hr₂]
  have hess : essSup (fun x ↦ t₁ * g₁ x + t₂ * g₂ x) (volume.restrict (domInfSet p E)) ≤
      t₁ * essSup g₁ (volume.restrict (domInfSet p E)) +
        t₂ * essSup g₂ (volume.restrict (domInfSet p E)) :=
    (ENNReal.essSup_add_le _ _).trans
      (add_le_add ENNReal.essSup_const_mul.le ENNReal.essSup_const_mul.le)
  calc domModularENNReal p E (fun x ↦ t₁ * g₁ x + t₂ * g₂ x)
      ≤ (t₁ * (∫⁻ x in domFinSet p E, g₁ x ^ (p x).toReal) +
          t₂ * (∫⁻ x in domFinSet p E, g₂ x ^ (p x).toReal)) +
          (t₁ * essSup g₁ (volume.restrict (domInfSet p E)) +
          t₂ * essSup g₂ (volume.restrict (domInfSet p E))) := add_le_add hint hess
    _ = t₁ * domModularENNReal p E g₁ + t₂ * domModularENNReal p E g₂ := by
        rw [domModularENNReal_def, domModularENNReal_def, mul_add, mul_add]
        ring

/-- Convexity of the real domain modular `domModular` under `IsDomExponent E p`. -/
theorem domModular_convex (hp : IsDomExponent E p)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict E))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict E))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) (ht : t₁ + t₂ = 1) :
    domModular p E (fun x ↦ t₁ * f₁ x + t₂ * f₂ x) ≤
      ENNReal.ofReal t₁ * domModular p E f₁ + ENNReal.ofReal t₂ * domModular p E f₂ := by
  have hg₁ : AEMeasurable (fun x ↦ ENNReal.ofReal |f₁ x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₁.norm.aemeasurable
  have hg₂ : AEMeasurable (fun x ↦ ENNReal.ofReal |f₂ x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₂.norm.aemeasurable
  have hsum : ENNReal.ofReal t₁ + ENNReal.ofReal t₂ = 1 := by
    rw [← ENNReal.ofReal_add ht₁ ht₂, ht, ENNReal.ofReal_one]
  refine (domModularENNReal_mono fun x ↦ ?_).trans
    (domModularENNReal_convex hp hg₁ hg₂ hsum)
  calc ENNReal.ofReal |t₁ * f₁ x + t₂ * f₂ x|
      ≤ ENNReal.ofReal (|t₁ * f₁ x| + |t₂ * f₂ x|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = ENNReal.ofReal t₁ * ENNReal.ofReal |f₁ x| +
          ENNReal.ofReal t₂ * ENNReal.ofReal |f₂ x| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ht₁, abs_of_nonneg ht₂,
          ENNReal.ofReal_add (mul_nonneg ht₁ (abs_nonneg _)) (mul_nonneg ht₂ (abs_nonneg _)),
          ENNReal.ofReal_mul ht₁, ENNReal.ofReal_mul ht₂]

/-- Subadditivity of `domLpNormENNReal` under `IsDomExponent E p`. -/
theorem domLpNormENNReal_add_le (hp : IsDomExponent E p)
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg₁ : AEMeasurable g₁ (volume.restrict E)) (hg₂ : AEMeasurable g₂ (volume.restrict E)) :
    domLpNormENNReal p E (g₁ + g₂) ≤ domLpNormENNReal p E g₁ + domLpNormENNReal p E g₂ := by
  set N₁ := domLpNormENNReal p E g₁
  set N₂ := domLpNormENNReal p E g₂
  rcases eq_top_or_lt_top N₁ with h1 | h1
  · rw [h1, top_add]; exact le_top
  rcases eq_top_or_lt_top N₂ with h2 | h2
  · rw [h2, add_top]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ0 : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
  obtain ⟨η₁, ⟨hη₁0, hη₁top, hmod₁⟩, hη₁lt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right h1.ne hδ0.ne')
  obtain ⟨η₂, ⟨hη₂0, hη₂top, hmod₂⟩, hη₂lt⟩ := sInf_lt_iff.mp (ENNReal.lt_add_right h2.ne hδ0.ne')
  have hsum0 : 0 < η₁ + η₂ := add_pos_of_pos_of_nonneg hη₁0 bot_le
  have hsumtop : η₁ + η₂ < ⊤ := ENNReal.add_lt_top.mpr ⟨hη₁top, hη₂top⟩
  have ht : η₁ / (η₁ + η₂) + η₂ / (η₁ + η₂) = 1 := by
    rw [← ENNReal.add_div, ENNReal.div_self hsum0.ne' hsumtop.ne]
  have hdiv : (fun x ↦ (g₁ x + g₂ x) / (η₁ + η₂)) =
      fun x ↦ (η₁ / (η₁ + η₂)) * (g₁ x / η₁) + (η₂ / (η₁ + η₂)) * (g₂ x / η₂) := by
    ext x
    have hc₁ : (η₁ / (η₁ + η₂)) * (g₁ x / η₁) = g₁ x / (η₁ + η₂) := by
      calc (η₁ / (η₁ + η₂)) * (g₁ x / η₁)
          = (g₁ x / (η₁ + η₂)) * (η₁ * η₁⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = g₁ x / (η₁ + η₂) := by rw [ENNReal.mul_inv_cancel hη₁0.ne' hη₁top.ne, mul_one]
    have hc₂ : (η₂ / (η₁ + η₂)) * (g₂ x / η₂) = g₂ x / (η₁ + η₂) := by
      calc (η₂ / (η₁ + η₂)) * (g₂ x / η₂)
          = (g₂ x / (η₁ + η₂)) * (η₂ * η₂⁻¹) := by simp only [div_eq_mul_inv]; ring
        _ = g₂ x / (η₁ + η₂) := by rw [ENNReal.mul_inv_cancel hη₂0.ne' hη₂top.ne, mul_one]
    rw [hc₁, hc₂, ENNReal.add_div]
  have hmod_sum : domModularENNReal p E (fun x ↦ (g₁ x + g₂ x) / (η₁ + η₂)) ≤ 1 := by
    rw [hdiv]
    refine (domModularENNReal_convex hp (hg₁.div_const η₁) (hg₂.div_const η₂) ht).trans ?_
    calc (η₁ / (η₁ + η₂)) * domModularENNReal p E (fun x ↦ g₁ x / η₁) +
          (η₂ / (η₁ + η₂)) * domModularENNReal p E (fun x ↦ g₂ x / η₂)
        ≤ (η₁ / (η₁ + η₂)) * 1 + (η₂ / (η₁ + η₂)) * 1 := by gcongr
      _ = 1 := by rw [mul_one, mul_one, ht]
  calc domLpNormENNReal p E (g₁ + g₂)
      ≤ η₁ + η₂ := domLpNormENNReal_le_of_domModularENNReal_le_one hsum0 hsumtop hmod_sum
    _ ≤ (N₁ + δ) + (N₂ + δ) := add_le_add hη₁lt.le hη₂lt.le
    _ = N₁ + N₂ + ε := by
        rw [add_assoc N₁ δ (N₂ + δ), add_left_comm δ N₂ δ, ← add_assoc N₁ N₂ (δ + δ),
          ENNReal.add_halves]

/-- Triangle inequality for `domLpNorm` under `IsDomExponent E p`. -/
theorem domLpNorm_add_le (hp : IsDomExponent E p)
    {f₁ f₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₁ : AEStronglyMeasurable f₁ (volume.restrict E))
    (hf₂ : AEStronglyMeasurable f₂ (volume.restrict E)) :
    domLpNorm p E (f₁ + f₂) ≤ domLpNorm p E f₁ + domLpNorm p E f₂ := by
  have hg₁ : AEMeasurable (fun x ↦ ENNReal.ofReal |f₁ x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₁.norm.aemeasurable
  have hg₂ : AEMeasurable (fun x ↦ ENNReal.ofReal |f₂ x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf₂.norm.aemeasurable
  refine (domLpNormENNReal_mono fun x ↦ ?_).trans (domLpNormENNReal_add_le hp hg₁ hg₂)
  exact (ENNReal.ofReal_le_ofReal (abs_add_le (f₁ x) (f₂ x))).trans_eq
    (ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _))

/-- Positive homogeneity of `domLpNormENNReal` under finite scalar multiplication. -/
theorem domLpNormENNReal_const_mul (hp : IsDomExponent E p) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    domLpNormENNReal p E (fun x ↦ c * g x) = c * domLpNormENNReal p E g := by
  rcases eq_or_ne c 0 with rfl | hc0
  · simp only [zero_mul]
    exact domLpNormENNReal_zero hp
  have hdiv_eq : ∀ η x, (c * g x) / η = g x / (η / c) := fun η x ↦ by
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr (ENNReal.inv_ne_top.mpr hc0)) (Or.inr (ENNReal.inv_ne_zero.mpr hc)),
      inv_inv]
    ring
  refine le_antisymm ?_ ?_
  · rw [mul_comm c, ← ENNReal.div_le_iff hc0 hc]
    refine le_sInf fun ξ ⟨hξ0, hξtop, hmod⟩ ↦ ?_
    rw [ENNReal.div_le_iff hc0 hc, mul_comm ξ c]
    refine sInf_le ⟨ENNReal.mul_pos hc0 hξ0.ne', ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc)
      hξtop, ?_⟩
    have hcx : c * ξ / c = ξ := by
      rw [div_eq_mul_inv, mul_comm c ξ, mul_assoc, ENNReal.mul_inv_cancel hc0 hc, mul_one]
    simpa [hdiv_eq, hcx] using hmod
  · refine le_sInf fun η ⟨hη0, hηtop, hmod⟩ ↦ ?_
    rw [mul_comm c, ← ENNReal.le_div_iff_mul_le (Or.inl hc0) (Or.inl hc)]
    refine sInf_le ⟨ENNReal.div_pos hη0.ne' hc, ENNReal.div_lt_top hηtop.ne hc0, ?_⟩
    simpa [hdiv_eq] using hmod

/-- Absolute homogeneity of `domLpNorm` under real scalar multiplication. -/
theorem domLpNorm_smul (hp : IsDomExponent E p) (c : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    domLpNorm p E (c • f) = ENNReal.ofReal |c| * domLpNorm p E f := by
  rw [domLpNorm_def, domLpNorm_def, ← domLpNormENNReal_const_mul hp ENNReal.ofReal_ne_top]
  congr 1; ext x
  simp [Pi.smul_apply, smul_eq_mul, abs_mul, ENNReal.ofReal_mul (abs_nonneg c)]

/-- Faithfulness of `domLpNormENNReal`: $\|g\|_{L^{p(\cdot)}(E)} = 0 \iff g = 0$ a.e. on $E$. -/
theorem domLpNormENNReal_eq_zero_iff (hp : IsDomExponent E p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict E)) :
    domLpNormENNReal p E g = 0 ↔ g =ᵐ[volume.restrict E] 0 := by
  constructor
  · intro h0
    have hmod_le : ∀ k : ℕ, domModularENNReal p E (fun x ↦ ((k + 1 : ℕ) : ℝ≥0∞) * g x) ≤ 1 := by
      intro k
      have hkpos : (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
      obtain ⟨η, ⟨_, _, hmod⟩, hηle⟩ := sInf_lt_iff.mp (h0.symm ▸ hkpos)
      refine (domModularENNReal_mono fun x ↦ ?_).trans hmod
      rw [div_eq_mul_inv, mul_comm]
      gcongr
      exact ENNReal.le_inv_iff_le_inv.mp hηle.le
    have hI0 : g =ᵐ[volume.restrict (domInfSet p E)] 0 := by
      rw [← ENNReal.essSup_eq_zero_iff]
      refine eq_bot_iff.mpr (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
      rw [bot_eq_zero, zero_add]
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
      have h1 : ((k + 1 : ℕ) : ℝ≥0∞) * essSup g (volume.restrict (domInfSet p E)) ≤ 1 := by
        rw [← ENNReal.essSup_const_mul]
        exact le_trans le_add_self (hmod_le k)
      have h2 : essSup g (volume.restrict (domInfSet p E)) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        rw [← one_div, ENNReal.le_div_iff_mul_le
          (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
          (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
        exact h1
      refine h2.trans ?_
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
        ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hk.le)
    have hF0 : g =ᵐ[volume.restrict (domFinSet p E)] 0 := by
      have hp1F : ∀ᵐ x ∂(volume.restrict (domFinSet p E)), 1 ≤ p x :=
        hp.2.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
      have hint0 : ∫⁻ x in domFinSet p E, g x ^ (p x).toReal = 0 := by
        refine eq_bot_iff.mpr (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_)
        rw [bot_eq_zero, zero_add]
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt (NNReal.coe_pos.mpr hε)
        have hle_k : ((k + 1 : ℕ) : ℝ≥0∞) * ∫⁻ x in domFinSet p E, g x ^ (p x).toReal ≤ 1 := by
          rw [← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)]
          refine (lintegral_mono_ae (hp1F.and (ae_lt_top_domFinSet hp.1) |>.mono
            fun x ⟨hx, hfin⟩ ↦ ?_)).trans ((le_self_add).trans (hmod_le k))
          have hq : 1 ≤ (p x).toReal := by
            simpa using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hfin.ne).mpr hx
          rw [ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]
          refine mul_le_mul_left ?_ _
          calc ((k + 1 : ℕ) : ℝ≥0∞) = ((k + 1 : ℕ) : ℝ≥0∞) ^ (1 : ℝ) :=
                (ENNReal.rpow_one _).symm
            _ ≤ ((k + 1 : ℕ) : ℝ≥0∞) ^ (p x).toReal :=
                ENNReal.rpow_le_rpow_of_exponent_le (by simp) hq
        have h2 : ∫⁻ x in domFinSet p E, g x ^ (p x).toReal ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [← one_div, ENNReal.le_div_iff_mul_le
            (Or.inl (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)))
            (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
          exact hle_k
        refine h2.trans ?_
        rw [← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos (Nat.cast_pos.mpr (Nat.succ_pos k)),
          ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [one_div] using hk.le)
      have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
        hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
      have hgF : AEMeasurable g (volume.restrict (domFinSet p E)) :=
        hg.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
      have hae_rpow : (fun x ↦ g x ^ (p x).toReal) =ᵐ[volume.restrict (domFinSet p E)] 0 :=
        (lintegral_eq_zero_iff' (hgF.pow hpF.ennreal_toReal)).mp hint0
      filter_upwards [hae_rpow, hp1F, ae_lt_top_domFinSet hp.1] with x hx _ _
      rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨h0, _⟩ | ⟨_, hneg⟩
      · exact h0
      · exact absurd hneg (not_lt_of_ge ENNReal.toReal_nonneg)
    exact (ae_domFinSet_and_domInfSet hp.1).mpr ⟨hF0, hI0⟩
  · intro h0
    rw [domLpNormENNReal_congr_ae h0]
    exact domLpNormENNReal_zero hp

/-- Faithfulness of `domLpNorm`: $\|f\|_{L^{p(\cdot)}(E)} = 0 \iff f = 0$ a.e. on $E$. -/
theorem domLpNorm_eq_zero_iff (hp : IsDomExponent E p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E)) :
    domLpNorm p E f = 0 ↔ f =ᵐ[volume.restrict E] 0 := by
  have hg : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.norm.aemeasurable
  rw [domLpNorm_def, domLpNormENNReal_eq_zero_iff hp hg]
  refine ⟨fun h ↦ h.mono fun x hx ↦ ?_, fun h ↦ h.mono fun x hx ↦ ?_⟩
  · simp only [Pi.zero_apply, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at hx
    exact hx
  · simp only [Pi.zero_apply] at hx ⊢
    simp [hx]

private lemma ennreal_liminf_add_le (a b : ℕ → ℝ≥0∞) :
    atTop.liminf a + atTop.liminf b ≤ atTop.liminf (fun k ↦ a k + b k) := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε htop ↦ ?_
  have ha_lt : atTop.liminf a < ⊤ :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ le_self_add)
      (by isBoundedDefault) (by isBoundedDefault)).trans_lt htop
  have hb_lt : atTop.liminf b < ⊤ :=
    (liminf_le_liminf (Eventually.of_forall fun k ↦ le_add_self)
      (by isBoundedDefault) (by isBoundedDefault)).trans_lt htop
  rcases eq_or_ne (atTop.liminf a) 0 with ha0 | ha0
  · rw [ha0, zero_add]
    exact (liminf_le_liminf (Eventually.of_forall fun k ↦ le_add_self)
      (by isBoundedDefault) (by isBoundedDefault)).trans le_self_add
  rcases eq_or_ne (atTop.liminf b) 0 with hb0 | hb0
  · rw [hb0, add_zero]
    exact (liminf_le_liminf (Eventually.of_forall fun k ↦ le_self_add)
      (by isBoundedDefault) (by isBoundedDefault)).trans le_self_add
  set δ : ℝ≥0∞ := (ε : ℝ≥0∞) / 2
  have hδ0 : 0 < δ := ENNReal.div_pos (ENNReal.coe_pos.mpr hε).ne' ENNReal.ofNat_ne_top
  have hfa : ∀ᶠ k in atTop, atTop.liminf a - δ < a k :=
    eventually_lt_of_lt_liminf (ENNReal.sub_lt_self ha_lt.ne ha0 hδ0.ne') (by isBoundedDefault)
  have hfb : ∀ᶠ k in atTop, atTop.liminf b - δ < b k :=
    eventually_lt_of_lt_liminf (ENNReal.sub_lt_self hb_lt.ne hb0 hδ0.ne') (by isBoundedDefault)
  have hle : (atTop.liminf a - δ) + (atTop.liminf b - δ) ≤ atTop.liminf (fun k ↦ a k + b k) := by
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hfa, hfb] with k hka hkb
    exact add_le_add hka.le hkb.le
  calc atTop.liminf a + atTop.liminf b
      ≤ ((atTop.liminf a - δ) + δ) + ((atTop.liminf b - δ) + δ) :=
        add_le_add le_tsub_add le_tsub_add
    _ = ((atTop.liminf a - δ) + (atTop.liminf b - δ)) + (δ + δ) := by ring
    _ ≤ atTop.liminf (fun k ↦ a k + b k) + ε := by
        rw [ENNReal.add_halves]
        gcongr

/-- Fatou's lemma for the extended domain modular `domModularENNReal`. -/
theorem domModularENNReal_liminf_le (hp : IsDomExponent E p)
    {g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (hg : ∀ k, AEMeasurable (g k) (volume.restrict E))
    {g_lim : EuclideanSpace ℝ (Fin n) → ℝ≥0∞}
    (h_ae : ∀ᵐ x ∂(volume.restrict E), Tendsto (fun k ↦ g k x) atTop (𝓝 (g_lim x))) :
    domModularENNReal p E g_lim ≤ atTop.liminf (fun k ↦ domModularENNReal p E (g k)) := by
  have hpF : AEMeasurable p (volume.restrict (domFinSet p E)) :=
    hp.1.mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)
  have hF_ae : ∀ᵐ x ∂(volume.restrict (domFinSet p E)),
      Tendsto (fun k ↦ g k x) atTop (𝓝 (g_lim x)) :=
    h_ae.filter_mono (ae_mono (Measure.restrict_mono domFinSet_subset le_rfl))
  have hI_ae : ∀ᵐ x ∂(volume.restrict (domInfSet p E)),
      Tendsto (fun k ↦ g k x) atTop (𝓝 (g_lim x)) :=
    h_ae.filter_mono (ae_mono (Measure.restrict_mono domInfSet_subset le_rfl))
  have hF_lim : (fun x ↦ g_lim x ^ (p x).toReal) =ᵐ[volume.restrict (domFinSet p E)]
      fun x ↦ atTop.liminf (fun k ↦ g k x ^ (p x).toReal) := by
    filter_upwards [hF_ae] with x hx
    exact (Tendsto.liminf_eq (ENNReal.continuous_rpow_const.continuousAt.tendsto.comp hx)).symm
  have hF_le : ∫⁻ x in domFinSet p E, g_lim x ^ (p x).toReal ≤
      atTop.liminf (fun k ↦ ∫⁻ x in domFinSet p E, g k x ^ (p x).toReal) := by
    rw [lintegral_congr_ae hF_lim]
    refine lintegral_liminf_le' fun k ↦ ?_
    exact ((hg k).mono_measure (Measure.restrict_mono domFinSet_subset le_rfl)).pow
      hpF.ennreal_toReal
  have hI_lim : g_lim =ᵐ[volume.restrict (domInfSet p E)]
      fun x ↦ atTop.liminf (fun k ↦ g k x) :=
    hI_ae.mono fun _ hx ↦ hx.liminf_eq.symm
  have hI_le : essSup g_lim (volume.restrict (domInfSet p E)) ≤
      atTop.liminf (fun k ↦ essSup (g k) (volume.restrict (domInfSet p E))) := by
    rw [essSup_congr_ae hI_lim]
    exact ENNReal.essSup_liminf_le _
  exact (add_le_add hF_le hI_le).trans (ennreal_liminf_add_le _ _)

/-- Fatou's lemma for the real domain modular `domModular`. -/
theorem domModular_liminf_le (hp : IsDomExponent E p)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ k, AEStronglyMeasurable (f k) (volume.restrict E))
    {f_lim : EuclideanSpace ℝ (Fin n) → ℝ}
    (h_ae : ∀ᵐ x ∂(volume.restrict E), Tendsto (fun k ↦ f k x) atTop (𝓝 (f_lim x))) :
    domModular p E f_lim ≤ atTop.liminf (fun k ↦ domModular p E (f k)) := by
  refine domModularENNReal_liminf_le hp (fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable (hf k).norm.aemeasurable) ?_
  filter_upwards [h_ae] with x hx
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (continuous_abs.continuousAt.tendsto.comp hx)

/-- Unit-ball modular bound for `domLpNormENNReal`: if $\|g\|_{L^{p(\cdot)}(E)} < \infty$,
then $\varrho_{p(\cdot), E}(g / \|g\|_{L^{p(\cdot)}(E)}) \le 1$. -/
theorem domModularENNReal_div_norm_le_one (hp : IsDomExponent E p)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict E))
    (htop : domLpNormENNReal p E g < ⊤) :
    domModularENNReal p E (fun x ↦ g x / domLpNormENNReal p E g) ≤ 1 := by
  set N := domLpNormENNReal p E g
  set S := {η : ℝ≥0∞ | 0 < η ∧ η < ⊤ ∧ domModularENNReal p E (fun x ↦ g x / η) ≤ 1}
  have hex : ∀ k : ℕ, ∃ η ∈ S, η < N + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦
    sInf_lt_iff.mp (ENNReal.lt_add_right htop.ne
      (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne')
  choose η hηS hηlt using hex
  have hη_ge : ∀ k, N ≤ η k := fun k ↦ sInf_le (hηS k)
  have hη_tendsto : Tendsto η atTop (𝓝 N) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hη_ge
      (fun k ↦ (hηlt k).le)
    simpa using tendsto_const_nhds.add
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  have h_ae : ∀ᵐ x ∂(volume.restrict E),
      Tendsto (fun k ↦ g x / η k) atTop (𝓝 (g x / N)) := by
    filter_upwards with x
    exact ENNReal.Tendsto.const_div hη_tendsto (Or.inl htop.ne)
  have hfatou := domModularENNReal_liminf_le hp (fun k ↦ hg.div_const (η k)) h_ae
  refine hfatou.trans (liminf_le_of_le (by isBoundedDefault) ?_)
  intro b hb
  obtain ⟨k, hk⟩ := hb.exists
  exact hk.trans (hηS k).2.2

/-- Unit-ball modular bound for `domLpNorm`: if $0 < \|f\|_{L^{p(\cdot)}(E)} < \infty$,
then $\varrho_{p(\cdot), E}(f / \|f\|_{L^{p(\cdot)}(E)}) \le 1$. -/
theorem domModular_div_norm_le_one (hp : IsDomExponent E p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E))
    (hpos : 0 < domLpNorm p E f) (htop : domLpNorm p E f < ⊤) :
    domModular p E (fun x ↦ f x / (domLpNorm p E f).toReal) ≤ 1 := by
  have hg : AEMeasurable (fun x ↦ ENNReal.ofReal |f x|) (volume.restrict E) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf.norm.aemeasurable
  have hrpos : 0 < (domLpNorm p E f).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
  refine (le_of_eq ?_).trans (domModularENNReal_div_norm_le_one hp hg htop)
  rw [domModular_def]
  congr 1; ext x
  rw [abs_div, abs_of_pos hrpos, ENNReal.ofReal_div_of_pos hrpos, ENNReal.ofReal_toReal htop.ne]
  rfl

/-- Unit-ball equivalence $\|f\|_{L^{p(\cdot)}(E)} \le 1 \iff \varrho_{p(\cdot), E}(f) \le 1$
for admissible exponents and a.e. measurable functions. -/
theorem domLpNorm_le_one_iff_domModular_le_one (hp : IsDomExponent E p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f (volume.restrict E)) :
    domLpNorm p E f ≤ 1 ↔ domModular p E f ≤ 1 := by
  constructor
  · intro hle
    rcases eq_or_lt_of_le (bot_le : 0 ≤ domLpNorm p E f) with h0 | hpos
    · have hae : f =ᵐ[volume.restrict E] 0 := (domLpNorm_eq_zero_iff hp hf).mp h0.symm
      rw [domModular_congr_ae hae, domModular_zero hp]
      exact zero_le_one
    · have htop : domLpNorm p E f < ⊤ := hle.trans_lt ENNReal.one_lt_top
      have hrle : (domLpNorm p E f).toReal ≤ 1 := by
        simpa using (ENNReal.toReal_le_toReal htop.ne ENNReal.one_ne_top).mpr hle
      have hrpos : 0 < (domLpNorm p E f).toReal := ENNReal.toReal_pos hpos.ne' htop.ne
      refine (domModular_mono fun x ↦ ?_).trans (domModular_div_norm_le_one hp hf hpos htop)
      rw [abs_div, abs_of_pos hrpos]
      exact le_div_self (abs_nonneg _) hrpos hrle
  · intro hmod
    simpa using domLpNorm_le_of_domModular_le_one one_pos (by simpa using hmod)

end DomainModularNorm

end MeasureTheory.VariableLebesgue
