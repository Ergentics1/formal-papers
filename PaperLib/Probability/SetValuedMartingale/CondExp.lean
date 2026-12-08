module

public import PaperLib.Probability.SetValuedMartingale.Basic
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Probability.Martingale.Basic

import PaperLib.Analysis.Noncompactness.Separability
import PaperLib.Probability.SetValuedMartingale.BochnerReflexive
import PaperLib.Probability.SetValuedMartingale.Decomposable

/-!
# Aumann Expectation, Set-Valued Conditional Expectation, and Set-Valued Martingales

This module develops Aumann's set-valued integral and expectation, Hiai and Umegaki's set-valued
conditional expectation $\mathbb{E}[F \mid \mathcal{A}]$ via decomposable closure in
$L^1(\Omega, P; E)$, closure-free $L^1$ and $L^p$ selection formulas in reflexive Banach spaces via
the Assani–Klei theorem, set-valued martingales, submartingales, and supermartingales, and
Molchanov's singleton degeneracy theorem for Aumann expectations and singleton-origin set-valued
martingales.

## Main declarations

- `MeasureTheory.lpAumannIntegral`, `MeasureTheory.setExpectation`: $L^1$-selection Aumann integral
  $\int_\Omega F\,dP = \{\int_\Omega f\,dP \mid f \in S_F^1(m_\Omega)\}$ and set-valued expectation
  $\mathbb{E}[F] = \overline{\int_\Omega F\,dP}$.
- `MeasureTheory.condExpSelectionImage`, `MeasureTheory.exists_setCondExp`,
  `MeasureTheory.setCondExp`, `MeasureTheory.isRandomSet_setCondExp`,
  `MeasureTheory.lpSelections_one_setCondExp`, `MeasureTheory.setCondExp_unique_ae`: set-valued
  conditional expectation $\mathbb{E}[F \mid \mathcal{A}]$ characterized uniquely up to $P$-null
  sets by $S_{\mathbb{E}[F \mid \mathcal{A}]}^1(\mathcal{A}) =
  \overline{\{\mathbb{E}[f \mid \mathcal{A}] \mid f \in S_F^1(m_\Omega)\}}$, together with
  `MeasureTheory.isClosedConvexNonempty_setCondExp` when $F$ has convex fibers.
- `MeasureTheory.lpSelections_one_setCondExp_eq_image`,
  `MeasureTheory.lpSelections_setCondExp_eq_condExp_image`: closure-free $L^1$ and $L^p$ selection
  characterizations of $\mathbb{E}[F \mid \mathcal{A}]$ in reflexive separable Banach spaces.
- `MeasureTheory.IsSetValuedMartingale`, `MeasureTheory.IsSetValuedSubmartingale`,
  `MeasureTheory.IsSetValuedSupermartingale`: adapted set-valued martingales, submartingales, and
  supermartingales with respect to a filtration $\mathcal{F}_\bullet$.
- `MeasureTheory.setExpectation_eq_singleton_iff`,
  `MeasureTheory.IsSetValuedMartingale.exists_martingale_eq_singleton_of_bot_eq_singleton`:
  Molchanov's singleton expectation criterion and collapse of singleton-origin set-valued
  martingales to single-valued martingales.
-/

@[expose] public section

open Filter Function Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Aumann Integral and Set-Valued Expectation -/

section AumannExpectation

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $L^1$-selection Aumann integral $\int_\Omega F\,dP = \{\int_\Omega f(\omega)\,dP(\omega)
\mid f \in S_F^1(m_\Omega)\}$ of a set-valued map $F : \Omega \to \mathcal{P}(E)$ with respect to a
measure $P$ on $(\Omega, m_\Omega)$. -/
noncomputable def lpAumannIntegral (P : Measure Ω) (F : Ω → Set E) : Set E :=
  (fun f : Lp E 1 P ↦ ∫ ω, f ω ∂P) '' lpSelections mΩ P 1 F

/-- Definitional unfolding of `MeasureTheory.lpAumannIntegral`. -/
lemma lpAumannIntegral_def (P : Measure Ω) (F : Ω → Set E) :
    lpAumannIntegral P F = (fun f : Lp E 1 P ↦ ∫ ω, f ω ∂P) '' lpSelections mΩ P 1 F :=
  rfl

/-- Membership characterization for `MeasureTheory.lpAumannIntegral`. -/
@[simp, grind =]
lemma mem_lpAumannIntegral_iff {P : Measure Ω} {F : Ω → Set E} {x : E} :
    x ∈ lpAumannIntegral P F ↔ ∃ f ∈ lpSelections mΩ P 1 F, ∫ ω, f ω ∂P = x :=
  Iff.rfl

/-- The set-valued expectation $\mathbb{E}_P[F] = \overline{\int_\Omega F\,dP}$ of a correspondence
$F : \Omega \to \mathcal{P}(E)$, defined as the norm closure of its $L^1$-selection Aumann
integral. -/
noncomputable def setExpectation (P : Measure Ω) (F : Ω → Set E) : Set E :=
  closure (lpAumannIntegral P F)

/-- Definitional unfolding of `MeasureTheory.setExpectation`. -/
lemma setExpectation_def (P : Measure Ω) (F : Ω → Set E) :
    setExpectation P F = closure (lpAumannIntegral P F) :=
  rfl

/-- Membership characterization for `MeasureTheory.setExpectation`. -/
@[simp, grind =]
lemma mem_setExpectation_iff {P : Measure Ω} {F : Ω → Set E} {x : E} :
    x ∈ setExpectation P F ↔ x ∈ closure (lpAumannIntegral P F) :=
  Iff.rfl

end AumannExpectation

/-! ### Hiai–Umegaki Set-Valued Conditional Expectation -/

section SetCondExp

variable {Ω E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The raw $L^1$ conditional-expectation image
$\{\mathbb{E}_P[f \mid \mathcal{A}] \mid f \in S_F^1(m_\Omega)\} \subseteq L^1(\Omega, P; E)$ for a
sub-$\sigma$-algebra $\mathcal{A} \le m_\Omega$; returns $\emptyset$ if
$\neg (\mathcal{A} \le m_\Omega)$. -/
noncomputable def condExpSelectionImage (𝒜 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] [CompleteSpace E] (F : Ω → Set E) : Set (Lp E 1 P) := by
  classical
  exact if h𝒜 : 𝒜 ≤ mΩ then
    condExpL1CLM E h𝒜 P '' lpSelections mΩ P 1 F
  else ∅

/-- Definitional unfolding of `MeasureTheory.condExpSelectionImage`. -/
lemma condExpSelectionImage_def {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] [CompleteSpace E] (F : Ω → Set E) :
    condExpSelectionImage 𝒜 P F = condExpL1CLM E h𝒜 P '' lpSelections mΩ P 1 F := by
  classical
  dsimp only [condExpSelectionImage]
  split_ifs
  rfl

/-- Membership characterization for `MeasureTheory.condExpSelectionImage` when
$\mathcal{A} \le m_\Omega$. -/
@[simp, grind =]
lemma mem_condExpSelectionImage_iff {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] [CompleteSpace E] {F : Ω → Set E} {g : Lp E 1 P} :
    g ∈ condExpSelectionImage 𝒜 P F ↔ ∃ f ∈ lpSelections mΩ P 1 F, condExpL1CLM E h𝒜 P f = g := by
  rw [condExpSelectionImage_def h𝒜]
  rfl

private lemma condExp_ae_eq_condExpL1CLM' [CompleteSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] (f : Lp E 1 P) :
    P[(f : Ω → E) | 𝒜] =ᵐ[P] (condExpL1CLM E h𝒜 P f : Ω → E) := by
  have hf_int : Integrable (f : Ω → E) P := L1.integrable_coeFn f
  have hto : hf_int.toL1 (f : Ω → E) = f := by
    ext1
    exact hf_int.coeFn_toL1
  simpa only [hto] using condExp_ae_eq_condExpL1CLM h𝒜 hf_int

private lemma condExpL1CLM_piecewiseLp [CompleteSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {A : Set Ω} (hA : MeasurableSet[𝒜] A)
    (f₁ f₂ : Lp E 1 P) :
    condExpL1CLM E h𝒜 P (piecewiseLp P 1 A f₁ f₂) =
      piecewiseLp P 1 A (condExpL1CLM E h𝒜 P f₁) (condExpL1CLM E h𝒜 P f₂) := by
  have hAm : MeasurableSet A := h𝒜 A hA
  have hAnull : NullMeasurableSet A P := hAm.nullMeasurableSet
  let pLp := piecewiseLp P 1 A f₁ f₂
  have hp_int : Integrable pLp P := L1.integrable_coeFn pLp
  have hf₁_int : Integrable f₁ P := L1.integrable_coeFn f₁
  have hf₂_int : Integrable f₂ P := L1.integrable_coeFn f₂
  have hce_p : P[pLp | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P pLp := condExp_ae_eq_condExpL1CLM' h𝒜 pLp
  have hce_1 : P[f₁ | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P f₁ := condExp_ae_eq_condExpL1CLM' h𝒜 f₁
  have hce_2 : P[f₂ | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P f₂ := condExp_ae_eq_condExpL1CLM' h𝒜 f₂
  have hp_decomp : (pLp : Ω → E) =ᵐ[P] A.indicator f₁ + Aᶜ.indicator f₂ :=
    piecewiseLp_coeFn_indicator hAnull f₁ f₂
  have hce_sum : P[pLp | 𝒜] =ᵐ[P] A.indicator (P[f₁ | 𝒜]) + Aᶜ.indicator (P[f₂ | 𝒜]) := by
    calc
      P[pLp | 𝒜] =ᵐ[P] P[A.indicator f₁ + Aᶜ.indicator f₂ | 𝒜] := condExp_congr_ae hp_decomp
      _ =ᵐ[P] P[A.indicator f₁ | 𝒜] + P[Aᶜ.indicator f₂ | 𝒜] :=
          condExp_add (hf₁_int.indicator hAm) (hf₂_int.indicator hAm.compl) 𝒜
      _ =ᵐ[P] A.indicator (P[f₁ | 𝒜]) + Aᶜ.indicator (P[f₂ | 𝒜]) :=
          (condExp_indicator hf₁_int hA).add (condExp_indicator hf₂_int hA.compl)
  ext1
  filter_upwards [hce_p.symm, hce_sum, hce_1, hce_2,
    piecewiseLp_coeFn_indicator hAnull (condExpL1CLM E h𝒜 P f₁) (condExpL1CLM E h𝒜 P f₂)] with
    ω hp hs h1 h2 hrhs
  rw [hp, hs, hrhs]
  by_cases hω : ω ∈ A <;> simp [hω, h1, h2]

private lemma condExpL1CLM_condExpL1CLM [CompleteSpace E] {𝒜 ℬ mΩ : MeasurableSpace Ω}
    (h𝒜ℬ : 𝒜 ≤ ℬ) (hℬ : ℬ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] (f : Lp E 1 P) :
    condExpL1CLM E (h𝒜ℬ.trans hℬ) P (condExpL1CLM E hℬ P f) =
      condExpL1CLM E (h𝒜ℬ.trans hℬ) P f := by
  have h𝒜 : 𝒜 ≤ mΩ := h𝒜ℬ.trans hℬ
  let g := condExpL1CLM E hℬ P f
  have hce_g : P[f | ℬ] =ᵐ[P] g := condExp_ae_eq_condExpL1CLM' hℬ f
  have hce_1 : P[g | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P g := condExp_ae_eq_condExpL1CLM' h𝒜 g
  have hce_2 : P[f | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P f := condExp_ae_eq_condExpL1CLM' h𝒜 f
  have htower : P[g | 𝒜] =ᵐ[P] P[f | 𝒜] :=
    (condExp_congr_ae hce_g.symm).trans (condExp_condExp_of_le h𝒜ℬ hℬ)
  ext1
  exact hce_1.symm.trans (htower.trans hce_2)

/-- For $\mathcal{A} \le m_\Omega$ on a finite measure space, the conditional-expectation image
`condExpSelectionImage 𝒜 P F` is $\mathcal{A}$-decomposable in $L^1(\Omega, P; E)$. -/
theorem isDecomposable_condExpSelectionImage [CompleteSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] (F : Ω → Set E) :
    IsDecomposable 𝒜 (condExpSelectionImage 𝒜 P F) := by
  rw [condExpSelectionImage_def h𝒜]
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩ A hA
  rw [← condExpL1CLM_piecewiseLp h𝒜 hA f₁ f₂]
  exact ⟨piecewiseLp P 1 A f₁ f₂, isDecomposable_lpSelections le_rfl F hf₁ hf₂ (h𝒜 A hA), rfl⟩

/-- **Existence of Hiai–Umegaki set-valued conditional expectation**: if $(\Omega, m_\Omega, P)$ is
a finite measure space, $\mathcal{A} \le m_\Omega$, $E$ is a separable real Banach space, and
$F : \Omega \to \mathcal{P}(E)$ satisfies $S_F^1(m_\Omega) \neq \emptyset$, then there exists an
$\mathcal{A}$-random closed set $G : \Omega \to \mathcal{K}(E)$ (with convex fibers whenever $F$
has $P$-a.e. convex fibers) such that
$S_G^1(\mathcal{A}) = \overline{\{\mathbb{E}_P[f \mid \mathcal{A}] \mid f \in S_F^1(m_\Omega)\}}$.
-/
theorem exists_setCondExp [CompleteSpace E] [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set E}
    (hne : (lpSelections mΩ P 1 F).Nonempty) :
    ∃ G : Ω → Set E, IsRandomSet 𝒜 G ∧
      ((∀ᵐ ω ∂P, Convex ℝ (F ω)) → ∀ ω, SetValuedMap.IsClosedConvexNonempty (G ω)) ∧
      lpSelections 𝒜 P 1 G = closure (condExpSelectionImage 𝒜 P F) := by
  let C := closure (condExpSelectionImage 𝒜 P F)
  obtain ⟨f₀, hf₀⟩ := hne
  have hC_ne : C.Nonempty := ⟨condExpL1CLM E h𝒜 P f₀, subset_closure
    ((mem_condExpSelectionImage_iff h𝒜).mpr ⟨f₀, hf₀, rfl⟩)⟩
  have hC_closed : IsClosed C := isClosed_closure
  have hC_dec : IsDecomposable 𝒜 C :=
    isDecomposable_closure h𝒜 (isDecomposable_condExpSelectionImage h𝒜 F)
  have hC_meas : C ⊆ (lpMeas E ℝ 𝒜 1 P : Set (Lp E 1 P)) := by
    refine (isClosed_aestronglyMeasurable h𝒜).closure_subset_iff.mpr ?_
    rw [condExpSelectionImage_def h𝒜]
    rintro _ ⟨f, _, rfl⟩
    exact aestronglyMeasurable_condExpL1CLM f
  by_cases hFconv : ∀ᵐ ω ∂P, Convex ℝ (F ω)
  · have hC_conv : Convex ℝ C := by
      dsimp only [C]
      rw [condExpSelectionImage_def h𝒜]
      exact ((convex_lpSelections hFconv).linear_image (condExpL1CLM E h𝒜 P).toLinearMap).closure
    obtain ⟨G, hG_rand, hG_cv, hG_eq⟩ :=
      exists_isRandomSet_convex_lpSelections_eq h𝒜 ENNReal.one_ne_top hC_ne hC_closed hC_conv
        hC_meas hC_dec
    exact ⟨G, hG_rand, fun _ ↦ hG_cv, hG_eq.symm⟩
  · obtain ⟨G, hG_rand, hG_eq⟩ :=
      (exists_isRandomSet_lpSelections_eq_iff h𝒜 ENNReal.one_ne_top hC_ne hC_closed hC_meas).mp
        hC_dec
    exact ⟨G, hG_rand, fun h ↦ absurd h hFconv, hG_eq.symm⟩

/-- **Set-valued conditional expectation** $\mathbb{E}_P[F \mid \mathcal{A}]$ of a correspondence
$F : \Omega \to \mathcal{P}(E)$: when $\mathcal{A} \le m_\Omega$ and
$S_F^1(m_\Omega) \neq \emptyset$, chooses the Hiai–Umegaki $\mathcal{A}$-random closed set whose
$L^1$-selections equal `closure (condExpSelectionImage 𝒜 P F)`; otherwise returns `Set.univ` at
each $\omega$. -/
noncomputable def setCondExp (𝒜 : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] [CompleteSpace E] [SeparableSpace E] (F : Ω → Set E) : Ω → Set E := by
  classical
  exact if h : 𝒜 ≤ mΩ ∧ (lpSelections mΩ P 1 F).Nonempty then
    Classical.choose (exists_setCondExp h.1 h.2)
  else fun _ ↦ Set.univ

/-- Definitional unfolding of `MeasureTheory.setCondExp` under $\mathcal{A} \le m_\Omega$ and
$S_F^1(m_\Omega) \neq \emptyset$. -/
lemma setCondExp_def [CompleteSpace E] [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set E}
    (hne : (lpSelections mΩ P 1 F).Nonempty) :
    setCondExp 𝒜 P F = Classical.choose (exists_setCondExp h𝒜 hne) := by
  classical
  dsimp only [setCondExp]
  split_ifs with h
  · rfl
  · exact absurd ⟨h𝒜, hne⟩ h

/-- Under $\mathcal{A} \le m_\Omega$ and $S_F^1(m_\Omega) \neq \emptyset$,
`setCondExp 𝒜 P F` is an $\mathcal{A}$-random closed set. -/
theorem isRandomSet_setCondExp [CompleteSpace E] [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set E}
    (hne : (lpSelections mΩ P 1 F).Nonempty) :
    IsRandomSet 𝒜 (setCondExp 𝒜 P F) := by
  rw [setCondExp_def h𝒜 hne]
  exact (Classical.choose_spec (exists_setCondExp h𝒜 hne)).1

/-- Fundamental $L^1$-selection identity for Hiai–Umegaki conditional expectation:
$S_{\mathbb{E}_P[F \mid \mathcal{A}]}^1(\mathcal{A}) =
\overline{\{\mathbb{E}_P[f \mid \mathcal{A}] \mid f \in S_F^1(m_\Omega)\}}$. -/
theorem lpSelections_one_setCondExp [CompleteSpace E] [SeparableSpace E]
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Set E} (hne : (lpSelections mΩ P 1 F).Nonempty) :
    lpSelections 𝒜 P 1 (setCondExp 𝒜 P F) = closure (condExpSelectionImage 𝒜 P F) := by
  rw [setCondExp_def h𝒜 hne]
  exact (Classical.choose_spec (exists_setCondExp h𝒜 hne)).2.2

/-- When $F(\omega)$ is convex for $P$-almost every $\omega$, every fiber of `setCondExp 𝒜 P F` is
nonempty, closed, and convex ($\mathbb{E}_P[F \mid \mathcal{A}](\omega) \in
\mathcal{K}_{\mathrm{c}}(E)$). -/
theorem isClosedConvexNonempty_setCondExp [CompleteSpace E] [SeparableSpace E]
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Set E} (hne : (lpSelections mΩ P 1 F).Nonempty)
    (hconv : ∀ᵐ ω ∂P, Convex ℝ (F ω)) (ω : Ω) :
    SetValuedMap.IsClosedConvexNonempty (setCondExp 𝒜 P F ω) := by
  rw [setCondExp_def h𝒜 hne]
  exact (Classical.choose_spec (exists_setCondExp h𝒜 hne)).2.1 hconv ω

/-- Almost-everywhere uniqueness of set-valued conditional expectation: any $\mathcal{A}$-random
closed set $G$ satisfying $S_G^1(\mathcal{A}) = \overline{\{\mathbb{E}_P[f \mid \mathcal{A}] \mid
f \in S_F^1(m_\Omega)\}}$ agrees $P$-almost everywhere with `setCondExp 𝒜 P F`. -/
theorem setCondExp_unique_ae [CompleteSpace E] [SeparableSpace E] {𝒜 mΩ : MeasurableSpace Ω}
    (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P] {F G : Ω → Set E}
    (hne : (lpSelections mΩ P 1 F).Nonempty) (hG : IsRandomSet 𝒜 G)
    (hG_sel : lpSelections 𝒜 P 1 G = closure (condExpSelectionImage 𝒜 P F)) :
    G =ᵐ[P] setCondExp 𝒜 P F := by
  obtain ⟨f₀, hf₀⟩ := hne
  have hne' : (lpSelections mΩ P 1 F).Nonempty := ⟨f₀, hf₀⟩
  have hcl_ne : (closure (condExpSelectionImage 𝒜 P F)).Nonempty :=
    ⟨condExpL1CLM E h𝒜 P f₀, subset_closure ((mem_condExpSelectionImage_iff h𝒜).mpr ⟨f₀, hf₀, rfl⟩)⟩
  have hne_G : (lpSelections 𝒜 P 1 G).Nonempty := hG_sel.symm ▸ hcl_ne
  have hne_CE : (lpSelections 𝒜 P 1 (setCondExp 𝒜 P F)).Nonempty :=
    (lpSelections_one_setCondExp h𝒜 hne').symm ▸ hcl_ne
  exact (lpSelections_eq_iff_ae_eq h𝒜 ENNReal.one_ne_top hG (isRandomSet_setCondExp h𝒜 hne')
    hne_G hne_CE).mp (hG_sel.trans (lpSelections_one_setCondExp h𝒜 hne').symm)

/-- **Closure-free $L^1$ conditional expectation in reflexive Banach spaces**: when $E$ is a
separable reflexive real Banach space and $F$ is an $L^1$-integrably bounded $m_\Omega$-random
closed convex set on a finite measure space, `condExpSelectionImage 𝒜 P F` is already norm-closed
in $L^1(\Omega, P; E)$, so $S_{\mathbb{E}_P[F \mid \mathcal{A}]}^1(\mathcal{A}) =
\{\mathbb{E}_P[f \mid \mathcal{A}] \mid f \in S_F^1(m_\Omega)\}$ without taking a closure. -/
theorem lpSelections_one_setCondExp_eq_image [CompleteSpace E] [SeparableSpace E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {𝒜 mΩ : MeasurableSpace Ω} (h𝒜 : 𝒜 ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Set E} (hF_ib : IsIntegrablyBounded mΩ P 1 F)
    (hF_conv : ∀ᵐ ω ∂P, Convex ℝ (F ω)) :
    lpSelections 𝒜 P 1 (setCondExp 𝒜 P F) = condExpSelectionImage 𝒜 P F := by
  have hne : (lpSelections mΩ P 1 F).Nonempty := hF_ib.lpSelections_nonempty le_rfl
  rw [lpSelections_one_setCondExp h𝒜 hne, condExpSelectionImage_def h𝒜]
  obtain ⟨hF_rand, ρ, _, hρ_lp, hρ_bd⟩ := hF_ib
  have hρ_int : Integrable ρ P := memLp_one_iff_integrable.mp hρ_lp
  have hF_ae : ∀ᵐ ω ∂P, IsClosed (F ω) ∧ Convex ℝ (F ω) ∧ ∀ x ∈ F ω, ‖x‖ ≤ ρ ω := by
    filter_upwards [hF_conv] with ω hcv
    exact ⟨(hF_rand.1 ω).2, hcv, hρ_bd ω⟩
  exact (Lp.isClosed_condExpL1CLM_image hE (le_rfl : mΩ ≤ mΩ) h𝒜 hρ_int hF_ae).closure_eq

/-- Conditional Jensen preservation of $\mathcal{B}$-random closed convex sets: if $F$ is a
$\mathcal{B}$-random closed set ($\mathcal{B} \le m_\Omega$) with $P$-a.e. convex fibers,
$f_0 \in S_F^1(m_\Omega)$, and every $x \in F(\omega)$ has $\|x\| \le \rho(\omega)$ for a
$\mathcal{B}$-measurable integrable bound $\rho$, then
`condExpL1CLM E hℬ P f₀ ∈ lpSelections ℬ P 1 F`. -/
private lemma condExpL1CLM_mem_lpSelections_of_isIntegrablyBounded [CompleteSpace E]
    [SeparableSpace E] (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {ℬ mΩ : MeasurableSpace Ω} (hℬ : ℬ ≤ mΩ) {P : Measure Ω} [IsFiniteMeasure P]
    {F : Ω → Set E} (hF_ib : IsIntegrablyBounded ℬ P 1 F)
    (hF_conv : ∀ᵐ ω ∂P, Convex ℝ (F ω)) {f₀ : Lp E 1 P} (hf₀ : f₀ ∈ lpSelections mΩ P 1 F) :
    condExpL1CLM E hℬ P f₀ ∈ lpSelections ℬ P 1 F := by
  obtain ⟨hF_rand, ρ, _, _, hρ_bd⟩ := hF_ib
  let f₁ : Lp E 1 P := condExpL1CLM E hℬ P f₀
  have hf₁_aem : AEStronglyMeasurable[ℬ] f₁ P := aestronglyMeasurable_condExpL1CLM f₀
  refine ⟨hf₁_aem, ?_⟩
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact Eventually.of_forall fun ω ↦ isEmptyElim ω
  · have : Nonempty E := ⟨(hF_rand.1 ω₀).1.some⟩
    let J : E ≃ₗᵢ[ℝ] StrongDual ℝ (StrongDual ℝ E) :=
      LinearIsometryEquiv.ofSurjective (NormedSpace.inclusionInDoubleDualLi ℝ) hE
    have hsep_dd : SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) := by
      refine TopologicalSpace.isSeparable_univ_iff.mp ?_
      rw [← J.surjective.range_eq, ← Set.image_univ]
      exact (TopologicalSpace.IsSeparable.of_separableSpace Set.univ).image J.continuous
    have : SeparableSpace (StrongDual ℝ (StrongDual ℝ E)) := hsep_dd
    have : SeparableSpace (StrongDual ℝ E) :=
      NormedSpace.separableSpace_of_separableSpace_strongDual hsep_dd
    obtain ⟨ℓ_seq, hℓ_dense⟩ := exists_dense_seq (StrongDual ℝ E)
    obtain ⟨mk₁, hmk₁_sm, hmk₁_ae⟩ := hf₁_aem
    let mE : MeasurableSpace E := borel E
    have hBE : @BorelSpace E _ mE := ⟨rfl⟩
    let σ : ℕ → Ω → E :=
      @castaingSeq Ω E ℬ _ _ mE hBE F (fun ω ↦ (hF_rand.1 ω).1) (fun ω ↦ (hF_rand.1 ω).2) hF_rand.2
    have hσ_sm : ∀ k, StronglyMeasurable[ℬ] (σ k) := fun k ↦ by
      let _ : MeasurableSpace Ω := ℬ; let _ : MeasurableSpace E := mE
      exact (@measurable_castaingSeq Ω E ℬ _ _ mE hBE F
        (fun ω ↦ (hF_rand.1 ω).1) (fun ω ↦ (hF_rand.1 ω).2) hF_rand.2 k).stronglyMeasurable
    have hσ_mem : ∀ k ω, σ k ω ∈ F ω :=
      @castaingSeq_mem Ω E ℬ _ _ mE hBE F
        (fun ω ↦ (hF_rand.1 ω).1) (fun ω ↦ (hF_rand.1 ω).2) hF_rand.2
    have hσ_dense : ∀ ω, closure (Set.range fun k ↦ σ k ω) = F ω :=
      @closure_range_castaingSeq_eq Ω E ℬ _ _ mE hBE F
        (fun ω ↦ (hF_rand.1 ω).1) (fun ω ↦ (hF_rand.1 ω).2) hF_rand.2
    have hgood : ∀ᵐ ω ∂P, Convex ℝ (F ω) ∧ f₀ ω ∈ F ω ∧ f₁ ω = mk₁ ω := by
      filter_upwards [hF_conv, hf₀.2, hmk₁_ae] with ω h1 h2 h3
      exact ⟨h1, h2, h3⟩
    suffices h_mk_mem : ∀ᵐ ω ∂P, Convex ℝ (F ω) → mk₁ ω ∈ F ω by
      filter_upwards [hgood, h_mk_mem] with ω ⟨hcv, _, heq⟩ hmem
      rw [heq]; exact hmem hcv
    rw [eventually_iff_exists_mem]
    refine ⟨{ω : Ω | Convex ℝ (F ω) → mk₁ ω ∈ F ω}, ?_, fun _ h ↦ h⟩
    rw [mem_ae_iff]
    by_contra hP_pos
    let sepSet : ℕ × ℚ → Set Ω := fun ⟨n, q⟩ ↦
      {ω : Ω | (q : ℝ) < ℓ_seq n (mk₁ ω)} ∩
        ⋂ k : ℕ, {ω : Ω | ℓ_seq n (σ k ω) ≤ (q : ℝ)}
    have hsub : {ω : Ω | Convex ℝ (F ω) → mk₁ ω ∈ F ω}ᶜ ⊆ ⋃ idx : ℕ × ℚ, sepSet idx := by
      intro ω hω
      simp only [mem_compl_iff, mem_ofPred_eq, not_imp] at hω
      obtain ⟨hcv_ω, hnot_ω⟩ := hω
      obtain ⟨ℓ, u, hu_F, hu_mk⟩ :=
        geometric_hahn_banach_closed_point hcv_ω (hF_rand.1 ω).2 hnot_ω
      let R : ℝ := max (‖mk₁ ω‖) (max (ρ ω) 0) + 1
      have hR_pos : 0 < R := by positivity
      let δ : ℝ := (ℓ (mk₁ ω) - u) / 3
      have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
      obtain ⟨n, hn_dist⟩ :=
        Metric.mem_closure_range_iff.mp (hℓ_dense ℓ) (δ / R) (div_pos hδ_pos hR_pos)
      have hn_op : ‖ℓ - ℓ_seq n‖ < δ / R := by simpa [dist_comm, dist_eq_norm] using hn_dist
      have h_err : ∀ x : E, ‖x‖ ≤ R → |ℓ x - ℓ_seq n x| < δ := fun x hxR ↦ by
        have h1 : ‖(ℓ - ℓ_seq n) x‖ ≤ ‖ℓ - ℓ_seq n‖ * ‖x‖ := (ℓ - ℓ_seq n).le_opNorm x
        have h2 : ‖ℓ - ℓ_seq n‖ * ‖x‖ ≤ ‖ℓ - ℓ_seq n‖ * R :=
          mul_le_mul_of_nonneg_left hxR (norm_nonneg _)
        have h3 : ‖ℓ - ℓ_seq n‖ * R < (δ / R) * R := mul_lt_mul_of_pos_right hn_op hR_pos
        rw [div_mul_cancel₀ _ hR_pos.ne'] at h3
        rw [← Real.norm_eq_abs]
        exact lt_of_le_of_lt (h1.trans h2) h3
      have h_err_mk := h_err (mk₁ ω)
        (by dsimp only [R]; linarith [le_max_left (‖mk₁ ω‖) (max (ρ ω) 0)])
      have h_err_F : ∀ x ∈ F ω, |ℓ x - ℓ_seq n x| < δ := fun x hx ↦
        h_err x (by
          have h1 : ‖x‖ ≤ ρ ω := hρ_bd ω x hx
          have h2 : ρ ω ≤ max (ρ ω) 0 := le_max_left _ _
          have h3 : max (ρ ω) 0 ≤ max (‖mk₁ ω‖) (max (ρ ω) 0) := le_max_right _ _
          dsimp only [R]; linarith)
      obtain ⟨q, hq_low, hq_high⟩ :=
        exists_rat_btwn (show u + δ < ℓ (mk₁ ω) - δ by dsimp only [δ]; linarith)
      refine mem_iUnion.mpr ⟨(n, q), mem_inter ?_ (mem_iInter.mpr fun k ↦ ?_)⟩
      · have := (abs_lt.mp h_err_mk).2
        change (q : ℝ) < ℓ_seq n (mk₁ ω)
        linarith
      · have h1 := hu_F (σ k ω) (hσ_mem k ω)
        have h2 := (abs_lt.mp (h_err_F (σ k ω) (hσ_mem k ω))).1
        change ℓ_seq n (σ k ω) ≤ (q : ℝ)
        linarith
    have h_union_pos : P (⋃ idx : ℕ × ℚ, sepSet idx) ≠ 0 := fun h0 ↦
      hP_pos (measure_mono_null hsub h0)
    obtain ⟨⟨n, q⟩, hnq_pos⟩ : ∃ idx : ℕ × ℚ, P (sepSet idx) ≠ 0 := by
      by_contra hall; push Not at hall; exact h_union_pos (measure_iUnion_null hall)
    let A : Set Ω := sepSet (n, q)
    have hA_meas : MeasurableSet[ℬ] A := by
      refine (measurableSet_lt measurable_const
        ((ℓ_seq n).continuous.comp_stronglyMeasurable hmk₁_sm).measurable).inter ?_
      exact MeasurableSet.iInter fun k ↦ measurableSet_le
        ((ℓ_seq n).continuous.comp_stronglyMeasurable (hσ_sm k)).measurable measurable_const
    have hA_mΩ : MeasurableSet A := hℬ A hA_meas
    have hce_f₀ : P[f₀ | ℬ] =ᵐ[P] f₁ := condExp_ae_eq_condExpL1CLM' hℬ f₀
    have hf₀_int : Integrable (f₀ : Ω → E) P := L1.integrable_coeFn f₀
    have hf₁_int : Integrable (f₁ : Ω → E) P := L1.integrable_coeFn f₁
    have hint_eq : ∫ ω in A, f₁ ω ∂P = ∫ ω in A, f₀ ω ∂P := by
      calc
        ∫ ω in A, f₁ ω ∂P = ∫ ω in A, P[f₀ | ℬ] ω ∂P :=
            setIntegral_congr_ae hA_mΩ (hce_f₀.mono fun ω hω _ ↦ hω.symm)
        _ = ∫ ω in A, f₀ ω ∂P := setIntegral_condExp hℬ hf₀_int hA_meas
    have h_ℓ_eq : ∫ ω in A, ℓ_seq n (f₁ ω) ∂P = ∫ ω in A, ℓ_seq n (f₀ ω) ∂P := by
      have hcomm₁ : ∫ ω in A, ℓ_seq n (f₁ ω) ∂P = ℓ_seq n (∫ ω in A, f₁ ω ∂P) :=
        (ℓ_seq n).integral_comp_comm (μ := P.restrict A) hf₁_int.integrableOn
      have hcomm₀ : ∫ ω in A, ℓ_seq n (f₀ ω) ∂P = ℓ_seq n (∫ ω in A, f₀ ω ∂P) :=
        (ℓ_seq n).integral_comp_comm (μ := P.restrict A) hf₀_int.integrableOn
      rw [hcomm₁, hcomm₀, hint_eq]
    have h_int_ℓ₁ : IntegrableOn (fun ω ↦ ℓ_seq n (f₁ ω)) A P :=
      ((ℓ_seq n).integrable_comp hf₁_int).integrableOn
    have h_int_ℓ₀ : IntegrableOn (fun ω ↦ ℓ_seq n (f₀ ω)) A P :=
      ((ℓ_seq n).integrable_comp hf₀_int).integrableOn
    have h_int_q : IntegrableOn (fun _ : Ω ↦ (q : ℝ)) A P := integrableOn_const
    have h_pos_diff : 0 < ∫ ω in A, (ℓ_seq n (f₁ ω) - (q : ℝ)) ∂P := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae]
      · have hsub_supp : A \ {ω : Ω | f₁ ω ≠ mk₁ ω} ⊆
            Function.support (fun ω ↦ ℓ_seq n (f₁ ω) - (q : ℝ)) ∩ A := by
          intro ω ⟨hωA, hωeq⟩
          have hfeq : f₁ ω = mk₁ ω := by by_contra hne'; exact hωeq hne'
          refine ⟨?_, hωA⟩
          simp only [Function.mem_support, ne_eq, sub_eq_zero]
          rw [hfeq]; exact ne_of_gt hωA.1
        have hnull_diff : P {ω : Ω | f₁ ω ≠ mk₁ ω} = 0 := by rw [← ae_iff]; exact hmk₁_ae
        have hpos_A : 0 < P A := pos_iff_ne_zero.mpr hnq_pos
        have h_ae_diff : P (A \ {ω : Ω | f₁ ω ≠ mk₁ ω}) = P A := by
          refine le_antisymm (measure_mono Set.sdiff_subset) ?_
          calc
            P A ≤ P ((A \ {ω : Ω | f₁ ω ≠ mk₁ ω}) ∪ {ω : Ω | f₁ ω ≠ mk₁ ω}) :=
                measure_mono fun ω hω ↦ by
                  by_cases h' : f₁ ω ≠ mk₁ ω
                  · exact Or.inr h'
                  · exact Or.inl ⟨hω, h'⟩
            _ ≤ P (A \ {ω : Ω | f₁ ω ≠ mk₁ ω}) + P {ω : Ω | f₁ ω ≠ mk₁ ω} := measure_union_le _ _
            _ = P (A \ {ω : Ω | f₁ ω ≠ mk₁ ω}) := by rw [hnull_diff, add_zero]
        exact hpos_A.trans_le (h_ae_diff ▸ measure_mono hsub_supp)
      · rw [Pi.zero_def, EventuallyLE, ae_restrict_iff' hA_mΩ]
        filter_upwards [hmk₁_ae] with ω hmk hωA
        rw [hmk]; exact sub_nonneg.mpr hωA.1.le
      · exact h_int_ℓ₁.sub h_int_q
    have h_gt : (q : ℝ) * P.real A < ∫ ω in A, ℓ_seq n (f₁ ω) ∂P := by
      rw [integral_sub h_int_ℓ₁ h_int_q, setIntegral_const, smul_eq_mul, mul_comm (P.real A)]
        at h_pos_diff
      linarith
    have h_le : ∫ ω in A, ℓ_seq n (f₀ ω) ∂P ≤ (q : ℝ) * P.real A := by
      have h_ae_le : ∀ᵐ ω ∂(P.restrict A), ℓ_seq n (f₀ ω) ≤ (q : ℝ) := by
        rw [ae_restrict_iff' hA_mΩ]
        filter_upwards [hf₀.2] with ω hf₀_mem hωA
        have h_cl : f₀ ω ∈ closure (Set.range fun k ↦ σ k ω) := by
          rw [hσ_dense ω]; exact hf₀_mem
        have h_closed_half : IsClosed {x : E | ℓ_seq n x ≤ (q : ℝ)} :=
          isClosed_le (ℓ_seq n).continuous continuous_const
        refine h_closed_half.closure_subset_iff.mpr ?_ h_cl
        rintro _ ⟨k, rfl⟩
        exact mem_iInter.mp hωA.2 k
      calc
        ∫ ω in A, ℓ_seq n (f₀ ω) ∂P ≤ ∫ _ in A, (q : ℝ) ∂P :=
            setIntegral_mono_ae_restrict h_int_ℓ₀ h_int_q h_ae_le
        _ = (q : ℝ) * P.real A := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    linarith

/-- **Closure-free $L^p$ conditional expectation in reflexive Banach spaces**: for any
$1 \le p < \infty$, if $E$ is a separable reflexive real Banach space and $F$ is an
$L^p$-integrably bounded $\mathcal{B}$-random closed convex set ($\mathcal{A} \le \mathcal{B} \le
m_\Omega$), then $g \in S_{\mathbb{E}_P[F \mid \mathcal{A}]}^p(\mathcal{A})$ if and only if there
exists $f \in S_F^p(\mathcal{B})$ such that $P[f \mid \mathcal{A}] =ᵐ[P] g$. -/
theorem lpSelections_setCondExp_eq_condExp_image [CompleteSpace E] [SeparableSpace E]
    (hE : Surjective (NormedSpace.inclusionInDoubleDual ℝ E))
    {𝒜 ℬ mΩ : MeasurableSpace Ω} (h𝒜ℬ : 𝒜 ≤ ℬ) (hℬ : ℬ ≤ mΩ)
    {P : Measure Ω} [IsFiniteMeasure P] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {F : Ω → Set E} (hF_ib : IsIntegrablyBounded ℬ P p F)
    (hF_conv : ∀ᵐ ω ∂P, Convex ℝ (F ω)) (g : Lp E p P) :
    g ∈ lpSelections 𝒜 P p (setCondExp 𝒜 P F) ↔
      ∃ f ∈ lpSelections ℬ P p F, P[f | 𝒜] =ᵐ[P] g := by
  have h𝒜 : 𝒜 ≤ mΩ := h𝒜ℬ.trans hℬ
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  obtain ⟨hF_rand_ℬ, ρ, hρ_aem, hρ_lp, hρ_bd⟩ := hF_ib
  have hF_rand_mΩ : IsRandomSet mΩ F :=
    ⟨hF_rand_ℬ.1, fun U hU ↦ hℬ _ (hF_rand_ℬ.2 U hU)⟩
  have hρ_lp1 : MemLp ρ 1 P := hρ_lp.mono_exponent hp1
  have hF_ib1_ℬ : IsIntegrablyBounded ℬ P 1 F :=
    ⟨hF_rand_ℬ, ρ, hρ_aem, hρ_lp1, hρ_bd⟩
  have hF_ib1_mΩ : IsIntegrablyBounded mΩ P 1 F :=
    ⟨hF_rand_mΩ, ρ, hρ_aem.mono hℬ, hρ_lp1, hρ_bd⟩
  constructor
  · intro ⟨hg_aem, hg_mem⟩
    have hg_lp1 : MemLp g 1 P := (Lp.memLp g).mono_exponent hp1
    let g₁ : Lp E 1 P := hg_lp1.toLp g
    have hg₁_in_CE : g₁ ∈ lpSelections 𝒜 P 1 (setCondExp 𝒜 P F) := by
      refine ⟨hg_aem.congr hg_lp1.coeFn_toLp.symm, ?_⟩
      filter_upwards [hg_lp1.coeFn_toLp, hg_mem] with ω h1 h2
      rwa [h1]
    rw [lpSelections_one_setCondExp_eq_image hE h𝒜 hF_ib1_mΩ hF_conv,
      mem_condExpSelectionImage_iff h𝒜] at hg₁_in_CE
    obtain ⟨f₀, hf₀_mΩ, hf₀_ce⟩ := hg₁_in_CE
    let f₁ : Lp E 1 P := condExpL1CLM E hℬ P f₀
    have hf₁_in_ℬ1 : f₁ ∈ lpSelections ℬ P 1 F :=
      condExpL1CLM_mem_lpSelections_of_isIntegrablyBounded hE hℬ hF_ib1_ℬ hF_conv hf₀_mΩ
    have hf₁_lp : MemLp (f₁ : Ω → E) p P :=
      hρ_lp.of_le_mul (c := 1) (Lp.aestronglyMeasurable f₁)
        (by
          filter_upwards [hf₁_in_ℬ1.2] with ω hω
          rw [one_mul, Real.norm_eq_abs]
          exact (hρ_bd ω (f₁ ω) hω).trans (le_abs_self (ρ ω)))
    let f : Lp E p P := hf₁_lp.toLp f₁
    have hf_ae : (f : Ω → E) =ᵐ[P] (f₁ : Ω → E) := hf₁_lp.coeFn_toLp
    refine ⟨f, ⟨hf₁_in_ℬ1.1.congr hf_ae.symm, ?_⟩, ?_⟩
    · filter_upwards [hf_ae, hf₁_in_ℬ1.2] with ω h1 h2; rwa [h1]
    · have hce_f : P[f | 𝒜] =ᵐ[P] P[f₁ | 𝒜] := condExp_congr_ae hf_ae
      have hce_f₁ : P[f₁ | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P f₁ := condExp_ae_eq_condExpL1CLM' h𝒜 f₁
      have htower : condExpL1CLM E h𝒜 P f₁ = condExpL1CLM E h𝒜 P f₀ :=
        condExpL1CLM_condExpL1CLM h𝒜ℬ hℬ f₀
      exact hce_f.trans (hce_f₁.trans (by
        filter_upwards [Lp.ext_iff.mp (htower.trans hf₀_ce), hg_lp1.coeFn_toLp] with ω h1 h2
        exact h1.trans h2))
  · rintro ⟨f, hf_ℬ, hf_ce⟩
    have hf_lp1 : MemLp (f : Ω → E) 1 P := (Lp.memLp f).mono_exponent hp1
    let f₁ : Lp E 1 P := hf_lp1.toLp f
    have hf₁_mΩ : f₁ ∈ lpSelections mΩ P 1 F := by
      refine ⟨(hf_ℬ.1.mono hℬ).congr hf_lp1.coeFn_toLp.symm, ?_⟩
      filter_upwards [hf_lp1.coeFn_toLp, hf_ℬ.2] with ω h1 h2; rwa [h1]
    have hce_g_in_CE1 : condExpL1CLM E h𝒜 P f₁ ∈ lpSelections 𝒜 P 1 (setCondExp 𝒜 P F) := by
      rw [lpSelections_one_setCondExp_eq_image hE h𝒜 hF_ib1_mΩ hF_conv,
        mem_condExpSelectionImage_iff h𝒜]
      exact ⟨f₁, hf₁_mΩ, rfl⟩
    have hg_eq_ce : (g : Ω → E) =ᵐ[P] condExpL1CLM E h𝒜 P f₁ := by
      have hce_f : P[f | 𝒜] =ᵐ[P] P[f₁ | 𝒜] := condExp_congr_ae hf_lp1.coeFn_toLp.symm
      have hce_f₁ : P[f₁ | 𝒜] =ᵐ[P] condExpL1CLM E h𝒜 P f₁ := condExp_ae_eq_condExpL1CLM' h𝒜 f₁
      exact hf_ce.symm.trans (hce_f.trans hce_f₁)
    refine ⟨hce_g_in_CE1.1.congr hg_eq_ce.symm, ?_⟩
    filter_upwards [hg_eq_ce, hce_g_in_CE1.2] with ω h1 h2; rwa [h1]

end SetCondExp

/-! ### Set-Valued Martingales, Submartingales, and Supermartingales -/

section SetValuedMartingaleDefs

variable {Ω E ι : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]

/-- A filtration-adapted correspondence $F : \iota \to \Omega \to \mathcal{P}(E)$ with
$\mathcal{F}_t$-random closed convex values and nonempty $L^1$-selections is a **set-valued
$\mathcal{F}_\bullet$-martingale** if $\mathbb{E}_P[F_t \mid \mathcal{F}_s](\omega) =
F_s(\omega)$ for $P$-almost every $\omega$ whenever $s \le t$. -/
def IsSetValuedMartingale (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  (∀ t, IsRandomSet (ℱ t) (F t)) ∧
    (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
    (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
    ∀ s t, s ≤ t → setCondExp (ℱ s) P (F t) =ᵐ[P] F s

/-- Definitional unfolding of `MeasureTheory.IsSetValuedMartingale`. -/
lemma isSetValuedMartingale_def (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsSetValuedMartingale F ℱ P =
      ((∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → setCondExp (ℱ s) P (F t) =ᵐ[P] F s) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsSetValuedMartingale`. -/
@[simp, grind =]
lemma isSetValuedMartingale_iff {F : ι → Ω → Set E} {ℱ : Filtration ι mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] :
    IsSetValuedMartingale F ℱ P ↔
      (∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → setCondExp (ℱ s) P (F t) =ᵐ[P] F s :=
  Iff.rfl

/-- A filtration-adapted correspondence $F : \iota \to \Omega \to \mathcal{P}(E)$ with
$\mathcal{F}_t$-random closed convex values and nonempty $L^1$-selections is a **set-valued
$\mathcal{F}_\bullet$-submartingale** if $F_s(\omega) \subseteq
\mathbb{E}_P[F_t \mid \mathcal{F}_s](\omega)$ for $P$-almost every $\omega$ whenever $s \le t$. -/
def IsSetValuedSubmartingale (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  (∀ t, IsRandomSet (ℱ t) (F t)) ∧
    (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
    (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
    ∀ s t, s ≤ t → ∀ᵐ ω ∂P, F s ω ⊆ setCondExp (ℱ s) P (F t) ω

/-- Definitional unfolding of `MeasureTheory.IsSetValuedSubmartingale`. -/
lemma isSetValuedSubmartingale_def (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsSetValuedSubmartingale F ℱ P =
      ((∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → ∀ᵐ ω ∂P, F s ω ⊆ setCondExp (ℱ s) P (F t) ω) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsSetValuedSubmartingale`. -/
@[simp, grind =]
lemma isSetValuedSubmartingale_iff {F : ι → Ω → Set E} {ℱ : Filtration ι mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] :
    IsSetValuedSubmartingale F ℱ P ↔
      (∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → ∀ᵐ ω ∂P, F s ω ⊆ setCondExp (ℱ s) P (F t) ω :=
  Iff.rfl

/-- A filtration-adapted correspondence $F : \iota \to \Omega \to \mathcal{P}(E)$ with
$\mathcal{F}_t$-random closed convex values and nonempty $L^1$-selections is a **set-valued
$\mathcal{F}_\bullet$-supermartingale** if $\mathbb{E}_P[F_t \mid \mathcal{F}_s](\omega)
\subseteq F_s(\omega)$ for $P$-almost every $\omega$ whenever $s \le t$. -/
def IsSetValuedSupermartingale (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] : Prop :=
  (∀ t, IsRandomSet (ℱ t) (F t)) ∧
    (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
    (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
    ∀ s t, s ≤ t → ∀ᵐ ω ∂P, setCondExp (ℱ s) P (F t) ω ⊆ F s ω

/-- Definitional unfolding of `MeasureTheory.IsSetValuedSupermartingale`. -/
lemma isSetValuedSupermartingale_def (F : ι → Ω → Set E) (ℱ : Filtration ι mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] :
    IsSetValuedSupermartingale F ℱ P =
      ((∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → ∀ᵐ ω ∂P, setCondExp (ℱ s) P (F t) ω ⊆ F s ω) :=
  rfl

/-- Equivalence characterization of `MeasureTheory.IsSetValuedSupermartingale`. -/
@[simp, grind =]
lemma isSetValuedSupermartingale_iff {F : ι → Ω → Set E} {ℱ : Filtration ι mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] :
    IsSetValuedSupermartingale F ℱ P ↔
      (∀ t, IsRandomSet (ℱ t) (F t)) ∧
        (∀ t ω, SetValuedMap.IsClosedConvexNonempty (F t ω)) ∧
        (∀ t, (lpSelections (ℱ t) P 1 (F t)).Nonempty) ∧
        ∀ s t, s ≤ t → ∀ᵐ ω ∂P, setCondExp (ℱ s) P (F t) ω ⊆ F s ω :=
  Iff.rfl

/-- Every set-valued martingale is a set-valued submartingale. -/
lemma IsSetValuedMartingale.isSetValuedSubmartingale {F : ι → Ω → Set E} {ℱ : Filtration ι mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hF : IsSetValuedMartingale F ℱ P) :
    IsSetValuedSubmartingale F ℱ P :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun s t hst ↦ (hF.2.2.2 s t hst).mono fun _ h ↦ h.symm.subset⟩

/-- Every set-valued martingale is a set-valued supermartingale. -/
lemma IsSetValuedMartingale.isSetValuedSupermartingale {F : ι → Ω → Set E} {ℱ : Filtration ι mΩ}
    {P : Measure Ω} [IsFiniteMeasure P] (hF : IsSetValuedMartingale F ℱ P) :
    IsSetValuedSupermartingale F ℱ P :=
  ⟨hF.1, hF.2.1, hF.2.2.1, fun s t hst ↦ (hF.2.2.2 s t hst).mono fun _ h ↦ h.subset⟩

end SetValuedMartingaleDefs

/-! ### Molchanov's Singleton Degeneracy Theorem -/

section MolchanovSingleton

variable {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E]

/-- **Molchanov's singleton expectation criterion**: on a finite measure space $(\Omega, m_\Omega,
P)$ with values in a separable real Banach space $E$, for an $m_\Omega$-random closed set
$F : \Omega \to \mathcal{K}(E)$ with $S_F^1(m_\Omega) \neq \emptyset$ and vector $x_0 \in E$,
$\mathbb{E}_P[F] = \{x_0\}$ if and only if there exists $f \in L^1(\Omega, P; E)$ with
$\int_\Omega f\,dP = x_0$ such that $F(\omega) = \{f(\omega)\}$ for $P$-almost every $\omega$. -/
theorem setExpectation_eq_singleton_iff {P : Measure Ω} [IsFiniteMeasure P] {F : Ω → Set E}
    (hF : IsRandomSet mΩ F) (hne : (lpSelections mΩ P 1 F).Nonempty) (x₀ : E) :
    setExpectation P F = {x₀} ↔
      ∃ f : Lp E 1 P, (∫ ω, f ω ∂P = x₀) ∧ ∀ᵐ ω ∂P, F ω = {f ω} := by
  constructor
  · intro hexp
    obtain ⟨f, hf_sel⟩ := hne
    have hf_int_eq : ∫ ω, f ω ∂P = x₀ := by
      have hmem : ∫ ω, f ω ∂P ∈ setExpectation P F :=
        subset_closure ((mem_lpAumannIntegral_iff).mpr ⟨f, hf_sel, rfl⟩)
      rw [hexp] at hmem
      exact mem_singleton_iff.mp hmem
    -- Every g ∈ lpSelections mΩ P 1 F agrees a.e. with f
    have huniq_sel : ∀ g ∈ lpSelections mΩ P 1 F, g = f := by
      intro g hg_sel
      by_contra hne_fg
      have hdiff_ne : P {ω : Ω | g ω ≠ f ω} ≠ 0 := fun h0 ↦
        hne_fg (Lp.ext (ae_iff.mpr h0))
      have hne_pt : ∃ ω, g ω ≠ f ω := by
        by_contra hall
        push Not at hall
        exact hdiff_ne (by simp [hall])
      -- Separable Banach space: pick countable dense sequence in E
      obtain ⟨ω_ex, _⟩ := hne_pt
      have : Nonempty E := ⟨f ω_ex⟩
      obtain ⟨y_seq, hy_dense⟩ := exists_dense_seq E
      -- By Hahn-Banach, choose norming functional ℓ k with ‖ℓ k‖ ≤ 1 and ℓ k (y_seq k) = ‖y_seq k‖
      have hex_dual : ∀ k : ℕ, ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 ∧ ℓ (y_seq k) = ‖y_seq k‖ :=
        fun k ↦ exists_dual_vector'' ℝ (y_seq k)
      choose ℓ_seq hℓ_norm hℓ_eval using hex_dual
      -- Show {ω | g ω ≠ f ω} ⊆ ⋃ k, {ω | ℓ_seq k (g ω) ≠ ℓ_seq k (f ω)}
      have hsub_union : {ω : Ω | g ω ≠ f ω} ⊆
          ⋃ k : ℕ, {ω : Ω | ℓ_seq k (g ω) ≠ ℓ_seq k (f ω)} := by
        intro ω hω
        have hnz : 0 < ‖g ω - f ω‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hω)
        obtain ⟨k, hk⟩ :=
          Metric.mem_closure_range_iff.mp (hy_dense (g ω - f ω)) (‖g ω - f ω‖ / 3) (by positivity)
        rw [dist_comm, dist_eq_norm] at hk
        refine mem_iUnion.mpr ⟨k, ?_⟩
        intro heq
        have h_eq_zero : ℓ_seq k (g ω - f ω) = 0 := by rw [map_sub, heq, sub_self]
        have h_diff_norm : ‖y_seq k - (g ω - f ω)‖ < ‖g ω - f ω‖ / 3 := by
          simpa [norm_sub_rev] using hk
        have h_err : |ℓ_seq k (y_seq k) - ℓ_seq k (g ω - f ω)| ≤
            ‖ℓ_seq k‖ * ‖y_seq k - (g ω - f ω)‖ := by
          rw [← map_sub, ← Real.norm_eq_abs]
          exact (ℓ_seq k).le_opNorm _
        have h1 : ‖ℓ_seq k‖ * ‖y_seq k - (g ω - f ω)‖ ≤ ‖y_seq k - (g ω - f ω)‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (hℓ_norm k)
        rw [hℓ_eval k, h_eq_zero, sub_zero, abs_of_nonneg (norm_nonneg _)] at h_err
        have h_tri : ‖g ω - f ω‖ - ‖y_seq k - (g ω - f ω)‖ ≤ ‖y_seq k‖ := by
          have := norm_sub_norm_le (g ω - f ω) (y_seq k)
          rw [norm_sub_rev (g ω - f ω)] at this
          linarith
        linarith
      have h_union_pos : P (⋃ k : ℕ, {ω : Ω | ℓ_seq k (g ω) ≠ ℓ_seq k (f ω)}) ≠ 0 :=
        fun h0 ↦ hdiff_ne (measure_mono_null hsub_union h0)
      obtain ⟨k, hk_pos⟩ : ∃ k : ℕ, P {ω : Ω | ℓ_seq k (g ω) ≠ ℓ_seq k (f ω)} ≠ 0 := by
        by_contra hall; push Not at hall; exact h_union_pos (measure_iUnion_null hall)
      -- Split into {ℓ_seq k (g ω) > ℓ_seq k (f ω)} ∪ {ℓ_seq k (f ω) > ℓ_seq k (g ω)}
      have hsplit : {ω : Ω | ℓ_seq k (g ω) ≠ ℓ_seq k (f ω)} ⊆
          {ω : Ω | ℓ_seq k (f ω) < ℓ_seq k (g ω)} ∪
            {ω : Ω | ℓ_seq k (g ω) < ℓ_seq k (f ω)} :=
        fun ω hω ↦ ne_iff_lt_or_gt.mp (Ne.symm hω)
      have h_pos_or : P {ω : Ω | ℓ_seq k (f ω) < ℓ_seq k (g ω)} ≠ 0 ∨
          P {ω : Ω | ℓ_seq k (g ω) < ℓ_seq k (f ω)} ≠ 0 := by
        by_contra hboth
        push Not at hboth
        exact hk_pos (measure_mono_null hsplit (measure_union_null hboth.1 hboth.2))
      have hcontra : ∀ (ℓ : StrongDual ℝ E) (A : Set Ω), MeasurableSet A → P A ≠ 0 →
          (∀ ω ∈ A, ℓ (f ω) < ℓ (g ω)) → False := by
        intro ℓ A hA hPA hlt
        let h : Lp E 1 P := piecewiseLp P 1 A g f
        have hh_sel : h ∈ lpSelections mΩ P 1 F :=
          isDecomposable_lpSelections le_rfl F hg_sel hf_sel hA
        have hh_int : ∫ ω, h ω ∂P = x₀ := by
          have hmem : ∫ ω, h ω ∂P ∈ setExpectation P F :=
            subset_closure ((mem_lpAumannIntegral_iff).mpr ⟨h, hh_sel, rfl⟩)
          rw [hexp] at hmem
          exact mem_singleton_iff.mp hmem
        have h_diff_int_eq : ∫ ω, (h ω - f ω) ∂P = 0 := by
          rw [integral_sub (L1.integrable_coeFn h) (L1.integrable_coeFn f), hh_int, hf_int_eq,
            sub_self]
        have h_ℓ_zero : ∫ ω, ℓ (h ω - f ω) ∂P = 0 := by
          have hcomm : ∫ ω, ℓ (h ω - f ω) ∂P = ℓ (∫ ω, (h ω - f ω) ∂P) :=
            ℓ.integral_comp_comm ((L1.integrable_coeFn h).sub (L1.integrable_coeFn f))
          rw [hcomm, h_diff_int_eq, map_zero]
        have h_int_ℓ_on : Integrable (fun ω ↦ ℓ (h ω - f ω)) P :=
          ℓ.integrable_comp ((L1.integrable_coeFn h).sub (L1.integrable_coeFn f))
        have h_ae_nonneg : 0 ≤ᵐ[P] fun ω ↦ ℓ (h ω - f ω) := by
          filter_upwards [piecewiseLp_ae_eq hA.nullMeasurableSet g f] with ω ⟨hp1, hp2⟩
          by_cases hωA : ω ∈ A
          · rw [show h ω = g ω from hp1 hωA, map_sub]
            exact sub_nonneg.mpr (hlt ω hωA).le
          · rw [show h ω = f ω from hp2 hωA, sub_self, map_zero, Pi.zero_apply]
        have h_ae_zero : (fun ω ↦ ℓ (h ω - f ω)) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg_ae h_ae_nonneg h_int_ℓ_on).mp h_ℓ_zero
        have h_sub_null : A \ {ω : Ω | h ω ≠ g ω} ⊆ {ω : Ω | ℓ (h ω - f ω) ≠ 0} := by
          intro ω ⟨hωA, hωeq⟩
          have hheq : h ω = g ω := by by_contra h'; exact hωeq h'
          simp only [mem_ofPred_eq, ne_eq, hheq, map_sub, sub_eq_zero]
          exact (hlt ω hωA).ne'
        have h_hg_ae : ∀ᵐ ω ∂P, ω ∈ A → h ω = g ω :=
          (piecewiseLp_ae_eq hA.nullMeasurableSet g f).mono fun ω ⟨hp1, _⟩ hω ↦ hp1 hω
        have h_null_diff : P {ω : Ω | ω ∈ A ∧ h ω ≠ g ω} = 0 := by
          have h_eq : {ω : Ω | ω ∈ A ∧ h ω ≠ g ω} = {ω : Ω | ¬(ω ∈ A → h ω = g ω)} := by
            ext ω; simp [not_imp]
          rw [h_eq, ← ae_iff]
          exact h_hg_ae
        have h_null_rhs : P {ω : Ω | ℓ (h ω - f ω) ≠ 0} = 0 := by rw [← ae_iff]; exact h_ae_zero
        have h_null_lhs : P (A \ {ω : Ω | h ω ≠ g ω}) = 0 := measure_mono_null h_sub_null h_null_rhs
        have h_sub_two : A ⊆ (A \ {ω : Ω | h ω ≠ g ω}) ∪ {ω : Ω | ω ∈ A ∧ h ω ≠ g ω} := by
          intro ω hω
          by_cases h' : h ω ≠ g ω
          · exact Or.inr ⟨hω, h'⟩
          · exact Or.inl ⟨hω, h'⟩
        have h_PA_zero : P A = 0 :=
          measure_mono_null h_sub_two (measure_union_null h_null_lhs h_null_diff)
        exact hPA h_PA_zero
      let mkf : Ω → E := (Lp.aestronglyMeasurable f).mk f
      let mkg : Ω → E := (Lp.aestronglyMeasurable g).mk g
      have hmkf_ae : (f : Ω → E) =ᵐ[P] mkf := (Lp.aestronglyMeasurable f).ae_eq_mk
      have hmkg_ae : (g : Ω → E) =ᵐ[P] mkg := (Lp.aestronglyMeasurable g).ae_eq_mk
      have hmkf_sm : StronglyMeasurable mkf := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
      have hmkg_sm : StronglyMeasurable mkg := (Lp.aestronglyMeasurable g).stronglyMeasurable_mk
      obtain ⟨Z, hZ_sub, hZ_meas, hZ_null⟩ := exists_measurable_superset_of_null
        (ae_iff.mp (hmkf_ae.and hmkg_ae))
      have hnotZ : ∀ ω ∉ Z, f ω = mkf ω ∧ g ω = mkg ω := fun ω hω ↦ by
        by_contra h'
        exact hω (hZ_sub h')
      rcases h_pos_or with hlt | hgt
      · let A := {ω : Ω | ℓ_seq k (mkf ω) < ℓ_seq k (mkg ω)} \ Z
        have hA : MeasurableSet A :=
          (measurableSet_lt ((ℓ_seq k).continuous.comp_stronglyMeasurable hmkf_sm).measurable
            ((ℓ_seq k).continuous.comp_stronglyMeasurable hmkg_sm).measurable).diff hZ_meas
        have hsubA : {ω : Ω | ℓ_seq k (f ω) < ℓ_seq k (g ω)} ⊆ A ∪ Z := by
          intro ω hω
          by_cases hωZ : ω ∈ Z
          · exact Or.inr hωZ
          · obtain ⟨hfω, hgω⟩ := hnotZ ω hωZ
            exact Or.inl ⟨by simpa only [mem_ofPred_eq, hfω, hgω] using hω, hωZ⟩
        have hPA : P A ≠ 0 := by
          intro hPA0
          exact hlt (measure_mono_null hsubA (measure_union_null hPA0 hZ_null))
        exact hcontra (ℓ_seq k) A hA hPA fun ω ⟨hωA, hωZ⟩ ↦ by
          obtain ⟨hfω, hgω⟩ := hnotZ ω hωZ
          simpa only [mem_ofPred_eq, hfω, hgω] using hωA
      · let A := {ω : Ω | (-ℓ_seq k) (mkf ω) < (-ℓ_seq k) (mkg ω)} \ Z
        have hA : MeasurableSet A :=
          (measurableSet_lt ((-ℓ_seq k).continuous.comp_stronglyMeasurable hmkf_sm).measurable
            ((-ℓ_seq k).continuous.comp_stronglyMeasurable hmkg_sm).measurable).diff hZ_meas
        have hsubA : {ω : Ω | ℓ_seq k (g ω) < ℓ_seq k (f ω)} ⊆ A ∪ Z := by
          intro ω hω
          by_cases hωZ : ω ∈ Z
          · exact Or.inr hωZ
          · obtain ⟨hfω, hgω⟩ := hnotZ ω hωZ
            refine Or.inl ⟨?_, hωZ⟩
            simp only [mem_ofPred_eq, neg_apply, neg_lt_neg_iff, ← hfω, ← hgω]
            exact hω
        have hPA : P A ≠ 0 := by
          intro hPA0
          exact hgt (measure_mono_null hsubA (measure_union_null hPA0 hZ_null))
        exact hcontra (-ℓ_seq k) A hA hPA fun ω ⟨hωA, hωZ⟩ ↦ by
          obtain ⟨hfω, hgω⟩ := hnotZ ω hωZ
          simpa only [mem_ofPred_eq, hfω, hgω] using hωA
    let mkf : Ω → E := (Lp.aestronglyMeasurable f).mk f
    have hmkf_ae : (f : Ω → E) =ᵐ[P] mkf := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hmkf_sm : StronglyMeasurable mkf := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk
    let G : Ω → Set E := fun ω ↦ {mkf ω}
    have hG_rand : IsRandomSet mΩ G :=
      ⟨fun _ ↦ ⟨singleton_nonempty _, isClosed_singleton⟩, fun U hU ↦ by
        dsimp only [G]
        rw [SetValuedMap.preimage_singleton]
        let _ : MeasurableSpace E := borel E
        have : BorelSpace E := ⟨rfl⟩
        exact StronglyMeasurable.measurable hmkf_sm hU.measurableSet⟩
    have hsel_eq : lpSelections mΩ P 1 F = lpSelections mΩ P 1 G := by
      ext g
      constructor
      · intro hg
        have hgf_eq : g = f := huniq_sel g hg
        rw [hgf_eq]
        refine ⟨Lp.aestronglyMeasurable f, hmkf_ae.mono fun ω hω ↦ ?_⟩
        simp [G, hω]
      · intro hg
        have hgf : (g : Ω → E) =ᵐ[P] f := by
          filter_upwards [hg.2, hmkf_ae] with ω hgω hfω
          rw [mem_singleton_iff.mp hgω, ← hfω]
        obtain rfl : g = f := Lp.ext hgf
        exact hf_sel
    have hneF : (lpSelections mΩ P 1 F).Nonempty := ⟨f, hf_sel⟩
    have hFG_ae : F =ᵐ[P] G :=
      (lpSelections_eq_iff_ae_eq le_rfl ENNReal.one_ne_top hF hG_rand hneF (hsel_eq ▸ hneF)).mp
        hsel_eq
    refine ⟨f, hf_int_eq, ?_⟩
    filter_upwards [hFG_ae, hmkf_ae] with ω hFω hfω
    rw [hFω]
    simp [G, hfω]
  · rintro ⟨f, hf_int, hF_ae⟩
    refine Subset.antisymm ?_ ?_
    · refine isClosed_singleton.closure_subset_iff.mpr ?_
      rintro _ ⟨g, hg_sel, rfl⟩
      have hgf : (g : Ω → E) =ᵐ[P] f := by
        filter_upwards [hg_sel.2, hF_ae] with ω hg hFω
        rw [hFω] at hg
        exact mem_singleton_iff.mp hg
      dsimp only
      rw [mem_singleton_iff, integral_congr_ae hgf]
      exact hf_int
    · rw [singleton_subset_iff]
      refine subset_closure (mem_lpAumannIntegral_iff.mpr ⟨f, ?_, hf_int⟩)
      exact ⟨Lp.aestronglyMeasurable f, hF_ae.mono fun ω hFω ↦ by rw [hFω]; exact mem_singleton _⟩

/-- **Molchanov's singleton-origin set-valued martingale collapse**: on a probability space
$(\Omega, \mathcal{F}, P)$ with filtration $\mathcal{F}_\bullet$ indexed by a preordered type
with bottom $\bot$, any set-valued $\mathcal{F}_\bullet$-martingale $F$ starting at
$F_\bot(\omega) = \{c\}$ $P$-almost surely has $\mathbb{E}_P[F_t] = \{c\}$ for every $t$ and
collapses to $F_t(\omega) = \{f_t(\omega)\}$ $P$-almost surely for a single-valued
$E$-valued $\mathcal{F}_\bullet$-martingale $(f_t)_t$ with $f_\bot = c$ $P$-almost surely. -/
theorem IsSetValuedMartingale.exists_martingale_eq_singleton_of_bot_eq_singleton
    {ι : Type*} [Preorder ι] [OrderBot ι] {ℱ : Filtration ι mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] {F : ι → Ω → Set E}
    (hF : IsSetValuedMartingale F ℱ P) {c : E} (hF0 : ∀ᵐ ω ∂P, F ⊥ ω = {c}) :
    (∀ t : ι, setExpectation P (F t) = {c}) ∧
      ∃ f : ι → Ω → E, Martingale f ℱ P ∧ (∀ᵐ ω ∂P, f ⊥ ω = c) ∧
        ∀ t : ι, ∀ᵐ ω ∂P, F t ω = {f t ω} := by
  have hsel_bot_eq : ∀ g ∈ lpSelections (ℱ ⊥) P 1 (F ⊥), (g : Ω → E) =ᵐ[P] fun _ ↦ c := by
    intro g hg
    filter_upwards [hg.2, hF0] with ω hgω h0ω
    rw [h0ω] at hgω
    exact mem_singleton_iff.mp hgω
  have hψ_ex : ∀ t : ι, ∃ ψ : Lp E 1 P, ψ ∈ lpSelections (ℱ t) P 1 (F t) := fun t ↦ hF.2.2.1 t
  choose ψ hψ_mem using hψ_ex
  have hexp_t : ∀ t : ι, setExpectation P (F t) = {c} := by
    intro t
    have hne_mΩ : (lpSelections mΩ P 1 (F t)).Nonempty :=
      ⟨ψ t, (hψ_mem t).1.mono (ℱ.le t), (hψ_mem t).2⟩
    refine Subset.antisymm ?_ ?_
    · refine isClosed_singleton.closure_subset_iff.mpr ?_
      rintro _ ⟨g, hg_sel, rfl⟩
      have hce_in : condExpL1CLM E (ℱ.le ⊥) P g ∈ lpSelections (ℱ ⊥) P 1 (F ⊥) := by
        rw [← lpSelections_congr_ae (hF.2.2.2 ⊥ t bot_le),
          lpSelections_one_setCondExp (ℱ.le ⊥) hne_mΩ]
        exact subset_closure ((mem_condExpSelectionImage_iff (ℱ.le ⊥)).mpr ⟨g, hg_sel, rfl⟩)
      have hce_c : (condExpL1CLM E (ℱ.le ⊥) P g : Ω → E) =ᵐ[P] fun _ ↦ c :=
        hsel_bot_eq _ hce_in
      have hce_ae : P[(g : Ω → E) | ℱ ⊥] =ᵐ[P] (condExpL1CLM E (ℱ.le ⊥) P g : Ω → E) :=
        condExp_ae_eq_condExpL1CLM' (ℱ.le ⊥) g
      dsimp only
      rw [mem_singleton_iff, ← integral_condExp (ℱ.le ⊥), integral_congr_ae (hce_ae.trans hce_c),
        integral_const, probReal_univ, one_smul]
    · rw [singleton_subset_iff]
      obtain ⟨g₀, hg₀⟩ := hne_mΩ
      have hne_mΩ' : (lpSelections mΩ P 1 (F t)).Nonempty := ⟨g₀, hg₀⟩
      have hce_in : condExpL1CLM E (ℱ.le ⊥) P g₀ ∈ lpSelections (ℱ ⊥) P 1 (F ⊥) := by
        rw [← lpSelections_congr_ae (hF.2.2.2 ⊥ t bot_le),
          lpSelections_one_setCondExp (ℱ.le ⊥) hne_mΩ']
        exact subset_closure ((mem_condExpSelectionImage_iff (ℱ.le ⊥)).mpr ⟨g₀, hg₀, rfl⟩)
      have hce_ae : P[(g₀ : Ω → E) | ℱ ⊥] =ᵐ[P] (condExpL1CLM E (ℱ.le ⊥) P g₀ : Ω → E) :=
        condExp_ae_eq_condExpL1CLM' (ℱ.le ⊥) g₀
      have hint_g₀ : ∫ ω, g₀ ω ∂P = c := by
        rw [← integral_condExp (ℱ.le ⊥), integral_congr_ae (hce_ae.trans (hsel_bot_eq _ hce_in)),
          integral_const, probReal_univ, one_smul]
      exact subset_closure (mem_lpAumannIntegral_iff.mpr ⟨g₀, hg₀, hint_g₀⟩)
  let f : ι → Ω → E := fun t ↦ (hψ_mem t).1.mk (ψ t)
  have hf_ae_ψ : ∀ t : ι, f t =ᵐ[P] (ψ t : Ω → E) := fun t ↦ (hψ_mem t).1.ae_eq_mk.symm
  have hf_F : ∀ t : ι, ∀ᵐ ω ∂P, F t ω = {f t ω} := by
    intro t
    have hrand_mΩ : IsRandomSet mΩ (F t) :=
      ⟨(hF.1 t).1, fun U hU ↦ ℱ.le t _ ((hF.1 t).2 U hU)⟩
    have hne_mΩ : (lpSelections mΩ P 1 (F t)).Nonempty :=
      ⟨ψ t, (hψ_mem t).1.mono (ℱ.le t), (hψ_mem t).2⟩
    obtain ⟨φ, _, hφ_ae⟩ := (setExpectation_eq_singleton_iff hrand_mΩ hne_mΩ c).mp (hexp_t t)
    filter_upwards [hφ_ae, (hψ_mem t).2, hf_ae_ψ t] with ω hFω hψω hfω
    have hψ_eq : ψ t ω = φ ω := mem_singleton_iff.mp (hFω ▸ hψω)
    rw [hFω, hfω, hψ_eq]
  have hf_mart : Martingale f ℱ P := by
    refine ⟨fun t ↦ (hψ_mem t).1.stronglyMeasurable_mk, fun s t hst ↦ ?_⟩
    have hne_t_mΩ : (lpSelections mΩ P 1 (F t)).Nonempty :=
      ⟨ψ t, (hψ_mem t).1.mono (ℱ.le t), (hψ_mem t).2⟩
    have hce_in : condExpL1CLM E (ℱ.le s) P (ψ t) ∈ lpSelections (ℱ s) P 1 (F s) := by
      rw [← lpSelections_congr_ae (hF.2.2.2 s t hst),
        lpSelections_one_setCondExp (ℱ.le s) hne_t_mΩ]
      refine subset_closure ((mem_condExpSelectionImage_iff (ℱ.le s)).mpr ?_)
      exact ⟨ψ t, ⟨(hψ_mem t).1.mono (ℱ.le t), (hψ_mem t).2⟩, rfl⟩
    have hce_eq_ψs : (condExpL1CLM E (ℱ.le s) P (ψ t) : Ω → E) =ᵐ[P] (ψ s : Ω → E) := by
      filter_upwards [hce_in.2, hf_F s, hf_ae_ψ s] with ω h1 hFs hfs
      rw [hFs, mem_singleton_iff] at h1
      rw [h1, hfs]
    have hce1 : P[f t | ℱ s] =ᵐ[P] P[(ψ t : Ω → E) | ℱ s] := condExp_congr_ae (hf_ae_ψ t)
    have hce2 : P[(ψ t : Ω → E) | ℱ s] =ᵐ[P] (condExpL1CLM E (ℱ.le s) P (ψ t) : Ω → E) :=
      condExp_ae_eq_condExpL1CLM' (ℱ.le s) (ψ t)
    exact hce1.trans (hce2.trans (hce_eq_ψs.trans (hf_ae_ψ s).symm))
  refine ⟨hexp_t, f, hf_mart, ?_, hf_F⟩
  exact (hf_ae_ψ ⊥).trans (hsel_bot_eq (ψ ⊥) (hψ_mem ⊥))

end MolchanovSingleton

end MeasureTheory
