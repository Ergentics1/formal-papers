module

public import PaperLib.ModelTheory.Interpretation.DefinitionalEquivalence.Basic

import TauCeti.ModelTheory.LanguageMap
import TauCeti.ModelTheory.Semantics
import TauCeti.ModelTheory.Syntax

/-!
# Transitivity and Semantic Invariants of Definitional Equivalence

This module proves the general bitranslation sum-extension criterion
(`PaperLib.FirstOrder.Language.Theory.sumExtension_of_bitranslation`), composition of full-domain
syntactic interpretations (`PaperLib.FirstOrder.Language.Theory.composeDefinitionalInterp`),
universe-clean transitivity of `Theory.AreDefinitionallyEquivalent`
(`PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.trans`), and foundational
invariants under definitional equivalence across arbitrary signature universes (`isSatisfiable_iff`,
`isComplete_iff`, `exists_fun_def`, `exists_translatedStructure_and_interp`).

## Main definitions

- `PaperLib.FirstOrder.Language.Theory.composeDefinitionalInterp`: composition of full-domain
  identity-equality syntactic interpretations.

## Main results

- `PaperLib.FirstOrder.Language.Theory.sumExtension_of_bitranslation`: constructs a common
  definitional extension inside `L₁.sum L₂` from a compatible bitranslation pair `(I₁₂, I₂₁)`.
- `PaperLib.FirstOrder.Language.Theory.composeDefinitionalInterp_interprets`: soundness of composite
  interpretations along `_root_.id`.
- `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.trans`: transitivity of
  definitional equivalence across arbitrary signature universes.
- `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.exists_fun_def`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isSatisfiable_iff`,
  `PaperLib.FirstOrder.Language.Theory.AreDefinitionallyEquivalent.isComplete_iff`, and
  `AreDefinitionallyEquivalent.exists_translatedStructure_and_interp`: semantic invariance of
  function definability, uniform model expansion, satisfiability, and completeness.

## References

- K. L. de Bouvère (1965), *Logical Synonymity*, Indagationes Mathematicae 27, pp. 622--629,
  `doi:10.1016/s1385-7258(65)50063-9`.
- Charles C. Pinter (1978), *Properties Preserved under Definitional Equivalence and
  Interpretations*, Zeitschrift für mathematische Logik und Grundlagen der Mathematik 24,
  pp. 481--488, `doi:10.1002/malq.19780243102`.
- Wilfrid Hodges (1993), *Model Theory*, Encyclopedia of Mathematics and its Applications 42,
  Cambridge University Press, `doi:10.1017/cbo9780511551574`.
- Wilfrid Hodges (1997), *A Shorter Model Theory*, Cambridge University Press, ISBN 0-521-58713-1.
-/

public section

universe u u₁ u₂ u₃ v v₁ v₂ v₃ w

open FirstOrder
open FirstOrder.Language
open FirstOrder.Language.BoundedFormula

namespace PaperLib.FirstOrder.Language

namespace Theory

open _root_.FirstOrder.Language.Theory

/-! ### 1. Bitranslation Sum Extensions and Transitivity of Definitional Equivalence -/

section SumExtension

@[instance_reducible]
private noncomputable def buildStructureFromInterp {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} (T₂ : L₂.Theory) (I : L₂.SyntacticInterpretation L₁)
    (huniq : ∀ {n : ℕ} (f : L₁.Functions n), T₂ ⊨ᵇ existsUniqueSentence (I.funFormula f))
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] : L₁.Structure M where
  funMap {_n} f x :=
    Classical.choose <| by
      have hex := (huniq f).realize_sentence M
      rw [realize_existsUniqueSentence] at hex
      exact (hex x).exists
  RelMap {_n} R x := (I.relFormula R).Realize x default

private lemma buildStructureFromInterp_interprets {L₁ : Language.{u₁, v₁}}
    {L₂ : Language.{u₂, v₂}} (T₂ : L₂.Theory) (I : L₂.SyntacticInterpretation L₁)
    (hdom : I.domFormula = ⊤)
    (heq : I.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))
    (huniq : ∀ {n : ℕ} (f : L₁.Functions n), T₂ ⊨ᵇ existsUniqueSentence (I.funFormula f))
    (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M] :
    @SyntacticInterpretation.Interprets L₂ L₁ I M _ M
      (buildStructureFromInterp T₂ I huniq M) _root_.id := by
  let _ := buildStructureFromInterp T₂ I huniq M
  have hds : I.domSet M = Set.univ := by
    ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom, BoundedFormula.realize_top,
      Set.mem_univ]
  refine ⟨fun b ↦ ⟨b, by simp [hds], rfl⟩, fun {a₁ a₂} _ _ ↦ ?_,
    fun {n} f zs y _ _ ↦ ?_, fun {n} R zs _ ↦ Iff.rfl⟩
  · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M) = a₂ := rfl
    simp [heq, Term.realize, h1]
  · have hex := (huniq f).realize_sentence M
    rw [realize_existsUniqueSentence] at hex
    let hspec := Classical.choose_spec (hex zs).exists
    change (I.funFormula f).Realize (Sum.elim zs (fun _ ↦ y)) default ↔
      Classical.choose (hex zs).exists = y
    exact ⟨fun hy ↦ (hex zs).unique hspec hy, fun h ↦ h ▸ hspec⟩

private lemma bitranslation_sum_models {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₁ : L₁.SyntacticInterpretation L₂)
    (hdom₂₁ : I₂₁.domFormula = ⊤)
    (hax₂₁ : ∀ τ ∈ T₂, T₁ ⊨ᵇ I₂₁.translateSentence τ)
    (hrtFun₁ : ∀ {n : ℕ} (f : L₁.Functions n),
      T₁ ⊨ᵇ (funGraphFormula f).iff (I₂₁.translateFormula false (I₁₂.funFormula f)))
    (hrtRel₁ : ∀ {n : ℕ} (R : L₁.Relations n),
      T₁ ⊨ᵇ (relDefFormula R).iff (I₂₁.translateFormula false (I₁₂.relFormula R)))
    (M : Type w) [instM₁ : L₁.Structure M] {instM₂ : L₂.Structure M} [M ⊨ T₁] [Nonempty M]
    (hI₂₁ : @SyntacticInterpretation.Interprets L₁ L₂ I₂₁ M instM₁ M instM₂ _root_.id) :
    let _ : (L₁.sum L₂).Structure M := @sumStructure L₁ L₂ M instM₁ instM₂
    have _ : @Theory.Model L₂ M instM₂ T₂ := by
      let _ := instM₂
      rw [Theory.model_iff]
      intro τ hτ
      exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).1 ((hax₂₁ τ hτ).realize_sentence M)
    (M ⊨ (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onTheory T₁) ∧
      (M ⊨ (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onTheory T₂) ∧
      (∀ {n : ℕ} (f : L₁.Functions n), M ⊨ univCloseFinAddOne
        ((funGraphFormula ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onFunction f)).iff
          ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onFormula (I₁₂.funFormula f)))) ∧
      (∀ {n : ℕ} (R : L₁.Relations n), M ⊨ univCloseFin
        ((relDefFormula ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onRelation R)).iff
          ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onFormula (I₁₂.relFormula R)))) ∧
      (∀ {n : ℕ} (g : L₂.Functions n), M ⊨ univCloseFinAddOne
        ((funGraphFormula ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onFunction g)).iff
          ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onFormula (I₂₁.funFormula g)))) ∧
      (∀ {n : ℕ} (S : L₂.Relations n), M ⊨ univCloseFin
        ((relDefFormula ((LHom.sumInr : L₂ →ᴸ L₁.sum L₂).onRelation S)).iff
          ((LHom.sumInl : L₁ →ᴸ L₁.sum L₂).onFormula (I₂₁.relFormula S)))) := by
  let _ := instM₂
  let _ : (L₁.sum L₂).Structure M := sumStructure L₁ L₂ M
  have hMT₂ : M ⊨ T₂ := by
    rw [Theory.model_iff]
    intro τ hτ
    exact (I₂₁.realize_translateSentence_iff hI₂₁ τ).1 ((hax₂₁ τ hτ).realize_sentence M)
  have hds₂₁ : I₂₁.domSet M = Set.univ := by
    ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₂₁, BoundedFormula.realize_top,
      Set.mem_univ]
  have _ : (LHom.sumInl : L₁ →ᴸ L₁.sum L₂).IsExpansionOn M := LHom.sumInl_isExpansionOn M
  have _ : (LHom.sumInr : L₂ →ᴸ L₁.sum L₂).IsExpansionOn M := LHom.sumInr_isExpansionOn M
  refine ⟨(LHom.onTheory_model _ T₁).2 ‹_›, (LHom.onTheory_model _ T₂).2 hMT₂, ?_, ?_, ?_, ?_⟩
  · intro n f
    rw [realize_univCloseFinAddOne]
    intro x y
    rw [Formula.realize_iff, realize_funGraphFormula, LHom.map_onFunction,
      LHom.realize_onFormula]
    have hrt := (hrtFun₁ f).realize_formula (M := M) (v := Sum.elim x (fun _ ↦ y))
    rw [Formula.realize_iff, realize_funGraphFormula] at hrt
    have htr := I₂₁.realize_translateFormula_iff hI₂₁ (I₁₂.funFormula f) false
      (v := Sum.elim x (fun _ ↦ y)) (fun _ ↦ by simp [hds₂₁])
      (xs := default) (fun i ↦ i.elim0)
    rw [hrt]
    simpa only [Function.id_comp, Formula.Realize] using htr
  · intro n R
    rw [realize_univCloseFin]
    intro x
    rw [Formula.realize_iff, realize_relDefFormula, LHom.map_onRelation,
      LHom.realize_onFormula]
    have hrt := (hrtRel₁ R).realize_formula (M := M) (v := x)
    rw [Formula.realize_iff, realize_relDefFormula] at hrt
    have htr := I₂₁.realize_translateFormula_iff hI₂₁ (I₁₂.relFormula R) false
      (v := x) (fun _ ↦ by simp [hds₂₁]) (xs := default) (fun i ↦ i.elim0)
    rw [hrt]
    simpa only [Function.id_comp, Formula.Realize] using htr
  · intro n g
    rw [realize_univCloseFinAddOne]
    intro x y
    rw [Formula.realize_iff, realize_funGraphFormula, LHom.map_onFunction,
      LHom.realize_onFormula]
    exact (hI₂₁.funFormula_iff g x y (fun _ ↦ by simp [hds₂₁]) (by simp [hds₂₁])).symm
  · intro n S
    rw [realize_univCloseFin]
    intro x
    rw [Formula.realize_iff, realize_relDefFormula, LHom.map_onRelation,
      LHom.realize_onFormula]
    exact (hI₂₁.relFormula_iff S x (fun _ ↦ by simp [hds₂₁])).symm

/-- General common-sum definitional extension theorem: any pair of full-domain identity-equality
syntactic interpretations `I₁₂ : L₂.SyntacticInterpretation L₁` and
`I₂₁ : L₁.SyntacticInterpretation L₂` satisfying axiom translation, function existence/uniqueness,
and round-trip symbol-graph equivalence witnesses `AreDefinitionallyEquivalent T₁ T₂` inside the
disjoint sum language `L₁.sum L₂`. -/
theorem sumExtension_of_bitranslation {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₁ : L₁.SyntacticInterpretation L₂)
    (hdom₁₂ : I₁₂.domFormula = ⊤)
    (heq₁₂ : I₁₂.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))
    (hdom₂₁ : I₂₁.domFormula = ⊤)
    (heq₂₁ : I₂₁.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1))
    (huniq₁₂ : ∀ {n : ℕ} (f : L₁.Functions n), T₂ ⊨ᵇ existsUniqueSentence (I₁₂.funFormula f))
    (huniq₂₁ : ∀ {n : ℕ} (g : L₂.Functions n), T₁ ⊨ᵇ existsUniqueSentence (I₂₁.funFormula g))
    (hax₁₂ : ∀ σ ∈ T₁, T₂ ⊨ᵇ I₁₂.translateSentence σ)
    (hax₂₁ : ∀ τ ∈ T₂, T₁ ⊨ᵇ I₂₁.translateSentence τ)
    (hrtFun₁ : ∀ {n : ℕ} (f : L₁.Functions n),
      T₁ ⊨ᵇ (funGraphFormula f).iff (I₂₁.translateFormula false (I₁₂.funFormula f)))
    (hrtRel₁ : ∀ {n : ℕ} (R : L₁.Relations n),
      T₁ ⊨ᵇ (relDefFormula R).iff (I₂₁.translateFormula false (I₁₂.relFormula R)))
    (hrtFun₂ : ∀ {n : ℕ} (g : L₂.Functions n),
      T₂ ⊨ᵇ (funGraphFormula g).iff (I₁₂.translateFormula false (I₂₁.funFormula g)))
    (hrtRel₂ : ∀ {n : ℕ} (S : L₂.Relations n),
      T₂ ⊨ᵇ (relDefFormula S).iff (I₁₂.translateFormula false (I₂₁.relFormula S))) :
    AreDefinitionallyEquivalent T₁ T₂ := by
  let L'' : Language.{max u₁ u₂, max v₁ v₂} := L₁.sum L₂
  let κ₁ : L₁ →ᴸ L'' := LHom.sumInl
  let κ₂ : L₂ →ᴸ L'' := LHom.sumInr
  let funAx₁ : Set L''.Sentence :=
    { χ | ∃ (n : ℕ) (f : L₁.Functions n),
      χ = univCloseFinAddOne ((funGraphFormula (κ₁.onFunction f)).iff
        (κ₂.onFormula (I₁₂.funFormula f))) }
  let relAx₁ : Set L''.Sentence :=
    { χ | ∃ (n : ℕ) (R : L₁.Relations n),
      χ = univCloseFin ((relDefFormula (κ₁.onRelation R)).iff (κ₂.onFormula (I₁₂.relFormula R))) }
  let funAx₂ : Set L''.Sentence :=
    { χ | ∃ (n : ℕ) (g : L₂.Functions n),
      χ = univCloseFinAddOne ((funGraphFormula (κ₂.onFunction g)).iff
        (κ₁.onFormula (I₂₁.funFormula g))) }
  let relAx₂ : Set L''.Sentence :=
    { χ | ∃ (n : ℕ) (S : L₂.Relations n),
      χ = univCloseFin ((relDefFormula (κ₂.onRelation S)).iff (κ₁.onFormula (I₂₁.relFormula S))) }
  let T'' : L''.Theory := κ₁.onTheory T₁ ∪ κ₂.onTheory T₂ ∪ funAx₁ ∪ relAx₁ ∪ funAx₂ ∪ relAx₂
  have hsub₁ : κ₁.onTheory T₁ ⊆ T'' :=
    Set.subset_union_left.trans (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  have hsub₂ : κ₂.onTheory T₂ ⊆ T'' :=
    Set.subset_union_right.trans (Set.subset_union_left.trans (Set.subset_union_left.trans
      (Set.subset_union_left.trans Set.subset_union_left)))
  refine ⟨L'', κ₁, κ₂, T'', ⟨LHom.sumInl_injective, hsub₁, ?_, ?_, ?_⟩,
    ⟨LHom.sumInr_injective, hsub₂, ?_, ?_, ?_⟩⟩
  · intro σ
    rw [models_sentence_iff, models_sentence_iff]
    refine ⟨fun h M₁ ↦ ?_, fun h M'' ↦ ?_⟩
    · let _ : L₂.Structure M₁ := buildStructureFromInterp T₁ I₂₁ huniq₂₁ M₁
      have hI₂₁ := buildStructureFromInterp_interprets T₁ I₂₁ hdom₂₁ heq₂₁ huniq₂₁ M₁
      have hm := bitranslation_sum_models I₁₂ I₂₁ hdom₂₁ hax₂₁ hrtFun₁ hrtRel₁ M₁ hI₂₁
      let _ : L''.Structure M₁ := sumStructure L₁ L₂ M₁
      have hMT'' : M₁ ⊨ T'' := by
        rw [Theory.model_iff]
        rintro χ (((((hχ | hχ) | ⟨n, f, rfl⟩) | ⟨n, R, rfl⟩) | ⟨n, g, rfl⟩) | ⟨n, S, rfl⟩)
        · exact hm.1.realize_of_mem χ hχ
        · exact hm.2.1.realize_of_mem χ hχ
        · exact hm.2.2.1 f
        · exact hm.2.2.2.1 R
        · exact hm.2.2.2.2.1 g
        · exact hm.2.2.2.2.2 S
      have hsat := (models_sentence_iff.2 h).realize_sentence M₁
      have _ : κ₁.IsExpansionOn M₁ := LHom.sumInl_isExpansionOn M₁
      change M₁ ⊨ σ
      exact (LHom.realize_onFormula κ₁ σ).1 hsat
    · let _ : L₁.Structure M'' := κ₁.reduct M''
      have hMT₁ : M'' ⊨ T₁ := (LHom.onTheory_model κ₁ T₁).1 (M''.is_model.mono hsub₁)
      have hsat := (models_sentence_iff.2 h).realize_sentence M''
      change (κ₁.onFormula σ).Realize default
      exact (LHom.realize_onFormula κ₁ σ).2 hsat
  · intro n f
    rcases f with f | g
    · refine ⟨funGraphFormula f, models_formula_iff.2 fun M'' v ↦ ?_⟩
      rw [Formula.realize_iff, onFormula_funGraphFormula]; rfl
    · refine ⟨I₂₁.funFormula g, models_formula_of_models_univCloseFinAddOne ?_⟩
      exact models_sentence_of_mem (Set.subset_union_left <| Set.subset_union_right ⟨n, g, rfl⟩)
  · intro n R
    rcases R with R | S
    · refine ⟨relDefFormula R, models_formula_iff.2 fun M'' v ↦ ?_⟩
      rw [Formula.realize_iff, onFormula_relDefFormula]; rfl
    · refine ⟨I₂₁.relFormula S, models_formula_of_models_univCloseFin ?_⟩
      exact models_sentence_of_mem (Set.subset_union_right ⟨n, S, rfl⟩)
  · intro τ
    rw [models_sentence_iff, models_sentence_iff]
    refine ⟨fun h M₂ ↦ ?_, fun h M'' ↦ ?_⟩
    · let _ : L₁.Structure M₂ := buildStructureFromInterp T₂ I₁₂ huniq₁₂ M₂
      have hI₁₂ := buildStructureFromInterp_interprets T₂ I₁₂ hdom₁₂ heq₁₂ huniq₁₂ M₂
      have hm := bitranslation_sum_models I₂₁ I₁₂ hdom₁₂ hax₁₂ hrtFun₂ hrtRel₂ M₂ hI₁₂
      let _ : L''.Structure M₂ := sumStructure L₁ L₂ M₂
      have _ : (LHom.sumInl : L₁ →ᴸ L'').IsExpansionOn M₂ := LHom.sumInl_isExpansionOn M₂
      have _ : (LHom.sumInr : L₂ →ᴸ L'').IsExpansionOn M₂ := LHom.sumInr_isExpansionOn M₂
      have hMT'' : M₂ ⊨ T'' := by
        rw [Theory.model_iff]
        rintro χ (((((hχ | hχ) | ⟨n, f, rfl⟩) | ⟨n, R, rfl⟩) | ⟨n, g, rfl⟩) | ⟨n, S, rfl⟩)
        · exact (LHom.onTheory_model κ₁ T₁).2
            (by rw [Theory.model_iff]; intro σ hσ
                exact (I₁₂.realize_translateSentence_iff hI₁₂ σ).1
                  ((hax₁₂ σ hσ).realize_sentence M₂))
            |>.realize_of_mem χ hχ
        · exact (LHom.onTheory_model κ₂ T₂).2 M₂.is_model |>.realize_of_mem χ hχ
        · have hax := hm.2.2.2.2.1 f
          rw [realize_univCloseFinAddOne] at hax ⊢
          intro x y
          have hx := hax x y
          simp only [Formula.realize_iff, LHom.realize_onFormula, realize_funGraphFormula,
            LHom.map_onFunction] at hx ⊢
          exact hx
        · have hax := hm.2.2.2.2.2 R
          rw [realize_univCloseFin] at hax ⊢
          intro x
          have hx := hax x
          simp only [Formula.realize_iff, LHom.realize_onFormula, realize_relDefFormula,
            LHom.map_onRelation] at hx ⊢
          exact hx
        · have hax := hm.2.2.1 g
          rw [realize_univCloseFinAddOne] at hax ⊢
          intro x y
          have hx := hax x y
          simp only [Formula.realize_iff, LHom.realize_onFormula, realize_funGraphFormula,
            LHom.map_onFunction] at hx ⊢
          exact hx
        · have hax := hm.2.2.2.1 S
          rw [realize_univCloseFin] at hax ⊢
          intro x
          have hx := hax x
          simp only [Formula.realize_iff, LHom.realize_onFormula, realize_relDefFormula,
            LHom.map_onRelation] at hx ⊢
          exact hx
      have hsat := (models_sentence_iff.2 h).realize_sentence M₂
      change M₂ ⊨ τ
      exact (LHom.realize_onFormula κ₂ τ).1 hsat
    · let _ : L₂.Structure M'' := κ₂.reduct M''
      have hMT₂ : M'' ⊨ T₂ := (LHom.onTheory_model κ₂ T₂).1 (M''.is_model.mono hsub₂)
      have hsat := (models_sentence_iff.2 h).realize_sentence M''
      change (κ₂.onFormula τ).Realize default
      exact (LHom.realize_onFormula κ₂ τ).2 hsat
  · intro n f
    rcases f with f | g
    · refine ⟨I₁₂.funFormula f, models_formula_of_models_univCloseFinAddOne ?_⟩
      exact models_sentence_of_mem (Set.subset_union_left <| Set.subset_union_left <|
        Set.subset_union_left <| Set.subset_union_right ⟨n, f, rfl⟩)
    · refine ⟨funGraphFormula g, models_formula_iff.2 fun M'' v ↦ ?_⟩
      rw [Formula.realize_iff, onFormula_funGraphFormula]; rfl
  · intro n R
    rcases R with R | S
    · refine ⟨I₁₂.relFormula R, models_formula_of_models_univCloseFin ?_⟩
      exact models_sentence_of_mem (Set.subset_union_left <| Set.subset_union_left <|
        Set.subset_union_right ⟨n, R, rfl⟩)
    · refine ⟨relDefFormula S, models_formula_iff.2 fun M'' v ↦ ?_⟩
      rw [Formula.realize_iff, onFormula_relDefFormula]; rfl

/-- Composite `SyntacticInterpretation` obtained by substituting `I₁₂`'s symbol-defining formulas
along `I₂₃.translateFormula false`. -/
def composeDefinitionalInterp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₃ : L₃.SyntacticInterpretation L₂) :
    L₃.SyntacticInterpretation L₁ :=
  mkDefinitionalInterp
    (fun f ↦ I₂₃.translateFormula false (I₁₂.funFormula f))
    (fun R ↦ I₂₃.translateFormula false (I₁₂.relFormula R))

@[simp]
lemma composeDefinitionalInterp_domFormula {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} (I₁₂ : L₂.SyntacticInterpretation L₁)
    (I₂₃ : L₃.SyntacticInterpretation L₂) :
    (composeDefinitionalInterp I₁₂ I₂₃).domFormula = ⊤ := by
  unfold composeDefinitionalInterp; exact mkDefinitionalInterp_domFormula _ _

@[simp]
lemma domSet_composeDefinitionalInterp {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} (I₁₂ : L₂.SyntacticInterpretation L₁)
    (I₂₃ : L₃.SyntacticInterpretation L₂) (M : Type w) [L₃.Structure M] :
    (composeDefinitionalInterp I₁₂ I₂₃).domSet M = Set.univ :=
  domSet_mkDefinitionalInterp _ _ M

/-- Composite interpretation soundness along `id`: if `I₁₂` interprets `(M, instM₁)` in
`(M, instM₂)` and `I₂₃` interprets `(M, instM₂)` in `(M, instM₃)` with full domains, then
`composeDefinitionalInterp I₁₂ I₂₃` interprets `(M, instM₁)` in `(M, instM₃)` along `_root_.id`. -/
lemma composeDefinitionalInterp_interprets {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} {M : Type w}
    [instM₁ : L₁.Structure M] {instM₂ : L₂.Structure M} {instM₃ : L₃.Structure M}
    (I₁₂ : L₂.SyntacticInterpretation L₁) (I₂₃ : L₃.SyntacticInterpretation L₂)
    (hdom₁₂ : I₁₂.domFormula = ⊤) (hdom₂₃ : I₂₃.domFormula = ⊤)
    (hI₁₂ : @SyntacticInterpretation.Interprets L₂ L₁ I₁₂ M instM₂ M instM₁ _root_.id)
    (hI₂₃ : @SyntacticInterpretation.Interprets L₃ L₂ I₂₃ M instM₃ M instM₂ _root_.id) :
    @SyntacticInterpretation.Interprets L₃ L₁ (composeDefinitionalInterp I₁₂ I₂₃)
      M instM₃ M instM₁ _root_.id := by
  let _ := instM₂
  let _ := instM₃
  have hds₂₃ : I₂₃.domSet M = Set.univ := by
    ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₂₃, BoundedFormula.realize_top,
      Set.mem_univ]
  have hds₁₂ : I₁₂.domSet M = Set.univ := by
    ext a; simp only [SyntacticInterpretation.mem_domSet_iff, hdom₁₂, BoundedFormula.realize_top,
      Set.mem_univ]
  refine ⟨fun b ↦ ⟨b, by simp, rfl⟩,
    fun {a₁ a₂} _ _ ↦ ?_, fun {n} f zs y _ _ ↦ ?_, fun {n} R zs _ ↦ ?_⟩
  · have h1 : (Fin.cases a₁ (fun _ : Fin 1 ↦ a₂) (1 : Fin 2) : M) = a₂ := rfl
    simp [composeDefinitionalInterp, Term.realize, h1]
  · simp only [composeDefinitionalInterp, mkDefinitionalInterp_funFormula]
    rw [I₂₃.realize_translateFormula_iff hI₂₃ _ false (fun _ ↦ by simp [hds₂₃])
      (fun i ↦ i.elim0), Function.id_comp]
    exact hI₁₂.funFormula_iff f zs y (fun _ ↦ by simp [hds₁₂]) (by simp [hds₁₂])
  · simp only [composeDefinitionalInterp, mkDefinitionalInterp_relFormula]
    rw [I₂₃.realize_translateFormula_iff hI₂₃ _ false (fun _ ↦ by simp [hds₂₃])
      (fun i ↦ i.elim0), Function.id_comp]
    exact hI₁₂.relFormula_iff R zs (fun _ ↦ by simp [hds₁₂])

private lemma chain_models_and_interprets
    {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}} {L₃ : Language.{u₃, v₃}}
    {L₁₂ : Language.{max u₁ u₂, max v₁ v₂}} {L₂₃ : Language.{max u₂ u₃, max v₂ v₃}}
    {ι₁ : L₁ →ᴸ L₁₂} {ι₂ : L₂ →ᴸ L₁₂} {j₂ : L₂ →ᴸ L₂₃} {j₃ : L₃ →ᴸ L₂₃}
    {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory} {T₁₂ : L₁₂.Theory} {T₂₃ : L₂₃.Theory}
    (h₁ : IsDefinitionalExtension ι₁ T₁ T₁₂) (h₂ : IsDefinitionalExtension ι₂ T₂ T₁₂)
    (k₂ : IsDefinitionalExtension j₂ T₂ T₂₃) (k₃ : IsDefinitionalExtension j₃ T₃ T₂₃)
    (M : Type w) [instM₁ : L₁.Structure M] [M ⊨ T₁] [Nonempty M] :
    ∃ (S₃ : L₃.Structure M),
      @Theory.Model L₃ M S₃ T₃ ∧
      @SyntacticInterpretation.Interprets L₃ L₁
        (composeDefinitionalInterp (definitionalInterp h₁ h₂) (definitionalInterp k₂ k₃))
        M S₃ M instM₁ _root_.id ∧
      @SyntacticInterpretation.Interprets L₁ L₃
        (composeDefinitionalInterp (definitionalInterp k₃ k₂) (definitionalInterp h₂ h₁))
        M instM₁ M S₃ _root_.id := by
  let S₂ : L₂.Structure M := translatedStructure h₂ h₁ M
  have hMT₂ : @Theory.Model L₂ M S₂ T₂ := translatedStructure_models h₂ h₁ M
  let S₃ : L₃.Structure M := translatedStructure k₃ k₂ M
  have hMT₃ : @Theory.Model L₃ M S₃ T₃ := translatedStructure_models k₃ k₂ M
  have hI₂₁ := definitionalInterp_interprets h₂ h₁ M
  have hI₃₂ := definitionalInterp_interprets k₃ k₂ M
  have hI₁₂ := definitionalInterp_interprets_rev h₁ h₂ M
  have hI₂₃ := definitionalInterp_interprets_rev k₂ k₃ M
  refine ⟨S₃, hMT₃,
    @composeDefinitionalInterp_interprets L₁ L₂ L₃ M instM₁ S₂ S₃
      (definitionalInterp h₁ h₂) (definitionalInterp k₂ k₃)
      (definitionalInterp_domFormula h₁ h₂) (definitionalInterp_domFormula k₂ k₃) hI₁₂ hI₂₃,
    @composeDefinitionalInterp_interprets L₃ L₂ L₁ M S₃ S₂ instM₁
      (definitionalInterp k₃ k₂) (definitionalInterp h₂ h₁)
      (definitionalInterp_domFormula k₃ k₂) (definitionalInterp_domFormula h₂ h₁) hI₃₂ hI₂₁⟩

/-- Transitivity of `Theory.AreDefinitionallyEquivalent`, proved directly on the disjoint sum
`L₁.sum L₃` so no intermediate language universes leak. -/
@[trans]
theorem AreDefinitionallyEquivalent.trans {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
    {L₃ : Language.{u₃, v₃}} {T₁ : L₁.Theory} {T₂ : L₂.Theory} {T₃ : L₃.Theory}
    (h₁₂ : AreDefinitionallyEquivalent T₁ T₂) (h₂₃ : AreDefinitionallyEquivalent T₂ T₃) :
    AreDefinitionallyEquivalent T₁ T₃ := by
  obtain ⟨L₁₂, ι₁, ι₂, T₁₂, h₁, h₂⟩ := h₁₂
  obtain ⟨L₂₃, j₂, j₃, T₂₃, k₂, k₃⟩ := h₂₃
  let I₁₃ := composeDefinitionalInterp (definitionalInterp h₁ h₂) (definitionalInterp k₂ k₃)
  let I₃₁ := composeDefinitionalInterp (definitionalInterp k₃ k₂) (definitionalInterp h₂ h₁)
  refine sumExtension_of_bitranslation I₁₃ I₃₁
    (composeDefinitionalInterp_domFormula _ _) (by simp [I₁₃, composeDefinitionalInterp])
    (composeDefinitionalInterp_domFormula _ _) (by simp [I₃₁, composeDefinitionalInterp])
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro n f
    rw [models_sentence_iff]
    intro M₃
    obtain ⟨S₁, _, _, hI₃₁⟩ := chain_models_and_interprets k₃ k₂ h₂ h₁ M₃
    rw [realize_existsUniqueSentence]
    intro x
    refine ⟨@Structure.funMap L₁ M₃ S₁ n f x, ?_, fun y hy ↦ ?_⟩
    · exact (hI₃₁.funFormula_iff f x _ (fun _ ↦ by simp) (by simp)).2 rfl
    · exact ((hI₃₁.funFormula_iff f x y (fun _ ↦ by simp) (by simp)).1 hy).symm
  · intro n g
    rw [models_sentence_iff]
    intro M₁
    obtain ⟨S₃, _, _, hI₃₁⟩ := chain_models_and_interprets h₁ h₂ k₂ k₃ M₁
    rw [realize_existsUniqueSentence]
    intro x
    refine ⟨@Structure.funMap L₃ M₁ S₃ n g x, ?_, fun y hy ↦ ?_⟩
    · exact (hI₃₁.funFormula_iff g x _ (fun _ ↦ by simp) (by simp)).2 rfl
    · exact ((hI₃₁.funFormula_iff g x y (fun _ ↦ by simp) (by simp)).1 hy).symm
  · intro σ hσ
    rw [models_sentence_iff]
    intro M₃
    obtain ⟨S₁, hMT₁, _, hI₁₃⟩ := chain_models_and_interprets k₃ k₂ h₂ h₁ M₃
    exact (I₁₃.realize_translateSentence_iff hI₁₃ σ).2 (hMT₁.realize_of_mem σ hσ)
  · intro τ hτ
    rw [models_sentence_iff]
    intro M₁
    obtain ⟨S₃, hMT₃, _, hI₃₁⟩ := chain_models_and_interprets h₁ h₂ k₂ k₃ M₁
    exact (I₃₁.realize_translateSentence_iff hI₃₁ τ).2 (hMT₃.realize_of_mem τ hτ)
  · intro n f
    rw [models_formula_iff]
    intro M₁ v
    obtain ⟨S₃, _, hI₁₃, hI₃₁⟩ := chain_models_and_interprets h₁ h₂ k₂ k₃ M₁
    have hvsub : v = Sum.elim (fun i ↦ v (.inl i)) (fun _ ↦ v (.inr 0)) := by
      ext u; rcases u with i | j
      · rfl
      · rw [Fin.eq_zero j]; rfl
    rw [Formula.realize_iff, hvsub, realize_funGraphFormula]
    have h1 := I₃₁.realize_translateFormula_iff hI₃₁ (I₁₃.funFormula f) false
      (v := Sum.elim (fun i ↦ v (.inl i)) (fun _ ↦ v (.inr 0))) (fun _ ↦ by simp [I₃₁])
      (xs := default) (fun i ↦ i.elim0)
    have h2 := hI₁₃.funFormula_iff f (fun i ↦ v (.inl i)) (v (.inr 0))
      (fun _ ↦ by simp) (by simp)
    rw [Function.id_comp] at h1
    exact h2.symm.trans h1.symm
  · intro n R
    rw [models_formula_iff]
    intro M₁ v
    obtain ⟨S₃, _, hI₁₃, hI₃₁⟩ := chain_models_and_interprets h₁ h₂ k₂ k₃ M₁
    rw [Formula.realize_iff, realize_relDefFormula]
    have h1 := I₃₁.realize_translateFormula_iff hI₃₁ (I₁₃.relFormula R) false
      (v := v) (fun _ ↦ by simp [I₃₁]) (xs := default) (fun i ↦ i.elim0)
    have h2 := hI₁₃.relFormula_iff R v (fun _ ↦ by simp)
    rw [Function.id_comp] at h1
    exact h2.symm.trans h1.symm
  · intro n g
    rw [models_formula_iff]
    intro M₃ v
    obtain ⟨S₁, _, hI₃₁, hI₁₃⟩ := chain_models_and_interprets k₃ k₂ h₂ h₁ M₃
    have hvsub : v = Sum.elim (fun i ↦ v (.inl i)) (fun _ ↦ v (.inr 0)) := by
      ext u; rcases u with i | j
      · rfl
      · rw [Fin.eq_zero j]; rfl
    rw [Formula.realize_iff, hvsub, realize_funGraphFormula]
    have h1 := I₁₃.realize_translateFormula_iff hI₁₃ (I₃₁.funFormula g) false
      (v := Sum.elim (fun i ↦ v (.inl i)) (fun _ ↦ v (.inr 0))) (fun _ ↦ by simp [I₁₃])
      (xs := default) (fun i ↦ i.elim0)
    have h2 := hI₃₁.funFormula_iff g (fun i ↦ v (.inl i)) (v (.inr 0))
      (fun _ ↦ by simp) (by simp)
    rw [Function.id_comp] at h1
    exact h2.symm.trans h1.symm
  · intro n S
    rw [models_formula_iff]
    intro M₃ v
    obtain ⟨S₁, _, hI₃₁, hI₁₃⟩ := chain_models_and_interprets k₃ k₂ h₂ h₁ M₃
    rw [Formula.realize_iff, realize_relDefFormula]
    have h1 := I₁₃.realize_translateFormula_iff hI₁₃ (I₃₁.relFormula S) false
      (v := v) (fun _ ↦ by simp [I₁₃]) (xs := default) (fun i ↦ i.elim0)
    have h2 := hI₃₁.relFormula_iff S v (fun _ ↦ by simp)
    rw [Function.id_comp] at h1
    exact h2.symm.trans h1.symm

end SumExtension

/-! ### 2. Semantic Invariance API -/

section EquivalenceAPI

variable {L₁ : Language.{u₁, v₁}} {L₂ : Language.{u₂, v₂}}
variable {T₁ : L₁.Theory} {T₂ : L₂.Theory}

/-- Under `AreDefinitionallyEquivalent T₁ T₂`, every function symbol `f : L₁.Functions n` admits
a common definitional extension `(L'', ι₁, ι₂, T'')` of `T₁` and `T₂` and an `L₂`-formula `φ`
explicitly defining `f` in `T''` with existence and uniqueness in `T₂`. -/
theorem AreDefinitionallyEquivalent.exists_fun_def (h : AreDefinitionallyEquivalent T₁ T₂)
    {n : ℕ} (f : L₁.Functions n) :
    ∃ (L'' : Language.{max u₁ u₂, max v₁ v₂}) (ι₁ : L₁ →ᴸ L'') (ι₂ : L₂ →ᴸ L'')
      (T'' : L''.Theory) (φ : L₂.Formula (Fin n ⊕ Fin 1)),
      IsDefinitionalExtension ι₁ T₁ T'' ∧
      IsDefinitionalExtension ι₂ T₂ T'' ∧
      (T'' ⊨ᵇ (funGraphFormula (ι₁.onFunction f)).iff (ι₂.onFormula φ)) ∧
      (T₂ ⊨ᵇ existsUniqueSentence φ) := by
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  exact ⟨L'', ι₁, ι₂, T'', chosenFunDef h₁ h₂ f, h₁, h₂, chosenFunDef_spec h₁ h₂ f⟩

/-- Under `AreDefinitionallyEquivalent T₁ T₂`, every model `M ⊨ T₂` (`[Nonempty M]`) expands
to an `L₁`-structure modeling `T₁` via an induced syntactic interpretation `L₂ → L₁`
preserving satisfaction of all formulas. -/
theorem AreDefinitionallyEquivalent.exists_translatedStructure_and_interp
    (h : AreDefinitionallyEquivalent T₁ T₂) :
    ∃ (I : L₂.SyntacticInterpretation L₁),
      I.domFormula = ⊤ ∧
      I.eqFormula = Term.var (Sum.inl 0) =' Term.var (Sum.inl 1) ∧
      (∀ {n : ℕ} (f : L₁.Functions n), T₂ ⊨ᵇ existsUniqueSentence (I.funFormula f)) ∧
      (∀ σ : L₁.Sentence, T₂ ⊨ᵇ I.translateSentence σ ↔ T₁ ⊨ᵇ σ) ∧
      (∀ (M : Type w) [L₂.Structure M] [M ⊨ T₂] [Nonempty M],
        ∃ S₁ : L₁.Structure M,
          @Theory.Model L₁ M S₁ T₁ ∧
          @SyntacticInterpretation.Interprets L₂ L₁ I M _ M S₁ _root_.id ∧
          (∀ {α : Type*} {k : ℕ} (φ : L₁.BoundedFormula α k) (v : α → M) (xs : Fin k → M),
            (I.translateFormula false φ).Realize v xs ↔
              @BoundedFormula.Realize L₁ M S₁ α k φ v xs)) := by
  obtain ⟨_, _, _, _, h₁, h₂⟩ := h
  refine ⟨definitionalInterp h₁ h₂, definitionalInterp_domFormula h₁ h₂,
    definitionalInterp_eqFormula h₁ h₂,
    fun f ↦ models_existsUnique_funFormula h₁ h₂ f,
    fun σ ↦ by rw [← translatedSentence_def]; exact models_translatedSentence_iff h₁ h₂ σ,
    fun M _ _ _ ↦ ⟨translatedStructure h₁ h₂ M,
      translatedStructure_models h₁ h₂ M,
      definitionalInterp_interprets h₁ h₂ M,
      fun φ v xs ↦ by
        rw [← translatedFormula_def]; exact realize_translatedFormula_iff h₁ h₂ M φ v xs⟩⟩

/-- Satisfaction of an `L₁`-model existence equivalence: `T₁` and `T₂` are equisatisfiable under
`AreDefinitionallyEquivalent T₁ T₂`. -/
theorem AreDefinitionallyEquivalent.isSatisfiable_iff (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsSatisfiable ↔ T₂.IsSatisfiable := by
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  rw [isSatisfiable_iff_not_provable_bot, isSatisfiable_iff_not_provable_bot,
    provable_iff_models, provable_iff_models,
    ← h₁.models_onSentence_iff ⊥, ← h₂.models_onSentence_iff ⊥]
  rfl

/-- Completeness is invariant under definitional equivalence in arbitrary signature universes. -/
theorem AreDefinitionallyEquivalent.isComplete_iff (h : AreDefinitionallyEquivalent T₁ T₂) :
    T₁.IsComplete ↔ T₂.IsComplete := by
  have hsat : T₁.IsSatisfiable ↔ T₂.IsSatisfiable := h.isSatisfiable_iff
  obtain ⟨L'', ι₁, ι₂, T'', h₁, h₂⟩ := h
  refine ⟨fun ⟨hs₁, hc₁⟩ ↦ ⟨hsat.1 hs₁, fun τ ↦ ?_⟩,
    fun ⟨hs₂, hc₂⟩ ↦ ⟨hsat.2 hs₂, fun σ ↦ ?_⟩⟩
  · rcases hc₁ (translatedSentence h₂ h₁ τ) with hpos | hneg
    · exact Or.inl ((models_translatedSentence_iff h₂ h₁ τ).1 hpos)
    · refine Or.inr ((models_translatedSentence_iff h₂ h₁ τ.not).1
        (models_sentence_iff.2 fun M₁ ↦ ?_))
      let _ : L₂.Structure M₁ := translatedStructure h₂ h₁ M₁
      have _ : @Theory.Model L₂ M₁ (translatedStructure h₂ h₁ M₁) T₂ :=
        translatedStructure_models h₂ h₁ M₁
      have h1 := realize_translatedSentence_iff h₂ h₁ M₁ τ.not
      have h2 := realize_translatedSentence_iff h₂ h₁ M₁ τ
      rw [h1]
      change ¬ @Sentence.Realize L₂ M₁ (translatedStructure h₂ h₁ M₁) τ
      rw [← h2]
      exact hneg.realize_sentence M₁
  · rcases hc₂ (translatedSentence h₁ h₂ σ) with hpos | hneg
    · exact Or.inl ((models_translatedSentence_iff h₁ h₂ σ).1 hpos)
    · refine Or.inr ((models_translatedSentence_iff h₁ h₂ σ.not).1
        (models_sentence_iff.2 fun M₂ ↦ ?_))
      let _ : L₁.Structure M₂ := translatedStructure h₁ h₂ M₂
      have _ : @Theory.Model L₁ M₂ (translatedStructure h₁ h₂ M₂) T₁ :=
        translatedStructure_models h₁ h₂ M₂
      have h1 := realize_translatedSentence_iff h₁ h₂ M₂ σ.not
      have h2 := realize_translatedSentence_iff h₁ h₂ M₂ σ
      rw [h1]
      change ¬ @Sentence.Realize L₁ M₂ (translatedStructure h₁ h₂ M₂) σ
      rw [← h2]
      exact hneg.realize_sentence M₂

end EquivalenceAPI

end Theory

end PaperLib.FirstOrder.Language
