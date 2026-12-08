module

public import PaperLib.Dynamics.OrbitEquivalence.BorelEquivalence
public import PaperLib.SetTheory.Descriptive.EOne

import PaperLib.SetTheory.Descriptive.BorelGraph

/-!
# Free and Essentially Free Countable Borel Equivalence Relations

This module develops free countable Borel equivalence relations (`Setoid.IsFreeBorel`),
essentially free equivalence relations (`Setoid.IsEssentiallyFree`), finite-index and
countable-index subrelations (`Setoid.HasFiniteIndex`, `Setoid.HasCountableIndex`), countable
disjoint sums (`Setoid.disjointSum`), and structural criteria for essential freeness:

1. **Standard Borel permanence**: `MeasureTheory.standardBorelSpace_sigma` establishes
   `StandardBorelSpace (Σ i, X i)` for countable families of standard Borel spaces.
2. **Freeness and essential freeness**: characterization of `Setoid.IsFreeBorel` across arbitrary
   group universes (`Setoid.isFreeBorel_of_action`), transfer along measurable orbit equivalences
   (`Setoid.MeasurableOrbitEquiv.isFreeBorel_iff`), Kechris's equivalence between essential
   freeness and Borel reducibility to a free CBER on a standard Borel space
   (`Setoid.isEssentiallyFree_of_borelReducible`,
   `Setoid.isEssentiallyFree_iff_exists_free_borelReducible`), and closure under Borel reducibility
   (`Setoid.BorelReducible.isEssentiallyFree`).
3. **Countable disjoint sums and index notions**: closure of `Setoid.IsCountableBorel` and
   `Setoid.IsEssentiallyFree` under countable disjoint sums via the weak direct product of the
   acting groups (`Setoid.isCountableBorel_disjointSum`, `Setoid.isEssentiallyFree_disjointSum`),
   plus `Setoid.HasFiniteIndex`, `Setoid.HasCountableIndex`, and
   `Setoid.forall_hasCountableIndex_isEssentiallyFree_iff`.
4. **Domain-authentic benchmarks**: `TauCeti.eZero` is a free non-smooth CBER
   (`TauCeti.isFreeBorel_eZero`, `TauCeti.isEssentiallyFree_eZero`), a `Fin 3` relation with
   unequal class sizes separates `Setoid.IsEssentiallyFree` from `Setoid.IsFreeBorel`, and
   `(⊥ : Setoid ℕ)` vs `(⊤ : Setoid ℕ)` separates `Setoid.HasCountableIndex` from
   `Setoid.HasFiniteIndex`.

## Main declarations

- `MeasureTheory.standardBorelSpace_sigma`: standard Borel permanence for countable unions.
- `Setoid.IsFreeBorel`, `Setoid.isFreeBorel_of_action`, `Setoid.IsFreeBorel.isCountableBorel`,
  `Setoid.isFreeBorel_bot`, `Setoid.MeasurableOrbitEquiv.isFreeBorel_iff`: free CBERs.
- `Setoid.IsEssentiallyFree`, `Setoid.isEssentiallyFree_of_borelBireducible`,
  `Setoid.IsFreeBorel.isEssentiallyFree`, `Setoid.isEssentiallyFree_of_borelReducible`,
  `Setoid.isEssentiallyFree_iff_exists_free_borelReducible`,
  `Setoid.BorelReducible.isEssentiallyFree`, `Setoid.BorelBireducible.isEssentiallyFree_iff`:
  essential freeness and reducibility equivalences.
- `Setoid.HasFiniteIndex`, `Setoid.hasFiniteIndex_iff_finite_quotient`, `Setoid.HasCountableIndex`,
  `Setoid.hasCountableIndex_bot_of_isCountableBorel`,
  `Setoid.forall_hasCountableIndex_isEssentiallyFree_iff`: finite- and countable-index
  extensions.
- `Setoid.disjointSum`, `Setoid.isCountableBorel_disjointSum`,
  `Setoid.isEssentiallyFree_disjointSum`: countable disjoint sums and essential-freeness closure.
- `TauCeti.isFreeBorel_eZero`, `TauCeti.isEssentiallyFree_eZero`: non-smooth free CBER witnesses.
-/

@[expose] public section

open Descriptive Function MeasureTheory Set

namespace MeasureTheory

private lemma measurable_sigmaMk {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (i : ι) : Measurable (Sigma.mk i : X i → Σ j, X j) :=
  Measurable.of_le_map (iInf_le _ i)

private lemma measurable_fun_sigma {ι Y : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] [MeasurableSpace Y] {f : (Σ i, X i) → Y}
    (hf : ∀ i : ι, Measurable fun x : X i ↦ f ⟨i, x⟩) : Measurable f :=
  Measurable.of_comap_le (le_iInf fun i ↦ MeasurableSpace.comap_le_iff_le_map.2 (hf i))

private lemma measurableSet_sigma_image_mk {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (i : ι) {s : Set (X i)} (hs : MeasurableSet s) :
    MeasurableSet (Sigma.mk i '' s : Set (Σ j, X j)) := by
  classical
  refine MeasurableSpace.measurableSet_iInf.2 fun j ↦ ?_
  change MeasurableSet (Sigma.mk j ⁻¹' (Sigma.mk i '' s))
  by_cases hji : j = i
  · subst hji
    rwa [sigma_mk_injective.preimage_image]
  · have hemp : Sigma.mk j ⁻¹' (Sigma.mk i '' s) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false]
      rintro ⟨y, _, hy⟩
      exact hji (congrArg Sigma.fst hy).symm
    rw [hemp]
    exact MeasurableSet.empty

/-- A countable disjoint union `Σ i : ι, X i` of standard Borel spaces is a standard Borel
space. -/
theorem standardBorelSpace_sigma {ι : Type*} [Countable ι] (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)] :
    StandardBorelSpace (Σ i, X i) := by
  obtain ⟨e, he⟩ := exists_injective_nat ι
  let Φ : (Σ i, X i) → ℕ × ℝ := fun p ↦ (e p.1, embeddingReal (X p.1) p.2)
  have hΦ_inj : Injective Φ := by
    rintro ⟨i₁, x₁⟩ ⟨i₂, x₂⟩ h
    obtain ⟨hi, hx⟩ := Prod.ext_iff.mp h
    obtain rfl : i₁ = i₂ := he hi
    exact congrArg (Sigma.mk i₁) ((measurableEmbedding_embeddingReal (X i₁)).injective hx)
  have hΦ_meas : Measurable Φ :=
    measurable_fun_sigma fun i ↦
      (measurable_const : Measurable fun _ : X i ↦ e i).prodMk (measurable_embeddingReal (X i))
  have hΦ_emb : MeasurableEmbedding Φ := by
    refine ⟨hΦ_inj, hΦ_meas, fun s hs ↦ ?_⟩
    have hunion : s = ⋃ i : ι, Sigma.mk i '' (Sigma.mk i ⁻¹' s) := by
      ext ⟨i, x⟩
      simp only [Set.mem_iUnion, Set.mem_image, Set.mem_preimage]
      refine ⟨fun h ↦ ⟨i, x, h, rfl⟩, ?_⟩
      rintro ⟨j, y, hy, hyx⟩
      cases hyx
      exact hy
    rw [hunion, Set.image_iUnion]
    refine MeasurableSet.iUnion fun i ↦ ?_
    have himg : Φ '' (Sigma.mk i '' (Sigma.mk i ⁻¹' s)) =
        ({e i} : Set ℕ) ×ˢ (embeddingReal (X i) '' (Sigma.mk i ⁻¹' s)) := by
      ext ⟨n, r⟩
      simp only [Set.mem_image, Set.mem_prod, Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro ⟨⟨j, y⟩, ⟨x, hx, hmk⟩, hΦ⟩
        cases hmk
        obtain ⟨hn, hr⟩ := Prod.ext_iff.mp hΦ
        exact ⟨hn.symm, x, hx, hr⟩
      · rintro ⟨rfl, x, hx, rfl⟩
        exact ⟨⟨i, x⟩, ⟨x, hx, rfl⟩, rfl⟩
    rw [himg]
    exact (measurableSet_singleton (e i)).prod
      ((measurableEmbedding_embeddingReal (X i)).measurableSet_image.2
        ((measurable_sigmaMk i) hs))
  exact hΦ_emb.standardBorel

private lemma standardBorelSpace_of_countable_discrete {α : Type*} [MeasurableSpace α]
    [Countable α] [DiscreteMeasurableSpace α] : StandardBorelSpace α := by
  obtain ⟨e, he⟩ := exists_injective_nat α
  have hemb : MeasurableEmbedding e :=
    ⟨he, measurable_of_countable e, fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _⟩
  exact hemb.standardBorel

end MeasureTheory

namespace Setoid

section FreeAndEssentiallyFree

/-- A setoid `E` on a measurable space `X` is a **free Borel** equivalence relation if it equals
the orbit equivalence relation of a free measurable action (`IsCancelSMul Γ X`) of a countable
group `Γ`. -/
def IsFreeBorel {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MulAction Γ X) (_ : MeasurableConstSMul Γ X),
    IsCancelSMul Γ X ∧ E = MulAction.orbitRel Γ X

/-- Unfolding characterization of `Setoid.IsFreeBorel`. -/
theorem isFreeBorel_def {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsFreeBorel =
      ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MulAction Γ X)
        (_ : MeasurableConstSMul Γ X), IsCancelSMul Γ X ∧ E = MulAction.orbitRel Γ X :=
  rfl

/-- Logical equivalence characterization of `Setoid.IsFreeBorel`. -/
theorem isFreeBorel_iff {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsFreeBorel ↔
      ∃ (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MulAction Γ X)
        (_ : MeasurableConstSMul Γ X), IsCancelSMul Γ X ∧ E = MulAction.orbitRel Γ X :=
  Iff.rfl

/-- A free Borel equivalence relation induced by a countable group action in any universe satisfies
`Setoid.IsFreeBorel`. -/
theorem isFreeBorel_of_action {X : Type*} {Γ : Type*} [MeasurableSpace X]
    [Group Γ] [Countable Γ] [MulAction Γ X] [MeasurableConstSMul Γ X] [IsCancelSMul Γ X]
    {E : Setoid X} (hE : E = MulAction.orbitRel Γ X) : E.IsFreeBorel := by
  obtain ⟨enat, henat⟩ := exists_injective_nat Γ
  have hsmall : Small.{0} Γ := small_of_injective henat
  let Γ₀ : Type := Shrink.{0} Γ
  let e : Γ₀ ≃ Γ := (equivShrink Γ).symm
  let instGrp : Group Γ₀ := e.group
  have instCnt : Countable Γ₀ := Function.Injective.countable e.injective
  let instAct : MulAction Γ₀ X :=
    { smul := fun a x ↦ e a • x
      one_smul := fun x ↦ by
        change e (1 : Γ₀) • x = x
        rw [Equiv.one_def, e.apply_symm_apply, one_smul]
      mul_smul := fun a b x ↦ by
        change e (a * b) • x = e a • (e b • x)
        rw [Equiv.mul_def, e.apply_symm_apply, mul_smul] }
  have instMC : MeasurableConstSMul Γ₀ X :=
    { measurable_const_smul := fun a ↦ measurable_const_smul (e a) }
  have hcancel : IsCancelSMul Γ₀ X :=
    ⟨fun {a b x} h ↦ e.injective (IsCancelSMul.right_cancel' (e a) (e b) x h)⟩
  refine ⟨Γ₀, instGrp, instCnt, instAct, instMC, hcancel, ?_⟩
  rw [hE]
  ext x y
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨e.symm g, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨e a, ha⟩⟩
  change e (e.symm g) • y = x
  rwa [e.apply_symm_apply]

/-- On a space with measurable diagonal, every free Borel equivalence relation is countable
Borel. -/
theorem IsFreeBorel.isCountableBorel {X : Type*} [MeasurableSpace X] [MeasurableEq X]
    {E : Setoid X} (hE : E.IsFreeBorel) : E.IsCountableBorel := by
  rcases hE with ⟨Γ, instGrp, instCnt, instAct, instMC, _, rfl⟩
  exact instIsCountableBorelOrbitRel

/-- Equality `⊥ : Setoid X` on any measurable space `X` is a free Borel equivalence relation,
induced by the trivial group `PUnit`. -/
theorem isFreeBorel_bot (X : Type*) [MeasurableSpace X] : (⊥ : Setoid X).IsFreeBorel := by
  let instAct : MulAction (PUnit : Type 0) X :=
    { smul := fun _ x ↦ x
      one_smul := fun _ ↦ rfl
      mul_smul := fun _ _ _ ↦ rfl }
  have instMC : MeasurableConstSMul (PUnit : Type 0) X := ⟨fun _ ↦ measurable_id⟩
  have hcancel : IsCancelSMul (PUnit : Type 0) X := ⟨fun {_ _ _} _ ↦ Subsingleton.elim _ _⟩
  refine isFreeBorel_of_action (Γ := (PUnit : Type 0)) ?_
  ext x y
  simp [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, eq_comm]

private lemma isFreeBorel_of_measurableOrbitEquiv {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] {R : Setoid A} {S : Setoid B} (Ψ : MeasurableOrbitEquiv R S)
    (hR : R.IsFreeBorel) : S.IsFreeBorel := by
  rcases hR with ⟨Γ, instGrp, instCnt, instAct, instMC, instCanc, rfl⟩
  let instActB : MulAction Γ B :=
    { smul := fun γ b ↦ Ψ (γ • Ψ.symm b)
      one_smul := fun b ↦ by
        change Ψ ((1 : Γ) • Ψ.symm b) = b
        rw [one_smul, Ψ.apply_symm_apply]
      mul_smul := fun γ₁ γ₂ b ↦ by
        change Ψ ((γ₁ * γ₂) • Ψ.symm b) = Ψ (γ₁ • Ψ.symm (Ψ (γ₂ • Ψ.symm b)))
        rw [Ψ.symm_apply_apply, mul_smul] }
  have instMCB : MeasurableConstSMul Γ B :=
    ⟨fun γ ↦ Ψ.toMeasurableEquiv.measurable.comp
      ((measurable_const_smul γ).comp Ψ.toMeasurableEquiv.symm.measurable)⟩
  have hcancel : IsCancelSMul Γ B :=
    ⟨fun {γ₁ γ₂ b} (h : Ψ (γ₁ • Ψ.symm b) = Ψ (γ₂ • Ψ.symm b)) ↦
      IsCancelSMul.right_cancel' γ₁ γ₂ (Ψ.symm b) (Ψ.toMeasurableEquiv.injective h)⟩
  refine isFreeBorel_of_action (Γ := Γ) ?_
  ext b₁ b₂
  rw [Ψ.symm.rel_iff']
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff,
    MeasurableOrbitEquiv.symm_toMeasurableEquiv, MeasurableOrbitEquiv.coe_toMeasurableEquiv_symm]
  refine ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, ?_⟩, fun ⟨γ, hγ⟩ ↦ ⟨γ, ?_⟩⟩
  · change Ψ (γ • Ψ.symm b₂) = b₁
    rw [hγ, Ψ.apply_symm_apply]
  · have hact : Ψ (γ • Ψ.symm b₂) = b₁ := hγ
    have hb := congrArg Ψ.symm hact
    rwa [Ψ.symm_apply_apply] at hb

/-- A measurable orbit equivalence transfers `Setoid.IsFreeBorel`. -/
theorem MeasurableOrbitEquiv.isFreeBorel_iff {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (Φ : MeasurableOrbitEquiv E F) :
    E.IsFreeBorel ↔ F.IsFreeBorel :=
  ⟨isFreeBorel_of_measurableOrbitEquiv Φ, isFreeBorel_of_measurableOrbitEquiv Φ.symm⟩

/-- An equivalence relation `E` on a measurable space `X` is **essentially free** if it is Borel
bireducible with a free countable Borel equivalence relation on some standard Borel space `Y`. -/
def IsEssentiallyFree {X : Type*} [MeasurableSpace X] (E : Setoid X) : Prop :=
  ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
    Q.IsFreeBorel ∧ E.BorelBireducible Q

/-- Unfolding characterization of `Setoid.IsEssentiallyFree`. -/
theorem isEssentiallyFree_def {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsEssentiallyFree =
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
        Q.IsFreeBorel ∧ E.BorelBireducible Q :=
  rfl

/-- Logical equivalence characterization of `Setoid.IsEssentiallyFree`. -/
theorem isEssentiallyFree_iff {X : Type*} [MeasurableSpace X] (E : Setoid X) :
    E.IsEssentiallyFree ↔
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
        Q.IsFreeBorel ∧ E.BorelBireducible Q :=
  Iff.rfl

/-- An equivalence relation Borel bireducible with a free Borel equivalence relation on a standard
Borel space in any universe is essentially free. -/
theorem isEssentiallyFree_of_borelBireducible {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] [StandardBorelSpace Y] {E : Setoid X} {Q : Setoid Y}
    (hQ : Q.IsFreeBorel) (hEQ : E.BorelBireducible Q) : E.IsEssentiallyFree := by
  classical
  let R : Set ℝ := Set.range (embeddingReal Y)
  have hR_meas : MeasurableSet R := (measurableEmbedding_embeddingReal Y).measurableSet_range
  have instStdR : StandardBorelSpace R := hR_meas.standardBorel
  let e0 : Y ≃ R :=
    { toFun := fun y ↦ ⟨embeddingReal Y y, Set.mem_range_self y⟩
      invFun := fun r ↦ Classical.choose r.2
      left_inv := fun y ↦ (measurableEmbedding_embeddingReal Y).injective
        (Classical.choose_spec (Set.mem_range_self y))
      right_inv := fun r ↦ Subtype.ext (Classical.choose_spec r.2) }
  have he0_symm : Measurable e0.symm := fun s hs ↦ by
    have hpre : e0.symm ⁻¹' s = Subtype.val ⁻¹' (embeddingReal Y '' s) := by
      ext r
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · intro hr
        exact ⟨e0.symm r, hr, congrArg Subtype.val (e0.apply_symm_apply r)⟩
      · rintro ⟨y, hy, hyr⟩
        have heq : e0.symm r = y := e0.symm_apply_eq.mpr (Subtype.ext hyr.symm)
        rwa [heq]
    rw [hpre]
    exact ((measurableEmbedding_embeddingReal Y).measurableSet_image.2 hs).preimage
      measurable_subtype_coe
  let e : Y ≃ᵐ R := ⟨e0, (measurable_embeddingReal Y).subtype_mk, he0_symm⟩
  let Q₀ : Setoid R := Q.comap e.symm
  let Φ : MeasurableOrbitEquiv Q Q₀ := ⟨e, fun y₁ y₂ ↦ by
    change Q y₁ y₂ ↔ Q (e.symm (e y₁)) (e.symm (e y₂))
    rw [e.symm_apply_apply, e.symm_apply_apply]⟩
  have hQ₀ : Q₀.IsFreeBorel := Φ.isFreeBorel_iff.mp hQ
  have hQQ₀ : Q.BorelBireducible Q₀ := borelBireducible_iff.mpr
    ⟨borelReducible_iff.mpr ⟨e, e.measurable, fun _ _ ↦ Φ.rel_iff' _ _⟩,
      borelReducible_iff.mpr ⟨e.symm, e.symm.measurable, fun _ _ ↦ Φ.symm.rel_iff' _ _⟩⟩
  exact ⟨R, inferInstance, instStdR, Q₀, hQ₀, hEQ.trans hQQ₀⟩

/-- Every free Borel equivalence relation on a standard Borel space is essentially free. -/
theorem IsFreeBorel.isEssentiallyFree {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    {E : Setoid X} (hE : E.IsFreeBorel) : E.IsEssentiallyFree :=
  isEssentiallyFree_of_borelBireducible hE .rfl

/-- Equality on any standard Borel space is essentially free. -/
theorem isEssentiallyFree_bot (X : Type*) [MeasurableSpace X] [StandardBorelSpace X] :
    (⊥ : Setoid X).IsEssentiallyFree :=
  (isFreeBorel_bot X).isEssentiallyFree

/-- An equivalence relation Borel bireducible with an essentially free equivalence relation is
essentially free. -/
theorem BorelBireducible.isEssentiallyFree {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {E : Setoid X} {F : Setoid Y} (hEF : E.BorelBireducible F) (hF : F.IsEssentiallyFree) :
    E.IsEssentiallyFree := by
  rcases hF with ⟨Z, _, _, Q, hQ, hFQ⟩
  exact ⟨Z, inferInstance, inferInstance, Q, hQ, hEF.trans hFQ⟩

/-- Borel bireducible equivalence relations are simultaneously essentially free. -/
theorem BorelBireducible.isEssentiallyFree_iff {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {E : Setoid X} {F : Setoid Y} (hEF : E.BorelBireducible F) :
    E.IsEssentiallyFree ↔ F.IsEssentiallyFree :=
  ⟨hEF.symm.isEssentiallyFree, hEF.isEssentiallyFree⟩

/-- **Kechris's criterion for essential freeness**: a countable Borel equivalence relation on a
standard Borel space that is Borel reducible to a free Borel equivalence relation on a standard
Borel space is essentially free (i.e., Borel bireducible with one). -/
theorem isEssentiallyFree_of_borelReducible {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    {E : Setoid X} (hE : E.IsCountableBorel) {Q : Setoid Y} (hQ : Q.IsFreeBorel)
    (hred : E.BorelReducible Q) : E.IsEssentiallyFree := by
  by_cases hne : Nonempty X
  · obtain ⟨f, hf_meas, hf_red⟩ := borelReducible_iff.mp hred
    rcases hQ with ⟨Γ, instGrp, instCnt, instAct, instMC, instCanc, rfl⟩
    let Q₀ : Setoid Y := MulAction.orbitRel Γ Y
    have hQ₀_cber : Q₀.IsCountableBorel := instIsCountableBorelOrbitRel
    have hf_cnt : ∀ y : Y, (Set.univ ∩ f ⁻¹' {y}).Countable := fun y ↦ by
      by_cases hy : (f ⁻¹' {y}).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hy
        refine (hE.countable_equivClass x₀).mono fun x hx ↦ ?_
        have hfx : Q₀ (f x₀) (f x) := by
          rw [Set.univ_inter, Set.mem_preimage, Set.mem_singleton_iff] at hx
          rw [hx₀, hx]
        exact (hf_red x₀ x).2 hfx
      · rw [Set.univ_inter, Set.not_nonempty_iff_eq_empty.mp hy]
        exact Set.countable_empty
    have himg_meas : MeasurableSet (f '' Set.univ) :=
      hf_meas.measurableSet_image_of_countable_preimage MeasurableSet.univ hf_cnt
    let S : Set Y := ⋃ γ : Γ, (fun y : Y ↦ γ • y) '' (f '' Set.univ)
    have hS_meas : MeasurableSet S := by
      refine MeasurableSet.iUnion fun γ ↦ ?_
      have heq : (fun y : Y ↦ γ • y) '' (f '' Set.univ) =
          (fun y : Y ↦ γ⁻¹ • y) ⁻¹' (f '' Set.univ) := by
        ext y
        simp only [Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨z, hz, hy⟩ ↦ by simpa [← hy] using hz,
          fun hy ↦ ⟨γ⁻¹ • y, hy, smul_inv_smul γ y⟩⟩
      rw [heq]
      exact himg_meas.preimage (measurable_const_smul γ⁻¹)
    have instStdS : StandardBorelSpace S := hS_meas.standardBorel
    have hS_inv : ∀ (γ : Γ) (y : Y), y ∈ S → γ • y ∈ S := fun γ y hy ↦ by
      rw [Set.mem_iUnion] at hy ⊢
      obtain ⟨γ', z, hz, rfl⟩ := hy
      exact ⟨γ * γ', z, hz, by simp [mul_smul]⟩
    let instActS : MulAction Γ S :=
      { smul := fun γ s ↦ ⟨γ • s.1, hS_inv γ s.1 s.2⟩
        one_smul := fun s ↦ Subtype.ext (one_smul Γ s.1)
        mul_smul := fun γ₁ γ₂ s ↦ Subtype.ext (mul_smul γ₁ γ₂ s.1) }
    have instMCS : MeasurableConstSMul Γ S :=
      ⟨fun γ ↦ ((measurable_const_smul γ).comp measurable_subtype_coe).subtype_mk⟩
    have hcancel_S : IsCancelSMul Γ S :=
      ⟨fun {γ₁ γ₂ s} h ↦ IsCancelSMul.right_cancel' γ₁ γ₂ s.1 (congrArg Subtype.val h)⟩
    let QS : Setoid S := MulAction.orbitRel Γ S
    have hQS_free : QS.IsFreeBorel := isFreeBorel_of_action (Γ := Γ) rfl
    have hS_rel : ∀ s₁ s₂ : S, QS s₁ s₂ ↔ Q₀ s₁.1 s₂.1 := fun s₁ s₂ ↦ by
      simp only [QS, Q₀, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
      exact ⟨fun ⟨γ, hγ⟩ ↦ ⟨γ, congrArg Subtype.val hγ⟩,
        fun ⟨γ, hγ⟩ ↦ ⟨γ, Subtype.ext hγ⟩⟩
    have hfS_mem : ∀ x : X, f x ∈ S := fun x ↦
      Set.mem_iUnion.mpr ⟨1, f x, ⟨x, Set.mem_univ x, rfl⟩, one_smul Γ (f x)⟩
    let fS : X → S := fun x ↦ ⟨f x, hfS_mem x⟩
    have hfS_meas : Measurable fS := hf_meas.subtype_mk
    have hE_to_QS : E.BorelReducible QS := borelReducible_iff.mpr
      ⟨fS, hfS_meas, fun x₁ x₂ ↦ (hf_red x₁ x₂).trans (hS_rel (fS x₁) (fS x₂)).symm⟩
    let G : Set (S × X) := {p : S × X | Q₀ p.1.1 (f p.2)}
    have hG_meas : MeasurableSet G :=
      hQ₀_cber.measurableSet_graph.preimage
        ((measurable_subtype_coe.comp measurable_fst).prodMk (hf_meas.comp measurable_snd))
    have hG_cnt : ∀ s : S, (verticalSection G s).Countable := fun s ↦ by
      by_cases hsec : (verticalSection G s).Nonempty
      · obtain ⟨x₀, hx₀⟩ := hsec
        refine (hE.countable_equivClass x₀).mono fun x hx ↦ ?_
        exact (hf_red x₀ x).2 (Q₀.trans (Q₀.symm hx₀) hx)
      · rw [Set.not_nonempty_iff_eq_empty.mp hsec]
        exact Set.countable_empty
    obtain ⟨P, hP_meas, hP_sec, hP_union⟩ :=
      hG_meas.exists_countable_encard_verticalSection_le_one hG_cnt
    let hfun : S → X := countableUnionSelector P
    have hh_meas : Measurable hfun :=
      measurable_countableUnionSelector hP_meas (M := fun _ ↦ 1) hP_sec
    have hG_cov : ∀ s : S, s ∈ Prod.fst '' (⋃ n : ℕ, P n) := fun s ↦ by
      have hs : s.1 ∈ S := s.2
      rw [Set.mem_iUnion] at hs
      obtain ⟨γ, _, ⟨x, -, rfl⟩, hy⟩ := hs
      refine ⟨(s, x), ?_, rfl⟩
      rw [hP_union]
      exact ⟨γ, hy⟩
    have hG_rel : ∀ s : S, Q₀ s.1 (f (hfun s)) := fun s ↦ by
      have hmem := mem_iUnion_countableUnionSelector
        (fun n s' ↦ Set.finite_of_encard_le_coe (hP_sec n s')) (hG_cov s)
      rw [hP_union] at hmem
      exact hmem
    have hQS_to_E : QS.BorelReducible E := by
      refine borelReducible_iff.mpr ⟨hfun, hh_meas, fun s₁ s₂ ↦ ?_⟩
      rw [hS_rel s₁ s₂]
      refine ⟨fun hs ↦ ?_, fun he ↦ ?_⟩
      · exact (hf_red (hfun s₁) (hfun s₂)).2
          (Q₀.trans (Q₀.symm (hG_rel s₁)) (Q₀.trans hs (hG_rel s₂)))
      · exact Q₀.trans (hG_rel s₁) (Q₀.trans ((hf_red _ _).1 he) (Q₀.symm (hG_rel s₂)))
    exact isEssentiallyFree_of_borelBireducible hQS_free
      (borelBireducible_iff.mpr ⟨hE_to_QS, hQS_to_E⟩)
  · have hemp : IsEmpty X := not_nonempty_iff.mp hne
    have hbot : (⊥ : Setoid Empty).IsFreeBorel := isFreeBorel_bot Empty
    have hbirel : E.BorelBireducible (⊥ : Setoid Empty) := borelBireducible_iff.mpr
      ⟨borelReducible_iff.mpr ⟨fun x ↦ hemp.elim x, measurable_of_countable _,
          fun x _ ↦ hemp.elim x⟩,
        borelReducible_iff.mpr ⟨fun e ↦ e.elim, measurable_of_countable _, fun e _ ↦ e.elim⟩⟩
    exact isEssentiallyFree_of_borelBireducible hbot hbirel

/-- A countable Borel equivalence relation on a standard Borel space is essentially free if and
only if it is Borel reducible to a free Borel equivalence relation on a standard Borel space. -/
theorem isEssentiallyFree_iff_exists_free_borelReducible {X : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] {E : Setoid X} (hE : E.IsCountableBorel) :
    E.IsEssentiallyFree ↔
      ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y) (Q : Setoid Y),
        Q.IsFreeBorel ∧ E.BorelReducible Q :=
  ⟨fun ⟨Y, mY, sY, Q, hQ, hEQ⟩ ↦ ⟨Y, mY, sY, Q, hQ, (borelBireducible_iff.mp hEQ).1⟩,
    fun ⟨_, _, _, _, hQ, hred⟩ ↦ isEssentiallyFree_of_borelReducible hE hQ hred⟩

/-- **Closure of essential freeness under Borel reducibility**: if `E` is a countable Borel
equivalence relation on a standard Borel space and `E` is Borel reducible to an essentially free
equivalence relation `F`, then `E` is essentially free. -/
theorem BorelReducible.isEssentiallyFree {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace Y] {E : Setoid X} (hE : E.IsCountableBorel) {F : Setoid Y}
    (hred : E.BorelReducible F) (hF : F.IsEssentiallyFree) : E.IsEssentiallyFree := by
  rcases hF with ⟨Z, _, _, Q, hQ, hFQ⟩
  exact isEssentiallyFree_of_borelReducible hE hQ (hred.trans (borelBireducible_iff.mp hFQ).1)

end FreeAndEssentiallyFree

section IndexAndDisjointSums

/-- A subrelation `E ≤ F` has **finite index** in `F` if every `F`-class is a union of finitely
many `E`-classes; no uniform finite bound is required. -/
def HasFiniteIndex {X : Type*} (E F : Setoid X) : Prop :=
  E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite

/-- Unfolding characterization of `Setoid.HasFiniteIndex`. -/
theorem hasFiniteIndex_def {X : Type*} (E F : Setoid X) :
    E.HasFiniteIndex F = (E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite) :=
  rfl

/-- Logical equivalence characterization of `Setoid.HasFiniteIndex`. -/
theorem hasFiniteIndex_iff {X : Type*} (E F : Setoid X) :
    E.HasFiniteIndex F ↔ E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite :=
  Iff.rfl

/-- Subrelation witness extracted from `Setoid.HasFiniteIndex`. -/
theorem HasFiniteIndex.le {X : Type*} {E F : Setoid X} (h : E.HasFiniteIndex F) : E ≤ F := h.1

/-- Finiteness of the set of `E`-classes inside `[x]_F` extracted from `Setoid.HasFiniteIndex`. -/
theorem HasFiniteIndex.finite_classes {X : Type*} {E F : Setoid X} (h : E.HasFiniteIndex F)
    (x : X) : {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Finite :=
  h.2 x

/-- Characterization of `Setoid.HasFiniteIndex` in terms of `Finite` quotients of each
`F`-equivalence class modulo `E`. -/
theorem hasFiniteIndex_iff_finite_quotient {X : Type*} (E F : Setoid X) :
    E.HasFiniteIndex F ↔
      E ≤ F ∧ ∀ x : X, Finite (Quotient (E.comap (Subtype.val : {y : X | F x y} → X))) := by
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ ?_
  let qmap : Quotient (E.comap (Subtype.val : {y : X | F x y} → X)) →
      {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q} :=
    Quotient.lift (fun y ↦ ⟨⟦y.1⟧, y.1, y.2, rfl⟩) fun _ _ h ↦ Subtype.ext (Quotient.sound h)
  have hbij : Function.Bijective qmap := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨q, y, hy, hq⟩ ↦ ⟨⟦⟨y, hy⟩⟧, Subtype.ext hq⟩⟩
    induction a using Quotient.ind
    induction b using Quotient.ind
    exact Quotient.sound (Quotient.exact (s := E) (Subtype.mk.inj hab))
  rw [← Set.finite_coe_iff]
  exact ⟨fun hfin ↦ Finite.of_equiv _ (Equiv.ofBijective qmap hbij).symm,
    fun hfin ↦ Finite.of_equiv _ (Equiv.ofBijective qmap hbij)⟩

/-- A subrelation `E ≤ F` has **countable index** in `F` if every `F`-class contains at most
countably many `E`-classes. -/
def HasCountableIndex {X : Type*} (E F : Setoid X) : Prop :=
  E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Countable

/-- Unfolding characterization of `Setoid.HasCountableIndex`. -/
theorem hasCountableIndex_def {X : Type*} (E F : Setoid X) :
    E.HasCountableIndex F =
      (E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Countable) :=
  rfl

/-- Logical equivalence characterization of `Setoid.HasCountableIndex`. -/
theorem hasCountableIndex_iff {X : Type*} (E F : Setoid X) :
    E.HasCountableIndex F ↔
      E ≤ F ∧ ∀ x : X, {q : Quotient E | ∃ y : X, F x y ∧ ⟦y⟧ = q}.Countable :=
  Iff.rfl

/-- Every finite-index extension has countable index. -/
theorem HasFiniteIndex.hasCountableIndex {X : Type*} {E F : Setoid X} (h : E.HasFiniteIndex F) :
    E.HasCountableIndex F :=
  ⟨h.1, fun x ↦ (h.2 x).countable⟩

/-- For any equivalence relation `F` with countable classes (in particular, any CBER), the
equality relation `⊥` has countable index in `F`. -/
theorem hasCountableIndex_bot_of_isCountableBorel {X : Type*} [MeasurableSpace X]
    {F : Setoid X} (hF : F.IsCountableBorel) : (⊥ : Setoid X).HasCountableIndex F := by
  refine ⟨bot_le, fun x ↦ ?_⟩
  refine ((hF.countable_equivClass x).image (Quotient.mk (⊥ : Setoid X))).mono ?_
  rintro q ⟨y, hy, rfl⟩
  exact ⟨y, hy, rfl⟩

/-- On any standard Borel space `X`, essential freeness is preserved by all countable-index CBER
extensions iff every countable Borel equivalence relation on `X` is essentially free. -/
theorem forall_hasCountableIndex_isEssentiallyFree_iff (X : Type*) [MeasurableSpace X]
    [StandardBorelSpace X] :
    (∀ E F : Setoid X, E.IsCountableBorel → F.IsCountableBorel →
        E.IsEssentiallyFree → E.HasCountableIndex F → F.IsEssentiallyFree) ↔
      (∀ F : Setoid X, F.IsCountableBorel → F.IsEssentiallyFree) :=
  ⟨fun h F hF ↦ h ⊥ F (isFreeBorel_bot X).isCountableBorel hF (isEssentiallyFree_bot X)
    (hasCountableIndex_bot_of_isCountableBorel hF), fun h _ F _ hF _ _ ↦ h F hF⟩

/-- The disjoint sum `⨁ i, E i` of a family of equivalence relations `(E i)` on `(X i)` over the
sigma type `Σ i, X i`. -/
def disjointSum {ι : Type*} (X : ι → Type*) (E : ∀ i, Setoid (X i)) : Setoid (Σ i, X i) where
  r a b := ∃ h : a.1 = b.1, E b.1 (h ▸ a.2) b.2
  iseqv :=
    { refl := fun a ↦ ⟨rfl, (E a.1).refl a.2⟩
      symm := fun {a b} ⟨h, hxy⟩ ↦ by
        rcases a with ⟨i, x⟩
        rcases b with ⟨j, y⟩
        dsimp only at h hxy
        subst h
        exact ⟨rfl, (E i).symm hxy⟩
      trans := fun {a b c} ⟨h₁, hxy⟩ ⟨h₂, hyz⟩ ↦ by
        rcases a with ⟨i, x⟩
        rcases b with ⟨j, y⟩
        rcases c with ⟨k, z⟩
        dsimp only at h₁ h₂ hxy hyz
        subst h₁
        subst h₂
        exact ⟨rfl, (E i).trans hxy hyz⟩ }

/-- Definitional characterization of `Setoid.disjointSum`. -/
theorem disjointSum_def {ι : Type*} (X : ι → Type*) (E : ∀ i, Setoid (X i))
    (a b : Σ i, X i) :
    disjointSum X E a b = ∃ h : a.1 = b.1, E b.1 (h ▸ a.2) b.2 :=
  rfl

/-- Relation characterization of `Setoid.disjointSum`. -/
@[simp, grind =]
theorem disjointSum_rel {ι : Type*} {X : ι → Type*} (E : ∀ i, Setoid (X i))
    (a b : Σ i, X i) :
    disjointSum X E a b ↔ ∃ h : a.1 = b.1, E b.1 (h ▸ a.2) b.2 :=
  Iff.rfl

/-- Relating constructors in `Setoid.disjointSum` inside the same summand. -/
theorem disjointSum_mk_mk {ι : Type*} {X : ι → Type*} (E : ∀ i, Setoid (X i))
    (i : ι) (x y : X i) :
    disjointSum X E ⟨i, x⟩ ⟨i, y⟩ ↔ E i x y :=
  ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨rfl, h⟩⟩

/-- A countable disjoint sum of countable Borel equivalence relations is countable Borel. -/
theorem isCountableBorel_disjointSum {ι : Type*} [Countable ι] (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] {E : ∀ i, Setoid (X i)} (hE : ∀ i, (E i).IsCountableBorel) :
    (disjointSum X E).IsCountableBorel := by
  refine ⟨?_, ?_⟩
  · have hgraph : {p : (Σ i, X i) × (Σ i, X i) | disjointSum X E p.1 p.2} =
        ⋃ i : ι, Prod.map (Sigma.mk i) (Sigma.mk i) ''
          {q : X i × X i | E i q.1 q.2} := by
      ext ⟨⟨i, x⟩, ⟨j, y⟩⟩
      simp only [Set.mem_ofPred_eq, disjointSum_rel, Set.mem_iUnion, Set.mem_image, Prod.exists,
        Prod.map_apply, Prod.mk.injEq]
      constructor
      · rintro ⟨h, hxy⟩
        subst h
        exact ⟨i, x, y, hxy, rfl, rfl⟩
      · rintro ⟨k, x', y', hxy, hx, hy⟩
        cases hx
        cases hy
        exact ⟨rfl, hxy⟩
    rw [hgraph]
    refine MeasurableSet.iUnion fun i ↦ ?_
    have hsig : MeasurableEmbedding (Sigma.mk i : X i → Σ j, X j) :=
      ⟨sigma_mk_injective, MeasureTheory.measurable_sigmaMk i,
        fun _ hs ↦ MeasureTheory.measurableSet_sigma_image_mk i hs⟩
    exact (hsig.prodMap hsig).measurableSet_image.2 (hE i).measurableSet_graph
  · rintro ⟨i, x⟩
    refine (((hE i).countable_equivClass x).image (Sigma.mk i)).mono ?_
    rintro ⟨j, y⟩ hrel
    obtain rfl : i = j := hrel.1
    exact ⟨y, (disjointSum_mk_mk E i x y).mp hrel, rfl⟩

@[ext]
private structure WeakDirectProd {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] where
  toFun : ∀ i : ι, Γ i
  finite_support : {i : ι | toFun i ≠ 1}.Finite

private instance {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] : Group (WeakDirectProd Γ) where
  mul a b := ⟨fun i ↦ a.toFun i * b.toFun i,
    (a.finite_support.union b.finite_support).subset fun i hi ↦ by
      by_contra h
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
      exact hi (by simp [h.1, h.2])⟩
  mul_assoc a b c := by ext i; exact mul_assoc _ _ _
  one := ⟨fun _ ↦ 1, by simp⟩
  one_mul a := by ext i; exact one_mul _
  mul_one a := by ext i; exact mul_one _
  inv a := ⟨fun i ↦ (a.toFun i)⁻¹, by simpa [inv_eq_one] using a.finite_support⟩
  inv_mul_cancel a := by ext i; exact inv_mul_cancel _

private lemma weakDirectProd_one_toFun {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] (i : ι) :
    (1 : WeakDirectProd Γ).toFun i = 1 := rfl

private lemma weakDirectProd_mul_toFun {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)]
    (a b : WeakDirectProd Γ) (i : ι) :
    (a * b).toFun i = a.toFun i * b.toFun i := rfl

private instance countable_weakDirectProd {ι : Type*} [Countable ι] (Γ : ι → Type*)
    [∀ i, Group (Γ i)] [∀ i, Countable (Γ i)] : Countable (WeakDirectProd Γ) := by
  classical
  let enc : WeakDirectProd Γ → Σ s : Finset ι, (∀ i : s, Γ i.1) :=
    fun g ↦ ⟨g.finite_support.toFinset, fun i ↦ g.toFun i.1⟩
  refine Function.Injective.countable (f := enc) ?_
  intro g₁ g₂ h
  ext i
  have hs_eq : g₁.finite_support.toFinset = g₂.finite_support.toFinset := congrArg Sigma.fst h
  by_cases hi₁ : g₁.toFun i = 1
  · have hi₁' : i ∉ g₁.finite_support.toFinset := by simp [hi₁]
    have hi₂' : i ∉ g₂.finite_support.toFinset := hs_eq ▸ hi₁'
    have hi₂ : g₂.toFun i = 1 := by simpa using hi₂'
    exact hi₁.trans hi₂.symm
  · have his₁ : i ∈ g₁.finite_support.toFinset := by simp [hi₁]
    have hval := (Sigma.ext_iff.mp h).2
    have hcongr : ∀ {s₁ s₂ : Finset ι} (hs : s₁ = s₂)
        {f₁ : ∀ j : s₁, Γ j.1} {f₂ : ∀ j : s₂, Γ j.1}, HEq f₁ f₂ →
        ∀ j (hj₁ : j ∈ s₁) (hj₂ : j ∈ s₂), f₁ ⟨j, hj₁⟩ = f₂ ⟨j, hj₂⟩ := by
      rintro s₁ _ rfl f₁ _ rfl j _ _
      rfl
    exact hcongr hs_eq hval i his₁ (hs_eq ▸ his₁)

private def weakEraseAt {ι : Type*} [DecidableEq ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    (i : ι) (g : WeakDirectProd Γ) : WeakDirectProd Γ where
  toFun j := if j = i then 1 else g.toFun j
  finite_support := g.finite_support.subset fun j hj ↦ by
    by_cases hji : j = i
    · subst hji; simp at hj
    · simpa [hji] using hj

private lemma weakEraseAt_toFun_self {ι : Type*} [DecidableEq ι] {Γ : ι → Type*}
    [∀ i, Group (Γ i)] (i : ι) (g : WeakDirectProd Γ) : (weakEraseAt i g).toFun i = 1 := by
  simp [weakEraseAt]

private lemma weakEraseAt_toFun_ne {ι : Type*} [DecidableEq ι] {Γ : ι → Type*}
    [∀ i, Group (Γ i)] {i j : ι} (hji : j ≠ i) (g : WeakDirectProd Γ) :
    (weakEraseAt i g).toFun j = g.toFun j := by
  simp [weakEraseAt, hji]

private lemma weakEraseAt_one {ι : Type*} [DecidableEq ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    (i : ι) : weakEraseAt i (1 : WeakDirectProd Γ) = 1 := by
  ext j; by_cases hji : j = i <;> simp [weakEraseAt, weakDirectProd_one_toFun]

private lemma weakEraseAt_mul {ι : Type*} [DecidableEq ι] {Γ : ι → Type*} [∀ i, Group (Γ i)]
    (i : ι) (a b : WeakDirectProd Γ) :
    weakEraseAt i (a * b) = weakEraseAt i a * weakEraseAt i b := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [weakEraseAt, weakDirectProd_mul_toFun]
  · simp [weakEraseAt, hji, weakDirectProd_mul_toFun]

@[ext]
private structure WeakCoFiber {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] (i : ι) where
  val : WeakDirectProd Γ
  at_i : val.toFun i = 1

private instance {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] (i : ι) :
    MeasurableSpace (WeakCoFiber Γ i) := ⊤

private instance {ι : Type*} (Γ : ι → Type*) [∀ i, Group (Γ i)] (i : ι) :
    DiscreteMeasurableSpace (WeakCoFiber Γ i) := ⟨fun _ ↦ trivial⟩

private instance {ι : Type*} [Countable ι] (Γ : ι → Type*) [∀ i, Group (Γ i)]
    [∀ i, Countable (Γ i)] (i : ι) : Countable (WeakCoFiber Γ i) :=
  Function.Injective.countable (f := WeakCoFiber.val) fun _ _ h ↦ WeakCoFiber.ext h

private instance {ι : Type*} [Countable ι] (Γ : ι → Type*) [∀ i, Group (Γ i)]
    [∀ i, Countable (Γ i)] (i : ι) : StandardBorelSpace (WeakCoFiber Γ i) :=
  MeasureTheory.standardBorelSpace_of_countable_discrete

private instance {ι : Type*} [DecidableEq ι] (Y : ι → Type*) (Γ : ι → Type*)
    [∀ i, Group (Γ i)] [∀ i, MulAction (Γ i) (Y i)] :
    MulAction (WeakDirectProd Γ) (Σ i : ι, Y i × WeakCoFiber Γ i) where
  smul g p := ⟨p.1, (g.toFun p.1 • p.2.1, ⟨weakEraseAt p.1 g * p.2.2.val, by
    rw [weakDirectProd_mul_toFun, weakEraseAt_toFun_self, p.2.2.at_i, mul_one]⟩)⟩
  one_smul p := by
    rcases p with ⟨i, y, h⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · change (1 : WeakDirectProd Γ).toFun i • y = y
      rw [weakDirectProd_one_toFun, one_smul]
    · ext j
      change (weakEraseAt i 1 * h.val).toFun j = h.val.toFun j
      rw [weakEraseAt_one, one_mul]
  mul_smul g₁ g₂ p := by
    rcases p with ⟨i, y, h⟩
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
    · change (g₁ * g₂).toFun i • y = g₁.toFun i • (g₂.toFun i • y)
      rw [weakDirectProd_mul_toFun, mul_smul]
    · ext j
      change (weakEraseAt i (g₁ * g₂) * h.val).toFun j =
        (weakEraseAt i g₁ * (weakEraseAt i g₂ * h.val)).toFun j
      rw [weakEraseAt_mul, mul_assoc]

private instance {ι : Type*} [DecidableEq ι] (Y : ι → Type*) (Γ : ι → Type*)
    [∀ i, Group (Γ i)] [∀ i, MeasurableSpace (Y i)] [∀ i, MulAction (Γ i) (Y i)]
    [∀ i, MeasurableConstSMul (Γ i) (Y i)] :
    MeasurableConstSMul (WeakDirectProd Γ) (Σ i : ι, Y i × WeakCoFiber Γ i) :=
  ⟨fun g ↦ MeasureTheory.measurable_fun_sigma fun i ↦ by
    refine (MeasureTheory.measurable_sigmaMk i).comp ?_
    have hact : Measurable (fun h : WeakCoFiber Γ i ↦
        (⟨weakEraseAt i g * h.val, by
          rw [weakDirectProd_mul_toFun, weakEraseAt_toFun_self, h.at_i, mul_one]⟩ :
          WeakCoFiber Γ i)) :=
      fun s _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
    exact ((measurable_const_smul (g.toFun i)).comp measurable_fst).prodMk
      (hact.comp measurable_snd)⟩

private instance {ι : Type*} [DecidableEq ι] (Y : ι → Type*) (Γ : ι → Type*)
    [∀ i, Group (Γ i)] [∀ i, MulAction (Γ i) (Y i)] [∀ i, IsCancelSMul (Γ i) (Y i)] :
    IsCancelSMul (WeakDirectProd Γ) (Σ i : ι, Y i × WeakCoFiber Γ i) := by
  refine ⟨fun {g₁ g₂ z} h ↦ ?_⟩
  rcases z with ⟨i, y, h₀⟩
  have hpair : (g₁.toFun i • y, (⟨weakEraseAt i g₁ * h₀.val, by
      rw [weakDirectProd_mul_toFun, weakEraseAt_toFun_self, h₀.at_i, mul_one]⟩ :
      WeakCoFiber Γ i)) =
    (g₂.toFun i • y, (⟨weakEraseAt i g₂ * h₀.val, by
      rw [weakDirectProd_mul_toFun, weakEraseAt_toFun_self, h₀.at_i, mul_one]⟩ :
      WeakCoFiber Γ i)) :=
    eq_of_heq (Sigma.ext_iff.mp h).2
  have hgi : g₁.toFun i = g₂.toFun i := IsCancelSMul.right_cancel' (g₁.toFun i) (g₂.toFun i) y
    (Prod.ext_iff.mp hpair).1
  have herase : weakEraseAt i g₁ = weakEraseAt i g₂ :=
    mul_right_cancel (congrArg WeakCoFiber.val (Prod.ext_iff.mp hpair).2)
  ext j
  by_cases hji : j = i
  · subst hji; exact hgi
  · have hj := congrArg (fun k : WeakDirectProd Γ ↦ k.toFun j) herase
    simpa [weakEraseAt_toFun_ne hji] using hj

/-- **Closure under countable disjoint sums**: if `(E i)_{i : ι}` is a countable family of
essentially free equivalence relations on measurable spaces `X i`, then `Setoid.disjointSum X E`
is essentially free. -/
theorem isEssentiallyFree_disjointSum {ι : Type*} [Countable ι] (X : ι → Type*)
    [∀ i, MeasurableSpace (X i)] {E : ∀ i, Setoid (X i)}
    (hE : ∀ i, (E i).IsEssentiallyFree) : (disjointSum X E).IsEssentiallyFree := by
  classical
  have hQ : ∀ i : ι, ∃ (Y : Type) (_ : MeasurableSpace Y) (_ : StandardBorelSpace Y)
      (Γ : Type) (_ : Group Γ) (_ : Countable Γ) (_ : MulAction Γ Y)
      (_ : MeasurableConstSMul Γ Y) (_ : IsCancelSMul Γ Y),
      (E i).BorelBireducible (MulAction.orbitRel Γ Y) := fun i ↦ by
    rcases hE i with ⟨Y, mY, sY, Q, hQ_free, hEQ⟩
    rcases hQ_free with ⟨Γ, instGrp, instCnt, instAct, instMC, instCanc, rfl⟩
    exact ⟨Y, mY, sY, Γ, instGrp, instCnt, instAct, instMC, instCanc, hEQ⟩
  choose Y instMY instStdY Γ instGrpΓ instCntΓ instActY instMCY instCancY hbirel using hQ
  let Z := Σ i : ι, Y i × WeakCoFiber Γ i
  have instStdZ : StandardBorelSpace Z :=
    MeasureTheory.standardBorelSpace_sigma fun i ↦ Y i × WeakCoFiber Γ i
  let Q₀ : ∀ i : ι, Setoid (Y i) := fun i ↦ MulAction.orbitRel (Γ i) (Y i)
  have hredF : ∀ i : ι, ∃ f : X i → Y i, Measurable f ∧ ∀ x₁ x₂, E i x₁ x₂ ↔ Q₀ i (f x₁) (f x₂) :=
    fun i ↦ borelReducible_iff.mp (borelBireducible_iff.mp (hbirel i)).1
  have hredG : ∀ i : ι, ∃ g : Y i → X i, Measurable g ∧ ∀ y₁ y₂, Q₀ i y₁ y₂ ↔ E i (g y₁) (g y₂) :=
    fun i ↦ borelReducible_iff.mp (borelBireducible_iff.mp (hbirel i)).2
  let Φ : (Σ i, X i) → (Σ i, Y i) := fun p ↦ ⟨p.1, (hredF p.1).choose p.2⟩
  let Ψ : (Σ i, Y i) → (Σ i, X i) := fun p ↦ ⟨p.1, (hredG p.1).choose p.2⟩
  have hΦ_meas : Measurable Φ := MeasureTheory.measurable_fun_sigma fun i ↦
    (MeasureTheory.measurable_sigmaMk i).comp (hredF i).choose_spec.1
  have hΨ_meas : Measurable Ψ := MeasureTheory.measurable_fun_sigma fun i ↦
    (MeasureTheory.measurable_sigmaMk i).comp (hredG i).choose_spec.1
  have hXY_birel : (disjointSum X E).BorelBireducible (disjointSum Y Q₀) := by
    refine borelBireducible_iff.mpr ⟨borelReducible_iff.mpr ⟨Φ, hΦ_meas, fun a b ↦ ?_⟩,
        borelReducible_iff.mpr ⟨Ψ, hΨ_meas, fun a b ↦ ?_⟩⟩
    · rcases a with ⟨i₁, x₁⟩
      rcases b with ⟨i₂, x₂⟩
      by_cases hi : i₁ = i₂
      · subst hi
        rw [disjointSum_mk_mk]
        change E i₁ x₁ x₂ ↔ (disjointSum Y Q₀) ⟨i₁, (hredF i₁).choose x₁⟩
          ⟨i₁, (hredF i₁).choose x₂⟩
        rw [disjointSum_mk_mk]
        exact (hredF i₁).choose_spec.2 x₁ x₂
      · exact ⟨fun h ↦ absurd h.1 hi, fun h ↦ absurd h.1 hi⟩
    · rcases a with ⟨i₁, y₁⟩
      rcases b with ⟨i₂, y₂⟩
      by_cases hi : i₁ = i₂
      · subst hi
        rw [disjointSum_mk_mk]
        change Q₀ i₁ y₁ y₂ ↔ (disjointSum X E) ⟨i₁, (hredG i₁).choose y₁⟩
          ⟨i₁, (hredG i₁).choose y₂⟩
        rw [disjointSum_mk_mk]
        exact (hredG i₁).choose_spec.2 y₁ y₂
      · exact ⟨fun h ↦ absurd h.1 hi, fun h ↦ absurd h.1 hi⟩
  have horbit_iff : ∀ a b : Z,
      (MulAction.orbitRel (WeakDirectProd Γ) Z) a b ↔
        (disjointSum Y Q₀) ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩ := by
    rintro ⟨i₁, y₁, h₁⟩ ⟨i₂, y₂, h₂⟩
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨g, hg⟩
      have hi : i₂ = i₁ := congrArg Sigma.fst hg
      subst hi
      have hpair := eq_of_heq (Sigma.ext_iff.mp hg).2
      have hy : g.toFun i₂ • y₂ = y₁ := (Prod.ext_iff.mp hpair).1
      exact ⟨rfl, g.toFun i₂, hy⟩
    · rintro hrel
      obtain rfl : i₁ = i₂ := hrel.1
      rw [disjointSum_mk_mk, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hrel
      obtain ⟨γ, hγ⟩ := hrel
      have hsupp : {j : ι | (if hj : j = i₁ then hj ▸ γ else
          h₁.val.toFun j * (h₂.val.toFun j)⁻¹) ≠ 1} ⊆
          ({i₁} : Set ι) ∪ {j | h₁.val.toFun j ≠ 1} ∪ {j | h₂.val.toFun j ≠ 1} := by
        intro j hj
        by_cases hj1 : j = i₁
        · exact Or.inl (Or.inl hj1)
        · by_cases h1 : h₁.val.toFun j = 1
          · by_cases h2 : h₂.val.toFun j = 1
            · exfalso
              apply hj
              simp [hj1, h1, h2]
            · exact Or.inr h2
          · exact Or.inl (Or.inr h1)
      let g : WeakDirectProd Γ := ⟨fun j ↦ if hj : j = i₁ then hj ▸ γ else
          h₁.val.toFun j * (h₂.val.toFun j)⁻¹,
        ((Set.finite_singleton i₁).union h₁.val.finite_support |>.union
          h₂.val.finite_support).subset hsupp⟩
      refine ⟨g, Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))⟩
      · change g.toFun i₁ • y₂ = y₁
        simpa [g] using hγ
      · ext j
        change (weakEraseAt i₁ g * h₂.val).toFun j = h₁.val.toFun j
        rw [weakDirectProd_mul_toFun]
        by_cases hji : j = i₁
        · subst hji
          rw [weakEraseAt_toFun_self, h₁.at_i, h₂.at_i, mul_one]
        · rw [weakEraseAt_toFun_ne hji]
          simp [g, hji, mul_assoc]
  have hYZ_birel :
      (disjointSum Y Q₀).BorelBireducible (MulAction.orbitRel (WeakDirectProd Γ) Z) := by
    refine borelBireducible_iff.mpr ⟨borelReducible_iff.mpr
        ⟨fun p ↦ ⟨p.1, (p.2, ⟨1, rfl⟩)⟩, MeasureTheory.measurable_fun_sigma fun i ↦
          (MeasureTheory.measurable_sigmaMk i).comp
            (measurable_id.prodMk (measurable_const : Measurable fun _ : Y i ↦ (⟨1, rfl⟩ :
              WeakCoFiber Γ i))), ?_⟩,
      borelReducible_iff.mpr
        ⟨fun z ↦ ⟨z.1, z.2.1⟩, MeasureTheory.measurable_fun_sigma fun i ↦
          (MeasureTheory.measurable_sigmaMk i).comp measurable_fst, ?_⟩⟩
    · rintro ⟨i₁, y₁⟩ ⟨i₂, y₂⟩
      exact (horbit_iff ⟨i₁, (y₁, ⟨1, rfl⟩)⟩ ⟨i₂, (y₂, ⟨1, rfl⟩)⟩).symm
    · rintro ⟨i₁, y₁, h₁⟩ ⟨i₂, y₂, h₂⟩
      exact horbit_iff ⟨i₁, y₁, h₁⟩ ⟨i₂, y₂, h₂⟩
  have hZ_free : (MulAction.orbitRel (WeakDirectProd Γ) Z).IsFreeBorel :=
    isFreeBorel_of_action (Γ := WeakDirectProd Γ) rfl
  exact isEssentiallyFree_of_borelBireducible hZ_free (hXY_birel.trans hYZ_birel)

end IndexAndDisjointSums

section Witnesses

@[ext]
private structure FinBoolXorGroup where
  toFun : ℕ → Bool
  finite_support : {n : ℕ | toFun n = true}.Finite

private instance : Group FinBoolXorGroup where
  mul a b := ⟨fun n ↦ Bool.xor (a.toFun n) (b.toFun n),
    (a.finite_support.union b.finite_support).subset fun n hn ↦ by
      cases ha : a.toFun n <;> cases hb : b.toFun n <;> simp_all⟩
  mul_assoc a b c := by
    ext n
    change Bool.xor (Bool.xor (a.toFun n) (b.toFun n)) (c.toFun n) =
      Bool.xor (a.toFun n) (Bool.xor (b.toFun n) (c.toFun n))
    cases a.toFun n <;> cases b.toFun n <;> cases c.toFun n <;> rfl
  one := ⟨fun _ ↦ false, by simp⟩
  one_mul a := by
    ext n
    change Bool.xor false (a.toFun n) = a.toFun n
    cases a.toFun n <;> rfl
  mul_one a := by
    ext n
    change Bool.xor (a.toFun n) false = a.toFun n
    cases a.toFun n <;> rfl
  inv a := a
  inv_mul_cancel a := by
    ext n
    change Bool.xor (a.toFun n) (a.toFun n) = false
    cases a.toFun n <;> rfl

private instance : Countable FinBoolXorGroup := by
  classical
  refine Function.Injective.countable
    (f := fun g : FinBoolXorGroup ↦ g.finite_support.toFinset) ?_
  intro a b hab
  ext n
  have hn : n ∈ a.finite_support.toFinset ↔ n ∈ b.finite_support.toFinset :=
    iff_of_eq (congrArg (n ∈ ·) hab)
  simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hn
  cases ha : a.toFun n <;> cases hb : b.toFun n <;> simp_all

private instance : MulAction FinBoolXorGroup (ℕ → Bool) where
  smul g x n := Bool.xor (g.toFun n) (x n)
  one_smul x := funext fun n ↦ by change Bool.xor false (x n) = x n; cases x n <;> rfl
  mul_smul g₁ g₂ x := funext fun n ↦ by
    change Bool.xor (Bool.xor (g₁.toFun n) (g₂.toFun n)) (x n) =
      Bool.xor (g₁.toFun n) (Bool.xor (g₂.toFun n) (x n))
    cases g₁.toFun n <;> cases g₂.toFun n <;> cases x n <;> rfl

private instance : MeasurableConstSMul FinBoolXorGroup (ℕ → Bool) where
  measurable_const_smul g := measurable_pi_iff.mpr fun n ↦
    (measurable_of_countable (fun b : Bool ↦ Bool.xor (g.toFun n) b)).comp (measurable_pi_apply n)

private instance : IsCancelSMul FinBoolXorGroup (ℕ → Bool) where
  right_cancel' g₁ g₂ x h := by
    ext n
    have hn := congrFun h n
    change Bool.xor (g₁.toFun n) (x n) = Bool.xor (g₂.toFun n) (x n) at hn
    cases h1 : g₁.toFun n <;> cases h2 : g₂.toFun n <;> cases hx : x n <;> simp_all

private theorem eZero_eq_orbitRel_finBoolXorGroup :
    TauCeti.eZero = MulAction.orbitRel FinBoolXorGroup (ℕ → Bool) := by
  ext x y
  rw [TauCeti.eZero_iff_finite, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · intro hfin
    let g : FinBoolXorGroup := ⟨fun n ↦ Bool.xor (x n) (y n), hfin.subset fun n hn ↦ by
      cases hx : x n <;> cases hy : y n <;> simp_all⟩
    refine ⟨g, funext fun n ↦ ?_⟩
    change Bool.xor (Bool.xor (x n) (y n)) (y n) = x n
    cases x n <;> cases y n <;> rfl
  · rintro ⟨g, rfl⟩
    refine g.finite_support.subset fun n hn ↦ ?_
    change Bool.xor (g.toFun n) (y n) ≠ y n at hn
    cases hg : g.toFun n <;> cases hy : y n <;> simp_all

/-- Non-smooth free CBER witness: `TauCeti.eZero` on Cantor space `ℕ → Bool` is a free Borel
equivalence relation (induced by the countable Boolean group of finitely supported coordinate
bit-flips). -/
theorem _root_.TauCeti.isFreeBorel_eZero : TauCeti.eZero.IsFreeBorel :=
  isFreeBorel_of_action eZero_eq_orbitRel_finBoolXorGroup

/-- Non-smooth essentially free CBER witness: `TauCeti.eZero` is essentially free. -/
theorem _root_.TauCeti.isEssentiallyFree_eZero : TauCeti.eZero.IsEssentiallyFree :=
  TauCeti.isFreeBorel_eZero.isEssentiallyFree

/-- Equivalence relation on `Fin 3` equating `0` and `1` while isolating `2` (one class of size
`2` and one class of size `1`), separating `Setoid.IsEssentiallyFree` from
`Setoid.IsFreeBorel`. -/
def pairIsolatedFinThree : Setoid (Fin 3) where
  r a b := (a = 2 ∧ b = 2) ∨ (a ≠ 2 ∧ b ≠ 2)
  iseqv :=
    { refl := fun a ↦ by by_cases ha : a = 2 <;> simp [ha]
      symm := by
        rintro a b (⟨rfl, rfl⟩ | ⟨ha, hb⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hb, ha⟩
      trans := by
        rintro a b c (⟨rfl, rfl⟩ | ⟨ha, hb⟩) (⟨_, rfl⟩ | ⟨_, hc⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · contradiction
        · contradiction
        · exact Or.inr ⟨ha, hc⟩ }

/-- Definitional characterization of `Setoid.pairIsolatedFinThree`. -/
theorem pairIsolatedFinThree_def (a b : Fin 3) :
    pairIsolatedFinThree a b = ((a = 2 ∧ b = 2) ∨ (a ≠ 2 ∧ b ≠ 2)) :=
  rfl

/-- Characterization of `Setoid.pairIsolatedFinThree`. -/
@[simp, grind =]
theorem pairIsolatedFinThree_iff (a b : Fin 3) :
    pairIsolatedFinThree a b ↔ (a = 2 ∧ b = 2) ∨ (a ≠ 2 ∧ b ≠ 2) :=
  Iff.rfl

/-- Positive essential-freeness witness separating `Setoid.IsEssentiallyFree` from
`Setoid.IsFreeBorel`: `pairIsolatedFinThree` is essentially free. -/
theorem isEssentiallyFree_pairIsolatedFinThree : pairIsolatedFinThree.IsEssentiallyFree := by
  have instStdFin3 : StandardBorelSpace (Fin 3) :=
    MeasureTheory.standardBorelSpace_of_countable_discrete
  have instStdBool : StandardBorelSpace Bool :=
    MeasureTheory.standardBorelSpace_of_countable_discrete
  have hcnt : pairIsolatedFinThree.IsCountableBorel :=
    ⟨DiscreteMeasurableSpace.forall_measurableSet _, fun _ ↦ Set.to_countable _⟩
  refine isEssentiallyFree_of_borelReducible hcnt (isFreeBorel_bot Bool) (borelReducible_iff.mpr
    ⟨fun a : Fin 3 ↦ decide (a = 2), measurable_of_countable _, fun a b ↦ ?_⟩)
  fin_cases a <;> fin_cases b <;> simp

/-- Negative freeness witness separating `Setoid.IsEssentiallyFree` from `Setoid.IsFreeBorel`:
`pairIsolatedFinThree` cannot be induced by a free group action because its classes `{0, 1}` and
`{2}` have unequal sizes. -/
theorem not_isFreeBorel_pairIsolatedFinThree : ¬ pairIsolatedFinThree.IsFreeBorel := by
  rintro ⟨Γ, instGrp, _, instAct, _, hcancel, hrel⟩
  have h01 : pairIsolatedFinThree (0 : Fin 3) 1 := by simp
  rw [hrel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at h01
  obtain ⟨γ, hγ⟩ := h01
  have hγ_ne : γ ≠ 1 := by
    rintro rfl
    rw [one_smul] at hγ
    exact absurd hγ (by decide)
  have h2orb : pairIsolatedFinThree (γ • (2 : Fin 3)) 2 := by
    rw [hrel, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨γ, rfl⟩
  have hγ2 : γ • (2 : Fin 3) = 2 := by
    rcases pairIsolatedFinThree_iff _ _ |>.mp h2orb with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exact absurd rfl h2
  have h12 : γ • (2 : Fin 3) = (1 : Γ) • (2 : Fin 3) := by rw [hγ2, one_smul]
  exact hγ_ne (IsCancelSMul.right_cancel' γ 1 (2 : Fin 3) h12)

/-- Positive witness for countable index: equality `⊥ : Setoid ℕ` has countable index in
`⊤ : Setoid ℕ`. -/
theorem hasCountableIndex_bot_top_nat : (⊥ : Setoid ℕ).HasCountableIndex (⊤ : Setoid ℕ) :=
  hasCountableIndex_bot_of_isCountableBorel
    ⟨DiscreteMeasurableSpace.forall_measurableSet _, fun _ ↦ Set.to_countable _⟩

/-- Negative witness separating countable index from finite index: `⊥ : Setoid ℕ` does not have
finite index in `⊤ : Setoid ℕ`. -/
theorem not_hasFiniteIndex_bot_top_nat : ¬ (⊥ : Setoid ℕ).HasFiniteIndex (⊤ : Setoid ℕ) := by
  intro hfin
  have hinf : Set.Infinite
      {q : Quotient (⊥ : Setoid ℕ) | ∃ y : ℕ, (⊤ : Setoid ℕ) 0 y ∧ ⟦y⟧ = q} :=
    Set.infinite_of_injective_forall_mem
      (fun a b hab ↦ Quotient.exact (s := (⊥ : Setoid ℕ)) hab)
      (fun n ↦ ⟨n, trivial, rfl⟩)
  exact hinf (hfin.2 0)

end Witnesses

end Setoid
