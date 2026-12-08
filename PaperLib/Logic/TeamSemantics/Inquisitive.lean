module

public import PaperLib.Logic.Intuitionistic.Intermediate

import PaperLib.Logic.Intuitionistic.Glivenko

/-!
# Propositional Team Semantics, Nonempty Downsets, and Inquisitive Logic

Reusable Layer 3 theory of propositional team semantics (`IntFormula.TeamModels`), nonempty downset
Heyting algebras $Dw^+(2^\alpha)$ (`TeamDownset`), propositional inquisitive logic `inqB`,
Ciardelli's Disjunctive Normal Form over `ndLogic` and `inqB`, Ciardelli's negative-variant
characterization for $\mathtt{ND} \le L \le \mathtt{ML}$, and the finite join-of-regulars
representation of `HeytingSubalgebra.regularClosure`.

## Main declarations

- Team semantics: `PropAssignment`, `PropTeam`, `IntFormula.TeamModels`, `IntFormula.IsStandard`,
  downward closure, empty-team property, singleton evaluation, and flatness/regularity.
- Nonempty downsets $Dw^+(2^\alpha)$: `TeamDownset` (`CompleteLattice`, `DistribLattice`,
  `HeytingAlgebra`), `TeamDownset.powerset`, `TeamDownset.regularOrderIsoSet`,
  `TeamDownset.canonicalValuation`, `TeamDownset.isRegularlyGenerated`,
  `TeamDownset.isSubdirectlyIrreducible_iff_nonempty`,
  `not_isSubdirectlyIrreducible_teamDownset_fin_zero`.
- Medvedev bridge: `TeamDownset.orderIsoUpperSetMedvedevFrame`,
  `TeamDownset.orderIsoClopenUpperSetMedvedevFrame`,
  `mem_mlLogic_iff_forall_heytingValid_teamDownset`.
- Inquisitive logic, DNF, Ciardelli's theorem, and regular closure: `inqB`, `ndPosAxiom`,
  `IntFormula.listOr`, `IntFormula.dnfResolutions`, `exists_dnf_standard_ndLogic`,
  `exists_dnf_neg_ndLogic`, `exists_dnf_standard_inqB`,
  `dnaVariant_eq_inqB_of_ndLogic_le_of_le_mlLogic`,
  `HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_nd`, `_of_inqB`, `_of_ndAxiom`.
-/

@[expose] public section

/-! ### Propositional Team Semantics and Standard Formulas -/

/-- A propositional assignment (classical valuation) over a set of propositional atoms `P`. -/
abbrev PropAssignment (P : Type*) : Type _ := P → Bool

/-- A propositional team over `P`: a set of propositional assignments `P → Bool`. -/
abbrev PropTeam (P : Type*) : Type _ := Set (PropAssignment P)

namespace IntFormula
section TeamSemantics
variable {P : Type*}

/-- Team semantics `t ⊨ φ` for intuitionistic / inquisitive propositional formulas on `t`. -/
def TeamModels (t : PropTeam P) : IntFormula P → Prop
  | .var p => ∀ w ∈ t, w p = true
  | .bot => t = ∅
  | .and ψ χ => ψ.TeamModels t ∧ χ.TeamModels t
  | .or ψ χ => ψ.TeamModels t ∨ χ.TeamModels t
  | .imp ψ χ => ∀ s ⊆ t, ψ.TeamModels s → χ.TeamModels s

@[simp, grind =] lemma teamModels_var (t : PropTeam P) (p : P) :
    (var p).TeamModels t ↔ ∀ w ∈ t, w p = true := Iff.rfl

@[simp, grind =] lemma teamModels_bot (t : PropTeam P) :
    (bot : IntFormula P).TeamModels t ↔ t = ∅ := Iff.rfl

@[simp, grind =] lemma teamModels_and (t : PropTeam P) (ψ χ : IntFormula P) :
    (ψ.and χ).TeamModels t ↔ ψ.TeamModels t ∧ χ.TeamModels t := Iff.rfl

@[simp, grind =] lemma teamModels_or (t : PropTeam P) (ψ χ : IntFormula P) :
    (ψ.or χ).TeamModels t ↔ ψ.TeamModels t ∨ χ.TeamModels t := Iff.rfl

@[simp, grind =] lemma teamModels_imp (t : PropTeam P) (ψ χ : IntFormula P) :
    (ψ.imp χ).TeamModels t ↔ ∀ s ⊆ t, ψ.TeamModels s → χ.TeamModels s := Iff.rfl

@[simp, grind =] lemma teamModels_top (t : PropTeam P) :
    (top : IntFormula P).TeamModels t ↔ True := by simp [top_def]

lemma teamModels_neg (t : PropTeam P) (φ : IntFormula P) :
    φ.neg.TeamModels t ↔ ∀ s ⊆ t, φ.TeamModels s → s = ∅ := by simp [neg_def]

@[simp, grind =] lemma teamModels_biimp (t : PropTeam P) (φ ψ : IntFormula P) :
    (φ.biimp ψ).TeamModels t ↔ ∀ s ⊆ t, (φ.TeamModels s ↔ ψ.TeamModels s) := by
  rw [biimp_def, teamModels_and, teamModels_imp, teamModels_imp]
  exact ⟨fun ⟨h₁, h₂⟩ s hs ↦ ⟨h₁ s hs, h₂ s hs⟩,
    fun h ↦ ⟨fun s hs ↦ (h s hs).mp, fun s hs ↦ (h s hs).mpr⟩⟩

/-- Downward closure (persistency): if `t ⊨ φ` and `s ⊆ t`, then `s ⊨ φ`. -/
theorem TeamModels.anti {φ : IntFormula P} {s t : PropTeam P}
    (h : φ.TeamModels t) (hst : s ⊆ t) : φ.TeamModels s := by
  induction φ generalizing s t with
  | var _ => exact fun w hw ↦ h w (hst hw)
  | bot => exact Set.subset_empty_iff.mp (h ▸ hst)
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | or _ _ ih₁ ih₂ => exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))
  | imp _ _ _ _ => exact fun r hrs hrψ ↦ h r (hrs.trans hst) hrψ

/-- Empty-team property: every formula holds on the empty team `∅`. -/
@[simp] theorem TeamModels.empty (φ : IntFormula P) : φ.TeamModels ∅ := by
  induction φ with
  | var _ => simp | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩ | or _ _ ih₁ _ => exact Or.inl ih₁
  | imp _ _ _ ih₂ => exact fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ ih₂

/-- On a singleton team `{w}`, team semantics coincides with Boolean evaluation
`φ.eval w = true`. -/
@[simp, grind =] theorem teamModels_singleton_iff_eval (w : PropAssignment P) (φ : IntFormula P) :
    φ.TeamModels {w} ↔ φ.eval w = true := by
  induction φ with
  | var _ => simp | bot => simp [Set.singleton_ne_empty]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ihψ ihχ =>
    rw [teamModels_imp, eval_imp]
    refine ⟨fun h ↦ ?_, fun h s hs hψ ↦ ?_⟩
    · have h' : ψ.eval w = true → χ.eval w = true := by
        rw [← ihψ, ← ihχ]; exact h {w} Set.Subset.rfl
      cases hψv : ψ.eval w <;> cases hχv : χ.eval w <;>
        first | decide | (rw [hχv] at h'; exact absurd (h' hψv) (by decide))
    · rcases Set.subset_singleton_iff_eq.mp hs with rfl | rfl
      · exact TeamModels.empty χ
      · rw [ihχ]; rw [ihψ] at hψ
        cases hχv : χ.eval w <;> [exact absurd (hψ ▸ hχv ▸ h) (by decide); rfl]

/-- Every negated formula is flat: `t ⊨ ¬ φ` iff no singleton `{w}` (`w ∈ t`) models `φ`. -/
theorem teamModels_neg_iff_forall_singleton (t : PropTeam P) (φ : IntFormula P) :
    φ.neg.TeamModels t ↔ ∀ w ∈ t, ¬ φ.TeamModels {w} := by
  rw [teamModels_neg]
  exact ⟨fun h w hw hwφ ↦ Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw) hwφ),
    fun h s hst hsφ ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hws ↦
      h w (hst hws) (hsφ.anti (Set.singleton_subset_iff.mpr hws))⟩

/-- Team semantics of `IntFormula.bigOr f k`. -/
@[simp, grind =] theorem teamModels_bigOr_iff (t : PropTeam P) (f : ℕ → IntFormula P) (k : ℕ) :
    (bigOr f k).TeamModels t ↔ ∃ i ≤ k, (f i).TeamModels t := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [bigOr_succ, teamModels_or, ih]
    exact ⟨fun h ↦ h.elim (fun ⟨i, hik, hf⟩ ↦ ⟨i, hik.trans (Nat.le_succ k), hf⟩)
        (fun hf ↦ ⟨k + 1, le_rfl, hf⟩),
      fun ⟨i, hi, hf⟩ ↦ (Nat.lt_or_eq_of_le hi).elim
        (fun hlt ↦ Or.inl ⟨i, Nat.lt_succ_iff.mp hlt, hf⟩) (fun h ↦ Or.inr (h ▸ hf))⟩

/-- Team semantics under variable renaming `IntFormula.map`. -/
theorem teamModels_map_iff {Q : Type*} (f : P → Q) (t : PropTeam Q) (φ : IntFormula P) :
    (φ.map f).TeamModels t ↔ φ.TeamModels ((fun w : PropAssignment Q ↦ w ∘ f) '' t) := by
  induction φ generalizing t with
  | var _ => simp [Function.comp] | bot => simp
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | imp ψ χ ihψ ihχ =>
    simp only [map_imp, teamModels_imp, ihψ, ihχ]
    refine ⟨fun h s hs hψ ↦ ?_, fun h s hs hψ ↦ h _ (Set.image_mono hs) hψ⟩
    have himg : (fun w : PropAssignment Q ↦ w ∘ f) '' (t ∩ (· ∘ f) ⁻¹' s) = s := by
      rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hs]
    rw [← himg] at hψ ⊢; exact h _ Set.inter_subset_left hψ

/-- A formula is *standard* (disjunction-free) if it contains no `.or` constructor. -/
def IsStandard : IntFormula P → Prop
  | .var _ | .bot => True | .and ψ χ | .imp ψ χ => ψ.IsStandard ∧ χ.IsStandard | .or _ _ => False

lemma isStandard_def (φ : IntFormula P) :
    φ.IsStandard = match φ with
      | .var _ | .bot => True | .and ψ χ | .imp ψ χ => ψ.IsStandard ∧ χ.IsStandard
      | .or _ _ => False := by cases φ <;> rfl

@[simp] lemma isStandard_var (p : P) : (var p).IsStandard := trivial

@[simp] lemma isStandard_bot : (bot : IntFormula P).IsStandard := trivial

@[simp, grind =] lemma isStandard_and (ψ χ : IntFormula P) :
    (ψ.and χ).IsStandard ↔ ψ.IsStandard ∧ χ.IsStandard := Iff.rfl

@[simp, grind =] lemma isStandard_or (ψ χ : IntFormula P) : (ψ.or χ).IsStandard ↔ False := Iff.rfl

@[simp, grind =] lemma isStandard_imp (ψ χ : IntFormula P) :
    (ψ.imp χ).IsStandard ↔ ψ.IsStandard ∧ χ.IsStandard := Iff.rfl

@[simp] lemma isStandard_top : (top : IntFormula P).IsStandard := ⟨trivial, trivial⟩

@[simp, grind =] lemma isStandard_neg (φ : IntFormula P) : φ.neg.IsStandard ↔ φ.IsStandard := by
  simp [neg_def]

@[simp, grind =] lemma isStandard_biimp (ψ χ : IntFormula P) :
    (ψ.biimp χ).IsStandard ↔ ψ.IsStandard ∧ χ.IsStandard := by
  simp only [biimp_def, isStandard_and, isStandard_imp]; tauto

/-- Variable renaming preserves standardness (`IsStandard`). -/
theorem IsStandard.map {Q : Type*} {φ : IntFormula P} (h : φ.IsStandard) (f : P → Q) :
    (φ.map f).IsStandard := by
  induction φ with
  | var _ | bot => trivial | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩
  | or _ _ => exact h.elim

/-- Simultaneous substitution of standard formulas preserves standardness (`IsStandard`). -/
theorem IsStandard.bind {Q : Type*} {φ : IntFormula P} (h : φ.IsStandard)
    {σ : P → IntFormula Q} (hσ : ∀ p, (σ p).IsStandard) : (φ.bind σ).IsStandard := by
  induction φ with
  | var p => exact hσ p | bot => trivial
  | and _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => exact ⟨ih₁ h.1, ih₂ h.2⟩ | or _ _ => exact h.elim

/-- Flatness of standard formulas: `t ⊨ φ ↔ ∀ w ∈ t, {w} ⊨ φ`. -/
theorem IsStandard.teamModels_iff_forall_singleton {φ : IntFormula P} (hφ : φ.IsStandard)
    (t : PropTeam P) : φ.TeamModels t ↔ ∀ w ∈ t, φ.TeamModels {w} := by
  induction φ generalizing t with
  | var _ => simp | bot => simp [Set.eq_empty_iff_forall_notMem] | or _ _ => exact hφ.elim
  | and _ _ ih₁ ih₂ =>
    simp only [teamModels_and, ih₁ hφ.1 t, ih₂ hφ.2 t]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | imp _ _ _ ihχ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h s hst hsψ ↦ ?_⟩
    rw [ihχ hφ.2 s]
    exact fun w hws ↦ h w (hst hws) {w} Set.Subset.rfl (hsψ.anti (Set.singleton_subset_iff.mpr hws))

/-- On any team `t`, a standard formula holds iff it evaluates to `true` at every `w ∈ t`. -/
theorem IsStandard.teamModels_iff_forall_eval {φ : IntFormula P} (hφ : φ.IsStandard)
    (t : PropTeam P) : φ.TeamModels t ↔ ∀ w ∈ t, φ.eval w = true := by
  rw [hφ.teamModels_iff_forall_singleton]
  exact forall₂_congr fun w _ ↦ teamModels_singleton_iff_eval w φ

/-- Under any negative valuation `v : P → H` in any Heyting algebra `H`, every standard formula
evaluates to a regular element (`Heyting.IsRegular`). -/
theorem IsStandard.isRegular_eval {H : Type*} [HeytingAlgebra H] {φ : IntFormula P}
    (hφ : φ.IsStandard) {v : P → H} (hv : ∀ p, Heyting.IsRegular (v p)) :
    Heyting.IsRegular (φ.eval v) := by
  induction φ with
  | var p => exact hv p | bot => exact Heyting.isRegular_bot | or _ _ => exact hφ.elim
  | and _ _ ih₁ ih₂ => exact (ih₁ hφ.1).inf (ih₂ hφ.2)
  | imp _ _ ih₁ ih₂ => exact (ih₁ hφ.1).himp (ih₂ hφ.2)

end TeamSemantics
end IntFormula

/-! ### Nonempty Downsets `TeamDownset α` ($Dw^+(2^\alpha)$) -/

/-- Nonempty downward-closed collections of subsets of `α` ($Dw^+(2^\alpha)$), extending Mathlib's
`LowerSet (Set α)` with `∅ ∈ carrier`. -/
structure TeamDownset (α : Type*) extends LowerSet (Set α) where
  /-- Every nonempty downset of `Set α` contains the empty set `∅`. -/
  empty_mem' : (∅ : Set α) ∈ carrier

namespace TeamDownset
section Basic
variable {α : Type*}

/-- `SetLike` instance on `TeamDownset α`. -/
instance instSetLike : SetLike (TeamDownset α) (Set α) where
  coe D := D.carrier
  coe_injective D E h := by cases D; cases E; congr; exact SetLike.coe_injective h

/-- Partial order on `TeamDownset α` by set inclusion. -/
instance instPartialOrder : PartialOrder (TeamDownset α) := .ofSetLike (TeamDownset α)

@[ext] lemma ext {D E : TeamDownset α} (h : ∀ t : Set α, t ∈ D ↔ t ∈ E) : D = E := SetLike.ext h

lemma coe_inj {D E : TeamDownset α} : (D : Set (Set α)) = E ↔ D = E := SetLike.coe_set_eq

@[simp] lemma coe_toLowerSet (D : TeamDownset α) : (D.toLowerSet : Set (Set α)) = D := rfl

@[simp] lemma mem_toLowerSet {D : TeamDownset α} {t : Set α} : t ∈ D.toLowerSet ↔ t ∈ D := Iff.rfl

/-- The forgetful map `TeamDownset.toLowerSet` is injective. -/
theorem toLowerSet_injective :
    Function.Injective (toLowerSet : TeamDownset α → LowerSet (Set α)) :=
  fun _ _ h ↦ coe_inj.mp (congrArg ((↑) : LowerSet (Set α) → Set (Set α)) h)

@[simp] lemma empty_mem (D : TeamDownset α) : (∅ : Set α) ∈ D := D.empty_mem'

lemma lower (D : TeamDownset α) : IsLowerSet (D : Set (Set α)) := D.lower'

lemma mem_of_subset {D : TeamDownset α} {s t : Set α} (ht : t ∈ D) (hst : s ⊆ t) : s ∈ D :=
  D.lower' hst ht

/-- Complete lattice structure on `TeamDownset α` (`⊥ = {∅}`, `⊤ = Set.univ`, `⊔ = ∪`, `⊓ = ∩`). -/
instance instCompleteLattice : CompleteLattice (TeamDownset α) where
  top := ⟨⟨Set.univ, fun _ _ _ _ ↦ trivial⟩, trivial⟩
  bot := ⟨⟨{∅}, fun _ _ hst ht ↦ Set.subset_empty_iff.mp (ht ▸ hst)⟩, rfl⟩
  sup D E := ⟨⟨(D : Set (Set α)) ∪ E, D.lower.union E.lower⟩, Or.inl D.empty_mem⟩
  inf D E := ⟨⟨(D : Set (Set α)) ∩ E, D.lower.inter E.lower⟩, ⟨D.empty_mem, E.empty_mem⟩⟩
  sSup S := ⟨⟨{∅} ∪ ⋃ D ∈ S, (D : Set (Set α)), fun _ _ hst ht ↦ by
    rcases ht with rfl | h
    · exact Or.inl (Set.subset_empty_iff.mp hst)
    · rcases Set.mem_iUnion₂.mp h with ⟨D, hD, hm⟩
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨D, hD, D.mem_of_subset hm hst⟩)⟩, Or.inl rfl⟩
  sInf S := ⟨⟨⋂ D ∈ S, (D : Set (Set α)), fun _ _ hst ht ↦
    Set.mem_iInter₂.mpr fun D hD ↦ D.mem_of_subset (Set.mem_iInter₂.mp ht D hD) hst⟩,
    Set.mem_iInter₂.mpr fun D _ ↦ D.empty_mem⟩
  le_sup_left _ _ _ := Or.inl; le_sup_right _ _ _ := Or.inr
  sup_le _ _ _ h₁ h₂ _ ht := ht.elim (fun h ↦ h₁ h) (fun h ↦ h₂ h)
  inf_le_left _ _ _ := And.left; inf_le_right _ _ _ := And.right
  le_inf _ _ _ h₁ h₂ _ ht := ⟨h₁ ht, h₂ ht⟩
  le_top _ _ _ := trivial; bot_le D _ ht := by subst ht; exact D.empty_mem
  isLUB_sSup S := ⟨fun D hD _ ht ↦ Or.inr (Set.mem_iUnion₂.mpr ⟨D, hD, ht⟩),
    fun E hE _ ht ↦ ht.elim (fun h0 ↦ h0 ▸ E.empty_mem) fun h ↦ by
      rcases Set.mem_iUnion₂.mp h with ⟨D, hD, hm⟩; exact hE hD hm⟩
  isGLB_sInf S := ⟨fun D hD _ ht ↦ Set.mem_iInter₂.mp ht D hD,
    fun _ hE _ ht ↦ Set.mem_iInter₂.mpr fun _ hD ↦ hE hD ht⟩

/-- Inhabited instance on `TeamDownset α` via `⊥ = {∅}`. -/
instance instInhabited : Inhabited (TeamDownset α) := ⟨⊥⟩

@[simp] lemma mem_top (t : Set α) : t ∈ (⊤ : TeamDownset α) := trivial

@[simp, grind =] lemma mem_bot {t : Set α} : t ∈ (⊥ : TeamDownset α) ↔ t = ∅ := Iff.rfl

@[simp, grind =] lemma mem_sup {D E : TeamDownset α} {t : Set α} :
    t ∈ D ⊔ E ↔ t ∈ D ∨ t ∈ E := Iff.rfl

@[simp, grind =] lemma mem_inf {D E : TeamDownset α} {t : Set α} :
    t ∈ D ⊓ E ↔ t ∈ D ∧ t ∈ E := Iff.rfl

@[simp, grind =] lemma mem_sSup {S : Set (TeamDownset α)} {t : Set α} :
    t ∈ sSup S ↔ t = ∅ ∨ ∃ D ∈ S, t ∈ D := by
  change t ∈ ({∅} ∪ ⋃ D ∈ S, (D : Set (Set α))) ↔ _
  simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop, SetLike.mem_coe]

@[simp, grind =] lemma mem_sInf {S : Set (TeamDownset α)} {t : Set α} :
    t ∈ sInf S ↔ ∀ D ∈ S, t ∈ D := by
  change t ∈ (⋂ D ∈ S, (D : Set (Set α))) ↔ _; simp only [Set.mem_iInter, SetLike.mem_coe]

/-- Distributive lattice structure on `TeamDownset α`. -/
instance instDistribLattice : DistribLattice (TeamDownset α) where
  le_sup_inf _ _ _ _ ht := by
    rcases ht with ⟨h1, h2⟩; exact h1.elim Or.inl fun hE ↦ h2.elim Or.inl fun hF ↦ Or.inr ⟨hE, hF⟩

/-- Complete Heyting algebra structure on `TeamDownset α`. -/
instance instHeytingAlgebra : HeytingAlgebra (TeamDownset α) where
  himp D E := ⟨⟨{t : Set α | ∀ s ⊆ t, s ∈ D → s ∈ E},
    fun _ _ hst ht r hrs hrD ↦ ht r (hrs.trans hst) hrD⟩,
    fun _ hs _ ↦ (Set.subset_empty_iff.mp hs).symm ▸ E.empty_mem⟩
  compl D := ⟨⟨{t : Set α | ∀ s ⊆ t, s ∈ D → s = ∅},
    fun _ _ hst ht r hrs hrD ↦ ht r (hrs.trans hst) hrD⟩,
    fun _ hs _ ↦ Set.subset_empty_iff.mp hs⟩
  le_himp_iff C _ _ :=
    ⟨fun h _ ⟨htC, htD⟩ ↦ h htC _ Set.Subset.rfl htD,
      fun h _ htC _ hst hsD ↦ h ⟨C.mem_of_subset htC hst, hsD⟩⟩
  himp_bot _ := rfl

@[simp, grind =] lemma mem_himp {D E : TeamDownset α} {t : Set α} :
    t ∈ D ⇨ E ↔ ∀ s ⊆ t, s ∈ D → s ∈ E := Iff.rfl

/-- Pseudocomplement characterization: `t ∈ Dᶜ` iff no singleton `{w}` (`w ∈ t`) lies in `D`. -/
@[simp, grind =] theorem mem_compl_iff {D : TeamDownset α} {t : Set α} :
    t ∈ Dᶜ ↔ ∀ w ∈ t, ({w} : Set α) ∉ D := by
  change (∀ s ⊆ t, s ∈ D → s = ∅) ↔ _
  refine ⟨fun h w hw hwD ↦ Set.singleton_ne_empty w (h {w} (Set.singleton_subset_iff.mpr hw) hwD),
    fun h s hst hsD ↦ Set.eq_empty_iff_forall_notMem.mpr fun w hws ↦
      h w (hst hws) (D.mem_of_subset hsD (Set.singleton_subset_iff.mpr hws))⟩

/-- Double pseudocomplement characterization: `t ∈ Dᶜᶜ` iff every singleton `{w}` lies in `D`. -/
@[grind =] theorem mem_compl_compl_iff {D : TeamDownset α} {t : Set α} :
    t ∈ Dᶜᶜ ↔ ∀ w ∈ t, ({w} : Set α) ∈ D := by
  simp only [mem_compl_iff, Set.mem_singleton_iff, forall_eq, not_not]

/-- Principal flat downset `𝒫(s) = {t : Set α | t ⊆ s}` in `TeamDownset α`. -/
def powerset (s : Set α) : TeamDownset α :=
  ⟨⟨{t : Set α | t ⊆ s}, fun _ _ hst hts ↦ hst.trans hts⟩, Set.empty_subset s⟩

lemma powerset_def (s : Set α) : (powerset s : Set (Set α)) = {t : Set α | t ⊆ s} := rfl

@[simp, grind =] lemma mem_powerset {s t : Set α} : t ∈ powerset s ↔ t ⊆ s := Iff.rfl

@[simp] lemma powerset_empty : powerset (∅ : Set α) = ⊥ := ext fun _ ↦ Set.subset_empty_iff

@[simp] lemma powerset_univ : powerset (Set.univ : Set α) = ⊤ := ext fun _ ↦ by simp

@[simp] lemma powerset_inter (s t : Set α) : powerset (s ∩ t) = powerset s ⊓ powerset t :=
  ext fun _ ↦ Set.subset_inter_iff

@[simp, grind =] lemma powerset_le_powerset {s t : Set α} : powerset s ≤ powerset t ↔ s ⊆ t :=
  ⟨fun h ↦ h Set.Subset.rfl, fun hst _ hr ↦ hr.trans hst⟩

/-- Pseudocomplement of `powerset s` is `powerset sᶜ`. -/
@[simp] theorem compl_powerset (s : Set α) : (powerset s)ᶜ = powerset sᶜ :=
  ext fun _ ↦ by simp [Set.subset_def]

/-- Every principal downset `powerset s` is regular in `TeamDownset α`. -/
theorem isRegular_powerset (s : Set α) : Heyting.IsRegular (powerset s) := by
  rw [Heyting.isRegular_iff, compl_powerset, compl_powerset, compl_compl]

/-- Regularity in `TeamDownset α` is equivalent to flatness. -/
theorem isRegular_iff_flat {D : TeamDownset α} :
    Heyting.IsRegular D ↔ ∀ t : Set α, t ∈ D ↔ ∀ w ∈ t, ({w} : Set α) ∈ D := by
  rw [Heyting.isRegular_iff]
  refine ⟨fun h t ↦ ?_, fun h ↦ ext fun t ↦ by rw [mem_compl_compl_iff, h t]⟩
  calc t ∈ D ↔ t ∈ Dᶜᶜ := by rw [h]
    _ ↔ ∀ w ∈ t, ({w} : Set α) ∈ D := mem_compl_compl_iff

/-- A nonempty downset `D : TeamDownset α` is regular iff `D = powerset s` for some `s : Set α`. -/
theorem isRegular_iff_exists_powerset {D : TeamDownset α} :
    Heyting.IsRegular D ↔ ∃ s : Set α, D = powerset s := by
  refine ⟨fun hD ↦ ⟨{w : α | ({w} : Set α) ∈ D}, ext fun t ↦ ?_⟩,
    fun ⟨s, hs⟩ ↦ hs ▸ isRegular_powerset s⟩
  rw [isRegular_iff_flat.mp hD t, mem_powerset, Set.subset_def]; rfl

/-- Canonical order isomorphism `Heyting.Regular (TeamDownset α) ≃o Set α` (`D ↦ {w | {w} ∈ D}`). -/
def regularOrderIsoSet : Heyting.Regular (TeamDownset α) ≃o Set α where
  toFun D := {w : α | ({w} : Set α) ∈ D.1}
  invFun s := ⟨powerset s, isRegular_powerset s⟩
  left_inv D := Subtype.ext <| ext fun t ↦ by
    change t ∈ powerset {w : α | ({w} : Set α) ∈ D.1} ↔ t ∈ D.1
    rw [mem_powerset, Set.subset_def]; exact (isRegular_iff_flat.mp D.2 t).symm
  right_inv s := by ext w; change ({w} : Set α) ∈ powerset s ↔ w ∈ s; simp
  map_rel_iff' {D E} := by
    change ({w : α | ({w} : Set α) ∈ D.1} ⊆ {w : α | ({w} : Set α) ∈ E.1}) ↔ D.1 ≤ E.1
    exact ⟨fun h t ht ↦ (isRegular_iff_flat.mp E.2 t).mpr fun w hwt ↦
      h (D.1.mem_of_subset ht (Set.singleton_subset_iff.mpr hwt)), fun h _ hw ↦ h hw⟩

@[simp] lemma regularOrderIsoSet_apply (D : Heyting.Regular (TeamDownset α)) :
    regularOrderIsoSet D = {w : α | ({w} : Set α) ∈ (D : TeamDownset α)} := rfl

@[simp] lemma regularOrderIsoSet_symm_apply (s : Set α) :
    (regularOrderIsoSet.symm s : TeamDownset α) = powerset s := rfl

/-- An equivalence `e : α ≃ β` induces an order isomorphism `TeamDownset α ≃o TeamDownset β`. -/
def orderIsoOfEquiv {β : Type*} (e : α ≃ β) : TeamDownset α ≃o TeamDownset β where
  toFun D := ⟨⟨{t : Set β | e.symm '' t ∈ D},
    fun _ _ hst ht ↦ D.mem_of_subset ht (Set.image_mono hst)⟩, by simp⟩
  invFun E := ⟨⟨{s : Set α | e '' s ∈ E},
    fun _ _ hst ht ↦ E.mem_of_subset ht (Set.image_mono hst)⟩, by simp⟩
  left_inv D := ext fun s ↦ by
    change e.symm '' (e '' s) ∈ D ↔ s ∈ D; rw [show e.symm '' (e '' s) = s by ext x; simp]
  right_inv E := ext fun t ↦ by
    change e '' (e.symm '' t) ∈ E ↔ t ∈ E; rw [show e '' (e.symm '' t) = t by ext y; simp]
  map_rel_iff' {D₁ D₂} := by
    change (∀ t : Set β, e.symm '' t ∈ D₁ → e.symm '' t ∈ D₂) ↔ D₁ ≤ D₂
    refine ⟨fun h s hs ↦ ?_, fun h _ ht ↦ h ht⟩
    have heq : e.symm '' (e '' s) = s := by ext x; simp
    exact heq ▸ h (e '' s) (heq.symm ▸ hs)

@[simp] lemma mem_orderIsoOfEquiv_apply {β : Type*} (e : α ≃ β) (D : TeamDownset α) (t : Set β) :
    t ∈ orderIsoOfEquiv e D ↔ e.symm '' t ∈ D := Iff.rfl

@[simp] lemma mem_orderIsoOfEquiv_symm_apply {β : Type*} (e : α ≃ β) (E : TeamDownset β)
    (s : Set α) : s ∈ (orderIsoOfEquiv e).symm E ↔ e '' s ∈ E := Iff.rfl

/-- Canonical negative valuation on `TeamDownset (PropAssignment P)`. -/
def canonicalValuation (P : Type*) (p : P) : TeamDownset (PropAssignment P) :=
  powerset {w : PropAssignment P | w p = true}

lemma canonicalValuation_def (P : Type*) (p : P) :
    canonicalValuation P p = powerset {w : PropAssignment P | w p = true} := rfl

@[simp, grind =] lemma mem_canonicalValuation {P : Type*} (p : P) (t : PropTeam P) :
    t ∈ canonicalValuation P p ↔ ∀ w ∈ t, w p = true := Iff.rfl

/-- Every value of `TeamDownset.canonicalValuation P` is regular. -/
theorem isRegular_canonicalValuation (P : Type*) (p : P) :
    Heyting.IsRegular (canonicalValuation P p) := isRegular_powerset _

/-- Exact bridge between algebraic evaluation in `TeamDownset (PropAssignment P)` and
`IntFormula.TeamModels`. -/
theorem mem_eval_canonicalValuation_iff {P : Type*} (φ : IntFormula P) (t : PropTeam P) :
    t ∈ φ.eval (canonicalValuation P) ↔ φ.TeamModels t := by
  induction φ generalizing t with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- The Kreisel–Putnam axiom `kpAxiom` is algebraically valid in `TeamDownset α` for every `α`. -/
theorem heytingValid_kpAxiom (α : Type*) : HeytingValid (TeamDownset α) kpAxiom := fun v ↦ by
  rw [kpAxiom_def, IntFormula.eval_imp, himp_eq_top_iff]
  intro t ht
  simp only [IntFormula.eval_imp, IntFormula.eval_neg, IntFormula.eval_or, IntFormula.eval_var,
    mem_sup, mem_himp] at ht ⊢
  let s₀ : Set α := {w ∈ t | ({w} : Set α) ∉ v 0}
  rcases ht s₀ (fun _ hw ↦ hw.1) (mem_compl_iff.mpr fun _ hw ↦ hw.2) with h1 | h2
  · exact Or.inl fun _ hst hc ↦ (v 1).mem_of_subset h1 fun w hw ↦ ⟨hst hw, mem_compl_iff.mp hc w hw⟩
  · exact Or.inr fun _ hst hc ↦ (v 2).mem_of_subset h2 fun w hw ↦ ⟨hst hw, mem_compl_iff.mp hc w hw⟩

/-- Every negative-disjunction axiom `ndAxiom k` is algebraically valid in `TeamDownset α`. -/
theorem heytingValid_ndAxiom (α : Type*) (k : ℕ) : HeytingValid (TeamDownset α) (ndAxiom k) :=
  kpAxiom_heytingValid_imp_ndAxiom (heytingValid_kpAxiom α) k

/-- Finiteness of `TeamDownset α` whenever `α` is finite. -/
instance instFinite [Finite α] : Finite (TeamDownset α) :=
  Finite.of_injective (fun D : TeamDownset α ↦ (D : Set (Set α))) SetLike.coe_injective

/-- `Fintype` instance on `TeamDownset α` whenever `[Fintype α]`. -/
noncomputable instance instFintype [Fintype α] : Fintype (TeamDownset α) :=
  Fintype.ofFinite (TeamDownset α)

/-- Every finite nonempty downset algebra `TeamDownset α` is regularly generated. -/
theorem isRegularlyGenerated [Finite α] : Heyting.IsRegularlyGenerated (TeamDownset α) := by
  classical
  rw [Heyting.isRegularlyGenerated_iff_forall_mem_closure]; intro D
  have hfin : (D : Set (Set α)).Finite := Set.toFinite _
  let S : Finset (Set α) := hfin.toFinset
  have hDeq : D = S.sup powerset := le_antisymm
    (fun _ ht ↦ (Finset.le_sup (f := powerset) (hfin.mem_toFinset.mpr ht)) Set.Subset.rfl)
    (Finset.sup_le fun _ hu _ ht ↦ D.mem_of_subset (hfin.mem_toFinset.mp hu) ht)
  rw [hDeq]
  induction S using Finset.induction_on with
  | empty => exact (HeytingSubalgebra.closure _).bot_mem
  | insert u _ _ ih =>
    rw [Finset.sup_insert]
    exact (HeytingSubalgebra.closure _).sup_mem
      (HeytingSubalgebra.mem_closure_of_mem (isRegular_powerset u)) ih

/-- For nonempty `α`, the second-largest element (opremum) `{t | t ≠ Set.univ}`. -/
def opremum [Nonempty α] : TeamDownset α :=
  ⟨⟨{t : Set α | t ≠ Set.univ}, fun _ _ hst ht heq ↦ ht (Set.eq_univ_of_subset hst heq)⟩,
    Set.empty_ne_univ⟩

lemma opremum_def [Nonempty α] :
    (opremum : TeamDownset α).carrier = {t : Set α | t ≠ Set.univ} := rfl

@[simp, grind =] lemma mem_opremum [Nonempty α] {t : Set α} :
    t ∈ (opremum : TeamDownset α) ↔ t ≠ Set.univ := Iff.rfl

/-- For every nonempty `α`, `TeamDownset.opremum` is an opremum of `TeamDownset α`. -/
theorem isOpremum_opremum [Nonempty α] : HeytingAlgebra.IsOpremum (opremum : TeamDownset α) :=
  ⟨lt_of_le_of_ne le_top fun heq ↦
      (show Set.univ ≠ Set.univ from mem_opremum.mp (heq ▸ mem_top Set.univ)) rfl,
    fun D hD _ ht heq ↦ hD.ne <| ext fun s ↦
      ⟨fun _ ↦ trivial, fun _ ↦ D.mem_of_subset (heq ▸ ht) (Set.subset_univ s)⟩⟩

/-- Exact subdirect irreducibility criterion: `TeamDownset α` is subdirectly irreducible iff `α`
is nonempty. -/
theorem isSubdirectlyIrreducible_iff_nonempty :
    HeytingAlgebra.IsSubdirectlyIrreducible (TeamDownset α) ↔ Nonempty α := by
  refine ⟨fun ⟨s, hs⟩ ↦ ?_, fun _ ↦ ⟨opremum, isOpremum_opremum⟩⟩
  by_contra hempty; rw [not_nonempty_iff] at hempty
  exact hs.lt_top.ne <| ext fun t ↦
    ⟨fun _ ↦ trivial, fun _ ↦ (Set.eq_empty_of_isEmpty t).symm ▸ s.empty_mem⟩

end Basic

/-! ### Bridge to Finite Medvedev Frames `MedvedevFrame n` -/

section MedvedevBridge

/-- Every `TeamDownset (Fin n)` is regularly generated for all `n : ℕ`. -/
theorem _root_.isRegularlyGenerated_teamDownset_fin (n : ℕ) :
    Heyting.IsRegularlyGenerated (TeamDownset (Fin n)) := TeamDownset.isRegularlyGenerated

/-- Exact subdirect irreducibility criterion for `TeamDownset (Fin n)`: holds iff `0 < n`. -/
theorem _root_.isSubdirectlyIrreducible_teamDownset_fin_iff (n : ℕ) :
    HeytingAlgebra.IsSubdirectlyIrreducible (TeamDownset (Fin n)) ↔ 0 < n := by
  rw [TeamDownset.isSubdirectlyIrreducible_iff_nonempty, Fin.pos_iff_nonempty]

/-- For every `n > 0`, `TeamDownset (Fin n)` ($Dw^+(2^n)$) is subdirectly irreducible. -/
theorem _root_.isSubdirectlyIrreducible_teamDownset_fin {n : ℕ} (hn : 0 < n) :
    HeytingAlgebra.IsSubdirectlyIrreducible (TeamDownset (Fin n)) :=
  (isSubdirectlyIrreducible_teamDownset_fin_iff n).mpr hn

/-- Boundary counterexample: `TeamDownset (Fin 0)` ($Dw^+(2^0)$) is trivial and **not** subdirectly
irreducible. -/
theorem _root_.not_isSubdirectlyIrreducible_teamDownset_fin_zero :
    ¬ HeytingAlgebra.IsSubdirectlyIrreducible (TeamDownset (Fin 0)) := by
  rw [isSubdirectlyIrreducible_teamDownset_fin_iff]; decide

/-- Canonical order (hence Heyting) isomorphism `TeamDownset (Fin n) ≃o OrderDual (UpperSet
(MedvedevFrame n))` for every `n : ℕ`, sending `D ↦ D \ {∅}`. -/
noncomputable def orderIsoUpperSetMedvedevFrame (n : ℕ) :
    TeamDownset (Fin n) ≃o OrderDual (UpperSet (MedvedevFrame n)) :=
  let toM (t : Set (Fin n)) (ht : t.Nonempty) : MedvedevFrame n :=
    ⟨(Set.toFinite t).toFinset, let ⟨x, hx⟩ := ht; ⟨x, (Set.Finite.mem_toFinset _).mpr hx⟩⟩
  let coe_toM (t : Set (Fin n)) (ht : t.Nonempty) : ((toM t ht).1 : Set (Fin n)) = t :=
    Set.Finite.coe_toFinset _
  { toFun := fun D ↦ OrderDual.toDual
      ⟨{s : MedvedevFrame n | (s.1 : Set (Fin n)) ∈ D},
        fun _ _ hst hs ↦ D.mem_of_subset hs (Finset.coe_subset.mpr hst)⟩
    invFun := fun U ↦
      ⟨⟨{t : Set (Fin n) | t = ∅ ∨ ∃ s ∈ (OrderDual.ofDual U : UpperSet (MedvedevFrame n)),
            (s.1 : Set (Fin n)) = t},
        fun _ r hrt ht ↦ (Set.eq_empty_or_nonempty r).elim Or.inl fun hrne ↦
          ht.elim (fun h0 ↦ Or.inl (Set.subset_empty_iff.mp (h0 ▸ hrt))) fun ⟨_, hsU, hst⟩ ↦
            Or.inr ⟨toM r hrne,
              (OrderDual.ofDual U : UpperSet (MedvedevFrame n)).upper
                (Finset.coe_subset.mp ((coe_toM r hrne).symm ▸ hst ▸ hrt)) hsU,
              coe_toM r hrne⟩⟩, Or.inl rfl⟩
    left_inv := fun D ↦ ext fun t ↦ by
      change (t = ∅ ∨ ∃ s : MedvedevFrame n, (s.1 : Set (Fin n)) ∈ D ∧ (s.1 : Set (Fin n)) = t) ↔
        t ∈ D
      exact ⟨fun h ↦ h.elim (fun h0 ↦ h0 ▸ D.empty_mem) (fun ⟨_, hD, heq⟩ ↦ heq ▸ hD),
        fun ht ↦ (Set.eq_empty_or_nonempty t).elim Or.inl fun htne ↦
          Or.inr ⟨toM t htne, (coe_toM t htne).symm ▸ ht, coe_toM t htne⟩⟩
    right_inv := fun U ↦ OrderDual.ofDual.injective <| SetLike.ext fun s ↦ by
      change ((s.1 : Set (Fin n)) = ∅ ∨
          ∃ s' ∈ (OrderDual.ofDual U : UpperSet (MedvedevFrame n)),
            (s'.1 : Set (Fin n)) = (s.1 : Set (Fin n))) ↔
        s ∈ (OrderDual.ofDual U : UpperSet (MedvedevFrame n))
      exact ⟨fun h ↦ h.elim (fun h0 ↦ absurd (Finset.coe_eq_empty.mp h0) s.2.ne_empty)
        (fun ⟨_, hs', heq⟩ ↦ (MedvedevFrame.ext (Finset.coe_injective heq)) ▸ hs'),
        fun hs ↦ Or.inr ⟨s, hs, rfl⟩⟩
    map_rel_iff' := fun {D E} ↦ by
      change (∀ s : MedvedevFrame n, (s.1 : Set (Fin n)) ∈ D → (s.1 : Set (Fin n)) ∈ E) ↔ D ≤ E
      exact ⟨fun h t ht ↦ (Set.eq_empty_or_nonempty t).elim (fun h0 ↦ h0 ▸ E.empty_mem)
        fun htne ↦ coe_toM t htne ▸ h (toM t htne)
          ((coe_toM t htne).symm ▸ ht), fun h _ hs ↦ h hs⟩ }

@[simp] lemma mem_orderIsoUpperSetMedvedevFrame_apply (n : ℕ) (D : TeamDownset (Fin n))
    (s : MedvedevFrame n) :
    s ∈ (OrderDual.ofDual (orderIsoUpperSetMedvedevFrame n D) : UpperSet (MedvedevFrame n)) ↔
      (s.1 : Set (Fin n)) ∈ D := Iff.rfl

/-- Canonical order (hence Heyting) isomorphism `TeamDownset (Fin n) ≃o ClopenUpperSet
(MedvedevFrame n)` for any discrete topology on `MedvedevFrame n`. -/
noncomputable def orderIsoClopenUpperSetMedvedevFrame (n : ℕ)
    [TopologicalSpace (MedvedevFrame n)] [DiscreteTopology (MedvedevFrame n)] :
    TeamDownset (Fin n) ≃o ClopenUpperSet (MedvedevFrame n) :=
  (orderIsoUpperSetMedvedevFrame n).trans
    { toFun := fun U ↦ ⟨⟨(OrderDual.ofDual U : UpperSet (MedvedevFrame n)), isClopen_discrete _⟩,
        (OrderDual.ofDual U : UpperSet (MedvedevFrame n)).upper⟩
      invFun := fun U ↦ OrderDual.toDual ⟨(U : Set (MedvedevFrame n)), U.upper⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }

@[simp] lemma mem_orderIsoClopenUpperSetMedvedevFrame_apply (n : ℕ)
    [TopologicalSpace (MedvedevFrame n)] [DiscreteTopology (MedvedevFrame n)]
    (D : TeamDownset (Fin n)) (s : MedvedevFrame n) :
    s ∈ orderIsoClopenUpperSetMedvedevFrame n D ↔ (s.1 : Set (Fin n)) ∈ D := Iff.rfl

/-- Algebraic validity in `TeamDownset (Fin n)` coincides with Kripke validity on
`MedvedevFrame n`. -/
theorem heytingValid_fin_iff_kripkeValidOn_medvedevFrame {P : Type*} (n : ℕ) (φ : IntFormula P) :
    HeytingValid (TeamDownset (Fin n)) φ ↔ IntFormula.KripkeValidOn (MedvedevFrame n) φ := by
  rw [← heytingValid_dual_upperSet_iff_kripkeValidOn]
  exact OrderIso.heytingValid_iff (orderIsoUpperSetMedvedevFrame n) φ

/-- Membership in `mlLogic` is equivalent to validity in `TeamDownset (Fin n)` for all `n > 0`. -/
theorem _root_.mem_mlLogic_iff_forall_heytingValid_teamDownset {φ : IntFormula ℕ} :
    φ ∈ mlLogic ↔ ∀ n > 0, HeytingValid (TeamDownset (Fin n)) φ := by
  simp only [mem_mlLogic_iff, heytingValid_fin_iff_kripkeValidOn_medvedevFrame]

end MedvedevBridge
end TeamDownset

/-! ### Propositional Inquisitive Logic `inqB` and Closure / Separation Properties -/

section InqB

/-- Propositional inquisitive logic `inqB`: formulas supported by every team `t : PropTeam ℕ`. -/
def inqB : Set (IntFormula ℕ) := {φ : IntFormula ℕ | ∀ t : PropTeam ℕ, φ.TeamModels t}

lemma inqB_def : inqB = {φ : IntFormula ℕ | ∀ t : PropTeam ℕ, φ.TeamModels t} := rfl

@[simp, grind =] lemma mem_inqB_iff {φ : IntFormula ℕ} :
    φ ∈ inqB ↔ ∀ t : PropTeam ℕ, φ.TeamModels t := Iff.rfl

/-- A formula belongs to `inqB` iff it is supported by the universal team `Set.univ`. -/
theorem mem_inqB_iff_teamModels_univ {φ : IntFormula ℕ} : φ ∈ inqB ↔ φ.TeamModels Set.univ :=
  ⟨fun h ↦ h Set.univ, fun h t ↦ h.anti (Set.subset_univ t)⟩

/-- A formula belongs to `inqB` iff its evaluation under `canonicalValuation ℕ` equals `⊤`. -/
theorem mem_inqB_iff_eval_canonicalValuation_eq_top {φ : IntFormula ℕ} :
    φ ∈ inqB ↔ φ.eval (TeamDownset.canonicalValuation ℕ) = ⊤ :=
  ⟨fun h ↦ TeamDownset.ext fun t ↦ by simp [TeamDownset.mem_eval_canonicalValuation_iff, h t],
    fun h t ↦ (TeamDownset.mem_eval_canonicalValuation_iff φ t).mp (h ▸ TeamDownset.mem_top t)⟩

/-- Disjunction property of `inqB`: `φ ∨ ψ ∈ inqB ↔ φ ∈ inqB ∨ ψ ∈ inqB`. -/
theorem inqB_disjunction_property {φ ψ : IntFormula ℕ} :
    φ.or ψ ∈ inqB ↔ φ ∈ inqB ∨ ψ ∈ inqB := by
  simp only [mem_inqB_iff_teamModels_univ, IntFormula.teamModels_or]

/-- Every intuitionistically provable formula belongs to `inqB`. -/
theorem mem_inqB_of_intProvable {φ : IntFormula ℕ} (h : IntProvable ∅ φ) : φ ∈ inqB :=
  mem_inqB_iff_eval_canonicalValuation_eq_top.mpr
    (HeytingValid.of_intProvable h (TeamDownset.canonicalValuation ℕ))

/-- `ipcLogic` is contained in `inqB`. -/
theorem ipcLogic_subset_inqB : (ipcLogic : Set (IntFormula ℕ)) ⊆ inqB :=
  fun _ h ↦ mem_inqB_of_intProvable h

/-- `inqB` is closed under modus ponens. -/
theorem inqB_mp {φ ψ : IntFormula ℕ} (h₁ : φ.imp ψ ∈ inqB) (h₂ : φ ∈ inqB) : ψ ∈ inqB :=
  fun t ↦ h₁ t t Set.Subset.rfl (h₂ t)

/-- `inqB` is closed under arbitrary variable renamings `IntFormula.map`. -/
theorem inqB_map {φ : IntFormula ℕ} (h : φ ∈ inqB) (f : ℕ → ℕ) : φ.map f ∈ inqB :=
  fun t ↦ (IntFormula.teamModels_map_iff f t φ).mpr (h _)

/-- Atomic double-negation elimination `¬¬ p → p` belongs to `inqB` for every `p : ℕ`. -/
theorem dne_var_mem_inqB (p : ℕ) : ((IntFormula.var p).neg.neg.imp (IntFormula.var p)) ∈ inqB := by
  rw [mem_inqB_iff_eval_canonicalValuation_eq_top, IntFormula.eval_imp, IntFormula.eval_neg,
    IntFormula.eval_neg, IntFormula.eval_var, himp_eq_top_iff]
  exact (TeamDownset.isRegular_canonicalValuation ℕ p).eq.le

/-- Excluded middle `p₀ ∨ ¬ p₀` does not belong to `inqB`. -/
theorem em_var_not_mem_inqB :
    ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) ∉ inqB := fun h ↦ by
  let t : PropTeam ℕ := {fun _ ↦ true, fun _ ↦ false}
  rcases h t with h1 | h2
  · exact Bool.false_ne_true (h1 (fun _ ↦ false) (Or.inr rfl))
  · exact ((IntFormula.teamModels_neg_iff_forall_singleton t (IntFormula.var 0)).mp h2
      (fun _ ↦ true) (Or.inl rfl)) (by simp)

/-- Double-negation elimination for excluded middle `¬¬(p₀ ∨ ¬p₀) → (p₀ ∨ ¬p₀)` fails in `inqB`. -/
theorem dne_em_not_mem_inqB :
    let θ : IntFormula ℕ := (IntFormula.var 0).or (IntFormula.var 0).neg
    (θ.neg.neg.imp θ) ∉ inqB := by
  intro θ h
  have hnn : θ.neg.neg.TeamModels Set.univ := by
    rw [IntFormula.teamModels_neg_iff_forall_singleton]
    intro w _ hw; rw [IntFormula.teamModels_neg_iff_forall_singleton] at hw
    have hθ : θ.TeamModels {w} := by
      cases hw0 : w 0
      · right; rw [IntFormula.teamModels_neg_iff_forall_singleton]
        intro u hu huvar; subst hu; exact Bool.false_ne_true (hw0 ▸ huvar u rfl)
      · left; intro u hu; subst hu; exact hw0
    exact hw w rfl hθ
  exact em_var_not_mem_inqB
    (mem_inqB_iff_teamModels_univ.mpr (h Set.univ Set.univ Set.Subset.rfl hnn))

/-- `inqB` is NOT closed under uniform substitution (`IntFormula.bind`). -/
theorem not_closed_bind_inqB :
    ¬ ∀ φ ∈ inqB, ∀ σ : ℕ → IntFormula ℕ, φ.bind σ ∈ inqB := fun h ↦ by
  let θ : IntFormula ℕ := (IntFormula.var 0).or (IntFormula.var 0).neg
  have hsub := h ((IntFormula.var 0).neg.neg.imp (IntFormula.var 0))
    (dne_var_mem_inqB 0) (fun _ ↦ θ)
  exact dne_em_not_mem_inqB hsub

/-- Positive negative-disjunction scheme `ndPosAxiom k`:
`(p₀ → ⋁_{i ≤ k} p_{i+1}) → ⋁_{i ≤ k} (p₀ → p_{i+1})`. -/
def ndPosAxiom (k : ℕ) : IntFormula ℕ :=
  ((IntFormula.var 0).imp (IntFormula.bigOr (fun i ↦ IntFormula.var (i + 1)) k)).imp
    (IntFormula.bigOr (fun i ↦ (IntFormula.var 0).imp (IntFormula.var (i + 1))) k)

lemma ndPosAxiom_def (k : ℕ) : ndPosAxiom k =
    ((IntFormula.var 0).imp (IntFormula.bigOr (fun i ↦ IntFormula.var (i + 1)) k)).imp
      (IntFormula.bigOr (fun i ↦ (IntFormula.var 0).imp (IntFormula.var (i + 1))) k) := rfl

/-- Applying atomic negative substitution to `ndPosAxiom k` yields `ndAxiom k`. -/
@[simp] theorem bind_neg_ndPosAxiom (k : ℕ) :
    (ndPosAxiom k).bind (fun p ↦ (IntFormula.var p).neg) = ndAxiom k := by
  simp [ndPosAxiom_def, ndAxiom_def, IntFormula.bind_bigOr]

/-- Every positive `nd`-axiom `ndPosAxiom k` belongs to `inqB`. -/
theorem ndPosAxiom_mem_inqB (k : ℕ) : ndPosAxiom k ∈ inqB := fun _ s _ hs ↦ by
  rw [IntFormula.teamModels_bigOr_iff]
  let s₀ : PropTeam ℕ := {w ∈ s | w 0 = true}
  obtain ⟨i, hik, hi⟩ := (IntFormula.teamModels_bigOr_iff s₀ _ k).mp
    (hs s₀ (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.2))
  exact ⟨i, hik, fun _ hrs hr0 ↦ hi.anti fun w hwr ↦ ⟨hrs hwr, hr0 w hwr⟩⟩

end InqB

/-! ### Constructive Disjunctive Normal Form over `ndLogic` and `inqB` -/

section BigOrHelpers

private lemma eval_bigOr_eq_range_sup {P H : Type*} [HeytingAlgebra H] (v : P → H)
    (f : ℕ → IntFormula P) (k : ℕ) :
    (IntFormula.bigOr f k).eval v = (Finset.range (k + 1)).sup (fun i ↦ (f i).eval v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [IntFormula.bigOr_succ, IntFormula.eval_or, ih]
    symm; rw [Finset.range_add_one, Finset.sup_insert, sup_comm]

private lemma himp_finset_sup_le_of_ndPos {H : Type*} [HeytingAlgebra H]
    (hpos : ∀ k : ℕ, ∀ v : ℕ → H, (∀ p, Heyting.IsRegular (v p)) → (ndPosAxiom k).eval v = ⊤)
    {a : H} (ha : Heyting.IsRegular a) {S : Finset H} (hSne : S.Nonempty)
    (hS : ∀ r ∈ S, Heyting.IsRegular r) : a ⇨ S.sup id ≤ S.sup (fun r ↦ a ⇨ r) := by
  classical
  let l : List H := S.toList
  have hlen : 0 < l.length := let ⟨_, hx⟩ := hSne; List.length_pos_of_mem (Finset.mem_toList.mpr hx)
  let k : ℕ := l.length - 1
  have hk : k + 1 = l.length := by omega
  let v : ℕ → H := fun n ↦ match n with | 0 => a | i + 1 => if hi : i < l.length then l[i] else ⊥
  have hv_reg : ∀ n, Heyting.IsRegular (v n) := fun n ↦ by
    cases n with
    | zero => exact ha
    | succ i =>
      by_cases hi : i < l.length
      · simp only [v, hi, ↓reduceDIte]; exact hS _ (Finset.mem_toList.mp (List.getElem_mem hi))
      · simp only [v, hi, ↓reduceDIte]; exact Heyting.isRegular_bot
  have hval := hpos k v hv_reg
  rw [ndPosAxiom_def, IntFormula.eval_imp, IntFormula.eval_imp, IntFormula.eval_var,
    himp_eq_top_iff, eval_bigOr_eq_range_sup, eval_bigOr_eq_range_sup, hk] at hval
  have h1 : S.sup id ≤ (Finset.range l.length).sup (fun i ↦ (IntFormula.var (i + 1)).eval v) := by
    refine Finset.sup_le fun r hr ↦ ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Finset.mem_toList.mpr hr)
    have hi' : i < l.length := hi
    have hfi : (IntFormula.var (i + 1)).eval v = l[i] := by simp only [IntFormula.eval_var, v, hi',
      ↓reduceDIte]
    exact hfi ▸ Finset.le_sup (f := fun i ↦ (IntFormula.var (i + 1)).eval v)
      (Finset.mem_range.mpr hi')
  have h2 : (Finset.range l.length).sup
      (fun i ↦ ((IntFormula.var 0).imp (IntFormula.var (i + 1))).eval v) ≤
      S.sup (fun r ↦ a ⇨ r) := by
    refine Finset.sup_le fun i hi ↦ ?_
    have hi' : i < l.length := Finset.mem_range.mp hi
    have hfi : ((IntFormula.var 0).imp (IntFormula.var (i + 1))).eval v = a ⇨ l[i] := by
      simp only [IntFormula.eval_imp, IntFormula.eval_var, v, hi', ↓reduceDIte]
    exact hfi ▸ Finset.le_sup (f := fun r ↦ a ⇨ r) (Finset.mem_toList.mp (List.getElem_mem hi'))
  exact (himp_le_himp_left h1).trans (hval.trans h2)

private lemma ndPos_valid_of_ndAxiom {H : Type*} [HeytingAlgebra H]
    (hnd : ∀ k : ℕ, HeytingValid H (ndAxiom k)) (k : ℕ) (v : ℕ → H)
    (hv : ∀ p, Heyting.IsRegular (v p)) : (ndPosAxiom k).eval v = ⊤ := by
  have hval := hnd k (fun p ↦ (v p)ᶜ)
  rw [← bind_neg_ndPosAxiom k, IntFormula.eval_bind] at hval
  have hcongr : (fun p ↦ (IntFormula.var p).neg.eval (fun q ↦ (v q)ᶜ)) = v :=
    funext fun p ↦ by rw [IntFormula.eval_neg, IntFormula.eval_var]; exact (hv p).eq
  rwa [hcongr] at hval

end BigOrHelpers

namespace IntFormula
section DNF
variable {P : Type*}

/-- Right-associated disjunction of a list of intuitionistic formulas. -/
def listOr : List (IntFormula P) → IntFormula P
  | [] => .bot | [α] => α | α :: a :: as => α.or (listOr (a :: as))

@[simp] lemma listOr_nil : (listOr ([] : List (IntFormula P))) = .bot := rfl

@[simp] lemma listOr_singleton (α : IntFormula P) : listOr [α] = α := rfl

@[simp] lemma listOr_cons_cons (α β : IntFormula P) (as : List (IntFormula P)) :
    listOr (α :: β :: as) = α.or (listOr (β :: as)) := rfl

@[simp] lemma eval_listOr_cons {H : Type*} [HeytingAlgebra H] (v : P → H)
    (α : IntFormula P) (as : List (IntFormula P)) :
    (listOr (α :: as)).eval v = α.eval v ⊔ (listOr as).eval v := by
  cases as with | nil => simp | cons _ _ => rfl

@[simp] lemma eval_listOr_append {H : Type*} [HeytingAlgebra H] (v : P → H)
    (l₁ l₂ : List (IntFormula P)) :
    (listOr (l₁ ++ l₂)).eval v = (listOr l₁).eval v ⊔ (listOr l₂).eval v := by
  induction l₁ with | nil => simp | cons _ _ ih => simp [List.cons_append, ih, sup_assoc]

@[simp] lemma bind_listOr {Q : Type*} (σ : P → IntFormula Q) (l : List (IntFormula P)) :
    (listOr l).bind σ = listOr (l.map fun φ ↦ φ.bind σ) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    cases as with
    | nil => rfl
    | cons b bs =>
      change (a.or (listOr (b :: bs))).bind σ = (a.bind σ).or (listOr ((b :: bs).map _))
      simpa using ih

/-- Team semantics of `listOr l` for any nonempty list `l`. -/
theorem teamModels_listOr_iff (t : PropTeam P) {l : List (IntFormula P)} (hl : l ≠ []) :
    (listOr l).TeamModels t ↔ ∃ α ∈ l, α.TeamModels t := by
  induction l with
  | nil => exact absurd rfl hl
  | cons _ as ih =>
    cases as with
    | nil => simp
    | cons b bs => rw [listOr_cons_cons, teamModels_or, ih (List.cons_ne_nil b bs)]; simp

private lemma eval_listOr_eq_finset_sup_image {H : Type*} [HeytingAlgebra H] [DecidableEq H]
    (v : P → H) (l : List (IntFormula P)) :
    (listOr l).eval v = (l.map (·.eval v)).toFinset.sup id := by
  induction l with | nil => simp | cons _ _ ih => simp [ih]

private lemma eval_le_eval_listOr {H : Type*} [HeytingAlgebra H] (v : P → H)
    {l : List (IntFormula P)} {φ : IntFormula P} (hφ : φ ∈ l) : φ.eval v ≤ (listOr l).eval v := by
  induction l with
  | nil => cases hφ
  | cons _ _ ih =>
    rw [eval_listOr_cons]
    exact (List.mem_cons.mp hφ).elim (fun h ↦ h ▸ le_sup_left) fun h ↦ (ih h).trans le_sup_right

private lemma eval_listOr_eq_bigOr_fin {H : Type*} [HeytingAlgebra H] (v : P → H)
    (l : List (IntFormula P)) (n : ℕ) (hn : n + 1 = l.length) :
    (listOr l).eval v =
      (bigOr (fun i ↦ if h : i < n + 1 then l[i]'(hn ▸ h) else .bot) n).eval v := by
  rw [eval_bigOr_eq_range_sup]
  let f : ℕ → H := fun i ↦ (if h : i < n + 1 then l[i]'(hn ▸ h) else .bot).eval v
  have hf : ∀ i (hi : i < n + 1), f i = (l[i]'(hn ▸ hi)).eval v := fun i hi ↦ by
    simp only [f, hi, ↓reduceDIte]
  have hsub : ∀ {m : List (IntFormula P)}, (∀ φ ∈ m, φ ∈ l) →
      (listOr m).eval v ≤ (Finset.range (n + 1)).sup f := by
    intro m hm; induction m with
    | nil => simp
    | cons a as ih =>
      rw [eval_listOr_cons]
      refine sup_le ?_ (ih fun φ hφ ↦ hm φ (List.mem_cons_of_mem a hφ))
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (hm a List.mem_cons_self)
      exact (hf i (hn.symm ▸ hi)) ▸ Finset.le_sup (f := f) (Finset.mem_range.mpr (hn.symm ▸ hi))
  exact le_antisymm (hsub fun _ h ↦ h) (Finset.sup_le fun i hi ↦ by
    have hi' : i < n + 1 := Finset.mem_range.mp hi
    change f i ≤ _; rw [hf i hi']; exact eval_le_eval_listOr v (List.getElem_mem (hn ▸ hi')))

/-- Pairwise conjunction of two resolution lists: `{α ∧ β | α ∈ l₁, β ∈ l₂}`. -/
def andResolutions (l₁ l₂ : List (IntFormula P)) : List (IntFormula P) :=
  l₁.flatMap fun α ↦ l₂.map fun β ↦ α.and β

/-- Implication resolution list expanding `(⋁ l₁) → (⋁ l₂)` into standard formulas. -/
def impResolutions : List (IntFormula P) → List (IntFormula P) → List (IntFormula P)
  | [], _ => [.top] | [α], l₂ => l₂.map fun β ↦ α.imp β
  | α :: a :: as, l₂ => andResolutions (l₂.map fun β ↦ α.imp β) (impResolutions (a :: as) l₂)

/-- Constructive Ciardelli resolutions `φ.dnfResolutions`: a nonempty list of standard
(disjunction-free) formulas equivalent in `inqB` (and under negative substitution in `ndLogic`)
to `φ`. -/
def dnfResolutions : IntFormula P → List (IntFormula P)
  | .var p => [.var p] | .bot => [.bot]
  | .and ψ χ => andResolutions ψ.dnfResolutions χ.dnfResolutions
  | .or ψ χ => ψ.dnfResolutions ++ χ.dnfResolutions
  | .imp ψ χ => impResolutions ψ.dnfResolutions χ.dnfResolutions

private lemma andResolutions_ne_nil {l₁ l₂ : List (IntFormula P)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    andResolutions l₁ l₂ ≠ [] := by
  cases l₁ with
  | nil => exact absurd rfl h₁
  | cons _ _ => cases l₂ with | nil => exact absurd rfl h₂ | cons _ _ => simp [andResolutions]

private lemma impResolutions_ne_nil {l₁ l₂ : List (IntFormula P)} (h₂ : l₂ ≠ []) :
    impResolutions l₁ l₂ ≠ [] := by
  induction l₁ with
  | nil => simp [impResolutions]
  | cons _ as ih =>
    cases as with
    | nil => simp [impResolutions, h₂]
    | cons _ _ => exact andResolutions_ne_nil (by simp [h₂]) ih

/-- `φ.dnfResolutions` is always nonempty. -/
theorem dnfResolutions_ne_nil (φ : IntFormula P) : φ.dnfResolutions ≠ [] := by
  induction φ with
  | var _ | bot => simp [dnfResolutions] | and _ _ ih₁ ih₂ => exact andResolutions_ne_nil ih₁ ih₂
  | or _ _ ih₁ _ => simp [dnfResolutions, ih₁] | imp _ _ _ ih₂ => exact impResolutions_ne_nil ih₂

private lemma isStandard_andResolutions {l₁ l₂ : List (IntFormula P)}
    (h₁ : ∀ α ∈ l₁, α.IsStandard) (h₂ : ∀ β ∈ l₂, β.IsStandard) :
    ∀ γ ∈ andResolutions l₁ l₂, γ.IsStandard := fun _ hγ ↦ by
  simp only [andResolutions, List.mem_flatMap, List.mem_map] at hγ
  rcases hγ with ⟨α, hα, β, hβ, rfl⟩; exact ⟨h₁ α hα, h₂ β hβ⟩

private lemma isStandard_impResolutions {l₁ l₂ : List (IntFormula P)}
    (h₁ : ∀ α ∈ l₁, α.IsStandard) (h₂ : ∀ β ∈ l₂, β.IsStandard) :
    ∀ γ ∈ impResolutions l₁ l₂, γ.IsStandard := by
  induction l₁ with
  | nil =>
    intro γ hγ; simp only [impResolutions, List.mem_singleton] at hγ; exact hγ ▸ isStandard_top
  | cons a as ih =>
    have hmap : ∀ γ ∈ l₂.map (a.imp ·), γ.IsStandard := fun _ hγ ↦ by
      rcases List.mem_map.mp hγ with ⟨β, hβ, rfl⟩; exact ⟨h₁ a List.mem_cons_self, h₂ β hβ⟩
    cases as with
    | nil => exact hmap
    | cons _ _ =>
      exact isStandard_andResolutions hmap (ih fun x hx ↦ h₁ x (List.mem_cons_of_mem a hx))

/-- Every resolution in `φ.dnfResolutions` is a standard (disjunction-free) formula. -/
theorem isStandard_of_mem_dnfResolutions {φ : IntFormula P} {α : IntFormula P}
    (hα : α ∈ φ.dnfResolutions) : α.IsStandard := by
  induction φ generalizing α with
  | var _ | bot => simp only [dnfResolutions, List.mem_singleton] at hα; exact hα ▸ trivial
  | and _ _ ih₁ ih₂ => exact isStandard_andResolutions (fun _ ↦ ih₁) (fun _ ↦ ih₂) α hα
  | or _ _ ih₁ ih₂ => simp only [dnfResolutions, List.mem_append] at hα; exact hα.elim ih₁ ih₂
  | imp _ _ ih₁ ih₂ => exact isStandard_impResolutions (fun _ ↦ ih₁) (fun _ ↦ ih₂) α hα

private lemma eval_listOr_map_and {H : Type*} [HeytingAlgebra H] (v : P → H)
    (α : IntFormula P) (l : List (IntFormula P)) :
    (listOr (l.map fun β ↦ α.and β)).eval v = α.eval v ⊓ (listOr l).eval v := by
  induction l with | nil => simp | cons _ _ ih => simp [ih, inf_sup_left]

private lemma eval_listOr_andResolutions {H : Type*} [HeytingAlgebra H] (v : P → H)
    (l₁ l₂ : List (IntFormula P)) :
    (listOr (andResolutions l₁ l₂)).eval v = (listOr l₁).eval v ⊓ (listOr l₂).eval v := by
  induction l₁ with
  | nil => simp [andResolutions]
  | cons a as ih =>
    change (listOr (l₂.map (fun β ↦ a.and β) ++ andResolutions as l₂)).eval v = _
    rw [eval_listOr_append, eval_listOr_map_and, ih, eval_listOr_cons, inf_sup_right]

private lemma himp_listOr_eq_of_ndAxiom {H : Type*} [HeytingAlgebra H]
    (hnd : ∀ k : ℕ, HeytingValid H (ndAxiom k))
    {v : P → H} (a : IntFormula P) (ha : Heyting.IsRegular (a.eval v))
    {l : List (IntFormula P)} (hl : l ≠ []) (hlreg : ∀ β ∈ l, Heyting.IsRegular (β.eval v)) :
    (listOr (l.map fun β ↦ a.imp β)).eval v = a.eval v ⇨ (listOr l).eval v := by
  classical
  let S : Finset H := (l.map (·.eval v)).toFinset
  have hSne : S.Nonempty := by
    cases l with
    | nil => exact absurd rfl hl
    | cons b _ => exact ⟨b.eval v, List.mem_toFinset.mpr (List.mem_map_of_mem List.mem_cons_self)⟩
  have hSreg : ∀ r ∈ S, Heyting.IsRegular r := fun _ hr ↦ by
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr); exact hlreg β hβ
  have hmap_eq : ((l.map fun β ↦ a.imp β).map (·.eval v)).toFinset = S.image (a.eval v ⇨ ·) := by
    ext x; simp [S]
  rw [eval_listOr_eq_finset_sup_image, eval_listOr_eq_finset_sup_image, hmap_eq, Finset.sup_image]
  exact le_antisymm
    (Finset.sup_le fun _ hr ↦ himp_le_himp_left (Finset.le_sup (f := id) hr))
    (himp_finset_sup_le_of_ndPos (ndPos_valid_of_ndAxiom hnd) ha hSne hSreg)

private lemma eval_listOr_impResolutions {H : Type*} [HeytingAlgebra H]
    (hnd : ∀ k : ℕ, HeytingValid H (ndAxiom k))
    {v : P → H} {l₁ l₂ : List (IntFormula P)} (hl₂ : l₂ ≠ [])
    (h₁ : ∀ α ∈ l₁, Heyting.IsRegular (α.eval v))
    (h₂ : ∀ β ∈ l₂, Heyting.IsRegular (β.eval v)) :
    (listOr (impResolutions l₁ l₂)).eval v = (listOr l₁).eval v ⇨ (listOr l₂).eval v := by
  induction l₁ with
  | nil => simp [impResolutions]
  | cons a as ih => cases as with
    | nil =>
      simpa [impResolutions] using himp_listOr_eq_of_ndAxiom hnd a (h₁ a List.mem_cons_self) hl₂ h₂
    | cons b bs =>
      have hstep : (listOr (impResolutions (a :: b :: bs) l₂)).eval v =
          (listOr (l₂.map fun β ↦ a.imp β)).eval v ⊓
          (listOr (impResolutions (b :: bs) l₂)).eval v := eval_listOr_andResolutions v _ _
      rw [hstep, himp_listOr_eq_of_ndAxiom hnd a (h₁ a List.mem_cons_self) hl₂ h₂,
        ih (fun α hα ↦ h₁ α (List.mem_cons_of_mem a hα))]
      exact (sup_himp_distrib (a.eval v) ((listOr (b :: bs)).eval v) ((listOr l₂).eval v)).symm

/-- General algebraic Disjunctive Normal Form: in any Heyting algebra `H` validating `ndAxiom k`
for all `k : ℕ`, under any negative valuation `v : P → H`, every formula `φ` evaluates identically
to `listOr φ.dnfResolutions`. -/
theorem eval_eq_eval_listOr_dnfResolutions {H : Type*} [HeytingAlgebra H]
    (hnd : ∀ k : ℕ, HeytingValid H (ndAxiom k)) {v : P → H}
    (hv : ∀ p, Heyting.IsRegular (v p)) (φ : IntFormula P) :
    φ.eval v = (listOr φ.dnfResolutions).eval v := by
  induction φ with
  | var _ | bot => simp [dnfResolutions]
  | and _ _ ih₁ ih₂ =>
    change _ ⊓ _ = (listOr (andResolutions _ _)).eval v; rw [eval_listOr_andResolutions, ih₁, ih₂]
  | or _ _ ih₁ ih₂ =>
    change _ ⊔ _ = (listOr (_ ++ _)).eval v; rw [eval_listOr_append, ih₁, ih₂]
  | imp _ χ ih₁ ih₂ =>
    change _ ⇨ _ = (listOr (impResolutions _ _)).eval v
    rw [eval_listOr_impResolutions hnd (dnfResolutions_ne_nil χ)
      (fun _ hα ↦ (isStandard_of_mem_dnfResolutions hα).isRegular_eval hv)
      (fun _ hβ ↦ (isStandard_of_mem_dnfResolutions hβ).isRegular_eval hv), ih₁, ih₂]

/-- Team-semantics DNF membership: `t ⊨ φ` iff some standard resolution `α ∈ φ.dnfResolutions`
satisfies `t ⊨ α`. -/
theorem teamModels_iff_exists_mem_dnfResolutions (φ : IntFormula P) (t : PropTeam P) :
    φ.TeamModels t ↔ ∃ α ∈ φ.dnfResolutions, α.TeamModels t := by
  rw [← TeamDownset.mem_eval_canonicalValuation_iff,
    eval_eq_eval_listOr_dnfResolutions (TeamDownset.heytingValid_ndAxiom _)
      (TeamDownset.isRegular_canonicalValuation P) φ,
    TeamDownset.mem_eval_canonicalValuation_iff, teamModels_listOr_iff t (dnfResolutions_ne_nil φ)]

end DNF
end IntFormula

section SyntacticDNFAndCiardelli

private lemma isRegular_mk_neg {Γ : Set (IntFormula ℕ)} (φ : IntFormula ℕ) :
    Heyting.IsRegular (IntLindenbaum.mk Γ φ.neg) := by
  rw [← IntLindenbaum.eval_mk_var φ.neg, IntFormula.eval_neg, IntLindenbaum.eval_mk_var]
  exact Heyting.isRegular_compl _

private lemma eval_negSubst_lindenbaum (L : IntermediateLogic) (φ : IntFormula ℕ) :
    φ.eval (fun p ↦ IntLindenbaum.mk (L : Set (IntFormula ℕ)) (IntFormula.var p).neg) =
      IntLindenbaum.mk (L : Set (IntFormula ℕ)) (φ.bind fun p ↦ (IntFormula.var p).neg) := by
  rw [← IntLindenbaum.eval_mk_var (φ.bind fun p ↦ (IntFormula.var p).neg), IntFormula.eval_bind]
  exact IntFormula.eval_congr fun p _ ↦ (IntLindenbaum.eval_mk_var (IntFormula.var p).neg).symm

private lemma mk_eq_iff_biimp_mem (L : IntermediateLogic) (φ ψ : IntFormula ℕ) :
    IntLindenbaum.mk (L : Set (IntFormula ℕ)) φ = IntLindenbaum.mk (L : Set (IntFormula ℕ)) ψ ↔
      φ.biimp ψ ∈ L := by
  rw [← IntermediateLogic.intProvable_iff_mem, ← IntLindenbaum.mk_eq_top_iff,
    ← IntLindenbaum.eval_mk_var (φ.biimp ψ), IntFormula.eval_biimp_eq_top_iff,
    IntLindenbaum.eval_mk_var, IntLindenbaum.eval_mk_var]

private lemma exists_dnf_bigOr_eval_eq (φ : IntFormula ℕ) :
    ∃ (n : ℕ) (α : Fin (n + 1) → IntFormula ℕ), (∀ i, (α i).IsStandard) ∧
      ∀ {H : Type*} [HeytingAlgebra H] {v : ℕ → H},
        (∀ k : ℕ, HeytingValid H (ndAxiom k)) → (∀ p, Heyting.IsRegular (v p)) →
        φ.eval v =
          (IntFormula.bigOr (fun i ↦ if h : i < n + 1 then α ⟨i, h⟩ else .bot) n).eval v := by
  let l := φ.dnfResolutions
  have hlen : 0 < l.length := List.length_pos_of_ne_nil (IntFormula.dnfResolutions_ne_nil φ)
  let n : ℕ := l.length - 1
  have hn : n + 1 = l.length := by omega
  exact ⟨n, fun i ↦ l[i.1]'(hn ▸ i.2),
    fun i ↦ IntFormula.isStandard_of_mem_dnfResolutions (List.getElem_mem _),
    fun hnd hv ↦ (IntFormula.eval_eq_eval_listOr_dnfResolutions hnd hv φ).trans
      (IntFormula.eval_listOr_eq_bigOr_fin _ l n hn)⟩

/-- Syntactic Disjunctive Normal Form in `ndLogic`: under atomic negative substitution, every
formula `φ` is provably equivalent in `ndLogic` to `listOr φ.dnfResolutions`. -/
theorem biimp_listOr_dnfResolutions_negSubst_mem_ndLogic (φ : IntFormula ℕ) :
    (φ.biimp (IntFormula.listOr φ.dnfResolutions)).bind (fun p ↦ (IntFormula.var p).neg) ∈
      ndLogic := by
  have heq := IntFormula.eval_eq_eval_listOr_dnfResolutions
    (fun k ↦ IntLindenbaum.heytingValid_of_mem ndLogic (ndAxiom_mem_ndLogic k))
    (fun p ↦ isRegular_mk_neg (IntFormula.var p)) φ
  rw [eval_negSubst_lindenbaum ndLogic φ,
    eval_negSubst_lindenbaum ndLogic (IntFormula.listOr φ.dnfResolutions)] at heq
  exact (mk_eq_iff_biimp_mem ndLogic _ _).mp heq

/-- Syntactic Disjunctive Normal Form in `ndLogic` using `IntFormula.bigOr` over `Fin (n + 1)`
standard disjuncts. -/
theorem exists_dnf_standard_ndLogic (φ : IntFormula ℕ) :
    ∃ (n : ℕ) (α : Fin (n + 1) → IntFormula ℕ),
      (∀ i, (α i).IsStandard) ∧
      (φ.biimp (IntFormula.bigOr
        (fun i ↦ if h : i < n + 1 then α ⟨i, h⟩ else .bot) n)).bind
        (fun p ↦ (IntFormula.var p).neg) ∈ ndLogic := by
  obtain ⟨n, α, hstd, heval⟩ := exists_dnf_bigOr_eval_eq φ
  refine ⟨n, α, hstd, (mk_eq_iff_biimp_mem ndLogic _ _).mp ?_⟩
  have heq := heval (fun k ↦ IntLindenbaum.heytingValid_of_mem ndLogic (ndAxiom_mem_ndLogic k))
    (fun p ↦ isRegular_mk_neg (IntFormula.var p))
  rwa [eval_negSubst_lindenbaum ndLogic, eval_negSubst_lindenbaum ndLogic] at heq

/-- Syntactic Disjunctive Normal Form in `ndLogic` in negated form: under atomic negative
substitution, every formula `φ` is equivalent in `ndLogic` to a disjunction of negated formulas. -/
theorem exists_dnf_neg_ndLogic (φ : IntFormula ℕ) :
    ∃ (n : ℕ) (θ : Fin (n + 1) → IntFormula ℕ),
      (φ.bind (fun p ↦ (IntFormula.var p).neg)).biimp
        (IntFormula.bigOr (fun i ↦ if h : i < n + 1 then (θ ⟨i, h⟩).neg else .bot) n) ∈
        ndLogic := by
  obtain ⟨n, α, hstd, hbi⟩ := exists_dnf_standard_ndLogic φ
  let σ : ℕ → IntFormula ℕ := fun p ↦ (IntFormula.var p).neg
  let θ : Fin (n + 1) → IntFormula ℕ := fun i ↦ ((α i).bind σ).neg
  refine ⟨n, θ, (mk_eq_iff_biimp_mem ndLogic _ _).mp ?_⟩
  have hbi' := (mk_eq_iff_biimp_mem ndLogic (φ.bind σ)
    ((IntFormula.bigOr (fun i ↦ if h : i < n + 1 then α ⟨i, h⟩ else .bot) n).bind σ)).mpr hbi
  rw [hbi', IntFormula.bind_bigOr, ← IntLindenbaum.eval_mk_var, ← IntLindenbaum.eval_mk_var,
    eval_bigOr_eq_range_sup, eval_bigOr_eq_range_sup]
  refine Finset.sup_congr rfl fun i hi ↦ ?_
  have hi' : i < n + 1 := Finset.mem_range.mp hi
  simp only [hi', ↓reduceDIte]
  let mkV : ℕ → IntLindenbaum (ndLogic : Set (IntFormula ℕ)) :=
    fun p ↦ IntLindenbaum.mk (ndLogic : Set (IntFormula ℕ)) (.var p)
  have hreg : Heyting.IsRegular (((α ⟨i, hi'⟩).bind σ).eval mkV) := by
    rw [IntFormula.eval_bind]
    exact (hstd ⟨i, hi'⟩).isRegular_eval fun _ ↦ by
      rw [IntFormula.eval_neg, IntFormula.eval_var]; exact Heyting.isRegular_compl _
  exact hreg.eq.symm

/-- **Disjunctive Normal Form Theorem** for propositional inquisitive logic `inqB`: every formula
`φ : IntFormula ℕ` is equivalent in `inqB` to a finite disjunction of standard formulas. -/
theorem exists_dnf_standard_inqB (φ : IntFormula ℕ) :
    ∃ (n : ℕ) (α : Fin (n + 1) → IntFormula ℕ),
      (∀ i, (α i).IsStandard) ∧
      φ.biimp (IntFormula.bigOr
        (fun i ↦ if h : i < n + 1 then α ⟨i, h⟩ else .bot) n) ∈ inqB := by
  obtain ⟨n, α, hstd, heval⟩ := exists_dnf_bigOr_eval_eq φ
  refine ⟨n, α, hstd, ?_⟩
  rw [mem_inqB_iff_eval_canonicalValuation_eq_top, IntFormula.eval_biimp_eq_top_iff]
  exact heval (TeamDownset.heytingValid_ndAxiom _) (TeamDownset.isRegular_canonicalValuation ℕ)

private theorem mem_inqB_of_negSubst_mem_mlLogic {φ : IntFormula ℕ}
    (h : φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ mlLogic) : φ ∈ inqB := by
  classical
  let S : Finset ℕ := φ.varList.toFinset
  let A : Type := S → Bool
  let restrict : PropAssignment ℕ → A := fun w p ↦ w p.1
  let v : ℕ → TeamDownset A := fun p ↦
    if hp : p ∈ S then TeamDownset.powerset {u : A | u ⟨p, hp⟩ = true} else ⊥
  have hv_reg : ∀ p, Heyting.IsRegular (v p) := fun p ↦ by
    by_cases hp : p ∈ S <;> simp only [v, hp, ↓reduceDIte]
    · exact TeamDownset.isRegular_powerset _
    · exact Heyting.isRegular_bot
  have hbridge : ∀ ψ : IntFormula ℕ, ψ.varSet ⊆ (S : Set ℕ) → ∀ t : PropTeam ℕ,
      ψ.TeamModels t ↔ (restrict '' t) ∈ ψ.eval v := by
    intro ψ hψ t; induction ψ generalizing t with
    | var p =>
      have hp : p ∈ S := hψ (by simp)
      change (∀ w ∈ t, w p = true) ↔ restrict '' t ∈ v p
      rw [show v p = TeamDownset.powerset {u : A | u ⟨p, hp⟩ = true} by simp [v, hp]]
      exact ⟨by rintro hw _ ⟨w, hwt, rfl⟩; exact hw w hwt,
        fun hu w hwt ↦ hu (Set.mem_image_of_mem restrict hwt)⟩
    | bot => simp
    | and _ _ ih₁ ih₂ =>
      rw [IntFormula.varSet_and, Set.union_subset_iff] at hψ; simp [ih₁ hψ.1, ih₂ hψ.2]
    | or _ _ ih₁ ih₂ =>
      rw [IntFormula.varSet_or, Set.union_subset_iff] at hψ; simp [ih₁ hψ.1, ih₂ hψ.2]
    | imp _ _ ih₁ ih₂ =>
      rw [IntFormula.varSet_imp, Set.union_subset_iff] at hψ
      simp only [IntFormula.teamModels_imp, IntFormula.eval_imp, TeamDownset.mem_himp]
      refine ⟨fun himp r hr hψr ↦ ?_, fun himp s hst hsψ ↦
        (ih₂ hψ.2 s).mpr (himp (restrict '' s) (Set.image_mono hst) ((ih₁ hψ.1 s).mp hsψ))⟩
      have himg : restrict '' (t ∩ restrict ⁻¹' r) = r := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hr]
      rw [← himg] at hψr ⊢
      exact (ih₂ hψ.2 _).mp (himp _ Set.inter_subset_left ((ih₁ hψ.1 _).mpr hψr))
  have hml_A : HeytingValid (TeamDownset A) (φ.bind fun p ↦ (IntFormula.var p).neg) :=
    (OrderIso.heytingValid_iff (TeamDownset.orderIsoOfEquiv (Fintype.equivFin A)) _).mpr
      (mem_mlLogic_iff_forall_heytingValid_teamDownset.mp h (Fintype.card A)
        (Fintype.card_pos_iff.mpr ⟨fun _ ↦ false⟩))
  have heval_top : φ.eval v = ⊤ := by
    have hval := hml_A (fun p ↦ (v p)ᶜ); rw [IntFormula.eval_bind] at hval
    have hc : (fun p ↦ (IntFormula.var p).neg.eval (fun q ↦ (v q)ᶜ)) = v :=
      funext fun p ↦ by rw [IntFormula.eval_neg, IntFormula.eval_var]; exact (hv_reg p).eq
    rwa [hc] at hval
  exact fun t ↦ (hbridge φ (fun _ hp ↦ Finset.mem_coe.mpr
    (List.mem_toFinset.mpr (IntFormula.mem_varList_iff.mpr hp))) t).mpr
    (heval_top ▸ TeamDownset.mem_top _)

private theorem negSubst_mem_ndLogic_of_mem_inqB {φ : IntFormula ℕ} (hφ : φ ∈ inqB) :
    φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ ndLogic := by
  obtain ⟨α, hα_mem, hα_univ⟩ :=
    (IntFormula.teamModels_iff_exists_mem_dnfResolutions φ Set.univ).mp (hφ Set.univ)
  have hα_std : α.IsStandard := IntFormula.isStandard_of_mem_dnfResolutions hα_mem
  have hcl : ClassicIntProvable (∅ : Set (IntFormula ℕ)) α :=
    (heytingValid_bool_iff_classicIntProvable α).mp fun w ↦
      (hα_std.teamModels_iff_forall_eval Set.univ).mp hα_univ w trivial
  have hnn : IntProvable (∅ : Set (IntFormula ℕ)) α.neg.neg := by
    simpa using ClassicIntProvable.iff_intProvable_double_neg.mp hcl
  have hα_ipc : IntProvable (∅ : Set (IntFormula ℕ)) (α.bind fun p ↦ (IntFormula.var p).neg) := by
    rw [IntProvable.iff_forall_eval_eq_top]; intro H _ v _
    have hreg : Heyting.IsRegular ((α.bind fun p ↦ (IntFormula.var p).neg).eval v) := by
      rw [IntFormula.eval_bind]
      exact hα_std.isRegular_eval fun _ ↦ by
        rw [IntFormula.eval_neg, IntFormula.eval_var]; exact Heyting.isRegular_compl _
    have hnn_top : ((α.bind fun p ↦ (IntFormula.var p).neg).eval v)ᶜᶜ = ⊤ := by
      have hb : IntProvable (∅ : Set (IntFormula ℕ))
          ((α.bind fun p ↦ (IntFormula.var p).neg).neg.neg) := by
        simpa [IntFormula.neg_def] using hnn.bind (fun p ↦ (IntFormula.var p).neg)
      simpa using HeytingValid.of_intProvable hb v
    rwa [hreg.eq] at hnn_top
  have hdisj_ipc : IntProvable (∅ : Set (IntFormula ℕ))
      ((IntFormula.listOr φ.dnfResolutions).bind fun p ↦ (IntFormula.var p).neg) := by
    rw [IntProvable.iff_forall_eval_eq_top]; intro H _ v _
    have hα_top : α.eval (fun p ↦ (IntFormula.var p).neg.eval v) = ⊤ := by
      have := HeytingValid.of_intProvable hα_ipc v; rwa [IntFormula.eval_bind] at this
    rw [IntFormula.eval_bind]
    exact top_unique (hα_top ▸ IntFormula.eval_le_eval_listOr _ hα_mem)
  exact ndLogic.mp_mem (ndLogic.mp_mem (ndLogic.intProvable_mem (.axC2 _ _))
    (biimp_listOr_dnfResolutions_negSubst_mem_ndLogic φ)) (ndLogic.intProvable_mem hdisj_ipc)

/-- **Ciardelli's Theorem**: For every intermediate logic `L` satisfying `ndLogic ≤ L ≤ mlLogic`,
the negative variant `{φ | φ.bind (fun p ↦ (.var p).neg) ∈ L}` coincides with `inqB`. -/
theorem dnaVariant_eq_inqB_of_ndLogic_le_of_le_mlLogic (L : IntermediateLogic)
    (hnd : ndLogic ≤ L) (hml : L ≤ mlLogic) :
    {φ : IntFormula ℕ | φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ L} = inqB := by
  ext φ
  exact ⟨fun h ↦ mem_inqB_of_negSubst_mem_mlLogic (hml h),
    fun h ↦ hnd (negSubst_mem_ndLogic_of_mem_inqB h)⟩

/-- Negative variant of `ndLogic` equals `inqB`. -/
theorem dnaVariant_ndLogic_eq_inqB :
    {φ : IntFormula ℕ | φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ ndLogic} = inqB :=
  dnaVariant_eq_inqB_of_ndLogic_le_of_le_mlLogic ndLogic le_rfl
    (ndLogic_le_kpLogic.trans kpLogic_le_mlLogic)

/-- Negative variant of `kpLogic` equals `inqB`. -/
theorem dnaVariant_kpLogic_eq_inqB :
    {φ : IntFormula ℕ | φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ kpLogic} = inqB :=
  dnaVariant_eq_inqB_of_ndLogic_le_of_le_mlLogic kpLogic ndLogic_le_kpLogic kpLogic_le_mlLogic

/-- Negative variant of `mlLogic` equals `inqB`. -/
theorem dnaVariant_mlLogic_eq_inqB :
    {φ : IntFormula ℕ | φ.bind (fun p ↦ (IntFormula.var p).neg) ∈ mlLogic} = inqB :=
  dnaVariant_eq_inqB_of_ndLogic_le_of_le_mlLogic mlLogic
    (ndLogic_le_kpLogic.trans kpLogic_le_mlLogic) le_rfl

end SyntacticDNFAndCiardelli

/-! ### Finite Join-of-Regulars Characterization of `regularClosure` -/

section RegularClosureJoin
variable {H : Type*} [HeytingAlgebra H]

private lemma finset_sup_mem_regularClosure (S : Finset H)
    (hS : ∀ r ∈ S, Heyting.IsRegular r) : S.sup id ∈ HeytingSubalgebra.regularClosure H := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (HeytingSubalgebra.regularClosure H).bot_mem
  | insert a T _ ih =>
    rw [Finset.sup_insert]
    exact (HeytingSubalgebra.regularClosure H).sup_mem
      (HeytingSubalgebra.mem_closure_of_mem (hS a (Finset.mem_insert_self a T)))
      (ih fun r hr ↦ hS r (Finset.mem_insert_of_mem hr))

private lemma inf_finset_sup_left (x : H) (S : Finset H) :
    x ⊓ S.sup id = S.sup (fun y ↦ x ⊓ y) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp | insert _ _ _ ih => simp [Finset.sup_insert, inf_sup_left, ih]

private lemma finset_sup_inf_finset_sup (S₁ S₂ : Finset H) :
    S₁.sup id ⊓ S₂.sup id = (S₁ ×ˢ S₂).sup (fun p : H × H ↦ p.1 ⊓ p.2) := by
  classical
  refine le_antisymm ?_ (Finset.sup_le fun _ hp ↦ let ⟨h1, h2⟩ := Finset.mem_product.mp hp
    inf_le_inf (Finset.le_sup (f := id) h1) (Finset.le_sup (f := id) h2))
  induction S₁ using Finset.induction_on with
  | empty => simp
  | insert a T _ ih =>
    rw [Finset.sup_insert, id_eq, inf_sup_right]
    refine sup_le ?_ (ih.trans (Finset.sup_mono (Finset.product_subset_product_left
      (Finset.subset_insert a T))))
    rw [inf_finset_sup_left]
    exact Finset.sup_le fun b hb ↦ Finset.le_sup (f := fun p : H × H ↦ p.1 ⊓ p.2) (b := (a, b))
      (Finset.mem_product.mpr ⟨Finset.mem_insert_self a T, hb⟩)

/-- In any Heyting algebra `H` satisfying `a ⇨ S.sup id ≤ S.sup (a ⇨ ·)` for regular `a` and
nonempty finite sets `S` of regular elements, `x ∈ HeytingSubalgebra.regularClosure H` iff `x`
is a finite join `S.sup id` of regular elements. -/
theorem HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_nd
    (hnd : ∀ a : H, Heyting.IsRegular a → ∀ S : Finset H, S.Nonempty →
      (∀ r ∈ S, Heyting.IsRegular r) → a ⇨ S.sup id ≤ S.sup (fun r ↦ a ⇨ r)) (x : H) :
    x ∈ HeytingSubalgebra.regularClosure H ↔
      ∃ S : Finset H, (∀ r ∈ S, Heyting.IsRegular r) ∧ x = S.sup id := by
  classical
  refine ⟨?_, fun ⟨S, hS, hx⟩ ↦ hx ▸ finset_sup_mem_regularClosure S hS⟩
  let J : Set H := {y : H | ∃ S : Finset H, (∀ r ∈ S, Heyting.IsRegular r) ∧ y = S.sup id}
  have htop : (⊤ : H) ∈ J := ⟨{⊤}, fun _ hr ↦ by simp [Finset.mem_singleton.mp hr], by simp⟩
  have hbot : (⊥ : H) ∈ J := ⟨∅, fun _ h ↦ (Finset.notMem_empty _ h).elim, by simp⟩
  have hsup : ∀ ⦃y z : H⦄, y ∈ J → z ∈ J → y ⊔ z ∈ J := fun _ _ ⟨S₁, h₁, hy⟩ ⟨S₂, h₂, hz⟩ ↦
    ⟨S₁ ∪ S₂, fun r hr ↦ (Finset.mem_union.mp hr).elim (h₁ r) (h₂ r), by
      rw [hy, hz, Finset.sup_union]⟩
  have hinf : ∀ ⦃y z : H⦄, y ∈ J → z ∈ J → y ⊓ z ∈ J := fun _ _ ⟨S₁, h₁, hy⟩ ⟨S₂, h₂, hz⟩ ↦
    ⟨(S₁ ×ˢ S₂).image (fun p : H × H ↦ p.1 ⊓ p.2), fun _ hr ↦ by
      rcases Finset.mem_image.mp hr with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_product.mp hab with ⟨ha, hb⟩; exact (h₁ a ha).inf (h₂ b hb),
      by rw [hy, hz, finset_sup_inf_finset_sup, Finset.sup_image]; rfl⟩
  have hhimp_reg : ∀ ⦃a : H⦄, Heyting.IsRegular a → ∀ ⦃z : H⦄, z ∈ J → a ⇨ z ∈ J := by
    intro a ha _ ⟨S, hS, hz⟩; rw [hz]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact ⟨{aᶜ}, fun _ hr ↦ (Finset.mem_singleton.mp hr) ▸ Heyting.isRegular_compl a, by simp⟩
    · refine ⟨S.image (a ⇨ ·), fun _ hr ↦ ?_, ?_⟩
      · rcases Finset.mem_image.mp hr with ⟨b, hb, rfl⟩; exact ha.himp (hS b hb)
      · rw [Finset.sup_image]
        exact le_antisymm (hnd a ha S hSne hS)
          (Finset.sup_le fun _ hr ↦ himp_le_himp_left (Finset.le_sup (f := id) hr))
  have hhimp : ∀ ⦃y z : H⦄, y ∈ J → z ∈ J → y ⇨ z ∈ J := by
    intro _ z ⟨S₁, h₁, hy⟩ hz; rw [hy]; clear hy
    induction S₁ using Finset.induction_on with
    | empty => simpa using htop
    | insert a T _ ih =>
      rw [Finset.sup_insert, id_eq, sup_himp_distrib]
      exact hinf (hhimp_reg (h₁ a (Finset.mem_insert_self a T)) hz)
        (ih fun r hr ↦ h₁ r (Finset.mem_insert_of_mem hr))
  have hle : HeytingSubalgebra.regularClosure H ≤
      HeytingSubalgebra.ofSet J ⟨htop, hbot, hsup, hinf, hhimp⟩ := by
    rw [HeytingSubalgebra.regularClosure_def, HeytingSubalgebra.closure_le]
    exact fun r hr ↦ ⟨{r}, fun _ hs ↦ (Finset.mem_singleton.mp hs) ▸ hr, by simp⟩
  exact fun hx ↦ hle hx

/-- If `H` validates `inqB` under negative valuations, then `x ∈ regularClosure H` iff `x` is a
finite join of regular elements. -/
theorem HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_inqB
    (hinq : ∀ φ ∈ inqB, ∀ v : ℕ → H, (∀ p, Heyting.IsRegular (v p)) → φ.eval v = ⊤) (x : H) :
    x ∈ HeytingSubalgebra.regularClosure H ↔
      ∃ S : Finset H, (∀ r ∈ S, Heyting.IsRegular r) ∧ x = S.sup id :=
  HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_nd
    (fun _ ha _ hSne hS ↦ himp_finset_sup_le_of_ndPos
      (fun k v hv ↦ hinq (ndPosAxiom k) (ndPosAxiom_mem_inqB k) v hv) ha hSne hS) x

/-- If `H` validates `ndAxiom k` for all `k : ℕ`, then `x ∈ regularClosure H` iff `x` is a finite
join of regular elements. -/
theorem HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_ndAxiom
    (hnd : ∀ k : ℕ, HeytingValid H (ndAxiom k)) (x : H) :
    x ∈ HeytingSubalgebra.regularClosure H ↔
      ∃ S : Finset H, (∀ r ∈ S, Heyting.IsRegular r) ∧ x = S.sup id :=
  HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_nd
    (fun _ ha _ hSne hS ↦ himp_finset_sup_le_of_ndPos (ndPos_valid_of_ndAxiom hnd) ha hSne hS) x

/-- In every regularly generated inquisitive Heyting algebra `H`, every element `x : H` is a finite
join `S.sup id` of regular elements. -/
theorem Heyting.IsRegularlyGenerated.exists_finset_isRegular_sup_of_inqB
    (hreg : Heyting.IsRegularlyGenerated H)
    (hinq : ∀ φ ∈ inqB, ∀ v : ℕ → H, (∀ p, Heyting.IsRegular (v p)) → φ.eval v = ⊤) (x : H) :
    ∃ S : Finset H, (∀ r ∈ S, Heyting.IsRegular r) ∧ x = S.sup id :=
  (HeytingSubalgebra.mem_regularClosure_iff_finset_sup_of_inqB hinq x).mp
    (Heyting.isRegularlyGenerated_iff_forall_mem_closure.mp hreg x)

end RegularClosureJoin

/-! ### Nontrivial Positive and Negative Separation Witnesses -/

section Witnesses

/-- Non-vacuity witness: `TeamDownset (Fin 2)` is nontrivial (`⊥ ≠ ⊤`). -/
theorem TeamDownset.nontrivial_fin_two : Nontrivial (TeamDownset (Fin 2)) :=
  ⟨⟨⊥, ⊤, fun h ↦ Set.univ_nonempty.ne_empty
    (TeamDownset.mem_bot.mp (h.symm ▸ TeamDownset.mem_top Set.univ))⟩⟩

/-- Non-tautology witness: in `TeamDownset (Fin 2)`, `powerset {0} ⊔ powerset {1}` is not
regular. -/
theorem TeamDownset.not_isRegular_pair_fin_two :
    ¬ Heyting.IsRegular
      (TeamDownset.powerset ({0} : Set (Fin 2)) ⊔ TeamDownset.powerset ({1} : Set (Fin 2))) := by
  intro hreg
  have huniv : (Set.univ : Set (Fin 2)) ∈
      TeamDownset.powerset ({0} : Set (Fin 2)) ⊔ TeamDownset.powerset ({1} : Set (Fin 2)) := by
    rw [TeamDownset.isRegular_iff_flat.mp hreg Set.univ]
    intro w _; fin_cases w
    · left; exact Set.Subset.rfl
    · right; exact Set.Subset.rfl
  rcases huniv with h0 | h1
  · exact (by decide : (1 : Fin 2) ≠ 0) (Set.mem_singleton_iff.mp (h0 (Set.mem_univ 1)))
  · exact (by decide : (0 : Fin 2) ≠ 1) (Set.mem_singleton_iff.mp (h1 (Set.mem_univ 0)))

/-- Non-tautology witness: excluded middle `p₀ ∨ ¬p₀` is not valid in `TeamDownset (Fin 2)`. -/
theorem TeamDownset.not_heytingValid_em_fin_two :
    ¬ HeytingValid (TeamDownset (Fin 2))
      ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg) := fun h ↦ by
  let D : TeamDownset (Fin 2) := TeamDownset.powerset ({0} : Set (Fin 2))
  have htop : D ⊔ Dᶜ = ⊤ := by simpa using h (fun _ ↦ D)
  have huniv : (Set.univ : Set (Fin 2)) ∈ D ⊔ Dᶜ := htop ▸ TeamDownset.mem_top Set.univ
  rcases huniv with h0 | h1
  · exact (by decide : (1 : Fin 2) ≠ 0) (Set.mem_singleton_iff.mp (h0 (Set.mem_univ 1)))
  · exact TeamDownset.mem_compl_iff.mp h1 0 (Set.mem_univ 0) Set.Subset.rfl

/-- Positive witness for `IntFormula.IsStandard`: `p₀ → p₁` is standard. -/
theorem IntFormula.isStandard_var_imp :
    ((IntFormula.var (0 : ℕ)).imp (IntFormula.var 1)).IsStandard := ⟨trivial, trivial⟩

/-- Negative witness for `IntFormula.IsStandard`: `p₀ ∨ ¬p₀` is not standard. -/
theorem IntFormula.not_isStandard_em :
    ¬ ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg).IsStandard := fun h ↦ h

/-- Negative flatness witness: `p₀ ∨ ¬p₀` holds on every singleton subteam of
`{fun _ ↦ true, fun _ ↦ false}` while failing on the full 2-element team. -/
theorem IntFormula.not_flat_em :
    ∃ t : PropTeam ℕ,
      (∀ w ∈ t, ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg).TeamModels {w}) ∧
      ¬ ((IntFormula.var (0 : ℕ)).or (IntFormula.var 0).neg).TeamModels t := by
  let t : PropTeam ℕ := {fun _ ↦ true, fun _ ↦ false}
  refine ⟨t, fun w hw ↦ ?_, fun h ↦ ?_⟩
  · rcases hw with rfl | rfl
    · left; simp
    · right; rw [IntFormula.teamModels_neg_iff_forall_singleton]
      intro u hu huvar; subst hu; exact Bool.false_ne_true (huvar _ rfl)
  · rcases h with h1 | h2
    · exact Bool.false_ne_true (h1 (fun _ ↦ false) (Or.inr rfl))
    · exact ((IntFormula.teamModels_neg_iff_forall_singleton t (IntFormula.var 0)).mp h2
        (fun _ ↦ true) (Or.inl rfl)) (by simp)

end Witnesses

