module

public import PaperLib.SetTheory.FineStructureDeterminacy.JensenConstructible
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.MostowskiCollapse
public import PaperLib.SetTheory.FineStructureDeterminacy.InnerModelCardinals.Regularity

/-!
# Global $\Sigma_1$ Well-Ordering of $L$, $L \models \mathrm{ZFC}$, and $V = L$

Establishes pillars **C5**, **C2**, and **C4** of `ZFSet.godel_jensen_fine_structure` in Lean with
standard axioms:
1. **C5 (`ZFSet.phiGlobalWL`, `ZFSet.isWellOrder_phiGlobalWL_constructibleClass`,
   `ZFSet.initSeg_jensen_phiGlobalWL`, `ZFSet.ordType_jensen_one_phiGlobalWL`,
   `ZFSet.ordType_jensen_card_phiGlobalWL`)**: parameter-free $\Sigma_1$ formula defining the
   canonical global well-ordering $<_L$ on `constructibleClass` (and simultaneously its exact
   restriction `sOrder (ω * α)` on every `jensen α` with `0 < α`), with exact order type `ω` on
   `jensen 1` and `κ.ord` on `jensen κ.ord` for every uncountable cardinal `κ`.
2. **C2 (`ZFSet.isInnerModelZFC_constructibleClass_aux`)**: `constructibleClass` satisfies the
   Axiom of Choice via $\Delta_0$-definable `<_L`-least selection.
3. **C4 (`ZFSet.exists_axVL`)**: parameter-free $\mathcal{L}_\in$-sentence characterizing $V = L$
   across all inner models of $\mathrm{ZFC}$.

## Main declarations
* `ZFSet.SOrdRel`, `ZFSet.phiGlobalWL`, `ZFSet.isLevySigma_phiGlobalWL`,
  `ZFSet.realize_phiGlobalWL_constructibleClass_iff`, `ZFSet.realize_phiGlobalWL_jensen_iff`,
  `ZFSet.isWellOrder_phiGlobalWL_constructibleClass`, `ZFSet.initSeg_jensen_phiGlobalWL`,
  `ZFSet.ordType_jensen_one_phiGlobalWL`, `ZFSet.ordType_jensen_card_phiGlobalWL`.
* `ZFSet.satisfiesChoice_constructibleClass`, `ZFSet.isInnerModelZFC_constructibleClass_aux`.
* `ZFSet.InSStage`, `ZFSet.exists_axVL`.
-/

@[expose] public section

universe u

open scoped Cardinal FirstOrder Ordinal
open Cardinal FirstOrder FirstOrder.Language Order Ordinal

namespace ZFSet

private lemma pair_mem_left_right {M : ZFClass.{u}} (hM : M.IsTransitiveClass)
    {a b : ZFSet.{u}} (h : pair a b ∈ M) : a ∈ M ∧ b ∈ M := by
  have h1 : ({a} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  have h2 : ({a, b} : ZFSet.{u}) ∈ M := hM.mem_of_mem h (by simp [pair])
  exact ⟨hM.mem_of_mem h1 (mem_singleton.mpr rfl), hM.mem_of_mem h2 (by simp)⟩

/-! ### 1. Global Parameter-Free $\Sigma_1$ Well-Ordering of $L$ (Pillar C5) -/

/-- $\Delta_0$-definable relation witnessing `pair x y ∈ sOrder ν` via the `S`-sequence `F`. -/
def SOrdRel (x y ν F : ZFSet.{u}) : Prop :=
  IsSOrdSeq ν F ∧ ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ pair x y ∈ r

/-- Definitional unfolding of `ZFSet.SOrdRel`. -/
theorem sOrdRel_def (x y ν F : ZFSet.{u}) :
    SOrdRel x y ν F =
      (IsSOrdSeq ν F ∧ ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ pair x y ∈ r) := rfl

@[simp] theorem sOrdRel_iff {x y ν F : ZFSet.{u}} :
    SOrdRel x y ν F ↔
      ∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ pair x y ∈ sOrder o := by
  rw [sOrdRel_def]
  constructor
  · rintro ⟨hseq, u, v, hp, rfl, s, r, rfl, hxy⟩
    obtain ⟨o, rfl, rfl⟩ := isSOrdSeq_iff.mp hseq
    obtain ⟨_, hEq⟩ := pair_mem_sOrdSeq_iff.mp hp
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    exact ⟨o, rfl, rfl, hxy⟩
  · rintro ⟨o, rfl, rfl, hxy⟩
    exact ⟨isSOrdSeq_iff.mpr ⟨o, rfl, rfl⟩, o.toZFSet, pair (sStage o) (sOrder o),
      pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩, rfl, sStage o, sOrder o, rfl, hxy⟩

theorem isD0_sOrdRel :
    IsD0 4 (fun xs : Fin 4 → ZFSet.{u} ↦ SOrdRel (xs 0) (xs 1) (xs 2) (xs 3)) :=
  (isD0_isSOrdSeq.relabel ![2, 3]).and <|
    IsD0.bdEx_pair_mem 3 <| (IsD0.of_eq 0 4).and <|
      IsD0.bdEx_eq_pair 1 (isD0_pair_mem.relabel ![4, 5, 1])

/-- Parameter-free $\Sigma_1$ formula `phiGlobalWL` defining the canonical well-ordering $<_L$
simultaneously on `constructibleClass` and on every Jensen level `jensen α` (`0 < α`). -/
noncomputable def phiGlobalWL.{v} : Language.set.BoundedFormula Empty 2 :=
  (Classical.choose (isD0_sOrdRel.{v}).toBoundedFormula).ex.ex

/-- Definitional unfolding of `ZFSet.phiGlobalWL`. -/
theorem phiGlobalWL_def :
    phiGlobalWL.{u} = (Classical.choose (isD0_sOrdRel.{u}).toBoundedFormula).ex.ex := rfl

private lemma thetaWL_isDelta0 :
    (Classical.choose (isD0_sOrdRel.{u}).toBoundedFormula).IsDelta0 :=
  (Classical.choose_spec (isD0_sOrdRel.{u}).toBoundedFormula).1

private lemma realize_thetaWL_iff (xs : Fin 4 → ZFSet.{u}) :
    (Classical.choose (isD0_sOrdRel.{u}).toBoundedFormula).Realize Empty.elim xs ↔
      SOrdRel (xs 0) (xs 1) (xs 2) (xs 3) :=
  ((Classical.choose_spec (isD0_sOrdRel.{u}).toBoundedFormula).2 xs).symm

theorem isLevySigma_phiGlobalWL :
    PaperLib.SetTheory.FineStructureDeterminacy.IsLevySigma 1 phiGlobalWL.{u} :=
  (thetaWL_isDelta0.{u}.isLevySigma 1).ex.ex

private lemma realize_phiGlobalWL_of_isTransitiveClass {M : ZFClass.{u}}
    (hM : M.IsTransitiveClass) (x y : M) :
    phiGlobalWL.{u}.Realize Empty.elim ![x, y] ↔
      ∃ o : Ordinal.{u}, o.toZFSet ∈ M ∧ sOrdSeq o ∈ M ∧ pair x.1 y.1 ∈ sOrder o := by
  rw [phiGlobalWL_def, BoundedFormula.realize_ex]
  constructor
  · rintro ⟨ν, hν⟩
    rw [BoundedFormula.realize_ex] at hν
    obtain ⟨F, hF⟩ := hν
    have habs := thetaWL_isDelta0.{u}.realize_subtype_iff hM Empty.elim
      (Fin.snoc (Fin.snoc ![x, y] ν) F)
    have hval1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hval2 : Subtype.val ∘ Fin.snoc (Fin.snoc ![x, y] ν) F = ![x.1, y.1, ν.1, F.1] :=
      funext fun i ↦ match i with | 0 | 1 | 2 | 3 => rfl
    rw [hval1, hval2, realize_thetaWL_iff] at habs
    obtain ⟨o, hνEq, hFEq, hxy⟩ := sOrdRel_iff.mp (habs.mpr hF)
    exact ⟨o, hνEq ▸ ν.2, hFEq ▸ F.2, hxy⟩
  · rintro ⟨o, hoM, hFM, hxy⟩
    refine ⟨⟨o.toZFSet, hoM⟩, ?_⟩
    rw [BoundedFormula.realize_ex]
    refine ⟨⟨sOrdSeq o, hFM⟩, ?_⟩
    have habs := thetaWL_isDelta0.{u}.realize_subtype_iff hM Empty.elim
      (Fin.snoc (Fin.snoc ![x, y] ⟨o.toZFSet, hoM⟩) ⟨sOrdSeq o, hFM⟩)
    have hval1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hval2 : Subtype.val ∘ Fin.snoc (Fin.snoc ![x, y] ⟨o.toZFSet, hoM⟩) ⟨sOrdSeq o, hFM⟩ =
        ![x.1, y.1, o.toZFSet, sOrdSeq o] :=
      funext fun i ↦ match i with | 0 | 1 | 2 | 3 => rfl
    rw [hval1, hval2, realize_thetaWL_iff] at habs
    exact habs.mp (sOrdRel_iff.mpr ⟨o, rfl, rfl, hxy⟩)

/-- Semantics of `phiGlobalWL` over `constructibleClass`: `x <_L y` iff `pair x y ∈ sOrder ν`
for some (equivalently any sufficiently large) ordinal `ν`. -/
theorem realize_phiGlobalWL_constructibleClass_iff (x y : constructibleClass.{u}) :
    phiGlobalWL.{u}.Realize Empty.elim ![x, y] ↔
      ∃ o : Ordinal.{u}, pair x.1 y.1 ∈ sOrder o := by
  rw [realize_phiGlobalWL_of_isTransitiveClass isInnerModel_constructibleClass.isTransitiveClass]
  exact ⟨fun ⟨o, _, _, h⟩ ↦ ⟨o, h⟩, fun ⟨o, h⟩ ↦
    ⟨o, isInnerModel_constructibleClass.toZFSet_mem o,
      sOrdSeq_mem_of_isInnerModel isInnerModel_constructibleClass o, h⟩⟩

/-- Exact stage characterization of `phiGlobalWL` on `constructibleClass` inside any `sStage ν`. -/
theorem realize_phiGlobalWL_iff_mem_sOrder {ν : Ordinal.{u}} {x y : constructibleClass.{u}}
    (hy : y.1 ∈ sStage ν) :
    phiGlobalWL.{u}.Realize Empty.elim ![x, y] ↔ pair x.1 y.1 ∈ sOrder ν := by
  rw [realize_phiGlobalWL_constructibleClass_iff]
  constructor
  · rintro ⟨o, ho⟩
    exact (pair_mem_sOrder_iff_of_le (le_max_right o ν) hy).mp
      (sOrder_subset_of_le (le_max_left o ν) ho)
  · intro h; exact ⟨ν, h⟩

/-- Semantics of `phiGlobalWL` over any positive Jensen level `(jensen α, ∈)`: it defines
precisely `sOrder (ω * α)`. -/
theorem realize_phiGlobalWL_jensen_iff {α : Ordinal.{u}} (hα : 0 < α)
    (x y : (jensen α : ZFClass.{u})) :
    phiGlobalWL.{u}.Realize Empty.elim ![x, y] ↔
      pair x.1 y.1 ∈ sOrder (Ordinal.omega0 * α) := by
  have htr : ZFClass.IsTransitiveClass (jensen α : ZFClass.{u}) :=
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_jensen α)
  have hyS : y.1 ∈ sStage (Ordinal.omega0 * α) :=
    (ZFSet.ext_iff.mp (sStage_omega0_mul α) y.1).mpr y.2
  rw [realize_phiGlobalWL_of_isTransitiveClass htr]
  constructor
  · rintro ⟨o, _, _, ho⟩
    exact (pair_mem_sOrder_iff_of_le (le_max_right o (Ordinal.omega0 * α)) hyS).mp
      (sOrder_subset_of_le (le_max_left o (Ordinal.omega0 * α)) ho)
  · intro hxy
    have hlim : IsSuccLimit (Ordinal.omega0 * α) :=
      Ordinal.isSuccLimit_mul_left Ordinal.isSuccLimit_omega0 hα
    rw [sOrder_of_isSuccLimit hlim, mem_iUnion] at hxy
    obtain ⟨⟨ν, hν⟩, hmem⟩ := hxy
    have hseq : sOrdSeq ν ∈ jensen α := sOrdSeq_mem_jensen hν
    have hp : pair ν.toZFSet (pair (sStage ν) (sOrder ν)) ∈ sOrdSeq ν :=
      pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩
    have hνM : ν.toZFSet ∈ jensen α :=
      (pair_mem_left_right htr (htr.mem_of_mem hseq hp)).1
    exact ⟨ν, hνM, hseq, hmem⟩

private lemma exists_sStage_of_mem_constructibleClass {x : ZFSet.{u}}
    (hx : x ∈ constructibleClass.{u}) : ∃ ν : Ordinal.{u}, x ∈ sStage ν := by
  rw [constructibleClass_eq_jensenClass_aux, mem_jensenClass_iff] at hx
  obtain ⟨α, hα⟩ := hx
  exact ⟨Ordinal.omega0 * α, sStage_omega0_mul α ▸ hα⟩

/-- `phiGlobalWL` defines a strict well-order on `constructibleClass`. -/
theorem isWellOrder_phiGlobalWL_constructibleClass :
    IsWellOrder (constructibleClass.{u} : Type (u + 1))
      (fun x y ↦ phiGlobalWL.{u}.Realize Empty.elim ![x, y]) := by
  let R : constructibleClass.{u} → constructibleClass.{u} → Prop :=
    fun x y ↦ phiGlobalWL.{u}.Realize Empty.elim ![x, y]
  have hwf : WellFounded R := by
    rw [WellFounded.wellFounded_iff_has_min]
    intro S ⟨a, haS⟩
    obtain ⟨ν, haν⟩ := exists_sStage_of_mem_constructibleClass a.2
    let T : Set (sStage ν) :=
      {z | ∃ h : z.1 ∈ constructibleClass.{u}, (⟨z.1, h⟩ : constructibleClass.{u}) ∈ S}
    have hTne : T.Nonempty := ⟨⟨a.1, haν⟩, a.2, haS⟩
    obtain ⟨m, hmT, hmin⟩ := (isWellOrder_sOrder ν).wf.has_min T hTne
    obtain ⟨hmL, hmS⟩ := hmT
    refine ⟨⟨m.1, hmL⟩, hmS, fun y hyS hyR ↦ ?_⟩
    obtain ⟨μ, hμ⟩ := exists_sStage_of_mem_constructibleClass y.2
    let θ := max ν μ
    have hmθ : m.1 ∈ sStage θ := sStage_subset_of_le (le_max_left _ _) m.2
    have hpairθ : pair y.1 m.1 ∈ sOrder θ :=
      (realize_phiGlobalWL_iff_mem_sOrder hmθ).mp hyR
    have hyν : y.1 ∈ sStage ν := (sStage_initSeg_sOrder (le_max_left ν μ) m.2 hpairθ).1
    have hpairν : pair y.1 m.1 ∈ sOrder ν :=
      (realize_phiGlobalWL_iff_mem_sOrder m.2).mp hyR
    exact hmin ⟨y.1, hyν⟩ ⟨y.2, hyS⟩ hpairν
  refine @IsWellOrder.mk _ _ ⟨fun x y hxy hyx ↦ ?_⟩ hwf
  obtain ⟨ν₁, h₁⟩ := exists_sStage_of_mem_constructibleClass x.2
  obtain ⟨ν₂, h₂⟩ := exists_sStage_of_mem_constructibleClass y.2
  let ν := max ν₁ ν₂
  have hxν : x.1 ∈ sStage ν := sStage_subset_of_le (le_max_left _ _) h₁
  have hyν : y.1 ∈ sStage ν := sStage_subset_of_le (le_max_right _ _) h₂
  have hEq := (isWellOrder_sOrder ν).trichotomous ⟨x.1, hxν⟩ ⟨y.1, hyν⟩
    (fun h ↦ hxy ((realize_phiGlobalWL_iff_mem_sOrder hyν).mpr h))
    (fun h ↦ hyx ((realize_phiGlobalWL_iff_mem_sOrder hxν).mpr h))
  exact Subtype.ext (Subtype.mk.inj hEq)

/-- Every Jensen level `jensen α` is an initial segment of `phiGlobalWL`. -/
theorem initSeg_jensen_phiGlobalWL (α : Ordinal.{u}) (y : constructibleClass.{u})
    (hy : y.1 ∈ jensen α) (x : constructibleClass.{u})
    (hxy : phiGlobalWL.{u}.Realize Empty.elim ![x, y]) : x.1 ∈ jensen α := by
  obtain ⟨ν, hν⟩ := (realize_phiGlobalWL_constructibleClass_iff x y).mp hxy
  have hyS : y.1 ∈ sStage (Ordinal.omega0 * α) := sStage_omega0_mul α ▸ hy
  have hpair : pair x.1 y.1 ∈ sOrder (max (Ordinal.omega0 * α) ν) :=
    sOrder_subset_of_le (le_max_right _ _) hν
  exact sStage_omega0_mul α ▸ (sStage_initSeg_sOrder (le_max_left _ _) hyS hpair).1

private lemma ordinal_type_eq_ord_of_card_and_initSeg {α : Type u} {r : α → α → Prop}
    [IsWellOrder α r] {κ : Cardinal.{u}} (hcard : κ ≤ #α)
    (hinit : ∀ a : α, #{x : α | r x a} < κ) : Ordinal.type r = κ.ord := by
  refine le_antisymm ?_ (Cardinal.ord_le.mpr (by simpa [Ordinal.card_type] using hcard))
  by_contra hlt
  have hgt : κ.ord < Ordinal.type r := lt_of_not_ge hlt
  obtain ⟨a, ha⟩ := Ordinal.typein_surj r hgt
  have h1 : (Ordinal.typein r a).card = #{x : α | r x a} := Ordinal.card_typein a
  rw [ha, Cardinal.card_ord] at h1
  exact (hinit a).ne h1.symm

private lemma restrict_phiGlobalWL_isWellOrder (A : ZFSet.{u})
    (hsub : ∀ x ∈ A, x ∈ constructibleClass.{u}) :
    let r : Shrink.{u} A → Shrink.{u} A → Prop := fun s₁ s₂ ↦
      ∃ h₁ : ((equivShrink.{u} A).symm s₁).1 ∈ constructibleClass.{u},
      ∃ h₂ : ((equivShrink.{u} A).symm s₂).1 ∈ constructibleClass.{u},
        phiGlobalWL.{u}.Realize Empty.elim
          ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]
    IsWellOrder (Shrink.{u} A) r := by
  intro r
  let f : Shrink.{u} A → constructibleClass.{u} :=
    fun s ↦ ⟨((equivShrink.{u} A).symm s).1, hsub _ ((equivShrink.{u} A).symm s).2⟩
  have hf_inj : Function.Injective f := fun s₁ s₂ heq ↦
    (equivShrink.{u} A).symm.injective (Subtype.ext (Subtype.mk.inj heq))
  have hr_iff : ∀ s₁ s₂, r s₁ s₂ ↔ phiGlobalWL.{u}.Realize Empty.elim ![f s₁, f s₂] :=
    fun s₁ s₂ ↦ ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨_, _, h⟩⟩
  have hwo := isWellOrder_phiGlobalWL_constructibleClass.{u}
  refine @IsWellOrder.mk _ _ ⟨fun s₁ s₂ h12 h21 ↦ ?_⟩
    (Subrelation.wf (fun {a b} h ↦ (hr_iff a b).mp h) (InvImage.wf f hwo.wf))
  exact hf_inj (hwo.trichotomous (f s₁) (f s₂)
    (fun h ↦ h12 ((hr_iff s₁ s₂).mpr h)) (fun h ↦ h21 ((hr_iff s₂ s₁).mpr h)))

/-- Exact order type `ω` of `phiGlobalWL` restricted to `jensen 1`. -/
theorem ordType_jensen_one_phiGlobalWL :
    ∃ (r : Shrink.{u} (jensen 1) → Shrink.{u} (jensen 1) → Prop)
      (_ : IsWellOrder (Shrink.{u} (jensen 1)) r),
      (∀ s₁ s₂ : Shrink.{u} (jensen 1),
        r s₁ s₂ ↔
          ∃ h₁ : ((equivShrink.{u} (jensen 1)).symm s₁).1 ∈ constructibleClass.{u},
          ∃ h₂ : ((equivShrink.{u} (jensen 1)).symm s₂).1 ∈ constructibleClass.{u},
            phiGlobalWL.{u}.Realize Empty.elim
              ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
      Ordinal.type r = Ordinal.omega0 := by
  have hsub : ∀ x ∈ jensen (1 : Ordinal.{u}), x ∈ constructibleClass.{u} := fun x hx ↦
    constructibleClass_eq_jensenClass_aux.symm ▸ mem_jensenClass_iff.mpr ⟨1, hx⟩
  let r : Shrink.{u} (jensen 1) → Shrink.{u} (jensen 1) → Prop := fun s₁ s₂ ↦
    ∃ h₁ : ((equivShrink.{u} (jensen 1)).symm s₁).1 ∈ constructibleClass.{u},
    ∃ h₂ : ((equivShrink.{u} (jensen 1)).symm s₂).1 ∈ constructibleClass.{u},
      phiGlobalWL.{u}.Realize Empty.elim
        ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]
  have hwo : IsWellOrder (Shrink.{u} (jensen 1)) r :=
    restrict_phiGlobalWL_isWellOrder (jensen 1) hsub
  refine ⟨r, hwo, fun _ _ ↦ Iff.rfl, ?_⟩
  rw [← Cardinal.ord_aleph0]
  refine @ordinal_type_eq_ord_of_card_and_initSeg _ r hwo ℵ₀ ?_ ?_
  · change ℵ₀ ≤ (jensen (1 : Ordinal.{u})).card
    rw [card_jensen_of_pos zero_lt_one]
    exact le_max_left _ _
  · intro a
    let a0 := (equivShrink.{u} (jensen 1)).symm a
    have haS : a0.1 ∈ sStage Ordinal.omega0 := by
      have h1 : sStage Ordinal.omega0 = jensen (1 : Ordinal.{u}) := by
        simpa [mul_one] using sStage_omega0_mul (1 : Ordinal.{u})
      exact (ZFSet.ext_iff.mp h1 a0.1).mpr a0.2
    rw [sStage_of_isSuccLimit Ordinal.isSuccLimit_omega0, mem_iUnion] at haS
    obtain ⟨⟨ν, hνω⟩, haν⟩ := haS
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hνω
    have hmem : ∀ x : Shrink.{u} (jensen 1), r x a →
        ((equivShrink.{u} (jensen 1)).symm x).1 ∈ sStage (n : Ordinal.{u}) := by
      rintro x ⟨h1, h2, hreal⟩
      obtain ⟨μ, hμ⟩ := (realize_phiGlobalWL_constructibleClass_iff _ _).mp hreal
      exact (sStage_initSeg_sOrder (le_max_left (n : Ordinal.{u}) μ) haν
        (sOrder_subset_of_le (le_max_right _ _) hμ)).1
    let g : {x : Shrink.{u} (jensen 1) | r x a} → Shrink.{u} (sStage (n : Ordinal.{u})) :=
      fun x ↦ equivShrink.{u} (sStage (n : Ordinal.{u})) ⟨_, hmem x.1 x.2⟩
    have hginj : Function.Injective g := fun ⟨x₁, _⟩ ⟨x₂, _⟩ heq ↦ by
      apply Subtype.ext
      have h1 := (equivShrink.{u} (sStage (n : Ordinal.{u}))).injective heq
      exact (equivShrink.{u} (jensen 1)).symm.injective (Subtype.ext (Subtype.mk.inj h1))
    have hle : #{x : Shrink.{u} (jensen 1) | r x a} ≤ (sStage (n : Ordinal.{u})).card :=
      Cardinal.mk_le_of_injective hginj
    exact hle.trans_lt (card_sStage_nat_lt_aleph0 n)

/-- Exact order type `κ.ord` of `phiGlobalWL` restricted to `jensen κ.ord` for any uncountable
cardinal `κ`. -/
theorem ordType_jensen_card_phiGlobalWL {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) :
    ∃ (r : Shrink.{u} (jensen κ.ord) → Shrink.{u} (jensen κ.ord) → Prop)
      (_ : IsWellOrder (Shrink.{u} (jensen κ.ord)) r),
      (∀ s₁ s₂ : Shrink.{u} (jensen κ.ord),
        r s₁ s₂ ↔
          ∃ h₁ : ((equivShrink.{u} (jensen κ.ord)).symm s₁).1 ∈ constructibleClass.{u},
          ∃ h₂ : ((equivShrink.{u} (jensen κ.ord)).symm s₂).1 ∈ constructibleClass.{u},
            phiGlobalWL.{u}.Realize Empty.elim
              ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]) ∧
      Ordinal.type r = κ.ord := by
  have hsub : ∀ x ∈ jensen κ.ord, x ∈ constructibleClass.{u} := fun x hx ↦
    constructibleClass_eq_jensenClass_aux.symm ▸ mem_jensenClass_iff.mpr ⟨κ.ord, hx⟩
  let r : Shrink.{u} (jensen κ.ord) → Shrink.{u} (jensen κ.ord) → Prop := fun s₁ s₂ ↦
    ∃ h₁ : ((equivShrink.{u} (jensen κ.ord)).symm s₁).1 ∈ constructibleClass.{u},
    ∃ h₂ : ((equivShrink.{u} (jensen κ.ord)).symm s₂).1 ∈ constructibleClass.{u},
      phiGlobalWL.{u}.Realize Empty.elim
        ![(⟨_, h₁⟩ : constructibleClass.{u}), (⟨_, h₂⟩ : constructibleClass.{u})]
  have hwo : IsWellOrder (Shrink.{u} (jensen κ.ord)) r :=
    restrict_phiGlobalWL_isWellOrder (jensen κ.ord) hsub
  refine ⟨r, hwo, fun _ _ ↦ Iff.rfl, ?_⟩
  have hωle : Ordinal.omega0 ≤ κ.ord := Cardinal.ord_aleph0 ▸ Cardinal.ord_le_ord.mpr hκ.le
  refine @ordinal_type_eq_ord_of_card_and_initSeg _ r hwo κ ?_ ?_
  · change κ ≤ (jensen κ.ord).card
    rw [card_jensen_of_omega0_le hωle, Cardinal.card_ord]
  · intro a
    let a0 := (equivShrink.{u} (jensen κ.ord)).symm a
    have hlim : IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκ.le
    have haU : a0.1 ∈ ⋃ β : Set.Iio κ.ord, jensen β.1 :=
      (ZFSet.ext_iff.mp (jensen_of_isSuccLimit hlim) a0.1).mp a0.2
    obtain ⟨⟨β, hβ⟩, haβ⟩ := mem_iUnion.mp haU
    have hmem : ∀ x : Shrink.{u} (jensen κ.ord), r x a →
        ((equivShrink.{u} (jensen κ.ord)).symm x).1 ∈ jensen β := by
      rintro x ⟨h1, h2, hreal⟩
      exact initSeg_jensen_phiGlobalWL β ⟨a0.1, h2⟩ haβ ⟨_, h1⟩ hreal
    let g : {x : Shrink.{u} (jensen κ.ord) | r x a} → Shrink.{u} (jensen β) :=
      fun x ↦ equivShrink.{u} (jensen β) ⟨_, hmem x.1 x.2⟩
    have hginj : Function.Injective g := fun ⟨x₁, _⟩ ⟨x₂, _⟩ heq ↦ by
      apply Subtype.ext
      have h1 := (equivShrink.{u} (jensen β)).injective heq
      exact (equivShrink.{u} (jensen κ.ord)).symm.injective (Subtype.ext (Subtype.mk.inj h1))
    have hle : #{x : Shrink.{u} (jensen κ.ord) | r x a} ≤ (jensen β).card :=
      Cardinal.mk_le_of_injective hginj
    refine hle.trans_lt ?_
    rcases eq_or_lt_of_le (zero_le : (0 : Ordinal.{u}) ≤ β) with h0 | hβpos
    · rw [← h0, jensen_zero, card_empty]; exact Cardinal.aleph0_pos.trans hκ
    · rw [card_jensen_of_pos hβpos]
      exact max_lt hκ (Cardinal.lt_ord.mp hβ)

/-! ### 2. Axiom of Choice in $L$ (Pillar C2) -/

/-- `constructibleClass` satisfies the Axiom of Choice: every family `x ∈ L` with `∅ ∉ x` admits
the choice function selecting the `<_L`-least element of each `a ∈ x`. -/
theorem satisfiesChoice_constructibleClass : constructibleClass.{u}.SatisfiesChoice := by
  rw [ZFClass.satisfiesChoice_iff]
  intro x hx hne
  have htr := isInnerModel_constructibleClass.isTransitiveClass
  have hrc := isInnerModel_constructibleClass.isRudimentaryClosed
  obtain ⟨α, hxα⟩ := mem_jensenClass_iff.mp (constructibleClass_eq_jensenClass_aux ▸ hx)
  let ν : Ordinal.{u} := Ordinal.omega0 * α
  have hxS : x ∈ sStage ν := sStage_omega0_mul α ▸ hxα
  have hRM : sOrder ν ∈ constructibleClass.{u} := by
    rw [constructibleClass_eq_jensenClass_aux, mem_jensenClass_iff]
    refine ⟨α + 1, sOrder_mem_jensen_of_lt ?_⟩
    rw [mul_add, mul_one]
    exact lt_add_of_pos_right _ Ordinal.omega0_pos
  have hP : IsD0 2 (fun xs : Fin 2 → ZFSet.{u} ↦
      ∃ a y, xs 0 = pair a y ∧ y ∈ a ∧
        ∀ z ∈ a, z ≠ y → pair y z ∈ xs 1) :=
    IsD0.bdEx_eq_pair 0 <| (IsD0.of_mem 1 0).and <|
      IsD0.bdAll 0 ((IsD0.of_eq 0 2).not.imp (isD0_pair_mem.relabel ![2, 0, 4]))
  let c : ZFSet.{u} := (prod x (⋃₀ x)).sep
    (fun p ↦ ∃ a y, p = pair a y ∧ y ∈ a ∧ ∀ z ∈ a, z ≠ y → pair y z ∈ sOrder ν)
  have hcM : c ∈ constructibleClass.{u} :=
    hP.sep_mem_of_comprehension htr isInnerModel_constructibleClass.satisfiesComprehension
      (hrc.prod_mem hx (hrc.sUnion_mem hx)) ![⟨sOrder ν, hRM⟩]
  have hwo := isWellOrder_sOrder ν
  have htransS := isTransitive_sStage ν
  refine ⟨c, hcM, ⟨fun p hp ↦ (mem_sep.mp hp).1, fun a ha ↦ ?_⟩, fun a _ y hp ↦ ?_⟩
  · have haS : a ∈ sStage ν := htransS.mem_trans ha hxS
    have hane : ∃ y, y ∈ a := by
      by_contra h
      push Not at h
      have hae : a = ∅ := ZFSet.ext fun z ↦
        ⟨fun hz ↦ (h z hz).elim, fun hz ↦ (notMem_empty z hz).elim⟩
      exact hne (hae ▸ ha)
    let T : Set (sStage ν) := {z | z.1 ∈ a}
    obtain ⟨y₀, hy₀a⟩ := hane
    have hTne : T.Nonempty := ⟨⟨y₀, htransS.mem_trans hy₀a haS⟩, hy₀a⟩
    obtain ⟨m, hma, hmin⟩ := hwo.wf.has_min T hTne
    refine ⟨m.1, ?_, fun y' hy' ↦ ?_⟩
    · refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ha, mem_sUnion.mpr ⟨a, ha, hma⟩⟩,
        a, m.1, rfl, hma, fun z hza hne' ↦ ?_⟩
      by_contra hnot
      have hgt : pair z m.1 ∈ sOrder ν := by
        by_contra hnot2
        have hEq := hwo.trichotomous m ⟨z, htransS.mem_trans hza haS⟩ hnot hnot2
        exact hne' (Subtype.mk.inj hEq).symm
      exact hmin ⟨z, htransS.mem_trans hza haS⟩ hza hgt
    · obtain ⟨_, a', y'', hEq, hy'a, hleast⟩ := mem_sep.mp hy'
      obtain ⟨rfl, rfl⟩ := pair_injective hEq
      by_contra hne'
      exact hmin ⟨y', htransS.mem_trans hy'a haS⟩ hy'a (hleast m.1 hma (Ne.symm hne'))
  · obtain ⟨_, a', y', hEq, hy'a, _⟩ := mem_sep.mp hp
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    exact hy'a

/-- **Pillar C2**: Gödel's constructible universe is an inner model of $\mathrm{ZFC}$. -/
theorem isInnerModelZFC_constructibleClass_aux : constructibleClass.{u}.IsInnerModelZFC :=
  ⟨isInnerModel_constructibleClass, satisfiesChoice_constructibleClass⟩

/-! ### 3. Parameter-Free Sentence $V = L$ (Pillar C4) -/

/-- $\Delta_0$-definable predicate witnessing `x ∈ sStage ν` via `F = sOrdSeq ν`. -/
def InSStage (x ν F : ZFSet.{u}) : Prop :=
  IsSOrdSeq ν F ∧ ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ x ∈ s

/-- Definitional unfolding of `ZFSet.InSStage`. -/
theorem inSStage_def (x ν F : ZFSet.{u}) :
    InSStage x ν F =
      (IsSOrdSeq ν F ∧ ∃ u v, pair u v ∈ F ∧ u = ν ∧ ∃ s r, v = pair s r ∧ x ∈ s) := rfl

@[simp] theorem inSStage_iff {x ν F : ZFSet.{u}} :
    InSStage x ν F ↔ ∃ o : Ordinal.{u}, ν = o.toZFSet ∧ F = sOrdSeq o ∧ x ∈ sStage o := by
  rw [inSStage_def]
  constructor
  · rintro ⟨hseq, u, v, hp, rfl, s, r, rfl, hxs⟩
    obtain ⟨o, rfl, rfl⟩ := isSOrdSeq_iff.mp hseq
    obtain ⟨_, hEq⟩ := pair_mem_sOrdSeq_iff.mp hp
    obtain ⟨rfl, rfl⟩ := pair_injective hEq
    exact ⟨o, rfl, rfl, hxs⟩
  · rintro ⟨o, rfl, rfl, hxs⟩
    exact ⟨isSOrdSeq_iff.mpr ⟨o, rfl, rfl⟩, o.toZFSet, pair (sStage o) (sOrder o),
      pair_mem_sOrdSeq_iff.mpr ⟨le_rfl, rfl⟩, rfl, sStage o, sOrder o, rfl, hxs⟩

theorem isD0_inSStage :
    IsD0 3 (fun xs : Fin 3 → ZFSet.{u} ↦ InSStage (xs 0) (xs 1) (xs 2)) :=
  (isD0_isSOrdSeq.relabel ![1, 2]).and <|
    IsD0.bdEx_pair_mem 2 <| (IsD0.of_eq 0 3).and <|
      IsD0.bdEx_eq_pair 1 (IsD0.of_mem 4 0)

private noncomputable def thetaVL.{v} : Language.set.BoundedFormula Empty 3 :=
  Classical.choose (isD0_inSStage.{v}).toBoundedFormula

private lemma thetaVL_isDelta0 : thetaVL.{u}.IsDelta0 :=
  (Classical.choose_spec (isD0_inSStage.{u}).toBoundedFormula).1

private lemma realize_thetaVL_iff (xs : Fin 3 → ZFSet.{u}) :
    thetaVL.{u}.Realize Empty.elim xs ↔ InSStage (xs 0) (xs 1) (xs 2) :=
  ((Classical.choose_spec (isD0_inSStage.{u}).toBoundedFormula).2 xs).symm

private lemma realize_inSStage_all_iff {M : ZFClass.{u}} (hM : M.IsInnerModel) :
    (thetaVL.{u}.ex.ex.all).Realize (M := M) Empty.elim Fin.elim0 ↔
      ∀ x ∈ M, x ∈ constructibleClass.{u} := by
  have htr := hM.isTransitiveClass
  rw [BoundedFormula.realize_all]
  constructor
  · intro hall x hxM
    have hx := hall ⟨x, hxM⟩
    rw [BoundedFormula.realize_ex] at hx
    obtain ⟨ν, hν⟩ := hx
    rw [BoundedFormula.realize_ex] at hν
    obtain ⟨F, hF⟩ := hν
    have habs := thetaVL_isDelta0.{u}.realize_subtype_iff htr Empty.elim
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 ⟨x, hxM⟩) ν) F)
    have hval1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hval2 : Subtype.val ∘ Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 ⟨x, hxM⟩) ν) F =
        ![x, ν.1, F.1] := funext fun i ↦ match i with | 0 | 1 | 2 => rfl
    rw [hval1, hval2, realize_thetaVL_iff] at habs
    obtain ⟨o, _, _, hxs⟩ := inSStage_iff.mp (habs.mpr hF)
    rw [constructibleClass_eq_jensenClass_aux, mem_jensenClass_iff]
    refine ⟨o / Ordinal.omega0 + 1, ?_⟩
    rw [← sStage_omega0_mul]
    have hle : o ≤ Ordinal.omega0 * (o / Ordinal.omega0 + 1) := by
      simpa [Order.succ_eq_add_one] using (Ordinal.lt_mul_succ_div o Ordinal.omega0_pos.ne').le
    exact sStage_subset_of_le hle hxs
  · intro hsub x
    obtain ⟨o, hxo⟩ := exists_sStage_of_mem_constructibleClass (hsub x.1 x.2)
    rw [BoundedFormula.realize_ex]
    refine ⟨⟨o.toZFSet, hM.toZFSet_mem o⟩, ?_⟩
    rw [BoundedFormula.realize_ex]
    refine ⟨⟨sOrdSeq o, sOrdSeq_mem_of_isInnerModel hM o⟩, ?_⟩
    have habs := thetaVL_isDelta0.{u}.realize_subtype_iff htr Empty.elim
      (Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x) ⟨o.toZFSet, hM.toZFSet_mem o⟩)
        ⟨sOrdSeq o, sOrdSeq_mem_of_isInnerModel hM o⟩)
    have hval1 : Subtype.val ∘ (Empty.elim : Empty → M) = Empty.elim := funext fun e ↦ e.elim
    have hval2 : Subtype.val ∘ Fin.snoc (Fin.snoc (Fin.snoc Fin.elim0 x)
        ⟨o.toZFSet, hM.toZFSet_mem o⟩) ⟨sOrdSeq o, sOrdSeq_mem_of_isInnerModel hM o⟩ =
        ![x.1, o.toZFSet, sOrdSeq o] := funext fun i ↦ match i with | 0 | 1 | 2 => rfl
    rw [hval1, hval2, realize_thetaVL_iff] at habs
    exact habs.mp (inSStage_iff.mpr ⟨o, rfl, rfl, hxo⟩)

/-- **Pillar C4**: Parameter-free sentence characterizing $V = L$ across all inner models
of $\mathrm{ZFC}$, and satisfied by `constructibleClass`. -/
theorem exists_axVL :
    ∃ ax : Language.set.Sentence,
      (∀ M : ZFClass.{u}, M.IsInnerModelZFC →
        (M ⊨ ax ↔ ∀ x ∈ M, x ∈ constructibleClass.{u})) ∧
      constructibleClass.{u} ⊨ ax := by
  refine ⟨thetaVL.{u}.ex.ex.all, fun M hM ↦ ?_, ?_⟩
  · exact (show M ⊨ thetaVL.{u}.ex.ex.all ↔
        (thetaVL.{u}.ex.ex.all).Realize (M := M) Empty.elim Fin.elim0 by
      simp only [Sentence.Realize, Formula.Realize]
      exact iff_of_eq (congrArg₂ _ (funext fun e ↦ e.elim) (Subsingleton.elim _ _))).trans
      (realize_inSStage_all_iff hM.isInnerModel)
  · exact (show constructibleClass.{u} ⊨ thetaVL.{u}.ex.ex.all ↔
        (thetaVL.{u}.ex.ex.all).Realize (M := constructibleClass.{u}) Empty.elim Fin.elim0 by
      simp only [Sentence.Realize, Formula.Realize]
      exact iff_of_eq (congrArg₂ _ (funext fun e ↦ e.elim) (Subsingleton.elim _ _))).mpr
      ((realize_inSStage_all_iff isInnerModel_constructibleClass).mpr fun _ h ↦ h)

end ZFSet
