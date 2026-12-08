/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.IntrinsicDifference

/-!
# Mechanism Integrated Information, Distinctions, Relations, and PhiMax

Formalization of Integrated Information Theory (IIT 4.0) mechanism-level and structure-level
quantities on conditionally independent binary substrates (Albantakis et al., *PLOS Comput.
Biol.* 19(10) (2023), e1011465; Zaeemzadeh & Tononi, *Entropy* 26(10) (2024), 834):

1. **Stated units**: `PurviewState`, `statedUnits`, `mem_statedUnits_iff`, `card_statedUnits`,
   `statedUnits_disjoint_opposite`.
2. **Effect/cause repertoires & $\varphi_e, \varphi_c, \varphi_d$**: `agreeSet` (`card_agreeSet`),
   `mechUnitEffectTpm`, `mechEffectRep` (`sum_mechEffectRep_eq_one`), `MechBipartition`,
   `restrictSub`, `mechPartEffectRep`, `mechPhiEffectPurview`, `mechPhiE`, `mechUnitCauseLik`,
   `mechCauseRaw`, `mechCauseRep`, `mechPartCauseRep`, `mechPhiCausePurview`, `mechPhiC`,
   `mechPhiD`.
3. **Distinctions, relation faces, and $\Phi_{\max}$**: `IsConsistentStatedUnits`,
   `IsMaxPurviewState`, `IsCongruentMaxPair` (`exists_isCongruentMaxPair_of_pos`, permitting
   inverters and asymmetric cycles), `IsSubDistinctionMech`, `distinctionMechs`,
   `IsDistinctionMech`, `distinctionSupport`, `CongruentSelector` (`causeSupport`, `effectSupport`,
   `support`), `IsRelationFace`, `relOverlap` (singleton `causeSupport M ∩ effectSupport M` and
   `d.inf support` for `2 ≤ d.card`, characterized by `mem_relOverlap_iff_exists_face` and
   `mem_inf_support_iff_exists_face`), `relPhi` (`relPhi_singleton_eq_zero_of_disjoint`,
   `relPhi_le_mechPhiD`), `structPhi`, `bddAbove_range_structPhi`, `PhiMax`, `structPhi_le_phiMax`.
4. **Lower bound & witnesses**: `le_phiMax_of_statedUnit_family`,
   `twoUnit_copy_distinction_witness`, `oneUnit_inverter_distinction_witness`, and
   `twoUnit_fourCycle_no_selfRelation_witness`.
-/

public section

noncomputable section

open scoped BigOperators
open Finset

namespace InformationTheory

/-! ### 1. Purview States and Stated Units -/

section StatedUnits

/-- A stated unit `(i, b)` pairing a unit index `i : V` with a binary state `b : Bool`. -/
abbrev PurviewState (V : Type*) := V × Bool

variable {V : Type*} [DecidableEq V]

/-- The finite set of stated units `{(j, z j) | j ∈ Z}` induced by a partial assignment
`z : Z → Bool` on `Z : Finset V`. -/
@[expose] def statedUnits (Z : Finset V) (z : Z → Bool) : Finset (PurviewState V) :=
  Z.attach.image fun j ↦ (j.1, z j)
/-- Definitional unfolding of `InformationTheory.statedUnits`. -/
lemma statedUnits_def (Z : Finset V) (z : Z → Bool) :
    statedUnits Z z = Z.attach.image fun j ↦ (j.1, z j) := rfl

/-- Membership characterization for `InformationTheory.statedUnits`. -/
@[simp, grind =] lemma mem_statedUnits_iff (Z : Finset V) (z : Z → Bool) (p : PurviewState V) :
    p ∈ statedUnits Z z ↔ ∃ h : p.1 ∈ Z, z ⟨p.1, h⟩ = p.2 := by
  rw [statedUnits_def, Finset.mem_image]
  exact ⟨fun ⟨⟨v, hv⟩, _, hj⟩ ↦ by cases hj; exact ⟨hv, rfl⟩,
    fun ⟨h, hval⟩ ↦ ⟨⟨p.1, h⟩, Finset.mem_attach Z _, Prod.ext rfl hval⟩⟩

/-- Cardinality of `statedUnits Z z` equals `Z.card`. -/
@[simp, grind =] lemma card_statedUnits (Z : Finset V) (z : Z → Bool) :
    (statedUnits Z z).card = Z.card := by
  rw [statedUnits_def, Finset.card_image_of_injective, Finset.card_attach]
  exact fun _ _ h ↦ Subtype.ext (congrArg Prod.fst h)

/-- `statedUnits Z z` evaluates to `∅` on the empty set `∅`. -/
@[simp, grind =] lemma statedUnits_empty (z : (∅ : Finset V) → Bool) : statedUnits ∅ z = ∅ := by
  simp [statedUnits_def]

/-- A set of stated units induced by `z : Z → Bool` cannot contain both `(i, b)` and `(i, !b)`. -/
lemma statedUnits_disjoint_opposite (Z : Finset V) (z : Z → Bool)
    (i : V) (b : Bool) (h : (i, b) ∈ statedUnits Z z) : (i, !b) ∉ statedUnits Z z := by
  obtain ⟨_, hval⟩ := (mem_statedUnits_iff Z z (i, b)).1 h
  rw [mem_statedUnits_iff]; rintro ⟨_, hval'⟩
  have heq : (!b) = b := hval'.symm.trans hval; cases b <;> cases heq

end StatedUnits

/-! ### 2. Agreement Sets, Effect Repertoires, and Bipartitions -/

section EffectRepertoire

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Set of full network configurations `x : S → Bool` agreeing with `m : M → Bool` on `M`. -/
@[expose] def agreeSet (M : Finset S) (m : M → Bool) : Finset (S → Bool) :=
  univ.filter fun x ↦ ∀ i : M, x i.1 = m i
/-- Definitional unfolding of `InformationTheory.agreeSet`. -/
lemma agreeSet_def (M : Finset S) (m : M → Bool) :
    agreeSet M m = univ.filter fun x ↦ ∀ i : M, x i.1 = m i := rfl
/-- Membership characterization for `InformationTheory.agreeSet`. -/
@[simp, grind =] lemma mem_agreeSet_iff (M : Finset S) (m : M → Bool) (x : S → Bool) :
    x ∈ agreeSet M m ↔ ∀ i : M, x i.1 = m i := by simp [agreeSet_def]

/-- Number of full network configurations agreeing with `m : M → Bool` on `M`. -/
theorem card_agreeSet (M : Finset S) (m : M → Bool) :
    (agreeSet M m).card = 2 ^ (Fintype.card S - M.card) := by
  let comp : Finset S := univ \ M
  have hbij : (agreeSet M m).card = (univ : Finset (comp → Bool)).card :=
    card_bij (fun (x : S → Bool) (_ : x ∈ agreeSet M m) (j : comp) ↦ x j.1) (fun _ _ ↦ mem_univ _)
      (fun x₁ hx₁ x₂ hx₂ h ↦ funext fun i ↦ if hi : i ∈ M then
          ((mem_agreeSet_iff M m x₁).1 hx₁ ⟨i, hi⟩).trans
            ((mem_agreeSet_iff M m x₂).1 hx₂ ⟨i, hi⟩).symm
        else congrFun h ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩)
      (fun y _ ↦ ⟨fun i ↦ if hi : i ∈ M then m ⟨i, hi⟩ else y ⟨i, mem_sdiff.2 ⟨mem_univ i, hi⟩⟩,
        (mem_agreeSet_iff M m _).2 fun i ↦ by simp [i.2],
        funext fun j ↦ by simp [(mem_sdiff.1 j.2).2]⟩)
  rw [hbij, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
    card_sdiff_of_subset (subset_univ M), card_univ]
/-- `agreeSet M m` is always nonempty. -/
lemma agreeSet_nonempty (M : Finset S) (m : M → Bool) : (agreeSet M m).Nonempty := by
  rw [← card_pos, card_agreeSet]; exact pow_pos (by norm_num) _

/-- Causally marginalized single-unit effect activation probability of unit `j : S` given
mechanism `M` in state `m : M → Bool` (noising units outside `M` independently with prob `1/2`). -/
@[expose] def mechUnitEffectTpm (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    ℝ := ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * ∑ x ∈ agreeSet M m, subS.tpm j x
/-- Definitional unfolding of `InformationTheory.mechUnitEffectTpm`. -/
lemma mechUnitEffectTpm_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    mechUnitEffectTpm subS M m j =
      ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * ∑ x ∈ agreeSet M m, subS.tpm j x := rfl
/-- `mechUnitEffectTpm` is nonnegative. -/
lemma mechUnitEffectTpm_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    0 ≤ mechUnitEffectTpm subS M m j :=
  mul_nonneg (pow_nonneg (by norm_num) _) (sum_nonneg fun x _ ↦ subS.tpm_nonneg j x)
/-- `mechUnitEffectTpm` is at most `1`. -/
lemma mechUnitEffectTpm_le_one (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (j : S) :
    mechUnitEffectTpm subS M m j ≤ 1 := by
  have hsum : ∑ x ∈ agreeSet M m, subS.tpm j x ≤ (2 : ℝ) ^ (Fintype.card S - M.card) := by
    simpa [card_agreeSet] using sum_le_sum (s := agreeSet M m) fun x _ ↦ subS.tpm_le_one j x
  calc mechUnitEffectTpm subS M m j
      ≤ ((1 / 2 : ℝ) ^ (Fintype.card S - M.card)) * (2 : ℝ) ^ (Fintype.card S - M.card) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Mechanism effect repertoire `π_e(Z = yZ | M = m)` over candidate effect purview `Z`. -/
@[expose] def mechEffectRep (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (yZ : Z → Bool) : ℝ :=
  ∏ j : Z, BinarySubstrate.probBit (mechUnitEffectTpm subS M m j.1) (yZ j)
/-- Definitional unfolding of `InformationTheory.mechEffectRep`. -/
lemma mechEffectRep_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (yZ : Z → Bool) : mechEffectRep subS M m Z yZ =
      ∏ j : Z, BinarySubstrate.probBit (mechUnitEffectTpm subS M m j.1) (yZ j) := rfl
/-- `mechEffectRep` is nonnegative. -/
lemma mechEffectRep_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (yZ : Z → Bool) : 0 ≤ mechEffectRep subS M m Z yZ :=
  prod_nonneg fun j _ ↦ BinarySubstrate.probBit_nonneg
    (mechUnitEffectTpm_nonneg subS M m j.1) (mechUnitEffectTpm_le_one subS M m j.1) (yZ j)
/-- Normalization of `mechEffectRep` over all purview configurations `yZ : Z → Bool`. -/
theorem sum_mechEffectRep_eq_one (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) : ∑ yZ : Z → Bool, mechEffectRep subS M m Z yZ = 1 := by
  simp only [mechEffectRep_def, ← Fintype.prod_sum]
  exact prod_eq_one fun j _ ↦ BinarySubstrate.sum_probBit (mechUnitEffectTpm subS M m j.1)
/-- `mechEffectRep` is at most `1`. -/
lemma mechEffectRep_le_one (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (yZ : Z → Bool) : mechEffectRep subS M m Z yZ ≤ 1 :=
  (single_le_sum (fun w _ ↦ mechEffectRep_nonneg subS M m Z w) (mem_univ yZ)).trans_eq
    (sum_mechEffectRep_eq_one subS M m Z)

end EffectRepertoire

section Bipartition

/-- A nontrivial bipartition `(M₁ / Z₁) × (M₂ / Z₂)` of a mechanism-purview pair `(M, Z)`. -/
@[ext] structure MechBipartition {S : Type*} [DecidableEq S] (M Z : Finset S) where
  /-- First mechanism part. -/
  M₁ : Finset S
  /-- Second mechanism part. -/
  M₂ : Finset S
  /-- First purview part. -/
  Z₁ : Finset S
  /-- Second purview part. -/
  Z₂ : Finset S
  /-- Disjointness of mechanism parts. -/
  disjoint_M : Disjoint M₁ M₂
  /-- Union of mechanism parts equals `M`. -/
  union_M : M₁ ∪ M₂ = M
  /-- Disjointness of purview parts. -/
  disjoint_Z : Disjoint Z₁ Z₂
  /-- Union of purview parts equals `Z`. -/
  union_Z : Z₁ ∪ Z₂ = Z
  /-- Left part `(M₁, Z₁)` is nonempty. -/
  nonempty_left : M₁.Nonempty ∨ Z₁.Nonempty
  /-- Right part `(M₂, Z₂)` is nonempty. -/
  nonempty_right : M₂.Nonempty ∨ Z₂.Nonempty

namespace MechBipartition
variable {S : Type*} [DecidableEq S] {M Z : Finset S}

/-- Inclusion `π.M₁ ⊆ M`. -/
lemma subset_M_left (π : MechBipartition M Z) : π.M₁ ⊆ M := fun _ h ↦ π.union_M ▸ mem_union_left _ h
/-- Inclusion `π.M₂ ⊆ M`. -/
lemma subset_M_right (π : MechBipartition M Z) : π.M₂ ⊆ M :=
  fun _ h ↦ π.union_M ▸ mem_union_right _ h
/-- Inclusion `π.Z₁ ⊆ Z`. -/
lemma subset_Z_left (π : MechBipartition M Z) : π.Z₁ ⊆ Z := fun _ h ↦ π.union_Z ▸ mem_union_left _ h
/-- Inclusion `π.Z₂ ⊆ Z`. -/
lemma subset_Z_right (π : MechBipartition M Z) : π.Z₂ ⊆ Z :=
  fun _ h ↦ π.union_Z ▸ mem_union_right _ h

/-- Tuple projection of a `MechBipartition` into `Finset S × Finset S × Finset S × Finset S`. -/
def toTuple (π : MechBipartition M Z) : Finset S × Finset S × Finset S × Finset S :=
  (π.M₁, π.M₂, π.Z₁, π.Z₂)
/-- Injectivity of `MechBipartition.toTuple`. -/
lemma toTuple_injective : Function.Injective (@toTuple S _ M Z) := fun _ _ h ↦ by
  simp only [toTuple, Prod.mk.injEq] at h; exact MechBipartition.ext h.1 h.2.1 h.2.2.1 h.2.2.2
instance instDecidableEq : DecidableEq (MechBipartition M Z) := toTuple_injective.decidableEq

/-- Subtype representation of `MechBipartition M Z` inside powersets of `M` and `Z`. -/
def powersetSubtypeEquiv (M Z : Finset S) :
    MechBipartition M Z ≃
      { p : M.powerset × M.powerset × Z.powerset × Z.powerset //
        Disjoint p.1.1 p.2.1.1 ∧ p.1.1 ∪ p.2.1.1 = M ∧
        Disjoint p.2.2.1.1 p.2.2.2.1 ∧ p.2.2.1.1 ∪ p.2.2.2.1 = Z ∧
        (p.1.1.Nonempty ∨ p.2.2.1.1.Nonempty) ∧ (p.2.1.1.Nonempty ∨ p.2.2.2.1.Nonempty) } where
  toFun π := ⟨(⟨π.M₁, mem_powerset.2 π.subset_M_left⟩, ⟨π.M₂, mem_powerset.2 π.subset_M_right⟩,
      ⟨π.Z₁, mem_powerset.2 π.subset_Z_left⟩, ⟨π.Z₂, mem_powerset.2 π.subset_Z_right⟩),
    ⟨π.disjoint_M, π.union_M, π.disjoint_Z, π.union_Z, π.nonempty_left, π.nonempty_right⟩⟩
  invFun q := ⟨q.1.1.1, q.1.2.1.1, q.1.2.2.1.1, q.1.2.2.2.1, q.2.1, q.2.2.1, q.2.2.2.1,
    q.2.2.2.2.1, q.2.2.2.2.2.1, q.2.2.2.2.2.2⟩
  left_inv _ := MechBipartition.ext rfl rfl rfl rfl
  right_inv _ := by ext <;> rfl
instance instFintype : Fintype (MechBipartition M Z) :=
  Fintype.ofEquiv _ (powersetSubtypeEquiv M Z).symm

end MechBipartition

/-- Restriction of a sub-state `f : B → Bool` to a subset `A ⊆ B`. -/
@[expose] def restrictSub {S : Type*} {A B : Finset S} (hsub : A ⊆ B) (f : B → Bool) : A → Bool :=
  fun i ↦ f ⟨i.1, hsub i.2⟩
/-- Definitional unfolding of `InformationTheory.restrictSub`. -/
lemma restrictSub_def {S : Type*} {A B : Finset S} (hsub : A ⊆ B) (f : B → Bool) :
    restrictSub hsub f = fun i ↦ f ⟨i.1, hsub i.2⟩ := rfl
/-- Evaluation of `restrictSub` at an element `i : A`. -/
@[simp, grind =] lemma restrictSub_apply {S : Type*} {A B : Finset S} (hsub : A ⊆ B)
    (f : B → Bool) (i : A) : restrictSub hsub f i = f ⟨i.1, hsub i.2⟩ := rfl

end Bipartition

/-! ### 3. Integrated Effect and Cause Information ($\varphi_e, \varphi_c, \varphi_d$) -/

section MechanismPhi
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Partitioned effect repertoire `π_e^π(Z = yZ | M = m)` under a bipartition `π`. -/
@[expose] def mechPartEffectRep (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (yZ : Z → Bool) : ℝ :=
  mechEffectRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left yZ) *
  mechEffectRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂ (restrictSub π.subset_Z_right yZ)
/-- Definitional unfolding of `InformationTheory.mechPartEffectRep`. -/
lemma mechPartEffectRep_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (π : MechBipartition M Z) (yZ : Z → Bool) :
    mechPartEffectRep subS M m Z π yZ =
      mechEffectRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left yZ)
      * mechEffectRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂
        (restrictSub π.subset_Z_right yZ) := rfl
/-- `mechPartEffectRep` is nonnegative. -/
lemma mechPartEffectRep_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (yZ : Z → Bool) :
    0 ≤ mechPartEffectRep subS M m Z π yZ :=
  mul_nonneg (mechEffectRep_nonneg _ _ _ _ _) (mechEffectRep_nonneg _ _ _ _ _)

/-- Integrated effect information `φ_e(M = m, Z)` for a fixed candidate effect purview `Z`. -/
@[expose] def mechPhiEffectPurview (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) : ℝ :=
  have := Classical.dec (Nonempty (MechBipartition M Z))
  if h : Nonempty (MechBipartition M Z) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
      intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π)
  else 0
/-- Definitional unfolding of `InformationTheory.mechPhiEffectPurview`. -/
lemma mechPhiEffectPurview_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) :
    mechPhiEffectPurview subS M m Z = have := Classical.dec (Nonempty (MechBipartition M Z))
      if h : Nonempty (MechBipartition M Z) then Finset.univ.inf' (Finset.univ_nonempty_iff.2 h)
        fun π ↦ intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π)
      else 0 := rfl
/-- Upper bound on `mechPhiEffectPurview` from any specific bipartition `π`. -/
lemma mechPhiEffectPurview_le (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) :
    mechPhiEffectPurview subS M m Z ≤
      intrinsicDiff (mechEffectRep subS M m Z) (mechPartEffectRep subS M m Z π) := by
  rw [mechPhiEffectPurview_def, dite_eq_left ⟨π⟩]; exact Finset.inf'_le _ (Finset.mem_univ π)

/-- Mechanism integrated effect information `φ_e(M = m) = max_{Z ⊆ S} φ_e(M = m, Z)`. -/
@[expose] def mechPhiE (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty
    fun Z ↦ mechPhiEffectPurview subS M m Z
/-- Definitional unfolding of `InformationTheory.mechPhiE`. -/
lemma mechPhiE_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiE subS M m = (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty
      fun Z ↦ mechPhiEffectPurview subS M m Z := rfl
/-- Every candidate purview `Z` bounds `mechPhiE` from below. -/
lemma mechPhiEffectPurview_le_mechPhiE (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) : mechPhiEffectPurview subS M m Z ≤ mechPhiE subS M m :=
  Finset.le_sup' (fun W ↦ mechPhiEffectPurview subS M m W) (Finset.mem_univ Z)

/-- Integrated effect information on the empty purview vanishes. -/
@[simp, grind =] lemma mechPhiEffectPurview_empty (subS : BinarySubstrate S) (M : Finset S)
    (m : M → Bool) : mechPhiEffectPurview subS M m ∅ = 0 := by
  have heq : ∀ π : MechBipartition M ∅,
      mechEffectRep subS M m ∅ = mechPartEffectRep subS M m ∅ π := fun π ↦ funext fun _ ↦ by
    have hZ₁ := Finset.subset_empty.1 π.subset_Z_left
    have hZ₂ := Finset.subset_empty.1 π.subset_Z_right
    simp only [mechEffectRep_def, mechPartEffectRep_def, Finset.univ_eq_attach]
    rw [Finset.prod_eq_one fun j _ ↦ False.elim (Finset.notMem_empty j.1 j.2),
      Finset.prod_eq_one fun j _ ↦ False.elim (Finset.eq_empty_iff_forall_notMem.1 hZ₁ j.1 j.2),
      Finset.prod_eq_one fun j _ ↦ False.elim (Finset.eq_empty_iff_forall_notMem.1 hZ₂ j.1 j.2),
      one_mul]
  rw [mechPhiEffectPurview_def]; dsimp only; split_ifs with h
  · obtain ⟨π⟩ := h
    exact le_antisymm ((Finset.inf'_le _ (Finset.mem_univ π)).trans
      (by rw [heq π, intrinsicDiff_self]))
      (Finset.le_inf' _ _ fun π' _ ↦ by rw [heq π', intrinsicDiff_self])
  · rfl
/-- `mechPhiE` is always nonnegative. -/
lemma mechPhiE_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    0 ≤ mechPhiE subS M m :=
  (mechPhiEffectPurview_empty subS M m) ▸ mechPhiEffectPurview_le_mechPhiE subS M m ∅

/-- Single-unit cause likelihood `P(X'_i = bi | X_Z = xZ)` under uniform causal marginalization
outside `Z`. -/
@[expose] def mechUnitCauseLik (subS : BinarySubstrate S) (i : S) (bi : Bool)
    (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi
/-- Definitional unfolding of `InformationTheory.mechUnitCauseLik`. -/
lemma mechUnitCauseLik_def (subS : BinarySubstrate S) (i : S) (bi : Bool) (Z : Finset S)
    (xZ : Z → Bool) : mechUnitCauseLik subS i bi Z xZ =
      ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi := rfl
/-- `mechUnitCauseLik` is nonnegative. -/
lemma mechUnitCauseLik_nonneg (subS : BinarySubstrate S) (i : S) (bi : Bool)
    (Z : Finset S) (xZ : Z → Bool) : 0 ≤ mechUnitCauseLik subS i bi Z xZ :=
  mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun x _ ↦ subS.unitProb_nonneg i x bi)
/-- `mechUnitCauseLik` is at most `1`. -/
lemma mechUnitCauseLik_le_one (subS : BinarySubstrate S) (i : S) (bi : Bool)
    (Z : Finset S) (xZ : Z → Bool) : mechUnitCauseLik subS i bi Z xZ ≤ 1 := by
  have hsum : ∑ x ∈ agreeSet Z xZ, subS.unitProb i x bi ≤ (2 : ℝ) ^ (Fintype.card S - Z.card) := by
    simpa [card_agreeSet] using
      Finset.sum_le_sum (s := agreeSet Z xZ) fun x _ ↦ subS.unitProb_le_one i x bi
  calc mechUnitCauseLik subS i bi Z xZ
      ≤ ((1 / 2 : ℝ) ^ (Fintype.card S - Z.card)) * (2 : ℝ) ^ (Fintype.card S - Z.card) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg (by norm_num) _)
    _ = 1 := by rw [← mul_pow]; norm_num

/-- Unnormalized product cause likelihood `∏ i ∈ M, P(X'_i = m i | X_Z = xZ)`. -/
@[expose] def mechCauseRaw (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  ∏ i : M, mechUnitCauseLik subS i.1 (m i) Z xZ
/-- Definitional unfolding of `InformationTheory.mechCauseRaw`. -/
lemma mechCauseRaw_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (xZ : Z → Bool) : mechCauseRaw subS M m Z xZ = ∏ i : M, mechUnitCauseLik subS i.1 (m i) Z xZ :=
  rfl
/-- `mechCauseRaw` is nonnegative. -/
lemma mechCauseRaw_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (xZ : Z → Bool) : 0 ≤ mechCauseRaw subS M m Z xZ :=
  Finset.prod_nonneg fun i _ ↦ mechUnitCauseLik_nonneg subS i.1 (m i) Z xZ

/-- Normalized Bayesian cause repertoire `π_c(Z = xZ | M = m)` over candidate cause purview `Z`. -/
@[expose] def mechCauseRep (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (xZ : Z → Bool) : ℝ :=
  mechCauseRaw subS M m Z xZ / ∑ xZ' : Z → Bool, mechCauseRaw subS M m Z xZ'
/-- Definitional unfolding of `InformationTheory.mechCauseRep`. -/
lemma mechCauseRep_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (xZ : Z → Bool) : mechCauseRep subS M m Z xZ =
      mechCauseRaw subS M m Z xZ / ∑ xZ' : Z → Bool, mechCauseRaw subS M m Z xZ' := rfl
/-- `mechCauseRep` is nonnegative. -/
lemma mechCauseRep_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (xZ : Z → Bool) : 0 ≤ mechCauseRep subS M m Z xZ :=
  div_nonneg (mechCauseRaw_nonneg subS M m Z xZ)
    (Finset.sum_nonneg fun xZ' _ ↦ mechCauseRaw_nonneg subS M m Z xZ')

/-- Partitioned cause repertoire `π_c^π(Z = xZ | M = m)` under a bipartition `π`. -/
@[expose] def mechPartCauseRep (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (xZ : Z → Bool) : ℝ :=
  mechCauseRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left xZ) *
  mechCauseRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂ (restrictSub π.subset_Z_right xZ)
/-- Definitional unfolding of `InformationTheory.mechPartCauseRep`. -/
lemma mechPartCauseRep_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) (Z : Finset S)
    (π : MechBipartition M Z) (xZ : Z → Bool) :
    mechPartCauseRep subS M m Z π xZ =
      mechCauseRep subS π.M₁ (restrictSub π.subset_M_left m) π.Z₁ (restrictSub π.subset_Z_left xZ)
      * mechCauseRep subS π.M₂ (restrictSub π.subset_M_right m) π.Z₂
        (restrictSub π.subset_Z_right xZ) := rfl
/-- `mechPartCauseRep` is nonnegative. -/
lemma mechPartCauseRep_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) (xZ : Z → Bool) :
    0 ≤ mechPartCauseRep subS M m Z π xZ :=
  mul_nonneg (mechCauseRep_nonneg _ _ _ _ _) (mechCauseRep_nonneg _ _ _ _ _)

/-- Integrated cause information `φ_c(M = m, Z)` for a fixed candidate cause purview `Z`. -/
@[expose] def mechPhiCausePurview (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) : ℝ :=
  have := Classical.dec (Nonempty (MechBipartition M Z))
  if h : Nonempty (MechBipartition M Z) then
    Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦
      intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π)
  else 0
/-- Definitional unfolding of `InformationTheory.mechPhiCausePurview`. -/
lemma mechPhiCausePurview_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) :
    mechPhiCausePurview subS M m Z = have := Classical.dec (Nonempty (MechBipartition M Z))
      if h : Nonempty (MechBipartition M Z) then Finset.univ.inf' (Finset.univ_nonempty_iff.2 h)
        fun π ↦ intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π)
      else 0 := rfl
/-- Upper bound on `mechPhiCausePurview` from any specific bipartition `π`. -/
lemma mechPhiCausePurview_le (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) (π : MechBipartition M Z) :
    mechPhiCausePurview subS M m Z ≤
      intrinsicDiff (mechCauseRep subS M m Z) (mechPartCauseRep subS M m Z π) := by
  rw [mechPhiCausePurview_def, dite_eq_left ⟨π⟩]; exact Finset.inf'_le _ (Finset.mem_univ π)

/-- Mechanism integrated cause information `φ_c(M = m) = max_{Z ⊆ S} φ_c(M = m, Z)`. -/
@[expose] def mechPhiC (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty fun Z ↦ mechPhiCausePurview subS M m Z
/-- Definitional unfolding of `InformationTheory.mechPhiC`. -/
lemma mechPhiC_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiC subS M m = (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty
      fun Z ↦ mechPhiCausePurview subS M m Z := rfl
/-- Every candidate purview `Z` bounds `mechPhiC` from below. -/
lemma mechPhiCausePurview_le_mechPhiC (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (Z : Finset S) : mechPhiCausePurview subS M m Z ≤ mechPhiC subS M m :=
  Finset.le_sup' (fun W ↦ mechPhiCausePurview subS M m W) (Finset.mem_univ Z)

private lemma mechCauseRaw_empty_factor (subS : BinarySubstrate S) {M : Finset S} (m : M → Bool)
    (π : MechBipartition M ∅) :
    mechCauseRaw subS M m ∅ default =
      mechCauseRaw subS π.M₁ (restrictSub π.subset_M_left m) ∅ default *
      mechCauseRaw subS π.M₂ (restrictSub π.subset_M_right m) ∅ default := by
  simp only [mechCauseRaw_def, restrictSub_apply]
  let g : S → ℝ := fun x ↦
    mechUnitCauseLik subS x (if h : x ∈ M then m ⟨x, h⟩ else false) ∅ default
  have hg : ∀ (A : Finset S) (hA : A ⊆ M),
      (∏ i : A, mechUnitCauseLik subS i.1 (m ⟨i.1, hA i.2⟩) ∅ default) = ∏ x ∈ A, g x :=
    fun A hA ↦ by
      rw [univ_eq_attach, ← prod_attach A g]
      exact prod_congr rfl fun i _ ↦ by dsimp only [g]; rw [dite_eq_left (hA i.2)]
  rw [hg M Subset.rfl, hg π.M₁ π.subset_M_left, hg π.M₂ π.subset_M_right]
  conv_lhs => rw [← π.union_M]; exact prod_union π.disjoint_M

private lemma mechCauseRep_empty_eq_part (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (π : MechBipartition M ∅) : mechCauseRep subS M m ∅ = mechPartCauseRep subS M m ∅ π := by
  have hres0 : ∀ (M' : Finset S) (m' : M' → Bool) (A : Finset S) (hA : A = ∅) (hsub : A ⊆ ∅),
      mechCauseRep subS M' m' A (restrictSub hsub default) = mechCauseRep subS M' m' ∅ default :=
    fun _ _ _ hA _ ↦ by subst hA; rfl
  funext x; have hx : x = default := funext fun i ↦ False.elim (notMem_empty i.1 i.2)
  subst hx; simp only [mechPartCauseRep_def]
  rw [hres0 _ _ _ (subset_empty.1 π.subset_Z_left) π.subset_Z_left,
    hres0 _ _ _ (subset_empty.1 π.subset_Z_right) π.subset_Z_right]
  have hu : (univ : Finset ((∅ : Finset S) → Bool)) = {default} := by
    ext w; exact ⟨fun _ ↦ mem_singleton.2 (funext fun i ↦ False.elim (notMem_empty i.1 i.2)),
      fun _ ↦ mem_univ w⟩
  simp only [mechCauseRep_def, hu, sum_singleton]
  have hfac := mechCauseRaw_empty_factor subS m π
  by_cases hraw : mechCauseRaw subS M m ∅ default = 0
  · rw [hraw, zero_div]; rw [hraw] at hfac
    rcases mul_eq_zero.1 hfac.symm with h0 | h0
    · rw [h0, zero_div, zero_mul]
    · rw [h0, zero_div, mul_zero]
  · rw [div_self hraw, div_self (fun h0 ↦ hraw (by rw [hfac, h0, zero_mul])),
      div_self (fun h0 ↦ hraw (by rw [hfac, h0, mul_zero])), one_mul]

/-- Integrated cause information on the empty purview vanishes. -/
@[simp, grind =] lemma mechPhiCausePurview_empty (subS : BinarySubstrate S) (M : Finset S)
    (m : M → Bool) : mechPhiCausePurview subS M m ∅ = 0 := by
  rw [mechPhiCausePurview_def]; dsimp only; split_ifs with h
  · obtain ⟨π⟩ := h
    exact le_antisymm ((inf'_le _ (mem_univ π)).trans
      (by rw [mechCauseRep_empty_eq_part subS M m π, intrinsicDiff_self]))
      (le_inf' _ _ fun π' _ ↦ by rw [mechCauseRep_empty_eq_part subS M m π', intrinsicDiff_self])
  · rfl
/-- `mechPhiC` is always nonnegative. -/
lemma mechPhiC_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    0 ≤ mechPhiC subS M m :=
  (mechPhiCausePurview_empty subS M m) ▸ mechPhiCausePurview_le_mechPhiC subS M m ∅

/-- Mechanism integrated information `φ_d(M = m) = min(φ_e(M = m), φ_c(M = m))`. -/
@[expose] def mechPhiD (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) : ℝ :=
  min (mechPhiE subS M m) (mechPhiC subS M m)
/-- Definitional unfolding of `InformationTheory.mechPhiD`. -/
lemma mechPhiD_def (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m = min (mechPhiE subS M m) (mechPhiC subS M m) := rfl
/-- `mechPhiD` is nonnegative. -/
lemma mechPhiD_nonneg (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    0 ≤ mechPhiD subS M m := le_min (mechPhiE_nonneg subS M m) (mechPhiC_nonneg subS M m)
/-- `mechPhiD` is bounded above by `mechPhiE`. -/
lemma mechPhiD_le_mechPhiE (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m ≤ mechPhiE subS M m := min_le_left _ _
/-- `mechPhiD` is bounded above by `mechPhiC`. -/
lemma mechPhiD_le_mechPhiC (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool) :
    mechPhiD subS M m ≤ mechPhiC subS M m := min_le_right _ _

end MechanismPhi

/-! ### 4. Congruence, Distinctions, Relations, and PhiMax -/

section DistinctionsAndRelations

/-- Two sets of stated units `A, B : Finset (PurviewState V)` are consistent if they never assign
conflicting Boolean states to the same unit. -/
@[expose] def IsConsistentStatedUnits {V : Type*} (A B : Finset (PurviewState V)) : Prop :=
  ∀ i b₁ b₂, (i, b₁) ∈ A → (i, b₂) ∈ B → b₁ = b₂
/-- Definitional unfolding of `InformationTheory.IsConsistentStatedUnits`. -/
lemma isConsistentStatedUnits_def {V : Type*} (A B : Finset (PurviewState V)) :
    IsConsistentStatedUnits A B ↔ ∀ i b₁ b₂, (i, b₁) ∈ A → (i, b₂) ∈ B → b₁ = b₂ := Iff.rfl
/-- Consistency of stated units is reflexive on any `statedUnits Z z`. -/
lemma isConsistentStatedUnits_statedUnits_self {V : Type*} [DecidableEq V]
    (Z : Finset V) (z : Z → Bool) :
    IsConsistentStatedUnits (statedUnits Z z) (statedUnits Z z) := fun _ _ _ h₁ h₂ ↦ by
  rw [mem_statedUnits_iff] at h₁ h₂; exact h₁.choose_spec.symm.trans h₂.choose_spec
/-- Consistency of stated units is symmetric. -/
lemma isConsistentStatedUnits_symm {V : Type*} {A B : Finset (PurviewState V)}
    (h : IsConsistentStatedUnits A B) : IsConsistentStatedUnits B A :=
  fun i b₁ b₂ h₁ h₂ ↦ (h i b₂ b₁ h₂ h₁).symm

section MaxPair
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A state `z : Z → Bool` attains the intrinsic-difference maximum on purview `Z` for some
minimizing bipartition `π` of `(rep, partRep)` with value `phiZ`. -/
@[expose] def IsMaxPurviewState (M Z : Finset S) (z : Z → Bool) (rep : (Z → Bool) → ℝ)
    (partRep : MechBipartition M Z → (Z → Bool) → ℝ) (phiZ : ℝ) : Prop :=
  ∃ π : MechBipartition M Z, intrinsicDiff rep (partRep π) = phiZ ∧
    (if rep z = 0 then 0 else rep z * Real.logb 2 (rep z / partRep π z)) =
      intrinsicDiff rep (partRep π)
/-- Definitional unfolding of `InformationTheory.IsMaxPurviewState`. -/
lemma isMaxPurviewState_def (M Z : Finset S) (z : Z → Bool) (rep : (Z → Bool) → ℝ)
    (partRep : MechBipartition M Z → (Z → Bool) → ℝ) (phiZ : ℝ) :
    IsMaxPurviewState M Z z rep partRep phiZ ↔ ∃ π : MechBipartition M Z,
      intrinsicDiff rep (partRep π) = phiZ ∧
      (if rep z = 0 then 0 else rep z * Real.logb 2 (rep z / partRep π z)) =
        intrinsicDiff rep (partRep π) := Iff.rfl

/-- A pair `(Zc, zc, Ze, ze)` is a maximizing cause-effect purview pair for mechanism `M` in state
`sS` when `Zc`, `Ze` maximize `mechPhiCausePurview` and `mechPhiEffectPurview`, and `zc`, `ze`
attain the respective intrinsic-difference maxima (unconstrained by `m`, permitting inverters and
asymmetric cycles; cause-effect overlap is captured by stated-unit intersection in `relOverlap`). -/
@[expose] def IsCongruentMaxPair (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S)
    (Zc : Finset S) (zc : Zc → Bool) (Ze : Finset S) (ze : Ze → Bool) : Prop :=
  let m : M → Bool := fun i ↦ sS i.1
  mechPhiCausePurview subS M m Zc = mechPhiC subS M m ∧
  mechPhiEffectPurview subS M m Ze = mechPhiE subS M m ∧
  IsMaxPurviewState M Zc zc (mechCauseRep subS M m Zc) (mechPartCauseRep subS M m Zc)
    (mechPhiCausePurview subS M m Zc) ∧
  IsMaxPurviewState M Ze ze (mechEffectRep subS M m Ze) (mechPartEffectRep subS M m Ze)
    (mechPhiEffectPurview subS M m Ze)
/-- Definitional unfolding of `InformationTheory.IsCongruentMaxPair`. -/
lemma isCongruentMaxPair_def (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S)
    (Zc : Finset S) (zc : Zc → Bool) (Ze : Finset S) (ze : Ze → Bool) :
    IsCongruentMaxPair subS sS M Zc zc Ze ze ↔ let m : M → Bool := fun i ↦ sS i.1
      mechPhiCausePurview subS M m Zc = mechPhiC subS M m ∧
      mechPhiEffectPurview subS M m Ze = mechPhiE subS M m ∧
      IsMaxPurviewState M Zc zc (mechCauseRep subS M m Zc) (mechPartCauseRep subS M m Zc)
        (mechPhiCausePurview subS M m Zc) ∧
      IsMaxPurviewState M Ze ze (mechEffectRep subS M m Ze) (mechPartEffectRep subS M m Ze)
        (mechPhiEffectPurview subS M m Ze) := Iff.rfl

private lemma exists_maxPurviewState_of_pos (M : Finset S) (rep : ∀ Z : Finset S, (Z → Bool) → ℝ)
    (partRep : ∀ Z : Finset S, MechBipartition M Z → (Z → Bool) → ℝ) (phiZ : Finset S → ℝ)
    (hphiZ : ∀ Z, phiZ Z = have := Classical.dec (Nonempty (MechBipartition M Z))
      if h : Nonempty (MechBipartition M Z) then
        Finset.univ.inf' (Finset.univ_nonempty_iff.2 h) fun π ↦ intrinsicDiff (rep Z) (partRep Z π)
      else 0)
    (hpos : 0 < (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty phiZ) :
    ∃ (Z : Finset S) (z : Z → Bool),
      phiZ Z = (Finset.univ : Finset (Finset S)).sup' Finset.univ_nonempty phiZ ∧
      IsMaxPurviewState M Z z (rep Z) (partRep Z) (phiZ Z) := by
  obtain ⟨Z, _, hZ⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty phiZ
  have hne : Nonempty (MechBipartition M Z) := by
    by_contra hne; rw [hphiZ Z, dite_eq_right hne] at hZ; linarith
  obtain ⟨π, _, hπ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.2 hne)
    (fun π : MechBipartition M Z ↦ intrinsicDiff (rep Z) (partRep Z π))
  have : Nonempty (Z → Bool) := ⟨fun _ ↦ false⟩
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_eq_sup' (s := (Finset.univ : Finset (Z → Bool)))
    Finset.univ_nonempty (fun w ↦
      if rep Z w = 0 then 0 else rep Z w * Real.logb 2 (rep Z w / partRep Z π w))
  exact ⟨Z, z, hZ.symm, π, by rw [hphiZ Z, dite_eq_left hne]; exact hπ.symm,
    by rw [intrinsicDiff_eq_sup']; exact hz.symm⟩

/-- Every mechanism `M` with positive `mechPhiD` admits a maximizing cause-effect purview pair. -/
lemma exists_isCongruentMaxPair_of_pos (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S)
    (hpos : 0 < mechPhiD subS M (fun i ↦ sS i.1)) :
    ∃ Zc zc Ze ze, IsCongruentMaxPair subS sS M Zc zc Ze ze := by
  let m : M → Bool := fun i ↦ sS i.1
  obtain ⟨Zc, zc, hZc, hzc⟩ := exists_maxPurviewState_of_pos M (mechCauseRep subS M m)
    (mechPartCauseRep subS M m) (mechPhiCausePurview subS M m) (fun _ ↦ rfl)
    (lt_of_lt_of_le hpos (mechPhiD_le_mechPhiC subS M m))
  obtain ⟨Ze, ze, hZe, hze⟩ := exists_maxPurviewState_of_pos M (mechEffectRep subS M m)
    (mechPartEffectRep subS M m) (mechPhiEffectPurview subS M m) (fun _ ↦ rfl)
    (lt_of_lt_of_le hpos (mechPhiD_le_mechPhiE subS M m))
  exact ⟨Zc, zc, Ze, ze, hZc, hZe, hzc, hze⟩

/-- Predicate expressing that `M : Finset S` is a distinction mechanism inside `(subS, sS)`. -/
@[expose] def IsSubDistinctionMech (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S) :
    Prop :=
  M.Nonempty ∧ 0 < mechPhiD subS M (fun i ↦ sS i.1) ∧
  ∃ Zc zc Ze ze, IsCongruentMaxPair subS sS M Zc zc Ze ze
/-- Definitional unfolding of `InformationTheory.IsSubDistinctionMech`. -/
lemma isSubDistinctionMech_def (subS : BinarySubstrate S) (sS : S → Bool) (M : Finset S) :
    IsSubDistinctionMech subS sS M ↔ M.Nonempty ∧ 0 < mechPhiD subS M (fun i ↦ sS i.1) ∧
      ∃ Zc zc Ze ze, IsCongruentMaxPair subS sS M Zc zc Ze ze := Iff.rfl

/-- The finite set of all distinction mechanisms `M : Finset S` of `(subS, sS)`. -/
@[expose] def distinctionMechs (subS : BinarySubstrate S) (sS : S → Bool) : Finset (Finset S) :=
  have := Classical.decPred (IsSubDistinctionMech subS sS)
  Finset.univ.filter fun M ↦ IsSubDistinctionMech subS sS M
/-- Definitional unfolding of `InformationTheory.distinctionMechs`. -/
lemma distinctionMechs_def (subS : BinarySubstrate S) (sS : S → Bool) :
    distinctionMechs subS sS = have := Classical.decPred (IsSubDistinctionMech subS sS)
      Finset.univ.filter fun M ↦ IsSubDistinctionMech subS sS M := rfl
/-- Membership characterization for `InformationTheory.distinctionMechs`. -/
@[simp, grind =] lemma mem_distinctionMechs_iff (subS : BinarySubstrate S) (sS : S → Bool)
    (M : Finset S) : M ∈ distinctionMechs subS sS ↔ IsSubDistinctionMech subS sS M := by
  simp [distinctionMechs_def]

end MaxPair

/-- Predicate expressing that `M : Finset V` is a distinction mechanism within candidate
substrate `U : Finset V` (clamped outside `U` to `u` and evaluated at state `s`). -/
@[expose] def IsDistinctionMech {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) (M : Finset V) : Prop :=
  M ⊆ U ∧ M.Nonempty ∧ let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
    let MU := U.attach.filter (fun i ↦ i.1 ∈ M)
    0 < mechPhiD subU MU (fun i ↦ sU i.1) ∧
    ∃ Zc zc Ze ze, IsCongruentMaxPair subU sU MU Zc zc Ze ze
/-- Definitional unfolding of `InformationTheory.IsDistinctionMech`. -/
lemma isDistinctionMech_def {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) (M : Finset V) :
    IsDistinctionMech sub U u s M ↔ M ⊆ U ∧ M.Nonempty ∧
      let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
      let MU := U.attach.filter (fun i ↦ i.1 ∈ M)
      0 < mechPhiD subU MU (fun i ↦ sU i.1) ∧
      ∃ Zc zc Ze ze, IsCongruentMaxPair subU sU MU Zc zc Ze ze := Iff.rfl

/-- Correspondence between `IsDistinctionMech sub U u s M` and membership of
`U.attach.filter (fun i ↦ i.1 ∈ M)` in `distinctionMechs`. -/
lemma isDistinctionMech_iff_mem_distinctionMechs {V : Type*} [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) {M : Finset V} (hMU : M ⊆ U) :
    IsDistinctionMech sub U u s M ↔
      U.attach.filter (fun i ↦ i.1 ∈ M) ∈
        distinctionMechs (sub.condSubstrate U u) (fun j ↦ s j.1) := by
  rw [isDistinctionMech_def, mem_distinctionMechs_iff, isSubDistinctionMech_def]
  have hne : (U.attach.filter (fun i ↦ i.1 ∈ M)).Nonempty ↔ M.Nonempty :=
    ⟨fun ⟨x, hx⟩ ↦ ⟨x.1, (Finset.mem_filter.1 hx).2⟩,
     fun ⟨v, hv⟩ ↦ ⟨⟨v, hMU hv⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩⟩
  simp only [hMU, true_and, hne]

/-- Union of stated cause and effect purviews `statedUnits Zc zc ∪ statedUnits Ze ze`. -/
@[expose] def distinctionSupport {U : Type*} [DecidableEq U]
    (Zc : Finset U) (zc : Zc → Bool) (Ze : Finset U) (ze : Ze → Bool) :
    Finset (PurviewState U) := statedUnits Zc zc ∪ statedUnits Ze ze
/-- Definitional unfolding of `InformationTheory.distinctionSupport`. -/
lemma distinctionSupport_def {U : Type*} [DecidableEq U] (Zc : Finset U) (zc : Zc → Bool)
    (Ze : Finset U) (ze : Ze → Bool) :
    distinctionSupport Zc zc Ze ze = statedUnits Zc zc ∪ statedUnits Ze ze := rfl

/-- A congruent selector chooses a maximizing cause-effect purview pair `(Zc, zc, Ze, ze)` for
each distinction mechanism `M : Finset U` of `(sub.condSubstrate U u, sU)`. -/
structure CongruentSelector {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) where
  /-- Selected cause purview for each distinction mechanism. -/
  Zc : ∀ M : Finset U, IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M → Finset U
  /-- Selected cause purview state for each distinction mechanism. -/
  zc : ∀ (M : Finset U) (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M),
    Zc M hM → Bool
  /-- Selected effect purview for each distinction mechanism. -/
  Ze : ∀ M : Finset U, IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M → Finset U
  /-- Selected effect purview state for each distinction mechanism. -/
  ze : ∀ (M : Finset U) (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M),
    Ze M hM → Bool
  /-- Maximality certificate for each chosen cause-effect purview pair. -/
  congruent : ∀ (M : Finset U)
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M),
    IsCongruentMaxPair (sub.condSubstrate U u) (fun j ↦ s j.1) M
      (Zc M hM) (zc M hM) (Ze M hM) (ze M hM)

namespace CongruentSelector
variable {V : Type*} [Fintype V] [DecidableEq V]
  {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}

/-- Every `(sub, U, u, s)` admits at least one `CongruentSelector` by classical choice. -/
instance instNonempty : Nonempty (CongruentSelector sub U u s) :=
  ⟨⟨fun _ hM ↦ Classical.choose hM.2.2,
    fun _ hM ↦ Classical.choose (Classical.choose_spec hM.2.2),
    fun _ hM ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec hM.2.2)),
    fun _ hM ↦ Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM.2.2))),
    fun _ hM ↦ Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM.2.2)))⟩⟩

/-- Stated cause purview `statedUnits Zc zc` assigned by `σ` to `M` (`∅` if non-distinction). -/
@[expose] def causeSupport (σ : CongruentSelector sub U u s) (M : Finset U) :
    Finset (PurviewState U) :=
  have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
  if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
    statedUnits (σ.Zc M hM) (σ.zc M hM) else ∅
/-- Evaluation of `CongruentSelector.causeSupport` on a distinction mechanism `M`. -/
@[simp, grind =] lemma causeSupport_of_isSubDistinctionMech (σ : CongruentSelector sub U u s)
    {M : Finset U} (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    σ.causeSupport M = statedUnits (σ.Zc M hM) (σ.zc M hM) := by rw [causeSupport, dite_eq_left hM]

/-- Stated effect purview `statedUnits Ze ze` assigned by `σ` to `M` (`∅` if non-distinction). -/
@[expose] def effectSupport (σ : CongruentSelector sub U u s) (M : Finset U) :
    Finset (PurviewState U) :=
  have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
  if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
    statedUnits (σ.Ze M hM) (σ.ze M hM) else ∅
/-- Evaluation of `CongruentSelector.effectSupport` on a distinction mechanism `M`. -/
@[simp, grind =] lemma effectSupport_of_isSubDistinctionMech (σ : CongruentSelector sub U u s)
    {M : Finset U} (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    σ.effectSupport M = statedUnits (σ.Ze M hM) (σ.ze M hM) := by
  rw [effectSupport, dite_eq_left hM]

/-- Purview support `statedUnits Zc zc ∪ statedUnits Ze ze` assigned by `σ` to `M : Finset U`
(equal to `∅` when `M` is not a distinction mechanism). -/
@[expose] def support (σ : CongruentSelector sub U u s) (M : Finset U) : Finset (PurviewState U) :=
  have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
  if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
    distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM) else ∅
/-- Definitional unfolding of `CongruentSelector.support`. -/
lemma support_def (σ : CongruentSelector sub U u s) (M : Finset U) :
    σ.support M =
      have := Classical.dec (IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M)
      if hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M then
        distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM) else ∅ := rfl
/-- Evaluation of `CongruentSelector.support` on a distinction mechanism `M`. -/
@[simp, grind =] lemma support_of_isSubDistinctionMech (σ : CongruentSelector sub U u s)
    {M : Finset U} (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    σ.support M = distinctionSupport (σ.Zc M hM) (σ.zc M hM) (σ.Ze M hM) (σ.ze M hM) := by
  rw [support_def, dite_eq_left hM]
/-- `σ.support M` equals `σ.causeSupport M ∪ σ.effectSupport M`. -/
lemma support_eq_causeSupport_union_effectSupport (σ : CongruentSelector sub U u s) (M : Finset U) :
    σ.support M = σ.causeSupport M ∪ σ.effectSupport M := by
  rw [support_def, causeSupport, effectSupport]; split_ifs <;> simp [distinctionSupport_def]

/-- For every distinction mechanism `M`, `σ.support M` is nonempty. -/
lemma support_nonempty (σ : CongruentSelector sub U u s) {M : Finset U}
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    (σ.support M).Nonempty := by
  let subU := sub.condSubstrate U u; let m : M → Bool := fun i ↦ s i.1.1
  have hphiE_pos : 0 < mechPhiE subU M m := lt_of_lt_of_le hM.2.1 (mechPhiD_le_mechPhiE subU M m)
  have hZe_max := (σ.congruent M hM).2.1
  have hZe_ne : (σ.Ze M hM).Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, mechPhiEffectPurview_empty] at hZe_max; linarith
  obtain ⟨j, hj⟩ := hZe_ne
  rw [support_of_isSubDistinctionMech σ hM, distinctionSupport_def]
  exact ⟨(j, σ.ze M hM ⟨j, hj⟩), Finset.mem_union_right _ ((mem_statedUnits_iff _ _ _).2 ⟨hj, rfl⟩)⟩
/-- For every distinction mechanism `M`, `0 < (σ.support M).card`. -/
lemma card_support_pos (σ : CongruentSelector sub U u s) {M : Finset U}
    (hM : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    0 < (σ.support M).card := Finset.card_pos.2 (σ.support_nonempty hM)

end CongruentSelector

section StructurePhi
variable {V : Type*} [Fintype V] [DecidableEq V]
  {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}

/-- A relation face `F` over distinction mechanisms `d` selects at least two mechanism-purview
pairs `(M, isEffect)` (`false` = cause, `true` = effect) with `x.1 ∈ d` for all `x ∈ F` and at
least one purview from each `M ∈ d`. -/
@[expose] def IsRelationFace {U : Type*} (d : Finset (Finset U))
    (F : Finset (Finset U × Bool)) : Prop :=
  (∀ x ∈ F, x.1 ∈ d) ∧ 2 ≤ F.card ∧ ∀ M ∈ d, (M, false) ∈ F ∨ (M, true) ∈ F

/-- Maximal relation overlap `o(d)` of `d : Finset (Finset U)`: `⋂_{M ∈ d} σ.support M` for
`2 ≤ d.card`, `σ.causeSupport M ∩ σ.effectSupport M` for a singleton `{M}` (self-relation), and
`∅` for `d = ∅`. -/
@[expose] def relOverlap (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    Finset (PurviewState U) :=
  if 2 ≤ d.card then d.inf σ.support
  else if d.Nonempty then d.inf fun M ↦ σ.causeSupport M ∩ σ.effectSupport M else ∅
/-- Definitional unfolding of `InformationTheory.relOverlap`. -/
lemma relOverlap_def (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    relOverlap σ d = if 2 ≤ d.card then d.inf σ.support
      else if d.Nonempty then d.inf fun M ↦ σ.causeSupport M ∩ σ.effectSupport M else ∅ := rfl
/-- `relOverlap` vanishes on the empty distinction family `∅`. -/
@[simp, grind =] lemma relOverlap_empty (σ : CongruentSelector sub U u s) : relOverlap σ ∅ = ∅ := by
  simp [relOverlap_def]
/-- On `{M}`, `relOverlap σ {M}` equals `σ.causeSupport M ∩ σ.effectSupport M`. -/
@[simp, grind =] lemma relOverlap_singleton (σ : CongruentSelector sub U u s) (M : Finset U) :
    relOverlap σ {M} = σ.causeSupport M ∩ σ.effectSupport M := by simp [relOverlap_def]
/-- On any family `d` with `2 ≤ d.card`, `relOverlap σ d` equals `d.inf σ.support`. -/
lemma relOverlap_of_two_le (σ : CongruentSelector sub U u s) {d : Finset (Finset U)}
    (hd : 2 ≤ d.card) : relOverlap σ d = d.inf σ.support := by rw [relOverlap_def, ite_eq_left hd]

/-- Face-existence characterization of `relOverlap σ d`: `p ∈ relOverlap σ d` iff there exists a
valid relation face `F` over `d` whose selected cause/effect purviews all contain `p`. -/
theorem mem_relOverlap_iff_exists_face (σ : CongruentSelector sub U u s)
    (d : Finset (Finset U)) (p : PurviewState U) :
    p ∈ relOverlap σ d ↔
      ∃ F : Finset (Finset U × Bool), IsRelationFace d F ∧
        ∀ x ∈ F, p ∈ if x.2 then σ.effectSupport x.1 else σ.causeSupport x.1 := by
  by_cases h2 : 2 ≤ d.card
  · rw [relOverlap_of_two_le σ h2, mem_inf]
    refine ⟨fun hp ↦ ?_, fun ⟨F, ⟨_, _, hcov⟩, hF⟩ M hMd ↦ ?_⟩
    · let f : Finset U → Finset U × Bool := fun M ↦ (M, decide (p ∉ σ.causeSupport M))
      refine ⟨d.image f,
        ⟨fun x hx ↦ (mem_image.1 hx).choose_spec.2 ▸ (mem_image.1 hx).choose_spec.1,
         by rw [card_image_of_injective _ fun _ _ h ↦ congrArg Prod.fst h]; exact h2,
         fun M hMd ↦ by
           have hm := mem_image_of_mem f hMd
           by_cases hc : p ∈ σ.causeSupport M <;> [left; right] <;> simpa [f, hc] using hm⟩,
        fun x hx ↦ by
          obtain ⟨M, hMd, rfl⟩ := mem_image.1 hx
          have hMp := σ.support_eq_causeSupport_union_effectSupport M ▸ hp M hMd
          rw [mem_union] at hMp; by_cases hc : p ∈ σ.causeSupport M <;>
            simp [f, hc, hMp.resolve_left]⟩
    · rw [σ.support_eq_causeSupport_union_effectSupport, mem_union]
      rcases hcov M hMd with h0 | h1
      · exact Or.inl (by simpa using hF (M, false) h0)
      · exact Or.inr (by simpa using hF (M, true) h1)
  · by_cases hne : d.Nonempty
    · have hd1 : d.card = 1 := by have := card_pos.2 hne; omega
      obtain ⟨M, rfl⟩ := card_eq_one.1 hd1
      rw [relOverlap_singleton, mem_inter]
      refine ⟨fun ⟨hc, he⟩ ↦ ⟨{(M, false), (M, true)}, ⟨fun x hx ↦ by
        simp only [mem_insert, mem_singleton] at hx ⊢; rcases hx with rfl | rfl <;> rfl,
        by rw [card_pair (by simp)], fun N hN ↦ mem_singleton.1 hN ▸ Or.inl (mem_insert_self _ _)⟩,
        fun x hx ↦ by rcases mem_insert.1 hx with rfl | hx
                      · simpa using hc
                      · rw [mem_singleton.1 hx]; simpa using he⟩,
        fun ⟨F, ⟨hsub, hcard, _⟩, hF⟩ ↦ ?_⟩
      have hFeq : F = {(M, false), (M, true)} := eq_of_subset_of_card_le
        (fun ⟨N, b⟩ hx ↦ by have hN := mem_singleton.1 (hsub _ hx); subst hN; cases b <;> simp)
        (by rw [card_pair (by simp)]; exact hcard)
      rw [hFeq] at hF
      exact ⟨by simpa using hF (M, false) (mem_insert_self _ _),
        by simpa using hF (M, true) (mem_insert_of_mem (mem_singleton_self _))⟩
    · rw [not_nonempty_iff_eq_empty.1 hne, relOverlap_empty]; simp only [notMem_empty, false_iff]
      rintro ⟨F, ⟨hsub, hcard, _⟩, _⟩
      have hF : F = ∅ := eq_empty_of_forall_notMem fun x hx ↦ notMem_empty x.1 (hsub x hx)
      rw [hF, card_empty] at hcard; omega

/-- Face-existence characterization of `d.inf σ.support` for `2 ≤ d.card`: `p ∈ d.inf σ.support`
iff there exists a valid relation face `F` over `d` whose selected purviews all contain `p`. -/
theorem mem_inf_support_iff_exists_face (σ : CongruentSelector sub U u s)
    {d : Finset (Finset U)} (hd : 2 ≤ d.card) (p : PurviewState U) :
    p ∈ d.inf σ.support ↔
      ∃ F : Finset (Finset U × Bool), IsRelationFace d F ∧
        ∀ x ∈ F, p ∈ if x.2 then σ.effectSupport x.1 else σ.causeSupport x.1 := by
  rw [← relOverlap_of_two_le σ hd, mem_relOverlap_iff_exists_face]
/-- Membership characterization of `relOverlap σ d` for `2 ≤ d.card`. -/
lemma mem_relOverlap_iff (σ : CongruentSelector sub U u s) {d : Finset (Finset U)}
    (hd : 2 ≤ d.card) (p : PurviewState U) :
    p ∈ relOverlap σ d ↔ ∀ M ∈ d, p ∈ σ.support M := by
  rw [relOverlap_of_two_le σ hd, Finset.mem_inf]
/-- Membership characterization of `relOverlap σ {M}` for a singleton self-relation. -/
lemma mem_relOverlap_singleton_iff (σ : CongruentSelector sub U u s) (M : Finset U)
    (p : PurviewState U) : p ∈ relOverlap σ {M} ↔ p ∈ σ.causeSupport M ∧ p ∈ σ.effectSupport M := by
  rw [relOverlap_singleton, Finset.mem_inter]
/-- `relOverlap σ d` is always a subset of `σ.support M` for every `M ∈ d`. -/
lemma relOverlap_subset_support (σ : CongruentSelector sub U u s) {d : Finset (Finset U)}
    {M : Finset U} (hM : M ∈ d) : relOverlap σ d ⊆ σ.support M := fun p hp ↦ by
  obtain ⟨F, ⟨_, _, hcov⟩, hF⟩ := (mem_relOverlap_iff_exists_face σ d p).1 hp
  rw [σ.support_eq_causeSupport_union_effectSupport, Finset.mem_union]
  rcases hcov M hM with h0 | h1
  · exact Or.inl (by simpa using hF (M, false) h0)
  · exact Or.inr (by simpa using hF (M, true) h1)

/-- Relation integrated information `φ_r(d)` for a subset `d : Finset (Finset U)` of distinctions.
For `{M}` (self-relation), `relOverlap σ {M} = σ.causeSupport M ∩ σ.effectSupport M` (vanishing when
cause and effect purviews are disjoint); for `2 ≤ d.card`, `relOverlap σ d = d.inf σ.support`. -/
@[expose] def relPhi (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) : ℝ :=
  if h : d.Nonempty then
    ((relOverlap σ d).card : ℝ) *
      (d.inf' h fun M ↦ mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1.1) /
        ((σ.support M).card : ℝ))
  else 0
/-- Definitional unfolding of `InformationTheory.relPhi`. -/
lemma relPhi_def (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) :
    relPhi σ d = if h : d.Nonempty then ((relOverlap σ d).card : ℝ) *
      (d.inf' h fun M ↦ mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1.1) /
        ((σ.support M).card : ℝ)) else 0 := rfl
/-- `relPhi σ d` is nonnegative for every `d : Finset (Finset U)`. -/
lemma relPhi_nonneg (σ : CongruentSelector sub U u s) (d : Finset (Finset U)) : 0 ≤ relPhi σ d := by
  rw [relPhi_def]; split_ifs with h
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.le_inf' _ _ fun M _ ↦
      div_nonneg (mechPhiD_nonneg _ _ _) (Nat.cast_nonneg _))
  · exact le_rfl
/-- Evaluation of `relPhi` on a singleton self-relation `{M}`. -/
lemma relPhi_singleton (σ : CongruentSelector sub U u s) (M : Finset U) :
    relPhi σ {M} = ((σ.causeSupport M ∩ σ.effectSupport M).card : ℝ) *
      (mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1.1) / ((σ.support M).card : ℝ)) := by
  rw [relPhi_def, dite_eq_left (Finset.singleton_nonempty M)]; simp [relOverlap_singleton]
/-- A self-relation `{M}` contributes `0` when its cause and effect purviews are disjoint. -/
lemma relPhi_singleton_eq_zero_of_disjoint (σ : CongruentSelector sub U u s) (M : Finset U)
    (hdisj : Disjoint (σ.causeSupport M) (σ.effectSupport M)) : relPhi σ {M} = 0 := by
  rw [relPhi_singleton, Finset.disjoint_iff_inter_eq_empty.1 hdisj]; simp
/-- For every distinction `M ∈ d`, `relPhi σ d` is bounded above by `mechPhiD` of `M`. -/
lemma relPhi_le_mechPhiD (σ : CongruentSelector sub U u s) {d : Finset (Finset U)} {M : Finset U}
    (hM : M ∈ d) (hdist : IsSubDistinctionMech (sub.condSubstrate U u) (fun j ↦ s j.1) M) :
    relPhi σ d ≤ mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1.1) := by
  have hd_ne : d.Nonempty := ⟨M, hM⟩; rw [relPhi_def, dite_eq_left hd_ne]
  have hpos : (0 : ℝ) < ((σ.support M).card : ℝ) := Nat.cast_pos.2 (σ.card_support_pos hdist)
  exact (mul_le_mul (Nat.cast_le.2 (Finset.card_le_card (relOverlap_subset_support σ hM)))
    (Finset.inf'_le _ hM) (Finset.le_inf' _ _ fun _ _ ↦
      div_nonneg (mechPhiD_nonneg _ _ _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)).trans_eq (mul_div_cancel₀ _ hpos.ne')

/-- Total integrated information `Φ(σ)` of a cause-effect structure selected by `σ`, summing `φ_d`
over distinctions and `φ_r` over nonempty subsets of distinctions. -/
@[expose] def structPhi (σ : CongruentSelector sub U u s) : ℝ :=
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
  (∑ M ∈ distinctionMechs subU sU, mechPhiD subU M (fun i ↦ sU i.1)) +
    ∑ d ∈ (distinctionMechs subU sU).powerset.filter Finset.Nonempty, relPhi σ d
/-- Definitional unfolding of `InformationTheory.structPhi`. -/
lemma structPhi_def (σ : CongruentSelector sub U u s) :
    structPhi σ = let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
      (∑ M ∈ distinctionMechs subU sU, mechPhiD subU M (fun i ↦ sU i.1)) +
        ∑ d ∈ (distinctionMechs subU sU).powerset.filter Finset.Nonempty, relPhi σ d := rfl
/-- `structPhi σ` is nonnegative for every selector `σ`. -/
lemma structPhi_nonneg (σ : CongruentSelector sub U u s) : 0 ≤ structPhi σ :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ mechPhiD_nonneg _ _ _)
    (Finset.sum_nonneg fun d _ ↦ relPhi_nonneg σ d)

end StructurePhi

/-- The range of `structPhi` across all congruent selectors `σ` is bounded above. -/
theorem bddAbove_range_structPhi {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) :
    BddAbove (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ) := by
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
  let D := distinctionMechs subU sU
  refine ⟨(∑ M ∈ D, mechPhiD subU M (fun i ↦ sU i.1)) +
      ∑ d ∈ D.powerset.filter Finset.Nonempty,
        if h : d.Nonempty then mechPhiD subU h.choose (fun i ↦ sU i.1) else 0, ?_⟩
  rintro _ ⟨σ, rfl⟩; dsimp only; rw [structPhi_def]; dsimp only
  refine add_le_add le_rfl (Finset.sum_le_sum fun d hd ↦ ?_)
  have hd_mem : d ⊆ D ∧ d.Nonempty := by simpa [Finset.mem_filter, Finset.mem_powerset] using hd
  rw [dite_eq_left hd_mem.2]
  exact relPhi_le_mechPhiD σ hd_mem.2.choose_spec
    ((mem_distinctionMechs_iff subU sU _).1 (hd_mem.1 hd_mem.2.choose_spec))

/-- System-level integrated information `Φ_max` of subsystem `U` with background state `u` and
current state `s`, defined as the supremum of `structPhi σ` over all congruent selectors `σ`. -/
@[expose] def PhiMax {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) : ℝ :=
  sSup (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ)
/-- Definitional unfolding of `InformationTheory.PhiMax`. -/
lemma PhiMax_def {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) :
    PhiMax sub U u s = sSup (Set.range fun σ : CongruentSelector sub U u s ↦ structPhi σ) := rfl
/-- Every congruent selector `σ` bounds `PhiMax` from below. -/
theorem structPhi_le_phiMax {V : Type*} [Fintype V] [DecidableEq V]
    {sub : BinarySubstrate V} {U : Finset V} {u s : V → Bool}
    (σ : CongruentSelector sub U u s) : structPhi σ ≤ PhiMax sub U u s :=
  le_csSup (bddAbove_range_structPhi sub U u s) ⟨σ, rfl⟩
/-- `PhiMax` is always nonnegative. -/
lemma phiMax_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool) : 0 ≤ PhiMax sub U u s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
  exact (structPhi_nonneg σ).trans (structPhi_le_phiMax σ)

end DistinctionsAndRelations

/-! ### 5. Common-Stated-Unit Lower Bound on PhiMax -/

section CommonUnitBound

/-- Number of subsets of cardinality at least `2` in a finite set `F` equals
`2 ^ F.card - 1 - F.card`. -/
theorem card_powerset_filter_two_le {α : Type*} (F : Finset α) :
    (F.powerset.filter (fun d ↦ 2 ≤ d.card)).card = 2 ^ F.card - 1 - F.card := by
  classical
  have hsub : ({∅} ∪ F.image singleton : Finset (Finset α)) ⊆ F.powerset := fun d hd ↦ by
    simp only [mem_union, mem_singleton, mem_image, mem_powerset] at hd ⊢
    rcases hd with rfl | ⟨x, hx, rfl⟩
    · exact empty_subset F
    · exact singleton_subset_iff.2 hx
  have hdiff : F.powerset.filter (fun d ↦ 2 ≤ d.card) = F.powerset \ ({∅} ∪ F.image singleton) := by
    ext d; simp only [mem_filter, mem_sdiff, mem_union, mem_singleton, mem_image, mem_powerset]
    refine ⟨fun ⟨hs, hge⟩ ↦ ⟨hs, by rintro (rfl | ⟨x, _, rfl⟩) <;> simp at hge⟩,
      fun ⟨hs, hn⟩ ↦ ⟨hs, ?_⟩⟩
    by_contra hlt; rcases (by omega : d.card = 0 ∨ d.card = 1) with h0 | h1
    · exact hn (Or.inl (card_eq_zero.1 h0))
    · obtain ⟨x, rfl⟩ := card_eq_one.1 h1; exact hn (Or.inr ⟨x, hs (mem_singleton_self x), rfl⟩)
  have hdisj : Disjoint ({∅} : Finset (Finset α)) (F.image singleton) :=
    disjoint_left.2 fun _ h0 h1 ↦ by
      rcases mem_image.1 h1 with ⟨x, _, rfl⟩; exact singleton_ne_empty x (mem_singleton.1 h0)
  rw [hdiff, card_sdiff_of_subset hsub, card_union_of_disjoint hdisj, card_singleton,
    card_image_of_injective _ singleton_injective, card_powerset]; omega

/-- Common-stated-unit lower bound on `PhiMax`: if a family `F` of distinction mechanisms in `U`
all share a stated unit `p : PurviewState U` in every maximizing support with normalized
integrated information at least `c > 0`, then `((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ PhiMax`. -/
theorem le_phiMax_of_statedUnit_family {V : Type*} [Fintype V] [DecidableEq V]
    (sub : BinarySubstrate V) (U : Finset V) (u s : V → Bool)
    (F : Finset (Finset U)) (p : PurviewState U) (c : ℝ) (hc : 0 < c)
    (hF_dist : ∀ M ∈ F, M ∈ distinctionMechs (sub.condSubstrate U u) (fun j ↦ s j.1))
    (hF_prop : ∀ M ∈ F, ∀ Zc zc Ze ze,
      IsCongruentMaxPair (sub.condSubstrate U u) (fun j ↦ s j.1) M Zc zc Ze ze →
        p ∈ distinctionSupport Zc zc Ze ze ∧
        c ≤ mechPhiD (sub.condSubstrate U u) M (fun i ↦ s i.1) /
          ((distinctionSupport Zc zc Ze ze).card : ℝ)) :
    ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ PhiMax sub U u s := by
  obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
  refine le_trans ?_ (structPhi_le_phiMax σ)
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun j ↦ s j.1
  let D := distinctionMechs subU sU; let F₂ := F.powerset.filter (fun d ↦ 2 ≤ d.card)
  have hF₂_sub : F₂ ⊆ D.powerset.filter Finset.Nonempty := fun d hd ↦ by
    simp only [F₂, mem_filter, mem_powerset] at hd ⊢
    exact ⟨fun M hMd ↦ hF_dist M (hd.1 hMd), card_pos.1 (by omega)⟩
  have hterm : ∀ d ∈ F₂, c ≤ relPhi σ d := fun d hd ↦ by
    simp only [F₂, mem_filter, mem_powerset] at hd
    have hM_prop : ∀ M ∈ d, p ∈ σ.support M ∧
        c ≤ mechPhiD subU M (fun i ↦ sU i.1) / ((σ.support M).card : ℝ) := fun M hMd ↦ by
      have hMd' := (mem_distinctionMechs_iff subU sU M).1 (hF_dist M (hd.1 hMd))
      rw [σ.support_of_isSubDistinctionMech hMd']
      exact hF_prop M (hd.1 hMd) _ _ _ _ (σ.congruent M hMd')
    have hov : (1 : ℝ) ≤ ((relOverlap σ d).card : ℝ) := by
      exact_mod_cast card_pos.2 ⟨p, (mem_relOverlap_iff σ hd.2 p).2 fun M hM ↦ (hM_prop M hM).1⟩
    rw [relPhi_def, dite_eq_left (card_pos.1 (by omega : 0 < d.card))]
    simpa only [one_mul] using mul_le_mul hov (le_inf' _ _ fun M hM ↦ (hM_prop M hM).2) hc.le
      (Nat.cast_nonneg _)
  have hsum_F₂ : ((2 ^ F.card - 1 - F.card : ℕ) : ℝ) * c ≤ ∑ d ∈ F₂, relPhi σ d := by
    rw [← card_powerset_filter_two_le F, ← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hterm
  have hsum_D : ∑ d ∈ F₂, relPhi σ d ≤ ∑ d ∈ D.powerset.filter Finset.Nonempty, relPhi σ d :=
    sum_le_sum_of_subset_of_nonneg hF₂_sub fun d _ _ ↦ relPhi_nonneg σ d
  rw [structPhi_def]; dsimp only
  linarith [sum_nonneg (s := D) (f := fun M ↦ mechPhiD subU M (fun i ↦ sU i.1))
    (fun _ _ ↦ mechPhiD_nonneg _ _ _)]

end CommonUnitBound

/-! ### 6. Distinction and Relation Witnesses -/

section Witnesses

private lemma restrictSub_const {S : Type*} {A B : Finset S} (h : A ⊆ B) (c : Bool) :
    restrictSub h (fun _ : B ↦ c) = fun _ : A ↦ c := rfl

private def singletonBipartition {U : Type*} [DecidableEq U] (a b : U) :
    MechBipartition ({a} : Finset U) ({b} : Finset U) :=
  { M₁ := {a}, M₂ := ∅, Z₁ := ∅, Z₂ := {b}, disjoint_M := disjoint_empty_right _,
    union_M := union_empty _, disjoint_Z := disjoint_empty_left _, union_Z := empty_union _,
    nonempty_left := Or.inl (singleton_nonempty a),
    nonempty_right := Or.inr (singleton_nonempty b) }

private lemma singleton_bipartition_cases {U : Type*} [DecidableEq U] {a b : U}
    (π : MechBipartition ({a} : Finset U) ({b} : Finset U)) :
    π = singletonBipartition a b ∨
    π = { M₁ := ∅, M₂ := {a}, Z₁ := {b}, Z₂ := ∅, disjoint_M := disjoint_empty_left _,
          union_M := empty_union _, disjoint_Z := disjoint_empty_right _, union_Z := union_empty _,
          nonempty_left := Or.inr (singleton_nonempty b),
          nonempty_right := Or.inl (singleton_nonempty a) } := by
  have heq : ∀ {x y : U} {S : Finset U}, y ∈ S → S ⊆ {x} → S = {x} := fun hy hs ↦
    eq_singleton_iff_unique_mem.2
      ⟨(mem_singleton.1 (hs hy)) ▸ hy, fun _ hz ↦ mem_singleton.1 (hs hz)⟩
  have hdisj : ∀ {x : U} {A B : Finset U}, Disjoint A B → A = {x} → B ⊆ {x} → B = ∅ :=
    fun hd hA hs ↦ eq_empty_of_forall_notMem fun z hz ↦ disjoint_left.1 hd
      (by rw [hA, mem_singleton]; exact mem_singleton.1 (hs hz)) hz
  by_cases ha : a ∈ π.M₁
  · left; have hM₁ := heq ha π.subset_M_left; have hM₂ := hdisj π.disjoint_M hM₁ π.subset_M_right
    obtain ⟨_, hz⟩ := π.nonempty_right.resolve_left (by simp [hM₂])
    have hZ₂ := heq hz π.subset_Z_right
    exact MechBipartition.ext hM₁ hM₂ (hdisj π.disjoint_Z.symm hZ₂ π.subset_Z_left) hZ₂
  · right; have hM₁ : π.M₁ = ∅ :=
      eq_empty_of_forall_notMem fun x hx ↦ ha (mem_singleton.1 (π.subset_M_left hx) ▸ hx)
    have hM₂ : π.M₂ = {a} := by have hu := π.union_M; rw [hM₁, empty_union] at hu; exact hu
    obtain ⟨_, hz⟩ := π.nonempty_left.resolve_left (by simp [hM₁])
    have hZ₁ := heq hz π.subset_Z_left
    exact MechBipartition.ext hM₁ hM₂ hZ₁ (hdisj π.disjoint_Z hZ₁ π.subset_Z_right)

private lemma singleton_purview_phi_one {S : Type*} [Fintype S] [DecidableEq S]
    (a b : S) (v : Bool) (rep : (({b} : Finset S) → Bool) → ℝ)
    (partRep : MechBipartition ({a} : Finset S) ({b} : Finset S) → (({b} : Finset S) → Bool) → ℝ)
    (hrep : ∀ w, rep w = if w ⟨b, mem_singleton_self b⟩ = v then 1 else 0)
    (hpart : ∀ π, partRep π = fun _ ↦ 1 / 2) :
    (have := Classical.dec (Nonempty (MechBipartition ({a} : Finset S) ({b} : Finset S)))
     if h : Nonempty (MechBipartition ({a} : Finset S) ({b} : Finset S)) then
       univ.inf' (univ_nonempty_iff.2 h) fun π ↦ intrinsicDiff rep (partRep π) else 0) = 1 ∧
    IsMaxPurviewState ({a} : Finset S) {b} (fun _ ↦ v) rep partRep 1 ∧
    (∀ z, IsMaxPurviewState ({a} : Finset S) {b} z rep partRep 1 →
      z ⟨b, mem_singleton_self b⟩ = v) := by
  let π₀ := singletonBipartition a b
  have hid : intrinsicDiff rep (fun _ : ({b} : Finset S) → Bool ↦ 1 / 2) = 1 := by
    simpa using intrinsicDiff_dirac_two_pow rep (fun _ : ({b} : Finset S) → Bool ↦ 1 / 2)
      (fun _ ↦ v) 1 (by simp [hrep]) (fun y hy ↦ by
        have hne : y ⟨b, mem_singleton_self b⟩ ≠ v := fun hb ↦ hy <| funext fun ⟨_, hx⟩ ↦ by
          rw [mem_singleton] at hx; subst hx; exact hb
        simp [hrep, hne]) (by norm_num)
  refine ⟨by rw [dite_eq_left ⟨π₀⟩]
             exact le_antisymm ((inf'_le _ (mem_univ π₀)).trans (by rw [hpart, hid]))
               (le_inf' _ _ fun π _ ↦ by rw [hpart, hid]),
    ⟨π₀, by rw [hpart, hid], by
      rw [hpart, hid, show rep (fun _ ↦ v) = 1 by simp [hrep], ite_eq_right one_ne_zero]; norm_num⟩,
    fun z ⟨π, hπ, hz⟩ ↦ by
      by_contra hne; rw [hπ, hrep, ite_eq_right hne, ite_eq_left rfl] at hz; norm_num at hz⟩

private lemma mechCauseRep_empty_eq_one {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (M : Finset S) (m : M → Bool)
    (hne : mechCauseRaw subS M m ∅ default ≠ 0) (xZ : (∅ : Finset S) → Bool) :
    mechCauseRep subS M m ∅ xZ = 1 := by
  have hx : xZ = default := funext fun i ↦ False.elim (notMem_empty i.1 i.2)
  have hu : (univ : Finset ((∅ : Finset S) → Bool)) = {default} := by
    ext w; exact ⟨fun _ ↦ mem_singleton.2 (funext fun i ↦ False.elim (notMem_empty i.1 i.2)),
      fun _ ↦ mem_univ w⟩
  subst hx; rw [mechCauseRep_def, hu, sum_singleton, div_self hne]

private lemma mechEffectRep_singleton_dirac {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (a b : S) (v : Bool)
    (ht : mechUnitEffectTpm subS {a} (fun _ ↦ true) b = if v then 1 else 0)
    (y : ({b} : Finset S) → Bool) :
    mechEffectRep subS {a} (fun _ ↦ true) {b} y =
      if y ⟨b, mem_singleton_self b⟩ = v then 1 else 0 := by
  have hdb : (default : ({b} : Finset S)).1 = b := mem_singleton.1 (default : ({b} : Finset S)).2
  simp only [mechEffectRep_def, Fintype.prod_unique, hdb, ht,
    show y default = y ⟨b, mem_singleton_self b⟩ from congr_arg y (Subsingleton.elim _ _)]
  cases v <;> cases y ⟨b, mem_singleton_self b⟩ <;> norm_num

private lemma mechPartEffectRep_singleton_half {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (a b : S) (h0 : mechUnitEffectTpm subS ∅ (fun _ ↦ true) b = 1 / 2)
    (π : MechBipartition ({a} : Finset S) ({b} : Finset S)) :
    mechPartEffectRep subS {a} (fun _ ↦ true) {b} π = fun _ ↦ 1 / 2 := funext fun y ↦ by
  have hdb : (default : ({b} : Finset S)).1 = b := mem_singleton.1 (default : ({b} : Finset S)).2
  rcases singleton_bipartition_cases π with rfl | rfl <;>
    · simp only [mechPartEffectRep_def, mechEffectRep_def, singletonBipartition, restrictSub_const,
        Fintype.prod_empty, Fintype.prod_unique, restrictSub_apply, one_mul, mul_one, hdb, h0]
      cases y default <;> norm_num

private lemma mechCauseRep_singleton_dirac {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (a b : S) (v : Bool)
    (hl : ∀ w : ({b} : Finset S) → Bool,
      mechUnitCauseLik subS a true {b} w = if w ⟨b, mem_singleton_self b⟩ = v then 1 else 0)
    (xZ : ({b} : Finset S) → Bool) :
    mechCauseRep subS {a} (fun _ ↦ true) {b} xZ =
      if xZ ⟨b, mem_singleton_self b⟩ = v then 1 else 0 := by
  let e : (({b} : Finset S) → Bool) ≃ Bool :=
    { toFun := fun w ↦ w ⟨b, mem_singleton_self b⟩, invFun := fun c _ ↦ c,
      left_inv := fun w ↦ funext fun ⟨_, hv⟩ ↦ by rw [mem_singleton] at hv; subst hv; rfl,
      right_inv := fun _ ↦ rfl }
  rw [mechCauseRep_def, ← Equiv.sum_comp e.symm (mechCauseRaw subS {a} (fun _ ↦ true) {b})]
  cases v <;> simp [mechCauseRaw_def, hl, e]

private lemma mechPartCauseRep_singleton_half {S : Type*} [Fintype S] [DecidableEq S]
    (subS : BinarySubstrate S) (a b : S)
    (hnull : ∀ xZ : (∅ : Finset S) → Bool, mechCauseRep subS {a} (fun _ ↦ true) ∅ xZ = 1)
    (π : MechBipartition ({a} : Finset S) ({b} : Finset S)) :
    mechPartCauseRep subS {a} (fun _ ↦ true) {b} π = fun _ ↦ 1 / 2 := funext fun _ ↦ by
  have hemp : ∀ xZ : ({b} : Finset S) → Bool, mechCauseRep subS ∅ (fun _ ↦ true) {b} xZ = 1 / 2 :=
    fun _ ↦ by rw [mechCauseRep_def]; simp [mechCauseRaw_def, card_univ]
  rcases singleton_bipartition_cases π with rfl | rfl <;>
    simp [mechPartCauseRep_def, singletonBipartition, restrictSub_const, hnull, hemp]

private lemma twoUnit_single_mech_distinction
    {U : Finset (Fin 2)} (subU : BinarySubstrate U) (a b : U) (hab : a ≠ b)
    (huniv_U : (univ : Finset U) = {a, b}) (hcard_U : Fintype.card U = 2) (bEff : Bool)
    (htpm_a : ∀ x : U → Bool, subU.tpm a x = if x b then 1 else 0)
    (htpm_b : ∀ x : U → Bool, subU.tpm b x = if x a = bEff then 1 else 0) :
    mechPhiD subU {a} (fun _ ↦ true) = 1 ∧
    IsCongruentMaxPair subU (fun _ ↦ true) {a} {b} (fun _ ↦ true) {b} (fun _ ↦ bEff) ∧
    (∀ Zc zc Ze ze, IsCongruentMaxPair subU (fun _ ↦ true) {a} Zc zc Ze ze →
      statedUnits Zc zc = {(b, true)} ∧ statedUnits Ze ze = {(b, bEff)}) := by
  have hmem : ∀ x : U, x = a ∨ x = b := fun x ↦ by
    simpa using (huniv_U ▸ mem_univ x : x ∈ ({a, b} : Finset U))
  let eU : (U → Bool) ≃ Bool × Bool :=
    { toFun := fun x ↦ (x a, x b), invFun := fun p j ↦ if j = a then p.1 else p.2,
      left_inv := fun x ↦ funext fun j ↦ by rcases hmem j with rfl | rfl <;> simp [hab.symm],
      right_inv := fun p ↦ by ext <;> simp [hab.symm] }
  let ePair : (({a, b} : Finset U) → Bool) ≃ Bool × Bool :=
    { toFun := fun w ↦ (w ⟨a, mem_insert_self a {b}⟩,
        w ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩),
      invFun := fun p j ↦ if j.1 = a then p.1 else p.2,
      left_inv := fun w ↦ funext fun ⟨_, hv⟩ ↦ by
        rcases mem_insert.1 hv with rfl | hb
        · simp
        · simp [mem_singleton.1 hb, hab.symm],
      right_inv := fun p ↦ by ext <;> simp [hab.symm] }
  have hsum_sing : ∀ (u : U) (c : Bool) (g : (U → Bool) → ℝ),
      ((1 / 2 : ℝ) ^ (Fintype.card U - ({u} : Finset U).card)) *
        ∑ x ∈ agreeSet ({u} : Finset U) (fun _ ↦ c), g x =
      (1 / 2 : ℝ) * ∑ p₁ : Bool, ∑ p₂ : Bool,
        if (if u = a then p₁ else p₂) = c then g (eU.symm (p₁, p₂)) else 0 := fun u c g ↦ by
    rw [agreeSet_def, sum_filter]; simp only [card_singleton, hcard_U]
    rw [← eU.symm.sum_comp fun x ↦ if ∀ i : ({u} : Finset U), x i.1 = c then g x else 0]
    have hall : ∀ p : U → Bool, (∀ i : ({u} : Finset U), p i.1 = c) ↔ p u = c := fun p ↦
      ⟨fun h ↦ h ⟨u, mem_singleton_self u⟩,
       fun h ⟨_, hv⟩ ↦ by rw [mem_singleton] at hv; subst hv; exact h⟩
    simp_rw [hall]; simp only [Fintype.sum_prod_type, Fintype.sum_bool, eU, Equiv.coe_fn_symm_mk]
    norm_num
  have heff_empty : ∀ u : U, mechUnitEffectTpm subU ∅ (fun _ ↦ true) u = 1 / 2 := fun u ↦ by
    rw [mechUnitEffectTpm_def, show agreeSet (∅ : Finset U) (fun _ ↦ true) = univ by ext x; simp,
      card_empty, tsub_zero, hcard_U, ← eU.symm.sum_comp (subU.tpm u)]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, eU, Equiv.coe_fn_symm_mk]
    rcases hmem u with rfl | rfl
    · simp only [htpm_a, hab.symm, ↓reduceIte]; norm_num
    · cases bEff <;> simp only [htpm_b, ↓reduceIte] <;> norm_num
  have heff_a_a : mechUnitEffectTpm subU {a} (fun _ ↦ true) a = 1 / 2 := by
    rw [mechUnitEffectTpm_def, hsum_sing]; simp [htpm_a, eU, hab.symm]
  have heff_a_b : mechUnitEffectTpm subU {a} (fun _ ↦ true) b = if bEff then 1 else 0 := by
    rw [mechUnitEffectTpm_def, hsum_sing]; cases bEff <;> simp [htpm_b, eU]
  let πaa := singletonBipartition a a
  let πab2 : MechBipartition ({a} : Finset U) ({a, b} : Finset U) :=
    { M₁ := {a}, M₂ := ∅, Z₁ := {b}, Z₂ := {a}, disjoint_M := disjoint_empty_right _,
      union_M := union_empty _, disjoint_Z := disjoint_singleton.2 hab.symm,
      union_Z := union_comm _ _, nonempty_left := Or.inl (singleton_nonempty a),
      nonempty_right := Or.inr (singleton_nonempty a) }
  have hda : (default : ({a} : Finset U)).1 = a := mem_singleton.1 (default : ({a} : Finset U)).2
  have hdb : (default : ({b} : Finset U)).1 = b := mem_singleton.1 (default : ({b} : Finset U)).2
  have hZ_cases : ∀ Z : Finset U, Z = ∅ ∨ Z = {a} ∨ Z = {b} ∨ Z = {a, b} := fun Z ↦ by
    by_cases haZ : a ∈ Z <;> by_cases hbZ : b ∈ Z
    · exact Or.inr (Or.inr (Or.inr (by ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ])))
    · exact Or.inr (Or.inl (by ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ, hab.symm]))
    · exact Or.inr (Or.inr (Or.inl (by
        ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ, hab])))
    · exact Or.inl (by ext x; rcases hmem x with rfl | rfl <;> simp [haZ, hbZ])
  obtain ⟨hphiE_ab, hmaxE, huniqE⟩ := singleton_purview_phi_one a b bEff _ _
    (mechEffectRep_singleton_dirac subU a b bEff heff_a_b)
    (mechPartEffectRep_singleton_half subU a b (heff_empty b))
  change mechPhiEffectPurview subU {a} (fun _ ↦ true) {b} = 1 at hphiE_ab
  have hphiE_aa : mechPhiEffectPurview subU {a} (fun _ ↦ true) {a} ≤ 0 :=
    (mechPhiEffectPurview_le subU {a} _ {a} πaa).trans <| by
      rw [show mechEffectRep subU {a} (fun _ ↦ true) {a} =
          mechPartEffectRep subU {a} (fun _ ↦ true) {a} πaa from funext fun _ ↦ by
        simp [mechEffectRep_def, mechPartEffectRep_def, πaa, singletonBipartition,
          restrictSub_const, heff_a_a, heff_empty], intrinsicDiff_self]
  have hphiE_both : mechPhiEffectPurview subU {a} (fun _ ↦ true) {a, b} ≤ 0 :=
    (mechPhiEffectPurview_le subU {a} _ {a, b} πab2).trans <| by
      rw [show mechEffectRep subU {a} (fun _ ↦ true) {a, b} =
          mechPartEffectRep subU {a} (fun _ ↦ true) {a, b} πab2 from funext fun y ↦ by
        simp only [mechEffectRep_def, mechPartEffectRep_def, πab2, restrictSub_const,
          Fintype.prod_unique, restrictSub_apply, hda, hdb, heff_empty, heff_a_b]
        rw [univ_eq_attach, attach_insert, prod_insert (by simp [hab.symm]),
          prod_image (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h)), ← univ_eq_attach,
          Fintype.prod_unique]
        simp only [hdb, heff_a_a, heff_a_b]
        cases bEff <;> cases y ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ <;> norm_num,
        intrinsicDiff_self]
  have hphiE_eq : mechPhiE subU {a} (fun _ ↦ true) = 1 :=
    le_antisymm (sup'_le _ _ fun Z _ ↦ by
      obtain rfl | rfl | rfl | rfl := hZ_cases Z
      all_goals first | simp | exact hphiE_ab.le | linarith)
      (hphiE_ab ▸ mechPhiEffectPurview_le_mechPhiE subU {a} _ {b})
  have hlik_a_b : ∀ xZ : ({b} : Finset U) → Bool,
      mechUnitCauseLik subU a true {b} xZ = if xZ ⟨b, mem_singleton_self b⟩ = true then 1 else 0 :=
    fun xZ ↦ by
      rw [mechUnitCauseLik_def, show xZ = fun _ ↦ xZ ⟨b, mem_singleton_self b⟩ from
        funext fun _ ↦ congr_arg xZ (Subsingleton.elim _ _), hsum_sing]
      simp [BinarySubstrate.unitProb_true, htpm_a, eU, hab.symm]
  have hlik_a_a : ∀ xZ : ({a} : Finset U) → Bool, mechUnitCauseLik subU a true {a} xZ = 1 / 2 :=
    fun xZ ↦ by
      rw [mechUnitCauseLik_def, show xZ = fun _ ↦ xZ ⟨a, mem_singleton_self a⟩ from
        funext fun _ ↦ congr_arg xZ (Subsingleton.elim _ _), hsum_sing]
      simp [BinarySubstrate.unitProb_true, htpm_a, eU, hab.symm]
  have hcause_ab := mechCauseRep_singleton_dirac subU a b true hlik_a_b
  have hcause_empty_a : ∀ xZ : ({a} : Finset U) → Bool,
      mechCauseRep subU ∅ (fun _ ↦ true) {a} xZ = 1 / 2 := fun _ ↦ by
    rw [mechCauseRep_def]; simp [mechCauseRaw_def, card_univ]
  have hcause_aa : ∀ xZ : ({a} : Finset U) → Bool,
      mechCauseRep subU {a} (fun _ ↦ true) {a} xZ = 1 / 2 := fun _ ↦ by
    rw [mechCauseRep_def]; simp [mechCauseRaw_def, hlik_a_a, card_univ]
  have hcause_both : ∀ xZ : ({a, b} : Finset U) → Bool,
      mechCauseRep subU {a} (fun _ ↦ true) {a, b} xZ =
        if xZ ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ then 1 / 2 else 0 := fun xZ ↦ by
    have hlik : ∀ w : ({a, b} : Finset U) → Bool, mechUnitCauseLik subU a true {a, b} w =
        if w ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ then 1 else 0 := fun w ↦ by
      have hagg : agreeSet ({a, b} : Finset U) w =
          {fun j ↦ if hj : j ∈ ({a, b} : Finset U) then w ⟨j, hj⟩ else false} := by
        ext x; simp only [mem_agreeSet_iff, mem_singleton]
        exact ⟨fun hx ↦ funext fun j ↦ by
            have hj : j ∈ ({a, b} : Finset U) := huniv_U ▸ mem_univ j; simp [hj, hx ⟨j, hj⟩],
          fun h i ↦ by rw [h]; simp [i.2]⟩
      rw [mechUnitCauseLik_def, card_pair hab, hcard_U, tsub_self, pow_zero, one_mul, hagg,
        sum_singleton]; simp [BinarySubstrate.unitProb_def, htpm_a]
    rw [mechCauseRep_def, ← Equiv.sum_comp ePair.symm (mechCauseRaw subU {a} (fun _ ↦ true) {a, b})]
    simp_rw [mechCauseRaw_def, Fintype.prod_unique, hda, hlik]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, ePair, Equiv.coe_fn_symm_mk,
      hab.symm, ↓reduceIte]
    cases xZ ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ <;> norm_num
  have hcause_null : ∀ xZ : (∅ : Finset U) → Bool, mechCauseRep subU {a} (fun _ ↦ true) ∅ xZ = 1 :=
    mechCauseRep_empty_eq_one subU {a} (fun _ ↦ true) <| by
      rw [mechCauseRaw_def, Fintype.prod_unique, hda, mechUnitCauseLik_def,
        show agreeSet (∅ : Finset U) default = univ by ext x; simp, card_empty, tsub_zero, hcard_U,
        ← eU.symm.sum_comp fun x ↦ subU.unitProb a x true]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, BinarySubstrate.unitProb_true, eU,
        Equiv.coe_fn_symm_mk, htpm_a, hab.symm, ↓reduceIte]; norm_num
  obtain ⟨hphiC_ab, hmaxC, huniqC⟩ := singleton_purview_phi_one a b true _ _ hcause_ab
    (mechPartCauseRep_singleton_half subU a b hcause_null)
  change mechPhiCausePurview subU {a} (fun _ ↦ true) {b} = 1 at hphiC_ab
  have hphiC_aa : mechPhiCausePurview subU {a} (fun _ ↦ true) {a} ≤ 0 :=
    (mechPhiCausePurview_le subU {a} _ {a} πaa).trans <| by
      rw [show mechCauseRep subU {a} (fun _ ↦ true) {a} =
          mechPartCauseRep subU {a} (fun _ ↦ true) {a} πaa from funext fun xZ ↦ by
        simp only [mechPartCauseRep_def, πaa, singletonBipartition, restrictSub_const]
        rw [hcause_aa xZ, hcause_null, hcause_empty_a, one_mul], intrinsicDiff_self]
  have hphiC_both : mechPhiCausePurview subU {a} (fun _ ↦ true) {a, b} ≤ 0 :=
    (mechPhiCausePurview_le subU {a} _ {a, b} πab2).trans <| by
      rw [show mechCauseRep subU {a} (fun _ ↦ true) {a, b} =
          mechPartCauseRep subU {a} (fun _ ↦ true) {a, b} πab2 from funext fun xZ ↦ by
        rw [mechPartCauseRep_def, restrictSub_const, restrictSub_const, hcause_both xZ,
          hcause_ab _, hcause_empty_a _]
        by_cases hb : xZ ⟨b, mem_insert_of_mem (mem_singleton_self b)⟩ = true <;>
          simp [restrictSub_apply, hb], intrinsicDiff_self]
  have hphiC_eq : mechPhiC subU {a} (fun _ ↦ true) = 1 :=
    le_antisymm (sup'_le _ _ fun Z _ ↦ by
      obtain rfl | rfl | rfl | rfl := hZ_cases Z
      all_goals first | simp | exact hphiC_ab.le | linarith)
      (hphiC_ab ▸ mechPhiCausePurview_le_mechPhiC subU {a} _ {b})
  refine ⟨by rw [mechPhiD_def, hphiE_eq, hphiC_eq, min_self],
    ⟨hphiC_ab.trans hphiC_eq.symm, hphiE_ab.trans hphiE_eq.symm,
      hphiC_ab.symm ▸ hmaxC, hphiE_ab.symm ▸ hmaxE⟩, ?_⟩
  rintro Zc zc Ze ze ⟨hZc, hZe, hzc, hze⟩
  have hZc_eq : Zc = {b} := by
    rw [hphiC_eq] at hZc; dsimp only at hZc; obtain rfl | rfl | rfl | rfl := hZ_cases Zc
    all_goals first | rfl | linarith | simp at hZc
  have hZe_eq : Ze = {b} := by
    rw [hphiE_eq] at hZe; dsimp only at hZe; obtain rfl | rfl | rfl | rfl := hZ_cases Ze
    all_goals first | rfl | linarith | simp at hZe
  subst hZc_eq; subst hZe_eq
  have hsu : ∀ (z : ({b} : Finset U) → Bool) (v : Bool),
      z ⟨b, mem_singleton_self b⟩ = v → statedUnits {b} z = {(b, v)} := fun z v hv ↦ by
    ext ⟨i, w⟩; simp only [mem_statedUnits_iff, mem_singleton, Prod.mk.injEq]
    exact ⟨fun ⟨hi, hw⟩ ↦ ⟨hi, by subst hi; exact hw.symm.trans hv⟩,
      fun ⟨hi, hw⟩ ↦ ⟨hi, by subst hi; exact hv.trans hw.symm⟩⟩
  exact ⟨hsu zc true (huniqC zc (hphiC_ab ▸ hzc)), hsu ze bEff (huniqE ze (hphiE_ab ▸ hze))⟩

/-- Non-vacuous two-unit copy-gate witness: in a symmetric deterministic copy loop
`F s i = s (i + 1)` on `Fin 2` in the all-`true` state, both singleton mechanisms `{0}` and
`{1}` are distinction mechanisms with `φ_d = 1` and maximizing purview `{1}` (resp. `{0}`), and
`2 ≤ PhiMax`. -/
theorem twoUnit_copy_distinction_witness :
    let F : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i ↦ s (i + 1)
    let sub := BinarySubstrate.ofDeterministic F
    let U : Finset (Fin 2) := Finset.univ
    let u : Fin 2 → Bool := fun _ ↦ true; let s : Fin 2 → Bool := fun _ ↦ true
    let u₀ : U := ⟨0, Finset.mem_univ 0⟩; let u₁ : U := ⟨1, Finset.mem_univ 1⟩
    IsDistinctionMech sub U u s {0} ∧ IsDistinctionMech sub U u s {1} ∧
      mechPhiD (sub.condSubstrate U u) {u₀} (fun _ ↦ true) = 1 ∧
      mechPhiD (sub.condSubstrate U u) {u₁} (fun _ ↦ true) = 1 ∧
      IsCongruentMaxPair (sub.condSubstrate U u) (fun _ ↦ true) {u₀}
        {u₁} (fun _ ↦ true) {u₁} (fun _ ↦ true) ∧
      2 ≤ PhiMax sub U u s := by
  intro F sub U u s u₀ u₁
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun _ ↦ true
  have hne : u₀ ≠ u₁ := by decide
  have huniv : (univ : Finset U) = {u₀, u₁} := by ext ⟨v, _⟩; fin_cases v <;> simp [u₀, u₁]
  obtain ⟨h0, hc0, _⟩ := twoUnit_single_mech_distinction subU u₀ u₁ hne huniv (by simp [U]) true
    (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U]) (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U])
  obtain ⟨h1, hc1, _⟩ := twoUnit_single_mech_distinction subU u₁ u₀ hne.symm
    (huniv.trans (pair_comm _ _)) (by simp [U]) true
    (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U]) (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U])
  have hu₀ : IsSubDistinctionMech subU sU {u₀} :=
    ⟨singleton_nonempty u₀, by linarith, ⟨{u₁}, fun _ ↦ true, {u₁}, fun _ ↦ true, hc0⟩⟩
  have hu₁ : IsSubDistinctionMech subU sU {u₁} :=
    ⟨singleton_nonempty u₁, by linarith, ⟨{u₀}, fun _ ↦ true, {u₀}, fun _ ↦ true, hc1⟩⟩
  refine ⟨by rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (subset_univ _),
      show U.attach.filter (fun i ↦ i.1 ∈ ({0} : Finset (Fin 2))) = {u₀} by
        ext ⟨v, _⟩; fin_cases v <;> simp [u₀], mem_distinctionMechs_iff]; exact hu₀,
    by rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (subset_univ _),
      show U.attach.filter (fun i ↦ i.1 ∈ ({1} : Finset (Fin 2))) = {u₁} by
        ext ⟨v, _⟩; fin_cases v <;> simp [u₁], mem_distinctionMechs_iff]; exact hu₁,
    h0, h1, hc0, ?_⟩
  obtain ⟨σ⟩ := (inferInstance : Nonempty (CongruentSelector sub U u s))
  refine le_trans ?_ (structPhi_le_phiMax σ); rw [structPhi_def]; dsimp only
  let D := distinctionMechs subU sU
  have hsub : ({({u₀} : Finset U), {u₁}} : Finset (Finset U)) ⊆ D := fun M hM ↦ by
    rcases mem_insert.1 hM with rfl | hM'
    · exact (mem_distinctionMechs_iff _ _ _).2 hu₀
    · rw [mem_singleton.1 hM']; exact (mem_distinctionMechs_iff _ _ _).2 hu₁
  have hsum1 : (2 : ℝ) ≤ ∑ M ∈ D, mechPhiD subU M (fun i ↦ sU i.1) :=
    (show (2 : ℝ) = ∑ M ∈ ({({u₀} : Finset U), {u₁}} : Finset (Finset U)),
        mechPhiD subU M (fun i ↦ sU i.1) by
      rw [sum_insert (by simp [hne]), sum_singleton, h0, h1]; norm_num) ▸
    sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mechPhiD_nonneg _ _ _
  linarith [sum_nonneg (s := D.powerset.filter Finset.Nonempty) (f := relPhi σ)
    (fun d _ ↦ relPhi_nonneg σ d)]

/-- Non-vacuous single-unit inverter witness: in the 1-unit NOT gate `F s _ = !s 0` in state
`true`, `{0}` is a valid distinction with `φ_d = 1` and cause/effect state `false` (opposite to
`m = true`), showing inverters are not barred by `IsCongruentMaxPair`. -/
theorem oneUnit_inverter_distinction_witness :
    let F : (Fin 1 → Bool) → (Fin 1 → Bool) := fun s _ ↦ !s 0
    let sub := BinarySubstrate.ofDeterministic F
    let U : Finset (Fin 1) := Finset.univ
    let u : Fin 1 → Bool := fun _ ↦ true; let s : Fin 1 → Bool := fun _ ↦ true
    let u₀ : U := ⟨0, Finset.mem_univ 0⟩
    IsDistinctionMech sub U u s {0} ∧
      mechPhiD (sub.condSubstrate U u) {u₀} (fun _ ↦ true) = 1 ∧
      IsCongruentMaxPair (sub.condSubstrate U u) (fun _ ↦ true) {u₀}
        {u₀} (fun _ ↦ false) {u₀} (fun _ ↦ false) := by
  intro F sub U u s u₀
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun _ ↦ true
  have hu : ∀ x : U, x = u₀ := fun ⟨v, _⟩ ↦ by fin_cases v; rfl
  have hcard : Fintype.card U = 1 := by simp [U]
  have hZ : ∀ Z : Finset U, Z = ∅ ∨ Z = {u₀} := fun Z ↦ by
    by_cases h : u₀ ∈ Z <;> [right; left] <;> (ext x; rw [hu x]; simp [h])
  let eU : (U → Bool) ≃ Bool :=
    { toFun := fun x ↦ x u₀, invFun := fun b _ ↦ b,
      left_inv := fun x ↦ funext fun j ↦ by rw [hu j], right_inv := fun _ ↦ rfl }
  have htpm : ∀ x : U → Bool, subU.tpm u₀ x = if !x u₀ then 1 else 0 := fun _ ↦ by
    simp [subU, sub, F, u₀, U]
  have hagg : ∀ w : ({u₀} : Finset U) → Bool,
      agreeSet ({u₀} : Finset U) w = {fun _ ↦ w ⟨u₀, mem_singleton_self u₀⟩} := fun w ↦ by
    ext x; simp only [mem_agreeSet_iff, mem_singleton]
    exact ⟨fun hx ↦ funext fun j ↦ hu j ▸ hx ⟨u₀, mem_singleton_self u₀⟩,
      fun h ⟨_, hi⟩ ↦ by rw [mem_singleton] at hi; subst hi; rw [h]⟩
  obtain ⟨hphiE_s, hmaxE, _⟩ := singleton_purview_phi_one u₀ u₀ false _ _
    (mechEffectRep_singleton_dirac subU u₀ u₀ false <| by
      rw [mechUnitEffectTpm_def, card_singleton, hcard, tsub_self, pow_zero, one_mul,
        hagg, sum_singleton, htpm]; simp)
    (mechPartEffectRep_singleton_half subU u₀ u₀ <| by
      rw [mechUnitEffectTpm_def, show agreeSet (∅ : Finset U) (fun _ ↦ true) = univ by ext x; simp,
        card_empty, tsub_zero, hcard, ← eU.symm.sum_comp (subU.tpm u₀)]; simp [htpm, eU])
  change mechPhiEffectPurview subU {u₀} (fun _ ↦ true) {u₀} = 1 at hphiE_s
  have hphiE_eq : mechPhiE subU {u₀} (fun _ ↦ true) = 1 :=
    le_antisymm (sup'_le _ _ fun Z _ ↦ by rcases hZ Z with rfl | rfl <;> simp [hphiE_s])
      (hphiE_s ▸ mechPhiEffectPurview_le_mechPhiE subU {u₀} _ {u₀})
  obtain ⟨hphiC_s, hmaxC, _⟩ := singleton_purview_phi_one u₀ u₀ false _ _
    (mechCauseRep_singleton_dirac subU u₀ u₀ false fun xZ ↦ by
      rw [mechUnitCauseLik_def, card_singleton, hcard, tsub_self, pow_zero, one_mul,
        hagg, sum_singleton, BinarySubstrate.unitProb_true, htpm]
      cases xZ ⟨u₀, mem_singleton_self u₀⟩ <;> simp)
    (mechPartCauseRep_singleton_half subU u₀ u₀ <|
      mechCauseRep_empty_eq_one subU {u₀} (fun _ ↦ true) <| by
        have hdu : (default : ({u₀} : Finset U)).1 = u₀ :=
          mem_singleton.1 (default : ({u₀} : Finset U)).2
        rw [mechCauseRaw_def, Fintype.prod_unique, hdu, mechUnitCauseLik_def,
          show agreeSet (∅ : Finset U) default = univ by ext x; simp, card_empty, tsub_zero,
          hcard, ← eU.symm.sum_comp fun x ↦ subU.unitProb u₀ x true]
        simp [BinarySubstrate.unitProb_true, htpm, eU])
  change mechPhiCausePurview subU {u₀} (fun _ ↦ true) {u₀} = 1 at hphiC_s
  have hphiC_eq : mechPhiC subU {u₀} (fun _ ↦ true) = 1 :=
    le_antisymm (sup'_le _ _ fun Z _ ↦ by rcases hZ Z with rfl | rfl <;> simp [hphiC_s])
      (hphiC_s ▸ mechPhiCausePurview_le_mechPhiC subU {u₀} _ {u₀})
  have hphiD : mechPhiD subU {u₀} (fun _ ↦ true) = 1 := by
    rw [mechPhiD_def, hphiE_eq, hphiC_eq, min_self]
  have hcong : IsCongruentMaxPair subU sU {u₀} {u₀} (fun _ ↦ false) {u₀} (fun _ ↦ false) :=
    ⟨hphiC_s.trans hphiC_eq.symm, hphiE_s.trans hphiE_eq.symm,
      hphiC_s.symm ▸ hmaxC, hphiE_s.symm ▸ hmaxE⟩
  refine ⟨?_, hphiD, hcong⟩
  rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (subset_univ _),
    show U.attach.filter (fun i ↦ i.1 ∈ ({0} : Finset (Fin 1))) = {u₀} by
      ext ⟨v, _⟩; fin_cases v; simp [u₀], mem_distinctionMechs_iff]
  exact ⟨singleton_nonempty u₀, by linarith, ⟨{u₀}, fun _ ↦ false, {u₀}, fun _ ↦ false, hcong⟩⟩

/-- Non-vacuous 4-cycle witness: in `F s i = if i = 0 then s 1 else !s 0` at `s = (true, true)`,
`{0}` is a distinction with `φ_d = 1` whose unique maximizing cause/effect purviews are
`{(1, true)}` and `{(1, false)}` (disjoint stated units), so `relOverlap σ {{0}} = ∅` and
`relPhi σ {{0}} = 0` for every selector `σ` (no spurious self-relation double-counting). -/
theorem twoUnit_fourCycle_no_selfRelation_witness :
    let F : (Fin 2 → Bool) → (Fin 2 → Bool) := fun s i ↦ if i = 0 then s 1 else !s 0
    let sub := BinarySubstrate.ofDeterministic F
    let U : Finset (Fin 2) := Finset.univ
    let u : Fin 2 → Bool := fun _ ↦ true; let s : Fin 2 → Bool := fun _ ↦ true
    let u₀ : U := ⟨0, Finset.mem_univ 0⟩; let u₁ : U := ⟨1, Finset.mem_univ 1⟩
    IsDistinctionMech sub U u s {0} ∧
      mechPhiD (sub.condSubstrate U u) {u₀} (fun _ ↦ true) = 1 ∧
      IsCongruentMaxPair (sub.condSubstrate U u) (fun _ ↦ true) {u₀}
        {u₁} (fun _ ↦ true) {u₁} (fun _ ↦ false) ∧
      ∀ σ : CongruentSelector sub U u s, relOverlap σ {{u₀}} = ∅ ∧ relPhi σ {{u₀}} = 0 := by
  intro F sub U u s u₀ u₁
  let subU := sub.condSubstrate U u; let sU : U → Bool := fun _ ↦ true
  obtain ⟨hphiD, hcong, huniq⟩ := twoUnit_single_mech_distinction subU u₀ u₁ (by decide)
    (by ext ⟨v, _⟩; fin_cases v <;> simp [u₀, u₁]) (by simp [U]) false
    (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U]) (fun _ ↦ by simp [subU, sub, F, u₀, u₁, U])
  have hu₀ : IsSubDistinctionMech subU sU {u₀} :=
    ⟨singleton_nonempty u₀, by linarith, ⟨{u₁}, fun _ ↦ true, {u₁}, fun _ ↦ false, hcong⟩⟩
  refine ⟨by rw [isDistinctionMech_iff_mem_distinctionMechs sub U u s (subset_univ _),
      show U.attach.filter (fun i ↦ i.1 ∈ ({0} : Finset (Fin 2))) = {u₀} by
        ext ⟨v, _⟩; fin_cases v <;> simp [u₀], mem_distinctionMechs_iff]; exact hu₀,
    hphiD, hcong, fun σ ↦ ?_⟩
  obtain ⟨hc, he⟩ := huniq _ _ _ _ (σ.congruent {u₀} hu₀)
  have hdisj : Disjoint (σ.causeSupport {u₀}) (σ.effectSupport {u₀}) := by
    rw [σ.causeSupport_of_isSubDistinctionMech hu₀,
      σ.effectSupport_of_isSubDistinctionMech hu₀, hc, he]; simp
  exact ⟨by rw [relOverlap_singleton, disjoint_iff_inter_eq_empty.1 hdisj],
    relPhi_singleton_eq_zero_of_disjoint σ {u₀} hdisj⟩

end Witnesses

end InformationTheory
