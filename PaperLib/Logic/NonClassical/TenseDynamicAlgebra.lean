/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Logic.Modal.Correspondence
public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Order.Ortholattice.ReducedProduct

/-!
# Complete Orthomodular Lattices, Tense Operators, and Dynamic Algebras

This module develops complete ortholattices (`QuantumLogic.CompleteOrtholattice`) and complete
orthomodular lattices (`QuantumLogic.CompleteOrthomodularLattice`), pointwise orthomodular and
complete orthomodular structures on function spaces `T → L`, Sasaki conjunction and implication
identities, relational bidirectionally serial time frames (`SetRel.IsBidirectionalSerial`), tense
operators $P, F, H, G$ induced by a binary time-preference relation (`SetRel.tenseP`,
`SetRel.tenseF`, `SetRel.tenseH`, `SetRel.tenseG`), dynamic pairs and dynamic algebras
(`TenseAlgebra.IsDynamicPair`, `TenseAlgebra.IsDynamicAlgebra`), and relations induced by abstract
tense operators (`TenseAlgebra.inducedRelPF`, `TenseAlgebra.inducedRelHG`,
`TenseAlgebra.inducedRel`). All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `QuantumLogic.CompleteOrtholattice`, `QuantumLogic.CompleteOrthomodularLattice`,
  `QuantumLogic.CompleteOrtholattice.ofCompleteLattice`,
  `QuantumLogic.CompleteOrthomodularLattice.ofCompleteLattice`: diamond-free complete ortholattice
  and complete orthomodular lattice hierarchy, with canonical instances for complete Boolean
  algebras (`CompleteBooleanAlgebra.toCompleteOrtholattice`,
  `CompleteBooleanAlgebra.toCompleteOrthomodularLattice`), closed subspaces of a Hilbert space
  (`ClosedSubmodule.instCompleteOrthomodularLattice`), and pointwise function spaces
  (`Pi.instCompleteOrtholattice`, `Pi.instCompleteOrthomodularLattice`).
* `SetRel.IsBidirectionalSerial`, `SetRel.tenseP`, `SetRel.tenseF`, `SetRel.tenseH`,
  `SetRel.tenseG`: bidirectionally serial time frames and induced past/future possibility and
  necessity tense operators on `T → L`.
* `TenseAlgebra.IsDynamicPair`, `TenseAlgebra.IsDynamicAlgebra`, `TenseAlgebra.inducedRelPF`,
  `TenseAlgebra.inducedRelHG`, `TenseAlgebra.inducedRel`: dynamic pairs, dynamic algebras, and
  accessibility relations induced by abstract tense operators.

## Main results

* `QuantumLogic.CompleteOrtholattice.compl_sSup`, `QuantumLogic.CompleteOrtholattice.compl_sInf`,
  `QuantumLogic.CompleteOrtholattice.compl_iSup`, `QuantumLogic.CompleteOrtholattice.compl_iInf`:
  complete De Morgan laws for arbitrary suprema and infima in a complete ortholattice.
* `ComplOrthomodularLattice.sasakiProj_sasakiHook_eq_inf`,
  `ComplOrthomodularLattice.le_sasakiHook_sasakiProj`: Sasaki projection/hook cancellation and
  residuation unit identities in an orthomodular lattice.
* `SetRel.tenseH_eq_compl_tenseP_compl`, `SetRel.tenseG_eq_compl_tenseF_compl`,
  `SetRel.tenseP_eq_compl_tenseH_compl`, `SetRel.tenseF_eq_compl_tenseG_compl`: complete De Morgan
  duality between induced tense operators on a complete ortholattice.
* `SetRel.gc_tenseP_tenseG`, `SetRel.gc_tenseF_tenseH`,
  `TenseAlgebra.isDynamicPair_iff_galoisConnection`, `SetRel.tense_isDynamicAlgebra`: Galois
  connections for `(P, G)` and `(F, H)` and realization of bidirectionally serial time frames as
  dynamic algebras.
* `TenseAlgebra.exists_nontrivial_dynamicAlgebra`,
  `TenseAlgebra.exists_not_isDynamicAlgebra_of_not_bidirectionalSerial`: non-triviality over the
  non-distributive Hilbert closed-subspace lattice `ClosedSubmodule ℝ (Fin 2 →₂ ℝ)` and sharpness
  of bidirectional seriality.

## References

* G. Kalmbach, *Orthomodular Lattices*, London Mathematical Society Monographs, Academic Press,
  London, 1983, ISBN 0-12-394580-1, MR0716496, Zbl 0528.06012.
* I. Chajda and M. Kolařík, *Dynamic effect algebras*, Mathematica Slovaca 62 (2012), 379–388,
  `doi:10.2478/s12175-012-0015-z`.
* I. Chajda and H. Länger, *Tense Logic Based on Finite Orthomodular Posets*, International
  Journal of Theoretical Physics 62 (2023), `doi:10.1007/s10773-023-05327-7`.
* I. Chajda and H. Länger, *Algebraic Structures Formalizing the Logic of Quantum Mechanics
  Incorporating Time Dimension*, Studia Logica (2024), `doi:10.1007/s11225-024-10103-7`.

## Tags

orthomodular lattice, complete ortholattice, tense operator, dynamic algebra, Sasaki projection,
Galois connection
-/

public section

/-! ### Complete Ortholattices, Complete Orthomodular Lattices, and Sasaki Identities -/

section CompleteOrthomodularHierarchy

namespace QuantumLogic

/-- A **complete ortholattice** is a complete lattice equipped with an orthocomplementation
structure, merging `CompleteLattice` and `Ortholattice` without lattice or bound diamonds. -/
class CompleteOrtholattice (L : Type*) extends CompleteLattice L, Ortholattice L

/-- A **complete orthomodular lattice** is a complete lattice equipped with an orthomodular
lattice structure, merging `CompleteOrtholattice` and `ComplOrthomodularLattice` without lattice
or bound diamonds. -/
class CompleteOrthomodularLattice (L : Type*) extends
    CompleteOrtholattice L, ComplOrthomodularLattice L

namespace CompleteOrtholattice

/-- Construct a `CompleteOrtholattice` from an existing `CompleteLattice L` and a compatible
orthocomplementation `compl`, without creating lattice or bound diamonds. -/
@[expose, instance_reducible]
def ofCompleteLattice {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤) : CompleteOrtholattice L where
  __ := ‹CompleteLattice L›
  compl := compl
  compl_compl := compl_compl
  compl_anti {_ _} h := compl_anti h
  inf_compl_eq_bot := inf_compl_eq_bot
  sup_compl_eq_top := sup_compl_eq_top

/-- Definitional unfolding of `CompleteOrtholattice.ofCompleteLattice`. -/
lemma ofCompleteLattice_def {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤) :
    ofCompleteLattice compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top =
      { ‹CompleteLattice L› with
        compl := compl
        compl_compl := compl_compl
        compl_anti := fun {_ _} h ↦ compl_anti h
        inf_compl_eq_bot := inf_compl_eq_bot
        sup_compl_eq_top := sup_compl_eq_top } :=
  rfl

/-- Evaluation of the complement in `CompleteOrtholattice.ofCompleteLattice`. -/
@[simp]
lemma compl_ofCompleteLattice {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤) (x : L) :
    @Compl.compl L
      (ofCompleteLattice compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top).toCompl
      x = compl x :=
  rfl

section CompleteDeMorgan

variable {L : Type*} [CompleteOrtholattice L]

/-- Complete De Morgan law for arbitrary suprema in a complete ortholattice:
`(sSup S)ᶜ = sInf (Compl.compl '' S)`. -/
@[simp, grind =]
theorem compl_sSup (S : Set L) : (sSup S)ᶜ = sInf (Compl.compl '' S) := by
  apply le_antisymm
  · refine le_sInf ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Ortholattice.compl_anti (le_sSup hs)
  · exact Ortholattice.le_compl_iff_le_compl.mpr <|
      sSup_le fun s hs ↦ Ortholattice.le_compl_iff_le_compl.mp (sInf_le ⟨s, hs, rfl⟩)

/-- Complete De Morgan law for arbitrary infima in a complete ortholattice:
`(sInf S)ᶜ = sSup (Compl.compl '' S)`. -/
@[simp, grind =]
theorem compl_sInf (S : Set L) : (sInf S)ᶜ = sSup (Compl.compl '' S) := by
  apply le_antisymm
  · exact Ortholattice.compl_le_iff_compl_le.mpr <|
      le_sInf fun s hs ↦ Ortholattice.compl_le_iff_compl_le.mp (le_sSup ⟨s, hs, rfl⟩)
  · refine sSup_le ?_
    rintro _ ⟨s, hs, rfl⟩
    exact Ortholattice.compl_anti (sInf_le hs)

/-- Complete De Morgan law for indexed suprema in a complete ortholattice:
`(⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ`. -/
@[simp, grind =]
theorem compl_iSup {ι : Sort*} (f : ι → L) : (⨆ i, f i)ᶜ = ⨅ i, (f i)ᶜ := by
  rw [iSup, compl_sSup, iInf, ← Set.range_comp]
  rfl

/-- Complete De Morgan law for indexed infima in a complete ortholattice:
`(⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ`. -/
@[simp, grind =]
theorem compl_iInf {ι : Sort*} (f : ι → L) : (⨅ i, f i)ᶜ = ⨆ i, (f i)ᶜ := by
  rw [iInf, compl_sInf, iSup, ← Set.range_comp]
  rfl

end CompleteDeMorgan

end CompleteOrtholattice

namespace CompleteOrthomodularLattice

/-- Construct a `CompleteOrthomodularLattice` from an existing `CompleteLattice L`, an
orthocomplementation `compl`, and Husimi's orthomodular law, without lattice or bound diamonds. -/
@[expose, instance_reducible]
def ofCompleteLattice {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤)
    (orthomodular : ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ compl x)) :
    CompleteOrthomodularLattice L where
  __ := CompleteOrtholattice.ofCompleteLattice
    compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top
  orthomodular {_ _} h := orthomodular h

/-- Definitional unfolding of `CompleteOrthomodularLattice.ofCompleteLattice`. -/
lemma ofCompleteLattice_def {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤)
    (orthomodular : ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ compl x)) :
    ofCompleteLattice compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top
        orthomodular =
      { CompleteOrtholattice.ofCompleteLattice
          compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top with
        orthomodular := fun {_ _} h ↦ orthomodular h } :=
  rfl

/-- Evaluation of the complement in `CompleteOrthomodularLattice.ofCompleteLattice`. -/
@[simp]
lemma compl_ofCompleteLattice {L : Type*} [CompleteLattice L] (compl : L → L)
    (compl_compl : ∀ x : L, compl (compl x) = x)
    (compl_anti : ∀ ⦃x y : L⦄, x ≤ y → compl y ≤ compl x)
    (inf_compl_eq_bot : ∀ x : L, x ⊓ compl x = ⊥)
    (sup_compl_eq_top : ∀ x : L, x ⊔ compl x = ⊤)
    (orthomodular : ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ compl x)) (x : L) :
    @Compl.compl L
      (ofCompleteLattice compl compl_compl compl_anti inf_compl_eq_bot sup_compl_eq_top
        orthomodular).toCompl x = compl x :=
  rfl

end CompleteOrthomodularLattice

end QuantumLogic

namespace CompleteBooleanAlgebra

/-- Every `CompleteBooleanAlgebra` is canonically a `CompleteOrtholattice`. -/
instance (priority := 100) toCompleteOrtholattice {L : Type*} [CompleteBooleanAlgebra L] :
    QuantumLogic.CompleteOrtholattice L where
  __ := BooleanAlgebra.toOrtholattice
  __ := (inferInstance : CompleteLattice L)

/-- Every `CompleteBooleanAlgebra` is canonically a `CompleteOrthomodularLattice`. -/
instance (priority := 100) toCompleteOrthomodularLattice {L : Type*} [CompleteBooleanAlgebra L] :
    QuantumLogic.CompleteOrthomodularLattice L where
  __ := BooleanAlgebra.toComplOrthomodularLattice
  __ := toCompleteOrtholattice

end CompleteBooleanAlgebra

namespace ClosedSubmodule

/-- The complete lattice `ClosedSubmodule 𝕜 E` of closed subspaces of a Hilbert space `E` is
a `CompleteOrthomodularLattice` under orthogonal complementation `Kᶜ = Kᗮ`. -/
instance instCompleteOrthomodularLattice {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] :
    QuantumLogic.CompleteOrthomodularLattice (ClosedSubmodule 𝕜 E) where
  __ := ClosedSubmodule.instOrthomodularLattice
  __ := (inferInstance : CompleteLattice (ClosedSubmodule 𝕜 E))

end ClosedSubmodule

section PiOrthomodular

/-- Pointwise complete ortholattice structure on `T → L` when `L` is a `CompleteOrtholattice`. -/
instance Pi.instCompleteOrtholattice {T : Type*} {L : Type*}
    [QuantumLogic.CompleteOrtholattice L] :
    QuantumLogic.CompleteOrtholattice (T → L) where
  __ := (inferInstance : CompleteLattice (T → L))
  __ := Pi.instOrtholattice

/-- Pointwise complete orthomodular lattice structure on `T → L` when `L` is a
`CompleteOrthomodularLattice`. -/
instance Pi.instCompleteOrthomodularLattice {T : Type*} {L : Type*}
    [QuantumLogic.CompleteOrthomodularLattice L] :
    QuantumLogic.CompleteOrthomodularLattice (T → L) where
  __ := Pi.instCompleteOrtholattice
  __ := Pi.instComplOrthomodularLattice

end PiOrthomodular

namespace ComplOrthomodularLattice

variable {L : Type*} [ComplOrthomodularLattice L]

/-- Divisibility identity between Sasaki hook and transposed Sasaki projection in an
orthomodular lattice: `(a →_S b) ⊙ a = φ_a(a →_S b) = a ⊓ b`. -/
@[simp, grind =]
theorem sasakiProj_sasakiHook_eq_inf (a b : L) :
    Ortholattice.sasakiProj a (Ortholattice.sasakiHook a b) = a ⊓ b := by
  rw [Ortholattice.sasakiProj_def, Ortholattice.sasakiHook_def]
  have hsup : aᶜ ⊔ (aᶜ ⊔ a ⊓ b) = (a ⊓ b) ⊔ aᶜ := by
    rw [← sup_assoc, sup_idem, sup_comm]
  rw [hsup]
  exact (orthomodular_dual (inf_le_left : a ⊓ b ≤ a)).symm

/-- Unit inequality for Sasaki residuation in an orthomodular lattice:
`a ≤ b →_S (a ⊙ b) = sasakiHook b (sasakiProj b a)`. -/
theorem le_sasakiHook_sasakiProj (a b : L) :
    a ≤ Ortholattice.sasakiHook b (Ortholattice.sasakiProj b a) :=
  (Ortholattice.sasakiProj_le_iff (a := b) (x := a) (b := Ortholattice.sasakiProj b a)).mp le_rfl

end ComplOrthomodularLattice

end CompleteOrthomodularHierarchy

open QuantumLogic

/-! ### Bidirectionally Serial Time Frames and Induced Tense Operators -/

section TimeFramesAndTenseOperators

namespace SetRel

/-- A homogeneous binary relation `R : SetRel T T` is *bidirectionally serial* if every element
of `T` has both an `R`-predecessor and an `R`-successor:
`(∀ s : T, ∃ t : T, (t, s) ∈ R) ∧ (∀ s : T, ∃ u : T, (s, u) ∈ R)`. -/
@[expose]
def IsBidirectionalSerial {T : Type*} (R : SetRel T T) : Prop :=
  (∀ s : T, ∃ t : T, (t, s) ∈ R) ∧ (∀ s : T, ∃ u : T, (s, u) ∈ R)

/-- Definitional expansion of `SetRel.IsBidirectionalSerial`. -/
lemma isBidirectionalSerial_def {T : Type*} (R : SetRel T T) :
    R.IsBidirectionalSerial =
      ((∀ s : T, ∃ t : T, (t, s) ∈ R) ∧ (∀ s : T, ∃ u : T, (s, u) ∈ R)) :=
  rfl

/-- Unfolding characterization of `SetRel.IsBidirectionalSerial`. -/
@[simp, grind =]
theorem isBidirectionalSerial_iff {T : Type*} {R : SetRel T T} :
    R.IsBidirectionalSerial ↔
      (∀ s : T, ∃ t : T, (t, s) ∈ R) ∧ (∀ s : T, ∃ u : T, (s, u) ∈ R) :=
  Iff.rfl

/-- Every bidirectionally serial relation is serial in the forward direction (`SetRel.IsSerial`). -/
theorem IsBidirectionalSerial.toIsSerial {T : Type*} {R : SetRel T T}
    (hR : R.IsBidirectionalSerial) : R.IsSerial :=
  hR.2

/-- Every bidirectionally serial relation has a serial inverse (`R.inv.IsSerial`). -/
theorem IsBidirectionalSerial.toIsSerial_inv {T : Type*} {R : SetRel T T}
    (hR : R.IsBidirectionalSerial) : R.inv.IsSerial :=
  hR.1

/-- Left-seriality accessor: for every `s`, there exists `t` with `(t, s) ∈ R`. -/
lemma IsBidirectionalSerial.exists_pred {T : Type*} {R : SetRel T T}
    (hR : R.IsBidirectionalSerial) (s : T) : ∃ t : T, (t, s) ∈ R :=
  hR.1 s

/-- Right-seriality accessor: for every `s`, there exists `u` with `(s, u) ∈ R`. -/
lemma IsBidirectionalSerial.exists_succ {T : Type*} {R : SetRel T T}
    (hR : R.IsBidirectionalSerial) (s : T) : ∃ u : T, (s, u) ∈ R :=
  hR.2 s

/-- Every reflexive homogeneous relation `R : SetRel T T` is bidirectionally serial. -/
theorem isBidirectionalSerial_of_isRefl {T : Type*} (R : SetRel T T) [R.IsRefl] :
    R.IsBidirectionalSerial :=
  ⟨fun s ↦ ⟨s, R.refl s⟩, fun s ↦ ⟨s, R.refl s⟩⟩

section InducedTenseOperators

variable {T L : Type*} [CompleteLattice L]

/-- The past-possibility tense operator $P$ induced by a time frame `(T, R)` on a complete lattice
`L`: `P q s = ⨆ t ∈ {t | (t, s) ∈ R}, q t`. -/
@[expose]
def tenseP (R : SetRel T T) (q : T → L) (s : T) : L :=
  sSup (q '' {t : T | (t, s) ∈ R})

/-- The future-possibility tense operator $F$ induced by a time frame `(T, R)` on a complete
lattice `L`: `F q s = ⨆ t ∈ {t | (s, t) ∈ R}, q t`. -/
@[expose]
def tenseF (R : SetRel T T) (q : T → L) (s : T) : L :=
  sSup (q '' {t : T | (s, t) ∈ R})

/-- The past-necessity tense operator $H$ induced by a time frame `(T, R)` on a complete lattice
`L`: `H q s = ⨅ t ∈ {t | (t, s) ∈ R}, q t`. -/
@[expose]
def tenseH (R : SetRel T T) (q : T → L) (s : T) : L :=
  sInf (q '' {t : T | (t, s) ∈ R})

/-- The future-necessity tense operator $G$ induced by a time frame `(T, R)` on a complete
lattice `L`: `G q s = ⨅ t ∈ {t | (s, t) ∈ R}, q t`. -/
@[expose]
def tenseG (R : SetRel T T) (q : T → L) (s : T) : L :=
  sInf (q '' {t : T | (s, t) ∈ R})

/-- Definitional unfolding of `SetRel.tenseP`. -/
lemma tenseP_def (R : SetRel T T) (q : T → L) :
    R.tenseP q = fun s ↦ sSup (q '' {t : T | (t, s) ∈ R}) :=
  rfl

/-- Definitional unfolding of `SetRel.tenseF`. -/
lemma tenseF_def (R : SetRel T T) (q : T → L) :
    R.tenseF q = fun s ↦ sSup (q '' {t : T | (s, t) ∈ R}) :=
  rfl

/-- Definitional unfolding of `SetRel.tenseH`. -/
lemma tenseH_def (R : SetRel T T) (q : T → L) :
    R.tenseH q = fun s ↦ sInf (q '' {t : T | (t, s) ∈ R}) :=
  rfl

/-- Definitional unfolding of `SetRel.tenseG`. -/
lemma tenseG_def (R : SetRel T T) (q : T → L) :
    R.tenseG q = fun s ↦ sInf (q '' {t : T | (s, t) ∈ R}) :=
  rfl

/-- Pointwise evaluation formula for `SetRel.tenseP`. -/
theorem tenseP_apply (R : SetRel T T) (q : T → L) (s : T) :
    R.tenseP q s = sSup (q '' {t : T | (t, s) ∈ R}) :=
  rfl

/-- Pointwise evaluation formula for `SetRel.tenseF`. -/
theorem tenseF_apply (R : SetRel T T) (q : T → L) (s : T) :
    R.tenseF q s = sSup (q '' {t : T | (s, t) ∈ R}) :=
  rfl

/-- Pointwise evaluation formula for `SetRel.tenseH`. -/
theorem tenseH_apply (R : SetRel T T) (q : T → L) (s : T) :
    R.tenseH q s = sInf (q '' {t : T | (t, s) ∈ R}) :=
  rfl

/-- Pointwise evaluation formula for `SetRel.tenseG`. -/
theorem tenseG_apply (R : SetRel T T) (q : T → L) (s : T) :
    R.tenseG q s = sInf (q '' {t : T | (s, t) ∈ R}) :=
  rfl

/-- If `(t, s) ∈ R`, then `q t ≤ R.tenseP q s`. -/
theorem le_tenseP {R : SetRel T T} {q : T → L} {t s : T} (h : (t, s) ∈ R) :
    q t ≤ R.tenseP q s :=
  le_sSup ⟨t, h, rfl⟩

/-- If `(s, t) ∈ R`, then `q t ≤ R.tenseF q s`. -/
theorem le_tenseF {R : SetRel T T} {q : T → L} {s t : T} (h : (s, t) ∈ R) :
    q t ≤ R.tenseF q s :=
  le_sSup ⟨t, h, rfl⟩

/-- If `(t, s) ∈ R`, then `R.tenseH q s ≤ q t`. -/
theorem tenseH_le {R : SetRel T T} {q : T → L} {t s : T} (h : (t, s) ∈ R) :
    R.tenseH q s ≤ q t :=
  sInf_le ⟨t, h, rfl⟩

/-- If `(s, t) ∈ R`, then `R.tenseG q s ≤ q t`. -/
theorem tenseG_le {R : SetRel T T} {q : T → L} {s t : T} (h : (s, t) ∈ R) :
    R.tenseG q s ≤ q t :=
  sInf_le ⟨t, h, rfl⟩

/-- Upper-bound characterization of `R.tenseP q s`. -/
@[simp, grind =]
theorem tenseP_le_iff {R : SetRel T T} {q : T → L} {s : T} {a : L} :
    R.tenseP q s ≤ a ↔ ∀ t : T, (t, s) ∈ R → q t ≤ a := by
  simp only [tenseP_apply, sSup_le_iff, Set.forall_mem_image, Set.mem_ofPred_eq]

/-- Upper-bound characterization of `R.tenseF q s`. -/
@[simp, grind =]
theorem tenseF_le_iff {R : SetRel T T} {q : T → L} {s : T} {a : L} :
    R.tenseF q s ≤ a ↔ ∀ t : T, (s, t) ∈ R → q t ≤ a := by
  simp only [tenseF_apply, sSup_le_iff, Set.forall_mem_image, Set.mem_ofPred_eq]

/-- Lower-bound characterization of `R.tenseH q s`. -/
@[simp, grind =]
theorem le_tenseH_iff {R : SetRel T T} {q : T → L} {s : T} {a : L} :
    a ≤ R.tenseH q s ↔ ∀ t : T, (t, s) ∈ R → a ≤ q t := by
  simp only [tenseH_apply, le_sInf_iff, Set.forall_mem_image, Set.mem_ofPred_eq]

/-- Lower-bound characterization of `R.tenseG q s`. -/
@[simp, grind =]
theorem le_tenseG_iff {R : SetRel T T} {q : T → L} {s : T} {a : L} :
    a ≤ R.tenseG q s ↔ ∀ t : T, (s, t) ∈ R → a ≤ q t := by
  simp only [tenseG_apply, le_sInf_iff, Set.forall_mem_image, Set.mem_ofPred_eq]

/-- The induced past-possibility operator `R.tenseP` is monotone. -/
theorem tenseP_mono (R : SetRel T T) : Monotone (R.tenseP : (T → L) → (T → L)) :=
  fun _ _ hpq _ ↦ tenseP_le_iff.mpr fun t hts ↦ (hpq t).trans (le_tenseP hts)

/-- The induced future-possibility operator `R.tenseF` is monotone. -/
theorem tenseF_mono (R : SetRel T T) : Monotone (R.tenseF : (T → L) → (T → L)) :=
  fun _ _ hpq _ ↦ tenseF_le_iff.mpr fun t hst ↦ (hpq t).trans (le_tenseF hst)

/-- The induced past-necessity operator `R.tenseH` is monotone. -/
theorem tenseH_mono (R : SetRel T T) : Monotone (R.tenseH : (T → L) → (T → L)) :=
  fun _ _ hpq _ ↦ le_tenseH_iff.mpr fun t hts ↦ (tenseH_le hts).trans (hpq t)

/-- The induced future-necessity operator `R.tenseG` is monotone. -/
theorem tenseG_mono (R : SetRel T T) : Monotone (R.tenseG : (T → L) → (T → L)) :=
  fun _ _ hpq _ ↦ le_tenseG_iff.mpr fun t hst ↦ (tenseG_le hst).trans (hpq t)

/-- Dynamic pair counit inequality for `(P, G)`: `P (G q) ≤ q`. -/
theorem tenseP_tenseG_le (R : SetRel T T) (q : T → L) : R.tenseP (R.tenseG q) ≤ q :=
  fun _ ↦ tenseP_le_iff.mpr fun _ hts ↦ tenseG_le hts

/-- Dynamic pair unit inequality for `(P, G)`: `q ≤ G (P q)`. -/
theorem le_tenseG_tenseP (R : SetRel T T) (q : T → L) : q ≤ R.tenseG (R.tenseP q) :=
  fun _ ↦ le_tenseG_iff.mpr fun _ hst ↦ le_tenseP hst

/-- Dynamic pair counit inequality for `(F, H)`: `F (H q) ≤ q`. -/
theorem tenseF_tenseH_le (R : SetRel T T) (q : T → L) : R.tenseF (R.tenseH q) ≤ q :=
  fun _ ↦ tenseF_le_iff.mpr fun _ hst ↦ tenseH_le hst

/-- Dynamic pair unit inequality for `(F, H)`: `q ≤ H (F q)`. -/
theorem le_tenseH_tenseF (R : SetRel T T) (q : T → L) : q ≤ R.tenseH (R.tenseF q) :=
  fun _ ↦ le_tenseH_iff.mpr fun _ hts ↦ le_tenseF hts

/-- Galois connection `(R.tenseP : (T → L) → T → L) ⊣ R.tenseG`. -/
theorem gc_tenseP_tenseG (R : SetRel T T) :
    GaloisConnection (R.tenseP : (T → L) → (T → L)) R.tenseG :=
  fun q r ↦
    ⟨fun h ↦ (R.le_tenseG_tenseP q).trans (R.tenseG_mono h),
      fun h ↦ (R.tenseP_mono h).trans (R.tenseP_tenseG_le r)⟩

/-- Galois connection `(R.tenseF : (T → L) → T → L) ⊣ R.tenseH`. -/
theorem gc_tenseF_tenseH (R : SetRel T T) :
    GaloisConnection (R.tenseF : (T → L) → (T → L)) R.tenseH :=
  fun q r ↦
    ⟨fun h ↦ (R.le_tenseH_tenseF q).trans (R.tenseH_mono h),
      fun h ↦ (R.tenseF_mono h).trans (R.tenseF_tenseH_le r)⟩

/-- For any relation `R`, `R.tenseP ⊥ = ⊥`. -/
@[simp, grind =]
theorem tenseP_bot (R : SetRel T T) : R.tenseP (⊥ : T → L) = ⊥ :=
  funext fun _ ↦ le_bot_iff.mp (tenseP_le_iff.mpr fun _ _ ↦ le_rfl)

/-- For any relation `R`, `R.tenseF ⊥ = ⊥`. -/
@[simp, grind =]
theorem tenseF_bot (R : SetRel T T) : R.tenseF (⊥ : T → L) = ⊥ :=
  funext fun _ ↦ le_bot_iff.mp (tenseF_le_iff.mpr fun _ _ ↦ le_rfl)

/-- For any relation `R`, `R.tenseH ⊤ = ⊤`. -/
@[simp, grind =]
theorem tenseH_top (R : SetRel T T) : R.tenseH (⊤ : T → L) = ⊤ :=
  funext fun _ ↦ top_le_iff.mp (le_tenseH_iff.mpr fun _ _ ↦ le_rfl)

/-- For any relation `R`, `R.tenseG ⊤ = ⊤`. -/
@[simp, grind =]
theorem tenseG_top (R : SetRel T T) : R.tenseG (⊤ : T → L) = ⊤ :=
  funext fun _ ↦ top_le_iff.mp (le_tenseG_iff.mpr fun _ _ ↦ le_rfl)

/-- If every `s` has an `R`-predecessor, `R.tenseP ⊤ = ⊤`. -/
theorem tenseP_top_of_exists_pred {R : SetRel T T} (hR : ∀ s : T, ∃ t : T, (t, s) ∈ R) :
    R.tenseP (⊤ : T → L) = ⊤ :=
  funext fun s ↦ top_le_iff.mp <| by
    obtain ⟨t, hts⟩ := hR s
    exact le_tenseP (q := (⊤ : T → L)) hts

/-- If every `s` has an `R`-successor, `R.tenseF ⊤ = ⊤`. -/
theorem tenseF_top_of_exists_succ {R : SetRel T T} (hR : ∀ s : T, ∃ u : T, (s, u) ∈ R) :
    R.tenseF (⊤ : T → L) = ⊤ :=
  funext fun s ↦ top_le_iff.mp <| by
    obtain ⟨u, hsu⟩ := hR s
    exact le_tenseF (q := (⊤ : T → L)) hsu

/-- If every `s` has an `R`-predecessor, `R.tenseH ⊥ = ⊥`. -/
theorem tenseH_bot_of_exists_pred {R : SetRel T T} (hR : ∀ s : T, ∃ t : T, (t, s) ∈ R) :
    R.tenseH (⊥ : T → L) = ⊥ :=
  funext fun s ↦ le_bot_iff.mp <| by
    obtain ⟨t, hts⟩ := hR s
    exact tenseH_le (q := (⊥ : T → L)) hts

/-- If every `s` has an `R`-successor, `R.tenseG ⊥ = ⊥`. -/
theorem tenseG_bot_of_exists_succ {R : SetRel T T} (hR : ∀ s : T, ∃ u : T, (s, u) ∈ R) :
    R.tenseG (⊥ : T → L) = ⊥ :=
  funext fun s ↦ le_bot_iff.mp <| by
    obtain ⟨u, hsu⟩ := hR s
    exact tenseG_le (q := (⊥ : T → L)) hsu

end InducedTenseOperators

section OrtholatticeDuality

variable {T L : Type*} [CompleteOrtholattice L]

private lemma compl_sSup_compl_image (q : T → L) (S : Set T) :
    (sSup (qᶜ '' S))ᶜ = sInf (q '' S) := by
  have h1 : qᶜ '' S = (fun t ↦ (q t)ᶜ) '' S := rfl
  rw [h1, CompleteOrtholattice.compl_sSup, Set.image_image]
  congr 1
  ext a
  simp only [Set.mem_image, Ortholattice.compl_compl]

/-- De Morgan connection between `SetRel.tenseH` and `SetRel.tenseP`: `H(q) = (P(qᶜ))ᶜ`. -/
theorem tenseH_eq_compl_tenseP_compl (R : SetRel T T) (q : T → L) :
    R.tenseH q = (R.tenseP qᶜ)ᶜ :=
  funext fun s ↦ (compl_sSup_compl_image q {t : T | (t, s) ∈ R}).symm

/-- De Morgan connection between `SetRel.tenseG` and `SetRel.tenseF`: `G(q) = (F(qᶜ))ᶜ`. -/
theorem tenseG_eq_compl_tenseF_compl (R : SetRel T T) (q : T → L) :
    R.tenseG q = (R.tenseF qᶜ)ᶜ :=
  funext fun s ↦ (compl_sSup_compl_image q {t : T | (s, t) ∈ R}).symm

/-- De Morgan connection between `SetRel.tenseP` and `SetRel.tenseH`: `P(q) = (H(qᶜ))ᶜ`. -/
theorem tenseP_eq_compl_tenseH_compl (R : SetRel T T) (q : T → L) :
    R.tenseP q = (R.tenseH qᶜ)ᶜ := by
  rw [tenseH_eq_compl_tenseP_compl (R := R) (q := qᶜ)]
  funext s
  simp only [Pi.compl_apply, Ortholattice.compl_compl]

/-- De Morgan connection between `SetRel.tenseF` and `SetRel.tenseG`: `F(q) = (G(qᶜ))ᶜ`. -/
theorem tenseF_eq_compl_tenseG_compl (R : SetRel T T) (q : T → L) :
    R.tenseF q = (R.tenseG qᶜ)ᶜ := by
  rw [tenseG_eq_compl_tenseF_compl (R := R) (q := qᶜ)]
  funext s
  simp only [Pi.compl_apply, Ortholattice.compl_compl]

end OrtholatticeDuality

end SetRel

/-! ### Dynamic Pairs, Dynamic Algebras, and Operator-Induced Time Relations -/

namespace TenseAlgebra

section DynamicPairsAndAlgebras

variable {T L : Type*}

/-- A pair `(A, B)` of operators on `T → L` is a *dynamic pair* if both are monotone and
`A (B q) ≤ q ≤ B (A q)` for all `q : T → L` (equivalently `GaloisConnection A B`). -/
@[expose]
def IsDynamicPair [Preorder L] (A B : (T → L) → (T → L)) : Prop :=
  Monotone A ∧ Monotone B ∧ (∀ q : T → L, A (B q) ≤ q) ∧ (∀ q : T → L, q ≤ B (A q))

/-- Definitional expansion of `TenseAlgebra.IsDynamicPair`. -/
lemma isDynamicPair_def [Preorder L] (A B : (T → L) → (T → L)) :
    IsDynamicPair A B =
      (Monotone A ∧ Monotone B ∧ (∀ q : T → L, A (B q) ≤ q) ∧ (∀ q : T → L, q ≤ B (A q))) :=
  rfl

/-- Logical unfolding of `TenseAlgebra.IsDynamicPair`. -/
@[simp, grind =]
theorem isDynamicPair_iff [Preorder L] {A B : (T → L) → (T → L)} :
    IsDynamicPair A B ↔
      Monotone A ∧ Monotone B ∧ (∀ q : T → L, A (B q) ≤ q) ∧ (∀ q : T → L, q ≤ B (A q)) :=
  Iff.rfl

/-- Equivalence between `TenseAlgebra.IsDynamicPair` and `GaloisConnection`. -/
theorem isDynamicPair_iff_galoisConnection [Preorder L] {A B : (T → L) → (T → L)} :
    IsDynamicPair A B ↔ GaloisConnection A B :=
  ⟨fun h q r ↦ ⟨fun hqr ↦ (h.2.2.2 q).trans (h.2.1 hqr),
      fun hqr ↦ (h.1 hqr).trans (h.2.2.1 r)⟩,
    fun h ↦ ⟨h.monotone_l, h.monotone_u, h.l_u_le, h.le_u_l⟩⟩

/-- A quadruple `(P, F, H, G)` of tense operators on a complete lattice `L` with time set `T`
forms a *dynamic algebra* `(L, P, F, H, G)` if all four preserve `⊥` and `⊤`, are monotone, and
`(P, G)` and `(F, H)` form dynamic pairs (`P (G q) ≤ q ≤ G (P q)` and
`F (H q) ≤ q ≤ H (F q)`). -/
@[expose]
def IsDynamicAlgebra [CompleteLattice L] (P F H G : (T → L) → (T → L)) : Prop :=
  (P ⊥ = ⊥ ∧ F ⊥ = ⊥ ∧ H ⊥ = ⊥ ∧ G ⊥ = ⊥) ∧
    (P ⊤ = ⊤ ∧ F ⊤ = ⊤ ∧ H ⊤ = ⊤ ∧ G ⊤ = ⊤) ∧
    IsDynamicPair P G ∧ IsDynamicPair F H

/-- Definitional expansion of `TenseAlgebra.IsDynamicAlgebra`. -/
lemma isDynamicAlgebra_def [CompleteLattice L] (P F H G : (T → L) → (T → L)) :
    IsDynamicAlgebra P F H G =
      ((P ⊥ = ⊥ ∧ F ⊥ = ⊥ ∧ H ⊥ = ⊥ ∧ G ⊥ = ⊥) ∧
        (P ⊤ = ⊤ ∧ F ⊤ = ⊤ ∧ H ⊤ = ⊤ ∧ G ⊤ = ⊤) ∧
        IsDynamicPair P G ∧ IsDynamicPair F H) :=
  rfl

/-- Logical unfolding of `TenseAlgebra.IsDynamicAlgebra`. -/
@[simp, grind =]
theorem isDynamicAlgebra_iff [CompleteLattice L] {P F H G : (T → L) → (T → L)} :
    IsDynamicAlgebra P F H G ↔
      (P ⊥ = ⊥ ∧ F ⊥ = ⊥ ∧ H ⊥ = ⊥ ∧ G ⊥ = ⊥) ∧
        (P ⊤ = ⊤ ∧ F ⊤ = ⊤ ∧ H ⊤ = ⊤ ∧ G ⊤ = ⊤) ∧
        IsDynamicPair P G ∧ IsDynamicPair F H :=
  Iff.rfl

/-- In a dynamic algebra, `(P, G)` is a dynamic pair. -/
theorem IsDynamicAlgebra.isDynamicPair_PG [CompleteLattice L] {P F H G : (T → L) → (T → L)}
    (h : IsDynamicAlgebra P F H G) : IsDynamicPair P G :=
  h.2.2.1

/-- In a dynamic algebra, `(F, H)` is a dynamic pair. -/
theorem IsDynamicAlgebra.isDynamicPair_FH [CompleteLattice L] {P F H G : (T → L) → (T → L)}
    (h : IsDynamicAlgebra P F H G) : IsDynamicPair F H :=
  h.2.2.2

/-- In a dynamic algebra, `P` is left adjoint to `G`. -/
theorem IsDynamicAlgebra.galoisConnection_PG [CompleteLattice L] {P F H G : (T → L) → (T → L)}
    (h : IsDynamicAlgebra P F H G) : GaloisConnection P G :=
  isDynamicPair_iff_galoisConnection.mp h.isDynamicPair_PG

/-- In a dynamic algebra, `F` is left adjoint to `H`. -/
theorem IsDynamicAlgebra.galoisConnection_FH [CompleteLattice L] {P F H G : (T → L) → (T → L)}
    (h : IsDynamicAlgebra P F H G) : GaloisConnection F H :=
  isDynamicPair_iff_galoisConnection.mp h.isDynamicPair_FH

end DynamicPairsAndAlgebras

section InducedRelations

variable {T L : Type*} [Preorder L]

/-- Relation on `T` induced by tense operators `P` and `F`:
`(s, t) ∈ inducedRelPF P F ↔ ∀ q : T → L, q s ≤ P q t ∧ q t ≤ F q s`. -/
@[expose]
def inducedRelPF (P F : (T → L) → (T → L)) : SetRel T T :=
  {p : T × T | ∀ q : T → L, q p.1 ≤ P q p.2 ∧ q p.2 ≤ F q p.1}

/-- Definitional expansion of `TenseAlgebra.inducedRelPF`. -/
lemma inducedRelPF_def (P F : (T → L) → (T → L)) :
    inducedRelPF P F = {p : T × T | ∀ q : T → L, q p.1 ≤ P q p.2 ∧ q p.2 ≤ F q p.1} :=
  rfl

/-- Membership characterization for `TenseAlgebra.inducedRelPF`. -/
@[simp, grind =]
theorem mem_inducedRelPF_iff {P F : (T → L) → (T → L)} {s t : T} :
    (s, t) ∈ inducedRelPF P F ↔ ∀ q : T → L, q s ≤ P q t ∧ q t ≤ F q s :=
  Iff.rfl

/-- Relation on `T` induced by tense operators `H` and `G`:
`(s, t) ∈ inducedRelHG H G ↔ ∀ q : T → L, H q t ≤ q s ∧ G q s ≤ q t`. -/
@[expose]
def inducedRelHG (H G : (T → L) → (T → L)) : SetRel T T :=
  {p : T × T | ∀ q : T → L, H q p.2 ≤ q p.1 ∧ G q p.1 ≤ q p.2}

/-- Definitional expansion of `TenseAlgebra.inducedRelHG`. -/
lemma inducedRelHG_def (H G : (T → L) → (T → L)) :
    inducedRelHG H G = {p : T × T | ∀ q : T → L, H q p.2 ≤ q p.1 ∧ G q p.1 ≤ q p.2} :=
  rfl

/-- Membership characterization for `TenseAlgebra.inducedRelHG`. -/
@[simp, grind =]
theorem mem_inducedRelHG_iff {H G : (T → L) → (T → L)} {s t : T} :
    (s, t) ∈ inducedRelHG H G ↔ ∀ q : T → L, H q t ≤ q s ∧ G q s ≤ q t :=
  Iff.rfl

/-- Relation on `T` induced by all four tense operators `P`, `F`, `H`, and `G`:
`inducedRel P F H G = inducedRelPF P F ∩ inducedRelHG H G`. -/
@[expose]
def inducedRel (P F H G : (T → L) → (T → L)) : SetRel T T :=
  inducedRelPF P F ∩ inducedRelHG H G

/-- Definitional expansion of `TenseAlgebra.inducedRel`. -/
lemma inducedRel_def (P F H G : (T → L) → (T → L)) :
    inducedRel P F H G = inducedRelPF P F ∩ inducedRelHG H G :=
  rfl

/-- Membership characterization for `TenseAlgebra.inducedRel`. -/
@[simp, grind =]
theorem mem_inducedRel_iff {P F H G : (T → L) → (T → L)} {s t : T} :
    (s, t) ∈ inducedRel P F H G ↔
      ∀ q : T → L, q s ≤ P q t ∧ q t ≤ F q s ∧ H q t ≤ q s ∧ G q s ≤ q t := by
  simp only [inducedRel, Set.mem_inter_iff, mem_inducedRelPF_iff, mem_inducedRelHG_iff]
  exact ⟨fun ⟨h1, h2⟩ q ↦ ⟨(h1 q).1, (h1 q).2, (h2 q).1, (h2 q).2⟩,
    fun h ↦ ⟨fun q ↦ ⟨(h q).1, (h q).2.1⟩, fun q ↦ ⟨(h q).2.2.1, (h q).2.2.2⟩⟩⟩

end InducedRelations

end TenseAlgebra

namespace SetRel

variable {T L : Type*} [CompleteLattice L]

/-- The tense operators induced by any bidirectionally serial time frame `(T, R)` on a complete
lattice `L` form a dynamic algebra `(L, R.tenseP, R.tenseF, R.tenseH, R.tenseG)`. -/
theorem tense_isDynamicAlgebra {R : SetRel T T} (hR : R.IsBidirectionalSerial) :
    TenseAlgebra.IsDynamicAlgebra (L := L) R.tenseP R.tenseF R.tenseH R.tenseG :=
  ⟨⟨R.tenseP_bot, R.tenseF_bot, tenseH_bot_of_exists_pred hR.1,
      tenseG_bot_of_exists_succ hR.2⟩,
    ⟨tenseP_top_of_exists_pred hR.1, tenseF_top_of_exists_succ hR.2, R.tenseH_top,
      R.tenseG_top⟩,
    ⟨R.tenseP_mono, R.tenseG_mono, R.tenseP_tenseG_le, R.le_tenseG_tenseP⟩,
    ⟨R.tenseF_mono, R.tenseH_mono, R.tenseF_tenseH_le, R.le_tenseH_tenseF⟩⟩

end SetRel

/-! ### Non-Vacuity and Sharpness Witnesses -/

namespace TenseAlgebra

/-- Non-vacuity witness: on the non-distributive complete orthomodular lattice
`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` and the irreflexive bidirectionally serial
successor frame `(ℤ, {(m, n) | n = m + 1})`, the induced tense operators form a nontrivial
dynamic algebra. -/
theorem exists_nontrivial_dynamicAlgebra :
    ∃ (T : Type) (L : Type) (_ : Nontrivial L) (_ : CompleteOrthomodularLattice L)
      (R : SetRel T T), ¬ R.IsRefl ∧ R.IsBidirectionalSerial ∧
        IsDynamicAlgebra (L := L) R.tenseP R.tenseF R.tenseH R.tenseG := by
  let L := ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))
  let R : SetRel ℤ ℤ := {p : ℤ × ℤ | p.2 = p.1 + 1}
  have hnrefl : ¬ R.IsRefl := by
    intro h
    have h0 : (0, 0) ∈ R := R.refl 0
    simp only [R, Set.mem_ofPred_eq] at h0
    omega
  have hser : R.IsBidirectionalSerial :=
    ⟨fun s ↦ ⟨s - 1, by simp only [R, Set.mem_ofPred_eq, sub_add_cancel]⟩,
      fun s ↦ ⟨s + 1, rfl⟩⟩
  have hne : (⊥ : L) ≠ ⊤ := by
    intro hbot
    have h0 : EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1 ∈ (⊤ : L) := trivial
    rw [← hbot] at h0
    have hz : EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) (1 : ℝ) = 0 := h0
    have hval := congrArg (fun v ↦ v 0) hz
    simp at hval
  have hnt : Nontrivial L := ⟨⟨⊥, ⊤, hne⟩⟩
  exact ⟨ℤ, L, hnt, inferInstance, R, hnrefl, hser, SetRel.tense_isDynamicAlgebra hser⟩

/-- Sharpness witness: dropping bidirectional seriality can violate `IsDynamicAlgebra`, even for a
forward-serial relation `R = {(false, true), (true, true)}` on `Bool` where `false` has no
predecessor (`P(⊤)(false) = ⊥ ≠ ⊤` and `H(⊥)(false) = ⊤ ≠ ⊥`). -/
theorem exists_not_isDynamicAlgebra_of_not_bidirectionalSerial :
    ∃ (T : Type) (L : Type) (_ : Nontrivial L) (_ : CompleteOrthomodularLattice L)
      (R : SetRel T T), R.IsSerial ∧ ¬ R.IsBidirectionalSerial ∧
        ¬ IsDynamicAlgebra (L := L) R.tenseP R.tenseF R.tenseH R.tenseG := by
  let R : SetRel Bool Bool := {p : Bool × Bool | p.2 = true}
  have hser : R.IsSerial := fun _ ↦ ⟨true, rfl⟩
  have hnbs : ¬ R.IsBidirectionalSerial := by
    rintro ⟨hpred, _⟩
    obtain ⟨t, ht⟩ := hpred false
    simp only [R, Set.mem_ofPred_eq, Bool.false_eq_true] at ht
  refine ⟨Bool, Bool, inferInstance, inferInstance, R, hser, hnbs, fun hdyn ↦ ?_⟩
  have htop : R.tenseP (⊤ : Bool → Bool) false = ⊤ := congrFun hdyn.2.1.1 false
  have hbot : R.tenseP (⊤ : Bool → Bool) false = ⊥ :=
    le_bot_iff.mp (SetRel.tenseP_le_iff.mpr fun _ h ↦ by
      simp only [R, Set.mem_ofPred_eq, Bool.false_eq_true] at h)
  exact Bool.false_ne_true (hbot.symm.trans htop)

end TenseAlgebra

end TimeFramesAndTenseOperators
