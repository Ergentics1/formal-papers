module

public import PaperLib.Combinatorics.SymmetricFunction.SkewSchur
public import PaperLib.RepresentationTheory.Symmetric.OuterInduction
public import TauCeti.Combinatorics.Young.StandardTableau.Skew

import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes
import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis

/-!
# Skew Specht Modules, Skew Characters, and Combinatorial Degrees

For arbitrary Young diagrams `inner` and `outer` with size difference
$m = |\mathrm{outer}| - |\mathrm{inner}|$, this module constructs the rational and complex skew
Specht representations $S^{\mathrm{outer}/\mathrm{inner}}_{\mathbb{Q}}$ and
$S^{\mathrm{outer}/\mathrm{inner}}_{\mathbb{C}}$ of $S_m$, their integer-valued character
$\chi^{\mathrm{outer}/\mathrm{inner}}$, its descent to partitions of $m$, and the scalar-extended
class function over any commutative ring $R$.

Under the finite-alphabet and stable Frobenius characteristic maps, the complex skew class function
maps unconditionally to the skew Schur polynomial and stable skew Schur function (including
automatic vanishing when $\mathrm{inner} \not\le \mathrm{outer}$). Extracting the multilinear
monomial coefficient yields the combinatorial degree identity
$\chi^{\mathrm{outer}/\mathrm{inner}}(1) = |\mathrm{SYT}(\mathrm{outer}/\mathrm{inner})|$ and the
resulting dimension formulas over $\mathbb{Q}$ and $\mathbb{C}$, together with specializations at
$\mu/\mu$, $\mathrm{outer}/\bot$, and $(2, 1)/(1)$.

## Main declarations

- `YoungDiagram.skewSpechtModuleℚ`, `YoungDiagram.skewSpechtModuleℂ`: rational and complex skew
  Specht modules in `FDRep` realized via Littlewood–Richardson direct sums.
- `YoungDiagram.skewSpechtChar`, `YoungDiagram.skewSpechtCharValue`,
  `YoungDiagram.skewSpechtClassFunction`: integer-valued skew character, cycle-partition character
  values, and scalar-extended skew class functions over any commutative ring `R`.
- `YoungDiagram.frobeniusCharacteristicPoly_skewSpechtClassFunction`,
  `YoungDiagram.stableFrobeniusCharacteristicHomogeneous_skewSpechtClassFunction`,
  `YoungDiagram.stableFrobeniusCharacteristic_skewSpechtClassFunction`: finite-alphabet and stable
  Frobenius characteristic images equal to skew Schur polynomials and stable skew Schur functions.
- `YoungDiagram.skewSpechtChar_one`, `YoungDiagram.finrank_skewSpechtModuleℚ`,
  `YoungDiagram.finrank_skewSpechtModuleℂ`: unconditional identity
  $\chi^{\mathrm{outer}/\mathrm{inner}}(1) = |\mathrm{SYT}(\mathrm{outer}/\mathrm{inner})|$ and
  module dimensions over $\mathbb{Q}$ and $\mathbb{C}$.
- `YoungDiagram.skewSpechtChar_self`, `YoungDiagram.skewSpechtChar_bot_one`,
  `YoungDiagram.skewSpechtCharValue_bot`,
  `YoungDiagram.skewSpechtChar_ones_one_singletonSecondRow_one_one`,
  `YoungDiagram.skewSpechtCharValue_ones_one_singletonSecondRow_one_indiscrete_two`: diagonal,
  straight-shape, and $(2, 1)/(1)$ specializations.

## References

- R. P. Stanley, *Enumerative Combinatorics*, Vol. 2, Cambridge University Press, 1999,
  Section 7.18.
- I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter I, Section 7.
-/

public section

namespace YoungDiagram

open CategoryTheory MvPolynomial Finset

/-! ### Rational and complex skew Specht modules -/

/-- The **rational skew Specht module** $S^{\mathrm{outer}/\mathrm{inner}}_{\mathbb{Q}}$ of
$S_{|\mathrm{outer}| - |\mathrm{inner}|}$, realized as the Littlewood–Richardson direct sum of
rational Specht modules (automatically zero when `¬ inner ≤ outer`). -/
noncomputable def skewSpechtModuleℚ (inner outer : YoungDiagram) :
    FDRep ℚ (Equiv.Perm (Fin (outer.card - inner.card))) :=
  FDRep.of (Representation.directSum
    fun i : Σ ν : (outer.card - inner.card).Partition,
      Fin (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν))) ↦
        (TauCeti.spechtModule (R := ℚ) i.1).ρ)

/-- Definitional expansion of `YoungDiagram.skewSpechtModuleℚ`. -/
theorem skewSpechtModuleℚ_def (inner outer : YoungDiagram) :
    skewSpechtModuleℚ inner outer =
      FDRep.of (Representation.directSum
        fun i : Σ ν : (outer.card - inner.card).Partition,
          Fin (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν))) ↦
            (TauCeti.spechtModule (R := ℚ) i.1).ρ) :=
  (rfl)

/-- The **complex skew Specht module** $S^{\mathrm{outer}/\mathrm{inner}}_{\mathbb{C}}$ of
$S_{|\mathrm{outer}| - |\mathrm{inner}|}$, realized as the Littlewood–Richardson direct sum of
complex Specht modules (automatically zero when `¬ inner ≤ outer`). -/
noncomputable def skewSpechtModuleℂ (inner outer : YoungDiagram) :
    FDRep ℂ (Equiv.Perm (Fin (outer.card - inner.card))) :=
  FDRep.of (Representation.directSum
    fun i : Σ ν : (outer.card - inner.card).Partition,
      Fin (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν))) ↦
        (TauCeti.spechtModuleℂ i.1).ρ)

/-- Definitional expansion of `YoungDiagram.skewSpechtModuleℂ`. -/
theorem skewSpechtModuleℂ_def (inner outer : YoungDiagram) :
    skewSpechtModuleℂ inner outer =
      FDRep.of (Representation.directSum
        fun i : Σ ν : (outer.card - inner.card).Partition,
          Fin (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν))) ↦
            (TauCeti.spechtModuleℂ i.1).ρ) :=
  (rfl)

/-! ### Integer-valued skew character and partition-indexed character values -/

/-- The **integer-valued skew character** $\chi^{\mathrm{outer}/\mathrm{inner}} :
S_{|\mathrm{outer}| - |\mathrm{inner}|} \to \mathbb{Z}$ of `skewSpechtModuleℚ inner outer`. -/
noncomputable def skewSpechtChar (inner outer : YoungDiagram) :
    Equiv.Perm (Fin (outer.card - inner.card)) → ℤ :=
  FDRep.intCharacter (skewSpechtModuleℚ inner outer)

/-- Definitional expansion of `YoungDiagram.skewSpechtChar` via `FDRep.intCharacter`. -/
theorem skewSpechtChar_def (inner outer : YoungDiagram) :
    skewSpechtChar inner outer = FDRep.intCharacter (skewSpechtModuleℚ inner outer) :=
  (rfl)

/-- Casting `skewSpechtChar inner outer σ` to `ℚ` recovers the rational character of
`skewSpechtModuleℚ inner outer`. -/
@[simp]
theorem skewSpechtChar_cast_rat (inner outer : YoungDiagram)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    (skewSpechtChar inner outer σ : ℚ) = (skewSpechtModuleℚ inner outer).character σ :=
  FDRep.intCharacter_cast (skewSpechtModuleℚ inner outer) σ

/-- **Littlewood–Richardson character expansion** of `skewSpechtChar inner outer` in $\mathbb{Z}$.
-/
theorem skewSpechtChar_eq_sum (inner outer : YoungDiagram)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    skewSpechtChar inner outer σ =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν)) : ℤ) *
          TauCeti.spechtChar ν σ := by
  refine Int.cast_injective (α := ℚ) ?_
  rw [skewSpechtChar_cast_rat, skewSpechtModuleℚ_def, FDRep.character_of,
    Representation.char_directSum, Fintype.sum_sigma, Int.cast_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  change ∑ _ : Fin (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν))),
      Representation.character (TauCeti.spechtModule (R := ℚ) ν).ρ σ = _
  simp

/-- Casting `skewSpechtChar inner outer σ` to `ℂ` recovers the complex character of
`skewSpechtModuleℂ inner outer`. -/
@[simp]
theorem skewSpechtChar_cast_complex (inner outer : YoungDiagram)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    (skewSpechtChar inner outer σ : ℂ) = (skewSpechtModuleℂ inner outer).character σ := by
  rw [skewSpechtChar_eq_sum, skewSpechtModuleℂ_def, FDRep.character_of,
    Representation.char_directSum, Fintype.sum_sigma, Int.cast_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp [FDRep.character_ρ, TauCeti.character_spechtModuleℂ_intCast]

/-- Conjugacy invariance of `skewSpechtChar` under group conjugation. -/
@[simp]
theorem skewSpechtChar_conj (inner outer : YoungDiagram)
    (σ τ : Equiv.Perm (Fin (outer.card - inner.card))) :
    skewSpechtChar inner outer (τ * σ * τ⁻¹) = skewSpechtChar inner outer σ :=
  FDRep.intCharacter_conj (skewSpechtModuleℚ inner outer) σ τ

/-- Conjugate permutations have equal `skewSpechtChar` values. -/
theorem skewSpechtChar_eq_of_isConj (inner outer : YoungDiagram)
    {σ τ : Equiv.Perm (Fin (outer.card - inner.card))} (h : IsConj σ τ) :
    skewSpechtChar inner outer σ = skewSpechtChar inner outer τ :=
  FDRep.intCharacter_eq_of_isConj (skewSpechtModuleℚ inner outer) h

/-- Permutations with the same cycle partition have equal `skewSpechtChar` values. -/
theorem skewSpechtChar_eq_of_partition_eq (inner outer : YoungDiagram)
    {σ τ : Equiv.Perm (Fin (outer.card - inner.card))} (h : σ.partition = τ.partition) :
    skewSpechtChar inner outer σ = skewSpechtChar inner outer τ :=
  skewSpechtChar_eq_of_isConj inner outer (Equiv.Perm.partition_eq_of_isConj.mpr h)

/-- When `¬ inner ≤ outer`, `skewSpechtChar inner outer` vanishes identically. -/
theorem skewSpechtChar_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    skewSpechtChar inner outer σ = 0 := by
  rw [skewSpechtChar_eq_sum]
  refine Finset.sum_eq_zero fun ν _ ↦ ?_
  have := TauCeti.isEmpty_lrTableau_of_not_le (μ := ofPartition ν) h
  simp

/-- The **partition-indexed skew character value** $\chi^{\mathrm{outer}/\mathrm{inner}}(\rho) \in
\mathbb{Z}$ on the conjugacy class of cycle partition $\rho \vdash |\mathrm{outer}| -
|\mathrm{inner}|$. -/
noncomputable def skewSpechtCharValue (inner outer : YoungDiagram)
    (ρ : (outer.card - inner.card).Partition) : ℤ :=
  (TauCeti.ClassFunction.toConjClasses (FDRep.intClassFunction (skewSpechtModuleℚ inner outer)))
    (TauCeti.partitionEquivConjClasses (outer.card - inner.card) ρ)

/-- Definitional expansion of `YoungDiagram.skewSpechtCharValue`. -/
theorem skewSpechtCharValue_def (inner outer : YoungDiagram)
    (ρ : (outer.card - inner.card).Partition) :
    skewSpechtCharValue inner outer ρ =
      (TauCeti.ClassFunction.toConjClasses
        (FDRep.intClassFunction (skewSpechtModuleℚ inner outer)))
        (TauCeti.partitionEquivConjClasses (outer.card - inner.card) ρ) :=
  (rfl)

private lemma mk_eq_partitionEquivConjClasses_of_parts_eq {n : ℕ} {σ : Equiv.Perm (Fin n)}
    {ρ : n.Partition} (hσ : σ.partition.parts = ρ.parts) :
    ConjClasses.mk σ = TauCeti.partitionEquivConjClasses n ρ := by
  apply (TauCeti.partitionEquivConjClasses n).symm.injective
  rw [Equiv.symm_apply_apply]
  apply Nat.Partition.ext
  rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, hσ]

private lemma exists_perm_partition_parts_eq {n : ℕ} (ρ : n.Partition) :
    ∃ σ : Equiv.Perm (Fin n), σ.partition.parts = ρ.parts := by
  let p : (Fintype.card (Fin n)).Partition :=
    Equiv.cast (congrArg Nat.Partition (Fintype.card_fin n).symm) ρ
  obtain ⟨σ, hσ⟩ := TauCeti.exists_perm_partition_eq (α := Fin n) p
  exact ⟨σ, by rw [hσ, TauCeti.parts_equivCast (Fintype.card_fin n).symm]⟩

/-- Evaluating `skewSpechtChar` at `σ` agrees with `skewSpechtCharValue` at the partition
corresponding to the conjugacy class of `σ`. -/
theorem skewSpechtChar_eq_skewSpechtCharValue (inner outer : YoungDiagram)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    skewSpechtChar inner outer σ =
      skewSpechtCharValue inner outer
        ((TauCeti.partitionEquivConjClasses (outer.card - inner.card)).symm
          (ConjClasses.mk σ)) := by
  rw [skewSpechtCharValue_def, Equiv.apply_symm_apply,
    TauCeti.ClassFunction.toConjClasses_mk, FDRep.intClassFunction_apply, skewSpechtChar_def]

/-- Evaluating `skewSpechtCharValue` at `ρ` agrees with `skewSpechtChar` at any representative `σ`
whose cycle partition has parts `ρ.parts`. -/
theorem skewSpechtCharValue_eq_skewSpechtChar {inner outer : YoungDiagram}
    (ρ : (outer.card - inner.card).Partition)
    {σ : Equiv.Perm (Fin (outer.card - inner.card))} (hσ : σ.partition.parts = ρ.parts) :
    skewSpechtCharValue inner outer ρ = skewSpechtChar inner outer σ := by
  rw [skewSpechtCharValue_def, ← mk_eq_partitionEquivConjClasses_of_parts_eq hσ,
    TauCeti.ClassFunction.toConjClasses_mk, FDRep.intClassFunction_apply, skewSpechtChar_def]

/-- **Littlewood–Richardson expansion** of `skewSpechtCharValue` in terms of
`TauCeti.spechtCharValue`. -/
theorem skewSpechtCharValue_eq_sum (inner outer : YoungDiagram)
    (ρ : (outer.card - inner.card).Partition) :
    skewSpechtCharValue inner outer ρ =
      ∑ ν : (outer.card - inner.card).Partition,
        (Nat.card (TauCeti.LRTableau inner outer (ofPartition ν)) : ℤ) *
          TauCeti.spechtCharValue ν ρ := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_parts_eq ρ
  rw [skewSpechtCharValue_eq_skewSpechtChar ρ hσ, skewSpechtChar_eq_sum]
  refine Finset.sum_congr rfl fun ν _ ↦ congrArg _ ?_
  exact (TauCeti.spechtCharValue_eq_spechtChar ν ρ
    (mk_eq_partitionEquivConjClasses_of_parts_eq hσ)).symm

/-- At the all-ones partition $(1^m)$, `skewSpechtCharValue` equals `skewSpechtChar` at `1`. -/
theorem skewSpechtCharValue_ones (inner outer : YoungDiagram) :
    skewSpechtCharValue inner outer (TauCeti.Nat.Partition.ones (outer.card - inner.card)) =
      skewSpechtChar inner outer 1 := by
  refine skewSpechtCharValue_eq_skewSpechtChar _ ?_
  rw [Equiv.Perm.parts_partition_one, TauCeti.Nat.Partition.ones_parts, Fintype.card_fin]

/-- When `¬ inner ≤ outer`, `skewSpechtCharValue inner outer` vanishes on every partition. -/
theorem skewSpechtCharValue_eq_zero_of_not_le {inner outer : YoungDiagram} (h : ¬ inner ≤ outer)
    (ρ : (outer.card - inner.card).Partition) :
    skewSpechtCharValue inner outer ρ = 0 := by
  obtain ⟨σ, hσ⟩ := exists_perm_partition_parts_eq ρ
  rw [skewSpechtCharValue_eq_skewSpechtChar ρ hσ, skewSpechtChar_eq_zero_of_not_le h]

/-! ### Skew class functions over arbitrary commutative rings -/

/-- The **skew Specht class function** in $\mathrm{CF}_R(S_{|\mathrm{outer}| - |\mathrm{inner}|})$
over any commutative ring `R`, obtained by scalar-extending the integer class function of
`skewSpechtModuleℚ inner outer`. -/
noncomputable def skewSpechtClassFunction (R : Type*) [CommRing R]
    (inner outer : YoungDiagram) :
    TauCeti.ClassFunction R (Equiv.Perm (Fin (outer.card - inner.card))) :=
  TauCeti.ClassFunction.map (Int.castRingHom R)
    (FDRep.intClassFunction (skewSpechtModuleℚ inner outer))

/-- Definitional expansion of `YoungDiagram.skewSpechtClassFunction`. -/
theorem skewSpechtClassFunction_def (R : Type*) [CommRing R] (inner outer : YoungDiagram) :
    skewSpechtClassFunction R inner outer =
      TauCeti.ClassFunction.map (Int.castRingHom R)
        (FDRep.intClassFunction (skewSpechtModuleℚ inner outer)) :=
  (rfl)

/-- Evaluating `skewSpechtClassFunction R inner outer` at `σ` casts `skewSpechtChar inner outer σ`
into `R`. -/
@[simp, grind =]
theorem skewSpechtClassFunction_apply (R : Type*) [CommRing R] (inner outer : YoungDiagram)
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    (skewSpechtClassFunction R inner outer).1 σ = (skewSpechtChar inner outer σ : R) := by
  rw [skewSpechtClassFunction_def, TauCeti.ClassFunction.map_apply, FDRep.intClassFunction_apply,
    eq_intCast, ← skewSpechtChar_def]

/-- Scalar extension along a ring homomorphism `φ : R →+* S` carries
`skewSpechtClassFunction R inner outer` to `skewSpechtClassFunction S inner outer`. -/
@[simp]
theorem map_skewSpechtClassFunction {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (inner outer : YoungDiagram) :
    TauCeti.ClassFunction.map φ (skewSpechtClassFunction R inner outer) =
      skewSpechtClassFunction S inner outer := by
  ext σ
  simp

/-- Expansion of `skewSpechtClassFunction R inner outer` as a Littlewood–Richardson linear
combination of scalar-extended Specht class functions. -/
theorem skewSpechtClassFunction_eq_sum (R : Type*) [CommRing R] (inner outer : YoungDiagram) :
    skewSpechtClassFunction R inner outer =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (TauCeti.LRTableau inner outer (ofPartition ν)) •
          TauCeti.ClassFunction.map (Int.castRingHom R)
            (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν)) := by
  ext σ
  rw [skewSpechtClassFunction_apply, skewSpechtChar_eq_sum, Int.cast_sum, Submodule.coe_sum,
    Finset.sum_apply]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  simp [TauCeti.ClassFunction.map_apply, FDRep.intClassFunction_apply, ← TauCeti.spechtChar_def]

/-- Over $\mathbb{Q}$, `skewSpechtClassFunction ℚ inner outer` agrees with
`TauCeti.ClassFunction.ofFDRep (skewSpechtModuleℚ inner outer)`. -/
theorem skewSpechtClassFunction_rat_eq_ofFDRep (inner outer : YoungDiagram) :
    skewSpechtClassFunction ℚ inner outer =
      TauCeti.ClassFunction.ofFDRep (skewSpechtModuleℚ inner outer) := by
  ext σ
  simp [TauCeti.ClassFunction.ofFDRep_apply]

/-- Over $\mathbb{C}$, `skewSpechtClassFunction ℂ inner outer` agrees with
`TauCeti.ClassFunction.ofFDRep (skewSpechtModuleℂ inner outer)`. -/
theorem skewSpechtClassFunction_complex_eq_ofFDRep (inner outer : YoungDiagram) :
    skewSpechtClassFunction ℂ inner outer =
      TauCeti.ClassFunction.ofFDRep (skewSpechtModuleℂ inner outer) := by
  ext σ
  simp [TauCeti.ClassFunction.ofFDRep_apply]

/-! ### Frobenius characteristic of skew characters -/

private lemma map_intCast_spechtModule_eq_ofCharacter {n : ℕ} (ν : n.Partition) :
    TauCeti.ClassFunction.map (Int.castRingHom ℂ)
        (FDRep.intClassFunction (TauCeti.spechtModule (R := ℚ) ν)) =
      TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ ν).ρ := by
  ext σ
  rw [TauCeti.ClassFunction.map_apply, FDRep.intClassFunction_apply, eq_intCast,
    ← TauCeti.spechtChar_def, ← TauCeti.character_spechtModuleℂ_intCast,
    TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ]

private lemma skewSpechtClassFunction_complex_eq_sum_ofCharacter (inner outer : YoungDiagram) :
    skewSpechtClassFunction ℂ inner outer =
      ∑ ν : (outer.card - inner.card).Partition,
        Nat.card (TauCeti.LRTableau inner outer (ofPartition ν)) •
          TauCeti.ClassFunction.ofCharacter (TauCeti.spechtModuleℂ ν).ρ := by
  rw [skewSpechtClassFunction_eq_sum]
  exact Finset.sum_congr rfl fun ν _ ↦ by rw [map_intCast_spechtModule_eq_ofCharacter]

/-- **Finite-alphabet Frobenius characteristic of a skew character**: for every finite alphabet `X`
and all `inner outer : YoungDiagram`, `frobeniusCharacteristicPoly X` maps
`skewSpechtClassFunction ℂ inner outer` to the skew Schur polynomial in the variables `X`. -/
theorem frobeniusCharacteristicPoly_skewSpechtClassFunction (X : Type*) [Fintype X]
    (inner outer : YoungDiagram) :
    TauCeti.frobeniusCharacteristicPoly X (skewSpechtClassFunction ℂ inner outer) =
      MvPolynomial.rename (Fintype.equivFin X).symm
        (TauCeti.skewSchurPoly (Fintype.card X) ℂ inner outer) := by
  by_cases h : inner ≤ outer
  · rw [skewSpechtClassFunction_complex_eq_sum_ofCharacter, map_sum,
      TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly (R := ℂ) h (Fintype.card X),
      map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_nsmul, TauCeti.frobeniusCharacteristicPoly_spechtCharacter, Nat.cast_smul_eq_nsmul,
      map_nsmul, TauCeti.schurPoly_eq_rename (σ := Fin (Fintype.card X)),
      TauCeti.rename_diagramSchurPoly, ← TauCeti.schurPoly_eq_rename (σ := X)]
  · have hzero : skewSpechtClassFunction ℂ inner outer = 0 := by
      ext σ
      simp [skewSpechtChar_eq_zero_of_not_le h]
    rw [hzero, map_zero, TauCeti.skewSchurPoly_eq_zero_of_not_le h, map_zero]

/-- **Homogeneous stable Frobenius characteristic of a skew character**: unconditionally for all
`inner outer : YoungDiagram`, `stableFrobeniusCharacteristicHomogeneous` sends
`skewSpechtClassFunction ℂ inner outer` to `stableSkewSchur ℂ inner outer`. -/
@[simp, grind =]
theorem stableFrobeniusCharacteristicHomogeneous_skewSpechtClassFunction
    (inner outer : YoungDiagram) :
    TauCeti.stableFrobeniusCharacteristicHomogeneous (outer.card - inner.card)
        (skewSpechtClassFunction ℂ inner outer) =
      TauCeti.stableSkewSchur ℂ inner outer := by
  by_cases h : inner ≤ outer
  · rw [skewSpechtClassFunction_complex_eq_sum_ofCharacter, map_sum,
      TauCeti.stableSkewSchur_eq_sum_natCard_lrTableau_smul_stableSchur (R := ℂ) h]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [map_nsmul, TauCeti.stableFrobeniusCharacteristicHomogeneous_spechtCharacter,
      Nat.cast_smul_eq_nsmul]
  · have hzero : skewSpechtClassFunction ℂ inner outer = 0 := by
      ext σ
      simp [skewSpechtChar_eq_zero_of_not_le h]
    rw [hzero, map_zero, TauCeti.stableSkewSchur_eq_zero_of_not_le h]

/-- **Graded stable Frobenius characteristic of a skew character** in `SymmetricFunction ℂ`. -/
@[simp, grind =]
theorem stableFrobeniusCharacteristic_skewSpechtClassFunction (inner outer : YoungDiagram) :
    PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic
        (outer.card - inner.card) (skewSpechtClassFunction ℂ inner outer) =
      DirectSum.of (fun m ↦ TauCeti.stableSymmetricSubmodule ℂ m) (outer.card - inner.card)
        (TauCeti.stableSkewSchur ℂ inner outer) := by
  rw [PaperLib.RepresentationTheory.Symmetric.stableFrobeniusCharacteristic_apply,
    stableFrobeniusCharacteristicHomogeneous_skewSpechtClassFunction]

/-! ### Combinatorial degree formula and skew Specht module dimensions -/

private noncomputable def stdWeight (m : ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun _ ↦ 1

private lemma stdWeight_apply {m : ℕ} (k : Fin m) : stdWeight m k = 1 := by
  simp [stdWeight]

private noncomputable def skewStandardOfBoundedStdWeight {inner outer : YoungDiagram}
    (h : inner ≤ outer) (S : TauCeti.BoundedSkewSSYT (outer.card - inner.card) inner outer)
    (hw : S.weight = stdWeight (outer.card - inner.card)) :
    TauCeti.SkewStandardYoungTableau inner outer := by
  let f : ↥(outer.cells \ inner.cells) → Fin (outer.card - inner.card) :=
    fun c ↦ ⟨S.1 c.1.1 c.1.2, S.entry_lt c.2⟩
  have hcard : Fintype.card ↥(outer.cells \ inner.cells) =
      Fintype.card (Fin (outer.card - inner.card)) := by
    rw [Fintype.card_coe, Fintype.card_fin,
      Finset.card_sdiff_of_subset (cells_subset_iff.mpr h)]
  have hsurj : Function.Surjective f := fun k ↦ by
    have hk : 0 < S.weight k := by rw [hw, stdWeight_apply]; exact Nat.zero_lt_one
    obtain ⟨c, hc, hck⟩ := (TauCeti.BoundedSkewSSYT.weight_pos_iff S k).mp hk
    exact ⟨⟨c, hc⟩, Fin.ext hck⟩
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, hcard⟩
  refine
    { le := h
      labeling := Equiv.ofBijective f hbij
      row_strict' := fun a b hi hj ↦ ?_
      col_strict' := fun a b hj hi ↦ ?_ }
  · have hle : f a ≤ f b := by
      change S.1 a.1.1 a.1.2 ≤ S.1 b.1.1 b.1.2
      rw [hi]
      exact S.1.row_weak hj (Finset.mem_sdiff.mp b.2).1
    have hne : f a ≠ f b := fun heq ↦ hj.ne (congrArg (fun c : ↥(outer.cells \ inner.cells) ↦
      c.1.2) (hbij.injective heq))
    exact lt_of_le_of_ne hle hne
  · change S.1 a.1.1 a.1.2 < S.1 b.1.1 b.1.2
    rw [hj]
    have ha : (a.1.1, b.1.2) ∉ inner := by
      rw [← hj]
      exact (Finset.mem_sdiff.mp a.2).2
    exact S.1.col_strict hi ha (Finset.mem_sdiff.mp b.2).1

private noncomputable def boundedStdWeightOfSkewStandard {inner outer : YoungDiagram}
    (T : TauCeti.SkewStandardYoungTableau inner outer) :
    {S : TauCeti.BoundedSkewSSYT (outer.card - inner.card) inner outer //
      S.weight = stdWeight (outer.card - inner.card)} :=
  ⟨⟨T.toSemistandard, fun i j hc ↦ by
      rw [TauCeti.SkewStandardYoungTableau.toSemistandard_apply T ⟨(i, j), hc⟩]
      exact (T ⟨(i, j), hc⟩).isLt⟩,
    Finsupp.ext fun k ↦ by
      rw [TauCeti.BoundedSkewSSYT.weight_apply,
        TauCeti.SkewStandardYoungTableau.content_toSemistandard, ite_eq_left k.isLt,
        stdWeight_apply]⟩

private noncomputable def boundedSkewSSYTStdWeightEquiv {inner outer : YoungDiagram}
    (h : inner ≤ outer) :
    {S : TauCeti.BoundedSkewSSYT (outer.card - inner.card) inner outer //
      S.weight = stdWeight (outer.card - inner.card)} ≃
      TauCeti.SkewStandardYoungTableau inner outer where
  toFun S := skewStandardOfBoundedStdWeight h S.1 S.2
  invFun := boundedStdWeightOfSkewStandard
  left_inv S := Subtype.ext <| TauCeti.BoundedSkewSSYT.ext fun i j hc ↦ by
    change (skewStandardOfBoundedStdWeight h S.1 S.2).toSemistandard i j = S.1.1 i j
    rw [TauCeti.SkewStandardYoungTableau.toSemistandard_apply _ ⟨(i, j), hc⟩]
    rfl
  right_inv T := TauCeti.SkewStandardYoungTableau.ext fun c ↦ Fin.ext <| by
    change T.toSemistandard c.1.1 c.1.2 = (T c).val
    exact TauCeti.SkewStandardYoungTableau.toSemistandard_apply T c

private lemma coeff_stdWeight_skewSchurPoly {inner outer : YoungDiagram} (h : inner ≤ outer) :
    (TauCeti.skewSchurPoly (outer.card - inner.card) ℤ inner outer).coeff
        (stdWeight (outer.card - inner.card)) =
      Fintype.card (TauCeti.SkewStandardYoungTableau inner outer) := by
  rw [TauCeti.coeff_skewSchurPoly, Nat.card_congr (boundedSkewSSYTStdWeightEquiv h),
    Nat.card_eq_fintype_card]

private lemma coeff_stdWeight_diagramSchurPoly {k : ℕ} {outer : YoungDiagram}
    (hk : outer.card = k) :
    (TauCeti.diagramSchurPoly k ℤ outer).coeff (stdWeight k) = TauCeti.standardCount outer := by
  subst hk
  have hbot : (TauCeti.skewSchurPoly (outer.card - (⊥ : YoungDiagram).card) ℤ ⊥ outer).coeff
      (stdWeight (outer.card - (⊥ : YoungDiagram).card)) =
      (TauCeti.diagramSchurPoly outer.card ℤ outer).coeff (stdWeight outer.card) := by
    change (TauCeti.skewSchurPoly outer.card ℤ ⊥ outer).coeff (stdWeight outer.card) = _
    rw [TauCeti.skewSchurPoly_bot]
  rw [← hbot, coeff_stdWeight_skewSchurPoly bot_le, TauCeti.standardCount_def,
    Fintype.card_congr (TauCeti.SkewStandardYoungTableau.botEquiv outer)]

private lemma coeff_stdWeight_schurPoly {m : ℕ} (ν : m.Partition) :
    (TauCeti.schurPoly (Fin m) ℤ ν).coeff (stdWeight m) = TauCeti.spechtChar ν 1 := by
  rw [TauCeti.schurPoly_eq_rename, TauCeti.rename_diagramSchurPoly,
    coeff_stdWeight_diagramSchurPoly (card_ofPartition ν), ← TauCeti.finrank_spechtModule,
    TauCeti.spechtChar_one]

/-- **Combinatorial degree formula for skew characters**: for *all* Young diagrams `inner` and
`outer`, $\chi^{\mathrm{outer}/\mathrm{inner}}(1) =
|\mathrm{SYT}(\mathrm{outer}/\mathrm{inner})|$. -/
theorem skewSpechtChar_one (inner outer : YoungDiagram) :
    skewSpechtChar inner outer 1 =
      Fintype.card (TauCeti.SkewStandardYoungTableau inner outer) := by
  by_cases h : inner ≤ outer
  · have hexp := congrArg (MvPolynomial.lcoeff ℤ (stdWeight (outer.card - inner.card)))
      (TauCeti.skewSchurPoly_eq_sum_natCard_lrTableau_smul_schurPoly
        (R := ℤ) h (outer.card - inner.card))
    rw [MvPolynomial.lcoeff_apply, coeff_stdWeight_skewSchurPoly h, map_sum] at hexp
    rw [hexp, skewSpechtChar_eq_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [Nat.cast_smul_eq_nsmul, map_nsmul, MvPolynomial.lcoeff_apply, coeff_stdWeight_schurPoly,
      nsmul_eq_mul]
  · have : IsEmpty (TauCeti.SkewStandardYoungTableau inner outer) := ⟨fun T ↦ h T.le⟩
    rw [skewSpechtChar_eq_zero_of_not_le h, Fintype.card_eq_zero, Nat.cast_zero]

/-- Dimension of `skewSpechtModuleℚ inner outer` over $\mathbb{Q}$ equals the number of standard
Young tableaux of skew shape `outer / inner`. -/
theorem finrank_skewSpechtModuleℚ (inner outer : YoungDiagram) :
    Module.finrank ℚ (skewSpechtModuleℚ inner outer) =
      Fintype.card (TauCeti.SkewStandardYoungTableau inner outer) := by
  refine Nat.cast_injective (R := ℤ) ?_
  rw [← FDRep.intCharacter_one, ← skewSpechtChar_def, skewSpechtChar_one]

/-- Dimension of `skewSpechtModuleℂ inner outer` over $\mathbb{C}$ equals the number of standard
Young tableaux of skew shape `outer / inner`. -/
theorem finrank_skewSpechtModuleℂ (inner outer : YoungDiagram) :
    Module.finrank ℂ (skewSpechtModuleℂ inner outer) =
      Fintype.card (TauCeti.SkewStandardYoungTableau inner outer) := by
  refine Nat.cast_injective (R := ℂ) ?_
  rw [← FDRep.char_one (skewSpechtModuleℂ inner outer), ← skewSpechtChar_cast_complex,
    skewSpechtChar_one, Int.cast_natCast]

/-! ### Diagonal, straight-shape, and `(2, 1) / (1)` specializations -/

private lemma sum_lr_self {k : ℕ} (μ : YoungDiagram) (hk : k = 0) (σ : Equiv.Perm (Fin k)) :
    ∑ ν : k.Partition,
        (Nat.card (TauCeti.LRTableau μ μ (ofPartition ν)) : ℤ) * TauCeti.spechtChar ν σ = 1 := by
  subst hk
  have huniv : (Finset.univ : Finset (0 : ℕ).Partition) = {Nat.Partition.indiscrete 0} := by
    ext ν
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim ν (Nat.Partition.indiscrete 0)
  have hbot : ofPartition (Nat.Partition.indiscrete 0) = ⊥ := by
    apply eq_bot_iff.mpr (le_of_forall_rowLen_le fun i ↦ ?_)
    simp [rowLen_ofPartition]
  rw [huniv, Finset.sum_singleton, hbot, TauCeti.natCard_lrTableau_bot_right, ite_eq_left rfl,
    Nat.cast_one, one_mul, TauCeti.spechtChar_indiscrete]

/-- On the empty skew shape `μ / μ`, `skewSpechtChar μ μ` equals `1` identically on $S_0$. -/
@[simp]
theorem skewSpechtChar_self (μ : YoungDiagram) (σ : Equiv.Perm (Fin (μ.card - μ.card))) :
    skewSpechtChar μ μ σ = 1 := by
  rw [skewSpechtChar_eq_sum]
  exact sum_lr_self μ (Nat.sub_self μ.card) σ

/-- For empty inner shape `⊥`, `skewSpechtChar ⊥ outer 1` equals `TauCeti.standardCount outer`. -/
theorem skewSpechtChar_bot_one (outer : YoungDiagram) :
    skewSpechtChar ⊥ outer 1 = TauCeti.standardCount outer := by
  rw [skewSpechtChar_one, TauCeti.standardCount_def]
  exact congrArg Nat.cast (Fintype.card_congr (TauCeti.SkewStandardYoungTableau.botEquiv outer))

private lemma card_ofPartition_sub_bot {k : ℕ} (lam : k.Partition) :
    (ofPartition lam).card - (⊥ : YoungDiagram).card = k := by
  have h0 : (⊥ : YoungDiagram).card = 0 := rfl
  rw [h0, Nat.sub_zero, card_ofPartition]

private lemma skewSpechtCharValue_bot_aux {k m : ℕ} (hm : m = k) (lam ρ : k.Partition) :
    ∑ ν : m.Partition,
        (Nat.card (TauCeti.LRTableau ⊥ (ofPartition lam) (ofPartition ν)) : ℤ) *
          TauCeti.spechtCharValue ν (Equiv.cast (congrArg Nat.Partition hm.symm) ρ) =
      TauCeti.spechtCharValue lam ρ := by
  subst hm
  simp only [Equiv.cast_refl, Equiv.refl_apply, TauCeti.natCard_lrTableau_bot_left,
    ofPartition_injective.eq_iff]
  rw [Finset.sum_eq_single lam]
  · simp
  · intro ν _ hν
    simp [Ne.symm hν]
  · intro hmem
    exact absurd (Finset.mem_univ lam) hmem

/-- For empty inner shape `⊥` and straight outer shape `ofPartition lam`, `skewSpechtCharValue`
recovers `TauCeti.spechtCharValue lam ρ`. -/
theorem skewSpechtCharValue_bot {k : ℕ} (lam ρ : k.Partition) :
    skewSpechtCharValue ⊥ (ofPartition lam)
        (Equiv.cast (congrArg Nat.Partition
          (by have h0 : (⊥ : YoungDiagram).card = 0 := rfl; simp [h0])) ρ) =
      TauCeti.spechtCharValue lam ρ := by
  rw [skewSpechtCharValue_eq_sum]
  exact skewSpechtCharValue_bot_aux (card_ofPartition_sub_bot lam) lam ρ

private lemma card_singletonSecondRow_one_sub_ones_one :
    (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)).card -
      (ofPartition (TauCeti.Nat.Partition.ones 1)).card = 2 := by
  simp

private lemma skewSpechtChar_eq_add_of_stableSkewSchur {inner outer : YoungDiagram}
    (hcard : outer.card - inner.card = 2)
    (hpoly : ∀ d, TauCeti.skewSchurPoly d ℂ inner outer =
      TauCeti.schurPoly (Fin d) ℂ (_root_.Nat.Partition.indiscrete 2) +
        TauCeti.schurPoly (Fin d) ℂ (TauCeti.Nat.Partition.ones 2))
    (σ : Equiv.Perm (Fin (outer.card - inner.card))) :
    skewSpechtChar inner outer σ =
      TauCeti.spechtChar (_root_.Nat.Partition.indiscrete 2) ((finCongr hcard).permCongr σ) +
        TauCeti.spechtChar (TauCeti.Nat.Partition.ones 2) ((finCongr hcard).permCongr σ) := by
  have haux : ∀ (m : ℕ) (hm : m = 2)
      (f : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin m)))
      (hf : ∀ d, TauCeti.frobeniusCharacteristicPoly (Fin d) f =
        TauCeti.schurPoly (Fin d) ℂ (_root_.Nat.Partition.indiscrete 2) +
          TauCeti.schurPoly (Fin d) ℂ (TauCeti.Nat.Partition.ones 2))
      (τ : Equiv.Perm (Fin m)),
      f.1 τ =
        (TauCeti.spechtChar (_root_.Nat.Partition.indiscrete 2) ((finCongr hm).permCongr τ) : ℂ) +
          (TauCeti.spechtChar (TauCeti.Nat.Partition.ones 2)
            ((finCongr hm).permCongr τ) : ℂ) := by
    rintro _ rfl f hf τ
    have hst : TauCeti.stableFrobeniusCharacteristicHomogeneous 2 f =
        TauCeti.stableSchur ℂ (_root_.Nat.Partition.indiscrete 2) +
          TauCeti.stableSchur ℂ (TauCeti.Nat.Partition.ones 2) :=
      TauCeti.stableSymmetricSubmodule_ext fun d ↦ Subtype.ext <| by
        rw [TauCeti.coe_stableSymmetricProj_stableFrobeniusCharacteristicHomogeneous, hf d,
          map_add, Submodule.coe_add, TauCeti.coe_stableSymmetricProj_stableSchur,
          TauCeti.coe_stableSymmetricProj_stableSchur]
    have hcf := congrArg (TauCeti.stableFrobeniusCharacteristicHomogeneous 2).symm hst
    rw [LinearEquiv.symm_apply_apply, map_add,
      TauCeti.stableFrobeniusCharacteristicHomogeneous_symm_stableSchur,
      TauCeti.stableFrobeniusCharacteristicHomogeneous_symm_stableSchur] at hcf
    have hev := congrArg (fun g : TauCeti.ClassFunction ℂ (Equiv.Perm (Fin 2)) ↦ g.1 τ) hcf
    simpa [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
      TauCeti.character_spechtModuleℂ_intCast] using hev
  refine Int.cast_injective (α := ℂ) ?_
  have heq := haux (outer.card - inner.card) hcard (skewSpechtClassFunction ℂ inner outer)
    (fun d ↦ by
      rw [frobeniusCharacteristicPoly_skewSpechtClassFunction]
      simpa using hpoly d) σ
  simpa [skewSpechtClassFunction_apply] using heq

/-- On the disconnected two-box skew shape `(2, 1) / (1)`, the degree
$\chi^{(2, 1)/(1)}(1)$ equals `2`. -/
theorem skewSpechtChar_ones_one_singletonSecondRow_one_one :
    skewSpechtChar (ofPartition (TauCeti.Nat.Partition.ones 1))
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1)) 1 = 2 := by
  have h1 : (finCongr card_singletonSecondRow_one_sub_ones_one).permCongr 1 = 1 := rfl
  rw [skewSpechtChar_eq_add_of_stableSkewSchur card_singletonSecondRow_one_sub_ones_one
    (fun d ↦ TauCeti.skewSchurPoly_ones_one_singletonSecondRow_one d ℂ) 1,
    h1, TauCeti.spechtChar_indiscrete, TauCeti.spechtChar_ones, map_one, Units.val_one]
  norm_num

/-- On `(2, 1) / (1)`, the skew character value at the transposition partition `(2)` vanishes
($1 + (-1) = 0$). -/
theorem skewSpechtCharValue_ones_one_singletonSecondRow_one_indiscrete_two :
    skewSpechtCharValue (ofPartition (TauCeti.Nat.Partition.ones 1))
        (ofPartition (TauCeti.Nat.Partition.singletonSecondRow 1))
        (Equiv.cast (congrArg Nat.Partition (by simp))
          (_root_.Nat.Partition.indiscrete 2)) = 0 := by
  let ρ := Equiv.cast (congrArg Nat.Partition card_singletonSecondRow_one_sub_ones_one.symm)
    (_root_.Nat.Partition.indiscrete 2)
  obtain ⟨σ, hσ⟩ := exists_perm_partition_parts_eq ρ
  rw [skewSpechtCharValue_eq_skewSpechtChar ρ hσ,
    skewSpechtChar_eq_add_of_stableSkewSchur card_singletonSecondRow_one_sub_ones_one
      (fun d ↦ TauCeti.skewSchurPoly_ones_one_singletonSecondRow_one d ℂ) σ]
  set τ : Equiv.Perm (Fin 2) :=
    (finCongr card_singletonSecondRow_one_sub_ones_one).permCongr σ
  have hτ : τ.partition.parts = (_root_.Nat.Partition.indiscrete 2).parts := by
    have hparts : τ.partition.parts = σ.partition.parts := by simp [τ]
    rw [hparts, hσ, TauCeti.parts_equivCast card_singletonSecondRow_one_sub_ones_one.symm]
  have hmk := mk_eq_partitionEquivConjClasses_of_parts_eq hτ
  rw [← TauCeti.spechtCharValue_eq_spechtChar _ (_root_.Nat.Partition.indiscrete 2) hmk,
    ← TauCeti.spechtCharValue_eq_spechtChar _ (_root_.Nat.Partition.indiscrete 2) hmk,
    TauCeti.spechtCharValue_indiscrete, TauCeti.spechtCharValue_ones,
    _root_.Nat.Partition.indiscrete_parts (by decide)]
  norm_num

end YoungDiagram
