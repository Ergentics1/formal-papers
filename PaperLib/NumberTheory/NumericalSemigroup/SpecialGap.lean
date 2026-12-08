module

public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
public import PaperLib.NumberTheory.NumericalSemigroup.Apery

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Intersections, Frobenius Insertion, Minimal Generator Erasure, Special Gaps, and Ratios

Poset operations and invariants for numerical semigroups `S : AddSubmonoid ℕ`
(`S.IsNumericalSemigroup`): intersections `S ⊓ T` and Frobenius insertion `S.insertFrobenius`;
minimal-generator erasure `S.eraseMinGen x` and its generator update formulas above `F(S)`;
special gaps `S.specialGaps`, `S.insertSpecialGap x`, and Apéry-set criteria for membership
(`ℕ` and `ℤ`), special gaps, Apéry-set updating, and minimal generators; multiplicity erasure
`S.eraseMultiplicity`, ratio `S.numericalRatio`, `S.eraseRatio`, inverse-pair identities, and
finiteness for fixed genus, Frobenius number, or `(m, F)`; and concrete witnesses.

## Main declarations

- `AddSubmonoid.isNumericalSemigroup_inf`, `AddSubmonoid.numericalFrobenius_inf`,
  `AddSubmonoid.numericalMultiplicity_inf`, `AddSubmonoid.insertFrobenius`,
  `AddSubmonoid.numericalGenus_insertFrobenius`,
  `AddSubmonoid.numericalFrobenius_insertFrobenius_lt`: intersections & Frobenius insertion.
- `AddSubmonoid.eraseMinGen`, `AddSubmonoid.isNumericalSemigroup_sdiff_singleton_iff`,
  `AddSubmonoid.insertFrobenius_eraseMinGen`, `AddSubmonoid.eraseMinGen_insertFrobenius`,
  `AddSubmonoid.minimalGenerators_eraseMinGen_of_eq_numericalMultiplicity`,
  `AddSubmonoid.minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity`: erasure & updates.
- `AddSubmonoid.specialGaps`, `AddSubmonoid.mem_specialGaps_iff_add`,
  `AddSubmonoid.finite_specialGaps`, `AddSubmonoid.insertSpecialGap`,
  `AddSubmonoid.mem_iff_aperySet_le`, `AddSubmonoid.int_mem_iff_aperySet_le`,
  `AddSubmonoid.mem_specialGaps_iff_aperySet`, `AddSubmonoid.aperySet_insertSpecialGap`,
  `AddSubmonoid.minimalGenerators_eq_aperySet_sdiff_add`: special gaps & Apéry criteria.
- `AddSubmonoid.eraseMultiplicity`, `AddSubmonoid.numericalRatio`, `AddSubmonoid.eraseRatio`,
  `AddSubmonoid.numericalRatio_eq_sInf_minimalGenerators`,
  `AddSubmonoid.eraseRatio_insertSpecialGap`, `AddSubmonoid.insertSpecialGap_eraseRatio`,
  `AddSubmonoid.insertSpecialGap_eraseMultiplicity`,
  `AddSubmonoid.finite_setOf_isNumericalSemigroup_numericalGenus`,
  `AddSubmonoid.finite_setOf_isNumericalSemigroup_numericalFrobenius`,
  `AddSubmonoid.finite_setOf_isNumericalSemigroup_numericalMultiplicity_numericalFrobenius`:
  ratios, inverse pairs, and finiteness.
-/

@[expose] public section

namespace AddSubmonoid

private lemma isNumericalSemigroup_of_superset {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hsub : (S : Set ℕ) ⊆ (T : Set ℕ)) : T.IsNumericalSemigroup :=
  let ⟨c, hc⟩ := (isNumericalSemigroup_iff_exists_bound S).mp hS
  (isNumericalSemigroup_iff_exists_bound T).mpr ⟨c, fun n hn ↦ hsub (hc n hn)⟩

private lemma numericalGenus_add_one_of_insert {S T : AddSubmonoid ℕ} (hT : T.IsNumericalSemigroup)
    {x : ℕ} (hxS : x ∉ S) (hcoe : (T : Set ℕ) = insert x (S : Set ℕ)) :
    T.numericalGenus + 1 = S.numericalGenus := by
  have hnot : x ∉ T.numericalGaps := by
    rw [mem_numericalGaps, ← SetLike.mem_coe, hcoe]; exact fun h ↦ h (Set.mem_insert _ _)
  have hgaps : S.numericalGaps = insert x T.numericalGaps := by
    ext y; simp only [mem_numericalGaps, Set.mem_insert_iff, ← SetLike.mem_coe, hcoe]
    exact ⟨fun hy ↦ by_cases (fun hyx : y = x ↦ Or.inl hyx)
        (fun hyx ↦ Or.inr fun h ↦ hy (h.resolve_left hyx)),
      fun h ↦ h.elim (fun heq ↦ heq ▸ hxS) fun hy hyS ↦ hy (Or.inr hyS)⟩
  rw [numericalGenus_def, numericalGenus_def, hgaps,
    Set.ncard_insert_of_notMem hnot hT.finite_numericalGaps]

section IntersectionAndInsertFrobenius

/-- The intersection `S ⊓ T` of two numerical semigroups is a numerical semigroup. -/
theorem isNumericalSemigroup_inf {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) : (S ⊓ T).IsNumericalSemigroup :=
  let ⟨c₁, hc₁⟩ := (isNumericalSemigroup_iff_exists_bound S).mp hS
  let ⟨c₂, hc₂⟩ := (isNumericalSemigroup_iff_exists_bound T).mp hT
  (isNumericalSemigroup_iff_exists_bound (S ⊓ T)).mpr ⟨max c₁ c₂, fun n hn ↦
    ⟨hc₁ n (le_trans (le_max_left _ _) hn), hc₂ n (le_trans (le_max_right _ _) hn)⟩⟩

/-- The conductor of `S ⊓ T` equals `max S.numericalConductor T.numericalConductor`. -/
theorem numericalConductor_inf {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) :
    (S ⊓ T).numericalConductor = max S.numericalConductor T.numericalConductor :=
  have hinf := isNumericalSemigroup_inf hS hT
  le_antisymm ((numericalConductor_le_iff hinf).mpr fun _ hn ↦
    ⟨mem_of_numericalConductor_le hS (le_trans (le_max_left _ _) hn),
      mem_of_numericalConductor_le hT (le_trans (le_max_right _ _) hn)⟩) (max_le
    ((numericalConductor_le_iff hS).mpr fun _ hn ↦ (mem_of_numericalConductor_le hinf hn).1)
    ((numericalConductor_le_iff hT).mpr fun _ hn ↦ (mem_of_numericalConductor_le hinf hn).2))

/-- The Frobenius number of `S ⊓ T` equals `max S.numericalFrobenius T.numericalFrobenius`. -/
theorem numericalFrobenius_inf {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) :
    (S ⊓ T).numericalFrobenius = max S.numericalFrobenius T.numericalFrobenius := by
  have h1 := numericalFrobenius_add_one (S ⊓ T); have h2 := numericalFrobenius_add_one S
  have h3 := numericalFrobenius_add_one T; have hc := numericalConductor_inf hS hT; omega

/-- The multiplicity of `S ⊓ T` is at least
`max S.numericalMultiplicity T.numericalMultiplicity`. -/
theorem max_numericalMultiplicity_le_numericalMultiplicity_inf {S T : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hT : T.IsNumericalSemigroup) :
    max S.numericalMultiplicity T.numericalMultiplicity ≤ (S ⊓ T).numericalMultiplicity :=
  have hinf := isNumericalSemigroup_inf hS hT
  max_le
    (numericalMultiplicity_le (numericalMultiplicity_mem hinf).1 (numericalMultiplicity_pos hinf))
    (numericalMultiplicity_le (numericalMultiplicity_mem hinf).2 (numericalMultiplicity_pos hinf))

/-- When two numerical semigroups share the same multiplicity, their intersection preserves it. -/
theorem numericalMultiplicity_inf {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hT : T.IsNumericalSemigroup) (hm : S.numericalMultiplicity = T.numericalMultiplicity) :
    (S ⊓ T).numericalMultiplicity = S.numericalMultiplicity :=
  le_antisymm (numericalMultiplicity_le
      ⟨numericalMultiplicity_mem hS, by rw [hm]; exact numericalMultiplicity_mem hT⟩
      (numericalMultiplicity_pos hS))
    (le_trans (le_max_left _ _) (max_numericalMultiplicity_le_numericalMultiplicity_inf hS hT))

/-- Frobenius insertion `S ∪ {F(S)}` for a proper numerical semigroup `S ≠ ⊤`, defaulting to `S`
when `S = ⊤` or `S` is not a numerical semigroup. -/
noncomputable def insertFrobenius (S : AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  @dite (AddSubmonoid ℕ) (S.IsNumericalSemigroup ∧ S ≠ ⊤) (Classical.propDecidable _)
    (fun h ↦
      { carrier := insert S.numericalFrobenius.toNat (S : Set ℕ)
        zero_mem' := Set.mem_insert_of_mem _ S.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          have hf_nonneg := numericalFrobenius_nonneg h.1 h.2
          have hf_pos : 0 < S.numericalFrobenius.toNat := Nat.pos_of_ne_zero fun h0 ↦
            numericalFrobenius_toNat_notMem h.1 h.2 (by rw [h0]; exact S.zero_mem)
          rcases ha with rfl | haS <;> rcases hb with rfl | hbS
          · exact Or.inr (mem_of_numericalFrobenius_lt h.1 (by omega))
          · exact if hb0 : b = 0 then Or.inl (by simp [hb0])
              else Or.inr (mem_of_numericalFrobenius_lt h.1 (by omega))
          · exact if ha0 : a = 0 then Or.inl (by simp [ha0])
              else Or.inr (mem_of_numericalFrobenius_lt h.1 (by omega))
          · exact Or.inr (S.add_mem haS hbS) })
    (fun _ ↦ S)

/-- Definitional carrier characterization of `AddSubmonoid.insertFrobenius`. -/
theorem insertFrobenius_def (S : AddSubmonoid ℕ) :
    (S.insertFrobenius : Set ℕ) =
      @ite (Set ℕ) (S.IsNumericalSemigroup ∧ S ≠ ⊤) (Classical.propDecidable _)
        (insert S.numericalFrobenius.toNat (S : Set ℕ)) (S : Set ℕ) := by
  by_cases h : S.IsNumericalSemigroup ∧ S ≠ ⊤ <;> simp [insertFrobenius, h]

/-- Underlying set of `S.insertFrobenius` for a proper numerical semigroup `S ≠ ⊤`. -/
theorem coe_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.insertFrobenius : Set ℕ) = insert S.numericalFrobenius.toNat (S : Set ℕ) := by
  simp [insertFrobenius, hS, hne]

/-- Membership characterization of `S.insertFrobenius` for a proper numerical semigroup `S ≠ ⊤`. -/
@[simp, grind =]
theorem mem_insertFrobenius_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {n : ℕ} : n ∈ S.insertFrobenius ↔ n = S.numericalFrobenius.toNat ∨ n ∈ S := by
  rw [← SetLike.mem_coe, coe_insertFrobenius hS hne, Set.mem_insert_iff, SetLike.mem_coe]

/-- Outside proper numerical semigroups, `insertFrobenius` is the identity. -/
theorem insertFrobenius_of_not {S : AddSubmonoid ℕ} (h : ¬ (S.IsNumericalSemigroup ∧ S ≠ ⊤)) :
    S.insertFrobenius = S := by simp [insertFrobenius, h]

/-- On `⊤ : AddSubmonoid ℕ`, `insertFrobenius` fixes `⊤`. -/
@[simp]
theorem insertFrobenius_top : (⊤ : AddSubmonoid ℕ).insertFrobenius = ⊤ :=
  insertFrobenius_of_not (by simp)

/-- Frobenius insertion preserves the numerical semigroup property. -/
theorem isNumericalSemigroup_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.insertFrobenius.IsNumericalSemigroup := by
  by_cases hne : S = ⊤
  · subst hne; simp
  · exact isNumericalSemigroup_of_superset hS fun _ hn ↦
      (mem_insertFrobenius_iff hS hne).mpr (Or.inr hn)

/-- Adjoining the Frobenius number of a proper numerical semigroup reduces the genus by one. -/
theorem numericalGenus_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.insertFrobenius.numericalGenus + 1 = S.numericalGenus :=
  numericalGenus_add_one_of_insert (isNumericalSemigroup_insertFrobenius hS)
    (numericalFrobenius_toNat_notMem hS hne) (coe_insertFrobenius hS hne)

/-- For a proper numerical semigroup `S ≠ ⊤`, `S.insertFrobenius.numericalFrobenius <
S.numericalFrobenius`. -/
theorem numericalFrobenius_insertFrobenius_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.insertFrobenius.numericalFrobenius < S.numericalFrobenius := by
  have hf_nonneg := numericalFrobenius_nonneg hS hne
  have hcond : S.insertFrobenius.numericalConductor ≤ S.numericalFrobenius.toNat :=
    (numericalConductor_le_iff (isNumericalSemigroup_insertFrobenius hS)).mpr fun k hk ↦ by
      rcases eq_or_lt_of_le hk with rfl | _
      · exact (mem_insertFrobenius_iff hS hne).mpr (Or.inl rfl)
      · exact (mem_insertFrobenius_iff hS hne).mpr (Or.inr (mem_of_numericalFrobenius_lt hS
          (by omega)))
  have h1 := numericalFrobenius_add_one S.insertFrobenius; omega

/-- For a proper numerical semigroup `S ≠ ⊤`, the adjoined Frobenius number is a minimal generator
of `S.insertFrobenius`. -/
theorem numericalFrobenius_toNat_mem_minimalGenerators_insertFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalFrobenius.toNat ∈ S.insertFrobenius.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨(mem_insertFrobenius_iff hS hne).mpr (Or.inl rfl),
    Nat.pos_of_ne_zero fun h0 ↦
      numericalFrobenius_toNat_notMem hS hne (by rw [h0]; exact S.zero_mem),
    fun a ha b hb _ _ hab ↦ ?_⟩
  rw [mem_insertFrobenius_iff hS hne] at ha hb
  have hmem := S.add_mem (ha.resolve_left (by omega)) (hb.resolve_left (by omega))
  rw [← hab] at hmem; exact numericalFrobenius_toNat_notMem hS hne hmem

/-- Frobenius insertion preserves multiplicity whenever `m(S) < F(S)`. -/
theorem numericalMultiplicity_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) (hm : (S.numericalMultiplicity : ℤ) < S.numericalFrobenius) :
    S.insertFrobenius.numericalMultiplicity = S.numericalMultiplicity := by
  have hS' := isNumericalSemigroup_insertFrobenius hS
  apply le_antisymm (numericalMultiplicity_le
    ((mem_insertFrobenius_iff hS hne).mpr (Or.inr (numericalMultiplicity_mem hS)))
    (numericalMultiplicity_pos hS))
  have hmem := numericalMultiplicity_mem hS'; rw [mem_insertFrobenius_iff hS hne] at hmem
  exact hmem.elim (fun _ ↦ by omega) fun hmemS ↦
    numericalMultiplicity_le hmemS (numericalMultiplicity_pos hS')

/-- When `F(S) < m(S)`, Frobenius insertion lowers the multiplicity to `F(S)`. -/
theorem numericalMultiplicity_insertFrobenius_of_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    (hm : S.numericalFrobenius < (S.numericalMultiplicity : ℤ)) :
    S.insertFrobenius.numericalMultiplicity = S.numericalFrobenius.toNat := by
  have hS' := isNumericalSemigroup_insertFrobenius hS
  have hf_nonneg := numericalFrobenius_nonneg hS hne
  have hf_pos : 0 < S.numericalFrobenius.toNat := Nat.pos_of_ne_zero fun h0 ↦
    numericalFrobenius_toNat_notMem hS hne (by rw [h0]; exact S.zero_mem)
  apply le_antisymm (numericalMultiplicity_le ((mem_insertFrobenius_iff hS hne).mpr (Or.inl rfl))
    hf_pos)
  have hmem := numericalMultiplicity_mem hS'; rw [mem_insertFrobenius_iff hS hne] at hmem
  exact hmem.elim (fun _ ↦ by omega) fun hmemS ↦ by
    have := numericalMultiplicity_le hmemS (numericalMultiplicity_pos hS'); omega

end IntersectionAndInsertFrobenius

section EraseMinGen

/-- Minimal-generator erasure `S \ {x}` when `x ∈ S.minimalGenerators`, defaulting to `S`
otherwise. -/
noncomputable def eraseMinGen (S : AddSubmonoid ℕ) (x : ℕ) : AddSubmonoid ℕ :=
  @dite (AddSubmonoid ℕ) (x ∈ S.minimalGenerators) (Classical.propDecidable _)
    (fun hx ↦
      { carrier := (S : Set ℕ) \ {x}
        zero_mem' := ⟨S.zero_mem, fun h0 ↦
          ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.1.ne' h0.symm⟩
        add_mem' := fun {a b} ha hb ↦ ⟨S.add_mem ha.1 hb.1, fun hab ↦ by
          rcases eq_or_ne a 0 with rfl | ha0
          · exact hb.2 (by simpa using hab)
          · rcases eq_or_ne b 0 with rfl | hb0
            · exact ha.2 (by simpa using hab)
            · exact ((isMinimalGenerator_iff S x).mp
                ((mem_minimalGenerators_iff S).mp hx)).2.2 a ha.1 b hb.1
                (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm⟩ })
    (fun _ ↦ S)

/-- Definitional carrier characterization of `AddSubmonoid.eraseMinGen`. -/
theorem eraseMinGen_def (S : AddSubmonoid ℕ) (x : ℕ) :
    (S.eraseMinGen x : Set ℕ) =
      @ite (Set ℕ) (x ∈ S.minimalGenerators) (Classical.propDecidable _)
        ((S : Set ℕ) \ {x}) (S : Set ℕ) := by
  by_cases hx : x ∈ S.minimalGenerators <;> simp [eraseMinGen, hx]; rfl

/-- Underlying set of `S.eraseMinGen x` when `x ∈ S.minimalGenerators`. -/
theorem coe_eraseMinGen {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S.minimalGenerators) :
    (S.eraseMinGen x : Set ℕ) = (S : Set ℕ) \ {x} := by simp [eraseMinGen, hx]; rfl

/-- Membership characterization of `S.eraseMinGen x` when `x ∈ S.minimalGenerators`. -/
@[simp, grind =]
theorem mem_eraseMinGen_iff {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S.minimalGenerators)
    {y : ℕ} :
    y ∈ S.eraseMinGen x ↔ y ∈ S ∧ y ≠ x := by
  rw [← SetLike.mem_coe, coe_eraseMinGen hx, Set.mem_sdiff, Set.mem_singleton_iff, SetLike.mem_coe]

/-- Outside `S.minimalGenerators`, `eraseMinGen` is the identity. -/
theorem eraseMinGen_of_notMem {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∉ S.minimalGenerators) :
    S.eraseMinGen x = S := by simp [eraseMinGen, hx]

/-- Removing `x ∈ S` from a numerical semigroup `S` leaves a numerical semigroup if and only if
`x` is a minimal generator of `S`. -/
theorem isNumericalSemigroup_sdiff_singleton_iff {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hxS : x ∈ S) :
    (∃ T : AddSubmonoid ℕ, T.IsNumericalSemigroup ∧ (T : Set ℕ) = (S : Set ℕ) \ {x}) ↔
      x ∈ S.minimalGenerators := by
  constructor
  · rintro ⟨T, -, hT⟩
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨hxS, Nat.pos_of_ne_zero fun h0 ↦ ?_, fun a haS b hbS hap hbpos hab ↦ ?_⟩
    · have h0T : (0 : ℕ) ∈ (T : Set ℕ) := T.zero_mem; rw [hT, h0] at h0T; exact h0T.2 rfl
    · have haT : a ∈ T := by
        rw [← SetLike.mem_coe, hT]; exact ⟨haS, fun h ↦ by rw [h] at hab; omega⟩
      have hbT : b ∈ T := by
        rw [← SetLike.mem_coe, hT]; exact ⟨hbS, fun h ↦ by rw [h] at hab; omega⟩
      have habT : x ∈ (T : Set ℕ) := by rw [hab]; exact T.add_mem haT hbT
      rw [hT] at habT; exact habT.2 rfl
  · intro hx; obtain ⟨c, hc⟩ := (isNumericalSemigroup_iff_exists_bound S).mp hS
    exact ⟨S.eraseMinGen x, (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨max c (x + 1), fun n hn ↦ (mem_eraseMinGen_iff hx).mpr ⟨hc n (by omega), by omega⟩⟩,
      coe_eraseMinGen hx⟩

/-- Minimal-generator erasure preserves the numerical semigroup property. -/
theorem isNumericalSemigroup_eraseMinGen {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (x : ℕ) : (S.eraseMinGen x).IsNumericalSemigroup := by
  by_cases hx : x ∈ S.minimalGenerators
  · obtain ⟨T, hT, hcoe⟩ :=
      (isNumericalSemigroup_sdiff_singleton_iff hS (minimalGenerators_subset S hx)).mpr hx
    rwa [show S.eraseMinGen x = T from SetLike.coe_injective (by rw [coe_eraseMinGen hx, hcoe])]
  · rwa [eraseMinGen_of_notMem hx]

/-- Erasing a minimal generator increases the genus by one. -/
theorem numericalGenus_eraseMinGen {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S.minimalGenerators) : (S.eraseMinGen x).numericalGenus = S.numericalGenus + 1 := by
  have hnot : x ∉ S.numericalGaps :=
    fun h ↦ ((mem_numericalGaps _).mp h) (minimalGenerators_subset S hx)
  have hgaps : (S.eraseMinGen x).numericalGaps = insert x S.numericalGaps := by
    ext y; simp only [mem_numericalGaps, mem_eraseMinGen_iff hx, Set.mem_insert_iff]; tauto
  rw [numericalGenus_def, numericalGenus_def, hgaps,
    Set.ncard_insert_of_notMem hnot hS.finite_numericalGaps]

/-- Erasing a minimal generator strictly above `F(S)` makes `x` the new Frobenius number. -/
theorem numericalFrobenius_eraseMinGen_of_gt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.minimalGenerators) (hgt : S.numericalFrobenius < (x : ℤ)) :
    (S.eraseMinGen x).numericalFrobenius = x :=
  (numericalFrobenius_eq_natCast_iff _ x).mpr
    ⟨fun hmem ↦ ((mem_eraseMinGen_iff hx).mp hmem).2 rfl,
      fun _ hk ↦ (mem_eraseMinGen_iff hx).mpr
        ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩⟩

/-- Erasing a minimal generator strictly below `F(S)` preserves the Frobenius number. -/
theorem numericalFrobenius_eraseMinGen_of_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.minimalGenerators) (hlt : (x : ℤ) < S.numericalFrobenius) :
    (S.eraseMinGen x).numericalFrobenius = S.numericalFrobenius := by
  have hne : S ≠ ⊤ := by rintro rfl; simp at hlt; omega
  have hnat : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
  rw [← hnat, numericalFrobenius_eq_natCast_iff]
  exact ⟨fun hmem ↦ numericalFrobenius_toNat_notMem hS hne ((mem_eraseMinGen_iff hx).mp hmem).1,
    fun _ hk ↦ (mem_eraseMinGen_iff hx).mpr ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩⟩

/-- Erasing any element other than `S.numericalMultiplicity` preserves the multiplicity. -/
theorem numericalMultiplicity_eraseMinGen_of_ne {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hne : x ≠ S.numericalMultiplicity) :
    (S.eraseMinGen x).numericalMultiplicity = S.numericalMultiplicity := by
  by_cases hx : x ∈ S.minimalGenerators
  · have hT := isNumericalSemigroup_eraseMinGen hS x
    exact le_antisymm (numericalMultiplicity_le
        ((mem_eraseMinGen_iff hx).mpr ⟨numericalMultiplicity_mem hS, hne.symm⟩)
        (numericalMultiplicity_pos hS))
      (numericalMultiplicity_le ((mem_eraseMinGen_iff hx).mp (numericalMultiplicity_mem hT)).1
        (numericalMultiplicity_pos hT))
  · rw [eraseMinGen_of_notMem hx]

/-- Erasing a minimal generator `x > F(S)` and then adjoining the Frobenius number recovers `S`. -/
theorem insertFrobenius_eraseMinGen {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S.minimalGenerators) (hgt : S.numericalFrobenius < (x : ℤ)) :
    (S.eraseMinGen x).insertFrobenius = S := by
  have hT := isNumericalSemigroup_eraseMinGen hS x
  have hne : S.eraseMinGen x ≠ ⊤ := fun htop ↦
    ((mem_eraseMinGen_iff hx).mp (htop.symm ▸ trivial)).2 rfl
  apply SetLike.coe_injective
  rw [coe_insertFrobenius hT hne, numericalFrobenius_eraseMinGen_of_gt hS hx hgt,
    Int.toNat_natCast, coe_eraseMinGen hx, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (minimalGenerators_subset S hx)]

/-- For `S ≠ ⊤`, erasing `F(S)` after Frobenius insertion recovers `S`. -/
theorem eraseMinGen_insertFrobenius {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.insertFrobenius.eraseMinGen S.numericalFrobenius.toNat = S := by
  have hx := numericalFrobenius_toNat_mem_minimalGenerators_insertFrobenius hS hne
  apply SetLike.coe_injective
  rw [coe_eraseMinGen hx, coe_insertFrobenius hS hne,
    Set.insert_sdiff_self_of_notMem (numericalFrobenius_toNat_notMem hS hne)]

/-- If `x ∈ S.minimalGenerators` satisfies `x > F(S)` and `x = m(S)`, then the minimal
generators of `S \ {x}` are `Set.Icc (x + 1) (2 * x + 1)`. -/
theorem minimalGenerators_eraseMinGen_of_eq_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hgt : S.numericalFrobenius < (x : ℤ)) (heq : x = S.numericalMultiplicity) :
    (S.eraseMinGen x).minimalGenerators = Set.Icc (x + 1) (2 * x + 1) := by
  have hpos_ge : ∀ y ∈ S.eraseMinGen x, 0 < y → x + 1 ≤ y := fun y hy hypos ↦ by
    rw [mem_eraseMinGen_iff hx] at hy; have := numericalMultiplicity_le hy.1 hypos; omega
  ext n; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_eraseMinGen_iff hx, Set.mem_Icc]
  constructor
  · rintro ⟨⟨hnS, hnx⟩, hnpos, hmin⟩
    refine ⟨hpos_ge n ((mem_eraseMinGen_iff hx).mpr ⟨hnS, hnx⟩) hnpos, ?_⟩
    by_contra! hbig
    exact hmin (x + 1) ((mem_eraseMinGen_iff hx).mpr
        ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩) (n - (x + 1))
      ((mem_eraseMinGen_iff hx).mpr ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩)
      (by omega) (by omega) (by omega)
  · rintro ⟨hlo, hhi⟩; refine ⟨⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩, by omega,
      fun a ha b hb hap hbpos _ ↦ ?_⟩
    have := hpos_ge a ha hap; have := hpos_ge b hb hbpos; omega

private lemma exists_minGen_sdiff_of_not_dvd {S : AddSubmonoid ℕ} {a : ℕ} (ha : a ∈ S)
    (hapos : 0 < a) (hdvd : ¬ S.numericalMultiplicity ∣ a) :
    ∃ y ∈ S.minimalGenerators \ {S.numericalMultiplicity}, y ≤ a ∧ a - y ∈ S := by
  induction a using Nat.strong_induction_on with
  | ind a ih =>
    by_cases hmin : a ∈ S.minimalGenerators
    · exact ⟨a, ⟨hmin, fun heq ↦ hdvd (heq ▸ dvd_rfl)⟩, le_rfl, by simp [S.zero_mem]⟩
    · rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hmin; push Not at hmin
      obtain ⟨u, huS, v, hvS, hupos, hvpos, rfl⟩ := hmin ha hapos
      by_cases hu : S.numericalMultiplicity ∣ u
      · obtain ⟨y, hy, hyv, hyS⟩ := ih v (by omega) hvS hvpos (fun hv ↦ hdvd (dvd_add hu hv))
        exact ⟨y, hy, le_trans hyv (Nat.le_add_left _ _),
          (Nat.add_sub_assoc hyv u).symm ▸ S.add_mem huS hyS⟩
      · obtain ⟨y, hy, hyu, hyS⟩ := ih u (by omega) huS hupos hu
        exact ⟨y, hy, le_trans hyu (Nat.le_add_right _ _),
          Nat.sub_add_comm hyu ▸ S.add_mem hyS hvS⟩

private lemma minimalGenerators_eraseMinGen_of_ne_cases {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hgt : S.numericalFrobenius < (x : ℤ)) (hne : x ≠ S.numericalMultiplicity) :
    (S.minimalGenerators \ {x} ⊆ (S.eraseMinGen x).minimalGenerators ∧
      (S.eraseMinGen x).minimalGenerators ⊆
        insert (x + S.numericalMultiplicity) (S.minimalGenerators \ {x})) ∧
      (x + S.numericalMultiplicity ∈ (S.eraseMinGen x).minimalGenerators ↔
        ¬ ∃ y ∈ S.minimalGenerators \ {x, S.numericalMultiplicity},
          y ≤ x + S.numericalMultiplicity ∧ x + S.numericalMultiplicity - y ∈ S) := by
  set m := S.numericalMultiplicity
  have hx' := (isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)
  have hm_mem := numericalMultiplicity_mem hS; have hm_pos := numericalMultiplicity_pos hS
  have hm_lt : m < x := lt_of_le_of_ne (numericalMultiplicity_le hx'.1 hx'.2.1) hne.symm
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro g ⟨hg, hgx⟩
    have hg' := (isMinimalGenerator_iff S g).mp ((mem_minimalGenerators_iff S).mp hg)
    rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨(mem_eraseMinGen_iff hx).mpr ⟨hg'.1, hgx⟩, hg'.2.1, fun a ha b hb hap hbpos hab ↦ ?_⟩
    rw [mem_eraseMinGen_iff hx] at ha hb; exact hg'.2.2 a ha.1 b hb.1 hap hbpos hab
  · intro z hz
    have hz' := (isMinimalGenerator_iff _ z).mp ((mem_minimalGenerators_iff _).mp hz)
    have hz_mem := (mem_eraseMinGen_iff hx).mp hz'.1
    by_cases hzG : z ∈ S.minimalGenerators
    · exact Or.inr ⟨hzG, hz_mem.2⟩
    · refine Or.inl ?_
      rw [mem_minimalGenerators_iff, isMinimalGenerator_iff] at hzG; push Not at hzG
      obtain ⟨a, haS, b, hbS, hapos, hbpos, rfl⟩ := hzG hz_mem.1 hz'.2.1
      have h_eq : a = x ∨ b = x := by
        by_contra hnot; push Not at hnot
        exact hz'.2.2 a ((mem_eraseMinGen_iff hx).mpr ⟨haS, hnot.1⟩)
          b ((mem_eraseMinGen_iff hx).mpr ⟨hbS, hnot.2⟩) hapos hbpos rfl
      have hkey : ∀ u v, u ∈ S → v ∈ S → 0 < u → 0 < v → a + b = u + v → u = x → a + b = x + m :=
        fun u v huS hvS _ hvpos huv hux ↦ by
          rcases eq_or_lt_of_le (numericalMultiplicity_le hvS hvpos) with rfl | hlt
          · omega
          · exfalso
            exact hz'.2.2 m ((mem_eraseMinGen_iff hx).mpr ⟨hm_mem, hne.symm⟩)
              (x + (v - m)) ((mem_eraseMinGen_iff hx).mpr
                ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩) hm_pos (by omega) (by omega)
      rcases h_eq with hax | hbx
      · exact hkey a b haS hbS hapos hbpos rfl hax
      · exact hkey b a hbS haS hbpos hapos (add_comm a b) hbx
  · constructor
    · rintro hmin ⟨y, ⟨hyG, hyne⟩, _, hyS⟩
      have hy' := (isMinimalGenerator_iff S y).mp ((mem_minimalGenerators_iff S).mp hyG)
      have hmin' := (isMinimalGenerator_iff _ _).mp ((mem_minimalGenerators_iff _).mp hmin)
      rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hyne
      have hb_pos : 0 < x + m - y := by
        by_contra! h0; exact hy'.2.2 x hx'.1 m hm_mem hx'.2.1 hm_pos (by omega)
      exact hmin'.2.2 y ((mem_eraseMinGen_iff hx).mpr ⟨hy'.1, hyne.1⟩)
        (x + m - y) ((mem_eraseMinGen_iff hx).mpr ⟨hyS, fun hbx ↦ hyne.2 (by omega)⟩)
        hy'.2.1 hb_pos (by omega)
    · intro hno; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
      refine ⟨(mem_eraseMinGen_iff hx).mpr ⟨S.add_mem hx'.1 hm_mem, by omega⟩, by omega,
        fun a ha b hb hapos hbpos hab ↦ ?_⟩
      rw [mem_eraseMinGen_iff hx] at ha hb
      have hndvd : ¬ m ∣ a := by
        rintro ⟨k, rfl⟩; rcases k with _ | _ | k
        · omega
        · simp only [zero_add, mul_one] at hab hb; exact hb.2 (by omega)
        · have hkS : m * (k + 1) ∈ S := by
            have := S.nsmul_mem hm_mem (k + 1); simpa [smul_eq_mul, mul_comm] using this
          have hxe : x = m * (k + 1) + b := by rw [mul_add, mul_one] at hab; omega
          exact hx'.2.2 (m * (k + 1)) hkS b hb.1 (Nat.mul_pos hm_pos (by omega)) hbpos hxe
      obtain ⟨y, ⟨hyG, hym⟩, hya, hyS⟩ := exists_minGen_sdiff_of_not_dvd ha.1 hapos hndvd
      have hyx : y ≠ x := by
        intro hxy; rw [hxy] at hyS
        rcases eq_or_lt_of_le (Nat.zero_le (a - x)) with h0 | hpos
        · exact ha.2 (by omega)
        · exact absurd (numericalMultiplicity_le hyS hpos) (by omega)
      refine hno ⟨y, ⟨hyG, ?_⟩, le_trans hya (by omega), ?_⟩
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]; exact ⟨hyx, hym⟩
      · exact (show (a - y) + b = x + m - y by omega) ▸ S.add_mem hyS hb.1

/-- Minimal-generator update formula when erasing `x ∈ S.minimalGenerators` with `x > F(S)` and
`x ≠ m(S)`, when an alternate minimal generator decomposes `x + m(S)`. -/
theorem minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity_of_exists {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hgt : S.numericalFrobenius < (x : ℤ)) (hne : x ≠ S.numericalMultiplicity)
    (hex : ∃ y ∈ S.minimalGenerators \ {x, S.numericalMultiplicity},
      y ≤ x + S.numericalMultiplicity ∧ x + S.numericalMultiplicity - y ∈ S) :
    (S.eraseMinGen x).minimalGenerators = S.minimalGenerators \ {x} := by
  have ⟨⟨hsub₁, hsub₂⟩, hiff⟩ := minimalGenerators_eraseMinGen_of_ne_cases hS hx hgt hne
  refine le_antisymm (fun z hz ↦ ?_) hsub₁
  rcases hsub₂ hz with rfl | hz'
  · exact absurd hz (hiff.not.mpr (not_not.mpr hex))
  · exact hz'

/-- Minimal-generator update formula when erasing `x ∈ S.minimalGenerators` with `x > F(S)` and
`x ≠ m(S)`, when no alternate minimal generator decomposes `x + m(S)`. -/
theorem minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity_of_not_exists
    {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hgt : S.numericalFrobenius < (x : ℤ)) (hne : x ≠ S.numericalMultiplicity)
    (hno : ¬ ∃ y ∈ S.minimalGenerators \ {x, S.numericalMultiplicity},
      y ≤ x + S.numericalMultiplicity ∧ x + S.numericalMultiplicity - y ∈ S) :
    (S.eraseMinGen x).minimalGenerators =
      insert (x + S.numericalMultiplicity) (S.minimalGenerators \ {x}) := by
  have ⟨⟨hsub₁, hsub₂⟩, hiff⟩ := minimalGenerators_eraseMinGen_of_ne_cases hS hx hgt hne
  exact le_antisymm hsub₂ fun z hz ↦ hz.elim (fun hzx ↦ hzx ▸ hiff.mpr hno) fun h ↦ hsub₁ h

/-- Combined minimal-generator update formula when erasing `x ∈ S.minimalGenerators` with
`x > F(S)` and `x ≠ m(S)`. -/
theorem minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hgt : S.numericalFrobenius < (x : ℤ)) (hne : x ≠ S.numericalMultiplicity) :
    (S.eraseMinGen x).minimalGenerators =
      @ite (Set ℕ)
        (∃ y ∈ S.minimalGenerators \ {x, S.numericalMultiplicity},
          y ≤ x + S.numericalMultiplicity ∧ x + S.numericalMultiplicity - y ∈ S)
        (Classical.propDecidable _) (S.minimalGenerators \ {x})
        (insert (x + S.numericalMultiplicity) (S.minimalGenerators \ {x})) := by
  by_cases hex : ∃ y ∈ S.minimalGenerators \ {x, S.numericalMultiplicity},
      y ≤ x + S.numericalMultiplicity ∧ x + S.numericalMultiplicity - y ∈ S
  · simp only [hex, ite_true]
    exact minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity_of_exists hS hx hgt hne hex
  · simp only [hex, ite_false]
    exact minimalGenerators_eraseMinGen_of_ne_numericalMultiplicity_of_not_exists hS hx hgt hne hex

end EraseMinGen

section SpecialGapsAndApery

/-- The set of special gaps of `S : AddSubmonoid ℕ`: gaps `x ∉ S` such that `insert x S` is the
carrier of a numerical semigroup. -/
def specialGaps (S : AddSubmonoid ℕ) : Set ℕ :=
  {x : ℕ | x ∉ S ∧ ∃ T : AddSubmonoid ℕ,
    T.IsNumericalSemigroup ∧ (T : Set ℕ) = insert x (S : Set ℕ)}

/-- Definitional unfolding of `AddSubmonoid.specialGaps`. -/
theorem specialGaps_def (S : AddSubmonoid ℕ) :
    S.specialGaps = {x : ℕ | x ∉ S ∧ ∃ T : AddSubmonoid ℕ,
      T.IsNumericalSemigroup ∧ (T : Set ℕ) = insert x (S : Set ℕ)} := rfl

/-- Membership characterization of `AddSubmonoid.specialGaps`. -/
@[simp, grind =]
theorem mem_specialGaps_iff {S : AddSubmonoid ℕ} {x : ℕ} :
    x ∈ S.specialGaps ↔ x ∉ S ∧ ∃ T : AddSubmonoid ℕ,
      T.IsNumericalSemigroup ∧ (T : Set ℕ) = insert x (S : Set ℕ) := Iff.rfl

/-- Additive characterization of special gaps: for a numerical semigroup `S`, `x ∈ S.specialGaps` if
and only if `x ∉ S`, `2 * x ∈ S`, and `x + s ∈ S` for every positive `s ∈ S`. -/
theorem mem_specialGaps_iff_add {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ S.specialGaps ↔ x ∉ S ∧ 2 * x ∈ S ∧ ∀ s ∈ S, 0 < s → x + s ∈ S := by
  rw [mem_specialGaps_iff]
  constructor
  · rintro ⟨hx, T, -, hT⟩
    have hx_pos : 0 < x := Nat.pos_of_ne_zero fun h0 ↦ hx (by rw [h0]; exact S.zero_mem)
    have hxT : x ∈ T := by rw [← SetLike.mem_coe, hT]; exact Set.mem_insert _ _
    refine ⟨hx, ?_, fun s hs _ ↦ ?_⟩
    · have h2 : 2 * x ∈ (T : Set ℕ) := by simpa [two_mul] using T.add_mem hxT hxT
      rw [hT] at h2; exact h2.resolve_left (by omega)
    · have hsT : s ∈ T := by rw [← SetLike.mem_coe, hT]; exact Set.mem_insert_of_mem _ hs
      have hxs : x + s ∈ (T : Set ℕ) := T.add_mem hxT hsT
      rw [hT] at hxs; exact hxs.resolve_left (by omega)
  · rintro ⟨hx, h2x, hadd⟩
    let T : AddSubmonoid ℕ :=
      { carrier := insert x (S : Set ℕ)
        zero_mem' := Set.mem_insert_of_mem _ S.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          rcases ha with hax | haS <;> rcases hb with hbx | hbS
          · rw [hax, hbx]; exact Or.inr (by simpa [two_mul] using h2x)
          · rcases eq_or_ne b 0 with rfl | hb0
            · exact Or.inl (by rw [hax, add_zero])
            · rw [hax]; exact Or.inr (hadd b hbS (Nat.pos_of_ne_zero hb0))
          · rcases eq_or_ne a 0 with rfl | ha0
            · exact Or.inl (by rw [hbx, zero_add])
            · rw [hbx, add_comm]; exact Or.inr (hadd a haS (Nat.pos_of_ne_zero ha0))
          · exact Or.inr (S.add_mem haS hbS) }
    exact ⟨hx, T, isNumericalSemigroup_of_superset hS (Set.subset_insert _ _), rfl⟩

/-- Every special gap of `S` is a gap of `S`. -/
theorem specialGaps_subset_numericalGaps (S : AddSubmonoid ℕ) :
    S.specialGaps ⊆ S.numericalGaps := fun _ h ↦ (mem_numericalGaps S).mpr h.1

/-- An additive submonoid that is not a numerical semigroup has no special gaps. -/
theorem specialGaps_eq_empty_of_not_isNumericalSemigroup {S : AddSubmonoid ℕ}
    (hS : ¬ S.IsNumericalSemigroup) : S.specialGaps = ∅ := by
  ext x; simp only [mem_specialGaps_iff, Set.mem_empty_iff_false, iff_false, not_and]
  rintro hx ⟨T, hT, hcoe⟩; apply hS; rw [isNumericalSemigroup_def]
  refine (hT.finite_numericalGaps.insert x).subset fun y hy ↦ ?_
  by_cases hyx : y = x
  · exact Or.inl hyx
  · refine Or.inr ((mem_numericalGaps T).mpr fun hyT ↦ ?_)
    have hy' : y ∈ (T : Set ℕ) := hyT; rw [hcoe] at hy'; exact hy (hy'.resolve_left hyx)

/-- The set of special gaps of any `S : AddSubmonoid ℕ` is finite. -/
theorem finite_specialGaps (S : AddSubmonoid ℕ) : S.specialGaps.Finite := by
  by_cases hS : S.IsNumericalSemigroup
  · exact hS.finite_numericalGaps.subset (specialGaps_subset_numericalGaps S)
  · rw [specialGaps_eq_empty_of_not_isNumericalSemigroup hS]; exact Set.finite_empty

/-- Special-gap insertion `S ∪ {x}` when `x ∈ S.specialGaps`, defaulting to `S` otherwise. -/
noncomputable def insertSpecialGap (S : AddSubmonoid ℕ) (x : ℕ) : AddSubmonoid ℕ :=
  @dite (AddSubmonoid ℕ) (x ∈ S.specialGaps) (Classical.propDecidable _)
    (fun hx ↦
      { carrier := insert x (S : Set ℕ)
        zero_mem' := Set.mem_insert_of_mem _ S.zero_mem
        add_mem' := fun {a b} ha hb ↦ by
          obtain ⟨T, -, hT⟩ := hx.2; rw [← hT] at ha hb ⊢; exact T.add_mem ha hb })
    (fun _ ↦ S)

/-- Definitional carrier characterization of `AddSubmonoid.insertSpecialGap`. -/
theorem insertSpecialGap_def (S : AddSubmonoid ℕ) (x : ℕ) :
    (S.insertSpecialGap x : Set ℕ) =
      @ite (Set ℕ) (x ∈ S.specialGaps) (Classical.propDecidable _)
        (insert x (S : Set ℕ)) (S : Set ℕ) := by
  by_cases hx : x ∈ S.specialGaps <;> simp [insertSpecialGap, hx]

/-- Underlying set of `S.insertSpecialGap x` when `x ∈ S.specialGaps`. -/
theorem coe_insertSpecialGap {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S.specialGaps) :
    (S.insertSpecialGap x : Set ℕ) = insert x (S : Set ℕ) := by simp [insertSpecialGap, hx]

/-- Membership characterization of `S.insertSpecialGap x` when `x ∈ S.specialGaps`. -/
@[simp, grind =]
theorem mem_insertSpecialGap_iff {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S.specialGaps) {y : ℕ} :
    y ∈ S.insertSpecialGap x ↔ y = x ∨ y ∈ S := by
  rw [← SetLike.mem_coe, coe_insertSpecialGap hx, Set.mem_insert_iff, SetLike.mem_coe]

/-- Outside `S.specialGaps`, `insertSpecialGap` is the identity. -/
theorem insertSpecialGap_of_notMem {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∉ S.specialGaps) :
    S.insertSpecialGap x = S := by simp [insertSpecialGap, hx]

/-- Special-gap insertion preserves the numerical semigroup property. -/
theorem isNumericalSemigroup_insertSpecialGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (x : ℕ) : (S.insertSpecialGap x).IsNumericalSemigroup := by
  by_cases hx : x ∈ S.specialGaps
  · obtain ⟨T, hT, hcoe⟩ := hx.2
    have hEq : S.insertSpecialGap x = T :=
      SetLike.coe_injective (by rw [coe_insertSpecialGap hx, hcoe])
    rwa [hEq]
  · rwa [insertSpecialGap_of_notMem hx]

/-- Adjoining a special gap decreases the genus by one. -/
theorem numericalGenus_insertSpecialGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.specialGaps) :
    (S.insertSpecialGap x).numericalGenus + 1 = S.numericalGenus :=
  numericalGenus_add_one_of_insert (isNumericalSemigroup_insertSpecialGap hS x)
    hx.1 (coe_insertSpecialGap hx)

/-- Adjoining a special gap strictly below `F(S)` preserves the Frobenius number. -/
theorem numericalFrobenius_insertSpecialGap_of_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.specialGaps)
    (hlt : (x : ℤ) < S.numericalFrobenius) :
    (S.insertSpecialGap x).numericalFrobenius = S.numericalFrobenius := by
  have hne : S ≠ ⊤ := by rintro rfl; simp at hlt; omega
  have hnat : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
    Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)
  rw [← hnat, numericalFrobenius_eq_natCast_iff]
  refine ⟨fun hmem ↦ ((mem_insertSpecialGap_iff hx).mp hmem).elim (fun _ ↦ by omega)
      (numericalFrobenius_toNat_notMem hS hne),
    fun _ hk ↦ (mem_insertSpecialGap_iff hx).mpr
      (Or.inr (mem_of_numericalFrobenius_lt hS (by omega)))⟩

/-- Adjoining a special gap strictly below `m(S)` lowers the multiplicity to `x`. -/
theorem numericalMultiplicity_insertSpecialGap_of_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.specialGaps)
    (hlt : x < S.numericalMultiplicity) : (S.insertSpecialGap x).numericalMultiplicity = x := by
  have hT := isNumericalSemigroup_insertSpecialGap hS x
  apply le_antisymm (numericalMultiplicity_le ((mem_insertSpecialGap_iff hx).mpr (Or.inl rfl))
    (Nat.pos_of_ne_zero fun h0 ↦ hx.1 (by rw [h0]; exact S.zero_mem)))
  have hmem := numericalMultiplicity_mem hT; rw [mem_insertSpecialGap_iff hx] at hmem
  exact hmem.elim (fun _ ↦ by omega) fun hmemS ↦ le_of_lt
    (lt_of_lt_of_le hlt (numericalMultiplicity_le hmemS (numericalMultiplicity_pos hT)))

/-- Adjoining a special gap strictly above `m(S)` preserves the multiplicity. -/
theorem numericalMultiplicity_insertSpecialGap_of_gt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.specialGaps)
    (hgt : S.numericalMultiplicity < x) :
    (S.insertSpecialGap x).numericalMultiplicity = S.numericalMultiplicity := by
  have hT := isNumericalSemigroup_insertSpecialGap hS x
  apply le_antisymm (numericalMultiplicity_le
    ((mem_insertSpecialGap_iff hx).mpr (Or.inr (numericalMultiplicity_mem hS)))
    (numericalMultiplicity_pos hS))
  have hmem := numericalMultiplicity_mem hT; rw [mem_insertSpecialGap_iff hx] at hmem
  exact hmem.elim (fun _ ↦ by omega) fun hmemS ↦
    numericalMultiplicity_le hmemS (numericalMultiplicity_pos hT)

/-- Apéry-set membership criterion on `ℕ`: for `n ∈ S` positive, `x ∈ S` if and only if
some `w ∈ S.aperySet n` satisfies `w ≡ x [MOD n]` and `w ≤ x`. -/
theorem mem_iff_aperySet_le {S : AddSubmonoid ℕ} {n : ℕ} (hn : n ∈ S) (hnpos : 0 < n) (x : ℕ) :
    x ∈ S ↔ ∃ w ∈ S.aperySet n, w ≡ x [MOD n] ∧ w ≤ x := by
  constructor
  · intro hx; obtain ⟨⟨q, w⟩, ⟨hw_ap, hxeq⟩, -⟩ := existsUnique_aperySet_decomp hn hnpos hx
    dsimp only at hw_ap hxeq; refine ⟨w, hw_ap, ?_, by omega⟩
    rw [hxeq, Nat.ModEq, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  · rintro ⟨w, hw_ap, hmod, hle⟩
    obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hmod
    have hqn : q • n ∈ S := S.nsmul_mem hn q
    rw [show x = w + q * n by rw [mul_comm]; omega]
    exact S.add_mem (aperySet_subset hw_ap) (by simpa [smul_eq_mul] using hqn)

/-- Functional Apéry-set membership criterion on `ℕ`: for a numerical semigroup `S` and positive
`n ∈ S`, `x ∈ S ↔ sInf {s ∈ S | s ≡ x % n [MOD n]} ≤ x`. -/
theorem mem_iff_sInf_modEq_le {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {n : ℕ}
    (hn : n ∈ S) (hnpos : 0 < n) (x : ℕ) :
    x ∈ S ↔ sInf {s ∈ S | s ≡ x % n [MOD n]} ≤ x := by
  refine ⟨fun hx ↦ Nat.sInf_le ⟨hx, (Nat.mod_modEq x n).symm⟩, fun hle ↦ ?_⟩
  let w := ((hS.aperySetEquivFin hn hnpos).symm ⟨x % n, Nat.mod_lt x hnpos⟩ : ℕ)
  have hw_ap := ((hS.aperySetEquivFin hn hnpos).symm ⟨x % n, Nat.mod_lt x hnpos⟩).2
  have hw_eq : w = sInf {s ∈ S | s ≡ x % n [MOD n]} :=
    IsNumericalSemigroup.aperySetEquivFin_symm_apply hS hn hnpos ⟨x % n, Nat.mod_lt x hnpos⟩
  have hw_mod : w ≡ x [MOD n] := by
    have hmod1 : w % n = (hS.aperySetEquivFin hn hnpos
        ((hS.aperySetEquivFin hn hnpos).symm ⟨x % n, Nat.mod_lt x hnpos⟩)).1 := rfl
    rw [Equiv.apply_symm_apply] at hmod1; exact hmod1
  exact (mem_iff_aperySet_le hn hnpos x).mpr ⟨w, hw_ap, hw_mod, hw_eq.symm ▸ hle⟩

/-- Apéry-set membership criterion on `ℤ`: for positive `n ∈ S`, an integer `x : ℤ` belongs to
`S` if and only if some `w ∈ S.aperySet n` satisfies `(w : ℤ) ≡ x [ZMOD n]` and `(w : ℤ) ≤ x`. -/
theorem int_mem_iff_aperySet_le {S : AddSubmonoid ℕ} {n : ℕ} (hn : n ∈ S) (hnpos : 0 < n)
    (x : ℤ) : (∃ s ∈ S, (s : ℤ) = x) ↔
      ∃ w ∈ S.aperySet n, (w : ℤ) ≡ x [ZMOD n] ∧ (w : ℤ) ≤ x := by
  constructor
  · rintro ⟨s, hs, rfl⟩; obtain ⟨w, hw_ap, hmod, hle⟩ := (mem_iff_aperySet_le hn hnpos s).mp hs
    exact ⟨w, hw_ap, Int.natCast_modEq_iff.mpr hmod, Int.ofNat_le.mpr hle⟩
  · rintro ⟨w, hw_ap, hmod, hle⟩
    have hx_nonneg : 0 ≤ x := le_trans (Int.natCast_nonneg w) hle
    have hmod' : w ≡ x.toNat [MOD n] := by
      rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg hx_nonneg]; exact hmod
    exact ⟨x.toNat, (mem_iff_aperySet_le hn hnpos x.toNat).mpr ⟨w, hw_ap, hmod', by omega⟩,
      Int.toNat_of_nonneg hx_nonneg⟩

/-- Apéry-set characterization of special gaps: for a numerical semigroup `S` and positive `n ∈ S`,
`x ∈ S.specialGaps` if and only if `x ∉ S`, `2 * x ∈ S`, `x + n ∈ S`, and `x + w ∈ S` for all
nonzero `w ∈ S.aperySet n`. -/
theorem mem_specialGaps_iff_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : n ∈ S) (hnpos : 0 < n) {x : ℕ} :
    x ∈ S.specialGaps ↔
      x ∉ S ∧ 2 * x ∈ S ∧ x + n ∈ S ∧ ∀ w ∈ S.aperySet n, w ≠ 0 → x + w ∈ S := by
  rw [mem_specialGaps_iff_add hS]; constructor
  · rintro ⟨hx, h2x, hadd⟩; exact ⟨hx, h2x, hadd n hn hnpos,
      fun w hw hw0 ↦ hadd w (aperySet_subset hw) (Nat.pos_of_ne_zero hw0)⟩
  · rintro ⟨hx, h2x, hxn, hap⟩; refine ⟨hx, h2x, fun s hs hspos ↦ ?_⟩
    obtain ⟨⟨q, w⟩, ⟨hw_ap, hseq⟩, -⟩ := existsUnique_aperySet_decomp hn hnpos hs
    dsimp only at hw_ap hseq; by_cases hw0 : w = 0
    · subst hw0
      have hq_pos : 1 ≤ q := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hseq; omega
      have hqn : (q - 1) • n ∈ S := S.nsmul_mem hn (q - 1)
      have hdecomp : x + s = (x + n) + (q - 1) * n := by
        rw [hseq, add_zero]
        have : q * n = n + (q - 1) * n := by
          conv_lhs => rw [← Nat.sub_add_cancel hq_pos, add_mul, one_mul, add_comm]
        omega
      rw [hdecomp]; exact S.add_mem hxn (by simpa [smul_eq_mul] using hqn)
    · have hqn : q • n ∈ S := S.nsmul_mem hn q
      rw [show x + s = (x + w) + q * n by omega]
      exact S.add_mem (hap w hw_ap hw0) (by simpa [smul_eq_mul] using hqn)

/-- Specialization of `mem_specialGaps_iff_aperySet` when `S.numericalFrobenius < x + n` (for
example when `n = S.numericalConductor`), where `x + n ∈ S` holds automatically. -/
theorem mem_specialGaps_iff_aperySet_of_lt {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : n ∈ S) (hnpos : 0 < n) {x : ℕ} (hF : S.numericalFrobenius < (x + n : ℤ)) :
    x ∈ S.specialGaps ↔ x ∉ S ∧ 2 * x ∈ S ∧ ∀ w ∈ S.aperySet n, w ≠ 0 → x + w ∈ S := by
  have hxn : x + n ∈ S := mem_of_numericalFrobenius_lt hS (by push_cast; exact hF)
  rw [mem_specialGaps_iff_aperySet hS hn hnpos]; simp [hxn]

/-- Apéry-set update formula under special-gap insertion: adjoining `x ∈ S.specialGaps` replaces
`sInf {s ∈ S | s ≡ x [MOD n]}` with `x` in `S.aperySet n`. -/
theorem aperySet_insertSpecialGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {n : ℕ} (hn : n ∈ S) (hnpos : 0 < n) {x : ℕ} (hx : x ∈ S.specialGaps) :
    (S.insertSpecialGap x).aperySet n =
      insert x (S.aperySet n \ {sInf {s ∈ S | s ≡ x [MOD n]}}) := by
  have hnT : n ∈ S.insertSpecialGap x := (mem_insertSpecialGap_iff hx).mpr (Or.inr hn)
  obtain ⟨w, ⟨hw_ap, hw_mod⟩, hw_uniq⟩ := existsUnique_aperySet_mem_modEq hS hn hnpos x
  have hmin_w : IsLeast {s ∈ S | s ≡ x [MOD n]} w := by
    have hm := (mem_aperySet_iff_isLeast hn hnpos).mp hw_ap
    exact ⟨⟨aperySet_subset hw_ap, hw_mod⟩,
      fun t ⟨htS, htmod⟩ ↦ hm.2 ⟨htS, htmod.trans hw_mod.symm⟩⟩
  have hx_lt_w : x < w := by
    by_contra! hle; exact hx.1 ((mem_iff_aperySet_le hn hnpos x).mpr ⟨w, hw_ap, hw_mod, hle⟩)
  rw [hmin_w.csInf_eq]; ext y; rw [mem_aperySet_iff_isLeast hnT hnpos]
  simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · intro hy_min; have hyT := hy_min.1.1; rw [mem_insertSpecialGap_iff hx] at hyT
    rcases hyT with rfl | hyS
    · exact Or.inl rfl
    · refine Or.inr ⟨(mem_aperySet_iff_isLeast hn hnpos).mpr ⟨⟨hyS, rfl⟩, fun t ⟨htS, htmod⟩ ↦
        hy_min.2 ⟨(mem_insertSpecialGap_iff hx).mpr (Or.inr htS), htmod⟩⟩, ?_⟩
      rintro rfl
      have hle := hy_min.2 ⟨(mem_insertSpecialGap_iff hx).mpr (Or.inl rfl), hw_mod.symm⟩; omega
  · rintro (rfl | ⟨hy_ap, hyw⟩)
    · refine ⟨⟨(mem_insertSpecialGap_iff hx).mpr (Or.inl rfl), rfl⟩, fun t ⟨htT, htmod⟩ ↦ ?_⟩
      rw [mem_insertSpecialGap_iff hx] at htT
      exact htT.elim (fun h ↦ h ▸ le_rfl) fun htS ↦
        le_of_lt (lt_of_lt_of_le hx_lt_w (hmin_w.2 ⟨htS, htmod⟩))
    · have hy_minS := (mem_aperySet_iff_isLeast hn hnpos).mp hy_ap
      refine ⟨⟨(mem_insertSpecialGap_iff hx).mpr (Or.inr (aperySet_subset hy_ap)), rfl⟩,
        fun t ⟨htT, htmod⟩ ↦ ?_⟩
      rw [mem_insertSpecialGap_iff hx] at htT
      exact htT.elim (fun h ↦ absurd (hw_uniq y ⟨hy_ap, h ▸ htmod.symm⟩) hyw)
        fun htS ↦ hy_minS.2 ⟨htS, htmod⟩

/-- Apéry-set minimal-generator criterion: for positive `n ∈ S`, setting
`B := (S.aperySet n \ {0}) ∪ {n}`, one has
`S.minimalGenerators = {x ∈ B | ∀ a ∈ B, ∀ b ∈ B, x ≠ a + b}`. -/
theorem minimalGenerators_eq_aperySet_sdiff_add {S : AddSubmonoid ℕ} {n : ℕ} (hn : n ∈ S)
    (hnpos : 0 < n) :
    let B : Set ℕ := (S.aperySet n \ {0}) ∪ {n}
    S.minimalGenerators = {x ∈ B | ∀ a ∈ B, ∀ b ∈ B, x ≠ a + b} := by
  intro B
  have hB_sub : B ⊆ (S : Set ℕ) :=
    Set.union_subset (fun _ h ↦ aperySet_subset h.1) (Set.singleton_subset_iff.mpr hn)
  have hB_pos : ∀ x ∈ B, 0 < x := by
    rintro x (⟨_, hx0⟩ | rfl)
    · exact Nat.pos_of_ne_zero hx0
    · exact hnpos
  have hclos : closure B = S := by
    refine le_antisymm (closure_le.mpr hB_sub) fun s hs ↦ ?_
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      rcases eq_or_ne s 0 with rfl | hs0
      · exact zero_mem _
      · by_cases hsap : s ∈ S.aperySet n
        · exact subset_closure (Or.inl ⟨hsap, hs0⟩)
        · rw [mem_aperySet_iff_sub] at hsap; push Not at hsap; obtain ⟨hle, hsubS⟩ := hsap hs
          simpa [Nat.sub_add_cancel hle] using add_mem
            (ih (s - n) (Nat.sub_lt_self hnpos hle) hsubS) (subset_closure (Or.inr rfl))
  ext x; simp only [Set.mem_ofPred_eq]; constructor
  · intro hx
    have hx' := (isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)
    exact ⟨minimalGenerators_subset_of_closure_eq hclos hx, fun a ha b hb ↦
      hx'.2.2 a (hB_sub ha) b (hB_sub hb) (hB_pos a ha) (hB_pos b hb)⟩
  · rintro ⟨hxB, hnd⟩; rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
    refine ⟨hB_sub hxB, hB_pos x hxB, fun u hu v hv hupos hvpos huv ↦ ?_⟩
    rcases hxB with ⟨hxap, _⟩ | rfl
    · have mk_ap : ∀ w₁ w₂ : ℕ, w₁ ∈ S → w₂ ∈ S → x = w₁ + w₂ → w₁ ∈ S.aperySet n :=
        fun w₁ w₂ hw₁ hw₂ heq ↦ mem_aperySet_iff_sub.mpr ⟨hw₁, fun hle hsub ↦
          (mem_aperySet_iff_sub.mp hxap).2 (by omega)
            ((show (w₁ - n) + w₂ = x - n by omega) ▸ S.add_mem hsub hw₂)⟩
      exact hnd u (Or.inl ⟨mk_ap u v hu hv huv, hupos.ne'⟩)
        v (Or.inl ⟨mk_ap v u hv hu (by omega), hvpos.ne'⟩) huv
    · exact hnd u (Or.inl ⟨mem_aperySet_iff_lt_or_sub.mpr ⟨hu, Or.inl (by omega)⟩, hupos.ne'⟩)
        v (Or.inl ⟨mem_aperySet_iff_lt_or_sub.mpr ⟨hv, Or.inl (by omega)⟩, hvpos.ne'⟩) huv

end SpecialGapsAndApery

section RatioAndFiniteness

/-- The multiplicity of any numerical semigroup belongs to its minimal generating set. -/
theorem numericalMultiplicity_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.numericalMultiplicity ∈ S.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS,
    fun a ha b hb hap hbpos _ ↦ ?_⟩
  have := numericalMultiplicity_le ha hap; have := numericalMultiplicity_le hb hbpos
  have := numericalMultiplicity_pos hS; omega

/-- Multiplicity erasure `S \ {m(S)}` of an additive submonoid `S ≤ ℕ` via `eraseMinGen`. -/
noncomputable def eraseMultiplicity (S : AddSubmonoid ℕ) : AddSubmonoid ℕ :=
  S.eraseMinGen S.numericalMultiplicity

/-- Definitional unfolding of `AddSubmonoid.eraseMultiplicity`. -/
theorem eraseMultiplicity_def (S : AddSubmonoid ℕ) :
    S.eraseMultiplicity = S.eraseMinGen S.numericalMultiplicity := rfl

/-- Underlying set of `S.eraseMultiplicity` for any numerical semigroup `S`. -/
theorem coe_eraseMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    (S.eraseMultiplicity : Set ℕ) = (S : Set ℕ) \ {S.numericalMultiplicity} :=
  coe_eraseMinGen (numericalMultiplicity_mem_minimalGenerators hS)

/-- Membership characterization of `S.eraseMultiplicity` for any numerical semigroup `S`. -/
@[simp, grind =]
theorem mem_eraseMultiplicity_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ} :
    x ∈ S.eraseMultiplicity ↔ x ∈ S ∧ x ≠ S.numericalMultiplicity :=
  mem_eraseMinGen_iff (numericalMultiplicity_mem_minimalGenerators hS)

/-- Multiplicity erasure preserves the numerical semigroup property. -/
theorem isNumericalSemigroup_eraseMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.eraseMultiplicity.IsNumericalSemigroup := isNumericalSemigroup_eraseMinGen hS _

/-- Multiplicity erasure increases the genus by one. -/
theorem numericalGenus_eraseMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.eraseMultiplicity.numericalGenus = S.numericalGenus + 1 :=
  numericalGenus_eraseMinGen hS (numericalMultiplicity_mem_minimalGenerators hS)

/-- The ratio `r(S) = min {s ∈ S | ¬ m(S) ∣ s}` of an additive submonoid `S ≤ ℕ` (`0` for `⊤`). -/
noncomputable def numericalRatio (S : AddSubmonoid ℕ) : ℕ :=
  sInf {s ∈ S | ¬ S.numericalMultiplicity ∣ s}

/-- Definitional unfolding of `AddSubmonoid.numericalRatio`. -/
theorem numericalRatio_def (S : AddSubmonoid ℕ) :
    S.numericalRatio = sInf {s ∈ S | ¬ S.numericalMultiplicity ∣ s} := rfl

/-- The full semigroup `⊤` has `numericalRatio = 0` since `m(⊤) = 1` divides every `s : ℕ`. -/
@[simp]
theorem numericalRatio_top : (⊤ : AddSubmonoid ℕ).numericalRatio = 0 := by
  rw [numericalRatio_def]; simp

private lemma exists_not_numericalMultiplicity_dvd {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : ∃ s ∈ S, ¬ S.numericalMultiplicity ∣ s := by
  have hm_ge : 2 ≤ S.numericalMultiplicity := by
    have hm_pos := numericalMultiplicity_pos hS; by_contra! hlt
    have h1 : (1 : ℕ) ∈ S := (by omega : S.numericalMultiplicity = 1) ▸ numericalMultiplicity_mem hS
    exact hne (eq_top_iff.mpr fun n _ ↦ by simpa using S.nsmul_mem h1 n)
  refine ⟨S.numericalConductor * S.numericalMultiplicity + 1,
    mem_of_numericalConductor_le hS (le_trans (Nat.le_mul_of_pos_right _ (by omega))
      (Nat.le_add_right _ _)), fun hdvd ↦ ?_⟩
  have := Nat.le_of_dvd (by omega)
    ((Nat.dvd_add_right (dvd_mul_left S.numericalMultiplicity _)).mp hdvd); omega

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalRatio ∈ S`. -/
theorem numericalRatio_mem {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalRatio ∈ S :=
  (Nat.sInf_mem (s := {s ∈ S | ¬ S.numericalMultiplicity ∣ s})
    (exists_not_numericalMultiplicity_dvd hS hne)).1

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalMultiplicity` does not divide
`S.numericalRatio`. -/
theorem not_numericalMultiplicity_dvd_numericalRatio {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : ¬ S.numericalMultiplicity ∣ S.numericalRatio :=
  (Nat.sInf_mem (s := {s ∈ S | ¬ S.numericalMultiplicity ∣ s})
    (exists_not_numericalMultiplicity_dvd hS hne)).2

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalMultiplicity < S.numericalRatio`. -/
theorem numericalMultiplicity_lt_numericalRatio {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : S.numericalMultiplicity < S.numericalRatio := by
  have hr_ndvd := not_numericalMultiplicity_dvd_numericalRatio hS hne
  have hr_pos : 0 < S.numericalRatio :=
    Nat.pos_of_ne_zero fun h0 ↦ hr_ndvd (by rw [h0]; exact dvd_zero _)
  exact lt_of_le_of_ne (numericalMultiplicity_le (numericalRatio_mem hS hne) hr_pos)
    fun heq ↦ hr_ndvd (heq ▸ dvd_rfl)

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalRatio` is a minimal generator of `S`. -/
theorem numericalRatio_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) : S.numericalRatio ∈ S.minimalGenerators := by
  have hr_ndvd := not_numericalMultiplicity_dvd_numericalRatio hS hne
  have hr_pos : 0 < S.numericalRatio :=
    Nat.pos_of_ne_zero fun h0 ↦ hr_ndvd (by rw [h0]; exact dvd_zero _)
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨numericalRatio_mem hS hne, hr_pos, fun a ha b hb _ _ hab ↦ ?_⟩
  have ha_dvd : S.numericalMultiplicity ∣ a := by_contra fun hnot ↦ by
    have hle : S.numericalRatio ≤ a :=
      Nat.sInf_le (s := {s ∈ S | ¬ S.numericalMultiplicity ∣ s}) ⟨ha, hnot⟩
    omega
  have hb_dvd : S.numericalMultiplicity ∣ b := by_contra fun hnot ↦ by
    have hle : S.numericalRatio ≤ b :=
      Nat.sInf_le (s := {s ∈ S | ¬ S.numericalMultiplicity ∣ s}) ⟨hb, hnot⟩
    omega
  exact hr_ndvd (by rw [hab]; exact dvd_add ha_dvd hb_dvd)

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalRatio` is the least minimal generator
different from `S.numericalMultiplicity`. -/
theorem numericalRatio_eq_sInf_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    S.numericalRatio = sInf (S.minimalGenerators \ {S.numericalMultiplicity}) := by
  have hr_in : S.numericalRatio ∈ S.minimalGenerators \ {S.numericalMultiplicity} :=
    ⟨numericalRatio_mem_minimalGenerators hS hne,
      (numericalMultiplicity_lt_numericalRatio hS hne).ne'⟩
  apply le_antisymm _ (Nat.sInf_le hr_in)
  refine le_csInf ⟨S.numericalRatio, hr_in⟩ fun g ⟨hg, hgne⟩ ↦ ?_
  have hg' := (isMinimalGenerator_iff S g).mp ((mem_minimalGenerators_iff S).mp hg)
  have hndvd : ¬ S.numericalMultiplicity ∣ g := by
    rintro ⟨k, rfl⟩; rcases k with _ | _ | k
    · exact hg'.2.1.ne' (by simp)
    · exact hgne (by simp)
    · have hkS : S.numericalMultiplicity * (k + 1) ∈ S := by
        have := S.nsmul_mem (numericalMultiplicity_mem hS) (k + 1)
        simpa [smul_eq_mul, mul_comm] using this
      exact hg'.2.2 S.numericalMultiplicity (numericalMultiplicity_mem hS)
        (S.numericalMultiplicity * (k + 1)) hkS (numericalMultiplicity_pos hS)
        (Nat.mul_pos (numericalMultiplicity_pos hS) (by omega))
        (by rw [mul_add, mul_one, add_comm])
  exact Nat.sInf_le ⟨hg'.1, hndvd⟩

/-- Ratio erasure `S \ {r(S)}` of an additive submonoid `S ≤ ℕ` via `eraseMinGen`. -/
noncomputable def eraseRatio (S : AddSubmonoid ℕ) : AddSubmonoid ℕ := S.eraseMinGen S.numericalRatio

/-- Definitional unfolding of `AddSubmonoid.eraseRatio`. -/
theorem eraseRatio_def (S : AddSubmonoid ℕ) : S.eraseRatio = S.eraseMinGen S.numericalRatio := rfl

/-- Underlying set of `S.eraseRatio` for a proper numerical semigroup `S ≠ ⊤`. -/
theorem coe_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.eraseRatio : Set ℕ) = (S : Set ℕ) \ {S.numericalRatio} :=
  coe_eraseMinGen (numericalRatio_mem_minimalGenerators hS hne)

/-- Membership characterization of `S.eraseRatio` for a proper numerical semigroup `S ≠ ⊤`. -/
@[simp, grind =]
theorem mem_eraseRatio_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤)
    {x : ℕ} : x ∈ S.eraseRatio ↔ x ∈ S ∧ x ≠ S.numericalRatio :=
  mem_eraseMinGen_iff (numericalRatio_mem_minimalGenerators hS hne)

/-- Ratio erasure preserves the numerical semigroup property. -/
theorem isNumericalSemigroup_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.eraseRatio.IsNumericalSemigroup := isNumericalSemigroup_eraseMinGen hS S.numericalRatio

/-- Ratio erasure preserves the multiplicity of a proper numerical semigroup `S ≠ ⊤`. -/
theorem numericalMultiplicity_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.eraseRatio.numericalMultiplicity = S.numericalMultiplicity :=
  numericalMultiplicity_eraseMinGen_of_ne hS (numericalMultiplicity_lt_numericalRatio hS hne).ne'

/-- Ratio erasure preserves the Frobenius number whenever `r(S) < F(S)`. -/
theorem numericalFrobenius_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) (hr : (S.numericalRatio : ℤ) < S.numericalFrobenius) :
    S.eraseRatio.numericalFrobenius = S.numericalFrobenius :=
  numericalFrobenius_eraseMinGen_of_lt hS (numericalRatio_mem_minimalGenerators hS hne) hr

/-- For any proper numerical semigroup `S ≠ ⊤`, erasing `r(S)` strictly increases the ratio. -/
theorem numericalRatio_lt_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.numericalRatio < S.eraseRatio.numericalRatio := by
  have hT := isNumericalSemigroup_eraseRatio hS
  have hneT : S.eraseRatio ≠ ⊤ := fun htop ↦
    ((mem_eraseRatio_iff hS hne).mp (htop.symm ▸ trivial)).2 rfl
  have hrT_mem := numericalRatio_mem hT hneT
  have hrT_ndvd : ¬ S.numericalMultiplicity ∣ S.eraseRatio.numericalRatio := by
    rw [← numericalMultiplicity_eraseRatio hS hne]
    exact not_numericalMultiplicity_dvd_numericalRatio hT hneT
  rw [mem_eraseRatio_iff hS hne] at hrT_mem
  exact lt_of_le_of_ne (Nat.sInf_le ⟨hrT_mem.1, hrT_ndvd⟩) hrT_mem.2.symm

/-- Adjoining a special gap `x` with `m(S) < x < r(S)` and then erasing `r(S ∪ {x})` recovers `S`.
-/
theorem eraseRatio_insertSpecialGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.specialGaps) (hm : S.numericalMultiplicity < x)
    (hr : x < S.numericalRatio) : (S.insertSpecialGap x).eraseRatio = S := by
  have hT := isNumericalSemigroup_insertSpecialGap hS x
  have hmT := numericalMultiplicity_insertSpecialGap_of_gt hS hx hm
  have hrT : (S.insertSpecialGap x).numericalRatio = x := by
    have hx_ndvd : ¬ S.numericalMultiplicity ∣ x := by
      rintro ⟨k, rfl⟩; rcases k with _ | k
      · exact hx.1 (by simp)
      · have hkm := S.nsmul_mem (numericalMultiplicity_mem hS) (k + 1)
        exact hx.1 (by simpa [smul_eq_mul, mul_comm] using hkm)
    apply le_antisymm
    · exact Nat.sInf_le ⟨(mem_insertSpecialGap_iff hx).mpr (Or.inl rfl), by rwa [hmT]⟩
    · refine le_csInf ⟨x, (mem_insertSpecialGap_iff hx).mpr (Or.inl rfl), by rwa [hmT]⟩ ?_
      rintro y ⟨hyT, hy_ndvd⟩; rw [mem_insertSpecialGap_iff hx] at hyT
      exact hyT.elim (fun h ↦ h ▸ le_rfl) fun hyS ↦ by
        rw [hmT] at hy_ndvd; exact le_of_lt (lt_of_lt_of_le hr (Nat.sInf_le ⟨hyS, hy_ndvd⟩))
  have hneT : S.insertSpecialGap x ≠ ⊤ := by
    intro htop; have hm1 : (S.insertSpecialGap x).numericalMultiplicity = 1 := by simp [htop]
    have h1S : (1 : ℕ) ∈ S :=
      (by omega : S.numericalMultiplicity = 1) ▸ numericalMultiplicity_mem hS
    have htopS : S = ⊤ := eq_top_iff.mpr fun n _ ↦ by simpa using S.nsmul_mem h1S n
    exact hx.1 (htopS.symm ▸ trivial)
  apply SetLike.coe_injective
  rw [coe_eraseRatio hT hneT, hrT, coe_insertSpecialGap hx, Set.insert_sdiff_self_of_notMem hx.1]

/-- Erasing `r(S)` and then adjoining `r(S)` as a special gap recovers `S` for `S ≠ ⊤`. -/
theorem insertSpecialGap_eraseRatio {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.eraseRatio.insertSpecialGap S.numericalRatio = S := by
  have hr_sg : S.numericalRatio ∈ S.eraseRatio.specialGaps := by
    refine ⟨((mem_eraseRatio_iff hS hne).not.mpr (by simp)), S, hS, ?_⟩
    rw [coe_eraseRatio hS hne, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (numericalRatio_mem hS hne)]
  apply SetLike.coe_injective
  rw [coe_insertSpecialGap hr_sg, coe_eraseRatio hS hne, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (numericalRatio_mem hS hne)]

/-- Adjoining a special gap `x < m(S)` and then erasing the multiplicity recovers `S`. -/
theorem eraseMultiplicity_insertSpecialGap {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.specialGaps) (hm : x < S.numericalMultiplicity) :
    (S.insertSpecialGap x).eraseMultiplicity = S := by
  have hT := isNumericalSemigroup_insertSpecialGap hS x
  apply SetLike.coe_injective
  rw [coe_eraseMultiplicity hT, numericalMultiplicity_insertSpecialGap_of_lt hS hx hm,
    coe_insertSpecialGap hx, Set.insert_sdiff_self_of_notMem hx.1]

/-- Erasing `m(S)` and then adjoining `m(S)` as a special gap recovers `S`. -/
theorem insertSpecialGap_eraseMultiplicity {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) :
    S.eraseMultiplicity.insertSpecialGap S.numericalMultiplicity = S := by
  have hm_sg : S.numericalMultiplicity ∈ S.eraseMultiplicity.specialGaps := by
    refine ⟨fun hmem ↦ ((mem_eraseMultiplicity_iff hS).mp hmem).2 rfl, S, hS, ?_⟩
    rw [coe_eraseMultiplicity hS, Set.insert_sdiff_singleton,
      Set.insert_eq_of_mem (numericalMultiplicity_mem hS)]
  apply SetLike.coe_injective
  rw [coe_insertSpecialGap hm_sg, coe_eraseMultiplicity hS, Set.insert_sdiff_singleton,
    Set.insert_eq_of_mem (numericalMultiplicity_mem hS)]

private lemma inj_numericalGaps :
    Function.Injective (fun S : AddSubmonoid ℕ ↦ S.numericalGaps) := by
  intro S T hST; apply SetLike.coe_injective; ext n
  simpa [mem_numericalGaps, not_iff_not] using congrArg (n ∈ ·) hST

/-- For every `g : ℕ`, there are only finitely many numerical semigroups of genus `g`. -/
theorem finite_setOf_isNumericalSemigroup_numericalGenus (g : ℕ) :
    {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalGenus = g}.Finite :=
  Set.Finite.of_finite_image ((Set.finite_lt_nat (2 * g)).powerset.subset <| by
    rintro _ ⟨S, ⟨hS, rfl⟩, rfl⟩ n hn
    exact lt_of_lt_of_le (numericalGaps_subset_Iio_numericalConductor hS hn)
      (numericalConductor_le_two_mul_numericalGenus hS)) inj_numericalGaps.injOn

/-- For every `F : ℤ`, there are only finitely many numerical semigroups with Frobenius number `F`.
-/
theorem finite_setOf_isNumericalSemigroup_numericalFrobenius (F : ℤ) :
    {S : AddSubmonoid ℕ | S.IsNumericalSemigroup ∧ S.numericalFrobenius = F}.Finite :=
  Set.Finite.of_finite_image ((Set.finite_lt_nat (F + 1).toNat).powerset.subset <| by
    rintro _ ⟨S, ⟨hS, hF⟩, rfl⟩ n hn
    have hlt := Set.mem_Iio.mp (numericalGaps_subset_Iio_numericalConductor hS hn)
    have h1 := numericalFrobenius_add_one S; exact Set.mem_Iio.mpr (by omega))
    inj_numericalGaps.injOn

/-- For every `m : ℕ` and `F : ℤ`, there are only finitely many numerical semigroups with
multiplicity `m` and Frobenius number `F`. -/
theorem finite_setOf_isNumericalSemigroup_numericalMultiplicity_numericalFrobenius
    (m : ℕ) (F : ℤ) :
    {S : AddSubmonoid ℕ |
      S.IsNumericalSemigroup ∧ S.numericalMultiplicity = m ∧ S.numericalFrobenius = F}.Finite :=
  (finite_setOf_isNumericalSemigroup_numericalFrobenius F).subset fun _ ⟨hS, _, hF⟩ ↦ ⟨hS, hF⟩

end RatioAndFiniteness

section Witnesses

private lemma mem_closure_of_ge {s : Set ℕ} {a c : ℕ} (ha : a ∈ s) (hapos : 0 < a)
    (hbase : ∀ k, c ≤ k → k < c + a → k ∈ closure s) {n : ℕ} (hn : c ≤ n) : n ∈ closure s := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases lt_or_ge k (c + a) with hk | hk
    · exact hbase k hn hk
    · simpa [Nat.sub_add_cancel (by omega : a ≤ k)] using
        add_mem (ih (k - a) (by omega) (by omega)) (subset_closure ha)

private lemma mem_closure_three_five_iff (n : ℕ) :
    n ∈ closure ({3, 5} : Set ℕ) ↔ n = 0 ∨ n = 3 ∨ n = 5 ∨ n = 6 ∨ 8 ≤ n := by
  constructor
  · intro hn; induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · rw [show (6 : ℕ) = 3 + 3 by decide]
      exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
    · refine mem_closure_of_ge (a := 3) (c := 8) (by simp) (by decide) (fun k hlo hhi ↦ ?_) hn
      interval_cases k
      · rw [show (8 : ℕ) = 3 + 5 by decide]
        exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
      · simpa using nsmul_mem (subset_closure (by simp : (3 : ℕ) ∈ ({3, 5} : Set ℕ))) 3
      · simpa using nsmul_mem (subset_closure (by simp : (5 : ℕ) ∈ ({3, 5} : Set ℕ))) 2

/-- Positive witness: `specialGaps (closure {3, 5}) = {7}`. -/
theorem specialGaps_closure_three_five : (closure ({3, 5} : Set ℕ)).specialGaps = {7} := by
  have hS := (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  ext x; rw [mem_specialGaps_iff_add hS, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, h2x, hadd⟩; have hx3 := hadd 3 (subset_closure (by simp)) (by decide)
    have hx5 := hadd 5 (subset_closure (by simp)) (by decide)
    rw [mem_closure_three_five_iff] at hx h2x hx3 hx5; omega
  · rintro rfl; refine ⟨?_, ?_, fun s hs _ ↦ ?_⟩ <;> rw [mem_closure_three_five_iff] at * <;> omega

private lemma mem_closure_four_five_six_seven_iff (n : ℕ) :
    n ∈ closure ({4, 5, 6, 7} : Set ℕ) ↔ n = 0 ∨ 4 ≤ n := by
  constructor
  · intro hn; induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | hn)
    · exact zero_mem _
    · refine mem_closure_of_ge (a := 4) (c := 4) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k <;> exact subset_closure (by simp)

/-- Positive witness: `specialGaps (closure {4, 5, 6, 7}) = {2, 3}`. -/
theorem specialGaps_closure_four_five_six_seven :
    (closure ({4, 5, 6, 7} : Set ℕ)).specialGaps = {2, 3} := by
  have hS : (closure ({4, 5, 6, 7} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨4, fun n hn ↦ (mem_closure_four_five_six_seven_iff n).mpr (.inr hn)⟩
  ext x; rw [mem_specialGaps_iff_add hS, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨hx, h2x, _⟩; rw [mem_closure_four_five_six_seven_iff] at hx h2x; omega
  · rintro (rfl | rfl) <;> refine ⟨?_, ?_, fun s hs _ ↦ ?_⟩ <;>
      rw [mem_closure_four_five_six_seven_iff] at * <;> omega

/-- Positive witness: `numericalRatio (closure {3, 5}) = 5`. -/
theorem numericalRatio_closure_three_five : (closure ({3, 5} : Set ℕ)).numericalRatio = 5 := by
  have hS := (isNumericalSemigroup_closure_pair_iff 3 5).mpr (by decide)
  have hm : (closure ({3, 5} : Set ℕ)).numericalMultiplicity = 3 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hmem := numericalMultiplicity_mem hS; have hpos := numericalMultiplicity_pos hS
    rw [mem_closure_three_five_iff] at hmem; omega
  have h5 : (5 : ℕ) ∈ closure ({3, 5} : Set ℕ) := subset_closure (by simp)
  refine le_antisymm (Nat.sInf_le ⟨h5, by rw [hm]; decide⟩)
    (le_csInf ⟨5, h5, by rw [hm]; decide⟩ fun s ⟨hs, hndvd⟩ ↦ ?_)
  rw [mem_closure_three_five_iff] at hs; rw [hm] at hndvd
  rcases hs with rfl | rfl | rfl | rfl | hs8
  · exact absurd (dvd_zero 3) hndvd
  · exact absurd dvd_rfl hndvd
  · exact le_rfl
  · exact absurd (by decide : 3 ∣ 6) hndvd
  · omega

/-- Negative non-numerical witness: `⟨2, 4⟩` is not a numerical semigroup and has no special gaps.
-/
example :
    ¬ (closure ({2, 4} : Set ℕ)).IsNumericalSemigroup ∧
      (closure ({2, 4} : Set ℕ)).specialGaps = ∅ :=
  let hnot := (isNumericalSemigroup_closure_pair_iff 2 4).not.mpr (by decide)
  ⟨hnot, specialGaps_eq_empty_of_not_isNumericalSemigroup hnot⟩

private lemma mem_closure_four_six_nine_eleven_iff (n : ℕ) :
    n ∈ closure ({4, 6, 9, 11} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 6 ∨ 8 ≤ n := by
  constructor
  · intro hn; induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · rintro (rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact subset_closure (by simp)
    · exact subset_closure (by simp)
    · refine mem_closure_of_ge (a := 4) (c := 8) (by simp) (by decide) (fun k _ _ ↦ ?_) hn
      interval_cases k
      · simpa using nsmul_mem (subset_closure (by simp : (4 : ℕ) ∈ ({4, 6, 9, 11} : Set ℕ))) 2
      · exact subset_closure (by simp)
      · rw [show (10 : ℕ) = 4 + 6 by decide]
        exact add_mem (subset_closure (by simp)) (subset_closure (by simp))
      · exact subset_closure (by simp)

/-- Separating witness showing `x + n ∈ S` cannot be dropped in `mem_specialGaps_iff_aperySet`:
for `S = ⟨4, 6, 9, 11⟩` and `n = 4`, `3 ∉ S`, `2 * 3 ∈ S`, and `3 + w ∈ S` for all nonzero
`w ∈ S.aperySet 4`, yet `3 + 4 = 7 ∉ S` so `3 ∉ S.specialGaps`. -/
example :
    let S := closure ({4, 6, 9, 11} : Set ℕ)
    S.IsNumericalSemigroup ∧ (4 : ℕ) ∈ S ∧ (3 : ℕ) ∉ S ∧ 2 * 3 ∈ S ∧
      (∀ w ∈ S.aperySet 4, w ≠ 0 → 3 + w ∈ S) ∧ (3 : ℕ) ∉ S.specialGaps := by
  intro S
  have hS : S.IsNumericalSemigroup := (isNumericalSemigroup_iff_exists_bound S).mpr
    ⟨8, fun n hn ↦ (mem_closure_four_six_nine_eleven_iff n).mpr (.inr (.inr (.inr hn)))⟩
  have h4 : (4 : ℕ) ∈ S := subset_closure (by simp)
  have h3not : (3 : ℕ) ∉ S := by rw [mem_closure_four_six_nine_eleven_iff]; omega
  have h6 : 2 * 3 ∈ S := by rw [mem_closure_four_six_nine_eleven_iff]; omega
  refine ⟨hS, h4, h3not, h6, fun w hw hw0 ↦ ?_, fun hsg ↦ ?_⟩
  · rcases mem_aperySet_iff_sub.mp hw with ⟨hwS, hsub⟩
    rw [mem_closure_four_six_nine_eleven_iff] at hwS ⊢
    rcases hwS with rfl | rfl | hw6
    · exact absurd rfl hw0
    · exact absurd (hsub le_rfl) (by simp [S.zero_mem])
    · omega
  · have h34 : 3 + 4 ∈ S := (mem_specialGaps_iff_add hS).mp hsg |>.2.2 4 h4 (by decide)
    rw [mem_closure_four_six_nine_eleven_iff] at h34; omega

end Witnesses

end AddSubmonoid
