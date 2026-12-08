module

public import PaperLib.NumberTheory.NumericalSemigroup.Apery
public import PaperLib.AlgebraicGeometry.Singularity.WeierstrassSemigroup
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Minimal Generators, Atom Deletion, and Maximal Embedding Dimension

This module develops atom deletion, Frobenius adjoining, over-semigroup finiteness, and maximal
embedding dimension (MED) theory for numerical semigroups in `AddSubmonoid ℕ`.

## Main declarations

- `AddSubmonoid.IsNumericalSemigroup.multiplicity_mem_minimalGenerators`:
  `m(S) ∈ S.minimalGenerators`.
- `AddSubmonoid.sdiffMinimalGenerator`,
  `AddSubmonoid.IsNumericalSemigroup.sdiff_singleton_iff_mem_minimalGenerators`,
  `AddSubmonoid.numericalGenus_sdiffMinimalGenerator`,
  `AddSubmonoid.numericalFrobenius_sdiffMinimalGenerator_of_lt`: single-atom deletion and its genus
  and Frobenius formulas.
- `AddSubmonoid.sdiffMinimalGeneratorPair`,
  `AddSubmonoid.IsNumericalSemigroup.sdiff_pair_succ_iff_subset_minimalGenerators`,
  `AddSubmonoid.numericalGenus_sdiffMinimalGeneratorPair`,
  `AddSubmonoid.numericalFrobenius_sdiffMinimalGeneratorPair_of_eq`,
  `AddSubmonoid.exists_isNumericalSemigroup_sdiff_pair_top_one`: consecutive-pair deletion, its
  invariants, and sharpness of `S ≠ ⊤` at `(⊤, 1)`.
- `AddSubmonoid.adjoinNumericalFrobenius`, `AddSubmonoid.adjoinNumericalFrobeniusPair`,
  `AddSubmonoid.lt_adjoinNumericalFrobeniusPair`,
  `AddSubmonoid.ncard_sdiff_adjoinNumericalFrobeniusPair`,
  `AddSubmonoid.numericalGenus_adjoinNumericalFrobeniusPair_lt`,
  `AddSubmonoid.numericalFrobenius_adjoinNumericalFrobeniusPair_lt`,
  `AddSubmonoid.IsNumericalSemigroup.finite_oversemigroupSet`: Frobenius adjoining and finiteness of
  over-semigroups.
- `AddSubmonoid.IsMaximalEmbeddingDimension`,
  `AddSubmonoid.isMaximalEmbeddingDimension_iff_aperySet_subset`,
  `AddSubmonoid.IsMaximalEmbeddingDimension.minimalGenerators_eq`,
  `AddSubmonoid.isMaximalEmbeddingDimension_iff_unshift`,
  `AddSubmonoid.IsMaximalEmbeddingDimension.medUnshift`: maximal embedding dimension and its Apéry
  and multiplicity-unshift characterizations.
- `AddSubmonoid.medShift`, `AddSubmonoid.isMaximalEmbeddingDimension_medShift`,
  `AddSubmonoid.numericalMultiplicity_medShift`, `AddSubmonoid.numericalFrobenius_medShift`,
  `AddSubmonoid.numericalGenus_medShift`, `AddSubmonoid.minimalGenerators_medShift`,
  `AddSubmonoid.medUnshift_medShift`,
  `AddSubmonoid.IsMaximalEmbeddingDimension.eq_medShift_medUnshift`: principal-ideal shift, its
  complete invariants, and surjectivity onto MED numerical semigroups.
-/

@[expose] public section

namespace AddSubmonoid

section AtomDeletion

private lemma one_notMem_of_ne_top {S : AddSubmonoid ℕ} (hne : S ≠ ⊤) : 1 ∉ S := fun h1 ↦
  hne (eq_top_iff.mpr fun n _ ↦ by simpa using S.nsmul_mem h1 n)

private lemma frobenius_toNat_cast {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : (S.numericalFrobenius.toNat : ℤ) = S.numericalFrobenius :=
  Int.toNat_of_nonneg (numericalFrobenius_nonneg hS hne)

private lemma frobenius_toNat_pos {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : 0 < S.numericalFrobenius.toNat :=
  Nat.pos_of_ne_zero fun h0 ↦ numericalFrobenius_toNat_notMem hS hne (h0 ▸ S.zero_mem)

private lemma ncard_aperySet {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {d : ℕ}
    (hd : d ∈ S) : (S.aperySet d).ncard = d := by
  rw [Set.ncard_eq_toFinset_card _ (hS.finite_aperySet (n := d)), hS.card_toFinset_aperySet hd]

/-- Every additive submonoid of `ℕ` containing a numerical semigroup is a numerical semigroup. -/
theorem IsNumericalSemigroup.of_le {S T : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hST : S ≤ T) : T.IsNumericalSemigroup :=
  (isNumericalSemigroup_def T).mpr
    (((isNumericalSemigroup_def S).mp hS).subset (Set.compl_subset_compl.mpr hST))

/-- The multiplicity `m(S)` of a numerical semigroup `S` is always a minimal generator of `S`. -/
theorem IsNumericalSemigroup.multiplicity_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : S.numericalMultiplicity ∈ S.minimalGenerators := by
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨numericalMultiplicity_mem hS, numericalMultiplicity_pos hS, fun a ha b hb hap hbpb _ ↦ ?_⟩
  have ha_le := numericalMultiplicity_le ha hap
  have hb_le := numericalMultiplicity_le hb hbpb
  have hm_pos := numericalMultiplicity_pos hS
  omega

/-- Every minimal generator of a numerical semigroup `S` is either `S.numericalMultiplicity` or a
nonzero element of `S.aperySet S.numericalMultiplicity`. -/
theorem minimalGenerators_subset_aperySet_union_numericalMultiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.minimalGenerators ⊆
      (S.aperySet S.numericalMultiplicity \ {0}) ∪ {S.numericalMultiplicity} := by
  intro a ha
  obtain ⟨haS, hapos, hand⟩ := (isMinimalGenerator_iff S a).mp ((mem_minimalGenerators_iff S).mp ha)
  rcases eq_or_lt_of_le (numericalMultiplicity_le haS hapos) with rfl | hlt
  · exact Or.inr rfl
  · refine Or.inl ⟨mem_aperySet_iff_sub.mpr ⟨haS, fun _ hsub ↦ ?_⟩, hapos.ne'⟩
    exact hand (a - S.numericalMultiplicity) hsub S.numericalMultiplicity
      (numericalMultiplicity_mem hS) (by omega) (numericalMultiplicity_pos hS) (by omega)

/-- The additive submonoid `(S : Set ℕ) \ {x}` obtained by deleting `x ∈ S.minimalGenerators`. -/
def sdiffMinimalGenerator (S : AddSubmonoid ℕ) (x : ℕ) (hx : x ∈ S.minimalGenerators) :
    AddSubmonoid ℕ where
  carrier := (S : Set ℕ) \ {x}
  zero_mem' := ⟨S.zero_mem, fun h0 ↦ S.zero_notMem_minimalGenerators (h0 ▸ hx)⟩
  add_mem' {a b} ha hb := ⟨S.add_mem ha.1 hb.1, fun hab ↦ by
    rw [Set.mem_singleton_iff] at hab
    rcases eq_or_ne a 0 with rfl | ha0
    · exact hb.2 (by simpa using hab)
    · rcases eq_or_ne b 0 with rfl | hb0
      · exact ha.2 (by simpa using hab)
      · exact ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.2
          a ha.1 b hb.1 (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm⟩

@[simp]
theorem coe_sdiffMinimalGenerator (S : AddSubmonoid ℕ) (x : ℕ) (hx : x ∈ S.minimalGenerators) :
    (S.sdiffMinimalGenerator x hx : Set ℕ) = (S : Set ℕ) \ {x} := rfl

@[simp, grind =]
theorem mem_sdiffMinimalGenerator_iff {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S.minimalGenerators)
    {n : ℕ} : n ∈ S.sdiffMinimalGenerator x hx ↔ n ∈ S ∧ n ≠ x := Iff.rfl

/-- Deleting a minimal generator from a numerical semigroup yields a numerical semigroup. -/
theorem IsNumericalSemigroup.sdiffMinimalGenerator {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators) :
    (S.sdiffMinimalGenerator x hx).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def, coe_sdiffMinimalGenerator]
  refine (((isNumericalSemigroup_def S).mp hS).union (Set.finite_singleton x)).subset fun n hn ↦ ?_
  exact if hnx : n = x then Or.inr hnx else Or.inl fun hnS ↦ hn ⟨hnS, hnx⟩

/-- **Single-atom deletion characterization**: for a numerical semigroup `S` and `x ∈ S`,
`(S : Set ℕ) \ {x}` is the carrier of a numerical semigroup iff `x ∈ S.minimalGenerators`. -/
theorem IsNumericalSemigroup.sdiff_singleton_iff_mem_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S) :
    (∃ T : AddSubmonoid ℕ, T.IsNumericalSemigroup ∧ (T : Set ℕ) = (S : Set ℕ) \ {x}) ↔
      x ∈ S.minimalGenerators := by
  refine ⟨?_, fun hmin ↦ ⟨S.sdiffMinimalGenerator x hmin, hS.sdiffMinimalGenerator hmin, rfl⟩⟩
  rintro ⟨T, _, hT⟩
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hmem : (0 : ℕ) ∈ (T : Set ℕ) := T.zero_mem
    rw [hT] at hmem; exact hmem.2 h0.symm
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨hx, Nat.pos_of_ne_zero hx0, fun a ha b hb _ _ hab ↦ ?_⟩
  have hmemT : ∀ u ∈ S, u < x → u ∈ T := fun u hu hlt ↦ by
    rw [← SetLike.mem_coe, hT, Set.mem_sdiff, Set.mem_singleton_iff]; exact ⟨hu, by omega⟩
  have hxT : x ∈ (T : Set ℕ) := hab ▸ T.add_mem (hmemT a ha (by omega)) (hmemT b hb (by omega))
  rw [hT] at hxT; exact hxT.2 rfl

/-- Deleting a minimal generator `x` increases the genus of a numerical semigroup by `1`. -/
theorem numericalGenus_sdiffMinimalGenerator {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S.minimalGenerators) :
    (S.sdiffMinimalGenerator x hx).numericalGenus = S.numericalGenus + 1 := by
  have hgaps : (S.sdiffMinimalGenerator x hx).numericalGaps = insert x S.numericalGaps := by
    ext n; simp only [mem_numericalGaps, mem_sdiffMinimalGenerator_iff, Set.mem_insert_iff]; tauto
  have hx_not : x ∉ S.numericalGaps := fun h ↦
    ((mem_numericalGaps S).mp h) (S.minimalGenerators_subset hx)
  rw [numericalGenus_def, numericalGenus_def, hgaps,
    Set.ncard_insert_of_notMem hx_not hS.finite_numericalGaps]

/-- When a minimal generator `x` exceeds `S.numericalFrobenius`, deleting `x` produces a numerical
semigroup with Frobenius number `x`. -/
theorem numericalFrobenius_sdiffMinimalGenerator_of_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hx : x ∈ S.minimalGenerators)
    (hFx : S.numericalFrobenius < x) :
    (S.sdiffMinimalGenerator x hx).numericalFrobenius = x :=
  (numericalFrobenius_eq_natCast_iff _ x).mpr ⟨by simp, fun k hk ↦
    (mem_sdiffMinimalGenerator_iff hx).mpr ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega⟩⟩

/-- The additive submonoid `(S : Set ℕ) \ {x, x + 1}` obtained by deleting a consecutive pair of
minimal generators `x, x + 1 ∈ S.minimalGenerators` from a proper submonoid `S ≠ ⊤`. -/
def sdiffMinimalGeneratorPair (S : AddSubmonoid ℕ) (x : ℕ) (hne : S ≠ ⊤)
    (hx : x ∈ S.minimalGenerators) (hx1 : x + 1 ∈ S.minimalGenerators) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) \ {x, x + 1}
  zero_mem' := ⟨S.zero_mem, by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨fun h0 ↦ S.zero_notMem_minimalGenerators (h0 ▸ hx), by omega⟩⟩
  add_mem' {a b} ha hb := by
    refine ⟨S.add_mem ha.1 hb.1, ?_⟩
    have ha' : a ≠ x ∧ a ≠ x + 1 := by simpa [not_or] using ha.2
    have hb' : b ≠ x ∧ b ≠ x + 1 := by simpa [not_or] using hb.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · rcases eq_or_ne a 0 with rfl | ha0
      · exact hb'.1 (by omega)
      · rcases eq_or_ne b 0 with rfl | hb0
        · exact ha'.1 (by omega)
        · exact ((isMinimalGenerator_iff S x).mp ((mem_minimalGenerators_iff S).mp hx)).2.2
            a ha.1 b hb.1 (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm
    · rcases eq_or_ne a 0 with rfl | ha0
      · exact hb'.2 (by omega)
      · rcases eq_or_ne b 0 with rfl | hb0
        · exact ha'.2 (by omega)
        · rcases eq_or_ne x 1 with rfl | _
          · exact one_notMem_of_ne_top hne ((show a = 1 by omega) ▸ ha.1)
          · exact ((isMinimalGenerator_iff S (x + 1)).mp
              ((mem_minimalGenerators_iff S).mp hx1)).2.2
              a ha.1 b hb.1 (Nat.pos_of_ne_zero ha0) (Nat.pos_of_ne_zero hb0) hab.symm

@[simp]
theorem coe_sdiffMinimalGeneratorPair (S : AddSubmonoid ℕ) (x : ℕ) (hne : S ≠ ⊤)
    (hx : x ∈ S.minimalGenerators) (hx1 : x + 1 ∈ S.minimalGenerators) :
    (S.sdiffMinimalGeneratorPair x hne hx hx1 : Set ℕ) = (S : Set ℕ) \ {x, x + 1} := rfl

@[simp, grind =]
theorem mem_sdiffMinimalGeneratorPair_iff {S : AddSubmonoid ℕ} {x : ℕ} (hne : S ≠ ⊤)
    (hx : x ∈ S.minimalGenerators) (hx1 : x + 1 ∈ S.minimalGenerators) {n : ℕ} :
    n ∈ S.sdiffMinimalGeneratorPair x hne hx hx1 ↔ n ∈ S ∧ n ≠ x ∧ n ≠ x + 1 := by
  change n ∈ (S : Set ℕ) \ {x, x + 1} ↔ _; simp [not_or]

/-- Deleting two consecutive minimal generators from a proper numerical semigroup yields a
numerical semigroup. -/
theorem IsNumericalSemigroup.sdiffMinimalGeneratorPair {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hne : S ≠ ⊤) (hx : x ∈ S.minimalGenerators)
    (hx1 : x + 1 ∈ S.minimalGenerators) :
    (S.sdiffMinimalGeneratorPair x hne hx hx1).IsNumericalSemigroup := by
  rw [isNumericalSemigroup_def, coe_sdiffMinimalGeneratorPair]
  refine (((isNumericalSemigroup_def S).mp hS).union
    ((Set.finite_singleton (x + 1)).insert x)).subset fun n hn ↦ ?_
  exact if hnx : n ∈ ({x, x + 1} : Set ℕ) then Or.inr hnx else Or.inl fun hnS ↦ hn ⟨hnS, hnx⟩

/-- **Consecutive-pair deletion characterization**: for `S ≠ ⊤` and `x, x + 1 ∈ S`,
`(S : Set ℕ) \ {x, x + 1}` is a numerical semigroup iff `x, x + 1 ∈ S.minimalGenerators`. -/
theorem IsNumericalSemigroup.sdiff_pair_succ_iff_subset_minimalGenerators {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) {x : ℕ} (hx : x ∈ S) (hx1 : x + 1 ∈ S) :
    (∃ T : AddSubmonoid ℕ, T.IsNumericalSemigroup ∧ (T : Set ℕ) = (S : Set ℕ) \ {x, x + 1}) ↔
      x ∈ S.minimalGenerators ∧ x + 1 ∈ S.minimalGenerators := by
  refine ⟨?_, fun ⟨hmx, hmx1⟩ ↦ ⟨S.sdiffMinimalGeneratorPair x hne hmx hmx1,
    hS.sdiffMinimalGeneratorPair hne hmx hmx1, rfl⟩⟩
  rintro ⟨T, _, hT⟩
  have h1not : 1 ∉ S := one_notMem_of_ne_top hne
  have hx0 : x ≠ 0 := fun h0 ↦ by
    have hmem : (0 : ℕ) ∈ (T : Set ℕ) := T.zero_mem
    rw [hT, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem.2 (Or.inl h0.symm)
  have hge2 : ∀ u ∈ S, 0 < u → 2 ≤ u := fun u hu _ ↦ by
    by_contra hlt; exact h1not ((show u = 1 by omega) ▸ hu)
  have hmemT : ∀ u ∈ S, u < x → u ∈ T := fun u hu hlt ↦ by
    rw [← SetLike.mem_coe, hT, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨hu, by omega⟩
  refine ⟨(mem_minimalGenerators_iff S).mpr ((isMinimalGenerator_iff S x).mpr
    ⟨hx, Nat.pos_of_ne_zero hx0, fun a ha b hb _ _ hab ↦ ?_⟩),
    (mem_minimalGenerators_iff S).mpr ((isMinimalGenerator_iff S (x + 1)).mpr
      ⟨hx1, Nat.succ_pos x, fun a ha b hb hapos hbpos hab ↦ ?_⟩)⟩
  · have hxT : x ∈ (T : Set ℕ) :=
      hab ▸ T.add_mem (hmemT a ha (by omega)) (hmemT b hb (by omega))
    exact (hT ▸ hxT).2 (Set.mem_insert x _)
  · have ha2 := hge2 a ha hapos
    have hb2 := hge2 b hb hbpos
    have hx1T : x + 1 ∈ (T : Set ℕ) :=
      hab ▸ T.add_mem (hmemT a ha (by omega)) (hmemT b hb (by omega))
    exact (hT ▸ hx1T).2 (Set.mem_insert_of_mem x rfl)

/-- **Sharpness of `S ≠ ⊤` in consecutive-pair deletion**: at `(S, x) = (⊤, 1)`,
`(⊤ : Set ℕ) \ {1, 2}` is the numerical semigroup `⟨3, 4, 5⟩`, while `2 ∉ ⊤.minimalGenerators`. -/
theorem exists_isNumericalSemigroup_sdiff_pair_top_one :
    (∃ T : AddSubmonoid ℕ,
        T.IsNumericalSemigroup ∧
          (T : Set ℕ) = ((⊤ : AddSubmonoid ℕ) : Set ℕ) \ {1, 1 + 1}) ∧
      ¬ (1 ∈ (⊤ : AddSubmonoid ℕ).minimalGenerators ∧
          1 + 1 ∈ (⊤ : AddSubmonoid ℕ).minimalGenerators) := by
  refine ⟨⟨closure ({3, 4, 5} : Set ℕ), (isNumericalSemigroup_iff_exists_bound _).mpr
    ⟨3, fun n hn ↦ (mem_closure_three_four_five_iff n).mpr (.inr hn)⟩, ?_⟩,
    by simp [minimalGenerators_top]⟩
  ext n
  simp only [SetLike.mem_coe, mem_closure_three_four_five_iff, Set.mem_sdiff, coe_top,
    Set.mem_univ, Set.mem_insert_iff, Set.mem_singleton_iff, true_and]
  omega

/-- Deleting two consecutive minimal generators `x, x + 1` increases the genus by `2`. -/
theorem numericalGenus_sdiffMinimalGeneratorPair {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hne : S ≠ ⊤) (hx : x ∈ S.minimalGenerators)
    (hx1 : x + 1 ∈ S.minimalGenerators) :
    (S.sdiffMinimalGeneratorPair x hne hx hx1).numericalGenus = S.numericalGenus + 2 := by
  have hgaps : (S.sdiffMinimalGeneratorPair x hne hx hx1).numericalGaps =
      insert x (insert (x + 1) S.numericalGaps) := by
    ext n; simp only [mem_numericalGaps, mem_sdiffMinimalGeneratorPair_iff, Set.mem_insert_iff]
    tauto
  have hx1_not : x + 1 ∉ S.numericalGaps := fun h ↦
    ((mem_numericalGaps S).mp h) (S.minimalGenerators_subset hx1)
  have hx_not : x ∉ insert (x + 1) S.numericalGaps := by
    simp only [Set.mem_insert_iff, mem_numericalGaps, not_or, not_not]
    exact ⟨by omega, S.minimalGenerators_subset hx⟩
  rw [numericalGenus_def, numericalGenus_def, hgaps,
    Set.ncard_insert_of_notMem hx_not (hS.finite_numericalGaps.insert _),
    Set.ncard_insert_of_notMem hx1_not hS.finite_numericalGaps]

/-- When `x = S.numericalFrobenius.toNat + 1` and `x, x + 1 ∈ S.minimalGenerators`, deleting
`{x, x + 1}` shifts the Frobenius number to `S.numericalFrobenius + 2`. -/
theorem numericalFrobenius_sdiffMinimalGeneratorPair_of_eq {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) {x : ℕ} (hne : S ≠ ⊤) (hx : x ∈ S.minimalGenerators)
    (hx1 : x + 1 ∈ S.minimalGenerators) (hx_eq : x = S.numericalFrobenius.toNat + 1) :
    (S.sdiffMinimalGeneratorPair x hne hx hx1).numericalFrobenius = S.numericalFrobenius + 2 := by
  have hcast := frobenius_toNat_cast hS hne
  have hval : ((x + 1 : ℕ) : ℤ) = S.numericalFrobenius + 2 := by omega
  rw [← hval, numericalFrobenius_eq_natCast_iff]
  exact ⟨by simp, fun k hk ↦ (mem_sdiffMinimalGeneratorPair_iff hne hx hx1).mpr
    ⟨mem_of_numericalFrobenius_lt hS (by omega), by omega, by omega⟩⟩

/-- The over-semigroup `S ∪ {F(S)}` obtained by adjoining the Frobenius number of `S ≠ ⊤`. -/
noncomputable def adjoinNumericalFrobenius (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) ∪ {S.numericalFrobenius.toNat}
  zero_mem' := Or.inl S.zero_mem
  add_mem' {a b} ha hb := by
    have hcast := frobenius_toNat_cast hS hne
    have hfpos := frobenius_toNat_pos hS hne
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa using ha
      · rcases ha with haS | haF
        · rcases hb with hbS | hbF
          · exact Or.inl (S.add_mem haS hbS)
          · rw [Set.mem_singleton_iff] at hbF
            exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))
        · rw [Set.mem_singleton_iff] at haF
          exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))

@[simp]
theorem coe_adjoinNumericalFrobenius (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobenius hS hne : Set ℕ) = (S : Set ℕ) ∪ {S.numericalFrobenius.toNat} := rfl

@[simp, grind =]
theorem mem_adjoinNumericalFrobenius_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {n : ℕ} :
    n ∈ S.adjoinNumericalFrobenius hS hne ↔ n ∈ S ∨ n = S.numericalFrobenius.toNat := by
  change n ∈ (S : Set ℕ) ∪ {S.numericalFrobenius.toNat} ↔ _
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_singleton_iff]

/-- Adjoining the Frobenius number of a proper numerical semigroup yields a numerical semigroup. -/
theorem isNumericalSemigroup_adjoinNumericalFrobenius {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobenius hS hne).IsNumericalSemigroup :=
  hS.of_le fun _ hn ↦ Or.inl hn

/-- The over-semigroup `S ∪ {F(S) - 1, F(S)}` obtained by adjoining `F(S) - 1` and `F(S)` to a
proper numerical semigroup `S ≠ ⊤`. -/
noncomputable def adjoinNumericalFrobeniusPair (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : AddSubmonoid ℕ where
  carrier := (S : Set ℕ) ∪ {S.numericalFrobenius.toNat - 1, S.numericalFrobenius.toNat}
  zero_mem' := Or.inl S.zero_mem
  add_mem' {a b} ha hb := by
    let f := S.numericalFrobenius.toNat
    have hcast : (f : ℤ) = S.numericalFrobenius := frobenius_toNat_cast hS hne
    have hfpos : 0 < f := frobenius_toNat_pos hS hne
    have h1not : 1 ∉ S := one_notMem_of_ne_top hne
    have ha' : a ∈ S ∨ a = f - 1 ∨ a = f := by
      simpa only [Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        using ha
    have hb' : b ∈ S ∨ b = f - 1 ∨ b = f := by
      simpa only [Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]
        using hb
    rcases eq_or_ne a 0 with rfl | ha0
    · simpa using hb
    · rcases eq_or_ne b 0 with rfl | hb0
      · simpa using ha
      · by_cases habS : a ∈ S ∧ b ∈ S
        · exact Or.inl (S.add_mem habS.1 habS.2)
        · rcases lt_trichotomy f 2 with hf1 | hf2 | hf3
          · have hbig : f < a + b := by
              rcases ha' with haS | rfl | rfl <;> rcases hb' with hbS | rfl | rfl
              · exact (habS ⟨haS, hbS⟩).elim
              all_goals omega
            exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))
          · rcases eq_or_lt_of_le (show 2 ≤ a + b by omega) with heq2 | hgt2
            · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (by omega)))
            · exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))
          · have ha2 : 2 ≤ a := by
              rcases ha' with haS | rfl | rfl
              · by_contra hlt; exact h1not ((show a = 1 by omega) ▸ haS)
              all_goals omega
            have hb2 : 2 ≤ b := by
              rcases hb' with hbS | rfl | rfl
              · by_contra hlt; exact h1not ((show b = 1 by omega) ▸ hbS)
              all_goals omega
            have hbig : f < a + b := by
              rcases ha' with haS | rfl | rfl <;> rcases hb' with hbS | rfl | rfl
              · exact (habS ⟨haS, hbS⟩).elim
              all_goals omega
            exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))

@[simp]
theorem coe_adjoinNumericalFrobeniusPair (S : AddSubmonoid ℕ) (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobeniusPair hS hne : Set ℕ) =
      (S : Set ℕ) ∪ {S.numericalFrobenius.toNat - 1, S.numericalFrobenius.toNat} := rfl

@[simp, grind =]
theorem mem_adjoinNumericalFrobeniusPair_iff {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {n : ℕ} :
    n ∈ S.adjoinNumericalFrobeniusPair hS hne ↔
      n ∈ S ∨ n = S.numericalFrobenius.toNat - 1 ∨ n = S.numericalFrobenius.toNat := by
  change n ∈ (S : Set ℕ) ∪ {S.numericalFrobenius.toNat - 1, S.numericalFrobenius.toNat} ↔ _
  simp only [Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Adjoining `F(S) - 1` and `F(S)` to a proper numerical semigroup yields a numerical semigroup.
-/
theorem isNumericalSemigroup_adjoinNumericalFrobeniusPair {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobeniusPair hS hne).IsNumericalSemigroup :=
  hS.of_le fun _ hn ↦ Or.inl hn

/-- `S.adjoinNumericalFrobeniusPair hS hne` strictly contains `S`. -/
theorem lt_adjoinNumericalFrobeniusPair {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S < S.adjoinNumericalFrobeniusPair hS hne := by
  refine lt_of_le_of_ne (fun _ hn ↦ Or.inl hn) fun heq ↦ ?_
  have hmem : S.numericalFrobenius.toNat ∈ S.adjoinNumericalFrobeniusPair hS hne :=
    (mem_adjoinNumericalFrobeniusPair_iff hS hne).mpr (Or.inr (Or.inr rfl))
  rw [← heq] at hmem
  exact numericalFrobenius_toNat_notMem hS hne hmem

/-- Adjoining `{F(S) - 1, F(S)}` adds either `1` or `2` elements to `S`. -/
theorem ncard_sdiff_adjoinNumericalFrobeniusPair {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) :
    ((S.adjoinNumericalFrobeniusPair hS hne : Set ℕ) \ (S : Set ℕ)).ncard ∈ ({1, 2} : Set ℕ) := by
  let f := S.numericalFrobenius.toNat
  have hf_not : f ∉ S := numericalFrobenius_toNat_notMem hS hne
  have hf_pos : 0 < f := frobenius_toNat_pos hS hne
  rw [coe_adjoinNumericalFrobeniusPair]
  by_cases hf1 : f - 1 ∈ S
  · have hdiff : ((S : Set ℕ) ∪ {f - 1, f}) \ (S : Set ℕ) = {f} := by
      ext n
      simp only [Set.mem_sdiff, Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hnS⟩ ↦ h.elim (fun h ↦ (hnS h).elim)
        (fun h ↦ h.elim (fun h ↦ (hnS (h ▸ hf1)).elim) id),
        fun hn ↦ ⟨Or.inr (Or.inr hn), hn ▸ hf_not⟩⟩
    rw [hdiff, Set.ncard_singleton]; simp
  · have hdiff : ((S : Set ℕ) ∪ {f - 1, f}) \ (S : Set ℕ) = {f - 1, f} := by
      ext n
      simp only [Set.mem_sdiff, Set.mem_union, SetLike.mem_coe, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun ⟨h, hnS⟩ ↦ h.elim (fun h ↦ (hnS h).elim) id,
        fun h ↦ ⟨Or.inr h, h.elim (· ▸ hf1) (· ▸ hf_not)⟩⟩
    rw [hdiff, Set.ncard_pair (by omega)]; simp

/-- Adjoining `{F(S) - 1, F(S)}` strictly decreases the genus of a proper numerical semigroup. -/
theorem numericalGenus_adjoinNumericalFrobeniusPair_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobeniusPair hS hne).numericalGenus < S.numericalGenus := by
  rw [numericalGenus_def, numericalGenus_def]
  refine Set.ncard_lt_ncard ⟨fun n hn ↦ ?_, fun hsub ↦ ?_⟩ hS.finite_numericalGaps
  · rw [mem_numericalGaps] at hn ⊢
    exact fun hnS ↦ hn ((mem_adjoinNumericalFrobeniusPair_iff hS hne).mpr (Or.inl hnS))
  · have hfG : S.numericalFrobenius.toNat ∈ S.numericalGaps :=
      (mem_numericalGaps S).mpr (numericalFrobenius_toNat_notMem hS hne)
    exact ((mem_numericalGaps _).mp (hsub hfG))
      ((mem_adjoinNumericalFrobeniusPair_iff hS hne).mpr (Or.inr (Or.inr rfl)))

/-- Adjoining `{F(S) - 1, F(S)}` strictly decreases the Frobenius number of `S ≠ ⊤`. -/
theorem numericalFrobenius_adjoinNumericalFrobeniusPair_lt {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) (hne : S ≠ ⊤) :
    (S.adjoinNumericalFrobeniusPair hS hne).numericalFrobenius < S.numericalFrobenius := by
  let f := S.numericalFrobenius.toNat
  have hcast : (f : ℤ) = S.numericalFrobenius := frobenius_toNat_cast hS hne
  have hfpos : 0 < f := frobenius_toNat_pos hS hne
  have hcond : (S.adjoinNumericalFrobeniusPair hS hne).numericalConductor ≤ f - 1 := by
    rw [numericalConductor_le_iff (isNumericalSemigroup_adjoinNumericalFrobeniusPair hS hne)]
    intro n hn
    rw [mem_adjoinNumericalFrobeniusPair_iff]
    rcases lt_trichotomy n f with hlt | rfl | hgt
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (mem_of_numericalFrobenius_lt hS (by omega))
  have hF1 := numericalFrobenius_add_one (S.adjoinNumericalFrobeniusPair hS hne)
  omega

/-- For any numerical semigroup `S`, the set `{T : AddSubmonoid ℕ | S ≤ T}` is finite. -/
theorem IsNumericalSemigroup.finite_Ici_addSubmonoid {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) : {T : AddSubmonoid ℕ | S ≤ T}.Finite := by
  refine Set.Finite.of_finite_image (f := fun T : AddSubmonoid ℕ ↦ T.numericalGaps)
    (hS.finite_numericalGaps.finite_subsets.subset ?_) ?_
  · rintro _ ⟨T, hST, rfl⟩ n hn
    rw [mem_numericalGaps] at hn ⊢; exact fun hnS ↦ hn (hST hnS)
  · intro T₁ _ T₂ _ hEq
    ext n; simpa only [mem_numericalGaps, not_iff_not] using Set.ext_iff.mp hEq n

/-- **Finiteness of over-semigroups**: for any numerical semigroup `S`, the set of numerical
semigroups containing `S` is finite. -/
theorem IsNumericalSemigroup.finite_oversemigroupSet {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    {T : AddSubmonoid ℕ | T.IsNumericalSemigroup ∧ S ≤ T}.Finite :=
  hS.finite_Ici_addSubmonoid.subset fun _ h ↦ h.2

end AtomDeletion

section MaximalEmbeddingDimension

/-- A numerical semigroup `S` has *maximal embedding dimension* (MED) if
`S.minimalGenerators.ncard = S.numericalMultiplicity`. -/
def IsMaximalEmbeddingDimension (S : AddSubmonoid ℕ) : Prop :=
  S.IsNumericalSemigroup ∧ S.minimalGenerators.ncard = S.numericalMultiplicity

/-- Definitional unfolding of `AddSubmonoid.IsMaximalEmbeddingDimension`. -/
theorem isMaximalEmbeddingDimension_def (S : AddSubmonoid ℕ) :
    S.IsMaximalEmbeddingDimension ↔
      S.IsNumericalSemigroup ∧ S.minimalGenerators.ncard = S.numericalMultiplicity := Iff.rfl

/-- Characterization of `AddSubmonoid.IsMaximalEmbeddingDimension`. -/
@[grind =]
theorem isMaximalEmbeddingDimension_iff {S : AddSubmonoid ℕ} :
    S.IsMaximalEmbeddingDimension ↔
      S.IsNumericalSemigroup ∧ S.minimalGenerators.ncard = S.numericalMultiplicity := Iff.rfl

/-- Every numerical semigroup of maximal embedding dimension is a numerical semigroup. -/
theorem IsMaximalEmbeddingDimension.isNumericalSemigroup {S : AddSubmonoid ℕ}
    (h : S.IsMaximalEmbeddingDimension) : S.IsNumericalSemigroup := h.1

/-- For a MED numerical semigroup, `S.minimalGenerators.ncard = S.numericalMultiplicity`. -/
theorem IsMaximalEmbeddingDimension.ncard_minimalGenerators {S : AddSubmonoid ℕ}
    (h : S.IsMaximalEmbeddingDimension) : S.minimalGenerators.ncard = S.numericalMultiplicity :=
  h.2

/-- The full submonoid `⊤ : AddSubmonoid ℕ` has maximal embedding dimension (`1 = 1`). -/
@[simp]
theorem isMaximalEmbeddingDimension_top :
    (⊤ : AddSubmonoid ℕ).IsMaximalEmbeddingDimension := by
  rw [isMaximalEmbeddingDimension_iff]; simp

private lemma ncard_aperySet_sdiff_zero_union_multiplicity {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    ((S.aperySet S.numericalMultiplicity \ {0}) ∪ {S.numericalMultiplicity}).ncard =
      S.numericalMultiplicity ∧
      ((S.aperySet S.numericalMultiplicity \ {0}) ∪ {S.numericalMultiplicity}).Finite := by
  let m := S.numericalMultiplicity
  have hfin_ap : (S.aperySet m).Finite := hS.finite_aperySet
  have hfin_diff : (S.aperySet m \ {0}).Finite := hfin_ap.sdiff
  have hncard_ap : (S.aperySet m).ncard = m := ncard_aperySet hS (numericalMultiplicity_mem hS)
  have h0_ap : 0 ∈ S.aperySet m := zero_mem_aperySet (numericalMultiplicity_pos hS).ne'
  have hncard_diff : (S.aperySet m \ {0}).ncard + 1 = m := by
    simpa [hncard_ap] using Set.ncard_sdiff_singleton_add_one h0_ap hfin_ap
  have hm_not : m ∉ S.aperySet m \ {0} := fun hm_in ↦
    (mem_aperySet_iff.mp hm_in.1).2 0 S.zero_mem (zero_add m)
  refine ⟨?_, hfin_diff.union (Set.finite_singleton m)⟩
  rw [Set.union_comm, Set.singleton_union, Set.ncard_insert_of_notMem hm_not hfin_diff]
  exact hncard_diff

/-- **Apéry characterization of maximal embedding dimension**: `S` has maximal embedding dimension
iff every nonzero element of `S.aperySet S.numericalMultiplicity` is a minimal generator of `S`. -/
theorem isMaximalEmbeddingDimension_iff_aperySet_subset {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsMaximalEmbeddingDimension ↔
      S.aperySet S.numericalMultiplicity \ {0} ⊆ S.minimalGenerators := by
  obtain ⟨hcard_A, hfin_A⟩ := ncard_aperySet_sdiff_zero_union_multiplicity hS
  have hsub := minimalGenerators_subset_aperySet_union_numericalMultiplicity hS
  rw [isMaximalEmbeddingDimension_iff]
  refine ⟨fun ⟨_, hcard⟩ ↦ ?_, fun hap_sub ↦ ?_⟩
  · have hEq := Set.eq_of_subset_of_ncard_le hsub (by rw [hcard_A, hcard]) hfin_A
    exact hEq ▸ Set.subset_union_left
  · have hEq := Set.Subset.antisymm hsub (Set.union_subset hap_sub
      (Set.singleton_subset_iff.mpr hS.multiplicity_mem_minimalGenerators))
    exact ⟨hS, by rw [hEq, hcard_A]⟩

/-- For a MED numerical semigroup `S`,
`S.minimalGenerators = (S.aperySet S.numericalMultiplicity \ {0}) ∪ {S.numericalMultiplicity}`. -/
theorem IsMaximalEmbeddingDimension.minimalGenerators_eq {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.minimalGenerators =
      (S.aperySet S.numericalMultiplicity \ {0}) ∪ {S.numericalMultiplicity} :=
  Set.Subset.antisymm
    (minimalGenerators_subset_aperySet_union_numericalMultiplicity hmed.isNumericalSemigroup)
    (Set.union_subset
      ((isMaximalEmbeddingDimension_iff_aperySet_subset hmed.isNumericalSemigroup).mp hmed)
      (Set.singleton_subset_iff.mpr hmed.isNumericalSemigroup.multiplicity_mem_minimalGenerators))

/-- The *multiplicity-unshift* `{s - m(S) | s ∈ S \ {0}}` of a MED numerical semigroup `S`, bundled
as an `AddSubmonoid ℕ`. -/
noncomputable def IsMaximalEmbeddingDimension.medUnshift {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) : AddSubmonoid ℕ where
  carrier := (· - S.numericalMultiplicity) '' ((S : Set ℕ) \ {0})
  zero_mem' := ⟨S.numericalMultiplicity, ⟨numericalMultiplicity_mem hmed.isNumericalSemigroup,
    (numericalMultiplicity_pos hmed.isNumericalSemigroup).ne'⟩, Nat.sub_self _⟩
  add_mem' {u₁ u₂} hu₁ hu₂ := by
    let m := S.numericalMultiplicity
    have hm_pos : 0 < m := numericalMultiplicity_pos hmed.isNumericalSemigroup
    obtain ⟨s₁, ⟨hs₁S, hs₁0⟩, rfl⟩ := hu₁
    obtain ⟨s₂, ⟨hs₂S, hs₂0⟩, rfl⟩ := hu₂
    rw [Set.mem_singleton_iff] at hs₁0 hs₂0
    have hs₁_le : m ≤ s₁ := numericalMultiplicity_le hs₁S (Nat.pos_of_ne_zero hs₁0)
    have hs₂_le : m ≤ s₂ := numericalMultiplicity_le hs₂S (Nat.pos_of_ne_zero hs₂0)
    have hsub_mem : s₁ + s₂ - m ∈ S := by
      by_contra hnot
      have hap : s₁ + s₂ ∈ S.aperySet m \ {0} := ⟨mem_aperySet_iff_sub.mpr
        ⟨S.add_mem hs₁S hs₂S, fun _ ↦ hnot⟩, Set.mem_singleton_iff.not.mpr (by omega)⟩
      have hmin :=
        (isMaximalEmbeddingDimension_iff_aperySet_subset hmed.isNumericalSemigroup).mp hmed hap
      exact ((isMinimalGenerator_iff S (s₁ + s₂)).mp
        ((mem_minimalGenerators_iff S).mp hmin)).2.2
        s₁ hs₁S s₂ hs₂S (Nat.pos_of_ne_zero hs₁0) (Nat.pos_of_ne_zero hs₂0) rfl
    exact ⟨s₁ + s₂ - m, ⟨hsub_mem, Set.mem_singleton_iff.not.mpr (by omega)⟩,
      by dsimp only; omega⟩

@[simp]
theorem IsMaximalEmbeddingDimension.coe_medUnshift {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) :
    (hmed.medUnshift : Set ℕ) = (· - S.numericalMultiplicity) '' ((S : Set ℕ) \ {0}) := rfl

@[simp, grind =]
theorem IsMaximalEmbeddingDimension.mem_medUnshift_iff {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) {n : ℕ} :
    n ∈ hmed.medUnshift ↔ n + S.numericalMultiplicity ∈ S := by
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hmed.isNumericalSemigroup
  change n ∈ (· - S.numericalMultiplicity) '' ((S : Set ℕ) \ {0}) ↔ _
  refine ⟨?_, fun hn ↦ ⟨n + S.numericalMultiplicity,
    ⟨hn, Set.mem_singleton_iff.not.mpr (by omega)⟩, Nat.add_sub_cancel n _⟩⟩
  rintro ⟨s, ⟨hsS, hs0⟩, heq⟩
  rw [Set.mem_singleton_iff] at hs0; dsimp only at heq
  rwa [← heq, Nat.sub_add_cancel (numericalMultiplicity_le hsS (Nat.pos_of_ne_zero hs0))]

/-- The multiplicity-unshift of a MED numerical semigroup is itself a numerical semigroup. -/
theorem IsMaximalEmbeddingDimension.isNumericalSemigroup_medUnshift {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) :
    hmed.medUnshift.IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨S.numericalConductor, fun _ hn ↦
    hmed.mem_medUnshift_iff.mpr (mem_of_numericalConductor_le hmed.isNumericalSemigroup (by omega))⟩

/-- The multiplicity `S.numericalMultiplicity` belongs to `hmed.medUnshift` (`2 * m(S) ∈ S`). -/
theorem IsMaximalEmbeddingDimension.numericalMultiplicity_mem_medUnshift {S : AddSubmonoid ℕ}
    (hmed : S.IsMaximalEmbeddingDimension) :
    S.numericalMultiplicity ∈ hmed.medUnshift :=
  hmed.mem_medUnshift_iff.mpr (S.add_mem (numericalMultiplicity_mem hmed.isNumericalSemigroup)
    (numericalMultiplicity_mem hmed.isNumericalSemigroup))

/-- **Multiplicity-unshift characterization of maximal embedding dimension**: `S` has maximal
embedding dimension iff `{s - m(S) | s ∈ S \ {0}}` is the carrier of a numerical semigroup. -/
theorem isMaximalEmbeddingDimension_iff_unshift {S : AddSubmonoid ℕ}
    (hS : S.IsNumericalSemigroup) :
    S.IsMaximalEmbeddingDimension ↔
      ∃ T : AddSubmonoid ℕ,
        T.IsNumericalSemigroup ∧
          (T : Set ℕ) = (· - S.numericalMultiplicity) '' ((S : Set ℕ) \ {0}) := by
  refine ⟨fun hmed ↦ ⟨hmed.medUnshift, hmed.isNumericalSemigroup_medUnshift, rfl⟩, ?_⟩
  rintro ⟨T, _, hT⟩
  rw [isMaximalEmbeddingDimension_iff_aperySet_subset hS]
  intro w ⟨hw_ap, hw0⟩
  rw [Set.mem_singleton_iff] at hw0
  obtain ⟨hwS, hw_sub⟩ := mem_aperySet_iff_sub.mp hw_ap
  rw [mem_minimalGenerators_iff, isMinimalGenerator_iff]
  refine ⟨hwS, Nat.pos_of_ne_zero hw0, fun a ha b hb hapos hbpos hab ↦ ?_⟩
  have ha_le := numericalMultiplicity_le ha hapos
  have hb_le := numericalMultiplicity_le hb hbpos
  have haT : a - S.numericalMultiplicity ∈ T := by
    rw [← SetLike.mem_coe, hT]; exact ⟨a, ⟨ha, Set.mem_singleton_iff.not.mpr hapos.ne'⟩, rfl⟩
  have hbT : b - S.numericalMultiplicity ∈ T := by
    rw [← SetLike.mem_coe, hT]; exact ⟨b, ⟨hb, Set.mem_singleton_iff.not.mpr hbpos.ne'⟩, rfl⟩
  have hsumT : (a - S.numericalMultiplicity) + (b - S.numericalMultiplicity) ∈ (T : Set ℕ) :=
    T.add_mem haT hbT
  rw [hT] at hsumT
  obtain ⟨t, ⟨htS, ht0⟩, ht_eq⟩ := hsumT
  rw [Set.mem_singleton_iff] at ht0
  have ht_le := numericalMultiplicity_le htS (Nat.pos_of_ne_zero ht0)
  dsimp only at ht_eq
  exact hw_sub (by omega) ((show w - S.numericalMultiplicity = t by omega) ▸ htS)

/-- The *principal-ideal shift* `{0} ∪ (· + x) '' S` of `S : AddSubmonoid ℕ` by `x ∈ S` (`0 < x`).
-/
def medShift (S : AddSubmonoid ℕ) (x : ℕ) (hx : x ∈ S) (hx_pos : 0 < x) : AddSubmonoid ℕ where
  carrier := {0} ∪ (· + x) '' (S : Set ℕ)
  zero_mem' := Or.inl rfl
  add_mem' {a b} ha hb := by
    rcases lt_or_ge a x with hax | hax
    · have ha0 : a = 0 := ha.elim id fun ⟨_, _, hs⟩ ↦ by dsimp only at hs; omega
      subst ha0; simpa using hb
    · obtain ⟨s₁, hs₁, hs₁_eq⟩ := ha.resolve_left (hx_pos.trans_le hax).ne'
      dsimp only at hs₁_eq; subst hs₁_eq
      rcases lt_or_ge b x with hbx | hbx
      · have hb0 : b = 0 := hb.elim id fun ⟨_, _, hs⟩ ↦ by dsimp only at hs; omega
        subst hb0; exact Or.inr ⟨s₁, hs₁, by simp⟩
      · obtain ⟨s₂, hs₂, hs₂_eq⟩ := hb.resolve_left (hx_pos.trans_le hbx).ne'
        dsimp only at hs₂_eq; subst hs₂_eq
        exact Or.inr ⟨s₁ + s₂ + x, S.add_mem (S.add_mem hs₁ hs₂) hx, by dsimp only; omega⟩

@[simp]
theorem coe_medShift (S : AddSubmonoid ℕ) (x : ℕ) (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos : Set ℕ) = {0} ∪ (· + x) '' (S : Set ℕ) := rfl

@[simp, grind =]
theorem mem_medShift_iff {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) {n : ℕ} :
    n ∈ S.medShift x hx hx_pos ↔ n = 0 ∨ ∃ s ∈ S, s + x = n := by
  change n ∈ ({0} : Set ℕ) ∪ (· + x) '' (S : Set ℕ) ↔ _; simp

/-- Subtraction characterization of membership in `S.medShift x hx hx_pos`. -/
theorem mem_medShift_iff_sub {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) {n : ℕ} :
    n ∈ S.medShift x hx hx_pos ↔ n = 0 ∨ x ≤ n ∧ n - x ∈ S := by
  rw [mem_medShift_iff]
  refine or_congr_right ⟨?_, fun ⟨hle, hsub⟩ ↦ ⟨n - x, hsub, Nat.sub_add_cancel hle⟩⟩
  rintro ⟨s, hs, rfl⟩; exact ⟨Nat.le_add_left x s, by rwa [Nat.add_sub_cancel]⟩

/-- For any numerical semigroup `S` and positive `x ∈ S`, `S.medShift x hx hx_pos` is a numerical
semigroup. -/
theorem IsNumericalSemigroup.medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).IsNumericalSemigroup :=
  (isNumericalSemigroup_iff_exists_bound _).mpr ⟨S.numericalConductor + x, fun _ hn ↦
    (mem_medShift_iff_sub hx hx_pos).mpr
      (Or.inr ⟨by omega, mem_of_numericalConductor_le hS (by omega)⟩)⟩

/-- The minimal generating set of `S.medShift x hx hx_pos` is `(· + x) '' S.aperySet x`. -/
theorem minimalGenerators_medShift {S : AddSubmonoid ℕ} {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).minimalGenerators = (· + x) '' S.aperySet x := by
  ext n
  simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_medShift_iff, Set.mem_image,
    mem_aperySet_iff]
  constructor
  · rintro ⟨rfl | ⟨s, hsS, rfl⟩, hnpos, hand⟩
    · exact (lt_irrefl 0 hnpos).elim
    · exact ⟨s, ⟨hsS, fun s' hs' _ ↦ hand (s' + x) (Or.inr ⟨s', hs', rfl⟩) x
        (Or.inr ⟨0, S.zero_mem, zero_add x⟩) (by omega) hx_pos (by omega)⟩, rfl⟩
  · rintro ⟨s, ⟨hsS, hsap⟩, rfl⟩
    refine ⟨Or.inr ⟨s, hsS, rfl⟩, by omega, ?_⟩
    rintro a (rfl | ⟨u₁, hu₁, rfl⟩) b (rfl | ⟨u₂, hu₂, rfl⟩) hapos hbpos hab
    · exact (lt_irrefl 0 hapos).elim
    · exact (lt_irrefl 0 hapos).elim
    · exact (lt_irrefl 0 hbpos).elim
    · exact hsap (u₁ + u₂) (S.add_mem hu₁ hu₂) (by omega)

/-- For any numerical semigroup `S` and positive `x ∈ S`, the multiplicity of
`S.medShift x hx hx_pos` equals `x`. -/
theorem numericalMultiplicity_medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).numericalMultiplicity = x := by
  have hT := hS.medShift hx hx_pos
  apply le_antisymm (numericalMultiplicity_le ((mem_medShift_iff hx hx_pos).mpr
    (Or.inr ⟨0, S.zero_mem, zero_add x⟩)) hx_pos)
  have hm_pos := numericalMultiplicity_pos hT
  rcases (mem_medShift_iff hx hx_pos).mp (numericalMultiplicity_mem hT) with h0 | ⟨s, _, heq⟩ <;>
    omega

/-- For any numerical semigroup `S` and positive `x ∈ S`, `S.medShift x hx hx_pos` has maximal
embedding dimension. -/
theorem isMaximalEmbeddingDimension_medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).IsMaximalEmbeddingDimension := by
  rw [isMaximalEmbeddingDimension_iff, minimalGenerators_medShift,
    numericalMultiplicity_medShift hS]
  refine ⟨hS.medShift hx hx_pos, ?_⟩
  rw [Set.ncard_image_of_injective _ (fun a b (h : a + x = b + x) ↦ by omega),
    ncard_aperySet hS hx]

/-- Complete Frobenius formula for `S.medShift x hx hx_pos`: equal to `-1` when `x = 1` (forcing
`S = ⊤`), and `S.numericalFrobenius + x` whenever `x ≠ 1`. -/
theorem numericalFrobenius_medShift_eq_ite {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).numericalFrobenius =
      if x = 1 then -1 else S.numericalFrobenius + x := by
  split_ifs with hx1
  · subst hx1
    have htopS : S = ⊤ := by by_contra hne; exact one_notMem_of_ne_top hne hx
    have htopT : S.medShift 1 hx hx_pos = ⊤ := eq_top_iff.mpr fun n _ ↦ by
      rw [mem_medShift_iff_sub, htopS]
      exact if hn0 : n = 0 then Or.inl hn0 else Or.inr ⟨by omega, mem_top _⟩
    rw [htopT, numericalFrobenius_top]
  · by_cases hne : S = ⊤
    · subst hne
      rw [numericalFrobenius_top, show (-1 + (x : ℤ)) = ((x - 1 : ℕ) : ℤ) by omega,
        numericalFrobenius_eq_natCast_iff]
      refine ⟨?_, fun _ hk ↦ (mem_medShift_iff_sub hx hx_pos).mpr (Or.inr ⟨by omega, mem_top _⟩)⟩
      rw [mem_medShift_iff_sub]; rintro (h0 | ⟨hle, -⟩) <;> omega
    · let f := S.numericalFrobenius.toNat
      have hcast : (f : ℤ) = S.numericalFrobenius := frobenius_toNat_cast hS hne
      have hfnot : f ∉ S := numericalFrobenius_toNat_notMem hS hne
      rw [← hcast, ← Nat.cast_add, numericalFrobenius_eq_natCast_iff]
      refine ⟨?_, fun _ hk ↦ (mem_medShift_iff_sub hx hx_pos).mpr
        (Or.inr ⟨by omega, mem_of_numericalFrobenius_lt hS (by omega)⟩)⟩
      rw [mem_medShift_iff_sub]
      rintro (h0 | ⟨_, hsub⟩)
      · omega
      · rw [Nat.add_sub_cancel] at hsub; exact hfnot hsub

/-- Whenever `x ≠ 1`, `(S.medShift x hx hx_pos).numericalFrobenius = S.numericalFrobenius + x`. -/
theorem numericalFrobenius_medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S) (hx_pos : 0 < x) (hx1 : x ≠ 1) :
    (S.medShift x hx hx_pos).numericalFrobenius = S.numericalFrobenius + x := by
  rw [numericalFrobenius_medShift_eq_ite hS hx hx_pos]; simp only [hx1, ↓reduceIte]

/-- Whenever `S ≠ ⊤`, `(S.medShift x hx hx_pos).numericalFrobenius = S.numericalFrobenius + x`. -/
theorem numericalFrobenius_medShift_of_ne_top {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) {x : ℕ} (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).numericalFrobenius = S.numericalFrobenius + x :=
  numericalFrobenius_medShift hS hx hx_pos fun hx1 ↦ one_notMem_of_ne_top hne (hx1 ▸ hx)

/-- **Sharpness of `x ≠ 1` in `numericalFrobenius_medShift`**: at `(S, x) = (⊤, 1)`, the shift
equals `⊤` with Frobenius number `-1`, whereas `F(⊤) + 1 = 0`. -/
theorem not_numericalFrobenius_medShift_top_one :
    ((⊤ : AddSubmonoid ℕ).medShift 1 trivial zero_lt_one).numericalFrobenius ≠
      (⊤ : AddSubmonoid ℕ).numericalFrobenius + 1 := by
  rw [numericalFrobenius_medShift_eq_ite isNumericalSemigroup_top trivial zero_lt_one,
    numericalFrobenius_top]
  decide

/-- Genus formula for the principal-ideal shift:
`(S.medShift x hx hx_pos).numericalGenus = S.numericalGenus + x - 1`. -/
theorem numericalGenus_medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S) (hx_pos : 0 < x) :
    (S.medShift x hx hx_pos).numericalGenus = S.numericalGenus + x - 1 := by
  have hgaps : (S.medShift x hx hx_pos).numericalGaps =
      Set.Ico 1 x ∪ (· + x) '' S.numericalGaps := by
    ext n
    simp only [mem_numericalGaps, mem_medShift_iff_sub, Set.mem_union, Set.mem_Ico, Set.mem_image]
    refine ⟨fun hn ↦ ?_, ?_⟩
    · push Not at hn
      exact if hlt : n < x then Or.inl ⟨Nat.pos_of_ne_zero hn.1, hlt⟩
        else Or.inr ⟨n - x, hn.2 (by omega), Nat.sub_add_cancel (by omega)⟩
    · rintro (⟨h1, hlt⟩ | ⟨g, hg, rfl⟩)
      · rintro (rfl | ⟨hle, -⟩) <;> omega
      · rintro (h0 | ⟨_, hsub⟩)
        · omega
        · rw [Nat.add_sub_cancel] at hsub; exact hg hsub
  have hdisj : Disjoint (Set.Ico 1 x) ((· + x) '' S.numericalGaps) :=
    Set.disjoint_left.mpr fun _ ⟨_, hlt⟩ ⟨_, _, heq⟩ ↦ by dsimp only at heq; omega
  have hfin_Ico : (Set.Ico 1 x).Finite := Finset.coe_Ico 1 x ▸ (Finset.Ico 1 x).finite_toSet
  have hncard_Ico : (Set.Ico 1 x).ncard = x - 1 := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Nat.card_Ico]
  rw [numericalGenus_def, numericalGenus_def, hgaps,
    Set.ncard_union_eq hdisj hfin_Ico (hS.finite_numericalGaps.image _), hncard_Ico,
    Set.ncard_image_of_injective _ (fun a b (h : a + x = b + x) ↦ by omega)]
  omega

/-- Unshifting `S.medShift x hx hx_pos` recovers `S`. -/
@[simp]
theorem medUnshift_medShift {S : AddSubmonoid ℕ} (hS : S.IsNumericalSemigroup) {x : ℕ}
    (hx : x ∈ S) (hx_pos : 0 < x) :
    (isMaximalEmbeddingDimension_medShift hS hx hx_pos).medUnshift = S := by
  ext n
  rw [IsMaximalEmbeddingDimension.mem_medUnshift_iff,
    numericalMultiplicity_medShift hS hx hx_pos, mem_medShift_iff_sub]
  refine ⟨?_, fun hn ↦ Or.inr ⟨Nat.le_add_left x n, by rwa [Nat.add_sub_cancel]⟩⟩
  rintro (h0 | ⟨_, hsub⟩)
  · omega
  · rwa [Nat.add_sub_cancel] at hsub

/-- **Surjectivity of principal-ideal shift onto MED semigroups**: every MED numerical semigroup `T`
arises as the principal-ideal shift of `hT.medUnshift` by `T.numericalMultiplicity`. -/
theorem IsMaximalEmbeddingDimension.eq_medShift_medUnshift {T : AddSubmonoid ℕ}
    (hT : T.IsMaximalEmbeddingDimension) :
    T = hT.medUnshift.medShift T.numericalMultiplicity
      hT.numericalMultiplicity_mem_medUnshift
      (numericalMultiplicity_pos hT.isNumericalSemigroup) := by
  ext n
  rw [mem_medShift_iff]
  simp only [hT.mem_medUnshift_iff]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · rcases eq_or_ne n 0 with rfl | hn0
    · exact Or.inl rfl
    · have hle := numericalMultiplicity_le hn (Nat.pos_of_ne_zero hn0)
      exact Or.inr ⟨n - T.numericalMultiplicity, by rwa [Nat.sub_add_cancel hle],
        Nat.sub_add_cancel hle⟩
  · rintro (rfl | ⟨s, hs, rfl⟩)
    · exact T.zero_mem
    · exact hs

end MaximalEmbeddingDimension

section BenchmarkWitnesses

/-- **Positive MED witness**: `⟨3, 4, 5⟩` has maximal embedding dimension
(`⟨3, 4, 5⟩ = ⊤.medShift 3`). -/
theorem isMaximalEmbeddingDimension_closure_three_four_five :
    (closure ({3, 4, 5} : Set ℕ)).IsMaximalEmbeddingDimension := by
  have hEq : closure ({3, 4, 5} : Set ℕ) =
      (⊤ : AddSubmonoid ℕ).medShift 3 (mem_top 3) (by decide) := by
    ext n; rw [mem_closure_three_four_five_iff, mem_medShift_iff_sub (mem_top 3) (by decide)]; simp
  rw [hEq]
  exact isMaximalEmbeddingDimension_medShift isNumericalSemigroup_top (mem_top 3) (by decide)

private lemma mem_closure_four_six_seven_iff (n : ℕ) :
    n ∈ closure ({4, 6, 7} : Set ℕ) ↔ n = 0 ∨ n = 4 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ 10 ≤ n := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> omega
    | zero => exact Or.inl rfl
    | add _ _ _ _ ihx ihy => omega
  · have h4 : (4 : ℕ) ∈ closure ({4, 6, 7} : Set ℕ) := subset_closure (by simp)
    have h6 : (6 : ℕ) ∈ closure ({4, 6, 7} : Set ℕ) := subset_closure (by simp)
    have h7 : (7 : ℕ) ∈ closure ({4, 6, 7} : Set ℕ) := subset_closure (by simp)
    rintro (rfl | rfl | rfl | rfl | rfl | hn)
    · exact zero_mem _
    · exact h4
    · exact h6
    · exact h7
    · exact add_mem h4 h4
    · induction n using Nat.strong_induction_on with
      | ind k ih =>
        rcases le_or_gt k 13 with hk13 | hk13
        · interval_cases k
          exacts [add_mem h4 h6, add_mem h4 h7, add_mem h6 h6, add_mem h6 h7]
        · simpa [Nat.sub_add_cancel (by omega : 4 ≤ k)] using
            add_mem (ih (k - 4) (by omega) (by omega)) h4

/-- **Negative MED witness**: `⟨4, 6, 7⟩` is a numerical semigroup (multiplicity `4`, embedding
dimension `3`) that does not have maximal embedding dimension (`13 = 6 + 7 ∈ Ap(⟨4, 6, 7⟩, 4)`). -/
theorem not_isMaximalEmbeddingDimension_closure_four_six_seven :
    (closure ({4, 6, 7} : Set ℕ)).IsNumericalSemigroup ∧
      ¬ (closure ({4, 6, 7} : Set ℕ)).IsMaximalEmbeddingDimension := by
  have hS : (closure ({4, 6, 7} : Set ℕ)).IsNumericalSemigroup :=
    (isNumericalSemigroup_iff_exists_bound _).mpr
      ⟨10, fun n hn ↦ (mem_closure_four_six_seven_iff n).mpr (.inr (.inr (.inr (.inr (.inr hn)))))⟩
  refine ⟨hS, fun hmed ↦ ?_⟩
  have hm4 : (closure ({4, 6, 7} : Set ℕ)).numericalMultiplicity = 4 := by
    apply le_antisymm (numericalMultiplicity_le (subset_closure (by simp)) (by decide))
    have hm_mem := (mem_closure_four_six_seven_iff _).mp (numericalMultiplicity_mem hS)
    have hm_pos := numericalMultiplicity_pos hS
    omega
  have h13_ap : 13 ∈ (closure ({4, 6, 7} : Set ℕ)).aperySet
      (closure ({4, 6, 7} : Set ℕ)).numericalMultiplicity \ {0} := by
    rw [hm4, Set.mem_sdiff, mem_aperySet_iff_sub, mem_closure_four_six_seven_iff,
      mem_closure_four_six_seven_iff]
    simp
  have h13_min := (isMaximalEmbeddingDimension_iff_aperySet_subset hS).mp hmed h13_ap
  exact ((isMinimalGenerator_iff _ 13).mp ((mem_minimalGenerators_iff _).mp h13_min)).2.2
    6 (subset_closure (by simp)) 7 (subset_closure (by simp)) (by decide) (by decide) rfl

/-- **Principal-ideal shift benchmark**: shifting `⟨4, 6, 7⟩` by `x = 6` produces a MED numerical
semigroup of multiplicity `6`, Frobenius number `15`, genus `10`, and minimal generating set
`{6, 10, 13, 14, 17, 21}`. -/
theorem medShift_closure_four_six_seven_six :
    let T := (closure ({4, 6, 7} : Set ℕ)).medShift 6 (subset_closure (by simp)) (by decide)
    T.IsMaximalEmbeddingDimension ∧
      T.numericalMultiplicity = 6 ∧
      T.numericalFrobenius = 15 ∧
      T.numericalGenus = 10 ∧
      T.minimalGenerators = {6, 10, 13, 14, 17, 21} := by
  intro T
  let S := closure ({4, 6, 7} : Set ℕ)
  have h6 : (6 : ℕ) ∈ S := subset_closure (by simp)
  have hS : S.IsNumericalSemigroup := not_isMaximalEmbeddingDimension_closure_four_six_seven.1
  have hFS : S.numericalFrobenius = (9 : ℕ) := by
    rw [numericalFrobenius_eq_natCast_iff]
    refine ⟨?_, fun k hk ↦ (mem_closure_four_six_seven_iff k).mpr
      (.inr (.inr (.inr (.inr (.inr (by omega))))))⟩
    rw [mem_closure_four_six_seven_iff]; omega
  have hgS : S.numericalGenus = 5 := by
    have hgaps : S.numericalGaps = {1, 2, 3, 5, 9} := by
      ext n; rw [mem_numericalGaps, mem_closure_four_six_seven_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
    rw [numericalGenus_def, hgaps]; norm_num
  have hap6 : S.aperySet 6 = {0, 4, 7, 8, 11, 15} := by
    ext n; rw [mem_aperySet_iff_sub, mem_closure_four_six_seven_iff, mem_closure_four_six_seven_iff]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega
  refine ⟨isMaximalEmbeddingDimension_medShift hS h6 (by decide),
    numericalMultiplicity_medShift hS h6 (by decide), ?_, ?_, ?_⟩
  · rw [numericalFrobenius_medShift hS h6 (by decide) (by decide), hFS]; norm_num
  · rw [numericalGenus_medShift hS h6 (by decide), hgS]
  · rw [minimalGenerators_medShift h6 (by decide), hap6]; simp

end BenchmarkWitnesses

end AddSubmonoid
