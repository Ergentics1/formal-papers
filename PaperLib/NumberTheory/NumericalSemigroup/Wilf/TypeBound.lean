module

public import PaperLib.NumberTheory.NumericalSemigroup.PseudoFrobenius
public import PaperLib.NumberTheory.NumericalSemigroup.Wilf.MaximalEmbedding

/-!
# Minimal Generating Sets, Pseudo-Frobenius Type, and Wilf's Conjecture for Numerical Semigroups

This module develops embedding dimension, small (left / sporadic) elements, pseudo-Frobenius
numbers, Cohen–Macaulay type, and Wilf's conjecture for numerical semigroups `S : AddSubmonoid ℕ`
(`S.IsNumericalSemigroup`). It proves uniqueness of `minimalGenerators`, defines
`numericalEmbeddingDim`, `numericalLeftElements`, `numericalLeftCard`, `numericalPseudoFrobenius`,
`numericalCMType`, and `aperyMaximalElements`, proves the shift bijection between `PF(S)` and
maximal nonzero elements of `Ap(S, m(S))`, proves the Fröberg–Gottlieb–Häggkvist inequality
`g(S) ≤ t(S) * n(S)`, formulates `WilfConjectureFor` and connects it to
`AddSubmonoid.WilfConjecture` alongside conditional corollaries, and proves Wilf's conjecture
unconditionally for symmetric semigroups, maximal embedding dimension semigroups, semigroups with
`t(S) < e(S)`, and all numerical semigroups with `e(S) ≤ 3` via `e(S) = 3 → t(S) ≤ 2`.

## Main declarations

- `AddSubmonoid.minimalGeneratingSet_iff_eq_minimalGenerators`,
  `AddSubmonoid.numericalEmbeddingDim`,
  `AddSubmonoid.numericalEmbeddingDim_le_numericalMultiplicity`,
  `AddSubmonoid.minimalGenerators_closure_coprime_pair`,
  `AddSubmonoid.numericalEmbeddingDim_closure_coprime_pair`.
- `AddSubmonoid.numericalLeftElements`, `AddSubmonoid.numericalLeftCard`,
  `AddSubmonoid.numericalPseudoFrobenius`, `AddSubmonoid.numericalCMType`,
  `AddSubmonoid.aperyMaximalElements`,
  `AddSubmonoid.IsNumericalSemigroup.bijOn_add_multiplicity_numericalPseudoFrobenius`,
  `AddSubmonoid.IsNumericalSemigroup.numericalGenus_le_numericalCMType_mul_numericalLeftCard`.
- `AddSubmonoid.WilfConjectureFor`,
  `AddSubmonoid.WilfConjecture.wilfConjectureFor`,
  `AddSubmonoid.WilfConjecture.numericalGenus_le_mul_numericalLeftCard`,
  `AddSubmonoid.IsSymmetricNumerical.wilfConjectureFor`,
  `AddSubmonoid.IsMaximalEmbeddingDimension.wilfConjectureFor`,
  `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_of_numericalCMType_lt`,
  `AddSubmonoid.IsNumericalSemigroup.numericalCMType_le_two_of_numericalEmbeddingDim_eq_three`,
  `AddSubmonoid.IsNumericalSemigroup.wilfConjectureFor_of_numericalEmbeddingDim_le_three`.
-/

@[expose] public section

namespace AddSubmonoid

section EmbeddingDimension

variable {S : AddSubmonoid ℕ}

/-- **Uniqueness of the minimal generating set**: `A ⊆ ℕ` generates `M : AddSubmonoid ℕ` with no
proper subset generating `M` if and only if `A = M.minimalGenerators`. -/
theorem minimalGeneratingSet_iff_eq_minimalGenerators {M : AddSubmonoid ℕ} {A : Set ℕ} :
    (closure A = M ∧ ∀ B, B ⊂ A → closure B ≠ M) ↔ A = M.minimalGenerators := by
  refine ⟨fun ⟨hclos, hmin⟩ ↦ ?_, fun h ↦ h ▸ ⟨M.closure_minimalGenerators,
    fun _ hB hclos ↦ hB.not_subset (minimalGenerators_subset_of_closure_eq hclos)⟩⟩
  have hsub : M.minimalGenerators ⊆ A := minimalGenerators_subset_of_closure_eq hclos
  by_contra hne
  exact hmin M.minimalGenerators (Set.ssubset_iff_subset_ne.mpr ⟨hsub, Ne.symm hne⟩)
    M.closure_minimalGenerators

/-- The *embedding dimension* `e(M) = |𝒢(M)|` of `M : AddSubmonoid ℕ`. -/
noncomputable def numericalEmbeddingDim (M : AddSubmonoid ℕ) : ℕ := M.minimalGenerators.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalEmbeddingDim`. -/
theorem numericalEmbeddingDim_def (M : AddSubmonoid ℕ) :
    M.numericalEmbeddingDim = M.minimalGenerators.ncard := rfl

private lemma minimalGenerators_bot_eq : (⊥ : AddSubmonoid ℕ).minimalGenerators = ∅ := by
  ext n; simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, mem_bot,
    Set.mem_empty_iff_false, iff_false]; omega

/-- The trivial submonoid `⊥ = {0}` has embedding dimension `0`. -/
@[simp] theorem numericalEmbeddingDim_bot : (⊥ : AddSubmonoid ℕ).numericalEmbeddingDim = 0 := by
  simp [numericalEmbeddingDim_def, minimalGenerators_bot_eq]

/-- The full submonoid `⊤ = ℕ` has embedding dimension `1`. -/
@[simp] theorem numericalEmbeddingDim_top : (⊤ : AddSubmonoid ℕ).numericalEmbeddingDim = 1 := by
  simp [numericalEmbeddingDim_def]

/-- An additive submonoid `M ≤ ℕ` has embedding dimension `0` if and only if `M = ⊥`. -/
theorem numericalEmbeddingDim_eq_zero_iff {M : AddSubmonoid ℕ} :
    M.numericalEmbeddingDim = 0 ↔ M = ⊥ := by
  rw [numericalEmbeddingDim_def, Set.ncard_eq_zero M.finite_minimalGenerators]
  refine ⟨fun hemp ↦ ?_, fun hbot ↦ by simp [hbot, minimalGenerators_bot_eq]⟩
  rw [← M.closure_minimalGenerators, hemp, closure_empty]

/-- Every nontrivial additive submonoid `M ≠ ⊥` of `ℕ` has positive embedding dimension. -/
theorem numericalEmbeddingDim_pos_of_ne_bot {M : AddSubmonoid ℕ} (hM : M ≠ ⊥) :
    0 < M.numericalEmbeddingDim := Nat.pos_of_ne_zero (numericalEmbeddingDim_eq_zero_iff.not.mpr hM)

/-- Every numerical semigroup `S` has embedding dimension at least `1`. -/
theorem IsNumericalSemigroup.numericalEmbeddingDim_pos (hS : S.IsNumericalSemigroup) :
    1 ≤ S.numericalEmbeddingDim :=
  numericalEmbeddingDim_pos_of_ne_bot fun hbot ↦ by
    obtain ⟨n, hnS, _⟩ := hS.exists_pos; rw [hbot, mem_bot] at hnS; omega

/-- A numerical semigroup `S` has embedding dimension `1` if and only if `S = ⊤`. -/
theorem IsNumericalSemigroup.numericalEmbeddingDim_eq_one_iff (hS : S.IsNumericalSemigroup) :
    S.numericalEmbeddingDim = 1 ↔ S = ⊤ := by
  refine ⟨fun he ↦ ?_, fun htop ↦ by simp [htop]⟩
  obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (numericalEmbeddingDim_def S ▸ he)
  have hclos : closure ({a} : Set ℕ) = S := by rw [← ha, S.closure_minimalGenerators]
  have hdvd : ∀ n ∈ S, a ∣ n := fun n hn ↦ by
    rw [← hclos] at hn
    induction hn using closure_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]
    | zero => exact dvd_zero a
    | add _ _ _ _ ihx ihy => exact dvd_add ihx ihy
  have ha1 : a = 1 := Nat.dvd_one.mp ((Nat.dvd_add_iff_right
    (hdvd _ (mem_of_numericalConductor_le hS le_rfl))).mpr
    (hdvd _ (mem_of_numericalConductor_le hS (Nat.le_succ _))))
  subst ha1
  exact eq_top_iff.mpr fun n _ ↦ by
    rw [← hclos, show n = n • 1 by simp]; exact nsmul_mem (subset_closure rfl) n

/-- Every proper numerical semigroup `S ≠ ⊤` has embedding dimension at least `2`. -/
theorem IsNumericalSemigroup.two_le_numericalEmbeddingDim_of_ne_top (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : 2 ≤ S.numericalEmbeddingDim := by
  have := hS.numericalEmbeddingDim_pos
  have := hS.numericalEmbeddingDim_eq_one_iff.not.mpr hne
  omega

/-- **Apéry embedding-dimension bound**: `e(S) ≤ m(S)` for any numerical semigroup `S`. -/
theorem numericalEmbeddingDim_le_numericalMultiplicity (hS : S.IsNumericalSemigroup) :
    S.numericalEmbeddingDim ≤ S.numericalMultiplicity :=
  ncard_minimalGenerators_le_numericalMultiplicity hS

/-- For coprime integers `a, b ≥ 2`, the unique minimal generating set of `⟨a, b⟩` is `{a, b}`. -/
theorem minimalGenerators_closure_coprime_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) : (closure ({a, b} : Set ℕ)).minimalGenerators = {a, b} := by
  let M := closure ({a, b} : Set ℕ)
  have hM : M.IsNumericalSemigroup := (isNumericalSemigroup_closure_pair_iff a b).mpr hab
  have hne_top : M ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℕ) ∈ M := htop ▸ trivial
    rw [mem_closure_pair] at h1; obtain ⟨x, y, hxy⟩ := h1; simp only [smul_eq_mul] at hxy
    rcases eq_or_ne x 0 with rfl | hx
    · rcases eq_or_ne y 0 with rfl | hy
      · omega
      · have := hb.trans (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero hy)); omega
    · have := ha.trans (Nat.le_mul_of_pos_left a (Nat.pos_of_ne_zero hx)); omega
  have h2 : 2 ≤ M.minimalGenerators.ncard := hM.two_le_numericalEmbeddingDim_of_ne_top hne_top
  exact Set.eq_of_subset_of_ncard_le (minimalGenerators_subset_of_closure_eq rfl)
    (((Set.ncard_insert_le a {b}).trans (by simp)).trans h2) (Set.toFinite _)

/-- For coprime `a, b ≥ 2`, the numerical semigroup `⟨a, b⟩` has embedding dimension `2`. -/
theorem numericalEmbeddingDim_closure_coprime_pair {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hab : a.Coprime b) : (closure ({a, b} : Set ℕ)).numericalEmbeddingDim = 2 := by
  have hne : a ≠ b := fun h ↦ by
    subst h; have h1 : a ∣ Nat.gcd a a := Nat.dvd_gcd (dvd_refl a) (dvd_refl a)
    rw [hab.gcd_eq_one] at h1; have := Nat.dvd_one.mp h1; omega
  rw [numericalEmbeddingDim_def, minimalGenerators_closure_coprime_pair ha hb hab,
    Set.ncard_pair hne]

end EmbeddingDimension

section SmallElementsAndType

variable {S : AddSubmonoid ℕ}

/-- The set `N(S) = {s ∈ S | (s : ℤ) < F(S)}` of *left* (or *small*, *sporadic*) elements of
`S ≤ ℕ`. -/
def numericalLeftElements (S : AddSubmonoid ℕ) : Set ℕ :=
  {s ∈ S | (s : ℤ) < S.numericalFrobenius}

/-- Definitional unfolding of `AddSubmonoid.numericalLeftElements`. -/
theorem numericalLeftElements_def (S : AddSubmonoid ℕ) :
    S.numericalLeftElements = {s ∈ S | (s : ℤ) < S.numericalFrobenius} := rfl

@[simp, grind =] theorem mem_numericalLeftElements_iff {s : ℕ} :
    s ∈ S.numericalLeftElements ↔ s ∈ S ∧ (s : ℤ) < S.numericalFrobenius := Iff.rfl

/-- For every `S : AddSubmonoid ℕ`, `S.numericalLeftElements` equals
`(S : Set ℕ) ∩ Set.Iio S.numericalConductor`. -/
theorem numericalLeftElements_eq_inter_Iio (S : AddSubmonoid ℕ) :
    S.numericalLeftElements = (S : Set ℕ) ∩ Set.Iio S.numericalConductor := by
  have hF := numericalFrobenius_add_one S
  rcases Nat.eq_zero_or_pos S.numericalConductor with hc0 | hcpos
  · ext s; simp [hc0]; omega
  · have hF_nat : S.numericalFrobenius = ((S.numericalConductor - 1 : ℕ) : ℤ) := by omega
    have hnot := ((numericalFrobenius_eq_natCast_iff S (S.numericalConductor - 1)).mp hF_nat).1
    ext s; simp only [mem_numericalLeftElements_iff, Set.mem_inter_iff, SetLike.mem_coe,
      Set.mem_Iio, hF_nat]
    refine ⟨fun ⟨hs, _⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, _⟩ ↦ ⟨hs, ?_⟩⟩
    have : s ≠ S.numericalConductor - 1 := fun heq ↦ hnot (heq ▸ hs)
    omega

/-- The number `n(S) = |N(S)|` of left (small / sporadic) elements of `S : AddSubmonoid ℕ`. -/
noncomputable def numericalLeftCard (S : AddSubmonoid ℕ) : ℕ := S.numericalLeftElements.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalLeftCard`. -/
theorem numericalLeftCard_def (S : AddSubmonoid ℕ) :
    S.numericalLeftCard = S.numericalLeftElements.ncard := rfl

/-- The full submonoid `⊤ = ℕ` has no left elements (`N(ℕ) = ∅`). -/
@[simp] theorem numericalLeftElements_top : (⊤ : AddSubmonoid ℕ).numericalLeftElements = ∅ := by
  ext s; simp

/-- The full submonoid `⊤ = ℕ` has `0` left elements (`n(ℕ) = 0`). -/
@[simp] theorem numericalLeftCard_top : (⊤ : AddSubmonoid ℕ).numericalLeftCard = 0 := by
  simp [numericalLeftCard_def]

/-- Every numerical semigroup `S` has finitely many small elements. -/
theorem IsNumericalSemigroup.finite_numericalLeftElements (hS : S.IsNumericalSemigroup) :
    S.numericalLeftElements.Finite := by
  by_cases htop : S = ⊤
  · subst htop; simp
  · rw [numericalLeftElements_eq_inter_Iio]
    exact Set.Finite.of_finite_image
      (hS.finite_numericalGaps.subset (mapsTo_sub_numericalConductor_sub_one hS htop).image_subset)
      (injOn_sub_numericalConductor_sub_one hS htop)

/-- Partition identity `c(S) = g(S) + n(S)` for any numerical semigroup `S`. -/
theorem IsNumericalSemigroup.numericalConductor_eq_numericalGenus_add_numericalLeftCard
    (hS : S.IsNumericalSemigroup) :
    S.numericalConductor = S.numericalGenus + S.numericalLeftCard := by
  rw [numericalLeftCard_def, numericalLeftElements_eq_inter_Iio]
  exact numericalConductor_eq_numericalGenus_add_ncard hS

/-- Integer partition identity `F(S) + 1 = g(S) + n(S)` for any numerical semigroup `S`. -/
theorem IsNumericalSemigroup.numericalFrobenius_add_one_eq_numericalGenus_add_numericalLeftCard
    (hS : S.IsNumericalSemigroup) :
    S.numericalFrobenius + 1 = (S.numericalGenus : ℤ) + S.numericalLeftCard := by
  have h1 := numericalFrobenius_add_one S
  have h2 := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
  omega

/-- The set `PF(S) = {g ∈ Δ(S) | ∀ s ∈ S, 0 < s → g + s ∈ S}` of *pseudo-Frobenius numbers* of `S`.
-/
def numericalPseudoFrobenius (S : AddSubmonoid ℕ) : Set ℕ :=
  {g ∈ S.numericalGaps | ∀ s ∈ S, 0 < s → g + s ∈ S}

/-- Definitional unfolding of `AddSubmonoid.numericalPseudoFrobenius`. -/
theorem numericalPseudoFrobenius_def (S : AddSubmonoid ℕ) :
    S.numericalPseudoFrobenius = {g ∈ S.numericalGaps | ∀ s ∈ S, 0 < s → g + s ∈ S} := rfl

@[simp, grind =] theorem mem_numericalPseudoFrobenius_iff {g : ℕ} :
    g ∈ S.numericalPseudoFrobenius ↔ g ∉ S ∧ ∀ s ∈ S, 0 < s → g + s ∈ S := by
  simp [numericalPseudoFrobenius_def]

private lemma mem_numericalPseudoFrobenius_iff_minimalGenerators {g : ℕ} :
    g ∈ S.numericalPseudoFrobenius ↔ g ∉ S ∧ ∀ a ∈ S.minimalGenerators, g + a ∈ S := by
  rw [mem_numericalPseudoFrobenius_iff]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h s hs hpos ↦ ?_⟩
  · obtain ⟨haS, hapos, _⟩ := (isMinimalGenerator_iff S a).mp ha
    exact h a haS hapos
  · have hrec : ∀ t ∈ closure S.minimalGenerators, t = 0 ∨ g + t ∈ S := fun t ht ↦ by
      induction ht using closure_induction with
      | mem a ha => exact Or.inr (h a ha)
      | zero => exact Or.inl rfl
      | add x y _ hy ihx ihy =>
        rcases ihx with rfl | hgx
        · simpa using ihy
        · rw [← add_assoc]; exact Or.inr (S.add_mem hgx (S.closure_minimalGenerators ▸ hy))
    rcases hrec s (S.closure_minimalGenerators.symm ▸ hs) with rfl | hgs
    · exact (lt_irrefl 0 hpos).elim
    · exact hgs

/-- The *Cohen–Macaulay type* `t(S) = |PF(S)|` of `S : AddSubmonoid ℕ`. -/
noncomputable def numericalCMType (S : AddSubmonoid ℕ) : ℕ := S.numericalPseudoFrobenius.ncard

/-- Definitional unfolding of `AddSubmonoid.numericalCMType`. -/
theorem numericalCMType_def (S : AddSubmonoid ℕ) :
    S.numericalCMType = S.numericalPseudoFrobenius.ncard := rfl

/-- The full submonoid `⊤ = ℕ` has empty pseudo-Frobenius set (`PF(ℕ) = ∅`). -/
@[simp]
theorem numericalPseudoFrobenius_top : (⊤ : AddSubmonoid ℕ).numericalPseudoFrobenius = ∅ := by
  ext g; simp

/-- The full submonoid `⊤ = ℕ` has Cohen–Macaulay type `0` (`t(ℕ) = 0`). -/
@[simp] theorem numericalCMType_top : (⊤ : AddSubmonoid ℕ).numericalCMType = 0 := by
  simp [numericalCMType_def]

/-- Every numerical semigroup `S` has a finite pseudo-Frobenius set. -/
theorem IsNumericalSemigroup.finite_numericalPseudoFrobenius (hS : S.IsNumericalSemigroup) :
    S.numericalPseudoFrobenius.Finite := hS.finite_numericalGaps.subset fun _ hg ↦ hg.1

/-- For any proper numerical semigroup `S ≠ ⊤`, `S.numericalFrobenius.toNat ∈ PF(S)`. -/
theorem numericalFrobenius_toNat_mem_numericalPseudoFrobenius (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : S.numericalFrobenius.toNat ∈ S.numericalPseudoFrobenius := by
  have hcpos : 0 < S.numericalConductor := numericalConductor_pos hS hne
  have hF := numericalFrobenius_add_one S
  rw [show S.numericalFrobenius.toNat = S.numericalConductor - 1 by omega]
  exact mem_numericalPseudoFrobenius_iff.mpr ⟨numericalConductor_sub_one_notMem hS hne,
    fun _ _ _ ↦ mem_of_numericalConductor_le hS (by omega)⟩

/-- Every proper numerical semigroup `S ≠ ⊤` has positive type `0 < t(S)`. -/
theorem IsNumericalSemigroup.numericalCMType_pos_of_ne_top (hS : S.IsNumericalSemigroup)
    (hne : S ≠ ⊤) : 0 < S.numericalCMType :=
  (Set.ncard_pos hS.finite_numericalPseudoFrobenius).mpr
    ⟨_, numericalFrobenius_toNat_mem_numericalPseudoFrobenius hS hne⟩

/-- The set `Max^*_S(Ap(S, a))` of nonzero elements of `S.aperySet a` maximal under `≤_S`. -/
def aperyMaximalElements (S : AddSubmonoid ℕ) (a : ℕ) : Set ℕ :=
  {w ∈ S.aperySet a | w ≠ 0 ∧ ∀ s ∈ S, 0 < s → w + s ∉ S.aperySet a}

/-- Definitional unfolding of `AddSubmonoid.aperyMaximalElements`. -/
theorem aperyMaximalElements_def (S : AddSubmonoid ℕ) (a : ℕ) :
    S.aperyMaximalElements a =
      {w ∈ S.aperySet a | w ≠ 0 ∧ ∀ s ∈ S, 0 < s → w + s ∉ S.aperySet a} := rfl

@[simp, grind =]
theorem mem_aperyMaximalElements_iff {a w : ℕ} :
    w ∈ S.aperyMaximalElements a ↔
      w ∈ S.aperySet a ∧ w ≠ 0 ∧ ∀ s ∈ S, 0 < s → w + s ∉ S.aperySet a := Iff.rfl

/-- **Apéry-maximal characterization of pseudo-Frobenius numbers**: shifting by `m(S)` maps
`S.numericalPseudoFrobenius` bijectively onto `S.aperyMaximalElements S.numericalMultiplicity`. -/
theorem IsNumericalSemigroup.bijOn_add_multiplicity_numericalPseudoFrobenius
    (hS : S.IsNumericalSemigroup) :
    Set.BijOn (· + S.numericalMultiplicity) S.numericalPseudoFrobenius
      (S.aperyMaximalElements S.numericalMultiplicity) := by
  let m := S.numericalMultiplicity
  have hm_mem : m ∈ S := numericalMultiplicity_mem hS
  have hm_pos : 0 < m := numericalMultiplicity_pos hS
  refine ⟨fun g hg ↦ ?_, fun g₁ _ g₂ _ h ↦ Nat.add_right_cancel h, fun w hw ↦ ?_⟩
  · dsimp only
    rw [mem_numericalPseudoFrobenius_iff] at hg
    refine mem_aperyMaximalElements_iff.mpr ⟨mem_aperySet_iff_sub.mpr
      ⟨hg.2 m hm_mem hm_pos, fun _ ↦ by simpa using hg.1⟩, by omega, fun s hs hspos hap ↦ ?_⟩
    have hsub := (mem_aperySet_iff_sub.mp hap).2 (by omega)
    rw [show g + m + s - m = g + s by omega] at hsub
    exact hsub (hg.2 s hs hspos)
  · obtain ⟨hw_ap, hw_ne0, hw_max⟩ := mem_aperyMaximalElements_iff.mp hw
    have hmw : m ≤ w := numericalMultiplicity_le (aperySet_subset hw_ap) (Nat.pos_of_ne_zero hw_ne0)
    refine ⟨w - m, mem_numericalPseudoFrobenius_iff.mpr ⟨(mem_aperySet_iff_sub.mp hw_ap).2 hmw,
      fun s hs hspos ↦ ?_⟩, Nat.sub_add_cancel hmw⟩
    have hnot := mem_aperySet_iff_sub.not.mp (hw_max s hs hspos)
    push Not at hnot
    have hsub_mem : w + s - m ∈ S := (hnot (S.add_mem (aperySet_subset hw_ap) hs)).2
    rwa [show w + s - m = w - m + s by omega] at hsub_mem

/-- The type `t(S)` of a numerical semigroup `S` equals `(S.aperyMaximalElements m(S)).ncard`. -/
theorem IsNumericalSemigroup.numericalCMType_eq_ncard_aperyMaximalElements
    (hS : S.IsNumericalSemigroup) :
    S.numericalCMType = (S.aperyMaximalElements S.numericalMultiplicity).ncard :=
  hS.bijOn_add_multiplicity_numericalPseudoFrobenius.ncard_eq

/-- For every numerical semigroup `S`, `t(S) ≤ m(S) - 1`. -/
theorem IsNumericalSemigroup.numericalCMType_le_numericalMultiplicity_sub_one
    (hS : S.IsNumericalSemigroup) : S.numericalCMType ≤ S.numericalMultiplicity - 1 := by
  let m := S.numericalMultiplicity
  have hsub : S.aperyMaximalElements m ⊆ S.aperySet m \ {0} := fun _ hw ↦
    ⟨hw.1, Set.mem_singleton_iff.not.mpr hw.2.1⟩
  have hcard : (S.aperySet m).ncard = m := by
    rw [← Nat.card_coe_set_eq, hS.natCard_aperySet (numericalMultiplicity_mem hS)]
  rw [hS.numericalCMType_eq_ncard_aperyMaximalElements]
  exact (Set.ncard_le_ncard hsub (hS.finite_aperySet (n := m)).sdiff).trans
    (by rw [Set.ncard_sdiff_singleton_of_mem (zero_mem_aperySet (numericalMultiplicity_pos hS).ne'),
      hcard])

/-- **Fröberg–Gottlieb–Häggkvist type inequality** (1987): `g(S) ≤ t(S) * n(S)` for every numerical
semigroup `S`. -/
theorem IsNumericalSemigroup.numericalGenus_le_numericalCMType_mul_numericalLeftCard
    (hS : S.IsNumericalSemigroup) :
    S.numericalGenus ≤ S.numericalCMType * S.numericalLeftCard := by
  let sMax : ℕ → ℕ := fun g ↦ sSup {s : ℕ | s ∈ S ∧ g + s ∉ S}
  let φ : ℕ → ℕ × ℕ := fun g ↦ (g + sMax g, sMax g)
  have hmaps : Set.MapsTo φ S.numericalGaps
      (S.numericalPseudoFrobenius ×ˢ S.numericalLeftElements) := fun g hg ↦ by
    let A := {s : ℕ | s ∈ S ∧ g + s ∉ S}
    have hg_not : g ∉ S := (mem_numericalGaps S).mp hg
    have hsub : A ⊆ Set.Iio S.numericalConductor := fun s hs ↦ by
      rw [Set.mem_Iio]; by_contra hge
      exact hs.2 (mem_of_numericalConductor_le hS (by omega))
    have hfinA : A.Finite := (Set.finite_lt_nat S.numericalConductor).subset hsub
    have hmax : sMax g ∈ A := Nat.sSup_mem ⟨0, S.zero_mem, by simpa using hg_not⟩ hfinA.bddAbove
    refine ⟨mem_numericalPseudoFrobenius_iff.mpr ⟨hmax.2, fun t ht htpos ↦ ?_⟩, ?_⟩
    · by_contra hgt_not
      have hle : sMax g + t ≤ sMax g :=
        le_csSup hfinA.bddAbove ⟨S.add_mem hmax.1 ht, by rwa [← add_assoc]⟩
      omega
    · rw [numericalLeftElements_eq_inter_Iio]; exact ⟨hmax.1, hsub hmax⟩
  have hinj : Set.InjOn φ S.numericalGaps := fun g₁ _ g₂ _ h ↦ by
    have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; dsimp [φ] at h1 h2; omega
  rw [numericalGenus_def, numericalCMType_def, numericalLeftCard_def, ← Set.ncard_prod]
  exact Set.ncard_le_ncard_of_injOn φ hmaps hinj
    (hS.finite_numericalPseudoFrobenius.prod hS.finite_numericalLeftElements)

end SmallElementsAndType

section WilfConjectureAndSpecialCases

variable {S : AddSubmonoid ℕ}

/-- Object-wise **Wilf's inequality** (`WilfConjectureFor S`, H. S. Wilf, *"A circle-of-lights
algorithm for the 'money-changing problem'"*, Amer. Math. Monthly 85 (1978), 562–565):
`e(S) * g(S) ≤ (e(S) - 1) * c(S)`. -/
def WilfConjectureFor (S : AddSubmonoid ℕ) : Prop :=
  S.numericalEmbeddingDim * S.numericalGenus ≤
    (S.numericalEmbeddingDim - 1) * S.numericalConductor

/-- Definitional unfolding of `AddSubmonoid.WilfConjectureFor`. -/
theorem wilfConjectureFor_def (S : AddSubmonoid ℕ) : S.WilfConjectureFor ↔
    S.numericalEmbeddingDim * S.numericalGenus ≤
      (S.numericalEmbeddingDim - 1) * S.numericalConductor :=
  Iff.rfl

/-- Characterization of `AddSubmonoid.WilfConjectureFor`. -/
@[grind =] theorem wilfConjectureFor_iff : S.WilfConjectureFor ↔
    S.numericalEmbeddingDim * S.numericalGenus ≤
      (S.numericalEmbeddingDim - 1) * S.numericalConductor :=
  Iff.rfl

/-- Conditional instantiation of `WilfConjecture` at any numerical semigroup `S`. -/
theorem WilfConjecture.wilfConjectureFor (hW : WilfConjecture) (hS : S.IsNumericalSemigroup) :
    S.WilfConjectureFor := by
  have hcond : S.numericalConductor ≤ S.embeddingDimension * S.sporadicCount :=
    ((isWilfNumerical_iff_conductor S).mp (hW.isWilfNumerical hS)).2
  have he : S.embeddingDimension = S.numericalEmbeddingDim := rfl
  have hn : S.sporadicCount = S.numericalLeftCard := by
    rw [sporadicCount_def, sporadicSet_def, numericalLeftCard_def,
      numericalLeftElements_eq_inter_Iio]
  have hpart := hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard
  have hpos : 1 ≤ S.numericalEmbeddingDim := hS.numericalEmbeddingDim_pos
  rw [he, hn] at hcond
  rw [wilfConjectureFor_iff, hpart, mul_add]
  have hmul : S.numericalEmbeddingDim * S.numericalGenus =
      (S.numericalEmbeddingDim - 1) * S.numericalGenus + S.numericalGenus := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, add_mul, one_mul]
  have hmul2 : S.numericalEmbeddingDim * S.numericalLeftCard =
      (S.numericalEmbeddingDim - 1) * S.numericalLeftCard + S.numericalLeftCard := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, add_mul, one_mul]
  omega

/-- Frobenius-number reformulation: `e(S) * g(S) ≤ (e(S) - 1) * (F(S) + 1)` in `ℤ`. -/
theorem IsNumericalSemigroup.wilfConjectureFor_iff_frobenius (hS : S.IsNumericalSemigroup) :
    S.WilfConjectureFor ↔ (S.numericalEmbeddingDim : ℤ) * S.numericalGenus ≤
      ((S.numericalEmbeddingDim : ℤ) - 1) * (S.numericalFrobenius + 1) := by
  have he : 1 ≤ S.numericalEmbeddingDim := hS.numericalEmbeddingDim_pos
  rw [wilfConjectureFor_iff, numericalFrobenius_add_one,
    show (S.numericalEmbeddingDim : ℤ) - 1 = ((S.numericalEmbeddingDim - 1 : ℕ) : ℤ) by omega]
  exact_mod_cast Iff.rfl

/-- Left-element reformulation of `WilfConjectureFor`: `g(S) ≤ (e(S) - 1) * n(S)`. -/
theorem IsNumericalSemigroup.wilfConjectureFor_iff_numericalLeftCard
    (hS : S.IsNumericalSemigroup) :
    S.WilfConjectureFor ↔
      S.numericalGenus ≤ (S.numericalEmbeddingDim - 1) * S.numericalLeftCard := by
  have he : 1 ≤ S.numericalEmbeddingDim := hS.numericalEmbeddingDim_pos
  rw [wilfConjectureFor_iff, hS.numericalConductor_eq_numericalGenus_add_numericalLeftCard,
    mul_add]
  have hmul : S.numericalEmbeddingDim * S.numericalGenus =
      (S.numericalEmbeddingDim - 1) * S.numericalGenus + S.numericalGenus := by
    conv_lhs => rw [← Nat.sub_add_cancel he, add_mul, one_mul]
  omega

/-- Assuming `WilfConjecture`, every numerical semigroup `S` satisfies
`g(S) ≤ (e(S) - 1) * n(S)`. -/
theorem WilfConjecture.numericalGenus_le_mul_numericalLeftCard (hW : WilfConjecture)
    (hS : S.IsNumericalSemigroup) :
    S.numericalGenus ≤ (S.numericalEmbeddingDim - 1) * S.numericalLeftCard :=
  hS.wilfConjectureFor_iff_numericalLeftCard.mp (hW.wilfConjectureFor hS)

/-- The full numerical semigroup `⊤ = ℕ` satisfies Wilf's inequality (`0 ≤ 0`). -/
@[simp] theorem wilfConjectureFor_top : (⊤ : AddSubmonoid ℕ).WilfConjectureFor := by
  simp [wilfConjectureFor_iff]

/-- Every numerical semigroup with `t(S) < e(S)` (`t(S) + 1 ≤ e(S)`) obeys Wilf's inequality. -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalCMType_lt
    (hS : S.IsNumericalSemigroup) (ht : S.numericalCMType < S.numericalEmbeddingDim) :
    S.WilfConjectureFor :=
  hS.wilfConjectureFor_iff_numericalLeftCard.mpr <|
    hS.numericalGenus_le_numericalCMType_mul_numericalLeftCard.trans
      (Nat.mul_le_mul_right S.numericalLeftCard (Nat.le_sub_one_of_lt ht))

/-- Every symmetric numerical semigroup satisfies Wilf's inequality. -/
theorem IsSymmetricNumerical.wilfConjectureFor (hS : S.IsSymmetricNumerical) :
    S.WilfConjectureFor := by
  by_cases htop : S = ⊤
  · subst htop; exact wilfConjectureFor_top
  · obtain ⟨hnum, hc⟩ := (isSymmetricNumerical_iff S).mp hS
    have he2 : 2 ≤ S.numericalEmbeddingDim := hnum.two_le_numericalEmbeddingDim_of_ne_top htop
    have hpart := hnum.numericalConductor_eq_numericalGenus_add_numericalLeftCard
    rw [hnum.wilfConjectureFor_iff_numericalLeftCard,
      show S.numericalGenus = S.numericalLeftCard by omega]
    exact le_mul_of_one_le_left (Nat.zero_le _) (by omega)

/-- Every numerical semigroup of maximal embedding dimension `e(S) = m(S)` satisfies Wilf's
inequality (`t(S) ≤ m(S) - 1 < e(S)`). -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalEmbeddingDim_eq_multiplicity
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = S.numericalMultiplicity) :
    S.WilfConjectureFor := by
  have hm_pos : 0 < S.numericalMultiplicity := numericalMultiplicity_pos hS
  have ht := hS.numericalCMType_le_numericalMultiplicity_sub_one
  exact hS.wilfConjectureFor_of_numericalCMType_lt (by omega)

/-- Every numerical semigroup `S` satisfying `S.IsMaximalEmbeddingDimension` obeys Wilf's
inequality. -/
theorem IsMaximalEmbeddingDimension.wilfConjectureFor (hS : S.IsMaximalEmbeddingDimension) :
    S.WilfConjectureFor :=
  hS.isNumericalSemigroup.wilfConjectureFor_of_numericalEmbeddingDim_eq_multiplicity
    ((numericalEmbeddingDim_def S).trans hS.ncard_minimalGenerators)

end WilfConjectureAndSpecialCases

section EmbeddingDimensionLeThree

variable {S : AddSubmonoid ℕ}

private lemma sub_mul_add_eq {m n k : ℕ} (h : n ≤ m) : (m - n) * k + n * k = m * k := by
  rw [← add_mul, Nat.sub_add_cancel h]

private lemma eq_insert_of_sdiff_singleton_eq {α : Type*} {s t : Set α} {a : α} (ha : a ∈ s)
    (h : s \ {a} = t) : s = insert a t := by
  ext x
  rcases eq_or_ne x a with rfl | hne
  · simp [ha]
  · simpa [Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff, hne] using Set.ext_iff.mp h x

/-- Every `2`-generated numerical semigroup (`e(S) = 2`) has type `t(S) ≤ 1`. -/
theorem IsNumericalSemigroup.numericalCMType_le_one_of_numericalEmbeddingDim_eq_two
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 2) : S.numericalCMType ≤ 1 := by
  let a := S.numericalMultiplicity
  have ha_mem : a ∈ S.minimalGenerators := hS.multiplicity_mem_minimalGenerators
  have hcard1 : (S.minimalGenerators \ {a}).ncard = 1 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha_mem, ← numericalEmbeddingDim_def, he]
  obtain ⟨b, hb_eq⟩ := Set.ncard_eq_one.mp hcard1
  have hG : S.minimalGenerators = {a, b} := eq_insert_of_sdiff_singleton_eq ha_mem hb_eq
  obtain ⟨hb_mem, hb_pos, _⟩ := (isMinimalGenerator_iff S b).mp
    (by rw [← mem_minimalGenerators_iff, hG]; exact Set.mem_insert_of_mem a rfl)
  have hclos : closure ({a, b} : Set ℕ) = S := by rw [← hG, S.closure_minimalGenerators]
  have hap_eq : S.aperySet a = (fun k ↦ k * b) '' Set.Iio a :=
    hclos ▸ aperySet_closure_pair ((isNumericalSemigroup_closure_pair_iff a b).mp (hclos ▸ hS))
  have hsub : S.aperyMaximalElements a ⊆ {(a - 1) * b} := fun w hw ↦ by
    obtain ⟨hw_ap, _, hw_max⟩ := mem_aperyMaximalElements_iff.mp hw
    obtain ⟨k, hk_lt, rfl⟩ := hap_eq ▸ hw_ap
    have hk_a : k < a := hk_lt
    rw [Set.mem_singleton_iff]
    rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt hk_a) with rfl | hk_lt'
    · rfl
    · exact (hw_max b hb_mem hb_pos
        (hap_eq.symm ▸ ⟨k + 1, Set.mem_Iio.mpr (by omega), by ring⟩)).elim
  rw [hS.numericalCMType_eq_ncard_aperyMaximalElements]
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

private lemma mem_closure_pair_mul {u v n : ℕ} :
    n ∈ closure ({u, v} : Set ℕ) ↔ ∃ x y : ℕ, n = x * u + y * v := by
  rw [mem_closure_pair]; simp only [smul_eq_mul, eq_comm]

private lemma mem_closure_triple_mul {u v w n : ℕ} :
    n ∈ closure ({u, v, w} : Set ℕ) ↔ ∃ x y z : ℕ, n = x * u + y * v + z * w := by
  constructor
  · intro hn
    induction hn using closure_induction with
    | mem t ht =>
      rcases ht with rfl | rfl | rfl
      exacts [⟨1, 0, 0, by simp⟩, ⟨0, 1, 0, by simp⟩, ⟨0, 0, 1, by simp⟩]
    | zero => exact ⟨0, 0, 0, by simp⟩
    | add _ _ _ _ ih1 ih2 =>
      obtain ⟨x₁, y₁, z₁, rfl⟩ := ih1; obtain ⟨x₂, y₂, z₂, rfl⟩ := ih2
      exact ⟨x₁ + x₂, y₁ + y₂, z₁ + z₂, by ring⟩
  · rintro ⟨x, y, z, rfl⟩
    have hm : ∀ k (t : ℕ), t ∈ ({u, v, w} : Set ℕ) → k * t ∈ closure ({u, v, w} : Set ℕ) :=
      fun k t ht ↦ by rw [← smul_eq_mul]; exact nsmul_mem (subset_closure ht) k
    exact add_mem (add_mem (hm x u (by simp)) (hm y v (by simp))) (hm z w (by simp))

private lemma notMem_aperySet_of_eq_add_mul {a b c w x y z : ℕ}
    (hclos : closure ({a, b, c} : Set ℕ) = S) (hx : 1 ≤ x)
    (hw : w = x * a + y * b + z * c) : w ∉ S.aperySet a := by
  rw [mem_aperySet_iff_sub]; rintro ⟨_, hsub⟩
  have hale : a ≤ w := by have : 1 * a ≤ x * a := Nat.mul_le_mul_right a hx; omega
  refine hsub hale (hclos ▸ mem_closure_triple_mul.mpr ⟨x - 1, y, z, ?_⟩)
  have := sub_mul_add_eq hx (k := a); omega

private lemma exists_minimalGenerators_triple (hS : S.IsNumericalSemigroup)
    (he : S.numericalEmbeddingDim = 3) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ closure ({S.numericalMultiplicity, b, c} : Set ℕ) = S := by
  let a := S.numericalMultiplicity
  have ha_mem : a ∈ S.minimalGenerators := hS.multiplicity_mem_minimalGenerators
  have hcard2 : (S.minimalGenerators \ {a}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem ha_mem, ← numericalEmbeddingDim_def, he]
  obtain ⟨b, c, _, hbc⟩ := Set.ncard_eq_two.mp hcard2
  have hG : S.minimalGenerators = {a, b, c} := eq_insert_of_sdiff_singleton_eq ha_mem hbc
  have hb_in : b ∈ S.minimalGenerators := hG ▸ Set.mem_insert_of_mem a (Set.mem_insert b {c})
  have hc_in : c ∈ S.minimalGenerators :=
    hG ▸ Set.mem_insert_of_mem a (Set.mem_insert_of_mem b rfl)
  exact ⟨b, c, ((isMinimalGenerator_iff S b).mp hb_in).2.1,
    ((isMinimalGenerator_iff S c).mp hc_in).2.1, by rw [← hG, S.closure_minimalGenerators]⟩

private lemma apery_box_down {a b c y₁ y₂ z₁ z₂ : ℕ}
    (hclos : closure ({a, b, c} : Set ℕ) = S) (hy : y₁ ≤ y₂) (hz : z₁ ≤ z₂)
    (hap₂ : y₂ * b + z₂ * c ∈ S.aperySet a)
    (hy₂ : sInf {y : ℕ | ∃ z : ℕ, y₂ * b + z₂ * c = y * b + z * c} = y₂) :
    y₁ * b + z₁ * c ∈ S.aperySet a ∧
      sInf {y : ℕ | ∃ z : ℕ, y₁ * b + z₁ * c = y * b + z * c} = y₁ := by
  have hsub_y := sub_mul_add_eq hy (k := b)
  have hsub_z := sub_mul_add_eq hz (k := c)
  have hshiftS : (y₂ - y₁) * b + (z₂ - z₁) * c ∈ S :=
    hclos ▸ mem_closure_triple_mul.mpr ⟨0, y₂ - y₁, z₂ - z₁, by simp⟩
  have hw₁S : y₁ * b + z₁ * c ∈ S := hclos ▸ mem_closure_triple_mul.mpr ⟨0, y₁, z₁, by simp⟩
  have hap₁ : y₁ * b + z₁ * c ∈ S.aperySet a :=
    mem_aperySet_iff_sub.mpr ⟨hw₁S, fun hale hsub₁ ↦
      (mem_aperySet_iff_sub.mp hap₂).2 (by omega) (by
        rw [show y₂ * b + z₂ * c - a = (y₁ * b + z₁ * c - a) +
          ((y₂ - y₁) * b + (z₂ - z₁) * c) by omega]
        exact S.add_mem hsub₁ hshiftS)⟩
  refine ⟨hap₁, le_antisymm (Nat.sInf_le ⟨z₁, rfl⟩) ?_⟩
  by_contra hlt₁
  let u₀ := sInf {y : ℕ | ∃ z : ℕ, y₁ * b + z₁ * c = y * b + z * c}
  obtain ⟨u, hu⟩ := Nat.sInf_mem (s := {y : ℕ | ∃ z : ℕ, y₁ * b + z₁ * c = y * b + z * c})
    ⟨y₁, z₁, rfl⟩
  change y₁ * b + z₁ * c = u₀ * b + u * c at hu
  have hrep₂ : y₂ * b + z₂ * c = (u₀ + (y₂ - y₁)) * b + (u + (z₂ - z₁)) * c := by
    calc
      y₂ * b + z₂ * c = (y₁ * b + z₁ * c) + (y₂ - y₁) * b + (z₂ - z₁) * c := by omega
      _ = (u₀ * b + u * c) + (y₂ - y₁) * b + (z₂ - z₁) * c := by rw [hu]
      _ = (u₀ + (y₂ - y₁)) * b + (u + (z₂ - z₁)) * c := by ring
  have hle₂ := Nat.sInf_le (s := {y : ℕ | ∃ z : ℕ, y₂ * b + z₂ * c = y * b + z * c})
    ⟨u + (z₂ - z₁), hrep₂⟩
  change ¬ y₁ ≤ u₀ at hlt₁; omega

private lemma exists_mul_eq_of_apery_drop {a b c c₂ ystar : ℕ}
    (hclos : closure ({a, b, c} : Set ℕ) = S) (hb_pos : 0 < b)
    (hc₂_min : ∀ k : ℕ, 0 < k → k < c₂ → k * b ∉ closure ({a, c} : Set ℕ))
    (yMin colHeight : ℕ → ℕ)
    (hyMin_def : ∀ w, yMin w = sInf {y : ℕ | ∃ z : ℕ, w = y * b + z * c})
    (hnot_inBox : ∀ y, ¬ (y * b + colHeight y * c ∈ S.aperySet a ∧
      yMin (y * b + colHeight y * c) = y))
    (hcol_le : ∀ y z, ¬ (y * b + z * c ∈ S.aperySet a ∧ yMin (y * b + z * c) = y) →
      colHeight y ≤ z)
    (hystar : ystar < c₂) (hz0 : colHeight ystar < colHeight 0)
    (hprev : ∀ y < ystar, colHeight ystar < colHeight y) :
    ∃ x : ℕ, 1 ≤ x ∧ ystar * b + colHeight ystar * c = x * a := by
  let zstar := colHeight ystar
  have hy_eq : yMin (ystar * b + zstar * c) = ystar := by
    have hle : yMin (ystar * b + zstar * c) ≤ ystar := by
      rw [hyMin_def]; exact Nat.sInf_le ⟨zstar, rfl⟩
    by_contra hne
    let y' := yMin (ystar * b + zstar * c)
    have hlt : y' < ystar := lt_of_le_of_ne hle hne
    obtain ⟨z', hz'⟩ : ∃ z : ℕ, ystar * b + zstar * c = y' * b + z * c := by
      dsimp [y']; rw [hyMin_def]
      exact Nat.sInf_mem (s := {y : ℕ | ∃ z : ℕ, ystar * b + zstar * c = y * b + z * c})
        ⟨ystar, zstar, rfl⟩
    have hyb_lt : y' * b < ystar * b := Nat.mul_lt_mul_of_pos_right hlt hb_pos
    have hzz_lt : zstar < z' := by
      by_contra hle_z; have := Nat.mul_le_mul_right c (by omega : z' ≤ zstar); omega
    have := sub_mul_add_eq hlt.le (k := b); have := sub_mul_add_eq hzz_lt.le (k := c)
    exact hc₂_min (ystar - y') (by omega) (by omega)
      (mem_closure_pair_mul.mpr ⟨0, z' - zstar, by omega⟩)
  have hnot_ap : ystar * b + zstar * c ∉ S.aperySet a := fun hap ↦ hnot_inBox ystar ⟨hap, hy_eq⟩
  have hmemS : ystar * b + zstar * c ∈ S :=
    hclos ▸ mem_closure_triple_mul.mpr ⟨0, ystar, zstar, by simp⟩
  have hnot_sub := mem_aperySet_iff_sub.not.mp hnot_ap
  push Not at hnot_sub
  obtain ⟨hale, hsub_mem⟩ := hnot_sub hmemS
  obtain ⟨x₀, y₁, z₁, hx₀⟩ := mem_closure_triple_mul.mp (hclos.symm ▸ hsub_mem)
  let x := x₀ + 1
  have hx1 : 1 ≤ x := Nat.succ_pos x₀
  have heq : ystar * b + zstar * c = x * a + y₁ * b + z₁ * c := by
    have hxa : x * a = x₀ * a + a := by rw [add_mul, one_mul]
    omega
  have hy₁_lt : y₁ < ystar := by
    by_contra hy₁_ge
    have := sub_mul_add_eq (Nat.not_lt.mp hy₁_ge) (k := b)
    have h0_not_ap : 0 * b + zstar * c ∉ S.aperySet a :=
      notMem_aperySet_of_eq_add_mul hclos hx1 (y := y₁ - ystar) (z := z₁) (by omega)
    have hcol0 := hcol_le 0 zstar fun h ↦ h0_not_ap h.1
    omega
  have hz₁_le : z₁ ≤ zstar := by
    by_contra hz₁_gt
    have := sub_mul_add_eq hy₁_lt.le (k := b)
    have := sub_mul_add_eq (Nat.le_of_lt (Nat.not_le.mp hz₁_gt)) (k := c)
    exact hc₂_min (ystar - y₁) (by omega) (by omega)
      (mem_closure_pair_mul.mpr ⟨x, z₁ - zstar, by omega⟩)
  have hdiff_eq : (ystar - y₁) * b + (zstar - z₁) * c = x * a + 0 * b + 0 * c := by
    have := sub_mul_add_eq hy₁_lt.le (k := b); have := sub_mul_add_eq hz₁_le (k := c); omega
  have hcol_diff : colHeight (ystar - y₁) ≤ zstar - z₁ :=
    hcol_le (ystar - y₁) (zstar - z₁) fun h ↦
      notMem_aperySet_of_eq_add_mul hclos hx1 hdiff_eq h.1
  have hy₁_zero : y₁ = 0 := by
    by_contra hy₁_ne; have := hprev (ystar - y₁) (by omega); omega
  subst hy₁_zero; simp only [tsub_zero] at hcol_diff
  have hz₁_zero : z₁ = 0 := by omega
  subst hz₁_zero; exact ⟨x, hx1, by simpa using heq⟩

/-- **Herzog–Johnson type bound** (1970): every numerical semigroup `S` of embedding dimension
`e(S) = 3` has Cohen–Macaulay type `t(S) ≤ 2`. -/
theorem IsNumericalSemigroup.numericalCMType_le_two_of_numericalEmbeddingDim_eq_three
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim = 3) : S.numericalCMType ≤ 2 := by
  let a := S.numericalMultiplicity
  have ha_pos : 0 < a := numericalMultiplicity_pos hS
  obtain ⟨b, c, hb_pos, hc_pos, hclos⟩ := exists_minimalGenerators_triple hS he
  change closure ({a, b, c} : Set ℕ) = S at hclos
  have hb_mem : b ∈ S := hclos ▸ subset_closure (by simp)
  have hc_mem : c ∈ S := hclos ▸ subset_closure (by simp)
  let P_c2 : Set ℕ := {k : ℕ | 0 < k ∧ k * b ∈ closure ({a, c} : Set ℕ)}
  let c₂ := sInf P_c2
  have hc₂_mem : c₂ ∈ P_c2 := Nat.sInf_mem ⟨a, ha_pos, mem_closure_pair_mul.mpr ⟨b, 0, by ring⟩⟩
  have hc₂_min : ∀ k : ℕ, 0 < k → k < c₂ → k * b ∉ closure ({a, c} : Set ℕ) :=
    fun k hk hlt hmem ↦ not_le.mpr hlt (Nat.sInf_le ⟨hk, hmem⟩)
  have hap_bc : ∀ w ∈ S.aperySet a, ∃ y z : ℕ, w = y * b + z * c := fun w hw ↦ by
    obtain ⟨x, y, z, hxyz⟩ := mem_closure_triple_mul.mp (hclos.symm ▸ aperySet_subset hw)
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨y, z, by simpa using hxyz⟩
    · exact (notMem_aperySet_of_eq_add_mul hclos (Nat.pos_of_ne_zero hx) hxyz hw).elim
  let yMin : ℕ → ℕ := fun w ↦ sInf {y : ℕ | ∃ z : ℕ, w = y * b + z * c}
  let zOf : ℕ → ℕ := fun w ↦ (w - yMin w * b) / c
  have hyz_spec : ∀ w ∈ S.aperySet a, w = yMin w * b + zOf w * c := fun w hw ↦ by
    obtain ⟨z, hz⟩ := Nat.sInf_mem (s := {y : ℕ | ∃ z : ℕ, w = y * b + z * c}) (hap_bc w hw)
    change w = yMin w * b + z * c at hz
    have hdiv : zOf w = z := by
      dsimp [zOf]; rw [show w - yMin w * b = z * c by omega, Nat.mul_div_left z hc_pos]
    rwa [hdiv]
  have hyMin_lt_c₂ : ∀ w ∈ S.aperySet a, yMin w < c₂ := by
    obtain ⟨r₁, r₃, hr⟩ := mem_closure_pair_mul.mp hc₂_mem.2
    have hc₂_pos : 0 < c₂ := hc₂_mem.1
    intro w hw; by_contra hge
    have hw_eq := hyz_spec w hw
    have hsplit := sub_mul_add_eq (Nat.not_lt.mp hge) (k := b)
    have hw_rew : w = r₁ * a + (yMin w - c₂) * b + (zOf w + r₃) * c := by
      conv_lhs => rw [hw_eq, ← hsplit, hr]
      ring
    rcases eq_or_ne r₁ 0 with rfl | hr₁
    · have := Nat.sInf_le (s := {y : ℕ | ∃ z : ℕ, w = y * b + z * c})
        ⟨zOf w + r₃, by simpa using hw_rew⟩
      change yMin w ≤ yMin w - c₂ at this; omega
    · exact notMem_aperySet_of_eq_add_mul hclos (Nat.pos_of_ne_zero hr₁) hw_rew hw
  let inBox : ℕ → ℕ → Prop := fun y z ↦ y * b + z * c ∈ S.aperySet a ∧ yMin (y * b + z * c) = y
  have hinBox_not_a : ∀ y : ℕ, ¬ inBox y a := fun y ⟨hap, _⟩ ↦
    notMem_aperySet_of_eq_add_mul hclos hc_pos (x := c) (y := y) (z := 0) (by ring) hap
  let colHeight : ℕ → ℕ := fun y ↦ sInf {z : ℕ | ¬ inBox y z}
  have hnot_inBox : ∀ y : ℕ, ¬ inBox y (colHeight y) :=
    fun y ↦ Nat.sInf_mem (s := {z : ℕ | ¬ inBox y z}) ⟨a, hinBox_not_a y⟩
  have hcol_le : ∀ y z : ℕ, ¬ inBox y z → colHeight y ≤ z := fun _ _ h ↦ Nat.sInf_le h
  have hinBox_iff : ∀ {y z : ℕ}, inBox y z ↔ z < colHeight y := fun {y z} ↦
    ⟨fun h ↦ by by_contra hge; exact hnot_inBox y (apery_box_down hclos le_rfl (by omega) h.1 h.2),
      fun hlt ↦ by by_contra hnot; exact not_le_of_gt hlt (hcol_le y z hnot)⟩
  have hcol_anti : Antitone colHeight := fun y₁ y₂ hy ↦ by
    by_contra hlt
    obtain ⟨h₁, h₂⟩ := hinBox_iff.mpr (by omega : colHeight y₁ < colHeight y₂)
    exact hnot_inBox y₁ (apery_box_down hclos hy le_rfl h₁ h₂)
  have hmax_props : ∀ w ∈ S.aperyMaximalElements a,
      yMin w < c₂ ∧ colHeight (yMin w) = zOf w + 1 ∧ colHeight (yMin w + 1) ≤ zOf w := by
    intro w hw
    obtain ⟨hw_ap, _, hw_max⟩ := mem_aperyMaximalElements_iff.mp hw
    have hw_eq := hyz_spec w hw_ap
    have hz_lt : zOf w < colHeight (yMin w) :=
      hinBox_iff.mp ⟨by rwa [← hw_eq], by rw [← hw_eq]⟩
    have hnot_c : ¬ inBox (yMin w) (zOf w + 1) := fun ⟨hap_c, _⟩ ↦ by
      rw [add_mul, one_mul, ← add_assoc, ← hw_eq] at hap_c
      exact hw_max c hc_mem hc_pos hap_c
    have hnot_b : ¬ inBox (yMin w + 1) (zOf w) := fun ⟨hap_b, _⟩ ↦ by
      have heq_wb : (yMin w + 1) * b + zOf w * c = w + b := by
        conv_rhs => rw [hw_eq]
        ring
      exact hw_max b hb_mem hb_pos (heq_wb ▸ hap_b)
    have hle_c := hcol_le _ _ hnot_c
    exact ⟨hyMin_lt_c₂ w hw_ap, by omega, hcol_le _ _ hnot_b⟩
  have hinj : Set.InjOn (fun w ↦ colHeight (yMin w)) (S.aperyMaximalElements a) := by
    intro w₁ hw₁ w₂ hw₂ heq_col
    dsimp only at heq_col
    obtain ⟨_, hcol₁, hnext₁⟩ := hmax_props w₁ hw₁
    obtain ⟨_, hcol₂, hnext₂⟩ := hmax_props w₂ hw₂
    have hy_eq : yMin w₁ = yMin w₂ := by
      rcases lt_trichotomy (yMin w₁) (yMin w₂) with hlt | heq | hgt
      · have := hcol_anti (Nat.add_one_le_iff.mpr hlt); omega
      · exact heq
      · have := hcol_anti (Nat.add_one_le_iff.mpr hgt); omega
    rw [hyz_spec w₁ hw₁.1, hyz_spec w₂ hw₂.1, hy_eq, show zOf w₁ = zOf w₂ by omega]
  let dropSet : Set ℕ := {y : ℕ | y < c₂ ∧ colHeight y < colHeight 0}
  by_cases hdrop : dropSet.Nonempty
  · let y₀ := sInf dropSet
    have hy₀_mem : y₀ ∈ dropSet := Nat.sInf_mem hdrop
    have hfirst_plateau : ∀ y < y₀, colHeight y = colHeight 0 := fun y hy ↦ by
      have hle := hcol_anti (Nat.zero_le y)
      by_contra hne
      exact not_le_of_gt hy (Nat.sInf_le ⟨lt_trans hy hy₀_mem.1, lt_of_le_of_ne hle hne⟩)
    obtain ⟨x₁, _, hx₁_eq⟩ := exists_mul_eq_of_apery_drop hclos hb_pos hc₂_min yMin colHeight
      (fun _ ↦ rfl) hnot_inBox hcol_le hy₀_mem.1 hy₀_mem.2
      (fun y hy ↦ by rw [hfirst_plateau y hy]; exact hy₀_mem.2)
    have hno_second_drop : ∀ y < c₂, y₀ ≤ y → colHeight y = colHeight y₀ := by
      let dropSet2 : Set ℕ := {y : ℕ | y < c₂ ∧ colHeight y < colHeight y₀}
      suffices hemp : ¬ dropSet2.Nonempty from fun y hy_c₂ hy_ge ↦ by
        have hle := hcol_anti hy_ge
        by_contra hne; exact hemp ⟨y, hy_c₂, lt_of_le_of_ne hle hne⟩
      intro hdrop2
      let y₂ := sInf dropSet2
      have hy₂_mem : y₂ ∈ dropSet2 := Nat.sInf_mem hdrop2
      have hy₂_c₂ : y₂ < c₂ := hy₂_mem.1
      have hz₂_lt : colHeight y₂ < colHeight y₀ := hy₂_mem.2
      have hy₀_lt_y₂ : y₀ < y₂ := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with heq | hlt
        · rw [heq] at hz₂_lt; exact lt_irrefl _ hz₂_lt
        · have hp := hfirst_plateau y₂ hlt; have hz₀ := hy₀_mem.2; omega
      have hprev₂ : ∀ y < y₂, colHeight y₂ < colHeight y := fun y hy ↦ by
        by_contra hge
        exact not_le_of_gt hy
          (Nat.sInf_le ⟨lt_trans hy hy₂_c₂, lt_of_le_of_lt (by omega) hz₂_lt⟩)
      obtain ⟨x₂, _, hx₂_eq⟩ := exists_mul_eq_of_apery_drop hclos hb_pos hc₂_min yMin colHeight
        (fun _ ↦ rfl) hnot_inBox hcol_le hy₂_c₂ (lt_trans hz₂_lt hy₀_mem.2) hprev₂
      have := sub_mul_add_eq hy₀_lt_y₂.le (k := b); have := sub_mul_add_eq hz₂_lt.le (k := c)
      rcases le_or_gt x₁ x₂ with hx_le | hx_gt
      · have := sub_mul_add_eq hx_le (k := a)
        exact hc₂_min (y₂ - y₀) (by omega) (by omega)
          (mem_closure_pair_mul.mpr ⟨x₂ - x₁, colHeight y₀ - colHeight y₂, by omega⟩)
      · have := sub_mul_add_eq hx_gt.le (k := a)
        have hnot_ap0 : 0 * b + (colHeight y₀ - colHeight y₂) * c ∉ S.aperySet a :=
          notMem_aperySet_of_eq_add_mul hclos (x := x₁ - x₂) (y := y₂ - y₀) (z := 0)
            (by omega) (by omega)
        have hcol0_le := hcol_le 0 (colHeight y₀ - colHeight y₂) fun h ↦ hnot_ap0 h.1
        have hz₀ := hy₀_mem.2; omega
    have hmaps : Set.MapsTo (fun w ↦ colHeight (yMin w)) (S.aperyMaximalElements a)
        ({colHeight 0, colHeight y₀} : Set ℕ) := fun w hw ↦ by
      rcases lt_or_ge (yMin w) y₀ with hlt | hge
      · exact Set.mem_insert_iff.mpr (Or.inl (hfirst_plateau (yMin w) hlt))
      · exact Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr
          (hno_second_drop (yMin w) (hmax_props w hw).1 hge)))
    rw [hS.numericalCMType_eq_ncard_aperyMaximalElements]
    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)).trans
      ((Set.ncard_insert_le _ _).trans (by simp))
  · have hmaps : Set.MapsTo (fun w ↦ colHeight (yMin w)) (S.aperyMaximalElements a)
        ({colHeight 0} : Set ℕ) := fun w hw ↦ Set.mem_singleton_iff.mpr (by
      have hle := hcol_anti (Nat.zero_le (yMin w))
      by_contra hne; exact hdrop ⟨yMin w, (hmax_props w hw).1, lt_of_le_of_ne hle hne⟩)
    rw [hS.numericalCMType_eq_ncard_aperyMaximalElements]
    exact (Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.finite_singleton _)).trans (by simp)

/-- **Fröberg–Gottlieb–Häggkvist / Dobbs–Matthews theorem**: every numerical semigroup `S` of
embedding dimension `e(S) ≤ 3` satisfies Wilf's conjecture (`WilfConjectureFor S`). -/
theorem IsNumericalSemigroup.wilfConjectureFor_of_numericalEmbeddingDim_le_three
    (hS : S.IsNumericalSemigroup) (he : S.numericalEmbeddingDim ≤ 3) : S.WilfConjectureFor := by
  rcases eq_or_lt_of_le hS.numericalEmbeddingDim_pos with he1 | he_gt1
  · rw [hS.numericalEmbeddingDim_eq_one_iff.mp he1.symm]; exact wilfConjectureFor_top
  · rcases le_or_gt S.numericalEmbeddingDim 2 with he2 | he3
    · have := hS.numericalCMType_le_one_of_numericalEmbeddingDim_eq_two (by omega)
      exact hS.wilfConjectureFor_of_numericalCMType_lt (by omega)
    · have := hS.numericalCMType_le_two_of_numericalEmbeddingDim_eq_three (by omega)
      exact hS.wilfConjectureFor_of_numericalCMType_lt (by omega)

end EmbeddingDimensionLeThree

section BenchmarkWitnesses

/-- **Tightness witness on `⟨3, 4, 5⟩`**: `⟨3, 4, 5⟩` is a non-symmetric numerical semigroup with
`e = 3`, `g = 2`, `c = 3`, `n = 1`, and `t = 2`, simultaneously attaining equality in the
Herzog–Johnson bound (`t = 2`), the Fröberg–Gottlieb–Häggkvist bound (`g = t * n`), and Wilf's
inequality (`e * g = 6 = (e - 1) * c`). -/
theorem wilf_tightness_closure_three_four_five :
    let S := closure ({3, 4, 5} : Set ℕ)
    ¬ S.IsSymmetricNumerical ∧ S.numericalEmbeddingDim = 3 ∧ S.numericalCMType = 2 ∧
      S.numericalLeftCard = 1 ∧ S.numericalGenus = S.numericalCMType * S.numericalLeftCard ∧
      S.numericalEmbeddingDim * S.numericalGenus =
        (S.numericalEmbeddingDim - 1) * S.numericalConductor := by
  intro S
  have hgen : S.minimalGenerators = {3, 4, 5} := by
    ext n; simp only [S, mem_minimalGenerators_iff, isMinimalGenerator_iff,
      mem_closure_three_four_five_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hmem, _, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases hmem with rfl | hn3
      · omega
      · by_contra hnot
        exact hnd 3 (Or.inr (by omega)) (n - 3) (Or.inr (by omega)) (by omega) (by omega) (by omega)
    · rcases h with rfl | rfl | rfl <;> exact ⟨Or.inr (by omega), by omega,
        fun a ha b hb _ _ ↦ by rcases ha with rfl | ha <;> rcases hb with rfl | hb <;> omega⟩
  have he : S.numericalEmbeddingDim = 3 := (numericalEmbeddingDim_def S).trans <|
    hgen.symm ▸ Set.ncard_eq_three.mpr ⟨3, 4, 5, by decide, by decide, by decide, rfl⟩
  have hn1 : S.numericalLeftCard = 1 := by
    have hsm : S.numericalLeftElements = {0} := by
      rw [numericalLeftElements_eq_inter_Iio, numericalConductor_closure_three_four_five]
      ext n; simp [S, mem_closure_three_four_five_iff]; omega
    simp [numericalLeftCard_def, hsm]
  have ht2 : S.numericalCMType = 2 := by
    have hpf : S.numericalPseudoFrobenius = {1, 2} := by
      ext g
      rw [mem_numericalPseudoFrobenius_iff_minimalGenerators, hgen, mem_closure_three_four_five_iff]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun ⟨hg, _⟩ ↦ by omega, fun hg ↦ ?_⟩
      rcases hg with rfl | rfl <;> refine ⟨by omega, fun a ha ↦ ?_⟩ <;>
        (rcases ha with rfl | rfl | rfl <;> exact (mem_closure_three_four_five_iff _).mpr
          (Or.inr (by omega)))
    rw [numericalCMType_def, hpf, Set.ncard_pair (by decide)]
  exact ⟨not_isSymmetricNumerical_closure_three_four_five, he, ht2, hn1,
    by simp [S, ht2, hn1, numericalGenus_closure_three_four_five],
    by simp [S, he, numericalGenus_closure_three_four_five,
      numericalConductor_closure_three_four_five]⟩

/-- **Negative sharpness witness on `⟨2, 4⟩`**: the non-numerical submonoid `⟨2, 4⟩ = 2ℕ` has
`minimalGenerators = {2} ≠ {2, 4}` and `numericalEmbeddingDim = 1` despite `⟨2, 4⟩ ≠ ⊤`. -/
theorem nonNumerical_sharpness_closure_two_four :
    let M := closure ({2, 4} : Set ℕ)
    ¬ M.IsNumericalSemigroup ∧ M.minimalGenerators = {2} ∧ M.minimalGenerators ≠ {2, 4} ∧
      M.numericalEmbeddingDim = 1 ∧ M ≠ ⊤ := by
  intro M
  have hmem : ∀ n : ℕ, n ∈ M ↔ Even n := fun n ↦
    ⟨fun hn ↦ by
      induction hn using closure_induction with
      | mem x hx => rcases hx with rfl | rfl <;> decide
      | zero => exact .zero
      | add _ _ _ _ ih1 ih2 => exact ih1.add ih2,
    fun ⟨k, hk⟩ ↦ by
      rw [hk, show k + k = k • 2 by rw [smul_eq_mul]; omega]
      exact nsmul_mem (subset_closure (by simp)) k⟩
  have hgen : M.minimalGenerators = {2} := by
    ext n
    simp only [mem_minimalGenerators_iff, isMinimalGenerator_iff, hmem, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨k, hk⟩, _, hnd⟩ ↦ ?_, fun h ↦ ?_⟩
    · by_contra hne2
      exact hnd 2 (by decide) (n - 2) ⟨k - 1, by omega⟩ (by omega) (by omega) (by omega)
    · subst h; exact ⟨by decide, by omega, fun _ ⟨j, hj⟩ _ ⟨l, hl⟩ _ _ ↦ by omega⟩
  have hne_pair : M.minimalGenerators ≠ {2, 4} := fun hEq ↦ by
    have h4 : (4 : ℕ) ∈ ({2} : Set ℕ) := (hgen.symm.trans hEq) ▸ Set.mem_insert_of_mem 2 rfl
    simp at h4
  have hne_top : M ≠ ⊤ := fun htop ↦ by obtain ⟨r, hr⟩ := (hmem 1).mp (htop ▸ trivial); omega
  exact ⟨(isNumericalSemigroup_closure_pair_iff 2 4).not.mpr (by decide), hgen, hne_pair,
    by simp [numericalEmbeddingDim_def, hgen], hne_top⟩

end BenchmarkWitnesses

end AddSubmonoid
