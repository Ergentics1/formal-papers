module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Monotone Access Structures, Weighted Thresholds, and Secret Sharing Schemes

This module develops general monotone access structures on a participant type `P`, minimal
authorized and maximal unauthorized coalitions, threshold and weighted threshold access structures
(including the positive-weight perturbation theorem and the real-to-integer weight rationalization
theorem on finite participant sets), general secret sharing schemes with unique secret recovery,
the no-discarding condition and essential-participant share-size lower bound, information rates and
ideal schemes, and concrete non-vacuity witnesses.

## Main definitions

- `PaperLib.SecretSharing.AccessStructure`: monotone families of authorized finite coalitions
  `Finset P`, equipped with `SetLike`, `PartialOrder`, and `BoundedOrder` instances.
- `PaperLib.SecretSharing.AccessStructure.IsMinimalAuthorized`,
  `PaperLib.SecretSharing.AccessStructure.IsMaximalUnauthorized`,
  `PaperLib.SecretSharing.AccessStructure.minimalAuthorized`,
  `PaperLib.SecretSharing.AccessStructure.maximalUnauthorized`: minimal authorized and maximal
  unauthorized coalitions.
- `PaperLib.SecretSharing.AccessStructure.threshold`,
  `PaperLib.SecretSharing.AccessStructure.ofWeights`,
  `PaperLib.SecretSharing.AccessStructure.IsWeightedThreshold`,
  `PaperLib.SecretSharing.AccessStructure.IsIntWeightedThreshold`: threshold and weighted threshold
  access structures.
- `PaperLib.SecretSharing.AccessStructure.IsEssential`,
  `PaperLib.SecretSharing.SecretSharingScheme`,
  `PaperLib.SecretSharing.DeterministicScheme`,
  `PaperLib.SecretSharing.SecretSharingScheme.shareSet`,
  `PaperLib.SecretSharing.SecretSharingScheme.IsNoDiscarding`,
  `PaperLib.SecretSharing.SecretSharingScheme.informationRate`,
  `PaperLib.SecretSharing.SecretSharingScheme.IsIdeal`: essential participants, general and
  deterministic secret sharing schemes, share sets, no-discarding, information rate, and ideal
  schemes.
- `PaperLib.SecretSharing.weightedThresholdExample`,
  `PaperLib.SecretSharing.additiveSchemeZMod5`: concrete non-threshold weighted threshold access
  structure on `Fin 3` and ideal `(2, 2)` additive secret sharing scheme over `ZMod 5`.

## Main results

- `PaperLib.SecretSharing.AccessStructure.exists_isMinimalAuthorized_subset`,
  `PaperLib.SecretSharing.AccessStructure.exists_isMaximalUnauthorized_superset`,
  `PaperLib.SecretSharing.AccessStructure.mem_iff_forall_isMaximalUnauthorized`: existence and
  minimal-maximal duality for monotone access structures.
- `PaperLib.SecretSharing.AccessStructure.isWeightedThreshold_ofWeights`,
  `PaperLib.SecretSharing.AccessStructure.isIntWeightedThreshold_iff_isWeightedThreshold`:
  positive-weight perturbation for non-negative real weights and equivalence between positive real
  weights and positive integer weights on finite participant sets.
- `PaperLib.SecretSharing.AccessStructure.isEssential_iff_exists_isMinimalAuthorized`,
  `PaperLib.SecretSharing.SecretSharingScheme.card_secrets_le_card_shareSet`,
  `PaperLib.SecretSharing.SecretSharingScheme.one_le_informationRate`,
  `PaperLib.SecretSharing.SecretSharingScheme.isIdeal_iff_of_card_secrets_le`: essential-participant
  characterization, share-size lower bound `|S| ≤ |Σ_i|`, and information-rate ideality criteria.

## References

- D. R. Stinson, "An explication of secret sharing schemes", *Designs, Codes and Cryptography*
  **2** (1992), 357–390, doi:10.1007/bf00125203.
- A. Beimel, T. Tassa, and E. Weinreb, "Characterizing Ideal Weighted Threshold Secret Sharing",
  *SIAM Journal on Discrete Mathematics* **22** (2008), 360–397, doi:10.1137/s0895480104445654.
-/

public section

namespace PaperLib.SecretSharing

open Finset

/-! ### Monotone Access Structures -/

/-- A monotone access structure on a participant type `P` is a family of authorized finite
coalitions `A : Finset P` closed under taking supersets. -/
@[ext]
structure AccessStructure (P : Type*) where
  /-- The set of authorized finite coalitions. -/
  authorized : Set (Finset P)
  /-- Monotonicity: any finite superset of an authorized coalition is authorized. -/
  mono' : ∀ ⦃A B : Finset P⦄, A ⊆ B → A ∈ authorized → B ∈ authorized

namespace AccessStructure

variable {P : Type*}

instance : SetLike (AccessStructure P) (Finset P) where
  coe := AccessStructure.authorized
  coe_injective 𝒜 ℬ h := by
    ext A
    exact Set.ext_iff.mp h A

instance : PartialOrder (AccessStructure P) :=
  PartialOrder.lift AccessStructure.authorized SetLike.coe_injective

/-- Membership in an access structure coincides with membership in its underlying authorized set. -/
@[simp, grind =]
theorem mem_authorized {𝒜 : AccessStructure P} {A : Finset P} :
    A ∈ 𝒜.authorized ↔ A ∈ 𝒜 :=
  Iff.rfl

/-- Characterization of coalition membership in `𝒜` via `𝒜.authorized`. -/
theorem mem_iff {𝒜 : AccessStructure P} {A : Finset P} :
    A ∈ 𝒜 ↔ A ∈ 𝒜.authorized :=
  Iff.rfl

/-- Simp lemma for membership in an explicitly constructed `AccessStructure`. -/
@[simp, grind =]
theorem mem_mk {S : Set (Finset P)} {h : ∀ ⦃A B : Finset P⦄, A ⊆ B → A ∈ S → B ∈ S}
    {A : Finset P} :
    A ∈ (⟨S, h⟩ : AccessStructure P) ↔ A ∈ S :=
  Iff.rfl

/-- Monotonicity of an access structure: any finite superset of an authorized coalition is
authorized. -/
theorem mono (𝒜 : AccessStructure P) ⦃A B : Finset P⦄ (hAB : A ⊆ B) (hA : A ∈ 𝒜) : B ∈ 𝒜 :=
  𝒜.mono' hAB hA

/-- Any subset of an unauthorized coalition is unauthorized. -/
theorem notMem_of_subset (𝒜 : AccessStructure P) ⦃A B : Finset P⦄ (hAB : A ⊆ B) (hB : B ∉ 𝒜) :
    A ∉ 𝒜 :=
  fun hA ↦ hB (𝒜.mono hAB hA)

instance : Top (AccessStructure P) where
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩

instance : Bot (AccessStructure P) where
  bot := ⟨∅, fun _ _ _ h ↦ h⟩

instance : BoundedOrder (AccessStructure P) where
  top := ⊤
  le_top _ _ _ := trivial
  bot := ⊥
  bot_le _ _ h := False.elim h

/-- Every finite coalition is authorized in the top access structure `⊤`. -/
@[simp]
theorem mem_top (A : Finset P) : A ∈ (⊤ : AccessStructure P) :=
  trivial

/-- No finite coalition is authorized in the bottom access structure `⊥`. -/
@[simp]
theorem notMem_bot (A : Finset P) : A ∉ (⊥ : AccessStructure P) :=
  id

/-- A coalition `A` is minimal authorized in `𝒜` if `A ∈ 𝒜` and no proper subset `B ⊂ A` is
authorized. -/
@[expose] def IsMinimalAuthorized (𝒜 : AccessStructure P) (A : Finset P) : Prop :=
  A ∈ 𝒜 ∧ ∀ B ⊂ A, B ∉ 𝒜

/-- Definitional unfolding of `IsMinimalAuthorized`. -/
theorem isMinimalAuthorized_def (𝒜 : AccessStructure P) (A : Finset P) :
    𝒜.IsMinimalAuthorized A = (A ∈ 𝒜 ∧ ∀ B ⊂ A, B ∉ 𝒜) :=
  rfl

/-- Equivalence characterization of `IsMinimalAuthorized`. -/
@[grind =]
theorem isMinimalAuthorized_iff {𝒜 : AccessStructure P} {A : Finset P} :
    𝒜.IsMinimalAuthorized A ↔ A ∈ 𝒜 ∧ ∀ B ⊂ A, B ∉ 𝒜 :=
  Iff.rfl

/-- Any minimal authorized coalition is authorized. -/
theorem IsMinimalAuthorized.mem {𝒜 : AccessStructure P} {A : Finset P}
    (h : 𝒜.IsMinimalAuthorized A) : A ∈ 𝒜 :=
  h.1

/-- No proper subset of a minimal authorized coalition is authorized. -/
theorem IsMinimalAuthorized.notMem_of_ssubset {𝒜 : AccessStructure P} {A B : Finset P}
    (h : 𝒜.IsMinimalAuthorized A) (hBA : B ⊂ A) : B ∉ 𝒜 :=
  h.2 B hBA

/-- If an authorized coalition `B` is contained in a minimal authorized coalition `A`, then
`B = A`. -/
theorem IsMinimalAuthorized.eq_of_subset {𝒜 : AccessStructure P} {A B : Finset P}
    (hA : 𝒜.IsMinimalAuthorized A) (hB : B ∈ 𝒜) (hBA : B ⊆ A) : B = A := by
  by_contra hne
  exact hA.2 B (Finset.ssubset_iff_subset_ne.mpr ⟨hBA, hne⟩) hB

/-- A coalition `B` is maximal unauthorized in `𝒜` if `B ∉ 𝒜` and every proper finite superset
`A ⊃ B` is authorized. -/
@[expose] def IsMaximalUnauthorized (𝒜 : AccessStructure P) (B : Finset P) : Prop :=
  B ∉ 𝒜 ∧ ∀ A : Finset P, B ⊂ A → A ∈ 𝒜

/-- Definitional unfolding of `IsMaximalUnauthorized`. -/
theorem isMaximalUnauthorized_def (𝒜 : AccessStructure P) (B : Finset P) :
    𝒜.IsMaximalUnauthorized B = (B ∉ 𝒜 ∧ ∀ A : Finset P, B ⊂ A → A ∈ 𝒜) :=
  rfl

/-- Equivalence characterization of `IsMaximalUnauthorized`. -/
@[grind =]
theorem isMaximalUnauthorized_iff {𝒜 : AccessStructure P} {B : Finset P} :
    𝒜.IsMaximalUnauthorized B ↔ B ∉ 𝒜 ∧ ∀ A : Finset P, B ⊂ A → A ∈ 𝒜 :=
  Iff.rfl

/-- Any maximal unauthorized coalition is unauthorized. -/
theorem IsMaximalUnauthorized.notMem {𝒜 : AccessStructure P} {B : Finset P}
    (h : 𝒜.IsMaximalUnauthorized B) : B ∉ 𝒜 :=
  h.1

/-- Every proper finite superset of a maximal unauthorized coalition is authorized. -/
theorem IsMaximalUnauthorized.mem_of_ssubset {𝒜 : AccessStructure P} {B A : Finset P}
    (h : 𝒜.IsMaximalUnauthorized B) (hBA : B ⊂ A) : A ∈ 𝒜 :=
  h.2 A hBA

/-- Every authorized coalition `A ∈ 𝒜` contains a minimal authorized coalition `M ⊆ A`. -/
theorem exists_isMinimalAuthorized_subset (𝒜 : AccessStructure P) {A : Finset P} (hA : A ∈ 𝒜) :
    ∃ M ⊆ A, 𝒜.IsMinimalAuthorized M := by
  suffices ∀ n : ℕ, ∀ A : Finset P, A.card = n → A ∈ 𝒜 → ∃ M ⊆ A, 𝒜.IsMinimalAuthorized M from
    this A.card A rfl hA
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A hcard hA
    by_cases hmin : ∀ B ⊂ A, B ∉ 𝒜
    · exact ⟨A, Subset.rfl, hA, hmin⟩
    · push Not at hmin
      rcases hmin with ⟨B, hBA, hB⟩
      have hlt : B.card < n := hcard ▸ card_lt_card hBA
      rcases ih B.card hlt B rfl hB with ⟨M, hMB, hM⟩
      exact ⟨M, hMB.trans hBA.subset, hM⟩

/-- A finite coalition is authorized if and only if it contains a minimal authorized coalition. -/
theorem mem_iff_exists_isMinimalAuthorized_subset (𝒜 : AccessStructure P) (A : Finset P) :
    A ∈ 𝒜 ↔ ∃ M ⊆ A, 𝒜.IsMinimalAuthorized M :=
  ⟨𝒜.exists_isMinimalAuthorized_subset, fun ⟨_, hMA, hM⟩ ↦ 𝒜.mono hMA hM.1⟩

/-- On a finite participant set `P`, every unauthorized coalition `B ∉ 𝒜` is contained in a
maximal unauthorized coalition `M ⊇ B`. -/
theorem exists_isMaximalUnauthorized_superset [Finite P] (𝒜 : AccessStructure P) {B : Finset P}
    (hB : B ∉ 𝒜) :
    ∃ M, B ⊆ M ∧ 𝒜.IsMaximalUnauthorized M := by
  cases nonempty_fintype P
  suffices ∀ k : ℕ, ∀ B : Finset P, Fintype.card P - B.card = k → B ∉ 𝒜 →
      ∃ M, B ⊆ M ∧ 𝒜.IsMaximalUnauthorized M from
    this (Fintype.card P - B.card) B rfl hB
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B hcard hB
    by_cases hmax : ∀ A : Finset P, B ⊂ A → A ∈ 𝒜
    · exact ⟨B, Subset.rfl, hB, hmax⟩
    · push Not at hmax
      rcases hmax with ⟨A, hBA, hA⟩
      have hAB_lt : B.card < A.card := card_lt_card hBA
      have hA_le : A.card ≤ Fintype.card P := card_le_univ A
      have hlt : Fintype.card P - A.card < k := by omega
      rcases ih (Fintype.card P - A.card) hlt A rfl hA with ⟨M, hAM, hM⟩
      exact ⟨M, hBA.subset.trans hAM, hM⟩

/-- On a finite participant set `P`, a coalition `A` is authorized if and only if `A` is not
contained in any maximal unauthorized coalition `B`. -/
theorem mem_iff_forall_isMaximalUnauthorized [Finite P] (𝒜 : AccessStructure P) (A : Finset P) :
    A ∈ 𝒜 ↔ ∀ B, 𝒜.IsMaximalUnauthorized B → ¬ A ⊆ B := by
  constructor
  · intro hA B hB hAB
    exact hB.1 (𝒜.mono hAB hA)
  · intro h
    by_contra hA
    rcases 𝒜.exists_isMaximalUnauthorized_superset hA with ⟨M, hAM, hM⟩
    exact h M hM hAM

/-- The finite set of all minimal authorized coalitions of `𝒜` on a finite participant type `P`. -/
noncomputable def minimalAuthorized [Fintype P] (𝒜 : AccessStructure P) : Finset (Finset P) := by
  classical
  exact univ.filter 𝒜.IsMinimalAuthorized

/-- Membership in `𝒜.minimalAuthorized` is equivalent to `𝒜.IsMinimalAuthorized`. -/
@[simp, grind =]
theorem mem_minimalAuthorized [Fintype P] (𝒜 : AccessStructure P) (A : Finset P) :
    A ∈ 𝒜.minimalAuthorized ↔ 𝒜.IsMinimalAuthorized A := by
  classical
  simp [minimalAuthorized]

/-- The finite set of all maximal unauthorized coalitions of `𝒜` on a finite participant type
`P`. -/
noncomputable def maximalUnauthorized [Fintype P] (𝒜 : AccessStructure P) :
    Finset (Finset P) := by
  classical
  exact univ.filter 𝒜.IsMaximalUnauthorized

/-- Membership in `𝒜.maximalUnauthorized` is equivalent to `𝒜.IsMaximalUnauthorized`. -/
@[simp, grind =]
theorem mem_maximalUnauthorized [Fintype P] (𝒜 : AccessStructure P) (B : Finset P) :
    B ∈ 𝒜.maximalUnauthorized ↔ 𝒜.IsMaximalUnauthorized B := by
  classical
  simp [maximalUnauthorized]

/-! ### Threshold and Weighted Threshold Access Structures -/

/-- The `(t, n)`-threshold access structure on `P` in which a coalition `A` is authorized if and
only if `t ≤ A.card`. -/
@[expose] def threshold (P : Type*) (t : ℕ) : AccessStructure P where
  authorized := {A : Finset P | t ≤ A.card}
  mono' _ _ hAB hA := le_trans hA (card_le_card hAB)

/-- A coalition belongs to `AccessStructure.threshold P t` if and only if its cardinality is at
least `t`. -/
@[simp, grind =]
theorem mem_threshold {t : ℕ} {A : Finset P} :
    A ∈ threshold P t ↔ t ≤ A.card :=
  Iff.rfl

/-- A coalition is minimal authorized in `AccessStructure.threshold P t` if and only if its
cardinality is equal to `t`. -/
theorem isMinimalAuthorized_threshold_iff {t : ℕ} {A : Finset P} :
    (threshold P t).IsMinimalAuthorized A ↔ A.card = t := by
  rw [isMinimalAuthorized_iff, mem_threshold]
  constructor
  · rintro ⟨hle, hmin⟩
    by_contra hne
    have hlt : t < A.card := lt_of_le_of_ne hle (Ne.symm hne)
    rcases exists_subset_card_eq (le_of_lt hlt) with ⟨B, hBA, hBcard⟩
    have hss : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨hBA, fun hEq ↦ by subst hEq; omega⟩
    exact hmin B hss (by simp [hBcard])
  · rintro rfl
    refine ⟨le_rfl, fun B hBA ↦ ?_⟩
    rw [mem_threshold, not_le]
    exact card_lt_card hBA

/-- The weighted threshold access structure determined by non-negative real participant weights
`w : P → ℝ` (`∀ i, 0 ≤ w i`) and real threshold `t : ℝ`. -/
@[expose] def ofWeights (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) : AccessStructure P where
  authorized := {A : Finset P | t ≤ ∑ i ∈ A, w i}
  mono' _ _ hAB hA := le_trans hA (sum_le_sum_of_subset_of_nonneg hAB (fun i _ _ ↦ hw i))

/-- A coalition belongs to `AccessStructure.ofWeights w hw t` if and only if the sum of weights of
its members is at least `t`. -/
@[simp, grind =]
theorem mem_ofWeights {w : P → ℝ} {hw : ∀ i, 0 ≤ w i} {t : ℝ} {A : Finset P} :
    A ∈ ofWeights w hw t ↔ t ≤ ∑ i ∈ A, w i :=
  Iff.rfl

/-- An access structure `𝒜` is a weighted threshold access structure if there exist strictly
positive real weights `w : P → ℝ` (`∀ i, 0 < w i`) and a real threshold `t : ℝ` such that
`A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i`. -/
@[expose] def IsWeightedThreshold (𝒜 : AccessStructure P) : Prop :=
  ∃ (w : P → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i

/-- Definitional unfolding of `IsWeightedThreshold`. -/
theorem isWeightedThreshold_def (𝒜 : AccessStructure P) :
    𝒜.IsWeightedThreshold =
      (∃ (w : P → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i) :=
  rfl

/-- Equivalence characterization of `IsWeightedThreshold`. -/
theorem isWeightedThreshold_iff {𝒜 : AccessStructure P} :
    𝒜.IsWeightedThreshold ↔
      ∃ (w : P → ℝ) (t : ℝ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i :=
  Iff.rfl

/-- An access structure `𝒜` is an integer-weighted threshold access structure if there exist
strictly positive natural-number weights `w : P → ℕ` (`∀ i, 0 < w i`) and a natural-number
threshold `t : ℕ` such that `A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i`. -/
@[expose] def IsIntWeightedThreshold (𝒜 : AccessStructure P) : Prop :=
  ∃ (w : P → ℕ) (t : ℕ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i

/-- Definitional unfolding of `IsIntWeightedThreshold`. -/
theorem isIntWeightedThreshold_def (𝒜 : AccessStructure P) :
    𝒜.IsIntWeightedThreshold =
      (∃ (w : P → ℕ) (t : ℕ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i) :=
  rfl

/-- Equivalence characterization of `IsIntWeightedThreshold`. -/
theorem isIntWeightedThreshold_iff {𝒜 : AccessStructure P} :
    𝒜.IsIntWeightedThreshold ↔
      ∃ (w : P → ℕ) (t : ℕ), (∀ i, 0 < w i) ∧ ∀ A : Finset P, A ∈ 𝒜 ↔ t ≤ ∑ i ∈ A, w i :=
  Iff.rfl

/-- Every unweighted threshold access structure `threshold P t` is an integer-weighted threshold
access structure with unit weights `w i = 1`. -/
theorem threshold_isIntWeightedThreshold (P : Type*) (t : ℕ) :
    (threshold P t).IsIntWeightedThreshold := by
  refine ⟨fun _ ↦ 1, t, fun _ ↦ Nat.one_pos, fun A ↦ ?_⟩
  simp

/-- Every unweighted threshold access structure `threshold P t` is a weighted threshold access
structure with unit weights `w i = 1`. -/
theorem threshold_isWeightedThreshold (P : Type*) (t : ℕ) :
    (threshold P t).IsWeightedThreshold := by
  refine ⟨fun _ ↦ 1, (t : ℝ), fun _ ↦ zero_lt_one, fun A ↦ ?_⟩
  simp [Nat.cast_le]

/-- **Positive-Weight Perturbation Theorem**: on a finite participant set `P`, any access structure
defined by non-negative real weights `w : P → ℝ` (`∀ i, 0 ≤ w i`) and threshold `t : ℝ` can be
realized by strictly positive real weights `w' : P → ℝ` (`∀ i, 0 < w' i`). -/
theorem isWeightedThreshold_ofWeights [Finite P] (w : P → ℝ) (hw : ∀ i, 0 ≤ w i) (t : ℝ) :
    (ofWeights w hw t).IsWeightedThreshold := by
  cases nonempty_fintype P
  classical
  let 𝒜 := ofWeights w hw t
  by_cases hall : ∀ B : Finset P, B ∈ 𝒜
  · refine ⟨fun _ ↦ 1, 0, fun _ ↦ zero_lt_one, fun A ↦ ?_⟩
    exact ⟨fun _ ↦ sum_nonneg (fun _ _ ↦ zero_le_one), fun _ ↦ hall A⟩
  · push Not at hall
    rcases hall with ⟨B₀, hB₀⟩
    let U : Finset (Finset P) := univ.filter (fun B ↦ B ∉ 𝒜)
    have hU : U.Nonempty := ⟨B₀, mem_filter.mpr ⟨mem_univ B₀, hB₀⟩⟩
    let δ : ℝ := U.inf' hU (fun B ↦ t - ∑ i ∈ B, w i)
    have hδ_pos : 0 < δ := by
      rw [lt_inf'_iff]
      intro B hB
      have hB' : ¬ t ≤ ∑ i ∈ B, w i := (mem_filter.mp hB).2
      linarith
    have hN_pos : (0 : ℝ) < (Fintype.card P : ℝ) + 1 := by positivity
    let ε : ℝ := δ / ((Fintype.card P : ℝ) + 1)
    have hε_pos : 0 < ε := div_pos hδ_pos hN_pos
    refine ⟨fun i ↦ w i + ε, t, fun i ↦ add_pos_of_nonneg_of_pos (hw i) hε_pos, fun A ↦ ?_⟩
    have hsum : ∑ i ∈ A, (w i + ε) = (∑ i ∈ A, w i) + (A.card : ℝ) * ε := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    rw [hsum]
    constructor
    · intro hA
      have h1 : t ≤ ∑ i ∈ A, w i := hA
      have h2 : 0 ≤ (A.card : ℝ) * ε := by positivity
      linarith
    · intro hle
      by_contra hA
      have hAU : A ∈ U := mem_filter.mpr ⟨mem_univ A, hA⟩
      have hδ_le : δ ≤ t - ∑ i ∈ A, w i := inf'_le (fun B ↦ t - ∑ i ∈ B, w i) hAU
      have hcard_lt : (A.card : ℝ) < (Fintype.card P : ℝ) + 1 := by
        have hle_univ : (A.card : ℝ) ≤ (Fintype.card P : ℝ) := by
          exact_mod_cast card_le_univ A
        linarith
      have hmul_lt : (A.card : ℝ) * ε < δ := by
        dsimp [ε]
        rw [mul_div_assoc', div_lt_iff₀ hN_pos]
        nlinarith
      linarith

/-- **Weight Rationalization Theorem**: on a finite participant set `P`, an access structure is
realizable by strictly positive integer weights if and only if it is realizable by strictly
positive real weights. -/
theorem isIntWeightedThreshold_iff_isWeightedThreshold [Finite P] (𝒜 : AccessStructure P) :
    𝒜.IsIntWeightedThreshold ↔ 𝒜.IsWeightedThreshold := by
  cases nonempty_fintype P
  constructor
  · rintro ⟨w, t, hw, h𝒜⟩
    refine ⟨fun i ↦ (w i : ℝ), (t : ℝ), fun i ↦ Nat.cast_pos.mpr (hw i), fun A ↦ ?_⟩
    rw [h𝒜 A, ← Nat.cast_le (α := ℝ), Nat.cast_sum]
  · rintro ⟨w, t, hw, h𝒜⟩
    classical
    by_cases hall : ∀ B : Finset P, B ∈ 𝒜
    · refine ⟨fun _ ↦ 1, 0, fun _ ↦ Nat.one_pos, fun A ↦ ?_⟩
      simp [hall A]
    · push Not at hall
      rcases hall with ⟨B₀, hB₀⟩
      let U : Finset (Finset P) := univ.filter (fun B ↦ B ∉ 𝒜)
      have hU : U.Nonempty := ⟨B₀, mem_filter.mpr ⟨mem_univ B₀, hB₀⟩⟩
      let δ : ℝ := U.inf' hU (fun B ↦ t - ∑ i ∈ B, w i)
      have hδ_pos : 0 < δ := by
        rw [lt_inf'_iff]
        intro B hB
        have hB' : ¬ t ≤ ∑ i ∈ B, w i := by
          rw [← h𝒜 B]
          exact (mem_filter.mp hB).2
        linarith
      let M : ℕ := Nat.floor ((Fintype.card P : ℝ) / δ) + 1
      have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
      have hM_gt : (Fintype.card P : ℝ) < (M : ℝ) * δ := by
        have hlt : (Fintype.card P : ℝ) / δ < (M : ℝ) := by
          dsimp [M]
          exact_mod_cast Nat.lt_floor_add_one ((Fintype.card P : ℝ) / δ)
        exact (div_lt_iff₀ hδ_pos).mp hlt
      let wNat : P → ℕ := fun i ↦ Nat.floor ((M : ℝ) * w i) + 1
      let tNat : ℕ := Nat.ceil ((M : ℝ) * t)
      refine ⟨wNat, tNat, fun _ ↦ Nat.succ_pos _, fun A ↦ ?_⟩
      constructor
      · intro hA
        have ht : t ≤ ∑ i ∈ A, w i := (h𝒜 A).mp hA
        rw [Nat.ceil_le]
        have h1 : (M : ℝ) * t ≤ ∑ i ∈ A, (M : ℝ) * w i := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left ht (le_of_lt hM_pos)
        have h2 : ∑ i ∈ A, (M : ℝ) * w i ≤ ∑ i ∈ A, (wNat i : ℝ) := by
          refine sum_le_sum (fun i _ ↦ ?_)
          dsimp [wNat]
          push_cast
          exact le_of_lt (Nat.lt_floor_add_one ((M : ℝ) * w i))
        have h3 : ∑ i ∈ A, (wNat i : ℝ) = ((∑ i ∈ A, wNat i : ℕ) : ℝ) := by push_cast; rfl
        linarith
      · intro hle
        by_contra hA
        have hAU : A ∈ U := mem_filter.mpr ⟨mem_univ A, hA⟩
        have hδ_le : δ ≤ t - ∑ i ∈ A, w i := inf'_le (fun B ↦ t - ∑ i ∈ B, w i) hAU
        have hsum_le : ((∑ i ∈ A, wNat i : ℕ) : ℝ) ≤ (M : ℝ) * (∑ i ∈ A, w i) + (A.card : ℝ) := by
          have hcast : ((∑ i ∈ A, wNat i : ℕ) : ℝ) = ∑ i ∈ A, (wNat i : ℝ) := by push_cast; rfl
          rw [hcast]
          have hterm : ∑ i ∈ A, (wNat i : ℝ) ≤ ∑ i ∈ A, ((M : ℝ) * w i + 1) := by
            refine sum_le_sum (fun i _ ↦ ?_)
            dsimp [wNat]
            push_cast
            have hnonneg : 0 ≤ (M : ℝ) * w i := by
              have := hw i
              positivity
            linarith [Nat.floor_le hnonneg]
          have hsplit :
              ∑ i ∈ A, ((M : ℝ) * w i + 1) = (M : ℝ) * (∑ i ∈ A, w i) + (A.card : ℝ) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
          linarith
        have hcard_le : (A.card : ℝ) ≤ (Fintype.card P : ℝ) := by
          exact_mod_cast card_le_univ A
        have hceil : (M : ℝ) * t ≤ (tNat : ℝ) := Nat.le_ceil ((M : ℝ) * t)
        have hle_real : (tNat : ℝ) ≤ ((∑ i ∈ A, wNat i : ℕ) : ℝ) := by
          exact_mod_cast hle
        have hMδ : (M : ℝ) * (∑ i ∈ A, w i) + (M : ℝ) * δ ≤ (M : ℝ) * t := by
          nlinarith
        linarith

/-! ### Essential Participants -/

/-- A participant `i : P` is essential for an access structure `𝒜` if there exists an authorized
coalition `A ∈ 𝒜` containing `i` whose removal `A.erase i` is unauthorized. -/
@[expose] def IsEssential [DecidableEq P] (𝒜 : AccessStructure P) (i : P) : Prop :=
  ∃ A ∈ 𝒜, i ∈ A ∧ A.erase i ∉ 𝒜

/-- Definitional unfolding of `IsEssential`. -/
theorem isEssential_def [DecidableEq P] (𝒜 : AccessStructure P) (i : P) :
    𝒜.IsEssential i = (∃ A ∈ 𝒜, i ∈ A ∧ A.erase i ∉ 𝒜) :=
  rfl

/-- Equivalence characterization of `IsEssential`. -/
theorem isEssential_iff [DecidableEq P] {𝒜 : AccessStructure P} {i : P} :
    𝒜.IsEssential i ↔ ∃ A ∈ 𝒜, i ∈ A ∧ A.erase i ∉ 𝒜 :=
  Iff.rfl

/-- A participant `i` is essential for `𝒜` if and only if `i` belongs to at least one minimal
authorized coalition of `𝒜`. -/
theorem isEssential_iff_exists_isMinimalAuthorized [DecidableEq P] (𝒜 : AccessStructure P)
    (i : P) :
    𝒜.IsEssential i ↔ ∃ M, 𝒜.IsMinimalAuthorized M ∧ i ∈ M := by
  constructor
  · rintro ⟨A, hA, _, hAerase⟩
    rcases 𝒜.exists_isMinimalAuthorized_subset hA with ⟨M, hMA, hM⟩
    refine ⟨M, hM, ?_⟩
    by_contra hiM
    exact hAerase (𝒜.mono (subset_erase.mpr ⟨hMA, hiM⟩) hM.1)
  · rintro ⟨M, hM, hiM⟩
    exact ⟨M, hM.1, hiM, hM.2 (M.erase i) (erase_ssubset hiM)⟩

end AccessStructure

/-! ### Secret Sharing Schemes, Share Cardinality, and Information Rate -/

/-- A secret sharing scheme on participant type `P`, secret space `S`, randomness type `Rand`, and
participant share types `Share : P → Type*`, consisting of a nonempty finite set of admissible
secrets `secrets`, a share distribution map `share`, and an access structure `access` on which
any authorized coalition uniquely determines the secret. -/
@[ext]
structure SecretSharingScheme (P S Rand : Type*) (Share : P → Type*) where
  /-- The finite set of admissible secrets. -/
  secrets : Finset S
  /-- The set of admissible secrets is nonempty. -/
  secrets_nonempty : secrets.Nonempty
  /-- The share distribution function mapping `(secret, randomness, participant)` to a share. -/
  share : S → Rand → (i : P) → Share i
  /-- The monotone access structure of authorized coalitions. -/
  access : AccessStructure P
  /-- Unique secret recovery on authorized coalitions: if two admissible secrets produce identical
  shares on an authorized coalition `A ∈ access`, the two secrets are equal. -/
  recover_unique :
    ∀ A ∈ access, ∀ s₁ ∈ secrets, ∀ s₂ ∈ secrets, ∀ r₁ r₂ : Rand,
      (∀ i ∈ A, share s₁ r₁ i = share s₂ r₂ i) → s₁ = s₂

/-- A deterministic secret sharing scheme is a secret sharing scheme whose randomness space is
`PUnit`. -/
abbrev DeterministicScheme (P S : Type*) (Share : P → Type*) :=
  SecretSharingScheme P S PUnit Share

namespace SecretSharingScheme

variable {P S Rand : Type*} {Share : P → Type*}

/-- The finite set of all possible shares received by participant `i` as the secret ranges over
`ℛ.secrets` and the randomness ranges over `Rand`. -/
@[expose] def shareSet (ℛ : SecretSharingScheme P S Rand Share) [Fintype Rand] (i : P)
    [DecidableEq (Share i)] : Finset (Share i) :=
  (ℛ.secrets ×ˢ (univ : Finset Rand)).image (fun p ↦ ℛ.share p.1 p.2 i)

/-- A share value `y` belongs to `ℛ.shareSet i` if and only if `y = ℛ.share s r i` for some
admissible secret `s ∈ ℛ.secrets` and randomness `r : Rand`. -/
@[simp, grind =]
theorem mem_shareSet (ℛ : SecretSharingScheme P S Rand Share) [Fintype Rand] (i : P)
    [DecidableEq (Share i)] {y : Share i} :
    y ∈ ℛ.shareSet i ↔ ∃ s ∈ ℛ.secrets, ∃ r : Rand, ℛ.share s r i = y := by
  simp [shareSet, Prod.exists]

/-- Every share generated from an admissible secret `s ∈ ℛ.secrets` belongs to `ℛ.shareSet i`. -/
theorem share_mem_shareSet (ℛ : SecretSharingScheme P S Rand Share) [Fintype Rand] (i : P)
    [DecidableEq (Share i)] {s : S} (hs : s ∈ ℛ.secrets) (r : Rand) :
    ℛ.share s r i ∈ ℛ.shareSet i :=
  (ℛ.mem_shareSet i).mpr ⟨s, hs, r, rfl⟩

/-- When `Rand` is nonempty, `ℛ.shareSet i` is nonempty for every participant `i`. -/
theorem shareSet_nonempty (ℛ : SecretSharingScheme P S Rand Share) [Fintype Rand] [Nonempty Rand]
    (i : P) [DecidableEq (Share i)] :
    (ℛ.shareSet i).Nonempty := by
  rcases ℛ.secrets_nonempty with ⟨s, hs⟩
  rcases ‹Nonempty Rand› with ⟨r⟩
  exact ⟨ℛ.share s r i, ℛ.share_mem_shareSet i hs r⟩

/-- A secret sharing scheme satisfies the combinatorial no-discarding (perfect privacy support)
condition if for every unauthorized coalition `B ∉ ℛ.access`, every joint share vector observed on
`B` under some admissible secret `s₀ ∈ ℛ.secrets` and randomness `r₀` is also realizable under
every alternative admissible secret `s' ∈ ℛ.secrets`. -/
@[expose] def IsNoDiscarding (ℛ : SecretSharingScheme P S Rand Share) : Prop :=
  ∀ B ∉ ℛ.access, ∀ s₀ ∈ ℛ.secrets, ∀ r₀ : Rand, ∀ s' ∈ ℛ.secrets,
    ∃ r' : Rand, ∀ j ∈ B, ℛ.share s' r' j = ℛ.share s₀ r₀ j

/-- Definitional unfolding of `IsNoDiscarding`. -/
theorem isNoDiscarding_def (ℛ : SecretSharingScheme P S Rand Share) :
    ℛ.IsNoDiscarding =
      (∀ B ∉ ℛ.access, ∀ s₀ ∈ ℛ.secrets, ∀ r₀ : Rand, ∀ s' ∈ ℛ.secrets,
        ∃ r' : Rand, ∀ j ∈ B, ℛ.share s' r' j = ℛ.share s₀ r₀ j) :=
  rfl

/-- Equivalence characterization of `IsNoDiscarding`. -/
theorem isNoDiscarding_iff {ℛ : SecretSharingScheme P S Rand Share} :
    ℛ.IsNoDiscarding ↔
      ∀ B ∉ ℛ.access, ∀ s₀ ∈ ℛ.secrets, ∀ r₀ : Rand, ∀ s' ∈ ℛ.secrets,
        ∃ r' : Rand, ∀ j ∈ B, ℛ.share s' r' j = ℛ.share s₀ r₀ j :=
  Iff.rfl

/-- **Share Cardinality Lower Bound**: in any no-discarding secret sharing scheme, every essential
participant `i` has at least as many possible shares as there are admissible secrets:
`ℛ.secrets.card ≤ (ℛ.shareSet i).card`. -/
theorem card_secrets_le_card_shareSet [DecidableEq P] [Fintype Rand] [Nonempty Rand]
    (ℛ : SecretSharingScheme P S Rand Share) (i : P) [DecidableEq (Share i)]
    (hnd : ℛ.IsNoDiscarding) (hess : ℛ.access.IsEssential i) :
    ℛ.secrets.card ≤ (ℛ.shareSet i).card := by
  classical
  rcases hess with ⟨A, hA, hiA, hAerase⟩
  rcases ℛ.secrets_nonempty with ⟨s₀, hs₀⟩
  rcases ‹Nonempty Rand› with ⟨r₀⟩
  have hex : ∀ s ∈ ℛ.secrets, ∃ r' : Rand,
      ∀ j ∈ A.erase i, ℛ.share s r' j = ℛ.share s₀ r₀ j :=
    fun s hs ↦ hnd (A.erase i) hAerase s₀ hs₀ r₀ s hs
  let rChoice : S → Rand := fun s ↦
    if hs : s ∈ ℛ.secrets then (hex s hs).choose else r₀
  have hrChoice : ∀ s ∈ ℛ.secrets, ∀ j ∈ A.erase i,
      ℛ.share s (rChoice s) j = ℛ.share s₀ r₀ j := by
    intro s hs j hj
    dsimp [rChoice]
    split_ifs
    exact (hex s hs).choose_spec j hj
  let f : S → Share i := fun s ↦ ℛ.share s (rChoice s) i
  refine card_le_card_of_injOn f (fun s hs ↦ ?_) (fun s₁ hs₁ s₂ hs₂ hfeq ↦ ?_)
  · exact mem_coe.mpr (ℛ.share_mem_shareSet i (mem_coe.mp hs) (rChoice s))
  · have hs₁' : s₁ ∈ ℛ.secrets := mem_coe.mp hs₁
    have hs₂' : s₂ ∈ ℛ.secrets := mem_coe.mp hs₂
    refine ℛ.recover_unique A hA s₁ hs₁' s₂ hs₂' (rChoice s₁) (rChoice s₂) ?_
    intro j hj
    by_cases hji : j = i
    · subst hji
      exact hfeq
    · have hj_erase : j ∈ A.erase i := mem_erase.mpr ⟨hji, hj⟩
      rw [hrChoice s₁ hs₁' j hj_erase, hrChoice s₂ hs₂' j hj_erase]

/-- The information rate (maximum share-to-secret log-cardinality ratio, i.e., the information
ratio or reciprocal of Stinson's secret-to-share rate) of a secret sharing scheme on a nonempty
finite participant set `P`:
`max_{i ∈ P} (log |shareSet i| / log |secrets|)`. -/
@[expose] noncomputable def informationRate [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share) : ℝ :=
  (univ : Finset P).sup' univ_nonempty
    (fun i ↦ Real.log ((ℛ.shareSet i).card : ℝ) / Real.log (ℛ.secrets.card : ℝ))

/-- Definitional unfolding of `informationRate`. -/
theorem informationRate_def [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share) :
    ℛ.informationRate =
      (univ : Finset P).sup' univ_nonempty
        (fun i ↦ Real.log ((ℛ.shareSet i).card : ℝ) / Real.log (ℛ.secrets.card : ℝ)) :=
  rfl

/-- A secret sharing scheme is ideal if its information rate is equal to `1`. -/
@[expose] def IsIdeal [Fintype P] [Nonempty P] [Fintype Rand] [∀ i, DecidableEq (Share i)]
    (ℛ : SecretSharingScheme P S Rand Share) : Prop :=
  ℛ.informationRate = 1

/-- Definitional unfolding of `IsIdeal`. -/
theorem isIdeal_def [Fintype P] [Nonempty P] [Fintype Rand] [∀ i, DecidableEq (Share i)]
    (ℛ : SecretSharingScheme P S Rand Share) :
    ℛ.IsIdeal = (ℛ.informationRate = 1) :=
  rfl

/-- Equivalence characterization of `IsIdeal`. -/
theorem isIdeal_iff [Fintype P] [Nonempty P] [Fintype Rand] [∀ i, DecidableEq (Share i)]
    {ℛ : SecretSharingScheme P S Rand Share} :
    ℛ.IsIdeal ↔ ℛ.informationRate = 1 :=
  Iff.rfl

/-- If `2 ≤ ℛ.secrets.card` and every participant has at least `ℛ.secrets.card` possible shares,
then `1 ≤ ℛ.informationRate`. -/
theorem one_le_informationRate_of_card_secrets_le [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share)
    (hsec : 2 ≤ ℛ.secrets.card) (hle : ∀ i : P, ℛ.secrets.card ≤ (ℛ.shareSet i).card) :
    1 ≤ ℛ.informationRate := by
  rw [informationRate, le_sup'_iff]
  rcases ‹Nonempty P› with ⟨i⟩
  refine ⟨i, mem_univ i, ?_⟩
  have h1 : (1 : ℝ) < (ℛ.secrets.card : ℝ) := by
    have : (2 : ℝ) ≤ (ℛ.secrets.card : ℝ) := by exact_mod_cast hsec
    linarith
  have hlog_pos : 0 < Real.log (ℛ.secrets.card : ℝ) := Real.log_pos h1
  rw [one_le_div hlog_pos]
  refine Real.log_le_log (by linarith) ?_
  exact_mod_cast hle i

/-- In any no-discarding secret sharing scheme with `2 ≤ ℛ.secrets.card` in which every
participant is essential, the information rate satisfies `1 ≤ ℛ.informationRate`. -/
theorem one_le_informationRate [Fintype P] [Nonempty P] [DecidableEq P] [Fintype Rand]
    [Nonempty Rand] [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share)
    (hsec : 2 ≤ ℛ.secrets.card) (hnd : ℛ.IsNoDiscarding)
    (hess : ∀ i : P, ℛ.access.IsEssential i) :
    1 ≤ ℛ.informationRate :=
  ℛ.one_le_informationRate_of_card_secrets_le hsec
    (fun i ↦ ℛ.card_secrets_le_card_shareSet i hnd (hess i))

/-- When `2 ≤ ℛ.secrets.card` and `ℛ.secrets.card ≤ (ℛ.shareSet i).card` for all `i`, the scheme
`ℛ` is ideal (`ℛ.informationRate = 1`) if and only if `(ℛ.shareSet i).card = ℛ.secrets.card` for
every participant `i`. -/
theorem isIdeal_iff_of_card_secrets_le [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share)
    (hsec : 2 ≤ ℛ.secrets.card) (hle : ∀ i : P, ℛ.secrets.card ≤ (ℛ.shareSet i).card) :
    ℛ.IsIdeal ↔ ∀ i : P, (ℛ.shareSet i).card = ℛ.secrets.card := by
  have h1 : (1 : ℝ) < (ℛ.secrets.card : ℝ) := by
    have : (2 : ℝ) ≤ (ℛ.secrets.card : ℝ) := by exact_mod_cast hsec
    linarith
  have hlog_pos : 0 < Real.log (ℛ.secrets.card : ℝ) := Real.log_pos h1
  have h_one_le : 1 ≤ ℛ.informationRate := ℛ.one_le_informationRate_of_card_secrets_le hsec hle
  have h_rate_iff : ℛ.informationRate = 1 ↔ ℛ.informationRate ≤ 1 :=
    ⟨le_of_eq, fun h ↦ le_antisymm h h_one_le⟩
  rw [isIdeal_iff, h_rate_iff, informationRate, sup'_le_iff]
  simp only [mem_univ, true_implies]
  refine forall_congr' (fun i ↦ ?_)
  rw [div_le_one hlog_pos]
  have hshare_pos : (0 : ℝ) < ((ℛ.shareSet i).card : ℝ) := by
    have : (ℛ.secrets.card : ℝ) ≤ ((ℛ.shareSet i).card : ℝ) := by exact_mod_cast hle i
    linarith
  rw [Real.log_le_log_iff hshare_pos (by linarith)]
  constructor
  · intro hle'
    have hle_nat : (ℛ.shareSet i).card ≤ ℛ.secrets.card := by exact_mod_cast hle'
    exact le_antisymm hle_nat (hle i)
  · intro hEq
    exact_mod_cast le_of_eq hEq

/-- If `2 ≤ ℛ.secrets.card` and `(ℛ.shareSet i).card = ℛ.secrets.card` for every participant `i`,
then `ℛ` is an ideal secret sharing scheme. -/
theorem isIdeal_of_forall_card_shareSet_eq [Fintype P] [Nonempty P] [Fintype Rand]
    [∀ i, DecidableEq (Share i)] (ℛ : SecretSharingScheme P S Rand Share)
    (hsec : 2 ≤ ℛ.secrets.card) (heq : ∀ i : P, (ℛ.shareSet i).card = ℛ.secrets.card) :
    ℛ.IsIdeal :=
  (ℛ.isIdeal_iff_of_card_secrets_le hsec (fun i ↦ le_of_eq (heq i).symm)).mpr heq

end SecretSharingScheme

/-! ### Concrete Non-Vacuity Witnesses -/

/-- Participant weights `![1, 1, 2]` on `Fin 3` for a weighted threshold access structure that is
not an unweighted threshold access structure. -/
@[expose] def weightedThresholdExampleWeights : Fin 3 → ℝ := ![1, 1, 2]

/-- Every weight in `weightedThresholdExampleWeights` is non-negative. -/
theorem weightedThresholdExampleWeights_nonneg (i : Fin 3) :
    0 ≤ weightedThresholdExampleWeights i := by
  fin_cases i <;> norm_num [weightedThresholdExampleWeights]

/-- The weighted threshold access structure on `Fin 3` with weights `(1, 1, 2)` and threshold `3`,
whose minimal authorized coalitions are `{0, 2}` and `{1, 2}`. -/
@[expose] def weightedThresholdExample : AccessStructure (Fin 3) :=
  AccessStructure.ofWeights weightedThresholdExampleWeights
    weightedThresholdExampleWeights_nonneg 3

/-- The coalition `{0, 2}` is a minimal authorized coalition of `weightedThresholdExample`. -/
theorem isMinimalAuthorized_pair_zero_two_weightedThresholdExample :
    weightedThresholdExample.IsMinimalAuthorized ({0, 2} : Finset (Fin 3)) := by
  rw [AccessStructure.isMinimalAuthorized_iff]
  refine ⟨?_, fun B hBA ↦ ?_⟩
  · simp [weightedThresholdExample, weightedThresholdExampleWeights]
    norm_num
  · have hcases : ∀ B : Finset (Fin 3), B ⊂ {0, 2} → B = ∅ ∨ B = {0} ∨ B = {2} := by decide
    rcases hcases B hBA with rfl | rfl | rfl <;>
      norm_num [weightedThresholdExample, weightedThresholdExampleWeights]

/-- The coalition `{1, 2}` is a minimal authorized coalition of `weightedThresholdExample`. -/
theorem isMinimalAuthorized_pair_one_two_weightedThresholdExample :
    weightedThresholdExample.IsMinimalAuthorized ({1, 2} : Finset (Fin 3)) := by
  rw [AccessStructure.isMinimalAuthorized_iff]
  refine ⟨?_, fun B hBA ↦ ?_⟩
  · simp [weightedThresholdExample, weightedThresholdExampleWeights]
    norm_num
  · have hcases : ∀ B : Finset (Fin 3), B ⊂ {1, 2} → B = ∅ ∨ B = {1} ∨ B = {2} := by decide
    rcases hcases B hBA with rfl | rfl | rfl <;>
      norm_num [weightedThresholdExample, weightedThresholdExampleWeights]

/-- The coalition `{0, 1}` of cardinality `2` is unauthorized in `weightedThresholdExample`. -/
theorem pair_zero_one_notMem_weightedThresholdExample :
    ({0, 1} : Finset (Fin 3)) ∉ weightedThresholdExample := by
  simp [weightedThresholdExample, weightedThresholdExampleWeights]
  norm_num

/-- The weighted threshold access structure `weightedThresholdExample` is not equal to any
unweighted `(t, 3)`-threshold access structure. -/
theorem weightedThresholdExample_ne_threshold (t : ℕ) :
    weightedThresholdExample ≠ AccessStructure.threshold (Fin 3) t := by
  intro hEq
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ AccessStructure.threshold (Fin 3) t := by
    rw [← hEq]
    exact isMinimalAuthorized_pair_zero_two_weightedThresholdExample.1
  have h01 : ({0, 1} : Finset (Fin 3)) ∉ AccessStructure.threshold (Fin 3) t := by
    rw [← hEq]
    exact pair_zero_one_notMem_weightedThresholdExample
  rw [AccessStructure.mem_threshold] at h02 h01
  have hc02 : ({0, 2} : Finset (Fin 3)).card = 2 := by decide
  have hc01 : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  omega

/-- The `(2, 2)` additive secret sharing scheme over `ZMod 5` with participant `0` receiving the
random mask `r` and participant `1` receiving `s - r`. -/
@[expose] def additiveSchemeZMod5 :
    SecretSharingScheme (Fin 2) (ZMod 5) (ZMod 5) (fun _ ↦ ZMod 5) where
  secrets := univ
  secrets_nonempty := univ_nonempty
  share s r i := if i = 0 then r else s - r
  access := AccessStructure.threshold (Fin 2) 2
  recover_unique A hA s₁ _ s₂ _ r₁ r₂ hshares := by
    rw [AccessStructure.mem_threshold] at hA
    have hA_univ : A = univ := eq_univ_of_card A (le_antisymm (card_le_univ A) hA)
    have h0 : r₁ = r₂ := by
      simpa using hshares 0 (hA_univ ▸ mem_univ 0)
    have h1 : s₁ - r₁ = s₂ - r₂ := by
      simpa using hshares 1 (hA_univ ▸ mem_univ 1)
    rw [h0] at h1
    exact sub_left_inj.mp h1

/-- The `(2, 2)` additive secret sharing scheme over `ZMod 5` satisfies `IsNoDiscarding`. -/
theorem additiveSchemeZMod5_isNoDiscarding : additiveSchemeZMod5.IsNoDiscarding := by
  intro B hB s₀ _ r₀ s' _
  rw [additiveSchemeZMod5, AccessStructure.mem_threshold, not_le] at hB
  by_cases h1 : (1 : Fin 2) ∈ B
  · have h0 : (0 : Fin 2) ∉ B := by
      intro h0
      have hsub : ({0, 1} : Finset (Fin 2)) ⊆ B := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hcard : 2 ≤ B.card := by
        simpa using card_le_card hsub
      omega
    refine ⟨s' - (s₀ - r₀), fun j hj ↦ ?_⟩
    fin_cases j
    · exact False.elim (h0 hj)
    · simp [additiveSchemeZMod5]
  · refine ⟨r₀, fun j hj ↦ ?_⟩
    fin_cases j
    · simp [additiveSchemeZMod5]
    · exact False.elim (h1 hj)

/-- Both participants in `additiveSchemeZMod5` are essential. -/
theorem additiveSchemeZMod5_isEssential (i : Fin 2) :
    additiveSchemeZMod5.access.IsEssential i := by
  refine ⟨univ, ?_, mem_univ i, ?_⟩
  · simp [additiveSchemeZMod5]
  · simp [additiveSchemeZMod5]

/-- For each participant `i : Fin 2`, the share set of `additiveSchemeZMod5` is all of `ZMod 5`. -/
theorem additiveSchemeZMod5_shareSet_eq_univ (i : Fin 2) :
    additiveSchemeZMod5.shareSet i = univ := by
  ext y
  simp only [SecretSharingScheme.mem_shareSet, mem_univ, iff_true]
  fin_cases i
  · exact ⟨0, mem_univ 0, y, by simp [additiveSchemeZMod5]⟩
  · exact ⟨y, mem_univ y, 0, by simp [additiveSchemeZMod5]⟩

/-- The `(2, 2)` additive secret sharing scheme over `ZMod 5` is ideal (`informationRate = 1`). -/
theorem additiveSchemeZMod5_isIdeal : additiveSchemeZMod5.IsIdeal := by
  refine additiveSchemeZMod5.isIdeal_of_forall_card_shareSet_eq ?_ (fun i ↦ ?_)
  · simp [additiveSchemeZMod5]
  · rw [additiveSchemeZMod5_shareSet_eq_univ i]
    simp [additiveSchemeZMod5]

end PaperLib.SecretSharing
