module

public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Basic
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.Hausdorff
public import PaperLib.SetTheory.FineStructureDeterminacy.GaleStewart.OpenDeterminacy
public import PaperLib.SetTheory.InnerModel.Basic
public import PaperLib.SetTheory.InnerModel.DefinablePowerset
public import PaperLib.SetTheory.InnerModel.LevyReflection
public import Mathlib.SetTheory.Cardinal.Continuum

import PaperLib.SetTheory.InnerModel.Constructible

/-!
# Projective Games, Unfolded Perfect-Set Dichotomy, Constructible Reals, and $x^\#$

Under standard Lean axioms, descriptive game theory and inner-model foundations over Baire space
$\mathbb{N}^\omega$:
1. **Projective sets, Suslin equivalence, and dual pointclass determinacy (`Descriptive`)**:
   `IsProjectiveSet`, `PointclassDeterminacy`, `ProjectiveDeterminacy`,
   `measurableSet_iff_isProjectiveDelta_one`, and
   `forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma`.
2. **Unfolded perfect-set game theorem (`Descriptive`)**:
   `countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy` on `PlayerOneStrategy ℕ` /
   `PlayerTwoStrategy ℕ`, with projective and open specializations.
3. **Constructible reals $L(\mathbb{R})$, $\mathrm{DC}$, and relativized $\mathrm{AD}$
   (`ZFSet`, `ZFClass`)**: `baireRealToZFSet`, `baireSetToZFSet`, `baireStrategyOneToZFSet`,
   `baireStrategyTwoToZFSet`, `constructibleRealsStage`, `constructibleReals`,
   `isInnerModel_constructibleReals`, `SatisfiesDependentChoices`, and `SatisfiesRealDeterminacy`.
4. **Relativized constructibility $L[A]$ and $x^\#$ (`FirstOrder.Language`, `ZFSet`,
   `Descriptive`)**: `setRelPred`, `setWithPred`, `relDefinablePowerset`, `relConstructibleStage`,
   `relConstructibleClass`, and `HasRealSharp`.

## Main declarations
* `Descriptive.IsProjectiveSet`, `Descriptive.PointclassDeterminacy`,
  `Descriptive.ProjectiveDeterminacy`, `Descriptive.measurableSet_iff_isProjectiveDelta_one`,
  `Descriptive.forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma`,
  `Descriptive.countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy`,
  `Descriptive.ProjectiveDeterminacy.countable_or_exists_cantor_isEmbedding`,
  `Descriptive.countable_or_exists_cantor_isEmbedding_of_isOpen`.
* `ZFSet.baireRealToZFSet`, `ZFSet.baireSetToZFSet`, `ZFSet.constructibleRealsStage`,
  `ZFSet.constructibleReals`, `ZFSet.isInnerModel_constructibleReals`,
  `ZFClass.SatisfiesDependentChoices`, `ZFClass.SatisfiesRealDeterminacy`,
  `ZFClass.satisfiesRealDeterminacy_constructibleReals_iff`.
* `FirstOrder.Language.setWithPred`, `ZFSet.relDefinablePowerset`, `ZFSet.relConstructibleStage`,
  `ZFSet.relConstructibleClass`, `Descriptive.HasRealSharp`.
-/

@[expose] public section

universe u

/-! ### Projective sets, Suslin equivalence, and dual pointclass determinacy -/

namespace Descriptive

section ProjectiveDeterminacyBasics

open Cardinal MeasureTheory PiNat Set TopologicalSpace Topology

/-- A subset `A ⊆ X` is **projective** if it belongs to $\boldsymbol{\Sigma}^1_n(X)$ for some
$n \ge 1$. -/
def IsProjectiveSet {X : Type u} [TopologicalSpace X] (A : Set X) : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ IsProjectiveSigma n A

lemma isProjectiveSet_def {X : Type u} [TopologicalSpace X] (A : Set X) :
    IsProjectiveSet A = ∃ n : ℕ, 1 ≤ n ∧ IsProjectiveSigma n A := rfl

@[simp, grind =] lemma isProjectiveSet_iff {X : Type u} [TopologicalSpace X] {A : Set X} :
    IsProjectiveSet A ↔ ∃ n : ℕ, 1 ≤ n ∧ IsProjectiveSigma n A := Iff.rfl

lemma IsProjectiveSigma.isProjectiveSet {X : Type u} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} (hA : IsProjectiveSigma n A) : IsProjectiveSet A := ⟨n, hn, hA⟩

lemma IsProjectivePi.isProjectiveSet {X : Type u} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} (hA : IsProjectivePi n A) : IsProjectiveSet A :=
  ⟨n + 1, Nat.le_add_left 1 n, hA.isProjectiveSigma_succ hn⟩

lemma IsProjectiveDelta.isProjectiveSet {X : Type u} [TopologicalSpace X] {n : ℕ} (hn : 1 ≤ n)
    {A : Set X} (hA : IsProjectiveDelta n A) : IsProjectiveSet A := hA.1.isProjectiveSet hn

lemma isProjectiveSet_empty {X : Type u} [TopologicalSpace X] : IsProjectiveSet (∅ : Set X) :=
  ⟨1, le_rfl, IsProjectiveSigma.empty 1⟩

lemma IsProjectiveSet.preimage {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) {B : Set Y} (hB : IsProjectiveSet B) :
    IsProjectiveSet (f ⁻¹' B) := let ⟨n, hn, hBn⟩ := hB; ⟨n, hn, hBn.preimage hf⟩

/-- **Suslin's Theorem**: on a Polish space with its Borel $\sigma$-algebra, Borel measurability
coincides with $\boldsymbol{\Delta}^1_1(X)$. -/
theorem measurableSet_iff_isProjectiveDelta_one {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    MeasurableSet A ↔ IsProjectiveDelta 1 A :=
  ⟨MeasurableSet.isProjectiveDelta_one,
    fun h ↦ MeasureTheory.AnalyticSet.measurableSet_of_compl h.1.analyticSet h.2.analyticSet⟩

/-- **Pointclass determinacy**: every Baire-space payoff `A` satisfying `Γ A` is determined. -/
def PointclassDeterminacy (Γ : Set (ℕ → ℕ) → Prop) : Prop :=
  ∀ A : Set (ℕ → ℕ), Γ A → IsDetermined A

lemma pointclassDeterminacy_def (Γ : Set (ℕ → ℕ) → Prop) :
    PointclassDeterminacy Γ = ∀ A : Set (ℕ → ℕ), Γ A → IsDetermined A := rfl

@[simp, grind =] lemma pointclassDeterminacy_iff {Γ : Set (ℕ → ℕ) → Prop} :
    PointclassDeterminacy Γ ↔ ∀ A : Set (ℕ → ℕ), Γ A → IsDetermined A := Iff.rfl

/-- **Projective Determinacy** ($\mathrm{PD}$): every projective subset of Baire space is
determined. -/
def ProjectiveDeterminacy : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ A : Set (ℕ → ℕ), IsProjectiveSigma n A → IsDetermined A

lemma projectiveDeterminacy_def :
    ProjectiveDeterminacy =
      ∀ n : ℕ, 1 ≤ n → ∀ A : Set (ℕ → ℕ),
        IsProjectiveSigma n A → IsDetermined A := rfl

@[simp, grind =] lemma projectiveDeterminacy_iff :
    ProjectiveDeterminacy ↔
      ∀ n : ℕ, 1 ≤ n → ∀ A : Set (ℕ → ℕ),
        IsProjectiveSigma n A → IsDetermined A := Iff.rfl

/-- Projective determinacy is equivalent to pointclass determinacy for `IsProjectiveSet`. -/
theorem projectiveDeterminacy_iff_pointclassDeterminacy :
    ProjectiveDeterminacy ↔ PointclassDeterminacy IsProjectiveSet :=
  ⟨fun h A ⟨n, hn, hA⟩ ↦ h n hn A hA, fun h n hn A hA ↦ h A ⟨n, hn, hA⟩⟩

/-- Under standard Lean axioms, witness: there exists an undetermined subset of Baire space `ℕ →
ℕ`. -/
theorem exists_not_isDetermined_nat : ∃ A : Set (ℕ → ℕ), ¬ IsDetermined A :=
  exists_not_isDetermined_of_nontrivial

/-- Under standard Lean axioms, negative witness: the universal pointclass fails
`PointclassDeterminacy`. -/
theorem not_pointclassDeterminacy_univ : ¬ PointclassDeterminacy (fun _ ↦ True) := fun h ↦
  let ⟨A, hA⟩ := exists_not_isDetermined_nat; hA (h A trivial)

/-- Under standard Lean axioms, positive witness: open sets on Baire space satisfy
`PointclassDeterminacy`. -/
theorem pointclassDeterminacy_isOpen : PointclassDeterminacy IsOpen := fun _ hA ↦ hA.isDetermined

/-- Under standard Lean axioms, positive witness: closed sets on Baire space satisfy
`PointclassDeterminacy`. -/
theorem pointclassDeterminacy_isClosed : PointclassDeterminacy IsClosed :=
  fun _ hA ↦ hA.isDetermined

/-- **Dual Pointclass Determinacy Equivalence**: $\boldsymbol{\Pi}^1_k$-determinacy is equivalent to
$\boldsymbol{\Sigma}^1_k$-determinacy on Baire space for every $k \in \mathbb{N}$. -/
theorem forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma (k : ℕ) :
    (∀ A : Set (ℕ → ℕ), IsProjectivePi k A → IsDetermined A) ↔
      (∀ A : Set (ℕ → ℕ), IsProjectiveSigma k A → IsDetermined A) :=
  ⟨fun hPi _ hA ↦ isDetermined_of_forall_firstMove fun a₀ ↦
      hPi _ (hA.isProjectivePi_compl.preimage (continuous_prependWord [a₀])),
   fun hSigma _ hA ↦ isDetermined_of_forall_firstMove fun a₀ ↦
      hSigma _ (hA.isProjectiveSigma_compl.preimage (continuous_prependWord [a₀]))⟩

/-- Pointclass formulation of dual projective determinacy at level `k`. -/
theorem pointclassDeterminacy_isProjectivePi_iff_isProjectiveSigma (k : ℕ) :
    PointclassDeterminacy (IsProjectivePi k) ↔ PointclassDeterminacy (IsProjectiveSigma k) :=
  forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma k

/-- Under `ProjectiveDeterminacy`, every $\boldsymbol{\Pi}^1_n$ subset (`1 ≤ n`) is determined. -/
theorem ProjectiveDeterminacy.isDetermined_of_isProjectivePi (hpd : ProjectiveDeterminacy)
    {n : ℕ} (hn : 1 ≤ n) {A : Set (ℕ → ℕ)} (hA : IsProjectivePi n A) : IsDetermined A :=
  (forall_isProjectivePi_isDetermined_iff_forall_isProjectiveSigma n).mpr (hpd n hn) A hA

/-- Under `ProjectiveDeterminacy`, every projective subset of Baire space is determined. -/
theorem ProjectiveDeterminacy.isDetermined_of_isProjectiveSet (hpd : ProjectiveDeterminacy)
    {A : Set (ℕ → ℕ)} (hA : IsProjectiveSet A) : IsDetermined A :=
  let ⟨n, hn, hAn⟩ := hA; hpd n hn A hAn

/-- Under `ProjectiveDeterminacy`, every Borel measurable subset of Baire space is determined. -/
theorem ProjectiveDeterminacy.isDetermined_of_measurableSet (hpd : ProjectiveDeterminacy)
    {A : Set (ℕ → ℕ)} (hA : MeasurableSet A) : IsDetermined A :=
  hpd 1 le_rfl A hA.isProjectiveDelta_one.1

end ProjectiveDeterminacyBasics

/-! ### Unfolded perfect-set game theorem -/

section UnfoldedPerfectSet

open Cardinal PiNat Set TopologicalSpace Topology

private def stemPairOfNat (m : ℕ) : List ℕ × List ℕ :=
  (Denumerable.eqv (List ℕ × List ℕ)).symm m

private def IsLegalStemCode (m : ℕ) : Prop :=
  (stemPairOfNat m).1 ≠ [] ∧ (stemPairOfNat m).2 ≠ [] ∧
    ¬ ((stemPairOfNat m).1 <+: (stemPairOfNat m).2) ∧
    ¬ ((stemPairOfNat m).2 <+: (stemPairOfNat m).1)

private noncomputable def safeStemChunk (m : ℕ) (b : Bool) : List ℕ :=
  @ite _ (IsLegalStemCode m) (Classical.propDecidable _)
    (if b then (stemPairOfNat m).2 else (stemPairOfNat m).1) [0]

private lemma safeStemChunk_of_legal {m : ℕ} (hm : IsLegalStemCode m) (b : Bool) :
    safeStemChunk m b = if b then (stemPairOfNat m).2 else (stemPairOfNat m).1 :=
  ite_eq_left hm

private lemma length_safeStemChunk_pos (m : ℕ) (b : Bool) : 1 ≤ (safeStemChunk m b).length := by
  classical
  refine List.length_pos_iff.mpr ?_
  by_cases hm : IsLegalStemCode m
  · rw [safeStemChunk_of_legal hm]; cases b; exacts [hm.1, hm.2.1]
  · simp [safeStemChunk, hm]

private noncomputable def unfoldedStem (z : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | j + 1 => unfoldedStem z j ++ safeStemChunk (z (2 * j)) (decide (z (2 * j + 1) ≠ 0))

private lemma le_length_unfoldedStem (z : ℕ → ℕ) :
    ∀ j : ℕ, j ≤ (unfoldedStem z j).length
  | 0 => Nat.zero_le _
  | j + 1 => by
    rw [unfoldedStem, List.length_append]
    have ih := le_length_unfoldedStem z j
    have hpos := length_safeStemChunk_pos (z (2 * j)) (decide (z (2 * j + 1) ≠ 0)); omega

private lemma unfoldedStem_prefix_of_le (z : ℕ → ℕ) {j k : ℕ} (hjk : j ≤ k) :
    unfoldedStem z j <+: unfoldedStem z k :=
  Nat.le_induction (List.prefix_refl _) (fun _ _ ih ↦ ih.trans (List.prefix_append _ _)) _ hjk

private lemma unfoldedStem_congr {z₁ z₂ : ℕ → ℕ} :
    ∀ {j : ℕ}, (∀ r < 2 * j, z₁ r = z₂ r) → unfoldedStem z₁ j = unfoldedStem z₂ j
  | 0, _ => rfl
  | j + 1, h => by
    rw [unfoldedStem, unfoldedStem, unfoldedStem_congr fun r hr ↦ h r (by omega),
      h (2 * j) (by omega), h (2 * j + 1) (by omega)]

private noncomputable def unfoldedPlayMap (z : ℕ → ℕ) (i : ℕ) : ℕ :=
  (unfoldedStem z (i + 1))[i]'(le_length_unfoldedStem z (i + 1))

private lemma seqPrefix_unfoldedPlayMap_unfoldedStem (z : ℕ → ℕ) (j : ℕ) :
    seqPrefix (unfoldedPlayMap z) (unfoldedStem z j).length = unfoldedStem z j :=
  List.ext_getElem (length_seqPrefix _ _) fun i _ hi₂ ↦ (getElem_seqPrefix _ _ _ _).trans <|
    ((unfoldedStem_prefix_of_le z (le_max_right j (i + 1))).getElem
      (le_length_unfoldedStem z (i + 1))).trans
      ((unfoldedStem_prefix_of_le z (le_max_left j (i + 1))).getElem hi₂).symm

private lemma continuous_of_locally_const_prefix {α β : Type*} [TopologicalSpace α]
    [DiscreteTopology α] [TopologicalSpace β] [DiscreteTopology β] {f : (ℕ → α) → β}
    (hloc : ∀ z, ∃ N : ℕ, ∀ z', (∀ r < N, z' r = z r) → f z' = f z) :
    Continuous f := continuous_iff_continuousAt.mpr fun z ↦ by
  rw [ContinuousAt, nhds_discrete (α := β), Filter.tendsto_pure]
  obtain ⟨N, hN⟩ := hloc z
  exact Filter.mem_of_superset
    ((isOpen_wordCylinder (seqPrefix z N)).mem_nhds (self_mem_wordCylinder_seqPrefix z N))
    fun z' hz' ↦ hN z' fun r hr ↦
      (mem_wordCylinder_iff.mp hz' r (by simpa using hr)).trans (getElem_seqPrefix z N r _)

private lemma continuous_unfoldedPlayMap : Continuous unfoldedPlayMap :=
  continuous_pi fun i ↦ continuous_of_locally_const_prefix fun _ ↦
    ⟨2 * (i + 1), fun _ hz' ↦ by simp only [unfoldedPlayMap, unfoldedStem_congr hz']⟩

private def legalMovesSet : Set (ℕ → ℕ) :=
  {z : ℕ → ℕ | ∀ j : ℕ, IsLegalStemCode (z (2 * j))}

private lemma isClosed_legalMovesSet : IsClosed legalMovesSet :=
  (show legalMovesSet = ⋂ j, (fun z : ℕ → ℕ ↦ z (2 * j)) ⁻¹' {m | IsLegalStemCode m} by
    ext; simp [legalMovesSet]) ▸
  isClosed_iInter fun j ↦ (isClosed_discrete _).preimage (continuous_apply (2 * j))

private noncomputable def unfoldedPayoff (A : Set (ℕ → ℕ)) : Set (ℕ → ℕ) :=
  legalMovesSet ∩ unfoldedPlayMap ⁻¹' A

private def cantorPlayOne (σ : PlayerOneStrategy ℕ) (ε : ℕ → Bool) : ℕ → ℕ :=
  playAgainstOne σ (fun j ↦ (ε j).toNat)

private lemma cantorPlayOne_eq_of_lt {σ : PlayerOneStrategy ℕ} {ε₁ ε₂ : ℕ → Bool}
    {j : ℕ} (hj : ∀ i < j, ε₁ i = ε₂ i) :
    (∀ r < 2 * j, cantorPlayOne σ ε₁ r = cantorPlayOne σ ε₂ r) ∧
      cantorPlayOne σ ε₁ (2 * j) = cantorPlayOne σ ε₂ (2 * j) := by
  have hb (i : ℕ) (hi : i < j) := congrArg Bool.toNat (hj i hi)
  refine ⟨fun r hr ↦ ?_, playAgainstOne_two_mul_congr σ hb⟩
  rcases Nat.even_or_odd' r with ⟨k, rfl | rfl⟩
  · exact playAgainstOne_two_mul_congr σ fun i hi ↦ hb i (by omega)
  · simpa [cantorPlayOne] using hb k (by omega)

private noncomputable def cantorMapOne (σ : PlayerOneStrategy ℕ) (ε : ℕ → Bool) :
    ℕ → ℕ := unfoldedPlayMap (cantorPlayOne σ ε)

private lemma injective_cantorMapOne {A : Set (ℕ → ℕ)} {σ : PlayerOneStrategy ℕ}
    (hwin : IsWinningOne (unfoldedPayoff A) σ) : Function.Injective (cantorMapOne σ) := by
  classical
  intro ε₁ ε₂ hEq; by_contra hne
  have hex : ∃ j : ℕ, ε₁ j ≠ ε₂ j := Function.ne_iff.mp hne; let j := Nat.find hex
  obtain ⟨hz_pre, hm_eq⟩ := cantorPlayOne_eq_of_lt (σ := σ)
    fun i hi ↦ not_not.mp (Nat.find_min hex hi)
  have hm_leg : IsLegalStemCode (cantorPlayOne σ ε₁ (2 * j)) :=
    (hwin (followsOne_playAgainstOne σ (fun k ↦ (ε₁ k).toNat))).1 j
  let L := max (unfoldedStem (cantorPlayOne σ ε₁) (j + 1)).length
    (unfoldedStem (cantorPlayOne σ ε₂) (j + 1)).length
  have hpref (ε : ℕ → Bool) (hL : (unfoldedStem (cantorPlayOne σ ε) (j + 1)).length ≤ L) :
      unfoldedStem (cantorPlayOne σ ε) j ++
        safeStemChunk (cantorPlayOne σ ε (2 * j)) (ε j) <+:
        seqPrefix (cantorMapOne σ ε) L := by
    have h1 := seqPrefix_prefix_of_le (cantorMapOne σ ε) hL
    rw [cantorMapOne, seqPrefix_unfoldedPlayMap_unfoldedStem, unfoldedStem] at h1
    simpa [cantorPlayOne, cantorMapOne] using h1
  have hp₁ := hpref ε₁ (le_max_left _ _)
  have hp₂ := hpref ε₂ (le_max_right _ _)
  rw [← unfoldedStem_congr hz_pre, ← hm_eq, ← hEq] at hp₂
  have hcomp := (List.prefix_or_prefix_of_prefix hp₁ hp₂).imp
    (List.prefix_append_right_inj _).mp (List.prefix_append_right_inj _).mp
  rw [safeStemChunk_of_legal hm_leg, safeStemChunk_of_legal hm_leg] at hcomp
  cases hb₁ : ε₁ j <;> cases hb₂ : ε₂ j <;> simp only [hb₁, hb₂] at hcomp
  · exact Nat.find_spec hex (hb₁.trans hb₂.symm)
  · exact hcomp.elim hm_leg.2.2.1 hm_leg.2.2.2
  · exact hcomp.elim hm_leg.2.2.2 hm_leg.2.2.1
  · exact Nat.find_spec hex (hb₁.trans hb₂.symm)

private def pushOdd (h : EvenHistory ℕ) (m : ℕ) : OddHistory ℕ :=
  ⟨h.1 ++ [m], let ⟨k, hk⟩ := h.2; ⟨k, by simp [hk, two_mul]⟩⟩

private def pushEven (h : EvenHistory ℕ) (m resp : ℕ) : EvenHistory ℕ :=
  ⟨h.1 ++ [m, resp], let ⟨k, hk⟩ := h.2; ⟨k + 1, by simp [hk]; omega⟩⟩

private noncomputable def tauHistoryAndStem (τ : PlayerTwoStrategy ℕ) (ms : List ℕ) :
    EvenHistory ℕ × List ℕ :=
  ms.foldl (fun st m ↦ let resp := τ (pushOdd st.1 m)
    (pushEven st.1 m resp, st.2 ++ safeStemChunk m (decide (resp ≠ 0)))) (⟨[], by simp⟩, [])

private lemma tauHistoryAndStem_append (τ : PlayerTwoStrategy ℕ) (ms : List ℕ) (m : ℕ) :
    let st := tauHistoryAndStem τ ms; let resp := τ (pushOdd st.1 m)
    (tauHistoryAndStem τ (ms ++ [m])).1.1 = st.1.1 ++ [m, resp] ∧
    (tauHistoryAndStem τ (ms ++ [m])).2 = st.2 ++ safeStemChunk m (decide (resp ≠ 0)) := by
  simp [tauHistoryAndStem, pushEven]

private lemma tauHistoryAndStem_seqPrefix (τ : PlayerTwoStrategy ℕ) (xI : ℕ → ℕ)
    (j : ℕ) :
    (tauHistoryAndStem τ (seqPrefix xI j)).1.1 = seqPrefix (playAgainstTwo τ xI) (2 * j) ∧
    (tauHistoryAndStem τ (seqPrefix xI j)).2 = unfoldedStem (playAgainstTwo τ xI) j := by
  induction j with
  | zero => simp [tauHistoryAndStem, unfoldedStem]
  | succ j ih =>
    rw [seqPrefix_succ]
    obtain ⟨h1, h2⟩ := tauHistoryAndStem_append τ (seqPrefix xI j) (xI j)
    have hodd : (pushOdd (tauHistoryAndStem τ (seqPrefix xI j)).1 (xI j)).1 =
        seqPrefix (playAgainstTwo τ xI) (2 * j + 1) := by
      dsimp only [pushOdd]; rw [ih.1, seqPrefix_succ, playAgainstTwo_two_mul]
    have hresp : τ (pushOdd (tauHistoryAndStem τ (seqPrefix xI j)).1 (xI j)) =
        playAgainstTwo τ xI (2 * j + 1) := by
      rw [playAgainstTwo_two_mul_add_one]; exact congrArg τ (Subtype.ext hodd)
    exact ⟨by rw [h1, hresp, show 2 * (j + 1) = (2 * j + 1) + 1 by omega,
                  seqPrefix_succ, ← hodd]; simp [pushOdd],
      by rw [h2, ih.2, hresp, unfoldedStem, playAgainstTwo_two_mul]⟩

private def IsRejectedByPosition (τ : PlayerTwoStrategy ℕ) (ms : List ℕ)
    (x : ℕ → ℕ) : Prop :=
  seqPrefix x (tauHistoryAndStem τ ms).2.length = (tauHistoryAndStem τ ms).2 ∧
    ∀ m : ℕ, IsLegalStemCode m →
      seqPrefix x (tauHistoryAndStem τ (ms ++ [m])).2.length ≠
        (tauHistoryAndStem τ (ms ++ [m])).2

private lemma seqPrefix_append_ofRange (x : ℕ → ℕ) (a b : ℕ) :
    seqPrefix x a ++ (List.range b).map (fun i ↦ x (a + i)) = seqPrefix x (a + b) :=
  List.ext_getElem (by simp) fun k hk₁ _ ↦ by
    rw [getElem_seqPrefix]
    by_cases hka : k < a
    · rw [List.getElem_append_left (by simpa using hka), getElem_seqPrefix]
    · rw [List.getElem_append_right (by simpa using not_lt.mp hka)]
      simp only [length_seqPrefix, List.getElem_map, List.getElem_range]; congr 1; omega

private lemma subsingleton_rejected (τ : PlayerTwoStrategy ℕ) (ms : List ℕ) :
    {x : ℕ → ℕ | IsRejectedByPosition τ ms x}.Subsingleton := by
  intro x hx x' hx'; by_contra hne; obtain ⟨r, hr_ne⟩ := Function.ne_iff.mp hne
  let L := (tauHistoryAndStem τ ms).2.length
  have hr_ge : L ≤ r := by
    by_contra! hlt
    have hget (y : ℕ → ℕ) (hy : seqPrefix y L = (tauHistoryAndStem τ ms).2) :
        y r = (tauHistoryAndStem τ ms).2[r] := by
      have h := congrArg (fun l : List ℕ ↦ l[r]?) hy
      rwa [List.getElem?_eq_getElem (by simpa [L] using hlt),
        List.getElem?_eq_getElem hlt, Option.some.injEq, getElem_seqPrefix] at h
    exact hr_ne ((hget x hx.1).trans (hget x' hx'.1).symm)
  let k := r + 1 - L
  let u₀ := (List.range k).map (fun i ↦ x (L + i))
  let u₁ := (List.range k).map (fun i ↦ x' (L + i))
  have hne_u : u₀ ≠ u₁ := fun heq ↦ by
    have hget := congrArg (fun l : List ℕ ↦ l[k - 1]?) heq
    simp only [u₀, u₁, List.getElem?_map, List.getElem?_range (show k - 1 < k by omega),
      Option.map_some, Option.some.injEq] at hget
    exact hr_ne (by convert hget using 2 <;> omega)
  let m := Denumerable.eqv (List ℕ × List ℕ) (u₀, u₁)
  have hm_eq : stemPairOfNat m = (u₀, u₁) :=
    (Denumerable.eqv (List ℕ × List ℕ)).symm_apply_apply _
  have hm_leg : IsLegalStemCode m := by
    rw [IsLegalStemCode, hm_eq]
    exact ⟨by simp [u₀]; omega, by simp [u₁]; omega,
      fun hp ↦ hne_u (hp.eq_of_length (by simp [u₀, u₁])),
      fun hp ↦ hne_u (hp.eq_of_length (by simp [u₀, u₁])).symm⟩
  have hstem := (tauHistoryAndStem_append τ ms m).2
  have hbranch (y : ℕ → ℕ) (hy : IsRejectedByPosition τ ms y)
      (hchunk : safeStemChunk m (decide (τ (pushOdd (tauHistoryAndStem τ ms).1 m) ≠ 0)) =
        (List.range k).map (fun i ↦ y (L + i))) : False := by
    apply hy.2 m hm_leg
    have happ : (tauHistoryAndStem τ ms).2 ++ (List.range k).map (fun i ↦ y (L + i)) =
        seqPrefix y (L + k) := by rw [← hy.1]; exact seqPrefix_append_ofRange y L k
    rw [hstem, hchunk]; simp [happ, L]
  cases hb : decide (τ (pushOdd (tauHistoryAndStem τ ms).1 m) ≠ 0)
  · exact hbranch x hx (by rw [hb, safeStemChunk_of_legal hm_leg, hm_eq]; rfl)
  · exact hbranch x' hx' (by rw [hb, safeStemChunk_of_legal hm_leg, hm_eq]; rfl)

private lemma countable_of_isWinningTwo_unfoldedPayoff {A : Set (ℕ → ℕ)}
    {τ : PlayerTwoStrategy ℕ} (hwin : IsWinningTwo (unfoldedPayoff A) τ) : A.Countable := by
  refine (countable_iUnion fun ms ↦ (subsingleton_rejected τ ms).countable).mono fun x hxA ↦ ?_
  by_contra hnot
  simp only [mem_iUnion, mem_ofPred_eq, IsRejectedByPosition, not_exists, not_and, not_forall,
    not_not] at hnot
  choose nextMove hnext_leg hnext_pre using
    fun p : {ms : List ℕ // seqPrefix x (tauHistoryAndStem τ ms).2.length =
      (tauHistoryAndStem τ ms).2} ↦ hnot p.1 p.2
  let msSeq : ℕ → {ms : List ℕ // seqPrefix x (tauHistoryAndStem τ ms).2.length =
      (tauHistoryAndStem τ ms).2} :=
    Nat.rec ⟨[], rfl⟩ fun _ p ↦ ⟨p.1 ++ [nextMove p], hnext_pre p⟩
  let xI : ℕ → ℕ := fun j ↦ nextMove (msSeq j)
  have hprefix (j : ℕ) : seqPrefix xI j = (msSeq j).1 :=
    Nat.rec rfl (fun _ ih ↦ by rw [seqPrefix_succ, ih]) j
  refine hwin (followsTwo_playAgainstTwo τ xI)
    ⟨fun j ↦ playAgainstTwo_two_mul τ xI j ▸ hnext_leg (msSeq j), ?_⟩
  have hEq : unfoldedPlayMap (playAgainstTwo τ xI) = x := by
    ext i
    have hlen := le_length_unfoldedStem (playAgainstTwo τ xI) (i + 1)
    have hpre : seqPrefix (unfoldedPlayMap (playAgainstTwo τ xI))
        (unfoldedStem (playAgainstTwo τ xI) (i + 1)).length =
        seqPrefix x (unfoldedStem (playAgainstTwo τ xI) (i + 1)).length := by
      rw [seqPrefix_unfoldedPlayMap_unfoldedStem]
      have hm := (msSeq (i + 1)).2
      rw [← hprefix (i + 1), (tauHistoryAndStem_seqPrefix τ xI (i + 1)).2] at hm; exact hm.symm
    have hget := congrArg (fun l : List ℕ ↦ l[i]?) hpre
    rwa [List.getElem?_eq_getElem (by simpa [length_seqPrefix] using hlen),
      List.getElem?_eq_getElem (by simpa [length_seqPrefix] using hlen),
      Option.some.injEq, getElem_seqPrefix, getElem_seqPrefix] at hget
  simpa [hEq] using hxA

/-- **Unfolded Perfect-Set Game Theorem**: if `Γ ⊆ Set (Set (ℕ → ℕ))` is closed under
continuous preimages and intersection with closed sets and every set in `Γ` is determined, then
every `A ∈ Γ` is countable (`#A ≤ ℵ₀`) or embeds `2^ω ↪ A` (`#A = 𝔠`). -/
theorem countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy
    {Γ : Set (Set (ℕ → ℕ))}
    (hpre : ∀ {B : Set (ℕ → ℕ)} {g : (ℕ → ℕ) → (ℕ → ℕ)},
      Continuous g → B ∈ Γ → g ⁻¹' B ∈ Γ)
    (hclosed : ∀ {B C : Set (ℕ → ℕ)}, IsClosed C → B ∈ Γ → C ∩ B ∈ Γ)
    (hdet : ∀ B ∈ Γ, IsDetermined B) {A : Set (ℕ → ℕ)} (hA : A ∈ Γ) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨
      ∃ F : (ℕ → Bool) → (ℕ → ℕ),
        Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum := by
  rcases hdet _ (hclosed isClosed_legalMovesSet (hpre continuous_unfoldedPlayMap hA)) with
    ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · have hinj := injective_cantorMapOne hσ
    have hcont : Continuous (cantorMapOne σ) := continuous_unfoldedPlayMap.comp
      (continuous_pi fun n ↦ continuous_of_locally_const_prefix fun _ ↦
        ⟨n + 1, fun _ hε' ↦ (cantorPlayOne_eq_of_lt hε').1 n (by omega)⟩)
    have hrange : range (cantorMapOne σ) ⊆ A := by
      rintro _ ⟨ε, rfl⟩; exact (hσ (followsOne_playAgainstOne σ (fun j ↦ (ε j).toNat))).2
    have hcard : #A = Cardinal.continuum := le_antisymm
      ((mk_le_of_injective Subtype.val_injective).trans (by simp [aleph0_power_aleph0]))
      ((by simp [two_power_aleph0] : Cardinal.continuum = #(ℕ → Bool)) ▸
        mk_le_of_injective (f := fun ε ↦ (⟨cantorMapOne σ ε, hrange ⟨ε, rfl⟩⟩ : A))
          fun _ _ h ↦ hinj (congrArg Subtype.val h))
    exact Or.inr ⟨cantorMapOne σ, (hcont.isClosedEmbedding hinj).isEmbedding, hrange, hcard⟩
  · have hcnt := countable_of_isWinningTwo_unfoldedPayoff hτ
    exact Or.inl ⟨hcnt, le_aleph0_iff_set_countable.mpr hcnt⟩

private lemma isClosed_isProjectiveDelta_baire {C : Set (ℕ → ℕ)} (hC : IsClosed C) :
    ∀ k : ℕ, IsProjectiveDelta k C
  | 0 => hC.isProjectiveDelta_one
  | m + 1 => hC.isProjectiveDelta_one.mono (Nat.succ_pos m)

/-- Perfect-set dichotomy for $\boldsymbol{\Sigma}^1_k(\mathbb{N}^\omega)$ under
$\boldsymbol{\Sigma}^1_k$-determinacy. -/
theorem countable_or_exists_cantor_isEmbedding_of_isProjectiveSigma_determinacy {k : ℕ}
    (hdet : ∀ B : Set (ℕ → ℕ), IsProjectiveSigma k B → IsDetermined B)
    {A : Set (ℕ → ℕ)} (hA : IsProjectiveSigma k A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨ ∃ F : (ℕ → Bool) → (ℕ → ℕ),
      Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy
    (Γ := {B : Set (ℕ → ℕ) | IsProjectiveSigma k B}) (fun hg hB ↦ hB.preimage hg)
    (fun hC hB ↦ (isClosed_isProjectiveDelta_baire hC k).1.inter hB) hdet hA

/-- Perfect-set dichotomy for $\boldsymbol{\Pi}^1_k(\mathbb{N}^\omega)$ under
$\boldsymbol{\Pi}^1_k$-determinacy. -/
theorem countable_or_exists_cantor_isEmbedding_of_isProjectivePi_determinacy {k : ℕ}
    (hdet : ∀ B : Set (ℕ → ℕ), IsProjectivePi k B → IsDetermined B)
    {A : Set (ℕ → ℕ)} (hA : IsProjectivePi k A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨ ∃ F : (ℕ → Bool) → (ℕ → ℕ),
      Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy
    (Γ := {B : Set (ℕ → ℕ) | IsProjectivePi k B}) (fun hg hB ↦ hB.preimage hg)
    (fun hC hB ↦ (isClosed_isProjectiveDelta_baire hC k).2.inter hB) hdet hA

/-- Under `ProjectiveDeterminacy`, every projective set satisfies the perfect-set dichotomy. -/
theorem ProjectiveDeterminacy.countable_or_exists_cantor_isEmbedding (hpd : ProjectiveDeterminacy)
    {A : Set (ℕ → ℕ)} (hA : IsProjectiveSet A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨ ∃ F : (ℕ → Bool) → (ℕ → ℕ),
      Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  let ⟨n, hn, hAn⟩ := hA
  countable_or_exists_cantor_isEmbedding_of_isProjectiveSigma_determinacy (hpd n hn) hAn

/-- Base-case (under standard Lean axioms) witness: every open subset of Baire space satisfies the
perfect-set
dichotomy via determinacy of `IsOpenBooleanComb`. -/
theorem countable_or_exists_cantor_isEmbedding_of_isOpen {A : Set (ℕ → ℕ)} (hA : IsOpen A) :
    (A.Countable ∧ #A ≤ ℵ₀) ∨ ∃ F : (ℕ → Bool) → (ℕ → ℕ),
      Topology.IsEmbedding F ∧ range F ⊆ A ∧ #A = Cardinal.continuum :=
  countable_or_exists_cantor_isEmbedding_of_pointclassDeterminacy
    (Γ := {B : Set (ℕ → ℕ) | IsOpenBooleanComb B}) (fun hg hB ↦ hB.preimage hg)
    (fun {_ C} hC hB ↦
      (compl_compl C ▸ IsOpenBooleanComb.compl (IsOpenBooleanComb.isOpen hC.isOpen_compl)).inter
        hB)
    (fun _ hB ↦ hB.isDetermined) (IsOpenBooleanComb.isOpen hA)

end UnfoldedPerfectSet

end Descriptive

/-! ### Baire encodings and Gödel's constructible reals $L(\mathbb{R})$ -/

namespace ZFSet

section BaireEncodings

open Order Ordinal

private lemma rank_pair_lt_omega0 {a b : ZFSet.{u}}
    (ha : a.rank < Ordinal.omega0) (hb : b.rank < Ordinal.omega0) :
    (pair a b).rank < Ordinal.omega0 := by
  have hlim := Ordinal.isSuccLimit_omega0
  rw [pair, rank_pair, rank_singleton, rank_pair]
  exact max_lt (hlim.succ_lt (hlim.succ_lt ha))
    (hlim.succ_lt (max_lt (hlim.succ_lt ha) (hlim.succ_lt hb)))

private lemma rank_lt_rank_pair_left (a b : ZFSet.{u}) : a.rank < (pair a b).rank :=
  (rank_lt_of_mem (mem_singleton.mpr rfl)).trans
    (rank_lt_of_mem (mem_insert_iff.mpr (Or.inl rfl)))

/-- Canonical Kuratowski-graph encoding of a Baire real `x : ℕ → ℕ` in `ZFSet.{u}`. -/
noncomputable def baireRealToZFSet (x : ℕ → ℕ) : ZFSet.{u} :=
  iUnion fun n : ℕ ↦ {pair (n : Ordinal.{u}).toZFSet (x n : Ordinal.{u}).toZFSet}

lemma baireRealToZFSet_def (x : ℕ → ℕ) : baireRealToZFSet.{u} x =
    iUnion fun n : ℕ ↦ {pair (n : Ordinal.{u}).toZFSet (x n : Ordinal.{u}).toZFSet} := rfl

@[simp, grind =] lemma mem_baireRealToZFSet_iff {x : ℕ → ℕ} {z : ZFSet.{u}} :
    z ∈ baireRealToZFSet.{u} x ↔
      ∃ n : ℕ, z = pair (n : Ordinal.{u}).toZFSet (x n : Ordinal.{u}).toZFSet := by
  simp [baireRealToZFSet]

/-- The `ZFSet` encoding `baireRealToZFSet` of Baire reals is injective. -/
theorem baireRealToZFSet_injective : Function.Injective baireRealToZFSet.{u} := by
  intro x y hEq; funext n
  have hm := mem_baireRealToZFSet_iff.mp (hEq ▸ mem_baireRealToZFSet_iff.mpr ⟨n, rfl⟩)
  obtain ⟨m, hm⟩ := hm; rw [pair_inj] at hm
  cases Nat.cast_injective (toZFSet_injective hm.1)
  exact Nat.cast_injective (toZFSet_injective hm.2)

@[simp] lemma baireRealToZFSet_inj {x y : ℕ → ℕ} :
    baireRealToZFSet.{u} x = baireRealToZFSet.{u} y ↔ x = y := baireRealToZFSet_injective.eq_iff

/-- The encoded Baire real `baireRealToZFSet x` is a `ZFSet` function `ω → ω`. -/
theorem baireRealToZFSet_mem_funs_omega (x : ℕ → ℕ) :
    baireRealToZFSet.{u} x ∈ omega.funs omega := by
  rw [mem_funs, IsFunc]; refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · obtain ⟨n, rfl⟩ := mem_baireRealToZFSet_iff.mp hz; rw [omega_eq_toZFSet_omega0]
    exact pair_mem_prod.mpr ⟨toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 n),
      toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 (x n))⟩
  · obtain ⟨o, ho, rfl⟩ := mem_toZFSet_iff.mp (omega_eq_toZFSet_omega0 ▸ hz)
    obtain ⟨n, rfl⟩ := lt_omega0.mp ho
    refine ⟨(x n : Ordinal.{u}).toZFSet,
      mem_baireRealToZFSet_iff.mpr ⟨n, rfl⟩, fun _ hw ↦ ?_⟩
    simp only [mem_baireRealToZFSet_iff, pair_inj] at hw; obtain ⟨m, hm1, rfl⟩ := hw
    rw [Nat.cast_injective (toZFSet_injective hm1)]

@[simp] theorem rank_baireRealToZFSet_eq_omega0 (x : ℕ → ℕ) :
    (baireRealToZFSet.{u} x).rank = Ordinal.omega0 :=
  (rank_le_iff.mpr fun _ hz ↦ let ⟨n, hn⟩ := mem_baireRealToZFSet_iff.mp hz; hn ▸
    rank_pair_lt_omega0 ((rank_toZFSet _).trans_lt (natCast_lt_omega0 n))
      ((rank_toZFSet _).trans_lt (natCast_lt_omega0 (x n)))).antisymm <| by
    rw [← isSuccLimit_omega0.iSup_Iio]; refine ciSup_le' fun ⟨o, ho⟩ ↦ ?_
    obtain ⟨n, rfl⟩ := lt_omega0.mp ho
    exact ((rank_toZFSet (n : Ordinal.{u})).symm.trans_lt (rank_lt_rank_pair_left _ _)).le.trans
      (rank_lt_of_mem (mem_baireRealToZFSet_iff.mpr ⟨n, rfl⟩)).le

/-- Canonical encoding of a subset `A ⊆ (ℕ → ℕ)` in `ZFSet.{u}`. -/
noncomputable def baireSetToZFSet (A : Set (ℕ → ℕ)) : ZFSet.{u} :=
  (omega.funs omega).sep fun z ↦ ∃ x ∈ A, z = baireRealToZFSet.{u} x

lemma baireSetToZFSet_def (A : Set (ℕ → ℕ)) : baireSetToZFSet.{u} A =
    (omega.funs omega).sep fun z ↦ ∃ x ∈ A, z = baireRealToZFSet.{u} x := rfl

@[simp, grind =] lemma mem_baireSetToZFSet_iff {A : Set (ℕ → ℕ)} {x : ℕ → ℕ} :
    baireRealToZFSet.{u} x ∈ baireSetToZFSet.{u} A ↔ x ∈ A := by
  simp only [baireSetToZFSet, mem_sep, baireRealToZFSet_inj, exists_eq_right']
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨baireRealToZFSet_mem_funs_omega x, hx⟩⟩

lemma mem_baireSetToZFSet {A : Set (ℕ → ℕ)} {z : ZFSet.{u}} :
    z ∈ baireSetToZFSet.{u} A ↔ ∃ x ∈ A, z = baireRealToZFSet.{u} x := by
  simp only [baireSetToZFSet, mem_sep]
  exact ⟨fun ⟨_, h⟩ ↦ h,
    fun ⟨x, hx, hEq⟩ ↦ ⟨hEq ▸ baireRealToZFSet_mem_funs_omega x, x, hx, hEq⟩⟩

/-- The `ZFSet` encoding `baireSetToZFSet` of subsets of Baire space is injective. -/
theorem baireSetToZFSet_injective : Function.Injective baireSetToZFSet.{u} :=
  fun _ _ hEq ↦ Set.ext fun _ ↦ by
    rw [← mem_baireSetToZFSet_iff.{u}, hEq, mem_baireSetToZFSet_iff]

@[simp] lemma baireSetToZFSet_inj {A B : Set (ℕ → ℕ)} :
    baireSetToZFSet.{u} A = baireSetToZFSet.{u} B ↔ A = B := baireSetToZFSet_injective.eq_iff

/-- Canonical `ZFSet` encoding of a Player I strategy `σ : Descriptive.PlayerOneStrategy ℕ`. -/
noncomputable def baireStrategyOneToZFSet (σ : Descriptive.PlayerOneStrategy ℕ) : ZFSet.{u} :=
  baireRealToZFSet.{u} fun n ↦
    if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 0 then
      σ ⟨_, Nat.even_iff.mpr h⟩ else 0

lemma baireStrategyOneToZFSet_def (σ : Descriptive.PlayerOneStrategy ℕ) :
    baireStrategyOneToZFSet.{u} σ = baireRealToZFSet.{u} fun n ↦
      if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 0 then
        σ ⟨_, Nat.even_iff.mpr h⟩ else 0 := rfl

/-- The `ZFSet` encoding `baireStrategyOneToZFSet` of Player I strategies is injective. -/
theorem baireStrategyOneToZFSet_injective : Function.Injective baireStrategyOneToZFSet.{u} := by
  intro σ₁ σ₂ hEq; funext s
  simpa [Nat.even_iff.mp s.2] using
    congrFun (baireRealToZFSet_injective hEq) (Denumerable.eqv (List ℕ) s.1)

@[simp] lemma baireStrategyOneToZFSet_inj {σ₁ σ₂ : Descriptive.PlayerOneStrategy ℕ} :
    baireStrategyOneToZFSet.{u} σ₁ = baireStrategyOneToZFSet.{u} σ₂ ↔ σ₁ = σ₂ :=
  baireStrategyOneToZFSet_injective.eq_iff

@[simp] theorem rank_baireStrategyOneToZFSet_eq_omega0 (σ : Descriptive.PlayerOneStrategy ℕ) :
    (baireStrategyOneToZFSet.{u} σ).rank = Ordinal.omega0 := rank_baireRealToZFSet_eq_omega0 _

/-- Canonical `ZFSet` encoding of a Player II strategy `τ : Descriptive.PlayerTwoStrategy ℕ`. -/
noncomputable def baireStrategyTwoToZFSet (τ : Descriptive.PlayerTwoStrategy ℕ) : ZFSet.{u} :=
  baireRealToZFSet.{u} fun n ↦
    if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 1 then
      τ ⟨_, Nat.odd_iff.mpr h⟩ else 0

lemma baireStrategyTwoToZFSet_def (τ : Descriptive.PlayerTwoStrategy ℕ) :
    baireStrategyTwoToZFSet.{u} τ = baireRealToZFSet.{u} fun n ↦
      if h : ((Denumerable.eqv (List ℕ)).symm n).length % 2 = 1 then
        τ ⟨_, Nat.odd_iff.mpr h⟩ else 0 := rfl

/-- The `ZFSet` encoding `baireStrategyTwoToZFSet` of Player II strategies is injective. -/
theorem baireStrategyTwoToZFSet_injective : Function.Injective baireStrategyTwoToZFSet.{u} := by
  intro τ₁ τ₂ hEq; funext s
  simpa [Nat.odd_iff.mp s.2] using
    congrFun (baireRealToZFSet_injective hEq) (Denumerable.eqv (List ℕ) s.1)

@[simp] lemma baireStrategyTwoToZFSet_inj {τ₁ τ₂ : Descriptive.PlayerTwoStrategy ℕ} :
    baireStrategyTwoToZFSet.{u} τ₁ = baireStrategyTwoToZFSet.{u} τ₂ ↔ τ₁ = τ₂ :=
  baireStrategyTwoToZFSet_injective.eq_iff

@[simp] theorem rank_baireStrategyTwoToZFSet_eq_omega0 (τ : Descriptive.PlayerTwoStrategy ℕ) :
    (baireStrategyTwoToZFSet.{u} τ).rank = Ordinal.omega0 := rank_baireRealToZFSet_eq_omega0 _

end BaireEncodings

section ConstructibleReals

open FirstOrder FirstOrder.Language Order Ordinal

private lemma sep_isOrdinal_mem_definablePowerset {t : ZFSet.{u}} (ht : t.IsTransitive) :
    t.sep IsOrdinal ∈ t.definablePowerset := by
  let ψ : Language.set.BoundedFormula (t : ZFClass.{u}) 1 :=
    BoundedFormula.relabel (fun e : Empty ↦ e.elim) thetaOrd
  refine mem_definablePowerset_iff_boundedFormula.mpr ⟨sep_subset, ψ, fun z ↦ ?_⟩
  have hrel : ψ.Realize id ![z] ↔ z.1.IsOrdinal := by
    simp only [ψ, BoundedFormula.realize_relabel, Fin.natAdd_zero, Fin.cast_refl, Function.comp_id]
    exact realize_thetaOrd_iff_isOrdinal (ZFClass.isTransitiveClass_coe_iff.mpr ht) _ z
  rw [hrel, mem_sep]; exact and_iff_right z.2

private lemma stage_mem_of_lt {F : Ordinal.{u} → ZFSet.{u}}
    (htr : ∀ α, (F α).IsTransitive) (hsucc : ∀ α, (F α).definablePowerset ⊆ F (α + 1))
    (hlim : ∀ o, IsSuccLimit o → F o = iUnion fun b : Set.Iio o ↦ F b.1)
    {α β : Ordinal.{u}} (h : α < β) : F α ∈ F β := by
  induction β using Ordinal.limitRecOn with
  | zero => exact (not_lt_bot h).elim
  | add_one γ ih =>
    rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp h) with hlt | rfl
    · exact hsucc γ ((htr γ).subset_definablePowerset (ih hlt))
    · exact hsucc α (self_mem_definablePowerset _)
  | limit γ hγ ih =>
    rw [hlim γ hγ]
    exact mem_iUnion.mpr ⟨⟨α + 1, hγ.succ_lt h⟩,
      ih (α + 1) (hγ.succ_lt h) (lt_add_of_pos_right α zero_lt_one)⟩

/-- Stage $L_\alpha(\mathbb{R})$ of Gödel's constructible reals hierarchy. -/
noncomputable def constructibleRealsStage (α : Ordinal.{u}) : ZFSet.{u} :=
  limitRecOn α (vonNeumann omega0 ∪ baireSetToZFSet.{u} Set.univ)
    (fun _ s ↦ definablePowerset s) (fun _ _ IH ↦ iUnion fun β : Set.Iio _ ↦ IH β.1 β.2)

lemma constructibleRealsStage_def (α : Ordinal.{u}) :
    constructibleRealsStage α =
      limitRecOn α (vonNeumann omega0 ∪ baireSetToZFSet.{u} Set.univ)
        (fun _ s ↦ definablePowerset s)
        (fun _ _ IH ↦ iUnion fun β : Set.Iio _ ↦ IH β.1 β.2) := rfl

@[simp] theorem constructibleRealsStage_zero :
    constructibleRealsStage (0 : Ordinal.{u}) =
      vonNeumann Ordinal.omega0 ∪ baireSetToZFSet.{u} Set.univ := limitRecOn_zero _ _ _

@[simp] theorem constructibleRealsStage_add_one (α : Ordinal.{u}) :
    constructibleRealsStage (α + 1) = (constructibleRealsStage α).definablePowerset :=
  limitRecOn_add_one α _ _ _

/-- At a limit ordinal `o`, $L_o(\mathbb{R}) = \bigcup_{\beta < o} L_\beta(\mathbb{R})$. -/
theorem constructibleRealsStage_of_isSuccLimit {o : Ordinal.{u}} (ho : IsSuccLimit o) :
    constructibleRealsStage o = iUnion fun b : Set.Iio o ↦ constructibleRealsStage b.1 :=
  limitRecOn_limit o _ _ _ ho

/-- The constructible reals universe $L(\mathbb{R}) = \bigcup_{\alpha} L_\alpha(\mathbb{R})$. -/
noncomputable def constructibleReals : ZFClass.{u} :=
  ⋃ α : Ordinal.{u}, (constructibleRealsStage α : ZFClass.{u})

lemma constructibleReals_def :
    constructibleReals.{u} = ⋃ α : Ordinal.{u}, (constructibleRealsStage α : ZFClass.{u}) := rfl

@[simp, grind =] theorem mem_constructibleReals_iff {x : ZFSet.{u}} :
    x ∈ constructibleReals.{u} ↔
      ∃ α : Ordinal.{u}, x ∈ constructibleRealsStage α := Set.mem_iUnion

/-- Every stage $L_\alpha(\mathbb{R})$ is a transitive set. -/
theorem isTransitive_constructibleRealsStage (α : Ordinal.{u}) :
    (constructibleRealsStage α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    intro x hx y hy; rw [constructibleRealsStage_zero, mem_union] at hx ⊢; refine Or.inl ?_
    rcases hx with hx | hx
    · exact (isTransitive_vonNeumann omega0).mem_trans hy hx
    · obtain ⟨f, _, rfl⟩ := mem_baireSetToZFSet.mp hx
      obtain ⟨n, rfl⟩ := mem_baireRealToZFSet_iff.mp hy
      exact mem_vonNeumann.mpr (rank_pair_lt_omega0
        ((rank_toZFSet _).trans_lt (natCast_lt_omega0 n))
        ((rank_toZFSet _).trans_lt (natCast_lt_omega0 (f n))))
  | add_one _ ih => rw [constructibleRealsStage_add_one]; exact ih.definablePowerset
  | limit _ hlim ih =>
    rw [constructibleRealsStage_of_isSuccLimit hlim]; exact IsTransitive.iUnion fun b ↦ ih b.1 b.2

/-- The constructible reals universe $L(\mathbb{R})$ is a transitive class. -/
theorem isTransitiveClass_constructibleReals : ZFClass.IsTransitiveClass constructibleReals.{u} :=
  ZFClass.isTransitiveClass_iUnion fun α ↦
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_constructibleRealsStage α)

/-- For $\alpha < \beta$, $L_\alpha(\mathbb{R}) \in L_\beta(\mathbb{R})$. -/
theorem constructibleRealsStage_mem_of_lt {α β : Ordinal.{u}} (h : α < β) :
    constructibleRealsStage α ∈ constructibleRealsStage β :=
  stage_mem_of_lt isTransitive_constructibleRealsStage
    (fun γ ↦ constructibleRealsStage_add_one γ ▸ subset_rfl)
    (fun _ ↦ constructibleRealsStage_of_isSuccLimit) h

/-- The constructible reals stages $L_\alpha(\mathbb{R})$ are monotone in $\alpha$. -/
theorem constructibleRealsStage_subset_of_le {α β : Ordinal.{u}} (h : α ≤ β) :
    constructibleRealsStage α ⊆ constructibleRealsStage β :=
  (eq_or_lt_of_le h).elim (fun hEq ↦ hEq ▸ subset_rfl) fun hlt ↦
    (isTransitive_constructibleRealsStage β).subset_of_mem (constructibleRealsStage_mem_of_lt hlt)

/-- `constructibleRealsStage` is a continuous cumulative filtration of `constructibleReals`. -/
theorem isCumulativeFiltration_constructibleReals :
    ZFClass.IsCumulativeFiltration constructibleRealsStage.{u} constructibleReals.{u} :=
  ZFClass.isCumulativeFiltration_iff.mpr ⟨fun _ _ ↦ constructibleRealsStage_subset_of_le,
    fun _ ho ↦ constructibleRealsStage_of_isSuccLimit ho, constructibleReals_def.symm⟩

/-- The constructible reals universe $L(\mathbb{R})$ is almost universal. -/
theorem isAlmostUniversal_constructibleReals : ZFClass.IsAlmostUniversal constructibleReals.{u} :=
  ZFClass.isAlmostUniversal_of_filtration isCumulativeFiltration_constructibleReals.monotone
    isCumulativeFiltration_constructibleReals.iUnion_eq fun α ↦
      mem_constructibleReals_iff.mpr
        ⟨α + 1, constructibleRealsStage_mem_of_lt (lt_add_of_pos_right α zero_lt_one)⟩

/-- Exact ordinal trace of $L_\alpha(\mathbb{R})$: $L_\alpha(\mathbb{R}) \cap \mathrm{On} =
\omega + \alpha$. -/
@[simp] theorem sep_isOrdinal_constructibleRealsStage (α : Ordinal.{u}) :
    (constructibleRealsStage α).sep IsOrdinal = (Ordinal.omega0 + α).toZFSet := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [add_zero, constructibleRealsStage_zero]; ext z; rw [mem_sep, mem_union]
    refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨Or.inl (mem_vonNeumann.mpr
      (rank_toZFSet omega0 ▸ rank_lt_of_mem hz)), (isOrdinal_toZFSet omega0).mem hz⟩⟩
    rcases hz with hv | hreal
    · exact hord.toZFSet_rank_eq ▸ toZFSet_mem_toZFSet_iff.mpr (mem_vonNeumann.mp hv)
    · obtain ⟨f, _, rfl⟩ := mem_baireSetToZFSet.mp hreal
      have h0 : (∅ : ZFSet.{u}) ∈ baireRealToZFSet.{u} f := by
        rw [← hord.toZFSet_rank_eq, rank_baireRealToZFSet_eq_omega0, ← toZFSet_zero]
        exact toZFSet_mem_toZFSet_iff.mpr omega0_pos
      obtain ⟨n, hn⟩ := mem_baireRealToZFSet_iff.mp h0
      exact (notMem_empty ({(n : Ordinal.{u}).toZFSet} : ZFSet.{u})
        (hn ▸ mem_insert_iff.mpr (Or.inl rfl))).elim
  | add_one γ ih =>
    rw [constructibleRealsStage_add_one, ← add_assoc]
    have hmem : (omega0 + γ).toZFSet ∈ (constructibleRealsStage γ).definablePowerset :=
      ih ▸ sep_isOrdinal_mem_definablePowerset (isTransitive_constructibleRealsStage γ)
    ext z; rw [mem_sep]
    refine ⟨fun ⟨hz, hord⟩ ↦ ?_, fun hz ↦ ⟨?_, (isOrdinal_toZFSet _).mem hz⟩⟩
    · rw [← hord.toZFSet_rank_eq, toZFSet_mem_toZFSet_iff, Order.lt_add_one_iff]
      exact (rank_mono fun w hw ↦
        ih ▸ mem_sep.mpr ⟨subset_of_mem_definablePowerset hz hw, hord.mem hw⟩).trans_eq
        (rank_toZFSet _)
    · rcases mem_insert_iff.mp (toZFSet_add_one _ ▸ hz) with rfl | hlt
      · exact hmem
      · exact (isTransitive_constructibleRealsStage γ).definablePowerset.mem_trans hlt hmem
  | limit γ hγ ih =>
    rw [constructibleRealsStage_of_isSuccLimit hγ]; ext z; rw [mem_sep, mem_iUnion]
    refine ⟨fun ⟨⟨b, hzb⟩, hord⟩ ↦ ?_, fun hz ↦ ?_⟩
    · obtain ⟨δ, hδ, rfl⟩ := mem_toZFSet_iff.mp (ih b.1 b.2 ▸ mem_sep.mpr ⟨hzb, hord⟩)
      exact toZFSet_mem_toZFSet_iff.mpr (hδ.trans ((add_lt_add_iff_left omega0).mpr b.2))
    · obtain ⟨δ, hδ, rfl⟩ := mem_toZFSet_iff.mp hz
      obtain ⟨b, hbγ, hδb⟩ : ∃ b < γ, δ < omega0 + b := by
        rcases lt_or_ge δ omega0 with hlt | hge
        · exact ⟨0, hγ.bot_lt, by simpa using hlt⟩
        · obtain ⟨η, rfl⟩ := exists_add_of_le hge
          exact ⟨η + 1, hγ.succ_lt ((add_lt_add_iff_left omega0).mp hδ),
            (add_lt_add_iff_left omega0).mpr (lt_add_one η)⟩
      exact ⟨⟨⟨b, hbγ⟩, (mem_sep.mp (ih b hbγ ▸ toZFSet_mem_toZFSet_iff.mpr hδb)).1⟩,
        isOrdinal_toZFSet δ⟩

/-- Every von Neumann ordinal `α.toZFSet` belongs to $L(\mathbb{R})$. -/
theorem toZFSet_mem_constructibleReals (α : Ordinal.{u}) : α.toZFSet ∈ constructibleReals.{u} :=
  mem_constructibleReals_iff.mpr ⟨α + 1, (mem_sep.mp (sep_isOrdinal_constructibleRealsStage _ ▸
    toZFSet_mem_toZFSet_iff.mpr ((by simp : α ≤ omega0 + α).trans_lt
      ((add_lt_add_iff_left omega0).mpr (lt_add_one α))))).1⟩

private lemma exists_mem_lr_both {x y : ZFSet.{u}}
    (hx : x ∈ constructibleReals.{u}) (hy : y ∈ constructibleReals.{u}) :
    ∃ α : Ordinal.{u}, x ∈ constructibleRealsStage α ∧ y ∈ constructibleRealsStage α :=
  let ⟨α, hxα⟩ := mem_constructibleReals_iff.mp hx
  let ⟨β, hyβ⟩ := mem_constructibleReals_iff.mp hy
  ⟨max α β, constructibleRealsStage_subset_of_le (le_max_left α β) hxα,
    constructibleRealsStage_subset_of_le (le_max_right α β) hyβ⟩

/-- $L(\mathbb{R})$ is rudimentarily closed. -/
theorem isRudimentaryClosed_constructibleReals :
    ZFClass.IsRudimentaryClosed constructibleReals.{u} :=
  ZFClass.isRudimentaryClosed_iff.mpr
    ⟨toZFSet_zero ▸ toZFSet_mem_constructibleReals 0,
     omega_eq_toZFSet_omega0 ▸ toZFSet_mem_constructibleReals omega0,
     fun _ _ hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_lr_both hx hy
       mem_constructibleReals_iff.mpr
         ⟨α + 1, constructibleRealsStage_add_one α ▸ upair_mem_definablePowerset hxα hyα⟩,
     fun _ hx ↦ let ⟨α, hxα⟩ := mem_constructibleReals_iff.mp hx
       mem_constructibleReals_iff.mpr ⟨α + 1, constructibleRealsStage_add_one α ▸
         sUnion_mem_definablePowerset_of_isTransitive
           (isTransitive_constructibleRealsStage α) hxα⟩,
     fun _ _ hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_lr_both hx hy
       mem_constructibleReals_iff.mpr ⟨α + 1, constructibleRealsStage_add_one α ▸
         sdiff_mem_definablePowerset_of_isTransitive
           (isTransitive_constructibleRealsStage α) hxα hyα⟩,
     fun _ _ hx hy ↦ let ⟨α, hxα, hyα⟩ := exists_mem_lr_both hx hy
       mem_constructibleReals_iff.mpr ⟨α + 1 + 1 + 1, by
         rw [constructibleRealsStage_add_one, constructibleRealsStage_add_one,
           constructibleRealsStage_add_one]
         exact prod_mem_definablePowerset_iterate_three_of_isTransitive
           (isTransitive_constructibleRealsStage α) hxα hyα⟩⟩

/-- **Relativized Comprehension in $L(\mathbb{R})$** via Montague–Lévy reflection. -/
theorem satisfiesComprehension_constructibleReals :
    ZFClass.SatisfiesComprehension constructibleReals.{u} :=
  ZFClass.satisfiesComprehension_iff.mpr fun x hx φ ↦ by
    obtain ⟨β, hxβ⟩ := mem_constructibleReals_iff.mp hx
    obtain ⟨α, hβα, _, φ_α, hφ_α⟩ :=
      isCumulativeFiltration_constructibleReals.exists_gt_restrict_formula_reflects φ β
    have hxα := constructibleRealsStage_subset_of_le hβα.le hxβ
    let y_φ : ZFSet.{u} := (constructibleRealsStage α).sep fun z ↦
      ∃ hz : z ∈ constructibleRealsStage α, φ_α.Realize (Sum.elim id ![⟨z, hz⟩])
    have hinter : x ∩ y_φ ∈ constructibleRealsStage (α + 1) :=
      constructibleRealsStage_add_one α ▸ inter_mem_definablePowerset
        ((isTransitive_constructibleRealsStage α).subset_definablePowerset hxα)
        (mem_definablePowerset_iff.mpr ⟨sep_subset, φ_α, fun _ ↦ by simp [y_φ]⟩)
    have heq : x.sep (fun z ↦ ∃ hz : z ∈ constructibleReals.{u},
        φ.Realize (Sum.elim id ![⟨z, hz⟩])) = x ∩ y_φ := by
      ext z; rw [mem_sep, mem_inter]; refine and_congr_right fun hzx ↦ ?_
      have hzα := (isTransitive_constructibleRealsStage α).subset_of_mem hxα hzx
      have hzL := isCumulativeFiltration_constructibleReals.coe_subset α hzα
      have hincl : Set.inclusion (isCumulativeFiltration_constructibleReals.coe_subset α) ∘
          ![⟨z, hzα⟩] = ![⟨z, hzL⟩] := funext (Fin.forall_fin_one.mpr rfl)
      simp only [y_φ, mem_sep, hzα, hzL, exists_true_left, true_and, hφ_α ![⟨z, hzα⟩],
        hincl]
    exact mem_constructibleReals_iff.mpr ⟨α + 1, heq ▸ hinter⟩

/-- **Inner-Model Theorem for $L(\mathbb{R})$**: `ZFSet.constructibleReals` is a proper-class inner
model of $\mathrm{ZF}$. -/
theorem isInnerModel_constructibleReals : ZFClass.IsInnerModel constructibleReals.{u} :=
  ZFClass.isInnerModel_iff.mpr ⟨isTransitiveClass_constructibleReals,
    isRudimentaryClosed_constructibleReals, isAlmostUniversal_constructibleReals,
    satisfiesComprehension_constructibleReals, toZFSet_mem_constructibleReals⟩

/-- Every encoded Baire real `baireRealToZFSet x` belongs to $L(\mathbb{R})$. -/
theorem baireRealToZFSet_mem_constructibleReals (x : ℕ → ℕ) :
    baireRealToZFSet.{u} x ∈ constructibleReals.{u} :=
  mem_constructibleReals_iff.mpr ⟨0, constructibleRealsStage_zero ▸
    mem_union.mpr (Or.inr (mem_baireSetToZFSet_iff.mpr trivial))⟩

/-- Every encoded Player I strategy `baireStrategyOneToZFSet σ` belongs to $L(\mathbb{R})$. -/
theorem baireStrategyOneToZFSet_mem_constructibleReals (σ : Descriptive.PlayerOneStrategy ℕ) :
    baireStrategyOneToZFSet.{u} σ ∈ constructibleReals.{u} :=
  baireRealToZFSet_mem_constructibleReals _

/-- Every encoded Player II strategy `baireStrategyTwoToZFSet τ` belongs to $L(\mathbb{R})$. -/
theorem baireStrategyTwoToZFSet_mem_constructibleReals (τ : Descriptive.PlayerTwoStrategy ℕ) :
    baireStrategyTwoToZFSet.{u} τ ∈ constructibleReals.{u} :=
  baireRealToZFSet_mem_constructibleReals _

end ConstructibleReals

end ZFSet

/-! ### Dependent Choices and relativized real determinacy -/

namespace ZFClass

section DependentChoicesAndAD

open Ordinal ZFSet

/-- **Relativized Dependent Choices** ($\mathrm{DC}$ in `M : ZFClass.{u}`). -/
def SatisfiesDependentChoices (M : ZFClass.{u}) : Prop :=
  ∀ X ∈ M, X ≠ ∅ → ∀ R ∈ M, (∀ x ∈ X, ∃ y ∈ X, pair x y ∈ R) →
    ∃ f ∈ M, IsFunc omega0.toZFSet X f ∧ ∀ n : ℕ, ∀ x y : ZFSet.{u},
      pair (n : Ordinal.{u}).toZFSet x ∈ f →
      pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet y ∈ f → pair x y ∈ R

lemma satisfiesDependentChoices_def (M : ZFClass.{u}) : SatisfiesDependentChoices M =
    ∀ X ∈ M, X ≠ ∅ → ∀ R ∈ M, (∀ x ∈ X, ∃ y ∈ X, pair x y ∈ R) →
      ∃ f ∈ M, IsFunc omega0.toZFSet X f ∧ ∀ n : ℕ, ∀ x y : ZFSet.{u},
        pair (n : Ordinal.{u}).toZFSet x ∈ f →
        pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet y ∈ f → pair x y ∈ R := rfl

@[simp, grind =] lemma satisfiesDependentChoices_iff {M : ZFClass.{u}} :
    SatisfiesDependentChoices M ↔
      ∀ X ∈ M, X ≠ ∅ → ∀ R ∈ M, (∀ x ∈ X, ∃ y ∈ X, pair x y ∈ R) →
        ∃ f ∈ M, IsFunc omega0.toZFSet X f ∧ ∀ n : ℕ, ∀ x y : ZFSet.{u},
          pair (n : Ordinal.{u}).toZFSet x ∈ f →
          pair ((n + 1 : ℕ) : Ordinal.{u}).toZFSet y ∈ f → pair x y ∈ R := Iff.rfl

/-- Positive witness: `Set.univ : ZFClass.{u}` satisfies Dependent Choices. -/
theorem satisfiesDependentChoices_univ : SatisfiesDependentChoices (Set.univ : ZFClass.{u}) := by
  classical
  intro X _ hXne R _ htot
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : ZFSet.{u}, x₀ ∈ X := by
    by_contra! hemp
    exact hXne (ZFSet.ext fun z ↦
      ⟨fun hz ↦ (hemp z hz).elim, fun hz ↦ (notMem_empty z hz).elim⟩)
  let seq : ℕ → {z : ZFSet.{u} // z ∈ X} := Nat.rec ⟨x₀, hx₀⟩ fun _ cur ↦
    ⟨Classical.choose (htot cur.1 cur.2), (Classical.choose_spec (htot cur.1 cur.2)).1⟩
  let f : ZFSet.{u} := iUnion fun n : ℕ ↦ {pair (n : Ordinal.{u}).toZFSet (seq n).1}
  refine ⟨f, trivial, ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun n x y hnx hny ↦ ?_⟩
  · simp only [f, mem_iUnion, mem_singleton] at hp; rcases hp with ⟨n, rfl⟩
    exact pair_mem_prod.mpr ⟨toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 n), (seq n).2⟩
  · obtain ⟨o, ho, rfl⟩ := mem_toZFSet_iff.mp hu; obtain ⟨n, rfl⟩ := lt_omega0.mp ho
    refine ⟨(seq n).1, by simp only [f, mem_iUnion, mem_singleton]; exact ⟨n, rfl⟩,
      fun _ hw ↦ ?_⟩
    simp only [f, mem_iUnion, mem_singleton, pair_inj] at hw
    rcases hw with ⟨m, hm, rfl⟩; rw [Nat.cast_injective (toZFSet_injective hm)]
  · simp only [f, mem_iUnion, mem_singleton, pair_inj] at hnx hny
    rcases hnx with ⟨m₁, hm₁, rfl⟩; rcases hny with ⟨m₂, hm₂, rfl⟩
    obtain rfl := Nat.cast_injective (toZFSet_injective hm₁)
    obtain rfl := Nat.cast_injective (toZFSet_injective hm₂)
    exact (Classical.choose_spec (htot (seq n).1 (seq n).2)).2

/-- Negative witness: $V_\omega$ refutes Dependent Choices. -/
theorem not_satisfiesDependentChoices_vonNeumann_omega0 :
    ¬ SatisfiesDependentChoices (vonNeumann omega0 : ZFClass.{u}) := by
  intro hdc; have hlim := isSuccLimit_omega0
  have h0 : (∅ : ZFSet.{u}).rank < omega0 := rank_empty.trans_lt omega0_pos
  have hX : ({∅} : ZFSet.{u}) ∈ (vonNeumann omega0 : ZFClass.{u}) :=
    mem_vonNeumann.mpr (by rw [rank_singleton]; exact hlim.succ_lt h0)
  have hR : ({pair ∅ ∅} : ZFSet.{u}) ∈ (vonNeumann omega0 : ZFClass.{u}) :=
    mem_vonNeumann.mpr (by rw [rank_singleton]; exact hlim.succ_lt (rank_pair_lt_omega0 h0 h0))
  have hXne : ({∅} : ZFSet.{u}) ≠ ∅ := fun h ↦ by
    have hm : (∅ : ZFSet.{u}) ∈ ({∅} : ZFSet.{u}) := mem_singleton.mpr rfl
    rw [h] at hm; exact notMem_empty ∅ hm
  obtain ⟨f, hfV, hfFunc, _⟩ := hdc _ hX hXne _ hR fun x hx ↦ by
    rw [mem_singleton.mp hx]; exact ⟨∅, mem_singleton.mpr rfl, mem_singleton.mpr rfl⟩
  obtain ⟨n, hn⟩ := lt_omega0.mp (mem_vonNeumann.mp hfV)
  obtain ⟨_, hy, _⟩ := hfFunc.2 (n : Ordinal.{u}).toZFSet
    (toZFSet_mem_toZFSet_iff.mpr (natCast_lt_omega0 n))
  exact (((rank_toZFSet (n : Ordinal.{u})).symm.trans_lt (rank_lt_rank_pair_left _ _)).trans
    (rank_lt_of_mem hy)).ne hn.symm

/-- **Relativized Axiom of Determinacy** ($\mathrm{AD}$ in `M : ZFClass.{u}`): every subset of
Baire space coded in `M` admits a Player I or Player II strategy coded in `M` that wins against
all plays coded in `M`. -/
def SatisfiesRealDeterminacy (M : ZFClass.{u}) : Prop :=
  ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
    (∃ σ : Descriptive.PlayerOneStrategy ℕ,
      baireStrategyOneToZFSet.{u} σ ∈ M ∧
        ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
          Descriptive.FollowsOne σ x → x ∈ A) ∨
    (∃ τ : Descriptive.PlayerTwoStrategy ℕ,
      baireStrategyTwoToZFSet.{u} τ ∈ M ∧
        ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
          Descriptive.FollowsTwo τ x → x ∉ A)

lemma satisfiesRealDeterminacy_def (M : ZFClass.{u}) : SatisfiesRealDeterminacy M =
    ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
      (∃ σ : Descriptive.PlayerOneStrategy ℕ,
        baireStrategyOneToZFSet.{u} σ ∈ M ∧
          ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
            Descriptive.FollowsOne σ x → x ∈ A) ∨
      (∃ τ : Descriptive.PlayerTwoStrategy ℕ,
        baireStrategyTwoToZFSet.{u} τ ∈ M ∧
          ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
            Descriptive.FollowsTwo τ x → x ∉ A) := rfl

@[simp, grind =] lemma satisfiesRealDeterminacy_iff {M : ZFClass.{u}} :
    SatisfiesRealDeterminacy M ↔
      ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
        (∃ σ : Descriptive.PlayerOneStrategy ℕ,
          baireStrategyOneToZFSet.{u} σ ∈ M ∧
            ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
              Descriptive.FollowsOne σ x → x ∈ A) ∨
        (∃ τ : Descriptive.PlayerTwoStrategy ℕ,
          baireStrategyTwoToZFSet.{u} τ ∈ M ∧
            ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M →
              Descriptive.FollowsTwo τ x → x ∉ A) :=
  Iff.rfl

/-- When `M` contains all encoded Baire reals of $V$, relativized determinacy in `M` reduces to
winning strategies in $V$ whose encodings belong to `M`. -/
theorem satisfiesRealDeterminacy_iff_of_forall_baireRealToZFSet_mem {M : ZFClass.{u}}
    (hR : ∀ x : ℕ → ℕ, baireRealToZFSet.{u} x ∈ M) :
    SatisfiesRealDeterminacy M ↔
      ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ M →
        (∃ σ : Descriptive.PlayerOneStrategy ℕ,
          baireStrategyOneToZFSet.{u} σ ∈ M ∧ Descriptive.IsWinningOne A σ) ∨
        (∃ τ : Descriptive.PlayerTwoStrategy ℕ,
          baireStrategyTwoToZFSet.{u} τ ∈ M ∧ Descriptive.IsWinningTwo A τ) :=
  ⟨fun h A hA ↦ (h A hA).imp
     (fun ⟨σ, hσM, hσ⟩ ↦ ⟨σ, hσM, fun x hx ↦ hσ x (hR x) hx⟩)
     (fun ⟨τ, hτM, hτ⟩ ↦ ⟨τ, hτM, fun x hx ↦ hτ x (hR x) hx⟩),
   fun h A hA ↦ (h A hA).imp
     (fun ⟨σ, hσM, hσ⟩ ↦ ⟨σ, hσM, fun _ _ hx ↦ hσ hx⟩)
     (fun ⟨τ, hτM, hτ⟩ ↦ ⟨τ, hτM, fun _ _ hx ↦ hτ hx⟩)⟩

/-- Relativized determinacy in $L(\mathbb{R})$ is equivalent to determinacy of all Baire payoffs
coded in $L(\mathbb{R})$. -/
theorem satisfiesRealDeterminacy_constructibleReals_iff :
    SatisfiesRealDeterminacy constructibleReals.{u} ↔
      ∀ A : Set (ℕ → ℕ), baireSetToZFSet.{u} A ∈ constructibleReals.{u} →
        Descriptive.IsDetermined A :=
  (satisfiesRealDeterminacy_iff_of_forall_baireRealToZFSet_mem
    baireRealToZFSet_mem_constructibleReals).trans
    ⟨fun h A hA ↦ (h A hA).imp (fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩)
       fun ⟨τ, _, hτ⟩ ↦ ⟨τ, hτ⟩,
     fun h A hA ↦ (h A hA).imp
       (fun ⟨σ, hσ⟩ ↦ ⟨σ, baireStrategyOneToZFSet_mem_constructibleReals σ, hσ⟩)
       (fun ⟨τ, hτ⟩ ↦ ⟨τ, baireStrategyTwoToZFSet_mem_constructibleReals τ, hτ⟩)⟩

/-- Under standard Lean axioms, positive witness: open payoff codes together with all Baire reals
satisfy `SatisfiesRealDeterminacy`. -/
theorem satisfiesRealDeterminacy_open_union_reals :
    SatisfiesRealDeterminacy
      ({z : ZFSet.{u} | (∃ A : Set (ℕ → ℕ), IsOpen A ∧ z = baireSetToZFSet.{u} A) ∨
        ∃ x : ℕ → ℕ, z = baireRealToZFSet.{u} x} : ZFClass.{u}) := fun A hA ↦ by
  have hopen : IsOpen A := by
    rcases hA with ⟨B, hB, hEq⟩ | ⟨x, hEq⟩
    · exact baireSetToZFSet_injective hEq ▸ hB
    · by_cases hemp : A = ∅
      · exact hemp ▸ isOpen_empty
      · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hemp
        have hlt := rank_baireRealToZFSet_eq_omega0 y ▸
          rank_lt_of_mem (mem_baireSetToZFSet_iff.{u}.mpr hy)
        exact ((rank_baireRealToZFSet_eq_omega0 x ▸
          congrArg ZFSet.rank hEq).not_gt hlt).elim
  exact hopen.isDetermined.imp
    (fun ⟨σ, hσ⟩ ↦ ⟨σ, Or.inr ⟨_, rfl⟩, fun _ _ hx ↦ hσ hx⟩)
    (fun ⟨τ, hτ⟩ ↦ ⟨τ, Or.inr ⟨_, rfl⟩, fun _ _ hx ↦ hτ hx⟩)

/-- Positive witness missing reals of $V$: a class containing only the constant-zero real and the
payoffs `∅` and `{fun _ ↦ 0}` satisfies `SatisfiesRealDeterminacy`. -/
theorem satisfiesRealDeterminacy_zero_model :
    SatisfiesRealDeterminacy
      ({z : ZFSet.{u} | z = baireRealToZFSet.{u} (fun _ ↦ 0) ∨
        z = baireSetToZFSet.{u} ∅ ∨
        z = baireSetToZFSet.{u} {fun _ ↦ 0}} : ZFClass.{u}) := by
  have hne_real_set (x : ℕ → ℕ) (B : Set (ℕ → ℕ)) :
      baireRealToZFSet.{u} x ≠ baireSetToZFSet.{u} B := fun hEq ↦ by
    by_cases hemp : B = ∅
    · subst hemp
      have h0 : pair (0 : Ordinal.{u}).toZFSet (x 0 : Ordinal.{u}).toZFSet ∈
          baireRealToZFSet.{u} x := mem_baireRealToZFSet_iff.mpr ⟨0, rfl⟩
      rw [hEq, mem_baireSetToZFSet] at h0
      exact h0.elim fun _ ⟨h, _⟩ ↦ h
    · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hemp
      have hlt := rank_baireRealToZFSet_eq_omega0 y ▸
        rank_lt_of_mem (mem_baireSetToZFSet_iff.{u}.mpr hy)
      exact (rank_baireRealToZFSet_eq_omega0 x ▸ congrArg ZFSet.rank hEq).not_lt hlt
  intro A hA
  rcases hA with hEq | hEq | hEq
  · exact (hne_real_set _ _ hEq.symm).elim
  · rw [baireSetToZFSet_injective hEq]
    exact Or.inr ⟨fun _ ↦ 0, Or.inl (by simp [baireStrategyTwoToZFSet]), fun _ _ _ h ↦ h⟩
  · rw [baireSetToZFSet_injective hEq]
    refine Or.inl ⟨fun _ ↦ 0, Or.inl (by simp [baireStrategyOneToZFSet]), fun x hxM _ ↦ ?_⟩
    rcases hxM with hx | hx | hx
    · exact baireRealToZFSet_injective hx
    · exact (hne_real_set _ _ hx).elim
    · exact (hne_real_set _ _ hx).elim

/-- Under standard Lean axioms, negative witness: `Set.univ` refutes `SatisfiesRealDeterminacy`.
-/
theorem not_satisfiesRealDeterminacy_univ :
    ¬ SatisfiesRealDeterminacy (Set.univ : ZFClass.{u}) := fun h ↦
  let ⟨A, hA⟩ := Descriptive.exists_not_isDetermined_nat
  hA (((satisfiesRealDeterminacy_iff_of_forall_baireRealToZFSet_mem fun _ ↦ trivial).mp h
    A trivial).imp (fun ⟨σ, _, hσ⟩ ↦ ⟨σ, hσ⟩) fun ⟨τ, _, hτ⟩ ↦ ⟨τ, hτ⟩)

end DependentChoicesAndAD

end ZFClass

/-! ### Relativized constructibility $L[A]$ and $x^\#$ -/

namespace FirstOrder.Language

open FirstOrder Structure

/-- Relation symbols for $\mathcal{L}_{\in, P}$: binary membership `mem` and unary `pred`. -/
inductive setRelPred : ℕ → Type
  | mem : setRelPred 2
  | pred : setRelPred 1
  deriving DecidableEq

/-- The relational first-order language $\mathcal{L}_{\in, P}$ of set theory with a unary
predicate. -/
protected def setWithPred : Language.{0, 0} :=
  ⟨fun _ ↦ Empty, setRelPred⟩ deriving IsRelational

/-- The binary membership relation symbol $\dot{\in}$ in `FirstOrder.Language.setWithPred`. -/
abbrev setWithPredMemSymb : Language.setWithPred.Relations 2 := .mem

/-- The unary predicate relation symbol $\dot{P}$ in `FirstOrder.Language.setWithPred`. -/
abbrev setWithPredPredSymb : Language.setWithPred.Relations 1 := .pred

/-- Equips `α` with a `Language.setWithPred.Structure` interpreting `mem` as `r` and `pred` as
`p`. -/
@[instance_reducible]
def setWithPredStructureOfRel {α : Type*} (r : α → α → Prop) (p : α → Prop) :
    Language.setWithPred.Structure α where
  RelMap | .mem => fun xs ↦ r (xs 0) (xs 1) | .pred => fun xs ↦ p (xs 0)

/-- Canonical inclusion language homomorphism `Language.set →ᴸ Language.setWithPred`. -/
def setToSetWithPred : Language.set →ᴸ Language.setWithPred where
  onFunction _ := Empty.elim
  onRelation | _, .mem => .mem

end FirstOrder.Language

namespace ZFClass

open FirstOrder FirstOrder.Language

/-- Canonical $\mathcal{L}_{\in, P}$-structure `(M, ∈, A ∩ M)` on `M : ZFClass.{u}`. -/
@[instance_reducible]
def setWithPredStructure (A M : ZFClass.{u}) : Language.setWithPred.Structure M :=
  setWithPredStructureOfRel (Subrel (· ∈ ·) (· ∈ M)) (fun z ↦ z.1 ∈ A)

private lemma isExpansionOn_setToSetWithPred (A M : ZFClass.{u}) :
    let _ := setWithPredStructure A M
    setToSetWithPred.IsExpansionOn M := by
  let _ := setWithPredStructure A M
  exact ⟨fun f _ ↦ Empty.elim f, fun R _ ↦ by cases R; rfl⟩

end ZFClass

namespace ZFSet

section RelConstructible

open FirstOrder FirstOrder.Language Order Ordinal

/-- The **relativized definable powerset** $\mathrm{Def}_A(x)$ in `Language.setWithPred`. -/
noncomputable def relDefinablePowerset (A : ZFClass.{u}) (x : ZFSet.{u}) : ZFSet.{u} :=
  let _ : Language.setWithPred.Structure (x : ZFClass.{u}) :=
    ZFClass.setWithPredStructure A (x : ZFClass.{u})
  x.powerset.sep fun y ↦
    ∃ φ : Language.setWithPred.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
      ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize (Sum.elim id ![z])

lemma relDefinablePowerset_def (A : ZFClass.{u}) (x : ZFSet.{u}) : relDefinablePowerset A x =
    let _ : Language.setWithPred.Structure (x : ZFClass.{u}) :=
      ZFClass.setWithPredStructure A (x : ZFClass.{u})
    x.powerset.sep fun y ↦
      ∃ φ : Language.setWithPred.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
        ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize (Sum.elim id ![z]) := rfl

@[simp, grind =] theorem mem_relDefinablePowerset_iff {A : ZFClass.{u}} {x y : ZFSet.{u}} :
    y ∈ relDefinablePowerset A x ↔
      y ⊆ x ∧
        let _ : Language.setWithPred.Structure (x : ZFClass.{u}) :=
          ZFClass.setWithPredStructure A (x : ZFClass.{u})
        ∃ φ : Language.setWithPred.Formula ((x : ZFClass.{u}) ⊕ Fin 1),
          ∀ z : (x : ZFClass.{u}), z.1 ∈ y ↔ φ.Realize (Sum.elim id ![z]) := by
  rw [relDefinablePowerset_def, mem_sep, mem_powerset]

/-- Every element of `relDefinablePowerset A x` is a subset of `x`. -/
theorem subset_of_mem_relDefinablePowerset {A : ZFClass.{u}} {x y : ZFSet.{u}}
    (hy : y ∈ relDefinablePowerset A x) : y ⊆ x := (mem_relDefinablePowerset_iff.mp hy).1

/-- The plain definable powerset $\mathrm{Def}(x)$ is contained in $\mathrm{Def}_A(x)$. -/
theorem definablePowerset_subset_relDefinablePowerset (A : ZFClass.{u}) (x : ZFSet.{u}) :
    x.definablePowerset ⊆ relDefinablePowerset A x := fun _ hy ↦ by
  obtain ⟨hyx, φ, hφ⟩ := mem_definablePowerset_iff.mp hy
  refine mem_relDefinablePowerset_iff.mpr ⟨hyx, ?_⟩
  let _ : Language.setWithPred.Structure (x : ZFClass.{u}) :=
    ZFClass.setWithPredStructure A (x : ZFClass.{u})
  have _ : setToSetWithPred.IsExpansionOn (x : ZFClass.{u}) :=
    ZFClass.isExpansionOn_setToSetWithPred A (x : ZFClass.{u})
  exact ⟨setToSetWithPred.onFormula φ, fun z ↦
    (hφ z).trans (setToSetWithPred.realize_onFormula φ).symm⟩

/-- The relativized definable powerset `relDefinablePowerset A x` of a transitive set `x` is
transitive. -/
theorem IsTransitive.relDefinablePowerset {A : ZFClass.{u}} {x : ZFSet.{u}}
    (hx : x.IsTransitive) : (relDefinablePowerset A x).IsTransitive :=
  fun _ hy _ hz ↦ definablePowerset_subset_relDefinablePowerset A x
    (hx.subset_definablePowerset (subset_of_mem_relDefinablePowerset hy hz))

/-- Stage $L_\alpha[A]$ of Gödel's relativized constructible hierarchy over `A : ZFClass.{u}`. -/
noncomputable def relConstructibleStage (A : ZFClass.{u}) (α : Ordinal.{u}) : ZFSet.{u} :=
  Ordinal.limitRecOn α ∅ (fun _ s ↦ relDefinablePowerset A s)
    (fun _ _ IH ↦ iUnion fun β : Set.Iio _ ↦ IH β.1 β.2)

lemma relConstructibleStage_def (A : ZFClass.{u}) (α : Ordinal.{u}) :
    relConstructibleStage A α = Ordinal.limitRecOn α ∅ (fun _ s ↦ relDefinablePowerset A s)
      (fun _ _ IH ↦ iUnion fun β : Set.Iio _ ↦ IH β.1 β.2) := rfl

@[simp] theorem relConstructibleStage_zero (A : ZFClass.{u}) :
    relConstructibleStage A (0 : Ordinal.{u}) = ∅ := Ordinal.limitRecOn_zero _ _ _

@[simp] theorem relConstructibleStage_add_one (A : ZFClass.{u}) (α : Ordinal.{u}) :
    relConstructibleStage A (α + 1) = relDefinablePowerset A (relConstructibleStage A α) :=
  Ordinal.limitRecOn_add_one α _ _ _

/-- At a limit ordinal `o`, $L_o[A] = \bigcup_{\beta < o} L_\beta[A]$. -/
theorem relConstructibleStage_of_isSuccLimit (A : ZFClass.{u}) {o : Ordinal.{u}}
    (ho : IsSuccLimit o) :
    relConstructibleStage A o = iUnion fun b : Set.Iio o ↦ relConstructibleStage A b.1 :=
  Ordinal.limitRecOn_limit o _ _ _ ho

/-- The relativized constructible class $L[A] = \bigcup_{\alpha} L_\alpha[A]$. -/
noncomputable def relConstructibleClass (A : ZFClass.{u}) : ZFClass.{u} :=
  ⋃ α : Ordinal.{u}, (relConstructibleStage A α : ZFClass.{u})

lemma relConstructibleClass_def (A : ZFClass.{u}) :
    relConstructibleClass A =
      ⋃ α : Ordinal.{u}, (relConstructibleStage A α : ZFClass.{u}) := rfl

@[simp, grind =] theorem mem_relConstructibleClass_iff {A : ZFClass.{u}} {x : ZFSet.{u}} :
    x ∈ relConstructibleClass A ↔
      ∃ α : Ordinal.{u}, x ∈ relConstructibleStage A α := Set.mem_iUnion

/-- Every stage $L_\alpha[A]$ of the relativized constructible hierarchy is transitive. -/
theorem isTransitive_relConstructibleStage (A : ZFClass.{u}) (α : Ordinal.{u}) :
    (relConstructibleStage A α).IsTransitive := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one _ ih => rw [relConstructibleStage_add_one]; exact ih.relDefinablePowerset
  | limit _ hγ ih =>
    rw [relConstructibleStage_of_isSuccLimit A hγ]; exact IsTransitive.iUnion fun b ↦ ih b.1 b.2

/-- The relativized constructible universe $L[A]$ is a transitive class. -/
theorem isTransitiveClass_relConstructibleClass (A : ZFClass.{u}) :
    ZFClass.IsTransitiveClass (relConstructibleClass A) :=
  ZFClass.isTransitiveClass_iUnion fun α ↦
    ZFClass.isTransitiveClass_coe_iff.mpr (isTransitive_relConstructibleStage A α)

/-- Every stage $L_\alpha[A]$ is contained in the von Neumann cumulative stage $V_\alpha$. -/
theorem relConstructibleStage_subset_vonNeumann (A : ZFClass.{u}) (α : Ordinal.{u}) :
    relConstructibleStage A α ⊆ vonNeumann α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp
  | add_one _ ih =>
    rw [relConstructibleStage_add_one, vonNeumann_add_one]
    exact fun _ hy ↦ mem_powerset.mpr ((subset_of_mem_relDefinablePowerset hy).trans ih)
  | limit _ hγ ih =>
    rw [relConstructibleStage_of_isSuccLimit A hγ, vonNeumann_of_isSuccPrelimit hγ.isSuccPrelimit]
    exact fun _ hw ↦ let ⟨b, hb⟩ := mem_iUnion.mp hw; mem_iUnion.mpr ⟨b, ih b.1 b.2 hb⟩

/-- The relativized constructible stages $L_\alpha[A]$ are monotone in $\alpha$. -/
theorem relConstructibleStage_subset_of_le (A : ZFClass.{u}) {α β : Ordinal.{u}} (h : α ≤ β) :
    relConstructibleStage A α ⊆ relConstructibleStage A β :=
  (eq_or_lt_of_le h).elim (fun hEq ↦ hEq ▸ subset_rfl) fun hlt ↦
    (isTransitive_relConstructibleStage A β).subset_of_mem
      (stage_mem_of_lt (isTransitive_relConstructibleStage A)
        (fun γ ↦ relConstructibleStage_add_one A γ ▸
          definablePowerset_subset_relDefinablePowerset A _)
        (fun _ ↦ relConstructibleStage_of_isSuccLimit A) hlt)

private lemma toZFSet_subset_and_mem_relConstructibleStage_add_one (A : ZFClass.{u})
    (α : Ordinal.{u}) :
    α.toZFSet ⊆ relConstructibleStage A α ∧
      α.toZFSet ∈ relConstructibleStage A (α + 1) := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    exact ⟨by simp, toZFSet_zero.symm ▸ relConstructibleStage_add_one A 0 ▸
      definablePowerset_subset_relDefinablePowerset A _ (empty_mem_definablePowerset _)⟩
  | add_one γ ih =>
    refine ⟨fun w hw ↦ ?_, ?_⟩
    · rcases mem_insert_iff.mp (toZFSet_add_one γ ▸ hw) with rfl | hwγ
      · exact ih.2
      · exact relConstructibleStage_subset_of_le A le_self_add (ih.1 hwγ)
    · rw [relConstructibleStage_add_one, toZFSet_add_one]
      exact definablePowerset_subset_relDefinablePowerset A _ (insert_mem_definablePowerset ih.2
        ((isTransitive_relConstructibleStage A (γ + 1)).subset_definablePowerset ih.2))
  | limit γ hγ ih =>
    have hsub : γ.toZFSet ⊆ relConstructibleStage A γ := fun _ hw ↦
      let ⟨β, hβ, hEq⟩ := mem_toZFSet_iff.mp hw
      hEq ▸ relConstructibleStage_subset_of_le A (Order.add_one_le_of_lt hβ) (ih β hβ).2
    have hsep : (relConstructibleStage A γ).sep IsOrdinal = γ.toZFSet := ZFSet.ext fun _ ↦
      ⟨fun hz ↦ let ⟨hzL, hord⟩ := mem_sep.mp hz; hord.toZFSet_rank_eq ▸
        toZFSet_mem_toZFSet_iff.mpr
          (mem_vonNeumann.mp (relConstructibleStage_subset_vonNeumann A γ hzL)),
       fun hz ↦ mem_sep.mpr ⟨hsub hz, (isOrdinal_toZFSet γ).mem hz⟩⟩
    exact ⟨hsub, relConstructibleStage_add_one A γ ▸ hsep ▸
      definablePowerset_subset_relDefinablePowerset A _
        (sep_isOrdinal_mem_definablePowerset (isTransitive_relConstructibleStage A γ))⟩

/-- Every von Neumann ordinal belongs to `relConstructibleClass A`. -/
theorem toZFSet_mem_relConstructibleClass (A : ZFClass.{u}) (α : Ordinal.{u}) :
    α.toZFSet ∈ relConstructibleClass A :=
  mem_relConstructibleClass_iff.mpr
    ⟨α + 1, (toZFSet_subset_and_mem_relConstructibleStage_add_one A α).2⟩

end RelConstructible

end ZFSet

namespace Descriptive

open FirstOrder FirstOrder.Language
open ZFSet (toZFSet_mem_relConstructibleClass)

/-- The relativized constructible class $L[x]$ of a Baire real `x : ℕ → ℕ`. -/
noncomputable abbrev relConstructibleReal (x : ℕ → ℕ) : ZFClass.{u} :=
  ZFSet.relConstructibleClass.{u} (ZFSet.baireRealToZFSet.{u} x : ZFClass.{u})

/-- Canonical $\mathcal{L}_{\in, P}$-structure `(L[x], ∈, x)` on `relConstructibleReal x`. -/
@[instance_reducible]
noncomputable def relConstructibleRealStructure (x : ℕ → ℕ) :
    Language.setWithPred.Structure (relConstructibleReal.{u} x) :=
  ZFClass.setWithPredStructure (ZFSet.baireRealToZFSet.{u} x : ZFClass.{u})
    (relConstructibleReal.{u} x)

/-- **Existence of $x^\#$** (`Descriptive.HasRealSharp x`): there exists a nontrivial
$\mathcal{L}_{\in, P}$-elementary self-embedding $j : (L[x], \in, x) \hookrightarrow_e (L[x], \in,
x)$ with critical point $\kappa \in \mathrm{On}$. -/
def HasRealSharp (x : ℕ → ℕ) : Prop :=
  let _ := relConstructibleRealStructure.{u} x
  ∃ (j : Language.setWithPred.ElementaryEmbedding
      (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) (κ : Ordinal.{u}),
    (∀ ξ < κ, (j ⟨ξ.toZFSet, toZFSet_mem_relConstructibleClass _ ξ⟩).1 = ξ.toZFSet) ∧
    κ.toZFSet ∈ (j ⟨κ.toZFSet, toZFSet_mem_relConstructibleClass _ κ⟩).1

lemma hasRealSharp_def (x : ℕ → ℕ) : HasRealSharp.{u} x =
    let _ := relConstructibleRealStructure.{u} x
    ∃ (j : Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) (κ : Ordinal.{u}),
      (∀ ξ < κ, (j ⟨ξ.toZFSet, toZFSet_mem_relConstructibleClass _ ξ⟩).1 = ξ.toZFSet) ∧
      κ.toZFSet ∈ (j ⟨κ.toZFSet, toZFSet_mem_relConstructibleClass _ κ⟩).1 := rfl

@[simp, grind =] lemma hasRealSharp_iff {x : ℕ → ℕ} : HasRealSharp.{u} x ↔
    let _ := relConstructibleRealStructure.{u} x
    ∃ (j : Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) (κ : Ordinal.{u}),
      (∀ ξ < κ, (j ⟨ξ.toZFSet, toZFSet_mem_relConstructibleClass _ ξ⟩).1 = ξ.toZFSet) ∧
      κ.toZFSet ∈ (j ⟨κ.toZFSet, toZFSet_mem_relConstructibleClass _ κ⟩).1 := Iff.rfl

/-- Non-triviality witness: the identity elementary embedding never witnesses a critical point. -/
theorem not_crit_refl_hasRealSharp (x : ℕ → ℕ) (κ : Ordinal.{u}) :
    let _ := relConstructibleRealStructure.{u} x
    κ.toZFSet ∉ (ElementaryEmbedding.refl Language.setWithPred (relConstructibleReal.{u} x)
      ⟨κ.toZFSet, toZFSet_mem_relConstructibleClass _ κ⟩).1 :=
  ZFSet.mem_irrefl κ.toZFSet

/-- Any critical point witnessing `HasRealSharp x` is strictly positive (`0 < κ`), since every
elementary self-embedding of $(L[x], \in, x)$ fixes $\emptyset$. -/
theorem HasRealSharp.exists_pos_crit {x : ℕ → ℕ} (h : HasRealSharp.{u} x) :
    let _ := relConstructibleRealStructure.{u} x
    ∃ (j : Language.setWithPred.ElementaryEmbedding
        (relConstructibleReal.{u} x) (relConstructibleReal.{u} x)) (κ : Ordinal.{u}), 0 < κ ∧
      (∀ ξ < κ, (j ⟨ξ.toZFSet, toZFSet_mem_relConstructibleClass _ ξ⟩).1 = ξ.toZFSet) ∧
      κ.toZFSet ∈ (j ⟨κ.toZFSet, toZFSet_mem_relConstructibleClass _ κ⟩).1 := by
  let _ := relConstructibleRealStructure.{u} x
  obtain ⟨j, κ, hfix, hcrit⟩ := h
  refine ⟨j, κ, pos_iff_ne_zero.mpr fun h0 ↦ ?_, hfix, hcrit⟩
  subst h0
  let φEmpty : Language.setWithPred.Formula (Fin 1) :=
    (Language.setWithPredMemSymb.boundedFormula₂ (&0) (Term.var (Sum.inl 0))).not.all
  have hreal (u : relConstructibleReal.{u} x) : φEmpty.Realize ![u] ↔ u.1 = ∅ :=
    ⟨fun hall ↦ ZFSet.ext fun z ↦ ⟨fun hz ↦ (hall ⟨z,
      (ZFSet.isTransitiveClass_relConstructibleClass _) u.2 hz⟩ hz).elim,
      fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩,
     fun hu a ha ↦ ZFSet.notMem_empty a.1 (hu ▸ ha)⟩
  let z0 : relConstructibleReal.{u} x :=
    ⟨(0 : Ordinal.{u}).toZFSet, toZFSet_mem_relConstructibleClass _ 0⟩
  have hj0 : (j z0).1 = ∅ := (hreal (j z0)).mp <|
    (funext (Fin.forall_fin_one.mpr rfl) : j ∘ ![z0] = ![j z0]) ▸
      (j.map_formula φEmpty ![z0]).mpr ((hreal z0).mpr Ordinal.toZFSet_zero)
  exact ZFSet.notMem_empty _ (hj0 ▸ hcrit)

end Descriptive
