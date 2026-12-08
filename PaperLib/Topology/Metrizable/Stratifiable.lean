module

public import PaperLib.Topology.Cardinal.CompactSneider
public import PaperLib.Topology.Compactness.Michael
public import PaperLib.Topology.DomainTopology.Rudin
public import PaperLib.Topology.Metrizable.Bing
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Maps.Proper.Basic

import Mathlib.Topology.Sequences

/-!
# Stratifiable Spaces, Semi-Stratifiable Spaces, $\sigma$-Spaces, and $k$-Semistratifiable Spaces

This module develops stratifiable spaces (Ceder--Borges), $k$-semistratifiable spaces (Lutzer),
$\sigma$-spaces (Okuyama--Nagata), and semi-stratifiable spaces (Creede), together with
$G_\delta$-diagonal sequences, $KG$-sequences, and their pullback theorems under proper mappings,
proved under standard Lean axioms.

## Main declarations

- `TopologicalSpace.IsSemistratification`, `TopologicalSpace.IsSemiStratifiable`,
  `TopologicalSpace.IsStratification`, `TopologicalSpace.IsStratifiable`,
  `TopologicalSpace.IsSigmaSpace`, `TopologicalSpace.IsKSemistratification`,
  `TopologicalSpace.IsKSemiStratifiable`: generalized metric space classes and `@[simp]` API.
- `TopologicalSpace.IsStratifiable.isKSemiStratifiable`,
  `TopologicalSpace.IsSigmaSpace.isSemiStratifiable`,
  `TopologicalSpace.IsStratifiable.paracompactSpace`,
  `TopologicalSpace.IsSemiStratifiable.compactSpace_of_countablyCompactSpace`,
  `TopologicalSpace.IsStratifiable.of_pseudoMetrizableSpace`,
  `TopologicalSpace.IsSigmaSpace.of_pseudoMetrizableSpace`: hierarchy, paracompactness, and
  pseudometrizable instances.
- `TopologicalSpace.IsGDeltaDiagonalSequence`, `TopologicalSpace.IsKGSequence`,
  `TopologicalSpace.IsSemiStratifiable.of_isProperMap_hasGDeltaDiagonal`,
  `TopologicalSpace.IsSigmaSpace.of_isProperMap_hasGDeltaDiagonal`,
  `TopologicalSpace.IsStratifiable.of_isProperMap_hasGDeltaDiagonal`,
  `TopologicalSpace.isKSemiStratifiable_iff_exists_isKGSequence_of_isProperMap`: diagonal cover
  sequences, Borges--Creede--Okuyama proper pullbacks, and Lin's $k$-semistratifiable theorem.
-/

public section

namespace TopologicalSpace

section OperatorDefinitions

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A *semistratification* of a topological space $X$ is an assignment
$S : \mathbb{N} \to \{U \subseteq X \mid U \text{ open}\} \to \mathcal{P}(X)$ of closed sets such
that $U = \bigcup_{n \in \mathbb{N}} S(n, U)$ for every open $U \subseteq X$ and
$S(n, U) \subseteq S(n, V)$ whenever $U \subseteq V$. -/
def IsSemistratification (S : ℕ → {U : Set X // IsOpen U} → Set X) : Prop :=
  (∀ n U, IsClosed (S n U)) ∧ (∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, S n U) ∧
    (∀ (n : ℕ) (U V : {U : Set X // IsOpen U}), (U : Set X) ⊆ V → S n U ⊆ S n V)

/-- Definitional unfolding of `TopologicalSpace.IsSemistratification`. -/
lemma isSemistratification_def (S : ℕ → {U : Set X // IsOpen U} → Set X) :
    IsSemistratification S = ((∀ n U, IsClosed (S n U)) ∧
      (∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, S n U) ∧
      (∀ (n : ℕ) (U V : {U : Set X // IsOpen U}), (U : Set X) ⊆ V → S n U ⊆ S n V)) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsSemistratification`. -/
@[simp, grind =]
lemma isSemistratification_iff {S : ℕ → {U : Set X // IsOpen U} → Set X} :
    IsSemistratification S ↔ (∀ n U, IsClosed (S n U)) ∧
      (∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, S n U) ∧
      (∀ (n : ℕ) (U V : {U : Set X // IsOpen U}), (U : Set X) ⊆ V → S n U ⊆ S n V) := by rfl

/-- Each value $S(n, U)$ of a semistratification is closed. -/
lemma IsSemistratification.isClosed {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) (n : ℕ) (U : {U : Set X // IsOpen U}) : IsClosed (S n U) :=
  hS.1 n U

/-- Every open set $U$ equals $\bigcup_{n \in \mathbb{N}} S(n, U)$ under a semistratification. -/
lemma IsSemistratification.eq_iUnion {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) (U : {U : Set X // IsOpen U}) : (U : Set X) = ⋃ n, S n U :=
  hS.2.1 U

/-- A semistratification is monotone in the open-set argument at each index $n$. -/
lemma IsSemistratification.mono_set {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) (n : ℕ) {U V : {U : Set X // IsOpen U}}
    (hUV : (U : Set X) ⊆ V) : S n U ⊆ S n V := hS.2.2 n U V hUV

/-- Each layer $S(n, U)$ of a semistratification is contained in $U$. -/
lemma IsSemistratification.subset {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) (n : ℕ) (U : {U : Set X // IsOpen U}) : S n U ⊆ U :=
  fun _ hx ↦ hS.eq_iUnion U ▸ mem_iUnion.mpr ⟨n, hx⟩

/-- Every point of an open set $U$ belongs to some layer $S(n, U)$ of a semistratification. -/
lemma IsSemistratification.exists_mem {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) {U : {U : Set X // IsOpen U}} {x : X} (hx : x ∈ (U : Set X)) :
    ∃ n : ℕ, x ∈ S n U := mem_iUnion.mp (hS.eq_iUnion U ▸ hx)

/-- A *stratification* of a topological space $X$ is a semistratification $S$ such that
$U = \bigcup_{n \in \mathbb{N}} \mathrm{int}(S(n, U))$ for every open set $U \subseteq X$. -/
def IsStratification (S : ℕ → {U : Set X // IsOpen U} → Set X) : Prop :=
  IsSemistratification S ∧ ∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, interior (S n U)

/-- Definitional unfolding of `TopologicalSpace.IsStratification`. -/
lemma isStratification_def (S : ℕ → {U : Set X // IsOpen U} → Set X) :
    IsStratification S = (IsSemistratification S ∧
      ∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, interior (S n U)) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsStratification`. -/
@[simp, grind =]
lemma isStratification_iff {S : ℕ → {U : Set X // IsOpen U} → Set X} :
    IsStratification S ↔ IsSemistratification S ∧
      ∀ U : {U : Set X // IsOpen U}, (U : Set X) = ⋃ n, interior (S n U) := by rfl

/-- Every stratification is a semistratification. -/
lemma IsStratification.isSemistratification {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsStratification S) : IsSemistratification S := hS.1

/-- Under a stratification, every open set $U$ equals $\bigcup_n \mathrm{int}(S(n, U))$. -/
lemma IsStratification.eq_iUnion_interior {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsStratification S) (U : {U : Set X // IsOpen U}) :
    (U : Set X) = ⋃ n, interior (S n U) := hS.2 U

/-- Every point of an open set $U$ lies in $\mathrm{int}(S(n, U))$ for some $n$. -/
lemma IsStratification.exists_mem_interior {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsStratification S) {U : {U : Set X // IsOpen U}} {x : X} (hx : x ∈ (U : Set X)) :
    ∃ n : ℕ, x ∈ interior (S n U) := mem_iUnion.mp (hS.eq_iUnion_interior U ▸ hx)

/-- A *$k$-semistratification* of a topological space $X$ is a semistratification $S$ such that
every compact subset $K \subseteq U$ of an open set $U \subseteq X$ is contained in $S(n, U)$ for
some $n \in \mathbb{N}$. -/
def IsKSemistratification (S : ℕ → {U : Set X // IsOpen U} → Set X) : Prop :=
  IsSemistratification S ∧
    ∀ (K : Set X) (U : {U : Set X // IsOpen U}), IsCompact K → K ⊆ U → ∃ n : ℕ, K ⊆ S n U

/-- Definitional unfolding of `TopologicalSpace.IsKSemistratification`. -/
lemma isKSemistratification_def (S : ℕ → {U : Set X // IsOpen U} → Set X) :
    IsKSemistratification S = (IsSemistratification S ∧
      ∀ (K : Set X) (U : {U : Set X // IsOpen U}),
        IsCompact K → K ⊆ U → ∃ n : ℕ, K ⊆ S n U) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsKSemistratification`. -/
@[simp, grind =]
lemma isKSemistratification_iff {S : ℕ → {U : Set X // IsOpen U} → Set X} :
    IsKSemistratification S ↔ IsSemistratification S ∧
      ∀ (K : Set X) (U : {U : Set X // IsOpen U}),
        IsCompact K → K ⊆ U → ∃ n : ℕ, K ⊆ S n U := by rfl

/-- Every $k$-semistratification is a semistratification. -/
lemma IsKSemistratification.isSemistratification {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsKSemistratification S) : IsSemistratification S := hS.1

/-- Under a $k$-semistratification, every compact $K \subseteq U$ lies in some $S(n, U)$. -/
lemma IsKSemistratification.exists_subset_of_isCompact
    {S : ℕ → {U : Set X // IsOpen U} → Set X} (hS : IsKSemistratification S) {K : Set X}
    (U : {U : Set X // IsOpen U}) (hK : IsCompact K) (hKU : K ⊆ U) : ∃ n : ℕ, K ⊆ S n U :=
  hS.2 K U hK hKU

private lemma isStratification_of_closed_subset_interior {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hcl : ∀ n U, IsClosed (S n U)) (hsub : ∀ n U, S n U ⊆ U.1)
    (hmono : ∀ (n : ℕ) (U V : {U : Set X // IsOpen U}), U.1 ⊆ V.1 → S n U ⊆ S n V)
    (hint : ∀ U : {U : Set X // IsOpen U}, U.1 ⊆ ⋃ n, interior (S n U)) : IsStratification S :=
  ⟨⟨hcl, fun U ↦ Subset.antisymm ((hint U).trans (iUnion_mono fun _ ↦ interior_subset))
      (iUnion_subset fun n ↦ hsub n U), hmono⟩,
    fun U ↦ Subset.antisymm (hint U) (iUnion_subset fun n ↦ interior_subset.trans (hsub n U))⟩

private lemma isSemistratification_biUnion_le {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsSemistratification S) : IsSemistratification (fun n U ↦ ⋃ k ≤ n, S k U) :=
  ⟨fun n U ↦ (finite_le_nat n).isClosed_biUnion fun k _ ↦ hS.isClosed k U,
    fun U ↦ Subset.antisymm
      (hS.eq_iUnion U ▸ iUnion_mono fun n ↦ subset_iUnion₂_of_subset n le_rfl Subset.rfl)
      (iUnion_subset fun _ ↦ iUnion₂_subset fun k _ ↦ hS.subset k U),
    fun _ _ _ hUV ↦ iUnion₂_mono fun k _ ↦ hS.mono_set k hUV⟩

private lemma isStratification_biUnion_le {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsStratification S) : IsStratification (fun n U ↦ ⋃ k ≤ n, S k U) := by
  have hsemi := isSemistratification_biUnion_le hS.isSemistratification
  refine ⟨hsemi, fun U ↦ Subset.antisymm ?_
    (iUnion_subset fun n ↦ interior_subset.trans (hsemi.subset n U))⟩
  exact hS.eq_iUnion_interior U ▸
    iUnion_mono fun n ↦ interior_mono (subset_iUnion₂_of_subset n le_rfl Subset.rfl)

private lemma isKSemistratification_biUnion_le {S : ℕ → {U : Set X // IsOpen U} → Set X}
    (hS : IsKSemistratification S) : IsKSemistratification (fun n U ↦ ⋃ k ≤ n, S k U) :=
  ⟨isSemistratification_biUnion_le hS.isSemistratification, fun _ U hK hKU ↦
    let ⟨n, hn⟩ := hS.exists_subset_of_isCompact U hK hKU
    ⟨n, hn.trans (subset_iUnion₂_of_subset n le_rfl Subset.rfl)⟩⟩

end OperatorDefinitions

section SpaceClasses

/-- A topological space $X$ is *semi-stratifiable* if it admits a semistratification. -/
def IsSemiStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsSemistratification S

/-- Definitional unfolding of `TopologicalSpace.IsSemiStratifiable`. -/
lemma isSemiStratifiable_def (X : Type*) [TopologicalSpace X] :
    IsSemiStratifiable X =
      ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsSemistratification S := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsSemiStratifiable`. -/
@[simp, grind =]
lemma isSemiStratifiable_iff {X : Type*} [TopologicalSpace X] :
    IsSemiStratifiable X ↔
      ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsSemistratification S := by rfl

/-- A topological space $X$ is *stratifiable* if it admits a stratification. -/
def IsStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsStratification S

/-- Definitional unfolding of `TopologicalSpace.IsStratifiable`. -/
lemma isStratifiable_def (X : Type*) [TopologicalSpace X] :
    IsStratifiable X = ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsStratification S := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsStratifiable`. -/
@[simp, grind =]
lemma isStratifiable_iff {X : Type*} [TopologicalSpace X] :
    IsStratifiable X ↔ ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsStratification S := by rfl

/-- A topological space $X$ is a *$\sigma$-space* if it admits a $\sigma$-locally finite closed
topological network. -/
def IsSigmaSpace (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ 𝒩 : Set (Set X),
    IsTopologicalNetwork 𝒩 ∧ IsSigmaLocallyFiniteCollection 𝒩 ∧ ∀ N ∈ 𝒩, IsClosed N

/-- Definitional unfolding of `TopologicalSpace.IsSigmaSpace`. -/
lemma isSigmaSpace_def (X : Type*) [TopologicalSpace X] :
    IsSigmaSpace X = ∃ 𝒩 : Set (Set X),
      IsTopologicalNetwork 𝒩 ∧ IsSigmaLocallyFiniteCollection 𝒩 ∧ ∀ N ∈ 𝒩, IsClosed N := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsSigmaSpace`. -/
@[simp, grind =]
lemma isSigmaSpace_iff {X : Type*} [TopologicalSpace X] :
    IsSigmaSpace X ↔ ∃ 𝒩 : Set (Set X),
      IsTopologicalNetwork 𝒩 ∧ IsSigmaLocallyFiniteCollection 𝒩 ∧ ∀ N ∈ 𝒩, IsClosed N := by rfl

/-- A topological space $X$ is *$k$-semistratifiable* if it admits a $k$-semistratification. -/
def IsKSemiStratifiable (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsKSemistratification S

/-- Definitional unfolding of `TopologicalSpace.IsKSemiStratifiable`. -/
lemma isKSemiStratifiable_def (X : Type*) [TopologicalSpace X] :
    IsKSemiStratifiable X =
      ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsKSemistratification S := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsKSemiStratifiable`. -/
@[simp, grind =]
lemma isKSemiStratifiable_iff {X : Type*} [TopologicalSpace X] :
    IsKSemiStratifiable X ↔
      ∃ S : ℕ → {U : Set X // IsOpen U} → Set X, IsKSemistratification S := by rfl

end SpaceClasses

section HierarchyAndHeredity

open Filter Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

private lemma locallyFinite_subtype_range {Z ι : Type*} [TopologicalSpace Z] {f : ι → Set Z}
    (hf : LocallyFinite f) : LocallyFinite (fun C : range f ↦ (C : Set Z)) := by
  choose rep hrep using fun C : range f ↦ C.2
  have hinj : Function.Injective rep :=
    fun C₁ C₂ h ↦ Subtype.ext (by rw [← hrep C₁, ← hrep C₂, h])
  exact (hf.comp_injective hinj).subset fun C ↦ (hrep C).symm.subset

private lemma locallyFinite_subtype_image {Z W : Type*} [TopologicalSpace W] {s : Set (Set Z)}
    {g : Set Z → Set W} (hg : LocallyFinite (fun A : s ↦ g A.1)) :
    LocallyFinite (fun M : g '' s ↦ (M : Set W)) := by
  choose rep hrep_mem hrep_eq using fun M : g '' s ↦ M.2
  let ρ : (g '' s) → s := fun M ↦ ⟨rep M, hrep_mem M⟩
  have hρ : Function.Injective ρ := fun M₁ M₂ h ↦ Subtype.ext (by
    have hval : rep M₁ = rep M₂ := congr_arg (Subtype.val : s → Set Z) h
    rw [← hrep_eq M₁, ← hrep_eq M₂, hval])
  exact (hg.comp_injective hρ).subset fun M ↦ (hrep_eq M).symm.subset

/-- Every stratifiable topological space is $k$-semistratifiable. -/
theorem IsStratifiable.isKSemiStratifiable (hX : IsStratifiable X) : IsKSemiStratifiable X := by
  rcases hX with ⟨S, hS⟩
  refine ⟨fun n U ↦ ⋃ k ≤ n, S k U, isSemistratification_biUnion_le hS.isSemistratification,
    fun K U hK hKU ↦ ?_⟩
  obtain ⟨F, hFK⟩ := hK.elim_finite_subcover (fun k ↦ interior (S k U))
    (fun _ ↦ isOpen_interior) (hS.eq_iUnion_interior U ▸ hKU)
  exact ⟨F.sup id, hFK.trans (iUnion₂_subset fun k hk ↦
    interior_subset.trans (subset_iUnion₂_of_subset k (Finset.le_sup (f := id) hk) Subset.rfl))⟩

/-- Every $k$-semistratifiable topological space is semi-stratifiable. -/
theorem IsKSemiStratifiable.isSemiStratifiable (hX : IsKSemiStratifiable X) :
    IsSemiStratifiable X := let ⟨S, hS⟩ := hX; ⟨S, hS.isSemistratification⟩

/-- Every stratifiable topological space is semi-stratifiable. -/
theorem IsStratifiable.isSemiStratifiable (hX : IsStratifiable X) : IsSemiStratifiable X :=
  hX.isKSemiStratifiable.isSemiStratifiable

/-- Every $\sigma$-space is semi-stratifiable. -/
theorem IsSigmaSpace.isSemiStratifiable (hX : IsSigmaSpace X) : IsSemiStratifiable X := by
  rcases hX with ⟨𝒩, hnet, hσ, hcl⟩
  obtain ⟨F, hF_eq, hF_lf⟩ := isSigmaLocallyFiniteCollection_iff.mp hσ
  let S : ℕ → {U : Set X // IsOpen U} → Set X :=
    fun n U ↦ ⋃ N : {N : Set X // N ∈ F n ∧ N ⊆ U}, N.1
  refine ⟨S, fun n U ↦ ?_, fun U ↦ Subset.antisymm ?_
    (iUnion_subset fun _ ↦ iUnion_subset fun N ↦ N.2.2), fun _ _ _ hUV ↦
    iUnion_subset fun N ↦ subset_iUnion_of_subset ⟨N.1, N.2.1, N.2.2.trans hUV⟩ Subset.rfl⟩
  · let ι : {N : Set X // N ∈ F n ∧ N ⊆ U} → F n := fun N ↦ ⟨N.1, N.2.1⟩
    have hι : Function.Injective ι :=
      fun _ _ hab ↦ Subtype.ext (congr_arg (Subtype.val : F n → Set X) hab)
    exact (((hF_lf n).2).comp_injective hι).isClosed_iUnion fun N ↦ hcl N.1 ((hF_lf n).1 N.2.1)
  · intro x hx
    obtain ⟨N, hN, hxN, hNU⟩ := hnet.exists_mem_subset U.2 hx
    obtain ⟨n, hn⟩ := mem_iUnion.mp (hF_eq.symm ▸ hN)
    exact mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨⟨N, hn, hNU⟩, hxN⟩⟩

private def inducingOpenExt {i : Y → X} (_hi : Topology.IsInducing i)
    (W : {W : Set Y // IsOpen W}) : {V : Set X // IsOpen V} :=
  ⟨⋃₀ {V : Set X | IsOpen V ∧ i ⁻¹' V ⊆ W}, isOpen_sUnion fun _ hV ↦ hV.1⟩

private lemma preimage_inducingOpenExt {i : Y → X} (hi : Topology.IsInducing i)
    (W : {W : Set Y // IsOpen W}) : i ⁻¹' (inducingOpenExt hi W : Set X) = W := by
  refine Subset.antisymm (fun y ⟨V, ⟨_, hVW⟩, hyV⟩ ↦ hVW hyV) ?_
  obtain ⟨V₀, hV₀, hpre⟩ := hi.isOpen_iff.mp W.2
  exact hpre ▸ preimage_mono (subset_sUnion_of_mem ⟨hV₀, hpre.subset⟩)

private lemma inducingOpenExt_mono {i : Y → X} (hi : Topology.IsInducing i)
    {W₁ W₂ : {W : Set Y // IsOpen W}} (hW : (W₁ : Set Y) ⊆ W₂) :
    (inducingOpenExt hi W₁ : Set X) ⊆ inducingOpenExt hi W₂ :=
  sUnion_mono fun _ hV ↦ ⟨hV.1, hV.2.trans hW⟩

private lemma isSemistratification_preimage_inducingOpenExt
    {S : ℕ → {U : Set X // IsOpen U} → Set X} (hS : IsSemistratification S) {i : Y → X}
    (hi : Topology.IsInducing i) :
    IsSemistratification (fun n W ↦ i ⁻¹' S n (inducingOpenExt hi W)) :=
  ⟨fun n _ ↦ (hS.isClosed n _).preimage hi.continuous,
    fun W ↦ by rw [← preimage_iUnion, ← hS.eq_iUnion, preimage_inducingOpenExt],
    fun n _ _ hW ↦ preimage_mono (hS.mono_set n (inducingOpenExt_mono hi hW))⟩

/-- Semi-stratifiability pulls back along any topological inducing map. -/
theorem IsSemiStratifiable.of_isInducing (hX : IsSemiStratifiable X) {i : Y → X}
    (hi : Topology.IsInducing i) : IsSemiStratifiable Y :=
  let ⟨S, hS⟩ := hX
  ⟨fun n W ↦ i ⁻¹' S n (inducingOpenExt hi W),
    isSemistratification_preimage_inducingOpenExt hS hi⟩

/-- Every subspace of a semi-stratifiable space is semi-stratifiable. -/
theorem IsSemiStratifiable.subtype (hX : IsSemiStratifiable X) (A : Set X) :
    IsSemiStratifiable A := hX.of_isInducing Topology.IsInducing.subtypeVal

/-- Stratifiability pulls back along any topological inducing map. -/
theorem IsStratifiable.of_isInducing (hX : IsStratifiable X) {i : Y → X}
    (hi : Topology.IsInducing i) : IsStratifiable Y := by
  rcases hX with ⟨S, hS⟩
  let S' : ℕ → {W : Set Y // IsOpen W} → Set Y := fun n W ↦ i ⁻¹' S n (inducingOpenExt hi W)
  have hsemi := isSemistratification_preimage_inducingOpenExt hS.isSemistratification hi
  refine ⟨S', hsemi, fun W ↦ Subset.antisymm ?_
    (iUnion_subset fun n ↦ interior_subset.trans (hsemi.subset n W))⟩
  rw [← preimage_inducingOpenExt hi W, hS.eq_iUnion_interior, preimage_iUnion]
  exact iUnion_mono fun n ↦
    interior_maximal (preimage_mono interior_subset) (isOpen_interior.preimage hi.continuous)

/-- Every subspace of a stratifiable space is stratifiable. -/
theorem IsStratifiable.subtype (hX : IsStratifiable X) (A : Set X) : IsStratifiable A :=
  hX.of_isInducing Topology.IsInducing.subtypeVal

/-- The $\sigma$-space property pulls back along any topological inducing map. -/
theorem IsSigmaSpace.of_isInducing (hX : IsSigmaSpace X) {i : Y → X}
    (hi : Topology.IsInducing i) : IsSigmaSpace Y := by
  rcases hX with ⟨𝒩, hnet, hσ, hcl⟩
  obtain ⟨F, hF_eq, hF_lf⟩ := isSigmaLocallyFiniteCollection_iff.mp hσ
  refine ⟨(preimage i) '' 𝒩, isTopologicalNetwork_iff.mpr fun U hU y hy ↦ ?_,
    isSigmaLocallyFiniteCollection_iff.mpr ⟨fun n ↦ (preimage i) '' F n,
      by rw [← image_iUnion, hF_eq], fun n ↦ ⟨image_mono (hF_lf n).1,
        locallyFinite_subtype_image (((hF_lf n).2).preimage_continuous hi.continuous)⟩⟩,
    fun _ ⟨N, hN, hM⟩ ↦ hM ▸ (hcl N hN).preimage hi.continuous⟩
  obtain ⟨V, hV, rfl⟩ := hi.isOpen_iff.mp hU
  obtain ⟨N, hN, hiyN, hNV⟩ := hnet.exists_mem_subset hV hy
  exact ⟨i ⁻¹' N, mem_image_of_mem _ hN, hiyN, preimage_mono hNV⟩

/-- Every subspace of a $\sigma$-space is a $\sigma$-space. -/
theorem IsSigmaSpace.subtype (hX : IsSigmaSpace X) (A : Set X) : IsSigmaSpace A :=
  hX.of_isInducing Topology.IsInducing.subtypeVal

/-- $k$-semistratifiability pulls back along any topological inducing map. -/
theorem IsKSemiStratifiable.of_isInducing (hX : IsKSemiStratifiable X) {i : Y → X}
    (hi : Topology.IsInducing i) : IsKSemiStratifiable Y := by
  rcases hX with ⟨S, hS⟩
  refine ⟨fun n W ↦ i ⁻¹' S n (inducingOpenExt hi W),
    isSemistratification_preimage_inducingOpenExt hS.isSemistratification hi, fun K W hK hKW ↦ ?_⟩
  have himg : i '' K ⊆ inducingOpenExt hi W := by
    rw [image_subset_iff, preimage_inducingOpenExt]; exact hKW
  obtain ⟨n, hn⟩ := hS.exists_subset_of_isCompact _ (hK.image hi.continuous) himg
  exact ⟨n, image_subset_iff.mp hn⟩

/-- Every subspace of a $k$-semistratifiable space is $k$-semistratifiable. -/
theorem IsKSemiStratifiable.subtype (hX : IsKSemiStratifiable X) (A : Set X) :
    IsKSemiStratifiable A := hX.of_isInducing Topology.IsInducing.subtypeVal

/-- In any semi-stratifiable space, every closed subset is a $G_\delta$ set. -/
theorem IsSemiStratifiable.isGδ_of_isClosed (hX : IsSemiStratifiable X) {F : Set X}
    (hF : IsClosed F) : IsGδ F := by
  rcases hX with ⟨S, hS⟩
  refine isGδ_iff_eq_iInter_nat.mpr
    ⟨fun n ↦ (S n ⟨Fᶜ, hF.isOpen_compl⟩)ᶜ, fun n ↦ (hS.isClosed n _).isOpen_compl, ?_⟩
  rw [← compl_iUnion, ← hS.eq_iUnion ⟨Fᶜ, hF.isOpen_compl⟩, compl_compl]

/-- In any $T_1$ semi-stratifiable space, every singleton is a $G_\delta$ set. -/
theorem IsSemiStratifiable.isGδ_singleton [T1Space X] (hX : IsSemiStratifiable X) (x : X) :
    IsGδ ({x} : Set X) := hX.isGδ_of_isClosed isClosed_singleton

/-- In any $T_1$ stratifiable space, every singleton is a $G_\delta$ set. -/
theorem IsStratifiable.isGδ_singleton [T1Space X] (hX : IsStratifiable X) (x : X) :
    IsGδ ({x} : Set X) := hX.isSemiStratifiable.isGδ_singleton x

/-- In any $T_1$ $\sigma$-space, every singleton is a $G_\delta$ set. -/
theorem IsSigmaSpace.isGδ_singleton [T1Space X] (hX : IsSigmaSpace X) (x : X) :
    IsGδ ({x} : Set X) := hX.isSemiStratifiable.isGδ_singleton x

/-- In any $T_1$ $k$-semistratifiable space, every singleton is a $G_\delta$ set. -/
theorem IsKSemiStratifiable.isGδ_singleton [T1Space X] (hX : IsKSemiStratifiable X) (x : X) :
    IsGδ ({x} : Set X) := hX.isSemiStratifiable.isGδ_singleton x

end HierarchyAndHeredity

section SubparacompactAndParacompact

open Filter Set Topology

private lemma exists_wellOrdering_min {α : Type*} {P : α → Prop} (h : ∃ a, P a) :
    ∃ a₀ : α, P a₀ ∧ ∀ a' : α, WellOrderingRel a' a₀ → ¬ P a' := by
  let wf := (@WellOrderingRel.isWellOrder α).wf
  exact ⟨wf.min {a | P a} h, wf.min_mem {a | P a} h, fun a' ha' hPa' ↦ wf.not_lt_min _ hPa' ha'⟩

private def wellOrderedStrata {Y α : Type*} [TopologicalSpace Y]
    (S : ℕ → {U : Set Y // IsOpen U} → Set Y) (U : α → Set Y) (hUo : ∀ a, IsOpen (U a))
    (n : ℕ) (a : α) : Set Y :=
  S n ⟨U a, hUo a⟩ \ ⋃ (a' : α) (_ : WellOrderingRel a' a), U a'

private lemma wellOrderedStrata_props {Y α : Type*} [TopologicalSpace Y]
    {S : ℕ → {U : Set Y // IsOpen U} → Set Y} (hS : IsSemistratification S) {U : α → Set Y}
    (hUo : ∀ a, IsOpen (U a)) (hUcov : (⋃ a, U a) = univ) :
    (∀ n a, IsClosed (wellOrderedStrata S U hUo n a)) ∧
    (∀ n a, wellOrderedStrata S U hUo n a ⊆ U a) ∧
    (∀ y, ∃ n a, y ∈ wellOrderedStrata S U hUo n a) ∧
    (∀ n ⦃a₁ a₂⦄, a₁ ≠ a₂ → Disjoint (wellOrderedStrata S U hUo n a₁)
      (wellOrderedStrata S U hUo n a₂)) ∧
    (∀ n y, ∃ O ∈ 𝓝 y, ∃ a₀ : α, ∀ a, (O ∩ wellOrderedStrata S U hUo n a).Nonempty → a = a₀) := by
  let W : α → Set Y := fun a ↦ ⋃ (a' : α) (_ : WellOrderingRel a' a), U a'
  have hWo : ∀ a, IsOpen (W a) := fun _ ↦ isOpen_iUnion fun a' ↦ isOpen_iUnion fun _ ↦ hUo a'
  have hmin : ∀ y : Y, ∃ a₀ : α, y ∈ U a₀ ∧ ∀ a' : α, WellOrderingRel a' a₀ → y ∉ U a' :=
    fun y ↦ exists_wellOrdering_min (mem_iUnion.mp (hUcov ▸ mem_univ y))
  refine ⟨fun n a ↦ (hS.isClosed n _).sdiff (hWo a),
    fun n a ↦ sdiff_subset.trans (hS.subset n _), fun y ↦ ?_,
    fun n a₁ a₂ hne ↦ disjoint_left.mpr fun y hy₁ hy₂ ↦ ?_, fun n y ↦ ?_⟩
  · obtain ⟨a₀, hya₀, hymin⟩ := hmin y
    obtain ⟨n, hn⟩ := hS.exists_mem (U := ⟨U a₀, hUo a₀⟩) hya₀
    refine ⟨n, a₀, hn, fun h ↦ ?_⟩
    obtain ⟨a', ha'⟩ := mem_iUnion.mp h; obtain ⟨hlt, hy'⟩ := mem_iUnion.mp ha'
    exact hymin a' hlt hy'
  · rcases trichotomous_of WellOrderingRel a₁ a₂ with hlt | rfl | hgt
    · exact hy₂.2 (mem_iUnion₂.mpr ⟨a₁, hlt, hS.subset n _ hy₁.1⟩)
    · exact hne rfl
    · exact hy₁.2 (mem_iUnion₂.mpr ⟨a₂, hgt, hS.subset n _ hy₂.1⟩)
  · obtain ⟨a₀, hya₀, hymin⟩ := hmin y
    have hyS₀ : y ∉ S n ⟨W a₀, hWo a₀⟩ := fun h ↦ by
      obtain ⟨a', ha'⟩ := mem_iUnion.mp (hS.subset n _ h)
      obtain ⟨hlt, hy'⟩ := mem_iUnion.mp ha'; exact hymin a' hlt hy'
    refine ⟨U a₀ \ S n ⟨W a₀, hWo a₀⟩, ((hUo a₀).sdiff (hS.isClosed n _)).mem_nhds ⟨hya₀, hyS₀⟩,
      a₀, fun a ⟨z, hzO, hzA⟩ ↦ ?_⟩
    rcases trichotomous_of WellOrderingRel a a₀ with hlt | rfl | hgt
    · exact False.elim (hzO.2 (hS.mono_set n (U := ⟨U a, hUo a⟩) (V := ⟨W a₀, hWo a₀⟩)
        (subset_iUnion₂_of_subset a hlt Subset.rfl) hzA.1))
    · rfl
    · exact False.elim (hzA.2 (mem_iUnion₂.mpr ⟨a₀, hgt, hzO.1⟩))

/-- Every open cover of a semi-stratifiable space admits a $\sigma$-discrete closed refinement. -/
private lemma exists_sigmaDiscrete_closed_refinement_of_isSemiStratifiable {Y : Type*}
    [TopologicalSpace Y] (hY : IsSemiStratifiable Y) {𝒰 : Set (Set Y)} (h𝒰 : 𝒰.IsOpenCover) :
    ∃ 𝒟 : ℕ → Set (Set Y), (∀ n, IsDiscreteCollection (𝒟 n)) ∧
      (∀ n, ∀ D ∈ 𝒟 n, IsClosed D) ∧ (∀ n, ∀ D ∈ 𝒟 n, ∃ U ∈ 𝒰, D ⊆ U) ∧
      ∀ y : Y, ∃ n : ℕ, ∃ D ∈ 𝒟 n, y ∈ D := by
  rcases hY with ⟨S, hS⟩
  have hUo : ∀ U : ↥𝒰, IsOpen U.1 := fun U ↦ h𝒰.isOpen U.2
  have hUcov : (⋃ U : ↥𝒰, U.1) = univ := by rw [← sUnion_eq_iUnion, h𝒰.2]
  obtain ⟨hcl, hsub, hcov, -, hloc⟩ := wellOrderedStrata_props hS hUo hUcov
  refine ⟨fun n ↦ range (wellOrderedStrata S Subtype.val hUo n),
    fun n ↦ isDiscreteCollection_iff.mpr fun y ↦ ?_, fun n _ ⟨U, hD⟩ ↦ hD ▸ hcl n U,
    fun n _ ⟨U, hD⟩ ↦ ⟨U.1, U.2, hD ▸ hsub n U⟩,
    fun y ↦ let ⟨n, U, hy⟩ := hcov y; ⟨n, _, mem_range_self U, hy⟩⟩
  obtain ⟨O, hO, U₀, hU₀⟩ := hloc n y
  refine ⟨O, hO, (subsingleton_singleton (a := wellOrderedStrata S Subtype.val hUo n U₀)).anti ?_⟩
  rintro _ ⟨⟨U, hU_eq⟩, hne⟩; exact hU_eq ▸ congr_arg _ (hU₀ U (hU_eq.symm ▸ hne))

/-- Every countably compact semi-stratifiable space is compact. -/
theorem IsSemiStratifiable.compactSpace_of_countablyCompactSpace {X : Type*}
    [TopologicalSpace X] [CountablyCompactSpace X] (hX : IsSemiStratifiable X) :
    CompactSpace X := by
  have : LindelofSpace X := by
    rw [← isLindelof_univ_iff, isLindelof_iff_countable_subcover]
    intro ι U hUo hUcov
    have hcov : (range U).IsOpenCover :=
      ⟨fun _ ⟨i, h⟩ ↦ h ▸ hUo i, by rw [sUnion_range, eq_univ_of_univ_subset hUcov]⟩
    obtain ⟨𝒟, h𝒟_disc, -, h𝒟_ref, h𝒟_cov⟩ :=
      exists_sigmaDiscrete_closed_refinement_of_isSemiStratifiable hX hcov
    have hfin : ∀ n, {D ∈ 𝒟 n | D.Nonempty}.Finite := fun n ↦ by
      by_contra hinf
      let e := Set.Infinite.natEmbedding _ hinf
      choose x hx using fun k : ℕ ↦ (e k).2.2
      obtain ⟨p, -, hp⟩ := (isCountablyCompact_univ_iff.mpr inferInstance).seq_clusterPt x
        (Eventually.of_forall fun _ ↦ mem_univ _)
      obtain ⟨V, hV, hsub⟩ := isDiscreteCollection_iff.mp (h𝒟_disc n) p
      have hfreq := frequently_atTop.mp (mapClusterPt_iff_frequently.mp hp V hV)
      obtain ⟨k₀, -, hk₀⟩ := hfreq 0; obtain ⟨k₁, hk₁_ge, hk₁⟩ := hfreq (k₀ + 1)
      have := e.injective (Subtype.ext
        (hsub ⟨(e k₀).2.1, x k₀, hk₀, hx k₀⟩ ⟨(e k₁).2.1, x k₁, hk₁, hx k₁⟩))
      omega
    let ℰ : Set (Set X) := ⋃ n : ℕ, {D ∈ 𝒟 n | D.Nonempty}
    have : Countable ℰ := (countable_iUnion fun n ↦ (hfin n).countable).to_subtype
    choose idx hidx using fun D : ℰ ↦
      let ⟨n, hn, _⟩ := mem_iUnion.mp D.2; let ⟨_, ⟨i, hi⟩, hDW⟩ := h𝒟_ref n D.1 hn
      (⟨i, hi ▸ hDW⟩ : ∃ i : ι, D.1 ⊆ U i)
    refine ⟨range idx, countable_range idx, fun x _ ↦ ?_⟩
    obtain ⟨n, D, hD, hxD⟩ := h𝒟_cov x
    exact mem_iUnion₂.mpr ⟨idx ⟨D, mem_iUnion.mpr ⟨n, hD, ⟨x, hxD⟩⟩⟩, mem_range_self _,
      hidx ⟨D, mem_iUnion.mpr ⟨n, hD, ⟨x, hxD⟩⟩⟩ hxD⟩
  exact LindelofSpace.compactSpace

/-- Every stratifiable topological space is regular. -/
theorem IsStratifiable.regularSpace {X : Type*} [TopologicalSpace X] (hX : IsStratifiable X) :
    RegularSpace X := by
  rcases hX with ⟨S, hS⟩
  refine RegularSpace.of_hasBasis (ι := fun _ ↦ ℕ × {U : Set X // IsOpen U})
    (p := fun a q ↦ a ∈ interior (S q.1 q.2)) (s := fun _ q ↦ S q.1 q.2)
    (fun a ↦ ⟨fun M ↦ ⟨fun hM ↦ ?_, fun ⟨q, ha, hSM⟩ ↦
      mem_of_superset (isOpen_interior.mem_nhds ha) (interior_subset.trans hSM)⟩⟩)
    (fun _ q _ ↦ hS.isSemistratification.isClosed q.1 q.2)
  obtain ⟨U, hUM, hUo, haU⟩ := mem_nhds_iff.mp hM
  obtain ⟨n, hn⟩ := hS.exists_mem_interior (U := ⟨U, hUo⟩) haU
  exact ⟨(n, ⟨U, hUo⟩), hn, (hS.isSemistratification.subset n ⟨U, hUo⟩).trans hUM⟩

private def cederSep {X : Type*} [TopologicalSpace X]
    (S : ℕ → {U : Set X // IsOpen U} → Set X) (A B : Set X) (hA : IsClosed A)
    (hB : IsClosed B) : Set X :=
  ⋃ m : ℕ, interior (S m ⟨Bᶜ, hB.isOpen_compl⟩) \ S m ⟨Aᶜ, hA.isOpen_compl⟩

private lemma cederSep_props {X : Type*} [TopologicalSpace X]
    {S : ℕ → {U : Set X // IsOpen U} → Set X} (hS : IsStratification S)
    (hmono : ∀ ⦃m₁ m₂ : ℕ⦄, m₁ ≤ m₂ → ∀ U, S m₁ U ⊆ S m₂ U) :
    (∀ A B hA hB, IsOpen (cederSep S A B hA hB)) ∧
    (∀ {A B} (hA : IsClosed A) (hB : IsClosed B), Disjoint A B → A ⊆ cederSep S A B hA hB) ∧
    (∀ {A₁ B₁ A₂ B₂} (hA₁ : IsClosed A₁) (hB₁ : IsClosed B₁) (hA₂ : IsClosed A₂)
      (hB₂ : IsClosed B₂), B₁ᶜ ⊆ A₂ᶜ → B₂ᶜ ⊆ A₁ᶜ →
      Disjoint (cederSep S A₁ B₁ hA₁ hB₁) (cederSep S A₂ B₂ hA₂ hB₂)) := by
  refine ⟨fun _ _ _ _ ↦ isOpen_iUnion fun m ↦
      isOpen_interior.sdiff (hS.isSemistratification.isClosed m _),
    fun hA hB hdisj x hxA ↦ ?_,
    fun hA₁ hB₁ hA₂ hB₂ h₁₂ h₂₁ ↦ disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hS.exists_mem_interior (U := ⟨_, hB.isOpen_compl⟩)
      (disjoint_left.mp hdisj hxA)
    exact mem_iUnion.mpr ⟨m, hm, fun hxS ↦ hS.isSemistratification.subset m _ hxS hxA⟩
  · obtain ⟨m₁, hm₁_int, hm₁_not⟩ := mem_iUnion.mp hx₁
    obtain ⟨m₂, hm₂_int, hm₂_not⟩ := mem_iUnion.mp hx₂
    rcases le_total m₁ m₂ with hle | hle
    · exact hm₂_not (hmono hle _ (hS.isSemistratification.mono_set m₁
        (U := ⟨_, hB₁.isOpen_compl⟩) (V := ⟨_, hA₂.isOpen_compl⟩) h₁₂ (interior_subset hm₁_int)))
    · exact hm₁_not (hmono hle _ (hS.isSemistratification.mono_set m₂
        (U := ⟨_, hB₂.isOpen_compl⟩) (V := ⟨_, hA₁.isOpen_compl⟩) h₂₁ (interior_subset hm₂_int)))

/-- Every stratifiable topological space is normal. -/
theorem IsStratifiable.normalSpace {X : Type*} [TopologicalSpace X] (hX : IsStratifiable X) :
    NormalSpace X := by
  rcases hX with ⟨S₀, hS₀⟩
  obtain ⟨hopen, hsub, hdisj⟩ := cederSep_props (isStratification_biUnion_le hS₀)
    (fun _ _ hmn _ ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, Subset.rfl⟩)
  exact ⟨fun H K hH hK hHK ↦ ⟨_, _, hopen H K hH hK, hopen K H hK hH, hsub hH hK hHK,
    hsub hK hH hHK.symm, hdisj hH hK hK hH Subset.rfl Subset.rfl⟩⟩

/-- Every stratifiable topological space is paracompact. -/
theorem IsStratifiable.paracompactSpace {X : Type*} [TopologicalSpace X] (hX : IsStratifiable X) :
    ParacompactSpace X := by
  have : RegularSpace X := hX.regularSpace
  rcases hX with ⟨S₀, hS₀⟩
  let S : ℕ → {U : Set X // IsOpen U} → Set X := fun n U ↦ ⋃ k ≤ n, S₀ k U
  have hS : IsStratification S := isStratification_biUnion_le hS₀
  obtain ⟨hC_open, hC_sub, hC_disj⟩ := cederSep_props hS
    (fun _ _ hmn _ ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, Subset.rfl⟩)
  rw [paracompactSpace_iff_sigmaLocallyFinite_open_refinement]
  intro α U hUo hUcov
  let A : ℕ → α → Set X := wellOrderedStrata S U hUo
  obtain ⟨hAcl, hAsub, hAcov, hA_disj, hAloc⟩ :=
    wellOrderedStrata_props hS.isSemistratification hUo hUcov
  have hA_lf : ∀ n, LocallyFinite (A n) := fun n x ↦
    let ⟨O, hO, a₀, ha₀⟩ := hAloc n x
    ⟨O, hO, (finite_singleton a₀).subset fun a ⟨z, hzA, hzO⟩ ↦
      mem_singleton_iff.mpr (ha₀ a ⟨z, hzO, hzA⟩)⟩
  let B : ℕ → α → Set X := fun n a ↦ ⋃ a' : {a' : α // a' ≠ a}, A n a'.1
  have hBcl : ∀ n a, IsClosed (B n a) := fun n a ↦
    ((hA_lf n).comp_injective Subtype.val_injective).isClosed_iUnion fun a' ↦ hAcl n a'.1
  let G : ℕ → α → Set X := fun n a ↦ cederSep S (A n a) (B n a) (hAcl n a) (hBcl n a) ∩ U a
  have hGo : ∀ n a, IsOpen (G n a) :=
    fun n a ↦ (hC_open _ _ (hAcl n a) (hBcl n a)).inter (hUo a)
  have hAG : ∀ n a, A n a ⊆ G n a := fun n a x hxA ↦
    ⟨hC_sub (hAcl n a) (hBcl n a) (disjoint_iUnion_right.mpr fun a' ↦ hA_disj n a'.2.symm) hxA,
      hAsub n a hxA⟩
  have hG_disj : ∀ n ⦃a₁ a₂ : α⦄, a₁ ≠ a₂ → Disjoint (G n a₁) (G n a₂) := fun n a₁ a₂ hne ↦
    (hC_disj (hAcl n a₁) (hBcl n a₁) (hAcl n a₂) (hBcl n a₂)
      (compl_subset_compl.mpr (subset_iUnion_of_subset ⟨a₂, hne.symm⟩ Subset.rfl))
      (compl_subset_compl.mpr (subset_iUnion_of_subset ⟨a₁, hne⟩ Subset.rfl))).mono
      inter_subset_left inter_subset_left
  let β := ULift (ℕ × ℕ) × α
  refine ⟨β, fun b ↦ interior (S b.1.down.2 ⟨G b.1.down.1 b.2, hGo b.1.down.1 b.2⟩),
    fun _ ↦ isOpen_interior, eq_univ_of_forall fun x ↦ ?_,
    isSigmaLocallyFinite_iff.mpr ⟨fun m ↦ {b : β | b.1.down = m.unpair},
      eq_univ_of_forall fun b ↦ mem_iUnion.mpr ⟨Nat.pair b.1.down.1 b.1.down.2,
        by simp [Nat.unpair_pair]⟩, fun m x ↦ ?_⟩,
    fun b ↦ ⟨b.2, interior_subset.trans
      ((hS.isSemistratification.subset _ _).trans inter_subset_right)⟩⟩
  · obtain ⟨n, a₀, hxA⟩ := hAcov x
    obtain ⟨k, hk⟩ := hS.exists_mem_interior (U := ⟨G n a₀, hGo n a₀⟩) (hAG n a₀ hxA)
    exact mem_iUnion.mpr ⟨(ULift.up (n, k), a₀), hk⟩
  · let n := m.unpair.1; let k := m.unpair.2
    by_cases hxG : ∃ a₀ : α, x ∈ G n a₀
    · rcases hxG with ⟨a₀, hxa₀⟩
      refine ⟨G n a₀, (hGo n a₀).mem_nhds hxa₀, (finite_singleton
        (⟨(ULift.up m.unpair, a₀), rfl⟩ : {b : β | b.1.down = m.unpair})).subset ?_⟩
      rintro ⟨⟨⟨p⟩, a⟩, hp⟩ ⟨z, hzV, hzG₀⟩; change p = m.unpair at hp; subst hp
      have ha : a = a₀ := by_contra fun hne ↦ disjoint_left.mp (hG_disj n hne)
        (hS.isSemistratification.subset k ⟨G n a, hGo n a⟩ (interior_subset hzV)) hzG₀
      subst ha; rfl
    · push Not at hxG
      let UG : Set X := ⋃ a : α, G n a
      have hUGo : IsOpen UG := isOpen_iUnion (hGo n)
      have hxS : x ∉ S k ⟨UG, hUGo⟩ :=
        fun h ↦ (by simpa [UG] using hxG : x ∉ UG) (hS.isSemistratification.subset k _ h)
      refine ⟨(S k ⟨UG, hUGo⟩)ᶜ, (hS.isSemistratification.isClosed k _).isOpen_compl.mem_nhds hxS,
        finite_empty.subset ?_⟩
      rintro ⟨⟨⟨p⟩, a⟩, hp⟩ ⟨z, hzV, hzSc⟩; change p = m.unpair at hp; subst hp
      exact hzSc (hS.isSemistratification.mono_set k (U := ⟨G n a, hGo n a⟩)
        (V := ⟨UG, hUGo⟩) (subset_iUnion (G n) a) (interior_subset hzV))

/-- Every pseudometrizable topological space is stratifiable. -/
theorem IsStratifiable.of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : IsStratifiable X := by
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  refine ⟨fun n U ↦ (⋃ y ∈ (U : Set X)ᶜ, Metric.ball y (1 / (n + 1 : ℝ)))ᶜ,
    isStratification_of_closed_subset_interior
      (fun _ _ ↦ (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball).isClosed_compl)
      (fun n _ x hx ↦ by_contra fun hxU ↦
        hx (mem_biUnion hxU (Metric.mem_ball_self Nat.one_div_pos_of_nat)))
      (fun _ _ _ hUV ↦ compl_subset_compl.mpr
        (biUnion_mono (compl_subset_compl.mpr hUV) fun _ _ ↦ Subset.rfl)) fun U x hx ↦ ?_⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp U.2 x hx
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  refine mem_iUnion.mpr ⟨n, mem_interior.mpr ⟨Metric.ball x (1 / (n + 1 : ℝ)), fun z hz hzb ↦ ?_,
    Metric.isOpen_ball, Metric.mem_ball_self Nat.one_div_pos_of_nat⟩⟩
  obtain ⟨y, hy, hz_ball⟩ := mem_iUnion₂.mp hzb
  refine hy (hball (Metric.mem_ball.mpr ?_))
  rw [Metric.mem_ball] at hz hz_ball
  calc dist y x ≤ dist y z + dist z x := dist_triangle y z x
    _ < 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) := add_lt_add (by rwa [dist_comm]) hz
    _ < ε / 2 + ε / 2 := add_lt_add hn hn
    _ = ε := add_halves ε

/-- Every metrizable topological space is stratifiable. -/
theorem IsStratifiable.of_metrizableSpace (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    IsStratifiable X := IsStratifiable.of_pseudoMetrizableSpace X

/-- Every pseudometrizable topological space is a $\sigma$-space. -/
theorem IsSigmaSpace.of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : IsSigmaSpace X := by
  have : RegularSpace X := (IsStratifiable.of_pseudoMetrizableSpace X).regularSpace
  obtain ⟨ℬ, hℬ_bas, hℬ_slf⟩ := exists_isTopologicalBasis_isSigmaLocallyFiniteCollection X
  obtain ⟨F, hF_eq, hF_lf⟩ := isSigmaLocallyFiniteCollection_iff.mp hℬ_slf
  refine ⟨closure '' ℬ, isTopologicalNetwork_iff.mpr fun U hU x hx ↦ ?_,
    isSigmaLocallyFiniteCollection_iff.mpr ⟨fun n ↦ closure '' F n,
      by rw [← image_iUnion, hF_eq], fun n ↦ ⟨image_mono (hF_lf n).1,
        locallyFinite_subtype_image ((hF_lf n).2.closure)⟩⟩,
    fun _ ⟨_, _, hM⟩ ↦ hM ▸ isClosed_closure⟩
  obtain ⟨C, ⟨hC_nhds, hC_cl⟩, hCU⟩ := (closed_nhds_basis x).mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨B, hBℬ, hxB, hBC⟩ := hℬ_bas.mem_nhds_iff.mp hC_nhds
  exact ⟨closure B, mem_image_of_mem _ hBℬ, subset_closure hxB,
    (closure_mono hBC).trans (hC_cl.closure_eq.subset.trans hCU)⟩

/-- Every metrizable topological space is a $\sigma$-space. -/
theorem IsSigmaSpace.of_metrizableSpace (X : Type*) [TopologicalSpace X] [MetrizableSpace X] :
    IsSigmaSpace X := IsSigmaSpace.of_pseudoMetrizableSpace X

/-- Every pseudometrizable topological space is $k$-semistratifiable. -/
theorem IsKSemiStratifiable.of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : IsKSemiStratifiable X :=
  (IsStratifiable.of_pseudoMetrizableSpace X).isKSemiStratifiable

/-- Every pseudometrizable topological space is semi-stratifiable. -/
theorem IsSemiStratifiable.of_pseudoMetrizableSpace (X : Type*) [TopologicalSpace X]
    [PseudoMetrizableSpace X] : IsSemiStratifiable X :=
  (IsStratifiable.of_pseudoMetrizableSpace X).isSemiStratifiable

end SubparacompactAndParacompact

section DiagonalSequences

open Filter Set Topology

variable {X : Type*} [TopologicalSpace X]

/-- A sequence $(\mathcal{V}_n)_{n \in \mathbb{N}}$ of collections of subsets of $X$ is a
*$G_\delta$-diagonal sequence* if each $\mathcal{V}_n$ is an open cover of $X$ and
$\{x\} = \bigcap_{n \in \mathbb{N}} \mathrm{st}(x, \mathcal{V}_n)$ for every $x \in X$. -/
def IsGDeltaDiagonalSequence (𝒱 : ℕ → Set (Set X)) : Prop :=
  (∀ n : ℕ, (𝒱 n).IsOpenCover) ∧ ∀ x : X, ({x} : Set X) = ⋂ n : ℕ, ⋃₀ {V ∈ 𝒱 n | x ∈ V}

/-- Definitional unfolding of `TopologicalSpace.IsGDeltaDiagonalSequence`. -/
lemma isGDeltaDiagonalSequence_def (𝒱 : ℕ → Set (Set X)) :
    IsGDeltaDiagonalSequence 𝒱 = ((∀ n : ℕ, (𝒱 n).IsOpenCover) ∧
      ∀ x : X, ({x} : Set X) = ⋂ n : ℕ, ⋃₀ {V ∈ 𝒱 n | x ∈ V}) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsGDeltaDiagonalSequence`. -/
@[simp, grind =]
lemma isGDeltaDiagonalSequence_iff {𝒱 : ℕ → Set (Set X)} :
    IsGDeltaDiagonalSequence 𝒱 ↔ (∀ n : ℕ, (𝒱 n).IsOpenCover) ∧
      ∀ x : X, ({x} : Set X) = ⋂ n : ℕ, ⋃₀ {V ∈ 𝒱 n | x ∈ V} := by rfl

/-- Every $G_\delta$-diagonal sequence witnesses `TopologicalSpace.HasGDeltaDiagonal`. -/
theorem IsGDeltaDiagonalSequence.hasGDeltaDiagonal {𝒱 : ℕ → Set (Set X)}
    (h𝒱 : IsGDeltaDiagonalSequence 𝒱) : HasGDeltaDiagonal X := by
  rw [hasGDeltaDiagonal_iff_exists_isOpen]
  refine ⟨fun n ↦ ⋃ V ∈ 𝒱 n, V ×ˢ V,
    fun n ↦ isOpen_biUnion fun V hV ↦ ((h𝒱.1 n).isOpen hV).prod ((h𝒱.1 n).isOpen hV),
    Subset.antisymm ?_ ?_⟩
  · rintro ⟨x, y⟩ hxy; cases mem_diagonal_iff.mp hxy
    exact mem_iInter.mpr fun n ↦
      let ⟨V, hV, hxV⟩ := (h𝒱.1 n).exists_mem x; mem_biUnion hV ⟨hxV, hxV⟩
  · rintro ⟨x, y⟩ hxy
    have hy : y ∈ ⋂ n : ℕ, ⋃₀ {V ∈ 𝒱 n | x ∈ V} := mem_iInter.mpr fun n ↦
      let ⟨V, hV, hxV, hyV⟩ := mem_iUnion₂.mp (mem_iInter.mp hxy n); ⟨V, ⟨hV, hxV⟩, hyV⟩
    rw [← h𝒱.2 x, mem_singleton_iff] at hy; exact mem_diagonal_iff.mpr hy.symm

/-- A topological space has a $G_\delta$-diagonal if and only if it admits a
$G_\delta$-diagonal sequence of open covers. -/
theorem hasGDeltaDiagonal_iff_exists_isGDeltaDiagonalSequence :
    HasGDeltaDiagonal X ↔ ∃ 𝒱 : ℕ → Set (Set X), IsGDeltaDiagonalSequence 𝒱 := by
  refine ⟨fun hdiag ↦ ?_, fun ⟨_, h𝒱⟩ ↦ h𝒱.hasGDeltaDiagonal⟩
  obtain ⟨D, hD_nhds, hD_inter⟩ := hasGDeltaDiagonal_iff.mp hdiag
  let 𝒱 : ℕ → Set (Set X) := fun n ↦ {V : Set X | IsOpen V ∧ V ×ˢ V ⊆ D n}
  have hex : ∀ (n : ℕ) (x : X), ∃ W ∈ 𝒱 n, x ∈ W := fun n x ↦ by
    obtain ⟨hDo, hDd⟩ := mem_openDiagonalNhds_iff.mp (hD_nhds n)
    obtain ⟨A, B, hAo, hBo, hxA, hxB, hAB⟩ :=
      isOpen_prod_iff.mp hDo x x (hDd (mem_diagonal x))
    exact ⟨A ∩ B, ⟨hAo.inter hBo, (Set.prod_mono inter_subset_left inter_subset_right).trans hAB⟩,
      hxA, hxB⟩
  refine ⟨𝒱, fun n ↦ ⟨fun _ hV ↦ hV.1, eq_univ_of_forall fun x ↦
    let ⟨W, hW, hxW⟩ := hex n x; mem_sUnion.mpr ⟨W, hW, hxW⟩⟩, fun x ↦ Subset.antisymm ?_ ?_⟩
  · refine subset_iInter fun n y hy ↦ ?_
    rw [mem_singleton_iff.mp hy]; obtain ⟨W, hW, hxW⟩ := hex n x; exact ⟨W, ⟨hW, hxW⟩, hxW⟩
  · intro y hy
    have hmem : (x, y) ∈ ⋂ n, D n := mem_iInter.mpr fun n ↦
      let ⟨V, ⟨⟨_, hVD⟩, hxV⟩, hyV⟩ := mem_sUnion.mp (mem_iInter.mp hy n); hVD ⟨hxV, hyV⟩
    rw [hD_inter, mem_diagonal_iff] at hmem; exact mem_singleton_iff.mpr hmem.symm

/-- A sequence $(\mathcal{V}_n)_{n \in \mathbb{N}}$ of collections of subsets of $X$ is a
*$KG$-sequence* if each $\mathcal{V}_n$ is an open cover of $X$ and whenever sequences
$(u_n)_{n \in \mathbb{N}}$ and $(v_n)_{n \in \mathbb{N}}$ satisfy
$u_n \in \mathrm{st}(v_n, \mathcal{V}_n)$ for all $n \in \mathbb{N}$ together with $u_n \to p$
and $v_n \to q$, one has $p = q$. -/
def IsKGSequence (𝒱 : ℕ → Set (Set X)) : Prop :=
  (∀ n : ℕ, (𝒱 n).IsOpenCover) ∧
    ∀ ⦃u v : ℕ → X⦄ ⦃p q : X⦄, (∀ n : ℕ, u n ∈ ⋃₀ {V ∈ 𝒱 n | v n ∈ V}) →
      Tendsto u atTop (𝓝 p) → Tendsto v atTop (𝓝 q) → p = q

/-- Definitional unfolding of `TopologicalSpace.IsKGSequence`. -/
lemma isKGSequence_def (𝒱 : ℕ → Set (Set X)) :
    IsKGSequence 𝒱 = ((∀ n : ℕ, (𝒱 n).IsOpenCover) ∧
      ∀ ⦃u v : ℕ → X⦄ ⦃p q : X⦄, (∀ n : ℕ, u n ∈ ⋃₀ {V ∈ 𝒱 n | v n ∈ V}) →
        Tendsto u atTop (𝓝 p) → Tendsto v atTop (𝓝 q) → p = q) := by rfl

/-- Unfolding characterization of `TopologicalSpace.IsKGSequence`. -/
@[simp, grind =]
lemma isKGSequence_iff {𝒱 : ℕ → Set (Set X)} :
    IsKGSequence 𝒱 ↔ (∀ n : ℕ, (𝒱 n).IsOpenCover) ∧
      ∀ ⦃u v : ℕ → X⦄ ⦃p q : X⦄, (∀ n : ℕ, u n ∈ ⋃₀ {V ∈ 𝒱 n | v n ∈ V}) →
        Tendsto u atTop (𝓝 p) → Tendsto v atTop (𝓝 q) → p = q := by rfl

/-- Every $KG$-sequence is a $G_\delta$-diagonal sequence. -/
theorem IsKGSequence.isGDeltaDiagonalSequence {𝒱 : ℕ → Set (Set X)} (h𝒱 : IsKGSequence 𝒱) :
    IsGDeltaDiagonalSequence 𝒱 := by
  refine ⟨h𝒱.1, fun x ↦ Subset.antisymm (subset_iInter fun n y hy ↦ ?_) fun y hy ↦ ?_⟩
  · rw [mem_singleton_iff.mp hy]; obtain ⟨V, hV, hxV⟩ := (h𝒱.1 n).exists_mem x
    exact ⟨V, ⟨hV, hxV⟩, hxV⟩
  · exact mem_singleton_iff.mpr (h𝒱.2 (u := fun _ ↦ y) (v := fun _ ↦ x)
      (fun n ↦ mem_iInter.mp hy n) tendsto_const_nhds tendsto_const_nhds)

/-- Every space admitting a $KG$-sequence has a $G_\delta$-diagonal. -/
theorem IsKGSequence.hasGDeltaDiagonal {𝒱 : ℕ → Set (Set X)} (h𝒱 : IsKGSequence 𝒱) :
    HasGDeltaDiagonal X := h𝒱.isGDeltaDiagonalSequence.hasGDeltaDiagonal

end DiagonalSequences

end TopologicalSpace

namespace Homeomorph

section HomeomorphTransfer

open Filter _root_.Set Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Semi-stratifiability is invariant under homeomorphisms. -/
theorem isSemiStratifiable_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsSemiStratifiable X ↔ TopologicalSpace.IsSemiStratifiable Y :=
  ⟨fun h ↦ h.of_isInducing e.symm.isInducing, fun h ↦ h.of_isInducing e.isInducing⟩

/-- Stratifiability is invariant under homeomorphisms. -/
theorem isStratifiable_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsStratifiable X ↔ TopologicalSpace.IsStratifiable Y :=
  ⟨fun h ↦ h.of_isInducing e.symm.isInducing, fun h ↦ h.of_isInducing e.isInducing⟩

/-- The $\sigma$-space property is invariant under homeomorphisms. -/
theorem isSigmaSpace_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsSigmaSpace X ↔ TopologicalSpace.IsSigmaSpace Y :=
  ⟨fun h ↦ h.of_isInducing e.symm.isInducing, fun h ↦ h.of_isInducing e.isInducing⟩

/-- $k$-semistratifiability is invariant under homeomorphisms. -/
theorem isKSemiStratifiable_iff (e : X ≃ₜ Y) :
    TopologicalSpace.IsKSemiStratifiable X ↔ TopologicalSpace.IsKSemiStratifiable Y :=
  ⟨fun h ↦ h.of_isInducing e.symm.isInducing, fun h ↦ h.of_isInducing e.isInducing⟩

private lemma image_symm_image_collection (e : X ≃ₜ Y) (𝒰 : Set (Set X)) :
    (Set.image e.symm) '' ((Set.image e) '' 𝒰) = 𝒰 := by
  ext V; simp [Set.image_image]

private lemma isOpenCover_image (e : X ≃ₜ Y) {𝒰 : Set (Set X)} (h : 𝒰.IsOpenCover) :
    ((Set.image e) '' 𝒰).IsOpenCover :=
  ⟨by rintro _ ⟨V, hV, rfl⟩; exact e.isOpenMap V (h.isOpen hV), eq_univ_of_forall fun y ↦
    let ⟨V, hV, hx⟩ := h.exists_mem (e.symm y)
    mem_sUnion.mpr ⟨e '' V, mem_image_of_mem _ hV, e.symm y, hx, e.apply_symm_apply y⟩⟩

private lemma isGDeltaDiagonalSequence_image (e : X ≃ₜ Y) {𝒱 : ℕ → Set (Set X)}
    (h𝒱 : TopologicalSpace.IsGDeltaDiagonalSequence 𝒱) :
    TopologicalSpace.IsGDeltaDiagonalSequence (fun n ↦ (Set.image e) '' 𝒱 n) := by
  refine ⟨fun n ↦ e.isOpenCover_image (h𝒱.1 n),
    fun y ↦ Subset.antisymm (subset_iInter fun n z hz ↦ ?_) fun z hz ↦ ?_⟩
  · rw [mem_singleton_iff.mp hz]
    obtain ⟨W, hW, hyW⟩ := (e.isOpenCover_image (h𝒱.1 n)).exists_mem y; exact ⟨W, ⟨hW, hyW⟩, hyW⟩
  · have hsz : e.symm z ∈ ⋂ n, ⋃₀ {V ∈ 𝒱 n | e.symm y ∈ V} := mem_iInter.mpr fun n ↦ by
      obtain ⟨_, ⟨⟨V, hV, rfl⟩, hyV⟩, hzV⟩ := mem_sUnion.mp (mem_iInter.mp hz n)
      exact ⟨V, ⟨hV, e.injective.mem_set_image.mp (by simpa [e.apply_symm_apply] using hyV)⟩,
        e.injective.mem_set_image.mp (by simpa [e.apply_symm_apply] using hzV)⟩
    rw [← h𝒱.2 (e.symm y), mem_singleton_iff] at hsz
    exact mem_singleton_iff.mpr (e.symm.injective hsz)

private lemma isKGSequence_image (e : X ≃ₜ Y) {𝒱 : ℕ → Set (Set X)}
    (h𝒱 : TopologicalSpace.IsKGSequence 𝒱) :
    TopologicalSpace.IsKGSequence (fun n ↦ (Set.image e) '' 𝒱 n) := by
  refine ⟨fun n ↦ e.isOpenCover_image (h𝒱.1 n), fun u v p q huv hu hv ↦ e.symm.injective ?_⟩
  refine h𝒱.2 (u := e.symm ∘ u) (v := e.symm ∘ v) (fun n ↦ ?_)
    (e.symm.continuous.continuousAt.tendsto.comp hu)
    (e.symm.continuous.continuousAt.tendsto.comp hv)
  obtain ⟨_, ⟨⟨V, hV, rfl⟩, hvV⟩, huV⟩ := mem_sUnion.mp (huv n)
  exact ⟨V, ⟨hV, e.injective.mem_set_image.mp (by simpa [e.apply_symm_apply] using hvV)⟩,
    e.injective.mem_set_image.mp (by simpa [e.apply_symm_apply] using huV)⟩

/-- Pushforward of a $G_\delta$-diagonal sequence along a homeomorphism. -/
theorem isGDeltaDiagonalSequence_image_iff (e : X ≃ₜ Y) {𝒱 : ℕ → Set (Set X)} :
    TopologicalSpace.IsGDeltaDiagonalSequence (fun n ↦ (Set.image e) '' 𝒱 n) ↔
      TopologicalSpace.IsGDeltaDiagonalSequence 𝒱 :=
  ⟨fun h ↦ by
      simpa only [e.image_symm_image_collection] using e.symm.isGDeltaDiagonalSequence_image h,
    e.isGDeltaDiagonalSequence_image⟩

/-- Pushforward of a $KG$-sequence along a homeomorphism. -/
theorem isKGSequence_image_iff (e : X ≃ₜ Y) {𝒱 : ℕ → Set (Set X)} :
    TopologicalSpace.IsKGSequence (fun n ↦ (Set.image e) '' 𝒱 n) ↔
      TopologicalSpace.IsKGSequence 𝒱 :=
  ⟨fun h ↦ by simpa only [e.image_symm_image_collection] using e.symm.isKGSequence_image h,
    e.isKGSequence_image⟩

end HomeomorphTransfer

end Homeomorph

namespace TopologicalSpace

section ProperPullbacks

open Filter Set Topology

private def fiberOpen {X Y : Type*} (f : X → Y) (O : Set X) : Set Y := (f '' Oᶜ)ᶜ

private lemma isOpen_fiberOpen {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : IsClosedMap f) {O : Set X} (hO : IsOpen O) : IsOpen (fiberOpen f O) :=
  (hf Oᶜ hO.isClosed_compl).isOpen_compl

private lemma mem_fiberOpen_iff {X Y : Type*} {f : X → Y} {O : Set X} {y : Y} :
    y ∈ fiberOpen f O ↔ f ⁻¹' {y} ⊆ O := by
  simp only [fiberOpen, mem_compl_iff, mem_image, not_exists, not_and]
  exact ⟨fun h x hx ↦ by_contra fun hxO ↦ h x hxO hx, fun h x hxO hfx ↦ hxO (h hfx)⟩

private lemma preimage_fiberOpen_subset {X Y : Type*} (f : X → Y) (O : Set X) :
    f ⁻¹' fiberOpen f O ⊆ O :=
  fun _ hy ↦ mem_fiberOpen_iff.mp hy rfl

/-- Burke's shrinking lemma along a proper map into a semi-stratifiable space. -/
private lemma exists_sigmaLocallyFinite_closed_refinement_of_isProperMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hY : IsSemiStratifiable Y) {𝒱 : Set (Set X)} (h𝒱 : 𝒱.IsOpenCover) :
    ∃ 𝒞 : ℕ → Set (Set X), (∀ k, LocallyFinite (fun C : 𝒞 k ↦ (C : Set X))) ∧
      (∀ k, ∀ C ∈ 𝒞 k, IsClosed C) ∧ (∀ k, ∀ C ∈ 𝒞 k, ∃ V ∈ 𝒱, C ⊆ V) ∧
      ∀ x : X, ∃ k : ℕ, ∃ C ∈ 𝒞 k, x ∈ C := by
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  choose Vₓ hVₓ_mem hVₓ_x using fun x : X ↦ h𝒱.exists_mem x
  have hVo : ∀ x : X, IsOpen (Vₓ x) := fun x ↦ h𝒱.isOpen (hVₓ_mem x)
  have hsep : ∀ (y : Y) (x : X), ∃ A B : Set X,
      IsOpen A ∧ IsOpen B ∧ x ∈ A ∧ A ⊆ Vₓ x ∧ f ⁻¹' {y} \ Vₓ x ⊆ B ∧ Disjoint A B := fun y x ↦ by
    obtain ⟨B, A', hBo, hA'o, hKB, hxA', hBA'⟩ :=
      ((hfib y).diff (hVo x)).separation_of_notMem (fun h ↦ h.2 (hVₓ_x x))
    exact ⟨A' ∩ Vₓ x, B, hA'o.inter (hVo x), hBo, ⟨hxA', hVₓ_x x⟩, inter_subset_right,
      hKB, hBA'.symm.mono_left inter_subset_left⟩
  choose A B hAo hBo hxA _ hKB hAB using hsep
  choose I hI using fun y : Y ↦ (hfib y).elim_finite_subcover (fun x ↦ A y x) (hAo y)
    fun x _ ↦ mem_iUnion.mpr ⟨x, hxA y x⟩
  let W : Y → Set Y :=
    fun y ↦ (⋂ x ∈ I y, fiberOpen f (Vₓ x ∪ B y x)) ∩ fiberOpen f (⋃ x ∈ I y, A y x)
  have hWo : ∀ y : Y, IsOpen (W y) := fun y ↦
    ((I y).finite_toSet.isOpen_biInter fun x _ ↦
      isOpen_fiberOpen hclosed ((hVo x).union (hBo y x))).inter
      (isOpen_fiberOpen hclosed (isOpen_biUnion fun x _ ↦ hAo y x))
  have hyW : ∀ y : Y, y ∈ W y := fun y ↦ ⟨mem_iInter₂.mpr fun x _ ↦ mem_fiberOpen_iff.mpr
    fun z hz ↦ by by_cases hzV : z ∈ Vₓ x; exacts [Or.inl hzV, Or.inr (hKB y x ⟨hz, hzV⟩)],
    mem_fiberOpen_iff.mpr (hI y)⟩
  have hW_cov : (range W).IsOpenCover := ⟨by rintro _ ⟨y, rfl⟩; exact hWo y,
    eq_univ_of_forall fun y ↦ mem_sUnion.mpr ⟨W y, ⟨y, rfl⟩, hyW y⟩⟩
  obtain ⟨𝒟, h𝒟_disc, h𝒟_cl, h𝒟_ref, h𝒟_cov⟩ :=
    exists_sigmaDiscrete_closed_refinement_of_isSemiStratifiable hY hW_cov
  have hyD_ex : ∀ (k : ℕ) (D : 𝒟 k), ∃ y : Y, D.1 ⊆ W y := fun k D ↦ by
    obtain ⟨_, ⟨y, rfl⟩, hsub⟩ := h𝒟_ref k D.1 D.2; exact ⟨y, hsub⟩
  choose yD hyD using hyD_ex
  let Φ : ∀ k : ℕ, (Σ D : 𝒟 k, ↥(I (yD k D))) → Set X :=
    fun k p ↦ f ⁻¹' p.1.1 ∩ closure (A (yD k p.1) p.2.1)
  have hΦ_lf : ∀ k, LocallyFinite (Φ k) := fun k z ↦ by
    obtain ⟨U_Y, hU_Y, hsub⟩ := isDiscreteCollection_iff.mp (h𝒟_disc k) (f z)
    have hSD : {D : 𝒟 k | (U_Y ∩ D.1).Nonempty}.Subsingleton :=
      fun D₁ h₁ D₂ h₂ ↦ Subtype.ext (hsub ⟨D₁.2, h₁⟩ ⟨D₂.2, h₂⟩)
    refine ⟨f ⁻¹' U_Y, hcont.continuousAt hU_Y,
      (hSD.finite.sigma fun _ _ ↦ finite_univ).subset ?_⟩
    rintro ⟨D, _⟩ ⟨w, ⟨hwD, -⟩, hwU⟩; exact ⟨⟨f w, hwU, hwD⟩, mem_univ _⟩
  refine ⟨fun k ↦ range (Φ k), fun k ↦ locallyFinite_subtype_range (hΦ_lf k),
    fun k _ ⟨⟨D, _⟩, hC⟩ ↦ hC ▸ ((h𝒟_cl k D.1 D.2).preimage hcont).inter isClosed_closure,
    fun k _ ⟨⟨D, x⟩, hC⟩ ↦ ⟨Vₓ x.1, hVₓ_mem x.1, hC ▸ fun z ⟨hzD, hzcl⟩ ↦ ?_⟩, fun z ↦ ?_⟩
  · exact (preimage_fiberOpen_subset f _ (mem_iInter₂.mp (hyD k D hzD).1 x.1 x.2)).resolve_right
      (disjoint_left.mp ((hAB (yD k D) x.1).closure_left (hBo (yD k D) x.1)) hzcl)
  · obtain ⟨k, D, hD, hfzD⟩ := h𝒟_cov (f z)
    obtain ⟨x, hxI, hzA⟩ :=
      mem_iUnion₂.mp (preimage_fiberOpen_subset f _ (hyD k ⟨D, hD⟩ hfzD).2)
    exact ⟨k, Φ k ⟨⟨D, hD⟩, ⟨x, hxI⟩⟩, mem_range_self _, hfzD, subset_closure hzA⟩

private lemma locallyFinite_iInter_fin {X : Type*} [TopologicalSpace X] {N : ℕ}
    {ι : Fin (N + 1) → Type*} {F : ∀ i : Fin (N + 1), ι i → Set X}
    (hF : ∀ i, LocallyFinite (F i)) :
    LocallyFinite (fun c : (∀ i : Fin (N + 1), ι i) ↦ ⋂ i : Fin (N + 1), F i (c i)) := fun z ↦ by
  choose U hU_nhds hU_fin using fun i : Fin (N + 1) ↦ hF i z
  exact ⟨⋂ i : Fin (N + 1), U i, iInter_mem.mpr hU_nhds, (Finite.pi' hU_fin).subset
    fun c ⟨w, hwF, hwU⟩ i ↦ ⟨w, mem_iInter.mp hwF i, mem_iInter.mp hwU i⟩⟩

private lemma exists_locallyFinite_closed_fiber_sep_of_isProperMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hdiag : HasGDeltaDiagonal X) (hY : IsSemiStratifiable Y) :
    ∃ 𝒜 : ℕ → Set (Set X), (∀ n, LocallyFinite (fun C : 𝒜 n ↦ (C : Set X))) ∧
      (∀ n, ∀ C ∈ 𝒜 n, IsClosed C) ∧
      ∀ ⦃U : Set X⦄, IsOpen U → ∀ x ∈ U, ∃ n : ℕ, ∃ C ∈ 𝒜 n, x ∈ C ∧ f x ∈ (f '' (C \ U))ᶜ := by
  obtain ⟨_, _, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  obtain ⟨𝒱, h𝒱_cov, h𝒱_st⟩ := hasGDeltaDiagonal_iff_exists_isGDeltaDiagonalSequence.mp hdiag
  choose 𝒞 h𝒞_lf h𝒞_cl h𝒞_ref h𝒞_cov using
    fun i : ℕ ↦ exists_sigmaLocallyFinite_closed_refinement_of_isProperMap hf hY (h𝒱_cov i)
  let J := Σ N : ℕ, (Fin (N + 1) → ℕ)
  have : Nonempty J := ⟨⟨0, fun _ ↦ 0⟩⟩
  obtain ⟨e, he_surj⟩ := exists_surjective_nat J
  let Ψ : ∀ j : J, (∀ i : Fin (j.1 + 1), 𝒞 i.1 (j.2 i)) → Set X :=
    fun j c ↦ ⋂ i : Fin (j.1 + 1), (c i : Set X)
  refine ⟨fun n ↦ range (Ψ (e n)),
    fun n ↦ locallyFinite_subtype_range (locallyFinite_iInter_fin fun i ↦ h𝒞_lf i.1 ((e n).2 i)),
    fun n _ ⟨c, hC⟩ ↦ hC ▸ isClosed_iInter fun i ↦ h𝒞_cl i.1 ((e n).2 i) (c i).1 (c i).2,
    fun {U} hU x hxU ↦ ?_⟩
  choose κ C₀ hC₀_mem hxC₀ using fun i : ℕ ↦ h𝒞_cov i x
  have hinter_sub : (⋂ i : ℕ, C₀ i) ⊆ {x} := h𝒱_st x ▸ iInter_mono fun i z hz ↦
    let ⟨V, hV, hCV⟩ := h𝒞_ref i (κ i) (C₀ i) (hC₀_mem i); ⟨V, ⟨hV, hCV (hxC₀ i)⟩, hCV hz⟩
  obtain ⟨s, hs_cov⟩ := ((hfib (f x)).diff hU).elim_finite_subcover (fun i ↦ (C₀ i)ᶜ)
    (fun i ↦ (h𝒞_cl i (κ i) (C₀ i) (hC₀_mem i)).isOpen_compl) fun z hz ↦ by
      rw [← compl_iInter]; exact fun hzi ↦ hz.2 (mem_singleton_iff.mp (hinter_sub hzi) ▸ hxU)
  let j : J := ⟨s.sup id, fun i ↦ κ i.1⟩
  let c : ∀ i : Fin (j.1 + 1), 𝒞 i.1 (j.2 i) := fun i ↦ ⟨C₀ i.1, hC₀_mem i.1⟩
  obtain ⟨n, hn⟩ := he_surj j
  refine ⟨n, Ψ j c, by dsimp only; rw [hn]; exact mem_range_self c,
    mem_iInter.mpr fun i ↦ hxC₀ i.1, fun ⟨z, ⟨hzΨ, hzU⟩, hfz⟩ ↦ ?_⟩
  obtain ⟨i, his, hzi⟩ := mem_iUnion₂.mp (hs_cov ⟨hfz, hzU⟩)
  exact hzi (mem_iInter.mp hzΨ ⟨i, Nat.lt_succ_of_le (Finset.le_sup (f := id) his)⟩)

private def pullbackStrataAux {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hclosed : IsClosedMap f) {ι : ℕ → Type*} (F : ∀ n, ι n → Set X)
    (hFcl : ∀ n c, IsClosed (F n c)) (T : ℕ → {W : Set Y // IsOpen W} → Set Y)
    (p : ℕ × ℕ) (U : {U : Set X // IsOpen U}) : Set X :=
  ⋃ c : ι p.1, F p.1 c ∩ f ⁻¹' T p.2
    ⟨(f '' (F p.1 c \ U.1))ᶜ, (hclosed _ ((hFcl p.1 c).sdiff U.2)).isOpen_compl⟩

private def pullbackStrata {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hclosed : IsClosedMap f) {ι : ℕ → Type*} (F : ∀ n, ι n → Set X)
    (hFcl : ∀ n c, IsClosed (F n c)) (T : ℕ → {W : Set Y // IsOpen W} → Set Y)
    (k : ℕ) (U : {U : Set X // IsOpen U}) : Set X :=
  pullbackStrataAux hclosed F hFcl T k.unpair U

private lemma pullbackStrata_props {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hcont : Continuous f) (hclosed : IsClosedMap f) {ι : ℕ → Type*}
    {F : ∀ n, ι n → Set X} (hFlf : ∀ n, LocallyFinite (F n)) (hFcl : ∀ n c, IsClosed (F n c))
    {T : ℕ → {W : Set Y // IsOpen W} → Set Y} (hT : IsSemistratification T) :
    (∀ k U, IsClosed (pullbackStrata hclosed F hFcl T k U)) ∧
    (∀ k U, pullbackStrata hclosed F hFcl T k U ⊆ U.1) ∧
    (∀ (k : ℕ) (U₁ U₂ : {U : Set X // IsOpen U}), U₁.1 ⊆ U₂.1 →
      pullbackStrata hclosed F hFcl T k U₁ ⊆ pullbackStrata hclosed F hFcl T k U₂) :=
  ⟨fun k _ ↦ ((hFlf k.unpair.1).subset fun _ ↦ inter_subset_left).isClosed_iUnion fun c ↦
      (hFcl k.unpair.1 c).inter ((hT.isClosed _ _).preimage hcont),
    fun _ _ ↦ iUnion_subset fun _ z ⟨hzC, hzT⟩ ↦
      by_contra fun hzU ↦ hT.subset _ _ hzT ⟨z, ⟨hzC, hzU⟩, rfl⟩,
    fun _ _ _ hU ↦ iUnion_mono fun _ ↦ inter_subset_inter_right _ (preimage_mono
      (hT.mono_set _ (compl_subset_compl.mpr (image_mono (sdiff_subset_sdiff_right hU)))))⟩

/-- **Creede--Borges proper pullback for semi-stratifiable spaces**: if $X$ is Hausdorff with a
$G_\delta$-diagonal, $Y$ is semi-stratifiable, and $f : X \to Y$ is proper, then $X$ is
semi-stratifiable. -/
theorem IsSemiStratifiable.of_isProperMap_hasGDeltaDiagonal {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hdiag : HasGDeltaDiagonal X) (hY : IsSemiStratifiable Y) : IsSemiStratifiable X := by
  obtain ⟨hcont, hclosed, _⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  obtain ⟨𝒜, h𝒜_lf, h𝒜_cl, h𝒜_sep⟩ :=
    exists_locallyFinite_closed_fiber_sep_of_isProperMap hf hdiag hY
  rcases hY with ⟨T, hT⟩
  have hFcl : ∀ n (C : 𝒜 n), IsClosed C.1 := fun n C ↦ h𝒜_cl n C.1 C.2
  obtain ⟨hcl, hsub, hmono⟩ := pullbackStrata_props hcont hclosed h𝒜_lf hFcl hT
  refine ⟨pullbackStrata hclosed (fun n (C : 𝒜 n) ↦ C.1) hFcl T, hcl,
    fun U ↦ Subset.antisymm (fun x hxU ↦ ?_) (iUnion_subset fun k ↦ hsub k U), hmono⟩
  obtain ⟨n, C, hC, hxC, hfx⟩ := h𝒜_sep U.2 x hxU
  obtain ⟨m, hm⟩ := hT.exists_mem
    (U := ⟨(f '' (C \ U.1))ᶜ, (hclosed _ ((h𝒜_cl n C hC).sdiff U.2)).isOpen_compl⟩) hfx
  refine mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩
  dsimp only [pullbackStrata]; rw [Nat.unpair_pair]
  exact mem_iUnion.mpr ⟨⟨C, hC⟩, hxC, hm⟩

/-- **Okuyama proper pullback for $\sigma$-spaces**: if $X$ is Hausdorff with a
$G_\delta$-diagonal, $Y$ is a $\sigma$-space, and $f : X \to Y$ is proper, then $X$ is a
$\sigma$-space. -/
theorem IsSigmaSpace.of_isProperMap_hasGDeltaDiagonal {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hdiag : HasGDeltaDiagonal X) (hY : IsSigmaSpace Y) : IsSigmaSpace X := by
  obtain ⟨hcont, hclosed, _⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  obtain ⟨𝒜, h𝒜_lf, h𝒜_cl, h𝒜_sep⟩ :=
    exists_locallyFinite_closed_fiber_sep_of_isProperMap hf hdiag hY.isSemiStratifiable
  rcases hY with ⟨ℱ, hℱ_net, hℱ_slf, hℱ_cl⟩
  obtain ⟨F_Y, hFY_eq, hFY_lf⟩ := isSigmaLocallyFiniteCollection_iff.mp hℱ_slf
  let Ξ : ∀ p : ℕ × ℕ, (𝒜 p.1 × F_Y p.2) → Set X := fun p q ↦ q.1.1 ∩ f ⁻¹' q.2.1
  have hΞ_lf : ∀ p : ℕ × ℕ, LocallyFinite (Ξ p) := fun p z ↦ by
    obtain ⟨U₁, hU₁, hfin₁⟩ := h𝒜_lf p.1 z
    obtain ⟨U₂, hU₂, hfin₂⟩ := ((hFY_lf p.2).2.preimage_continuous hcont) z
    refine ⟨U₁ ∩ U₂, inter_mem hU₁ hU₂, (hfin₁.prod hfin₂).subset ?_⟩
    rintro ⟨_, _⟩ ⟨w, ⟨hwC, hwD⟩, hw₁, hw₂⟩; exact ⟨⟨w, hwC, hw₁⟩, ⟨w, hwD, hw₂⟩⟩
  let G : ℕ → Set (Set X) := fun k ↦ range (Ξ k.unpair)
  refine ⟨⋃ k : ℕ, G k, isTopologicalNetwork_iff.mpr fun U hU x hxU ↦ ?_,
    isSigmaLocallyFiniteCollection_iff.mpr ⟨G, rfl, fun k ↦
      ⟨subset_iUnion G k, locallyFinite_subtype_range (hΞ_lf k.unpair)⟩⟩,
    fun _ ⟨_, ⟨k, rfl⟩, ⟨⟨C, D⟩, hCD⟩⟩ ↦ hCD ▸ (h𝒜_cl k.unpair.1 C.1 C.2).inter
      ((hℱ_cl D.1 ((hFY_lf k.unpair.2).1 D.2)).preimage hcont)⟩
  obtain ⟨n, C, hC, hxC, hfx⟩ := h𝒜_sep hU x hxU
  obtain ⟨D, hDℱ, hfxD, hDO⟩ :=
    hℱ_net.exists_mem_subset (hclosed _ ((h𝒜_cl n C hC).sdiff hU)).isOpen_compl hfx
  obtain ⟨m, hm⟩ := mem_iUnion.mp (hFY_eq.symm ▸ hDℱ)
  refine ⟨C ∩ f ⁻¹' D, mem_iUnion.mpr ⟨Nat.pair n m, ?_⟩, ⟨hxC, hfxD⟩,
    fun z ⟨hzC, hfzD⟩ ↦ by_contra fun hzU ↦ hDO hfzD ⟨z, ⟨hzC, hzU⟩, rfl⟩⟩
  dsimp only [G]; rw [Nat.unpair_pair]; exact ⟨(⟨C, hC⟩, ⟨D, hm⟩), rfl⟩

private lemma regularSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [RegularSpace Y] {f : X → Y} (hf : IsProperMap f) :
    RegularSpace X := by
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  refine RegularSpace.of_hasBasis (ι := fun _ ↦ {C : Set X // IsClosed C})
    (p := fun a C ↦ C.1 ∈ 𝓝 a) (s := fun _ C ↦ C.1)
    (fun x ↦ ⟨fun M ↦ ⟨fun hM ↦ ?_, fun ⟨C, hC, hCM⟩ ↦ mem_of_superset hC hCM⟩⟩)
    (fun _ C _ ↦ C.2)
  obtain ⟨U, hUM, hUo, hxU⟩ := mem_nhds_iff.mp hM
  obtain ⟨B, V₁, hBo, hV₁o, hKB, hxV₁, hBV₁⟩ :=
    ((hfib (f x)).diff hUo).separation_of_notMem (fun h ↦ h.2 hxU)
  have hfx_W : f x ∈ fiberOpen f (U ∪ B) := mem_fiberOpen_iff.mpr fun z hz ↦ by
    by_cases hzU : z ∈ U; exacts [Or.inl hzU, Or.inr (hKB ⟨hz, hzU⟩)]
  obtain ⟨W₁, ⟨hW₁_nhds, hW₁_cl⟩, hW₁W⟩ := (closed_nhds_basis (f x)).mem_iff.mp
    ((isOpen_fiberOpen hclosed (hUo.union hBo)).mem_nhds hfx_W)
  refine ⟨⟨closure (V₁ ∩ f ⁻¹' W₁), isClosed_closure⟩,
    mem_of_superset (inter_mem (hV₁o.mem_nhds hxV₁) (hcont.continuousAt hW₁_nhds)) subset_closure,
    Subset.trans (fun z hz ↦ ?_) hUM⟩
  have hzW₁ := (hW₁_cl.preimage hcont).closure_subset_iff.mpr inter_subset_right hz
  exact (preimage_fiberOpen_subset f (U ∪ B) (hW₁W hzW₁)).resolve_right
    (disjoint_left.mp (hBV₁.symm.closure_left hBo) (closure_mono inter_subset_left hz))

private lemma paracompactSpace_of_isProperMap {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [RegularSpace X] [ParacompactSpace Y] {f : X → Y}
    (hf : IsProperMap f) : ParacompactSpace X := by
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  rw [paracompactSpace_iff_locallyFinite_refinement]
  intro α U hUo hUcov
  let W : Finset α → Set Y := fun I ↦ fiberOpen f (⋃ a ∈ I, U a)
  have hWcov : (⋃ I : Finset α, W I) = univ := eq_univ_of_forall fun y ↦
    let ⟨I, hI⟩ := (hfib y).elim_finite_subcover U hUo (hUcov ▸ subset_univ _)
    mem_iUnion.mpr ⟨I, mem_fiberOpen_iff.mpr hI⟩
  obtain ⟨R, _, hRcov, hRlf, hRW⟩ := precise_refinement W
    (fun _ ↦ isOpen_fiberOpen hclosed (isOpen_biUnion fun a _ ↦ hUo a)) hWcov
  refine ⟨Σ I : Finset α, ↥I, fun b ↦ f ⁻¹' R b.1 ∩ U b.2.1, eq_univ_of_forall fun x ↦ ?_,
    fun x ↦ ?_, fun b ↦ ⟨b.2.1, inter_subset_right⟩⟩
  · obtain ⟨I, hxR⟩ := mem_iUnion.mp (hRcov ▸ mem_univ (f x))
    obtain ⟨a, haI, hxa⟩ := mem_iUnion₂.mp (preimage_fiberOpen_subset f _ (hRW I hxR))
    exact mem_iUnion.mpr ⟨⟨I, ⟨a, haI⟩⟩, hxR, hxa⟩
  · obtain ⟨O, hO, hOfin⟩ := hRlf (f x)
    refine ⟨f ⁻¹' O, hcont.continuousAt hO, (hOfin.sigma fun _ _ ↦ finite_univ).subset ?_⟩
    rintro ⟨I, _⟩ ⟨z, ⟨hzR, -⟩, hzO⟩; exact ⟨⟨f z, hzR, hzO⟩, mem_univ _⟩

/-- **Borges proper pullback for stratifiable spaces**: if $X$ is Hausdorff with a
$G_\delta$-diagonal, $Y$ is stratifiable, and $f : X \to Y$ is proper, then $X$ is
stratifiable. -/
theorem IsStratifiable.of_isProperMap_hasGDeltaDiagonal {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hdiag : HasGDeltaDiagonal X) (hY : IsStratifiable Y) : IsStratifiable X := by
  have : RegularSpace Y := hY.regularSpace; have : ParacompactSpace Y := hY.paracompactSpace
  have : RegularSpace X := regularSpace_of_isProperMap hf
  have : ParacompactSpace X := paracompactSpace_of_isProperMap hf
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  obtain ⟨𝒱, h𝒱_cov, h𝒱_st⟩ := hasGDeltaDiagonal_iff_exists_isGDeltaDiagonalSequence.mp hdiag
  rcases hY with ⟨T, hT⟩
  let M : ℕ → Type _ := fun i ↦ {W : Set X // IsOpen W ∧ ∃ V ∈ 𝒱 i, closure W ⊆ V}
  have hM_cov : ∀ i : ℕ, (⋃ w : M i, w.1) = univ := fun i ↦ eq_univ_of_forall fun x ↦ by
    obtain ⟨V, hV, hxV⟩ := (h𝒱_cov i).exists_mem x
    obtain ⟨C, ⟨hC_nhds, hC_cl⟩, hCV⟩ :=
      (closed_nhds_basis x).mem_iff.mp (((h𝒱_cov i).isOpen hV).mem_nhds hxV)
    obtain ⟨W, hWC, hWo, hxW⟩ := mem_nhds_iff.mp hC_nhds
    exact mem_iUnion.mpr ⟨⟨W, hWo, V, hV,
      (closure_mono hWC).trans (hC_cl.closure_eq.subset.trans hCV)⟩, hxW⟩
  choose P hPo hPcov hPlf hPM using
    fun i : ℕ ↦ precise_refinement (fun w : M i ↦ w.1) (fun w ↦ w.2.1) (hM_cov i)
  let Idx : ℕ → Type _ := fun n ↦ ∀ i : Fin (n + 1), M i.1
  let Q : ∀ n : ℕ, Idx n → Set X := fun n c ↦ ⋂ i : Fin (n + 1), P i.1 (c i)
  have hQo : ∀ n c, IsOpen (Q n c) := fun n c ↦ isOpen_iInter_of_finite fun i ↦ hPo i.1 (c i)
  have hQcov : ∀ n, (⋃ c : Idx n, Q n c) = univ := fun n ↦ eq_univ_of_forall fun x ↦ by
    choose c hc using fun i : Fin (n + 1) ↦ mem_iUnion.mp (hPcov i.1 ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨c, mem_iInter.mpr hc⟩
  have hQ_cl_lf : ∀ n, LocallyFinite (fun c : Idx n ↦ closure (Q n c)) :=
    fun n ↦ (locallyFinite_iInter_fin fun i ↦ hPlf i.1).closure
  let Cstar : ℕ → X → Set X :=
    fun n x ↦ ⋃ c : {c : Idx n // x ∈ closure (Q n c)}, closure (Q n c.1)
  have hCstar_cl : ∀ n x, IsClosed (Cstar n x) := fun n _ ↦
    ((hQ_cl_lf n).comp_injective Subtype.val_injective).isClosed_iUnion fun _ ↦ isClosed_closure
  have hCstar_anti : ∀ x, Antitone (fun n ↦ Cstar n x) := fun x ↦
    antitone_nat_of_succ_le fun n z hz ↦ by
      obtain ⟨⟨c, hxc⟩, hzc⟩ := mem_iUnion.mp hz
      have hsub : closure (Q (n + 1) c) ⊆ closure (Q n fun i ↦ c i.castSucc) :=
        closure_mono (iInter_mono' fun i ↦ ⟨i.castSucc, Subset.rfl⟩)
      exact mem_iUnion.mpr ⟨⟨fun i ↦ c i.castSucc, hsub hxc⟩, hsub hzc⟩
  have hCstar_inter : ∀ x : X, (⋂ n : ℕ, Cstar n x) ⊆ {x} := fun x z hz ↦ by
    rw [h𝒱_st x]; refine mem_iInter.mpr fun n ↦ ?_
    obtain ⟨⟨c, hxc⟩, hzc⟩ := mem_iUnion.mp (mem_iInter.mp hz n)
    obtain ⟨V, hV, hclV⟩ := (c (Fin.last n)).2.2
    have hsubV : closure (Q n c) ⊆ V :=
      (closure_mono ((iInter_subset _ (Fin.last n)).trans (hPM n (c (Fin.last n))))).trans hclV
    exact ⟨V, ⟨hV, hsubV hxc⟩, hsubV hzc⟩
  have hFcl : ∀ n (c : Idx n), IsClosed (closure (Q n c)) := fun _ _ ↦ isClosed_closure
  obtain ⟨hcl, hsub, hmono⟩ :=
    pullbackStrata_props hcont hclosed hQ_cl_lf hFcl hT.isSemistratification
  refine ⟨pullbackStrata hclosed (fun n c ↦ closure (Q n c)) hFcl T,
    isStratification_of_closed_subset_interior hcl hsub hmono fun U x hxU ↦ ?_⟩
  obtain ⟨s, hs_cov⟩ := ((hfib (f x)).diff U.2).elim_finite_subcover (fun n ↦ (Cstar n x)ᶜ)
    (fun n ↦ (hCstar_cl n x).isOpen_compl) fun z hz ↦ by
      rw [← compl_iInter]; exact fun hzi ↦ hz.2 (mem_singleton_iff.mp (hCstar_inter x hzi) ▸ hxU)
  let n : ℕ := s.sup id
  obtain ⟨c, hxc⟩ := mem_iUnion.mp (hQcov n ▸ mem_univ x)
  have hfx_O : f x ∈ (f '' (closure (Q n c) \ U.1))ᶜ := fun ⟨z, ⟨hzc, hzU⟩, hfz⟩ ↦
    let ⟨j, hjs, hzj⟩ := mem_iUnion₂.mp (hs_cov ⟨hfz, hzU⟩)
    hzj (hCstar_anti x (Finset.le_sup (f := id) hjs)
      (mem_iUnion.mpr ⟨⟨c, subset_closure hxc⟩, hzc⟩))
  obtain ⟨m, hm⟩ := hT.exists_mem_interior
    (U := ⟨(f '' (closure (Q n c) \ U.1))ᶜ, (hclosed _ (isClosed_closure.sdiff U.2)).isOpen_compl⟩)
    hfx_O
  refine mem_iUnion.mpr ⟨Nat.pair n m, mem_interior.mpr
    ⟨Q n c ∩ f ⁻¹' interior (T m ⟨(f '' (closure (Q n c) \ U.1))ᶜ,
      (hclosed _ (isClosed_closure.sdiff U.2)).isOpen_compl⟩),
      fun z ⟨hzQ, hzT⟩ ↦ ?_, (hQo n c).inter (isOpen_interior.preimage hcont), hxc, hm⟩⟩
  dsimp only [pullbackStrata]; rw [Nat.unpair_pair]
  exact mem_iUnion.mpr ⟨c, subset_closure hzQ, preimage_mono interior_subset hzT⟩

end ProperPullbacks

section LinKSemiStratifiable

open Filter Set Topology

private lemma tendsto_of_mem_compl_kSemistratification {Z : Type*} [TopologicalSpace Z] [T1Space Z]
    {T : ℕ → {W : Set Z // IsOpen W} → Set Z} (hT : IsKSemistratification T)
    (hmono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ W, T n₁ W ⊆ T n₂ W)
    {a b : ℕ → Z} {r : Z} (hab : ∀ n, a n ∈ (T n ⟨{b n}ᶜ, isOpen_compl_singleton⟩)ᶜ)
    (ha : Tendsto a atTop (𝓝 r)) : Tendsto b atTop (𝓝 r) := by
  rw [tendsto_atTop_nhds]; intro W hrW hWo
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (ha.eventually (hWo.mem_nhds hrW))
  let a' : ℕ → Z := fun k ↦ a (k + N₀)
  obtain ⟨N₁, hN₁⟩ := hT.exists_subset_of_isCompact ⟨W, hWo⟩
    (ha.comp (tendsto_add_atTop_nat N₀)).isCompact_insert_range
    (by rintro q (rfl | ⟨k, rfl⟩); exacts [hrW, hN₀ _ (Nat.le_add_left N₀ k)])
  refine ⟨max N₀ N₁, fun n hn ↦ by_contra fun hbnW ↦ ?_⟩
  have han : a n ∈ insert r (range a') :=
    Or.inr ⟨n - N₀, by dsimp [a']; congr 1; have := le_of_max_le_left hn; omega⟩
  exact hab n (hT.isSemistratification.mono_set n (U := ⟨W, hWo⟩)
    (V := ⟨{b n}ᶜ, isOpen_compl_singleton⟩) (fun _ hz hzb ↦ hbnW (hzb ▸ hz))
    (hmono (le_of_max_le_right hn) ⟨W, hWo⟩ (hN₁ han)))

/-- Every Hausdorff $k$-semistratifiable space admits a $KG$-sequence of open covers. -/
theorem IsKSemiStratifiable.exists_isKGSequence {X : Type*} [TopologicalSpace X] [T2Space X]
    (hX : IsKSemiStratifiable X) : ∃ 𝒱 : ℕ → Set (Set X), IsKGSequence 𝒱 := by
  rcases hX with ⟨S₀, hS₀⟩
  let S : ℕ → {U : Set X // IsOpen U} → Set X := fun n U ↦ ⋃ k ≤ n, S₀ k U
  have hS : IsKSemistratification S := isKSemistratification_biUnion_le hS₀
  have hS_mono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ U, S n₁ U ⊆ S n₂ U :=
    fun _ _ hmn U ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, Subset.rfl⟩
  let g : ℕ → X → Set X := fun n z ↦ (S n ⟨{z}ᶜ, isOpen_compl_singleton⟩)ᶜ
  refine ⟨fun n ↦ range (g n), fun n ↦ ⟨fun _ ⟨z, hz⟩ ↦
      hz ▸ (hS.isSemistratification.isClosed n _).isOpen_compl, eq_univ_of_forall fun z ↦
      mem_sUnion.mpr ⟨g n z, mem_range_self z,
        fun hz ↦ hS.isSemistratification.subset n _ hz rfl⟩⟩, fun u v p q huv hu hv ↦ ?_⟩
  have hz_ex : ∀ n, ∃ z : X, v n ∈ g n z ∧ u n ∈ g n z := fun n ↦ by
    obtain ⟨_, ⟨⟨z, rfl⟩, hvz⟩, huz⟩ := mem_sUnion.mp (huv n); exact ⟨z, hvz, huz⟩
  choose z hvz huz using hz_ex
  exact tendsto_nhds_unique (tendsto_of_mem_compl_kSemistratification hS hS_mono huz hu)
    (tendsto_of_mem_compl_kSemistratification hS hS_mono hvz hv)

private lemma isProperMap_rangeFactorization {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X → Y} (hf : IsProperMap f) :
    IsProperMap (rangeFactorization f) := by
  obtain ⟨hcont, hclosed, hfib⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf
  refine isProperMap_iff_isClosedMap_and_compact_fibers.mpr
    ⟨hcont.rangeFactorization, fun C hC ↦ isClosed_induced_iff.mpr ⟨f '' C, hclosed C hC, ?_⟩,
      fun y ↦ ?_⟩
  · ext ⟨_, x, rfl⟩; simp [rangeFactorization, Subtype.ext_iff]
  · convert hfib y.1 using 1; ext x; simp [Subtype.ext_iff]

private lemma isSeqCompact_of_isCompact_hasGDeltaDiagonal {X : Type*} [TopologicalSpace X]
    [T2Space X] (hdiag : HasGDeltaDiagonal X) {K : Set X} (hK : IsCompact K) :
    IsSeqCompact K := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : MetrizableSpace K := metrizableSpace_of_hasGDeltaDiagonal
    (hdiag.of_continuous_injective continuous_subtype_val Subtype.val_injective)
  have : SeqCompactSpace K := compactSpace_iff_seqCompactSpace.mp inferInstance
  exact isSeqCompact_iff_seqCompactSpace.mpr inferInstance

/-- **Lin's proper pullback for $k$-semistratifiable spaces**: if $X$ is Hausdorff and admits a
$KG$-sequence, $Y$ is $k$-semistratifiable, and $f : X \to Y$ is proper, then $X$ is
$k$-semistratifiable. -/
theorem IsKSemiStratifiable.of_isProperMap_isKGSequence {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    {𝒱 : ℕ → Set (Set X)} (h𝒱 : IsKGSequence 𝒱) (hY : IsKSemiStratifiable Y) :
    IsKSemiStratifiable X := by
  let Y' := range f; let f' : X → Y' := rangeFactorization f
  have hf' : IsProperMap f' := isProperMap_rangeFactorization hf
  obtain ⟨hcont', hclosed', _⟩ := isProperMap_iff_isClosedMap_and_compact_fibers.mp hf'
  have : T1Space Y' := ⟨by
    rintro ⟨_, x, rfl⟩
    exact (image_singleton (f := f') (a := x)) ▸ hclosed' {x} isClosed_singleton⟩
  obtain ⟨T₀, hT₀⟩ := hY.subtype (range f)
  let T : ℕ → {W : Set Y' // IsOpen W} → Set Y' := fun n W ↦ ⋃ k ≤ n, T₀ k W
  have hT : IsKSemistratification T := isKSemistratification_biUnion_le hT₀
  have hT_mono : ∀ ⦃n₁ n₂ : ℕ⦄, n₁ ≤ n₂ → ∀ W, T n₁ W ⊆ T n₂ W :=
    fun _ _ hmn W ↦ iUnion₂_mono' fun k hk ↦ ⟨k, hk.trans hmn, Subset.rfl⟩
  let h : ℕ → Y' → Set Y' := fun n q ↦ (T n ⟨{q}ᶜ, isOpen_compl_singleton⟩)ᶜ
  let 𝒱' : ℕ → Set (Set X) :=
    fun n ↦ {W : Set X | ∃ c : Fin (n + 1) → Set X, (∀ i, c i ∈ 𝒱 i.1) ∧ W = ⋂ i, c i}
  have h𝒱'_cov : ∀ n, (𝒱' n).IsOpenCover := fun n ↦
    ⟨fun _ ⟨c, hc, hW⟩ ↦ hW ▸ isOpen_iInter_of_finite fun i ↦ (h𝒱.1 i.1).isOpen (hc i),
      eq_univ_of_forall fun x ↦ by
        choose c hc_mem hc_x using fun i : Fin (n + 1) ↦ (h𝒱.1 i.1).exists_mem x
        exact mem_sUnion.mpr ⟨⋂ i, c i, ⟨c, hc_mem, rfl⟩, mem_iInter.mpr hc_x⟩⟩
  have h𝒱'_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ y : X,
      ⋃₀ {W ∈ 𝒱' n | y ∈ W} ⊆ ⋃₀ {W ∈ 𝒱' m | y ∈ W} := fun m n hmn y x hx ↦ by
    obtain ⟨_, ⟨⟨c, hc, rfl⟩, hy⟩, hx⟩ := mem_sUnion.mp hx
    let ι : Fin (m + 1) → Fin (n + 1) :=
      fun i ↦ ⟨i.1, Nat.lt_succ_of_le (Nat.le_of_lt_succ i.2 |>.trans hmn)⟩
    exact ⟨⋂ i, c (ι i), ⟨⟨fun i ↦ c (ι i), fun i ↦ hc (ι i), rfl⟩,
      mem_iInter.mpr fun i ↦ mem_iInter.mp hy (ι i)⟩,
      mem_iInter.mpr fun i ↦ mem_iInter.mp hx (ι i)⟩
  have h𝒱'_sub : ∀ n (y : X), ⋃₀ {W ∈ 𝒱' n | y ∈ W} ⊆ ⋃₀ {V ∈ 𝒱 n | y ∈ V} := fun n y x hx ↦ by
    obtain ⟨_, ⟨⟨c, hc, rfl⟩, hy⟩, hx⟩ := mem_sUnion.mp hx
    exact ⟨c (Fin.last n), ⟨hc (Fin.last n), mem_iInter.mp hy (Fin.last n)⟩,
      mem_iInter.mp hx (Fin.last n)⟩
  let g : ℕ → X → Set X := fun n y ↦ f' ⁻¹' h n (f' y) ∩ ⋃₀ {W ∈ 𝒱' n | y ∈ W}
  have hg_open : ∀ n y, IsOpen (g n y) := fun n y ↦
    (((hT.isSemistratification.isClosed n _).isOpen_compl).preimage hcont').inter
      (isOpen_sUnion fun _ hW ↦ (h𝒱'_cov n).isOpen hW.1)
  have hg_self : ∀ n y, y ∈ g n y := fun n y ↦
    let ⟨W, hW, hyW⟩ := (h𝒱'_cov n).exists_mem y
    ⟨fun hq ↦ hT.isSemistratification.subset n _ hq rfl, W, ⟨hW, hyW⟩, hyW⟩
  have hg_anti : ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ y, g n y ⊆ g m y := fun _ _ hmn y ↦
    inter_subset_inter (preimage_mono (compl_subset_compl.mpr (hT_mono hmn _))) (h𝒱'_anti hmn y)
  have hg_conv : ∀ {u v : ℕ → X} {p : X},
      (∀ n, u n ∈ g n (v n)) → Tendsto u atTop (𝓝 p) → Tendsto v atTop (𝓝 p) := by
    intro u v p huv hu
    have hfv : Tendsto (f' ∘ v) atTop (𝓝 (f' p)) := tendsto_of_mem_compl_kSemistratification
      hT hT_mono (fun n ↦ (huv n).1) (hcont'.continuousAt.tendsto.comp hu)
    rw [tendsto_atTop_nhds]; intro O hpO hOo; by_contra hnot
    obtain ⟨φ, hφ_mono, hφ_not⟩ := extraction_of_frequently_atTop (P := fun n ↦ v n ∉ O)
      (frequently_atTop.mpr fun N ↦ by push Not at hnot; exact hnot N)
    have hM_seq : IsSeqCompact (f' ⁻¹' insert (f' p) (range fun k ↦ f' (v (φ k)))) :=
      isSeqCompact_of_isCompact_hasGDeltaDiagonal h𝒱.hasGDeltaDiagonal
        (hf'.isCompact_preimage (hfv.comp hφ_mono.tendsto_atTop).isCompact_insert_range)
    obtain ⟨q, -, ψ, hψ_mono, hv_sub⟩ := hM_seq (x := fun k ↦ v (φ k)) fun k ↦ Or.inr ⟨k, rfl⟩
    have hqO : q ∈ Oᶜ :=
      hOo.isClosed_compl.mem_of_tendsto hv_sub (Eventually.of_forall fun r ↦ hφ_not (ψ r))
    have heq : p = q := h𝒱.2 (u := fun r ↦ u (φ (ψ r))) (v := fun r ↦ v (φ (ψ r)))
      (fun r ↦ h𝒱'_sub r _ (h𝒱'_anti ((hφ_mono.comp hψ_mono).id_le r) _ (huv (φ (ψ r))).2))
      (hu.comp (hφ_mono.comp hψ_mono).tendsto_atTop) hv_sub
    exact hqO (heq ▸ hpO)
  let S_X : ℕ → {U : Set X // IsOpen U} → Set X := fun n U ↦ (⋃ y ∈ (U : Set X)ᶜ, g n y)ᶜ
  refine ⟨S_X, ⟨fun n _ ↦ (isOpen_biUnion fun y _ ↦ hg_open n y).isClosed_compl,
    fun U ↦ Subset.antisymm (fun x hxU ↦ by_contra fun hx_not ↦ ?_)
      (iUnion_subset fun n x hx ↦ by_contra fun hxU ↦ hx (mem_biUnion hxU (hg_self n x))),
    fun _ _ _ hU ↦ compl_subset_compl.mpr
      (biUnion_mono (compl_subset_compl.mpr hU) fun _ _ ↦ Subset.rfl)⟩,
    fun K U hK hKU ↦ by_contra fun hnot ↦ ?_⟩
  · have hex : ∀ n, ∃ v ∈ (U : Set X)ᶜ, x ∈ g n v := fun n ↦ by
      have h := (not_exists.mp (hx_not ∘ mem_iUnion.mpr)) n
      simpa only [S_X, mem_compl_iff, mem_iUnion, exists_prop, not_not] using h
    choose v hv_mem hv_g using hex
    exact U.2.isClosed_compl.mem_of_tendsto (hg_conv hv_g tendsto_const_nhds)
      (Eventually.of_forall hv_mem) hxU
  · push Not at hnot
    have hex : ∀ n, ∃ u ∈ K, ∃ v ∈ (U : Set X)ᶜ, u ∈ g n v := fun n ↦ by
      obtain ⟨u, huK, huS⟩ := not_subset.mp (hnot n)
      simp only [S_X, mem_compl_iff, mem_iUnion, exists_prop, not_not] at huS
      exact ⟨u, huK, huS⟩
    choose u huK v hvU huv using hex
    obtain ⟨p, hpK, φ, hφ_mono, hu_sub⟩ :=
      isSeqCompact_of_isCompact_hasGDeltaDiagonal h𝒱.hasGDeltaDiagonal hK huK
    exact U.2.isClosed_compl.mem_of_tendsto
      (hg_conv (fun k ↦ hg_anti (hφ_mono.id_le k) (v (φ k)) (huv (φ k))) hu_sub)
      (Eventually.of_forall fun k ↦ hvU (φ k)) (hKU hpK)

/-- **Lin's $k$-semistratifiability characterization along proper maps**: if $X$ is Hausdorff, $Y$
is $k$-semistratifiable, and $f : X \to Y$ is proper, then $X$ is $k$-semistratifiable if and only
if $X$ admits a $KG$-sequence of open covers. -/
theorem isKSemiStratifiable_iff_exists_isKGSequence_of_isProperMap {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] {f : X → Y} (hf : IsProperMap f)
    (hY : IsKSemiStratifiable Y) :
    IsKSemiStratifiable X ↔ ∃ 𝒱 : ℕ → Set (Set X), IsKGSequence 𝒱 :=
  ⟨fun hX ↦ hX.exists_isKGSequence, fun ⟨_, h𝒱⟩ ↦ .of_isProperMap_isKGSequence hf h𝒱 hY⟩

end LinKSemiStratifiable

section Witnesses

open Filter Set Topology

/-- The Euclidean line $\mathbb{R}$ is stratifiable. -/
theorem isStratifiable_real : IsStratifiable ℝ := IsStratifiable.of_metrizableSpace ℝ

/-- The Euclidean line $\mathbb{R}$ is $k$-semistratifiable. -/
theorem isKSemiStratifiable_real : IsKSemiStratifiable ℝ :=
  isStratifiable_real.isKSemiStratifiable

/-- The Euclidean line $\mathbb{R}$ is a $\sigma$-space. -/
theorem isSigmaSpace_real : IsSigmaSpace ℝ := IsSigmaSpace.of_metrizableSpace ℝ

/-- The Euclidean line $\mathbb{R}$ is semi-stratifiable. -/
theorem isSemiStratifiable_real : IsSemiStratifiable ℝ := isStratifiable_real.isSemiStratifiable

/-- The Euclidean line $\mathbb{R}$ admits a $KG$-sequence of open covers. -/
theorem exists_isKGSequence_real : ∃ 𝒱 : ℕ → Set (Set ℝ), IsKGSequence 𝒱 :=
  isKSemiStratifiable_real.exists_isKGSequence

/-- The Euclidean line $\mathbb{R}$ admits a $G_\delta$-diagonal sequence of open covers. -/
theorem exists_isGDeltaDiagonalSequence_real :
    ∃ 𝒱 : ℕ → Set (Set ℝ), IsGDeltaDiagonalSequence 𝒱 :=
  let ⟨𝒱, h𝒱⟩ := exists_isKGSequence_real; ⟨𝒱, h𝒱.isGDeltaDiagonalSequence⟩

/-- No singleton in `TopologicalSpace.CocountableSetNat` is a $G_\delta$ set. -/
theorem not_isGδ_singleton_cocountableSetNat (x : CocountableSetNat) :
    ¬ IsGδ ({x} : Set CocountableSetNat) := by
  intro hG
  obtain ⟨U, hUo, hUx⟩ := isGδ_iff_eq_iInter_nat.mp hG
  have hcnt : ∀ n : ℕ, (U n)ᶜ.Countable := fun n ↦ by
    have hxU : x ∈ U n := mem_iInter.mp (hUx ▸ mem_singleton x) n
    exact (isOpen_cocountableSetNat_iff.mp (hUo n)).resolve_left fun h_emp ↦ h_emp.subset hxU
  have hxc_cnt : ({x} : Set CocountableSetNat)ᶜ.Countable :=
    hUx ▸ compl_iInter U ▸ countable_iUnion hcnt
  have heq : (univ : Set CocountableSetNat) = insert x ({x}ᶜ) := by ext y; simp [em (y = x)]
  exact not_countable_univ_cocountableSetNat (heq ▸ hxc_cnt.insert x)

/-- `TopologicalSpace.CocountableSetNat` is $T_1$ yet not semi-stratifiable. -/
theorem not_isSemiStratifiable_cocountableSetNat : ¬ IsSemiStratifiable CocountableSetNat :=
  fun h ↦ not_isGδ_singleton_cocountableSetNat ⟨∅⟩ (h.isGδ_singleton ⟨∅⟩)

/-- `TopologicalSpace.CocountableSetNat` is not stratifiable. -/
theorem not_isStratifiable_cocountableSetNat : ¬ IsStratifiable CocountableSetNat :=
  fun h ↦ not_isSemiStratifiable_cocountableSetNat h.isSemiStratifiable

/-- `TopologicalSpace.CocountableSetNat` is not a $\sigma$-space. -/
theorem not_isSigmaSpace_cocountableSetNat : ¬ IsSigmaSpace CocountableSetNat :=
  fun h ↦ not_isSemiStratifiable_cocountableSetNat h.isSemiStratifiable

/-- `TopologicalSpace.CocountableSetNat` is not $k$-semistratifiable. -/
theorem not_isKSemiStratifiable_cocountableSetNat : ¬ IsKSemiStratifiable CocountableSetNat :=
  fun h ↦ not_isSemiStratifiable_cocountableSetNat h.isSemiStratifiable

/-- `TopologicalSpace.CocountableSetNat` does not have a $G_\delta$-diagonal. -/
theorem not_hasGDeltaDiagonal_cocountableSetNat : ¬ HasGDeltaDiagonal CocountableSetNat := by
  intro hdiag
  have hG := (hasGDeltaDiagonal_iff_isGδ_diagonal CocountableSetNat).mp hdiag
  let x₀ : CocountableSetNat := ⟨∅⟩
  have hpre : ((fun y : CocountableSetNat ↦ (x₀, y)) ⁻¹' diagonal CocountableSetNat) = {x₀} := by
    ext y; simp [mem_diagonal_iff, eq_comm]
  exact not_isGδ_singleton_cocountableSetNat x₀
    (hpre ▸ hG.preimage (continuous_const.prodMk continuous_id))

/-- `TopologicalSpace.FirstUncountableOrdinal` is first-countable and $T_5$, yet not
semi-stratifiable. -/
theorem not_isSemiStratifiable_firstUncountableOrdinal :
    ¬ IsSemiStratifiable FirstUncountableOrdinal := by
  have := countablyCompactSpace_firstUncountableOrdinal
  exact fun h ↦ not_compactSpace_firstUncountableOrdinal h.compactSpace_of_countablyCompactSpace

/-- `TopologicalSpace.FirstUncountableOrdinal` is not stratifiable. -/
theorem not_isStratifiable_firstUncountableOrdinal :
    ¬ IsStratifiable FirstUncountableOrdinal :=
  fun h ↦ not_isSemiStratifiable_firstUncountableOrdinal h.isSemiStratifiable

/-- `TopologicalSpace.FirstUncountableOrdinal` is not a $\sigma$-space. -/
theorem not_isSigmaSpace_firstUncountableOrdinal :
    ¬ IsSigmaSpace FirstUncountableOrdinal :=
  fun h ↦ not_isSemiStratifiable_firstUncountableOrdinal h.isSemiStratifiable

/-- `TopologicalSpace.FirstUncountableOrdinal` is not $k$-semistratifiable. -/
theorem not_isKSemiStratifiable_firstUncountableOrdinal :
    ¬ IsKSemiStratifiable FirstUncountableOrdinal :=
  fun h ↦ not_isSemiStratifiable_firstUncountableOrdinal h.isSemiStratifiable

end Witnesses

end TopologicalSpace
