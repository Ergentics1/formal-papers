/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.SeymourDecomposition

/-!
# Tutte Connectivity Separations, Binary Sum Obstructions, and Seymour's Trichotomy

This module develops Tutte $k$-separations, $3$-connectivity, internal $4$-connectivity, binary
$1$-, $2$-, and $3$-sum separation obstructions, and the internally $4$-connected trichotomy for
Seymour-decomposable matroids.

## Main declarations

- Tutte separations & connectivity: `Matroid.IsTutteSeparation`, `Matroid.ThreeConnected`,
  `Matroid.InternallyFourConnected`, `Matroid.isTutteSeparation_one_iff`,
  `Matroid.connected_iff_forall_not_isTutteSeparation_one`,
  `Matroid.unif_two_four_internallyFourConnected`, `Matroid.fanoMatroid_threeConnected`,
  `Matroid.fanoMatroid_internallyFourConnected`,
  `Matroid.exists_isTutteSeparation_and_not_internallyFourConnected`,
  `Matroid.exists_not_isTutteSeparation_and_internallyFourConnected`.
- Binary sum separation obstructions: `Matroid.disjointSum_isTutteSeparation_one`,
  `Matroid.not_internallyFourConnected_disjointSum`,
  `Matroid.IsBinaryTwoSum.isTutteSeparation_two`,
  `Matroid.IsBinaryTwoSum.not_internallyFourConnected`,
  `Matroid.IsBinaryThreeSum.four_le_ncard_left`,
  `Matroid.IsBinaryThreeSum.four_le_ncard_right`,
  `Matroid.IsBinaryThreeSum.isTutteSeparation_three`,
  `Matroid.IsBinaryThreeSum.not_internallyFourConnected`.
- Internally $4$-connected trichotomy:
  `Matroid.IsSeymourDecomposable.trichotomy_of_internallyFourConnected`.
-/

@[expose] public section

open Set Function Submodule
open scoped symmDiff

namespace Matroid

/-! ### Tutte $k$-Separations, $3$-Connectivity, Internal $4$-Connectivity, and Sums -/

section TutteSeparations

variable {α β : Type*} {M : Matroid α} {N : Matroid β} {X : Set α} {k : ℕ}

/-- For `1 ≤ k`, a subset `X ⊆ M.E` defines a *Tutte $k$-separation* `(X, M.E \ X)` of `M` if
`k ≤ X.ncard`, `k ≤ (M.E \ X).ncard`, and `M.tutteConn X ≤ k - 1`. -/
def IsTutteSeparation (M : Matroid α) (k : ℕ) (X : Set α) : Prop :=
  1 ≤ k ∧ X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ M.tutteConn X ≤ k - 1

/-- Unfolded definition of `Matroid.IsTutteSeparation`. -/
theorem isTutteSeparation_def (M : Matroid α) (k : ℕ) (X : Set α) :
    M.IsTutteSeparation k X =
      (1 ≤ k ∧ X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ M.tutteConn X ≤ k - 1) := rfl

/-- Characterization of `Matroid.IsTutteSeparation`. -/
@[simp, grind =] theorem isTutteSeparation_iff :
    M.IsTutteSeparation k X ↔
      1 ≤ k ∧ X ⊆ M.E ∧ k ≤ X.ncard ∧ k ≤ (M.E \ X).ncard ∧ M.tutteConn X ≤ k - 1 := Iff.rfl

/-- Every Tutte `k`-separation satisfies `1 ≤ k`. -/
lemma IsTutteSeparation.one_le (h : M.IsTutteSeparation k X) : 1 ≤ k := h.1

/-- Every Tutte `k`-separation is a subset of the ground set. -/
lemma IsTutteSeparation.subset_ground (h : M.IsTutteSeparation k X) : X ⊆ M.E := h.2.1

/-- Every Tutte `k`-separation has at least `k` elements. -/
lemma IsTutteSeparation.le_ncard (h : M.IsTutteSeparation k X) : k ≤ X.ncard := h.2.2.1

/-- The ground-set complement of a Tutte `k`-separation has at least `k` elements. -/
lemma IsTutteSeparation.le_ncard_compl (h : M.IsTutteSeparation k X) :
    k ≤ (M.E \ X).ncard := h.2.2.2.1

/-- Every Tutte `k`-separation has Tutte connectivity at most `k - 1`. -/
lemma IsTutteSeparation.tutteConn_le (h : M.IsTutteSeparation k X) :
    M.tutteConn X ≤ k - 1 := h.2.2.2.2

/-- Ground-set complementation preserves Tutte `k`-separations. -/
lemma IsTutteSeparation.compl (h : M.IsTutteSeparation k X) : M.IsTutteSeparation k (M.E \ X) :=
  ⟨h.one_le, sdiff_subset, h.le_ncard_compl,
    by rw [sdiff_sdiff_cancel_left h.subset_ground]; exact h.le_ncard,
    by rw [tutteConn_compl]; exact h.tutteConn_le⟩

/-- Whitney duality preserves Tutte `k`-separations on finite matroids. -/
lemma IsTutteSeparation.dual [M.Finite] (h : M.IsTutteSeparation k X) :
    M✶.IsTutteSeparation k X :=
  ⟨h.one_le, h.subset_ground, h.le_ncard, h.le_ncard_compl,
    by rw [dual_tutteConn_eq]; exact h.tutteConn_le⟩

/-- Tutte `k`-separations of a finite matroid are invariant under Whitney duality. -/
theorem isTutteSeparation_dual_iff [M.Finite] :
    M✶.IsTutteSeparation k X ↔ M.IsTutteSeparation k X :=
  ⟨fun h ↦ by simpa using h.dual, IsTutteSeparation.dual⟩

/-- Bundled matroid isomorphisms transport Tutte `k`-separations forward. -/
lemma IsTutteSeparation.iso_image (h : M.IsTutteSeparation k X) (e : M.Iso N) :
    N.IsTutteSeparation k (e.image X) :=
  ⟨h.one_le, e.image_subset_ground X, by rw [e.ncard_image h.subset_ground]; exact h.le_ncard,
    by rw [← e.image_ground, ← e.image_sdiff, e.ncard_image sdiff_subset]; exact h.le_ncard_compl,
    by rw [e.tutteConn_image h.subset_ground]; exact h.tutteConn_le⟩

/-- Bundled matroid isomorphisms preserve and reflect Tutte `k`-separations on ground subsets. -/
theorem Iso.isTutteSeparation_image_iff (e : M.Iso N) (hX : X ⊆ M.E) :
    N.IsTutteSeparation k (e.image X) ↔ M.IsTutteSeparation k X :=
  ⟨fun h ↦ by simpa [e.symm_image_image hX] using h.iso_image e.symm, fun h ↦ h.iso_image e⟩

/-- In a finite matroid `M`, a subset `X` is a Tutte `1`-separation if and only if `X` is a
nonempty proper separator of `M`. -/
theorem isTutteSeparation_one_iff [M.Finite] :
    M.IsTutteSeparation 1 X ↔ M.IsSeparator X ∧ X ≠ ∅ ∧ X ≠ M.E := by
  rw [isTutteSeparation_iff, isSeparator_iff_tutteConn_eq_zero]
  refine ⟨fun ⟨_, hXE, h1, h2, hc⟩ ↦ ⟨⟨hXE, by omega⟩, by rintro rfl; simp at h1,
    by rintro rfl; simp at h2⟩, fun ⟨⟨hXE, hc⟩, hne, hneE⟩ ↦ ⟨le_rfl, hXE, ?_, ?_, by omega⟩⟩
  · exact Nat.one_le_iff_ne_zero.mpr
      ((ncard_pos (M.ground_finite.subset hXE)).mpr (nonempty_iff_ne_empty.mpr hne)).ne'
  · exact Nat.one_le_iff_ne_zero.mpr ((ncard_pos M.ground_finite.sdiff).mpr
      (sdiff_nonempty.mpr fun hsub ↦ hneE (Subset.antisymm hXE hsub))).ne'

/-- A finite matroid `M` is connected (`Matroid.Connected`) if and only if it admits no Tutte
`1`-separation. -/
theorem connected_iff_forall_not_isTutteSeparation_one [M.Finite] :
    M.Connected ↔ ∀ X, ¬ M.IsTutteSeparation 1 X := by
  rw [connected_iff]
  refine ⟨fun h X h1 ↦ let ⟨hsep, hne, hneE⟩ := isTutteSeparation_one_iff.mp h1
    (h hsep).elim hne hneE, fun h X hsep ↦ by
    by_contra! hnot; exact h X (isTutteSeparation_one_iff.mpr ⟨hsep, hnot.1.ne_empty, hnot.2⟩)⟩

/-- A matroid `M` is *Tutte `3`-connected* if it admits neither a Tutte `1`-separation nor a Tutte
`2`-separation. -/
def ThreeConnected (M : Matroid α) : Prop :=
  ∀ X, ¬ M.IsTutteSeparation 1 X ∧ ¬ M.IsTutteSeparation 2 X

/-- Unfolded definition of `Matroid.ThreeConnected`. -/
theorem threeConnected_def (M : Matroid α) :
    M.ThreeConnected = ∀ X, ¬ M.IsTutteSeparation 1 X ∧ ¬ M.IsTutteSeparation 2 X := rfl

/-- Characterization of `Matroid.ThreeConnected`. -/
@[simp, grind =] theorem threeConnected_iff :
    M.ThreeConnected ↔ ∀ X, ¬ M.IsTutteSeparation 1 X ∧ ¬ M.IsTutteSeparation 2 X := Iff.rfl

/-- Every finite Tutte `3`-connected matroid is connected (`2`-connected). -/
lemma ThreeConnected.connected [M.Finite] (h : M.ThreeConnected) : M.Connected :=
  connected_iff_forall_not_isTutteSeparation_one.mpr fun X ↦ (h X).1

/-- Whitney duality preserves Tutte `3`-connectivity on finite matroids. -/
lemma ThreeConnected.dual [M.Finite] (h : M.ThreeConnected) : M✶.ThreeConnected := fun X ↦
  ⟨fun h1 ↦ (h X).1 (isTutteSeparation_dual_iff.mp h1),
    fun h2 ↦ (h X).2 (isTutteSeparation_dual_iff.mp h2)⟩

/-- Tutte `3`-connectivity of a finite matroid is invariant under Whitney duality. -/
theorem threeConnected_dual_iff [M.Finite] : M✶.ThreeConnected ↔ M.ThreeConnected :=
  ⟨fun h ↦ by simpa using h.dual, ThreeConnected.dual⟩

private lemma ThreeConnected.iso (h : M.ThreeConnected) (e : M.Iso N) : N.ThreeConnected :=
  fun Y ↦ ⟨fun h1 ↦ (h (e.symm.image Y)).1 (h1.iso_image e.symm),
    fun h2 ↦ (h (e.symm.image Y)).2 (h2.iso_image e.symm)⟩

/-- Bundled matroid isomorphisms preserve Tutte `3`-connectivity. -/
theorem Iso.threeConnected_iff (e : M.Iso N) : M.ThreeConnected ↔ N.ThreeConnected :=
  ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves Tutte `3`-connectivity. -/
theorem IsIso.threeConnected_iff (h : M.IsIso N) : M.ThreeConnected ↔ N.ThreeConnected :=
  let ⟨e⟩ := h; e.threeConnected_iff

/-- A matroid `M` is *internally `4`-connected* if it is Tutte `3`-connected and every Tutte
`3`-separation `(X, M.E \ X)` has `X.ncard ≤ 3 ∨ (M.E \ X).ncard ≤ 3`. -/
def InternallyFourConnected (M : Matroid α) : Prop :=
  M.ThreeConnected ∧ ∀ X, M.IsTutteSeparation 3 X → X.ncard ≤ 3 ∨ (M.E \ X).ncard ≤ 3

/-- Unfolded definition of `Matroid.InternallyFourConnected`. -/
theorem internallyFourConnected_def (M : Matroid α) :
    M.InternallyFourConnected =
      (M.ThreeConnected ∧ ∀ X, M.IsTutteSeparation 3 X → X.ncard ≤ 3 ∨ (M.E \ X).ncard ≤ 3) := rfl

/-- Characterization of `Matroid.InternallyFourConnected`. -/
@[simp, grind =] theorem internallyFourConnected_iff :
    M.InternallyFourConnected ↔
      M.ThreeConnected ∧ ∀ X, M.IsTutteSeparation 3 X → X.ncard ≤ 3 ∨ (M.E \ X).ncard ≤ 3 :=
  Iff.rfl

/-- Every internally `4`-connected matroid is Tutte `3`-connected. -/
lemma InternallyFourConnected.threeConnected (h : M.InternallyFourConnected) :
    M.ThreeConnected := h.1

/-- Whitney duality preserves internal `4`-connectivity on finite matroids. -/
lemma InternallyFourConnected.dual [M.Finite] (h : M.InternallyFourConnected) :
    M✶.InternallyFourConnected :=
  ⟨h.1.dual, fun X h3 ↦ by rw [dual_ground]; exact h.2 X (isTutteSeparation_dual_iff.mp h3)⟩

/-- Internal `4`-connectivity of a finite matroid is invariant under Whitney duality. -/
theorem internallyFourConnected_dual_iff [M.Finite] :
    M✶.InternallyFourConnected ↔ M.InternallyFourConnected :=
  ⟨fun h ↦ by simpa using h.dual, InternallyFourConnected.dual⟩

private lemma InternallyFourConnected.iso (h : M.InternallyFourConnected) (e : M.Iso N) :
    N.InternallyFourConnected := by
  refine ⟨h.1.iso e, fun Y h3 ↦ ?_⟩
  have hX := h.2 (e.symm.image Y) (h3.iso_image e.symm)
  rwa [e.symm.ncard_image h3.subset_ground, ← e.symm.image_ground, ← e.symm.image_sdiff,
    e.symm.ncard_image sdiff_subset] at hX

/-- Bundled matroid isomorphisms preserve internal `4`-connectivity. -/
theorem Iso.internallyFourConnected_iff (e : M.Iso N) :
    M.InternallyFourConnected ↔ N.InternallyFourConnected := ⟨fun h ↦ h.iso e, fun h ↦ h.iso e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves internal `4`-connectivity. -/
theorem IsIso.internallyFourConnected_iff (h : M.IsIso N) :
    M.InternallyFourConnected ↔ N.InternallyFourConnected :=
  let ⟨e⟩ := h; e.internallyFourConnected_iff

/-- The four-point line `unif 2 4` ($U_{2,4}$) is internally `4`-connected. -/
theorem unif_two_four_internallyFourConnected : (unif 2 4).InternallyFourConnected := by
  have hcard : ∀ X : Set (Fin 4), X.ncard + (Set.univ \ X).ncard = 4 := fun X ↦ by
    rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
      union_sdiff_cancel (subset_univ X), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hrk2 : ∀ X : Set (Fin 4), 2 ≤ X.ncard → (unif 2 4).rk X = 2 := fun X hX ↦ by
    obtain ⟨I, hI⟩ := (unif 2 4).exists_isBasis' X
    have hle : I.ncard ≤ 2 := by
      have h1 := unif_indep_iff.mp hI.indep
      rw [← (Set.toFinite I).cast_ncard_eq] at h1; exact Nat.cast_le.mp h1
    obtain ⟨a, ha, b, hb, hab⟩ := (Set.one_lt_ncard (Set.toFinite X)).mp (by omega : 1 < X.ncard)
    have hind : (unif 2 4).Indep ({a, b} : Set (Fin 4)) :=
      unif_indep_iff.mpr (by rw [encard_pair hab]; exact le_rfl)
    have hge : 2 ≤ (unif 2 4).rk X :=
      (ncard_pair hab).symm.trans_le (hind.rk_eq_ncard ▸ (unif 2 4).rk_mono (pair_subset ha hb))
    rw [hI.rk_eq_ncard] at hge ⊢; omega
  have hr : (unif 2 4).rank = 2 := by rw [← rk_ground, unif_ground]; exact hrk2 Set.univ (by simp)
  refine ⟨fun X ↦ ⟨connected_iff_forall_not_isTutteSeparation_one.mp unif_two_four_connected X,
    fun h2 ↦ ?_⟩, fun X h3 ↦ ?_⟩
  · have htc := h2.tutteConn_le
    rw [tutteConn_def, unif_ground, hrk2 X h2.le_ncard,
      hrk2 _ (by simpa only [unif_ground] using h2.le_ncard_compl), hr] at htc; omega
  · have := hcard X; have := h3.le_ncard; have := h3.le_ncard_compl; rw [unif_ground] at this; omega

/-- The Fano matroid $F_7$ (`fanoMatroid`) is Tutte `3`-connected. -/
theorem fanoMatroid_threeConnected : fanoMatroid.ThreeConnected := fun X ↦
  ⟨connected_iff_forall_not_isTutteSeparation_one.mp fanoMatroid_connected X, fun h2 ↦ by
    have h5 := fanoMatroid_rk_add_rk_compl_ge_five h2.le_ncard
      (by simpa only [fanoMatroid_ground] using h2.le_ncard_compl)
    have htc := h2.tutteConn_le
    rw [tutteConn_def, fanoMatroid_ground, fanoMatroid_rank] at htc; omega⟩

/-- The Fano matroid $F_7$ (`fanoMatroid`) is internally `4`-connected. -/
theorem fanoMatroid_internallyFourConnected : fanoMatroid.InternallyFourConnected := by
  refine ⟨fanoMatroid_threeConnected, fun X h3 ↦ ?_⟩
  have hsum : X.ncard + (Set.univ \ X).ncard = 7 := by
    rw [← ncard_union_eq disjoint_sdiff_right (Set.toFinite _) (Set.toFinite _),
      union_sdiff_cancel (subset_univ X), ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  rw [fanoMatroid_ground]; omega

/-- Non-vacuity witness on any nontrivial carrier `α`: `freeOn {a, b}` admits a Tutte
`1`-separation and fails both `ThreeConnected` and `InternallyFourConnected`. -/
theorem exists_isTutteSeparation_and_not_internallyFourConnected (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (X : Set α),
      M.Finite ∧ M.IsTutteSeparation 1 X ∧ ¬ M.ThreeConnected ∧ ¬ M.InternallyFourConnected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := freeOn {a, b}
  have hfin : M.Finite := ⟨(Set.finite_singleton b).insert a⟩
  have hcol : M.IsColoop a := (isColoop_iff_forall_notMem_isCircuit (mem_insert a {b})).mpr
    fun _ hC _ ↦ hC.not_indep (freeOn_indep_iff.mpr hC.subset_ground)
  have hsep : M.IsTutteSeparation 1 {a} := isTutteSeparation_one_iff.mpr
    ⟨hcol.isSeparator_singleton, singleton_ne_empty a, fun h ↦
      hab (mem_singleton_iff.mp (h ▸ mem_insert_of_mem a (mem_singleton b))).symm⟩
  exact ⟨M, {a}, hfin, hsep, fun h3 ↦ (h3 {a}).1 hsep, fun h4 ↦ (h4.1 {a}).1 hsep⟩

/-- Non-vacuity witness on any nontrivial carrier `α`: `unifOn {a, b} 1` has no Tutte
`1`-separation and is both `ThreeConnected` and `InternallyFourConnected`. -/
theorem exists_not_isTutteSeparation_and_internallyFourConnected (α : Type*) [Nontrivial α] :
    ∃ (M : Matroid α) (X : Set α),
      M.Finite ∧ X ⊆ M.E ∧ ¬ M.IsTutteSeparation 1 X ∧ M.ThreeConnected ∧
        M.InternallyFourConnected := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  let M : Matroid α := unifOn {a, b} 1
  have hfin : M.Finite := ⟨(Set.finite_singleton b).insert a⟩
  have hconn : M.Connected := unifOn_connected_of_pos le_rfl (by rw [encard_pair hab]; rfl)
  have hcard : ∀ Y : Set α, Y ⊆ M.E → Y.ncard + (M.E \ Y).ncard = 2 := fun Y hY ↦ by
    rw [← ncard_union_eq disjoint_sdiff_right (hfin.ground_finite.subset hY)
      hfin.ground_finite.sdiff, union_sdiff_cancel hY, unifOn_ground, ncard_pair hab]
  have h3 : M.ThreeConnected := fun Y ↦
    ⟨connected_iff_forall_not_isTutteSeparation_one.mp hconn Y, fun h2 ↦ by
      have := hcard Y h2.subset_ground; have := h2.le_ncard; have := h2.le_ncard_compl; omega⟩
  exact ⟨M, {a}, hfin, singleton_subset_iff.mpr (mem_insert a {b}), (h3 {a}).1, h3,
    ⟨h3, fun Y hsep ↦ by have := hcard Y hsep.subset_ground; omega⟩⟩

/-! #### Tutte Separation Obstructions for Binary `1`-, `2`-, and `3`-Sums -/

/-- Every nontrivial disjoint direct sum (`1`-sum) admits `M₁.E` as a Tutte `1`-separation. -/
theorem disjointSum_isTutteSeparation_one {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hdisj : Disjoint M₁.E M₂.E) (hne₁ : M₁.E.Nonempty) (hne₂ : M₂.E.Nonempty) :
    (M₁.disjointSum M₂ hdisj).IsTutteSeparation 1 M₁.E := by
  have : (M₁.disjointSum M₂ hdisj).Finite :=
    ⟨by rw [disjointSum_ground_eq]; exact M₁.ground_finite.union M₂.ground_finite⟩
  refine isTutteSeparation_one_iff.mpr ⟨disjointSum_isSeparator_left M₁ M₂ hdisj, hne₁.ne_empty,
    fun hEq ↦ let ⟨y, hy₂⟩ := hne₂
      hdisj.notMem_of_mem_right hy₂ (by rw [hEq, disjointSum_ground_eq]; exact Or.inr hy₂)⟩

/-- No nontrivial disjoint direct sum (`1`-sum) is internally `4`-connected. -/
theorem not_internallyFourConnected_disjointSum {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (hdisj : Disjoint M₁.E M₂.E) (hne₁ : M₁.E.Nonempty) (hne₂ : M₂.E.Nonempty) :
    ¬ (M₁.disjointSum M₂ hdisj).InternallyFourConnected := fun h4 ↦
  (h4.1 M₁.E).1 (disjointSum_isTutteSeparation_one hdisj hne₁ hne₂)

/-- Every valid binary `2`-sum `binarySum M₁ M₂` along `p` admits `M₁.E \ {p}` as a Tutte
`2`-separation. -/
theorem IsBinaryTwoSum.isTutteSeparation_two {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : (binarySum M₁ M₂).IsTutteSeparation 2 (M₁.E \ {p}) := by
  refine ⟨by omega, h.ground_eq_union ▸ subset_union_left, h.two_le_ncard_left,
    h.sdiff_eq_compl ▸ h.two_le_ncard_right, ?_⟩
  rw [tutteConn_def, h.sdiff_eq_compl]; have := h.rk_add_rk_le_rank_add_one; omega

/-- No valid binary `2`-sum is internally `4`-connected. -/
theorem IsBinaryTwoSum.not_internallyFourConnected {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : ¬ (binarySum M₁ M₂).InternallyFourConnected := fun h4 ↦
  (h4.1 (M₁.E \ {p})).2 h.isTutteSeparation_two

private lemma exists_indicator_mem_binaryCycleSpace_of_isCircuit {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {C : Set α} (hC : M.IsCircuit C) :
    ∃ t ∈ M.binaryCycleSpace,
      (∀ e : M.E, (e : α) ∈ C → t e = 1) ∧ (∀ e : M.E, (e : α) ∉ C → t e = 0) := by
  have : Finite M.E := M.ground_finite.to_subtype
  have hdep : ¬ (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep C := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]; exact hC.not_indep
  rw [ofBinaryCycleSpace_indep_iff] at hdep; push Not at hdep
  obtain ⟨t, ht_mem, htsupp, ht_ne⟩ := hdep hC.subset_ground
  refine ⟨t, ht_mem, fun e heC ↦ ?_, fun e heC ↦ by_contra fun hne ↦ heC (htsupp e hne)⟩
  have hne : t e ≠ 0 := fun h0 ↦ ht_ne <| by
    have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (C \ {(e : α)}) := by
      rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]; exact hC.sdiff_singleton_indep heC
    exact (ofBinaryCycleSpace_indep_iff.mp hind).2 t ht_mem fun x hx ↦
      ⟨htsupp x hx, fun hxe ↦ hx (by rwa [show x = e from Subtype.ext hxe])⟩
  exact (by decide : ∀ u : ZMod 2, u ≠ 0 → u = 1) (t e) hne

private lemma binaryCycleSpace_eq_smul_of_supp_subset_isCircuit {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {C : Set α} (hC : M.IsCircuit C) {e₀ : M.E} (he₀ : (e₀ : α) ∈ C)
    {y t : M.E → ZMod 2} (hy : y ∈ M.binaryCycleSpace) (ht : t ∈ M.binaryCycleSpace)
    (ht1 : ∀ e : M.E, (e : α) ∈ C → t e = 1) (ht0 : ∀ e : M.E, (e : α) ∉ C → t e = 0)
    (hsupp : ∀ e : M.E, y e ≠ 0 → (e : α) ∈ C) : y = y e₀ • t := by
  have : Finite M.E := M.ground_finite.to_subtype
  have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep (C \ {(e₀ : α)}) := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]; exact hC.sdiff_singleton_indep he₀
  exact sub_eq_zero.mp <| (ofBinaryCycleSpace_indep_iff.mp hind).2 (y - y e₀ • t)
    (M.binaryCycleSpace.sub_mem hy (M.binaryCycleSpace.smul_mem (y e₀) ht)) fun e he ↦
      ⟨by_contra fun hnot ↦ he (by simp [by_contra fun h ↦ hnot (hsupp e h), ht0 e hnot]),
        fun he0 ↦ he (by have h := Subtype.ext he0; subst h; simp [ht1 e he₀])⟩

private lemma zeroExt_eq_restrict_of_vanish_set {E S U T : Set α}
    (hTE : Disjoint T E) (hSE : S \ T ⊆ E) (hST : ∀ a ∈ S \ T, a ∉ U)
    {x : S → ZMod 2} {y : U → ZMod 2} {z : E → ZMod 2}
    (hsum : zeroExt x + zeroExt y = zeroExt z)
    (hxT : ∀ e : S, (e : α) ∈ T → x e = 0) :
    zeroExt x = zeroExt (fun e : E ↦ by classical exact if (e : α) ∈ S \ T then z e else 0) := by
  classical
  ext a
  by_cases haST : a ∈ S \ T
  · have hval := congr_fun hsum a
    simp only [Pi.add_apply, zeroExt_of_mem _ haST.1, zeroExt_of_notMem _ (hST a haST), add_zero,
      zeroExt_of_mem _ (hSE haST)] at hval
    simp only [zeroExt_of_mem _ haST.1, zeroExt_of_mem _ (hSE haST), haST, ↓reduceIte, hval]
  · by_cases haE : a ∈ E
    · have haS : a ∉ S := fun h1 ↦
        disjoint_right.mp hTE haE (by_contra fun hnot ↦ haST ⟨h1, hnot⟩)
      simp only [zeroExt_of_notMem _ haS, zeroExt_of_mem _ haE, haST, ↓reduceIte]
    · by_cases haS : a ∈ S
      · simp only [zeroExt_of_mem _ haS, zeroExt_of_notMem _ haE,
          hxT ⟨a, haS⟩ (by_contra fun hnot ↦ haST ⟨haS, hnot⟩)]
      · simp only [zeroExt_of_notMem _ haS, zeroExt_of_notMem _ haE]

/-- In a valid binary `3`-sum along `T`, the left half `M₁.E \ T` has at least `4` elements. -/
theorem IsBinaryThreeSum.four_le_ncard_left {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : 4 ≤ (M₁.E \ T).ncard := by
  have hT1 : T ⊆ M₁.E := h.2.2.2.2.1 ▸ inter_subset_left
  have hcard1 : (M₁.E \ T).ncard + T.ncard = M₁.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_left h.1.ground_finite.sdiff (h.1.ground_finite.subset hT1),
      sdiff_union_of_subset hT1]
  have hT3 := h.2.2.2.2.2.1; have h7 := h.2.2.2.2.2.2.1; omega

/-- In a valid binary `3`-sum along `T`, the right half `M₂.E \ T` has at least `4` elements. -/
theorem IsBinaryThreeSum.four_le_ncard_right {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : 4 ≤ (M₂.E \ T).ncard := by
  have hT2 : T ⊆ M₂.E := h.2.2.2.2.1 ▸ inter_subset_right
  have hcard2 : (M₂.E \ T).ncard + T.ncard = M₂.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_left h.2.1.ground_finite.sdiff
      (h.2.1.ground_finite.subset hT2), sdiff_union_of_subset hT2]
  have hT3 := h.2.2.2.2.2.1; have h7 := h.2.2.2.2.2.2.2.1; omega

/-- Every valid binary `3`-sum `binarySum M₁ M₂` along `T` admits `M₁.E \ T` as a Tutte
`3`-separation (with both sides of cardinality at least `4`). -/
theorem IsBinaryThreeSum.isTutteSeparation_three {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : (binarySum M₁ M₂).IsTutteSeparation 3 (M₁.E \ T) := by
  classical
  have := h.1; have := h.2.1; have hbin₁ := h.2.2.1; have hbin₂ := h.2.2.2.1
  have hTinter : M₁.E ∩ M₂.E = T := h.2.2.2.2.1; have hT3 : T.ncard = 3 := h.2.2.2.2.2.1
  have hC₁ := h.2.2.2.2.2.2.2.2.1; have hC₂ := h.2.2.2.2.2.2.2.2.2.1
  have hT1 : T ⊆ M₁.E := hTinter ▸ inter_subset_left
  have hT2 : T ⊆ M₂.E := hTinter ▸ inter_subset_right
  set E : Set α := M₁.E ∆ M₂.E; set A : Set α := M₁.E \ T; set B : Set α := M₂.E \ T
  set Z : Submodule (ZMod 2) (E → ZMod 2) := binarySumCycleSpace M₁ M₂
  have hE_eq : E = A ∪ B := by
    ext a; simp only [E, A, B, Set.mem_symmDiff, mem_union, mem_sdiff]
    have hm : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← hTinter, mem_inter_iff]
    tauto
  have hdisj : Disjoint A B := disjoint_left.mpr fun _ ha₁ ha₂ ↦ ha₁.2 (hTinter ▸ ⟨ha₁.1, ha₂.1⟩)
  have hcompl : (binarySum M₁ M₂).E \ A = B := by
    rw [binarySum_ground]; change E \ A = B; rw [hE_eq, union_sdiff_left, hdisj.sdiff_eq_right]
  have hAE : A ⊆ E := hE_eq ▸ subset_union_left; have hBE : B ⊆ E := hE_eq ▸ subset_union_right
  have hTE : Disjoint T E := disjoint_left.mpr fun a haT haE ↦ by
    rw [hE_eq] at haE; exact haE.elim (fun h1 ↦ h1.2 haT) (fun h2 ↦ h2.2 haT)
  have : Finite E := (hE_eq ▸ M₁.ground_finite.sdiff.union M₂.ground_finite.sdiff).to_subtype
  have hcard : A.ncard + B.ncard = E.ncard := by
    rw [hE_eq, ncard_union_eq hdisj M₁.ground_finite.sdiff M₂.ground_finite.sdiff]
  have hrkA := ofBinaryCycleSpace_rk_add_finrank Z hAE
  have hrkB := ofBinaryCycleSpace_rk_add_finrank Z hBE
  have hrkE := ofBinaryCycleSpace_rank_add_finrank Z
  set ZA := Z ⊓ supportSubmodule E A; set ZB := Z ⊓ supportSubmodule E B
  obtain ⟨t₁, ht₁_mem, ht₁_1, ht₁_0⟩ := exists_indicator_mem_binaryCycleSpace_of_isCircuit hbin₁ hC₁
  obtain ⟨t₂, ht₂_mem, ht₂_1, ht₂_0⟩ := exists_indicator_mem_binaryCycleSpace_of_isCircuit hbin₂ hC₂
  have ht_ext : zeroExt t₁ = zeroExt t₂ := by
    ext a; by_cases haT : a ∈ T
    · rw [zeroExt_of_mem _ (hT1 haT), zeroExt_of_mem _ (hT2 haT), ht₁_1 _ haT, ht₂_1 _ haT]
    · by_cases ha1 : a ∈ M₁.E
      · rw [zeroExt_of_mem _ ha1, zeroExt_of_notMem _ (fun h2 ↦ haT (hTinter ▸ ⟨ha1, h2⟩)),
          ht₁_0 _ haT]
      · by_cases ha2 : a ∈ M₂.E
        · rw [zeroExt_of_notMem _ ha1, zeroExt_of_mem _ ha2, ht₂_0 _ haT]
        · rw [zeroExt_of_notMem _ ha1, zeroExt_of_notMem _ ha2]
  obtain ⟨e₀, he₀T⟩ := hC₁.nonempty
  set T' : Set α := T \ {e₀}
  have hT'fin : T'.Finite := (M₁.ground_finite.subset hT1).sdiff; let _ := hT'fin.fintype
  have hT'card : T'.ncard = 2 := by
    have h1 := ncard_insert_of_notMem (by simp [T'] : e₀ ∉ T') hT'fin
    rw [insert_sdiff_singleton, insert_eq_of_mem he₀T, hT3] at h1; omega
  have hdiff_eq : ∀ {x₁ x₁' : M₁.E → ZMod 2} {x₂ x₂' : M₂.E → ZMod 2} {z : E → ZMod 2},
      x₁ ∈ M₁.binaryCycleSpace → x₁' ∈ M₁.binaryCycleSpace →
      zeroExt x₁ + zeroExt x₂ = zeroExt z → zeroExt x₁' + zeroExt x₂' = zeroExt z →
      ∀ e : T', x₁ ⟨e.1, hT1 e.2.1⟩ + x₁ ⟨e₀, hT1 he₀T⟩ =
        x₁' ⟨e.1, hT1 e.2.1⟩ + x₁' ⟨e₀, hT1 he₀T⟩ := fun {x₁ x₁' x₂ x₂' z} hx₁ hx₁' h1 h2 e ↦ by
    have hsupp : ∀ u : M₁.E, (x₁ - x₁') u ≠ 0 → (u : α) ∈ T := fun u hu ↦
      by_contra fun huT ↦ hu <| by
      have hu2 : (u : α) ∉ M₂.E := fun h2' ↦ huT (hTinter ▸ ⟨u.2, h2'⟩)
      have hv1 := congr_fun h1 u.1; have hv2 := congr_fun h2 u.1
      simp only [Pi.add_apply, zeroExt_of_mem _ u.2, zeroExt_of_notMem _ hu2, add_zero] at hv1 hv2
      exact sub_eq_zero.mpr (hv1.trans hv2.symm)
    have hve := congr_fun (binaryCycleSpace_eq_smul_of_supp_subset_isCircuit hbin₁ hC₁
      (e₀ := ⟨e₀, hT1 he₀T⟩) he₀T (M₁.binaryCycleSpace.sub_mem hx₁ hx₁') ht₁_mem ht₁_1 ht₁_0 hsupp)
      ⟨e.1, hT1 e.2.1⟩
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ht₁_1 ⟨e.1, hT1 e.2.1⟩ e.2.1,
      mul_one] at hve
    exact (by decide : ∀ a b c d : ZMod 2, a - b = c - d → a + c = b + d) _ _ _ _ hve
  let x₁Of (z : Z) : M₁.E → ZMod 2 := Classical.choose z.2
  have hx₁Of_mem (z : Z) : x₁Of z ∈ M₁.binaryCycleSpace := (Classical.choose_spec z.2).1
  have hx₁Of_spec (z : Z) :
      ∃ x₂ ∈ M₂.binaryCycleSpace, zeroExt (x₁Of z) + zeroExt x₂ = zeroExt z.1 :=
    (Classical.choose_spec z.2).2
  let ψ : Z →ₗ[ZMod 2] (T' → ZMod 2) :=
    { toFun := fun z e ↦ x₁Of z ⟨e.1, hT1 e.2.1⟩ + x₁Of z ⟨e₀, hT1 he₀T⟩
      map_add' := fun z w ↦ funext fun e ↦ by
        obtain ⟨x₂, _, hxz⟩ := hx₁Of_spec z; obtain ⟨y₂, _, hyw⟩ := hx₁Of_spec w
        obtain ⟨_, _, hzw⟩ := hx₁Of_spec (z + w)
        have hsum : zeroExt (x₁Of z + x₁Of w) + zeroExt (x₂ + y₂) = zeroExt (z + w).1 := by
          change zeroExt (x₁Of z + x₁Of w) + zeroExt (x₂ + y₂) = zeroExt (z.1 + w.1)
          rw [zeroExt_add, zeroExt_add, zeroExt_add, ← hxz, ← hyw]; abel
        have hEq := hdiff_eq (hx₁Of_mem (z + w))
          (M₁.binaryCycleSpace.add_mem (hx₁Of_mem z) (hx₁Of_mem w)) hzw hsum e
        simp only [Pi.add_apply] at hEq ⊢; rw [hEq]; abel
      map_smul' := fun c z ↦ funext fun e ↦ by
        obtain ⟨x₂, _, hxz⟩ := hx₁Of_spec z; obtain ⟨_, _, hcz⟩ := hx₁Of_spec (c • z)
        have hsm : zeroExt (c • x₁Of z) + zeroExt (c • x₂) = zeroExt (c • z).1 := by
          simp only [zeroExt_smul, SetLike.val_smul, ← smul_add, hxz]
        have hEq := hdiff_eq (hx₁Of_mem (c • z)) (M₁.binaryCycleSpace.smul_mem c (hx₁Of_mem z))
          hcz hsm e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hEq ⊢; rw [hEq]; ring }
  have hker_le : Submodule.map Z.subtype (LinearMap.ker ψ) ≤ ZA ⊔ ZB := by
    rintro _ ⟨z, hzker, rfl⟩; obtain ⟨x₂, hx₂, hxz⟩ := hx₁Of_spec z
    set c : ZMod 2 := x₁Of z ⟨e₀, hT1 he₀T⟩
    let x₁' : M₁.E → ZMod 2 := x₁Of z + c • t₁; let x₂' : M₂.E → ZMod 2 := x₂ + c • t₂
    have hx₁'_mem : x₁' ∈ M₁.binaryCycleSpace :=
      M₁.binaryCycleSpace.add_mem (hx₁Of_mem z) (M₁.binaryCycleSpace.smul_mem c ht₁_mem)
    have hx₂'_mem : x₂' ∈ M₂.binaryCycleSpace :=
      M₂.binaryCycleSpace.add_mem hx₂ (M₂.binaryCycleSpace.smul_mem c ht₂_mem)
    have hxz' : zeroExt x₁' + zeroExt x₂' = zeroExt z.1 := by
      have hself : ∀ u : ZMod 2, u + u = 0 := by decide
      simp only [x₁', x₂', zeroExt_add, zeroExt_smul, ht_ext]
      ext a; simp only [Pi.add_apply, Pi.smul_apply]
      have ha := congr_fun hxz a; simp only [Pi.add_apply] at ha
      rw [← ha]; linear_combination hself (c • zeroExt t₂ a)
    have hx₁'_T : ∀ u : M₁.E, (u : α) ∈ T → x₁' u = 0 := fun u huT ↦ by
      by_cases hu0 : (u : α) = e₀
      · have hu_eq : u = ⟨e₀, hT1 he₀T⟩ := Subtype.ext hu0; subst hu_eq
        simp only [x₁', Pi.add_apply, Pi.smul_apply, smul_eq_mul, ht₁_1 ⟨e₀, hT1 he₀T⟩ he₀T,
          mul_one, c]
        exact (by decide : ∀ v : ZMod 2, v + v = 0) _
      · have h0 := congr_fun hzker ⟨u.1, huT, hu0⟩
        change x₁Of z ⟨u.1, hT1 huT⟩ + c = 0 at h0; simpa [x₁', ht₁_1 u huT] using h0
    have hx₂'_T : ∀ u : M₂.E, (u : α) ∈ T → x₂' u = 0 := fun u huT ↦ by
      simpa only [Pi.add_apply, zeroExt_of_mem _ (hT1 huT), zeroExt_of_mem _ u.2,
        hx₁'_T ⟨u.1, hT1 huT⟩ huT, zero_add, zeroExt_of_notMem _ (disjoint_left.mp hTE huT)]
        using congr_fun hxz' u.1
    let z₁ : E → ZMod 2 := fun e ↦ if (e : α) ∈ A then z.1 e else 0
    let z₂ : E → ZMod 2 := fun e ↦ if (e : α) ∈ B then z.1 e else 0
    have hz₁_mem : z₁ ∈ ZA := ⟨⟨x₁', hx₁'_mem, 0, M₂.binaryCycleSpace.zero_mem, by
      rw [zeroExt_zero, add_zero]; exact zeroExt_eq_restrict_of_vanish_set hTE hAE
        (fun _ ha h2 ↦ ha.2 (hTinter ▸ ⟨ha.1, h2⟩)) hxz' hx₁'_T⟩,
      fun e he ↦ by by_contra hnot; exact he (by simp [z₁, hnot])⟩
    have hz₂_mem : z₂ ∈ ZB := ⟨⟨0, M₁.binaryCycleSpace.zero_mem, x₂', hx₂'_mem, by
      rw [zeroExt_zero, zero_add]; exact zeroExt_eq_restrict_of_vanish_set hTE hBE
        (fun _ ha h1 ↦ ha.2 (hTinter ▸ ⟨h1, ha.1⟩)) (by rwa [add_comm]) hx₂'_T⟩,
      fun e he ↦ by by_contra hnot; exact he (by simp [z₂, hnot])⟩
    have hsum_z : z₁ + z₂ = z.1 := funext fun e ↦ by
      rcases (show (e : α) ∈ A ∨ (e : α) ∈ B by rw [← mem_union, ← hE_eq]; exact e.2) with hA | hB
      · simp [z₁, z₂, hA, disjoint_left.mp hdisj hA]
      · simp [z₁, z₂, hB, disjoint_right.mp hdisj hB]
    change z.1 ∈ ZA ⊔ ZB; rw [← hsum_z]; exact Submodule.add_mem_sup hz₁_mem hz₂_mem
  have hdisjZ : ZA ⊓ ZB = ⊥ := eq_bot_iff.mpr fun z hz ↦ funext fun e ↦
    by_contra fun hne ↦ disjoint_left.mp hdisj (hz.1.2 e hne) (hz.2.2 e hne)
  have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq ZA ZB
  rw [hdisjZ, finrank_bot, add_zero] at hsup_dim
  have hker_dim : Module.finrank (ZMod 2) ↥(LinearMap.ker ψ) ≤
      Module.finrank (ZMod 2) ↥ZA + Module.finrank (ZMod 2) ↥ZB := by
    rw [← hsup_dim, ← Submodule.finrank_map_subtype_eq Z (LinearMap.ker ψ)]
    exact Submodule.finrank_mono hker_le
  have hrange_dim : Module.finrank (ZMod 2) ↥(LinearMap.range ψ) ≤ 2 := by
    have h1 := Submodule.finrank_le (LinearMap.range ψ)
    rw [Module.finrank_pi, Set.fintypeCard_eq_ncard, hT'card] at h1; exact h1
  have hdimZ := LinearMap.finrank_range_add_finrank_ker ψ
  have hrk_le : (binarySum M₁ M₂).rk A + (binarySum M₁ M₂).rk B ≤ (binarySum M₁ M₂).rank + 2 := by
    change (ofBinaryCycleSpace E Z).rk A + (ofBinaryCycleSpace E Z).rk B ≤
      (ofBinaryCycleSpace E Z).rank + 2; omega
  have h4A : 4 ≤ A.ncard := h.four_le_ncard_left; have h4B : 4 ≤ B.ncard := h.four_le_ncard_right
  refine ⟨by omega, hAE, by omega, by rw [hcompl]; omega, ?_⟩
  rw [tutteConn_def, hcompl]; omega

/-- No valid binary `3`-sum is internally `4`-connected. -/
theorem IsBinaryThreeSum.not_internallyFourConnected {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : ¬ (binarySum M₁ M₂).InternallyFourConnected := fun h4 ↦ by
  have hE : (binarySum M₁ M₂).E \ (M₁.E \ T) = M₂.E \ T := by
    ext a; simp only [binarySum_ground, Set.mem_symmDiff, mem_sdiff]
    have hm : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← h.2.2.2.2.1, mem_inter_iff]
    tauto
  have h4l := h.four_le_ncard_left; have h4r := h.four_le_ncard_right
  rcases h4.2 (M₁.E \ T) h.isTutteSeparation_three with hl | hr <;> [omega; (rw [hE] at hr; omega)]

/-- Internally `4`-connected trichotomy for Seymour-decomposable matroids: every internally
`4`-connected Seymour-decomposable matroid is graphic, cographic, or isomorphic to $R_{10}$. -/
theorem IsSeymourDecomposable.trichotomy_of_internallyFourConnected {α : Type*} {M : Matroid α}
    (hM : M.IsSeymourDecomposable) (hconn : M.InternallyFourConnected) :
    M.IsGraphic ∨ M.IsCographic ∨ M.IsIso matroidR10 := by
  rcases hM.exists_basic_or_sum_decomposition with hG | hC | hR |
    ⟨_, _, _, hdisj, h₁, h₂, hne₁, hne₂, hiso⟩ | ⟨_, _, _, _, _, _, hsum, hiso⟩ |
    ⟨_, _, _, _, _, _, hsum, hiso⟩
  · exact Or.inl hG
  · exact Or.inr (Or.inl hC)
  · exact Or.inr (Or.inr hR)
  · have := h₁.finite; have := h₂.finite
    exact (not_internallyFourConnected_disjointSum hdisj hne₁ hne₂
      (hiso.internallyFourConnected_iff.mp hconn)).elim
  · exact (hsum.not_internallyFourConnected (hiso.internallyFourConnected_iff.mp hconn)).elim
  · exact (hsum.not_internallyFourConnected (hiso.internallyFourConnected_iff.mp hconn)).elim

end TutteSeparations

end Matroid
