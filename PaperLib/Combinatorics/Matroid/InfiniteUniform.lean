module

public import PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath
public import PaperLib.Combinatorics.InfiniteMatroid.Finitarization
public import PaperLib.Combinatorics.Matroid.BasisExchange
public import PaperLib.Combinatorics.Matroid.Connectivity
public import Mathlib.Combinatorics.Matroid.Minor.Order

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Infinite Uniform Matroids, Partitional Matroids, and the Intersection Property

This module develops cofinitary B-matroid lemmas (building on `Matroid.Cofinitary` from
`PaperLib.Combinatorics.InfiniteMatroid.Finitarization`), Bowler–Geschke general (possibly
infinite) uniform matroids, the closure/separator/minor calculus of arbitrary pairwise-disjoint
direct sums `Matroid.disjointSigma`, Bowler–Carmesin partitional matroids, and uniform/finite
instances of the Bowler–Carmesin Intersection property (`Matroid.HasIntersectionProperty` from
`PaperLib.Combinatorics.InfiniteMatroid.AugmentingPath`) together with Nash-Williams's Matroid
Intersection Conjecture.

## Main declarations
- `Matroid.dual_finitary_iff`, `Matroid.unifOn_finitary`, `Matroid.unifOn_dual_cofinitary`:
  additional cofinitary/finitary duality and uniform-matroid lemmas.
- `Matroid.IsUniform`, `Matroid.isUniform_iff_indep_or_spanning`,
  `Matroid.IsUniform.exists_isBase_indep_or_isBase_indep`,
  `Matroid.IsUniform.eq_freeOn_or_exists_eq_unifOn`, `Matroid.isUniform_and_finitary_iff`,
  `Matroid.isUniform_and_cofinitary_iff`, `Matroid.IsUniform.isBase_of_mem_closure`,
  `Matroid.not_finitary_unifOn_dual_of_infinite`, `Matroid.not_exists_matroid_indep_iff_card_le`.
- `Matroid.disjointSigma_closure_eq`, `Matroid.disjointSigma_spanning_iff`,
  `Matroid.disjointSigma_dual`, `Matroid.disjointSigma_isSeparator_biUnion`,
  `Matroid.disjointSigma_restrict_biUnion`, `Matroid.disjointSigma_delete_biUnion`,
  `Matroid.disjointSigma_contract_biUnion`, `Matroid.IsPartitional`,
  `Matroid.IsPartitional.of_disjointSigma`, `Matroid.isPartitional_partitionMatroid`.
- `Matroid.Iso.hasIntersectionProperty_iff`, `Matroid.IsUniform.hasIntersectionProperty_right`,
  `Matroid.hasIntersectionProperty_of_finite`, `Matroid.MatroidIntersectionConjectureFor`,
  `Matroid.MatroidIntersectionConjecture`, `Matroid.FinitaryMatroidIntersectionConjectureFor`,
  `Matroid.FinitaryMatroidIntersectionConjecture`.
-/

@[expose] public section

open Set Function Cardinal
open scoped Function Cardinal

universe u v

namespace Matroid

/-! ### 1. Cofinitary Matroids -/

section Cofinitary
variable {α : Type*} {M : Matroid α}

/-- `M✶` is finitary if and only if `M` is cofinitary. -/
@[simp] theorem dual_finitary_iff : M✶.Finitary ↔ M.Cofinitary := (cofinitary_iff M).symm

/-- The empty matroid `emptyOn α` is cofinitary. -/
instance instCofinitaryEmptyOn (α : Type*) : (emptyOn α).Cofinitary := inferInstance

/-- Every natural-rank uniform matroid `unifOn E k` is finitary (via `RankFinite`). -/
theorem unifOn_finitary (E : Set α) (k : ℕ) : (unifOn E k).Finitary := inferInstance

/-- Every dual natural-rank uniform matroid `(unifOn E k)✶` is cofinitary. -/
theorem unifOn_dual_cofinitary (E : Set α) (k : ℕ) : ((unifOn E k)✶).Cofinitary := inferInstance

end Cofinitary

/-! ### 2. Bowler–Geschke Uniform Matroids -/

section Uniform
variable {α β : Type*} {M N U : Matroid α} {V : Matroid β}

/-- A matroid `U` (possibly infinite) is *uniform* in the sense of Bowler and Geschke (2016) if
`insert f (I \ {e})` is independent whenever `U.Indep I`, `e ∈ I`, and `f ∈ U.E \ I`. -/
def IsUniform (U : Matroid α) : Prop :=
  ∀ ⦃I : Set α⦄ ⦃e f : α⦄, U.Indep I → e ∈ I → f ∈ U.E \ I → U.Indep (insert f (I \ {e}))

/-- Unfolded definition of `Matroid.IsUniform`. -/
lemma isUniform_def {U : Matroid α} :
    U.IsUniform ↔
      ∀ ⦃I : Set α⦄ ⦃e f : α⦄, U.Indep I → e ∈ I → f ∈ U.E \ I → U.Indep (insert f (I \ {e})) :=
  Iff.rfl

/-- Single-element exchange independence in a Bowler–Geschke uniform matroid. -/
theorem IsUniform.exchange_indep (hU : U.IsUniform) {I : Set α} {e f : α}
    (hI : U.Indep I) (he : e ∈ I) (hf : f ∈ U.E \ I) : U.Indep (insert f (I \ {e})) :=
  hU hI he hf

/-- **Independent-or-spanning characterization**: `U` is uniform iff every `F ⊆ U.E` is
independent or spanning in `U`. -/
theorem isUniform_iff_indep_or_spanning {U : Matroid α} :
    U.IsUniform ↔ ∀ ⦃F : Set α⦄, F ⊆ U.E → U.Indep F ∨ U.Spanning F := by
  refine ⟨fun hU F hF ↦ ?_, fun h I e f hI he hf ↦ ?_⟩
  · obtain ⟨B, hB⟩ := U.exists_isBasis F
    by_cases hBF : B = F
    · exact Or.inl (hBF ▸ hB.indep)
    obtain ⟨f, hfF, hfB⟩ := exists_of_ssubset (hB.subset.ssubset_of_ne hBF)
    refine Or.inr ?_
    have hBase : U.IsBase B := by
      by_contra hnotBase
      obtain ⟨B₀, hB₀, hBB₀⟩ := hB.indep.exists_isBase_superset
      obtain ⟨e, heB₀, heB⟩ := exists_of_ssubset
        (hBB₀.ssubset_of_ne fun h_eq ↦ hnotBase (h_eq ▸ hB₀))
      have he_ind : U.Indep (insert e B) := hB₀.indep.subset (insert_subset heB₀ hBB₀)
      have heF : e ∉ F := fun heF ↦ heB (hB.mem_of_insert_indep heF he_ind)
      have hf_not : f ∉ insert e B := fun hmem ↦ hmem.elim (fun hfe ↦ heF (hfe ▸ hfF)) hfB
      have hex := hU he_ind (mem_insert e B) ⟨hF hfF, hf_not⟩
      have hsdiff : insert e B \ {e} = B := by
        ext z; simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
        exact ⟨fun ⟨hz, hne⟩ ↦ hz.resolve_left hne,
          fun hz ↦ ⟨Or.inr hz, fun hze ↦ heB (hze ▸ hz)⟩⟩
      rw [hsdiff] at hex; exact hfB (hB.mem_of_insert_indep hfF hex)
    exact hBase.spanning_of_superset hB.subset hF
  · by_contra hnot
    set J := insert f (I \ {e})
    have hJE : J ⊆ U.E := insert_subset hf.1 (sdiff_subset.trans hI.subset_ground)
    obtain ⟨B, hB, hBJ⟩ := ((h hJE).resolve_left hnot).exists_isBase_subset
    have hfB : f ∈ B := by
      by_contra hfB
      have hBI : B ⊆ I \ {e} := fun x hx ↦ (hBJ hx).resolve_left fun hxf ↦ hfB (hxf ▸ hx)
      have hBeq : B = I := hB.eq_of_subset_indep hI (hBI.trans sdiff_subset)
      exact (hBI (hBeq.symm ▸ he)).2 rfl
    have heB : e ∉ B := fun heB ↦
      (hBJ heB).elim (fun hef ↦ hf.2 (hef ▸ he)) fun hmem ↦ hmem.2 rfl
    obtain ⟨g, hgJ, hgB⟩ := exists_of_ssubset (hBJ.ssubset_of_ne fun hBeq ↦ hnot (hBeq ▸ hB.indep))
    have hgIe : g ∈ I \ {e} := hgJ.resolve_left fun hgf ↦ hgB (hgf ▸ hfB)
    have hBsdiff : U.Indep (B \ {f}) := hB.indep.sdiff {f}
    have hBase_f : (U ／ (B \ {f})).IsBase {f} := by
      rw [hBsdiff.contract_isBase_iff]
      have hfunion : {f} ∪ (B \ {f}) = B := by
        ext z; simp only [mem_union, mem_singleton_iff, mem_sdiff]
        exact ⟨fun hz ↦ hz.elim (fun hzf ↦ hzf ▸ hfB) And.left,
          fun hz ↦ (em (z = f)).elim Or.inl fun hzf ↦ Or.inr ⟨hz, hzf⟩⟩
      exact ⟨hfunion.symm ▸ hB, disjoint_singleton_left.mpr fun (hmem : f ∈ B \ {f}) ↦ hmem.2 rfl⟩
    have hInd_eg : (U ／ (B \ {f})).Indep {e, g} := by
      rw [hBsdiff.contract_indep_iff]
      refine ⟨disjoint_left.mpr fun x hpair hx ↦ ?_, hI.subset (union_subset
        (pair_subset he hgIe.1) fun x hx ↦ ((hBJ hx.1).resolve_left hx.2).1)⟩
      rcases hpair with rfl | rfl
      · exact heB hx.1
      · exact hgB hx.1
    have hle := hInd_eg.encard_le_eRank
    rw [← hBase_f.encard_eq_eRank, encard_singleton, encard_pair (Ne.symm hgIe.2)] at hle
    exact absurd hle (by decide)

/-- Every subset of the ground set of a uniform matroid is either independent or spanning. -/
theorem IsUniform.indep_or_spanning (hU : U.IsUniform) {F : Set α} (hF : F ⊆ U.E) :
    U.Indep F ∨ U.Spanning F := isUniform_iff_indep_or_spanning.mp hU hF

/-- Every dependent set of a uniform matroid is spanning. -/
theorem IsUniform.spanning_of_dep (hU : U.IsUniform) {D : Set α} (hD : U.Dep D) : U.Spanning D :=
  (hU.indep_or_spanning hD.subset_ground).resolve_left hD.not_indep

/-- The class of general uniform matroids is closed under Whitney duality. -/
theorem IsUniform.dual (hU : U.IsUniform) : U✶.IsUniform := by
  refine isUniform_iff_indep_or_spanning.mpr fun F hF ↦ ?_
  have hFE : F ⊆ U.E := dual_ground (M := U) ▸ hF
  rcases hU.indep_or_spanning (sdiff_subset : U.E \ F ⊆ U.E) with hind | hspan
  · refine Or.inr ?_
    rw [spanning_iff_compl_coindep hF, coindep_def, dual_dual, dual_ground]; exact hind
  · exact Or.inl ((coindep_iff_compl_spanning hFE).mpr hspan)

/-- `U✶` is uniform if and only if `U` is uniform. -/
@[simp] theorem dual_isUniform_iff : U✶.IsUniform ↔ U.IsUniform :=
  ⟨fun h ↦ by simpa only [dual_dual] using h.dual, IsUniform.dual⟩

/-- Deleting any set `D` from a uniform matroid yields a uniform matroid. -/
theorem IsUniform.delete (hU : U.IsUniform) (D : Set α) : (U ＼ D).IsUniform := by
  intro I e f hI he hf; rw [delete_indep_iff] at hI ⊢; rw [delete_ground] at hf
  exact ⟨hU hI.1 he ⟨hf.1.1, hf.2⟩,
    disjoint_insert_left.mpr ⟨hf.1.2, hI.2.mono_left sdiff_subset⟩⟩

/-- Contracting any set `C` in a uniform matroid yields a uniform matroid. -/
theorem IsUniform.contract (hU : U.IsUniform) (C : Set α) : (U ／ C).IsUniform := by
  rw [← dual_delete_dual]; exact (hU.dual.delete C).dual

/-- Restricting a uniform matroid `U` to `R ⊆ U.E` yields a uniform matroid. -/
theorem IsUniform.restrict (hU : U.IsUniform) {R : Set α} (hR : R ⊆ U.E) : (U ↾ R).IsUniform := by
  have hdel : U ＼ (U.E \ R) = U ↾ R := by rw [delete_eq_restrict, sdiff_sdiff_cancel_left hR]
  exact hdel ▸ hU.delete (U.E \ R)

/-- Every minor of a uniform matroid is uniform. -/
theorem IsUniform.of_isMinor {N U : Matroid α} (hU : U.IsUniform) (hNU : N ≤m U) : N.IsUniform := by
  obtain ⟨C, D, rfl⟩ := hNU; exact (hU.contract C).delete D

private lemma Iso.isUniform_of_iso (e : U.Iso V) (hU : U.IsUniform) : V.IsUniform := by
  refine isUniform_iff_indep_or_spanning.mpr fun F hF ↦ ?_
  have hpre : e.symm.image F ⊆ U.E := e.symm.image_subset_ground F
  rcases hU.indep_or_spanning hpre with hind | hspan
  · exact Or.inl (e.image_symm_image hF ▸ (e.indep_image_iff hpre).mpr hind)
  · refine Or.inr ((spanning_iff_closure_eq hF).mpr ?_)
    rw [← e.image_symm_image hF, e.closure_image hpre, hspan.closure_eq, e.image_ground]

/-- Bundled matroid isomorphisms preserve uniformity. -/
theorem Iso.isUniform_iff (e : U.Iso V) : U.IsUniform ↔ V.IsUniform :=
  ⟨e.isUniform_of_iso, e.symm.isUniform_of_iso⟩

/-- Isomorphic matroids are simultaneously uniform or non-uniform. -/
theorem IsIso.isUniform_iff (h : U.IsIso V) : U.IsUniform ↔ V.IsUniform :=
  let ⟨e⟩ := h; e.isUniform_iff

/-- Transporting a matroid along an equivalence `f : α ≃ β` preserves uniformity. -/
@[simp] theorem mapEquiv_isUniform_iff (f : α ≃ β) : (U.mapEquiv f).IsUniform ↔ U.IsUniform :=
  (Iso.ofEquiv (M := U) (f := f) rfl).isUniform_iff.symm

/-- Every natural-rank uniform matroid `unifOn E k` is uniform in the Bowler–Geschke sense. -/
@[simp] theorem isUniform_unifOn (E : Set α) (k : ℕ) : (unifOn E k).IsUniform := by
  intro I e f hI he hf; rw [unifOn_indep_iff] at hI ⊢; rw [unifOn_ground] at hf
  refine ⟨insert_subset hf.1 (sdiff_subset.trans hI.1), ?_⟩
  rw [encard_insert_of_notMem (fun (h : f ∈ I \ {e}) ↦ hf.2 h.1),
    encard_sdiff_singleton_add_one he]
  exact hI.2

/-- Every canonical uniform matroid `unif k n` on `Fin n` is uniform. -/
@[simp] theorem isUniform_unif (k n : ℕ) : (unif k n).IsUniform := by
  rw [unif_def]; exact isUniform_unifOn univ k

/-- Every free matroid `freeOn E` is uniform. -/
@[simp] theorem isUniform_freeOn (E : Set α) : (freeOn E).IsUniform := by
  intro I _ f hI _ hf; rw [freeOn_indep_iff] at hI ⊢
  exact insert_subset hf.1 (sdiff_subset.trans hI)

/-- Every loopy matroid `loopyOn E` is uniform. -/
@[simp] theorem isUniform_loopyOn (E : Set α) : (loopyOn E).IsUniform := by
  rw [← freeOn_dual_eq, dual_isUniform_iff]; exact isUniform_freeOn E

/-- The empty matroid `emptyOn α` is uniform. -/
@[simp] theorem isUniform_emptyOn (α : Type*) : (emptyOn α).IsUniform := by
  rw [← freeOn_empty]; exact isUniform_freeOn ∅

/-- **Common ground-set base dichotomy**: for `M.E = U.E` with `U` uniform, either `U` has an
`M`-independent base or `M` has a `U`-independent base. -/
theorem IsUniform.exists_isBase_indep_or_isBase_indep {M U : Matroid α}
    (hMU : M.E = U.E) (hU : U.IsUniform) :
    (∃ B, U.IsBase B ∧ M.Indep B) ∨ (∃ B, M.IsBase B ∧ U.Indep B) := by
  obtain ⟨B, hB⟩ := M.exists_isBase
  rcases hU.indep_or_spanning (hMU ▸ hB.subset_ground) with hUB | hspan
  · exact Or.inr ⟨B, hB, hUB⟩
  · obtain ⟨B', hB', hB'B⟩ := hspan.exists_isBase_subset
    exact Or.inl ⟨B', hB', hB.indep.subset hB'B⟩

/-- **Classification of finitary uniform matroids**: every finitary uniform matroid `U` equals
`freeOn U.E` or `unifOn U.E n` for some `n : ℕ`. -/
theorem IsUniform.eq_freeOn_or_exists_eq_unifOn [U.Finitary] (hU : U.IsUniform) :
    U = freeOn U.E ∨ ∃ n : ℕ, U = unifOn U.E n := by
  by_cases hall : ∀ F ⊆ U.E, F.Finite → U.Indep F
  · refine Or.inl (ext_indep rfl fun I hIE ↦ ?_)
    rw [freeOn_indep_iff, iff_true_right hIE]
    exact indep_of_forall_finite_subset_indep I fun J hJI hJfin ↦ hall J (hJI.trans hIE) hJfin
  · push Not at hall
    obtain ⟨F, hFE, hFfin, hnotInd⟩ := hall
    obtain ⟨B, hB, hBF⟩ := ((hU.indep_or_spanning hFE).resolve_left hnotInd).exists_isBase_subset
    have hBfin : B.Finite := hFfin.subset hBF
    refine Or.inr ⟨B.ncard, ext_indep rfl fun I hIE ↦ ?_⟩
    rw [unifOn_indep_iff, and_iff_right hIE, hBfin.cast_ncard_eq, hB.encard_eq_eRank]
    refine ⟨Indep.encard_le_eRank, fun hle ↦ (hU.indep_or_spanning hIE).elim id fun hspan ↦ ?_⟩
    obtain ⟨B', hB', hB'I⟩ := hspan.exists_isBase_subset
    have hle_coe : I.encard ≤ (B.ncard : ℕ∞) :=
      hle.trans_eq (hB.encard_eq_eRank.symm.trans hBfin.cast_ncard_eq.symm)
    exact ((finite_of_encard_le_coe hle_coe).eq_of_subset_of_encard_le' hB'I
      (hle.trans_eq hB'.encard_eq_eRank.symm)) ▸ hB'.indep

/-- `U` is uniform and finitary iff `U = freeOn U.E` or `U = unifOn U.E n` (`n : ℕ`). -/
theorem isUniform_and_finitary_iff {U : Matroid α} :
    (U.IsUniform ∧ U.Finitary) ↔ U = freeOn U.E ∨ ∃ n : ℕ, U = unifOn U.E n := by
  refine ⟨fun ⟨hU, hfin⟩ ↦ @IsUniform.eq_freeOn_or_exists_eq_unifOn _ U hfin hU, ?_⟩
  rintro (hfree | ⟨n, hunif⟩)
  · set E := U.E; have hEq : U = freeOn E := hfree; rw [hEq]
    exact ⟨isUniform_freeOn E, inferInstance⟩
  · set E := U.E; have hEq : U = unifOn E n := hunif; rw [hEq]
    exact ⟨isUniform_unifOn E n, inferInstance⟩

/-- `U` is uniform and cofinitary iff `U = loopyOn U.E` or `U = (unifOn U.E n)✶` (`n : ℕ`). -/
theorem isUniform_and_cofinitary_iff {U : Matroid α} :
    (U.IsUniform ∧ U.Cofinitary) ↔ U = loopyOn U.E ∨ ∃ n : ℕ, U = (unifOn U.E n)✶ := by
  rw [← dual_isUniform_iff, cofinitary_iff, isUniform_and_finitary_iff, dual_ground]
  refine or_congr ?_ (exists_congr fun n ↦ ?_)
  · rw [← dual_inj, dual_dual, freeOn_dual_eq]
  · rw [← dual_inj, dual_dual]

/-- **Base-from-proper-spanning**: if `I` is independent in a uniform matroid `U` and spans an
element `e ∈ U.E \ I`, then `I` is a base of `U`. -/
theorem IsUniform.isBase_of_mem_closure (hU : U.IsUniform) {I : Set α} {e : α}
    (hI : U.Indep I) (he : e ∈ U.E \ I) (he_cl : e ∈ U.closure I) : U.IsBase I := by
  have hins_sub : insert e I ⊆ U.E := insert_subset he.1 hI.subset_ground
  have hnot_indep : ¬ U.Indep (insert e I) := fun hind ↦
    he.2 ((hI.mem_closure_iff'.mp he_cl).2 hind)
  have hspan : U.Spanning (insert e I) := (hU.indep_or_spanning hins_sub).resolve_left hnot_indep
  refine hI.isBase_of_spanning ((spanning_iff_closure_eq hI.subset_ground).mpr ?_)
  rw [← closure_insert_eq_of_mem_closure he_cl, hspan.closure_eq]

/-- Variant of `IsUniform.isBase_of_mem_closure` inferring `e ∈ U.E` from `e ∈ U.closure I`. -/
theorem IsUniform.isBase_of_mem_closure_notMem (hU : U.IsUniform) {I : Set α} {e : α}
    (hI : U.Indep I) (he_cl : e ∈ U.closure I) (heI : e ∉ I) : U.IsBase I :=
  hU.isBase_of_mem_closure hI ⟨mem_ground_of_mem_closure he_cl, heI⟩ he_cl

/-- **Infinite cofinitary non-finitary witness**: for infinite `E` and `1 ≤ k`, `(unifOn E k)✶` is
uniform and cofinitary, yet not finitary. -/
theorem not_finitary_unifOn_dual_of_infinite {E : Set α} (hE : E.Infinite) {k : ℕ}
    (hk : 1 ≤ k) : ¬ ((unifOn E k)✶).Finitary := by
  intro hfin
  have hEk : (k : ℕ∞) ≤ E.encard := by rw [hE.encard_eq]; exact le_top
  have hfin_sub : ∀ J ⊆ E, J.Finite → ((unifOn E k)✶).Indep J := fun J hJE hJfin ↦ by
    have hle : (k : ℕ∞) ≤ (E \ J).encard := by rw [(hE.sdiff hJfin).encard_eq]; exact le_top
    obtain ⟨B, hBEJ, hBcard⟩ := exists_subset_encard_eq hle
    have hBase : (unifOn E k).IsBase B :=
      (unifOn_isBase_iff_of_le hEk).mpr ⟨hBEJ.trans sdiff_subset, hBcard⟩
    have hJE' : J ⊆ (unifOn E k).E := hJE
    exact (coindep_iff_compl_spanning hJE').mpr (hBase.spanning_of_superset hBEJ sdiff_subset)
  have hEE : E ⊆ (unifOn E k).E := Subset.rfl
  have hspan_empty : (unifOn E k).Spanning (E \ E) := (coindep_iff_compl_spanning hEE).mp
    (@indep_of_forall_finite_subset_indep _ ((unifOn E k)✶) hfin E hfin_sub)
  rw [Set.sdiff_self] at hspan_empty
  obtain ⟨B, hB, hBempty⟩ := hspan_empty.exists_isBase_subset
  have hBcard : B.encard = k := ((unifOn_isBase_iff_of_le hEk).mp hB).2
  rw [subset_empty_iff.mp hBempty, encard_empty] at hBcard
  have hk0 : k = 0 := Nat.cast_eq_zero.mp hBcard.symm
  omega

/-- For `ℵ₀ ≤ κ` and `κ < #E`, no subset `B` is maximal in `{I : Set α | I ⊆ E ∧ #I ≤ κ}`. -/
theorem not_maximal_subset_card_le {α : Type u} {E : Set α} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hE : κ < #E) (B : Set α) :
    ¬ Maximal (fun I : Set α ↦ I ⊆ E ∧ #I ≤ κ) B := by
  intro hmax; obtain ⟨hBE, hBκ⟩ := hmax.prop
  have hnot_sub : ¬ E ⊆ B := fun hEB ↦ (hBκ.trans_lt hE).not_ge (Cardinal.mk_le_mk_of_subset hEB)
  obtain ⟨x, hxE, hxB⟩ := not_subset.mp hnot_sub
  have hins_card : #(insert x B : Set α) ≤ κ := by
    rw [Cardinal.mk_insert hxB]
    exact (add_le_add_left hBκ 1).trans_eq (Cardinal.add_one_of_aleph0_le hκ)
  have hEq : B = insert x B :=
    hmax.eq_of_subset ⟨insert_subset hxE hBE, hins_card⟩ (subset_insert x B)
  exact hxB (hEq.symm ▸ mem_insert x B)

/-- Existential form of `not_maximal_subset_card_le`. -/
theorem not_exists_maximal_subset_card_le {α : Type u} {E : Set α} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hE : κ < #E) :
    ¬ ∃ B : Set α, Maximal (fun I : Set α ↦ I ⊆ E ∧ #I ≤ κ) B :=
  fun ⟨B, hB⟩ ↦ not_maximal_subset_card_le hκ hE B hB

/-- **Infinite-cardinal non-matroid obstruction**: for `ℵ₀ ≤ κ` and `κ < #E`, no matroid `M` on
ground set `E` has `{I ⊆ E | #I ≤ κ}` as its independent sets. -/
theorem not_exists_matroid_indep_iff_card_le {α : Type u} {E : Set α} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hE : κ < #E) :
    ¬ ∃ M : Matroid α, M.E = E ∧ ∀ I ⊆ E, M.Indep I ↔ #I ≤ κ := by
  rintro ⟨M, hME, hInd⟩
  obtain ⟨B, hB⟩ := M.exists_isBase; rw [isBase_iff_maximal_indep] at hB
  have hpred : M.Indep = fun I : Set α ↦ I ⊆ E ∧ #I ≤ κ := by
    ext I; exact ⟨fun hI ↦ ⟨hME ▸ hI.subset_ground, (hInd I (hME ▸ hI.subset_ground)).mp hI⟩,
      fun ⟨hIE, hcard⟩ ↦ (hInd I hIE).mpr hcard⟩
  rw [hpred] at hB; exact not_maximal_subset_card_le hκ hE B hB

end Uniform

/-! ### 3. Indexed Direct Sums (`Matroid.disjointSigma`) and Partitional Matroids -/

section DisjointSigmaPartitional
variable {ι : Type*} {α β : Type*}

private lemma iUnion_inter_component_eq {M : ι → Matroid α}
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) {As : ι → Set α}
    (hAs : ∀ i, As i ⊆ (M i).E) (i : ι) :
    (⋃ j, As j) ∩ (M i).E = As i := by
  ext x; simp only [mem_inter_iff, mem_iUnion]
  refine ⟨fun ⟨⟨j, hxj⟩, hxi⟩ ↦ ?_, fun hxi ↦ ⟨⟨i, hxi⟩, hAs i hxi⟩⟩
  obtain rfl : j = i := by by_contra hne; exact disjoint_left.mp (hdisj hne) (hAs j hxj) hxi
  exact hxj

/-- **Componentwise closure formula for `Matroid.disjointSigma`**. -/
theorem disjointSigma_closure_eq (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (X : Set α) :
    (Matroid.disjointSigma M hdisj).closure X = ⋃ i, (M i).closure (X ∩ (M i).E) := by
  classical
  let N := Matroid.disjointSigma M hdisj
  choose Is hIs using fun i ↦ (M i).exists_isBasis (X ∩ (M i).E)
  have hIsE : ∀ i, Is i ⊆ (M i).E := fun i ↦ (hIs i).indep.subset_ground
  have hBasis : N.IsBasis (⋃ i, Is i) (X ∩ N.E) := by
    rw [disjointSigma_isBasis_iff]
    refine ⟨fun i ↦ ?_, ?_, inter_subset_right.trans_eq disjointSigma_ground_eq⟩
    · rw [iUnion_inter_component_eq hdisj hIsE i, disjointSigma_ground_eq, inter_assoc,
        inter_eq_self_of_subset_right (subset_iUnion (fun j ↦ (M j).E) i)]
      exact hIs i
    · exact iUnion_subset fun i ↦ subset_inter ((hIs i).subset.trans inter_subset_left)
        (disjointSigma_ground_eq.symm ▸ (hIsE i).trans (subset_iUnion (fun j ↦ (M j).E) i))
  rw [← N.closure_inter_ground X, ← hBasis.closure_eq_closure]
  ext e; simp only [mem_iUnion]; constructor
  · intro he
    have heN : e ∈ ⋃ i, (M i).E := disjointSigma_ground_eq ▸ N.closure_subset_ground _ he
    obtain ⟨i₀, hei₀⟩ := mem_iUnion.mp heN
    refine ⟨i₀, ?_⟩; rw [← (hIs i₀).closure_eq_closure]
    by_cases heIs : e ∈ Is i₀
    · exact (M i₀).mem_closure_of_mem' heIs hei₀
    · have he_not_union : e ∉ ⋃ j, Is j := fun hmem ↦ by
        obtain ⟨j, hej⟩ := mem_iUnion.mp hmem
        obtain rfl : j = i₀ := by
          by_contra hne; exact disjoint_left.mp (hdisj hne) (hIsE j hej) hei₀
        exact heIs hej
      have hnot_indep : ¬ N.Indep (insert e (⋃ j, Is j)) := fun hind ↦
        he_not_union ((hBasis.indep.mem_closure_iff'.mp he).2 hind)
      refine (hIs i₀).indep.mem_closure_iff'.mpr ⟨hei₀, fun hind_i₀ ↦ False.elim (hnot_indep ?_)⟩
      rw [disjointSigma_indep_iff]
      refine ⟨fun j ↦ ?_, insert_subset (mem_iUnion.mpr ⟨i₀, hei₀⟩)
        (iUnion_subset fun j ↦ (hIsE j).trans (subset_iUnion (fun k ↦ (M k).E) j))⟩
      by_cases hji₀ : j = i₀
      · subst hji₀; rwa [insert_inter_of_mem hei₀, iUnion_inter_component_eq hdisj hIsE j]
      · rw [insert_inter_of_notMem (disjoint_left.mp (hdisj (Ne.symm hji₀)) hei₀),
          iUnion_inter_component_eq hdisj hIsE j]
        exact (hIs j).indep
  · rintro ⟨i₀, he_cl⟩
    rw [← (hIs i₀).closure_eq_closure] at he_cl
    have hei₀ : e ∈ (M i₀).E := (M i₀).closure_subset_ground _ he_cl
    have heN : e ∈ N.E := disjointSigma_ground_eq.symm ▸ mem_iUnion.mpr ⟨i₀, hei₀⟩
    by_cases he_union : e ∈ ⋃ j, Is j
    · exact N.mem_closure_of_mem' he_union heN
    · refine hBasis.indep.mem_closure_iff'.mpr ⟨heN, fun hind ↦ False.elim ?_⟩
      have hind_i₀ := (disjointSigma_indep_iff.mp hind).1 i₀
      rw [insert_inter_of_mem hei₀, iUnion_inter_component_eq hdisj hIsE i₀] at hind_i₀
      exact he_union (mem_iUnion.mpr ⟨i₀, ((hIs i₀).indep.mem_closure_iff'.mp he_cl).2 hind_i₀⟩)

/-- **Block trace of direct-sum closure**: `(disjointSigma M hdisj).closure X ∩ (M i).E` equals
`(M i).closure (X ∩ (M i).E)`. -/
theorem disjointSigma_closure_inter_eq (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (X : Set α) (i : ι) :
    (Matroid.disjointSigma M hdisj).closure X ∩ (M i).E = (M i).closure (X ∩ (M i).E) := by
  rw [disjointSigma_closure_eq,
    iUnion_inter_component_eq hdisj (fun j ↦ (M j).closure_subset_ground _) i]

/-- **Componentwise spanning characterization for `Matroid.disjointSigma`**. -/
theorem disjointSigma_spanning_iff {M : ι → Matroid α}
    {hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)} {X : Set α} :
    (Matroid.disjointSigma M hdisj).Spanning X ↔
      X ⊆ (⋃ i, (M i).E) ∧ ∀ i, (M i).Spanning (X ∩ (M i).E) := by
  rw [spanning_iff, disjointSigma_ground_eq, and_comm]
  refine and_congr_right fun _ ↦ ⟨fun hcl i ↦ ⟨?_, inter_subset_right⟩, fun hsp ↦ ?_⟩
  · rw [← disjointSigma_closure_inter_eq M hdisj X i, hcl,
      inter_eq_self_of_subset_right (subset_iUnion (fun j ↦ (M j).E) i)]
  · rw [disjointSigma_closure_eq]; exact iUnion_congr fun i ↦ (hsp i).closure_eq

/-- **Componentwise Whitney duality for `Matroid.disjointSigma`**. -/
theorem disjointSigma_dual (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) :
    (Matroid.disjointSigma M hdisj)✶ =
      Matroid.disjointSigma (fun i ↦ (M i)✶) (by simpa only [dual_ground] using hdisj) := by
  refine ext_isBase (by simp) fun B hBE ↦ ?_
  have hBE' : B ⊆ ⋃ i, (M i).E := by simpa only [dual_ground, disjointSigma_ground_eq] using hBE
  rw [dual_isBase_iff (disjointSigma_ground_eq.symm ▸ hBE'), disjointSigma_ground_eq,
    disjointSigma_isBase_iff, disjointSigma_isBase_iff]
  simp only [dual_ground, and_iff_left sdiff_subset, and_iff_left hBE']
  refine forall_congr' fun i ↦ ?_
  have hsdiff : ((⋃ j, (M j).E) \ B) ∩ (M i).E = (M i).E \ (B ∩ (M i).E) := by
    ext x; simp only [mem_inter_iff, mem_sdiff, mem_iUnion]
    exact ⟨fun ⟨⟨_, hxB⟩, hxi⟩ ↦ ⟨hxi, fun h ↦ hxB h.1⟩,
      fun ⟨hxi, hnot⟩ ↦ ⟨⟨⟨i, hxi⟩, fun hxB ↦ hnot ⟨hxB, hxi⟩⟩, hxi⟩⟩
  rw [hsdiff, ← dual_isBase_iff inter_subset_right]

/-- Any union of blocks `⋃ i ∈ S, (M i).E` is a separator of `Matroid.disjointSigma M hdisj`. -/
theorem disjointSigma_isSeparator_biUnion (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (S : Set ι) :
    (Matroid.disjointSigma M hdisj).IsSeparator (⋃ i ∈ S, (M i).E) := by
  set W := ⋃ i ∈ S, (M i).E
  rw [isSeparator_def, disjointSigma_ground_eq]
  refine ⟨iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ (M j).E) i, fun I hIE ↦
    ⟨fun hI ↦ ⟨hI.subset inter_subset_left, hI.subset sdiff_subset⟩, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  rw [disjointSigma_indep_iff] at h1 h2 ⊢
  refine ⟨fun i ↦ ?_, hIE⟩
  by_cases hi : i ∈ S
  · have hEq : I ∩ W ∩ (M i).E = I ∩ (M i).E := by
      rw [inter_assoc, inter_eq_self_of_subset_right (subset_biUnion_of_mem hi)]
    exact hEq ▸ h1.1 i
  · have hdisjW : Disjoint W (M i).E :=
      disjoint_iUnion₂_left.mpr fun (j : ι) (hjS : j ∈ S) ↦
        hdisj fun (hji : j = i) ↦ hi (hji ▸ hjS)
    have hEq : (I \ W) ∩ (M i).E = I ∩ (M i).E := by
      ext x; simp only [mem_inter_iff, mem_sdiff]
      exact ⟨fun ⟨⟨hxI, _⟩, hxi⟩ ↦ ⟨hxI, hxi⟩,
        fun ⟨hxI, hxi⟩ ↦ ⟨⟨hxI, disjoint_right.mp hdisjW hxi⟩, hxi⟩⟩
    exact hEq ▸ h2.1 i

/-- Every single block `(M i).E` is a separator of `Matroid.disjointSigma M hdisj`. -/
theorem disjointSigma_isSeparator_single (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (i : ι) :
    (Matroid.disjointSigma M hdisj).IsSeparator (M i).E := by
  simpa only [biUnion_singleton] using disjointSigma_isSeparator_biUnion M hdisj {i}

/-- Restricting `Matroid.disjointSigma M hdisj` to `(M i).E` recovers `M i`. -/
@[simp] theorem disjointSigma_restrict_single (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (i : ι) :
    (Matroid.disjointSigma M hdisj) ↾ (M i).E = M i := by
  refine ext_indep (by simp) fun I hIE ↦ ?_
  have hIE' : I ⊆ (M i).E := hIE
  rw [restrict_indep_iff, disjointSigma_indep_iff, and_iff_left hIE',
    and_iff_left (hIE'.trans (subset_iUnion (fun j ↦ (M j).E) i))]
  refine ⟨fun h ↦ by simpa only [inter_eq_self_of_subset_left hIE'] using h i, fun hI j ↦ ?_⟩
  by_cases hji : j = i
  · subst hji; rwa [inter_eq_self_of_subset_left hIE']
  · rw [((hdisj (Ne.symm hji)).mono_left hIE').inter_eq]; exact (M j).empty_indep

/-- Restricting `disjointSigma M hdisj` to `⋃ i ∈ S, (M i).E` gives the direct sum on `S`. -/
theorem disjointSigma_restrict_biUnion (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (S : Set ι) :
    (Matroid.disjointSigma M hdisj) ↾ (⋃ i ∈ S, (M i).E) =
      Matroid.disjointSigma (fun i : S ↦ M i.1)
        (hdisj.comp_of_injective Subtype.val_injective) := by
  have hGE : (⋃ i : S, (M i.1).E) = ⋃ i ∈ S, (M i).E :=
    (biUnion_eq_iUnion S fun i _ ↦ (M i).E).symm
  refine ext_indep (by simp [hGE]) fun I hIW ↦ ?_
  have hIW' : I ⊆ ⋃ i ∈ S, (M i).E := hIW
  have hIU : I ⊆ ⋃ i, (M i).E :=
    hIW'.trans (iUnion₂_subset fun i _ ↦ subset_iUnion (fun j ↦ (M j).E) i)
  rw [restrict_indep_iff, disjointSigma_indep_iff, disjointSigma_indep_iff, hGE,
    and_iff_left hIW', and_iff_left hIW', and_iff_left hIU]
  refine ⟨fun h ⟨i, _⟩ ↦ h i, fun h i ↦ ?_⟩
  by_cases hi : i ∈ S
  · exact h ⟨i, hi⟩
  · have hdisj_i : Disjoint I (M i).E :=
      (disjoint_iUnion₂_left.mpr fun (j : ι) (hjS : j ∈ S) ↦
        hdisj fun (hji : j = i) ↦ hi (hji ▸ hjS)).mono_left hIW'
    rw [hdisj_i.inter_eq]; exact (M i).empty_indep

/-- Deleting `⋃ i ∈ S, (M i).E` from `disjointSigma M hdisj` gives the direct sum on `Sᶜ`. -/
theorem disjointSigma_delete_biUnion (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (S : Set ι) :
    (Matroid.disjointSigma M hdisj) ＼ (⋃ i ∈ S, (M i).E) =
      Matroid.disjointSigma (fun i : (Sᶜ : Set ι) ↦ M i.1)
        (hdisj.comp_of_injective Subtype.val_injective) := by
  have hsdiff : (⋃ i, (M i).E) \ (⋃ i ∈ S, (M i).E) = ⋃ i ∈ (Sᶜ : Set ι), (M i).E := by
    ext x; simp only [mem_sdiff, mem_iUnion, mem_compl_iff]
    refine ⟨fun ⟨⟨i, hxi⟩, hnot⟩ ↦ ⟨i, fun hiS ↦ hnot ⟨i, hiS, hxi⟩, hxi⟩,
      fun ⟨i, hiS, hxi⟩ ↦ ⟨⟨i, hxi⟩, fun ⟨j, hjS, hxj⟩ ↦ hiS ?_⟩⟩
    obtain rfl : i = j := by by_contra hne; exact disjoint_left.mp (hdisj hne) hxi hxj
    exact hjS
  rw [delete_eq_restrict, disjointSigma_ground_eq, hsdiff,
    disjointSigma_restrict_biUnion M hdisj Sᶜ]

/-- Contracting `⋃ i ∈ S, (M i).E` in `Matroid.disjointSigma M hdisj` equals deleting it (`Sᶜ`). -/
theorem disjointSigma_contract_biUnion (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (S : Set ι) :
    (Matroid.disjointSigma M hdisj) ／ (⋃ i ∈ S, (M i).E) =
      Matroid.disjointSigma (fun i : (Sᶜ : Set ι) ↦ M i.1)
        (hdisj.comp_of_injective Subtype.val_injective) := by
  rw [← (disjointSigma_isSeparator_biUnion M hdisj S).delete_eq_contract,
    disjointSigma_delete_biUnion]

private lemma disjointSigma_delete_all (M : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (M i).E)) (D : Set α) :
    (Matroid.disjointSigma M hdisj) ＼ D =
      Matroid.disjointSigma (fun i ↦ M i ＼ D)
        (hdisj.mono fun _ _ h ↦ h.mono sdiff_subset sdiff_subset) := by
  have hGE : (⋃ i, (M i ＼ D).E) = (⋃ i, (M i).E) \ D := by
    ext x; simp [mem_sdiff, mem_iUnion, and_comm, exists_and_left]
  refine ext_indep (by rw [delete_ground, disjointSigma_ground_eq, disjointSigma_ground_eq, hGE])
    fun I hIE ↦ ?_
  have hIE' : I ⊆ (⋃ i, (M i).E) \ D := by
    simpa only [delete_ground, disjointSigma_ground_eq] using hIE
  have hID : Disjoint I D := disjoint_sdiff_left.mono_left hIE'
  rw [delete_indep_iff, disjointSigma_indep_iff, disjointSigma_indep_iff, hGE,
    and_iff_left hID, and_iff_left (hIE'.trans sdiff_subset), and_iff_left hIE']
  refine forall_congr' fun i ↦ ?_
  have hinter : I ∩ (M i ＼ D).E = I ∩ (M i).E := by
    rw [delete_ground]; ext x; simp only [mem_inter_iff, mem_sdiff]
    exact ⟨fun ⟨hxI, hxi, _⟩ ↦ ⟨hxI, hxi⟩,
      fun ⟨hxI, hxi⟩ ↦ ⟨hxI, hxi, disjoint_left.mp hID hxI⟩⟩
  rw [hinter, delete_indep_iff, and_iff_left (hID.mono_left inter_subset_left)]

/-- A matroid `M : Matroid α` is *partitional* (Bowler–Carmesin 2015) if it is the direct sum
`Matroid.disjointSigma` of a pairwise disjoint family of uniform matroids. -/
def IsPartitional {α : Type u} (M : Matroid α) : Prop :=
  ∃ (ι : Type u) (U : ι → Matroid α) (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E)),
    (∀ i, (U i).IsUniform) ∧ M = Matroid.disjointSigma U hdisj

/-- Unfolded definition of `Matroid.IsPartitional`. -/
lemma isPartitional_def {α : Type u} {M : Matroid α} :
    M.IsPartitional ↔
      ∃ (ι : Type u) (U : ι → Matroid α) (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E)),
        (∀ i, (U i).IsUniform) ∧ M = Matroid.disjointSigma U hdisj := Iff.rfl

/-- Universe-polymorphic constructor for `Matroid.IsPartitional`: any `Matroid.disjointSigma` of
uniform matroids indexed by `ι : Type v` is partitional (reindexed over nonempty blocks). -/
theorem IsPartitional.of_disjointSigma {α : Type u} {ι : Type v} (U : ι → Matroid α)
    (hdisj : Pairwise (Disjoint on fun i ↦ (U i).E)) (hU : ∀ i, (U i).IsUniform) :
    (Matroid.disjointSigma U hdisj).IsPartitional := by
  classical
  let κ : Type u := {S : Set α // ∃ i : ι, S.Nonempty ∧ (U i).E = S}
  let idx : κ → ι := fun s ↦ s.2.choose
  have hidx_E (s : κ) : (U (idx s)).E = s.1 := s.2.choose_spec.2
  have heq_idx {i j : ι} (hne : (U i).E.Nonempty) (hE : (U i).E = (U j).E) : i = j := by
    by_contra hij; obtain ⟨x, hx⟩ := hne
    exact disjoint_left.mp (hdisj hij) hx (show x ∈ (U j).E from hE ▸ hx)
  let U' : κ → Matroid α := fun s ↦ U (idx s)
  have hdisj' : Pairwise (Disjoint on fun s : κ ↦ (U' s).E) := fun s₁ s₂ hs ↦ by
    refine hdisj fun hidx ↦ hs (Subtype.ext ?_); rw [← hidx_E s₁, ← hidx_E s₂, hidx]
  refine ⟨κ, U', hdisj', fun s ↦ hU (idx s), ?_⟩
  have hGE : (⋃ i : ι, (U i).E) = ⋃ s : κ, (U' s).E := by
    ext x; simp only [mem_iUnion]
    refine ⟨fun ⟨i, hxi⟩ ↦ ?_, fun ⟨s, hxs⟩ ↦ ⟨idx s, hxs⟩⟩
    let s₀ : κ := ⟨(U i).E, ⟨i, ⟨x, hxi⟩, rfl⟩⟩
    exact ⟨s₀, by simpa only [U', hidx_E s₀] using hxi⟩
  refine ext_indep (by simp [hGE]) fun I hIE ↦ ?_
  have hIE' : I ⊆ ⋃ i, (U i).E := by simpa only [disjointSigma_ground_eq] using hIE
  rw [disjointSigma_indep_iff, disjointSigma_indep_iff, ← hGE, and_iff_left hIE', and_iff_left hIE']
  refine ⟨fun h s ↦ h (idx s), fun h i ↦ ?_⟩
  rcases (U i).E.eq_empty_or_nonempty with hemp | hne
  · rw [hemp, inter_empty]; exact (U i).empty_indep
  · let s₀ : κ := ⟨(U i).E, ⟨i, hne, rfl⟩⟩
    have his₀ : idx s₀ = i := heq_idx (hidx_E s₀ ▸ hne) (hidx_E s₀)
    simpa only [U', his₀] using h s₀

/-- Every uniform matroid is partitional. -/
theorem IsUniform.isPartitional {α : Type u} {U : Matroid α} (hU : U.IsUniform) :
    U.IsPartitional := by
  have hdisj : Pairwise (Disjoint on fun _ : PUnit.{u + 1} ↦ U.E) :=
    fun a b hab ↦ (hab (Subsingleton.elim a b)).elim
  have hEq : U = Matroid.disjointSigma (fun _ : PUnit.{u + 1} ↦ U) hdisj := by
    refine ext_indep (by ext x; simp) fun I hIE ↦ ?_
    rw [disjointSigma_indep_iff, iUnion_const, and_iff_left hIE]
    exact ⟨fun h _ ↦ by rwa [inter_eq_self_of_subset_left hIE],
      fun h ↦ by simpa only [inter_eq_self_of_subset_left hIE] using h PUnit.unit⟩
  rw [hEq]; exact IsPartitional.of_disjointSigma _ hdisj fun _ ↦ hU

/-- The dual of any partitional matroid is partitional. -/
theorem IsPartitional.dual {α : Type u} {M : Matroid α} (hM : M.IsPartitional) :
    M✶.IsPartitional := by
  obtain ⟨ι, U, hdisj, hU, rfl⟩ := hM
  rw [disjointSigma_dual]; exact IsPartitional.of_disjointSigma _ _ fun i ↦ (hU i).dual

/-- `M✶` is partitional if and only if `M` is partitional. -/
@[simp] theorem dual_isPartitional_iff {α : Type u} {M : Matroid α} :
    M✶.IsPartitional ↔ M.IsPartitional :=
  ⟨fun h ↦ by simpa only [dual_dual] using h.dual, IsPartitional.dual⟩

/-- Deleting any set `D` from a partitional matroid yields a partitional matroid. -/
theorem IsPartitional.delete {α : Type u} {M : Matroid α} (hM : M.IsPartitional) (D : Set α) :
    (M ＼ D).IsPartitional := by
  obtain ⟨ι, U, hdisj, hU, rfl⟩ := hM
  rw [disjointSigma_delete_all]; exact IsPartitional.of_disjointSigma _ _ fun i ↦ (hU i).delete D

/-- Contracting any set `C` in a partitional matroid yields a partitional matroid. -/
theorem IsPartitional.contract {α : Type u} {M : Matroid α} (hM : M.IsPartitional) (C : Set α) :
    (M ／ C).IsPartitional := by
  rw [← dual_delete_dual]; exact (hM.dual.delete C).dual

/-- Restricting a partitional matroid `M` to `R ⊆ M.E` yields a partitional matroid. -/
theorem IsPartitional.restrict {α : Type u} {M : Matroid α} (hM : M.IsPartitional) {R : Set α}
    (hR : R ⊆ M.E) : (M ↾ R).IsPartitional := by
  have hdel : M ＼ (M.E \ R) = M ↾ R := by rw [delete_eq_restrict, sdiff_sdiff_cancel_left hR]
  exact hdel ▸ hM.delete (M.E \ R)

/-- Every minor of a partitional matroid is partitional. -/
theorem IsPartitional.of_isMinor {α : Type u} {N M : Matroid α} (hM : M.IsPartitional)
    (hNM : N ≤m M) : N.IsPartitional := by
  obtain ⟨C, D, rfl⟩ := hNM; exact (hM.contract C).delete D

private lemma Iso.isPartitional_of_iso {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) (hM : M.IsPartitional) : N.IsPartitional := by
  obtain ⟨ι, U, hdisj, hU, hEq⟩ := hM
  have hUiE : ∀ i, (U i).E ⊆ M.E := fun i ↦ by
    rw [hEq, disjointSigma_ground_eq]; exact subset_iUnion (fun j ↦ (U j).E) i
  have hUi_eq : ∀ i, M ↾ (U i).E = U i := fun i ↦ by
    rw [hEq, disjointSigma_restrict_single U hdisj i]
  let V : ι → Matroid β := fun i ↦ N ↾ e.image (U i).E
  have hV_iso : ∀ i, (U i).Iso (V i) := fun i ↦ hUi_eq i ▸ e.restrict (hUiE i)
  have hdisjV : Pairwise (Disjoint on fun i ↦ (V i).E) := fun i j hij ↦ by
    change Disjoint (e.image (U i).E) (e.image (U j).E)
    rw [disjoint_iff_inter_eq_empty, ← e.image_inter, (hdisj hij).inter_eq, e.image_empty]
  have himg_iUnion : e.image (⋃ i, (U i).E) = ⋃ i, e.image (U i).E := by
    rw [Iso.image_def, preimage_iUnion, image_iUnion, image_iUnion]; simp_rw [← Iso.image_def]
  have hVE_union : (⋃ i, (V i).E) = N.E := by
    change (⋃ i, e.image (U i).E) = N.E
    rw [← himg_iUnion, ← disjointSigma_ground_eq (h := hdisj), ← hEq, e.image_ground]
  have hN_eq : N = Matroid.disjointSigma V hdisjV := by
    refine ext_indep (by rw [disjointSigma_ground_eq, hVE_union]) fun I hIN ↦ ?_
    set J := e.symm.image I
    have hpre : J ⊆ M.E := e.symm.image_subset_ground I
    have hJunion : J ⊆ ⋃ i, (U i).E := by rwa [← disjointSigma_ground_eq (h := hdisj), ← hEq]
    have hI_iff : N.Indep I ↔ M.Indep J := by
      conv_lhs => rw [← e.image_symm_image hIN]
      exact e.indep_image_iff hpre
    rw [hI_iff, disjointSigma_indep_iff, hVE_union, and_iff_left hIN, hEq,
      disjointSigma_indep_iff, and_iff_left hJunion]
    refine forall_congr' fun i ↦ ?_
    have himg_inter : e.image (J ∩ (U i).E) = I ∩ e.image (U i).E := by
      rw [e.image_inter, e.image_symm_image hIN]
    rw [← hUi_eq i, restrict_indep_iff, restrict_ground_eq, and_iff_left inter_subset_right,
      ← e.indep_image_iff (inter_subset_right.trans (hUiE i)), himg_inter,
      restrict_indep_iff, restrict_ground_eq, and_iff_left inter_subset_right]
  rw [hN_eq]
  exact IsPartitional.of_disjointSigma V hdisjV fun i ↦ (hV_iso i).isUniform_iff.mp (hU i)

/-- Bundled matroid isomorphisms preserve partitionality across arbitrary universes. -/
theorem Iso.isPartitional_iff {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) : M.IsPartitional ↔ N.IsPartitional :=
  ⟨e.isPartitional_of_iso, e.symm.isPartitional_of_iso⟩

/-- Isomorphic matroids are simultaneously partitional or non-partitional. -/
theorem IsIso.isPartitional_iff {α : Type u} {β : Type v} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : M.IsPartitional ↔ N.IsPartitional :=
  let ⟨e⟩ := h; e.isPartitional_iff

/-- Every finitary partition matroid `partitionMatroid E P d hP` with `E ⊆ ⋃ i, P i` is
partitional. -/
theorem isPartitional_partitionMatroid {α : Type u} {ι : Type v} (E : Set α)
    (P : ι → Set α) (d : ι → ℕ) (hP : Pairwise (Disjoint on P)) (hcov : E ⊆ ⋃ i, P i) :
    (partitionMatroid E P d hP).IsPartitional := by
  rw [partitionMatroid_eq_disjointSigma_unifOn E P d hP hcov]
  exact IsPartitional.of_disjointSigma _ _ fun i ↦ isUniform_unifOn (E ∩ P i) (d i)

end DisjointSigmaPartitional

/-! ### 4. Bowler–Carmesin Intersection Property and Nash-Williams's Conjecture -/

section IntersectionProperty
variable {α β : Type*}

private lemma Iso.hasIntersectionProperty_of_iso {M₁ N₁ : Matroid α} {M₂ N₂ : Matroid β}
    (hE₁ : M₁.E = N₁.E) (eM : M₁.Iso M₂) (eN : N₁.Iso N₂)
    (himg : ∀ ⦃X : Set α⦄, X ⊆ M₁.E → eM.image X = eN.image X)
    (h : M₁.HasIntersectionProperty N₁) : M₂.HasIntersectionProperty N₂ := by
  obtain ⟨_, I, E_M, E_N, hIM, hIN, hdisj, hunion, hclM, hclN⟩ := h
  have hEN : E_N ⊆ M₁.E := hunion ▸ subset_union_right
  have hE₂ : M₂.E = N₂.E := by rw [← eM.image_ground, himg Subset.rfl, hE₁, eN.image_ground]
  refine ⟨hE₂, eM.image I, eM.image E_M, eM.image E_N, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (eM.indep_image_iff hIM.subset_ground).mpr hIM
  · rw [himg hIM.subset_ground, eN.indep_image_iff (hE₁ ▸ hIM.subset_ground)]
    exact hIN
  · rw [disjoint_iff_inter_eq_empty, ← eM.image_inter, hdisj.inter_eq, eM.image_empty]
  · rw [← eM.image_union, hunion, eM.image_ground]
  · rw [← eM.image_inter, eM.closure_image (inter_subset_left.trans hIM.subset_ground)]
    exact eM.image_mono hclM
  · rw [← eM.image_inter, himg hEN, himg (inter_subset_left.trans hIM.subset_ground),
      eN.closure_image (hE₁ ▸ inter_subset_left.trans hIM.subset_ground)]
    exact eN.image_mono hclN

/-- Invariance of `HasIntersectionProperty` under compatible bundled matroid isomorphisms. -/
theorem Iso.hasIntersectionProperty_iff {M₁ N₁ : Matroid α} {M₂ N₂ : Matroid β}
    (hE₁ : M₁.E = N₁.E) (eM : M₁.Iso M₂) (eN : N₁.Iso N₂)
    (himg : ∀ ⦃X : Set α⦄, X ⊆ M₁.E → eM.image X = eN.image X) :
    M₁.HasIntersectionProperty N₁ ↔ M₂.HasIntersectionProperty N₂ := by
  have hE₂ : M₂.E = N₂.E := by rw [← eM.image_ground, himg Subset.rfl, hE₁, eN.image_ground]
  refine ⟨Iso.hasIntersectionProperty_of_iso hE₁ eM eN himg,
    Iso.hasIntersectionProperty_of_iso hE₂ eM.symm eN.symm fun Y hYM₂ ↦ ?_⟩
  have hpreM : eM.symm.image Y ⊆ M₁.E := eM.symm.image_subset_ground Y
  have himgY : eN.image (eM.symm.image Y) = Y := by rw [← himg hpreM, eM.image_symm_image hYM₂]
  calc eM.symm.image Y = eN.symm.image (eN.image (eM.symm.image Y)) :=
        (eN.symm_image_image (hE₁ ▸ hpreM)).symm
    _ = eN.symm.image Y := by rw [himgY]

/-- **Trivial-bipartition sufficiency (right)**: an `M`-independent `N`-base `B` gives `∅ ⊔ B`. -/
theorem HasIntersectionProperty.of_isBase_indep_right {M N : Matroid α} {B : Set α}
    (hMN : M.E = N.E) (hBN : N.IsBase B) (hBM : M.Indep B) : M.HasIntersectionProperty N := by
  refine ⟨hMN, B, ∅, M.E, hBM, hBN.indep, empty_disjoint M.E, empty_union M.E, empty_subset _, ?_⟩
  rw [inter_eq_self_of_subset_left hBM.subset_ground, hBN.closure_eq, hMN]

/-- **Trivial-bipartition sufficiency (left)**: an `N`-independent `M`-base `B` gives `B ⊔ ∅`. -/
theorem HasIntersectionProperty.of_isBase_indep_left {M N : Matroid α} {B : Set α}
    (hMN : M.E = N.E) (hBM : M.IsBase B) (hBN : N.Indep B) : M.HasIntersectionProperty N :=
  (HasIntersectionProperty.of_isBase_indep_right hMN.symm hBM hBN).symm

/-- **Uniform matroid intersection (right)**: if `M.E = N.E` and `N` is uniform, then
`M.HasIntersectionProperty N`. -/
theorem IsUniform.hasIntersectionProperty_right {M N : Matroid α}
    (hMN : M.E = N.E) (hN : N.IsUniform) : M.HasIntersectionProperty N := by
  rcases hN.exists_isBase_indep_or_isBase_indep hMN with ⟨B, hBN, hBM⟩ | ⟨B, hBM, hBN⟩
  · exact HasIntersectionProperty.of_isBase_indep_right hMN hBN hBM
  · exact HasIntersectionProperty.of_isBase_indep_left hMN hBM hBN

/-- **Uniform matroid intersection (left)**: if `M.E = N.E` and `M` is uniform, then
`M.HasIntersectionProperty N`. -/
theorem IsUniform.hasIntersectionProperty_left {M N : Matroid α}
    (hMN : M.E = N.E) (hM : M.IsUniform) : M.HasIntersectionProperty N :=
  (hM.hasIntersectionProperty_right hMN.symm).symm

/-- **Finite matroid intersection property**: whenever `M` is finite and `M.E = N.E`,
`M.HasIntersectionProperty N` holds (via Edmonds' matroid intersection min–max theorem). -/
theorem hasIntersectionProperty_of_finite {M N : Matroid α} [M.Finite] (hMN : M.E = N.E) :
    M.HasIntersectionProperty N :=
  HasIntersectionProperty.of_finite hMN

/-! #### Canonical Open Conjecture Statements -/

/-- **Nash-Williams's Matroid Intersection Conjecture on carrier `α`** (standard Lean axioms
  `Prop`). -/
def MatroidIntersectionConjectureFor (α : Type u) : Prop :=
  ∀ M N : Matroid α, M.E = N.E → M.HasIntersectionProperty N

/-- Unfolded definition of `Matroid.MatroidIntersectionConjectureFor`. -/
lemma matroidIntersectionConjectureFor_def (α : Type u) : MatroidIntersectionConjectureFor α ↔
    ∀ M N : Matroid α, M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- Logical characterization of `Matroid.MatroidIntersectionConjectureFor`. -/
@[simp, grind =] theorem matroidIntersectionConjectureFor_iff (α : Type u) :
    MatroidIntersectionConjectureFor α ↔
      ∀ M N : Matroid α, M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- **Global Matroid Intersection Conjecture** in universe `u` (standard Lean axioms `Prop`). -/
def MatroidIntersectionConjecture : Prop := ∀ α : Type u, MatroidIntersectionConjectureFor α

/-- Unfolded definition of `Matroid.MatroidIntersectionConjecture`. -/
lemma matroidIntersectionConjecture_def :
    MatroidIntersectionConjecture.{u} ↔ ∀ α : Type u, MatroidIntersectionConjectureFor α := Iff.rfl

/-- Logical characterization of `Matroid.MatroidIntersectionConjecture`. -/
@[simp, grind =] theorem matroidIntersectionConjecture_iff : MatroidIntersectionConjecture.{u} ↔
    ∀ (α : Type u) (M N : Matroid α), M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- **Finitary Matroid Intersection Conjecture on `α`** (Aharoni–Ziv 1998; standard Lean axioms
  `Prop`). -/
def FinitaryMatroidIntersectionConjectureFor (α : Type u) : Prop :=
  ∀ (M N : Matroid α) [M.Finitary] [N.Finitary], M.E = N.E → M.HasIntersectionProperty N

/-- Unfolded definition of `Matroid.FinitaryMatroidIntersectionConjectureFor`. -/
lemma finitaryMatroidIntersectionConjectureFor_def (α : Type u) :
    FinitaryMatroidIntersectionConjectureFor α ↔ ∀ (M N : Matroid α) [M.Finitary] [N.Finitary],
      M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- Logical characterization of `Matroid.FinitaryMatroidIntersectionConjectureFor`. -/
@[simp, grind =] theorem finitaryMatroidIntersectionConjectureFor_iff (α : Type u) :
    FinitaryMatroidIntersectionConjectureFor α ↔ ∀ (M N : Matroid α) [M.Finitary] [N.Finitary],
      M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- **Global Finitary Matroid Intersection Conjecture** in universe `u` (standard Lean axioms
  `Prop`). -/
def FinitaryMatroidIntersectionConjecture : Prop :=
  ∀ α : Type u, FinitaryMatroidIntersectionConjectureFor α

/-- Unfolded definition of `Matroid.FinitaryMatroidIntersectionConjecture`. -/
lemma finitaryMatroidIntersectionConjecture_def : FinitaryMatroidIntersectionConjecture.{u} ↔
    ∀ α : Type u, FinitaryMatroidIntersectionConjectureFor α := Iff.rfl

/-- Logical characterization of `Matroid.FinitaryMatroidIntersectionConjecture`. -/
@[simp, grind =] theorem finitaryMatroidIntersectionConjecture_iff :
    FinitaryMatroidIntersectionConjecture.{u} ↔
      ∀ (α : Type u) (M N : Matroid α) [M.Finitary] [N.Finitary],
        M.E = N.E → M.HasIntersectionProperty N := Iff.rfl

/-- Unconditional standard Lean axioms validity of `MatroidIntersectionConjectureFor α` on every
  finite `α`. -/
theorem matroidIntersectionConjectureFor_of_finite (α : Type u) [Finite α] :
    MatroidIntersectionConjectureFor α :=
  fun M _ hMN ↦ let _ : M.Finite := ⟨Set.toFinite M.E⟩; hasIntersectionProperty_of_finite hMN

/-- `MatroidIntersectionConjectureFor α` implies `FinitaryMatroidIntersectionConjectureFor α`. -/
theorem MatroidIntersectionConjectureFor.finitary {α : Type u}
    (h : MatroidIntersectionConjectureFor α) : FinitaryMatroidIntersectionConjectureFor α :=
  fun M N _ _ hMN ↦ h M N hMN

/-- `MatroidIntersectionConjecture` implies `FinitaryMatroidIntersectionConjecture`. -/
theorem MatroidIntersectionConjecture.finitary
    (h : MatroidIntersectionConjecture.{u}) : FinitaryMatroidIntersectionConjecture.{u} :=
  fun α ↦ (h α).finitary

/-- Intended-domain infinite-matroid witness on `ℕ`: `(unifOn univ 1)✶` has infinite ground set,
is uniform, cofinitary, partitional, and NOT finitary, and satisfies `HasIntersectionProperty`
against every matroid `M : Matroid ℕ` on `univ`. -/
theorem exists_infinite_cofinitary_isUniform_not_finitary :
    ∃ U : Matroid ℕ,
      U.E.Infinite ∧ U.IsUniform ∧ U.Cofinitary ∧ U.IsPartitional ∧ ¬ U.Finitary ∧
        ∀ M : Matroid ℕ, M.E = U.E → M.HasIntersectionProperty U := by
  refine ⟨(unifOn (univ : Set ℕ) 1)✶, ?_, (isUniform_unifOn univ 1).dual, inferInstance,
    ((isUniform_unifOn univ 1).dual).isPartitional,
    not_finitary_unifOn_dual_of_infinite infinite_univ (le_refl 1),
    fun M hMU ↦ ((isUniform_unifOn univ 1).dual).hasIntersectionProperty_right hMU⟩
  rw [dual_ground, unifOn_ground]; exact infinite_univ

end IntersectionProperty

end Matroid
