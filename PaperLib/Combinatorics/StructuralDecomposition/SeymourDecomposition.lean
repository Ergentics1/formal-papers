/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.RegularMatroid

/-!
# Binary Cycle Spaces, Binary Sums, and Seymour Decomposability

This module develops the theory of binary cycle spaces, binary matroid sums (`1`-sums, valid
`2`-sums, and valid `3`-sums), and the inductive class `Matroid.IsSeymourDecomposable` of matroids
built from finite graphic matroids, finite cographic matroids, and copies of $R_{10}$ via
isomorphisms and `1`-, `2`-, and `3`-sums, together with the one-step structural dichotomy for
Seymour-decomposable matroids, base-case witnesses, and non-regular sharpness counterexamples
($U_{2,4}$ and $F_7$).

## Main declarations

- Binary cycle spaces & binary sums: `Matroid.supportSubmodule`, `Matroid.ofBinaryCycleSpace`,
  `Matroid.ofBinaryCycleSpace_ground`, `Matroid.isBinary_ofBinaryCycleSpace`,
  `Matroid.ofBinaryCycleSpace_indep_iff`, `Matroid.ofBinaryCycleSpace_rk_add_finrank`,
  `Matroid.ofBinaryCycleSpace_rank_add_finrank`, `Matroid.binaryCycleSpace`,
  `Matroid.ofBinaryCycleSpace_binaryCycleSpace_eq`, `Matroid.zeroExt`,
  `Matroid.binarySumCycleSpace`, `Matroid.binarySum`, `Matroid.binarySum_ground`,
  `Matroid.isBinary_binarySum`, `Matroid.binarySum_comm`, `Matroid.binarySum_eq_disjointSum`.
- Valid `2`-sums, `3`-sums, and Seymour decomposability: `Matroid.IsBinaryTwoSum`,
  `Matroid.IsBinaryTwoSum.ground_eq_union`, `Matroid.IsBinaryTwoSum.disjoint_sdiff`,
  `Matroid.IsBinaryTwoSum.rk_add_rk_le_rank_add_one`, `Matroid.IsBinaryTwoSum.two_le_ncard_left`,
  `Matroid.IsBinaryTwoSum.two_le_ncard_right`, `Matroid.IsBinaryTwoSum.sdiff_eq_compl`,
  `Matroid.exists_isBinaryTwoSum`, `Matroid.exists_not_isBinaryTwoSum`,
  `Matroid.IsBinaryThreeSum`, `Matroid.IsBinaryThreeSum.ncard_ground_add_six`,
  `Matroid.IsBinaryThreeSum.ncard_ground_eq`, `Matroid.IsBinaryThreeSum.eight_le_ncard_ground`,
  `Matroid.exists_isBinaryThreeSum`, `Matroid.exists_not_isBinaryThreeSum`,
  `Matroid.IsSeymourDecomposable`, `Matroid.Iso.isSeymourDecomposable_iff`,
  `Matroid.IsIso.isSeymourDecomposable_iff`, `Matroid.IsSeymourDecomposable.finite`,
  `Matroid.IsSeymourDecomposable.isBinary`,
  `Matroid.IsSeymourDecomposable.exists_basic_or_sum_decomposition`.
- Base cases & sharpness counterexamples: `Matroid.isSeymourDecomposable_cycleMatroid`,
  `Matroid.isSeymourDecomposable_bondMatroid`, `Matroid.isSeymourDecomposable_matroidR10`,
  `Matroid.isSeymourDecomposable_freeOn`,
  `Matroid.isSeymourDecomposable_disjointSum_freeOn_matroidR10`,
  `Matroid.not_isSeymourDecomposable_unif_two_four`,
  `Matroid.not_isSeymourDecomposable_fanoMatroid`.
-/

@[expose] public section

open Set Function Submodule
open scoped Graph symmDiff

namespace Matroid

/-! ### 1. Binary Cycle Spaces and Binary Sums -/

section BinaryCycleSpace

variable {α : Type*}

/-- The `ZMod 2`-submodule of functions `z : E → ZMod 2` whose support is contained in `A`. -/
def supportSubmodule (E A : Set α) : Submodule (ZMod 2) (E → ZMod 2) where
  carrier := {z : E → ZMod 2 | ∀ e : E, z e ≠ 0 → (e : α) ∈ A}
  add_mem' {x y} hx hy e he := by
    by_contra hA
    have hx0 : x e = 0 := by_contra fun h ↦ hA (hx e h)
    have hy0 : y e = 0 := by_contra fun h ↦ hA (hy e h)
    exact he (by simp [hx0, hy0])
  zero_mem' _ h := (h rfl).elim
  smul_mem' _ _ hx e he := hx e fun hx0 ↦ he (by simp [hx0])

/-- Membership in `supportSubmodule E A` means every nonzero coordinate lies in `A`. -/
@[simp]
theorem mem_supportSubmodule {E A : Set α} {z : E → ZMod 2} :
    z ∈ supportSubmodule E A ↔ ∀ e : E, z e ≠ 0 → (e : α) ∈ A := Iff.rfl

/-- The binary matroid on `E : Set α` determined by a cycle space `Z ≤ (E → ZMod 2)`, realized
as the `ZMod 2`-vector matroid of quotient coordinate vectors `e ↦ Pi.single e 1 + Z`. -/
noncomputable def ofBinaryCycleSpace (E : Set α) (Z : Submodule (ZMod 2) (E → ZMod 2)) :
    Matroid α := by
  classical
  exact vectorMatroid (ZMod 2)
    (fun e ↦ if he : e ∈ E then Submodule.Quotient.mk (p := Z) (Pi.single ⟨e, he⟩ 1) else 0) E

/-- The ground set of `ofBinaryCycleSpace E Z` is `E`. -/
@[simp]
theorem ofBinaryCycleSpace_ground (E : Set α) (Z : Submodule (ZMod 2) (E → ZMod 2)) :
    (ofBinaryCycleSpace E Z).E = E := rfl

/-- Every matroid `ofBinaryCycleSpace E Z` is binary. -/
theorem isBinary_ofBinaryCycleSpace (E : Set α) (Z : Submodule (ZMod 2) (E → ZMod 2)) :
    (ofBinaryCycleSpace E Z).IsBinary :=
  vectorMatroid_isRepresentableOver (ZMod 2) _ E

private lemma zmod_two_eq_one_of_ne_zero {x : ZMod 2} (hx : x ≠ 0) : x = 1 := by
  fin_cases x
  · exact (hx rfl).elim
  · rfl

private lemma ofBinaryCycleSpace_congr {E₁ E₂ : Set α} (hE : E₁ = E₂)
    {Z₁ : Submodule (ZMod 2) (E₁ → ZMod 2)} {Z₂ : Submodule (ZMod 2) (E₂ → ZMod 2)}
    (hZ : ∀ z : E₁ → ZMod 2, z ∈ Z₁ ↔ (fun x : E₂ ↦ z ⟨x.1, hE.symm.subset x.2⟩) ∈ Z₂) :
    ofBinaryCycleSpace E₁ Z₁ = ofBinaryCycleSpace E₂ Z₂ := by
  subst hE; exact congr_arg (ofBinaryCycleSpace E₁) (Submodule.ext hZ)

private noncomputable def extendSubLinear {E A : Set α} :
    (A → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun g e := by classical exact if h : (e : α) ∈ A then g ⟨e.1, h⟩ else 0
  map_add' _ _ := by classical ext e; by_cases h : (e : α) ∈ A <;> simp [h]
  map_smul' _ _ := by classical ext e; by_cases h : (e : α) ∈ A <;> simp [h]

private lemma extendSubLinear_apply_of_mem {E A : Set α} (g : A → ZMod 2) {e : E}
    (he : (e : α) ∈ A) : extendSubLinear g e = g ⟨e.1, he⟩ := by
  classical simp [extendSubLinear, he]

private lemma extendSubLinear_apply_of_notMem {E A : Set α} (g : A → ZMod 2) {e : E}
    (he : (e : α) ∉ A) : extendSubLinear g e = 0 := by
  classical simp [extendSubLinear, he]

private lemma sum_smul_single_eq_extendSubLinear {E A : Set α} [DecidableEq E]
    (hA : A ⊆ E) [Fintype A] (g : A → ZMod 2) :
    ∑ x : A, g x • (Pi.single ⟨x.1, hA x.2⟩ (1 : ZMod 2) : E → ZMod 2) =
      extendSubLinear g := by
  ext e
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  by_cases he : (e : α) ∈ A
  · rw [extendSubLinear_apply_of_mem g he, Finset.sum_eq_single (⟨e.1, he⟩ : A)
      (fun x _ hx ↦ by
        simp [show e ≠ ⟨x.1, hA x.2⟩ from fun h ↦ hx (Subtype.ext (congr_arg Subtype.val h).symm)])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp
  · rw [extendSubLinear_apply_of_notMem g he]
    exact Finset.sum_eq_zero fun x _ ↦ by
      simp [show e ≠ ⟨x.1, hA x.2⟩ from fun h ↦ he (by rw [congr_arg Subtype.val h]; exact x.2)]

/-- On a finite ground set `E`, a subset `I` is independent in `ofBinaryCycleSpace E Z` if and
only if `I ⊆ E` and no nonzero vector in `Z` is supported inside `I`. -/
theorem ofBinaryCycleSpace_indep_iff {E : Set α} [Finite E]
    {Z : Submodule (ZMod 2) (E → ZMod 2)} {I : Set α} :
    (ofBinaryCycleSpace E Z).Indep I ↔
      I ⊆ E ∧ ∀ z ∈ Z, (∀ e : E, z e ≠ 0 → (e : α) ∈ I) → z = 0 := by
  classical
  rw [ofBinaryCycleSpace, vectorMatroid_indep_iff]
  refine and_congr_right fun hIE ↦ ?_
  let _ : Fintype I := ((Set.toFinite E).subset hIE).fintype
  have hmk : ∀ x : I,
      (if he : (x : α) ∈ E then Submodule.Quotient.mk (p := Z) (Pi.single ⟨x.1, he⟩ 1) else 0) =
        Submodule.mkQ Z (Pi.single ⟨x.1, hIE x.2⟩ 1) := fun x ↦ by simp [hIE x.2]
  simp_rw [hmk]; rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli z hz hsupp
    let g : I → ZMod 2 := fun x ↦ z ⟨x.1, hIE x.2⟩
    have hzg : extendSubLinear g = z := funext fun e ↦ by
      by_cases he : (e : α) ∈ I
      · exact extendSubLinear_apply_of_mem g he
      · rw [extendSubLinear_apply_of_notMem g he]
        exact (by_contra fun h ↦ he (hsupp e h) : z e = 0).symm
    have hsum0 : ∑ x : I, g x • Submodule.mkQ Z (Pi.single ⟨x.1, hIE x.2⟩ (1 : ZMod 2)) = 0 := by
      rw [← Finset.sum_congr rfl (fun x _ ↦ map_smul (Submodule.mkQ Z) (g x) _), ← map_sum,
        sum_smul_single_eq_extendSubLinear hIE g, hzg]
      exact (Submodule.Quotient.mk_eq_zero Z).mpr hz
    have hg0 := hli g hsum0
    rw [← hzg]; ext e
    by_cases he : (e : α) ∈ I
    · rw [extendSubLinear_apply_of_mem g he, hg0 ⟨e.1, he⟩]; rfl
    · exact extendSubLinear_apply_of_notMem g he
  · intro hZ g hsum x
    have hmem : extendSubLinear (E := E) g ∈ Z := by
      rw [← Submodule.Quotient.mk_eq_zero Z, ← sum_smul_single_eq_extendSubLinear hIE g]
      change Submodule.mkQ Z _ = 0
      rw [map_sum]; simpa only [map_smul] using hsum
    have h0 := hZ _ hmem fun e he ↦ by
      by_contra hnot; exact he (extendSubLinear_apply_of_notMem g hnot)
    have hx0 := congr_fun h0 ⟨x.1, hIE x.2⟩
    rwa [extendSubLinear_apply_of_mem g (e := ⟨x.1, hIE x.2⟩) x.2] at hx0

/-- Rank-nullity formula on subsets of `ofBinaryCycleSpace E Z`: for finite `E` and `A ⊆ E`,
`(ofBinaryCycleSpace E Z).rk A + dim(Z ⊓ supportSubmodule E A) = A.ncard`. -/
theorem ofBinaryCycleSpace_rk_add_finrank {E : Set α} [Finite E]
    (Z : Submodule (ZMod 2) (E → ZMod 2)) {A : Set α} (hA : A ⊆ E) :
    (ofBinaryCycleSpace E Z).rk A +
      Module.finrank (ZMod 2) ↥(Z ⊓ supportSubmodule E A) = A.ncard := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype A := ((Set.toFinite E).subset hA).fintype
  let φ : (A → ZMod 2) →ₗ[ZMod 2] ((E → ZMod 2) ⧸ Z) :=
    (Submodule.mkQ Z).comp (extendSubLinear (E := E) (A := A))
  have hrange : LinearMap.range φ =
      Submodule.span (ZMod 2)
        ((fun e ↦ if he : e ∈ E then Submodule.Quotient.mk (p := Z) (Pi.single ⟨e, he⟩ 1)
          else 0) '' A) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
    · rintro _ ⟨g, rfl⟩
      have hφg : φ g = ∑ x : A, g x •
          (if he : (x : α) ∈ E then Submodule.Quotient.mk (p := Z) (Pi.single ⟨x.1, he⟩ 1)
            else 0) := by
        change Submodule.mkQ Z (extendSubLinear g) = _
        rw [← sum_smul_single_eq_extendSubLinear hA g, map_sum]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simp only [map_smul, hA x.2, ↓reduceDIte]; rfl
      rw [hφg]
      exact Submodule.sum_mem _ fun x _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨x.1, x.2, rfl⟩)
    · rintro _ ⟨a, haA, rfl⟩
      refine ⟨Pi.single ⟨a, haA⟩ (1 : ZMod 2), ?_⟩
      change Submodule.Quotient.mk (p := Z) (extendSubLinear (Pi.single ⟨a, haA⟩ 1)) = _
      simp only [hA haA, ↓reduceDIte]; congr 1; ext e
      by_cases he : (e : α) ∈ A
      · rw [extendSubLinear_apply_of_mem _ he, Pi.single_apply, Pi.single_apply]
        simp [Subtype.ext_iff]
      · rw [extendSubLinear_apply_of_notMem _ he, Pi.single_apply]
        simp [show e ≠ ⟨a, hA haA⟩ from fun h ↦ he (by rw [congr_arg Subtype.val h]; exact haA)]
  have hrk : (ofBinaryCycleSpace E Z).rk A = Module.finrank (ZMod 2) ↥(LinearMap.range φ) := by
    have h1 := vectorMatroid_rk_eq_finrank (ZMod 2)
      (fun e ↦ if he : e ∈ E then Submodule.Quotient.mk (p := Z) (Pi.single ⟨e, he⟩ 1) else 0) E A
    rw [inter_eq_self_of_subset_left hA] at h1
    change (ofBinaryCycleSpace E Z).rk A = _ at h1; rw [h1, hrange]
  have hrec : ∀ z : ↥(Z ⊓ supportSubmodule E A),
      extendSubLinear (E := E) (fun x : A ↦ z.1 ⟨x.1, hA x.2⟩) = z.1 := fun z ↦ funext fun e ↦ by
    by_cases he : (e : α) ∈ A
    · exact extendSubLinear_apply_of_mem _ he
    · rw [extendSubLinear_apply_of_notMem _ he]
      exact (by_contra fun h ↦ he (z.2.2 e h) : z.1 e = 0).symm
  let eKer : ↥(LinearMap.ker φ) ≃ₗ[ZMod 2] ↥(Z ⊓ supportSubmodule E A) :=
    { toFun := fun g ↦ ⟨extendSubLinear g.1,
        ⟨(Submodule.Quotient.mk_eq_zero Z).mp g.2, fun e he ↦ by
          by_contra hnot; exact he (extendSubLinear_apply_of_notMem g.1 hnot)⟩⟩
      invFun := fun z ↦ ⟨fun x ↦ z.1 ⟨x.1, hA x.2⟩, by
        change Submodule.mkQ Z (extendSubLinear _) = 0
        rw [hrec z]; exact (Submodule.Quotient.mk_eq_zero Z).mpr z.2.1⟩
      left_inv := fun g ↦ Subtype.ext <| funext fun x ↦ extendSubLinear_apply_of_mem g.1 x.2
      right_inv := fun z ↦ Subtype.ext (hrec z)
      map_add' := fun _ _ ↦ Subtype.ext (map_add extendSubLinear _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (map_smul extendSubLinear _ _) }
  have hdim := LinearMap.finrank_range_add_finrank_ker φ
  rw [← hrk, eKer.finrank_eq, Module.finrank_pi, Set.fintypeCard_eq_ncard A] at hdim
  exact hdim

/-- Global rank-nullity formula for `ofBinaryCycleSpace E Z` on a finite ground set `E`. -/
theorem ofBinaryCycleSpace_rank_add_finrank {E : Set α} [Finite E]
    (Z : Submodule (ZMod 2) (E → ZMod 2)) :
    (ofBinaryCycleSpace E Z).rank + Module.finrank (ZMod 2) ↥Z = E.ncard := by
  have h := ofBinaryCycleSpace_rk_add_finrank Z (A := E) Subset.rfl
  have htop : supportSubmodule E E = ⊤ := eq_top_iff.mpr fun _ _ e _ ↦ e.2
  have hrk : (ofBinaryCycleSpace E Z).rk E = (ofBinaryCycleSpace E Z).rank := by
    simpa only [ofBinaryCycleSpace_ground] using (ofBinaryCycleSpace E Z).rk_ground
  rwa [htop, inf_top_eq, hrk] at h

/-- The binary cycle space of a matroid `M`: the `ZMod 2`-submodule of `M.E → ZMod 2` spanned by
the indicator vectors of finite circuits of `M`. -/
noncomputable def binaryCycleSpace (M : Matroid α) : Submodule (ZMod 2) (M.E → ZMod 2) := by
  classical
  exact Submodule.span (ZMod 2)
    {z : M.E → ZMod 2 | ∃ C : Set α, M.IsCircuit C ∧ C.Finite ∧
      ∀ e : M.E, z e = if (e : α) ∈ C then 1 else 0}

private lemma mem_binaryCycleSpace_of_isCircuit {M : Matroid α} {C : Set α}
    (hC : M.IsCircuit C) (hCfin : C.Finite) {z : M.E → ZMod 2}
    (hz : ∀ e : M.E, z e ≠ 0 ↔ (e : α) ∈ C) : z ∈ M.binaryCycleSpace := by
  classical
  refine Submodule.subset_span ⟨C, hC, hCfin, fun e ↦ ?_⟩
  by_cases he : (e : α) ∈ C
  · simp [he, zmod_two_eq_one_of_ne_zero ((hz e).mpr he)]
  · simp [he, not_not.mp ((hz e).not.mpr he)]

private lemma binaryCycleSpace_eq_ker {M : Matroid α} [M.Finite]
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {v : α → V}
    (hMv : M = vectorMatroid (ZMod 2) v M.E) [Fintype M.E] :
    M.binaryCycleSpace =
      LinearMap.ker ({ toFun := fun z : M.E → ZMod 2 ↦ ∑ e : M.E, z e • v e.1
                       map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
                       map_smul' := fun _ _ ↦ by
                         simp [Finset.smul_sum, smul_smul] } : (M.E → ZMod 2) →ₗ[ZMod 2] V) := by
  classical
  let L : (M.E → ZMod 2) →ₗ[ZMod 2] V :=
    { toFun := fun z ↦ ∑ e : M.E, z e • v e.1
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }
  have hle : M.binaryCycleSpace ≤ LinearMap.ker L := by
    refine Submodule.span_le.mpr ?_
    rintro z ⟨C, hC, hCfin, hz⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker]
    have hCE : C ⊆ M.E := hC.subset_ground
    have hdep : ¬ LinearIndependent (ZMod 2) (fun x : C ↦ v x.1) := fun hli ↦
      hC.not_indep (hMv ▸ ⟨hCE, hli⟩)
    rw [linearIndependent_iff'] at hdep; push Not at hdep
    obtain ⟨s, g, hsum, x₀, hx₀s, hx₀_ne⟩ := hdep
    let _ : Fintype C := hCfin.fintype
    let s' : Finset C := s.filter fun x ↦ g x ≠ 0
    have hsum_s' : ∑ x ∈ s', v x.1 = 0 := by
      have h0 : ∑ x ∈ s.filter (fun x ↦ ¬ g x ≠ 0), g x • v x.1 = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by rw [not_not.mp (Finset.mem_filter.mp hx).2, zero_smul]
      rw [← (by rw [← hsum, ← Finset.sum_filter_add_sum_filter_not s (fun x ↦ g x ≠ 0), h0,
        add_zero] : ∑ x ∈ s', g x • v x.1 = 0)]
      exact Finset.sum_congr rfl fun x hx ↦ by
        rw [zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp hx).2, one_smul]
    have hs'_univ : s' = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦ by
      by_contra hy
      let f : s' → ↑(C \ {y.1}) := fun w ↦
        ⟨w.1.1, w.1.2, fun h ↦ hy ((Subtype.ext h : w.1 = y) ▸ w.2)⟩
      have hli : LinearIndependent (ZMod 2) (fun w : s' ↦ v w.1.1) :=
        ((hMv ▸ hC.sdiff_singleton_indep y.2).2).comp f fun _ _ h ↦
          Subtype.ext (Subtype.ext (Subtype.mk.inj h))
      have h0 : ∑ w : s', (1 : ZMod 2) • v w.1.1 = 0 := by
        simpa [one_smul, Finset.sum_attach s' (fun x : C ↦ v x.1)] using hsum_s'
      exact one_ne_zero (linearIndependent_iff'.mp hli Finset.univ (fun _ ↦ 1) h0
        ⟨x₀, Finset.mem_filter.mpr ⟨hx₀s, hx₀_ne⟩⟩ (Finset.mem_univ _))
    rw [hs'_univ] at hsum_s'
    change ∑ e : M.E, z e • v e.1 = 0
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ (e : α) ∈ C)]
    have hnotC : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ (e : α) ∉ C), z e • v e.1 = 0 :=
      Finset.sum_eq_zero fun e he ↦ by simp [hz e, (Finset.mem_filter.mp he).2]
    rw [hnotC, add_zero, ← hsum_s']
    exact Finset.sum_bij (fun e he ↦ ⟨e.1, (Finset.mem_filter.mp he).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun x _ ↦ ⟨⟨x.1, hCE x.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Subtype.ext rfl⟩)
      fun e he ↦ by simp [hz e, (Finset.mem_filter.mp he).2]
  refine le_antisymm hle fun z hz ↦ ?_
  suffices hstrong : ∀ n : ℕ, ∀ z : M.E → ZMod 2,
      z ∈ LinearMap.ker L → (Finset.univ.filter fun e : M.E ↦ z e ≠ 0).card = n →
      z ∈ M.binaryCycleSpace from hstrong _ z hz rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hz hcard
    let supp : Finset M.E := Finset.univ.filter fun e : M.E ↦ z e ≠ 0
    by_cases hemp : supp = ∅
    · have hz0 : z = 0 := funext fun e ↦ by_contra fun hne ↦
        Finset.notMem_empty e (hemp ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩)
      rw [hz0]; exact M.binaryCycleSpace.zero_mem
    · obtain ⟨e₀, he₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      let S : Set α := (↑) '' (supp : Set M.E)
      have hSE : S ⊆ M.E := by rintro _ ⟨e, -, rfl⟩; exact e.2
      have hdepS : M.Dep S := by
        rw [dep_iff, and_iff_left hSE, hMv, vectorMatroid_indep_iff, and_iff_right hSE]
        intro hli
        let _ : Fintype S := (M.ground_finite.subset hSE).fintype
        have hsumS : ∑ x : S, (1 : ZMod 2) • v x.1 = 0 := by
          have hLz : ∑ e : M.E, z e • v e.1 = 0 := hz
          have h0 : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ ¬ z e ≠ 0), z e • v e.1 = 0 :=
            Finset.sum_eq_zero fun e he ↦ by rw [not_not.mp (Finset.mem_filter.mp he).2, zero_smul]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ z e ≠ 0),
            h0, add_zero] at hLz
          rw [← hLz]
          exact Finset.sum_bij (fun x _ ↦ ⟨x.1, hSE x.2⟩)
            (fun x _ ↦ by
              obtain ⟨e, he, hex⟩ := x.2
              exact (Subtype.ext hex.symm : (⟨x.1, hSE x.2⟩ : M.E) = e) ▸ he)
            (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
            (fun e he ↦ ⟨⟨e.1, ⟨e, he, rfl⟩⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
            fun x _ ↦ by
              obtain ⟨e, he, hex⟩ := x.2
              have : (⟨x.1, hSE x.2⟩ : M.E) = e := Subtype.ext hex.symm
              rw [this, zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp he).2, hex]
        exact one_ne_zero (Fintype.linearIndependent_iff.mp hli (fun _ ↦ 1) hsumS
          ⟨e₀.1, ⟨e₀, he₀, rfl⟩⟩)
      obtain ⟨C, hCS, hC⟩ := hdepS.exists_isCircuit_subset
      let zC : M.E → ZMod 2 := fun e ↦ if (e : α) ∈ C then 1 else 0
      have hzC_mem : zC ∈ M.binaryCycleSpace :=
        mem_binaryCycleSpace_of_isCircuit hC (M.ground_finite.subset hC.subset_ground) fun e ↦ by
          by_cases h : (e : α) ∈ C <;> simp [zC, h]
      let supp' : Finset M.E := Finset.univ.filter fun e : M.E ↦ (z - zC) e ≠ 0
      have hss : supp' ⊂ supp := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun e he ↦ ?_, fun heq ↦ ?_⟩
        · have hne : z e - zC e ≠ 0 := (Finset.mem_filter.mp he).2
          by_cases heC : (e : α) ∈ C
          · obtain ⟨e', he', hee'⟩ := hCS heC
            have hze : z e ≠ 0 :=
              (Subtype.ext hee'.symm : e = e') ▸ (Finset.mem_filter.mp he').2
            exact (hne (by simp [zC, heC, zmod_two_eq_one_of_ne_zero hze])).elim
          · simp only [zC, heC, ↓reduceIte, sub_zero] at hne
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ e, hne⟩
        · obtain ⟨c₀, hc₀C⟩ := hC.nonempty
          obtain ⟨e₁, he₁, he₁c⟩ := hCS hc₀C
          have he₁' : e₁ ∈ supp' := heq ▸ he₁
          have hne : z e₁ - zC e₁ ≠ 0 := (Finset.mem_filter.mp he₁').2
          exact hne (by simp [zC, he₁c ▸ hc₀C,
            zmod_two_eq_one_of_ne_zero (Finset.mem_filter.mp he₁).2])
      have hz'_mem := ih supp'.card (hcard ▸ Finset.card_lt_card hss) (z - zC)
        ((LinearMap.ker L).sub_mem hz (hle hzC_mem)) rfl
      simpa [sub_add_cancel] using M.binaryCycleSpace.add_mem hz'_mem hzC_mem

/-- **Cycle-Space Reconstruction**: every finite binary matroid `M` is reconstructed from its
ground set and its binary cycle space `M.binaryCycleSpace`. -/
theorem ofBinaryCycleSpace_binaryCycleSpace_eq {M : Matroid α} [M.Finite] (hM : M.IsBinary) :
    ofBinaryCycleSpace M.E M.binaryCycleSpace = M := by
  classical
  obtain ⟨v, hMv⟩ := isBinary_iff.mp hM
  have : Finite M.E := M.ground_finite.to_subtype
  let _ : Fintype M.E := Fintype.ofFinite M.E
  have hker := binaryCycleSpace_eq_ker hMv
  refine ext_indep rfl fun I hIE ↦ ?_
  rw [ofBinaryCycleSpace_ground] at hIE
  have hInd : M.Indep I ↔ (vectorMatroid (ZMod 2) v M.E).Indep I :=
    eq_iff_iff.mp (congr_arg (fun N : Matroid α ↦ N.Indep I) hMv)
  rw [ofBinaryCycleSpace_indep_iff, and_iff_right hIE, hker, hInd, vectorMatroid_indep_iff,
    and_iff_right hIE]
  let _ : Fintype I := (M.ground_finite.subset hIE).fintype
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hK g hsum x
    let z : M.E → ZMod 2 := extendSubLinear g
    have hzK : ∑ e : M.E, z e • v e.1 = 0 := by
      have hnotI : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ (e : α) ∉ I), z e • v e.1 = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          rw [show z e = 0 from extendSubLinear_apply_of_notMem g (Finset.mem_filter.mp he).2,
            zero_smul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ (e : α) ∈ I),
        hnotI, add_zero, ← hsum]
      exact Finset.sum_bij (fun e he ↦ ⟨e.1, (Finset.mem_filter.mp he).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun y _ ↦ ⟨⟨y.1, hIE y.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩,
          Subtype.ext rfl⟩)
        fun e he ↦ by
          rw [show z e = g ⟨e.1, (Finset.mem_filter.mp he).2⟩ from
            extendSubLinear_apply_of_mem g (Finset.mem_filter.mp he).2]
    have hz0 := hK z hzK fun e he ↦ by
      by_contra hnot; exact he (extendSubLinear_apply_of_notMem g hnot)
    have hx0 := congr_fun hz0 ⟨x.1, hIE x.2⟩
    rwa [show z ⟨x.1, hIE x.2⟩ = g x from extendSubLinear_apply_of_mem g x.2] at hx0
  · intro hli z hzK hsupp
    let g : I → ZMod 2 := fun x ↦ z ⟨x.1, hIE x.2⟩
    have hsum : ∑ x : I, g x • v x.1 = 0 := by
      have hLz : ∑ e : M.E, z e • v e.1 = 0 := hzK
      have hnotI : ∑ e ∈ Finset.univ.filter (fun e : M.E ↦ (e : α) ∉ I), z e • v e.1 = 0 :=
        Finset.sum_eq_zero fun e he ↦ by
          have hz0 : z e = 0 := by_contra fun h ↦ (Finset.mem_filter.mp he).2 (hsupp e h)
          rw [hz0, zero_smul]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun e : M.E ↦ (e : α) ∈ I),
        hnotI, add_zero] at hLz
      rw [← hLz]
      exact Finset.sum_bij (fun x _ ↦ ⟨x.1, hIE x.2⟩)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩)
        (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
        (fun e he ↦ ⟨⟨e.1, (Finset.mem_filter.mp he).2⟩, Finset.mem_univ _, Subtype.ext rfl⟩)
        fun _ _ ↦ rfl
    have hg0 := hli g hsum
    ext e
    by_cases he : (e : α) ∈ I
    · exact hg0 ⟨e.1, he⟩
    · exact by_contra fun h ↦ he (hsupp e h)

/-- Zero-extension of a binary vector `x : E → ZMod 2` to the ambient carrier `α → ZMod 2`. -/
noncomputable def zeroExt {E : Set α} (x : E → ZMod 2) : α → ZMod 2 := by
  classical
  exact fun a ↦ if ha : a ∈ E then x ⟨a, ha⟩ else 0

@[simp]
theorem zeroExt_of_mem {E : Set α} (x : E → ZMod 2) {a : α} (ha : a ∈ E) :
    zeroExt x a = x ⟨a, ha⟩ := by
  classical simp [zeroExt, ha]

@[simp]
theorem zeroExt_of_notMem {E : Set α} (x : E → ZMod 2) {a : α} (ha : a ∉ E) :
    zeroExt x a = 0 := by
  classical simp [zeroExt, ha]

@[simp]
theorem zeroExt_zero {E : Set α} : zeroExt (0 : E → ZMod 2) = 0 := by
  ext a; by_cases ha : a ∈ E <;> simp [ha]

@[simp]
theorem zeroExt_add {E : Set α} (x y : E → ZMod 2) :
    zeroExt (x + y) = zeroExt x + zeroExt y := by
  ext a; by_cases ha : a ∈ E <;> simp [ha]

@[simp]
theorem zeroExt_smul {E : Set α} (c : ZMod 2) (x : E → ZMod 2) :
    zeroExt (c • x) = c • zeroExt x := by
  ext a; by_cases ha : a ∈ E <;> simp [ha]

/-- `zeroExt` is injective on `E → ZMod 2`. -/
theorem zeroExt_injective {E : Set α} : Injective (zeroExt (E := E)) := fun x y h ↦
  funext fun e ↦ by
    have he := congr_fun h e.1
    rwa [zeroExt_of_mem x e.2, zeroExt_of_mem y e.2] at he

/-- The cycle space of the binary sum of `M₁` and `M₂` on `M₁.E ∆ M₂.E`, consisting of all vectors
`z` whose zero-extension is the sum of zero-extensions of cycles of `M₁` and `M₂`. -/
noncomputable def binarySumCycleSpace (M₁ M₂ : Matroid α) :
    Submodule (ZMod 2) ((M₁.E ∆ M₂.E : Set α) → ZMod 2) where
  carrier := {z | ∃ x₁ ∈ M₁.binaryCycleSpace, ∃ x₂ ∈ M₂.binaryCycleSpace,
    zeroExt x₁ + zeroExt x₂ = zeroExt z}
  add_mem' := by
    rintro _ _ ⟨x₁, hx₁, x₂, hx₂, h₁⟩ ⟨y₁, hy₁, y₂, hy₂, h₂⟩
    refine ⟨x₁ + y₁, M₁.binaryCycleSpace.add_mem hx₁ hy₁,
      x₂ + y₂, M₂.binaryCycleSpace.add_mem hx₂ hy₂, ?_⟩
    simp only [zeroExt_add]; rw [← h₁, ← h₂]; abel
  zero_mem' := ⟨0, M₁.binaryCycleSpace.zero_mem, 0, M₂.binaryCycleSpace.zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨x₁, hx₁, x₂, hx₂, h⟩
    refine ⟨c • x₁, M₁.binaryCycleSpace.smul_mem c hx₁,
      c • x₂, M₂.binaryCycleSpace.smul_mem c hx₂, ?_⟩
    simp only [zeroExt_smul, ← smul_add, h]

/-- Membership characterization for `binarySumCycleSpace`. -/
theorem mem_binarySumCycleSpace {M₁ M₂ : Matroid α}
    {z : (M₁.E ∆ M₂.E : Set α) → ZMod 2} :
    z ∈ binarySumCycleSpace M₁ M₂ ↔
      ∃ x₁ ∈ M₁.binaryCycleSpace, ∃ x₂ ∈ M₂.binaryCycleSpace,
        zeroExt x₁ + zeroExt x₂ = zeroExt z := Iff.rfl

/-- The binary sum `M₁ ∆ M₂` of two matroids `M₁` and `M₂` on `M₁.E ∆ M₂.E`, defined as the binary
matroid of `binarySumCycleSpace M₁ M₂`. -/
noncomputable def binarySum (M₁ M₂ : Matroid α) : Matroid α :=
  ofBinaryCycleSpace (M₁.E ∆ M₂.E) (binarySumCycleSpace M₁ M₂)

/-- The ground set of `binarySum M₁ M₂` is `M₁.E ∆ M₂.E`. -/
@[simp]
theorem binarySum_ground (M₁ M₂ : Matroid α) : (binarySum M₁ M₂).E = M₁.E ∆ M₂.E := rfl

/-- The binary sum of any two matroids is binary. -/
theorem isBinary_binarySum (M₁ M₂ : Matroid α) : (binarySum M₁ M₂).IsBinary :=
  isBinary_ofBinaryCycleSpace _ _

/-- The binary sum operation is commutative. -/
theorem binarySum_comm (M₁ M₂ : Matroid α) : binarySum M₁ M₂ = binarySum M₂ M₁ := by
  have hcomm : M₁.E ∆ M₂.E = M₂.E ∆ M₁.E := symmDiff_comm M₁.E M₂.E
  refine ofBinaryCycleSpace_congr hcomm fun z ↦ ?_
  have hzExt : zeroExt (fun x : (M₂.E ∆ M₁.E : Set α) ↦ z ⟨x.1, hcomm.symm.subset x.2⟩) =
      zeroExt z := by
    ext a
    by_cases ha : a ∈ M₁.E ∆ M₂.E
    · have ha' : a ∈ M₂.E ∆ M₁.E := by rwa [← hcomm]
      simp [ha, ha']
    · have ha' : a ∉ M₂.E ∆ M₁.E := by rwa [← hcomm]
      simp [ha, ha']
  simp only [mem_binarySumCycleSpace, hzExt]
  exact ⟨fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦ ⟨x₂, hx₂, x₁, hx₁, by rwa [add_comm]⟩,
    fun ⟨x₂, hx₂, x₁, hx₁, h⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, by rwa [add_comm]⟩⟩

/-- When two finite binary matroids have disjoint ground sets, their binary sum coincides with
their disjoint direct sum `M₁.disjointSum M₂ hdisj`. -/
theorem binarySum_eq_disjointSum {M₁ M₂ : Matroid α} [M₁.Finite] [M₂.Finite]
    (h₁ : M₁.IsBinary) (h₂ : M₂.IsBinary) (hdisj : Disjoint M₁.E M₂.E) :
    binarySum M₁ M₂ = M₁.disjointSum M₂ hdisj := by
  have hE : M₁.E ∆ M₂.E = M₁.E ∪ M₂.E := hdisj.symmDiff_eq_sup
  have : Finite (M₁.E ∆ M₂.E : Set α) := (hE ▸ M₁.ground_finite.union M₂.ground_finite).to_subtype
  have : Finite M₁.E := M₁.ground_finite.to_subtype
  have : Finite M₂.E := M₂.ground_finite.to_subtype
  refine ext_indep (by rw [binarySum_ground, disjointSum_ground_eq, hE]) fun I hIE ↦ ?_
  rw [binarySum_ground] at hIE
  have hIU : I ⊆ M₁.E ∪ M₂.E := hE ▸ hIE
  have hInd₁ : M₁.Indep (I ∩ M₁.E) ↔
      (ofBinaryCycleSpace M₁.E M₁.binaryCycleSpace).Indep (I ∩ M₁.E) :=
    eq_iff_iff.mp (congr_arg (fun N : Matroid α ↦ N.Indep (I ∩ M₁.E))
      (ofBinaryCycleSpace_binaryCycleSpace_eq h₁).symm)
  have hInd₂ : M₂.Indep (I ∩ M₂.E) ↔
      (ofBinaryCycleSpace M₂.E M₂.binaryCycleSpace).Indep (I ∩ M₂.E) :=
    eq_iff_iff.mp (congr_arg (fun N : Matroid α ↦ N.Indep (I ∩ M₂.E))
      (ofBinaryCycleSpace_binaryCycleSpace_eq h₂).symm)
  rw [binarySum, ofBinaryCycleSpace_indep_iff, and_iff_right hIE,
    disjointSum_indep_iff, and_iff_left hIU, hInd₁, hInd₂,
    ofBinaryCycleSpace_indep_iff, ofBinaryCycleSpace_indep_iff,
    and_iff_right inter_subset_right, and_iff_right inter_subset_right]
  have hlift : ∀ {E' : Set α} (hsub : E' ⊆ M₁.E ∆ M₂.E) (x : E' → ZMod 2),
      zeroExt x = zeroExt (fun e : (M₁.E ∆ M₂.E : Set α) ↦ zeroExt x e.1) := fun {E'} hsub x ↦ by
    ext a
    by_cases ha : a ∈ E'
    · simp [ha, hsub ha]
    · by_cases ha' : a ∈ M₁.E ∆ M₂.E <;> simp [ha, ha']
  constructor
  · intro hZ
    refine ⟨fun x₁ hx₁ hsupp₁ ↦ ?_, fun x₂ hx₂ hsupp₂ ↦ ?_⟩
    · let z : (M₁.E ∆ M₂.E : Set α) → ZMod 2 := fun e ↦ zeroExt x₁ e.1
      have hz_ext : zeroExt x₁ + zeroExt (0 : M₂.E → ZMod 2) = zeroExt z := by
        rw [zeroExt_zero, add_zero]; exact hlift (hE.symm ▸ subset_union_left) x₁
      have hz0 := hZ z ⟨x₁, hx₁, 0, M₂.binaryCycleSpace.zero_mem, hz_ext⟩ fun e he ↦ by
        by_cases he1 : (e : α) ∈ M₁.E
        · exact (hsupp₁ ⟨e.1, he1⟩ (by simpa [z, he1] using he)).1
        · exact (he (by simp [z, he1])).elim
      rw [hz0, zeroExt_zero, zeroExt_zero, add_zero] at hz_ext
      exact zeroExt_injective (hz_ext.trans zeroExt_zero.symm)
    · let z : (M₁.E ∆ M₂.E : Set α) → ZMod 2 := fun e ↦ zeroExt x₂ e.1
      have hz_ext : zeroExt (0 : M₁.E → ZMod 2) + zeroExt x₂ = zeroExt z := by
        rw [zeroExt_zero, zero_add]; exact hlift (hE.symm ▸ subset_union_right) x₂
      have hz0 := hZ z ⟨0, M₁.binaryCycleSpace.zero_mem, x₂, hx₂, hz_ext⟩ fun e he ↦ by
        by_cases he2 : (e : α) ∈ M₂.E
        · exact (hsupp₂ ⟨e.1, he2⟩ (by simpa [z, he2] using he)).1
        · exact (he (by simp [z, he2])).elim
      rw [hz0, zeroExt_zero, zeroExt_zero, zero_add] at hz_ext
      exact zeroExt_injective (hz_ext.trans zeroExt_zero.symm)
  · rintro ⟨hZ₁, hZ₂⟩ z ⟨x₁, hx₁, x₂, hx₂, hxz⟩ hsupp
    have hx₁0 : x₁ = 0 := hZ₁ x₁ hx₁ fun e he ↦ by
      have heD : (e : α) ∈ M₁.E ∆ M₂.E := hE ▸ Or.inl e.2
      have hval := congr_fun hxz e.1
      simp only [Pi.add_apply, zeroExt_of_mem _ e.2,
        zeroExt_of_notMem _ (disjoint_left.mp hdisj e.2), add_zero, zeroExt_of_mem _ heD] at hval
      exact ⟨hsupp ⟨e.1, heD⟩ (hval ▸ he), e.2⟩
    have hx₂0 : x₂ = 0 := hZ₂ x₂ hx₂ fun e he ↦ by
      have heD : (e : α) ∈ M₁.E ∆ M₂.E := hE ▸ Or.inr e.2
      have hval := congr_fun hxz e.1
      simp only [Pi.add_apply, zeroExt_of_notMem _ (disjoint_right.mp hdisj e.2),
        zeroExt_of_mem _ e.2, zero_add, zeroExt_of_mem _ heD] at hval
      exact ⟨hsupp ⟨e.1, heD⟩ (hval ▸ he), e.2⟩
    rw [hx₁0, hx₂0, zeroExt_zero, zeroExt_zero, add_zero] at hxz
    exact zeroExt_injective (hxz.symm.trans zeroExt_zero.symm)

end BinaryCycleSpace

/-! ### 2. Valid 2-Sums, Valid 3-Sums, and `IsSeymourDecomposable` -/

section SumsAndDecomposable

section TwoAndThreeSums

variable {α : Type*}

/-- Valid `2`-sum predicate: `M₁` and `M₂` are finite binary matroids overlapping in a single
element `p` that is neither a loop nor a coloop of either summand, with `|E(M₁)|, |E(M₂)| ≥ 3`. -/
def IsBinaryTwoSum (M₁ M₂ : Matroid α) (p : α) : Prop :=
  M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = {p} ∧
    3 ≤ M₁.E.ncard ∧ 3 ≤ M₂.E.ncard ∧
    ¬ M₁.IsLoop p ∧ ¬ M₁.IsColoop p ∧ ¬ M₂.IsLoop p ∧ ¬ M₂.IsColoop p

/-- Unfolded definition of `Matroid.IsBinaryTwoSum`. -/
theorem isBinaryTwoSum_def (M₁ M₂ : Matroid α) (p : α) :
    IsBinaryTwoSum M₁ M₂ p =
      (M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = {p} ∧
        3 ≤ M₁.E.ncard ∧ 3 ≤ M₂.E.ncard ∧
        ¬ M₁.IsLoop p ∧ ¬ M₁.IsColoop p ∧ ¬ M₂.IsLoop p ∧ ¬ M₂.IsColoop p) := rfl

/-- Logical characterization of `Matroid.IsBinaryTwoSum`. -/
theorem isBinaryTwoSum_iff {M₁ M₂ : Matroid α} {p : α} :
    IsBinaryTwoSum M₁ M₂ p ↔
      M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = {p} ∧
        3 ≤ M₁.E.ncard ∧ 3 ≤ M₂.E.ncard ∧
        ¬ M₁.IsLoop p ∧ ¬ M₁.IsColoop p ∧ ¬ M₂.IsLoop p ∧ ¬ M₂.IsColoop p := Iff.rfl

private lemma IsBinaryTwoSum.mem_ground_left {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : p ∈ M₁.E :=
  (h.2.2.2.2.1.symm.subset rfl).1

private lemma IsBinaryTwoSum.mem_ground_right {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : p ∈ M₂.E :=
  (h.2.2.2.2.1.symm.subset rfl).2

/-- The ground set of a valid `2`-sum along `p` is the union of `M₁.E \ {p}` and `M₂.E \ {p}`. -/
theorem IsBinaryTwoSum.ground_eq_union {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂).E = (M₁.E \ {p}) ∪ (M₂.E \ {p}) := by
  ext a
  simp only [binarySum_ground, Set.mem_symmDiff, mem_union, mem_sdiff, mem_singleton_iff]
  have hinter : a ∈ M₁.E ∧ a ∈ M₂.E ↔ a = p := by
    rw [← mem_inter_iff, h.2.2.2.2.1, mem_singleton_iff]
  tauto

/-- In a valid `2`-sum along `p`, the two reduced sides `M₁.E \ {p}` and `M₂.E \ {p}` are
disjoint. -/
theorem IsBinaryTwoSum.disjoint_sdiff {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : Disjoint (M₁.E \ {p}) (M₂.E \ {p}) :=
  disjoint_left.mpr fun _ ha₁ ha₂ ↦
    ha₁.2 (mem_singleton_iff.mp (h.2.2.2.2.1 ▸ ⟨ha₁.1, ha₂.1⟩))

/-- In a valid `2`-sum along `p`, the ground-set complement of `M₁.E \ {p}` in `binarySum M₁ M₂`
is `M₂.E \ {p}`. -/
theorem IsBinaryTwoSum.sdiff_eq_compl {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂).E \ (M₁.E \ {p}) = M₂.E \ {p} := by
  rw [h.ground_eq_union, union_sdiff_left, h.disjoint_sdiff.sdiff_eq_right]

/-- The left half `M₁.E \ {p}` of a valid `2`-sum has cardinality at least `2`. -/
theorem IsBinaryTwoSum.two_le_ncard_left {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : 2 ≤ (M₁.E \ {p}).ncard := by
  have h1 := ncard_insert_of_notMem (by simp : p ∉ M₁.E \ {p}) h.1.ground_finite.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem h.mem_ground_left] at h1
  have h3 := h.2.2.2.2.2.1; omega

/-- The right half `M₂.E \ {p}` of a valid `2`-sum has cardinality at least `2`. -/
theorem IsBinaryTwoSum.two_le_ncard_right {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) : 2 ≤ (M₂.E \ {p}).ncard := by
  have h1 := ncard_insert_of_notMem (by simp : p ∉ M₂.E \ {p}) h.2.1.ground_finite.sdiff
  rw [insert_sdiff_singleton, insert_eq_of_mem h.mem_ground_right] at h1
  have h3 := h.2.2.2.2.2.2.1; omega

private lemma eq_zero_of_mem_binaryCycleSpace_supp_singleton {M : Matroid α} [M.Finite]
    (hbin : M.IsBinary) {p : α} (hpE : p ∈ M.E) (hnl : ¬ M.IsLoop p)
    {x : M.E → ZMod 2} (hx : x ∈ M.binaryCycleSpace)
    (hsupp : ∀ e : M.E, x e ≠ 0 → (e : α) = p) : x = 0 := by
  have : Finite M.E := M.ground_finite.to_subtype
  have hind : (ofBinaryCycleSpace M.E M.binaryCycleSpace).Indep {p} := by
    rw [ofBinaryCycleSpace_binaryCycleSpace_eq hbin]
    exact indep_singleton.mpr ⟨hnl, hpE⟩
  exact (ofBinaryCycleSpace_indep_iff.mp hind).2 x hx fun e he ↦ mem_singleton_iff.mpr (hsupp e he)

private lemma zeroExt_eq_restrict_of_vanish {E S T : Set α} {p : α}
    (hpS : p ∈ S) (hpE : p ∉ E) (hST : S \ {p} ⊆ E)
    (hdisj : ∀ a ∈ S \ {p}, a ∉ T) {x : S → ZMod 2} {y : T → ZMod 2} {z : E → ZMod 2}
    (hsum : zeroExt x + zeroExt y = zeroExt z) (hxp : x ⟨p, hpS⟩ = 0) :
    zeroExt x = zeroExt (fun e : E ↦ by classical exact if (e : α) ∈ S \ {p} then z e else 0) := by
  classical
  ext a
  by_cases haS : a ∈ S \ {p}
  · have haE : a ∈ E := hST haS
    have hval := congr_fun hsum a
    simp only [Pi.add_apply, zeroExt_of_mem _ haS.1, zeroExt_of_notMem _ (hdisj a haS), add_zero,
      zeroExt_of_mem _ haE] at hval
    simp only [zeroExt_of_mem _ haS.1, zeroExt_of_mem _ haE, haS, ↓reduceIte, hval]
  · by_cases haE : a ∈ E
    · have ha1 : a ∉ S := fun h1 ↦ hpE ((by_contra fun hne ↦ haS ⟨h1, hne⟩ : a = p) ▸ haE)
      simp only [zeroExt_of_notMem _ ha1, zeroExt_of_mem _ haE, haS, ↓reduceIte]
    · by_cases ha1 : a ∈ S
      · obtain rfl : a = p := by_contra fun hne ↦ haS ⟨ha1, hne⟩
        simp only [zeroExt_of_mem _ ha1, zeroExt_of_notMem _ hpE, hxp]
      · simp only [zeroExt_of_notMem _ ha1, zeroExt_of_notMem _ haE]

/-- **Rank separation of valid `2`-sums**: in a valid binary `2`-sum `M = binarySum M₁ M₂` along
`p`, the partition `(M₁.E \ {p}, M₂.E \ {p})` satisfies
`M.rk (M₁.E \ {p}) + M.rk (M₂.E \ {p}) ≤ M.rank + 1`. -/
theorem IsBinaryTwoSum.rk_add_rk_le_rank_add_one {M₁ M₂ : Matroid α} {p : α}
    (h : IsBinaryTwoSum M₁ M₂ p) :
    (binarySum M₁ M₂).rk (M₁.E \ {p}) + (binarySum M₁ M₂).rk (M₂.E \ {p}) ≤
      (binarySum M₁ M₂).rank + 1 := by
  classical
  have := h.1; have := h.2.1
  have hbin₁ := h.2.2.1; have hnl₁ := h.2.2.2.2.2.2.2.1
  have hp₁ : p ∈ M₁.E := h.mem_ground_left
  have hp₂ : p ∈ M₂.E := h.mem_ground_right
  set E : Set α := M₁.E ∆ M₂.E
  set A : Set α := M₁.E \ {p}
  set B : Set α := M₂.E \ {p}
  set Z : Submodule (ZMod 2) (E → ZMod 2) := binarySumCycleSpace M₁ M₂
  have hE_eq : E = A ∪ B := h.ground_eq_union
  have hdisj : Disjoint A B := h.disjoint_sdiff
  have hAE : A ⊆ E := hE_eq ▸ subset_union_left
  have hBE : B ⊆ E := hE_eq ▸ subset_union_right
  have : Finite E := (hE_eq ▸ h.1.ground_finite.sdiff.union h.2.1.ground_finite.sdiff).to_subtype
  have hcard : A.ncard + B.ncard = E.ncard := by
    rw [hE_eq, ncard_union_eq hdisj h.1.ground_finite.sdiff h.2.1.ground_finite.sdiff]
  have hrkA := ofBinaryCycleSpace_rk_add_finrank Z hAE
  have hrkB := ofBinaryCycleSpace_rk_add_finrank Z hBE
  have hrkE := ofBinaryCycleSpace_rank_add_finrank Z
  set ZA := Z ⊓ supportSubmodule E A
  set ZB := Z ⊓ supportSubmodule E B
  have huniq : ∀ {x₁ x₁' : M₁.E → ZMod 2} {x₂ x₂' : M₂.E → ZMod 2} {z : E → ZMod 2},
      x₁ ∈ M₁.binaryCycleSpace → x₁' ∈ M₁.binaryCycleSpace →
      zeroExt x₁ + zeroExt x₂ = zeroExt z → zeroExt x₁' + zeroExt x₂' = zeroExt z →
      x₁ = x₁' := fun {x₁ x₁' x₂ x₂' z} hx₁ hx₁' h1 h2 ↦ by
    refine sub_eq_zero.mp (eq_zero_of_mem_binaryCycleSpace_supp_singleton hbin₁ hp₁ hnl₁
      (M₁.binaryCycleSpace.sub_mem hx₁ hx₁') fun e he ↦ by_contra fun hep ↦ he ?_)
    have he2 : (e : α) ∉ M₂.E := fun h2' ↦ hep (mem_singleton_iff.mp (h.2.2.2.2.1 ▸ ⟨e.2, h2'⟩))
    have hval1 := congr_fun h1 e.1
    have hval2 := congr_fun h2 e.1
    simp only [Pi.add_apply, zeroExt_of_mem _ e.2, zeroExt_of_notMem _ he2, add_zero]
      at hval1 hval2
    exact sub_eq_zero.mpr (hval1.trans hval2.symm)
  let x₁Of (z : Z) : M₁.E → ZMod 2 := Classical.choose z.2
  have hx₁Of_mem (z : Z) : x₁Of z ∈ M₁.binaryCycleSpace := (Classical.choose_spec z.2).1
  have hx₁Of_spec (z : Z) :
      ∃ x₂ ∈ M₂.binaryCycleSpace, zeroExt (x₁Of z) + zeroExt x₂ = zeroExt z.1 :=
    (Classical.choose_spec z.2).2
  have hx₁Of_eq (z : Z) {x₁ : M₁.E → ZMod 2} {x₂ : M₂.E → ZMod 2}
      (hx₁ : x₁ ∈ M₁.binaryCycleSpace) (hxz : zeroExt x₁ + zeroExt x₂ = zeroExt z.1) :
      x₁Of z = x₁ :=
    let ⟨_, _, hy⟩ := hx₁Of_spec z; huniq (hx₁Of_mem z) hx₁ hy hxz
  let ψ : Z →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun z ↦ x₁Of z ⟨p, hp₁⟩
      map_add' := fun z w ↦ by
        obtain ⟨x₂, _, hxz⟩ := hx₁Of_spec z
        obtain ⟨y₂, _, hyw⟩ := hx₁Of_spec w
        have hsum : zeroExt (x₁Of z + x₁Of w) + zeroExt (x₂ + y₂) = zeroExt (z + w).1 := by
          have hzw : (z + w).1 = z.1 + w.1 := rfl
          rw [hzw, zeroExt_add, zeroExt_add, zeroExt_add, ← hxz, ← hyw]; abel
        have hEq := hx₁Of_eq (z + w) (M₁.binaryCycleSpace.add_mem (hx₁Of_mem z) (hx₁Of_mem w)) hsum
        simpa using congr_fun hEq ⟨p, hp₁⟩
      map_smul' := fun c z ↦ by
        obtain ⟨x₂, _, hxz⟩ := hx₁Of_spec z
        have hsm : zeroExt (c • x₁Of z) + zeroExt (c • x₂) = zeroExt (c • z).1 := by
          simp only [zeroExt_smul, SetLike.val_smul, ← smul_add, hxz]
        have hEq := hx₁Of_eq (c • z) (M₁.binaryCycleSpace.smul_mem c (hx₁Of_mem z)) hsm
        simpa using congr_fun hEq ⟨p, hp₁⟩ }
  have hker_le : Submodule.map Z.subtype (LinearMap.ker ψ) ≤ ZA ⊔ ZB := by
    rintro _ ⟨z, hzker, rfl⟩
    obtain ⟨x₂, hx₂, hxz⟩ := hx₁Of_spec z
    have hx₁p : x₁Of z ⟨p, hp₁⟩ = 0 := hzker
    have hpE : p ∉ E := by rw [hE_eq]; rintro (⟨_, hp⟩ | ⟨_, hp⟩) <;> exact hp rfl
    have hx₂p : x₂ ⟨p, hp₂⟩ = 0 := by
      have hp_val := congr_fun hxz p
      simp only [Pi.add_apply, zeroExt_of_mem _ hp₁, zeroExt_of_mem _ hp₂, hx₁p, zero_add,
        zeroExt_of_notMem _ hpE] at hp_val
      exact hp_val
    let z₁ : E → ZMod 2 := fun e ↦ if (e : α) ∈ A then z.1 e else 0
    let z₂ : E → ZMod 2 := fun e ↦ if (e : α) ∈ B then z.1 e else 0
    have hz₁_ext : zeroExt (x₁Of z) + zeroExt (0 : M₂.E → ZMod 2) = zeroExt z₁ := by
      rw [zeroExt_zero, add_zero]
      exact zeroExt_eq_restrict_of_vanish hp₁ hpE hAE
        (fun _ ha h2 ↦ ha.2 (mem_singleton_iff.mp (h.2.2.2.2.1 ▸ ⟨ha.1, h2⟩))) hxz hx₁p
    have hz₂_ext : zeroExt (0 : M₁.E → ZMod 2) + zeroExt x₂ = zeroExt z₂ := by
      rw [zeroExt_zero, zero_add]
      exact zeroExt_eq_restrict_of_vanish hp₂ hpE hBE
        (fun _ ha h1 ↦ ha.2 (mem_singleton_iff.mp (h.2.2.2.2.1 ▸ ⟨h1, ha.1⟩)))
        (by rwa [add_comm]) hx₂p
    have hz₁_mem : z₁ ∈ ZA := ⟨⟨x₁Of z, hx₁Of_mem z, 0, M₂.binaryCycleSpace.zero_mem, hz₁_ext⟩,
      fun e he ↦ by by_contra hnot; exact he (by simp [z₁, hnot])⟩
    have hz₂_mem : z₂ ∈ ZB := ⟨⟨0, M₁.binaryCycleSpace.zero_mem, x₂, hx₂, hz₂_ext⟩,
      fun e he ↦ by by_contra hnot; exact he (by simp [z₂, hnot])⟩
    have hsum_z : z₁ + z₂ = z.1 := funext fun e ↦ by
      rcases (show (e : α) ∈ A ∨ (e : α) ∈ B by rw [← mem_union, ← hE_eq]; exact e.2)
        with heA | heB
      · simp [z₁, z₂, heA, disjoint_left.mp hdisj heA]
      · simp [z₁, z₂, heB, disjoint_right.mp hdisj heB]
    change z.1 ∈ ZA ⊔ ZB; rw [← hsum_z]; exact Submodule.add_mem_sup hz₁_mem hz₂_mem
  have hdisjZ : ZA ⊓ ZB = ⊥ := eq_bot_iff.mpr fun z hz ↦ funext fun e ↦
    by_contra fun hne ↦ disjoint_left.mp hdisj (hz.1.2 e hne) (hz.2.2 e hne)
  have hsup_dim : Module.finrank (ZMod 2) ↥(ZA ⊔ ZB) =
      Module.finrank (ZMod 2) ↥ZA + Module.finrank (ZMod 2) ↥ZB := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq ZA ZB
    rw [hdisjZ, finrank_bot, add_zero] at h1; exact h1
  have hker_dim : Module.finrank (ZMod 2) ↥(LinearMap.ker ψ) ≤
      Module.finrank (ZMod 2) ↥ZA + Module.finrank (ZMod 2) ↥ZB := by
    rw [← hsup_dim, ← Submodule.finrank_map_subtype_eq Z (LinearMap.ker ψ)]
    exact Submodule.finrank_mono hker_le
  have hrange_dim : Module.finrank (ZMod 2) ↥(LinearMap.range ψ) ≤ 1 := by
    simpa [Module.finrank_self] using Submodule.finrank_le (LinearMap.range ψ)
  have hdimZ := LinearMap.finrank_range_add_finrank_ker ψ
  change (ofBinaryCycleSpace E Z).rk A + (ofBinaryCycleSpace E Z).rk B ≤
    (ofBinaryCycleSpace E Z).rank + 1
  omega

/-- Valid `3`-sum predicate: `M₁` and `M₂` are finite binary matroids overlapping in a `3`-element
set `T` that is a coindependent circuit in both `M₁` and `M₂`, with `|E(M₁)|, |E(M₂)| ≥ 7`. -/
def IsBinaryThreeSum (M₁ M₂ : Matroid α) (T : Set α) : Prop :=
  M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = T ∧
    T.ncard = 3 ∧ 7 ≤ M₁.E.ncard ∧ 7 ≤ M₂.E.ncard ∧
    M₁.IsCircuit T ∧ M₂.IsCircuit T ∧ M₁.Coindep T ∧ M₂.Coindep T

/-- Unfolded definition of `Matroid.IsBinaryThreeSum`. -/
theorem isBinaryThreeSum_def (M₁ M₂ : Matroid α) (T : Set α) :
    IsBinaryThreeSum M₁ M₂ T =
      (M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = T ∧
        T.ncard = 3 ∧ 7 ≤ M₁.E.ncard ∧ 7 ≤ M₂.E.ncard ∧
        M₁.IsCircuit T ∧ M₂.IsCircuit T ∧ M₁.Coindep T ∧ M₂.Coindep T) := rfl

/-- Logical characterization of `Matroid.IsBinaryThreeSum`. -/
theorem isBinaryThreeSum_iff {M₁ M₂ : Matroid α} {T : Set α} :
    IsBinaryThreeSum M₁ M₂ T ↔
      M₁.Finite ∧ M₂.Finite ∧ M₁.IsBinary ∧ M₂.IsBinary ∧ M₁.E ∩ M₂.E = T ∧
        T.ncard = 3 ∧ 7 ≤ M₁.E.ncard ∧ 7 ≤ M₂.E.ncard ∧
        M₁.IsCircuit T ∧ M₂.IsCircuit T ∧ M₁.Coindep T ∧ M₂.Coindep T := Iff.rfl

/-- Exact ground-set cardinality identity for a valid binary `3`-sum:
`|E(M₁) ∆ E(M₂)| + 6 = |E(M₁)| + |E(M₂)|`. -/
theorem IsBinaryThreeSum.ncard_ground_add_six {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) :
    (binarySum M₁ M₂).E.ncard + 6 = M₁.E.ncard + M₂.E.ncard := by
  have hT1 : T ⊆ M₁.E := h.2.2.2.2.1 ▸ inter_subset_left
  have hT2 : T ⊆ M₂.E := h.2.2.2.2.1 ▸ inter_subset_right
  have hTfin : T.Finite := h.1.ground_finite.subset hT1
  have hEq : (binarySum M₁ M₂).E = (M₁.E \ T) ∪ (M₂.E \ T) := by
    ext a
    simp only [binarySum_ground, Set.mem_symmDiff, mem_union, mem_sdiff]
    have hmem : a ∈ T ↔ a ∈ M₁.E ∧ a ∈ M₂.E := by rw [← h.2.2.2.2.1, mem_inter_iff]
    tauto
  have hdisj : Disjoint (M₁.E \ T) (M₂.E \ T) :=
    disjoint_left.mpr fun _ ha₁ ha₂ ↦ ha₁.2 (h.2.2.2.2.1 ▸ ⟨ha₁.1, ha₂.1⟩)
  have hcardE : (binarySum M₁ M₂).E.ncard = (M₁.E \ T).ncard + (M₂.E \ T).ncard := by
    rw [hEq, ncard_union_eq hdisj h.1.ground_finite.sdiff h.2.1.ground_finite.sdiff]
  have hcard1 : (M₁.E \ T).ncard + T.ncard = M₁.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_left h.1.ground_finite.sdiff hTfin,
      sdiff_union_of_subset hT1]
  have hcard2 : (M₂.E \ T).ncard + T.ncard = M₂.E.ncard := by
    rw [← ncard_union_eq disjoint_sdiff_left h.2.1.ground_finite.sdiff hTfin,
      sdiff_union_of_subset hT2]
  have hT3 := h.2.2.2.2.2.1
  omega

/-- Exact ground-set cardinality formula for a valid binary `3`-sum:
`|E(M₁) ∆ E(M₂)| = |E(M₁)| + |E(M₂)| - 6`. -/
theorem IsBinaryThreeSum.ncard_ground_eq {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) :
    (binarySum M₁ M₂).E.ncard = M₁.E.ncard + M₂.E.ncard - 6 := by
  have := h.ncard_ground_add_six
  omega

/-- Every valid binary `3`-sum has at least `8` ground elements
(`|E(M₁) ∆ E(M₂)| = |E(M₁)| + |E(M₂)| - 6 ≥ 8`). -/
theorem IsBinaryThreeSum.eight_le_ncard_ground {M₁ M₂ : Matroid α} {T : Set α}
    (h : IsBinaryThreeSum M₁ M₂ T) : 8 ≤ (binarySum M₁ M₂).E.ncard := by
  have hadd := h.ncard_ground_add_six
  have h71 := h.2.2.2.2.2.2.1
  have h72 := h.2.2.2.2.2.2.2.1
  omega

end TwoAndThreeSums

section SumNonVacuityWitnesses

private lemma vectorMatroid_isBase_of_span_top {α : Type*} {d : ℕ}
    {v : α → Fin d → ZMod 2} {E B : Set α} (hBE : B ⊆ E)
    (hli : LinearIndepOn (ZMod 2) v B) (hspan : Submodule.span (ZMod 2) (v '' B) = ⊤) :
    (vectorMatroid (ZMod 2) v E).IsBase B := by
  refine isBase_iff_maximal_indep.mpr
    ⟨vectorMatroid_indep_iff.mpr ⟨hBE, hli⟩, fun I hI hBI x hxI ↦ ?_⟩
  by_contra hxB
  have hsub : B ⊆ I \ {x} := fun y hy ↦ ⟨hBI hy, fun hEq ↦ hxB (hEq ▸ hy)⟩
  have hmem : v x ∈ Submodule.span (ZMod 2) (v '' (I \ {x})) :=
    Submodule.span_mono (Set.image_mono hsub) (hspan ▸ trivial)
  have hxnot : x ∉ I \ {x} := fun hx ↦ hx.2 rfl
  have hins : insert x (I \ {x}) = I := by rw [insert_sdiff_singleton, insert_eq_of_mem hxI]
  have hliI : LinearIndepOn (ZMod 2) v (insert x (I \ {x})) := by
    rw [hins]; exact (vectorMatroid_indep_iff.mp hI).2
  exact ((linearIndepOn_insert hxnot).mp hliI).2 hmem

private lemma linearIndepOn_pair_zmod2 {α : Type*} {d : ℕ} {v : α → Fin d → ZMod 2}
    {a b : α} (hab : a ≠ b) (ha : v a ≠ 0) (hb : v b ≠ 0) (hne : v a ≠ v b) :
    LinearIndepOn (ZMod 2) v ({a, b} : Set α) := by
  rw [linearIndepOn_insert (mem_singleton_iff.not.mpr hab)]
  refine ⟨LinearIndepOn.singleton hb, fun hmem ↦ ?_⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (image_singleton ▸ hmem)
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) c with rfl | rfl
  · exact ha (by simpa using hc.symm)
  · exact hne (by simpa using hc.symm)

/-- Non-vacuity witness for `Matroid.IsBinaryTwoSum`: two copies of the binary matroid `U_{2,3}`
on `{0, 1, 2}` and `{2, 3, 4}` in `Fin 5` form a valid binary `2`-sum along `2`. -/
theorem exists_isBinaryTwoSum :
    ∃ (M₁ M₂ : Matroid (Fin 5)) (p : Fin 5), IsBinaryTwoSum M₁ M₂ p := by
  let v : Fin 5 → Fin 2 → ZMod 2 := ![![1, 0], ![0, 1], ![1, 1], ![1, 0], ![0, 1]]
  let E₁ : Set (Fin 5) := {0, 1, 2}
  let E₂ : Set (Fin 5) := {2, 3, 4}
  let M₁ : Matroid (Fin 5) := vectorMatroid (ZMod 2) v E₁
  let M₂ : Matroid (Fin 5) := vectorMatroid (ZMod 2) v E₂
  have hv2 : v 2 ≠ 0 := fun h0 ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h0 0)
  have hB₁ : M₁.IsBase ({0, 1} : Set (Fin 5)) :=
    vectorMatroid_isBase_of_span_top (by intro x hx; rcases hx with rfl | rfl <;> simp [E₁])
      (linearIndepOn_pair_zmod2 (by decide)
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 0))
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 1))
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 0)))
      (eq_top_iff.mpr fun w _ ↦ by
        rw [show w = w 0 • v 0 + w 1 • v 1 by ext i; fin_cases i <;> simp [v]]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, by simp, rfl⟩))
          (smul_mem _ _ (subset_span ⟨1, by simp, rfl⟩)))
  have hB₂ : M₂.IsBase ({3, 4} : Set (Fin 5)) :=
    vectorMatroid_isBase_of_span_top (by intro x hx; rcases hx with rfl | rfl <;> simp [E₂])
      (linearIndepOn_pair_zmod2 (by decide)
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 0))
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 1))
        (fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (congr_fun h 0)))
      (eq_top_iff.mpr fun w _ ↦ by
        rw [show w = w 0 • v 3 + w 1 • v 4 by ext i; fin_cases i <;> simp [v]]
        exact add_mem (smul_mem _ _ (subset_span ⟨3, by simp, rfl⟩))
          (smul_mem _ _ (subset_span ⟨4, by simp, rfl⟩)))
  refine ⟨M₁, M₂, 2, ⟨Set.toFinite _⟩, ⟨Set.toFinite _⟩,
    vectorMatroid_isRepresentableOver (ZMod 2) v E₁,
    vectorMatroid_isRepresentableOver (ZMod 2) v E₂,
    by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hcard : E₁.ncard = 3 := by
      rw [show E₁ = (({0, 1, 2} : Finset (Fin 5)) : Set (Fin 5)) by simp [E₁], ncard_coe_finset]
      decide
    simp [M₁, hcard]
  · have hcard : E₂.ncard = 3 := by
      rw [show E₂ = (({2, 3, 4} : Finset (Fin 5)) : Set (Fin 5)) by simp [E₂], ncard_coe_finset]
      decide
    simp [M₂, hcard]
  · exact (indep_singleton.mp (vectorMatroid_indep_iff.mpr
      ⟨by simp [E₁], LinearIndepOn.singleton hv2⟩)).1
  · exact fun hc ↦ absurd (hc.mem_of_isBase hB₁) (by simp)
  · exact (indep_singleton.mp (vectorMatroid_indep_iff.mpr
      ⟨by simp [E₂], LinearIndepOn.singleton hv2⟩)).1
  · exact fun hc ↦ absurd (hc.mem_of_isBase hB₂) (by simp)

/-- Non-tautology witness for `Matroid.IsBinaryTwoSum`: `freeOn {0, 1, 2}` and `freeOn {2, 3, 4}`
do not form a valid binary `2`-sum along `2` because `2` is a coloop. -/
theorem exists_not_isBinaryTwoSum :
    ∃ (M₁ M₂ : Matroid (Fin 5)) (p : Fin 5), ¬ IsBinaryTwoSum M₁ M₂ p := by
  refine ⟨freeOn ({0, 1, 2} : Set (Fin 5)), freeOn ({2, 3, 4} : Set (Fin 5)), 2, fun h ↦ ?_⟩
  exact h.2.2.2.2.2.2.2.2.1 (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by
    rw [freeOn_isBase_iff.mp hB]; simp)

/-- Non-vacuity witness for `Matroid.IsBinaryThreeSum`: two copies of the Fano matroid $F_7$ on
`{0, 1, 2, 3, 4, 5, 6}` and `{0, 1, 3, 7, 8, 9, 10}` in `Fin 11` form a valid binary `3`-sum
along the shared Fano line `{0, 1, 3}`. -/
theorem exists_isBinaryThreeSum :
    ∃ (M₁ M₂ : Matroid (Fin 11)) (T : Set (Fin 11)), IsBinaryThreeSum M₁ M₂ T := by
  let w : Fin 11 → Fin 3 → ZMod 2 :=
    ![fanoVec 0, fanoVec 1, fanoVec 2, fanoVec 3, fanoVec 4, fanoVec 5, fanoVec 6,
      fanoVec 2, fanoVec 4, fanoVec 5, fanoVec 6]
  let E₁ : Set (Fin 11) := {0, 1, 2, 3, 4, 5, 6}
  let E₂ : Set (Fin 11) := {0, 1, 3, 7, 8, 9, 10}
  let T : Set (Fin 11) := {0, 1, 3}
  let M₁ : Matroid (Fin 11) := vectorMatroid (ZMod 2) w E₁
  let M₂ : Matroid (Fin 11) := vectorMatroid (ZMod 2) w E₂
  have hw_ne0 : ∀ i : Fin 11, w i ≠ 0 := fun i h0 ↦
    let ⟨j, hj⟩ := (by decide : ∀ x : Fin 11, ∃ j : Fin 3, w x j ≠ 0) i
    hj (congr_fun h0 j)
  have hCircuit : ∀ E : Set (Fin 11), T ⊆ E → (vectorMatroid (ZMod 2) w E).IsCircuit T := by
    intro E hTE
    rw [isCircuit_iff_dep_forall_sdiff_singleton_indep]
    refine ⟨?_, fun e heT ↦ ?_⟩
    · rw [dep_iff, vectorMatroid_ground, and_iff_left hTE, vectorMatroid_indep_iff,
        and_iff_right hTE]
      intro hli
      let s : Finset T := {⟨0, by simp [T]⟩, ⟨1, by simp [T]⟩, ⟨3, by simp [T]⟩}
      have h0 : ∑ x ∈ s, (1 : ZMod 2) • w x.1 = 0 := by
        simp only [s, one_smul]
        rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        ext i; fin_cases i <;> decide
      exact one_ne_zero
        (linearIndependent_iff'.mp hli s (fun _ ↦ 1) h0 ⟨0, by simp [T]⟩ (by simp [s]))
    · rw [vectorMatroid_indep_iff]
      refine ⟨sdiff_subset.trans hTE, ?_⟩
      rcases heT with rfl | rfl | rfl
      · have hEq : T \ {0} = ({1, 3} : Set (Fin 11)) := by ext x; fin_cases x <;> simp [T]
        rw [hEq]
        exact linearIndepOn_pair_zmod2 (by decide) (hw_ne0 1) (hw_ne0 3)
          (fun h ↦ (by decide : w 1 0 ≠ w 3 0) (congr_fun h 0))
      · have hEq : T \ {1} = ({0, 3} : Set (Fin 11)) := by ext x; fin_cases x <;> simp [T]
        rw [hEq]
        exact linearIndepOn_pair_zmod2 (by decide) (hw_ne0 0) (hw_ne0 3)
          (fun h ↦ (by decide : w 0 1 ≠ w 3 1) (congr_fun h 1))
      · have hEq : T \ {3} = ({0, 1} : Set (Fin 11)) := by ext x; fin_cases x <;> simp [T]
        rw [hEq]
        exact linearIndepOn_pair_zmod2 (by decide) (hw_ne0 0) (hw_ne0 1)
          (fun h ↦ (by decide : w 0 0 ≠ w 1 0) (congr_fun h 0))
  have hBaseOf : ∀ {E : Set (Fin 11)} {a b c : Fin 11},
      ({a, b, c} : Set (Fin 11)) ⊆ E →
      w a = fanoVec 2 → w b = fanoVec 4 → w c = fanoVec 5 →
      a ≠ b → a ≠ c → b ≠ c →
      (vectorMatroid (ZMod 2) w E).IsBase ({a, b, c} : Set (Fin 11)) := by
    intro E a b c hsub hwa hwb hwc hab hac hbc
    refine vectorMatroid_isBase_of_span_top hsub ?_ ?_
    · rw [linearIndepOn_insert (by simp [hab, hac])]
      refine ⟨linearIndepOn_pair_zmod2 hbc (hw_ne0 b) (hw_ne0 c)
        (fun h ↦ (by decide : fanoVec 4 0 ≠ fanoVec 5 0) (congr_fun (hwb ▸ hwc ▸ h) 0)),
        fun hmem ↦ ?_⟩
      have hpair : w '' ({b, c} : Set (Fin 11)) = {fanoVec 4, fanoVec 5} := by simp [hwb, hwc]
      rw [hpair, Submodule.mem_span_pair] at hmem
      obtain ⟨r, s, hrs⟩ := hmem
      exact (by decide : ∀ r s : ZMod 2,
          (∀ i : Fin 3, (r • fanoVec 4 + s • fanoVec 5) i = fanoVec 2 i) → False)
        r s (fun i ↦ congr_fun (hrs.trans hwa) i)
    · refine eq_top_iff.mpr fun u _ ↦ ?_
      have hcoord : ∀ (x y z : ZMod 2) (i : Fin 3),
          ((x + y + z) • fanoVec 2 + y • fanoVec 4 + x • fanoVec 5) i = ![x, y, z] i := by decide
      have hu : u = (u 0 + u 1 + u 2) • w a + u 1 • w b + u 0 • w c := by
        ext i; rw [hwa, hwb, hwc, hcoord]; fin_cases i <;> rfl
      rw [hu]
      exact add_mem (add_mem (smul_mem _ _ (subset_span ⟨a, by simp, rfl⟩))
        (smul_mem _ _ (subset_span ⟨b, by simp, rfl⟩)))
        (smul_mem _ _ (subset_span ⟨c, by simp, rfl⟩))
  have hB₁ : M₁.IsBase ({2, 4, 5} : Set (Fin 11)) :=
    hBaseOf (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [E₁])
      rfl rfl rfl (by decide) (by decide) (by decide)
  have hB₂ : M₂.IsBase ({7, 8, 9} : Set (Fin 11)) :=
    hBaseOf (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [E₂])
      rfl rfl rfl (by decide) (by decide) (by decide)
  refine ⟨M₁, M₂, T, ⟨Set.toFinite _⟩, ⟨Set.toFinite _⟩,
    vectorMatroid_isRepresentableOver (ZMod 2) w E₁,
    vectorMatroid_isRepresentableOver (ZMod 2) w E₂,
    by ext x; fin_cases x <;> simp [M₁, M₂, E₁, E₂, T], ?_, ?_, ?_,
    hCircuit E₁ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [E₁]),
    hCircuit E₂ (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp [E₂]),
    coindep_iff_subset_compl_isBase.mpr ⟨{2, 4, 5}, hB₁, by
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp [M₁, E₁]⟩,
    coindep_iff_subset_compl_isBase.mpr ⟨{7, 8, 9}, hB₂, by
      intro x hx; rcases hx with rfl | rfl | rfl <;> simp [M₂, E₂]⟩⟩
  · rw [show T = (({0, 1, 3} : Finset (Fin 11)) : Set (Fin 11)) by simp [T], ncard_coe_finset]
    decide
  · have hcard : E₁.ncard = 7 := by
      rw [show E₁ = (({0, 1, 2, 3, 4, 5, 6} : Finset (Fin 11)) : Set (Fin 11)) by simp [E₁],
        ncard_coe_finset]
      decide
    simp [M₁, hcard]
  · have hcard : E₂.ncard = 7 := by
      rw [show E₂ = (({0, 1, 3, 7, 8, 9, 10} : Finset (Fin 11)) : Set (Fin 11)) by simp [E₂],
        ncard_coe_finset]
      decide
    simp [M₂, hcard]

/-- Non-tautology witness for `Matroid.IsBinaryThreeSum`: `freeOn Set.univ` has no circuits, so
no triple `T` satisfies `IsBinaryThreeSum`. -/
theorem exists_not_isBinaryThreeSum :
    ∃ (M₁ M₂ : Matroid (Fin 11)) (T : Set (Fin 11)), ¬ IsBinaryThreeSum M₁ M₂ T := by
  refine ⟨freeOn Set.univ, freeOn Set.univ, {0, 1, 3}, fun h ↦ ?_⟩
  exact h.2.2.2.2.2.2.2.2.1.dep.not_indep (by simp)

end SumNonVacuityWitnesses

section SeymourDecomposableClass

universe u

/-- The inductive class of *Seymour-decomposable* matroids (in universe `u`): the smallest
isomorphism-closed class containing all finite graphic matroids, all finite cographic matroids,
and all matroids isomorphic to $R_{10}$, and closed under nontrivial `1`-sums (disjoint sums with
nonempty summands), valid binary `2`-sums, and valid binary `3`-sums. -/
inductive IsSeymourDecomposable : ∀ {α : Type u}, Matroid α → Prop
  | graphic {α : Type u} {M : Matroid α} (hfin : M.Finite) (hG : M.IsGraphic) :
      IsSeymourDecomposable M
  | cographic {α : Type u} {M : Matroid α} (hfin : M.Finite) (hC : M.IsCographic) :
      IsSeymourDecomposable M
  | r10 {α : Type u} {M : Matroid α} (hR : M.IsIso matroidR10) :
      IsSeymourDecomposable M
  | iso {α β : Type u} {M : Matroid α} {N : Matroid β}
      (hM : IsSeymourDecomposable M) (e : M.Iso N) :
      IsSeymourDecomposable N
  | oneSum {α : Type u} {M₁ M₂ : Matroid α}
      (h₁ : IsSeymourDecomposable M₁) (h₂ : IsSeymourDecomposable M₂)
      (hdisj : Disjoint M₁.E M₂.E) (hne₁ : M₁.E.Nonempty) (hne₂ : M₂.E.Nonempty) :
      IsSeymourDecomposable (M₁.disjointSum M₂ hdisj)
  | twoSum {α : Type u} {M₁ M₂ : Matroid α} {p : α}
      (h₁ : IsSeymourDecomposable M₁) (h₂ : IsSeymourDecomposable M₂)
      (hsum : IsBinaryTwoSum M₁ M₂ p) :
      IsSeymourDecomposable (binarySum M₁ M₂)
  | threeSum {α : Type u} {M₁ M₂ : Matroid α} {T : Set α}
      (h₁ : IsSeymourDecomposable M₁) (h₂ : IsSeymourDecomposable M₂)
      (hsum : IsBinaryThreeSum M₁ M₂ T) :
      IsSeymourDecomposable (binarySum M₁ M₂)

/-- Bundled matroid isomorphisms preserve Seymour decomposability. -/
theorem Iso.isSeymourDecomposable_iff {α β : Type u} {M : Matroid α} {N : Matroid β}
    (e : M.Iso N) : M.IsSeymourDecomposable ↔ N.IsSeymourDecomposable :=
  ⟨fun h ↦ .iso h e, fun h ↦ .iso h e.symm⟩

/-- Propositional matroid isomorphism (`IsIso`) preserves Seymour decomposability. -/
theorem IsIso.isSeymourDecomposable_iff {α β : Type u} {M : Matroid α} {N : Matroid β}
    (h : M.IsIso N) : M.IsSeymourDecomposable ↔ N.IsSeymourDecomposable :=
  let ⟨e⟩ := h; e.isSeymourDecomposable_iff

/-- Every Seymour-decomposable matroid has a finite ground set. -/
theorem IsSeymourDecomposable.finite {α : Type u} {M : Matroid α}
    (hM : M.IsSeymourDecomposable) : M.Finite := by
  induction hM with
  | graphic hfin _ => exact hfin
  | cographic hfin _ => exact hfin
  | r10 hR =>
    obtain ⟨e⟩ := hR
    have : Finite matroidR10.E := matroidR10.ground_finite.to_subtype
    have : Finite _ := Finite.of_equiv _ e.toEquiv.symm
    exact ⟨Set.toFinite _⟩
  | iso _ e ih =>
    have : Finite _ := ih.ground_finite.to_subtype
    have : Finite _ := Finite.of_equiv _ e.toEquiv
    exact ⟨Set.toFinite _⟩
  | oneSum _ _ _ _ _ ih₁ ih₂ =>
    exact ⟨by rw [disjointSum_ground_eq]; exact ih₁.ground_finite.union ih₂.ground_finite⟩
  | twoSum _ _ hsum _ _ =>
    exact ⟨by
      rw [binarySum_ground]
      exact hsum.1.ground_finite.sdiff.union hsum.2.1.ground_finite.sdiff⟩
  | threeSum _ _ hsum _ _ =>
    exact ⟨by
      rw [binarySum_ground]
      exact hsum.1.ground_finite.sdiff.union hsum.2.1.ground_finite.sdiff⟩

/-- Every Seymour-decomposable matroid is binary. -/
theorem IsSeymourDecomposable.isBinary {α : Type u} {M : Matroid α}
    (hM : M.IsSeymourDecomposable) : M.IsBinary := by
  induction hM with
  | graphic hfin hG => have := hfin; exact hG.isRegular.isBinary
  | cographic hfin hC => have := hfin; exact hC.isRegular.isBinary
  | r10 hR => exact hR.isBinary_iff.mpr isBinary_matroidR10
  | iso _ e ih => exact e.isBinary_iff.mp ih
  | oneSum _ _ hdisj _ _ ih₁ ih₂ => exact ih₁.disjointSum hdisj ih₂
  | twoSum _ _ _ _ _ => exact isBinary_binarySum _ _
  | threeSum _ _ _ _ _ => exact isBinary_binarySum _ _

/-- One-step structural dichotomy for any Seymour-decomposable matroid: every Seymour-decomposable
matroid is graphic, cographic, isomorphic to $R_{10}$, or isomorphic to a nontrivial `1`-sum, valid
`2`-sum, or valid `3`-sum of two Seymour-decomposable matroids. -/
theorem IsSeymourDecomposable.exists_basic_or_sum_decomposition {α : Type u} {M : Matroid α}
    (hM : M.IsSeymourDecomposable) :
    M.IsGraphic ∨ M.IsCographic ∨ M.IsIso matroidR10 ∨
      (∃ (β : Type u) (M₁ M₂ : Matroid β) (hdisj : Disjoint M₁.E M₂.E),
        M₁.IsSeymourDecomposable ∧ M₂.IsSeymourDecomposable ∧
          M₁.E.Nonempty ∧ M₂.E.Nonempty ∧ M.IsIso (M₁.disjointSum M₂ hdisj)) ∨
      (∃ (β : Type u) (M₁ M₂ : Matroid β) (p : β),
        M₁.IsSeymourDecomposable ∧ M₂.IsSeymourDecomposable ∧
          IsBinaryTwoSum M₁ M₂ p ∧ M.IsIso (binarySum M₁ M₂)) ∨
      (∃ (β : Type u) (M₁ M₂ : Matroid β) (T : Set β),
        M₁.IsSeymourDecomposable ∧ M₂.IsSeymourDecomposable ∧
          IsBinaryThreeSum M₁ M₂ T ∧ M.IsIso (binarySum M₁ M₂)) := by
  induction hM with
  | graphic _ hG => exact Or.inl hG
  | cographic _ hC => exact Or.inr (Or.inl hC)
  | r10 hR => exact Or.inr (Or.inr (Or.inl hR))
  | iso _ e ih =>
    rcases ih with hG | hC | hR |
      ⟨β, M₁, M₂, hdisj, h₁, h₂, hne₁, hne₂, hiso⟩ |
      ⟨β, M₁, M₂, p, h₁, h₂, hsum, hiso⟩ |
      ⟨β, M₁, M₂, T, h₁, h₂, hsum, hiso⟩
    · exact Or.inl (e.isGraphic_iff.mp hG)
    · exact Or.inr (Or.inl (e.isCographic_iff.mp hC))
    · exact Or.inr (Or.inr (Or.inl ((IsIso.symm ⟨e⟩).trans hR)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        ⟨β, M₁, M₂, hdisj, h₁, h₂, hne₁, hne₂, (IsIso.symm ⟨e⟩).trans hiso⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨β, M₁, M₂, p, h₁, h₂, hsum, (IsIso.symm ⟨e⟩).trans hiso⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨β, M₁, M₂, T, h₁, h₂, hsum, (IsIso.symm ⟨e⟩).trans hiso⟩))))
  | oneSum h₁ h₂ hdisj hne₁ hne₂ _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, hdisj, h₁, h₂, hne₁, hne₂, isIso_refl _⟩)))
  | twoSum h₁ h₂ hsum _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨_, _, _, _, h₁, h₂, hsum, isIso_refl _⟩))))
  | threeSum h₁ h₂ hsum _ _ =>
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨_, _, _, _, h₁, h₂, hsum, isIso_refl _⟩))))

end SeymourDecomposableClass

end SumsAndDecomposable

/-! ### 3. Base-Case Witnesses and Non-Regular Sharpness Counterexamples -/

section BaseCasesAndSharpness

universe u

/-- Base case: the cycle matroid of any finite-edge multigraph is Seymour-decomposable. -/
theorem isSeymourDecomposable_cycleMatroid {α : Type*} {β : Type u}
    (G : Graph α β) [Finite E(G)] : G.cycleMatroid.IsSeymourDecomposable :=
  IsSeymourDecomposable.graphic ⟨by rw [Graph.cycleMatroid_ground]; exact Set.toFinite _⟩
    (IsGraphic.of_cycleMatroid G)

/-- Base case: the bond matroid of any finite-edge multigraph is Seymour-decomposable. -/
theorem isSeymourDecomposable_bondMatroid {α : Type*} {β : Type u}
    (G : Graph α β) [Finite E(G)] : G.bondMatroid.IsSeymourDecomposable :=
  IsSeymourDecomposable.cographic ⟨by rw [Graph.bondMatroid_ground]; exact Set.toFinite _⟩
    (IsCographic.of_bondMatroid G)

/-- Base case: the sporadic 10-element regular matroid $R_{10}$ is Seymour-decomposable. -/
theorem isSeymourDecomposable_matroidR10 : matroidR10.IsSeymourDecomposable :=
  IsSeymourDecomposable.r10 (isIso_refl matroidR10)

/-- Base case: every finite free matroid `freeOn E` is Seymour-decomposable. -/
theorem isSeymourDecomposable_freeOn {α : Type u} {E : Set α} (hE : E.Finite) :
    (freeOn E).IsSeymourDecomposable :=
  IsSeymourDecomposable.graphic ⟨hE⟩ (isGraphic_freeOn E)

/-- Nontrivial `1`-sum base witness on `Fin 2 ⊕ Fin 10`: the disjoint direct sum of a `2`-element
free matroid and an embedded copy of $R_{10}$ is Seymour-decomposable. -/
theorem isSeymourDecomposable_disjointSum_freeOn_matroidR10 :
    ∃ (M₁ M₂ : Matroid (Fin 2 ⊕ Fin 10)) (hdisj : Disjoint M₁.E M₂.E),
      M₁.IsIso (freeOn (Set.univ : Set (Fin 2))) ∧ M₂.IsIso matroidR10 ∧
      (M₁.disjointSum M₂ hdisj).IsSeymourDecomposable := by
  let M₁ : Matroid (Fin 2 ⊕ Fin 10) := freeOn (Set.range Sum.inl)
  let M₂ : Matroid (Fin 2 ⊕ Fin 10) := matroidR10.map Sum.inr Sum.inr_injective.injOn
  have hdisj : Disjoint M₁.E M₂.E := disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨a, rfl⟩ := h₁; obtain ⟨b, -, hab⟩ := h₂; exact Sum.inl_ne_inr hab.symm
  let f₁ : (freeOn (Set.univ : Set (Fin 2))).E ≃ M₁.E :=
    { toFun := fun y ↦ ⟨Sum.inl y.1, y.1, rfl⟩
      invFun := fun x ↦ ⟨match x.1 with | Sum.inl a => a | Sum.inr _ => 0, trivial⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun x ↦ by obtain ⟨a, ha⟩ := x.2; exact Subtype.ext (by simp [← ha]) }
  have hIso₁ : M₁.IsIso (freeOn (Set.univ : Set (Fin 2))) :=
    ⟨(Iso.ofForallIndep f₁ fun I ↦ by
      rw [freeOn_indep_iff, freeOn_indep_iff]
      exact iff_of_true (subset_univ _) (by rintro _ ⟨_, ⟨_, _, rfl⟩, rfl⟩; exact ⟨_, rfl⟩)).symm⟩
  let f₂ : matroidR10.E ≃ M₂.E :=
    { toFun := fun y ↦ ⟨Sum.inr y.1, y.1, y.2, rfl⟩
      invFun := fun x ↦ ⟨match x.1 with | Sum.inr b => b | Sum.inl _ => 0, trivial⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun x ↦ by obtain ⟨b, -, hb⟩ := x.2; exact Subtype.ext (by simp [← hb]) }
  have hIso₂ : M₂.IsIso matroidR10 :=
    ⟨(Iso.ofForallIndep f₂ fun I ↦ by
      have himg : ((↑) '' (f₂ '' I) : Set (Fin 2 ⊕ Fin 10)) = Sum.inr '' ((↑) '' I) := by
        ext z; constructor
        · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩; exact ⟨y.1, ⟨y, hyI, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hyI, rfl⟩, rfl⟩; exact ⟨f₂ y, ⟨y, hyI, rfl⟩, rfl⟩
      rw [himg, Matroid.map_indep_iff]
      exact ⟨fun h ↦ ⟨_, h, rfl⟩,
        fun ⟨_, hJ, hEq⟩ ↦ Sum.inr_injective.image_injective hEq ▸ hJ⟩).symm⟩
  exact ⟨M₁, M₂, hdisj, hIso₁, hIso₂,
    IsSeymourDecomposable.oneSum (isSeymourDecomposable_freeOn (Set.toFinite _))
      (IsSeymourDecomposable.r10 hIso₂) hdisj ⟨Sum.inl 0, 0, rfl⟩ ⟨Sum.inr 0, 0, trivial, rfl⟩⟩

/-- **Sharpness counterexample (non-binary)**: the four-point line `unif 2 4` ($U_{2,4}$) is not
Seymour-decomposable (since every Seymour-decomposable matroid is binary). -/
theorem not_isSeymourDecomposable_unif_two_four : ¬ (unif 2 4).IsSeymourDecomposable :=
  fun h ↦ not_isBinary_unif_two_four h.isBinary

private lemma not_iso_fanoMatroid_of_isSeymourDecomposable {α : Type} {M : Matroid α}
    (hM : M.IsSeymourDecomposable) (e : M.Iso fanoMatroid) : False := by
  induction hM with
  | graphic hfin hG =>
    have := hfin; exact not_isRegular_fanoMatroid (e.isRegular_iff.mp hG.isRegular)
  | cographic hfin hC =>
    have := hfin; exact not_isRegular_fanoMatroid (e.isRegular_iff.mp hC.isRegular)
  | r10 hR =>
    obtain ⟨eR⟩ := hR
    have hcard := (eR.symm.trans e).ncard_image Subset.rfl
    rw [Iso.image_ground, matroidR10_ground, fanoMatroid_ground, ncard_univ, ncard_univ,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin, Fintype.card_fin]
      at hcard
    omega
  | iso _ e' ih => exact ih (e'.trans e)
  | @oneSum _ M₁ M₂ _ _ hdisj hne₁ hne₂ _ _ =>
    have : M₁.Nonempty := ⟨hne₁⟩; have : M₂.Nonempty := ⟨hne₂⟩
    exact not_connected_disjointSum M₁ M₂ hdisj (e.connected_iff.mpr fanoMatroid_connected)
  | @twoSum _ M₁ M₂ p _ _ hsum _ _ =>
    have hAsub : M₁.E \ {p} ⊆ (binarySum M₁ M₂).E := hsum.ground_eq_union ▸ subset_union_left
    have hBsub : M₂.E \ {p} ⊆ (binarySum M₁ M₂).E := hsum.ground_eq_union ▸ subset_union_right
    have hcompl : Set.univ \ e.image (M₁.E \ {p}) = e.image (M₂.E \ {p}) := by
      rw [← fanoMatroid_ground, ← e.image_ground, ← e.image_sdiff, hsum.sdiff_eq_compl]
    have hA2 : 2 ≤ (e.image (M₁.E \ {p})).ncard := by
      rw [e.ncard_image hAsub]; exact hsum.two_le_ncard_left
    have hB2 : 2 ≤ (Set.univ \ e.image (M₁.E \ {p})).ncard := by
      rw [hcompl, e.ncard_image hBsub]; exact hsum.two_le_ncard_right
    have h5 := fanoMatroid_rk_add_rk_compl_ge_five hA2 hB2
    rw [hcompl, e.rk_image hAsub, e.rk_image hBsub] at h5
    have hle := hsum.rk_add_rk_le_rank_add_one
    have hrk : (binarySum M₁ M₂).rank = 3 := e.rank_eq.trans fanoMatroid_rank
    omega
  | threeSum _ _ hsum _ _ =>
    have h8 := hsum.eight_le_ncard_ground
    have h7 := e.ncard_image Subset.rfl
    rw [Iso.image_ground, fanoMatroid_ground, ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h7
    omega

/-- **Sharpness counterexample (binary, non-regular)**: the Fano matroid $F_7$ (`fanoMatroid`) is
finite and binary yet is not Seymour-decomposable, showing that the regularity hypothesis in
Seymour's Regular Matroid Decomposition Theorem cannot be weakened to binarity. -/
theorem not_isSeymourDecomposable_fanoMatroid : ¬ fanoMatroid.IsSeymourDecomposable :=
  fun h ↦ not_iso_fanoMatroid_of_isSeymourDecomposable h (Iso.refl fanoMatroid)

end BaseCasesAndSharpness

end Matroid
