module

public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisVcd.TripleCohomology
public import TauCeti.AlgebraicTopology.Cellular.Naturality
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import TauCeti.Algebra.Homology.LinearYoneda
import TauCeti.AlgebraicTopology.Cellular.Incidence

/-!
# Relative Cellular Cohomology of Finite-Dimensional Relative CW Complexes

For any relative CW complex `(C, D)` in a Hausdorff space `X`, any commutative ring `R`, and any
`R`-module `M`, this module establishes the cellular–singular cohomology comparison via
`ShortComplex.RightHomologyData`:

1. **Skeletal vanishing**: `H^k(Xⁿ, Xⁿ⁻¹; M) = 0` for `k ≠ n` and `H^k(Xⁿ, X⁻¹; M) = 0` for `k > n`,
   using the fact that `H_k(Xⁿ, Xⁿ⁻¹; R)` is free (hence projective) in every degree.
2. **Skeletal cellular cohomology isomorphism**:
   `Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(Xⁿ⁺¹, X⁻¹; M)`, natural under cellular maps.
3. **Finite-dimensional stabilization & comparison**: when `C` is finite-dimensional, the inclusion
   `(Xⁿ⁺¹, X⁻¹) ⟶ (C, D)` induces an isomorphism on `Hⁿ(-; M)`, yielding a natural isomorphism
   `Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(C, D; M)` (`TauCeti.cellularSingularCohomologyIso`).

## Main declarations

- `TauCeti.isZero_singularCohomology_skeletonPair_of_ne`: vanishing of `H^k(Xⁿ, Xⁿ⁻¹; M)` for
  `k ≠ n`.
- `TauCeti.isZero_singularCohomology_skeletonBasePair_of_lt`: vanishing of `H^k(Xⁿ, X⁻¹; M)` for
  `n < k`.
- `TauCeti.cellularCohomologyIso`: `Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(Xⁿ⁺¹, X⁻¹; M)`.
- `TauCeti.cellularCohomologyIso_hom_naturality`: naturality of `cellularCohomologyIso`.
- `TauCeti.isIso_singularCohomologyMap_skeletonBasePairToComplex`: stabilization from `Xᵐ` to `C`
  for `k < m` when `C` is finite-dimensional.
- `TauCeti.cellularSingularCohomologyIso`: `Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(C, D; M)`.
- `TauCeti.cellularSingularCohomologyIso_hom_naturality`: naturality under cellular maps.
-/

public section

noncomputable section

open CategoryTheory Limits Topology Topology.RelCWComplex HomologicalComplex

universe w

namespace TauCeti

section SkeletalCohomology

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type w) [CommRing R] (M : ModuleCat.{w} R)

/-- Every relative homology group `Hₖ(Xⁿ, Xⁿ⁻¹; R)` of a skeletal pair is projective over `R`. -/
instance projective_singularHomology_skeletonPair (n k : ℕ) :
    Projective ((skeletonPair C n).singularHomology (ModuleCat.of R R) k) := by
  by_cases hk : k = n
  · subst hk
    exact ModuleCat.projective_of_free (cellularChainBasis C R k)
  · exact (isZero_singularHomology_skeletonPair_of_ne C (ModuleCat.of R R) hk).projective

/-- The cohomology of consecutive skeleta vanishes outside the degree of their cells:
`Hᵏ(Xⁿ, Xⁿ⁻¹; M) = 0` for `k ≠ n`. -/
theorem isZero_singularCohomology_skeletonPair_of_ne {n k : ℕ} (hk : k ≠ n) :
    IsZero ((skeletonPair C n).singularCohomology (ModuleCat.of R R) R M k) := by
  have hz : IsZero ((skeletonPair C n).singularHomology (ModuleCat.of R R) k) :=
    isZero_singularHomology_skeletonPair_of_ne C (ModuleCat.of R R) hk
  have : Subsingleton ((skeletonPair C n).singularHomology (ModuleCat.of R R) k ⟶ M) :=
    ⟨hz.eq_of_src⟩
  have hbij := (skeletonPair C n).singularKronecker_bijective_of_projective_homology
    (ModuleCat.of R R) M k
  have : Subsingleton ((skeletonPair C n).singularCohomology (ModuleCat.of R R) R M k) :=
    hbij.1.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

/-- **The cohomology of a skeleton relative to the base vanishes above its dimension**:
`Hᵏ(Xⁿ, X⁻¹; M) = 0` for `n < k`. -/
theorem isZero_singularCohomology_skeletonBasePair_of_lt {n k : ℕ} (hk : n < k) :
    IsZero ((skeletonBasePair C n).singularCohomology (ModuleCat.of R R) R M k) := by
  induction n with
  | zero => exact isZero_singularCohomology_skeletonPair_of_ne C R M hk.ne'
  | succ n ih =>
    exact ((skeletonBaseTriple C n).singularCohomology_exact_total
      (ModuleCat.of R R) R M k).isZero_X₂
      ((isZero_singularCohomology_skeletonPair_of_ne C R M (by lia)).eq_of_src _ _)
      ((ih (by lia)).eq_of_tgt _ _)

/-- The cohomological connecting morphism `Hⁿ(Xⁿ, X⁻¹; M) ⟶ Hⁿ⁺¹(Xⁿ⁺¹, Xⁿ; M)` of the triple
`(Xⁿ⁺¹, Xⁿ, X⁻¹)`. -/
private def skeletonBaseTripleCohomδ (n : ℕ) :
    (skeletonBasePair C n).singularCohomology (ModuleCat.of R R) R M n ⟶
      (skeletonPair C (n + 1)).singularCohomology (ModuleCat.of R R) R M (n + 1) :=
  (skeletonBaseTriple C n).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1)

@[reassoc (attr := simp)]
private lemma skeletonBaseTripleCohomδ_comp_toSkeletonPair (n : ℕ) :
    skeletonBaseTripleCohomδ C R M n ≫
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1) = 0 := by
  rw [skeletonBasePairToSkeletonPair_succ]
  exact (skeletonBaseTriple C n).singularCohomologyδ_comp (ModuleCat.of R R) R M n (n + 1)

@[reassoc (attr := simp)]
private lemma toSucc_comp_skeletonBaseTripleCohomδ (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSucc C n) n ≫
      skeletonBaseTripleCohomδ C R M n = 0 := by
  rw [skeletonBasePairToSucc_def]
  exact (skeletonBaseTriple C n).comp_singularCohomologyδ (ModuleCat.of R R) R M n (n + 1)

private lemma skeletonBaseTriple_singularCohomology_exact_outer (n : ℕ) :
    (ShortComplex.mk (skeletonBaseTripleCohomδ C R M n)
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1))
      (skeletonBaseTripleCohomδ_comp_toSkeletonPair C R M n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((skeletonBaseTriple C n).singularCohomology_exact_outer (ModuleCat.of R R) R M n (n + 1))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans (Category.comp_id _).symm
  · exact (Category.id_comp _).trans <|
      (congrArg (fun g ↦ TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        g (n + 1)) (skeletonBasePairToSkeletonPair_succ C n)).trans
        (Category.comp_id _).symm

private lemma skeletonBaseTriple_singularCohomology_exact_inner (n : ℕ) :
    (ShortComplex.mk
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSucc C n) n)
      (skeletonBaseTripleCohomδ C R M n)
      (toSucc_comp_skeletonBaseTripleCohomδ C R M n)).Exact := by
  refine ShortComplex.exact_of_iso ?_
    ((skeletonBaseTriple C n).singularCohomology_exact_inner (ModuleCat.of R R) R M n (n + 1))
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_
  · exact (Category.id_comp _).trans <|
      (congrArg (fun g ↦ TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        g n) (skeletonBasePairToSucc_def C n)).trans
        (Category.comp_id _).symm
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

private instance epi_singularCohomologyMap_skeletonBasePairToSkeletonPair (n : ℕ) :
    Epi (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSkeletonPair C n) n) := by
  cases n with
  | zero =>
    rw [skeletonBasePairToSkeletonPair_zero, TopPair.singularCohomologyMap_id]
    infer_instance
  | succ n =>
    rw [skeletonBasePairToSkeletonPair_succ]
    exact ((skeletonBaseTriple C n).singularCohomology_exact_total
      (ModuleCat.of R R) R M (n + 1)).epi_f
      ((isZero_singularCohomology_skeletonBasePair_of_lt C R M (by lia)).eq_of_tgt _ _)

private instance mono_singularCohomologyMap_skeletonBasePairToSucc (n : ℕ) :
    Mono (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSucc C n) n) := by
  rw [skeletonBasePairToSucc_def]
  exact ((skeletonBaseTriple C n).singularCohomology_exact_total
    (ModuleCat.of R R) R M n).mono_g
    ((isZero_singularCohomology_skeletonPair_of_ne C R M (by lia)).eq_of_src _ _)

/-- The Kronecker identification `Hⁿ(Xⁿ, Xⁿ⁻¹; M) ≅ Hom_R(Cₙ^{cell}(C; R), M)`. -/
private def skeletonPairKroneckerIso (n : ℕ) :
    (skeletonPair C n).singularCohomology (ModuleCat.of R R) R M n ≅
      ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).X n :=
  ((skeletonPair C n).singularKroneckerEquivOfProjectiveHomology
      (ModuleCat.of R R) M n).toModuleIso ≪≫
    (Linear.homCongr R (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)).symm
      (Iso.refl M)).toModuleIso

private lemma skeletonPairKroneckerIso_hom_apply (n : ℕ)
    (α : (skeletonPair C n).singularCohomology (ModuleCat.of R R) R M n) :
    (skeletonPairKroneckerIso C R M n).hom α =
      eqToHom (cellularChainComplex_X C (ModuleCat.of R R) n) ≫
        (skeletonPair C n).singularKronecker R n α := by
  change (Linear.homCongr R (eqToIso (cellularChainComplex_X C (ModuleCat.of R R) n)).symm
      (Iso.refl M))
      ((skeletonPair C n).singularKroneckerEquivOfProjectiveHomology (ModuleCat.of R R) M n α) = _
  rw [TopPair.singularKroneckerEquivOfProjectiveHomology_apply, Linear.homCongr_apply]
  simp only [Iso.symm_inv, eqToIso.hom, Iso.refl_hom, Category.comp_id]

/-- The map of triples `(Xⁿ⁺¹, Xⁿ, X⁻¹) ⟶ (Xⁿ⁺¹, Xⁿ, Xⁿ⁻¹)`, the identity on the two larger
skeleta. -/
private def skeletonBaseTripleToSkeletonTriple' (n : ℕ) :
    skeletonBaseTriple C n ⟶ skeletonTriple C n :=
  ⟨ComposableArrows.homMk₂
    (TopCat.ofHom (ContinuousMap.inclusion (skeletonLT_zero_subset_skeletonLT C n)))
    (𝟙 _) (𝟙 _) rfl rfl⟩

private lemma skeletonBaseTripleToSkeletonTriple'_inner (n : ℕ) :
    TopTriple.innerPair.map (skeletonBaseTripleToSkeletonTriple' C n) =
      skeletonBasePairToSkeletonPair C n := by
  refine MorphismProperty.Arrow.Hom.ext ?_ ?_
  · ext x
    exact Subtype.ext (congrArg (fun g ↦ (g x).1) (skeletonBasePairToSkeletonPair_snd C n)).symm
  · ext x
    exact (congrArg (fun g ↦ g x) (skeletonBasePairToSkeletonPair_fst C n)).symm

private lemma skeletonBaseTripleToSkeletonTriple'_outer (n : ℕ) :
    TopTriple.outerPair.map (skeletonBaseTripleToSkeletonTriple' C n) = 𝟙 _ := by
  ext : 2 <;> rfl

/-- The cellular cochain differential `dⁿ : Hom(Cₙ, M) ⟶ Hom(Cₙ₊₁, M)` agrees via the Kronecker
isomorphisms with `(Xⁿ, X⁻¹) ⟶ (Xⁿ, Xⁿ⁻¹)` followed by `skeletonBaseTripleCohomδ`. -/
private lemma skeletonPairKroneckerIso_hom_comp_d (n : ℕ) :
    (skeletonPairKroneckerIso C R M n).hom ≫
        ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) =
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairToSkeletonPair C n) n ≫
        skeletonBaseTripleCohomδ C R M n ≫ (skeletonPairKroneckerIso C R M (n + 1)).hom := by
  ext α
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply, ModuleCat.comp_apply,
    TauCeti.ChainComplex.linearYonedaObj_d_apply, skeletonPairKroneckerIso_hom_apply,
    skeletonPairKroneckerIso_hom_apply, cellularChainComplex_d]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [cellularDifferential_eq_singularHomologyδ]
  have hnat := TopTriple.singularCohomologyδ_naturality (skeletonBaseTriple C n)
    (ModuleCat.of R R) M (skeletonBaseTripleToSkeletonTriple' C n) n (n + 1) rfl
  rw [skeletonBaseTripleToSkeletonTriple'_outer, TopPair.singularCohomologyMap_id,
    skeletonBaseTripleToSkeletonTriple'_inner] at hnat
  have hnat_α :
      (skeletonTriple C n).singularCohomologyδ (ModuleCat.of R R) R M n (n + 1) rfl α =
        skeletonBaseTripleCohomδ C R M n
          (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
            (skeletonBasePairToSkeletonPair C n) n α) :=
    ConcreteCategory.congr_hom hnat α
  congr 1
  rw [← hnat_α]
  exact (skeletonTriple C n).singularCohomology_kronecker_δ (ModuleCat.of R R) M n α

private lemma cellularCochainDifferential_eq (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) =
      ((skeletonPairKroneckerIso C R M n).inv ≫
          TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
            (skeletonBasePairToSkeletonPair C n) n) ≫
        (skeletonBaseTripleCohomδ C R M n ≫ (skeletonPairKroneckerIso C R M (n + 1)).hom) := by
  have h := congrArg ((skeletonPairKroneckerIso C R M n).inv ≫ ·)
    (skeletonPairKroneckerIso_hom_comp_d C R M n)
  rw [← Category.assoc, Iso.inv_hom_id, Category.id_comp] at h
  simpa only [Category.assoc] using h

/-- The canonical projection `Cⁿ(C; M) ⟶ Hⁿ(Xⁿ, X⁻¹; M)` onto cellular cochains modulo
coboundaries, i.e., the opcycles of the cellular cochain complex. -/
private def cellularOpcyclesπ (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).X n ⟶
      (skeletonBasePair C n).singularCohomology (ModuleCat.of R R) R M n :=
  (skeletonPairKroneckerIso C R M n).inv ≫
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSkeletonPair C n) n

private instance epi_cellularOpcyclesπ (n : ℕ) : Epi (cellularOpcyclesπ C R M n) := by
  unfold cellularOpcyclesπ
  infer_instance

private lemma d_comp_cellularOpcyclesπ (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d (n - 1) n ≫
      cellularOpcyclesπ C R M n = 0 := by
  cases n with
  | zero =>
    rw [((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).shape 0 0 (by simp),
      zero_comp]
  | succ n =>
    simp only [Nat.succ_sub_one, cellularCochainDifferential_eq, cellularOpcyclesπ,
      Category.assoc, Iso.hom_inv_id_assoc, skeletonBaseTripleCohomδ_comp_toSkeletonPair,
      comp_zero]

private def cellularOpcyclesIsCokernel (n : ℕ) :
    IsColimit (CokernelCofork.ofπ (cellularOpcyclesπ C R M n)
      (d_comp_cellularOpcyclesπ C R M n)) := by
  cases n with
  | zero =>
    have hf : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d 0 0 = 0 :=
      ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).shape 0 0 (by simp)
    have h0 : IsIso (cellularOpcyclesπ C R M 0) := by
      unfold cellularOpcyclesπ
      rw [skeletonBasePairToSkeletonPair_zero, TopPair.singularCohomologyMap_id]
      infer_instance
    exact IsColimit.ofIsoColimit (CokernelCofork.IsColimit.ofId _ hf)
      (Cofork.ext (asIso (cellularOpcyclesπ C R M 0)) (by simp))
  | succ n =>
    have hEx := skeletonBaseTriple_singularCohomology_exact_outer C R M n
    have : Epi (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1)) :=
      epi_singularCohomologyMap_skeletonBasePairToSkeletonPair C R M (n + 1)
    have hs_zero : ∀ (s : CokernelCofork
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d (n + 1 - 1) (n + 1))),
        skeletonBaseTripleCohomδ C R M n ≫
          (skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π = 0 := by
      intro s
      have hs : ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) ≫
          s.π = 0 := by simpa using s.condition
      rw [cellularCochainDifferential_eq] at hs
      change (cellularOpcyclesπ C R M n ≫ skeletonBaseTripleCohomδ C R M n ≫
        (skeletonPairKroneckerIso C R M (n + 1)).hom) ≫ s.π = 0 at hs
      rw [Category.assoc] at hs
      exact (cancel_epi (cellularOpcyclesπ C R M n)).1 (hs.trans (comp_zero.symm))
    refine Cofork.IsColimit.mk _
      (fun s ↦ hEx.gIsCokernel.desc (CokernelCofork.ofπ
        ((skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π) (hs_zero s)))
      (fun s ↦ by
        let c := CokernelCofork.ofπ ((skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π)
          (hs_zero s)
        have hfac : TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
            (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1) ≫
              hEx.gIsCokernel.desc c =
            (skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π :=
          hEx.gIsCokernel.fac c WalkingParallelPair.one
        change ((skeletonPairKroneckerIso C R M (n + 1)).inv ≫
          TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
            (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1)) ≫
          hEx.gIsCokernel.desc c = s.π
        rw [Category.assoc, hfac, Iso.inv_hom_id_assoc])
      (fun s m hm ↦ by
        rw [← cancel_epi (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1))]
        have hm' := congrArg ((skeletonPairKroneckerIso C R M (n + 1)).hom ≫ ·) hm
        change ((skeletonPairKroneckerIso C R M (n + 1)).hom ≫
            ((skeletonPairKroneckerIso C R M (n + 1)).inv ≫
              TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
                (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1))) ≫ m =
          (skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π at hm'
        rw [← Category.assoc, Iso.hom_inv_id, Category.id_comp] at hm'
        let c := CokernelCofork.ofπ ((skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π)
          (hs_zero s)
        have hfac : TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
            (skeletonBasePairToSkeletonPair C (n + 1)) (n + 1) ≫
              hEx.gIsCokernel.desc c =
            (skeletonPairKroneckerIso C R M (n + 1)).hom ≫ s.π :=
          hEx.gIsCokernel.fac c WalkingParallelPair.one
        exact hm'.trans hfac.symm)

private lemma cellularOpcyclesIsCokernel_desc (n : ℕ) :
    (cellularOpcyclesIsCokernel C R M n).desc (CokernelCofork.ofπ
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1))
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d_comp_d
          (n - 1) n (n + 1))) =
      skeletonBaseTripleCohomδ C R M n ≫ (skeletonPairKroneckerIso C R M (n + 1)).hom := by
  rw [← cancel_epi (cellularOpcyclesπ C R M n)]
  have hfac := (cellularOpcyclesIsCokernel C R M n).fac (CokernelCofork.ofπ
    (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1))
    (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d_comp_d
      (n - 1) n (n + 1))) WalkingParallelPair.one
  exact hfac.trans (cellularCochainDifferential_eq C R M n)

private lemma cellularRightHomology_wι (n : ℕ) :
    TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSucc C n) n ≫
      (cellularOpcyclesIsCokernel C R M n).desc (CokernelCofork.ofπ
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1))
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d_comp_d
          (n - 1) n (n + 1))) = 0 := by
  rw [cellularOpcyclesIsCokernel_desc, ← Category.assoc, toSucc_comp_skeletonBaseTripleCohomδ,
    zero_comp]

private def cellularRightHomologyHι (n : ℕ) :
    IsLimit (KernelFork.ofι
      (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairToSucc C n) n) (cellularRightHomology_wι C R M n)) := by
  have hEx := skeletonBaseTriple_singularCohomology_exact_inner C R M n
  have : Mono (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSucc C n) n) :=
    mono_singularCohomologyMap_skeletonBasePairToSucc C R M n
  have : IsIso (skeletonPairKroneckerIso C R M (n + 1)).hom :=
    (skeletonPairKroneckerIso C R M (n + 1)).isIso_hom
  have : Mono (skeletonPairKroneckerIso C R M (n + 1)).hom := IsIso.mono_of_iso _
  exact IsLimit.ofIsoLimit
    (isKernelCompMono hEx.fIsKernel (skeletonPairKroneckerIso C R M (n + 1)).hom
      (cellularOpcyclesIsCokernel_desc C R M n))
    (Fork.ext (Iso.refl _) (by simp))

/-- **The cohomology of the cellular cochain complex as a right homology datum**: in degree `n` the
cellular opcycles are `Hⁿ(Xⁿ, X⁻¹; M)` and the cellular cohomology is `Hⁿ(Xⁿ⁺¹, X⁻¹; M)`. -/
private def cellularRightHomologyData (n : ℕ) :
    (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).sc'
      (n - 1) n (n + 1)).RightHomologyData where
  Q := (skeletonBasePair C n).singularCohomology (ModuleCat.of R R) R M n
  H := (skeletonBasePair C (n + 1)).singularCohomology (ModuleCat.of R R) R M n
  p := cellularOpcyclesπ C R M n
  ι := TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
    (skeletonBasePairToSucc C n) n
  wp := d_comp_cellularOpcyclesπ C R M n
  hp := cellularOpcyclesIsCokernel C R M n
  wι := cellularRightHomology_wι C R M n
  hι := cellularRightHomologyHι C R M n

/-- **Cellular cohomology equals the relative cohomology of the `(n + 1)`-skeleton**:
`Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(Xⁿ⁺¹, X⁻¹; M)`. -/
def cellularCohomologyIso (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homology n ≅
      (skeletonBasePair C (n + 1)).singularCohomology (ModuleCat.of R R) R M n :=
  ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homologyIsoSc'
      (n - 1) n (n + 1) (by cases n <;> simp) (by simp) ≪≫
    (cellularRightHomologyData C R M n).homologyIso

end SkeletalCohomology

section NaturalityAndStabilization

variable {X Y : Type w} [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
  {D : Set X} {E : Set Y} (C : Set X) [RelCWComplex C D] (C' : Set Y) [RelCWComplex C' E]
  {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f)
  (R : Type w) [CommRing R] (M : ModuleCat.{w} R)

private def cellularCochainMap :
    ((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M) ⟶
      ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M) :=
  (TauCeti.ChainComplex.linearYonedaFunctor R M).map
    (Opposite.op (cellularChainComplexMap C C' hf (ModuleCat.of R R)))

private lemma skeletonPairKroneckerIso_naturality (n : ℕ) :
    (cellularCochainMap C C' hf R M).f n ≫ (skeletonPairKroneckerIso C R M n).inv =
      (skeletonPairKroneckerIso C' R M n).inv ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonPairMap C C' hf n) n := by
  rw [← cancel_epi (skeletonPairKroneckerIso C' R M n).hom, ← Category.assoc,
    ← Category.assoc, Iso.hom_inv_id, Category.id_comp, Iso.comp_inv_eq]
  ext α
  rw [ModuleCat.comp_apply, ModuleCat.comp_apply]
  rw [cellularCochainMap, TauCeti.ChainComplex.linearYonedaFunctor_map_f_hom_apply,
    skeletonPairKroneckerIso_hom_apply, skeletonPairKroneckerIso_hom_apply,
    TopPair.singularKronecker_naturality]
  change (cellularChainComplexMap C C' hf (ModuleCat.of R R)).f n ≫
      eqToHom _ ≫ (skeletonPair C' n).singularKronecker R n α = _
  rw [cellularChainComplexMap_f]
  simp [cellularChainGroupMap_def, Category.assoc]

private lemma cellularOpcyclesπ_naturality (n : ℕ) :
    (cellularCochainMap C C' hf R M).f n ≫ cellularOpcyclesπ C R M n =
      cellularOpcyclesπ C' R M n ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairMap C C' hf n) n := by
  unfold cellularOpcyclesπ
  rw [← Category.assoc, skeletonPairKroneckerIso_naturality, Category.assoc,
    ← TopPair.singularCohomologyMap_comp, Category.assoc,
    ← TopPair.singularCohomologyMap_comp, skeletonBasePairMap_comp_toSkeletonPair]

/-- Naturality of `TauCeti.cellularCohomologyIso` under cellular maps of relative CW complexes. -/
@[reassoc]
lemma cellularCohomologyIso_hom_naturality (n : ℕ) :
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor R M).map
        (Opposite.op (cellularChainComplexMap C C' hf (ModuleCat.of R R)))) n ≫
        (cellularCohomologyIso C R M n).hom =
      (cellularCohomologyIso C' R M n).hom ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairMap C C' hf (n + 1)) n := by
  let φ := cellularCochainMap C C' hf R M
  let Sφ := (HomologicalComplex.shortComplexFunctor' (ModuleCat.{w} R)
    (ComplexShape.up ℕ) (n - 1) n (n + 1)).map φ
  have hop : opcyclesMap φ n ≫
      (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).opcyclesIsoSc'
        (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).hom =
      (((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M).opcyclesIsoSc'
        (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).hom ≫
        ShortComplex.opcyclesMap Sφ := by
    apply (cancel_epi
      (((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M).pOpcycles n)).1
    rw [← Category.assoc, p_opcyclesMap, Category.assoc, pOpcycles_opcyclesIsoSc'_hom,
      pOpcycles_opcyclesIsoSc'_hom_assoc, ShortComplex.p_opcyclesMap]
    rfl
  have hsc :
      homologyMap φ n ≫
        (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homologyIsoSc'
          (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).hom =
      (((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M).homologyIsoSc'
          (n - 1) n (n + 1) (by cases n <;> simp) (by simp)).hom ≫
        ShortComplex.homologyMap Sφ := by
    apply (cancel_mono (ShortComplex.homologyι _)).1
    simp only [Category.assoc, homologyIsoSc'_hom_ι]
    rw [← Category.assoc, homologyι_naturality, Category.assoc, hop]
    simp only [ShortComplex.homologyι_naturality, homologyIsoSc'_hom_ι_assoc]
  let γ : ShortComplex.RightHomologyMapData Sφ
      (cellularRightHomologyData C' R M n) (cellularRightHomologyData C R M n) :=
    { φQ := TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairMap C C' hf n) n
      φH := TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairMap C C' hf (n + 1)) n
      commp := (cellularOpcyclesπ_naturality C C' hf R M n).symm
      commg' := by
        have h1 := cellularOpcyclesπ_naturality C C' hf R M n
        have hp1 : (cellularRightHomologyData C R M n).p ≫
            (cellularRightHomologyData C R M n).g' =
            ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) :=
          ShortComplex.RightHomologyData.p_g' _
        have hp2 : (cellularRightHomologyData C' R M n).p ≫
            (cellularRightHomologyData C' R M n).g' =
            ((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) :=
          ShortComplex.RightHomologyData.p_g' _
        have hφ : φ.f n ≫ (cellularRightHomologyData C R M n).p ≫
            (cellularRightHomologyData C R M n).g' =
          (cellularRightHomologyData C' R M n).p ≫
            (cellularRightHomologyData C' R M n).g' ≫ φ.f (n + 1) := by
          calc φ.f n ≫ (cellularRightHomologyData C R M n).p ≫
                (cellularRightHomologyData C R M n).g'
              = φ.f n ≫ ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).d
                  n (n + 1) := by rw [hp1]
            _ = ((cellularChainComplex C' (ModuleCat.of R R)).linearYonedaObj R M).d n (n + 1) ≫
                  φ.f (n + 1) := φ.comm n (n + 1)
            _ = ((cellularRightHomologyData C' R M n).p ≫
                  (cellularRightHomologyData C' R M n).g') ≫ φ.f (n + 1) := by rw [hp2]
            _ = (cellularRightHomologyData C' R M n).p ≫
                  (cellularRightHomologyData C' R M n).g' ≫ φ.f (n + 1) := Category.assoc _ _ _
        apply (cancel_epi (cellularOpcyclesπ C' R M n)).1
        change (cellularOpcyclesπ C' R M n ≫
            TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
              (skeletonBasePairMap C C' hf n) n) ≫ (cellularRightHomologyData C R M n).g' =
          (cellularOpcyclesπ C' R M n ≫ (cellularRightHomologyData C' R M n).g') ≫ φ.f (n + 1)
        rw [← h1]
        change (φ.f n ≫ (cellularRightHomologyData C R M n).p) ≫
            (cellularRightHomologyData C R M n).g' =
          ((cellularRightHomologyData C' R M n).p ≫
            (cellularRightHomologyData C' R M n).g') ≫ φ.f (n + 1)
        rw [Category.assoc, Category.assoc]
        exact hφ
      commι := by
        simp only [cellularRightHomologyData, ← TopPair.singularCohomologyMap_comp,
          ← skeletonBasePairInclusion_succ, skeletonBasePairMap_comp_inclusion] }
  have hrhd := γ.homologyMap_comm
  unfold cellularCohomologyIso
  change homologyMap φ n ≫
      (((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homologyIsoSc'
        (n - 1) n (n + 1) (by cases n <;> simp) (by simp) ≪≫
        (cellularRightHomologyData C R M n).homologyIso).hom = _
  rw [Iso.trans_hom, ← Category.assoc, hsc, Category.assoc, hrhd, ← Category.assoc]
  rfl

end NaturalityAndStabilization

section Stabilization

variable {X : Type w} [TopologicalSpace X] [T2Space X] {D : Set X} (C : Set X) [RelCWComplex C D]
  (R : Type w) [CommRing R] (M : ModuleCat.{w} R)

/-- Attaching cells of dimension `m + 1` leaves singular cohomology in degree `k < m` unchanged. -/
lemma isIso_singularCohomologyMap_skeletonBasePairToSucc {m k : ℕ} (hk : k < m) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSucc C m) k) := by
  have : Mono (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSucc C m) k) := by
    rw [skeletonBasePairToSucc_def]
    exact ((skeletonBaseTriple C m).singularCohomology_exact_total
      (ModuleCat.of R R) R M k).mono_g
      ((isZero_singularCohomology_skeletonPair_of_ne C R M (by lia)).eq_of_src _ _)
  have : Epi (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToSucc C m) k) := by
    rw [skeletonBasePairToSucc_def]
    exact ((skeletonBaseTriple C m).singularCohomology_exact_inner
      (ModuleCat.of R R) R M k (k + 1) (by lia)).epi_f
      ((isZero_singularCohomology_skeletonPair_of_ne C R M (by lia)).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Cohomology in degree `k` is stable under inclusions of skeleta of dimension greater than `k`. -/
lemma isIso_singularCohomologyMap_skeletonBasePairInclusion {n m k : ℕ}
    (h : n ≤ m) (hk : k < n) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairInclusion C h) k) := by
  induction m, h using Nat.le_induction with
  | base =>
    simp only [skeletonBasePairInclusion_refl, TopPair.singularCohomologyMap_id]
    infer_instance
  | succ m h ih =>
    have := ih
    have := isIso_singularCohomologyMap_skeletonBasePairToSucc C R M (m := m) (by lia : k < m)
    have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (skeletonBasePairInclusion C m.le_succ) k) := by
      rw [skeletonBasePairInclusion_succ]
      infer_instance
    rw [← skeletonBasePairInclusion_comp C h m.le_succ, TopPair.singularCohomologyMap_comp]
    infer_instance

/-- For a finite-dimensional relative CW complex, inclusion of any skeleton of dimension greater
than `k` induces an isomorphism on degree-`k` relative singular cohomology. -/
lemma isIso_singularCohomologyMap_skeletonBasePairToComplex [FiniteDimensional C]
    {m k : ℕ} (hk : k < m) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToComplex C m) k) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    (FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D))
  let M' := max m N
  have hM' : (skeletonLT C ((M' + 1 : ℕ) : ℕ∞) : Set X) = C :=
    skeletonLT_eq_complex_of_isEmpty_cell C (M' + 1) fun j hj ↦ hN j (by dsimp [M'] at hj; lia)
  have hIsoTo : IsIso (skeletonBasePairToComplex C M') :=
    isIso_skeletonBasePairToComplex_of_eq C M' hM'
  have : IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToComplex C M') k) :=
    (TopPair.singularCohomologyFunctor (ModuleCat.of R R) R M k).map_isIso
      (skeletonBasePairToComplex C M').op
  have := isIso_singularCohomologyMap_skeletonBasePairInclusion C R M (le_max_left m N) hk
  have hfac := TopPair.singularCohomologyMap_comp
    (skeletonBasePairInclusion C (le_max_left m N)) (skeletonBasePairToComplex C M')
    (R := ModuleCat.of R R) (k := R) (M := M) k
  rw [skeletonBasePairInclusion_comp_toComplex] at hfac
  rw [hfac]
  infer_instance

instance isIso_singularCohomologyMap_skeletonBasePairToComplex_succ [FiniteDimensional C]
    (n : ℕ) :
    IsIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToComplex C (n + 1)) n) :=
  isIso_singularCohomologyMap_skeletonBasePairToComplex C R M (by lia)

/-- **Cellular cohomology is relative singular cohomology** for any finite-dimensional relative
CW complex `(C, D)`: `Hⁿ(Hom_R(C_*^{cell}(C; R), M)) ≅ Hⁿ(C, D; M)`. -/
def cellularSingularCohomologyIso [FiniteDimensional C] (n : ℕ) :
    ((cellularChainComplex C (ModuleCat.of R R)).linearYonedaObj R M).homology n ≅
      (complexBasePair C).singularCohomology (ModuleCat.of R R) R M n :=
  cellularCohomologyIso C R M n ≪≫
    (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
      (skeletonBasePairToComplex C (n + 1)) n)).symm

/-- Naturality of `TauCeti.cellularSingularCohomologyIso` under cellular maps of finite-dimensional
relative CW complexes. -/
@[reassoc]
lemma cellularSingularCohomologyIso_hom_naturality {Y : Type w} [TopologicalSpace Y] [T2Space Y]
    {E : Set Y} (C' : Set Y) [RelCWComplex C' E] [FiniteDimensional C] [FiniteDimensional C']
    {f : TopCat.of C ⟶ TopCat.of C'} (hf : IsCellular C C' f) (n : ℕ) :
    homologyMap ((TauCeti.ChainComplex.linearYonedaFunctor R M).map
        (Opposite.op (cellularChainComplexMap C C' hf (ModuleCat.of R R)))) n ≫
        (cellularSingularCohomologyIso C R M n).hom =
      (cellularSingularCohomologyIso C' R M n).hom ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (complexBasePairMap C C' hf) n := by
  have hnat := cellularCohomologyIso_hom_naturality C C' hf R M n
  change homologyMap (cellularCochainMap C C' hf R M) n ≫ (cellularCohomologyIso C R M n).hom =
      (cellularCohomologyIso C' R M n).hom ≫
        TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairMap C C' hf (n + 1)) n at hnat
  unfold cellularSingularCohomologyIso
  change homologyMap (cellularCochainMap C C' hf R M) n ≫
      (cellularCohomologyIso C R M n ≪≫
        (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairToComplex C (n + 1)) n)).symm).hom =
    (cellularCohomologyIso C' R M n ≪≫
        (asIso (TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
          (skeletonBasePairToComplex C' (n + 1)) n)).symm).hom ≫
      TopPair.singularCohomologyMap (R := ModuleCat.of R R) (k := R) (M := M)
        (complexBasePairMap C C' hf) n
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom, ← Category.assoc, hnat,
    Category.assoc, ← Category.assoc, Iso.comp_inv_eq, Category.assoc, Category.assoc]
  refine congrArg ((cellularCohomologyIso C' R M n).hom ≫ ·) ?_
  rw [Iso.eq_inv_comp]
  dsimp only [asIso_hom]
  rw [← TopPair.singularCohomologyMap_comp, ← TopPair.singularCohomologyMap_comp,
    skeletonBasePairMap_comp_toComplex]

end Stabilization

end TauCeti
