module

public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.Basic
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.CutDown
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.StrictComparison
public import PaperLib.Analysis.OperatorAlgebraClassification.CuntzComparison.TracialRank
public import PaperLib.Analysis.OperatorAlgebraClassification.HigsonKK
public import PaperLib.Analysis.OperatorAlgebraClassification.MatrixK0
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Intertwining
public import PaperLib.Analysis.OperatorAlgebraClassification.NuclearIntertwining.Nuclear
public import PaperLib.Analysis.OperatorAlgebraClassification.SpectralNuclearity
public import PaperLib.Analysis.OperatorAlgebraClassification.UnitaryK1
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.UnitInterval
public import TauCeti.Analysis.CStarAlgebra.Action.CrossedProduct.Full
public import TauCeti.Analysis.CStarAlgebra.Quotient

/-!
# Simple, Purely Infinite, Kirchberg, Jiang--Su Stable, and UCT Bootstrap $C^*$-Algebras

Develops the canonical (under standard Lean axioms) structural classes of the
Elliott--Kirchberg--Phillips
classification program: simple $C^*$-algebras (`CStarAlgebra.IsSimpleCStarAlgebra`), purely
infinite simple $C^*$-algebras (`CStarAlgebra.IsPurelyInfiniteSimple`) and Kirchberg algebras
(`CStarAlgebra.IsKirchbergAlgebra`) with the tracial state obstruction, prime dimension-drop
algebras $I(p, q)$ (`CStarAlgebra.DimDropAlgebra`) and intrinsic Jiang--Su ($\mathcal{Z}$-)stability
(`CStarAlgebra.IsJiangSuStable`) with an explicit $5$-term commutator decomposition of $1$ in
$I(2, 3)$ refuting finite-dimensional $\mathcal{Z}$-stability, Higson's universal bivariant
category $\mathbf{KK}$ (`CStarAlgebra.KKHom`, `CStarAlgebra.IsKKEquiv`) with $K_0$/$K_1$
realization and non-degeneracy, and the Rosenberg--Schochet UCT bootstrap class $\mathcal{N}$
(`CStarAlgebra.InBootstrapClass`) of separable nuclear $C^*$-algebras with separability,
nuclearity, $KK$-equivalence, Morita/stable-isomorphism descent, $\mathbb{Z}$- and
$\mathbb{R}$-crossed products, finite-dimensional membership, and concrete non-separable and
non-nuclear cone counterexamples.

## Main declarations
- `ULift.instStar`, `ULift.instStarRing`, `ULift.instStarModule`, `ULift.instCStarRing`,
  `ULift.instNonUnitalCStarAlgebra`, `ULift.instCStarAlgebra`, `ULift.starAlgEquiv`
- `CStarAlgebra.IsSimpleCStarAlgebra`, `StarAlgEquiv.isSimpleCStarAlgebra_iff`,
  `CStarAlgebra.isSimpleCStarAlgebra_complex`, `CStarAlgebra.isSimpleCStarAlgebra_cstarMatrix`,
  `CStarAlgebra.not_isSimpleCStarAlgebra_prod`,
  `CStarAlgebra.not_isSimpleCStarAlgebra_complex_prod`
- `CStarAlgebra.IsPurelyInfiniteSimple`, `StarAlgEquiv.isPurelyInfiniteSimple_iff`,
  `CStarAlgebra.IsKirchbergAlgebra`, `StarAlgEquiv.isKirchbergAlgebra_iff`,
  `CStarAlgebra.IsPurelyInfiniteSimple.not_isTracialState`,
  `CStarAlgebra.not_isPurelyInfiniteSimple_complex`,
  `CStarAlgebra.not_isPurelyInfiniteSimple_cstarMatrix`,
  `CStarAlgebra.not_isKirchbergAlgebra_complex`,
  `CStarAlgebra.not_isKirchbergAlgebra_cstarMatrix`
- `CStarAlgebra.dimDropSubalgebra`, `CStarAlgebra.isClosed_dimDropSubalgebra`,
  `CStarAlgebra.DimDropAlgebra`, `CStarAlgebra.IsJiangSuStable`,
  `StarAlgEquiv.isJiangSuStable_iff`,
  `CStarAlgebra.exists_commutator_decomp_dimDropAlgebra_two_three`,
  `CStarAlgebra.not_isJiangSuStable_complex`,
  `CStarAlgebra.not_isJiangSuStable_cstarMatrix`
- `CStarAlgebra.IsSpectralNuclear`, `CStarAlgebra.isSpectralNuclear_iff`,
  `CStarAlgebra.instIsNuclearCStarAlgebraCStarMatrixOfNuclear`,
  `CStarAlgebra.instIsNuclearCStarAlgebraContinuousMapUnitInterval`,
  `CStarAlgebra.isSpectralNuclear_compactStabilization_iff`,
  `CStarAlgebra.not_isNuclearCStarAlgebra_cone_of_not_isNuclearCStarAlgebra`
- `CStarAlgebra.SepCStarAlg`, `CStarAlgebra.KKHom`, `CStarAlgebra.KKHom.toNonUnitalK0`,
  `CStarAlgebra.KKHom.toNonUnitalK1`, `CStarAlgebra.IsKKEquiv`,
  `CStarAlgebra.not_isKKEquiv_complex_punit`
- `CStarAlgebra.HasSemisplitQuotient`, `CStarAlgebra.hasSemisplitQuotient_of_starAlgHom_section`,
  `CStarAlgebra.InBootstrapClass`, `CStarAlgebra.InBootstrapClass.separableSpace`,
  `CStarAlgebra.InBootstrapClass.isSpectralNuclear`,
  `CStarAlgebra.InBootstrapClass.isNuclearCStarAlgebra`,
  `CStarAlgebra.not_inBootstrapClass_of_not_separableSpace`,
  `CStarAlgebra.not_inBootstrapClass_of_not_isNuclearCStarAlgebra`,
  `CStarAlgebra.not_inBootstrapClass_cone_of_not_isNuclearCStarAlgebra`,
  `CStarAlgebra.not_inBootstrapClass_boundedContinuousFunction_nat`,
  `CStarAlgebra.InBootstrapClass.of_homotopyEquiv`,
  `CStarAlgebra.InBootstrapClass.compactStabilization`,
  `CStarAlgebra.InBootstrapClass.of_compactStabilization`,
  `CStarAlgebra.InBootstrapClass.compactStabilization_iff`,
  `CStarAlgebra.InBootstrapClass.of_stablyIso`,
  `CStarAlgebra.InBootstrapClass.of_matrix`,
  `CStarAlgebra.inBootstrapClass_complex`, `CStarAlgebra.inBootstrapClass_of_subsingleton`,
  `CStarAlgebra.inBootstrapClass_cstarMatrix`, `CStarAlgebra.inBootstrapClass_prod`,
  `CStarAlgebra.inBootstrapClass_multiMatrixCStar`
-/

@[expose] public section
noncomputable section

open TopologicalSpace
open scoped CStarAlgebra ComplexOrder ENNReal Matrix Topology

/-! ### Universe-Lifted $C^*$-Algebra Instances on `ULift` -/
namespace ULift
section CStarInstances
/-- Involution on `ULift A` lifted from `A`. -/
instance instStar {A : Type*} [Star A] : Star (ULift A) where star x := .up (star x.down)

/-- The star involution on `ULift A` commutes with `ULift.down`. -/
@[simp] theorem down_star {A : Type*} [Star A] (x : ULift A) : (star x).down = star x.down := rfl

/-- `ULift.up` commutes with the star involution. -/
@[simp] theorem up_star {A : Type*} [Star A] (a : A) : up (star a) = star (up a) := rfl

/-- Star-ring structure on `ULift A`. -/
instance instStarRing {A : Type*} [NonUnitalNonAssocSemiring A] [StarRing A] :
    StarRing (ULift A) where
  star_involutive x := ULift.ext (star_star x.down)
  star_mul x y := ULift.ext (star_mul x.down y.down)
  star_add x y := ULift.ext (star_add x.down y.down)

/-- Star-module structure on `ULift A`. -/
instance instStarModule {R A : Type*} [Star R] [Star A] [SMul R A] [StarModule R A] :
    StarModule R (ULift A) where
  star_smul r x := ULift.ext (star_smul r x.down)

/-- $C^*$-ring structure on `ULift A`. -/
instance instCStarRing {A : Type*} [NonUnitalNormedRing A] [StarRing A] [CStarRing A] :
    CStarRing (ULift A) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x := x.down)

/-- Non-unital $C^*$-algebra structure on `ULift A`. -/
instance instNonUnitalCStarAlgebra {A : Type*} [NonUnitalCStarAlgebra A] :
    NonUnitalCStarAlgebra (ULift A) where
  norm_mul_self_le x := CStarRing.norm_mul_self_le (x := x.down)
  smul_comm c x y := ULift.ext (smul_comm c x.down y.down)

/-- Unital $C^*$-algebra structure on `ULift A`. -/
instance instCStarAlgebra {A : Type*} [CStarAlgebra A] : CStarAlgebra (ULift A) where

/-- Canonical $*$-algebra equivalence `ULift A ≃⋆ₐ[R] A`. -/
def starAlgEquiv (R A : Type*) [Add A] [Mul A] [SMul R A] [Star A] : ULift A ≃⋆ₐ[R] A :=
  { toFun := ULift.down, invFun := ULift.up, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    map_star' := fun _ ↦ rfl }

/-- Applying `ULift.starAlgEquiv` returns the underlying element via `ULift.down`. -/
@[simp, grind =] theorem starAlgEquiv_apply (R A : Type*) [Add A] [Mul A] [SMul R A] [Star A]
    (x : ULift A) : starAlgEquiv R A x = x.down := rfl

/-- Applying `(ULift.starAlgEquiv R A).symm` lifts an element via `ULift.up`. -/
@[simp, grind =] theorem starAlgEquiv_symm_apply (R A : Type*) [Add A] [Mul A] [SMul R A] [Star A]
    (a : A) : (starAlgEquiv R A).symm a = .up a := rfl
end CStarInstances
end ULift

namespace CStarAlgebra

/-! ### Simple $C^*$-Algebras -/
section Simple
/-- A non-unital $C^*$-algebra `A` is *simple* if it is nontrivial and its only norm-closed
two-sided ideals are `⊥` and `⊤`. -/
def IsSimpleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] : Prop :=
  Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤

/-- Definitional equality for `IsSimpleCStarAlgebra`. -/
theorem isSimpleCStarAlgebra_def (A : Type*) [NonUnitalCStarAlgebra A] :
    IsSimpleCStarAlgebra A =
      (Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤) := rfl

/-- Characterization of `IsSimpleCStarAlgebra` in terms of nontriviality and closed ideals. -/
@[grind =] theorem isSimpleCStarAlgebra_iff (A : Type*) [NonUnitalCStarAlgebra A] :
    IsSimpleCStarAlgebra A ↔
      Nontrivial A ∧ ∀ I : TwoSidedIdeal A, IsClosed (I : Set A) → I = ⊥ ∨ I = ⊤ := Iff.rfl

private theorem isSimpleCStarAlgebra_of_equiv {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) (hA : IsSimpleCStarAlgebra A) :
    IsSimpleCStarAlgebra B := by
  refine ⟨e.toEquiv.nontrivial_congr.mp hA.1, fun J hJ ↦ ?_⟩
  let I : TwoSidedIdeal A := J.comap e
  have hI_set : (I : Set A) = e ⁻¹' (J : Set B) := Set.ext fun _ ↦ TwoSidedIdeal.mem_comap e
  have hI_closed : IsClosed (I : Set A) := by
    rw [hI_set]; exact hJ.preimage (StarAlgEquiv.isometry e).continuous
  rcases hA.2 I hI_closed with hbot | htop
  · left; ext b; rw [TwoSidedIdeal.mem_bot]
    refine ⟨fun hb ↦ ?_, by rintro rfl; exact J.zero_mem⟩
    have hmem : e.symm b ∈ I := (TwoSidedIdeal.mem_comap e).mpr (by simpa using hb)
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem
    simpa [hmem] using (e.apply_symm_apply b).symm
  · right; ext b; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
    have hmem : e.symm b ∈ I := by rw [htop]; trivial
    simpa using (TwoSidedIdeal.mem_comap e).mp hmem

/-- Simplicity of $C^*$-algebras is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isSimpleCStarAlgebra_iff {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : A ≃⋆ₐ[ℂ] B) :
    IsSimpleCStarAlgebra A ↔ IsSimpleCStarAlgebra B :=
  ⟨isSimpleCStarAlgebra_of_equiv e, isSimpleCStarAlgebra_of_equiv e.symm⟩

private lemma exists_ne_zero_of_ne_bot {A : Type*} [NonUnitalCStarAlgebra A]
    {I : TwoSidedIdeal A} (hI : I ≠ ⊥) : ∃ x ∈ I, x ≠ 0 := by
  by_contra h; push Not at h
  exact hI (TwoSidedIdeal.ext fun x ↦ ⟨fun hx ↦ by simp [h x hx], fun hx ↦ by
    rw [TwoSidedIdeal.mem_bot] at hx; exact hx.symm ▸ I.zero_mem⟩)

private lemma eq_top_of_one_mem {A : Type*} [CStarAlgebra A] {I : TwoSidedIdeal A}
    (h1 : (1 : A) ∈ I) : I = ⊤ :=
  TwoSidedIdeal.ext fun w ↦ ⟨fun _ ↦ trivial, fun _ ↦ by simpa using I.mul_mem_left w 1 h1⟩

/-- $\mathbb{C}$ is a simple $C^*$-algebra. -/
theorem isSimpleCStarAlgebra_complex : IsSimpleCStarAlgebra ℂ := by
  refine ⟨inferInstance, fun I _ ↦ (eq_or_ne I ⊥).imp_right fun hI ↦ ?_⟩
  obtain ⟨z, hzI, hz0⟩ := exists_ne_zero_of_ne_bot hI
  exact eq_top_of_one_mem (by simpa [inv_mul_cancel₀ hz0] using I.mul_mem_left z⁻¹ z hzI)

/-- Every matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ with $k \ge 1$ is simple. -/
theorem isSimpleCStarAlgebra_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    IsSimpleCStarAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) := by
  refine ⟨⟨0, 1, fun h01 ↦ ?_⟩, fun I _ ↦ (eq_or_ne I ⊥).imp_right fun hI ↦ ?_⟩
  · have h := congrArg (fun M : CStarMatrix (Fin k) (Fin k) ℂ ↦ M ⟨0, hk⟩ ⟨0, hk⟩) h01; simp at h
  · obtain ⟨M, hMI, hM0⟩ := exists_ne_zero_of_ne_bot hI
    have ⟨a, b, hab⟩ : ∃ a b : Fin k, M a b ≠ 0 := by
      by_contra h; push Not at h; exact hM0 (CStarMatrix.ext fun a b ↦ h a b)
    have hunit (i : Fin k) : CStarMatrix.stdBasis i i ∈ I := by
      have hprod : ((M a b)⁻¹ • CStarMatrix.stdBasis i a) * M * CStarMatrix.stdBasis b i =
          CStarMatrix.stdBasis i i := by
        ext r s
        simp only [CStarMatrix.mul_apply, CStarMatrix.smul_apply, CStarMatrix.stdBasis_apply,
          smul_eq_mul]
        rw [Finset.sum_eq_single b (fun _ _ h ↦ by simp [h.symm]) (by simp),
          Finset.sum_eq_single a (fun _ _ h ↦ by simp [h.symm]) (by simp)]
        by_cases hir : i = r <;> by_cases his : i = s <;>
          simp [hir, his, inv_mul_cancel₀ hab]
      rw [← hprod]; exact I.mul_mem_right _ _ (I.mul_mem_left _ _ hMI)
    refine eq_top_of_one_mem ?_
    rw [CStarMatrix.one_eq_sum_stdBasis]
    exact sum_mem fun i _ ↦ hunit i

/-- No binary product $A \times B$ of nontrivial non-unital $C^*$-algebras is simple. -/
theorem not_isSimpleCStarAlgebra_prod {A B : Type*} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [Nontrivial A] [Nontrivial B] :
    ¬ IsSimpleCStarAlgebra (A × B) := by
  intro hS
  let I : TwoSidedIdeal (A × B) := TwoSidedIdeal.ker (NonUnitalStarAlgHom.snd ℂ A B)
  rcases hS.2 I (NonUnitalStarAlgHom.isClosed_ker _) with hbot | htop
  · obtain ⟨a, ha⟩ := exists_ne (0 : A)
    have hmem : (a, (0 : B)) ∈ I := rfl
    rw [hbot, TwoSidedIdeal.mem_bot] at hmem; exact ha (congrArg Prod.fst hmem)
  · obtain ⟨b, hb⟩ := exists_ne (0 : B)
    have hmem : ((0 : A), b) ∈ I := by rw [htop]; trivial
    exact hb hmem

/-- $\mathbb{C} \times \mathbb{C}$ is not a simple $C^*$-algebra. -/
theorem not_isSimpleCStarAlgebra_complex_prod : ¬ IsSimpleCStarAlgebra (ℂ × ℂ) :=
  not_isSimpleCStarAlgebra_prod
end Simple

/-! ### Purely Infinite Simple $C^*$-Algebras, Kirchberg Algebras, and Tracial Obstruction -/
section PurelyInfinite
/-- A non-unital ordered $C^*$-algebra `A` is *purely infinite simple* (Cuntz / Kirchberg--Rørdam)
if it is simple, not $*$-isomorphic to $\mathbb{C}$, and every nonzero positive element Cuntz
dominates every positive element ($b \precsim_{\mathrm{Cu}} a$ for all $a, b \ge 0$ with
$a \ne 0$). -/
def IsPurelyInfiniteSimple (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] : Prop :=
  IsSimpleCStarAlgebra A ∧ IsEmpty (A ≃⋆ₐ[ℂ] ℂ) ∧
    ∀ a b : A, 0 ≤ a → a ≠ 0 → 0 ≤ b → CuntzSubequiv b a

/-- Definitional equality for `IsPurelyInfiniteSimple`. -/
theorem isPurelyInfiniteSimple_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :
    IsPurelyInfiniteSimple A =
      (IsSimpleCStarAlgebra A ∧ IsEmpty (A ≃⋆ₐ[ℂ] ℂ) ∧
        ∀ a b : A, 0 ≤ a → a ≠ 0 → 0 ≤ b → CuntzSubequiv b a) := rfl

/-- Characterization of `IsPurelyInfiniteSimple` via simplicity, non-isomorphism with
$\mathbb{C}$, and Cuntz domination. -/
@[grind =] theorem isPurelyInfiniteSimple_iff (A : Type*) [NonUnitalCStarAlgebra A]
    [PartialOrder A] : IsPurelyInfiniteSimple A ↔
      IsSimpleCStarAlgebra A ∧ IsEmpty (A ≃⋆ₐ[ℂ] ℂ) ∧
        ∀ a b : A, 0 ≤ a → a ≠ 0 → 0 ≤ b → CuntzSubequiv b a := Iff.rfl

/-- A *Kirchberg algebra* is a separable, nuclear, purely infinite simple $C^*$-algebra. -/
def IsKirchbergAlgebra (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : Prop :=
  SeparableSpace A ∧ IsNuclearCStarAlgebra A ∧ IsPurelyInfiniteSimple A

/-- Definitional equality for `IsKirchbergAlgebra`. -/
theorem isKirchbergAlgebra_def (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsKirchbergAlgebra A =
      (SeparableSpace A ∧ IsNuclearCStarAlgebra A ∧ IsPurelyInfiniteSimple A) := rfl

/-- Characterization of `IsKirchbergAlgebra` as separable, nuclear, and purely infinite simple. -/
@[grind =] theorem isKirchbergAlgebra_iff (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsKirchbergAlgebra A ↔
      SeparableSpace A ∧ IsNuclearCStarAlgebra A ∧ IsPurelyInfiniteSimple A := Iff.rfl

section EquivInvariance
variable {A B : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private theorem isPurelyInfiniteSimple_of_equiv (e : A ≃⋆ₐ[ℂ] B)
    (hA : IsPurelyInfiniteSimple A) : IsPurelyInfiniteSimple B := by
  refine ⟨e.isSimpleCStarAlgebra_iff.mp hA.1, ⟨fun f ↦ hA.2.1.false (e.trans f)⟩,
    fun a b ha ha0 hb ↦ ?_⟩
  have hmap_nonneg {x : B} (hx : 0 ≤ x) : 0 ≤ e.symm x := by
    obtain ⟨y, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hx
    rw [map_mul, map_star]; exact star_mul_self_nonneg (e.symm y)
  have ha' : e.symm a ≠ 0 := fun h ↦ ha0 (by simpa [h] using (e.apply_symm_apply a).symm)
  simpa using (hA.2.2 (e.symm a) (e.symm b) (hmap_nonneg ha) ha' (hmap_nonneg hb)).map
    e.toNonUnitalStarAlgHom

/-- Pure infiniteness and simplicity are invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isPurelyInfiniteSimple_iff (e : A ≃⋆ₐ[ℂ] B) :
    IsPurelyInfiniteSimple A ↔ IsPurelyInfiniteSimple B :=
  ⟨isPurelyInfiniteSimple_of_equiv e, isPurelyInfiniteSimple_of_equiv e.symm⟩

/-- Being a Kirchberg algebra is invariant under $*$-isomorphisms. -/
theorem _root_.StarAlgEquiv.isKirchbergAlgebra_iff (e : A ≃⋆ₐ[ℂ] B) :
    IsKirchbergAlgebra A ↔ IsKirchbergAlgebra B := by
  have hsep : SeparableSpace A ↔ SeparableSpace B :=
    ⟨fun _ ↦ e.toContinuousLinearEquiv.surjective.denseRange.separableSpace
        e.toContinuousLinearEquiv.continuous,
     fun _ ↦ e.symm.toContinuousLinearEquiv.surjective.denseRange.separableSpace
        e.symm.toContinuousLinearEquiv.continuous⟩
  exact and_congr hsep (and_congr e.isNuclearCStarAlgebra_iff e.isPurelyInfiniteSimple_iff)
end EquivInvariance

private theorem exists_isSelfAdjoint_not_mem_range_algebraMap {A : Type*} [CStarAlgebra A]
    [Nontrivial A] (hne : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) :
    ∃ h : A, IsSelfAdjoint h ∧ h ∉ Set.range (algebraMap ℂ A) := by
  by_contra h_all; push Not at h_all
  have hsurj : Function.Surjective (algebraMap ℂ A) := fun x ↦ by
    let h₁ : A := (2 : ℂ)⁻¹ • (x + star x)
    let h₂ : A := ((2 : ℂ)⁻¹ * (-Complex.I)) • (x - star x)
    have hh₁ : IsSelfAdjoint h₁ := by
      change star h₁ = h₁; simp [h₁, star_smul, star_add, add_comm]
    have hh₂ : IsSelfAdjoint h₂ := by
      change star h₂ = h₂
      have hc : star ((2 : ℂ)⁻¹ * -Complex.I) = -((2 : ℂ)⁻¹ * -Complex.I) := by
        simp [Complex.conj_I]
      rw [star_smul, hc, star_sub, star_star, neg_smul, ← smul_neg, neg_sub]
    obtain ⟨c₁, hc₁⟩ := h_all h₁ hh₁; obtain ⟨c₂, hc₂⟩ := h_all h₂ hh₂
    refine ⟨c₁ + Complex.I * c₂, ?_⟩
    rw [map_add, map_mul, hc₁, hc₂, Algebra.algebraMap_eq_smul_one Complex.I, smul_mul_assoc,
      one_mul]
    simp only [h₁, h₂, smul_smul, smul_add, smul_sub]
    have hI2 : Complex.I * ((2 : ℂ)⁻¹ * -Complex.I) = (2 : ℂ)⁻¹ := by
      rw [mul_neg, mul_neg, ← mul_assoc, mul_comm Complex.I, mul_assoc, Complex.I_mul_I]; ring
    rw [hI2, show (2 : ℂ)⁻¹ • x + (2 : ℂ)⁻¹ • star x + ((2 : ℂ)⁻¹ • x - (2 : ℂ)⁻¹ • star x) =
      ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) • x by rw [add_smul]; abel,
      show ((2 : ℂ)⁻¹ + (2 : ℂ)⁻¹) = 1 by norm_num, one_smul]
  exact hne.false (StarAlgEquiv.ofBijective (StarAlgHom.ofId ℂ A)
    ⟨RingHom.injective (algebraMap ℂ A), hsurj⟩).symm

private theorem exists_orthogonal_nonneg_le_one {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [Nontrivial A] (hne : IsEmpty (A ≃⋆ₐ[ℂ] ℂ)) :
    ∃ a₁ a₂ : A, 0 ≤ a₁ ∧ a₁ ≠ 0 ∧ 0 ≤ a₂ ∧ a₂ ≠ 0 ∧ a₁ * a₂ = 0 ∧ a₁ + a₂ ≤ 1 := by
  obtain ⟨h, hh, hnot⟩ := exists_isSelfAdjoint_not_mem_range_algebraMap hne
  obtain ⟨lam₁, hlam₁⟩ := ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) h hh
  have htwo : ∃ lam₂ ∈ spectrum ℝ h, lam₂ ≠ lam₁ := by
    by_contra h1; push Not at h1
    have hEq : h = algebraMap ℂ A (lam₁ : ℂ) := by
      calc h = cfc (fun t : ℝ ↦ t) h := (cfc_id' ℝ h hh).symm
        _ = cfc (fun _ : ℝ ↦ lam₁) h := cfc_congr fun t ht ↦ h1 t ht
        _ = algebraMap ℝ A lam₁ := cfc_const lam₁ h hh
        _ = algebraMap ℂ A (lam₁ : ℂ) := by
            rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
    exact hnot ⟨(lam₁ : ℂ), hEq.symm⟩
  obtain ⟨lam₂, hlam₂, hne12⟩ := htwo
  obtain ⟨μ₁, μ₂, hμ₁, hμ₂, hμlt⟩ :
      ∃ μ₁ μ₂ : ℝ, μ₁ ∈ spectrum ℝ h ∧ μ₂ ∈ spectrum ℝ h ∧ μ₁ < μ₂ :=
    (lt_or_gt_of_ne hne12).elim (fun hlt ↦ ⟨lam₂, lam₁, hlam₂, hlam₁, hlt⟩)
      (fun hgt ↦ ⟨lam₁, lam₂, hlam₁, hlam₂, hgt⟩)
  let r : ℝ := (μ₂ - μ₁) / 2; have hr : 0 < r := by dsimp [r]; linarith
  let f₁ : ℝ → ℝ := fun t ↦ max (1 - |t - μ₁| / r) 0
  let f₂ : ℝ → ℝ := fun t ↦ max (1 - |t - μ₂| / r) 0
  have hfc (μ : ℝ) : Continuous (fun t : ℝ ↦ max (1 - |t - μ| / r) 0) :=
    (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const r)).max
      continuous_const
  have hf₁c : Continuous f₁ := hfc μ₁; have hf₂c : Continuous f₂ := hfc μ₂
  have hdisj (t : ℝ) : f₁ t = 0 ∨ f₂ t = 0 := by
    by_cases ht : t ≤ (μ₁ + μ₂) / 2
    · exact Or.inr <| max_eq_right <| sub_nonpos.mpr <|
        (one_le_div hr).mpr (by rw [abs_of_nonpos (by linarith)]; dsimp [r]; linarith)
    · exact Or.inl <| max_eq_right <| sub_nonpos.mpr <|
        (one_le_div hr).mpr (by rw [abs_of_nonneg (by linarith)]; dsimp [r]; linarith)
  have hf_mul (t : ℝ) : f₁ t * f₂ t = 0 := by rcases hdisj t with h0 | h0 <;> simp [h0]
  have hf_add (t : ℝ) : f₁ t + f₂ t ≤ 1 := by
    have h1 : f₁ t ≤ 1 := max_le (by linarith [div_nonneg (abs_nonneg (t - μ₁)) hr.le]) zero_le_one
    have h2 : f₂ t ≤ 1 := max_le (by linarith [div_nonneg (abs_nonneg (t - μ₂)) hr.le]) zero_le_one
    rcases hdisj t with h0 | h0 <;> simp [h0, h1, h2]
  have hne_zero {f : ℝ → ℝ} (hc : Continuous f) {μ : ℝ} (hμ : μ ∈ spectrum ℝ h)
      (hval : f μ = 1) : cfc f h ≠ 0 := fun h0 ↦ by
    have hmem : (1 : ℝ) ∈ spectrum ℝ (cfc f h) :=
      (cfc_map_spectrum f h hh hc.continuousOn).symm ▸ ⟨μ, hμ, hval⟩
    rw [h0, spectrum.zero_eq] at hmem; exact one_ne_zero (Set.mem_singleton_iff.mp hmem)
  refine ⟨cfc f₁ h, cfc f₂ h, cfc_nonneg fun t _ ↦ le_max_right _ _,
    hne_zero hf₁c hμ₁ (by simp [f₁]), cfc_nonneg fun t _ ↦ le_max_right _ _,
    hne_zero hf₂c hμ₂ (by simp [f₂]), ?_, ?_⟩
  · rw [← cfc_mul f₁ f₂ h hf₁c.continuousOn hf₂c.continuousOn]; simp [hf_mul]
  · rw [← cfc_add (R := ℝ) (a := h) f₁ f₂ hf₁c.continuousOn hf₂c.continuousOn,
      ← cfc_one (R := ℝ) (a := h)]
    exact cfc_mono (fun t _ ↦ hf_add t) (hf₁c.add hf₂c).continuousOn continuousOn_const

/-- Under standard Lean axioms, tracial obstruction: no unital purely infinite simple
$C^*$-algebra admits a tracial
state. -/
theorem IsPurelyInfiniteSimple.not_isTracialState {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (hpi : IsPurelyInfiniteSimple A) (τ : A →ₚ[ℂ] ℂ) : ¬ τ.IsTracialState := by
  intro hτ; have _ : Nontrivial A := hpi.1.1
  obtain ⟨a₁, a₂, ha₁, ha₁0, ha₂, ha₂0, hmul, hsum_le⟩ := exists_orthogonal_nonneg_le_one hpi.2.1
  have h1 : τ.cuntzRank (1 : A) = 1 := by
    rw [τ.cuntzRank_of_isStarProjection (.one A), hτ.map_one, Complex.one_re, ENNReal.ofReal_one]
  have hle1 : (1 : ℝ≥0∞) ≤ τ.cuntzRank a₁ := h1 ▸
    τ.cuntzRank_mono_cuntz hτ.map_mul_comm zero_le_one ha₁ (hpi.2.2 a₁ 1 ha₁ ha₁0 zero_le_one)
  have hle2 : (1 : ℝ≥0∞) ≤ τ.cuntzRank a₂ := h1 ▸
    τ.cuntzRank_mono_cuntz hτ.map_mul_comm zero_le_one ha₂ (hpi.2.2 a₂ 1 ha₂ ha₂0 zero_le_one)
  have hge2 : (2 : ℝ≥0∞) ≤ τ.cuntzRank (a₁ + a₂) := by
    rw [τ.cuntzRank_add_of_mul_eq_zero ha₁ ha₂ hmul]
    exact (by norm_num : (2 : ℝ≥0∞) = 1 + 1) ▸ add_le_add hle1 hle2
  have hle_one : τ.cuntzRank (a₁ + a₂) ≤ 1 := h1 ▸
    τ.cuntzRank_mono_cuntz hτ.map_mul_comm (add_nonneg ha₁ ha₂) zero_le_one
      (CuntzSubequiv.of_le (add_nonneg ha₁ ha₂) hsum_le)
  exact absurd (hge2.trans hle_one) (by norm_num)

/-- $\mathbb{C}$ is not purely infinite simple. -/
theorem not_isPurelyInfiniteSimple_complex : ¬ IsPurelyInfiniteSimple ℂ :=
  fun h ↦ h.2.1.false (StarAlgEquiv.refl ℂ ℂ)

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ is purely infinite simple. -/
theorem not_isPurelyInfiniteSimple_cstarMatrix (k : ℕ) :
    ¬ IsPurelyInfiniteSimple (CStarMatrix (Fin k) (Fin k) ℂ) := by
  intro hpi
  rcases eq_or_ne k 0 with rfl | hk
  · have : Subsingleton (CStarMatrix (Fin 0) (Fin 0) ℂ) :=
      ⟨fun _ _ ↦ CStarMatrix.ext fun i _ ↦ Fin.elim0 i⟩
    exact not_subsingleton_iff_nontrivial.mpr hpi.1.1 this
  · have _ : NeZero k := ⟨hk⟩
    exact hpi.not_isTracialState (CStarMatrix.normalizedTrace k)
      (CStarMatrix.isTracialState_and_isFaithful_normalizedTrace k).1

/-- $\mathbb{C}$ is not a Kirchberg algebra. -/
theorem not_isKirchbergAlgebra_complex : ¬ IsKirchbergAlgebra ℂ :=
  fun h ↦ not_isPurelyInfiniteSimple_complex h.2.2

/-- No matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ is a Kirchberg algebra. -/
theorem not_isKirchbergAlgebra_cstarMatrix (k : ℕ) :
    ¬ IsKirchbergAlgebra (CStarMatrix (Fin k) (Fin k) ℂ) :=
  fun h ↦ not_isPurelyInfiniteSimple_cstarMatrix k h.2.2
end PurelyInfinite

/-! ### Prime Dimension-Drop Algebras $I(p, q)$ and Intrinsic Jiang--Su Stability -/
section DimensionDropAndJiangSu
private def scalarMatrixStarAlgHom (p q : ℕ) :
    CStarMatrix (Fin q) (Fin q) ℂ →⋆ₐ[ℂ]
      CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ) where
  toFun B := CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B)
  map_one' := by
    apply CStarMatrix.ofMatrix.symm.injective; ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  map_mul' _ _ := by
    apply CStarMatrix.ofMatrix.symm.injective; simp [CStarMatrix.ofMatrix_symm_mul, map_mul]
  map_zero' := by simp
  map_add' _ _ := by rw [map_add, CStarMatrix.of_add_of]
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    apply CStarMatrix.ofMatrix.symm.injective; ext i j
    by_cases hij : i = j <;> simp [hij, Matrix.scalar_apply]
  map_star' _ := by
    apply CStarMatrix.ext; intro i j
    by_cases hij : i = j <;>
      simp [CStarMatrix.star_apply, hij, Matrix.scalar_apply, CStarMatrix.ofMatrix_apply, Ne.symm]

/-- The unital $*$-subalgebra of continuous paths
$f : [0, 1] \to \mathrm{M}_p(\mathrm{M}_q(\mathbb{C}))$ with
$f(0) \in \mathrm{M}_p(\mathbb{C}) \otimes 1_q$ and
$f(1) \in 1_p \otimes \mathrm{M}_q(\mathbb{C})$. -/
def dimDropSubalgebra (p q : ℕ) :
    StarSubalgebra ℂ
      C(unitInterval, CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ)) where
  carrier :=
    {f | (∀ i j, ∃ c : ℂ, f 0 i j = algebraMap ℂ _ c) ∧
      ∃ B : CStarMatrix (Fin q) (Fin q) ℂ, f 1 = CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B)}
  mul_mem' {f g} hf hg := by
    refine ⟨fun i j ↦ ?_, ?_⟩
    · choose cf hcf using hf.1; choose cg hcg using hg.1
      refine ⟨∑ k : Fin p, cf i k * cg k j, ?_⟩
      change (f 0 * g 0) i j = algebraMap ℂ _ _; rw [CStarMatrix.mul_apply, map_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [hcf i k, hcg k j, map_mul]
    · obtain ⟨Bf, hBf⟩ := hf.2; obtain ⟨Bg, hBg⟩ := hg.2
      exact ⟨Bf * Bg, by
        change f 1 * g 1 = _; rw [hBf, hBg]
        exact (map_mul (scalarMatrixStarAlgHom p q) Bf Bg).symm⟩
  one_mem' := by
    exact ⟨fun i j ↦ ⟨if i = j then 1 else 0, by
        change (1 : CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ)) i j = _
        by_cases hij : i = j <;> simp [CStarMatrix.one_apply, hij]⟩,
      1, (map_one (scalarMatrixStarAlgHom p q)).symm⟩
  add_mem' {f g} hf hg :=
    ⟨fun i j ↦ by
      obtain ⟨cf, hcf⟩ := hf.1 i j; obtain ⟨cg, hcg⟩ := hg.1 i j
      exact ⟨cf + cg, by change f 0 i j + g 0 i j = _; rw [hcf, hcg, map_add]⟩,
     by
      obtain ⟨Bf, hBf⟩ := hf.2; obtain ⟨Bg, hBg⟩ := hg.2
      exact ⟨Bf + Bg, by
        change f 1 + g 1 = _; rw [hBf, hBg]
        exact (map_add (scalarMatrixStarAlgHom p q) Bf Bg).symm⟩⟩
  zero_mem' := ⟨fun _ _ ↦ ⟨0, by simp⟩, 0, by simp⟩
  algebraMap_mem' r := by
    exact ⟨fun i j ↦ ⟨if i = j then r else 0, by
        rw [Algebra.algebraMap_eq_smul_one]
        change (r • (1 : CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ))) i j = _
        by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]⟩,
      algebraMap ℂ _ r, ((scalarMatrixStarAlgHom p q).commutes r).symm⟩
  star_mem' {f} hf :=
    ⟨fun i j ↦ by
      obtain ⟨c, hc⟩ := hf.1 j i; refine ⟨star c, ?_⟩
      change star (f 0 j i) = algebraMap ℂ _ (star c)
      rw [hc, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, star_smul, star_one],
     by
      obtain ⟨B, hB⟩ := hf.2
      exact ⟨star B, by
        change star (f 1) = _; rw [hB]; exact (map_star (scalarMatrixStarAlgHom p q) B).symm⟩⟩

/-- Definitional equality for the carrier set of `dimDropSubalgebra p q`. -/
theorem dimDropSubalgebra_def (p q : ℕ) :
    (dimDropSubalgebra p q :
      Set C(unitInterval, CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ))) =
      {f | (∀ i j, ∃ c : ℂ, f 0 i j = algebraMap ℂ _ c) ∧
        ∃ B : CStarMatrix (Fin q) (Fin q) ℂ,
          f 1 = CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B)} := rfl

/-- Membership characterization for `dimDropSubalgebra p q` via the endpoint boundary
conditions. -/
@[grind =] theorem mem_dimDropSubalgebra_iff {p q : ℕ}
    {f : C(unitInterval, CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ))} :
    f ∈ dimDropSubalgebra p q ↔
      (∀ i j, ∃ c : ℂ, f 0 i j = algebraMap ℂ _ c) ∧
        ∃ B : CStarMatrix (Fin q) (Fin q) ℂ,
          f 1 = CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B) := Iff.rfl

/-- `dimDropSubalgebra p q` is norm-closed, so its subtype inherits a `CStarAlgebra` structure. -/
instance isClosed_dimDropSubalgebra (p q : ℕ) :
    IsClosed (dimDropSubalgebra p q :
      Set C(unitInterval, CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ))) := by
  let Mq := CStarMatrix (Fin q) (Fin q) ℂ; let Mpq := CStarMatrix (Fin p) (Fin p) Mq
  have h0 : IsClosed {f : C(unitInterval, Mpq) | ∀ i j, ∃ c : ℂ, f 0 i j = algebraMap ℂ _ c} := by
    rw [show {f : C(unitInterval, Mpq) | ∀ i j, ∃ c : ℂ, f 0 i j = algebraMap ℂ _ c} =
        ⋂ i : Fin p, ⋂ j : Fin p, (fun f : C(unitInterval, Mpq) ↦ f 0 i j) ⁻¹'
          Set.range (StarAlgHom.ofId ℂ Mq) by
      ext f; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Set.mem_range,
        StarAlgHom.ofId_apply, eq_comm]]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
      (StarAlgHom.ofId ℂ Mq).isClosed_setRange.preimage <|
        ((continuous_apply j).comp ((continuous_apply i).comp
          (CStarMatrix.ofMatrixL (m := Fin p) (n := Fin p) (A := Mq)).symm.continuous)).comp
            (continuous_eval_const 0)
  have h1 : IsClosed {f : C(unitInterval, Mpq) |
      ∃ B : Mq, f 1 = CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B)} := by
    rw [show {f : C(unitInterval, Mpq) | ∃ B : Mq,
          f 1 = CStarMatrix.ofMatrix (Matrix.scalar (Fin p) B)} =
        (fun f : C(unitInterval, Mpq) ↦ f 1) ⁻¹' Set.range (scalarMatrixStarAlgHom p q) by
      ext f; simp [scalarMatrixStarAlgHom, eq_comm]; rfl]
    exact (scalarMatrixStarAlgHom p q).isClosed_setRange.preimage (continuous_eval_const 1)
  exact h0.inter h1

/-- The dimension-drop $C^*$-algebra $I(p, q)$ as a unital $C^*$-algebra. -/
abbrev DimDropAlgebra (p q : ℕ) : Type := dimDropSubalgebra p q

/-- Intrinsic Jiang--Su ($\mathcal{Z}$-)stability (Rørdam / Toms--Winter): for every $n \ge 2$,
finite subsets $F \subset A$, $G \subset I(n, n + 1)$, and $\varepsilon > 0$, there exists a unital
$*$-homomorphism $\varphi : I(n, n + 1) \to A$ commuting with $F$ on $G$ within $\varepsilon$. -/
def IsJiangSuStable (A : Type*) [CStarAlgebra A] : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (F : Finset A) (G : Finset (DimDropAlgebra n (n + 1))) (ε : ℝ),
    0 < ε → ∃ φ : DimDropAlgebra n (n + 1) →⋆ₐ[ℂ] A,
      ∀ g ∈ G, ∀ a ∈ F, ‖φ g * a - a * φ g‖ < ε

/-- Definitional equality for `IsJiangSuStable`. -/
theorem isJiangSuStable_def (A : Type*) [CStarAlgebra A] :
    IsJiangSuStable A =
      (∀ n : ℕ, 2 ≤ n → ∀ (F : Finset A) (G : Finset (DimDropAlgebra n (n + 1))) (ε : ℝ),
        0 < ε → ∃ φ : DimDropAlgebra n (n + 1) →⋆ₐ[ℂ] A,
          ∀ g ∈ G, ∀ a ∈ F, ‖φ g * a - a * φ g‖ < ε) := rfl

/-- Characterization of `IsJiangSuStable` via approximately central maps from $I(n, n + 1)$. -/
@[grind =] theorem isJiangSuStable_iff (A : Type*) [CStarAlgebra A] :
    IsJiangSuStable A ↔
      ∀ n : ℕ, 2 ≤ n → ∀ (F : Finset A) (G : Finset (DimDropAlgebra n (n + 1))) (ε : ℝ),
        0 < ε → ∃ φ : DimDropAlgebra n (n + 1) →⋆ₐ[ℂ] A,
          ∀ g ∈ G, ∀ a ∈ F, ‖φ g * a - a * φ g‖ < ε := Iff.rfl

private theorem isJiangSuStable_of_equiv {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) (hA : IsJiangSuStable A) : IsJiangSuStable B := by
  classical
  intro n hn F G ε hε
  obtain ⟨φ, hφ⟩ := hA n hn (F.image e.symm) G ε hε
  refine ⟨e.toStarAlgHom.comp φ, fun g hg b hb ↦ ?_⟩
  have hcomm : (e.toStarAlgHom.comp φ) g * b - b * (e.toStarAlgHom.comp φ) g =
      e (φ g * e.symm b - e.symm b * φ g) := by simp [map_sub, map_mul]
  rw [hcomm, StarAlgEquiv.norm_map]
  exact hφ g hg (e.symm b) (Finset.mem_image_of_mem e.symm hb)

/-- Jiang--Su stability is invariant under $*$-isomorphisms of unital $C^*$-algebras. -/
theorem _root_.StarAlgEquiv.isJiangSuStable_iff {A B : Type*} [CStarAlgebra A] [CStarAlgebra B]
    (e : A ≃⋆ₐ[ℂ] B) : IsJiangSuStable A ↔ IsJiangSuStable B :=
  ⟨isJiangSuStable_of_equiv e, isJiangSuStable_of_equiv e.symm⟩

private def leftEmbed (p q : ℕ) (X : CStarMatrix (Fin p) (Fin p) ℂ) :
    CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ) :=
  CStarMatrix.ofMatrix (Matrix.of fun i j ↦ algebraMap ℂ _ (X i j))

private lemma leftEmbed_mul (p q : ℕ) (X Y : CStarMatrix (Fin p) (Fin p) ℂ) :
    leftEmbed p q X * leftEmbed p q Y = leftEmbed p q (X * Y) := by
  ext i j a b
  simp only [leftEmbed, CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply, Matrix.of_apply,
    CStarMatrix.sum_apply, Algebra.algebraMap_eq_smul_one, CStarMatrix.smul_apply,
    CStarMatrix.one_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

private lemma leftEmbed_sub (p q : ℕ) (X Y : CStarMatrix (Fin p) (Fin p) ℂ) :
    leftEmbed p q X - leftEmbed p q Y = leftEmbed p q (X - Y) := by ext i j; simp [leftEmbed]

private def dimDropEval (p q : ℕ) (t : unitInterval) :
    DimDropAlgebra p q →⋆ₐ[ℂ] CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ) :=
  { toFun := fun f ↦ f.1 t, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

private def leftDimDropElem (p q : ℕ) (X : CStarMatrix (Fin p) (Fin p) ℂ) :
    DimDropAlgebra p q :=
  ⟨⟨fun t ↦ (((1 - (t : ℝ)) : ℝ) : ℂ) • leftEmbed p q X,
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul
      continuous_const⟩,
    ⟨fun i j ↦ ⟨X i j, by simp [leftEmbed]⟩, 0, by simp⟩⟩

private def rightDimDropElem (p q : ℕ) (Y : CStarMatrix (Fin q) (Fin q) ℂ) :
    DimDropAlgebra p q :=
  ⟨⟨fun t ↦ ((t : ℝ) : ℂ) • scalarMatrixStarAlgHom p q Y,
    (Complex.continuous_ofReal.comp continuous_subtype_val).smul continuous_const⟩,
    ⟨fun _ _ ↦ ⟨0, by
        change (((0 : unitInterval) : ℝ) : ℂ) • (scalarMatrixStarAlgHom p q Y _ _) = _; simp⟩,
     Y, by
      change (((1 : unitInterval) : ℝ) : ℂ) • scalarMatrixStarAlgHom p q Y = _
      simp [scalarMatrixStarAlgHom]⟩⟩

private def dimDropDen (t : unitInterval) : ℝ := (1 - (t : ℝ)) ^ 3 + (t : ℝ) ^ 3

private lemma dimDropDen_pos (t : unitInterval) : 0 < dimDropDen t := by
  have h1 : dimDropDen t = 3 * ((t : ℝ) - 1 / 2) ^ 2 + 1 / 4 := by dsimp [dimDropDen]; ring
  rw [h1]; positivity

private def weightDimDropElem (p q : ℕ) : DimDropAlgebra p q :=
  let w : unitInterval → ℂ := fun t ↦ Complex.ofReal (dimDropDen t)⁻¹
  have hden_cont : Continuous dimDropDen :=
    ((continuous_const.sub continuous_subtype_val).pow 3).add (continuous_subtype_val.pow 3)
  have hw_cont : Continuous w :=
    Complex.continuous_ofReal.comp (hden_cont.inv₀ fun t ↦ (dimDropDen_pos t).ne')
  ⟨⟨fun t ↦ w t • (1 : CStarMatrix (Fin p) (Fin p) (CStarMatrix (Fin q) (Fin q) ℂ)),
    hw_cont.smul continuous_const⟩,
    ⟨fun i j ↦ ⟨if i = j then w 0 else 0, by
      by_cases hij : i = j <;> simp [hij, Algebra.algebraMap_eq_smul_one]⟩,
     algebraMap ℂ _ (w 1),
     (Algebra.algebraMap_eq_smul_one (R := ℂ) (w 1)).symm.trans
       ((scalarMatrixStarAlgHom p q).commutes (w 1)).symm⟩⟩

/-- Explicit $5$-term commutator decomposition of $1$ in the prime dimension-drop algebra
$I(2, 3)$: $\sum_{j=0}^{4} (a_j b_j - b_j a_j) c_j = 1$. -/
theorem exists_commutator_decomp_dimDropAlgebra_two_three :
    ∃ (m : ℕ) (a b c : Fin m → DimDropAlgebra 2 3),
      ∑ j : Fin m, (a j * b j - b j * a j) * c j = 1 := by
  let E := CStarMatrix.stdBasis (n := Fin 2); let F := CStarMatrix.stdBasis (n := Fin 3)
  let L := leftDimDropElem 2 3; let R := rightDimDropElem 2 3; let W := weightDimDropElem 2 3
  let a : Fin 5 → DimDropAlgebra 2 3 := ![L (E 0 0), L (E 1 1), R (F 0 0), R (F 1 1), R (F 2 2)]
  let b : Fin 5 → DimDropAlgebra 2 3 := ![L (E 0 1), L (E 1 0), R (F 0 1), R (F 1 0), R (F 2 0)]
  let c : Fin 5 → DimDropAlgebra 2 3 :=
    ![L (E 1 0) * W, L (E 0 1) * W, R (F 1 0) * W, R (F 0 1) * W, R (F 0 2) * W]
  refine ⟨5, a, b, c, ?_⟩; apply Subtype.ext; ext t : 1
  change dimDropEval 2 3 t (∑ j : Fin 5, (a j * b j - b j * a j) * c j) = 1
  let u : ℂ := Complex.ofReal (1 - (t : ℝ)); let v : ℂ := Complex.ofReal (t : ℝ)
  let w : ℂ := Complex.ofReal (dimDropDen t)⁻¹
  let cL : ℂ := u ^ 3 * w; let cR : ℂ := v ^ 3 * w
  have hL (X Y Z : CStarMatrix (Fin 2) (Fin 2) ℂ) :
      dimDropEval 2 3 t ((L X * L Y - L Y * L X) * (L Z * W)) =
        cL • leftEmbed 2 3 ((X * Y - Y * X) * Z) := by
    simp only [map_mul, map_sub]
    change (((u • leftEmbed 2 3 X) * (u • leftEmbed 2 3 Y) -
      (u • leftEmbed 2 3 Y) * (u • leftEmbed 2 3 X)) * ((u • leftEmbed 2 3 Z) * (w • (1 : _)))) = _
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, leftEmbed_mul, ← smul_sub, leftEmbed_sub,
      smul_smul]; congr 1; dsimp [cL]; ring
  have hR (X Y Z : CStarMatrix (Fin 3) (Fin 3) ℂ) :
      dimDropEval 2 3 t ((R X * R Y - R Y * R X) * (R Z * W)) =
        cR • scalarMatrixStarAlgHom 2 3 ((X * Y - Y * X) * Z) := by
    simp only [map_mul, map_sub]
    change (((v • scalarMatrixStarAlgHom 2 3 X) * (v • scalarMatrixStarAlgHom 2 3 Y) -
      (v • scalarMatrixStarAlgHom 2 3 Y) * (v • scalarMatrixStarAlgHom 2 3 X)) *
      ((v • scalarMatrixStarAlgHom 2 3 Z) * (w • (1 : _)))) = _
    simp only [smul_mul_assoc, mul_smul_comm, mul_one, ← map_mul, ← smul_sub, ← map_sub, smul_smul]
    congr 1; dsimp [cR]; ring
  have hLsum : leftEmbed 2 3 (E 0 0) + leftEmbed 2 3 (E 1 1) = 1 := by
    apply CStarMatrix.ext; intro p' q'
    change algebraMap ℂ _ (E 0 0 p' q') + algebraMap ℂ _ (E 1 1 p' q') =
      (1 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 3) (Fin 3) ℂ)) p' q'
    rw [← map_add]
    have h12 : E 0 0 + E 1 1 = 1 := by rw [CStarMatrix.one_eq_sum_stdBasis, Fin.sum_univ_two]
    have hval := congrArg (fun M : CStarMatrix (Fin 2) (Fin 2) ℂ ↦ M p' q') h12
    rw [CStarMatrix.add_apply] at hval; rw [hval]
    by_cases hpq : p' = q' <;> simp [CStarMatrix.one_apply, hpq]
  have hRsum : scalarMatrixStarAlgHom 2 3 (F 0 0) + scalarMatrixStarAlgHom 2 3 (F 1 1) +
      scalarMatrixStarAlgHom 2 3 (F 2 2) = 1 := by
    have h13 : F 0 0 + F 1 1 + F 2 2 = 1 := by
      rw [CStarMatrix.one_eq_sum_stdBasis, Fin.sum_univ_three]
    rw [← map_add, ← map_add, h13, map_one]
  have hcomb : cL + cR = 1 := by
    dsimp [cL, cR, u, v, w]
    rw [← add_mul, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add,
      show (1 - (t : ℝ)) ^ 3 + (t : ℝ) ^ 3 = dimDropDen t from rfl, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (dimDropDen_pos t).ne', Complex.ofReal_one]
  rw [map_sum, Fin.sum_univ_five]
  dsimp only [a, b, c, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [hL, hL, hR, hR, hR, show (E 0 0 * E 0 1 - E 0 1 * E 0 0) * E 1 0 = E 0 0 by simp [E],
    show (E 1 1 * E 1 0 - E 1 0 * E 1 1) * E 0 1 = E 1 1 by simp [E],
    show (F 0 0 * F 0 1 - F 0 1 * F 0 0) * F 1 0 = F 0 0 by simp [F],
    show (F 1 1 * F 1 0 - F 1 0 * F 1 1) * F 0 1 = F 1 1 by simp [F],
    show (F 2 2 * F 2 0 - F 2 0 * F 2 2) * F 0 2 = F 2 2 by simp [F]]
  calc _ = cL • (leftEmbed 2 3 (E 0 0) + leftEmbed 2 3 (E 1 1)) +
          cR • (scalarMatrixStarAlgHom 2 3 (F 0 0) + scalarMatrixStarAlgHom 2 3 (F 1 1) +
            scalarMatrixStarAlgHom 2 3 (F 2 2)) := by simp only [smul_add]; abel
    _ = (cL + cR) • (1 : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 3) (Fin 3) ℂ)) := by
          rw [hLsum, hRsum, add_smul]
    _ = 1 := by rw [hcomb, one_smul]

private theorem norm_sub_scalar_le_of_commutator_lt {k : ℕ} (hk : 1 ≤ k)
    (X : CStarMatrix (Fin k) (Fin k) ℂ) {ε : ℝ}
    (hcomm : ∀ r s : Fin k,
      ‖X * CStarMatrix.stdBasis r s - CStarMatrix.stdBasis r s * X‖ < ε) :
    ‖X - X ⟨0, hk⟩ ⟨0, hk⟩ • (1 : CStarMatrix (Fin k) (Fin k) ℂ)‖ ≤ (k : ℝ) ^ 2 * ε := by
  let z0 : Fin k := ⟨0, hk⟩; let D : CStarMatrix (Fin k) (Fin k) ℂ := X - X z0 z0 • 1
  have hentry (i j : Fin k) : ‖D i j‖ ≤ ε := by
    by_cases hij : i = j
    · subst hij
      have hcalc : (X * CStarMatrix.stdBasis i z0 - CStarMatrix.stdBasis i z0 * X) i z0 =
          D i i := by
        simp only [D, CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
          ↓reduceIte, smul_eq_mul, mul_one, CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply]
        rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h.symm]) (by simp),
          Finset.sum_eq_single z0 (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp
      exact hcalc ▸ (CStarMatrix.norm_entry_le_norm (i := i) (j := z0)).trans (hcomm i z0).le
    · have hcalc : (X * CStarMatrix.stdBasis j j - CStarMatrix.stdBasis j j * X) i j = D i j := by
        simp only [D, CStarMatrix.sub_apply, CStarMatrix.smul_apply, CStarMatrix.one_apply,
          hij, ↓reduceIte, smul_zero, sub_zero, CStarMatrix.mul_apply, CStarMatrix.stdBasis_apply]
        rw [Finset.sum_eq_single j (fun _ _ h ↦ by simp [h.symm]) (by simp)]; simp [Ne.symm hij]
      exact hcalc ▸ (CStarMatrix.norm_entry_le_norm (i := i) (j := j)).trans (hcomm j j).le
  calc ‖D‖ = ‖∑ i : Fin k, ∑ j : Fin k, D i j • CStarMatrix.stdBasis i j‖ := by
          rw [← CStarMatrix.matrix_eq_sum_stdBasis D]
    _ ≤ ∑ i : Fin k, ‖∑ j : Fin k, D i j • CStarMatrix.stdBasis i j‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin k, ∑ j : Fin k, ‖D i j • CStarMatrix.stdBasis i j‖ :=
        Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
    _ ≤ ∑ _i : Fin k, ∑ _j : Fin k, ε :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, CStarMatrix.norm_stdBasis, mul_one]; exact hentry i j
    _ = (k : ℝ) ^ 2 * ε := by simp [sq, mul_assoc]

/-- No complex matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) is Jiang--Su stable. -/
theorem not_isJiangSuStable_cstarMatrix (k : ℕ) (hk : 1 ≤ k) :
    ¬ IsJiangSuStable (CStarMatrix (Fin k) (Fin k) ℂ) := by
  classical
  intro hZ; obtain ⟨m, a, b, c, hdecomp⟩ := exists_commutator_decomp_dimDropAlgebra_two_three
  let F : Finset (CStarMatrix (Fin k) (Fin k) ℂ) :=
    (Finset.univ : Finset (Fin k × Fin k)).image fun p ↦ CStarMatrix.stdBasis p.1 p.2
  let G : Finset (DimDropAlgebra 2 3) := Finset.univ.image a
  let M : ℝ := 2 * (k : ℝ) ^ 2 * ∑ j : Fin m, ‖b j‖ * ‖c j‖
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let ε : ℝ := (M + 1)⁻¹; have hε : 0 < ε := inv_pos.mpr (by linarith)
  obtain ⟨φ, hφ⟩ := hZ 2 le_rfl F G ε hε
  have h1_eq : (1 : CStarMatrix (Fin k) (Fin k) ℂ) =
      ∑ j : Fin m, (φ (a j) * φ (b j) - φ (b j) * φ (a j)) * φ (c j) := by
    simpa [map_sum, map_mul, map_sub, map_one] using (congrArg φ hdecomp).symm
  have _ : Nontrivial (CStarMatrix (Fin k) (Fin k) ℂ) := (isSimpleCStarAlgebra_cstarMatrix hk).1
  have hbound : (1 : ℝ) ≤ M * ε := by
    rw [← norm_one (α := CStarMatrix (Fin k) (Fin k) ℂ), h1_eq]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ j : Fin m, ‖(φ (a j) * φ (b j) - φ (b j) * φ (a j)) * φ (c j)‖
        ≤ ∑ j : Fin m, (2 * (k : ℝ) ^ 2 * ε) * (‖b j‖ * ‖c j‖) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          let D : CStarMatrix (Fin k) (Fin k) ℂ := φ (a j) - φ (a j) ⟨0, hk⟩ ⟨0, hk⟩ • 1
          have hD_le : ‖D‖ ≤ (k : ℝ) ^ 2 * ε :=
            norm_sub_scalar_le_of_commutator_lt hk (φ (a j)) fun r s ↦
              hφ (a j) (Finset.mem_image_of_mem a (Finset.mem_univ j))
                (CStarMatrix.stdBasis r s)
                (Finset.mem_image.mpr ⟨(r, s), Finset.mem_univ _, rfl⟩)
          have hcomm_eq : φ (a j) * φ (b j) - φ (b j) * φ (a j) = D * φ (b j) - φ (b j) * D := by
            simp only [D, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
          have hφb : ‖φ (b j)‖ ≤ ‖b j‖ :=
            NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (b j)
          have hφc : ‖φ (c j)‖ ≤ ‖c j‖ :=
            NonUnitalStarAlgHom.norm_apply_le φ.toNonUnitalStarAlgHom (c j)
          have hcomm_le : ‖φ (a j) * φ (b j) - φ (b j) * φ (a j)‖ ≤
              (2 * (k : ℝ) ^ 2 * ε) * ‖b j‖ := by
            rw [hcomm_eq]
            have h1 := (norm_sub_le (D * φ (b j)) (φ (b j) * D)).trans
              (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
            have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hD_le zero_le_two)
              hφb (norm_nonneg _) (by positivity)
            linarith
          exact (norm_mul_le _ _).trans <|
            (mul_le_mul hcomm_le hφc (norm_nonneg _) (by positivity)).trans_eq (by ring)
      _ = M * ε := by rw [← Finset.mul_sum]; dsimp [M]; ring
  have hlt : M * ε < 1 := by dsimp [ε]; rw [mul_inv_lt_iff₀ (by linarith)]; linarith
  linarith

/-- $\mathbb{C}$ is not Jiang--Su stable. -/
theorem not_isJiangSuStable_complex : ¬ IsJiangSuStable ℂ :=
  fun hZ ↦ not_isJiangSuStable_cstarMatrix 1 le_rfl
    ((CStarMatrix.toOneByOne (Fin 1) ℂ ℂ).isJiangSuStable_iff.mp hZ)
end DimensionDropAndJiangSu

/-! ### Rosenberg--Schochet Bootstrap / UCT Class $\mathcal{N}$ -/
section BootstrapClass
section Semisplit
variable {A : Type*} [NonUnitalCStarAlgebra A] (I : TwoSidedIdeal A) [IsClosed (I : Set A)]

/-- A closed two-sided ideal $I \triangleleft A$ yields a *semisplit* quotient extension
$0 \to I \to A \to A \⧸ I \to 0$ if the quotient map admits a contractive completely positive
section $s : A \⧸ I \to A$. -/
def HasSemisplitQuotient : Prop :=
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
  have _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing (A ⧸ I)
  ∃ s : (A ⧸ I) →CP A, s.IsContractive ∧ ∀ q : A ⧸ I, TwoSidedIdeal.Quotient.mk I (s q) = q

/-- Definitional equality for `HasSemisplitQuotient`. -/
theorem hasSemisplitQuotient_def : HasSemisplitQuotient I =
    (let _ : PartialOrder A := CStarAlgebra.spectralOrder A
     have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
     let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
     have _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing (A ⧸ I)
     ∃ s : (A ⧸ I) →CP A, s.IsContractive ∧
       ∀ q : A ⧸ I, TwoSidedIdeal.Quotient.mk I (s q) = q) := rfl

/-- Characterization of `HasSemisplitQuotient` by existence of a contractive completely positive
section. -/
@[grind =] theorem hasSemisplitQuotient_iff : HasSemisplitQuotient I ↔
    let _ : PartialOrder A := CStarAlgebra.spectralOrder A
    have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
    let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
    have _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing (A ⧸ I)
    ∃ s : (A ⧸ I) →CP A, s.IsContractive ∧
      ∀ q : A ⧸ I, TwoSidedIdeal.Quotient.mk I (s q) = q := Iff.rfl

/-- Any split extension (admitting a $*$-homomorphism section $\sigma : A \⧸ I \to A$) is
semisplit. -/
theorem hasSemisplitQuotient_of_starAlgHom_section (σ : (A ⧸ I) →⋆ₙₐ[ℂ] A)
    (hσ : ∀ q : A ⧸ I, TwoSidedIdeal.Quotient.mk I (σ q) = q) : HasSemisplitQuotient I := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder (A ⧸ I) := CStarAlgebra.spectralOrder (A ⧸ I)
  have _ : StarOrderedRing (A ⧸ I) := CStarAlgebra.spectralOrderedRing (A ⧸ I)
  exact ⟨CompletelyPositiveMap.ofNonUnitalStarAlgHom σ,
    CompletelyPositiveMap.isContractive_ofNonUnitalStarAlgHom σ, hσ⟩
end Semisplit


/-- The Rosenberg--Schochet bootstrap / UCT class $\mathcal{N}$: the smallest class of separable
**nuclear** non-unital $C^*$-algebras containing $\mathbb{C}$ and closed under $*$-isomorphisms,
$KK$-equivalence among separable nuclear $C^*$-algebras (which includes homotopy equivalence,
finite matrix amplifications, and Morita/stable-isomorphism descent), countable functorial
$C^*$-inductive limits, 2-out-of-3 for short exact sequences of separable nuclear $C^*$-algebras,
and full crossed products by $\mathbb{Z}$ and $\mathbb{R}$. -/
inductive InBootstrapClass.{u} : ∀ (A : Type u) [NonUnitalCStarAlgebra A], Prop
  | complex : InBootstrapClass (ULift.{u} ℂ)
  | of_equiv {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      (e : A ≃⋆ₐ[ℂ] B) : InBootstrapClass A → InBootstrapClass B
  | of_kkEquiv {A B : Type u} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
      [SeparableSpace A] [SeparableSpace B]
      (hB_nuc : IsSpectralNuclear B)
      (hkk : IsKKEquiv A B) :
      InBootstrapClass A → InBootstrapClass B
  | of_inductiveLimit {A : ℕ → Type u} [∀ n, NonUnitalCStarAlgebra (A n)]
      {A_inf : Type u} [NonUnitalCStarAlgebra A_inf]
      (α : ∀ m n, m ≤ n → (A m →⋆ₙₐ[ℂ] A n))
      [DirectedSystem A fun m n h ↦ ⇑(α m n h)]
      (μ : ∀ n, A n →⋆ₙₐ[ℂ] A_inf)
      (hlim : PaperLib.CStarAlgebra.IsInductiveLimitCocone α μ)
      (hinf_nuc : IsSpectralNuclear A_inf) :
      (∀ n, InBootstrapClass (A n)) → InBootstrapClass A_inf
  | of_extension_ideal_quotient {A : Type u} [NonUnitalCStarAlgebra A] [SeparableSpace A]
      (hA_nuc : IsSpectralNuclear A)
      (I : TwoSidedIdeal A) [IsClosed (I : Set A)] :
      InBootstrapClass I → InBootstrapClass (A ⧸ I) → InBootstrapClass A
  | of_extension_ambient_quotient {A : Type u} [NonUnitalCStarAlgebra A]
      (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
      (hI_nuc : IsSpectralNuclear I) :
      InBootstrapClass A → InBootstrapClass (A ⧸ I) → InBootstrapClass I
  | of_extension_ambient_ideal {A : Type u} [NonUnitalCStarAlgebra A]
      (I : TwoSidedIdeal A) [IsClosed (I : Set A)]
      (hQ_nuc : IsSpectralNuclear (A ⧸ I)) :
      InBootstrapClass A → InBootstrapClass I → InBootstrapClass (A ⧸ I)
  | of_crossedProductZ {A : Type u} [NonUnitalCStarAlgebra A]
      (μ : MeasureTheory.Measure (Multiplicative ℤ)) [μ.IsHaarMeasure]
      (α : TauCeti.CStarAction (Multiplicative ℤ) A)
      [SeparableSpace (TauCeti.CStarAction.FullCrossedProduct α μ)]
      (hcp_nuc : IsSpectralNuclear (TauCeti.CStarAction.FullCrossedProduct α μ)) :
      InBootstrapClass A → InBootstrapClass (TauCeti.CStarAction.FullCrossedProduct α μ)
  | of_crossedProductR {A : Type u} [NonUnitalCStarAlgebra A]
      (μ : MeasureTheory.Measure (Multiplicative ℝ)) [μ.IsHaarMeasure]
      (α : TauCeti.CStarAction (Multiplicative ℝ) A)
      [SeparableSpace (TauCeti.CStarAction.FullCrossedProduct α μ)]
      (hcp_nuc : IsSpectralNuclear (TauCeti.CStarAction.FullCrossedProduct α μ)) :
      InBootstrapClass A → InBootstrapClass (TauCeti.CStarAction.FullCrossedProduct α μ)

/-- Every $C^*$-algebra in the Rosenberg--Schochet bootstrap class $\mathcal{N}$ is separable. -/
theorem InBootstrapClass.separableSpace.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : InBootstrapClass A) : SeparableSpace A := by
  induction hA with
  | complex =>
    exact (ULift.starAlgEquiv ℂ ℂ).symm.surjective.denseRange.separableSpace
      (StarAlgEquiv.isometry (ULift.starAlgEquiv ℂ ℂ).symm).continuous
  | of_equiv e _ ih =>
    have _ := ih
    exact e.surjective.denseRange.separableSpace (StarAlgEquiv.isometry e).continuous
  | of_kkEquiv _ _ _ _ => infer_instance
  | of_inductiveLimit α μ hlim _ _ ih =>
    choose D hD_count hD_dense using fun n ↦ (ih n).exists_countable_dense
    refine ⟨⋃ n : ℕ, μ n '' D n, Set.countable_iUnion fun n ↦ (hD_count n).image (μ n), ?_⟩
    rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro x
    have hx : x ∈ closure (⋃ n : ℕ, Set.range (μ n)) := by
      rw [hlim.2.2.closure_eq]; trivial
    refine closure_minimal (Set.iUnion_subset fun n y hy ↦ ?_) isClosed_closure hx
    rcases hy with ⟨a, rfl⟩
    have ha : a ∈ closure (D n) := by rw [(hD_dense n).closure_eq]; trivial
    have hcont : Continuous (μ n) :=
      (AddMonoidHomClass.lipschitz_of_bound (μ n) 1 fun y ↦ by
        simpa using NonUnitalStarAlgHom.norm_apply_le (μ n) y).continuous
    exact closure_mono (Set.subset_iUnion (fun k ↦ μ k '' D k) n)
      (image_closure_subset_closure_image hcont (Set.mem_image_of_mem (μ n) ha))
  | of_extension_ideal_quotient _ _ _ _ _ _ => infer_instance
  | @of_extension_ambient_quotient A' _ I _ _ _ _ ihA _ =>
    have _ := ihA
    have _ : SecondCountableTopology A' := UniformSpace.secondCountable_of_separable A'
    infer_instance
  | of_extension_ambient_ideal I _ _ _ ihA _ =>
    have _ := ihA
    have hcont : Continuous (TwoSidedIdeal.Quotient.mkStarAlgHom I) :=
      (AddMonoidHomClass.lipschitz_of_bound (TwoSidedIdeal.Quotient.mkStarAlgHom I) 1 fun y ↦ by
        simpa using
          NonUnitalStarAlgHom.norm_apply_le (TwoSidedIdeal.Quotient.mkStarAlgHom I) y).continuous
    exact (TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I).denseRange.separableSpace hcont
  | of_crossedProductZ _ _ _ _ _ => infer_instance
  | of_crossedProductR _ _ _ _ _ => infer_instance

/-- Every $C^*$-algebra in the Rosenberg--Schochet bootstrap class $\mathcal{N}$ is spectrally
nuclear. -/
theorem InBootstrapClass.isSpectralNuclear.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : InBootstrapClass A) : IsSpectralNuclear A := by
  induction hA with
  | complex =>
    exact (ULift.starAlgEquiv ℂ ℂ).isSpectralNuclear_iff.mpr
      ((isSpectralNuclear_iff (A := ℂ)).mpr inferInstance)
  | of_equiv e _ ih => exact e.isSpectralNuclear_iff.mp ih
  | of_kkEquiv hB_nuc _ _ _ => exact hB_nuc
  | of_inductiveLimit _ _ _ hinf_nuc _ _ => exact hinf_nuc
  | of_extension_ideal_quotient hA_nuc _ _ _ _ _ => exact hA_nuc
  | of_extension_ambient_quotient _ hI_nuc _ _ _ _ => exact hI_nuc
  | of_extension_ambient_ideal _ hQ_nuc _ _ _ _ => exact hQ_nuc
  | of_crossedProductZ _ _ hcp_nuc _ _ => exact hcp_nuc
  | of_crossedProductR _ _ hcp_nuc _ _ => exact hcp_nuc

/-- Every $C^*$-algebra in the Rosenberg--Schochet bootstrap class $\mathcal{N}$ is nuclear
(`IsNuclearCStarAlgebra`). -/
theorem InBootstrapClass.isNuclearCStarAlgebra.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] (hA : InBootstrapClass A) : IsNuclearCStarAlgebra A :=
  (isSpectralNuclear_iff (A := A)).mp hA.isSpectralNuclear

/-- No non-separable non-unital $C^*$-algebra belongs to the bootstrap class $\mathcal{N}$. -/
theorem not_inBootstrapClass_of_not_separableSpace.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (h : ¬ SeparableSpace A) : ¬ InBootstrapClass A :=
  fun hB ↦ h hB.separableSpace

/-- No non-nuclear non-unital $C^*$-algebra belongs to the bootstrap class $\mathcal{N}$. -/
theorem not_inBootstrapClass_of_not_isNuclearCStarAlgebra.{u} {A : Type u}
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (h : ¬ IsNuclearCStarAlgebra A) : ¬ InBootstrapClass A :=
  fun hB ↦ h hB.isNuclearCStarAlgebra

/-- **Nuclearity sharpness witness:** the contractible cone $CD = C_0((0, 1], D)$ over any
non-nuclear $C^*$-algebra $D$ is **not** in the bootstrap class $\mathcal{N}$ (even though $CD$
is homotopy equivalent and hence $KK$-equivalent to $0$). -/
theorem not_inBootstrapClass_cone_of_not_isNuclearCStarAlgebra.{u} {D : Type u}
    [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
    (hD : ¬ IsNuclearCStarAlgebra D) : ¬ InBootstrapClass (ConeCStar D) := by
  let _ : PartialOrder (ConeCStar D) := CStarAlgebra.spectralOrder (ConeCStar D)
  have _ : StarOrderedRing (ConeCStar D) := CStarAlgebra.spectralOrderedRing (ConeCStar D)
  exact not_inBootstrapClass_of_not_isNuclearCStarAlgebra
    (not_isNuclearCStarAlgebra_cone_of_not_isNuclearCStarAlgebra hD)

/-- **Under standard Lean axioms, bootstrap non-tautology witness:** $\ell^\infty(\mathbb{N},
\mathbb{C}) = C_b(\mathbb{N}, \mathbb{C})$ is non-separable and therefore does not lie in
$\mathcal{N}$. -/
theorem not_inBootstrapClass_boundedContinuousFunction_nat :
    ¬ InBootstrapClass (BoundedContinuousFunction ℕ ℂ) := by
  refine not_inBootstrapClass_of_not_separableSpace fun hsep ↦ ?_
  obtain ⟨D, hD_count, hD_dense⟩ := hsep.exists_countable_dense
  let ind (S : Set ℕ) : BoundedContinuousFunction ℕ ℂ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun n ↦ by classical exact if n ∈ S then 1 else 0, continuous_of_discreteTopology⟩ 1
      fun n m ↦ by
        classical
        by_cases hn : n ∈ S <;> by_cases hm : m ∈ S <;> simp [hn, hm]
  have hdist {S T : Set ℕ} (hST : S ≠ T) : (1 : ℝ) ≤ dist (ind S) (ind T) := by
    have hne : ∃ n : ℕ, (n ∈ S) ≠ (n ∈ T) := by
      by_contra hall; push Not at hall
      exact hST (Set.ext fun n ↦ eq_iff_iff.mp (hall n))
    obtain ⟨n, hn⟩ := hne
    have hpt : dist (ind S n) (ind T n) = 1 := by
      classical
      by_cases hS : n ∈ S
      · have hT : n ∉ T := fun hT ↦ hn (by simp [hS, hT])
        simp [ind, hS, hT]
      · have hT : n ∈ T := by by_contra hT; exact hn (by simp [hS, hT])
        simp [ind, hS, hT]
    exact hpt ▸ BoundedContinuousFunction.dist_coe_le_dist n
  have hex (S : Set ℕ) : ∃ g ∈ D, dist g (ind S) < (1 / 2 : ℝ) := by
    have hmem := Metric.mem_closure_iff.mp
      (by rw [hD_dense.closure_eq]; trivial : ind S ∈ closure D) (1 / 2) (by norm_num)
    obtain ⟨g, hgD, hgd⟩ := hmem
    exact ⟨g, hgD, by rwa [dist_comm]⟩
  choose g hgD hgd using hex
  have hinj : Function.Injective (fun S : Set ℕ ↦ (⟨g S, hgD S⟩ : D)) := fun S T hST ↦ by
    by_contra hne
    have hg_eq : g S = g T := congrArg Subtype.val hST
    have h1 := hdist hne
    have h2 : dist (ind S) (ind T) < 1 := calc
      dist (ind S) (ind T) ≤ dist (ind S) (g S) + dist (g T) (ind T) := by
        rw [hg_eq]; exact dist_triangle _ _ _
      _ < 1 / 2 + 1 / 2 := add_lt_add (by rw [dist_comm]; exact hgd S) (hgd T)
      _ = 1 := by norm_num
    linarith
  have _ : Countable D := hD_count.to_subtype
  have hcnt : Countable (Set ℕ) := hinj.countable
  obtain ⟨f, hf⟩ := exists_surjective_nat (Set ℕ)
  exact Function.cantor_surjective f hf

/-- Homotopy equivalence closure of $\mathcal{N}$ among separable **nuclear** $C^*$-algebras. -/
theorem InBootstrapClass.of_homotopyEquiv.{u} {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B] [SeparableSpace B]
    [IsNuclearCStarAlgebra B]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] A)
    (hfg : HomotopicNonUnitalStarAlgHom (f.comp g) (NonUnitalStarAlgHom.id ℂ B))
    (hgf : HomotopicNonUnitalStarAlgHom (g.comp f) (NonUnitalStarAlgHom.id ℂ A))
    (hA : InBootstrapClass A) : InBootstrapClass B := by
  have _ : SeparableSpace A := hA.separableSpace
  exact .of_kkEquiv ((isSpectralNuclear_iff (A := B)).mpr inferInstance)
    (IsKKEquiv.of_homotopyEquiv f g hfg hgf) hA

/-- Semisplit extension closure (ideal + quotient $\implies$ ambient) for separable nuclear
$C^*$-algebras. -/
theorem InBootstrapClass.of_semisplit_ideal_quotient.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    [SeparableSpace A] (hA_nuc : IsSpectralNuclear A)
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (_hs : HasSemisplitQuotient I)
    (hI : InBootstrapClass I) (hQ : InBootstrapClass (A ⧸ I)) : InBootstrapClass A :=
  .of_extension_ideal_quotient hA_nuc I hI hQ

/-- Semisplit extension closure (ambient + quotient $\implies$ ideal) for separable nuclear
$C^*$-algebras. -/
theorem InBootstrapClass.of_semisplit_ambient_quotient.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (_hs : HasSemisplitQuotient I)
    (hI_nuc : IsSpectralNuclear I)
    (hA : InBootstrapClass A) (hQ : InBootstrapClass (A ⧸ I)) : InBootstrapClass I :=
  .of_extension_ambient_quotient I hI_nuc hA hQ

/-- Semisplit extension closure (ambient + ideal $\implies$ quotient) for separable nuclear
$C^*$-algebras. -/
theorem InBootstrapClass.of_semisplit_ambient_ideal.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (I : TwoSidedIdeal A) [IsClosed (I : Set A)] (_hs : HasSemisplitQuotient I)
    (hQ_nuc : IsSpectralNuclear (A ⧸ I))
    (hA : InBootstrapClass A) (hI : InBootstrapClass I) : InBootstrapClass (A ⧸ I) :=
  .of_extension_ambient_ideal I hQ_nuc hA hI


/-- The bootstrap class $\mathcal{N}$ is closed under compact stabilization
$A \mapsto A \otimes \mathcal{K}$. -/
theorem InBootstrapClass.compactStabilization.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (hA : InBootstrapClass A) : InBootstrapClass (CompactStabilization A) := by
  have _ : SeparableSpace A := hA.separableSpace
  exact .of_kkEquiv ((isSpectralNuclear_compactStabilization_iff A).mpr hA.isSpectralNuclear)
    (IsKKEquiv.compactStabilization A) hA

/-- **Morita / stable-isomorphism descent:** if $A \otimes \mathcal{K} \in \mathcal{N}$, then
$A \in \mathcal{N}$ (separability and nuclearity of `A` descend automatically from
`CompactStabilization A`). -/
theorem InBootstrapClass.of_compactStabilization.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    (h : InBootstrapClass (CompactStabilization A)) : InBootstrapClass A := by
  have _ : SeparableSpace (CompactStabilization A) := h.separableSpace
  have _ : SecondCountableTopology (CompactStabilization A) :=
    UniformSpace.secondCountable_of_separable _
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  have hiso : Isometry (CompactStabilization.cornerToCompact A) :=
    NonUnitalStarAlgHom.isometry _ (by
      rw [CompactStabilization.cornerToCompact]
      exact (CompactStabilization.cornerMat_injective A 1).comp
        (fun a b hab ↦ by
          have h0 := congrFun (congrFun hab 0) 0
          simpa [cornerInclusion_apply] using h0))
  have _ : SecondCountableTopology A := hiso.isUniformInducing.isInducing.secondCountableTopology
  have _ : SeparableSpace A := inferInstance
  exact .of_kkEquiv ((isSpectralNuclear_compactStabilization_iff A).mp h.isSpectralNuclear)
    (IsKKEquiv.compactStabilization A).symm h

/-- Compact stabilization equivalence for $\mathcal{N}$: $A \otimes \mathcal{K} \in \mathcal{N}$ if
and only if $A \in \mathcal{N}$. -/
theorem InBootstrapClass.compactStabilization_iff.{u} {A : Type u} [NonUnitalCStarAlgebra A] :
    InBootstrapClass (CompactStabilization A) ↔ InBootstrapClass A :=
  ⟨InBootstrapClass.of_compactStabilization, InBootstrapClass.compactStabilization⟩

/-- **Stable isomorphism / strong Morita equivalence invariance of $\mathcal{N}$:** if
$A \otimes \mathcal{K} \simeq_{\star a} B \otimes \mathcal{K}$ and $A \in \mathcal{N}$, then
$B \in \mathcal{N}$. -/
theorem InBootstrapClass.of_stablyIso.{u} {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (e : CompactStabilization A ≃⋆ₐ[ℂ] CompactStabilization B)
    (hA : InBootstrapClass A) : InBootstrapClass B :=
  of_compactStabilization (.of_equiv e (compactStabilization hA))


/-- The bootstrap class $\mathcal{N}$ is closed under finite matrix amplifications
$A \mapsto \mathrm{M}_n(A)$ ($n > 0$). -/
theorem InBootstrapClass.of_matrix.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A]
    (n : ℕ) (hn : 0 < n) (hA : InBootstrapClass A) :
    InBootstrapClass (CStarMatrix (Fin n) (Fin n) A) :=
  InBootstrapClass.of_stablyIso (compactStabilizationMatrixEquiv n hn).symm hA

/-- $\mathbb{C}$ belongs to the bootstrap class $\mathcal{N}$. -/
theorem inBootstrapClass_complex : InBootstrapClass ℂ :=
  .of_equiv (ULift.starAlgEquiv ℂ ℂ) .complex

/-- Every subsingleton (zero) non-unital $C^*$-algebra belongs to the bootstrap class
$\mathcal{N}$. -/
theorem inBootstrapClass_of_subsingleton.{u} {A : Type u} [NonUnitalCStarAlgebra A]
    [Subsingleton A] : InBootstrapClass A := by
  let I : TwoSidedIdeal (ULift.{u} ℂ) := ⊥
  have hI_closed : IsClosed (I : Set (ULift.{u} ℂ)) :=
    (show (I : Set (ULift.{u} ℂ)) = {0} by ext x; simp [I]) ▸ isClosed_singleton
  have hbij : Function.Bijective (TwoSidedIdeal.Quotient.mkStarAlgHom I) :=
    ⟨fun x y hxy ↦ by
        have hsub : x - y ∈ I := TwoSidedIdeal.Quotient.eq.mp <| by
          simpa [TwoSidedIdeal.Quotient.mkStarAlgHom_apply] using hxy
        rw [TwoSidedIdeal.mem_bot] at hsub; exact sub_eq_zero.mp hsub,
      TwoSidedIdeal.Quotient.mkStarAlgHom_surjective I⟩
  let eQ : ULift.{u} ℂ ≃⋆ₐ[ℂ] (ULift.{u} ℂ) ⧸ I :=
    StarAlgEquiv.ofBijective (TwoSidedIdeal.Quotient.mkStarAlgHom I) hbij
  have _ : Subsingleton I := ⟨fun x y ↦ Subtype.ext <| by
    have hx := x.2; have hy := y.2
    rw [TwoSidedIdeal.mem_bot] at hx hy; exact hx.trans hy.symm⟩
  let eIA : I ≃⋆ₐ[ℂ] A :=
    { toFun := fun _ ↦ 0, invFun := fun _ ↦ 0,
      left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _,
      map_mul' := fun _ _ ↦ (mul_zero 0).symm, map_add' := fun _ _ ↦ (add_zero 0).symm,
      map_smul' := fun _ _ ↦ (smul_zero _).symm, map_star' := fun _ ↦ by simp }
  exact .of_equiv eIA (.of_extension_ambient_quotient I isSpectralNuclear_of_subsingleton
    .complex (.of_equiv eQ .complex))

/-- Every complex matrix $C^*$-algebra $\mathrm{M}_k(\mathbb{C})$ ($k \ge 1$) belongs to the
bootstrap class $\mathcal{N}$. -/
theorem inBootstrapClass_cstarMatrix {k : ℕ} (hk : 1 ≤ k) :
    InBootstrapClass (CStarMatrix (Fin k) (Fin k) ℂ) :=
  .of_matrix k (Nat.pos_of_ne_zero (by omega)) inBootstrapClass_complex

/-- The bootstrap class $\mathcal{N}$ is closed under binary products. -/
theorem inBootstrapClass_prod.{u} {A B : Type u} [NonUnitalCStarAlgebra A]
    [NonUnitalCStarAlgebra B] (hA : InBootstrapClass A) (hB : InBootstrapClass B) :
    InBootstrapClass (A × B) := by
  have _ : SeparableSpace A := hA.separableSpace
  have _ : SeparableSpace B := hB.separableSpace
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  have _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let _ : PartialOrder B := CStarAlgebra.spectralOrder B
  have _ : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B
  have _ : IsNuclearCStarAlgebra A := hA.isNuclearCStarAlgebra
  have _ : IsNuclearCStarAlgebra B := hB.isNuclearCStarAlgebra
  have hAB_nuc : IsSpectralNuclear (A × B) := (isSpectralNuclear_iff (A := A × B)).mpr inferInstance
  let π : A × B →⋆ₙₐ[ℂ] B := NonUnitalStarAlgHom.snd ℂ A B
  let I : TwoSidedIdeal (A × B) := TwoSidedIdeal.ker π
  have hI_closed : IsClosed (I : Set (A × B)) := NonUnitalStarAlgHom.isClosed_ker π
  let eI : A ≃⋆ₐ[ℂ] I :=
    { toFun := fun a ↦ ⟨(a, 0), rfl⟩, invFun := fun x ↦ x.1.1, left_inv := fun _ ↦ rfl,
      right_inv := fun ⟨⟨_, _⟩, h⟩ ↦ Subtype.ext (Prod.ext rfl h.symm),
      map_mul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (mul_zero 0).symm),
      map_add' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (add_zero 0).symm),
      map_smul' := fun _ _ ↦ Subtype.ext (Prod.ext rfl (smul_zero _).symm),
      map_star' := fun _ ↦ Subtype.ext (Prod.ext rfl (by simp)) }
  let eQ : (A × B) ⧸ I ≃⋆ₐ[ℂ] B :=
    NonUnitalStarAlgHom.quotientKerEquivOfSurjective (φ := π) Prod.snd_surjective
  exact .of_extension_ideal_quotient hAB_nuc I (.of_equiv eI hA) (.of_equiv eQ.symm hB)

/-- Every finite-dimensional multi-matrix $C^*$-algebra $\prod_{j=1}^m \mathrm{M}_{c_j}(\mathbb{C})$
with $c_j \ge 1$ belongs to the bootstrap class $\mathcal{N}$. -/
theorem inBootstrapClass_multiMatrixCStar :
    ∀ (m : ℕ) (c : Fin m → ℕ), (∀ i, 1 ≤ c i) →
      InBootstrapClass (CStarMatrix.MultiMatrixCStar c)
  | 0, _, _ => inBootstrapClass_of_subsingleton
  | m + 1, c, hc => by
    let c' : Fin m → ℕ := fun i ↦ c i.succ
    let e : (CStarMatrix (Fin (c 0)) (Fin (c 0)) ℂ × CStarMatrix.MultiMatrixCStar c') ≃⋆ₐ[ℂ]
        CStarMatrix.MultiMatrixCStar c :=
      { toFun := fun p j ↦ Fin.cases p.1 (fun i ↦ p.2 i) j,
        invFun := fun f ↦ (f 0, fun i ↦ f i.succ),
        left_inv := fun ⟨_, _⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl),
        right_inv := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        map_mul' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        map_add' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        map_smul' := fun _ _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j,
        map_star' := fun _ ↦ funext fun j ↦ Fin.cases rfl (fun _ ↦ rfl) j }
    exact .of_equiv e (inBootstrapClass_prod (inBootstrapClass_cstarMatrix (hc 0))
      (inBootstrapClass_multiMatrixCStar m c' fun i ↦ hc i.succ))
end BootstrapClass

end CStarAlgebra
