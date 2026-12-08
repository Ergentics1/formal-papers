module

public import TauCeti.Algebra.Homology.DG.Algebra.Augmentation
public import TauCeti.Algebra.Homology.DG.Algebra.Cohomology
public import TauCeti.Algebra.Homology.DG.Algebra.TensorProduct
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Derivation
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.Prod.Basic
public import TauCeti.LinearAlgebra.SignedSymmetricAlgebra.WordLength

import TauCeti.Algebra.Module.GradedModule.Finsupp

/-!
# Minimal Sullivan Algebras and Two-Stage Differentials

This module develops minimal and two-stage differential graded algebra structures on free
graded-commutative algebras (`TauCeti.SignedSym G`) over arbitrary commutative rings, together with
the canonical linear retraction onto generators, coboundary decomposability, and graded tensor
compatibility of product differentials.

## Main declarations

* `TauCeti.SignedSym.linearRetract`, `TauCeti.SignedSym.generator_injective`,
  `TauCeti.SignedSym.generatorLinearEquivLengthOne`: canonical `R`-linear retraction
  `SignedSym G →ₗ[R] V` via `TrivSqZeroExt R V`, injectivity of `generator G`, and
  `V ≃ₗ[R] lengthPiece G 1`.
* `TauCeti.SignedSym.decomposableSubmodule`, `TauCeti.SignedSym.IsMinimalDifferential`:
  decomposable elements (`⨆ n ≥ 2, lengthPiece G n`) and minimal differentials.
* `TauCeti.SignedSym.signedSymPiece_eq_bot_of_neg`, `TauCeti.SignedSym.signedSymPiece_zero_eq_one`,
  `TauCeti.SignedSym.dgAlgAugmentationOfPosGrading`: connectedness and canonical `DGAlgAugmentation`
  when `G` is concentrated in positive degrees.
* `TauCeti.SignedSym.liftDerivation_mem_decomposableSubmodule`,
  `TauCeti.SignedSym.quotientMk_generator_eq_zero_iff`: coboundary decomposability under minimal
  differentials and injectivity of closed generators into cohomology.
* `TauCeti.SignedSym.IsTwoStageDifferential`, `TauCeti.SignedSym.twoStageDifferential`,
  `TauCeti.SignedSym.isDGAlgebra_of_isTwoStageDifferential`: two-stage differentials and automatic
  `d² = 0`.
* `PaperLib.AlgebraicTopology.RationalHomotopy.prodDifferential`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.ofProdDGAlgHom`,
  `PaperLib.AlgebraicTopology.RationalHomotopy.toProdDGAlgHom`: compatibility with
  `TauCeti.dgTensorDifferential`.
-/

@[expose] public section

open scoped DirectSum TensorProduct

namespace TauCeti.SignedSym

/-! ### Canonical linear retraction, generator injectivity, and decomposable submodule -/
section LinearRetract

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The canonical `R`-linear retraction `SignedSym G →ₗ[R] V` projecting onto word length one,
constructed by lifting `TrivSqZeroExt.inrHom R V` into the trivial square-zero extension
`TrivSqZeroExt R V` and extracting the module coordinate. -/
def linearRetract (G : InternalGrading R V ℤ) : SignedSym G →ₗ[R] V :=
  let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R V := ⟨fun _ _ ↦ rfl⟩
  (TrivSqZeroExt.sndHom R V).comp
    (lift G (TrivSqZeroExt.inrHom R V) fun _ _ _ _ _ _ ↦ by simp).toLinearMap

/-- Explicit definition of `TauCeti.SignedSym.linearRetract` via `TrivSqZeroExt`. -/
theorem linearRetract_def (G : InternalGrading R V ℤ) :
    linearRetract G =
      (let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
      have _ : IsCentralScalar R V := ⟨fun _ _ ↦ rfl⟩
      (TrivSqZeroExt.sndHom R V).comp
        (lift G (TrivSqZeroExt.inrHom R V) fun _ _ _ _ _ _ ↦ by simp).toLinearMap) := (rfl)

/-- `linearRetract G` is a left inverse to `generator G`. -/
@[simp, grind =]
theorem linearRetract_generator (G : InternalGrading R V ℤ) (v : V) :
    linearRetract G (generator G v) = v := by simp [linearRetract]

/-- Composing `linearRetract G` with `generator G` gives `LinearMap.id`. -/
@[simp]
theorem linearRetract_comp_generator (G : InternalGrading R V ℤ) :
    (linearRetract G).comp (generator G) = LinearMap.id :=
  LinearMap.ext (linearRetract_generator G)

/-- `linearRetract G` annihilates scalar elements `algebraMap R _ r`. -/
@[simp, grind =]
theorem linearRetract_algebraMap (G : InternalGrading R V ℤ) (r : R) :
    linearRetract G (algebraMap R _ r) = 0 := by
  let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R V := ⟨fun _ _ ↦ rfl⟩
  have h : (lift G (TrivSqZeroExt.inrHom R V) fun _ _ _ _ _ _ ↦ by simp) (algebraMap R _ r) =
      algebraMap R (TrivSqZeroExt R V) r := AlgHom.commutes _ r
  exact (congrArg TrivSqZeroExt.snd h).trans rfl

/-- `linearRetract G` vanishes on the multiplicative unit `1`. -/
@[simp, grind =]
theorem linearRetract_one (G : InternalGrading R V ℤ) : linearRetract G 1 = 0 := by
  simpa using linearRetract_algebraMap G 1

/-- On products in `SignedSym G`, `linearRetract G` acts as an `augmentation G`-derivation. -/
theorem linearRetract_mul (G : InternalGrading R V ℤ) (a b : SignedSym G) :
    linearRetract G (a * b) = augmentation G a • linearRetract G b +
      augmentation G b • linearRetract G a := by
  let _ : Module Rᵐᵒᵖ V := Module.compHom V ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R V := ⟨fun _ _ ↦ rfl⟩
  let φ := lift G (TrivSqZeroExt.inrHom R V) fun _ _ _ _ _ _ ↦ by simp
  have hfst : (TrivSqZeroExt.fstHom R R V).comp φ = augmentation G := hom_ext G fun _ ↦ by simp [φ]
  have hfsta (x : SignedSym G) : (φ x).fst = augmentation G x := AlgHom.congr_fun hfst x
  have hsnd : linearRetract G (a * b) = (φ (a * b)).snd := rfl
  rw [hsnd, map_mul, TrivSqZeroExt.snd_mul, hfsta a, hfsta b, op_smul_eq_smul]
  rfl

/-- `linearRetract G` vanishes on every word-length piece of length `n ≠ 1`. -/
theorem linearRetract_eq_zero_of_mem_lengthPiece (G : InternalGrading R V ℤ) {n : ℕ}
    {a : SignedSym G} (hn : n ≠ 1) (ha : a ∈ lengthPiece G n) : linearRetract G a = 0 := by
  refine (length_induction G
    (P := fun n a ↦ a ∈ lengthPiece G n ∧ (n ≠ 1 → linearRetract G a = 0))
    (fun r ↦ ⟨by rw [lengthPiece_zero, Submodule.mem_one]; exact ⟨r, rfl⟩,
      fun _ ↦ linearRetract_algebraMap G r⟩)
    (fun n a b ha hb ↦ ⟨add_mem ha.1 hb.1, fun hn ↦ by simp [ha.2 hn, hb.2 hn]⟩)
    (fun n x a ha ↦ ⟨by
      simpa only [add_comm 1 n] using SetLike.mul_mem_graded (generator_mem_lengthPiece G x) ha.1,
      fun hn ↦ ?_⟩) ha).2 hn
  rw [linearRetract_mul, augmentation_generator, zero_smul, zero_add,
    augmentation_eq_zero_of_mem_lengthPiece G (fun h ↦ hn (by omega)) ha.1, zero_smul]

/-- `linearRetract G` vanishes on powers `a ^ n` (`n ≠ 1`) of elements in `ker (augmentation G)`. -/
theorem linearRetract_pow_of_augmentation_eq_zero (G : InternalGrading R V ℤ) {a : SignedSym G}
    (ha : augmentation G a = 0) {n : ℕ} (hn : n ≠ 1) : linearRetract G (a ^ n) = 0 := by
  rcases n with _ | _ | k
  · simp
  · exact (hn rfl).elim
  · have hpow : augmentation G (a ^ (k + 1)) = 0 := by
      rw [map_pow, ha, zero_pow (Nat.succ_ne_zero k)]
    rw [pow_succ, linearRetract_mul, hpow, ha, zero_smul, zero_smul, add_zero]

/-- The canonical generator map `generator G : V →ₗ[R] SignedSym G` is injective. -/
theorem generator_injective (G : InternalGrading R V ℤ) : Function.Injective (generator G) :=
  Function.LeftInverse.injective (linearRetract_generator G)

/-- Injectivity of `generator G` expressed as an equivalence of equalities. -/
@[simp]
theorem generator_inj (G : InternalGrading R V ℤ) {x y : V} :
    generator G x = generator G y ↔ x = y := (generator_injective G).eq_iff

/-- A generator `generator G x` vanishes if and only if `x = 0`. -/
@[simp]
theorem generator_eq_zero_iff (G : InternalGrading R V ℤ) {x : V} :
    generator G x = 0 ↔ x = 0 := by rw [← map_zero (generator G), generator_inj]

/-- On elements of word length one, `linearRetract G` followed by `generator G` is the identity. -/
theorem generator_linearRetract_of_mem_lengthPiece_one (G : InternalGrading R V ℤ)
    {a : SignedSym G} (ha : a ∈ lengthPiece G 1) : generator G (linearRetract G a) = a := by
  obtain ⟨v, rfl⟩ := (lengthPiece_one G ▸ ha : a ∈ (generator G).range)
  rw [linearRetract_generator]

/-- The canonical `R`-linear equivalence `V ≃ₗ[R] lengthPiece G 1` between the generating module
and the length-one word piece of `SignedSym G`. -/
def generatorLinearEquivLengthOne (G : InternalGrading R V ℤ) : V ≃ₗ[R] lengthPiece G 1 :=
  LinearEquiv.ofLinearMap
    ((generator G).codRestrict (lengthPiece G 1) (generator_mem_lengthPiece G))
    ((linearRetract G).comp (lengthPiece G 1).subtype)
    (LinearMap.ext fun y ↦ Subtype.ext (generator_linearRetract_of_mem_lengthPiece_one G y.2))
    (LinearMap.ext (linearRetract_generator G))

/-- Coercing `generatorLinearEquivLengthOne G v` to `SignedSym G` yields `generator G v`. -/
@[simp]
theorem coe_generatorLinearEquivLengthOne_apply (G : InternalGrading R V ℤ) (v : V) :
    (generatorLinearEquivLengthOne G v : SignedSym G) = generator G v := (rfl)

/-- The inverse of `generatorLinearEquivLengthOne G` evaluates via `linearRetract G`. -/
@[simp]
theorem generatorLinearEquivLengthOne_symm_apply (G : InternalGrading R V ℤ)
    (y : lengthPiece G 1) :
    (generatorLinearEquivLengthOne G).symm y = linearRetract G (y : SignedSym G) := (rfl)

/-- The length-one word projection in `SignedSym G` is `linearRetract G` followed by
`generator G`. -/
@[simp]
theorem decompose_lengthPiece_one (G : InternalGrading R V ℤ) (a : SignedSym G) :
    (DirectSum.decompose (lengthPiece G) a 1 : SignedSym G) =
      generator G (linearRetract G a) := by
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | @homogeneous n a =>
    by_cases hn : n = 1
    · subst hn
      rw [decompose_lengthPiece_of_mem G a.2, ite_eq_left rfl,
        generator_linearRetract_of_mem_lengthPiece_one G a.2]
    · rw [decompose_lengthPiece_of_mem G a.2, ite_eq_right (Ne.symm hn),
        linearRetract_eq_zero_of_mem_lengthPiece G hn a.2, map_zero]
  | add a b ha hb =>
    simp only [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, map_add, ha, hb]

/-- Applying `linearRetract G` to the length-`n` word component yields `linearRetract G a` when
`n = 1` and `0` otherwise. -/
@[simp]
theorem linearRetract_decompose_lengthPiece (G : InternalGrading R V ℤ) (n : ℕ) (a : SignedSym G) :
    linearRetract G (DirectSum.decompose (lengthPiece G) a n : SignedSym G) =
      if n = 1 then linearRetract G a else 0 := by
  by_cases hn : n = 1
  · subst hn; simp
  · rw [ite_eq_right hn]
    exact linearRetract_eq_zero_of_mem_lengthPiece G hn
      (DirectSum.decompose (lengthPiece G) a n).2

section Functoriality

variable {W : Type*} [AddCommGroup W] [Module R W]

private theorem augmentation_algHom_eq {U₁ U₂ : Type*} [AddCommGroup U₁] [Module R U₁]
    [AddCommGroup U₂] [Module R U₂] (G₁ : InternalGrading R U₁ ℤ) (G₂ : InternalGrading R U₂ ℤ)
    (ψ : SignedSym G₁ →ₐ[R] SignedSym G₂) (hψ : ∀ x, augmentation G₂ (ψ (generator G₁ x)) = 0)
    (a : SignedSym G₁) : augmentation G₂ (ψ a) = augmentation G₁ a := by
  have hcomp : (augmentation G₂).comp ψ = augmentation G₁ := hom_ext G₁ fun x ↦ by simpa using hψ x
  exact AlgHom.congr_fun hcomp a

private theorem linearRetract_algHom_eq {U₁ U₂ : Type*} [AddCommGroup U₁] [Module R U₁]
    [AddCommGroup U₂] [Module R U₂] (G₁ : InternalGrading R U₁ ℤ) (G₂ : InternalGrading R U₂ ℤ)
    (ψ : SignedSym G₁ →ₐ[R] SignedSym G₂) (f : U₁ →ₗ[R] U₂)
    (hψ : ∀ x, ψ (generator G₁ x) = generator G₂ (f x)) (a : SignedSym G₁) :
    linearRetract G₂ (ψ a) = f (linearRetract G₁ a) := by
  let _ : Module Rᵐᵒᵖ U₁ := Module.compHom U₁ ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R U₁ := ⟨fun _ _ ↦ rfl⟩
  let _ : Module Rᵐᵒᵖ U₂ := Module.compHom U₂ ((RingHom.id R).fromOpposite mul_comm)
  have _ : IsCentralScalar R U₂ := ⟨fun _ _ ↦ rfl⟩
  let φ₁ := lift G₁ (TrivSqZeroExt.inrHom R U₁) fun _ _ _ _ _ _ ↦ by simp
  let φ₂ := lift G₂ (TrivSqZeroExt.inrHom R U₂) fun _ _ _ _ _ _ ↦ by simp
  have hcomp : φ₂.comp ψ = (TrivSqZeroExt.map f).comp φ₁ :=
    hom_ext G₁ fun x ↦ by simp [φ₁, φ₂, hψ x]
  exact (congrArg TrivSqZeroExt.snd (AlgHom.congr_fun hcomp a)).trans
    (TrivSqZeroExt.snd_map f (φ₁ a))

/-- Functoriality of `augmentation` along induced maps `map G H f hf`. -/
@[simp]
theorem augmentation_map (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (a : SignedSym G) :
    augmentation H (map G H f hf a) = augmentation G a :=
  augmentation_algHom_eq G H (map G H f hf) (fun _ ↦ by simp) a

/-- Naturality of `linearRetract` along induced maps `map G H f hf`. -/
@[simp]
theorem linearRetract_map (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (f : V →ₗ[R] W) (hf : LinearMap.IsHomogeneous f G.piece H.piece 0) (a : SignedSym G) :
    linearRetract H (map G H f hf a) = f (linearRetract G a) :=
  linearRetract_algHom_eq G H (map G H f hf) f (map_generator G H f hf) a

/-- `augmentation` on `G.prod H` commutes with the left inclusion `inl G H`. -/
@[simp]
theorem augmentation_inl (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) (a : SignedSym G) :
    augmentation (G.prod H) (inl G H a) = augmentation G a :=
  augmentation_algHom_eq G (G.prod H) (inl G H).toAlgHom
    (fun x ↦ by change augmentation (G.prod H) (inl G H (generator G x)) = 0; simp) a

/-- `augmentation` on `G.prod H` commutes with the right inclusion `inr G H`. -/
@[simp]
theorem augmentation_inr (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) (b : SignedSym H) :
    augmentation (G.prod H) (inr G H b) = augmentation H b :=
  augmentation_algHom_eq H (G.prod H) (inr G H).toAlgHom
    (fun y ↦ by change augmentation (G.prod H) (inr G H (generator H y)) = 0; simp) b

/-- `linearRetract` on `G.prod H` maps `inl G H a` to `(linearRetract G a, 0)`. -/
@[simp]
theorem linearRetract_inl (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (a : SignedSym G) :
    linearRetract (G.prod H) (inl G H a) = (linearRetract G a, 0) :=
  linearRetract_algHom_eq G (G.prod H) (inl G H).toAlgHom (LinearMap.inl R V W)
    (inl_generator G H) a

/-- `linearRetract` on `G.prod H` maps `inr G H b` to `(0, linearRetract H b)`. -/
@[simp]
theorem linearRetract_inr (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ)
    (b : SignedSym H) :
    linearRetract (G.prod H) (inr G H b) = (0, linearRetract H b) :=
  linearRetract_algHom_eq H (G.prod H) (inr G H).toAlgHom (LinearMap.inr R V W)
    (inr_generator G H) b

private theorem isHomogeneous_fst (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) :
    LinearMap.IsHomogeneous (LinearMap.fst R V W) (G.prod H).piece G.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz; simpa using hz.1

private theorem isHomogeneous_snd (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) :
    LinearMap.IsHomogeneous (LinearMap.snd R V W) (G.prod H).piece H.piece 0 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz; simpa using hz.2

/-- The left factor inclusion `inl G H : SignedSym G → SignedSym (G.prod H)` is injective. -/
theorem inl_injective (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) :
    Function.Injective (inl G H) := by
  have hcomp : (map (G.prod H) G (.fst R V W) (isHomogeneous_fst G H)).comp (inl G H).toAlgHom =
      AlgHom.id R (SignedSym G) := hom_ext G fun x ↦ by
    change map (G.prod H) G (.fst R V W) (isHomogeneous_fst G H) (inl G H (generator G x)) = _; simp
  exact Function.LeftInverse.injective fun a ↦ AlgHom.congr_fun hcomp a

/-- The right factor inclusion `inr G H : SignedSym H → SignedSym (G.prod H)` is injective. -/
theorem inr_injective (G : InternalGrading R V ℤ) (H : InternalGrading R W ℤ) :
    Function.Injective (inr G H) := by
  have hcomp : (map (G.prod H) H (.snd R V W) (isHomogeneous_snd G H)).comp (inr G H).toAlgHom =
      AlgHom.id R (SignedSym H) := hom_ext H fun y ↦ by
    change map (G.prod H) H (.snd R V W) (isHomogeneous_snd G H) (inr G H (generator H y)) = _; simp
  exact Function.LeftInverse.injective fun b ↦ AlgHom.congr_fun hcomp b
end Functoriality

/-! ### Decomposable elements and minimal Sullivan differentials -/

/-- The `R`-submodule of decomposable elements of `SignedSym G`, consisting of elements whose
constant (word-length `0`) and linear (word-length `1`) components both vanish. -/
def decomposableSubmodule (G : InternalGrading R V ℤ) : Submodule R (SignedSym G) :=
  LinearMap.ker (augmentation G).toLinearMap ⊓ LinearMap.ker (linearRetract G)

/-- Explicit definition of `TauCeti.SignedSym.decomposableSubmodule`. -/
theorem decomposableSubmodule_def (G : InternalGrading R V ℤ) :
    decomposableSubmodule G =
      LinearMap.ker (augmentation G).toLinearMap ⊓ LinearMap.ker (linearRetract G) := (rfl)

/-- Membership in `decomposableSubmodule G` is equivalent to vanishing of both `augmentation G`
and `linearRetract G`. -/
@[simp, grind =]
theorem mem_decomposableSubmodule_iff (G : InternalGrading R V ℤ) {a : SignedSym G} :
    a ∈ decomposableSubmodule G ↔ augmentation G a = 0 ∧ linearRetract G a = 0 := Iff.rfl

/-- Characterization of `decomposableSubmodule G` via `augmentation G` and the length-one word
projection. -/
theorem mem_decomposableSubmodule_iff_decompose (G : InternalGrading R V ℤ) {a : SignedSym G} :
    a ∈ decomposableSubmodule G ↔
      augmentation G a = 0 ∧ (DirectSum.decompose (lengthPiece G) a 1 : SignedSym G) = 0 := by
  rw [mem_decomposableSubmodule_iff, decompose_lengthPiece_one, generator_eq_zero_iff]

/-- Every word-length piece `lengthPiece G n` with `2 ≤ n` lies inside `decomposableSubmodule G`. -/
theorem lengthPiece_le_decomposableSubmodule (G : InternalGrading R V ℤ) {n : ℕ} (hn : 2 ≤ n) :
    lengthPiece G n ≤ decomposableSubmodule G := fun _ ha ↦
  ⟨augmentation_eq_zero_of_mem_lengthPiece G (by omega) ha,
    linearRetract_eq_zero_of_mem_lengthPiece G (by omega) ha⟩

/-- `decomposableSubmodule G` is the supremum of all word-length pieces `lengthPiece G n` with
`2 ≤ n`. -/
theorem decomposableSubmodule_eq_iSup_lengthPiece (G : InternalGrading R V ℤ) :
    decomposableSubmodule G = ⨆ n : {n : ℕ // 2 ≤ n}, lengthPiece G n.1 := by
  classical
  refine le_antisymm (fun a ha ↦ ?_) (iSup_le fun n ↦ lengthPiece_le_decomposableSubmodule G n.2)
  rw [mem_decomposableSubmodule_iff] at ha
  rw [← DirectSum.sum_support_decompose (lengthPiece G) a]
  refine Submodule.sum_mem _ fun n _ ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [decompose_lengthPiece_zero, ha.1, map_zero]; exact zero_mem _
  · rcases eq_or_ne n 1 with rfl | hn1
    · rw [decompose_lengthPiece_one, ha.2, map_zero]; exact zero_mem _
    · exact Submodule.mem_iSup_of_mem ⟨n, by omega⟩ (DirectSum.decompose (lengthPiece G) a n).2

/-- `decomposableSubmodule G` absorbs right multiplication by arbitrary elements of
`SignedSym G`. -/
theorem mul_mem_decomposableSubmodule_right (G : InternalGrading R V ℤ)
    {a : SignedSym G} (ha : a ∈ decomposableSubmodule G) (b : SignedSym G) :
    a * b ∈ decomposableSubmodule G := by
  rw [mem_decomposableSubmodule_iff] at ha ⊢
  refine ⟨by rw [map_mul, ha.1, zero_mul], ?_⟩
  rw [linearRetract_mul, ha.1, ha.2, smul_zero, zero_smul, add_zero]

/-- `decomposableSubmodule G` absorbs left multiplication by arbitrary elements of `SignedSym G`. -/
theorem mul_mem_decomposableSubmodule_left (G : InternalGrading R V ℤ) (a : SignedSym G)
    {b : SignedSym G} (hb : b ∈ decomposableSubmodule G) :
    a * b ∈ decomposableSubmodule G := by
  rw [mem_decomposableSubmodule_iff] at hb ⊢
  refine ⟨by rw [map_mul, hb.1, mul_zero], ?_⟩
  rw [linearRetract_mul, hb.1, hb.2, smul_zero, zero_smul, add_zero]

/-- The product of any two elements in the augmentation kernel is decomposable. -/
theorem mul_mem_decomposableSubmodule_of_augmentation_eq_zero (G : InternalGrading R V ℤ)
    {a b : SignedSym G} (ha : augmentation G a = 0) (hb : augmentation G b = 0) :
    a * b ∈ decomposableSubmodule G :=
  (mem_decomposableSubmodule_iff G).2 ⟨by rw [map_mul, ha, zero_mul],
    by rw [linearRetract_mul, ha, hb, zero_smul, zero_smul, add_zero]⟩

/-- Any `n`-th power (`2 ≤ n`) of an element in the augmentation kernel is decomposable. -/
theorem pow_mem_decomposableSubmodule_of_augmentation_eq_zero (G : InternalGrading R V ℤ)
    {a : SignedSym G} (ha : augmentation G a = 0) {n : ℕ} (hn : 2 ≤ n) :
    a ^ n ∈ decomposableSubmodule G :=
  (mem_decomposableSubmodule_iff G).2
    ⟨by rw [map_pow, ha, zero_pow (by omega)],
      linearRetract_pow_of_augmentation_eq_zero G ha (by omega)⟩

/-- A generator assignment `δ : V →ₗ[R] SignedSym G` is *minimal* (or *decomposable*) if for every
`v : V`, `δ v` has zero augmentation (length `0`) and zero length-one word projection. -/
def IsMinimalDifferential (G : InternalGrading R V ℤ) (δ : V →ₗ[R] SignedSym G) : Prop :=
  ∀ v : V, augmentation G (δ v) = 0 ∧
    (DirectSum.decompose (lengthPiece G) (δ v) 1 : SignedSym G) = 0

/-- Explicit definition of `TauCeti.SignedSym.IsMinimalDifferential`. -/
theorem isMinimalDifferential_def (G : InternalGrading R V ℤ) (δ : V →ₗ[R] SignedSym G) :
    IsMinimalDifferential G δ =
      (∀ v : V, augmentation G (δ v) = 0 ∧
        (DirectSum.decompose (lengthPiece G) (δ v) 1 : SignedSym G) = 0) := (rfl)

/-- Definitional equivalence characterizing `IsMinimalDifferential G δ`. -/
@[simp, grind =]
theorem isMinimalDifferential_iff (G : InternalGrading R V ℤ) (δ : V →ₗ[R] SignedSym G) :
    IsMinimalDifferential G δ ↔
      ∀ v : V, augmentation G (δ v) = 0 ∧
        (DirectSum.decompose (lengthPiece G) (δ v) 1 : SignedSym G) = 0 := Iff.rfl

/-- Characterization of `IsMinimalDifferential G δ` via `augmentation G` and `linearRetract G`. -/
theorem isMinimalDifferential_iff_linearRetract (G : InternalGrading R V ℤ)
    (δ : V →ₗ[R] SignedSym G) :
    IsMinimalDifferential G δ ↔ ∀ v : V, augmentation G (δ v) = 0 ∧ linearRetract G (δ v) = 0 := by
  simp only [isMinimalDifferential_iff, decompose_lengthPiece_one, generator_eq_zero_iff]

/-- Characterization of `IsMinimalDifferential G δ` as landing in `decomposableSubmodule G`. -/
theorem isMinimalDifferential_iff_decomposableSubmodule (G : InternalGrading R V ℤ)
    (δ : V →ₗ[R] SignedSym G) :
    IsMinimalDifferential G δ ↔ ∀ v : V, δ v ∈ decomposableSubmodule G := by
  simp only [isMinimalDifferential_iff_linearRetract, mem_decomposableSubmodule_iff]

/-- The zero generator map `0 : V →ₗ[R] SignedSym G` is minimal. -/
theorem isMinimalDifferential_zero (G : InternalGrading R V ℤ) :
    IsMinimalDifferential G (0 : V →ₗ[R] SignedSym G) := fun _ ↦ by simp

/-- Minimal differentials are closed under addition. -/
theorem IsMinimalDifferential.add {G : InternalGrading R V ℤ} {δ₁ δ₂ : V →ₗ[R] SignedSym G}
    (h₁ : IsMinimalDifferential G δ₁) (h₂ : IsMinimalDifferential G δ₂) :
    IsMinimalDifferential G (δ₁ + δ₂) := by
  rw [isMinimalDifferential_iff_decomposableSubmodule] at h₁ h₂ ⊢
  exact fun v ↦ add_mem (h₁ v) (h₂ v)

/-- Minimal differentials are closed under scalar multiplication. -/
theorem IsMinimalDifferential.smul {G : InternalGrading R V ℤ} (r : R) {δ : V →ₗ[R] SignedSym G}
    (h : IsMinimalDifferential G δ) : IsMinimalDifferential G (r • δ) := by
  rw [isMinimalDifferential_iff_decomposableSubmodule] at h ⊢
  exact fun v ↦ Submodule.smul_mem _ r (h v)

/-! ### Positively graded connectedness, augmentation, and coboundary decomposability -/

/-- When `G` is concentrated in positive degrees (`G.piece p = ⊥` for `p ≤ 0`), every negative
cohomological piece `signedSymPiece G q` (`q < 0`) vanishes. -/
theorem signedSymPiece_eq_bot_of_neg {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) {q : ℤ} (hq : q < 0) :
    signedSymPiece G q = ⊥ := by
  rw [signedSymPiece_eq_span, Submodule.span_eq_bot]
  rintro a ⟨n, d, x, hx, rfl, rfl⟩
  have hex : ∃ i, d i ≤ 0 := by
    by_contra! hgt
    have hsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ ↦ le_of_lt (hgt i)
    omega
  obtain ⟨i, hi⟩ := hex
  have hxi : x i = 0 := (Submodule.eq_bot_iff _).mp (hpos (d i) hi) _ (hx i)
  exact List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hxi, map_zero]⟩)

/-- When `G` is concentrated in positive degrees (`G.piece p = ⊥` for `p ≤ 0`), `SignedSym G` is
connected: its degree-zero piece `signedSymPiece G 0` is spanned by `1`. -/
theorem signedSymPiece_zero_eq_one {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) : signedSymPiece G 0 = 1 := by
  refine le_antisymm ?_ ?_
  · rw [signedSymPiece_eq_span, Submodule.span_le]
    rintro a ⟨n, d, x, hx, hd, rfl⟩
    cases n with
    | zero =>
      simp only [List.ofFn_zero, List.prod_nil, SetLike.mem_coe, Submodule.one_eq_span]
      exact Submodule.subset_span rfl
    | succ n =>
      by_cases hex : ∃ i, d i ≤ 0
      · obtain ⟨i, hi⟩ := hex
        have hxi : x i = 0 := (Submodule.eq_bot_iff _).mp (hpos (d i) hi) _ (hx i)
        rw [List.prod_eq_zero (List.mem_ofFn.mpr ⟨i, by rw [hxi, map_zero]⟩)]
        exact zero_mem _
      · push Not at hex
        have hsum : (n + 1 : ℤ) ≤ ∑ i : Fin (n + 1), d i := by
          simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ Int.add_one_le_iff.mpr (hex i)
        omega
  · rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact SetLike.GradedOne.one_mem (A := signedSymPiece G)

/-- Every homogeneous element of nonzero cohomological degree `q ≠ 0` has vanishing augmentation. -/
theorem augmentation_eq_zero_of_mem_signedSymPiece_ne_zero {G : InternalGrading R V ℤ} {q : ℤ}
    (hq : q ≠ 0) {a : SignedSym G} (ha : a ∈ signedSymPiece G q) : augmentation G a = 0 := by
  rw [signedSymPiece_eq_span] at ha
  refine Submodule.span_induction ?_ (map_zero _)
    (fun x y _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun r x _ hx ↦ by rw [map_smul, hx, smul_zero]) ha
  rintro _ ⟨n, d, _, _, hd, rfl⟩
  cases n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty] at hd
    exact (hq hd.symm).elim
  | succ _ => simp [List.ofFn_succ]

/-- Every homogeneous element of strictly positive cohomological degree `0 < q` lies in the kernel
of `augmentation G`. -/
theorem augmentation_eq_zero_of_mem_signedSymPiece_pos {G : InternalGrading R V ℤ} {q : ℤ}
    (hq : 0 < q) {a : SignedSym G} (ha : a ∈ signedSymPiece G q) : augmentation G a = 0 :=
  augmentation_eq_zero_of_mem_signedSymPiece_ne_zero (ne_of_gt hq) ha

/-- When `G` is concentrated in positive degrees, any degree-`+1` homogeneous linear map
`δ : V →ₗ[R] SignedSym G` automatically lands in `ker (augmentation G)` on every `v : V`. -/
theorem augmentation_apply_eq_zero_of_isHomogeneous_one {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1) (v : V) :
    augmentation G (δ v) = 0 := by
  induction v using DirectSum.Decomposition.inductionOn G.piece with
  | zero => simp
  | @homogeneous p v =>
    by_cases hp : p ≤ 0
    · have hv0 : (v : V) = 0 := (Submodule.eq_bot_iff _).mp (hpos p hp) _ v.2
      simp [hv0]
    · exact augmentation_eq_zero_of_mem_signedSymPiece_pos (by omega) (hδ.map_mem v.2)
  | add x y hx hy => simp [map_add, hx, hy]

/-- For an arbitrary `ℤ`-grading `G` and degree-`+1` homogeneous map `δ`, the odd derivation
`liftDerivation δ hδ (uzpow_one (-1))` annihilates `augmentation G` globally iff `δ` does on
generators. -/
theorem forall_augmentation_liftDerivation_eq_zero_iff {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1) :
    (∀ a : SignedSym G, augmentation G (liftDerivation δ hδ (uzpow_one (-1)) a) = 0) ↔
      ∀ v : V, augmentation G (δ v) = 0 := by
  refine ⟨fun h v ↦ by simpa using h (generator G v), fun h a ↦ ?_⟩
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | @homogeneous p a =>
    refine (homogeneous_induction G
      (P := fun p a ↦ a ∈ signedSymPiece G p ∧
        augmentation G (liftDerivation δ hδ (uzpow_one (-1)) a) = 0)
      ⟨SetLike.GradedOne.one_mem, by simp⟩
      (fun p x hx ↦ ⟨generator_mem_signedSymPiece G hx, by simpa using h x⟩)
      (fun p q a b ha hb ↦ ⟨SetLike.mul_mem_graded ha.1 hb.1, by
        rw [liftDerivation_mul hδ (uzpow_one (-1)) ha.1, map_add, map_mul, ha.2, zero_mul,
          zero_add, Units.smul_def, map_zsmul, map_mul, hb.2, mul_zero, smul_zero]⟩)
      (fun p ↦ ⟨zero_mem _, by simp⟩)
      (fun p a b ha hb ↦ ⟨add_mem ha.1 hb.1, by simp [map_add, ha.2, hb.2]⟩)
      (fun p r a ha ↦ ⟨Submodule.smul_mem _ r ha.1, by simp [map_smul, ha.2]⟩)
      a.2).2
  | add x y hx hy => simp [map_add, hx, hy]

/-- When `G` is concentrated in positive degrees, `augmentation G` upgrades canonically to a
differential graded algebra augmentation `DGAlgAugmentation hDG`. -/
noncomputable def dgAlgAugmentationOfPosGrading {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) {δ : V →ₗ[R] SignedSym G}
    {hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1}
    (hDG : IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1)))) :
    DGAlgAugmentation hDG where
  toGradedAlgHom :=
    { toAlgHom := augmentation G
      map_mem := fun {p a} ha ↦ by
        rw [mem_trivialGrading_iff]
        by_cases hp : p = 0
        · exact Or.inl hp
        · refine Or.inr ?_
          rcases lt_or_gt_of_ne hp with hlt | hgt
          · have ha0 : a = 0 :=
              (Submodule.eq_bot_iff _).mp (signedSymPiece_eq_bot_of_neg hpos hlt) _ ha
            simp [ha0]
          · exact augmentation_eq_zero_of_mem_signedSymPiece_pos hgt ha }
  map_d' a := by
    simpa using ((forall_augmentation_liftDerivation_eq_zero_iff hδ).2
      (augmentation_apply_eq_zero_of_isHomogeneous_one hpos hδ) a).symm

/-- Evaluation of `dgAlgAugmentationOfPosGrading hpos hDG` agrees with `augmentation G`. -/
@[simp]
theorem dgAlgAugmentationOfPosGrading_apply {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) {δ : V →ₗ[R] SignedSym G}
    {hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1}
    (hDG : IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1))))
    (a : SignedSym G) :
    dgAlgAugmentationOfPosGrading hpos hDG a = augmentation G a := (rfl)

/-- The underlying `R`-algebra homomorphism of `dgAlgAugmentationOfPosGrading hpos hDG` is
`augmentation G`. -/
@[simp]
theorem dgAlgAugmentationOfPosGrading_toAlgHom {G : InternalGrading R V ℤ}
    (hpos : ∀ p ≤ 0, G.piece p = ⊥) {δ : V →ₗ[R] SignedSym G}
    {hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1}
    (hDG : IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1)))) :
    (dgAlgAugmentationOfPosGrading hpos hDG).toGradedAlgHom.toAlgHom = augmentation G := (rfl)

/-- **Minimal Coboundary Decomposability**: if `δ` is minimal and homogeneous of degree `+1`, then
for every `a : SignedSym G`, `liftDerivation δ hδ (uzpow_one (-1)) a` lies in
`decomposableSubmodule G`. -/
theorem liftDerivation_mem_decomposableSubmodule {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1)
    (hmin : IsMinimalDifferential G δ) (a : SignedSym G) :
    liftDerivation δ hδ (uzpow_one (-1)) a ∈ decomposableSubmodule G := by
  have haug_all : ∀ b : SignedSym G,
      augmentation G (liftDerivation δ hδ (uzpow_one (-1)) b) = 0 :=
    (forall_augmentation_liftDerivation_eq_zero_iff hδ).2 fun v ↦ (hmin v).1
  have hhom_len : ∀ n : ℕ, ∀ b ∈ lengthPiece G n,
      liftDerivation δ hδ (uzpow_one (-1)) b ∈ decomposableSubmodule G := by
    intro n b hb
    refine (length_induction G
      (P := fun n b ↦ b ∈ lengthPiece G n ∧
        liftDerivation δ hδ (uzpow_one (-1)) b ∈ decomposableSubmodule G)
      (fun r ↦ ⟨by rw [lengthPiece_zero, Submodule.mem_one]; exact ⟨r, rfl⟩, by simp⟩)
      (fun n x y hx hy ↦ ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩)
      (fun m x c hc ↦ ⟨by
        simpa only [add_comm 1 m] using SetLike.mul_mem_graded (generator_mem_lengthPiece G x) hc.1,
        ?_⟩) hb).2
    by_cases hm : m = 0
    · subst hm
      have hc0 := algebraMap_augmentation_of_mem_lengthPiece_zero G hc.1
      rw [← hc0, ← Algebra.commutes (augmentation G c) (generator G x),
        ← Algebra.smul_def, map_smul, liftDerivation_generator]
      exact Submodule.smul_mem _ _
        ((isMinimalDifferential_iff_decomposableSubmodule G δ).1 hmin x)
    · induction x using DirectSum.Decomposition.inductionOn G.piece with
      | zero => simp
      | @homogeneous p x =>
        rw [liftDerivation_mul hδ (uzpow_one (-1)) (generator_mem_signedSymPiece G x.2),
          liftDerivation_generator]
        refine add_mem (mul_mem_decomposableSubmodule_right G
          ((isMinimalDifferential_iff_decomposableSubmodule G δ).1 hmin x) c) ?_
        rw [Units.smul_def]
        exact zsmul_mem (mul_mem_decomposableSubmodule_of_augmentation_eq_zero G
          (augmentation_generator G _) (haug_all c)) _
      | add x y hx hy => rw [map_add, add_mul, map_add]; exact add_mem hx hy
  induction a using DirectSum.Decomposition.inductionOn (lengthPiece G) with
  | zero => simp
  | homogeneous a => exact hhom_len _ a a.2
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

/-- Under a minimal differential, every coboundary has vanishing augmentation. -/
theorem augmentation_liftDerivation_eq_zero {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1)
    (hmin : IsMinimalDifferential G δ) (a : SignedSym G) :
    augmentation G (liftDerivation δ hδ (uzpow_one (-1)) a) = 0 :=
  ((mem_decomposableSubmodule_iff G).1 (liftDerivation_mem_decomposableSubmodule hδ hmin a)).1

/-- Under a minimal differential, every coboundary has vanishing length-one word projection. -/
theorem decompose_lengthPiece_one_liftDerivation {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1)
    (hmin : IsMinimalDifferential G δ) (a : SignedSym G) :
    (DirectSum.decompose (lengthPiece G)
      (liftDerivation δ hδ (uzpow_one (-1)) a) 1 : SignedSym G) = 0 :=
  ((mem_decomposableSubmodule_iff_decompose G).1
    (liftDerivation_mem_decomposableSubmodule hδ hmin a)).2

/-- Under a minimal differential, `linearRetract G` annihilates every coboundary. -/
theorem linearRetract_liftDerivation {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1)
    (hmin : IsMinimalDifferential G δ) (a : SignedSym G) :
    linearRetract G (liftDerivation δ hδ (uzpow_one (-1)) a) = 0 :=
  ((mem_decomposableSubmodule_iff G).1 (liftDerivation_mem_decomposableSubmodule hδ hmin a)).2

/-- **Linear Cocycle Injection**: under a minimal differential `δ`, the cohomology class of a
closed generator `v ∈ ker δ` vanishes in `hDG.Cohomology` if and only if `v = 0`. -/
theorem quotientMk_generator_eq_zero_iff {G : InternalGrading R V ℤ}
    {δ : V →ₗ[R] SignedSym G}
    {hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1}
    (hDG : IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1))))
    (hmin : IsMinimalDifferential G δ) {v : V} (hv : δ v = 0) :
    Ideal.Quotient.mk hDG.boundaries.asIdeal
      ⟨generator G v, hDG.mem_cycles.mpr (by simp [hv])⟩ = 0 ↔ v = 0 := by
  rw [hDG.quotientMk_eq_zero_iff, hDG.mem_boundaries]
  refine ⟨fun ⟨a, ha⟩ ↦ ?_, fun hv0 ↦ ⟨0, by simp [hv0]⟩⟩
  have hlr := linearRetract_liftDerivation hδ hmin a
  rw [ha, linearRetract_generator] at hlr
  exact hlr

/-- Under the zero differential, a generator's cohomology class vanishes iff `v = 0`. -/
theorem quotientMk_generator_zeroDifferential_eq_zero_iff (G : InternalGrading R V ℤ) (v : V) :
    Ideal.Quotient.mk (isDGAlgebra_zero (signedSymPiece G)).boundaries.asIdeal
      ⟨generator G v, (isDGAlgebra_zero (signedSymPiece G)).mem_cycles.mpr rfl⟩ = 0 ↔ v = 0 := by
  rw [← algEquivCohomologyOfZero_apply, map_eq_zero_iff _ (algEquivCohomologyOfZero _).injective,
    generator_eq_zero_iff]
end LinearRetract

/-! ### Two-stage (pure) Sullivan differentials -/
section TwoStage

variable {R V_ev V_odd : Type*} [CommRing R]
  [AddCommGroup V_ev] [Module R V_ev] [AddCommGroup V_odd] [Module R V_odd]

/-- A generator assignment `δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)` is *two-stage* if
it vanishes on `V_ev` and maps `V_odd` into the subalgebra `inl G_ev G_odd` generated by `V_ev`. -/
def IsTwoStageDifferential (G_ev : InternalGrading R V_ev ℤ) (G_odd : InternalGrading R V_odd ℤ)
    (δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)) : Prop :=
  (∀ x : V_ev, δ (x, 0) = 0) ∧
    (∀ y : V_odd, ∃ u : SignedSym G_ev, δ (0, y) = inl G_ev G_odd u)

/-- Explicit definition of `TauCeti.SignedSym.IsTwoStageDifferential`. -/
theorem isTwoStageDifferential_def (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ)
    (δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)) :
    IsTwoStageDifferential G_ev G_odd δ =
      ((∀ x : V_ev, δ (x, 0) = 0) ∧
        (∀ y : V_odd, ∃ u : SignedSym G_ev, δ (0, y) = inl G_ev G_odd u)) := (rfl)

/-- Definitional equivalence characterizing `IsTwoStageDifferential G_ev G_odd δ`. -/
@[simp, grind =]
theorem isTwoStageDifferential_iff (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ)
    (δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)) :
    IsTwoStageDifferential G_ev G_odd δ ↔
      (∀ x : V_ev, δ (x, 0) = 0) ∧
        (∀ y : V_odd, ∃ u : SignedSym G_ev, δ (0, y) = inl G_ev G_odd u) := Iff.rfl

/-- Under a two-stage degree-`+1` assignment `δ`, `liftDerivation δ hδ (uzpow_one (-1))` annihilates
the left-factor subalgebra `inl G_ev G_odd u`. -/
theorem liftDerivation_inl_eq_zero {G_ev : InternalGrading R V_ev ℤ}
    {G_odd : InternalGrading R V_odd ℤ}
    {δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)}
    (hδ : LinearMap.IsHomogeneous δ (G_ev.prod G_odd).piece (signedSymPiece (G_ev.prod G_odd)) 1)
    (h2 : IsTwoStageDifferential G_ev G_odd δ) (u : SignedSym G_ev) :
    liftDerivation δ hδ (uzpow_one (-1)) (inl G_ev G_odd u) = 0 := by
  induction u using DirectSum.Decomposition.inductionOn (signedSymPiece G_ev) with
  | zero => simp
  | @homogeneous p u =>
    refine (homogeneous_induction G_ev
      (P := fun p u ↦ u ∈ signedSymPiece G_ev p ∧
        liftDerivation δ hδ (uzpow_one (-1)) (inl G_ev G_odd u) = 0)
      ⟨SetLike.GradedOne.one_mem, by simp⟩
      (fun p x hx ↦ ⟨generator_mem_signedSymPiece G_ev hx, by simp [h2.1 x]⟩)
      (fun p q a b ha hb ↦ ⟨SetLike.mul_mem_graded ha.1 hb.1, by
        have hmem : inl G_ev G_odd a ∈ signedSymPiece (G_ev.prod G_odd) p :=
          (inl G_ev G_odd).map_mem ha.1
        rw [map_mul, liftDerivation_mul hδ (uzpow_one (-1)) hmem, ha.2, hb.2, zero_mul, mul_zero,
          Units.smul_def, zsmul_zero, add_zero]⟩)
      (fun p ↦ ⟨zero_mem _, by simp⟩)
      (fun p a b ha hb ↦ ⟨add_mem ha.1 hb.1, by simp [map_add, ha.2, hb.2]⟩)
      (fun p r a ha ↦ ⟨Submodule.smul_mem _ r ha.1, by simp [map_smul, ha.2]⟩)
      u.2).2
  | add a b ha hb => simp [map_add, ha, hb]

/-- **Automatic `d² = 0` for Two-Stage Differentials**: every degree-`+1` homogeneous two-stage
generator assignment automatically induces a differential graded algebra structure. -/
theorem isDGAlgebra_of_isTwoStageDifferential {G_ev : InternalGrading R V_ev ℤ}
    {G_odd : InternalGrading R V_odd ℤ}
    {δ : V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd)}
    (hδ : LinearMap.IsHomogeneous δ (G_ev.prod G_odd).piece (signedSymPiece (G_ev.prod G_odd)) 1)
    (h2 : IsTwoStageDifferential G_ev G_odd δ) :
    IsDGAlgebra (signedSymPiece (G_ev.prod G_odd)) (liftDerivation δ hδ (uzpow_one (-1))) := by
  rw [isDGAlgebra_liftDerivation_iff]
  rintro ⟨x, y⟩
  have hxy : (x, y) = (x, (0 : V_odd)) + (0, y) := by simp
  obtain ⟨u, hu⟩ := h2.2 y
  rw [hxy, map_add, h2.1 x, zero_add, hu, liftDerivation_inl_eq_zero hδ h2 u]

/-- The canonical two-stage generator assignment `(x, y) ↦ inl G_ev G_odd (δ_odd y)` constructed
from `δ_odd : V_odd →ₗ[R] SignedSym G_ev`. -/
noncomputable def twoStageDifferential (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ) (δ_odd : V_odd →ₗ[R] SignedSym G_ev) :
    V_ev × V_odd →ₗ[R] SignedSym (G_ev.prod G_odd) :=
  (inl G_ev G_odd).toAlgHom.toLinearMap.comp (δ_odd.comp (LinearMap.snd R V_ev V_odd))

/-- Explicit definition of `TauCeti.SignedSym.twoStageDifferential`. -/
theorem twoStageDifferential_def (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ) (δ_odd : V_odd →ₗ[R] SignedSym G_ev) :
    twoStageDifferential G_ev G_odd δ_odd =
      (inl G_ev G_odd).toAlgHom.toLinearMap.comp (δ_odd.comp (LinearMap.snd R V_ev V_odd)) :=
  (rfl)

/-- Evaluation of `twoStageDifferential G_ev G_odd δ_odd` on `z : V_ev × V_odd`. -/
@[simp, grind =]
theorem twoStageDifferential_apply (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ) (δ_odd : V_odd →ₗ[R] SignedSym G_ev) (z : V_ev × V_odd) :
    twoStageDifferential G_ev G_odd δ_odd z = inl G_ev G_odd (δ_odd z.2) := (rfl)

/-- If `δ_odd` is homogeneous of degree `+1`, then `twoStageDifferential G_ev G_odd δ_odd` is
homogeneous of degree `+1`. -/
theorem isHomogeneous_twoStageDifferential {G_ev : InternalGrading R V_ev ℤ}
    {G_odd : InternalGrading R V_odd ℤ} {δ_odd : V_odd →ₗ[R] SignedSym G_ev}
    (hδ : LinearMap.IsHomogeneous δ_odd G_odd.piece (signedSymPiece G_ev) 1) :
    LinearMap.IsHomogeneous (twoStageDifferential G_ev G_odd δ_odd)
      (G_ev.prod G_odd).piece (signedSymPiece (G_ev.prod G_odd)) 1 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact (inl G_ev G_odd).map_mem (hδ.map_mem hz.2)

/-- `twoStageDifferential G_ev G_odd δ_odd` satisfies `IsTwoStageDifferential`. -/
theorem isTwoStageDifferential_twoStageDifferential (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ) (δ_odd : V_odd →ₗ[R] SignedSym G_ev) :
    IsTwoStageDifferential G_ev G_odd (twoStageDifferential G_ev G_odd δ_odd) :=
  ⟨fun _ ↦ by simp, fun y ↦ ⟨δ_odd y, rfl⟩⟩

/-- `twoStageDifferential G_ev G_odd δ_odd` automatically induces an `IsDGAlgebra` structure. -/
theorem isDGAlgebra_twoStageDifferential {G_ev : InternalGrading R V_ev ℤ}
    {G_odd : InternalGrading R V_odd ℤ} {δ_odd : V_odd →ₗ[R] SignedSym G_ev}
    (hδ : LinearMap.IsHomogeneous δ_odd G_odd.piece (signedSymPiece G_ev) 1) :
    IsDGAlgebra (signedSymPiece (G_ev.prod G_odd))
      (liftDerivation (twoStageDifferential G_ev G_odd δ_odd)
        (isHomogeneous_twoStageDifferential hδ) (uzpow_one (-1))) :=
  isDGAlgebra_of_isTwoStageDifferential (isHomogeneous_twoStageDifferential hδ)
    (isTwoStageDifferential_twoStageDifferential G_ev G_odd δ_odd)

/-- `twoStageDifferential G_ev G_odd δ_odd` is minimal iff `δ_odd y` has vanishing augmentation and
vanishing length-one word projection in `SignedSym G_ev` for every `y : V_odd`. -/
theorem isMinimalDifferential_twoStageDifferential_iff (G_ev : InternalGrading R V_ev ℤ)
    (G_odd : InternalGrading R V_odd ℤ) (δ_odd : V_odd →ₗ[R] SignedSym G_ev) :
    IsMinimalDifferential (G_ev.prod G_odd) (twoStageDifferential G_ev G_odd δ_odd) ↔
      ∀ y : V_odd, augmentation G_ev (δ_odd y) = 0 ∧
        (DirectSum.decompose (lengthPiece G_ev) (δ_odd y) 1 : SignedSym G_ev) = 0 := by
  simp only [isMinimalDifferential_iff_linearRetract, twoStageDifferential_apply,
    augmentation_inl, linearRetract_inl, Prod.mk_eq_zero, and_true,
    decompose_lengthPiece_one, generator_eq_zero_iff]
  exact ⟨fun h y ↦ h (0, y), fun h z ↦ h z.2⟩
end TwoStage

end TauCeti.SignedSym

namespace PaperLib.AlgebraicTopology.RationalHomotopy

open TauCeti TauCeti.SignedSym

/-! ### Product differentials and Koszul graded tensor product compatibility -/

section ProdDifferential

variable {R V₁ V₂ : Type*} [CommRing R]
  [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]

/-- The product generator assignment `(v₁, v₂) ↦ inl G₁ G₂ (δ₁ v₁) + inr G₁ G₂ (δ₂ v₂)`. -/
noncomputable def prodDifferential (G₁ : InternalGrading R V₁ ℤ) (G₂ : InternalGrading R V₂ ℤ)
    (δ₁ : V₁ →ₗ[R] SignedSym G₁) (δ₂ : V₂ →ₗ[R] SignedSym G₂) :
    V₁ × V₂ →ₗ[R] SignedSym (G₁.prod G₂) :=
  LinearMap.coprod
    ((inl G₁ G₂).toAlgHom.toLinearMap.comp δ₁)
    ((inr G₁ G₂).toAlgHom.toLinearMap.comp δ₂)

/-- Explicit definition of `PaperLib.AlgebraicTopology.RationalHomotopy.prodDifferential`. -/
theorem prodDifferential_def (G₁ : InternalGrading R V₁ ℤ) (G₂ : InternalGrading R V₂ ℤ)
    (δ₁ : V₁ →ₗ[R] SignedSym G₁) (δ₂ : V₂ →ₗ[R] SignedSym G₂) :
    prodDifferential G₁ G₂ δ₁ δ₂ =
      LinearMap.coprod
        ((inl G₁ G₂).toAlgHom.toLinearMap.comp δ₁)
        ((inr G₁ G₂).toAlgHom.toLinearMap.comp δ₂) := (rfl)

/-- Evaluation of `prodDifferential G₁ G₂ δ₁ δ₂` on `z : V₁ × V₂`. -/
@[simp, grind =]
theorem prodDifferential_apply (G₁ : InternalGrading R V₁ ℤ) (G₂ : InternalGrading R V₂ ℤ)
    (δ₁ : V₁ →ₗ[R] SignedSym G₁) (δ₂ : V₂ →ₗ[R] SignedSym G₂) (z : V₁ × V₂) :
    prodDifferential G₁ G₂ δ₁ δ₂ z = inl G₁ G₂ (δ₁ z.1) + inr G₁ G₂ (δ₂ z.2) := (rfl)

/-- If `δ₁` and `δ₂` are homogeneous of degree `+1`, so is `prodDifferential G₁ G₂ δ₁ δ₂`. -/
theorem isHomogeneous_prodDifferential {G₁ : InternalGrading R V₁ ℤ} {G₂ : InternalGrading R V₂ ℤ}
    {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1) :
    LinearMap.IsHomogeneous (prodDifferential G₁ G₂ δ₁ δ₂)
      (G₁.prod G₂).piece (signedSymPiece (G₁.prod G₂)) 1 :=
  LinearMap.isHomogeneous_def.2 fun _ _ hz ↦ by
    rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
    exact add_mem ((inl G₁ G₂).map_mem (hδ₁.map_mem hz.1))
      ((inr G₁ G₂).map_mem (hδ₂.map_mem hz.2))

private theorem liftDerivation_comm_gradedAlgHom {G : InternalGrading R V₁ ℤ}
    {H : InternalGrading R V₂ ℤ} {δG : V₁ →ₗ[R] SignedSym G} {δH : V₂ →ₗ[R] SignedSym H}
    (hδG : LinearMap.IsHomogeneous δG G.piece (signedSymPiece G) 1)
    (hδH : LinearMap.IsHomogeneous δH H.piece (signedSymPiece H) 1)
    (φ : signedSymPiece G →ₐᵍ[R] signedSymPiece H)
    (hgen : ∀ x : V₁, liftDerivation δH hδH (uzpow_one (-1)) (φ (generator G x)) = φ (δG x))
    (a : SignedSym G) :
    liftDerivation δH hδH (uzpow_one (-1)) (φ a) =
      φ (liftDerivation δG hδG (uzpow_one (-1)) a) := by
  induction a using DirectSum.Decomposition.inductionOn (signedSymPiece G) with
  | zero => simp
  | @homogeneous p a =>
    refine (homogeneous_induction G
      (P := fun p a ↦ a ∈ signedSymPiece G p ∧
        liftDerivation δH hδH (uzpow_one (-1)) (φ a) =
          φ (liftDerivation δG hδG (uzpow_one (-1)) a))
      ⟨SetLike.GradedOne.one_mem, by simp⟩
      (fun p x hx ↦ ⟨generator_mem_signedSymPiece G hx, by simpa using hgen x⟩)
      (fun p q a b ha hb ↦ ⟨SetLike.mul_mem_graded ha.1 hb.1, by
        have hmem : φ a ∈ signedSymPiece H p := φ.map_mem ha.1
        rw [map_mul, liftDerivation_mul hδH (uzpow_one (-1)) hmem,
          liftDerivation_mul hδG (uzpow_one (-1)) ha.1,
          map_add, map_mul, Units.smul_def, Units.smul_def, map_zsmul, map_mul, ha.2, hb.2]⟩)
      (fun p ↦ ⟨zero_mem _, by simp⟩)
      (fun p a b ha hb ↦ ⟨add_mem ha.1 hb.1, by simp [map_add, ha.2, hb.2]⟩)
      (fun p r a ha ↦ ⟨Submodule.smul_mem _ r ha.1, by simp [map_smul, ha.2]⟩)
      a.2).2
  | add x y hx hy => simp [map_add, hx, hy]

/-- The lifted product differential commutes with the left inclusion `inl G₁ G₂`. -/
@[simp]
theorem liftDerivation_prodDifferential_inl {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1) (a : SignedSym G₁) :
    liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) (isHomogeneous_prodDifferential hδ₁ hδ₂)
      (uzpow_one (-1)) (inl G₁ G₂ a) = inl G₁ G₂ (liftDerivation δ₁ hδ₁ (uzpow_one (-1)) a) :=
  liftDerivation_comm_gradedAlgHom hδ₁ (isHomogeneous_prodDifferential hδ₁ hδ₂) (inl G₁ G₂)
    (fun _ ↦ by simp) a

/-- The lifted product differential commutes with the right inclusion `inr G₁ G₂`. -/
@[simp]
theorem liftDerivation_prodDifferential_inr {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1) (b : SignedSym G₂) :
    liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) (isHomogeneous_prodDifferential hδ₁ hδ₂)
      (uzpow_one (-1)) (inr G₁ G₂ b) = inr G₁ G₂ (liftDerivation δ₂ hδ₂ (uzpow_one (-1)) b) :=
  liftDerivation_comm_gradedAlgHom hδ₂ (isHomogeneous_prodDifferential hδ₁ hδ₂) (inr G₁ G₂)
    (fun _ ↦ by simp) b

/-- `toProd G₁ G₂` intertwines `dgTensorDifferential` with
`liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂)`. -/
theorem liftDerivation_prodDifferential_toProd {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1)
    (x : signedSymPiece G₁ ᵍ⊗[R] signedSymPiece G₂) :
    liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) (isHomogeneous_prodDifferential hδ₁ hδ₂)
      (uzpow_one (-1)) (toProd G₁ G₂ x) =
      toProd G₁ G₂ (dgTensorDifferential (signedSymPiece G₁) (signedSymPiece G₂)
        (liftDerivation δ₁ hδ₁ (uzpow_one (-1))) (liftDerivation δ₂ hδ₂ (uzpow_one (-1))) x) := by
  let hδP := isHomogeneous_prodDifferential hδ₁ hδ₂
  have key : liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) hδP (uzpow_one (-1)) ∘ₗ
        (toProd G₁ G₂).toAlgHom.toLinearMap =
      (toProd G₁ G₂).toAlgHom.toLinearMap ∘ₗ
        dgTensorDifferential (signedSymPiece G₁) (signedSymPiece G₂)
          (liftDerivation δ₁ hδ₁ (uzpow_one (-1))) (liftDerivation δ₂ hδ₂ (uzpow_one (-1))) := by
    refine gradedTensor_linearMap_ext (signedSymPiece G₁) (signedSymPiece G₂)
      fun p _ a ha b _ ↦ ?_
    have hmem : inl G₁ G₂ a ∈ signedSymPiece (G₁.prod G₂) p := (inl G₁ G₂).map_mem ha
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, GradedAlgHom.coe_toAlgHom,
      dgTensorDifferential_tmul_of_mem ha, map_add, Units.smul_def, map_zsmul,
      toProd_apply, prodEquiv_symm_tmul]
    rw [liftDerivation_mul hδP (uzpow_one (-1)) hmem, liftDerivation_prodDifferential_inl hδ₁ hδ₂,
      liftDerivation_prodDifferential_inr hδ₁ hδ₂, Units.smul_def, Int.negOnePow_def]
  exact LinearMap.congr_fun key x

/-- `ofProd G₁ G₂` intertwines `liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂)` with
`dgTensorDifferential`. -/
theorem dgTensorDifferential_ofProd {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1)
    (a : SignedSym (G₁.prod G₂)) :
    dgTensorDifferential (signedSymPiece G₁) (signedSymPiece G₂)
      (liftDerivation δ₁ hδ₁ (uzpow_one (-1))) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))
      (ofProd G₁ G₂ a) =
      ofProd G₁ G₂ (liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂)
        (isHomogeneous_prodDifferential hδ₁ hδ₂) (uzpow_one (-1)) a) := by
  apply (prodEquiv G₁ G₂).symm.injective
  rw [← toProd_apply, ← toProd_apply, ← liftDerivation_prodDifferential_toProd hδ₁ hδ₂]
  simp only [toProd_apply, ofProd_apply, AlgEquiv.symm_apply_apply]

/-- `prodDifferential G₁ G₂ δ₁ δ₂` induces `IsDGAlgebra` iff both `δ₁` and `δ₂` do. -/
theorem isDGAlgebra_prodDifferential_iff {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    (hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1)
    (hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1) :
    IsDGAlgebra (signedSymPiece (G₁.prod G₂))
      (liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) (isHomogeneous_prodDifferential hδ₁ hδ₂)
        (uzpow_one (-1))) ↔
      IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))) ∧
        IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1))) := by
  refine ⟨fun hDG ↦ ?_, fun ⟨hDG₁, hDG₂⟩ ↦ ?_⟩
  · rw [isDGAlgebra_liftDerivation_iff hδ₁, isDGAlgebra_liftDerivation_iff hδ₂]
    refine ⟨fun v₁ ↦ ?_, fun v₂ ↦ ?_⟩
    · have hsq := hDG.sq_zero (generator (G₁.prod G₂) (v₁, 0))
      rw [liftDerivation_generator, prodDifferential_apply, map_zero, map_zero, add_zero,
        liftDerivation_prodDifferential_inl hδ₁ hδ₂] at hsq
      exact inl_injective G₁ G₂ (hsq.trans (map_zero (inl G₁ G₂)).symm)
    · have hsq := hDG.sq_zero (generator (G₁.prod G₂) (0, v₂))
      rw [liftDerivation_generator, prodDifferential_apply, map_zero, map_zero, zero_add,
        liftDerivation_prodDifferential_inr hδ₁ hδ₂] at hsq
      exact inr_injective G₁ G₂ (hsq.trans (map_zero (inr G₁ G₂)).symm)
  · rw [isDGAlgebra_liftDerivation_iff]
    rintro ⟨v₁, v₂⟩
    rw [prodDifferential_apply, map_add, liftDerivation_prodDifferential_inl hδ₁ hδ₂,
      liftDerivation_prodDifferential_inr hδ₁ hδ₂,
      (isDGAlgebra_liftDerivation_iff hδ₁).1 hDG₁ v₁,
      (isDGAlgebra_liftDerivation_iff hδ₂).1 hDG₂ v₂, map_zero, map_zero, add_zero]

/-- When `δ₁` and `δ₂` induce differential graded algebras, so does
`prodDifferential G₁ G₂ δ₁ δ₂`. -/
theorem isDGAlgebra_prodDifferential {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))) :
    IsDGAlgebra (signedSymPiece (G₁.prod G₂))
      (liftDerivation (prodDifferential G₁ G₂ δ₁ δ₂) (isHomogeneous_prodDifferential hδ₁ hδ₂)
        (uzpow_one (-1))) :=
  (isDGAlgebra_prodDifferential_iff hδ₁ hδ₂).2 ⟨hDG₁, hDG₂⟩

/-- `ofProd G₁ G₂` packaged as a morphism of differential graded algebras into the Koszul-signed
graded tensor product. -/
noncomputable def ofProdDGAlgHom {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))) :
    DGAlgHom (isDGAlgebra_prodDifferential hDG₁ hDG₂)
      (isDGAlgebra_gradedTensorGrading hDG₁ hDG₂) where
  toGradedAlgHom := ofProd G₁ G₂
  map_d' := dgTensorDifferential_ofProd hδ₁ hδ₂

/-- Evaluation of `ofProdDGAlgHom hDG₁ hDG₂` agrees with `ofProd G₁ G₂`. -/
@[simp]
theorem ofProdDGAlgHom_apply {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1))))
    (a : SignedSym (G₁.prod G₂)) : ofProdDGAlgHom hDG₁ hDG₂ a = ofProd G₁ G₂ a := (rfl)

/-- `toProd G₁ G₂` packaged as the inverse morphism of differential graded algebras out of the
Koszul-signed graded tensor product. -/
noncomputable def toProdDGAlgHom {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))) :
    DGAlgHom (isDGAlgebra_gradedTensorGrading hDG₁ hDG₂)
      (isDGAlgebra_prodDifferential hDG₁ hDG₂) where
  toGradedAlgHom := toProd G₁ G₂
  map_d' := liftDerivation_prodDifferential_toProd hδ₁ hδ₂

/-- Evaluation of `toProdDGAlgHom hDG₁ hDG₂` agrees with `toProd G₁ G₂`. -/
@[simp]
theorem toProdDGAlgHom_apply {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1))))
    (x : signedSymPiece G₁ ᵍ⊗[R] signedSymPiece G₂) :
    toProdDGAlgHom hDG₁ hDG₂ x = toProd G₁ G₂ x := (rfl)

/-- `toProdDGAlgHom` is a left inverse to `ofProdDGAlgHom`. -/
@[simp]
theorem toProdDGAlgHom_comp_ofProdDGAlgHom {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))) :
    (toProdDGAlgHom hDG₁ hDG₂).comp (ofProdDGAlgHom hDG₁ hDG₂) =
      DGAlgHom.id (isDGAlgebra_prodDifferential hDG₁ hDG₂) :=
  DGAlgHom.ext fun a ↦ by simp only [DGAlgHom.comp_apply, ofProdDGAlgHom_apply,
    toProdDGAlgHom_apply, toProd_apply, ofProd_apply, AlgEquiv.symm_apply_apply, DGAlgHom.id_apply]

/-- `ofProdDGAlgHom` is a left inverse to `toProdDGAlgHom`. -/
@[simp]
theorem ofProdDGAlgHom_comp_toProdDGAlgHom {G₁ : InternalGrading R V₁ ℤ}
    {G₂ : InternalGrading R V₂ ℤ} {δ₁ : V₁ →ₗ[R] SignedSym G₁} {δ₂ : V₂ →ₗ[R] SignedSym G₂}
    {hδ₁ : LinearMap.IsHomogeneous δ₁ G₁.piece (signedSymPiece G₁) 1}
    {hδ₂ : LinearMap.IsHomogeneous δ₂ G₂.piece (signedSymPiece G₂) 1}
    (hDG₁ : IsDGAlgebra (signedSymPiece G₁) (liftDerivation δ₁ hδ₁ (uzpow_one (-1))))
    (hDG₂ : IsDGAlgebra (signedSymPiece G₂) (liftDerivation δ₂ hδ₂ (uzpow_one (-1)))) :
    (ofProdDGAlgHom hDG₁ hDG₂).comp (toProdDGAlgHom hDG₁ hDG₂) =
      DGAlgHom.id (isDGAlgebra_gradedTensorGrading hDG₁ hDG₂) :=
  DGAlgHom.ext fun x ↦ by simp only [DGAlgHom.comp_apply, toProdDGAlgHom_apply,
    ofProdDGAlgHom_apply, toProd_apply, ofProd_apply, AlgEquiv.apply_symm_apply, DGAlgHom.id_apply]

/-- `prodDifferential G₁ G₂ δ₁ δ₂` is minimal if and only if both `δ₁` and `δ₂` are minimal. -/
theorem isMinimalDifferential_prodDifferential_iff (G₁ : InternalGrading R V₁ ℤ)
    (G₂ : InternalGrading R V₂ ℤ) (δ₁ : V₁ →ₗ[R] SignedSym G₁) (δ₂ : V₂ →ₗ[R] SignedSym G₂) :
    IsMinimalDifferential (G₁.prod G₂) (prodDifferential G₁ G₂ δ₁ δ₂) ↔
      IsMinimalDifferential G₁ δ₁ ∧ IsMinimalDifferential G₂ δ₂ := by
  simp only [isMinimalDifferential_iff_linearRetract, prodDifferential_apply, map_add,
    augmentation_inl, augmentation_inr, linearRetract_inl, linearRetract_inr, Prod.mk_add_mk,
    add_zero, zero_add, Prod.mk_eq_zero]
  refine ⟨fun h ↦ ⟨fun v₁ ↦ ?_, fun v₂ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ⟨v₁, v₂⟩ ↦ ?_⟩
  · have hv₁ := h (v₁, 0)
    simp only [map_zero, add_zero] at hv₁
    exact ⟨hv₁.1, hv₁.2.1⟩
  · have hv₂ := h (0, v₂)
    simp only [map_zero, zero_add] at hv₂
    exact ⟨hv₂.1, hv₂.2.2⟩
  · exact ⟨by simp [(h₁ v₁).1, (h₂ v₂).1], (h₁ v₁).2, (h₂ v₂).2⟩
end ProdDifferential

end PaperLib.AlgebraicTopology.RationalHomotopy

namespace TauCeti.SignedSym

/-! ### Non-vacuity and non-tautology witnesses over `ℤ` -/

section Witnesses

/-- Non-vacuity and non-tautology witness on nontrivial rank-2 free modules `(Fin 2 →₀ R)` over any
nontrivial commutative ring `R`: there exist both a nonzero minimal degree-`+1` differential and a
non-minimal degree-`+1` differential inducing differential graded algebra structures. -/
theorem exists_minimal_and_nonminimal_differential (R : Type*) [CommRing R] [Nontrivial R] :
    (∃ (G : InternalGrading R ((Fin 2 →₀ R) × (Fin 2 →₀ R)) ℤ)
        (δ : (Fin 2 →₀ R) × (Fin 2 →₀ R) →ₗ[R] SignedSym G)
        (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1),
      δ ≠ 0 ∧ IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1))) ∧
        IsMinimalDifferential G δ) ∧
    (∃ (G : InternalGrading R ((Fin 2 →₀ R) × (Fin 2 →₀ R)) ℤ)
        (δ : (Fin 2 →₀ R) × (Fin 2 →₀ R) →ₗ[R] SignedSym G)
        (hδ : LinearMap.IsHomogeneous δ G.piece (signedSymPiece G) 1),
      IsDGAlgebra (signedSymPiece G) (liftDerivation δ hδ (uzpow_one (-1))) ∧
        ¬ IsMinimalDifferential G δ) := by
  let Gev2 : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (2 : ℤ))
  let Godd3 : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (3 : ℤ))
  let Godd1 : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (1 : ℤ))
  let x0 : SignedSym Gev2 := generator Gev2 (Finsupp.single 0 1)
  let δmin : (Fin 2 →₀ R) →ₗ[R] SignedSym Gev2 :=
    (LinearMap.toSpanSingleton R (SignedSym Gev2) (x0 ^ 2)).comp (Finsupp.lapply 0)
  have hδmin : LinearMap.IsHomogeneous δmin Godd3.piece (signedSymPiece Gev2) 1 := by
    refine LinearMap.isHomogeneous_def.2 fun p c hc ↦ ?_
    change c 0 • x0 ^ 2 ∈ signedSymPiece Gev2 (p + 1)
    by_cases hc0 : c 0 = 0
    · simp [hc0]
    · have hp : (3 : ℤ) = p := (InternalGrading.mem_finsupp_piece_iff.1 hc) 0 hc0
      subst hp
      have hx0 : x0 ∈ signedSymPiece Gev2 2 :=
        generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece 0 1)
      have hsq : x0 ^ 2 ∈ signedSymPiece Gev2 (3 + 1) :=
        (rfl : (2 : ℤ) + 2 = 3 + 1) ▸ pow_two x0 ▸ SetLike.mul_mem_graded hx0 hx0
      exact Submodule.smul_mem _ _ hsq
  let δnon : (Fin 2 →₀ R) →ₗ[R] SignedSym Gev2 :=
    (LinearMap.toSpanSingleton R (SignedSym Gev2) x0).comp (Finsupp.lapply 0)
  have hδnon : LinearMap.IsHomogeneous δnon Godd1.piece (signedSymPiece Gev2) 1 := by
    refine LinearMap.isHomogeneous_def.2 fun p c hc ↦ ?_
    change c 0 • x0 ∈ signedSymPiece Gev2 (p + 1)
    by_cases hc0 : c 0 = 0
    · simp [hc0]
    · have hp : (1 : ℤ) = p := (InternalGrading.mem_finsupp_piece_iff.1 hc) 0 hc0
      subst hp
      exact Submodule.smul_mem _ _
        (generator_mem_signedSymPiece _ (InternalGrading.single_mem_finsupp_piece 0 1))
  refine ⟨⟨Gev2.prod Godd3, twoStageDifferential Gev2 Godd3 δmin,
    isHomogeneous_twoStageDifferential hδmin, ?_, isDGAlgebra_twoStageDifferential hδmin, ?_⟩,
    ⟨Gev2.prod Godd1, twoStageDifferential Gev2 Godd1 δnon,
    isHomogeneous_twoStageDifferential hδnon, isDGAlgebra_twoStageDifferential hδnon, ?_⟩⟩
  · intro hzero
    have happ := LinearMap.congr_fun hzero (0, Finsupp.single 0 1)
    rw [twoStageDifferential_apply, LinearMap.zero_apply] at happ
    have hδ1 : δmin (Finsupp.single 0 1) = x0 ^ 2 := by
      change (Finsupp.single (0 : Fin 2) (1 : R) 0) • x0 ^ 2 = x0 ^ 2
      simp
    rw [hδ1] at happ
    have hsq0 : x0 ^ 2 = 0 := inl_injective Gev2 Godd3 (happ.trans (map_zero (inl Gev2 Godd3)).symm)
    let f : (Fin 2 →₀ R) →ₗ[R] R := Finsupp.lapply 0
    have hf : ∀ (p q : ℤ) (x y : Fin 2 →₀ R), x ∈ Gev2.piece p → y ∈ Gev2.piece q →
        f x * f y = ((-1 : ℤˣ) ^ (p * q)) • (f y * f x) := by
      intro p q x y hx _
      by_cases hx0 : x = 0
      · simp [hx0]
      · obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx0
        have hp : (2 : ℤ) = p :=
          (InternalGrading.mem_finsupp_piece_iff.1 hx) i (Finsupp.mem_support_iff.mp hi)
        subst hp
        rw [uzpow_mul, show (-1 : ℤˣ) ^ (2 : ℤ) = 1 by decide, one_uzpow, one_smul, mul_comm]
    have heval := congrArg (lift Gev2 f hf) hsq0
    simp only [x0, map_pow, lift_generator, map_zero, f, Finsupp.lapply_apply,
      Finsupp.single_eq_same, one_pow] at heval
    exact one_ne_zero heval
  · rw [isMinimalDifferential_twoStageDifferential_iff]
    intro y
    rw [← mem_decomposableSubmodule_iff_decompose]
    exact Submodule.smul_mem _ (y 0)
      (pow_mem_decomposableSubmodule_of_augmentation_eq_zero _
        (augmentation_generator _ _) (le_refl 2))
  · rw [isMinimalDifferential_twoStageDifferential_iff]
    intro h
    have h0 := (h (Finsupp.single 0 1)).2
    have hδ1 : δnon (Finsupp.single 0 1) = x0 := by
      change (Finsupp.single (0 : Fin 2) (1 : R) 0) • x0 = x0
      simp
    rw [hδ1, decompose_lengthPiece_one, linearRetract_generator, generator_eq_zero_iff] at h0
    exact Finsupp.single_ne_zero.mpr one_ne_zero h0

/-- Negative witness for `IsTwoStageDifferential` on nontrivial rank-2 free modules `(Fin 2 →₀ R)`
over any nontrivial commutative ring `R`: there exists a nonzero homogeneous degree-`+1`
differential inducing an `IsDGAlgebra` structure that is not two-stage, since it sends a
left-factor generator in degree `2` to a nonzero right-factor generator in degree `3`. -/
theorem exists_not_isTwoStageDifferential (R : Type*) [CommRing R] [Nontrivial R] :
    ∃ (G_ev G_odd : InternalGrading R (Fin 2 →₀ R) ℤ)
      (δ : (Fin 2 →₀ R) × (Fin 2 →₀ R) →ₗ[R] SignedSym (G_ev.prod G_odd))
      (hδ : LinearMap.IsHomogeneous δ (G_ev.prod G_odd).piece
        (signedSymPiece (G_ev.prod G_odd)) 1),
      δ ≠ 0 ∧
        IsDGAlgebra (signedSymPiece (G_ev.prod G_odd))
          (liftDerivation δ hδ (uzpow_one (-1))) ∧
        ¬ IsTwoStageDifferential G_ev G_odd δ := by
  let Gev2 : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (2 : ℤ))
  let Godd3 : InternalGrading R (Fin 2 →₀ R) ℤ := InternalGrading.finsupp R (fun _ ↦ (3 : ℤ))
  let y0 : SignedSym (Gev2.prod Godd3) := generator (Gev2.prod Godd3) (0, Finsupp.single 0 1)
  let δ : (Fin 2 →₀ R) × (Fin 2 →₀ R) →ₗ[R] SignedSym (Gev2.prod Godd3) :=
    (LinearMap.toSpanSingleton R (SignedSym (Gev2.prod Godd3)) y0).comp
      ((Finsupp.lapply (0 : Fin 2)).comp (LinearMap.fst R (Fin 2 →₀ R) (Fin 2 →₀ R)))
  have hδ : LinearMap.IsHomogeneous δ (Gev2.prod Godd3).piece
      (signedSymPiece (Gev2.prod Godd3)) 1 := by
    refine LinearMap.isHomogeneous_def.2 fun p z hz ↦ ?_
    change z.1 0 • y0 ∈ signedSymPiece (Gev2.prod Godd3) (p + 1)
    by_cases hz0 : z.1 0 = 0
    · simp [hz0]
    · rw [InternalGrading.prod_piece, Submodule.mem_prod] at hz
      have hp : (2 : ℤ) = p := (InternalGrading.mem_finsupp_piece_iff.1 hz.1) 0 hz0
      subst hp
      have hy0 : y0 ∈ signedSymPiece (Gev2.prod Godd3) (2 + 1) := by
        refine generator_mem_signedSymPiece (Gev2.prod Godd3) ?_
        rw [InternalGrading.prod_piece, Submodule.mem_prod]
        exact ⟨zero_mem _, InternalGrading.single_mem_finsupp_piece 0 1⟩
      exact Submodule.smul_mem _ _ hy0
  have hδ_val : δ (Finsupp.single 0 1, 0) = y0 := by
    change (Finsupp.single (0 : Fin 2) (1 : R) 0) • y0 = y0
    simp
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    rw [generator_eq_zero_iff, Prod.mk_eq_zero] at h0
    exact Finsupp.single_ne_zero.mpr one_ne_zero h0.2
  refine ⟨Gev2, Godd3, δ, hδ, ?_, ?_, ?_⟩
  · intro hzero
    have happ := LinearMap.congr_fun hzero (Finsupp.single 0 1, 0)
    rw [hδ_val, LinearMap.zero_apply] at happ
    exact hy0_ne happ
  · rw [isDGAlgebra_liftDerivation_iff]
    rintro ⟨x, y⟩
    change liftDerivation δ hδ (uzpow_one (-1)) (x 0 • y0) = 0
    rw [map_smul, liftDerivation_generator]
    have h0 : δ (0, Finsupp.single 0 1) = 0 := by
      change ((0 : Fin 2 →₀ R) 0) • y0 = 0
      simp
    rw [h0, smul_zero]
  · intro htwo
    exact hy0_ne (hδ_val.symm.trans (htwo.1 (Finsupp.single 0 1)))
end Witnesses
end TauCeti.SignedSym
