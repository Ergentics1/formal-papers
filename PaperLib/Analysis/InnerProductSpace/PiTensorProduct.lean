module

public import PaperLib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.TensorProduct
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# Inner Product Space Structure on Finite Indexed Tensor Products

Given a scalar field `𝕜` satisfying `RCLike 𝕜`, a finite index type `ι`, and a family of `𝕜`-inner
product spaces `E : ι → Type*`, this module equips the indexed tensor product `⨂[𝕜] i, E i`
(`PiTensorProduct 𝕜 E`) with the canonical Hermitian/Euclidean inner product characterized on pure
tensors by

`⟪⨂ₜ[𝕜] i, x i, ⨂ₜ[𝕜] i, y i⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜`,

under standard Lean axioms. All typeclass instances and `simp` lemmas on upstream `Mathlib` types
are scoped (`open scoped PiTensorProduct` and `open scoped OrthonormalBasis`).

## Main declarations

* `PiTensorProduct.instInnerProductSpaceCore`, `PiTensorProduct.instNormedAddCommGroup`,
  `PiTensorProduct.instInnerProductSpace`: scoped core, normed group, and `𝕜`-inner product space
  instances on `⨂[𝕜] i, E i` for `[Fintype ι]`.
* `PiTensorProduct.inner_tprod`, `PaperLib.InnerProductSpace.PiTensorProduct.norm_tprod`,
  `PiTensorProduct.norm_tprod_eq_one`: multiplicativity of inner products and norms on pure
  tensors `⨂ₜ[𝕜] i, x i`.
* `PiTensorProduct.singleSlotInsertIsometry`, `PiTensorProduct.finTwoIsometry`,
  `PiTensorProduct.congrIsometry`: canonical linear isometric equivalences for single-slot
  extraction `E j ⊗[𝕜] (⨂[𝕜] i : ({j}ᶜ : Set ι), E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, E i`, binary `Fin 2` tensor
  products, and factorwise linear isometric equivalences.
* `PiTensorProduct.ext_inner_tprod`: inner-product extensionality against pure tensors.
* `PiTensorProduct.slotContract`, `PiTensorProduct.slotContract_tprod`,
  `PiTensorProduct.inner_slotContract`, `PiTensorProduct.inner_slotContract_restriction`,
  `PiTensorProduct.norm_slotContract_le`: partial contraction linear map
  `(⨂[𝕜] i, E i) →ₗ[𝕜] E j` contracting all slots `i ≠ j` against a complementary tuple,
  satisfying the adjoint pairing identity and Cauchy--Schwarz bound without requiring finite
  dimensionality of the factors.
* `Orthonormal.piTensorProduct`, `OrthonormalBasis.piTensorProduct`: induced orthonormal basis of
  `⨂[𝕜] i, E i` from factorwise finite orthonormal bases.
-/

public section

noncomputable section

open scoped InnerProductSpace TensorProduct

namespace PiTensorProduct

section InnerConstruction

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]

variable (𝕜) in
private def rightInnerMultilinear (x : ∀ i, E i) : ((i : ι) → E i) →ₘₗ[𝕜] 𝕜 :=
  (MultilinearMap.mkPiRing 𝕜 ι (1 : 𝕜)).compLinearMap fun i ↦ innerₛₗ 𝕜 (x i)

private lemma rightInnerMultilinear_apply (x y : ∀ i, E i) :
    rightInnerMultilinear 𝕜 x y = ∏ i, ⟪x i, y i⟫_𝕜 := by
  simp [rightInnerMultilinear, smul_eq_mul]

variable (𝕜) in
private def rightInnerLift (x : ∀ i, E i) : (⨂[𝕜] i, E i) →ₗ[𝕜] 𝕜 :=
  lift (rightInnerMultilinear 𝕜 x)

private lemma rightInnerLift_tprod (x y : ∀ i, E i) :
    rightInnerLift 𝕜 x (⨂ₜ[𝕜] i, y i) = ∏ i, ⟪x i, y i⟫_𝕜 := by
  simp [rightInnerLift, rightInnerMultilinear_apply]

private lemma rightInnerLift_update_add [DecidableEq ι] (x : ∀ i, E i) (j : ι) (u v : E j) :
    rightInnerLift 𝕜 (Function.update x j (u + v)) =
      rightInnerLift 𝕜 (Function.update x j u) + rightInnerLift 𝕜 (Function.update x j v) := by
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.add_apply, rightInnerLift_tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, inner_add_left]
  have h1 : (∏ i ∈ Finset.univ.erase j, ⟪Function.update x j (u + v) i, y i⟫_𝕜) =
      ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_𝕜 :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : (∏ i ∈ Finset.univ.erase j, ⟪Function.update x j u i, y i⟫_𝕜) =
      ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_𝕜 :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h3 : (∏ i ∈ Finset.univ.erase j, ⟪Function.update x j v i, y i⟫_𝕜) =
      ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_𝕜 :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, h3, add_mul]

private lemma rightInnerLift_update_smul [DecidableEq ι] (x : ∀ i, E i) (j : ι) (c : 𝕜) (u : E j) :
    rightInnerLift 𝕜 (Function.update x j (c • u)) =
      star c • rightInnerLift 𝕜 (Function.update x j u) := by
  apply PiTensorProduct.ext
  ext y
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.smul_apply, smul_eq_mul,
    rightInnerLift_tprod]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  simp only [Function.update_self, inner_smul_left]
  have h1 : (∏ i ∈ Finset.univ.erase j, ⟪Function.update x j (c • u) i, y i⟫_𝕜) =
      ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_𝕜 :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  have h2 : (∏ i ∈ Finset.univ.erase j, ⟪Function.update x j u i, y i⟫_𝕜) =
      ∏ i ∈ Finset.univ.erase j, ⟪x i, y i⟫_𝕜 :=
    Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, starRingEnd_apply]
  ring

private def leftConjMultilinear (Y : ⨂[𝕜] i, E i) : ((i : ι) → E i) →ₘₗ[𝕜] 𝕜 where
  toFun x := star (rightInnerLift 𝕜 x Y)
  map_update_add' x j u v := by
    rw [rightInnerLift_update_add, LinearMap.add_apply, star_add]
  map_update_smul' x j c u := by
    rw [rightInnerLift_update_smul, LinearMap.smul_apply, smul_eq_mul, star_mul', star_star]
    rfl

private def leftConjLift (Y : ⨂[𝕜] i, E i) : (⨂[𝕜] i, E i) →ₗ[𝕜] 𝕜 :=
  lift (leftConjMultilinear Y)

private lemma leftConjLift_tprod (Y : ⨂[𝕜] i, E i) (x : ∀ i, E i) :
    leftConjLift Y (⨂ₜ[𝕜] i, x i) = star (rightInnerLift 𝕜 x Y) := by
  simp [leftConjLift, leftConjMultilinear]

private lemma leftConjLift_add (Y₁ Y₂ : ⨂[𝕜] i, E i) :
    leftConjLift (Y₁ + Y₂) = leftConjLift Y₁ + leftConjLift Y₂ := by
  apply PiTensorProduct.ext
  ext x
  simp [leftConjLift_tprod, map_add]

private lemma leftConjLift_smul (c : 𝕜) (Y : ⨂[𝕜] i, E i) :
    leftConjLift (c • Y) = star c • leftConjLift Y := by
  apply PiTensorProduct.ext
  ext x
  simp [leftConjLift_tprod, smul_eq_mul, star_mul']

variable (𝕜) in
private def piInner (X Y : ⨂[𝕜] i, E i) : 𝕜 :=
  star (leftConjLift Y X)

private lemma piInner_tprod (x y : ∀ i, E i) :
    piInner 𝕜 (⨂ₜ[𝕜] i, x i) (⨂ₜ[𝕜] i, y i) = ∏ i, ⟪x i, y i⟫_𝕜 := by
  simp [piInner, leftConjLift_tprod, rightInnerLift_tprod]

private lemma piInner_add_left (X₁ X₂ Y : ⨂[𝕜] i, E i) :
    piInner 𝕜 (X₁ + X₂) Y = piInner 𝕜 X₁ Y + piInner 𝕜 X₂ Y := by
  simp [piInner, map_add]

private lemma piInner_smul_left (c : 𝕜) (X Y : ⨂[𝕜] i, E i) :
    piInner 𝕜 (c • X) Y = star c * piInner 𝕜 X Y := by
  simp [piInner, map_smul, smul_eq_mul, star_mul']

private lemma piInner_add_right (X Y₁ Y₂ : ⨂[𝕜] i, E i) :
    piInner 𝕜 X (Y₁ + Y₂) = piInner 𝕜 X Y₁ + piInner 𝕜 X Y₂ := by
  simp [piInner, leftConjLift_add]

private lemma piInner_smul_right (c : 𝕜) (X Y : ⨂[𝕜] i, E i) :
    piInner 𝕜 X (c • Y) = c * piInner 𝕜 X Y := by
  simp [piInner, leftConjLift_smul, smul_eq_mul, star_mul']

private lemma piInner_conj_symm (X Y : ⨂[𝕜] i, E i) :
    star (piInner 𝕜 Y X) = piInner 𝕜 X Y := by
  induction X using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    induction Y using PiTensorProduct.induction_on with
    | smul_tprod d y =>
      rw [piInner_smul_left, piInner_smul_right, piInner_smul_left, piInner_smul_right,
        piInner_tprod, piInner_tprod]
      have hprod : star (∏ i, ⟪y i, x i⟫_𝕜) = ∏ i, ⟪x i, y i⟫_𝕜 := by
        rw [star_prod]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        exact inner_conj_symm (x i) (y i)
      simp only [star_mul', star_star, hprod]
      ring
    | add Y₁ Y₂ ih₁ ih₂ =>
      rw [piInner_add_left, star_add, ih₁, ih₂, piInner_add_right]
  | add X₁ X₂ ih₁ ih₂ =>
    rw [piInner_add_right, star_add, ih₁, ih₂, piInner_add_left]

private theorem piInner_pos_def :
    ∀ (n : ℕ) {ι' : Type*} [Fintype ι'] {F : ι' → Type*}
      [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)],
      Fintype.card ι' = n →
      (∀ X : ⨂[𝕜] i, F i, 0 ≤ RCLike.re (piInner 𝕜 X X)) ∧
        (∀ X : ⨂[𝕜] i, F i, piInner 𝕜 X X = 0 → X = 0) := by
  intro n
  induction n with
  | zero =>
    intro ι' _ F _ _ hcard
    have : IsEmpty ι' := Fintype.card_eq_zero_iff.mp hcard
    let e : (⨂[𝕜] i, F i) ≃ₗ[𝕜] 𝕜 := isEmptyEquiv ι'
    have he : ∀ X Y : ⨂[𝕜] i, F i, piInner 𝕜 X Y = ⟪e X, e Y⟫_𝕜 := by
      intro X Y
      induction X using PiTensorProduct.induction_on with
      | smul_tprod c x =>
        induction Y using PiTensorProduct.induction_on with
        | smul_tprod d y =>
          rw [piInner_smul_left, piInner_smul_right, piInner_tprod, map_smul, map_smul,
            inner_smul_left, inner_smul_right]
          simp [e]
        | add Y₁ Y₂ ih₁ ih₂ =>
          rw [piInner_add_right, map_add, inner_add_right, ih₁, ih₂]
      | add X₁ X₂ ih₁ ih₂ =>
        rw [piInner_add_left, map_add, inner_add_left, ih₁, ih₂]
    refine ⟨fun X ↦ ?_, fun X hX ↦ ?_⟩
    · rw [he X X]
      exact inner_self_nonneg
    · rw [he X X, inner_self_eq_zero] at hX
      exact e.injective (by simp [hX])
  | succ n ih =>
    intro ι' _ F _ _ hcard
    classical
    have hne : Nonempty ι' := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨j⟩ := hne
    let ι'' := ({j}ᶜ : Set ι')
    have hcard' : Fintype.card ι'' = n := by
      have h1 : Fintype.card ↑({j} : Set ι') = 1 := Fintype.card_unique
      rw [Fintype.card_compl_set, h1, hcard]
      omega
    obtain ⟨hre_compl, hdef_compl⟩ := ih (F := fun i : ι'' ↦ F i) hcard'
    let coreCompl : InnerProductSpace.Core 𝕜 (⨂[𝕜] i : ι'', F i) :=
      { inner := piInner 𝕜
        conj_inner_symm := fun x y ↦ by simpa using piInner_conj_symm x y
        re_inner_nonneg := hre_compl
        definite := hdef_compl
        add_left := piInner_add_left
        smul_left := fun x y c ↦ piInner_smul_left c x y }
    let normCompl : NormedAddCommGroup (⨂[𝕜] i : ι'', F i) :=
      @InnerProductSpace.Core.toNormedAddCommGroup 𝕜 (⨂[𝕜] i : ι'', F i) _ _ _ coreCompl
    let ipsCompl : @InnerProductSpace 𝕜 (⨂[𝕜] i : ι'', F i) _ normCompl.toSeminormedAddCommGroup :=
      @InnerProductSpace.ofCore 𝕜 (⨂[𝕜] i : ι'', F i) _ _ _ coreCompl.toCore
    let _ : NormedAddCommGroup (⨂[𝕜] i : ι'', F i) := normCompl
    let _ : InnerProductSpace 𝕜 (⨂[𝕜] i : ι'', F i) := ipsCompl
    have dinner : ∀ A B : ⨂[𝕜] i : ι'', F i, ⟪A, B⟫_𝕜 = piInner 𝕜 A B := fun _ _ ↦ rfl
    let Φ : F j ⊗[𝕜] (⨂[𝕜] i : ι'', F i) ≃ₗ[𝕜] ⨂[𝕜] i, F i := singleSlotInsertEquiv 𝕜 F j
    have hΦ : ∀ z₁ z₂ : F j ⊗[𝕜] (⨂[𝕜] i : ι'', F i), piInner 𝕜 (Φ z₁) (Φ z₂) = ⟪z₁, z₂⟫_𝕜 := by
      intro z₁ z₂
      induction z₁ using TensorProduct.inductionOn with
      | tmul u₁ w₁ =>
        induction w₁ using PiTensorProduct.induction_on with
        | smul_tprod c₁ m₁ =>
          induction z₂ using TensorProduct.inductionOn with
          | tmul u₂ w₂ =>
            induction w₂ using PiTensorProduct.induction_on with
            | smul_tprod c₂ m₂ =>
              rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, map_smul,
                piInner_smul_left, piInner_smul_right, inner_smul_left, inner_smul_right,
                TensorProduct.inner_tmul, dinner]
              congr 2
              change piInner 𝕜 (singleSlotInsertEquiv 𝕜 F j (u₁ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₁ i)))
                  (singleSlotInsertEquiv 𝕜 F j (u₂ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₂ i))) =
                ⟪u₁, u₂⟫_𝕜 * piInner 𝕜 (⨂ₜ[𝕜] i, m₁ i) (⨂ₜ[𝕜] i, m₂ i)
              rw [singleSlotInsertEquiv_tmul_tprod, singleSlotInsertEquiv_tmul_tprod,
                piInner_tprod, piInner_tprod,
                ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
              congr 1
              · simp [Function.subtypeNeLift_compl_self]
              · refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
                  (fun _ _ ↦ Finset.mem_univ _)
                  (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
                  (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩,
                    Subtype.ext rfl⟩)
                  (fun i hi ↦ ?_)
                simp [Function.subtypeNeLift_compl_of_ne j _ _ i (Finset.ne_of_mem_erase hi)]
            | add W₁ W₂ ihW₁ ihW₂ =>
              rw [TensorProduct.tmul_add, map_add, piInner_add_right, inner_add_right, ihW₁, ihW₂]
          | add Z₁ Z₂ ihZ₁ ihZ₂ =>
            rw [map_add, piInner_add_right, inner_add_right, ihZ₁, ihZ₂]
        | add W₁ W₂ ihW₁ ihW₂ =>
          rw [TensorProduct.tmul_add, map_add, piInner_add_left, inner_add_left, ihW₁, ihW₂]
      | add Z₁ Z₂ ihZ₁ ihZ₂ =>
        rw [map_add, piInner_add_left, inner_add_left, ihZ₁, ihZ₂]
    refine ⟨fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have hxeq : x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
      rw [hxeq, hΦ]
      exact inner_self_nonneg
    · have hxeq : x = Φ (Φ.symm x) := (Φ.apply_symm_apply x).symm
      rw [hxeq, hΦ, inner_self_eq_zero] at hx
      exact Φ.symm.injective (by simp [hx])

/-- Scoped `InnerProductSpace.Core` structure on finite indexed tensor products `⨂[𝕜] i, E i`,
characterized on pure tensors by `⟪⨂ₜ[𝕜] i, x i, ⨂ₜ[𝕜] i, y i⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜`. -/
@[no_expose] scoped instance instInnerProductSpaceCore :
    InnerProductSpace.Core 𝕜 (⨂[𝕜] i, E i) where
  inner := piInner 𝕜
  conj_inner_symm x y := by simpa using piInner_conj_symm x y
  re_inner_nonneg := (piInner_pos_def (Fintype.card ι) rfl).1
  definite := (piInner_pos_def (Fintype.card ι) rfl).2
  add_left := piInner_add_left
  smul_left x y c := piInner_smul_left c x y

/-- Scoped normed additive commutative group structure on finite indexed tensor products
`⨂[𝕜] i, E i` induced by the factorwise inner products. -/
scoped instance instNormedAddCommGroup : NormedAddCommGroup (⨂[𝕜] i, E i) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := 𝕜)

/-- Scoped `𝕜`-inner product space structure on finite indexed tensor products `⨂[𝕜] i, E i`. -/
scoped instance instInnerProductSpace : InnerProductSpace 𝕜 (⨂[𝕜] i, E i) :=
  InnerProductSpace.ofCore instInnerProductSpaceCore.toCore

/-- The inner product of two pure tensors in `⨂[𝕜] i, E i` equals the product of the factorwise
inner products `∏ i, ⟪x i, y i⟫_𝕜`. -/
@[scoped simp]
theorem inner_tprod (x y : ∀ i, E i) :
    ⟪⨂ₜ[𝕜] i, x i, ⨂ₜ[𝕜] i, y i⟫_𝕜 = ∏ i, ⟪x i, y i⟫_𝕜 :=
  piInner_tprod x y

/-- The inner-product norm of a pure tensor `⨂ₜ[𝕜] i, x i` in `⨂[𝕜] i, E i` equals the product
of the norms `∏ i, ‖x i‖`. -/
@[scoped simp]
theorem _root_.PaperLib.InnerProductSpace.PiTensorProduct.norm_tprod (x : ∀ i, E i) :
    ‖⨂ₜ[𝕜] i, x i‖ = ∏ i, ‖x i‖ := by
  have hsq : ‖⨂ₜ[𝕜] i, x i‖ ^ 2 = (∏ i, ‖x i‖) ^ 2 := by
    rw [← Finset.prod_pow]
    have hinner : ⟪⨂ₜ[𝕜] i, x i, ⨂ₜ[𝕜] i, x i⟫_𝕜 = ((‖⨂ₜ[𝕜] i, x i‖ : 𝕜) ^ 2) :=
      inner_self_eq_norm_sq_to_K (𝕜 := 𝕜) (⨂ₜ[𝕜] i, x i)
    rw [inner_tprod, ← RCLike.ofReal_pow] at hinner
    have hfactors : (∏ i, ⟪x i, x i⟫_𝕜) = (((∏ i, ‖x i‖ ^ 2 : ℝ) : 𝕜)) := by
      rw [show (((∏ i, ‖x i‖ ^ 2 : ℝ) : 𝕜)) = ∏ i, (((‖x i‖ ^ 2 : ℝ) : 𝕜)) from
        map_prod (algebraMap ℝ 𝕜) (fun i ↦ ‖x i‖ ^ 2) Finset.univ]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [inner_self_eq_norm_sq_to_K (𝕜 := 𝕜), RCLike.ofReal_pow]
    rw [hfactors] at hinner
    exact RCLike.ofReal_injective hinner.symm
  have hnonneg : 0 ≤ ∏ i, ‖x i‖ := Finset.prod_nonneg fun i _ ↦ norm_nonneg (x i)
  nlinarith [norm_nonneg (⨂ₜ[𝕜] i, x i), sq_abs (‖⨂ₜ[𝕜] i, x i‖ - ∏ i, ‖x i‖)]

/-- If every factor `x i` has unit norm `‖x i‖ = 1`, then the pure tensor `⨂ₜ[𝕜] i, x i` has unit
norm `‖⨂ₜ[𝕜] i, x i‖ = 1`. -/
theorem norm_tprod_eq_one {x : ∀ i, E i} (hx : ∀ i, ‖x i‖ = 1) :
    ‖⨂ₜ[𝕜] i, x i‖ = 1 := by
  rw [PaperLib.InnerProductSpace.PiTensorProduct.norm_tprod]
  exact Finset.prod_eq_one fun i _ ↦ hx i

/-- Extensionality of vectors in `⨂[𝕜] i, E i` against pure tensors: if `X` and `Y` have equal
inner products with every pure tensor `⨂ₜ[𝕜] i, v i`, then `X = Y`. -/
theorem ext_inner_tprod {X Y : ⨂[𝕜] i, E i}
    (h : ∀ v : ∀ i, E i, ⟪X, ⨂ₜ[𝕜] i, v i⟫_𝕜 = ⟪Y, ⨂ₜ[𝕜] i, v i⟫_𝕜) : X = Y := by
  apply ext_inner_right 𝕜
  intro Z
  induction Z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    rw [inner_smul_right, inner_smul_right]
    exact congrArg (c * ·) (h v)
  | add Z₁ Z₂ ih₁ ih₂ =>
    rw [inner_add_right, inner_add_right, ih₁, ih₂]

variable (𝕜 E) in
/-- Upgrading `PiTensorProduct.singleSlotInsertEquiv` to a `𝕜`-linear isometric equivalence
`E j ⊗[𝕜] (⨂[𝕜] i : ({j}ᶜ : Set ι), E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, E i`. -/
def singleSlotInsertIsometry [DecidableEq ι] (j : ι) :
    E j ⊗[𝕜] (⨂[𝕜] i : ({j}ᶜ : Set ι), E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, E i :=
  (singleSlotInsertEquiv 𝕜 E j).isometryOfInner fun z₁ z₂ ↦ by
    induction z₁ using TensorProduct.inductionOn with
    | tmul u₁ w₁ =>
      induction w₁ using PiTensorProduct.induction_on with
      | smul_tprod c₁ m₁ =>
        induction z₂ using TensorProduct.inductionOn with
        | tmul u₂ w₂ =>
          induction w₂ using PiTensorProduct.induction_on with
          | smul_tprod c₂ m₂ =>
            rw [TensorProduct.tmul_smul, TensorProduct.tmul_smul, map_smul, map_smul,
              inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
            change starRingEnd 𝕜 c₁ * (c₂ *
                ⟪singleSlotInsertEquiv 𝕜 E j (u₁ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₁ i)),
                  singleSlotInsertEquiv 𝕜 E j (u₂ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₂ i))⟫_𝕜) =
              starRingEnd 𝕜 c₁ * (c₂ * ⟪u₁ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₁ i), u₂ ⊗ₜ[𝕜] (⨂ₜ[𝕜] i, m₂ i)⟫_𝕜)
            rw [singleSlotInsertEquiv_tmul_tprod, singleSlotInsertEquiv_tmul_tprod,
              inner_tprod, TensorProduct.inner_tmul, inner_tprod]
            congr 2
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
            congr 1
            · simp [Function.subtypeNeLift_compl_self]
            · refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
                (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩,
                  Subtype.ext rfl⟩)
                (fun i hi ↦ ?_)
              simp [Function.subtypeNeLift_compl_of_ne j _ _ i (Finset.ne_of_mem_erase hi)]
          | add W₁ W₂ ih₁ ih₂ =>
            rw [TensorProduct.tmul_add, map_add, inner_add_right, inner_add_right, ih₁, ih₂]
        | add Z₁ Z₂ ih₁ ih₂ =>
          rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
      | add W₁ W₂ ih₁ ih₂ =>
        rw [TensorProduct.tmul_add, map_add, inner_add_left, inner_add_left, ih₁, ih₂]
    | add Z₁ Z₂ ih₁ ih₂ =>
      rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]

/-- Underlying linear equivalence of `PiTensorProduct.singleSlotInsertIsometry`. -/
@[simp]
theorem singleSlotInsertIsometry_toLinearEquiv [DecidableEq ι] (j : ι) :
    (singleSlotInsertIsometry 𝕜 E j).toLinearEquiv = singleSlotInsertEquiv 𝕜 E j := by
  ext z
  rfl

/-- Action of `PiTensorProduct.singleSlotInsertIsometry` on `x ⊗ₜ (⨂ₜ i, m i)`. -/
@[simp]
theorem singleSlotInsertIsometry_tmul_tprod [DecidableEq ι] (j : ι) (x : E j)
    (m : ∀ i : ({j}ᶜ : Set ι), E i) :
    singleSlotInsertIsometry 𝕜 E j (x ⊗ₜ[𝕜] (⨂ₜ[𝕜] i : ({j}ᶜ : Set ι), m i)) =
      ⨂ₜ[𝕜] i, Function.subtypeNeLift j m x i :=
  singleSlotInsertEquiv_tmul_tprod j x m

/-- Action of `(PiTensorProduct.singleSlotInsertIsometry 𝕜 E j).symm` on `⨂ₜ i, f i`. -/
@[simp]
theorem singleSlotInsertIsometry_symm_tprod [DecidableEq ι] (j : ι) (f : ∀ i, E i) :
    (singleSlotInsertIsometry 𝕜 E j).symm (⨂ₜ[𝕜] i, f i) =
      f j ⊗ₜ[𝕜] (⨂ₜ[𝕜] i : ({j}ᶜ : Set ι), f i) :=
  singleSlotInsertEquiv_symm_tprod j f

/-- Factorwise linear isometric equivalences `e : ∀ i, E i ≃ₗᵢ[𝕜] F i` induce a `𝕜`-linear
isometric equivalence `(⨂[𝕜] i, E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, F i`. -/
def congrIsometry {F : ι → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) : (⨂[𝕜] i, E i) ≃ₗᵢ[𝕜] ⨂[𝕜] i, F i :=
  (PiTensorProduct.congr fun i ↦ (e i).toLinearEquiv).isometryOfInner fun X Y ↦ by
    induction X using PiTensorProduct.induction_on with
    | smul_tprod c x =>
      induction Y using PiTensorProduct.induction_on with
      | smul_tprod d y =>
        simp only [map_smul, congr_tprod, inner_smul_left, inner_smul_right,
          LinearIsometryEquiv.coe_toLinearEquiv]
        change d * (starRingEnd 𝕜 c * ⟪⨂ₜ[𝕜] i, e i (x i), ⨂ₜ[𝕜] i, e i (y i)⟫_𝕜) =
          d * (starRingEnd 𝕜 c * ⟪⨂ₜ[𝕜] i, x i, ⨂ₜ[𝕜] i, y i⟫_𝕜)
        simp only [inner_tprod, LinearIsometryEquiv.inner_map_map]
      | add Y₁ Y₂ ih₁ ih₂ =>
        rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    | add X₁ X₂ ih₁ ih₂ =>
      rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]

/-- Action of `PiTensorProduct.congrIsometry` on a pure tensor `⨂ₜ[𝕜] i, x i`. -/
@[simp]
theorem congrIsometry_tprod {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace 𝕜 (F i)]
    (e : ∀ i, E i ≃ₗᵢ[𝕜] F i) (x : ∀ i, E i) :
    congrIsometry e (⨂ₜ[𝕜] i, x i) = ⨂ₜ[𝕜] i, e i (x i) :=
  congr_tprod (fun i ↦ (e i).toLinearEquiv) x

/-! ### Partial contraction on complementary tensor factors -/

variable (𝕜 E) in
/-- Partial contraction linear map `(⨂[𝕜] i, E i) →ₗ[𝕜] E j` against a complementary factor tuple
`φ : ∀ i : ({j}ᶜ : Set ι), E i`, uniquely characterized by
`⟪ξ, slotContract 𝕜 E j φ ψ⟫_𝕜 = ⟪⨂ₜ[𝕜] i, Function.subtypeNeLift j φ ξ i, ψ⟫_𝕜`
for all `ξ : E j` and `ψ : ⨂[𝕜] i, E i`. -/
def slotContract [DecidableEq ι] (j : ι) (φ : ∀ i : ({j}ᶜ : Set ι), E i) :
    (⨂[𝕜] i, E i) →ₗ[𝕜] E j :=
  (TensorProduct.lift
      { toFun := fun u ↦ (LinearMap.toSpanSingleton 𝕜 (E j) u).comp
          (innerₛₗ 𝕜 (⨂ₜ[𝕜] i : ({j}ᶜ : Set ι), φ i))
        map_add' := fun u₁ u₂ ↦ by
          apply LinearMap.ext
          intro w
          simp
        map_smul' := fun c u ↦ by
          apply LinearMap.ext
          intro w
          simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.toSpanSingleton_apply,
            RingHom.id_apply, LinearMap.smul_apply]
          rw [smul_comm] }) ∘ₗ
    (singleSlotInsertEquiv 𝕜 E j).symm.toLinearMap

/-- Evaluating `slotContract 𝕜 E j φ` on a pure tensor `⨂ₜ[𝕜] i, x i` scales `x j` by the
product of complementary inner products `∏ i : ({j}ᶜ : Set ι), ⟪φ i, x i⟫_𝕜`. -/
@[simp]
theorem slotContract_tprod [DecidableEq ι] (j : ι) (φ : ∀ i : ({j}ᶜ : Set ι), E i) (x : ∀ i, E i) :
    slotContract 𝕜 E j φ (⨂ₜ[𝕜] i, x i) = (∏ i : ({j}ᶜ : Set ι), ⟪φ i, x i⟫_𝕜) • x j := by
  simp [slotContract]

/-- Adjoint pairing identity for `slotContract`: for any `ξ : E j` and `ψ : ⨂[𝕜] i, E i`,
`⟪ξ, slotContract 𝕜 E j φ ψ⟫_𝕜 = ⟪⨂ₜ[𝕜] i, Function.subtypeNeLift j φ ξ i, ψ⟫_𝕜`. -/
theorem inner_slotContract [DecidableEq ι] (j : ι) (φ : ∀ i : ({j}ᶜ : Set ι), E i) (ξ : E j)
    (ψ : ⨂[𝕜] i, E i) :
    ⟪ξ, slotContract 𝕜 E j φ ψ⟫_𝕜 =
      ⟪⨂ₜ[𝕜] i, Function.subtypeNeLift j φ ξ i, ψ⟫_𝕜 := by
  induction ψ using PiTensorProduct.induction_on with
  | smul_tprod c x =>
    rw [map_smul, inner_smul_right, inner_smul_right]
    change c * ⟪ξ, slotContract 𝕜 E j φ (⨂ₜ[𝕜] i, x i)⟫_𝕜 =
      c * ⟪⨂ₜ[𝕜] i, Function.subtypeNeLift j φ ξ i, ⨂ₜ[𝕜] i, x i⟫_𝕜
    rw [slotContract_tprod, inner_smul_right, inner_tprod]
    congr 1
    rw [mul_comm, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    congr 1
    · simp [Function.subtypeNeLift_compl_self]
    · symm
      refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
        (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
        (fun i hi ↦ ?_)
      simp [Function.subtypeNeLift_compl_of_ne j φ ξ i (Finset.ne_of_mem_erase hi)]
  | add ψ₁ ψ₂ ih₁ ih₂ =>
    rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]

/-- Specializing `inner_slotContract` when the complementary tuple comes from restricting a full
tuple `φ : ∀ i, E i`:
`⟪ξ, slotContract 𝕜 E j (fun i ↦ φ i) ψ⟫_𝕜 = ⟪⨂ₜ[𝕜] i, Function.update φ j ξ i, ψ⟫_𝕜`. -/
theorem inner_slotContract_restriction [DecidableEq ι] (j : ι) (φ : ∀ i, E i) (ξ : E j)
    (ψ : ⨂[𝕜] i, E i) :
    ⟪ξ, slotContract 𝕜 E j (fun i : ({j}ᶜ : Set ι) ↦ φ i) ψ⟫_𝕜 =
      ⟪⨂ₜ[𝕜] i, Function.update φ j ξ i, ψ⟫_𝕜 := by
  rw [inner_slotContract, Function.subtypeNeLift_restriction_eq_update]

/-- Cauchy--Schwarz norm bound for `slotContract`:
`‖slotContract 𝕜 E j φ ψ‖ ≤ (∏ i : ({j}ᶜ : Set ι), ‖φ i‖) * ‖ψ‖`. -/
theorem norm_slotContract_le [DecidableEq ι] (j : ι) (φ : ∀ i : ({j}ᶜ : Set ι), E i)
    (ψ : ⨂[𝕜] i, E i) :
    ‖slotContract 𝕜 E j φ ψ‖ ≤ (∏ i : ({j}ᶜ : Set ι), ‖φ i‖) * ‖ψ‖ := by
  let v := slotContract 𝕜 E j φ ψ
  by_cases hv : v = 0
  · change ‖v‖ ≤ _
    rw [hv, norm_zero]
    exact mul_nonneg (Finset.prod_nonneg fun i _ ↦ norm_nonneg (φ i)) (norm_nonneg ψ)
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hsq : ‖v‖ ^ 2 ≤ ‖v‖ * ((∏ i : ({j}ᶜ : Set ι), ‖φ i‖) * ‖ψ‖) := by
      have hid : ‖v‖ ^ 2 = ‖⟪v, v⟫_𝕜‖ := by
        rw [inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, RCLike.norm_ofReal,
          abs_of_nonneg (sq_nonneg ‖v‖)]
      rw [hid, inner_slotContract j φ v ψ]
      calc
        ‖⟪⨂ₜ[𝕜] i, Function.subtypeNeLift j φ v i, ψ⟫_𝕜‖
          ≤ ‖⨂ₜ[𝕜] i, Function.subtypeNeLift j φ v i‖ * ‖ψ‖ := norm_inner_le_norm _ _
        _ = (‖v‖ * ∏ i : ({j}ᶜ : Set ι), ‖φ i‖) * ‖ψ‖ := by
          rw [PaperLib.InnerProductSpace.PiTensorProduct.norm_tprod,
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
          congr 2
          · simp [Function.subtypeNeLift_compl_self]
          · refine Finset.prod_bij (fun i hi ↦ ⟨i, Finset.ne_of_mem_erase hi⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ Subtype.ext_iff.mp h)
              (fun k _ ↦ ⟨k.1, Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, Subtype.ext rfl⟩)
              (fun i hi ↦ ?_)
            simp [Function.subtypeNeLift_compl_of_ne j φ v i (Finset.ne_of_mem_erase hi)]
        _ = ‖v‖ * ((∏ i : ({j}ᶜ : Set ι), ‖φ i‖) * ‖ψ‖) := mul_assoc _ _ _
    change ‖v‖ ≤ _
    nlinarith

end InnerConstruction

section BinaryIsometry

variable {𝕜 : Type*} [RCLike 𝕜]

variable (𝕜) in
/-- Upgrading `PiTensorProduct.finTwoEquiv` to a `𝕜`-linear isometric equivalence
`(⨂[𝕜] i : Fin 2, M i) ≃ₗᵢ[𝕜] M 0 ⊗[𝕜] M 1`. -/
def finTwoIsometry (M : Fin 2 → Type*)
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace 𝕜 (M i)] :
    (⨂[𝕜] i : Fin 2, M i) ≃ₗᵢ[𝕜] M 0 ⊗[𝕜] M 1 :=
  (finTwoEquiv 𝕜 M).isometryOfInner fun z₁ z₂ ↦ by
    induction z₁ using PiTensorProduct.induction_on with
    | smul_tprod c₁ m₁ =>
      induction z₂ using PiTensorProduct.induction_on with
      | smul_tprod c₂ m₂ =>
        rw [map_smul, map_smul, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_smul_right]
        change starRingEnd 𝕜 c₁ * (c₂ * ⟪finTwoEquiv 𝕜 M (⨂ₜ[𝕜] i, m₁ i),
            finTwoEquiv 𝕜 M (⨂ₜ[𝕜] i, m₂ i)⟫_𝕜) =
          starRingEnd 𝕜 c₁ * (c₂ * ⟪⨂ₜ[𝕜] i, m₁ i, ⨂ₜ[𝕜] i, m₂ i⟫_𝕜)
        rw [finTwoEquiv_tprod, finTwoEquiv_tprod, TensorProduct.inner_tmul, inner_tprod,
          Fin.prod_univ_two]
      | add Y₁ Y₂ ih₁ ih₂ =>
        rw [map_add, inner_add_right, inner_add_right, ih₁, ih₂]
    | add X₁ X₂ ih₁ ih₂ =>
      rw [map_add, inner_add_left, inner_add_left, ih₁, ih₂]

/-- Underlying linear equivalence of `PiTensorProduct.finTwoIsometry`. -/
@[simp]
theorem finTwoIsometry_toLinearEquiv (M : Fin 2 → Type*)
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace 𝕜 (M i)] :
    (finTwoIsometry 𝕜 M).toLinearEquiv = finTwoEquiv 𝕜 M := by
  ext z
  rfl

/-- Action of `PiTensorProduct.finTwoIsometry` on a pure tensor `⨂ₜ i, m i`. -/
@[simp]
theorem finTwoIsometry_tprod {M : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace 𝕜 (M i)] (m : ∀ i : Fin 2, M i) :
    finTwoIsometry 𝕜 M (⨂ₜ[𝕜] i, m i) = m 0 ⊗ₜ[𝕜] m 1 :=
  finTwoEquiv_tprod m

/-- Action of `(PiTensorProduct.finTwoIsometry 𝕜 M).symm` on `x₀ ⊗ₜ x₁`. -/
@[simp]
theorem finTwoIsometry_symm_tmul {M : Fin 2 → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, InnerProductSpace 𝕜 (M i)] (x₀ : M 0) (x₁ : M 1) :
    (finTwoIsometry 𝕜 M).symm (x₀ ⊗ₜ[𝕜] x₁) =
      ⨂ₜ[𝕜] i, Fin.cases x₀ (Fin.cases x₁ finZeroElim) i :=
  finTwoEquiv_symm_tmul x₀ x₁

end BinaryIsometry

end PiTensorProduct

/-! ### Orthonormal bases of indexed tensor products -/

section Orthonormal

open scoped PiTensorProduct

variable {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι]
variable {κ : ι → Type*}
variable {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace 𝕜 (E i)]

/-- Factorwise orthonormal families `b : ∀ i, κ i → E i` induce an orthonormal family of pure
tensors `p ↦ ⨂ₜ[𝕜] i, b i (p i)` in `⨂[𝕜] i, E i`. -/
theorem Orthonormal.piTensorProduct {b : ∀ i, κ i → E i} (hb : ∀ i, Orthonormal 𝕜 (b i)) :
    Orthonormal 𝕜 fun p : ∀ i, κ i ↦ ⨂ₜ[𝕜] i, b i (p i) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [PiTensorProduct.inner_tprod]
  by_cases hpq : p = q
  · subst hpq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    refine Finset.prod_eq_one fun i _ ↦ ?_
    simpa using orthonormal_iff_ite.mp (hb i) (p i) (p i)
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hpq]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hpq
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    have h0 := orthonormal_iff_ite.mp (hb i₀) (p i₀) (q i₀)
    simpa [hi₀] using h0

namespace OrthonormalBasis

variable [DecidableEq ι] [∀ i, Fintype (κ i)]

/-- Factorwise finite orthonormal bases `b : ∀ i, OrthonormalBasis (κ i) 𝕜 (E i)` induce an
orthonormal basis of `⨂[𝕜] i, E i` indexed by `∀ i, κ i`. -/
protected def piTensorProduct (b : ∀ i, OrthonormalBasis (κ i) 𝕜 (E i)) :
    OrthonormalBasis (∀ i, κ i) 𝕜 (⨂[𝕜] i, E i) :=
  (Basis.piTensorProduct fun i ↦ (b i).toBasis).toOrthonormalBasis <| by
    convert Orthonormal.piTensorProduct fun i ↦ (b i).orthonormal using 1
    ext p
    exact Basis.piTensorProduct_apply (fun i ↦ (b i).toBasis) p

/-- Evaluating `OrthonormalBasis.piTensorProduct b` at `p : ∀ i, κ i` yields
`⨂ₜ[𝕜] i, b i (p i)`. -/
@[scoped simp]
theorem piTensorProduct_apply (b : ∀ i, OrthonormalBasis (κ i) 𝕜 (E i)) (p : ∀ i, κ i) :
    OrthonormalBasis.piTensorProduct b p = ⨂ₜ[𝕜] i, b i (p i) := by
  rw [OrthonormalBasis.piTensorProduct, Module.Basis.coe_toOrthonormalBasis,
    Basis.piTensorProduct_apply]
  simp only [OrthonormalBasis.coe_toBasis]

/-- Coordinate representation of a pure tensor `⨂ₜ[𝕜] i, x i` in
`OrthonormalBasis.piTensorProduct b`. -/
@[scoped simp]
theorem piTensorProduct_repr_tprod_apply (b : ∀ i, OrthonormalBasis (κ i) 𝕜 (E i))
    (x : ∀ i, E i) (p : ∀ i, κ i) :
    (OrthonormalBasis.piTensorProduct b).repr (⨂ₜ[𝕜] i, x i) p =
      ∏ i, (b i).repr (x i) (p i) := by
  rw [OrthonormalBasis.repr_apply_apply, piTensorProduct_apply, PiTensorProduct.inner_tprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [OrthonormalBasis.repr_apply_apply]

end OrthonormalBasis

end Orthonormal

/-! ### Non-vacuity witness on two-qubit tensor space -/

namespace PiTensorProduct

open scoped PiTensorProduct

/-- Concrete sanity witness on `⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2)`: two distinct
computational pure tensors have unit norm and zero inner product. -/
theorem exists_unit_orthogonal_pure_tensors_fin_two :
    ∃ u v : ⨂[ℂ] _ : Fin 2, EuclideanSpace ℂ (Fin 2),
      ‖u‖ = 1 ∧ ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 := by
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  refine ⟨⨂ₜ[ℂ] _ : Fin 2, e₀, ⨂ₜ[ℂ] _ : Fin 2, e₁, ?_, ?_, ?_⟩
  · exact norm_tprod_eq_one fun _ ↦ by simp [e₀]
  · exact norm_tprod_eq_one fun _ ↦ by simp [e₁]
  · rw [inner_tprod]
    simp [e₀, e₁, EuclideanSpace.inner_single_left]

end PiTensorProduct
