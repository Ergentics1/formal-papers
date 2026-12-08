/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.MeasureTheory.Function.Jacobian

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Affine Coupling Layers, Coordinate Permutations, and Zero-Padded Embeddings

Reusable foundations for RealNVP-style invertible maps on finite-dimensional Euclidean coordinate
spaces `Fin n → ℝ`:

1. **Prefix-dependent maps** (`PaperLib.Analysis.DependsOnlyOnPrefix`): maps out of `Fin n → α`
   depending solely on the first `d` coordinates, with stability and monotonicity API.
2. **Affine coupling layers, Fréchet derivatives, triangular Jacobians, and volume preservation**
   (`PaperLib.Analysis.affineCouplingForward`, `PaperLib.Analysis.affineCouplingInverse`,
   `PaperLib.Analysis.affineCouplingEquiv`, `PaperLib.Analysis.affineCouplingHomeomorph`,
   `PaperLib.Analysis.affineCouplingLogDet`, `PaperLib.Analysis.affineCouplingDet`,
   `PaperLib.Analysis.det_fderiv_affineCouplingForward`,
   `PaperLib.Analysis.volume_image_affineCouplingForward`,
   `PaperLib.Analysis.measurePreserving_affineCouplingForward_zero`): triangular invertible maps
   fixing the first `d` coordinates and applying coordinatewise affine transformations
   `x i ↦ x i * exp (s x i) + t x i` to the remaining coordinates, with explicit closed-form
   inverses, homeomorphism lifts, genuine Fréchet derivatives with lower-triangular Jacobian
   matrices, exact identification of `(fderiv ℝ (affineCouplingForward d s t) x).det` with the
   positive diagonal product `affineCouplingDet d s x`, Lebesgue volume scaling, and exact
   volume preservation for zero-scale (additive) coupling layers.
3. **Coordinate permutation layers** (`PaperLib.Analysis.permLayerFun`,
   `PaperLib.Analysis.permLayerEquiv`, `PaperLib.Analysis.permLayerHomeomorph`): coordinate
   permutations on `Fin n → ℝ` forming a group homomorphism into the homeomorphism group under
   left-to-right composition.
4. **Alternating invertible network composition** (`PaperLib.Analysis.composeEquivList`,
   `PaperLib.Analysis.composeHomeomorphList`): finite left-to-right compositions of bijections and
   homeomorphisms with append and reversal-inversion laws.
5. **Zero-padded dimension augmentation** (`PaperLib.Analysis.zeroPadEmbed`,
   `PaperLib.Analysis.coordPrefix`, `PaperLib.Analysis.augSet`): canonical closed embedding of
   `Fin m → ℝ` into `Fin n → ℝ` for `m ≤ n` by trailing zeros, prefix projection, and image
   characterization.
6. **Nontrivial witnesses**: an explicit nonlinear affine coupling homeomorphism on `Fin 2 → ℝ`
   whose actual Fréchet Jacobian determinant equals `exp (x 0)`, and a sharp negative witness
   showing both failure of `DependsOnlyOnPrefix` and failure of the closed-form inverse when the
   scale map depends on index `1`.

## Main declarations

* `PaperLib.Analysis.DependsOnlyOnPrefix`, `PaperLib.Analysis.dependsOnlyOnPrefix_def`,
  `PaperLib.Analysis.dependsOnlyOnPrefix_iff`: prefix-dependence predicate and basic closure rules.
* `PaperLib.Analysis.affineCouplingForward`, `PaperLib.Analysis.affineCouplingInverse`,
  `PaperLib.Analysis.affineCouplingInverse_affineCouplingForward`,
  `PaperLib.Analysis.affineCouplingForward_affineCouplingInverse`,
  `PaperLib.Analysis.affineCouplingEquiv`, `PaperLib.Analysis.affineCouplingHomeomorph`: affine
  coupling maps, exact left/right inverse laws, equivalences, and homeomorphisms.
* `PaperLib.Analysis.affineCouplingLogDet`, `PaperLib.Analysis.affineCouplingDet`,
  `PaperLib.Analysis.affineCouplingDet_eq_exp_logDet`, `PaperLib.Analysis.affineCouplingDet_pos`,
  `PaperLib.Analysis.prod_diag_eq_affineCouplingDet`: closed-form diagonal log-determinant and
  determinant formulas and their algebraic properties.
* `PaperLib.Analysis.fderiv_eq_zero_of_dependsOnlyOnPrefix`,
  `PaperLib.Analysis.differentiableAt_affineCouplingForward`,
  `PaperLib.Analysis.isLowerTriangular_toMatrix'_fderiv_affineCouplingForward`,
  `PaperLib.Analysis.det_fderiv_affineCouplingForward`,
  `PaperLib.Analysis.log_abs_det_fderiv_affineCouplingForward`,
  `PaperLib.Analysis.det_fderiv_affineCouplingInverse`,
  `PaperLib.Analysis.det_fderiv_affineCouplingForward_zero`,
  `PaperLib.Analysis.volume_image_affineCouplingForward`,
  `PaperLib.Analysis.measurePreserving_affineCouplingForward_zero`: genuine Fréchet derivatives,
  lower-triangular Jacobian matrices, determinant identities, and Lebesgue volume preservation.
* `PaperLib.Analysis.permLayerFun`, `PaperLib.Analysis.permLayerEquiv`,
  `PaperLib.Analysis.permLayerHomeomorph`, `PaperLib.Analysis.permLayerEquiv_one`,
  `PaperLib.Analysis.permLayerEquiv_mul`: coordinate permutation layers.
* `PaperLib.Analysis.composeEquivList`, `PaperLib.Analysis.composeHomeomorphList`,
  `PaperLib.Analysis.composeEquivList_symm_eq`, `PaperLib.Analysis.composeHomeomorphList_symm_eq`:
  finite compositions of equivalences and homeomorphisms.
* `PaperLib.Analysis.zeroPadEmbed`, `PaperLib.Analysis.coordPrefix`, `PaperLib.Analysis.augSet`,
  `PaperLib.Analysis.coordPrefix_zeroPadEmbed`, `PaperLib.Analysis.zeroPadEmbed_injective`,
  `PaperLib.Analysis.continuous_zeroPadEmbed`, `PaperLib.Analysis.continuous_coordPrefix`,
  `PaperLib.Analysis.mem_augSet_iff`, `PaperLib.Analysis.zeroPadEmbed_zero`: zero-padded
  dimension augmentation.
* `PaperLib.Analysis.exampleCouplingScale`, `PaperLib.Analysis.exampleCouplingShift`,
  `PaperLib.Analysis.exampleCouplingHomeomorph`,
  `PaperLib.Analysis.exampleCouplingHomeomorph_not_additive`,
  `PaperLib.Analysis.affineCouplingDet_exampleCouplingScale`,
  `PaperLib.Analysis.det_fderiv_exampleCouplingHomeomorph`,
  `PaperLib.Analysis.not_dependsOnlyOnPrefix_coordOne`,
  `PaperLib.Analysis.affineCouplingInverse_ne_of_not_prefix`: positive and negative witnesses on
  `Fin 2 → ℝ`.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace PaperLib.Analysis

/-! ### 1. Prefix-Dependent Maps -/

/-- A function `f` on `Fin n → α` depends only on the first `d` coordinates if agreeing on all
indices `i` with `i.val < d` implies equal outputs. -/
@[expose] def DependsOnlyOnPrefix {n : ℕ} {α β : Type*} (d : ℕ) (f : (Fin n → α) → β) : Prop :=
  ∀ x y, (∀ i : Fin n, i.val < d → x i = y i) → f x = f y

theorem dependsOnlyOnPrefix_def {n : ℕ} {α β : Type*} (d : ℕ) (f : (Fin n → α) → β) :
    DependsOnlyOnPrefix d f =
      (∀ x y, (∀ i : Fin n, i.val < d → x i = y i) → f x = f y) := rfl

theorem dependsOnlyOnPrefix_iff {n : ℕ} {α β : Type*} (d : ℕ) (f : (Fin n → α) → β) :
    DependsOnlyOnPrefix d f ↔
      ∀ x y, (∀ i : Fin n, i.val < d → x i = y i) → f x = f y := Iff.rfl

/-- Constant functions depend only on any prefix length `d`. -/
theorem dependsOnlyOnPrefix_const {n : ℕ} {α β : Type*} (d : ℕ) (b : β) :
    DependsOnlyOnPrefix d (fun _ : Fin n → α ↦ b) :=
  fun _ _ _ ↦ rfl

/-- Depending only on the empty prefix (`d = 0`) is equivalent to being constant. -/
theorem dependsOnlyOnPrefix_zero_iff {n : ℕ} {α β : Type*} (f : (Fin n → α) → β) :
    DependsOnlyOnPrefix 0 f ↔ ∀ x y, f x = f y := by
  constructor
  · intro hf x y
    exact hf x y fun i hi ↦ (Nat.not_lt_zero i.val hi).elim
  · intro hf x y _
    exact hf x y

/-- Every function on `Fin n → α` depends only on the first `d` coordinates when `n ≤ d`. -/
theorem dependsOnlyOnPrefix_of_le {n d : ℕ} {α β : Type*} (hnd : n ≤ d)
    (f : (Fin n → α) → β) : DependsOnlyOnPrefix d f := by
  intro x y hxy
  congr 1
  funext i
  exact hxy i (Nat.lt_of_lt_of_le i.isLt hnd)

/-- Prefix dependence is monotone in the prefix length `d`. -/
theorem DependsOnlyOnPrefix.mono {n d₁ d₂ : ℕ} {α β : Type*} {f : (Fin n → α) → β}
    (hf : DependsOnlyOnPrefix d₁ f) (hd : d₁ ≤ d₂) : DependsOnlyOnPrefix d₂ f :=
  fun x y hxy ↦ hf x y fun i hi ↦ hxy i (Nat.lt_of_lt_of_le hi hd)

/-- Post-composition preserves prefix dependence. -/
theorem DependsOnlyOnPrefix.comp {n d : ℕ} {α β γ : Type*} {f : (Fin n → α) → β}
    (hf : DependsOnlyOnPrefix d f) (g : β → γ) : DependsOnlyOnPrefix d (g ∘ f) :=
  fun x y hxy ↦ congrArg g (hf x y hxy)

/-! ### 2. Affine Coupling Layers -/

/-- Forward map of a RealNVP-style affine coupling layer with split index `d`, scale map `s`, and
translation map `t`. Coordinates `i < d` are preserved; coordinates `i ≥ d` are mapped to
`x i * exp (s x i) + t x i`. -/
@[expose] noncomputable def affineCouplingForward {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < d then x i else x i * Real.exp (s x i) + t x i

/-- Candidate closed-form inverse of `affineCouplingForward`, fixing coordinates `i < d` and
mapping coordinates `i ≥ d` to `exp (-(s y i)) * (y i - t y i)`. -/
@[expose] noncomputable def affineCouplingInverse {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < d then y i else Real.exp (-(s y i)) * (y i - t y i)

theorem affineCouplingForward_def {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) :
    affineCouplingForward d s t x i =
      if i.val < d then x i else x i * Real.exp (s x i) + t x i := rfl

theorem affineCouplingInverse_def {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ) (y : Fin n → ℝ) (i : Fin n) :
    affineCouplingInverse d s t y i =
      if i.val < d then y i else Real.exp (-(s y i)) * (y i - t y i) := rfl

@[simp]
theorem affineCouplingForward_of_lt {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} {i : Fin n} (hi : i.val < d) :
    affineCouplingForward d s t x i = x i := by
  simp [affineCouplingForward_def, hi]

@[simp]
theorem affineCouplingForward_of_le {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    {x : Fin n → ℝ} {i : Fin n} (hi : d ≤ i.val) :
    affineCouplingForward d s t x i = x i * Real.exp (s x i) + t x i := by
  simp [affineCouplingForward_def, Nat.not_lt.mpr hi]

@[simp]
theorem affineCouplingInverse_of_lt {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    {y : Fin n → ℝ} {i : Fin n} (hi : i.val < d) :
    affineCouplingInverse d s t y i = y i := by
  simp [affineCouplingInverse_def, hi]

@[simp]
theorem affineCouplingInverse_of_le {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    {y : Fin n → ℝ} {i : Fin n} (hi : d ≤ i.val) :
    affineCouplingInverse d s t y i = Real.exp (-(s y i)) * (y i - t y i) := by
  simp [affineCouplingInverse_def, Nat.not_lt.mpr hi]

/-- When both `s` and `t` depend only on the first `d` coordinates, `affineCouplingInverse` is a
left inverse to `affineCouplingForward`. -/
theorem affineCouplingInverse_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t) (x : Fin n → ℝ) :
    affineCouplingInverse d s t (affineCouplingForward d s t x) = x := by
  have hprefix : ∀ i : Fin n, i.val < d → affineCouplingForward d s t x i = x i :=
    fun _ hi ↦ affineCouplingForward_of_lt hi
  have hs_eq : s (affineCouplingForward d s t x) = s x := hs _ _ hprefix
  have ht_eq : t (affineCouplingForward d s t x) = t x := ht _ _ hprefix
  funext i
  by_cases hi : i.val < d
  · rw [affineCouplingInverse_of_lt hi, affineCouplingForward_of_lt hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    rw [affineCouplingInverse_of_le hle, affineCouplingForward_of_le hle, hs_eq, ht_eq]
    rw [add_sub_cancel_right, ← mul_assoc, mul_comm (Real.exp (-(s x i))) (x i), mul_assoc,
      ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- When both `s` and `t` depend only on the first `d` coordinates, `affineCouplingInverse` is a
right inverse to `affineCouplingForward`. -/
theorem affineCouplingForward_affineCouplingInverse {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t) (y : Fin n → ℝ) :
    affineCouplingForward d s t (affineCouplingInverse d s t y) = y := by
  have hprefix : ∀ i : Fin n, i.val < d → affineCouplingInverse d s t y i = y i :=
    fun _ hi ↦ affineCouplingInverse_of_lt hi
  have hs_eq : s (affineCouplingInverse d s t y) = s y := hs _ _ hprefix
  have ht_eq : t (affineCouplingInverse d s t y) = t y := ht _ _ hprefix
  funext i
  by_cases hi : i.val < d
  · rw [affineCouplingForward_of_lt hi, affineCouplingInverse_of_lt hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    rw [affineCouplingForward_of_le hle, affineCouplingInverse_of_le hle, hs_eq, ht_eq]
    rw [mul_comm (Real.exp (-(s y i))) (y i - t y i), mul_assoc, ← Real.exp_add, neg_add_cancel,
      Real.exp_zero, mul_one, sub_add_cancel]

/-- The forward affine coupling map is continuous whenever `s` and `t` are continuous. -/
theorem continuous_affineCouplingForward {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    (hcs : Continuous s) (hct : Continuous t) :
    Continuous (affineCouplingForward d s t) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val < d
  · have heq : (fun x ↦ affineCouplingForward d s t x i) = fun x ↦ x i :=
      funext fun _ ↦ affineCouplingForward_of_lt hi
    rw [heq]
    exact continuous_apply i
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have heq : (fun x ↦ affineCouplingForward d s t x i) =
        fun x ↦ x i * Real.exp (s x i) + t x i :=
      funext fun _ ↦ affineCouplingForward_of_le hle
    rw [heq]
    exact ((continuous_apply i).mul
      (Real.continuous_exp.comp ((continuous_apply i).comp hcs))).add
      ((continuous_apply i).comp hct)

/-- The inverse affine coupling map is continuous whenever `s` and `t` are continuous. -/
theorem continuous_affineCouplingInverse {n : ℕ} {d : ℕ} {s t : (Fin n → ℝ) → Fin n → ℝ}
    (hcs : Continuous s) (hct : Continuous t) :
    Continuous (affineCouplingInverse d s t) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val < d
  · have heq : (fun y ↦ affineCouplingInverse d s t y i) = fun y ↦ y i :=
      funext fun _ ↦ affineCouplingInverse_of_lt hi
    rw [heq]
    exact continuous_apply i
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have heq : (fun y ↦ affineCouplingInverse d s t y i) =
        fun y ↦ Real.exp (-(s y i)) * (y i - t y i) :=
      funext fun _ ↦ affineCouplingInverse_of_le hle
    rw [heq]
    exact (Real.continuous_exp.comp ((continuous_apply i).comp hcs).neg).mul
      ((continuous_apply i).sub ((continuous_apply i).comp hct))

/-- Bijection on `Fin n → ℝ` induced by an affine coupling layer whose scale and translation maps
depend only on the first `d` coordinates. -/
@[expose] noncomputable def affineCouplingEquiv {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t) :
    (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := affineCouplingForward d s t
  invFun := affineCouplingInverse d s t
  left_inv := affineCouplingInverse_affineCouplingForward hs ht
  right_inv := affineCouplingForward_affineCouplingInverse hs ht

@[simp]
theorem affineCouplingEquiv_apply {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t) (x : Fin n → ℝ) :
    affineCouplingEquiv d s t hs ht x = affineCouplingForward d s t x := rfl

@[simp]
theorem affineCouplingEquiv_symm_apply {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t) (y : Fin n → ℝ) :
    (affineCouplingEquiv d s t hs ht).symm y = affineCouplingInverse d s t y := rfl

/-- Homeomorphism on `Fin n → ℝ` induced by a continuous affine coupling layer whose scale and
translation maps depend only on the first `d` coordinates. -/
@[expose] noncomputable def affineCouplingHomeomorph {n : ℕ} (d : ℕ)
    (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toEquiv := affineCouplingEquiv d s t hs ht
  continuous_toFun := continuous_affineCouplingForward hcs hct
  continuous_invFun := continuous_affineCouplingInverse hcs hct

@[simp]
theorem affineCouplingHomeomorph_apply {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t) (x : Fin n → ℝ) :
    affineCouplingHomeomorph d s t hs ht hcs hct x = affineCouplingForward d s t x := rfl

@[simp]
theorem affineCouplingHomeomorph_symm_apply {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t) (y : Fin n → ℝ) :
    (affineCouplingHomeomorph d s t hs ht hcs hct).symm y = affineCouplingInverse d s t y := rfl

@[simp]
theorem affineCouplingHomeomorph_toEquiv {n : ℕ} (d : ℕ) (s t : (Fin n → ℝ) → Fin n → ℝ)
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hcs : Continuous s) (hct : Continuous t) :
    (affineCouplingHomeomorph d s t hs ht hcs hct).toEquiv =
      affineCouplingEquiv d s t hs ht := rfl

/-- Closed-form diagonal log-determinant formula for an affine coupling layer: the sum of `s x i`
over all transformed indices `d ≤ i.val`. Proved in `log_abs_det_fderiv_affineCouplingForward` to
equal `Real.log |(fderiv ℝ (affineCouplingForward d s t) x).det|` whenever `s` and `t` are
prefix-dependent and differentiable at `x`. -/
@[expose] def affineCouplingLogDet {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, if d ≤ i.val then s x i else 0

/-- Closed-form diagonal-product determinant formula for an affine coupling layer. Proved in
`det_fderiv_affineCouplingForward` to equal `(fderiv ℝ (affineCouplingForward d s t) x).det`
whenever `s` and `t` are prefix-dependent and differentiable at `x`. -/
@[expose] noncomputable def affineCouplingDet {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, if i.val < d then (1 : ℝ) else Real.exp (s x i)

theorem affineCouplingLogDet_def {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    affineCouplingLogDet d s x = ∑ i : Fin n, if d ≤ i.val then s x i else 0 := rfl

theorem affineCouplingDet_def {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    affineCouplingDet d s x =
      ∏ i : Fin n, if i.val < d then (1 : ℝ) else Real.exp (s x i) := rfl

/-- Symmetric unfolding of `affineCouplingDet` as a diagonal product (see
`det_fderiv_affineCouplingForward` for the theorem identifying this diagonal product with
`(fderiv ℝ (affineCouplingForward d s t) x).det`). -/
theorem prod_diag_eq_affineCouplingDet {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    (∏ i : Fin n, if i.val < d then (1 : ℝ) else Real.exp (s x i)) =
      affineCouplingDet d s x := rfl

/-- The closed-form determinant equals the exponential of the log-determinant. -/
theorem affineCouplingDet_eq_exp_logDet {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ)
    (x : Fin n → ℝ) :
    affineCouplingDet d s x = Real.exp (affineCouplingLogDet d s x) := by
  rw [affineCouplingDet_def, affineCouplingLogDet_def, Real.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  by_cases hi : i.val < d
  · simp [hi, Nat.not_le.mpr hi]
  · simp [hi, Nat.le_of_not_lt hi]

/-- The closed-form determinant of an affine coupling layer is strictly positive everywhere. -/
theorem affineCouplingDet_pos {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    0 < affineCouplingDet d s x := by
  rw [affineCouplingDet_eq_exp_logDet]
  exact Real.exp_pos _

/-- Taking the natural logarithm of `affineCouplingDet` recovers `affineCouplingLogDet`. -/
@[simp]
theorem log_affineCouplingDet {n : ℕ} (d : ℕ) (s : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) :
    Real.log (affineCouplingDet d s x) = affineCouplingLogDet d s x := by
  rw [affineCouplingDet_eq_exp_logDet, Real.log_exp]

/-- The log-determinant depends only on the first `d` coordinates whenever `s` does. -/
theorem affineCouplingLogDet_dependsOnlyOnPrefix {n : ℕ} {d : ℕ}
    {s : (Fin n → ℝ) → Fin n → ℝ} (hs : DependsOnlyOnPrefix d s) :
    DependsOnlyOnPrefix d (affineCouplingLogDet d s) := by
  intro x y hxy
  simp only [affineCouplingLogDet_def, hs x y hxy]

/-- The closed-form determinant depends only on the first `d` coordinates whenever `s` does. -/
theorem affineCouplingDet_dependsOnlyOnPrefix {n : ℕ} {d : ℕ}
    {s : (Fin n → ℝ) → Fin n → ℝ} (hs : DependsOnlyOnPrefix d s) :
    DependsOnlyOnPrefix d (affineCouplingDet d s) := by
  intro x y hxy
  simp only [affineCouplingDet_def, hs x y hxy]

/-- Evaluating `affineCouplingDet` at the forward image leaves it unchanged when `s` depends only
on the first `d` coordinates. -/
theorem affineCouplingDet_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} (hs : DependsOnlyOnPrefix d s) (x : Fin n → ℝ) :
    affineCouplingDet d s (affineCouplingForward d s t x) = affineCouplingDet d s x :=
  affineCouplingDet_dependsOnlyOnPrefix hs _ _ fun _ hi ↦ affineCouplingForward_of_lt hi

/-- The log-determinant is continuous whenever the scale map `s` is continuous. -/
theorem continuous_affineCouplingLogDet {n : ℕ} {d : ℕ} {s : (Fin n → ℝ) → Fin n → ℝ}
    (hcs : Continuous s) : Continuous (affineCouplingLogDet d s) := by
  refine continuous_finsetSum _ fun i _ ↦ ?_
  by_cases hi : d ≤ i.val
  · have heq : (fun x ↦ if d ≤ i.val then s x i else 0) = fun x ↦ s x i :=
      funext fun _ ↦ by simp [hi]
    rw [heq]
    exact (continuous_apply i).comp hcs
  · have heq : (fun x ↦ if d ≤ i.val then s x i else 0) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [hi]
    rw [heq]
    exact continuous_const

/-- The closed-form determinant is continuous whenever the scale map `s` is continuous. -/
theorem continuous_affineCouplingDet {n : ℕ} {d : ℕ} {s : (Fin n → ℝ) → Fin n → ℝ}
    (hcs : Continuous s) : Continuous (affineCouplingDet d s) := by
  have heq : affineCouplingDet d s = fun x ↦ Real.exp (affineCouplingLogDet d s x) :=
    funext (affineCouplingDet_eq_exp_logDet d s)
  rw [heq]
  exact Real.continuous_exp.comp (continuous_affineCouplingLogDet hcs)

/-- The closed-form log-determinant vanishes for a zero-scale (additive) coupling layer. -/
@[simp]
theorem affineCouplingLogDet_zero {n : ℕ} (d : ℕ) (x : Fin n → ℝ) :
    affineCouplingLogDet d (0 : (Fin n → ℝ) → Fin n → ℝ) x = 0 := by
  simp [affineCouplingLogDet_def]

/-- The closed-form determinant equals `1` for a zero-scale (additive) coupling layer (see
`det_fderiv_affineCouplingForward_zero` and `measurePreserving_affineCouplingForward_zero` for the
corresponding Jacobian determinant and Lebesgue volume-preservation theorems). -/
@[simp]
theorem affineCouplingDet_zero {n : ℕ} (d : ℕ) (x : Fin n → ℝ) :
    affineCouplingDet d (0 : (Fin n → ℝ) → Fin n → ℝ) x = 1 := by
  rw [affineCouplingDet_eq_exp_logDet, affineCouplingLogDet_zero, Real.exp_zero]

/-! ### 2b. Fréchet Derivatives, Lower-Triangular Jacobians, and Volume Preservation -/

/-- If `f : (Fin n → ℝ) → E` depends only on the first `d` coordinates and is Fréchet
differentiable at `x`, then `fderiv ℝ f x v = 0` for every direction `v` vanishing on the first
`d` coordinates. -/
theorem fderiv_eq_zero_of_dependsOnlyOnPrefix {n : ℕ} {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {x v : Fin n → ℝ}
    (hf : DependsOnlyOnPrefix d f) (hf' : DifferentiableAt ℝ f x)
    (hv : ∀ i : Fin n, i.val < d → v i = 0) :
    fderiv ℝ f x v = 0 := by
  have hline : HasDerivAt (fun r : ℝ ↦ x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hL0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf'.hasFDerivAt
  have hcomp : HasDerivAt (fun r : ℝ ↦ f (x + r • v)) (fderiv ℝ f x v) 0 :=
    hL0.comp_hasDerivAt 0 hline
  have hconst : (fun r : ℝ ↦ f (x + r • v)) = fun _ ↦ f x := by
    funext r
    refine hf (x + r • v) x fun i hi ↦ ?_
    simp [hv i hi]
  rw [hconst] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (f x))

private lemma fderiv_single_eq_zero_of_dependsOnlyOnPrefix {n : ℕ} {d : ℕ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin n → ℝ) → E} {x : Fin n → ℝ} {j : Fin n}
    (hf : DependsOnlyOnPrefix d f) (hf' : DifferentiableAt ℝ f x) (hj : d ≤ j.val) :
    fderiv ℝ f x (Pi.single j (1 : ℝ)) = 0 := by
  refine fderiv_eq_zero_of_dependsOnlyOnPrefix hf hf' fun i hi ↦ ?_
  have hne : i ≠ j := fun h ↦ by
    subst h
    exact Nat.not_lt.mpr hj hi
  simp [Pi.single_eq_of_ne hne]

private lemma hasFDerivAt_affineCouplingForward_aux {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) :
    HasFDerivAt (affineCouplingForward d s t)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        if i.val < d then
          ContinuousLinearMap.proj (R := ℝ) i
        else
          Real.exp (s x i) • ContinuousLinearMap.proj (R := ℝ) i +
            (x i * Real.exp (s x i)) •
              ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s x)) +
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t x))) x := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i.val < d
  · have hfun : (fun y ↦ affineCouplingForward d s t y i) = fun y ↦ y i :=
      funext fun _ ↦ affineCouplingForward_of_lt hi
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.pi fun k : Fin n ↦
          if k.val < d then
            ContinuousLinearMap.proj (R := ℝ) k
          else
            Real.exp (s x k) • ContinuousLinearMap.proj (R := ℝ) k +
              (x k * Real.exp (s x k)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ s x)) +
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ t x))) =
        ContinuousLinearMap.proj (R := ℝ) i := by
      ext v
      simp [hi]
    rw [hfun, hlin]
    exact hasFDerivAt_apply i x
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hfun : (fun y ↦ affineCouplingForward d s t y i) =
        fun y ↦ y i * Real.exp (s y i) + t y i :=
      funext fun _ ↦ affineCouplingForward_of_le hle
    have hsi : HasFDerivAt (fun y ↦ s y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s x)) x :=
      (hasFDerivAt_pi'.mp hs'.hasFDerivAt) i
    have hti : HasFDerivAt (fun y ↦ t y i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t x)) x :=
      (hasFDerivAt_pi'.mp ht'.hasFDerivAt) i
    have hcoord := ((hasFDerivAt_apply i x).mul hsi.exp).add hti
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.pi fun k : Fin n ↦
          if k.val < d then
            ContinuousLinearMap.proj (R := ℝ) k
          else
            Real.exp (s x k) • ContinuousLinearMap.proj (R := ℝ) k +
              (x k * Real.exp (s x k)) •
                ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ s x)) +
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ t x))) =
        x i • (Real.exp (s x i) • ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s x))) +
          Real.exp (s x i) • ContinuousLinearMap.proj (R := ℝ) i +
          (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.pi_apply, hi, ↓reduceIte, add_apply, smul_apply, smul_eq_mul]
      ring
    rw [hfun, hlin]
    exact hcoord

/-- The forward affine coupling map is Fréchet differentiable at `x` whenever `s` and `t` are. -/
theorem differentiableAt_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) :
    DifferentiableAt ℝ (affineCouplingForward d s t) x :=
  (hasFDerivAt_affineCouplingForward_aux hs' ht').differentiableAt

/-- Explicit coordinatewise formula for the Fréchet derivative of `affineCouplingForward d s t`
at `x`. -/
theorem fderiv_affineCouplingForward_apply {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (affineCouplingForward d s t) x v i =
      if i.val < d then v i
      else v i * Real.exp (s x i) + x i * Real.exp (s x i) * fderiv ℝ s x v i +
        fderiv ℝ t x v i := by
  rw [(hasFDerivAt_affineCouplingForward_aux hs' ht').fderiv]
  by_cases hi : i.val < d
  · simp [hi]
  · simp only [ContinuousLinearMap.pi_apply, hi, ↓reduceIte, add_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
    ring

/-- The standard-basis Jacobian matrix of `affineCouplingForward d s t` at `x` is lower-triangular
whenever `s` and `t` depend only on the first `d` coordinates and are differentiable at `x`. -/
theorem isLowerTriangular_toMatrix'_fderiv_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) :
    (LinearMap.toMatrix' ((fderiv ℝ (affineCouplingForward d s t) x) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i < j := hij
  have hne : i ≠ j := ne_of_lt hij_lt
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (affineCouplingForward d s t) x (Pi.single j (1 : ℝ)) i = 0
  rw [fderiv_affineCouplingForward_apply hs' ht']
  by_cases hi : i.val < d
  · simp [hi, Pi.single_eq_of_ne hne]
  · have hj : d ≤ j.val := le_trans (Nat.le_of_not_lt hi) (Nat.le_of_lt hij_lt)
    have hs0 : fderiv ℝ s x (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix hs hs' hj
    have ht0 : fderiv ℝ t x (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix ht ht' hj
    simp [hi, Pi.single_eq_of_ne hne, hs0, ht0]

/-- The diagonal entries of the standard-basis Jacobian matrix of `affineCouplingForward d s t`
at `x` equal `1` for `i.val < d` and `Real.exp (s x i)` for `d ≤ i.val`. -/
theorem toMatrix'_fderiv_affineCouplingForward_diag {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) (i : Fin n) :
    LinearMap.toMatrix' ((fderiv ℝ (affineCouplingForward d s t) x) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) i i =
      if i.val < d then 1 else Real.exp (s x i) := by
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (affineCouplingForward d s t) x (Pi.single i (1 : ℝ)) i = _
  rw [fderiv_affineCouplingForward_apply hs' ht']
  by_cases hi : i.val < d
  · simp [hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hs0 : fderiv ℝ s x (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix hs hs' hle
    have ht0 : fderiv ℝ t x (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix ht ht' hle
    simp [hi, hs0, ht0]

/-- Triangular Jacobian determinant theorem for affine coupling layers: the determinant of the
Fréchet derivative `fderiv ℝ (affineCouplingForward d s t) x` equals the diagonal product
`affineCouplingDet d s x`. -/
theorem det_fderiv_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) :
    (fderiv ℝ (affineCouplingForward d s t) x).det = affineCouplingDet d s x := by
  change LinearMap.det ((fderiv ℝ (affineCouplingForward d s t) x) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = affineCouplingDet d s x
  rw [← LinearMap.det_toMatrix',
    Matrix.det_of_isLowerTriangular _
      (isLowerTriangular_toMatrix'_fderiv_affineCouplingForward hs ht hs' ht'),
    affineCouplingDet_def]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact toMatrix'_fderiv_affineCouplingForward_diag hs ht hs' ht' i

/-- Log-absolute-determinant theorem for affine coupling layers:
`Real.log |(fderiv ℝ (affineCouplingForward d s t) x).det| = affineCouplingLogDet d s x`. -/
theorem log_abs_det_fderiv_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s x) (ht' : DifferentiableAt ℝ t x) :
    Real.log |(fderiv ℝ (affineCouplingForward d s t) x).det| = affineCouplingLogDet d s x := by
  rw [det_fderiv_affineCouplingForward hs ht hs' ht', abs_of_pos (affineCouplingDet_pos d s x),
    log_affineCouplingDet]

private lemma hasFDerivAt_affineCouplingInverse_aux {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) :
    HasFDerivAt (affineCouplingInverse d s t)
      (ContinuousLinearMap.pi fun i : Fin n ↦
        if i.val < d then
          ContinuousLinearMap.proj (R := ℝ) i
        else
          Real.exp (-(s y i)) •
            (ContinuousLinearMap.proj (R := ℝ) i -
              (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t y)) -
          (Real.exp (-(s y i)) * (y i - t y i)) •
            ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s y))) y := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  by_cases hi : i.val < d
  · have hfun : (fun z ↦ affineCouplingInverse d s t z i) = fun z ↦ z i :=
      funext fun _ ↦ affineCouplingInverse_of_lt hi
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.pi fun k : Fin n ↦
          if k.val < d then
            ContinuousLinearMap.proj (R := ℝ) k
          else
            Real.exp (-(s y k)) •
              (ContinuousLinearMap.proj (R := ℝ) k -
                (ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ t y)) -
            (Real.exp (-(s y k)) * (y k - t y k)) •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ s y))) =
        ContinuousLinearMap.proj (R := ℝ) i := by
      ext v
      simp [hi]
    rw [hfun, hlin]
    exact hasFDerivAt_apply i y
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hfun : (fun z ↦ affineCouplingInverse d s t z i) =
        fun z ↦ Real.exp (-(s z i)) * (z i - t z i) :=
      funext fun _ ↦ affineCouplingInverse_of_le hle
    have hsi : HasFDerivAt (fun z ↦ s z i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s y)) y :=
      (hasFDerivAt_pi'.mp hs'.hasFDerivAt) i
    have hti : HasFDerivAt (fun z ↦ t z i)
        ((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t y)) y :=
      (hasFDerivAt_pi'.mp ht'.hasFDerivAt) i
    have hcoord := hsi.neg.exp.mul ((hasFDerivAt_apply i y).sub hti)
    have hlin : (ContinuousLinearMap.proj (R := ℝ) i).comp
        (ContinuousLinearMap.pi fun k : Fin n ↦
          if k.val < d then
            ContinuousLinearMap.proj (R := ℝ) k
          else
            Real.exp (-(s y k)) •
              (ContinuousLinearMap.proj (R := ℝ) k -
                (ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ t y)) -
            (Real.exp (-(s y k)) * (y k - t y k)) •
              ((ContinuousLinearMap.proj (R := ℝ) k).comp (fderiv ℝ s y))) =
        Real.exp (-(s y i)) •
          (ContinuousLinearMap.proj (R := ℝ) i -
            (ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ t y)) +
          (y i - t y i) •
            (Real.exp (-(s y i)) •
              -((ContinuousLinearMap.proj (R := ℝ) i).comp (fderiv ℝ s y))) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        ContinuousLinearMap.pi_apply, hi, ↓reduceIte, add_apply, sub_apply, smul_apply, neg_apply,
        smul_eq_mul]
      ring
    rw [hfun, hlin]
    exact hcoord

/-- The inverse affine coupling map is Fréchet differentiable at `y` whenever `s` and `t` are. -/
theorem differentiableAt_affineCouplingInverse {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) :
    DifferentiableAt ℝ (affineCouplingInverse d s t) y :=
  (hasFDerivAt_affineCouplingInverse_aux hs' ht').differentiableAt

/-- Explicit coordinatewise formula for the Fréchet derivative of `affineCouplingInverse d s t`
at `y`. -/
theorem fderiv_affineCouplingInverse_apply {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) (v : Fin n → ℝ) (i : Fin n) :
    fderiv ℝ (affineCouplingInverse d s t) y v i =
      if i.val < d then v i
      else Real.exp (-(s y i)) * (v i - fderiv ℝ t y v i) -
        Real.exp (-(s y i)) * (y i - t y i) * fderiv ℝ s y v i := by
  rw [(hasFDerivAt_affineCouplingInverse_aux hs' ht').fderiv]
  by_cases hi : i.val < d
  · simp [hi]
  · simp only [ContinuousLinearMap.pi_apply, hi, ↓reduceIte, sub_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]

/-- The standard-basis Jacobian matrix of `affineCouplingInverse d s t` at `y` is lower-triangular
whenever `s` and `t` depend only on the first `d` coordinates and are differentiable at `y`. -/
theorem isLowerTriangular_toMatrix'_fderiv_affineCouplingInverse {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) :
    (LinearMap.toMatrix' ((fderiv ℝ (affineCouplingInverse d s t) y) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))).IsLowerTriangular := by
  intro i j hij
  have hij_lt : i < j := hij
  have hne : i ≠ j := ne_of_lt hij_lt
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (affineCouplingInverse d s t) y (Pi.single j (1 : ℝ)) i = 0
  rw [fderiv_affineCouplingInverse_apply hs' ht']
  by_cases hi : i.val < d
  · simp [hi, Pi.single_eq_of_ne hne]
  · have hj : d ≤ j.val := le_trans (Nat.le_of_not_lt hi) (Nat.le_of_lt hij_lt)
    have hs0 : fderiv ℝ s y (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix hs hs' hj
    have ht0 : fderiv ℝ t y (Pi.single j (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix ht ht' hj
    simp [hi, Pi.single_eq_of_ne hne, hs0, ht0]

/-- The diagonal entries of the standard-basis Jacobian matrix of `affineCouplingInverse d s t`
at `y` equal `1` for `i.val < d` and `Real.exp (-(s y i))` for `d ≤ i.val`. -/
theorem toMatrix'_fderiv_affineCouplingInverse_diag {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) (i : Fin n) :
    LinearMap.toMatrix' ((fderiv ℝ (affineCouplingInverse d s t) y) :
      (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) i i =
      if i.val < d then 1 else Real.exp (-(s y i)) := by
  rw [LinearMap.toMatrix'_apply]
  change fderiv ℝ (affineCouplingInverse d s t) y (Pi.single i (1 : ℝ)) i = _
  rw [fderiv_affineCouplingInverse_apply hs' ht']
  by_cases hi : i.val < d
  · simp [hi]
  · have hle : d ≤ i.val := Nat.le_of_not_lt hi
    have hs0 : fderiv ℝ s y (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix hs hs' hle
    have ht0 : fderiv ℝ t y (Pi.single i (1 : ℝ)) = 0 :=
      fderiv_single_eq_zero_of_dependsOnlyOnPrefix ht ht' hle
    simp [hi, hs0, ht0]

/-- Exact Jacobian determinant theorem for inverse affine coupling layers: the determinant of the
Fréchet derivative `fderiv ℝ (affineCouplingInverse d s t) y` equals
`(affineCouplingDet d s y)⁻¹`. -/
theorem det_fderiv_affineCouplingInverse {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ} {y : Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : DifferentiableAt ℝ s y) (ht' : DifferentiableAt ℝ t y) :
    (fderiv ℝ (affineCouplingInverse d s t) y).det = (affineCouplingDet d s y)⁻¹ := by
  change LinearMap.det ((fderiv ℝ (affineCouplingInverse d s t) y) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)) = (affineCouplingDet d s y)⁻¹
  rw [← LinearMap.det_toMatrix',
    Matrix.det_of_isLowerTriangular _
      (isLowerTriangular_toMatrix'_fderiv_affineCouplingInverse hs ht hs' ht'),
    affineCouplingDet_def, ← Finset.prod_inv_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [toMatrix'_fderiv_affineCouplingInverse_diag hs ht hs' ht' i]
  by_cases hi : i.val < d
  · simp [hi]
  · simp [hi, Real.exp_neg]

/-- A differentiable zero-scale (additive) coupling layer has unit Fréchet Jacobian determinant
everywhere. -/
theorem det_fderiv_affineCouplingForward_zero {n : ℕ} {d : ℕ}
    {t : (Fin n → ℝ) → Fin n → ℝ} {x : Fin n → ℝ}
    (ht : DependsOnlyOnPrefix d t) (ht' : DifferentiableAt ℝ t x) :
    (fderiv ℝ (affineCouplingForward d 0 t) x).det = 1 := by
  have h0 : DependsOnlyOnPrefix d (0 : (Fin n → ℝ) → Fin n → ℝ) := dependsOnlyOnPrefix_const d 0
  have h0' : DifferentiableAt ℝ (0 : (Fin n → ℝ) → Fin n → ℝ) x :=
    differentiableAt_const (0 : Fin n → ℝ)
  rw [det_fderiv_affineCouplingForward h0 ht h0' ht', affineCouplingDet_zero]

/-- Exact Lebesgue volume-scaling formula for a differentiable affine coupling layer: the measure
of the image of any measurable set `S` is the integral of `affineCouplingDet d s` over `S`. -/
theorem volume_image_affineCouplingForward {n : ℕ} {d : ℕ}
    {s t : (Fin n → ℝ) → Fin n → ℝ}
    (hs : DependsOnlyOnPrefix d s) (ht : DependsOnlyOnPrefix d t)
    (hs' : Differentiable ℝ s) (ht' : Differentiable ℝ t)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    volume (affineCouplingForward d s t '' S) =
      ∫⁻ x in S, ENNReal.ofReal (affineCouplingDet d s x) := by
  have hF := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun x _ ↦
      (differentiableAt_affineCouplingForward (hs' x) (ht' x)).hasFDerivAt.hasFDerivWithinAt)
    (affineCouplingEquiv d s t hs ht).injective.injOn (fun _ ↦ (1 : ℝ≥0∞))
  simp only [setLIntegral_one, mul_one] at hF
  rw [hF]
  refine setLIntegral_congr_fun hS fun x _ ↦ ?_
  rw [det_fderiv_affineCouplingForward hs ht (hs' x) (ht' x),
    abs_of_pos (affineCouplingDet_pos d s x)]

/-- A differentiable zero-scale (additive) coupling layer preserves Lebesgue volume of every
measurable image set. -/
theorem volume_image_affineCouplingForward_zero {n : ℕ} {d : ℕ}
    {t : (Fin n → ℝ) → Fin n → ℝ}
    (ht : DependsOnlyOnPrefix d t) (ht' : Differentiable ℝ t)
    {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    volume (affineCouplingForward d 0 t '' S) = volume S := by
  have h0 : DependsOnlyOnPrefix d (0 : (Fin n → ℝ) → Fin n → ℝ) := dependsOnlyOnPrefix_const d 0
  have h0' : Differentiable ℝ (0 : (Fin n → ℝ) → Fin n → ℝ) := differentiable_const (0 : Fin n → ℝ)
  rw [volume_image_affineCouplingForward h0 ht h0' ht' hS]
  simp [affineCouplingDet_zero]

/-- Pushing forward Lebesgue measure on `Fin n → ℝ` by a differentiable zero-scale (additive)
coupling layer leaves Lebesgue measure invariant. -/
theorem map_volume_affineCouplingForward_zero {n : ℕ} {d : ℕ}
    {t : (Fin n → ℝ) → Fin n → ℝ}
    (ht : DependsOnlyOnPrefix d t) (ht' : Differentiable ℝ t) :
    Measure.map (affineCouplingForward d 0 t) volume = volume := by
  have h0 : DependsOnlyOnPrefix d (0 : (Fin n → ℝ) → Fin n → ℝ) := dependsOnlyOnPrefix_const d 0
  have h0' : Differentiable ℝ (0 : (Fin n → ℝ) → Fin n → ℝ) := differentiable_const (0 : Fin n → ℝ)
  have hmeas : Measurable (affineCouplingForward d 0 t) :=
    (continuous_affineCouplingForward continuous_const ht'.continuous).measurable
  ext S hS
  rw [Measure.map_apply hmeas hS]
  let e := affineCouplingEquiv d 0 t h0 ht
  have hpre : affineCouplingForward d 0 t ⁻¹' S = affineCouplingInverse d 0 t '' S := by
    ext x
    constructor
    · intro hx
      exact ⟨affineCouplingForward d 0 t x, hx,
        affineCouplingInverse_affineCouplingForward h0 ht x⟩
    · rintro ⟨y, hy, rfl⟩
      change affineCouplingForward d 0 t (affineCouplingInverse d 0 t y) ∈ S
      rw [affineCouplingForward_affineCouplingInverse h0 ht y]
      exact hy
  rw [hpre]
  have hG := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS
    (fun y _ ↦
      (differentiableAt_affineCouplingInverse (h0' y) (ht' y)).hasFDerivAt.hasFDerivWithinAt)
    e.symm.injective.injOn (fun _ ↦ (1 : ℝ≥0∞))
  simp only [setLIntegral_one, mul_one] at hG
  rw [hG]
  have h1 : ∀ y ∈ S, ENNReal.ofReal |(fderiv ℝ (affineCouplingInverse d 0 t) y).det| = 1 := by
    intro y _
    rw [det_fderiv_affineCouplingInverse h0 ht (h0' y) (ht' y), affineCouplingDet_zero]
    simp
  rw [setLIntegral_congr_fun hS h1, setLIntegral_one]

/-- A differentiable zero-scale (additive) coupling layer is Lebesgue volume-preserving. -/
theorem measurePreserving_affineCouplingForward_zero {n : ℕ} {d : ℕ}
    {t : (Fin n → ℝ) → Fin n → ℝ}
    (ht : DependsOnlyOnPrefix d t) (ht' : Differentiable ℝ t) :
    MeasurePreserving (affineCouplingForward d 0 t) volume volume :=
  ⟨(continuous_affineCouplingForward continuous_const ht'.continuous).measurable,
    map_volume_affineCouplingForward_zero ht ht'⟩

/-! ### 3. Coordinate Permutation Layers -/

/-- Coordinate permutation layer acting on `Fin n → ℝ` by `x ↦ (fun i ↦ x (σ i))`. -/
@[expose] def permLayerFun {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ x (σ i)

theorem permLayerFun_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (i : Fin n) :
    permLayerFun σ x i = x (σ i) := rfl

/-- Every coordinate permutation layer is continuous. -/
theorem continuous_permLayerFun {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    Continuous (permLayerFun σ) :=
  continuous_pi fun i ↦ continuous_apply (σ i)

/-- Bijection on `Fin n → ℝ` induced by a coordinate permutation `σ`, with exact inverse
`permLayerFun σ⁻¹`. -/
@[expose] def permLayerEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := permLayerFun σ
  invFun := permLayerFun σ⁻¹
  left_inv x := funext fun i ↦ by simp [permLayerFun_def]
  right_inv y := funext fun i ↦ by simp [permLayerFun_def]

@[simp]
theorem permLayerEquiv_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permLayerEquiv σ x = permLayerFun σ x := rfl

@[simp]
theorem permLayerEquiv_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    (permLayerEquiv σ).symm y = permLayerFun σ⁻¹ y := rfl

/-- The identity permutation induces the identity equivalence. -/
@[simp]
theorem permLayerEquiv_one {n : ℕ} :
    permLayerEquiv (1 : Equiv.Perm (Fin n)) = Equiv.refl (Fin n → ℝ) := by
  ext x i
  rfl

/-- Multiplication of permutations corresponds to left-to-right composition of permutation
layers. -/
theorem permLayerEquiv_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLayerEquiv (σ * τ) = (permLayerEquiv σ).trans (permLayerEquiv τ) := by
  ext x i
  rfl

/-- The inverse of `permLayerEquiv σ` equals `permLayerEquiv σ⁻¹`. -/
theorem permLayerEquiv_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLayerEquiv σ).symm = permLayerEquiv σ⁻¹ := by
  ext y i
  rfl

/-- Homeomorphism on `Fin n → ℝ` induced by a coordinate permutation `σ`. -/
@[expose] def permLayerHomeomorph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toEquiv := permLayerEquiv σ
  continuous_toFun := continuous_permLayerFun σ
  continuous_invFun := continuous_permLayerFun σ⁻¹

@[simp]
theorem permLayerHomeomorph_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    permLayerHomeomorph σ x = permLayerFun σ x := rfl

@[simp]
theorem permLayerHomeomorph_symm_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Fin n → ℝ) :
    (permLayerHomeomorph σ).symm y = permLayerFun σ⁻¹ y := rfl

@[simp]
theorem permLayerHomeomorph_toEquiv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLayerHomeomorph σ).toEquiv = permLayerEquiv σ := rfl

/-- The identity permutation induces the identity homeomorphism. -/
@[simp]
theorem permLayerHomeomorph_one {n : ℕ} :
    permLayerHomeomorph (1 : Equiv.Perm (Fin n)) = Homeomorph.refl (Fin n → ℝ) := by
  ext x i
  rfl

/-- Multiplication of permutations corresponds to left-to-right composition of permutation
homeomorphisms. -/
theorem permLayerHomeomorph_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    permLayerHomeomorph (σ * τ) = (permLayerHomeomorph σ).trans (permLayerHomeomorph τ) := by
  ext x i
  rfl

/-- The inverse of `permLayerHomeomorph σ` equals `permLayerHomeomorph σ⁻¹`. -/
theorem permLayerHomeomorph_symm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (permLayerHomeomorph σ).symm = permLayerHomeomorph σ⁻¹ := by
  ext y i
  rfl

/-! ### 4. Alternating Invertible Network Composition -/

/-- Left-to-right composition of a finite list of self-equivalences on `α`. -/
@[expose] def composeEquivList {α : Type*} : List (α ≃ α) → (α ≃ α)
  | [] => Equiv.refl α
  | e :: es => e.trans (composeEquivList es)

@[simp]
theorem composeEquivList_nil {α : Type*} :
    composeEquivList ([] : List (α ≃ α)) = Equiv.refl α := rfl

@[simp]
theorem composeEquivList_cons {α : Type*} (e : α ≃ α) (es : List (α ≃ α)) :
    composeEquivList (e :: es) = e.trans (composeEquivList es) := rfl

@[simp]
theorem composeEquivList_append {α : Type*} (es₁ es₂ : List (α ≃ α)) :
    composeEquivList (es₁ ++ es₂) = (composeEquivList es₁).trans (composeEquivList es₂) := by
  induction es₁ with
  | nil => simp
  | cons e es ih => simp [ih, Equiv.trans_assoc]

/-- The inverse of a composed list of equivalences is the composition of the reversed list of
inverses. -/
theorem composeEquivList_symm_eq {α : Type*} (es : List (α ≃ α)) :
    (composeEquivList es).symm = composeEquivList (es.reverse.map Equiv.symm) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    simp [ih, Equiv.symm_trans]

/-- Left-to-right composition of a finite list of self-homeomorphisms on `α`. -/
@[expose] def composeHomeomorphList {α : Type*} [TopologicalSpace α] : List (α ≃ₜ α) → (α ≃ₜ α)
  | [] => Homeomorph.refl α
  | h :: hs => h.trans (composeHomeomorphList hs)

@[simp]
theorem composeHomeomorphList_nil {α : Type*} [TopologicalSpace α] :
    composeHomeomorphList ([] : List (α ≃ₜ α)) = Homeomorph.refl α := rfl

@[simp]
theorem composeHomeomorphList_cons {α : Type*} [TopologicalSpace α]
    (h : α ≃ₜ α) (hs : List (α ≃ₜ α)) :
    composeHomeomorphList (h :: hs) = h.trans (composeHomeomorphList hs) := rfl

@[simp]
theorem composeHomeomorphList_append {α : Type*} [TopologicalSpace α]
    (hs₁ hs₂ : List (α ≃ₜ α)) :
    composeHomeomorphList (hs₁ ++ hs₂) =
      (composeHomeomorphList hs₁).trans (composeHomeomorphList hs₂) := by
  induction hs₁ with
  | nil =>
    ext x
    simp
  | cons h hs ih =>
    ext x
    simp [ih]

/-- The inverse of a composed list of homeomorphisms is the composition of the reversed list of
inverses. -/
theorem composeHomeomorphList_symm_eq {α : Type*} [TopologicalSpace α] (hs : List (α ≃ₜ α)) :
    (composeHomeomorphList hs).symm = composeHomeomorphList (hs.reverse.map Homeomorph.symm) := by
  induction hs with
  | nil => simp
  | cons h hs ih =>
    ext x
    simp [ih]

/-- The underlying equivalence of a composed list of homeomorphisms equals the equivalence
composition of their underlying equivalences. -/
@[simp]
theorem composeHomeomorphList_toEquiv {α : Type*} [TopologicalSpace α] (hs : List (α ≃ₜ α)) :
    (composeHomeomorphList hs).toEquiv = composeEquivList (hs.map Homeomorph.toEquiv) := by
  induction hs with
  | nil => rfl
  | cons h hs ih =>
    ext x
    change (composeHomeomorphList hs) (h x) =
      (composeEquivList (hs.map Homeomorph.toEquiv)) (h x)
    rw [← ih]
    rfl

/-! ### 5. Zero-Padded Dimension Augmentation -/

/-- Canonical zero-padded embedding of `Fin m → ℝ` into `Fin n → ℝ` for `m ≤ n`, copying the
first `m` coordinates and padding indices `m ≤ i.val` with `0`. -/
@[expose] def zeroPadEmbed {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (i : Fin n) : ℝ :=
  Fin.addCases x (fun _ : Fin (n - m) ↦ (0 : ℝ)) (i.cast (Nat.add_sub_of_le hmn).symm)

/-- Prefix projection from `Fin n → ℝ` onto the first `m` coordinates for `m ≤ n`. -/
@[expose] def coordPrefix {m n : ℕ} (hmn : m ≤ n) (y : Fin n → ℝ) (i : Fin m) : ℝ :=
  y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩

/-- Zero-padded augmentation of a subset `S ⊆ (Fin m → ℝ)` inside `Fin n → ℝ`. -/
@[expose] def augSet {m n : ℕ} (hmn : m ≤ n) (S : Set (Fin m → ℝ)) : Set (Fin n → ℝ) :=
  zeroPadEmbed hmn '' S

theorem zeroPadEmbed_def {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) (i : Fin n) :
    zeroPadEmbed hmn x i = if h : i.val < m then x ⟨i.val, h⟩ else 0 := by
  simp only [zeroPadEmbed, Fin.addCases, Fin.val_cast]
  split_ifs
  · rfl
  · simp

theorem coordPrefix_def {m n : ℕ} (hmn : m ≤ n) (y : Fin n → ℝ) (i : Fin m) :
    coordPrefix hmn y i = y ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ := rfl

theorem augSet_def {m n : ℕ} (hmn : m ≤ n) (S : Set (Fin m → ℝ)) :
    augSet hmn S = zeroPadEmbed hmn '' S := rfl

@[simp]
theorem zeroPadEmbed_of_lt {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) {i : Fin n} (hi : i.val < m) :
    zeroPadEmbed hmn x i = x ⟨i.val, hi⟩ := by
  simp [zeroPadEmbed_def, hi]

@[simp]
theorem zeroPadEmbed_of_le {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) {i : Fin n} (hi : m ≤ i.val) :
    zeroPadEmbed hmn x i = 0 := by
  simp [zeroPadEmbed_def, Nat.not_lt.mpr hi]

/-- Projecting the first `m` coordinates of a zero-padded vector recovers the original vector. -/
@[simp]
theorem coordPrefix_zeroPadEmbed {m n : ℕ} (hmn : m ≤ n) (x : Fin m → ℝ) :
    coordPrefix hmn (zeroPadEmbed hmn x) = x := by
  funext i
  rw [coordPrefix_def, zeroPadEmbed_of_lt hmn x i.isLt]

/-- The zero-padded embedding is injective. -/
theorem zeroPadEmbed_injective {m n : ℕ} (hmn : m ≤ n) :
    Function.Injective (zeroPadEmbed hmn) :=
  Function.LeftInverse.injective (coordPrefix_zeroPadEmbed hmn)

/-- Zero embeds to zero under `zeroPadEmbed`. -/
@[simp]
theorem zeroPadEmbed_zero {m n : ℕ} (hmn : m ≤ n) :
    zeroPadEmbed hmn 0 = 0 := by
  funext i
  by_cases hi : i.val < m
  · simp [hi]
  · simp [Nat.le_of_not_lt hi]

/-- The prefix projection maps zero to zero. -/
@[simp]
theorem coordPrefix_zero {m n : ℕ} (hmn : m ≤ n) :
    coordPrefix hmn 0 = 0 := rfl

/-- Zero-padded embedding preserves vector addition. -/
theorem zeroPadEmbed_add {m n : ℕ} (hmn : m ≤ n) (x y : Fin m → ℝ) :
    zeroPadEmbed hmn (x + y) = zeroPadEmbed hmn x + zeroPadEmbed hmn y := by
  funext i
  by_cases hi : i.val < m
  · simp [hi]
  · simp [Nat.le_of_not_lt hi]

/-- Zero-padded embedding preserves scalar multiplication. -/
theorem zeroPadEmbed_smul {m n : ℕ} (hmn : m ≤ n) (c : ℝ) (x : Fin m → ℝ) :
    zeroPadEmbed hmn (c • x) = c • zeroPadEmbed hmn x := by
  funext i
  by_cases hi : i.val < m
  · simp [hi]
  · simp [Nat.le_of_not_lt hi]

/-- A vector whose trailing coordinates vanish equals the zero-padded embedding of its prefix. -/
theorem zeroPadEmbed_coordPrefix_of_tail_zero {m n : ℕ} (hmn : m ≤ n) {y : Fin n → ℝ}
    (hy : ∀ i : Fin n, m ≤ i.val → y i = 0) :
    zeroPadEmbed hmn (coordPrefix hmn y) = y := by
  funext i
  by_cases hi : i.val < m
  · rw [zeroPadEmbed_of_lt hmn _ hi, coordPrefix_def]
  · have hle : m ≤ i.val := Nat.le_of_not_lt hi
    rw [zeroPadEmbed_of_le hmn _ hle, hy i hle]

/-- The zero-padded embedding is continuous. -/
theorem continuous_zeroPadEmbed {m n : ℕ} (hmn : m ≤ n) :
    Continuous (zeroPadEmbed hmn) := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i.val < m
  · have heq : (fun x ↦ zeroPadEmbed hmn x i) = fun x ↦ x ⟨i.val, hi⟩ :=
      funext fun x ↦ zeroPadEmbed_of_lt hmn x hi
    rw [heq]
    exact continuous_apply (⟨i.val, hi⟩ : Fin m)
  · have hle : m ≤ i.val := Nat.le_of_not_lt hi
    have heq : (fun x ↦ zeroPadEmbed hmn x i) = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ zeroPadEmbed_of_le hmn x hle
    rw [heq]
    exact continuous_const

/-- The prefix projection is continuous. -/
theorem continuous_coordPrefix {m n : ℕ} (hmn : m ≤ n) :
    Continuous (coordPrefix hmn) :=
  continuous_pi fun i ↦ continuous_apply (⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩ : Fin n)

/-- Membership characterization for `augSet`: a vector lies in `augSet hmn S` if and only if its
first `m` coordinates lie in `S` and all remaining coordinates vanish. -/
theorem mem_augSet_iff {m n : ℕ} (hmn : m ≤ n) {S : Set (Fin m → ℝ)} {y : Fin n → ℝ} :
    y ∈ augSet hmn S ↔ coordPrefix hmn y ∈ S ∧ ∀ i : Fin n, m ≤ i.val → y i = 0 := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨?_, fun i hi ↦ zeroPadEmbed_of_le hmn x hi⟩
    rw [coordPrefix_zeroPadEmbed]
    exact hx
  · rintro ⟨hmem, hzero⟩
    exact ⟨coordPrefix hmn y, hmem, zeroPadEmbed_coordPrefix_of_tail_zero hmn hzero⟩

/-- A zero-padded vector lies in `augSet hmn S` if and only if the original vector lies in `S`. -/
theorem zeroPadEmbed_mem_augSet_iff {m n : ℕ} (hmn : m ≤ n) {S : Set (Fin m → ℝ)}
    {x : Fin m → ℝ} : zeroPadEmbed hmn x ∈ augSet hmn S ↔ x ∈ S := by
  rw [mem_augSet_iff, coordPrefix_zeroPadEmbed]
  exact and_iff_left fun i hi ↦ zeroPadEmbed_of_le hmn x hi

/-- The range of `zeroPadEmbed` is a closed subspace of `Fin n → ℝ`. -/
theorem isClosed_range_zeroPadEmbed {m n : ℕ} (hmn : m ≤ n) :
    IsClosed (Set.range (zeroPadEmbed hmn)) := by
  have hrange : Set.range (zeroPadEmbed hmn) =
      ⋂ i : {i : Fin n // m ≤ i.val}, {y : Fin n → ℝ | y i.val = 0} := by
    ext y
    simp only [Set.mem_range, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨x, rfl⟩ ⟨i, hi⟩
      exact zeroPadEmbed_of_le hmn x hi
    · intro hy
      exact ⟨coordPrefix hmn y, zeroPadEmbed_coordPrefix_of_tail_zero hmn fun i hi ↦ hy ⟨i, hi⟩⟩
  rw [hrange]
  exact isClosed_iInter fun i ↦ isClosed_eq (continuous_apply i.val) continuous_const

/-- The zero-padded embedding is a closed topological embedding. -/
theorem isClosedEmbedding_zeroPadEmbed {m n : ℕ} (hmn : m ≤ n) :
    Topology.IsClosedEmbedding (zeroPadEmbed hmn) :=
  ⟨Function.LeftInverse.isEmbedding (coordPrefix_zeroPadEmbed hmn)
    (continuous_coordPrefix hmn) (continuous_zeroPadEmbed hmn),
    isClosed_range_zeroPadEmbed hmn⟩

/-- Zero-padded augmentation preserves compactness. -/
theorem isCompact_augSet {m n : ℕ} (hmn : m ≤ n) {S : Set (Fin m → ℝ)} (hS : IsCompact S) :
    IsCompact (augSet hmn S) :=
  hS.image (continuous_zeroPadEmbed hmn)

/-- Zero-padded augmentation preserves connectedness. -/
theorem isConnected_augSet {m n : ℕ} (hmn : m ≤ n) {S : Set (Fin m → ℝ)} (hS : IsConnected S) :
    IsConnected (augSet hmn S) :=
  hS.image (zeroPadEmbed hmn) (continuous_zeroPadEmbed hmn).continuousOn

/-! ### 6. Nontrivial Witnesses on `Fin 2 → ℝ` -/

/-- Explicit scale map on `Fin 2 → ℝ` with split index `d = 1`: `s x = ![0, x 0]`. -/
@[expose] def exampleCouplingScale (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then x 0 else 0

/-- Explicit translation map on `Fin 2 → ℝ` with split index `d = 1`: `t x = ![0, (x 0) ^ 2]`. -/
@[expose] def exampleCouplingShift (x : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  if i = 1 then (x 0) ^ 2 else 0

theorem exampleCouplingScale_def (x : Fin 2 → ℝ) (i : Fin 2) :
    exampleCouplingScale x i = if i = 1 then x 0 else 0 := rfl

theorem exampleCouplingShift_def (x : Fin 2 → ℝ) (i : Fin 2) :
    exampleCouplingShift x i = if i = 1 then (x 0) ^ 2 else 0 := rfl

/-- `exampleCouplingScale` depends only on the first coordinate (`d = 1`). -/
theorem exampleCouplingScale_dependsOnlyOnPrefix :
    DependsOnlyOnPrefix 1 exampleCouplingScale := by
  intro x y hxy
  have h0 : x 0 = y 0 := hxy 0 Nat.zero_lt_one
  funext i
  simp [exampleCouplingScale_def, h0]

/-- `exampleCouplingShift` depends only on the first coordinate (`d = 1`). -/
theorem exampleCouplingShift_dependsOnlyOnPrefix :
    DependsOnlyOnPrefix 1 exampleCouplingShift := by
  intro x y hxy
  have h0 : x 0 = y 0 := hxy 0 Nat.zero_lt_one
  funext i
  simp [exampleCouplingShift_def, h0]

/-- `exampleCouplingScale` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_exampleCouplingScale : Continuous exampleCouplingScale := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    simpa [exampleCouplingScale_def] using continuous_apply (0 : Fin 2)
  · have heq : (fun x ↦ exampleCouplingScale x i) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [exampleCouplingScale_def, hi]
    rw [heq]
    exact continuous_const

/-- `exampleCouplingShift` is continuous on `Fin 2 → ℝ`. -/
theorem continuous_exampleCouplingShift : Continuous exampleCouplingShift := by
  refine continuous_pi fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    have heq : (fun x ↦ exampleCouplingShift x 1) = fun x ↦ x 0 * x 0 :=
      funext fun _ ↦ by simp [exampleCouplingShift_def, sq]
    rw [heq]
    exact (continuous_apply (0 : Fin 2)).mul (continuous_apply (0 : Fin 2))
  · have heq : (fun x ↦ exampleCouplingShift x i) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [exampleCouplingShift_def, hi]
    rw [heq]
    exact continuous_const

/-- Explicit nonlinear affine coupling homeomorphism `(x₀, x₁) ↦ (x₀, x₁ * exp x₀ + x₀ ^ 2)` on
`Fin 2 → ℝ`. -/
noncomputable def exampleCouplingHomeomorph : (Fin 2 → ℝ) ≃ₜ (Fin 2 → ℝ) :=
  affineCouplingHomeomorph 1 exampleCouplingScale exampleCouplingShift
    exampleCouplingScale_dependsOnlyOnPrefix exampleCouplingShift_dependsOnlyOnPrefix
    continuous_exampleCouplingScale continuous_exampleCouplingShift

/-- First coordinate of `exampleCouplingHomeomorph`. -/
theorem exampleCouplingHomeomorph_apply_zero (x : Fin 2 → ℝ) :
    exampleCouplingHomeomorph x 0 = x 0 := by
  change affineCouplingForward 1 exampleCouplingScale exampleCouplingShift x 0 = x 0
  exact affineCouplingForward_of_lt (by decide : (0 : Fin 2).val < 1)

/-- Second coordinate of `exampleCouplingHomeomorph`. -/
theorem exampleCouplingHomeomorph_apply_one (x : Fin 2 → ℝ) :
    exampleCouplingHomeomorph x 1 = x 1 * Real.exp (x 0) + (x 0) ^ 2 := by
  change affineCouplingForward 1 exampleCouplingScale exampleCouplingShift x 1 = _
  rw [affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)]
  simp [exampleCouplingScale_def, exampleCouplingShift_def]

/-- `exampleCouplingHomeomorph` is nonlinear (it fails additivity). -/
theorem exampleCouplingHomeomorph_not_additive :
    ¬ ∀ x y : Fin 2 → ℝ,
      exampleCouplingHomeomorph (x + y) =
        exampleCouplingHomeomorph x + exampleCouplingHomeomorph y := by
  intro hadd
  let x : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have h1 := congrFun (hadd x x) 1
  simp only [Pi.add_apply, exampleCouplingHomeomorph_apply_one] at h1
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = 0 := rfl
  rw [hx0, hx1] at h1
  norm_num at h1

/-- The closed-form log-determinant of `exampleCouplingScale` at `x` equals `x 0`. -/
theorem affineCouplingLogDet_exampleCouplingScale (x : Fin 2 → ℝ) :
    affineCouplingLogDet 1 exampleCouplingScale x = x 0 := by
  rw [affineCouplingLogDet_def, Fin.sum_univ_two]
  simp [exampleCouplingScale_def]

/-- The closed-form determinant of `exampleCouplingScale` at `x` equals `Real.exp (x 0)`. -/
theorem affineCouplingDet_exampleCouplingScale (x : Fin 2 → ℝ) :
    affineCouplingDet 1 exampleCouplingScale x = Real.exp (x 0) := by
  rw [affineCouplingDet_eq_exp_logDet, affineCouplingLogDet_exampleCouplingScale]

/-- The closed-form determinant of `exampleCouplingScale` is nontrivial (non-unit at `x = 1`). -/
theorem exists_affineCouplingDet_exampleCouplingScale_ne_one :
    ∃ x : Fin 2 → ℝ, affineCouplingDet 1 exampleCouplingScale x ≠ 1 := by
  refine ⟨fun _ ↦ 1, ?_⟩
  rw [affineCouplingDet_exampleCouplingScale]
  simp

/-- `exampleCouplingScale` is Fréchet differentiable everywhere on `Fin 2 → ℝ`. -/
theorem differentiable_exampleCouplingScale : Differentiable ℝ exampleCouplingScale := by
  intro x
  refine differentiableAt_pi.mpr fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    have heq : (fun y ↦ exampleCouplingScale y 1) = fun y ↦ y 0 :=
      funext fun _ ↦ by simp [exampleCouplingScale_def]
    rw [heq]
    exact (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).differentiableAt
  · have heq : (fun y ↦ exampleCouplingScale y i) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [exampleCouplingScale_def, hi]
    rw [heq]
    exact differentiableAt_const (0 : ℝ)

/-- `exampleCouplingShift` is Fréchet differentiable everywhere on `Fin 2 → ℝ`. -/
theorem differentiable_exampleCouplingShift : Differentiable ℝ exampleCouplingShift := by
  intro x
  refine differentiableAt_pi.mpr fun i ↦ ?_
  by_cases hi : i = 1
  · subst hi
    have heq : (fun y ↦ exampleCouplingShift y 1) = fun y ↦ y 0 * y 0 :=
      funext fun _ ↦ by simp [exampleCouplingShift_def, sq]
    rw [heq]
    exact ((hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).differentiableAt).mul
      (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) x).differentiableAt
  · have heq : (fun y ↦ exampleCouplingShift y i) = fun _ ↦ (0 : ℝ) :=
      funext fun _ ↦ by simp [exampleCouplingShift_def, hi]
    rw [heq]
    exact differentiableAt_const (0 : ℝ)

/-- The actual Fréchet Jacobian determinant of `exampleCouplingHomeomorph` at `x` equals
`Real.exp (x 0)`. -/
theorem det_fderiv_exampleCouplingHomeomorph (x : Fin 2 → ℝ) :
    (fderiv ℝ exampleCouplingHomeomorph x).det = Real.exp (x 0) := by
  have hfun : (exampleCouplingHomeomorph : (Fin 2 → ℝ) → Fin 2 → ℝ) =
      affineCouplingForward 1 exampleCouplingScale exampleCouplingShift := rfl
  rw [hfun,
    det_fderiv_affineCouplingForward exampleCouplingScale_dependsOnlyOnPrefix
      exampleCouplingShift_dependsOnlyOnPrefix (differentiable_exampleCouplingScale x)
      (differentiable_exampleCouplingShift x),
    affineCouplingDet_exampleCouplingScale]

/-- The log-absolute-determinant of the Fréchet derivative of `exampleCouplingHomeomorph` at `x`
equals `x 0`. -/
theorem log_abs_det_fderiv_exampleCouplingHomeomorph (x : Fin 2 → ℝ) :
    Real.log |(fderiv ℝ exampleCouplingHomeomorph x).det| = x 0 := by
  rw [det_fderiv_exampleCouplingHomeomorph, abs_of_pos (Real.exp_pos _), Real.log_exp]

/-- Negative witness: a map on `Fin 2 → ℝ` depending on index `1` fails `DependsOnlyOnPrefix 1`. -/
theorem not_dependsOnlyOnPrefix_coordOne :
    ¬ DependsOnlyOnPrefix 1 (fun (x : Fin 2 → ℝ) (_ : Fin 2) ↦ x 1) := by
  intro hdep
  let x : Fin 2 → ℝ := fun _ ↦ 0
  let y : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  have hprefix : ∀ i : Fin 2, i.val < 1 → x i = y i := by
    intro i hi
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    subst hi0
    rfl
  have hxy := congrFun (hdep x y hprefix) 0
  norm_num [x, y] at hxy

/-- Sharpness witness: when the scale map depends on index `1` (violating `DependsOnlyOnPrefix 1`),
`affineCouplingInverse` fails to be a left inverse to `affineCouplingForward`. -/
theorem affineCouplingInverse_ne_of_not_prefix :
    let s : (Fin 2 → ℝ) → Fin 2 → ℝ := fun x _ ↦ x 1
    let t : (Fin 2 → ℝ) → Fin 2 → ℝ := 0
    ∃ x : Fin 2 → ℝ, affineCouplingInverse 1 s t (affineCouplingForward 1 s t x) ≠ x := by
  intro s t
  let x : Fin 2 → ℝ := fun i ↦ if i = 1 then 1 else 0
  refine ⟨x, ?_⟩
  intro heq
  have h1 := congrFun heq 1
  rw [affineCouplingInverse_of_le (by decide : 1 ≤ (1 : Fin 2).val),
    affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)] at h1
  have hx1 : x 1 = 1 := rfl
  have ht0 : t (affineCouplingForward 1 s t x) 1 = 0 := rfl
  have hs_fwd : s (affineCouplingForward 1 s t x) 1 = Real.exp 1 := by
    change affineCouplingForward 1 s t x 1 = Real.exp 1
    rw [affineCouplingForward_of_le (by decide : 1 ≤ (1 : Fin 2).val)]
    simp [s, t, hx1]
  have hs_x : s x 1 = 1 := rfl
  have ht_x : t x 1 = 0 := rfl
  rw [hs_fwd, ht0, hx1, hs_x, ht_x, one_mul, add_zero, sub_zero, ← Real.exp_add] at h1
  have harg : -(Real.exp 1) + 1 = 0 :=
    Real.exp_injective (by simpa [Real.exp_zero] using h1)
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  linarith

end PaperLib.Analysis
