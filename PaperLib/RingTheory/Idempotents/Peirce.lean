module

public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RingTheory.Idempotents.Corner.Basic
public import TauCeti.RingTheory.Idempotents.Triangular

import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RingTheory.Idempotents.Hom

/-!
# Two-Sided Peirce Matrix Decompositions and Matrix Ring Reconstruction

Let `k` be a semiring and `A` be a semiring or ring with a compatible `k`-module action
(`[SMulCommClass k A A] [IsScalarTower k A A]`). Building on `TauCeti.cornerSubmodule`,
`IsIdempotentElem.Corner`, `TauCeti.cornerToSpanSingletonHom`, and
`CompleteOrthogonalIdempotents.mul_mul_mul_eq_sum`, this module develops bilinear multiplication of
Peirce corners, corner bimodules, two-sided Peirce direct-sum decompositions, triangularity and
centrality criteria, matrix units, and Lam's matrix ring reconstruction theorem.

## Main declarations

* `IsIdempotentElem.mul_eq_zero_of_mul_eq_zero`, `OrthogonalIdempotents.mul_eq_zero_of_ne`,
  `IsIdempotentElem.mul_mem_cornerSubmodule`, `OrthogonalIdempotents.mul_mem_cornerSubmodule`,
  `IsIdempotentElem.cornerSubmoduleMul`, `OrthogonalIdempotents.cornerSubmoduleMul`
* `IsIdempotentElem.instModuleCornerCornerSubmodule`,
  `IsIdempotentElem.instModuleCornerOpCornerSubmodule`,
  `IsIdempotentElem.instSMulCommClassCornerCornerOp`
* `CompleteOrthogonalIdempotents.sum_sum_mul_mul`,
  `CompleteOrthogonalIdempotents.peirceLinearEquiv`,
  `CompleteOrthogonalIdempotents.peirceProdLinearEquiv`,
  `CompleteOrthogonalIdempotents.isInternal_cornerSubmodule`,
  `CompleteOrthogonalIdempotents.finrank_eq_sum_sum_finrank_cornerSubmodule`
* `IsIdempotentElem.peirceFourLinearEquiv`,
  `IsIdempotentElem.isTwoSided_span_singleton_iff_cornerSubmodule_eq_bot`,
  `IsIdempotentElem.mem_center_iff_cornerSubmodule_eq_bot`, `Matrix.upperTriFin2DiagSnd`,
  `Matrix.isTwoSided_span_upperTriFin2DiagSnd`, `Matrix.upperTriFin2DiagSnd_notMem_center`
* `Ring.IsMatrixUnits`, `Matrix.isMatrixUnits_single`, `Matrix.not_isMatrixUnits_zero`,
  `Matrix.not_isMatrixUnits_const_one`, `Ring.IsMatrixUnits.ringEquivMatrixCorner`,
  `Ring.IsMatrixUnits.algEquivMatrixCorner`,
  `CompleteOrthogonalIdempotents.exists_isMatrixUnits_iff`
-/

@[expose] public section

open MulOpposite

/-! ### 1. Bilinear Corner Multiplication and Corner Bimodule Structure -/

namespace IsIdempotentElem

section NonUnitalCornerMul
variable {k A : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

/-- If idempotents `f, f' : A` satisfy `f * f' = 0`, then `x ∈ e A f` and `y ∈ f' A g` satisfy
`x * y = 0`. -/
theorem mul_eq_zero_of_mul_eq_zero {e f f' g x y : A} (hf : IsIdempotentElem f)
    (hf' : IsIdempotentElem f') (hff' : f * f' = 0)
    (hx : x ∈ TauCeti.cornerSubmodule k e f) (hy : y ∈ TauCeti.cornerSubmodule k f' g) :
    x * y = 0 := by
  calc
    x * y = (x * f) * (f' * y) := by
      rw [TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf hx,
        TauCeti.mul_eq_self_of_mem_cornerSubmodule hf' hy]
    _ = x * (f * f') * y := by simp only [mul_assoc]
    _ = 0 := by rw [hff', mul_zero, zero_mul]

/-- If `f : A` is idempotent, then `x ∈ e A f` and `y ∈ f A g` satisfy `x * y ∈ e A g`. -/
theorem mul_mem_cornerSubmodule {e f g x y : A} (hf : IsIdempotentElem f)
    (hx : x ∈ TauCeti.cornerSubmodule k e f) (hy : y ∈ TauCeti.cornerSubmodule k f g) :
    x * y ∈ TauCeti.cornerSubmodule k e g := by
  rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hx hy ⊢
  rcases hx with ⟨a, rfl⟩; rcases hy with ⟨b, rfl⟩
  refine ⟨a * f * b, ?_⟩; simp only [LinearMap.mulLeftRight_apply]
  calc
    e * (a * f * b) * g = e * a * (f * f) * b * g := by rw [hf.eq]; simp only [mul_assoc]
    _ = (e * a * f) * (f * b * g) := by simp only [mul_assoc]
end NonUnitalCornerMul

section BilinearCornerMul
variable (k : Type*) [CommSemiring k] {A : Type*} [NonUnitalSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A]

/-- Bundled `k`-bilinear corner multiplication `e A f →ₗ[k] f A g →ₗ[k] e A g` for an intermediate
idempotent `f : A` over a commutative scalar semiring `k`. -/
def cornerSubmoduleMul {e f g : A} (hf : IsIdempotentElem f) :
    TauCeti.cornerSubmodule k e f →ₗ[k]
      TauCeti.cornerSubmodule k f g →ₗ[k] TauCeti.cornerSubmodule k e g :=
  LinearMap.mk₂ k (fun x y ↦ ⟨x.1 * y.1, hf.mul_mem_cornerSubmodule x.2 y.2⟩)
    (fun x₁ x₂ y ↦ Subtype.ext (add_mul x₁.1 x₂.1 y.1))
    (fun c x y ↦ Subtype.ext (smul_mul_assoc c x.1 y.1))
    (fun x y₁ y₂ ↦ Subtype.ext (mul_add x.1 y₁.1 y₂.1))
    (fun c x y ↦ Subtype.ext (mul_smul_comm c x.1 y.1))

/-- Definitional unfolding of `IsIdempotentElem.cornerSubmoduleMul`. -/
theorem cornerSubmoduleMul_def {e f g : A} (hf : IsIdempotentElem f)
    (x : TauCeti.cornerSubmodule k e f) (y : TauCeti.cornerSubmodule k f g) :
    hf.cornerSubmoduleMul k x y = ⟨x.1 * y.1, hf.mul_mem_cornerSubmodule x.2 y.2⟩ := rfl

/-- Underlying value of `IsIdempotentElem.cornerSubmoduleMul` in `A`. -/
@[simp, grind =] theorem coe_cornerSubmoduleMul_apply {e f g : A} (hf : IsIdempotentElem f)
    (x : TauCeti.cornerSubmodule k e f) (y : TauCeti.cornerSubmodule k f g) :
    (hf.cornerSubmoduleMul k x y : A) = x.1 * y.1 := rfl

/-- Associativity of `IsIdempotentElem.cornerSubmoduleMul` across consecutive idempotent corners. -/
theorem cornerSubmoduleMul_assoc {e f g h : A} (hf : IsIdempotentElem f) (hg : IsIdempotentElem g)
    (x : TauCeti.cornerSubmodule k e f) (y : TauCeti.cornerSubmodule k f g)
    (z : TauCeti.cornerSubmodule k g h) :
    hg.cornerSubmoduleMul k (hf.cornerSubmoduleMul k x y) z =
      hf.cornerSubmoduleMul k x (hg.cornerSubmoduleMul k y z) :=
  Subtype.ext (mul_assoc x.1 y.1 z.1)
end BilinearCornerMul

section CornerSubmoduleBimodule
variable {k A : Type*} [Semiring k] [NonUnitalSemiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e f : A}

/-- Left multiplication by an element of `e A e` preserves any corner submodule `e A f`. -/
theorem mul_mem_cornerSubmodule_of_mem_left {he : IsIdempotentElem e} (b : he.Corner) {x : A}
    (hx : x ∈ TauCeti.cornerSubmodule k e f) :
    b.1 * x ∈ TauCeti.cornerSubmodule k e f := by
  rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hx ⊢
  rcases hx with ⟨y, hy⟩; refine ⟨b.1 * y, ?_⟩
  simp only [LinearMap.mulLeftRight_apply] at hy ⊢
  calc
    e * (b.1 * y) * f = (e * b.1) * y * f := by simp only [mul_assoc]
    _ = (b.1 * e) * y * f := by rw [he.mul_corner_val b, he.corner_val_mul b]
    _ = b.1 * x := by rw [← hy]; simp only [mul_assoc]

/-- Left action of the corner ring `e A e` on `e A f` by ambient multiplication. -/
instance instSMulCornerCornerSubmodule {he : IsIdempotentElem e} :
    SMul he.Corner (TauCeti.cornerSubmodule k e f) :=
  ⟨fun b x ↦ ⟨b.1 * x.1, mul_mem_cornerSubmodule_of_mem_left b x.2⟩⟩

/-- Underlying value of the left `he.Corner`-action on `TauCeti.cornerSubmodule k e f`. -/
@[simp, grind =] theorem coe_corner_smul_cornerSubmodule {he : IsIdempotentElem e} (b : he.Corner)
    (x : TauCeti.cornerSubmodule k e f) :
    ((b • x : TauCeti.cornerSubmodule k e f) : A) = b.1 * x.1 := rfl

/-- Left `he.Corner`-module structure on `e A f` under ambient multiplication. -/
instance instModuleCornerCornerSubmodule {he : IsIdempotentElem e} :
    Module he.Corner (TauCeti.cornerSubmodule k e f) where
  one_smul x := Subtype.ext <| TauCeti.mul_eq_self_of_mem_cornerSubmodule he x.2
  mul_smul b c x := Subtype.ext <| mul_assoc b.1 c.1 x.1
  smul_zero b := Subtype.ext <| mul_zero b.1
  smul_add b x y := Subtype.ext <| mul_add b.1 x.1 y.1
  add_smul b c x := Subtype.ext <| add_mul b.1 c.1 x.1
  zero_smul x := Subtype.ext <| zero_mul x.1

/-- Right multiplication by an element of `(f A f)ᵐᵒᵖ` preserves any corner submodule `e A f`. -/
theorem mul_mem_cornerSubmodule_of_mem_right {hf : IsIdempotentElem f} {x : A}
    (hx : x ∈ TauCeti.cornerSubmodule k e f) (c : hf.Cornerᵐᵒᵖ) :
    x * (unop c).1 ∈ TauCeti.cornerSubmodule k e f := by
  rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hx ⊢
  rcases hx with ⟨y, hy⟩; refine ⟨y * (unop c).1, ?_⟩
  simp only [LinearMap.mulLeftRight_apply] at hy ⊢
  calc
    e * (y * (unop c).1) * f = e * y * ((unop c).1 * f) := by simp only [mul_assoc]
    _ = e * y * (f * (unop c).1) := by
      rw [hf.corner_val_mul (unop c), hf.mul_corner_val (unop c)]
    _ = x * (unop c).1 := by rw [← hy]; simp only [mul_assoc]

/-- Right action of `f A f` (as `hf.Cornerᵐᵒᵖ`) on `e A f` by ambient right multiplication. -/
instance instSMulCornerOpCornerSubmodule {hf : IsIdempotentElem f} :
    SMul hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f) :=
  ⟨fun c x ↦ ⟨x.1 * (unop c).1, mul_mem_cornerSubmodule_of_mem_right x.2 c⟩⟩

/-- Underlying value of the right `hf.Cornerᵐᵒᵖ`-action on `TauCeti.cornerSubmodule k e f`. -/
@[simp, grind =] theorem coe_corner_op_smul_cornerSubmodule {hf : IsIdempotentElem f}
    (c : hf.Cornerᵐᵒᵖ) (x : TauCeti.cornerSubmodule k e f) :
    ((c • x : TauCeti.cornerSubmodule k e f) : A) = x.1 * (unop c).1 := rfl

/-- Right `hf.Corner`-module (`hf.Cornerᵐᵒᵖ`-module) structure on `e A f` under ambient right
multiplication. -/
instance instModuleCornerOpCornerSubmodule {hf : IsIdempotentElem f} :
    Module hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f) where
  one_smul x := Subtype.ext <| TauCeti.mul_eq_self_of_mem_cornerSubmodule_right hf x.2
  mul_smul b c x := Subtype.ext <| (mul_assoc x.1 (unop c).1 (unop b).1).symm
  smul_zero b := Subtype.ext <| zero_mul (unop b).1
  smul_add b x y := Subtype.ext <| add_mul x.1 y.1 (unop b).1
  add_smul b c x := Subtype.ext <| mul_add x.1 (unop b).1 (unop c).1
  zero_smul x := Subtype.ext <| mul_zero x.1

/-- Left `he.Corner`-action and right `hf.Corner`-action commute on `e A f`. -/
instance instSMulCommClassCornerCornerOp {he : IsIdempotentElem e} {hf : IsIdempotentElem f} :
    SMulCommClass he.Corner hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f) :=
  ⟨fun b c x ↦ Subtype.ext <| (mul_assoc b.1 x.1 (unop c).1).symm⟩

/-- Right `hf.Corner`-action and left `he.Corner`-action commute on `e A f`. -/
instance instSMulCommClassCornerOpCorner {he : IsIdempotentElem e} {hf : IsIdempotentElem f} :
    SMulCommClass hf.Cornerᵐᵒᵖ he.Corner (TauCeti.cornerSubmodule k e f) :=
  SMulCommClass.symm he.Corner hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f)

/-- Ambient `k`-scalar action commutes with the left `he.Corner`-module action on `e A f`. -/
instance instSMulCommClassScalarCorner {he : IsIdempotentElem e} :
    SMulCommClass k he.Corner (TauCeti.cornerSubmodule k e f) :=
  ⟨fun r b x ↦ Subtype.ext <| (mul_smul_comm r b.1 x.1).symm⟩

/-- Left `he.Corner`-module action commutes with the ambient `k`-scalar action on `e A f`. -/
instance instSMulCommClassCornerScalar {he : IsIdempotentElem e} :
    SMulCommClass he.Corner k (TauCeti.cornerSubmodule k e f) :=
  SMulCommClass.symm k he.Corner (TauCeti.cornerSubmodule k e f)

/-- Ambient `k`-scalar action commutes with the right `hf.Cornerᵐᵒᵖ`-module action on `e A f`. -/
instance instSMulCommClassScalarCornerOp {hf : IsIdempotentElem f} :
    SMulCommClass k hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f) :=
  ⟨fun r c x ↦ Subtype.ext <| (smul_mul_assoc r x.1 (unop c).1).symm⟩

/-- Right `hf.Cornerᵐᵒᵖ`-module action commutes with the ambient `k`-scalar action on `e A f`. -/
instance instSMulCommClassCornerOpScalar {hf : IsIdempotentElem f} :
    SMulCommClass hf.Cornerᵐᵒᵖ k (TauCeti.cornerSubmodule k e f) :=
  SMulCommClass.symm k hf.Cornerᵐᵒᵖ (TauCeti.cornerSubmodule k e f)
end CornerSubmoduleBimodule

section OffDiagonalBimodule
variable {k A : Type*} [Semiring k] [Ring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e : A}

/-- Explicit left `he.Corner`-action formula on the off-diagonal Peirce corner `e A (1 - e)`. -/
theorem coe_corner_smul_one_sub (he : IsIdempotentElem e) (b : he.Corner)
    (x : TauCeti.cornerSubmodule k e (1 - e)) :
    ((b • x : TauCeti.cornerSubmodule k e (1 - e)) : A) = b.1 * x.1 := rfl

/-- Explicit right `he.one_sub.Cornerᵐᵒᵖ`-action formula on `e A (1 - e)`. -/
theorem coe_corner_one_sub_op_smul (he : IsIdempotentElem e) (c : he.one_sub.Cornerᵐᵒᵖ)
    (x : TauCeti.cornerSubmodule k e (1 - e)) :
    ((c • x : TauCeti.cornerSubmodule k e (1 - e)) : A) = x.1 * (unop c).1 := rfl
end OffDiagonalBimodule

end IsIdempotentElem

namespace OrthogonalIdempotents

section Semiring
variable {k I A : Type*} [Semiring k] [Semiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e : I → A}

/-- Off-diagonal corner vanishing for an orthogonal family of idempotents `e : I → A`:
if `j ≠ j'`, `x ∈ e_i A e_j`, and `y ∈ e_{j'} A e_l`, then `x * y = 0`. -/
theorem mul_eq_zero_of_ne (he : OrthogonalIdempotents e) {i j j' l : I} (hjj' : j ≠ j')
    {x y : A} (hx : x ∈ TauCeti.cornerSubmodule k (e i) (e j))
    (hy : y ∈ TauCeti.cornerSubmodule k (e j') (e l)) : x * y = 0 :=
  (he.idem j).mul_eq_zero_of_mul_eq_zero (he.idem j') (he.ortho hjj') hx hy

/-- Matched corner multiplication for an orthogonal family of idempotents `e : I → A`:
if `x ∈ e_i A e_j` and `y ∈ e_j A e_l`, then `x * y ∈ e_i A e_l`. -/
theorem mul_mem_cornerSubmodule (he : OrthogonalIdempotents e) {i j l : I} {x y : A}
    (hx : x ∈ TauCeti.cornerSubmodule k (e i) (e j))
    (hy : y ∈ TauCeti.cornerSubmodule k (e j) (e l)) :
    x * y ∈ TauCeti.cornerSubmodule k (e i) (e l) :=
  (he.idem j).mul_mem_cornerSubmodule hx hy
end Semiring

section CommSemiring
variable (k : Type*) [CommSemiring k] {I A : Type*} [Semiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e : I → A}

/-- Bundled `k`-bilinear corner multiplication `e_i A e_j →ₗ[k] e_j A e_l →ₗ[k] e_i A e_l` for an
orthogonal family of idempotents. -/
def cornerSubmoduleMul (he : OrthogonalIdempotents e) (i j l : I) :
    TauCeti.cornerSubmodule k (e i) (e j) →ₗ[k]
      TauCeti.cornerSubmodule k (e j) (e l) →ₗ[k] TauCeti.cornerSubmodule k (e i) (e l) :=
  (he.idem j).cornerSubmoduleMul k

/-- Definitional unfolding of `OrthogonalIdempotents.cornerSubmoduleMul`. -/
theorem cornerSubmoduleMul_def (he : OrthogonalIdempotents e) (i j l : I) :
    he.cornerSubmoduleMul k i j l = (he.idem j).cornerSubmoduleMul k := rfl

/-- Underlying value of `OrthogonalIdempotents.cornerSubmoduleMul` in `A`. -/
@[simp, grind =] theorem coe_cornerSubmoduleMul_apply (he : OrthogonalIdempotents e) (i j l : I)
    (x : TauCeti.cornerSubmodule k (e i) (e j)) (y : TauCeti.cornerSubmodule k (e j) (e l)) :
    (he.cornerSubmoduleMul k i j l x y : A) = x.1 * y.1 := rfl
end CommSemiring

end OrthogonalIdempotents

/-! ### 2. Two-Sided Peirce Direct-Sum Decomposition and Triangularity Criteria -/

namespace CompleteOrthogonalIdempotents

section SumIdentities
variable {I A : Type*} [Fintype I] [Semiring A] {e : I → A}

/-- Double-sum Peirce identity: for a finite complete orthogonal family of idempotents `e : I → A`,
every `x : A` expands as `∑ i, ∑ j, e i * x * e j = x`. -/
theorem sum_sum_mul_mul (he : CompleteOrthogonalIdempotents e) (x : A) :
    ∑ i, ∑ j, e i * x * e j = x := by
  calc
    (∑ i, ∑ j, e i * x * e j)
      = ∑ i, (e i * x) * (∑ j, e j) := Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i, e i) * x := by rw [Finset.sum_mul]; simp only [he.complete, mul_one]
    _ = x := by rw [he.complete, one_mul]
end SumIdentities

section PeirceDecomposition
variable {k I A : Type*} [Semiring k] [Fintype I] [Semiring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e : I → A}

/-- Two-sided Peirce `k`-linear equivalence `A ≃ₗ[k] ∀ i : I, ∀ j : I, e_i A e_j` sending `x : A`
to `fun i j ↦ ⟨e i * x * e j, ...⟩` with inverse `M ↦ ∑ i, ∑ j, (M i j : A)`. -/
def peirceLinearEquiv (he : CompleteOrthogonalIdempotents e) :
    A ≃ₗ[k] ∀ i : I, ∀ j : I, TauCeti.cornerSubmodule k (e i) (e j) where
  toFun x i j := ⟨e i * x * e j, TauCeti.mul_mul_mem_cornerSubmodule k (e i) (e j) x⟩
  map_add' x y := by ext i j; simp only [Pi.add_apply, Submodule.coe_add]; rw [mul_add, add_mul]
  map_smul' c x := by
    ext i j; simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul]
    rw [mul_smul_comm, smul_mul_assoc]
  invFun M := ∑ i, ∑ j, (M i j : A)
  left_inv x := he.sum_sum_mul_mul x
  right_inv M := by
    ext p q; simp only; rw [Finset.mul_sum, Finset.sum_mul]
    calc
      (∑ i, (e p * ∑ j, (M i j : A)) * e q)
        = ∑ i, ∑ j, e p * (M i j : A) * e q := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ i, e p * (M i q : A) * e q := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single q (fun j _ hjq ↦ ?_)
              (fun hq ↦ absurd (Finset.mem_univ q) hq)
            rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule_right (he.idem j) (M i j).2]
            calc
              e p * ((M i j : A) * e j) * e q
                = e p * (M i j : A) * (e j * e q) := by simp only [mul_assoc]
              _ = 0 := by rw [he.ortho hjq, mul_zero]
      _ = e p * (M p q : A) * e q := by
            refine Finset.sum_eq_single p (fun i _ hip ↦ ?_)
              (fun hp ↦ absurd (Finset.mem_univ p) hp)
            rw [← TauCeti.mul_eq_self_of_mem_cornerSubmodule (he.idem i) (M i q).2]
            calc
              e p * (e i * (M i q : A)) * e q
                = (e p * e i) * (M i q : A) * e q := by simp only [mul_assoc]
              _ = 0 := by rw [he.ortho hip.symm, zero_mul, zero_mul]
      _ = (M p q : A) := (TauCeti.mem_cornerSubmodule_iff k (he.idem p) (he.idem q)).mp (M p q).2

/-- Definitional unfolding of `CompleteOrthogonalIdempotents.peirceLinearEquiv`. -/
theorem peirceLinearEquiv_def (he : CompleteOrthogonalIdempotents e) (x : A) (i j : I) :
    he.peirceLinearEquiv (k := k) x i j =
      ⟨e i * x * e j, TauCeti.mul_mul_mem_cornerSubmodule k (e i) (e j) x⟩ := rfl

/-- Underlying `(i, j)`-entry of `CompleteOrthogonalIdempotents.peirceLinearEquiv`. -/
@[simp, grind =] theorem coe_peirceLinearEquiv_apply (he : CompleteOrthogonalIdempotents e) (x : A)
    (i j : I) : (he.peirceLinearEquiv (k := k) x i j : A) = e i * x * e j := rfl

/-- Inverse formula for `CompleteOrthogonalIdempotents.peirceLinearEquiv`. -/
@[simp, grind =] theorem peirceLinearEquiv_symm_apply (he : CompleteOrthogonalIdempotents e)
    (M : ∀ i : I, ∀ j : I, TauCeti.cornerSubmodule k (e i) (e j)) :
    (he.peirceLinearEquiv (k := k)).symm M = ∑ i, ∑ j, (M i j : A) := rfl

/-- Uncurried product-indexed Peirce `k`-linear equivalence
`A ≃ₗ[k] ∀ p : I × I, e_{p.1} A e_{p.2}` sending `x : A` to `fun p ↦ ⟨e p.1 * x * e p.2, ...⟩`
with inverse `M ↦ ∑ p : I × I, (M p : A)`. -/
def peirceProdLinearEquiv (he : CompleteOrthogonalIdempotents e) :
    A ≃ₗ[k] ∀ p : I × I, TauCeti.cornerSubmodule k (e p.1) (e p.2) where
  toFun x p := ⟨e p.1 * x * e p.2, TauCeti.mul_mul_mem_cornerSubmodule k (e p.1) (e p.2) x⟩
  map_add' x y := by ext p; simp only [Pi.add_apply, Submodule.coe_add]; rw [mul_add, add_mul]
  map_smul' c x := by
    ext p; simp only [RingHom.id_apply, Pi.smul_apply, SetLike.val_smul]
    rw [mul_smul_comm, smul_mul_assoc]
  invFun M := ∑ p : I × I, (M p : A)
  left_inv x := by
    change (∑ p : I × I, e p.1 * x * e p.2) = x
    rw [Fintype.sum_prod_type]; exact he.sum_sum_mul_mul x
  right_inv M := by
    ext ⟨p, q⟩
    have h := congrArg (fun N ↦ (N p q : A))
      ((he.peirceLinearEquiv (k := k)).right_inv (fun i j ↦ M (i, j)))
    change e p * (∑ x : I × I, (M x : A)) * e q = (M (p, q) : A)
    rw [Fintype.sum_prod_type]; exact h

/-- Definitional unfolding of `CompleteOrthogonalIdempotents.peirceProdLinearEquiv`. -/
theorem peirceProdLinearEquiv_def (he : CompleteOrthogonalIdempotents e) (x : A) (p : I × I) :
    he.peirceProdLinearEquiv (k := k) x p =
      ⟨e p.1 * x * e p.2, TauCeti.mul_mul_mem_cornerSubmodule k (e p.1) (e p.2) x⟩ := rfl

/-- Underlying `p`-component of `CompleteOrthogonalIdempotents.peirceProdLinearEquiv`. -/
@[simp, grind =] theorem coe_peirceProdLinearEquiv_apply (he : CompleteOrthogonalIdempotents e)
    (x : A) (p : I × I) : (he.peirceProdLinearEquiv (k := k) x p : A) = e p.1 * x * e p.2 := rfl

/-- Inverse formula for `CompleteOrthogonalIdempotents.peirceProdLinearEquiv`. -/
@[simp, grind =] theorem peirceProdLinearEquiv_symm_apply (he : CompleteOrthogonalIdempotents e)
    (M : ∀ p : I × I, TauCeti.cornerSubmodule k (e p.1) (e p.2)) :
    (he.peirceProdLinearEquiv (k := k)).symm M = ∑ p : I × I, (M p : A) := rfl

/-- Internal `k`-linear direct-sum decomposition of `A` into the `I × I`-indexed family of Peirce
corner submodules `fun p : I × I ↦ e_{p.1} A e_{p.2}`. -/
theorem isInternal_cornerSubmodule [DecidableEq I] (he : CompleteOrthogonalIdempotents e) :
    DirectSum.IsInternal (fun p : I × I ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2)) := by
  have hcomp :
      (DirectSum.coeLinearMap fun p : I × I ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2)) =
        (he.peirceProdLinearEquiv (k := k)).symm.toLinearMap ∘ₗ
          (DirectSum.linearEquivFunOnFintype k (I × I)
            (fun p : I × I ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))).toLinearMap := by
    ext p x
    simp only [DirectSum.lof_eq_of, DirectSum.coeLinearMap_of, LinearMap.comp_apply,
      LinearEquiv.coe_coe, peirceProdLinearEquiv_symm_apply]
    rw [Finset.sum_eq_single p]
    · simp
    · intro q _ hqp; simp [DirectSum.linearEquivFunOnFintype_apply, DirectSum.of_eq_of_ne _ _ _ hqp]
    · exact fun hp ↦ absurd (Finset.mem_univ p) hp
  change Function.Bijective
    (DirectSum.coeLinearMap fun p : I × I ↦ TauCeti.cornerSubmodule k (e p.1) (e p.2))
  rw [hcomp, LinearMap.coe_comp]
  exact (he.peirceProdLinearEquiv (k := k)).symm.bijective.comp
    (DirectSum.linearEquivFunOnFintype k (I × I) _).bijective
end PeirceDecomposition

section Finrank
variable {K I A : Type*} [DivisionRing K] [Fintype I] [Semiring A] [Module K A]
  [SMulCommClass K A A] [IsScalarTower K A A] [Module.Finite K A] {e : I → A}

/-- Vector-space dimension formula for a two-sided Peirce decomposition over a division ring `K`:
when `A` is finite-dimensional over `K`, `finrank K A = ∑ i, ∑ j, finrank K (e_i A e_j)`. -/
theorem finrank_eq_sum_sum_finrank_cornerSubmodule (he : CompleteOrthogonalIdempotents e) :
    Module.finrank K A =
      ∑ i : I, ∑ j : I, Module.finrank K (TauCeti.cornerSubmodule K (e i) (e j)) := by
  classical
  let _ : AddCommGroup A := Module.addCommMonoidToAddCommGroup K
  rw [TauCeti.finrank_eq_sum_finrank_of_isInternal (he.isInternal_cornerSubmodule (k := K)),
    Fintype.sum_prod_type]
end Finrank

end CompleteOrthogonalIdempotents

namespace IsIdempotentElem

section PeirceFour
variable {k A : Type*} [Semiring k] [Ring A] [Module k A]
  [SMulCommClass k A A] [IsScalarTower k A A] {e : A}

/-- Binary `2 × 2` Peirce `k`-linear equivalence decomposing a ring `A` along an idempotent `e : A`
into `e A e × e A (1 - e) × (1 - e) A e × (1 - e) A (1 - e)`. -/
def peirceFourLinearEquiv (he : IsIdempotentElem e) :
    A ≃ₗ[k]
      TauCeti.cornerSubmodule k e e ×
      TauCeti.cornerSubmodule k e (1 - e) ×
      TauCeti.cornerSubmodule k (1 - e) e ×
      TauCeti.cornerSubmodule k (1 - e) (1 - e) where
  toFun x :=
    (⟨e * x * e, TauCeti.mul_mul_mem_cornerSubmodule k e e x⟩,
     ⟨e * x * (1 - e), TauCeti.mul_mul_mem_cornerSubmodule k e (1 - e) x⟩,
     ⟨(1 - e) * x * e, TauCeti.mul_mul_mem_cornerSubmodule k (1 - e) e x⟩,
     ⟨(1 - e) * x * (1 - e), TauCeti.mul_mul_mem_cornerSubmodule k (1 - e) (1 - e) x⟩)
  map_add' x y :=
    Prod.ext (Subtype.ext (by change e * (x + y) * e = _ + _; rw [mul_add, add_mul]))
      (Prod.ext (Subtype.ext (by change e * (x + y) * (1 - e) = _ + _; rw [mul_add, add_mul]))
        (Prod.ext (Subtype.ext (by change (1 - e) * (x + y) * e = _ + _; rw [mul_add, add_mul]))
          (Subtype.ext (by change (1 - e) * (x + y) * (1 - e) = _ + _; rw [mul_add, add_mul]))))
  map_smul' c x :=
    Prod.ext (Subtype.ext (by change e * (c • x) * e = c • _; rw [mul_smul_comm, smul_mul_assoc]))
      (Prod.ext
        (Subtype.ext (by change e * (c • x) * (1 - e) = c • _; rw [mul_smul_comm, smul_mul_assoc]))
        (Prod.ext
          (Subtype.ext
            (by change (1 - e) * (c • x) * e = c • _; rw [mul_smul_comm, smul_mul_assoc]))
          (Subtype.ext
            (by change (1 - e) * (c • x) * (1 - e) = c • _; rw [mul_smul_comm, smul_mul_assoc]))))
  invFun p := (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A)
  left_inv x := by
    change e * x * e + e * x * (1 - e) + (1 - e) * x * e + (1 - e) * x * (1 - e) = x
    have h1 : e * x * e + e * x * (1 - e) = e * x := by rw [← mul_add, add_sub_cancel, mul_one]
    have h2 : (1 - e) * x * e + (1 - e) * x * (1 - e) = (1 - e) * x := by
      rw [← mul_add, add_sub_cancel, mul_one]
    calc
      e * x * e + e * x * (1 - e) + (1 - e) * x * e + (1 - e) * x * (1 - e)
        = (e * x * e + e * x * (1 - e)) + ((1 - e) * x * e + (1 - e) * x * (1 - e)) := by abel
      _ = e * x + (1 - e) * x := by rw [h1, h2]
      _ = x := by rw [← add_mul, add_sub_cancel, one_mul]
  right_inv := by
    rintro ⟨x11, x12, x21, x22⟩
    have h11l := TauCeti.mul_eq_self_of_mem_cornerSubmodule he x11.2
    have h11r := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right he x11.2
    have h12l := TauCeti.mul_eq_self_of_mem_cornerSubmodule he x12.2
    have h12r := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right he.one_sub x12.2
    have h21l := TauCeti.mul_eq_self_of_mem_cornerSubmodule he.one_sub x21.2
    have h21r := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right he x21.2
    have h22l := TauCeti.mul_eq_self_of_mem_cornerSubmodule he.one_sub x22.2
    have h22r := TauCeti.mul_eq_self_of_mem_cornerSubmodule_right he.one_sub x22.2
    have h12re : (x12 : A) * e = 0 := by rw [← h12r, mul_assoc, he.one_sub_mul_self, mul_zero]
    have h21le : e * (x21 : A) = 0 := by rw [← h21l, ← mul_assoc, he.mul_one_sub_self, zero_mul]
    have h22le : e * (x22 : A) = 0 := by rw [← h22l, ← mul_assoc, he.mul_one_sub_self, zero_mul]
    have h11l1 : (1 - e) * x11.1 = 0 := by rw [← h11l, ← mul_assoc, he.one_sub_mul_self, zero_mul]
    have h12l1 : (1 - e) * x12.1 = 0 := by rw [← h12l, ← mul_assoc, he.one_sub_mul_self, zero_mul]
    have h11r1 : x11.1 * (1 - e) = 0 := by rw [← h11r, mul_assoc, he.mul_one_sub_self, mul_zero]
    have h21r1 : x21.1 * (1 - e) = 0 := by rw [← h21r, mul_assoc, he.mul_one_sub_self, mul_zero]
    have h22re : (x22 : A) * e = 0 := by rw [← h22r, mul_assoc, he.one_sub_mul_self, mul_zero]
    refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_)
      (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)))
    · change e * (x11.1 + x12.1 + x21.1 + x22.1) * e = x11.1
      simp only [mul_add, add_mul, h11l, h11r, h12l, h12re, h21le, h22le, add_zero]
    · change e * (x11.1 + x12.1 + x21.1 + x22.1) * (1 - e) = x12.1
      simp only [mul_add, add_mul, h11l, h11r1, h12l, h12r, h21le, h22le, zero_add, add_zero]
    · change (1 - e) * (x11.1 + x12.1 + x21.1 + x22.1) * e = x21.1
      simp only [mul_add, add_mul, h11l1, h12l1, h21l, h21r, h22l, h22re, zero_add, add_zero]
    · change (1 - e) * (x11.1 + x12.1 + x21.1 + x22.1) * (1 - e) = x22.1
      simp only [mul_add, add_mul, h11l1, h12l1, h21l, h21r1, h22l, h22r, zero_add]

/-- Evaluation formula for `IsIdempotentElem.peirceFourLinearEquiv`. -/
@[simp, grind =] theorem peirceFourLinearEquiv_apply (he : IsIdempotentElem e) (x : A) :
    he.peirceFourLinearEquiv (k := k) x =
      (⟨e * x * e, TauCeti.mul_mul_mem_cornerSubmodule k e e x⟩,
       ⟨e * x * (1 - e), TauCeti.mul_mul_mem_cornerSubmodule k e (1 - e) x⟩,
       ⟨(1 - e) * x * e, TauCeti.mul_mul_mem_cornerSubmodule k (1 - e) e x⟩,
       ⟨(1 - e) * x * (1 - e), TauCeti.mul_mul_mem_cornerSubmodule k (1 - e) (1 - e) x⟩) := rfl

/-- Inverse formula for `IsIdempotentElem.peirceFourLinearEquiv`. -/
@[simp, grind =] theorem peirceFourLinearEquiv_symm_apply (he : IsIdempotentElem e)
    (p : TauCeti.cornerSubmodule k e e × TauCeti.cornerSubmodule k e (1 - e) ×
      TauCeti.cornerSubmodule k (1 - e) e × TauCeti.cornerSubmodule k (1 - e) (1 - e)) :
    (he.peirceFourLinearEquiv (k := k)).symm p =
      (p.1 : A) + (p.2.1 : A) + (p.2.2.1 : A) + (p.2.2.2 : A) := rfl
end PeirceFour

section TwoSidedAndCenter
variable {A : Type*} [Ring A] {e : A}

/-- For an idempotent `e` in a ring `A`, the principal left ideal `A e` (`Ideal.span {e}`) is
two-sided if and only if `e * x * (1 - e) = 0` for every `x : A`. -/
theorem isTwoSided_span_singleton_iff_forall (he : IsIdempotentElem e) :
    (Ideal.span {e} : Ideal A).IsTwoSided ↔ ∀ x : A, e * x * (1 - e) = 0 := by
  rw [Ideal.isTwoSided_iff]
  constructor
  · intro h x
    obtain ⟨r, hr⟩ :=
      Ideal.mem_span_singleton'.mp (h (x * (1 - e)) (Ideal.mem_span_singleton_self e))
    calc
      e * x * (1 - e) = e * (x * (1 - e)) := mul_assoc e x (1 - e)
      _ = (r * e) * e := by rw [← hr, mul_assoc, he.eq]
      _ = e * x * ((1 - e) * e) := by rw [hr]; simp only [mul_assoc]
      _ = 0 := by rw [he.one_sub_mul_self, mul_zero]
  · intro h a b ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
    have hex : e * b = e * b * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h b)
    rw [mul_assoc, hex, ← mul_assoc]
    exact Ideal.mem_span_singleton'.mpr ⟨r * (e * b), rfl⟩

/-- For an idempotent `e` in a ring `A`, the principal left ideal `A e` (`Ideal.span {e}`) is
two-sided if and only if the off-diagonal corner `e A (1 - e)` vanishes (`= ⊥`). -/
theorem isTwoSided_span_singleton_iff_cornerSubmodule_eq_bot (he : IsIdempotentElem e) :
    (Ideal.span {e} : Ideal A).IsTwoSided ↔ TauCeti.cornerSubmodule ℤ e (1 - e) = ⊥ := by
  rw [he.isTwoSided_span_singleton_iff_forall, Submodule.eq_bot_iff]
  refine ⟨fun h y hy ↦ ?_, fun h x ↦ h _ (TauCeti.mul_mul_mem_cornerSubmodule ℤ e (1 - e) x)⟩
  rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hy; rcases hy with ⟨x, rfl⟩; exact h x

/-- An idempotent `e` in a ring `A` lies in `Subring.center A` if and only if both off-diagonal
Peirce products `e * x * (1 - e)` and `(1 - e) * x * e` vanish for all `x : A`. -/
theorem mem_center_iff_forall_mul_mul_eq_zero (he : IsIdempotentElem e) :
    e ∈ Subring.center A ↔
      (∀ x : A, e * x * (1 - e) = 0) ∧ (∀ x : A, (1 - e) * x * e = 0) := by
  rw [Subring.mem_center_iff]
  refine ⟨fun hc ↦ ⟨fun x ↦ by rw [← hc x, mul_assoc, he.mul_one_sub_self, mul_zero],
    fun x ↦ by rw [mul_assoc, hc x, ← mul_assoc, he.one_sub_mul_self, zero_mul]⟩, ?_⟩
  rintro ⟨h1, h2⟩ x
  have hx1 : e * x = e * x * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h1 x)
  have hx2 : x * e = e * x * e := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h2 x)
  exact hx2.trans hx1.symm

/-- An idempotent `e` in a ring `A` lies in `Subring.center A` if and only if both off-diagonal
corner submodules `e A (1 - e)` and `(1 - e) A e` equal `⊥`. -/
theorem mem_center_iff_cornerSubmodule_eq_bot (he : IsIdempotentElem e) :
    e ∈ Subring.center A ↔
      TauCeti.cornerSubmodule ℤ e (1 - e) = ⊥ ∧ TauCeti.cornerSubmodule ℤ (1 - e) e = ⊥ := by
  rw [he.mem_center_iff_forall_mul_mul_eq_zero, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun y hy ↦ ?_, fun y hy ↦ ?_⟩, fun ⟨h1, h2⟩ ↦
    ⟨fun x ↦ h1 _ (TauCeti.mul_mul_mem_cornerSubmodule ℤ _ _ x),
      fun x ↦ h2 _ (TauCeti.mul_mul_mem_cornerSubmodule ℤ _ _ x)⟩⟩
  · rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hy; rcases hy with ⟨x, rfl⟩; exact h1 x
  · rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hy; rcases hy with ⟨x, rfl⟩; exact h2 x
end TwoSidedAndCenter

end IsIdempotentElem

namespace Matrix

section UpperTriangularSeparation

/-- The lower-right diagonal matrix unit `E_{2,2} = Matrix.single 1 1 1` inside the `2 × 2` rational
upper-triangular matrix algebra `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)`. -/
def upperTriFin2DiagSnd : Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) :=
  ⟨Matrix.single 1 1 1, Matrix.blockTriangular_single (by decide) 1⟩

/-- Underlying matrix of `Matrix.upperTriFin2DiagSnd`. -/
@[simp, grind =] theorem coe_upperTriFin2DiagSnd :
    (upperTriFin2DiagSnd : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 1 1 1 := rfl

/-- The superdiagonal matrix unit `E_{1,2} = Matrix.single 0 1 1` inside the `2 × 2` rational
upper-triangular matrix algebra `Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)`. -/
def upperTriFin2Superdiag : Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) :=
  ⟨Matrix.single 0 1 1, Matrix.blockTriangular_single (by decide) 1⟩

/-- Underlying matrix of `Matrix.upperTriFin2Superdiag`. -/
@[simp, grind =] theorem coe_upperTriFin2Superdiag :
    (upperTriFin2Superdiag : Matrix (Fin 2) (Fin 2) ℚ) = Matrix.single 0 1 1 := rfl

/-- `Matrix.upperTriFin2DiagSnd` (`E_{2,2}`) is an idempotent of `T_2(ℚ)`. -/
theorem isIdempotentElem_upperTriFin2DiagSnd : IsIdempotentElem upperTriFin2DiagSnd := by
  apply Subtype.ext; simp [Subalgebra.coe_mul]

/-- In `T_2(ℚ)`, the off-diagonal corner `E_{2,2} T_2(ℚ) (I_2 - E_{2,2})` vanishes. -/
theorem cornerSubmodule_upperTriFin2DiagSnd_one_sub_eq_bot :
    TauCeti.cornerSubmodule ℤ upperTriFin2DiagSnd (1 - upperTriFin2DiagSnd) = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro y hy
  rw [TauCeti.cornerSubmodule_def, LinearMap.mem_range] at hy; rcases hy with ⟨x, rfl⟩
  apply Subtype.ext; ext i j
  have hx10 : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := x.2 (by decide : (0 : Fin 2) < 1)
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.mulLeftRight_apply, Matrix.mul_apply, Fin.sum_univ_two, hx10]

/-- In `T_2(ℚ)`, the principal left ideal generated by `E_{2,2}` is two-sided. -/
theorem isTwoSided_span_upperTriFin2DiagSnd :
    (Ideal.span {upperTriFin2DiagSnd} :
      Ideal (Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2))).IsTwoSided :=
  isIdempotentElem_upperTriFin2DiagSnd.isTwoSided_span_singleton_iff_cornerSubmodule_eq_bot.mpr
    cornerSubmodule_upperTriFin2DiagSnd_one_sub_eq_bot

/-- In `T_2(ℚ)`, `(I_2 - E_{2,2}) T_2(ℚ) E_{2,2} ≠ ⊥`, witnessed by `E_{1,2}`. -/
theorem cornerSubmodule_one_sub_upperTriFin2DiagSnd_ne_bot :
    TauCeti.cornerSubmodule ℤ (1 - upperTriFin2DiagSnd) upperTriFin2DiagSnd ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  refine ⟨(1 - upperTriFin2DiagSnd) * upperTriFin2Superdiag * upperTriFin2DiagSnd,
    TauCeti.mul_mul_mem_cornerSubmodule ℤ _ _ _, fun hzero ↦ ?_⟩
  have h01 := congrArg (fun M : Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2) ↦
    (M : Matrix (Fin 2) (Fin 2) ℚ) 0 1) hzero
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- In `T_2(ℚ)`, `E_{2,2}` is not central despite generating a two-sided left ideal. -/
theorem upperTriFin2DiagSnd_notMem_center :
    upperTriFin2DiagSnd ∉
      Subring.center (Matrix.blockTriangularSubalgebra ℚ ℚ (id : Fin 2 → Fin 2)) := by
  rw [isIdempotentElem_upperTriFin2DiagSnd.mem_center_iff_cornerSubmodule_eq_bot]
  exact fun h ↦ cornerSubmodule_one_sub_upperTriFin2DiagSnd_ne_bot h.2

end UpperTriangularSeparation

end Matrix

/-! ### 3. Systems of Matrix Units and Matrix Ring Reconstruction -/

namespace Ring

/-- A finite family `E : I → I → A` in a semiring `A` is a **system of matrix units** if
`E i j * E j l = E i l` for all `i, j, l`, `E i j * E m l = 0` whenever `j ≠ m`, and
`∑ i, E i i = 1`. -/
def IsMatrixUnits {I : Type*} [Fintype I] {A : Type*} [Semiring A] (E : I → I → A) : Prop :=
  (∀ i j l, E i j * E j l = E i l) ∧ (∀ i j m l, j ≠ m → E i j * E m l = 0) ∧ ∑ i, E i i = 1

/-- Definitional unfolding of `Ring.IsMatrixUnits`. -/
theorem isMatrixUnits_def {I : Type*} [Fintype I] {A : Type*} [Semiring A] (E : I → I → A) :
    IsMatrixUnits E =
      ((∀ i j l, E i j * E j l = E i l) ∧
        (∀ i j m l, j ≠ m → E i j * E m l = 0) ∧ ∑ i, E i i = 1) := rfl

/-- Unfolding equivalence for `Ring.IsMatrixUnits`. -/
@[simp, grind =] theorem isMatrixUnits_iff {I : Type*} [Fintype I] {A : Type*} [Semiring A]
    {E : I → I → A} :
    IsMatrixUnits E ↔
      (∀ i j l, E i j * E j l = E i l) ∧
        (∀ i j m l, j ≠ m → E i j * E m l = 0) ∧ ∑ i, E i i = 1 := Iff.rfl

namespace IsMatrixUnits

section Semiring
variable {I : Type*} [Fintype I] {A : Type*} [Semiring A] {E : I → I → A}

/-- Matched-index multiplication rule `E i j * E j l = E i l` for matrix units. -/
theorem mul_same (hE : IsMatrixUnits E) (i j l : I) : E i j * E j l = E i l := hE.1 i j l

/-- Mismatched-index annihilation rule `E i j * E m l = 0` (`j ≠ m`) for matrix units. -/
theorem mul_of_ne (hE : IsMatrixUnits E) (i : I) {j m : I} (l : I) (hjm : j ≠ m) :
    E i j * E m l = 0 := hE.2.1 i j m l hjm

/-- Kronecker-delta multiplication formula for matrix units under `[DecidableEq I]`. -/
theorem mul_eq [DecidableEq I] (hE : IsMatrixUnits E) (i j m l : I) :
    E i j * E m l = if j = m then E i l else 0 := by
  split_ifs with hjm
  · subst hjm; exact hE.mul_same i j l
  · exact hE.mul_of_ne i l hjm

/-- Completeness of the diagonal matrix units: `∑ i, E i i = 1`. -/
theorem sum_diag (hE : IsMatrixUnits E) : ∑ i, E i i = 1 := hE.2.2

/-- Every diagonal element `E i i` of a system of matrix units is idempotent. -/
theorem isIdempotentElem_diag (hE : IsMatrixUnits E) (i : I) : IsIdempotentElem (E i i) :=
  hE.mul_same i i i

/-- The diagonal elements `fun i ↦ E i i` of a system of matrix units form a complete orthogonal
family of idempotents in `A`. -/
theorem completeOrthogonalIdempotents_diag (hE : IsMatrixUnits E) :
    CompleteOrthogonalIdempotents (fun i ↦ E i i) :=
  ⟨⟨hE.isIdempotentElem_diag, fun i j hij ↦ hE.mul_of_ne i j hij⟩, hE.sum_diag⟩

/-- Unital ring homomorphisms preserve systems of matrix units. -/
theorem map {B F : Type*} [Semiring B] [FunLike F A B] [RingHomClass F A B] (f : F)
    (hE : IsMatrixUnits E) : IsMatrixUnits (fun i j ↦ f (E i j)) := by
  rw [isMatrixUnits_iff]
  exact ⟨fun i j l ↦ by rw [← map_mul, hE.mul_same],
    fun i j m l hjm ↦ by rw [← map_mul, hE.mul_of_ne i l hjm, map_zero],
    by rw [← map_sum, hE.sum_diag, map_one]⟩

/-- Reindexing a system of matrix units along a bijection `σ : J ≃ I` preserves `IsMatrixUnits`. -/
theorem reindex {J : Type*} [Fintype J] (σ : J ≃ I) (hE : IsMatrixUnits E) :
    IsMatrixUnits (fun i j ↦ E (σ i) (σ j)) := by
  rw [isMatrixUnits_iff]
  refine ⟨fun i j l ↦ hE.mul_same (σ i) (σ j) (σ l),
    fun i j m l hjm ↦ hE.mul_of_ne (σ i) (σ l) (σ.injective.ne hjm), ?_⟩
  rw [Fintype.sum_equiv σ _ (fun i ↦ E i i) (fun _ ↦ rfl), hE.sum_diag]

/-- Equivalence of `IsMatrixUnits` under reindexing along `σ : J ≃ I`. -/
theorem isMatrixUnits_reindex_iff {J : Type*} [Fintype J] (σ : J ≃ I) :
    IsMatrixUnits (fun i j ↦ E (σ i) (σ j)) ↔ IsMatrixUnits E :=
  ⟨fun h ↦ by convert h.reindex σ.symm using 2 with i j; simp, reindex σ⟩

/-- The `(i, j)`-th matrix-corner entry `E i₀ i * a * E j i₀` cut out by a system of matrix units
at base index `i₀ : I`, viewed inside `(hE.isIdempotentElem_diag i₀).Corner`. -/
def cornerEntry (hE : IsMatrixUnits E) (i₀ i j : I) (a : A) :
    (hE.isIdempotentElem_diag i₀).Corner :=
  ⟨E i₀ i * a * E j i₀, (Subsemigroup.mem_corner_iff (hE.isIdempotentElem_diag i₀)).mpr
    ⟨by rw [← mul_assoc, ← mul_assoc, hE.mul_same i₀ i₀ i],
      by rw [mul_assoc, hE.mul_same j i₀ i₀]⟩⟩

/-- Underlying value of `Ring.IsMatrixUnits.cornerEntry` in `A`. -/
@[simp, grind =] theorem val_cornerEntry (hE : IsMatrixUnits E) (i₀ i j : I) (a : A) :
    (hE.cornerEntry i₀ i j a).1 = E i₀ i * a * E j i₀ := rfl

private theorem val_corner_sum {B : Type*} [NonUnitalSemiring B] {e : B} (he : IsIdempotentElem e)
    {α : Type*} (s : Finset α) (f : α → he.Corner) :
    (∑ x ∈ s, f x).1 = ∑ x ∈ s, (f x).1 := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, IsIdempotentElem.Corner.val_add, ih]

/-- Lam's matrix ring reconstruction isomorphism: given matrix units `E : I → I → A` and base index
`i₀ : I`, `A` is canonically isomorphic as a ring to the matrix ring over the `i₀`-th corner via
`a ↦ Matrix.of fun i j ↦ E i₀ i * a * E j i₀` and `M ↦ ∑ i, ∑ j, E i i₀ * (M i j).1 * E i₀ j`. -/
def ringEquivMatrixCorner (hE : IsMatrixUnits E) (i₀ : I) :
    A ≃+* Matrix I I (hE.isIdempotentElem_diag i₀).Corner where
  toFun a := Matrix.of fun i j ↦ hE.cornerEntry i₀ i j a
  invFun M := ∑ i, ∑ j, E i i₀ * (M i j).1 * E i₀ j
  left_inv a := by
    simp only [Matrix.of_apply, val_cornerEntry]
    calc
      (∑ i, ∑ j, E i i₀ * (E i₀ i * a * E j i₀) * E i₀ j)
        = ∑ i, ∑ j, E i i * a * E j j := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            calc
              E i i₀ * (E i₀ i * a * E j i₀) * E i₀ j
                = (E i i₀ * E i₀ i) * a * (E j i₀ * E i₀ j) := by simp only [mul_assoc]
              _ = E i i * a * E j j := by rw [hE.mul_same i i₀ i, hE.mul_same j i₀ j]
      _ = ∑ i, (E i i * a) * (∑ j, E j j) :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = (∑ i, E i i) * a := by rw [Finset.sum_mul]; simp only [hE.sum_diag, mul_one]
      _ = a := by rw [hE.sum_diag, one_mul]
  right_inv M := by
    ext p q; apply Subtype.ext; simp only [Matrix.of_apply, val_cornerEntry]
    calc
      E i₀ p * (∑ i, ∑ j, E i i₀ * (M i j).1 * E i₀ j) * E q i₀
        = ∑ i, ∑ j, (E i₀ p * E i i₀) * (M i j).1 * (E i₀ j * E q i₀) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ ?_; simp only [mul_assoc]
      _ = ∑ i, (E i₀ p * E i i₀) * (M i q).1 * (E i₀ q * E q i₀) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_eq_single q (fun j _ hjq ↦ ?_)
              (fun hq ↦ absurd (Finset.mem_univ q) hq)
            rw [hE.mul_of_ne i₀ i₀ hjq, mul_zero]
      _ = (E i₀ p * E p i₀) * (M p q).1 * (E i₀ q * E q i₀) := by
            refine Finset.sum_eq_single p (fun i _ hip ↦ ?_)
              (fun hp ↦ absurd (Finset.mem_univ p) hp)
            rw [hE.mul_of_ne i₀ i₀ hip.symm, zero_mul, zero_mul]
      _ = (M p q).1 := by
            rw [hE.mul_same i₀ p i₀, hE.mul_same i₀ q i₀,
              (hE.isIdempotentElem_diag i₀).mul_corner_val,
              (hE.isIdempotentElem_diag i₀).corner_val_mul]
  map_mul' a b := by
    ext i j; apply Subtype.ext
    simp only [Matrix.mul_apply, Matrix.of_apply, val_corner_sum, IsIdempotentElem.Corner.val_mul,
      val_cornerEntry]
    calc
      E i₀ i * (a * b) * E j i₀
        = E i₀ i * a * (∑ m, E m m) * b * E j i₀ := by
            rw [hE.sum_diag, mul_one]; simp only [mul_assoc]
      _ = ∑ m, (E i₀ i * a * E m i₀) * (E i₀ m * b * E j i₀) := by
            rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [← hE.mul_same m i₀ m]; simp only [mul_assoc]
  map_add' a b := by
    ext i j; apply Subtype.ext
    simp only [Matrix.add_apply, Matrix.of_apply, IsIdempotentElem.Corner.val_add, val_cornerEntry]
    rw [mul_add, add_mul]

/-- Definitional unfolding of `Ring.IsMatrixUnits.ringEquivMatrixCorner`. -/
theorem ringEquivMatrixCorner_def (hE : IsMatrixUnits E) (i₀ : I) (a : A) :
    hE.ringEquivMatrixCorner i₀ a = Matrix.of fun i j ↦ hE.cornerEntry i₀ i j a := rfl

/-- Entrywise evaluation of `Ring.IsMatrixUnits.ringEquivMatrixCorner`. -/
@[simp, grind =] theorem ringEquivMatrixCorner_apply (hE : IsMatrixUnits E) (i₀ : I) (a : A)
    (i j : I) :
    hE.ringEquivMatrixCorner i₀ a i j = hE.cornerEntry i₀ i j a := rfl

/-- Underlying `A`-value of an entry of `Ring.IsMatrixUnits.ringEquivMatrixCorner`. -/
theorem val_ringEquivMatrixCorner_apply (hE : IsMatrixUnits E) (i₀ : I) (a : A) (i j : I) :
    (hE.ringEquivMatrixCorner i₀ a i j).1 = E i₀ i * a * E j i₀ := rfl

/-- Inverse formula for `Ring.IsMatrixUnits.ringEquivMatrixCorner`. -/
@[simp, grind =] theorem ringEquivMatrixCorner_symm_apply (hE : IsMatrixUnits E) (i₀ : I)
    (M : Matrix I I (hE.isIdempotentElem_diag i₀).Corner) :
    (hE.ringEquivMatrixCorner i₀).symm M = ∑ i, ∑ j, E i i₀ * (M i j).1 * E i₀ j := rfl

/-- `k`-algebra upgrade of Lam's matrix ring reconstruction: when `A` is an algebra over a
commutative semiring `k`, `Ring.IsMatrixUnits.ringEquivMatrixCorner` promotes to a `k`-algebra
isomorphism `A ≃ₐ[k] Matrix I I (hE.isIdempotentElem_diag i₀).Corner`. -/
def algEquivMatrixCorner {k : Type*} [CommSemiring k] [Algebra k A] [DecidableEq I]
    (hE : IsMatrixUnits E) (i₀ : I) :
    A ≃ₐ[k] Matrix I I (hE.isIdempotentElem_diag i₀).Corner where
  __ := hE.ringEquivMatrixCorner i₀
  commutes' r := by
    ext i j; apply Subtype.ext
    change E i₀ i * algebraMap k A r * E j i₀ =
      (algebraMap k (Matrix I I (hE.isIdempotentElem_diag i₀).Corner) r i j).1
    rw [Matrix.algebraMap_matrix_apply, Algebra.algebraMap_eq_smul_one, mul_smul_comm,
      smul_mul_assoc, mul_one]
    split_ifs with hij
    · subst hij; rw [IsIdempotentElem.Corner.val_algebraMap, hE.mul_same i₀ i i₀]
    · rw [IsIdempotentElem.Corner.val_zero, hE.mul_of_ne i₀ i₀ hij, smul_zero]

/-- Definitional unfolding of `Ring.IsMatrixUnits.algEquivMatrixCorner`. -/
theorem algEquivMatrixCorner_def {k : Type*} [CommSemiring k] [Algebra k A] [DecidableEq I]
    (hE : IsMatrixUnits E) (i₀ : I) (a : A) :
    hE.algEquivMatrixCorner (k := k) i₀ a = Matrix.of fun i j ↦ hE.cornerEntry i₀ i j a := rfl

/-- Entrywise evaluation of `Ring.IsMatrixUnits.algEquivMatrixCorner`. -/
@[simp, grind =] theorem algEquivMatrixCorner_apply {k : Type*} [CommSemiring k] [Algebra k A]
    [DecidableEq I] (hE : IsMatrixUnits E) (i₀ : I) (a : A) (i j : I) :
    hE.algEquivMatrixCorner (k := k) i₀ a i j = hE.cornerEntry i₀ i j a := rfl

/-- Underlying `A`-value of an entry of `Ring.IsMatrixUnits.algEquivMatrixCorner`. -/
theorem val_algEquivMatrixCorner_apply {k : Type*} [CommSemiring k] [Algebra k A] [DecidableEq I]
    (hE : IsMatrixUnits E) (i₀ : I) (a : A) (i j : I) :
    (hE.algEquivMatrixCorner (k := k) i₀ a i j).1 = E i₀ i * a * E j i₀ := rfl

/-- Inverse formula for `Ring.IsMatrixUnits.algEquivMatrixCorner`. -/
@[simp, grind =] theorem algEquivMatrixCorner_symm_apply {k : Type*} [CommSemiring k] [Algebra k A]
    [DecidableEq I] (hE : IsMatrixUnits E) (i₀ : I)
    (M : Matrix I I (hE.isIdempotentElem_diag i₀).Corner) :
    (hE.algEquivMatrixCorner (k := k) i₀).symm M = ∑ i, ∑ j, E i i₀ * (M i j).1 * E i₀ j := rfl
end Semiring

end IsMatrixUnits

end Ring

namespace Matrix

section MatrixUnitsWitnesses
variable {I R : Type*} [DecidableEq I] [Fintype I] [Semiring R]

/-- The standard elementary matrices `fun i j ↦ Matrix.single i j (1 : R)` form a system of matrix
units in `Matrix I I R`. -/
theorem isMatrixUnits_single : Ring.IsMatrixUnits (fun i j : I ↦ Matrix.single i j (1 : R)) := by
  rw [Ring.isMatrixUnits_iff]
  exact ⟨fun i j l ↦ by simp, fun i j m l hjm ↦ by simp [hjm], Matrix.sum_single_one⟩

/-- Positive existence witness for `Ring.IsMatrixUnits` on `Matrix (Fin 2) (Fin 2) R`. -/
theorem exists_isMatrixUnits_fin_two :
    ∃ E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) R, Ring.IsMatrixUnits E :=
  ⟨fun i j ↦ Matrix.single i j (1 : R), isMatrixUnits_single⟩

/-- Over any nontrivial semiring `R`, the identically zero family on `Fin 2` is not a system of
matrix units in `Matrix (Fin 2) (Fin 2) R`. -/
theorem not_isMatrixUnits_zero [Nontrivial R] :
    ¬ Ring.IsMatrixUnits (fun _ _ : Fin 2 ↦ (0 : Matrix (Fin 2) (Fin 2) R)) := by
  rw [Ring.isMatrixUnits_iff]
  rintro ⟨_, _, hsum⟩; simp only [Finset.sum_const_zero] at hsum; exact zero_ne_one hsum

/-- Over any nontrivial semiring `R`, the constant identity-matrix family on `Fin 2` fails off-
diagonal orthogonality and is not a system of matrix units in `Matrix (Fin 2) (Fin 2) R`. -/
theorem not_isMatrixUnits_const_one [Nontrivial R] :
    ¬ Ring.IsMatrixUnits (fun _ _ : Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) R)) := by
  rw [Ring.isMatrixUnits_iff]
  rintro ⟨_, hortho, _⟩
  have h0 : (1 : Matrix (Fin 2) (Fin 2) R) * 1 = 0 := hortho 0 0 1 0 (by decide)
  rw [mul_one] at h0; exact one_ne_zero h0

/-- Negative witness showing `Ring.IsMatrixUnits` is non-tautological on `Matrix (Fin 2) (Fin 2) R`
over any `[Nontrivial R]`. -/
theorem exists_not_isMatrixUnits_fin_two [Nontrivial R] :
    ∃ E : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) R, ¬ Ring.IsMatrixUnits E :=
  ⟨fun _ _ ↦ 0, not_isMatrixUnits_zero⟩
end MatrixUnitsWitnesses

end Matrix

namespace CompleteOrthogonalIdempotents

section MatrixUnitsCriterion
variable {I : Type*} [Fintype I] {A : Type*} [Ring A] {e : I → A}

/-- Homogeneous projective left-ideal criterion: in an associative ring `A`, a finite complete
orthogonal family of idempotents `e : I → A` extends to a system of matrix units `E : I → I → A`
with diagonal `E i i = e i` if and only if the principal left ideals `A (e i)` and `A (e j)` are
isomorphic as left `A`-modules (`Ideal.span {e i} ≃ₗ[A] Ideal.span {e j}`) for all `i, j : I`. -/
theorem exists_isMatrixUnits_iff (he : CompleteOrthogonalIdempotents e) :
    (∃ E : I → I → A, Ring.IsMatrixUnits E ∧ ∀ i, E i i = e i) ↔
      ∀ i j : I, Nonempty ((Ideal.span {e i} : Ideal A) ≃ₗ[A] Ideal.span {e j}) := by
  constructor
  · rintro ⟨E, hE, hdiag⟩ i j
    have hij_mem : E i j ∈ TauCeti.cornerSubmodule ℤ (e i) (e j) := by
      rw [TauCeti.mem_cornerSubmodule_iff ℤ (he.idem i) (he.idem j), ← hdiag i, ← hdiag j,
        hE.mul_same i i j, hE.mul_same i j j]
    have hji_mem : E j i ∈ TauCeti.cornerSubmodule ℤ (e j) (e i) := by
      rw [TauCeti.mem_cornerSubmodule_iff ℤ (he.idem j) (he.idem i), ← hdiag j, ← hdiag i,
        hE.mul_same j j i, hE.mul_same j i i]
    refine ⟨LinearEquiv.ofLinearMap
      (TauCeti.cornerToSpanSingletonHom ⟨E i j, hij_mem⟩)
      (TauCeti.cornerToSpanSingletonHom ⟨E j i, hji_mem⟩) ?_ ?_⟩ <;> ext x
    · simp only [LinearMap.comp_apply, TauCeti.coe_cornerToSpanSingletonHom_apply,
        LinearMap.id_apply, mul_assoc, hE.mul_same j i j, hdiag j]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem j)).mp x.2
    · simp only [LinearMap.comp_apply, TauCeti.coe_cornerToSpanSingletonHom_apply,
        LinearMap.id_apply, mul_assoc, hE.mul_same i j i, hdiag i]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (he.idem i)).mp x.2
  · intro hiso
    by_cases hI : Nonempty I
    · obtain ⟨i₀⟩ := hI
      have hex : ∀ i : I, ∃ u v : A,
          e i₀ * u = u ∧ u * e i = u ∧ e i * v = v ∧ v * e i₀ = v ∧
            u * v = e i₀ ∧ v * u = e i := fun i ↦ by
        obtain ⟨φ⟩ := hiso i₀ i
        exact (he.idem i₀).exists_mul_eq_of_linearEquiv (he.idem i) φ
      choose u v hu using hex
      refine ⟨fun i j ↦ v i * u j, Ring.isMatrixUnits_iff.mpr ⟨fun i j l ↦ ?_,
        fun i j m l hjm ↦ ?_, ?_⟩, fun i ↦ (hu i).2.2.2.2.2⟩
      · calc
          (v i * u j) * (v j * u l) = v i * (u j * v j) * u l := by simp only [mul_assoc]
          _ = v i * u l := by rw [(hu j).2.2.2.2.1, (hu i).2.2.2.1]
      · calc
          (v i * u j) * (v m * u l)
            = v i * (u j * (e j * e m) * v m) * u l := by
                conv_lhs => rw [← (hu j).2.1, ← (hu m).2.2.1]
                simp only [mul_assoc]
          _ = 0 := by rw [he.ortho hjm, mul_zero, zero_mul, mul_zero, zero_mul]
      · simp_rw [(hu _).2.2.2.2.2]; exact he.complete
    · rw [not_nonempty_iff] at hI
      have h10 : (1 : A) = 0 := by
        have hc := he.complete; rw [Finset.univ_eq_empty, Finset.sum_empty] at hc; exact hc.symm
      have : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
      exact ⟨fun _ _ ↦ 0, Ring.isMatrixUnits_iff.mpr ⟨fun _ _ _ ↦ Subsingleton.elim _ _,
        fun _ _ _ _ _ ↦ Subsingleton.elim _ _, Subsingleton.elim _ _⟩, fun i ↦ hI.elim i⟩
end MatrixUnitsCriterion

end CompleteOrthogonalIdempotents
