module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.LieAlgebroid.Tangent
public import TauCeti.Geometry.Manifold.VectorBundle.Hom
public import TauCeti.Geometry.Manifold.VectorField.Derivation
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# Nijenhuis and Haantjes Torsion of Operator Fields on Smooth Manifolds

This module develops the differential-geometric calculus of smooth `(1, 1)`-operator fields
(endomorphism sections of the tangent bundle) on smooth manifolds under standard Lean axioms,
including the Nijenhuis and Haantjes torsions, shifted-operator annihilation identities, and
pointwise tensoriality. Coordinate and integrable frames, diagonal Haantjes operators, and the
sharpness witness on `ℝ²` are developed in `PaperLib.Geometry.Manifold.Haantjes.Diagonal`.

## Main declarations

* `Haantjes.VectorField`: smooth sections of the tangent bundle `TM`.
* `Haantjes.OperatorField`: smooth `(1, 1)`-operator fields (sections of `End(TM)`), equipped
  with their unital associative ring and `C^∞(M)`-algebra structures.
* `Haantjes.scalarOperator` and `Haantjes.OperatorField.applyVectorField`: scalar operators
  `f • 1` and smooth evaluation of operator fields on vector fields.
* `Haantjes.lieBracket`: smooth Lie bracket of vector fields, agreeing with the bracket of the
  tangent Lie algebroid in finite dimension.
* `Haantjes.nijenhuisTorsion` and `Haantjes.haantjesTorsion`: the Nijenhuis and Haantjes torsions
  together with skew-symmetry, `C^∞(M)`-bilinearity, germ locality, and pointwise tensoriality.
* `Haantjes.IsNijenhuisOperator`, `Haantjes.IsNijenhuisOperatorOn`,
  `Haantjes.IsHaantjesOperator`, `Haantjes.IsHaantjesOperatorOn`: vanishing predicates.
* `Haantjes.haantjesTorsion_eq_shifted`, `Haantjes.nijenhuisTorsion_shifted_eq`,
  `Haantjes.pow_nijenhuisTorsion_eq_zero_of_isHaantjesOperatorOn`,
  `Haantjes.pow_bracket_eq_zero_of_isHaantjesOperatorOn`: shifted-operator identities and
  inductive annihilation theorems for generalized eigen-distributions.
* `Haantjes.nijenhuisTorsion_congr_pointwise`, `Haantjes.haantjesTorsion_congr_pointwise`:
  pointwise tensoriality of the Nijenhuis and Haantjes torsions on finite-dimensional Hausdorff
  manifolds.

## Source correspondence

* Nijenhuis, A. (1951), "$X_{n-1}$-forming sets of eigenvectors", *Indagationes Mathematicae*
  **13**, 200–212; Nijenhuis, A. (1955), *Indagationes Mathematicae* **17**, 390–397:
  `def:haantjes-torsion-fields`, `def:haantjes-torsion-nijenhuis`,
  `thm:haantjes-torsion-nijenhuis-bilinear`.
* Haantjes, J. (1955), "On $X_m$-forming sets of eigenvectors", *Indagationes Mathematicae*
  **17**, 158–162: `def:haantjes-torsion-haantjes`, `thm:haantjes-torsion-shifted`,
  `thm:haantjes-torsion-pow-nijenhuis`, `thm:haantjes-torsion-pow-bracket`.
* Frölicher, A. and Nijenhuis, A. (1956), *Indagationes Mathematicae* **18**, 338–359.
-/

public section

noncomputable section

open Bundle Filter Manifold Set Topology
open scoped ContDiff

namespace Haantjes

section OperatorAlgebra

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]

/-- The `C^∞(M)`-module of smooth vector fields on a smooth manifold `M`. -/
abbrev VectorField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯

/-- A smooth `(1, 1)`-operator field on `M`, represented as a smooth section of `End(TM)`. -/
structure OperatorField (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] where
  /-- The underlying smooth section of the tangent endomorphism bundle. -/
  toSection : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯

variable {M : Type*} {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace OperatorField

/-- Function-like coercion evaluating an operator field at `x : M` as a continuous linear
endomorphism of `TangentSpace I x`. -/
instance instFunLike : DFunLike (OperatorField I M) M
    (fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x) where
  coe K := K.toSection
  coe_injective := by rintro ⟨K⟩ ⟨L⟩ h; congr; exact DFunLike.coe_injective h

@[simp]
theorem toSection_apply (K : OperatorField I M) (x : M) : K.toSection x = K x := by rfl

@[simp]
theorem coe_mk
    (s : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) (x : M) :
    (⟨s⟩ : OperatorField I M) x = s x := by rfl

/-- Two operator fields are equal if and only if they agree on every tangent fiber. -/
@[ext]
theorem ext {K L : OperatorField I M} (h : ∀ x, K x = L x) : K = L :=
  DFunLike.ext K L h

/-- Scalar multiplication of an operator field by a real constant. -/
instance instSMulReal : SMul ℝ (OperatorField I M) where
  smul c K := ⟨c • K.toSection⟩

/-- Pointwise multiplication of an operator field by a smooth real-valued function. -/
instance instSMulContMDiffMap : SMul C^∞⟮I, M; ℝ⟯ (OperatorField I M) where
  smul f K := ⟨f • K.toSection⟩

private def idSection :
    Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯ where
  toFun x := ContinuousLinearMap.id ℝ (TangentSpace I x)
  contMDiff_toFun := by
    refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
      (c := fun _ ↦ ContinuousLinearMap.id ℝ E) fun a x hx₁ _ ↦ ?_
    ext v
    simp [ContinuousLinearMap.inCoordinates,
      (trivializationAt E (TangentSpace I) a).symmL_apply hx₁,
      (trivializationAt E (TangentSpace I) a).linearMapAt_symm hx₁]

/-- Operator fields form an associative unital ring under fiberwise composition and pointwise
addition. -/
instance instRing : Ring (OperatorField I M) where
  zero := ⟨0⟩
  one := ⟨{
    toFun x := ContinuousLinearMap.id ℝ (TangentSpace I x)
    contMDiff_toFun := by exact idSection.contMDiff }⟩
  add K L := ⟨K.toSection + L.toSection⟩
  neg K := ⟨-K.toSection⟩
  sub K L := ⟨K.toSection - L.toSection⟩
  mul K L := ⟨K.toSection.clmComp L.toSection⟩
  add_assoc K L P := OperatorField.ext fun x ↦ by
    change (K.toSection + L.toSection + P.toSection) x =
      (K.toSection + (L.toSection + P.toSection)) x
    simp [add_assoc]
  zero_add K := OperatorField.ext fun x ↦ by change (0 + K.toSection) x = K.toSection x; simp
  add_zero K := OperatorField.ext fun x ↦ by change (K.toSection + 0) x = K.toSection x; simp
  nsmul n K := ⟨n • K.toSection⟩
  nsmul_zero K := OperatorField.ext fun x ↦ by change ((0 : ℕ) • K.toSection) x = 0; simp
  nsmul_succ n K := OperatorField.ext fun x ↦ by
    change ((n + 1) • K.toSection) x = (n • K.toSection + K.toSection) x
    simp [add_one_mul]
  zsmul n K := ⟨n • K.toSection⟩
  zsmul_zero' K := OperatorField.ext fun x ↦ by change ((0 : ℤ) • K.toSection) x = 0; simp
  zsmul_succ' n K := OperatorField.ext fun x ↦ by
    change ((n.succ : ℤ) • K.toSection) x = ((n : ℤ) • K.toSection + K.toSection) x
    simp [add_one_mul]
  zsmul_neg' n K := OperatorField.ext fun x ↦ by
    change (Int.negSucc n • K.toSection) x = (-(↑n.succ • K.toSection)) x; simp
  neg_add_cancel K := OperatorField.ext fun x ↦ by change (-K.toSection + K.toSection) x = 0; simp
  sub_eq_add_neg K L := OperatorField.ext fun x ↦ by
    change (K.toSection - L.toSection) x = (K.toSection + -L.toSection) x; simp [sub_eq_add_neg]
  add_comm K L := OperatorField.ext fun x ↦ by
    change (K.toSection + L.toSection) x = (L.toSection + K.toSection) x; simp [add_comm]
  left_distrib K L P := OperatorField.ext fun x ↦ by
    change (K.toSection.clmComp (L.toSection + P.toSection)) x =
      (K.toSection.clmComp L.toSection + K.toSection.clmComp P.toSection) x
    simp [ContinuousLinearMap.comp_add]
  right_distrib K L P := OperatorField.ext fun x ↦ by
    change ((K.toSection + L.toSection).clmComp P.toSection) x =
      (K.toSection.clmComp P.toSection + L.toSection.clmComp P.toSection) x
    simp [ContinuousLinearMap.add_comp]
  zero_mul K := OperatorField.ext fun x ↦ by
    change ((0 : Cₛ^∞⟮I; E →L[ℝ] E, fun y : M ↦ TangentSpace I y →L[ℝ] TangentSpace I y⟯).clmComp
      K.toSection) x = 0; simp
  mul_zero K := OperatorField.ext fun x ↦ by change (K.toSection.clmComp 0) x = 0; simp
  mul_assoc K L P := OperatorField.ext fun x ↦ by
    change ((K.toSection.clmComp L.toSection).clmComp P.toSection) x =
      (K.toSection.clmComp (L.toSection.clmComp P.toSection)) x
    simp [ContinuousLinearMap.comp_assoc]
  one_mul K := OperatorField.ext fun x ↦
    (ContMDiffSection.clmComp_apply _ K.toSection x).trans (ContinuousLinearMap.id_comp _)
  mul_one K := OperatorField.ext fun x ↦
    (ContMDiffSection.clmComp_apply K.toSection _ x).trans (ContinuousLinearMap.comp_id _)

@[simp] theorem zero_apply (x : M) : (0 : OperatorField I M) x = 0 := by
  change (0 : Cₛ^∞⟮I; E →L[ℝ] E, fun x : M ↦ TangentSpace I x →L[ℝ] TangentSpace I x⟯) x = 0; simp

@[simp] theorem one_apply (x : M) :
    (1 : OperatorField I M) x = ContinuousLinearMap.id ℝ (TangentSpace I x) := by rfl

@[simp] theorem add_apply (K L : OperatorField I M) (x : M) : (K + L) x = K x + L x := by
  change (K.toSection + L.toSection) x = K.toSection x + L.toSection x; simp

@[simp] theorem neg_apply (K : OperatorField I M) (x : M) : (-K) x = -K x := by
  change (-K.toSection) x = -K.toSection x; simp

@[simp] theorem sub_apply (K L : OperatorField I M) (x : M) : (K - L) x = K x - L x := by
  change (K.toSection - L.toSection) x = K.toSection x - L.toSection x; simp

@[simp] theorem mul_apply (K L : OperatorField I M) (x : M) : (K * L) x = (K x).comp (L x) :=
  ContMDiffSection.clmComp_apply K.toSection L.toSection x

@[simp] theorem smul_apply (c : ℝ) (K : OperatorField I M) (x : M) : (c • K) x = c • K x := by
  change (c • K.toSection) x = c • K.toSection x; simp

@[simp] theorem smul_contMDiffMap_apply (f : C^∞⟮I, M; ℝ⟯) (K : OperatorField I M) (x : M) :
    (f • K) x = f x • K x :=
  ContMDiffSection.smul_apply f K.toSection x

/-- Real vector space structure on operator fields. -/
instance instModuleReal : Module ℝ (OperatorField I M) where
  one_smul K := OperatorField.ext fun x ↦ by simp
  mul_smul a b K := OperatorField.ext fun x ↦ by simp [mul_smul]
  smul_zero a := OperatorField.ext fun x ↦ by simp
  smul_add a K L := OperatorField.ext fun x ↦ by simp [smul_add]
  add_smul a b K := OperatorField.ext fun x ↦ by simp [add_smul]
  zero_smul K := OperatorField.ext fun x ↦ by simp

/-- Module structure over the ring of smooth real-valued functions `C^∞(M)`. -/
instance instModuleContMDiffMap : Module C^∞⟮I, M; ℝ⟯ (OperatorField I M) where
  one_smul K := OperatorField.ext fun x ↦ by simp
  mul_smul f g K := OperatorField.ext fun x ↦ by simp [mul_smul]
  smul_zero f := OperatorField.ext fun x ↦ by simp
  smul_add f K L := OperatorField.ext fun x ↦ by simp [smul_add]
  add_smul f g K := OperatorField.ext fun x ↦ by simp [add_smul]
  zero_smul K := OperatorField.ext fun x ↦ by simp

/-- Scalar tower compatibility between `ℝ`, `C^∞(M)`, and `OperatorField I M`. -/
instance instIsScalarTowerRealContMDiffMap :
    IsScalarTower ℝ C^∞⟮I, M; ℝ⟯ (OperatorField I M) where
  smul_assoc c f K := OperatorField.ext fun x ↦ by simp [mul_smul]

/-- Commutativity of constant real scalars and smooth-function scalars on operator fields. -/
instance instSMulCommClassRealContMDiffMap :
    SMulCommClass ℝ C^∞⟮I, M; ℝ⟯ (OperatorField I M) where
  smul_comm c f K := OperatorField.ext fun x ↦ by
    simp only [smul_apply, smul_contMDiffMap_apply]; exact smul_comm c (f x) (K x)

/-- Operator fields form an `ℝ`-algebra. -/
instance instAlgebraReal : Algebra ℝ (OperatorField I M) :=
  Algebra.ofModule (fun c K L ↦ OperatorField.ext fun x ↦ by simp)
    (fun c K L ↦ OperatorField.ext fun x ↦ by simp)

/-- Operator fields form an associative unital algebra over `C^∞(M)`. -/
instance instAlgebraContMDiffMap : Algebra C^∞⟮I, M; ℝ⟯ (OperatorField I M) :=
  Algebra.ofModule (fun f K L ↦ OperatorField.ext fun x ↦ by simp)
    (fun f K L ↦ OperatorField.ext fun x ↦ by simp)

/-- Smooth action of an operator field `K` on a vector field `X`, producing `x ↦ K_x(X_x)`. -/
def applyVectorField (K : OperatorField I M) (X : VectorField I M) : VectorField I M :=
  ⟨fun x ↦ K x (X x), K.toSection.contMDiff.clm_bundle_apply X.contMDiff⟩

@[simp] theorem applyVectorField_apply (K : OperatorField I M) (X : VectorField I M) (x : M) :
    K.applyVectorField X x = K x (X x) := by rfl

@[simp] theorem zero_applyVectorField (X : VectorField I M) :
    (0 : OperatorField I M).applyVectorField X = 0 := by ext x; simp

@[simp] theorem applyVectorField_zero (K : OperatorField I M) :
    K.applyVectorField 0 = 0 := by ext x; simp

@[simp] theorem one_applyVectorField (X : VectorField I M) :
    (1 : OperatorField I M).applyVectorField X = X := by ext x; simp

theorem add_applyVectorField (K L : OperatorField I M) (X : VectorField I M) :
    (K + L).applyVectorField X = K.applyVectorField X + L.applyVectorField X := by ext x; simp

theorem applyVectorField_add (K : OperatorField I M) (X Y : VectorField I M) :
    K.applyVectorField (X + Y) = K.applyVectorField X + K.applyVectorField Y := by ext x; simp

theorem neg_applyVectorField (K : OperatorField I M) (X : VectorField I M) :
    (-K).applyVectorField X = -K.applyVectorField X := by ext x; simp

theorem applyVectorField_neg (K : OperatorField I M) (X : VectorField I M) :
    K.applyVectorField (-X) = -K.applyVectorField X := by ext x; simp

theorem sub_applyVectorField (K L : OperatorField I M) (X : VectorField I M) :
    (K - L).applyVectorField X = K.applyVectorField X - L.applyVectorField X := by ext x; simp

theorem applyVectorField_sub (K : OperatorField I M) (X Y : VectorField I M) :
    K.applyVectorField (X - Y) = K.applyVectorField X - K.applyVectorField Y := by ext x; simp

/-- Composition of operator fields corresponds to iterated action on vector fields. -/
theorem mul_applyVectorField (K₁ K₂ : OperatorField I M) (X : VectorField I M) :
    (K₁ * K₂).applyVectorField X = K₁.applyVectorField (K₂.applyVectorField X) := by ext x; simp

theorem applyVectorField_smul (K : OperatorField I M) (c : ℝ) (X : VectorField I M) :
    K.applyVectorField (c • X) = c • K.applyVectorField X := by ext x; simp

/-- `C^∞(M)`-linearity of `applyVectorField` in the operator-field argument. -/
theorem smul_contMDiffMap_applyVectorField (f : C^∞⟮I, M; ℝ⟯) (K : OperatorField I M)
    (X : VectorField I M) :
    (f • K).applyVectorField X = f • K.applyVectorField X := by ext x; simp

/-- `C^∞(M)`-linearity of `applyVectorField` in the vector-field argument. -/
theorem applyVectorField_smul_contMDiffMap (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : VectorField I M) :
    K.applyVectorField (f • X) = f • K.applyVectorField X := by ext x; simp

end OperatorField

/-- The scalar operator field `f • 1` multiplying every tangent vector at `x` by `f(x)`. -/
def scalarOperator (f : C^∞⟮I, M; ℝ⟯) : OperatorField I M :=
  f • 1

theorem scalarOperator_def (f : C^∞⟮I, M; ℝ⟯) : scalarOperator f = f • (1 : OperatorField I M) :=
  by rfl

@[simp]
theorem scalarOperator_apply (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    scalarOperator f x = f x • ContinuousLinearMap.id ℝ (TangentSpace I x) := by
  rw [scalarOperator_def, OperatorField.smul_contMDiffMap_apply, OperatorField.one_apply]

@[simp] theorem scalarOperator_zero : scalarOperator (0 : C^∞⟮I, M; ℝ⟯) = 0 := by ext x v; simp

@[simp] theorem scalarOperator_one : scalarOperator (1 : C^∞⟮I, M; ℝ⟯) = 1 := by ext x v; simp

theorem scalarOperator_mul (f g : C^∞⟮I, M; ℝ⟯) :
    scalarOperator (f * g) = scalarOperator f * scalarOperator g := by
  ext x v; simp [mul_comm (f x) (g x), mul_smul]

/-- Every scalar operator field commutes with every operator field. -/
theorem commute_scalarOperator (f : C^∞⟮I, M; ℝ⟯) (K : OperatorField I M) :
    Commute (scalarOperator f) K := by
  rw [Commute, SemiconjBy]; ext x v; simp

@[simp]
theorem scalarOperator_applyVectorField (f : C^∞⟮I, M; ℝ⟯) (X : VectorField I M) :
    (scalarOperator f).applyVectorField X = f • X := by
  rw [scalarOperator_def, OperatorField.smul_contMDiffMap_applyVectorField,
    OperatorField.one_applyVectorField]

private theorem sub_scalarOperator_applyVectorField (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X : VectorField I M) :
    (K - scalarOperator f).applyVectorField X = K.applyVectorField X - f • X := by
  rw [OperatorField.sub_applyVectorField, scalarOperator_applyVectorField]

private theorem commute_sub_scalarOperator (K : OperatorField I M) (f g : C^∞⟮I, M; ℝ⟯) :
    Commute (K - scalarOperator f) (K - scalarOperator g) :=
  ((Commute.refl K).sub_right (commute_scalarOperator g K).symm).sub_left
    (commute_scalarOperator f _)

private theorem commute_sub_scalarOperator_self (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯) :
    Commute (K - scalarOperator f) K :=
  (Commute.refl K).sub_left (commute_scalarOperator f K)

private theorem vectorFieldDerivation_smul (f g : C^∞⟮I, M; ℝ⟯) (X : VectorField I M) :
    TauCeti.vectorFieldDerivation (f • X) g = f * TauCeti.vectorFieldDerivation X g := by
  ext x
  simp only [ContMDiffSection.vectorFieldDerivation_apply_apply, ContMDiffSection.smul_apply,
    map_smul, mvfderiv_apply_eq_mfderiv_apply, ContMDiffMap.coe_mul, Pi.mul_apply]
  exact smul_eq_mul (f x) _

end OperatorAlgebra

section LieBracketAndTorsion

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth Lie bracket `[X, Y]` of two smooth vector fields on `M`. -/
def lieBracket (X Y : VectorField I M) : VectorField I M :=
  ⟨_root_.VectorField.mlieBracket I X Y,
    _root_.VectorField.contMDiff_mlieBracket X.contMDiff Y.contMDiff⟩

@[simp]
theorem lieBracket_apply (X Y : VectorField I M) (x : M) :
    lieBracket X Y x = _root_.VectorField.mlieBracket I X Y x := by rfl

/-- On a finite-dimensional manifold, `lieBracket` coincides with the bracket of the tangent Lie
algebroid. -/
theorem lieBracket_eq_tangent_bracket [FiniteDimensional ℝ E] (X Y : VectorField I M) :
    lieBracket X Y = (TauCeti.LieAlgebroid.tangent I M).bracket X Y := by ext x; simp

@[simp] theorem lieBracket_self (X : VectorField I M) : lieBracket X X = 0 := by ext x; simp

/-- Skew-symmetry of the smooth Lie bracket of vector fields. -/
theorem lieBracket_swap (X Y : VectorField I M) : lieBracket X Y = -lieBracket Y X := by
  ext x; exact _root_.VectorField.mlieBracket_swap_apply

@[simp] theorem lieBracket_zero_left (Y : VectorField I M) : lieBracket 0 Y = 0 := by
  ext x; change _root_.VectorField.mlieBracket I 0 Y x = 0
  rw [_root_.VectorField.mlieBracket_zero_left, Pi.zero_apply]

@[simp] theorem lieBracket_zero_right (X : VectorField I M) : lieBracket X 0 = 0 := by
  ext x; change _root_.VectorField.mlieBracket I X 0 x = 0
  rw [_root_.VectorField.mlieBracket_zero_right, Pi.zero_apply]

theorem lieBracket_add_left (X₁ X₂ Y : VectorField I M) :
    lieBracket (X₁ + X₂) Y = lieBracket X₁ Y + lieBracket X₂ Y := by
  ext x; exact _root_.VectorField.mlieBracket_add_left X₁.mdifferentiableAt X₂.mdifferentiableAt

theorem lieBracket_add_right (X Y₁ Y₂ : VectorField I M) :
    lieBracket X (Y₁ + Y₂) = lieBracket X Y₁ + lieBracket X Y₂ := by
  ext x; exact _root_.VectorField.mlieBracket_add_right Y₁.mdifferentiableAt Y₂.mdifferentiableAt

theorem lieBracket_neg_left (X Y : VectorField I M) : lieBracket (-X) Y = -lieBracket X Y := by
  ext x; exact _root_.VectorField.mlieBracket_neg_left

theorem lieBracket_neg_right (X Y : VectorField I M) : lieBracket X (-Y) = -lieBracket X Y := by
  ext x; exact _root_.VectorField.mlieBracket_neg_right

theorem lieBracket_sub_left (X₁ X₂ Y : VectorField I M) :
    lieBracket (X₁ - X₂) Y = lieBracket X₁ Y - lieBracket X₂ Y := by
  rw [sub_eq_add_neg, lieBracket_add_left, lieBracket_neg_left, ← sub_eq_add_neg]

theorem lieBracket_sub_right (X Y₁ Y₂ : VectorField I M) :
    lieBracket X (Y₁ - Y₂) = lieBracket X Y₁ - lieBracket X Y₂ := by
  rw [sub_eq_add_neg, lieBracket_add_right, lieBracket_neg_right, ← sub_eq_add_neg]

/-- Leibniz rule for the smooth Lie bracket in its second argument:
`[X, f • Y] = f • [X, Y] + (X f) • Y`. -/
theorem lieBracket_smul_right (X Y : VectorField I M) (f : C^∞⟮I, M; ℝ⟯) :
    lieBracket X (f • Y) = f • lieBracket X Y + (TauCeti.vectorFieldDerivation X f) • Y := by
  ext x
  have hfY : ⇑(f • Y) = ⇑f • ⇑Y := funext (ContMDiffSection.smul_apply f Y)
  simp only [lieBracket_apply, ContMDiffSection.coe_add, Pi.add_apply,
    ContMDiffSection.smul_apply]
  rw [hfY, _root_.VectorField.mlieBracket_smul_right
    (f.contMDiff.mdifferentiableAt (by simp)) Y.mdifferentiableAt,
    ContMDiffSection.vectorFieldDerivation_apply_apply, add_comm]

/-- Leibniz rule for the smooth Lie bracket in its first argument:
`[f • X, Y] = f • [X, Y] - (Y f) • X`. -/
theorem lieBracket_smul_left (X Y : VectorField I M) (f : C^∞⟮I, M; ℝ⟯) :
    lieBracket (f • X) Y = f • lieBracket X Y - (TauCeti.vectorFieldDerivation Y f) • X := by
  rw [lieBracket_swap, lieBracket_smul_right, neg_add, ← smul_neg, ← lieBracket_swap,
    sub_eq_add_neg]

/-- Germ locality of the smooth Lie bracket at a point. -/
theorem lieBracket_congr_of_eventuallyEq {X X' Y Y' : VectorField I M} {x : M}
    (hX : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (X' : ∀ y, TangentSpace I y))
    (hY : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (Y' : ∀ y, TangentSpace I y)) :
    lieBracket X Y x = lieBracket X' Y' x :=
  hX.mlieBracket_vectorField_eq hY

/-- The Nijenhuis torsion `τ_K(X, Y) = K²[X, Y] + [KX, KY] - K([X, KY] + [KX, Y])` of an operator
field `K` evaluated on smooth vector fields `X` and `Y`. -/
def nijenhuisTorsion (K : OperatorField I M) (X Y : VectorField I M) : VectorField I M :=
  (K ^ 2).applyVectorField (lieBracket X Y) +
    lieBracket (K.applyVectorField X) (K.applyVectorField Y) -
    K.applyVectorField (lieBracket X (K.applyVectorField Y) + lieBracket (K.applyVectorField X) Y)

theorem nijenhuisTorsion_def (K : OperatorField I M) (X Y : VectorField I M) :
    nijenhuisTorsion K X Y =
      (K ^ 2).applyVectorField (lieBracket X Y) +
        lieBracket (K.applyVectorField X) (K.applyVectorField Y) -
        K.applyVectorField
          (lieBracket X (K.applyVectorField Y) + lieBracket (K.applyVectorField X) Y) := by rfl

@[simp]
theorem nijenhuisTorsion_apply (K : OperatorField I M) (X Y : VectorField I M) (x : M) :
    nijenhuisTorsion K X Y x =
      (K ^ 2) x (lieBracket X Y x) +
        lieBracket (K.applyVectorField X) (K.applyVectorField Y) x -
        K x (lieBracket X (K.applyVectorField Y) x + lieBracket (K.applyVectorField X) Y x) := by
  rfl

@[simp]
theorem nijenhuisTorsion_self (K : OperatorField I M) (X : VectorField I M) :
    nijenhuisTorsion K X X = 0 := by
  have hswap : lieBracket X (K.applyVectorField X) + lieBracket (K.applyVectorField X) X = 0 := by
    rw [lieBracket_swap X (K.applyVectorField X)]; abel
  rw [nijenhuisTorsion_def, lieBracket_self, lieBracket_self, OperatorField.applyVectorField_zero,
    add_zero, hswap, OperatorField.applyVectorField_zero, sub_zero]

/-- Skew-symmetry of the Nijenhuis torsion in its vector-field arguments. -/
theorem nijenhuisTorsion_swap (K : OperatorField I M) (X Y : VectorField I M) :
    nijenhuisTorsion K Y X = -nijenhuisTorsion K X Y := by
  rw [nijenhuisTorsion_def, nijenhuisTorsion_def, lieBracket_swap Y X,
    lieBracket_swap (K.applyVectorField Y) (K.applyVectorField X),
    lieBracket_swap Y (K.applyVectorField X), lieBracket_swap (K.applyVectorField Y) X]
  simp only [OperatorField.applyVectorField_add, OperatorField.applyVectorField_neg]; abel

@[simp] theorem nijenhuisTorsion_zero_left (K : OperatorField I M) (Y : VectorField I M) :
    nijenhuisTorsion K 0 Y = 0 := by simp [nijenhuisTorsion_def]

@[simp] theorem nijenhuisTorsion_zero_right (K : OperatorField I M) (X : VectorField I M) :
    nijenhuisTorsion K X 0 = 0 := by simp [nijenhuisTorsion_def]

theorem nijenhuisTorsion_add_left (K : OperatorField I M) (X₁ X₂ Y : VectorField I M) :
    nijenhuisTorsion K (X₁ + X₂) Y = nijenhuisTorsion K X₁ Y + nijenhuisTorsion K X₂ Y := by
  simp only [nijenhuisTorsion_def, OperatorField.applyVectorField_add, lieBracket_add_left]; abel

theorem nijenhuisTorsion_add_right (K : OperatorField I M) (X Y₁ Y₂ : VectorField I M) :
    nijenhuisTorsion K X (Y₁ + Y₂) = nijenhuisTorsion K X Y₁ + nijenhuisTorsion K X Y₂ := by
  simp only [nijenhuisTorsion_def, OperatorField.applyVectorField_add, lieBracket_add_right]; abel

theorem nijenhuisTorsion_sub_left (K : OperatorField I M) (X₁ X₂ Y : VectorField I M) :
    nijenhuisTorsion K (X₁ - X₂) Y = nijenhuisTorsion K X₁ Y - nijenhuisTorsion K X₂ Y := by
  simp only [nijenhuisTorsion_def, OperatorField.applyVectorField_sub,
    OperatorField.applyVectorField_add, lieBracket_sub_left]; abel

theorem nijenhuisTorsion_sub_right (K : OperatorField I M) (X Y₁ Y₂ : VectorField I M) :
    nijenhuisTorsion K X (Y₁ - Y₂) = nijenhuisTorsion K X Y₁ - nijenhuisTorsion K X Y₂ := by
  simp only [nijenhuisTorsion_def, OperatorField.applyVectorField_sub,
    OperatorField.applyVectorField_add, lieBracket_sub_right]; abel

/-- `C^∞(M)`-linearity of the Nijenhuis torsion in its first vector-field argument, establishing
tensoriality as a vector-valued 2-form. -/
theorem nijenhuisTorsion_smul_left (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    nijenhuisTorsion K (f • X) Y = f • nijenhuisTorsion K X Y := by
  simp only [nijenhuisTorsion_def, sq, OperatorField.mul_applyVectorField,
    OperatorField.applyVectorField_smul_contMDiffMap, lieBracket_smul_left,
    OperatorField.applyVectorField_add, OperatorField.applyVectorField_sub, smul_add, smul_sub]
  abel

/-- `C^∞(M)`-linearity of the Nijenhuis torsion in its second vector-field argument. -/
theorem nijenhuisTorsion_smul_right (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    nijenhuisTorsion K X (f • Y) = f • nijenhuisTorsion K X Y := by
  rw [nijenhuisTorsion_swap, nijenhuisTorsion_smul_left, ← smul_neg, ← nijenhuisTorsion_swap]

/-- Germ locality of the Nijenhuis torsion on neighborhoods. -/
theorem eventuallyEq_nijenhuisTorsion {K K' : OperatorField I M} {X X' Y Y' : VectorField I M}
    {x : M} (hK : ∀ᶠ y in 𝓝 x, K y = K' y)
    (hX : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (X' : ∀ y, TangentSpace I y))
    (hY : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (Y' : ∀ y, TangentSpace I y)) :
    (nijenhuisTorsion K X Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (nijenhuisTorsion K' X' Y' : ∀ y, TangentSpace I y) := by
  have hKX : (K.applyVectorField X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (K'.applyVectorField X' : ∀ y, TangentSpace I y) := by
    filter_upwards [hK, hX] with y hKy hXy; exact congr($(hKy) $(hXy))
  have hKY : (K.applyVectorField Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (K'.applyVectorField Y' : ∀ y, TangentSpace I y) := by
    filter_upwards [hK, hY] with y hKy hYy; exact congr($(hKy) $(hYy))
  filter_upwards [hK, hX.mlieBracket_vectorField hY, hKX.mlieBracket_vectorField hKY,
    hX.mlieBracket_vectorField hKY, hKX.mlieBracket_vectorField hY] with y hKy h1 h2 h3 h4
  have hK2y : (K ^ 2) y = (K' ^ 2) y := by simp [sq, hKy]
  change (K ^ 2) y (_root_.VectorField.mlieBracket I X Y y) +
      _root_.VectorField.mlieBracket I (K.applyVectorField X) (K.applyVectorField Y) y -
      K y (_root_.VectorField.mlieBracket I X (K.applyVectorField Y) y +
        _root_.VectorField.mlieBracket I (K.applyVectorField X) Y y) = _
  rw [hK2y, h1, h2, hKy, h3, h4]; rfl

/-- Pointwise germ locality of the Nijenhuis torsion at `x`. -/
theorem nijenhuisTorsion_congr_of_eventuallyEq {K K' : OperatorField I M}
    {X X' Y Y' : VectorField I M} {x : M} (hK : ∀ᶠ y in 𝓝 x, K y = K' y)
    (hX : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (X' : ∀ y, TangentSpace I y))
    (hY : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (Y' : ∀ y, TangentSpace I y)) :
    nijenhuisTorsion K X Y x = nijenhuisTorsion K' X' Y' x :=
  (eventuallyEq_nijenhuisTorsion hK hX hY).self_of_nhds

/-- The Haantjes torsion `H_K(X, Y) = K² τ_K(X, Y) + τ_K(KX, KY) - K(τ_K(X, KY) + τ_K(KX, Y))`
of an operator field `K` evaluated on smooth vector fields `X` and `Y`. -/
def haantjesTorsion (K : OperatorField I M) (X Y : VectorField I M) : VectorField I M :=
  (K ^ 2).applyVectorField (nijenhuisTorsion K X Y) +
    nijenhuisTorsion K (K.applyVectorField X) (K.applyVectorField Y) -
    K.applyVectorField
      (nijenhuisTorsion K X (K.applyVectorField Y) +
        nijenhuisTorsion K (K.applyVectorField X) Y)

theorem haantjesTorsion_def (K : OperatorField I M) (X Y : VectorField I M) :
    haantjesTorsion K X Y =
      (K ^ 2).applyVectorField (nijenhuisTorsion K X Y) +
        nijenhuisTorsion K (K.applyVectorField X) (K.applyVectorField Y) -
        K.applyVectorField
          (nijenhuisTorsion K X (K.applyVectorField Y) +
            nijenhuisTorsion K (K.applyVectorField X) Y) := by rfl

@[simp]
theorem haantjesTorsion_apply (K : OperatorField I M) (X Y : VectorField I M) (x : M) :
    haantjesTorsion K X Y x =
      (K ^ 2) x (nijenhuisTorsion K X Y x) +
        nijenhuisTorsion K (K.applyVectorField X) (K.applyVectorField Y) x -
        K x (nijenhuisTorsion K X (K.applyVectorField Y) x +
          nijenhuisTorsion K (K.applyVectorField X) Y x) := by rfl

@[simp]
theorem haantjesTorsion_self (K : OperatorField I M) (X : VectorField I M) :
    haantjesTorsion K X X = 0 := by
  have hswap : nijenhuisTorsion K X (K.applyVectorField X) +
      nijenhuisTorsion K (K.applyVectorField X) X = 0 := by
    rw [nijenhuisTorsion_swap K X (K.applyVectorField X)]; abel
  rw [haantjesTorsion_def, nijenhuisTorsion_self, nijenhuisTorsion_self,
    OperatorField.applyVectorField_zero, add_zero, hswap,
    OperatorField.applyVectorField_zero, sub_zero]

/-- Skew-symmetry of the Haantjes torsion in its vector-field arguments. -/
theorem haantjesTorsion_swap (K : OperatorField I M) (X Y : VectorField I M) :
    haantjesTorsion K Y X = -haantjesTorsion K X Y := by
  rw [haantjesTorsion_def, haantjesTorsion_def, nijenhuisTorsion_swap K Y X,
    nijenhuisTorsion_swap K (K.applyVectorField Y) (K.applyVectorField X),
    nijenhuisTorsion_swap K Y (K.applyVectorField X),
    nijenhuisTorsion_swap K (K.applyVectorField Y) X]
  simp only [OperatorField.applyVectorField_add, OperatorField.applyVectorField_neg]; abel

@[simp] theorem haantjesTorsion_zero_left (K : OperatorField I M) (Y : VectorField I M) :
    haantjesTorsion K 0 Y = 0 := by simp [haantjesTorsion_def]

@[simp] theorem haantjesTorsion_zero_right (K : OperatorField I M) (X : VectorField I M) :
    haantjesTorsion K X 0 = 0 := by simp [haantjesTorsion_def]

theorem haantjesTorsion_add_left (K : OperatorField I M) (X₁ X₂ Y : VectorField I M) :
    haantjesTorsion K (X₁ + X₂) Y = haantjesTorsion K X₁ Y + haantjesTorsion K X₂ Y := by
  simp only [haantjesTorsion_def, OperatorField.applyVectorField_add, nijenhuisTorsion_add_left]
  abel

theorem haantjesTorsion_add_right (K : OperatorField I M) (X Y₁ Y₂ : VectorField I M) :
    haantjesTorsion K X (Y₁ + Y₂) = haantjesTorsion K X Y₁ + haantjesTorsion K X Y₂ := by
  simp only [haantjesTorsion_def, OperatorField.applyVectorField_add, nijenhuisTorsion_add_right]
  abel

theorem haantjesTorsion_sub_left (K : OperatorField I M) (X₁ X₂ Y : VectorField I M) :
    haantjesTorsion K (X₁ - X₂) Y = haantjesTorsion K X₁ Y - haantjesTorsion K X₂ Y := by
  simp only [haantjesTorsion_def, OperatorField.applyVectorField_sub,
    OperatorField.applyVectorField_add, nijenhuisTorsion_sub_left]; abel

theorem haantjesTorsion_sub_right (K : OperatorField I M) (X Y₁ Y₂ : VectorField I M) :
    haantjesTorsion K X (Y₁ - Y₂) = haantjesTorsion K X Y₁ - haantjesTorsion K X Y₂ := by
  simp only [haantjesTorsion_def, OperatorField.applyVectorField_sub,
    OperatorField.applyVectorField_add, nijenhuisTorsion_sub_right]; abel

/-- `C^∞(M)`-linearity of the Haantjes torsion in its first vector-field argument. -/
theorem haantjesTorsion_smul_left (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    haantjesTorsion K (f • X) Y = f • haantjesTorsion K X Y := by
  simp only [haantjesTorsion_def, OperatorField.applyVectorField_smul_contMDiffMap,
    nijenhuisTorsion_smul_left, OperatorField.applyVectorField_add, smul_sub, smul_add]

/-- `C^∞(M)`-linearity of the Haantjes torsion in its second vector-field argument. -/
theorem haantjesTorsion_smul_right (K : OperatorField I M) (f : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    haantjesTorsion K X (f • Y) = f • haantjesTorsion K X Y := by
  rw [haantjesTorsion_swap, haantjesTorsion_smul_left, ← smul_neg, ← haantjesTorsion_swap]

/-- Germ locality of the Haantjes torsion on neighborhoods. -/
theorem eventuallyEq_haantjesTorsion {K K' : OperatorField I M} {X X' Y Y' : VectorField I M}
    {x : M} (hK : ∀ᶠ y in 𝓝 x, K y = K' y)
    (hX : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (X' : ∀ y, TangentSpace I y))
    (hY : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (Y' : ∀ y, TangentSpace I y)) :
    (haantjesTorsion K X Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (haantjesTorsion K' X' Y' : ∀ y, TangentSpace I y) := by
  have hKX : (K.applyVectorField X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (K'.applyVectorField X' : ∀ y, TangentSpace I y) := by
    filter_upwards [hK, hX] with y hKy hXy; exact congr($(hKy) $(hXy))
  have hKY : (K.applyVectorField Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      (K'.applyVectorField Y' : ∀ y, TangentSpace I y) := by
    filter_upwards [hK, hY] with y hKy hYy; exact congr($(hKy) $(hYy))
  filter_upwards [hK, eventuallyEq_nijenhuisTorsion hK hX hY,
    eventuallyEq_nijenhuisTorsion hK hKX hKY, eventuallyEq_nijenhuisTorsion hK hX hKY,
    eventuallyEq_nijenhuisTorsion hK hKX hY] with y hKy h1 h2 h3 h4
  have hK2y : (K ^ 2) y = (K' ^ 2) y := by simp [sq, hKy]
  change (K ^ 2) y (nijenhuisTorsion K X Y y) +
      nijenhuisTorsion K (K.applyVectorField X) (K.applyVectorField Y) y -
      K y (nijenhuisTorsion K X (K.applyVectorField Y) y +
        nijenhuisTorsion K (K.applyVectorField X) Y y) = _
  rw [hK2y, h1, h2, hKy, h3, h4]; rfl

/-- Pointwise germ locality of the Haantjes torsion at `x`. -/
theorem haantjesTorsion_congr_of_eventuallyEq {K K' : OperatorField I M}
    {X X' Y Y' : VectorField I M} {x : M} (hK : ∀ᶠ y in 𝓝 x, K y = K' y)
    (hX : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (X' : ∀ y, TangentSpace I y))
    (hY : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (Y' : ∀ y, TangentSpace I y)) :
    haantjesTorsion K X Y x = haantjesTorsion K' X' Y' x :=
  (eventuallyEq_haantjesTorsion hK hX hY).self_of_nhds

/-- An operator field `K` is a Nijenhuis operator if its Nijenhuis torsion vanishes identically. -/
def IsNijenhuisOperator (K : OperatorField I M) : Prop :=
  ∀ X Y : VectorField I M, nijenhuisTorsion K X Y = 0

/-- An operator field `K` is a Nijenhuis operator on `U ⊆ M` if its Nijenhuis torsion vanishes at
every point of `U` for all smooth vector fields. -/
def IsNijenhuisOperatorOn (K : OperatorField I M) (U : Set M) : Prop :=
  ∀ X Y : VectorField I M, ∀ x ∈ U, nijenhuisTorsion K X Y x = 0

/-- An operator field `K` is a Haantjes operator if its Haantjes torsion vanishes identically. -/
def IsHaantjesOperator (K : OperatorField I M) : Prop :=
  ∀ X Y : VectorField I M, haantjesTorsion K X Y = 0

/-- An operator field `K` is a Haantjes operator on `U ⊆ M` if its Haantjes torsion vanishes at
every point of `U` for all smooth vector fields. -/
def IsHaantjesOperatorOn (K : OperatorField I M) (U : Set M) : Prop :=
  ∀ X Y : VectorField I M, ∀ x ∈ U, haantjesTorsion K X Y x = 0

@[simp] theorem isNijenhuisOperator_iff (K : OperatorField I M) :
    IsNijenhuisOperator K ↔ ∀ X Y : VectorField I M, nijenhuisTorsion K X Y = 0 := by rfl

@[simp] theorem isNijenhuisOperatorOn_iff (K : OperatorField I M) (U : Set M) :
    IsNijenhuisOperatorOn K U ↔
      ∀ X Y : VectorField I M, ∀ x ∈ U, nijenhuisTorsion K X Y x = 0 := by rfl

@[simp] theorem isHaantjesOperator_iff (K : OperatorField I M) :
    IsHaantjesOperator K ↔ ∀ X Y : VectorField I M, haantjesTorsion K X Y = 0 := by rfl

@[simp] theorem isHaantjesOperatorOn_iff (K : OperatorField I M) (U : Set M) :
    IsHaantjesOperatorOn K U ↔
      ∀ X Y : VectorField I M, ∀ x ∈ U, haantjesTorsion K X Y x = 0 := by rfl

theorem isNijenhuisOperatorOn_univ_iff (K : OperatorField I M) :
    IsNijenhuisOperatorOn K univ ↔ IsNijenhuisOperator K :=
  ⟨fun h X Y ↦ ContMDiffSection.ext fun x ↦ h X Y x trivial, fun h X Y x _ ↦ by simp [h X Y]⟩

theorem isHaantjesOperatorOn_univ_iff (K : OperatorField I M) :
    IsHaantjesOperatorOn K univ ↔ IsHaantjesOperator K :=
  ⟨fun h X Y ↦ ContMDiffSection.ext fun x ↦ h X Y x trivial, fun h X Y x _ ↦ by simp [h X Y]⟩

/-- Every Nijenhuis operator is a Haantjes operator. -/
theorem IsNijenhuisOperator.isHaantjesOperator {K : OperatorField I M}
    (hK : IsNijenhuisOperator K) : IsHaantjesOperator K := fun X Y ↦ by
  simp [haantjesTorsion_def, hK X Y, hK (K.applyVectorField X) (K.applyVectorField Y),
    hK X (K.applyVectorField Y), hK (K.applyVectorField X) Y]

/-- Every Nijenhuis operator on `U` is a Haantjes operator on `U`. -/
theorem IsNijenhuisOperatorOn.isHaantjesOperatorOn {K : OperatorField I M} {U : Set M}
    (hK : IsNijenhuisOperatorOn K U) : IsHaantjesOperatorOn K U := fun X Y x hx ↦ by
  simp [haantjesTorsion_apply, hK X Y x hx, hK (K.applyVectorField X) (K.applyVectorField Y) x hx,
    hK X (K.applyVectorField Y) x hx, hK (K.applyVectorField X) Y x hx]

/-- Every scalar operator `f • 1` has identically zero Nijenhuis torsion. -/
@[simp]
theorem nijenhuisTorsion_scalarOperator (f : C^∞⟮I, M; ℝ⟯) (X Y : VectorField I M) :
    nijenhuisTorsion (scalarOperator f) X Y = 0 := by
  rw [nijenhuisTorsion_def, sq, ← scalarOperator_mul]
  simp only [scalarOperator_applyVectorField, lieBracket_smul_left, lieBracket_smul_right,
    vectorFieldDerivation_smul, smul_add, smul_sub, mul_smul]
  abel

/-- Every scalar multiple `f • 1` of the identity operator is a Nijenhuis operator. -/
theorem isNijenhuisOperator_scalarOperator (f : C^∞⟮I, M; ℝ⟯) :
    IsNijenhuisOperator (scalarOperator f) :=
  fun X Y ↦ nijenhuisTorsion_scalarOperator f X Y

/-- Every scalar multiple `f • 1` of the identity operator is a Haantjes operator. -/
theorem isHaantjesOperator_scalarOperator (f : C^∞⟮I, M; ℝ⟯) :
    IsHaantjesOperator (scalarOperator f) :=
  (isNijenhuisOperator_scalarOperator f).isHaantjesOperator

/-! ### Shifted-Operator Identities and Generalized Eigen-Distribution Annihilation -/

/-- Shifted-operator expansion of the Haantjes torsion: for any smooth scalar functions `f, g`
with shifted operators `A = K - f • 1` and `B = K - g • 1`,
`H_K(X, Y) = (AB) τ_K(X, Y) - A τ_K(X, BY) - B τ_K(AX, Y) + τ_K(AX, BY)`. -/
theorem haantjesTorsion_eq_shifted (K : OperatorField I M) (f g : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    haantjesTorsion K X Y =
      ((K - scalarOperator f) * (K - scalarOperator g)).applyVectorField
        (nijenhuisTorsion K X Y) -
      (K - scalarOperator f).applyVectorField
        (nijenhuisTorsion K X ((K - scalarOperator g).applyVectorField Y)) -
      (K - scalarOperator g).applyVectorField
        (nijenhuisTorsion K ((K - scalarOperator f).applyVectorField X) Y) +
      nijenhuisTorsion K ((K - scalarOperator f).applyVectorField X)
        ((K - scalarOperator g).applyVectorField Y) := by
  simp only [haantjesTorsion_def, sq, OperatorField.mul_applyVectorField,
    sub_scalarOperator_applyVectorField, nijenhuisTorsion_sub_left, nijenhuisTorsion_sub_right,
    nijenhuisTorsion_smul_left, nijenhuisTorsion_smul_right,
    OperatorField.applyVectorField_add, OperatorField.applyVectorField_sub,
    OperatorField.applyVectorField_smul_contMDiffMap, smul_sub]
  rw [smul_comm g f (nijenhuisTorsion K X Y)]
  abel

/-- Shifted-operator identity relating the Nijenhuis torsion to Lie brackets of shifted operator
images `A X = (K - f • 1) X` and `B Y = (K - g • 1) Y`. -/
theorem nijenhuisTorsion_shifted_eq (K : OperatorField I M) (f g : C^∞⟮I, M; ℝ⟯)
    (X Y : VectorField I M) :
    ((K - scalarOperator f) * (K - scalarOperator g)).applyVectorField (lieBracket X Y) -
      (K - scalarOperator f).applyVectorField
        (lieBracket X ((K - scalarOperator g).applyVectorField Y)) -
      (K - scalarOperator g).applyVectorField
        (lieBracket ((K - scalarOperator f).applyVectorField X) Y) +
      lieBracket ((K - scalarOperator f).applyVectorField X)
        ((K - scalarOperator g).applyVectorField Y) =
    nijenhuisTorsion K X Y +
      (TauCeti.vectorFieldDerivation X g) • K.applyVectorField Y -
      (TauCeti.vectorFieldDerivation (K.applyVectorField X) g) • Y -
      (TauCeti.vectorFieldDerivation Y f) • K.applyVectorField X +
      (TauCeti.vectorFieldDerivation (K.applyVectorField Y) f) • X := by
  simp only [nijenhuisTorsion_def, sq, OperatorField.mul_applyVectorField,
    sub_scalarOperator_applyVectorField, lieBracket_sub_left, lieBracket_sub_right,
    lieBracket_smul_left, lieBracket_smul_right, map_sub, sub_apply,
    vectorFieldDerivation_smul, OperatorField.applyVectorField_add,
    OperatorField.applyVectorField_sub, OperatorField.applyVectorField_smul_contMDiffMap,
    smul_sub, sub_smul, mul_smul]
  rw [smul_comm g f (lieBracket X Y), smul_comm f (TauCeti.vectorFieldDerivation X g) Y,
    smul_comm g (TauCeti.vectorFieldDerivation Y f) X]
  abel

/-- If `K` is a Haantjes operator on an open set `U`, `(K - f • 1)^p X = 0` on `U`, and
`(K - g • 1)^q Y = 0` on `U`, then `((K - f • 1)^p (K - g • 1)^q) τ_K(X, Y) = 0` on `U`. -/
theorem pow_nijenhuisTorsion_eq_zero_of_isHaantjesOperatorOn {K : OperatorField I M}
    {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U) (f g : C^∞⟮I, M; ℝ⟯)
    {p q : ℕ} {X Y : VectorField I M}
    (hX : ∀ x ∈ U, ((K - scalarOperator f) ^ p).applyVectorField X x = 0)
    (hY : ∀ x ∈ U, ((K - scalarOperator g) ^ q).applyVectorField Y x = 0) :
    ∀ x ∈ U,
      (((K - scalarOperator f) ^ p * (K - scalarOperator g) ^ q).applyVectorField
        (nijenhuisTorsion K X Y)) x = 0 := by
  set A := K - scalarOperator f
  set B := K - scalarOperator g
  have hAB : Commute A B := commute_sub_scalarOperator K f g
  suffices ∀ n : ℕ, ∀ {p q : ℕ}, p + q = n → ∀ {X Y : VectorField I M},
      (∀ x ∈ U, (A ^ p).applyVectorField X x = 0) →
      (∀ x ∈ U, (B ^ q).applyVectorField Y x = 0) →
      ∀ x ∈ U, ((A ^ p * B ^ q).applyVectorField (nijenhuisTorsion K X Y)) x = 0 from
    this (p + q) rfl hX hY
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_ | p) (_ | q) rfl X Y hX hY x hx
    · have hX0 : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change X y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hX y hy
      simp [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) hX0
        EventuallyEq.rfl]
    · have hX0 : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change X y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hX y hy
      simp [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl) hX0
        EventuallyEq.rfl]
    · have hY0 : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change Y y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hY y hy
      simp [nijenhuisTorsion_congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
        EventuallyEq.rfl hY0]
    · have hAX : ∀ y ∈ U, (A ^ p).applyVectorField (A.applyVectorField X) y = 0 := fun y hy ↦ by
        rw [← OperatorField.mul_applyVectorField, ← pow_succ]; exact hX y hy
      have hBY : ∀ y ∈ U, (B ^ q).applyVectorField (B.applyVectorField Y) y = 0 := fun y hy ↦ by
        rw [← OperatorField.mul_applyVectorField, ← pow_succ]; exact hY y hy
      have t2 := ih ((p + 1) + q) (by omega) rfl hX hBY x hx
      have t3 := ih (p + (q + 1)) (by omega) rfl hAX hY x hx
      have t4 := ih (p + q) (by omega) rfl hAX hBY x hx
      have hmul1 : (A ^ p * B ^ q) * (A * B) = A ^ (p + 1) * B ^ (q + 1) := by
        calc (A ^ p * B ^ q) * (A * B) = A ^ p * (B ^ q * A) * B := by simp [mul_assoc]
          _ = A ^ p * (A * B ^ q) * B := by rw [(hAB.symm.pow_left q).eq]
          _ = A ^ (p + 1) * B ^ (q + 1) := by simp [pow_succ, mul_assoc]
      have hmul2 : (A ^ p * B ^ q) * A = A ^ (p + 1) * B ^ q := by
        calc (A ^ p * B ^ q) * A = A ^ p * (B ^ q * A) := mul_assoc _ _ _
          _ = A ^ p * (A * B ^ q) := by rw [(hAB.symm.pow_left q).eq]
          _ = A ^ (p + 1) * B ^ q := by rw [← mul_assoc, ← pow_succ]
      have hmul3 : (A ^ p * B ^ q) * B = A ^ p * B ^ (q + 1) := by rw [mul_assoc, ← pow_succ]
      have h0 : ((A ^ p * B ^ q).applyVectorField (haantjesTorsion K X Y)) x = 0 := by
        simp [hK X Y x hx]
      rw [haantjesTorsion_eq_shifted K f g X Y, OperatorField.applyVectorField_add,
        OperatorField.applyVectorField_sub, OperatorField.applyVectorField_sub,
        ← OperatorField.mul_applyVectorField, ← OperatorField.mul_applyVectorField,
        ← OperatorField.mul_applyVectorField, hmul1, hmul2, hmul3] at h0
      change ((A ^ (p + 1) * B ^ (q + 1)).applyVectorField (nijenhuisTorsion K X Y)) x -
        ((A ^ (p + 1) * B ^ q).applyVectorField (nijenhuisTorsion K X (B.applyVectorField Y))) x -
        ((A ^ p * B ^ (q + 1)).applyVectorField (nijenhuisTorsion K (A.applyVectorField X) Y)) x +
        ((A ^ p * B ^ q).applyVectorField
          (nijenhuisTorsion K (A.applyVectorField X) (B.applyVectorField Y))) x = 0 at h0
      rw [t2, t3, t4, sub_zero, sub_zero, add_zero] at h0
      exact h0

/-- If `K` is a Haantjes operator on an open set `U`, `(K - f • 1)^p X = 0` on `U`, and
`(K - g • 1)^q Y = 0` on `U`, then `((K - f • 1)^(2p) (K - g • 1)^(2q)) [X, Y] = 0` on `U`. -/
theorem pow_bracket_eq_zero_of_isHaantjesOperatorOn {K : OperatorField I M}
    {U : Set M} (hU : IsOpen U) (hK : IsHaantjesOperatorOn K U) (f g : C^∞⟮I, M; ℝ⟯)
    {p q : ℕ} {X Y : VectorField I M}
    (hX : ∀ x ∈ U, ((K - scalarOperator f) ^ p).applyVectorField X x = 0)
    (hY : ∀ x ∈ U, ((K - scalarOperator g) ^ q).applyVectorField Y x = 0) :
    ∀ x ∈ U,
      (((K - scalarOperator f) ^ (2 * p) * (K - scalarOperator g) ^ (2 * q)).applyVectorField
        (lieBracket X Y)) x = 0 := by
  set A := K - scalarOperator f
  set B := K - scalarOperator g
  have hAB : Commute A B := commute_sub_scalarOperator K f g
  have hAK : Commute A K := commute_sub_scalarOperator_self K f
  have hBK : Commute B K := commute_sub_scalarOperator_self K g
  suffices ∀ n : ℕ, ∀ {p q : ℕ}, p + q = n → ∀ {X Y : VectorField I M},
      (∀ x ∈ U, (A ^ p).applyVectorField X x = 0) →
      (∀ x ∈ U, (B ^ q).applyVectorField Y x = 0) →
      ∀ x ∈ U, ((A ^ (2 * p) * B ^ (2 * q)).applyVectorField (lieBracket X Y)) x = 0 from
    this (p + q) rfl hX hY
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro (_ | p) (_ | q) rfl X Y hX hY x hx
    · have hX0 : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change X y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hX y hy
      simp [lieBracket_congr_of_eventuallyEq hX0 EventuallyEq.rfl]
    · have hX0 : (X : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change X y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hX y hy
      simp [lieBracket_congr_of_eventuallyEq hX0 EventuallyEq.rfl]
    · have hY0 : (Y : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (0 : VectorField I M) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        change Y y = 0
        simpa only [pow_zero, OperatorField.one_applyVectorField] using hY y hy
      simp [lieBracket_congr_of_eventuallyEq EventuallyEq.rfl hY0]
    · have hAX : ∀ y ∈ U, (A ^ p).applyVectorField (A.applyVectorField X) y = 0 := fun y hy ↦ by
        rw [← OperatorField.mul_applyVectorField, ← pow_succ]; exact hX y hy
      have hBY : ∀ y ∈ U, (B ^ q).applyVectorField (B.applyVectorField Y) y = 0 := fun y hy ↦ by
        rw [← OperatorField.mul_applyVectorField, ← pow_succ]; exact hY y hy
      have ih1 := ih ((p + 1) + q) (by omega) rfl hX hBY x hx
      have ih2 := ih (p + (q + 1)) (by omega) rfl hAX hY x hx
      have ih3 := ih (p + q) (by omega) rfl hAX hBY x hx
      have htau := pow_nijenhuisTorsion_eq_zero_of_isHaantjesOperatorOn hU hK f g hX hY x hx
      set P := A ^ (2 * p + 1) * B ^ (2 * q + 1) with hPdef
      have hP1 : P * (A * B) = A ^ (2 * (p + 1)) * B ^ (2 * (q + 1)) := by
        have hp2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
        have hq2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
        rw [hPdef, hp2, hq2]
        calc (A ^ (2 * p + 1) * B ^ (2 * q + 1)) * (A * B)
            = A ^ (2 * p + 1) * (B ^ (2 * q + 1) * A) * B := by simp [mul_assoc]
          _ = A ^ (2 * p + 1) * (A * B ^ (2 * q + 1)) * B := by rw [(hAB.symm.pow_left _).eq]
          _ = A ^ ((2 * p + 1) + 1) * B ^ ((2 * q + 1) + 1) := by simp [pow_succ, mul_assoc]
      have hP2 : P * A = B * (A ^ (2 * (p + 1)) * B ^ (2 * q)) := by
        have hp2 : 2 * (p + 1) = (2 * p + 1) + 1 := by omega
        rw [hPdef, hp2]
        calc A ^ (2 * p + 1) * B ^ (2 * q + 1) * A
            = A ^ (2 * p + 1) * (B ^ (2 * q + 1) * A) := mul_assoc _ _ _
          _ = A ^ ((2 * p + 1) + 1) * (B ^ (2 * q) * B) := by
              rw [(hAB.symm.pow_left _).eq, ← mul_assoc, ← pow_succ, ← pow_succ]
          _ = (A ^ ((2 * p + 1) + 1) * B ^ (2 * q)) * B := by simp [mul_assoc]
          _ = B * (A ^ ((2 * p + 1) + 1) * B ^ (2 * q)) :=
              ((hAB.pow_left _).mul_left (Commute.pow_self B _)).eq
      have hP3 : P * B = A * (A ^ (2 * p) * B ^ (2 * (q + 1))) := by
        have hq2 : 2 * (q + 1) = (2 * q + 1) + 1 := by omega
        rw [hPdef, hq2, mul_assoc, ← pow_succ, pow_succ' A (2 * p), mul_assoc]
      have hP4 : P = (A * B) * (A ^ (2 * p) * B ^ (2 * q)) := by
        rw [hPdef]
        calc A ^ (2 * p + 1) * B ^ (2 * q + 1)
            = A * (A ^ (2 * p) * B) * B ^ (2 * q) := by
              rw [pow_succ' A, pow_succ' B]; simp [mul_assoc]
          _ = (A * B) * (A ^ (2 * p) * B ^ (2 * q)) := by
              rw [(hAB.pow_left (2 * p)).eq]; simp [mul_assoc]
      have hPtau : P = (A ^ p * B ^ q) * (A ^ (p + 1) * B ^ (q + 1)) := by
        have hp1 : 2 * p + 1 = p + (p + 1) := by omega
        have hq1 : 2 * q + 1 = q + (q + 1) := by omega
        rw [hPdef, hp1, hq1, pow_add A p (p + 1), pow_add B q (q + 1)]
        calc (A ^ p * A ^ (p + 1)) * (B ^ q * B ^ (q + 1))
            = A ^ p * (A ^ (p + 1) * B ^ q) * B ^ (q + 1) := by simp [mul_assoc]
          _ = A ^ p * (B ^ q * A ^ (p + 1)) * B ^ (q + 1) := by
              rw [((hAB.pow_left (p + 1)).pow_right q).eq]
          _ = (A ^ p * B ^ q) * (A ^ (p + 1) * B ^ (q + 1)) := by simp [mul_assoc]
      have hPB : P = (A ^ (2 * p + 1) * B ^ q) * B ^ (q + 1) := by
        have hq1 : 2 * q + 1 = q + (q + 1) := by omega
        rw [hPdef, hq1, pow_add B q (q + 1), mul_assoc]
      have hPA : P = (B ^ (2 * q + 1) * A ^ p) * A ^ (p + 1) := by
        have hp1 : 2 * p + 1 = p + (p + 1) := by omega
        rw [hPdef, ((hAB.pow_left _).pow_right _).eq, hp1, pow_add A p (p + 1), mul_assoc]
      have hBK_zero : (B ^ (q + 1)).applyVectorField (K.applyVectorField Y) x = 0 := by
        rw [← OperatorField.mul_applyVectorField, (hBK.pow_left (q + 1)).eq,
          OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, hY x hx,
          map_zero]
      have hAK_zero : (A ^ (p + 1)).applyVectorField (K.applyVectorField X) x = 0 := by
        rw [← OperatorField.mul_applyVectorField, (hAK.pow_left (p + 1)).eq,
          OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, hX x hx,
          map_zero]
      have hid := congrArg (fun Z ↦ P.applyVectorField Z x) (nijenhuisTorsion_shifted_eq K f g X Y)
      simp only [OperatorField.applyVectorField_add, OperatorField.applyVectorField_sub,
        OperatorField.applyVectorField_smul_contMDiffMap,
        ContMDiffSection.coe_add, ContMDiffSection.coe_sub, Pi.add_apply, Pi.sub_apply,
        ContMDiffSection.smul_apply] at hid
      have z1 : P.applyVectorField ((A * B).applyVectorField (lieBracket X Y)) x =
          (A ^ (2 * (p + 1)) * B ^ (2 * (q + 1))).applyVectorField (lieBracket X Y) x := by
        rw [← OperatorField.mul_applyVectorField, hP1]
      have z2 : P.applyVectorField (A.applyVectorField (lieBracket X (B.applyVectorField Y))) x =
          0 := by
        rw [← OperatorField.mul_applyVectorField, hP2, OperatorField.mul_applyVectorField,
          OperatorField.applyVectorField_apply, ih1, map_zero]
      have z3 : P.applyVectorField (B.applyVectorField (lieBracket (A.applyVectorField X) Y)) x =
          0 := by
        rw [← OperatorField.mul_applyVectorField, hP3, OperatorField.mul_applyVectorField,
          OperatorField.applyVectorField_apply, ih2, map_zero]
      have z4 : P.applyVectorField (lieBracket (A.applyVectorField X) (B.applyVectorField Y)) x =
          0 := by
        rw [hP4, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, ih3,
          map_zero]
      have r1 : P.applyVectorField (nijenhuisTorsion K X Y) x = 0 := by
        rw [hPtau, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, htau,
          map_zero]
      have r2 : P.applyVectorField (K.applyVectorField Y) x = 0 := by
        rw [hPB, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply,
          hBK_zero, map_zero]
      have r3 : P.applyVectorField Y x = 0 := by
        rw [hPB, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, hY x hx,
          map_zero]
      have r4 : P.applyVectorField (K.applyVectorField X) x = 0 := by
        rw [hPA, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply,
          hAK_zero, map_zero]
      have r5 : P.applyVectorField X x = 0 := by
        rw [hPA, OperatorField.mul_applyVectorField, OperatorField.applyVectorField_apply, hX x hx,
          map_zero]
      change P.applyVectorField ((A * B).applyVectorField (lieBracket X Y)) x -
          P.applyVectorField (A.applyVectorField (lieBracket X (B.applyVectorField Y))) x -
          P.applyVectorField (B.applyVectorField (lieBracket (A.applyVectorField X) Y)) x +
          P.applyVectorField (lieBracket (A.applyVectorField X) (B.applyVectorField Y)) x =
        P.applyVectorField (nijenhuisTorsion K X Y) x +
          TauCeti.vectorFieldDerivation X g x • P.applyVectorField (K.applyVectorField Y) x -
          TauCeti.vectorFieldDerivation (K.applyVectorField X) g x • P.applyVectorField Y x -
          TauCeti.vectorFieldDerivation Y f x • P.applyVectorField (K.applyVectorField X) x +
          TauCeti.vectorFieldDerivation (K.applyVectorField Y) f x • P.applyVectorField X x at hid
      rw [z1, z2, z3, z4, r1, r2, r3, r4, r5] at hid
      simp only [sub_zero, add_zero, smul_zero] at hid
      exact hid

end LieBracketAndTorsion

/-! ### Pointwise Tensoriality -/

section PointwiseTensoriality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem contMDiff_cutoff_mul {U : Set M} (hU : IsOpen U) {f : M → ℝ}
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) {ρ : M → ℝ} (hρ : ContMDiff I 𝓘(ℝ) ∞ ρ)
    (hsupp : tsupport ρ ⊆ U) : ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ ρ y * f y) := by
  refine contMDiff_of_contMDiffOn_union_of_isOpen (hρ.contMDiffOn.mul hf) ?_ ?_ hU
    (isOpen_compl_iff.mpr (isClosed_tsupport ρ))
  · refine (contMDiffOn_const (c := (0 : ℝ))).congr fun y hy ↦ ?_
    simp [image_eq_zero_of_notMem_tsupport hy]
  · exact compl_subset_iff_union.mp (compl_subset_compl.mpr hsupp)

private theorem tensorial_eq_zero_of_apply_eq_zero [FiniteDimensional ℝ E] [T2Space M]
    (L : VectorField I M → VectorField I M)
    (hadd : ∀ V₁ V₂, L (V₁ + V₂) = L V₁ + L V₂)
    (hsmul : ∀ (f : C^∞⟮I, M; ℝ⟯) V, L (f • V) = f • L V)
    {x : M} (hloc : ∀ V₁ V₂ : VectorField I M,
      (V₁ : ∀ y, TangentSpace I y) =ᶠ[𝓝 x] (V₂ : ∀ y, TangentSpace I y) → L V₁ x = L V₂ x)
    {V : VectorField I M} (hVx : V x = 0) : L V x = 0 := by
  let e := trivializationAt E (TangentSpace I) x
  have hx : x ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x
  obtain ⟨ρ, -, hρ⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x).mem_iff.mp (e.open_baseSet.mem_nhds hx)
  let b := Module.Basis.ofVectorSpace ℝ E
  let s : Module.Basis.ofVectorSpaceIndex ℝ E → VectorField I M := fun j ↦
    ⟨(ρ : M → ℝ) • e.localFrame b j,
      ρ.contMDiff.contMDiffOn.smul_section_of_tsupport e.open_baseSet hρ
        (e.contMDiffOn_localFrame_baseSet ∞ b j)⟩
  let c : Module.Basis.ofVectorSpaceIndex ℝ E → C^∞⟮I, M; ℝ⟯ := fun j ↦
    ⟨fun y ↦ ρ y * e.localFrameCoeff I b j y (V y),
      contMDiff_cutoff_mul e.open_baseSet
        (contMDiffOn_baseSet_localFrameCoeff (e := e) b V.contMDiff.contMDiffOn j) ρ.contMDiff hρ⟩
  have hsum_ev : (V : ∀ y, TangentSpace I y) =ᶠ[𝓝 x]
      ((∑ j, c j • s j : VectorField I M) : ∀ y, TangentSpace I y) := by
    filter_upwards [ρ.eventuallyEq_one,
      e.eventually_eq_localFrame_sum_coeff_smul (I := I) b (s := V) hx] with y hρy hVy
    have hsum_apply : ∀ (t : Finset (Module.Basis.ofVectorSpaceIndex ℝ E)),
        (∑ j ∈ t, c j • s j : VectorField I M) y = ∑ j ∈ t, (c j • s j) y := fun t ↦ by
      classical
      induction t using Finset.induction_on with
      | empty => simp
      | insert a t ha iht => simp [Finset.sum_insert ha, iht]
    rw [hsum_apply]
    refine hVy.trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [ContMDiffSection.smul_apply]
    have hρ1 : (ρ y : ℝ) = 1 := hρy
    change e.localFrameCoeff I b j y (V y) • e.localFrame b j y =
      (ρ y * e.localFrameCoeff I b j y (V y)) • (ρ y • e.localFrame b j y)
    rw [hρ1, one_mul, one_smul]
  have hLsum : ∀ (t : Finset (Module.Basis.ofVectorSpaceIndex ℝ E)),
      L (∑ j ∈ t, c j • s j) x = ∑ j ∈ t, c j x • L (s j) x := fun t ↦ by
    classical
    induction t using Finset.induction_on with
    | empty =>
      have h0 : L 0 = 0 := by
        simpa using hsmul 0 0
      simp [h0]
    | insert a t ha iht =>
      rw [Finset.sum_insert ha, hadd, hsmul, ContMDiffSection.coe_add, Pi.add_apply,
        ContMDiffSection.smul_apply, iht, Finset.sum_insert ha]
  rw [hloc V _ hsum_ev, hLsum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hcjx : c j x = 0 := by change ρ x * e.localFrameCoeff I b j x (V x) = 0; simp [hVx]
  simp [hcjx]

/-- Pointwise tensoriality of the Nijenhuis torsion on finite-dimensional Hausdorff manifolds: the
value of `τ_K(X, Y)` at `x` depends only on `X x` and `Y x`. -/
theorem nijenhuisTorsion_congr_pointwise [FiniteDimensional ℝ E] [T2Space M]
    (K : OperatorField I M) {X X' Y Y' : VectorField I M} {x : M} (hX : X x = X' x)
    (hY : Y x = Y' x) : nijenhuisTorsion K X Y x = nijenhuisTorsion K X' Y' x := by
  have h1 : nijenhuisTorsion K (X - X') Y x = 0 :=
    tensorial_eq_zero_of_apply_eq_zero (fun V ↦ nijenhuisTorsion K V Y)
      (fun V₁ V₂ ↦ nijenhuisTorsion_add_left K V₁ V₂ Y)
      (fun f V ↦ nijenhuisTorsion_smul_left K f V Y)
      (fun V₁ V₂ hV ↦ nijenhuisTorsion_congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) hV EventuallyEq.rfl)
      (by simp [hX])
  have h2 : nijenhuisTorsion K X' (Y - Y') x = 0 :=
    tensorial_eq_zero_of_apply_eq_zero (fun W ↦ nijenhuisTorsion K X' W)
      (fun W₁ W₂ ↦ nijenhuisTorsion_add_right K X' W₁ W₂)
      (fun f W ↦ nijenhuisTorsion_smul_right K f X' W)
      (fun W₁ W₂ hW ↦ nijenhuisTorsion_congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl hW)
      (by simp [hY])
  rw [nijenhuisTorsion_sub_left, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h1
  rw [nijenhuisTorsion_sub_right, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h2
  exact h1.trans h2

/-- Pointwise tensoriality of the Haantjes torsion on finite-dimensional Hausdorff manifolds: the
value of `H_K(X, Y)` at `x` depends only on `X x` and `Y x`. -/
theorem haantjesTorsion_congr_pointwise [FiniteDimensional ℝ E] [T2Space M]
    (K : OperatorField I M) {X X' Y Y' : VectorField I M} {x : M} (hX : X x = X' x)
    (hY : Y x = Y' x) : haantjesTorsion K X Y x = haantjesTorsion K X' Y' x := by
  have h1 : haantjesTorsion K (X - X') Y x = 0 :=
    tensorial_eq_zero_of_apply_eq_zero (fun V ↦ haantjesTorsion K V Y)
      (fun V₁ V₂ ↦ haantjesTorsion_add_left K V₁ V₂ Y)
      (fun f V ↦ haantjesTorsion_smul_left K f V Y)
      (fun V₁ V₂ hV ↦ haantjesTorsion_congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) hV EventuallyEq.rfl)
      (by simp [hX])
  have h2 : haantjesTorsion K X' (Y - Y') x = 0 :=
    tensorial_eq_zero_of_apply_eq_zero (fun W ↦ haantjesTorsion K X' W)
      (fun W₁ W₂ ↦ haantjesTorsion_add_right K X' W₁ W₂)
      (fun f W ↦ haantjesTorsion_smul_right K f X' W)
      (fun W₁ W₂ hW ↦ haantjesTorsion_congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl hW)
      (by simp [hY])
  rw [haantjesTorsion_sub_left, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h1
  rw [haantjesTorsion_sub_right, ContMDiffSection.coe_sub, Pi.sub_apply, sub_eq_zero] at h2
  exact h1.trans h2

end PointwiseTensoriality

end Haantjes
